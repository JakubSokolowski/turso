//! Checks that PostgreSQL can compare the type of each column of a foreign
//! key with the type of the column that it references. PostgreSQL makes
//! this check when it adds the key (ATAddForeignKeyConstraint in
//! tablecmds.c).

use crate::cast_planning::{enum_type, type_in_message};
use crate::catalog::element_type_oid;
use crate::error::{default_fk_constraint_name, sqlstate_error};
use crate::operator_classes::default_btree_class;
use crate::resolve::{can_coerce_type, PgCatalog, ANYARRAYOID, ANYENUMOID};
use turso_core::dialect::CastContext;
use turso_core::schema::{ForeignKey, ForeignKeyColumnPair, ForeignKeyColumnType};
use turso_core::Result;
use turso_pg_catalog::PG_AMOP;
use turso_pg_parser::sqlstate::SQLSTATE_DATATYPE_MISMATCH;

/// Fails as PostgreSQL does when a column of the foreign key `fk` of the
/// table `table` has a type that PostgreSQL cannot compare with the type of
/// the column that it references. `columns` gives the pairs of columns in
/// the order of the key. The error names the first pair that fails.
pub(crate) fn check_foreign_key_column_types(
    fk: &ForeignKey,
    table: &str,
    columns: &dyn Fn() -> Vec<ForeignKeyColumnPair>,
) -> Result<()> {
    let Some(pair) = columns().into_iter().find(|pair| !can_be_compared(pair)) else {
        return Ok(());
    };
    let table = turso_core::namespace::demangle_name(true, table).1;
    let constraint = fk
        .constraint_name
        .clone()
        .unwrap_or_else(|| default_fk_constraint_name(table, &fk.child_columns));
    Err(sqlstate_error(
        SQLSTATE_DATATYPE_MISMATCH,
        format!("foreign key constraint \"{constraint}\" cannot be implemented"),
        Some(format!(
            "Key columns \"{}\" of the referencing table and \"{}\" of the referenced table are of incompatible types: {} and {}.",
            pair.referencing.name,
            pair.referenced.name,
            type_in_message(&pair.referencing.declared),
            type_in_message(&pair.referenced.declared),
        )),
    ))
}

/// Whether PostgreSQL can compare the values of the referencing column of
/// `pair` with the values of the referenced column. PostgreSQL takes the
/// operator class of the unique index of the referenced column (pg_opclass)
/// and accepts the pair in two cases:
/// - The family of the class has `=` with the input type of the class on
///   the left and the base type of the referencing column on the right, and
///   `=` with that base type on both sides (pg_amop).
/// - Both columns cast implicitly to the input type of the class.
///
/// FIXME(pg-opclass): This code assumes that the index of the referenced
/// column has the default btree operator class of the column type. An index
/// that records its classes (pg_index.indclass) replaces this.
///
/// FIXME(pg-catalog): `PgCatalog` has no pg_type rows for the enums of
/// CREATE TYPE, the domains of CREATE DOMAIN, or arrays of them. So this
/// code hand-codes three rules:
/// - what check_generic_type_consistency (parse_coerce.c) decides for
///   anyenum and anyarray;
/// - the removal of the domain of a column type before `can_coerce_type`;
/// - the type of a column, found by its name (`element_type_oid`).
///
/// Columns that store a type oid, and `PgCatalog` rows with typtype,
/// typbasetype and typelem for every type, replace this.
fn can_be_compared(pair: &ForeignKeyColumnPair) -> bool {
    // Accept a column type that tursopg knows no oid for, as tursopg did
    // before this check. The rules below need the oid.
    let (Some(referenced), Some(referencing)) = (
        KeyType::of(&pair.referenced),
        KeyType::of(&pair.referencing),
    ) else {
        return true;
    };
    let (referenced, referencing) = match (referenced, referencing) {
        (KeyType::Scalar(referenced), KeyType::Scalar(referencing)) => (referenced, referencing),
        // The default btree class of every array type is array_ops. Its family
        // has `=` only with anyarray on both sides, and two columns cast to
        // anyarray only when they have the same array type
        // (check_generic_type_consistency). So PostgreSQL compares an array
        // only with an array of the same element type, domain included.
        (
            KeyType::Array {
                element: referenced,
            },
            KeyType::Array {
                element: referencing,
            },
        ) => {
            return referenced == referencing;
        }
        (KeyType::Array { .. }, KeyType::Scalar(_))
        | (KeyType::Scalar(_), KeyType::Array { .. }) => {
            return false;
        }
    };
    // Accept a referenced type that has no default btree class, as for a
    // type with no oid. A table that an older version of tursopg stored can
    // have a unique key of such a type.
    let Some(class) = default_btree_class(referenced.base, referenced.base_is_enum) else {
        return true;
    };
    let (family, input) = (class.opcfamily, i64::from(class.opcintype));
    (has_equality(family, input, referencing.base)
        && has_equality(family, referencing.base, referencing.base))
        || casts_implicitly(&referenced, &referencing, input)
}

/// The type of a key column, as the rules of PostgreSQL read it.
enum KeyType {
    Scalar(ScalarType),
    /// An array, known by the type of its elements. That type keeps its
    /// domain, because PostgreSQL removes only a domain at the top of the
    /// column type.
    Array {
        /// The pg_type oid of the element type.
        element: i64,
    },
}

/// A key column type that is not written with `[]`, such as `int` or
/// `int2vector`.
struct ScalarType {
    /// The pg_type oid of the declared type, which can be a domain.
    declared: i64,
    /// The pg_type oid of the base type: the declared type without its domain.
    base: i64,
    /// Whether the declared type is an enum. A domain over an enum is not.
    declared_is_enum: bool,
    /// Whether the base type is an enum.
    base_is_enum: bool,
}

impl KeyType {
    /// The type of `column`, or None when tursopg knows no oid for it.
    fn of(column: &ForeignKeyColumnType) -> Option<Self> {
        if column.declared.array_dimensions > 0 {
            return Some(KeyType::Array {
                element: element_type_oid(&column.declared)?,
            });
        }
        Some(KeyType::Scalar(ScalarType {
            declared: element_type_oid(&column.declared)?,
            base: element_type_oid(&column.base)?,
            declared_is_enum: enum_type(&column.declared).is_some(),
            base_is_enum: enum_type(&column.base).is_some(),
        }))
    }
}

/// Whether the btree operator family `family` has an equality operator with
/// the operand types `left` and `right` (get_opfamily_member in lsyscache.c).
fn has_equality(family: u32, left: i64, right: i64) -> bool {
    PG_AMOP.iter().any(|row| {
        row.amopfamily == family
            && i64::from(row.amoplefttype) == left
            && i64::from(row.amoprighttype) == right
            && row.amopstrategy == BT_EQUAL_STRATEGY
    })
}

/// Whether `referenced` and `referencing` both cast implicitly to `target`
/// (can_coerce_type in parse_coerce.c with COERCION_IMPLICIT). For anyenum
/// and anyarray, both columns must have the same type
/// (check_generic_type_consistency). For anyenum the declared types count,
/// so a domain over an enum is not an enum. For anyarray the base types
/// count. Only a built-in array type that is not written with `[]`, such as
/// int2vector, gets anyarray here, because tursopg has no domain over an
/// array type.
fn casts_implicitly(referenced: &ScalarType, referencing: &ScalarType, target: i64) -> bool {
    if target == ANYENUMOID {
        return referenced.declared_is_enum
            && referencing.declared_is_enum
            && referenced.declared == referencing.declared;
    }
    if target == ANYARRAYOID {
        return referenced.base == referencing.base;
    }
    // `can_coerce_type` fails for a type that `PgCatalog` has no pg_type row
    // for, such as an enum. Count the failure as no cast: PostgreSQL has no
    // implicit cast from such a type to a type that is not a pseudo-type.
    can_coerce_type(
        &PgCatalog,
        &[referenced.base, referencing.base],
        &[target, target],
        CastContext::Implicit,
    )
    .unwrap_or(false)
}

/// BTEqualStrategyNumber of stratnum.h.
const BT_EQUAL_STRATEGY: i16 = 3;
