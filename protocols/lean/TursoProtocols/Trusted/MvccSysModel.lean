import TursoProtocols.Extracted.Funs
import TursoProtocols.Trusted.Dsl
import TursoProtocols.Trusted.MvccModel
import TursoProtocols.Trusted.MvccTxnModel
import Mathlib.Logic.Relation

/-! # The MVCC version store with one key

The cores of `protocols/src/mvcc_visibility.rs` and
`protocols/src/mvcc_versions.rs` decide. The shell in
`core/mvcc/database/mod.rs` runs their effects on the clock, on the map of
transactions, on the cache of finalized states and on the version chain of one
key. This file models that memory and how one effect changes it.

The system is a set of transactions with the IDs `ids`. In one `Step`, the
scheduler picks one transaction and runs one effect. The step is atomic. A scan
over the chain is one step for each state lookup: the chain lock keeps the chain
fixed during the scan, but the states of the transactions change between two
lookups.

Each `panic!`, `unreachable!`, failed `expect` and failed assertion of the
shell, and each failure of a core function, is a step to `Pc.panicked`.

## Abstractions

- One lookup reads the live map and then the finalized cache. The model reads
  both at one instant. This is the same: `remove_tx` inserts a committed state
  in the cache before it removes the entry from the map
  (protocols/src/mvcc_txn.rs:535-575), and a rollback clears each reference to
  the transaction under the chain lock before it removes the entry.
- The commit dependency protocol: a check that gives a dependency on `a` sets
  `deps x a`, and the commit of `x` needs each such `a` to be committed. The
  model `MvccTxnModel.lean` proves that the wait gives `Proceed` only then
  (`MvccTxnProps.proceed_only_after_dep_resolved`). A rollback can start at
  each place where the shell can roll back.
- The chain lock is a read-write lock. A transaction holds it while its pc is at
  a scan (`readerAt`, `writerAt`). An atomic write step needs a free lock.
- A statement that gets a write-write conflict leaves the transaction idle. The
  shell then rolls back (core/vdbe/execute.rs:15086); the model also lets it go
  on.

## Not modeled

- Memory orderings. The model is sequentially consistent.
- More than one key, the B-tree, tombstones, the checkpoint, the logical log,
  garbage collection and the prune of the finalized cache.
- The fast path `is_visible_at` of the read (core/mvcc/database/mod.rs:11280).
- Exclusive transactions and schema conflicts: the model never refuses a
  prepare for them.
- The abandoned commit paths and savepoints.
- A clock that wraps: `begin` and `prepare` need a clock below `U64.max`.
- Liveness: the properties say what cannot happen. -/

open Aeneas Aeneas.Std Result
open turso_protocols

namespace TursoProtocols.MvccSys

abbrev TxState := mvcc_visibility.TxState
abbrev Out := MvccTxn.Out

/-- A row version of the chain. `id` is the ID of the version; the read logs
it. -/
@[rust "core/mvcc/database/mod.rs:760"]
structure Ver where
  id : Nat
  begin : Option Mvcc.Field
  «end» : Option Mvcc.Field

/-- The begin and end fields as the visibility model reads them. -/
def Ver.rv (v : Ver) : Mvcc.RowVersion := ⟨v.begin, v.end⟩

/-- The memory of one transaction. `endTs` is the timestamp that prepare took;
the commit state machine holds it. `wrote` is true when the write set holds the
key. -/
@[rust "core/mvcc/database/mod.rs:1280" "core/mvcc/database/mod.rs:1386"]
structure Tx where
  begin : U64
  endTs : Option U64
  state : TxState
  wrote : Bool

def Tx.empty : Tx := ⟨0#u64, none, .Active, false⟩

/-- Where a transaction is. `i` in a scan is the number of versions that the
scan did not check yet: the scan goes from the newest version (the end of the
list) to the oldest. -/
inductive Pc where
  | init
  /-- The transaction runs statements, or waits for its next commit attempt. -/
  | idle
  /-- The read checks the begin field of version `i - 1`. -/
  | read (i : Nat)
  /-- The read checks the end field of version `i`. -/
  | readEnd (i : Nat)
  /-- The delete checks the begin field of version `i - 1`. -/
  | delBegin (i : Nat)
  /-- The delete checks the end field of version `i`. -/
  | delEnd (i : Nat)
  /-- The delete decides on version `i`; `vis` is true when `i` is visible. -/
  | delDecide (i : Nat) (vis : Bool)
  /-- Prepare is done; the commit takes the read lock for the conflict check. -/
  | prepared
  /-- The conflict check checks the end field of version `i - 1`. -/
  | chk (i : Nat)
  /-- The conflict check checks the begin field of version `i`. -/
  | chkBegin (i : Nat)
  /-- The commit waits for its dependencies. -/
  | waitDeps
  /-- The commit stored `Committed`; it rewrites its IDs in the chain. -/
  | rewrite
  /-- The rollback stored `Aborted`; it rolls back the chain. -/
  | rbChain
  /-- The rollback stores `Terminated`. -/
  | terminate
  /-- The transaction calls `remove_tx`. -/
  | finishing
  | gone
  | panicked

/-- The ghost log of events, for the properties. `read x r w`: a read of `x`
found the version `r`, or no version; `w` is true when `x` wrote the key before
the read. `conflict x`: the conflict check of `x` found a conflict. -/
inductive Ev where
  | read (x : U64) (r : Option Nat) (w : Bool)
  | conflict (x : U64)

/-- The system. `clock`, `tx`, `live` (the map `txs`), `fin` (the cache
`finalized_tx_states`) and `chain` are the shared memory. `tx x` stays after
`remove_tx`: it is the memory that a removed transaction had. `nextVid`,
`deps` and `log` are ghost. -/
@[rust "core/mvcc/clock.rs:92-107" "core/mvcc/database/mod.rs:7094-7102"]
structure Sys where
  clock : U64
  tx : U64 → Tx
  live : U64 → Bool
  fin : U64 → Option TxState
  chain : List Ver
  nextVid : Nat
  deps : U64 → U64 → Bool
  pc : U64 → Pc
  log : List Ev

/-- The clock is 0, the memory is empty, and no transaction began. -/
def Sys.init : Sys :=
  ⟨0#u64, fun _ => Tx.empty, fun _ => false, fun _ => none, [], 0, fun _ _ => false,
    fun _ => .init, []⟩

def Sys.setPc (s : Sys) (x : U64) (p : Pc) : Sys := { s with pc := Function.update s.pc x p }

def Sys.modTx (s : Sys) (x : U64) (f : Tx → Tx) : Sys :=
  { s with tx := Function.update s.tx x (f (s.tx x)) }

def Sys.note (s : Sys) (e : Ev) : Sys := { s with log := s.log ++ [e] }

/-- The two maps of states that the visibility checks read. -/
def Sys.table (s : Sys) : Mvcc.Table :=
  ⟨fun id => if s.live id then some (s.tx id).state else none, s.fin⟩

/-- The reader that `x` gives to the visibility core. -/
@[rust "core/mvcc/database/mod.rs:11561-11566"]
def Sys.reader (s : Sys) (x : U64) : mvcc_visibility.Reader := ⟨x, (s.tx x).begin⟩

/-! ## Locks -/

/-- The places that hold the read lock of the chain. -/
def readerAt : Pc → Bool
  | .read _ | .readEnd _ | .chk _ | .chkBegin _ => true
  | _ => false

/-- The places that hold the write lock of the chain. -/
def writerAt : Pc → Bool
  | .delBegin _ | .delEnd _ | .delDecide _ _ => true
  | _ => false

def noWriter (s : Sys) : Prop := ∀ y, writerAt (s.pc y) = false
def lockFree (s : Sys) : Prop := ∀ y, readerAt (s.pc y) = false ∧ writerAt (s.pc y) = false

/-! ## Leaves -/

/-- `core_field`: a field as the version core reads it. -/
leaf coreField (rust := "core/mvcc/database/mod.rs:11568-11574") :
    Option Mvcc.Field → mvcc_versions.Field
  | none => .Unset
  | some (.ts t) => .Ts t
  | some (.tx id) => .Tx id

/-- `shell_field`: a field of the version core as the shell stores it. -/
leaf shellField (rust := "core/mvcc/database/mod.rs:11576-11582") :
    mvcc_versions.Field → Option Mvcc.Field
  | .Unset => none
  | .Ts t => some (.ts t)
  | .Tx id => some (.tx id)

/-- `begin_tx`: under the clock lock, the transaction takes the clock as its
begin timestamp, the clock goes up by 1, and the transaction goes in the map. -/
leaf beginTx (rust := "core/mvcc/clock.rs:101-107" "core/mvcc/database/mod.rs:6685")
    (s : Sys) (x : U64) (next : U64) : Sys :=
  { s with
    clock := next
    tx := Function.update s.tx x ⟨s.clock, none, .Active, false⟩
    live := Function.update s.live x true
    pc := Function.update s.pc x .idle }

/-- `begin_tx` can take a timestamp and then stop when the schema changed. The
clock goes up and no transaction begins. -/
leaf skipTs (rust := "core/mvcc/database/mod.rs:6685-6690") (s : Sys) (next : U64) : Sys :=
  { s with clock := next }

/-- `run_verdict`: a verdict with a dependency on `a` registers the dependency.
An impossible verdict panics. -/
leaf runVerdict (rust := "core/mvcc/database/mod.rs:11529-11559")
    (s : Sys) (x : U64) : mvcc_visibility.Verdict → Out (Sys × Bool)
  | .Visible => .go (s, true)
  | .Hidden => .go (s, false)
  | .VisibleWithDependency a =>
    .go ({ s with deps := Function.update s.deps x (Function.update (s.deps x) a true) }, true)
  | .HiddenWithDependency a =>
    .go ({ s with deps := Function.update s.deps x (Function.update (s.deps x) a true) }, false)
  | .Impossible _ => .panic

/-- `is_begin_visible` on version `v`. -/
leaf beginVisible (rust := "core/mvcc/database/mod.rs:11473-11487")
    (s : Sys) (x : U64) (v : Ver) : Out (Sys × Bool) :=
  match mvcc_visibility.begin_visible (s.reader x) (Mvcc.markOf s.table v.begin) v.end.isNone |>.match with
  | .ok vd => runVerdict s x vd
  | _ => .panic

/-- `is_end_visible` on version `v`. -/
leaf endVisible (rust := "core/mvcc/database/mod.rs:11489-11503")
    (s : Sys) (x : U64) (v : Ver) : Out (Sys × Bool) :=
  match mvcc_visibility.end_visible (s.reader x) (Mvcc.markOf s.table v.end) |>.match with
  | .ok vd => runVerdict s x vd
  | _ => .panic

/-- `commit_conflict_mark`: the own ID gives `Gone` without a lookup; another ID
gives the state from the live map, else from the cache, as `Live`. -/
leaf commitMark (rust := "core/mvcc/database/mod.rs:2576-2597")
    (s : Sys) (x : U64) : Option Mvcc.Field → mvcc_visibility.Mark
  | none => .Unset
  | some (.ts c) => .Ts c
  | some (.tx id) =>
    if id = x then .Tx id .Gone
    else .Tx id <| match Mvcc.stateOf s.table id with
      | some st => .Live st
      | none => .Gone

/-- `resolve_begin_timestamp`: a timestamp, the begin timestamp of a
transaction in the map, or 0 for an unset field. The `expect` panics when the
transaction is not in the map. -/
leaf resolveBegin (rust := "core/mvcc/database/mod.rs:8979-8995")
    (s : Sys) : Option Mvcc.Field → Option U64
  | some (.ts t) => some t
  | some (.tx id) => if s.live id then some (s.tx id).begin else none
  | none => some 0#u64

/-- The walk of `insert_version_raw` from the newest version, with `i`
versions left. It gives the new chain. -/
leaf insertWalk (rust := "core/mvcc/database/mod.rs:9161-9201")
    (s : Sys) (nv : Ver) : Nat → Out (List Ver)
  | 0 => .go (s.chain.insertIdx 0 nv)
  | i + 1 =>
    match s.chain[i]? with
    | none => .panic
    | some v =>
      match resolveBegin s v.begin, resolveBegin s nv.begin with
      | some eb, some nb =>
        match mvcc_versions.insert_scan eb nb (coreField v.begin) (coreField nv.begin) |>.match with
        | .ok .Next => insertWalk s nv i
        | .ok .InsertAfter => .go (s.chain.insertIdx (i + 1) nv)
        | .ok .Replace => .go (s.chain.set i nv)
        | _ => .panic
      | _, _ => .panic

/-- `insert_row_version`: under the write lock of the chain, the transaction
inserts a version that it created, and the key goes in its write set. The
insert checks no conflict. -/
leaf insertVer (rust := "core/mvcc/database/mod.rs:5756-5815")
    (s : Sys) (x : U64) : Out Sys :=
  let nv : Ver := ⟨s.nextVid, some (.tx x), none⟩
  match insertWalk s nv s.chain.length with
  | .go c =>
    .go ({ (s.modTx x fun t => { t with wrote := true }) with
      chain := c, nextVid := s.nextVid + 1 })
  | .block => .block
  | .panic => .panic

/-- Prepare: under the clock lock, the transaction takes the clock as its end
timestamp and stores `Preparing`. The assertion panics when the end timestamp is
not above the begin timestamp. -/
leaf prepareTx (rust := "core/mvcc/database/mod.rs:3401-3468")
    (s : Sys) (x : U64) (next : U64) : Out Sys :=
  if s.clock ≤ (s.tx x).begin then .panic
  else .go ({ (s.modTx x fun t => { t with endTs := some s.clock, state := .Preparing s.clock })
    with clock := next }.setPc x (if (s.tx x).wrote then .prepared else .waitDeps))

/-- `rewrite_txid_to_timestamp` on one field. -/
leaf rewriteField (rust := "core/mvcc/database/mod.rs:11254-11265")
    (x e : U64) (f : Option Mvcc.Field) : Out (Option Mvcc.Field) :=
  match mvcc_versions.rewrite_field x e (coreField f) |>.match with
  | .ok g => .go (shellField g)
  | _ => .panic

/-- The rewrite of each version of the chain. -/
leaf rewriteChain (rust := "core/mvcc/database/mod.rs:3334-3337")
    (x e : U64) : List Ver → Out (List Ver)
  | [] => .go []
  | v :: vs =>
    match rewriteField x e v.begin, rewriteField x e v.end, rewriteChain x e vs with
    | .go b, .go en, .go vs' => .go (⟨v.id, b, en⟩ :: vs')
    | _, _, _ => .panic

/-- `rollback_version_chain`: each version keeps or loses its end field, and
stays or leaves the chain, as `rollback_action` decides. No version of the
model is in the B-tree. -/
leaf rollbackChain (rust := "core/mvcc/database/mod.rs:7436-7448" "core/mvcc/database/mod.rs:10928")
    (x : U64) : List Ver → Out (List Ver)
  | [] => .go []
  | v :: vs =>
    match (mvcc_versions.rollback_action x (coreField v.begin) (coreField v.end) false).match,
      rollbackChain x vs with
    | .ok a, .go vs' =>
      .go (if a.keep then (if a.clear_end then { v with «end» := none } else v) :: vs' else vs')
    | _, _ => .panic

/-- `remove_tx`: a committed transaction with writes puts its state in the
cache, and then the transaction leaves the map. -/
leaf removeTx (rust := "core/mvcc/database/mod.rs:6962" "protocols/src/mvcc_txn.rs:535-575")
    (s : Sys) (x : U64) : Sys :=
  let fin := match (s.tx x).state with
    | .Committed c => if (s.tx x).wrote then Function.update s.fin x (some (.Committed c)) else s.fin
    | _ => s.fin
  { s with fin := fin, live := Function.update s.live x false, pc := Function.update s.pc x .gone }

/-! ## One effect of a scan -/

/-- The committer that the conflict check gives to the core. -/
def committer (s : Sys) (x : U64) : mvcc_versions.Committer :=
  ⟨x, (s.tx x).begin, ((s.tx x).endTs.getD 0#u64)⟩

/-- One effect of the transaction `x` at a scan or at the end of a commit or a
rollback. It gives the next system, waits for the lock, or panics. -/
@[rust "core/mvcc/database/mod.rs:6107-6150" "core/mvcc/database/mod.rs:6035-6058"
  "core/mvcc/database/mod.rs:11126-11150" "core/mvcc/database/mod.rs:2424-2442"
  "core/mvcc/database/mod.rs:2516-2571" "core/mvcc/database/mod.rs:3315-3345"
  "core/mvcc/database/mod.rs:7331-7408"]
def tick (s : Sys) (x : U64) : Pc → Out Sys
  | .read 0 => .go ((s.note (.read x none (s.tx x).wrote)).setPc x .idle)
  | .read (i + 1) => match s.chain[i]? with
    | none => .panic
    | some v => match beginVisible s x v with
      | .go (s', true) => .go (s'.setPc x (.readEnd i))
      | .go (s', false) => .go (s'.setPc x (.read i))
      | .block => .block
      | .panic => .panic
  | .readEnd i => match s.chain[i]? with
    | none => .panic
    | some v => match endVisible s x v with
      | .go (s', true) => .go ((s'.note (.read x (some v.id) (s.tx x).wrote)).setPc x .idle)
      | .go (s', false) => .go (s'.setPc x (.read i))
      | .block => .block
      | .panic => .panic
  | .delBegin 0 => .go (s.setPc x .idle)
  | .delBegin (i + 1) => match s.chain[i]? with
    | none => .panic
    | some v => match beginVisible s x v with
      | .go (s', true) => .go (s'.setPc x (.delEnd i))
      | .go (s', false) => .go (s'.setPc x (.delDecide i false))
      | .block => .block
      | .panic => .panic
  | .delEnd i => match s.chain[i]? with
    | none => .panic
    | some v => match endVisible s x v with
      | .go (s', b) => .go (s'.setPc x (.delDecide i b))
      | .block => .block
      | .panic => .panic
  | .delDecide i vis => match s.chain[i]? with
    | none => .panic
    | some v =>
      let unset := v.begin.isNone
      let cf : Result Bool := do
        let b ← mvcc_versions.delete_checks_conflict vis unset
        if b then Mvcc.conflict s.table (s.reader x) v.rv else Result.ok false
      match cf.match with
      | .ok c => match mvcc_versions.delete_step vis unset c |>.match with
        | .ok .Conflict => .go (s.setPc x .idle)
        | .ok .Mark =>
          .go (({ s with chain := s.chain.set i { v with «end» := some (.tx x) } }.modTx x
            fun t => { t with wrote := true }).setPc x .idle)
        | .ok .Next => .go (s.setPc x (.delBegin i))
        | _ => .panic
      | _ => .panic
  | .prepared => .go (s.setPc x (.chk s.chain.length))
  | .chk 0 => .go (s.setPc x .waitDeps)
  | .chk (i + 1) => match s.chain[i]? with
    | none => .panic
    | some v =>
      match mvcc_versions.check_end (committer s x) (commitMark s x v.end) v.begin.isNone |>.match with
      | .ok .Conflict => .go ((s.note (.conflict x)).setPc x .idle)
      | .ok .Skip => .go (s.setPc x (.chk i))
      | .ok (.SkipWithDependency a) =>
        .go ({ s with deps := Function.update s.deps x (Function.update (s.deps x) a true) }.setPc
          x (.chk i))
      | .ok .CheckBegin => .go (s.setPc x (.chkBegin i))
      | _ => .panic
  | .chkBegin i => match s.chain[i]? with
    | none => .panic
    | some v =>
      match mvcc_versions.check_begin (committer s x) (commitMark s x v.begin) |>.match with
      | .ok .Conflict => .go ((s.note (.conflict x)).setPc x .idle)
      | .ok .Ok => .go (s.setPc x (.chk i))
      | _ => .panic
  | .rewrite => match (s.tx x).state with
    | .Committed e => match rewriteChain x e s.chain with
      | .go c => .go ({ s with chain := c }.setPc x .finishing)
      | _ => .panic
    | _ => .panic
  | .rbChain => match rollbackChain x s.chain with
    | .go c => .go ({ s with chain := c }.setPc x .terminate)
    | _ => .panic
  | .terminate => .go ((s.modTx x fun t => { t with state := .Terminated }).setPc x .finishing)
  | .finishing => .go (removeTx s x)
  | _ => .block

/-- The lock that an effect at `p` takes: the read lock for the conflict check,
the write lock for the rewrite and the rollback of the chain. -/
def lockOk (s : Sys) : Pc → Prop
  | .prepared => noWriter s
  | .rewrite | .rbChain => lockFree s
  | _ => True

/-! ## Steps -/

/-- One step of the transaction `x`. Each `= ok` premise inside a leaf is a call
of an extracted core function. -/
@[rust "core/mvcc/database/mod.rs:3596-3635" "core/mvcc/database/mod.rs:3906-3933"
  "core/mvcc/database/mod.rs:3638-3656" "core/mvcc/database/mod.rs:5835-5880"]
inductive Step (ids : List U64) : Sys → Sys → Prop where
  /-- A transaction with an ID of `ids` begins. -/
  | begin (s : Sys) (x next : U64) :
      x ∈ ids → s.pc x = .init → s.clock.val + 1 = next.val → Step ids s (beginTx s x next)
  /-- A `begin_tx` takes a timestamp and stops. -/
  | skip (s : Sys) (next : U64) :
      s.clock.val + 1 = next.val → Step ids s (skipTs s next)
  /-- A statement reads the key: the scan takes the read lock. -/
  | readStart (s : Sys) (x : U64) :
      s.pc x = .idle → (s.tx x).state = .Active → noWriter s →
      Step ids s (s.setPc x (.read s.chain.length))
  /-- A statement deletes the key: the scan takes the write lock. An update is a
  delete and then an insert, with no lock between them. -/
  | delStart (s : Sys) (x : U64) :
      s.pc x = .idle → (s.tx x).state = .Active → lockFree s →
      Step ids s (s.setPc x (.delBegin s.chain.length))
  /-- A statement inserts a version under the write lock. Before the insert,
  `NotExists` (core/vdbe/execute.rs:13705) refuses a key that the transaction
  sees, so a transaction does not insert over a version that it inserted and
  did not delete. -/
  | insert (s s' : Sys) (x : U64) :
      s.pc x = .idle → (s.tx x).state = .Active → lockFree s →
      (∀ v ∈ s.chain, v.begin = some (.tx x) → v.end ≠ none) → insertVer s x = .go s' →
      Step ids s s'
  | insertPanic (s : Sys) (x : U64) :
      s.pc x = .idle → (s.tx x).state = .Active → lockFree s →
      (∀ v ∈ s.chain, v.begin = some (.tx x) → v.end ≠ none) → insertVer s x = .panic →
      Step ids s (s.setPc x .panicked)
  /-- Prepare. -/
  | prepare (s s' : Sys) (x next : U64) :
      s.pc x = .idle → (s.tx x).state = .Active → s.clock.val + 1 = next.val →
      prepareTx s x next = .go s' → Step ids s s'
  | preparePanic (s : Sys) (x next : U64) :
      s.pc x = .idle → (s.tx x).state = .Active → s.clock.val + 1 = next.val →
      prepareTx s x next = .panic → Step ids s (s.setPc x .panicked)
  /-- The wait gives `Proceed`: each dependency committed. The commit stores
  `Committed`. A writer then rewrites the chain; a reader removes itself. -/
  | commit (s : Sys) (x e : U64) :
      s.pc x = .waitDeps → (s.tx x).state = .Preparing e →
      (∀ a, s.deps x a = true → ∃ c, (s.tx a).state = .Committed c) →
      Step ids s ((s.modTx x fun t => { t with state := .Committed e }).setPc x
        (if (s.tx x).wrote then .rewrite else .finishing))
  /-- A rollback of an idle transaction, or of a commit that found a conflict
  or waits. The drain stores `Aborted`. -/
  | rollback (s : Sys) (x : U64) :
      (s.pc x = .idle ∨ s.pc x = .waitDeps) →
      (s.tx x).state ≠ .Terminated → (∀ c, (s.tx x).state ≠ .Committed c) →
      Step ids s ((s.modTx x fun t => { t with state := .Aborted }).setPc x
        (if (s.tx x).wrote then .rbChain else .terminate))
  /-- One effect of a scan, or of the end of a commit or a rollback. -/
  | tick (s s' : Sys) (x : U64) :
      lockOk s (s.pc x) → tick s x (s.pc x) = .go s' → Step ids s s'
  | tickPanic (s : Sys) (x : U64) :
      lockOk s (s.pc x) → tick s x (s.pc x) = .panic → Step ids s (s.setPc x .panicked)

/-- The states that the system reaches from `Sys.init`. -/
def Reach (ids : List U64) (s : Sys) : Prop := Relation.ReflTransGen (Step ids) Sys.init s

end TursoProtocols.MvccSys
