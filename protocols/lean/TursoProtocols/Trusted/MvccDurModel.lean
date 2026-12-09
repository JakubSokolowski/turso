import TursoProtocols.Extracted.Funs
import TursoProtocols.Trusted.Dsl
import Mathlib.Logic.Relation

/-! # The locks and the durability of MVCC

The cores of `protocols/src/rw_lock.rs` and `protocols/src/mvcc_durability.rs`
decide. The shell in `core/mvcc/database/mod.rs`,
`core/mvcc/database/checkpoint.rs` and
`core/mvcc/persistent_storage/logical_log.rs` runs their effects on the two
lock words, the clock, the logical log, the database file and the metadata
table. This file models that memory and how one effect changes it.

The system is a set of transactions with the IDs `ids` and one checkpoint
actor. A transaction with the ID `x` writes the value `W x k` to the key `k`,
or does not write `k` when `W x k = none`. `syncMode` is true when the commit
must sync the log before it ends (`log_sync_required`). In one `Step`, the
scheduler picks one actor and runs one effect. The step is atomic.

## Abstractions

- The model has only the blocking checkpoint: the default mode, without
  `experimental_mvcc_passive_checkpoint`. Each transaction holds the read lock
  of `blocking_checkpoint_lock` from its begin to its end
  (core/mvcc/database/mod.rs:6948, 7011), and the checkpoint takes the write
  lock before it takes the snapshot (core/mvcc/database/checkpoint.rs:2494-2504).
- Group commit: a leader writes the records of other transactions and does one
  sync for all of them. The model lets each transaction append its own record.
  A record goes to the log while its transaction holds the commit lock, and
  the leader also holds the commit lock, so the order of the records is an
  order that the model can reach.
- A begin that takes the read lock and then fails to take the commit lock gives
  both locks back and changes no other state. The model does the begin of an
  exclusive transaction in one step that takes both locks.
- The checkpoint writes the B-tree and the metadata table in one pager
  transaction (core/mvcc/database/checkpoint.rs:2394-2446) and syncs the
  database file before it truncates the log. The model makes this one atomic
  step that is durable at once. The WAL model (`Trusted/Props.lean`) proves
  the durability of a WAL commit.
- The truncate of the log is not synced (core/mvcc/persistent_storage/logical_log.rs:1096-1204).
  After a crash the file can hold the log of before the truncate. `olds` keeps
  each such log until the next sync, and a crash can leave any prefix of one of
  them. A crash can also leave any prefix of the current log that holds the
  synced part. The CRC chain and the new salt of each truncate make the
  recovery stop at the end of one of these
  (core/mvcc/persistent_storage/logical_log.rs:1983).
- The B-tree holds, for each key, the value of the newest checkpointed
  transaction that wrote it. A replayed record replaces the B-tree value, and
  between two replayed records of one key the newer commit timestamp wins.

## Not modeled

- `experimental_mvcc_passive_checkpoint`, where writers do not take the read
  lock and the clamp of the snapshot to the oldest `Preparing` timestamp is
  needed. `checkpoint_snapshot_ts` is still the core of the model.
- Rows, versions, conflicts and visibility: `MvccSysModel.lean` models them.
- `upgrade` and `downgrade` of the lock, and the auto-checkpoint after a commit.
- Errors of the I/O, a rollback after the append, and the abandoned commit paths.
- Memory orderings: the model is sequentially consistent. -/

open Aeneas Aeneas.Std Result
open turso_protocols

namespace TursoProtocols.MvccDur

/-- A record of the logical log: the transaction ID and its commit
timestamp. A frame holds only the timestamp; the ID is ghost. -/
abbrev Rec := U64 × U64

/-- Where a transaction is. `excl` is true for an exclusive transaction, which
holds the commit lock from its begin. `e` is the commit timestamp. -/
inductive TPc where
  | init
  /-- The transaction holds the read lock and runs statements. -/
  | active (excl : Bool)
  /-- The transaction stored `Preparing e`. -/
  | preparing (excl : Bool) (e : U64)
  /-- The transaction holds the commit lock. -/
  | locked (e : U64)
  /-- The record of the transaction is in the log. -/
  | appended (e : U64)
  /-- The transaction gave back the commit lock. -/
  | logged (e : U64)
  /-- The transaction stored `Committed e`. -/
  | committed (e : U64)
  /-- The transaction gave back the read lock. -/
  | done (e : U64)
  | aborted

/-- Where the checkpoint is. `trunc` is true in the TRUNCATE mode, `snap` is
the snapshot timestamp. -/
inductive CkPc where
  | idle
  | locked (trunc : Bool) (snap : U64)
  | written (trunc : Bool)
  | truncated

/-- The system. `clock`, `lastCommitted` (`last_committed_tx_ts`), `cmLock`
(`pager_commit_lock`) and `ckLock` (`blocking_checkpoint_lock`) are the shared
memory. `log` is the logical log file, `durable` the length of its synced
prefix, and `maxAppended` is `max_appended_commit_ts`. `ckpt` holds the records
of the transactions in the database file, and `metaTs` is `persistent_tx_ts_max`.
`olds` and the transaction IDs in the records are ghost. -/
@[rust "core/mvcc/clock.rs:88-90" "core/mvcc/persistent_storage/logical_log.rs:621" "core/mvcc/database/mod.rs:4809" "core/mvcc/database/mod.rs:4844"]
structure Sys where
  clock : U64
  lastCommitted : U64
  cmLock : U64
  ckLock : U64
  pc : U64 → TPc
  ck : CkPc
  log : List Rec
  durable : Nat
  maxAppended : U64
  olds : List (List Rec)
  ckpt : List Rec
  metaTs : U64

def Sys.init : Sys :=
  ⟨0#u64, 0#u64, 0#u64, 0#u64, fun _ => .init, .idle, [], 0, 0#u64, [], [], 0#u64⟩

def Sys.setPc (s : Sys) (x : U64) (p : TPc) : Sys := { s with pc := Function.update s.pc x p }

/-- The places that hold the commit lock. -/
def holdsCommit : TPc → Bool
  | .active true | .preparing true _ | .locked _ | .appended _ => true
  | _ => false

/-- The places that hold the read lock of the checkpoint lock. -/
def holdsRead : TPc → Bool
  | .active _ | .preparing _ _ | .locked _ | .appended _ | .logged _ | .committed _ => true
  | _ => false

/-- The places where the state of the transaction is `Preparing e`. -/
def preparingAt : TPc → Option U64
  | .preparing _ e | .locked e | .appended e | .logged e => some e
  | _ => none

/-- `f` is the minimum of the `Preparing` timestamps, or `u64::MAX` when no
transaction prepares: the scan of `checkpoint_snapshot_ts`, under the clock
lock. -/
@[rust "core/mvcc/database/mod.rs:8247-8263"]
def floorOf (ids : List U64) (s : Sys) (f : U64) : Prop :=
  (∀ x ∈ ids, ∀ e, preparingAt (s.pc x) = some e → f ≤ e) ∧
  (f.val = U64.max ∨ ∃ x ∈ ids, preparingAt (s.pc x) = some f)

/-! ## Leaves -/

/-- The begin of a transaction: it takes the read lock of the checkpoint
lock. An exclusive transaction also takes the commit lock. Under the clock
lock, it takes the clock as its begin timestamp. So each commit timestamp is
above 0, the initial `persistent_tx_ts_max`. -/
leaf beginTx (rust := "core/mvcc/database/mod.rs:6964-6967" "core/mvcc/database/mod.rs:6995-7024"
    "core/mvcc/database/mod.rs:6718-6724" "core/mvcc/database/mod.rs:6832-6850" "core/mvcc/clock.rs:101-107")
    (s : Sys) (x : U64) (excl : Bool) (next ck cm : U64) : Sys :=
  { s.setPc x (.active excl) with clock := next, ckLock := ck, cmLock := cm }

/-- Prepare: under the clock lock, the transaction takes the clock as its
commit timestamp and stores `Preparing`. -/
leaf prepareTx (rust := "core/mvcc/database/mod.rs:3446-3450" "core/mvcc/database/mod.rs:3508-3510")
    (s : Sys) (x : U64) (excl : Bool) (next : U64) : Sys :=
  { s.setPc x (.preparing excl s.clock) with clock := next }

/-- The commit takes the commit lock. An exclusive transaction holds it. -/
leaf lockCommit (rust := "core/mvcc/database/mod.rs:3757-3769")
    (s : Sys) (x e cm : U64) : Sys :=
  { s.setPc x (.locked e) with cmLock := cm }

/-- The commit writes its record at the end of the log. -/
leaf appendRec (rust := "core/mvcc/database/mod.rs:3834-3839"
    "core/mvcc/persistent_storage/logical_log.rs:719-720")
    (s : Sys) (x e : U64) : Sys :=
  { s.setPc x (.appended e) with
    log := s.log ++ [(x, e)]
    maxAppended := if s.maxAppended.val < e.val then e else s.maxAppended }

/-- A sync of the log file. It also makes each truncate durable. -/
leaf syncLog (rust := "core/mvcc/database/mod.rs:3895-3903")
    (s : Sys) : Sys :=
  { s with durable := s.log.length, olds := [] }

/-- `unlock_commit_lock_if_held` after the log write. -/
leaf unlockCommit (rust := "core/mvcc/database/mod.rs:3909-3916" "core/mvcc/database/mod.rs:7770-7776")
    (s : Sys) (x e cm : U64) : Sys :=
  { s.setPc x (.logged e) with cmLock := cm }

/-- The end of the commit stores `Committed` and raises
`last_committed_tx_ts`. -/
leaf commitEnd (rust := "core/mvcc/database/mod.rs:3982-3984" "core/mvcc/database/mod.rs:7649-7664")
    (s : Sys) (x e : U64) : Sys :=
  { s.setPc x (.committed e) with
    lastCommitted := if s.lastCommitted.val < e.val then e else s.lastCommitted }

/-- The transaction gives back the read lock of the checkpoint lock. -/
leaf finishTx (rust := "core/mvcc/database/mod.rs:7121-7124")
    (s : Sys) (x e ck : U64) : Sys :=
  { s.setPc x (.done e) with ckLock := ck }

/-- A rollback before the log write. It gives back the commit lock that an
exclusive transaction holds and the read lock. -/
leaf abortTx (rust := "core/mvcc/database/mod.rs:7455-7459" "core/mvcc/database/mod.rs:7512-7512" "core/mvcc/database/mod.rs:7724-7727")
    (s : Sys) (x ck cm : U64) : Sys :=
  { s.setPc x .aborted with ckLock := ck, cmLock := cm }

/-- The checkpoint takes the write lock, and then the snapshot under the clock
lock. -/
leaf ckStart (rust := "core/mvcc/database/checkpoint.rs:2500-2510" "core/mvcc/database/mod.rs:8247-8263")
    (s : Sys) (trunc : Bool) (snap ck : U64) : Sys :=
  { s with ck := .locked trunc snap, ckLock := ck }

/-- The records of the committed transactions at or below the snapshot. -/
def collect (ids : List U64) (s : Sys) (snap : U64) : List Rec :=
  ids.filterMap fun x => match s.pc x with
    | .done e => if e.val ≤ snap.val then some (x, e) else none
    | _ => none

/-- The checkpoint writes the rows of the snapshot to the database file, and
`persistent_tx_ts_max := max(old, snapshot)` in the same pager transaction. -/
leaf ckWrite (rust := "core/mvcc/database/checkpoint.rs:2394-2446" "core/mvcc/database/checkpoint.rs:2622-2623")
    (ids : List U64) (s : Sys) (trunc : Bool) (snap : U64) : Sys :=
  { s with
    ck := .written trunc
    ckpt := s.ckpt ++ collect ids s snap
    metaTs := if s.metaTs.val < snap.val then snap else s.metaTs }

/-- The truncate of the log, when the core allows it. The boundary is
`u64::MAX` in the TRUNCATE mode and `persistent_tx_ts_max` otherwise. -/
leaf ckTrunc (rust := "core/mvcc/database/checkpoint.rs:1843-1858"
    "core/mvcc/persistent_storage/logical_log.rs:1116-1136" "core/mvcc/persistent_storage/logical_log.rs:1205-1209")
    (s : Sys) (ok : Bool) : Sys :=
  if ok then
    { s with ck := .truncated, olds := s.log :: s.olds, log := [], durable := 0, maxAppended := 0#u64 }
  else { s with ck := .truncated }

/-- The checkpoint gives back the write lock. -/
leaf ckEnd (rust := "core/mvcc/database/checkpoint.rs:1049-1054")
    (s : Sys) (ck : U64) : Sys :=
  { s with ck := .idle, ckLock := ck }

/-! ## Crash and recovery -/

/-- The log files that a crash can leave. -/
def Survivor (s : Sys) (surv : List Rec) : Prop :=
  (∃ n, s.durable ≤ n ∧ n ≤ s.log.length ∧ surv = s.log.take n) ∨
  (∃ old ∈ s.olds, ∃ n, surv = old.take n)

/-- Put the write of the record `r` on the key `k` into `acc` when it is newer
than the value that `acc` holds. -/
def merge (W : U64 → Nat → Option Nat) (acc : Nat → Option (U64 × Nat)) (r : Rec) :
    Nat → Option (U64 × Nat) := fun k =>
  match W r.1 k with
  | none => acc k
  | some v => match acc k with
    | some (e', v') => if r.2.val ≤ e'.val then some (e', v') else some (r.2, v)
    | none => some (r.2, v)

/-- For each key, the commit timestamp and the value of the newest record of
`rs` that wrote the key. -/
def image (W : U64 → Nat → Option Nat) (rs : List Rec) : Nat → Option (U64 × Nat) :=
  rs.foldl (merge W) fun _ => none

/-- A result of a core as a bool: a failure is false. -/
def okTrue (r : Result Bool) : Bool :=
  match r.match with
  | .ok b => b
  | _ => false

/-- The recovery: it replays each record that the core accepts, in the order of
the log. A replayed value replaces the value of the B-tree. -/
leaf recovered (rust := "core/mvcc/database/mod.rs:9821-9825" "core/mvcc/database/mod.rs:10188-10196")
    (W : U64 → Nat → Option Nat) (s : Sys) (surv : List Rec) : Nat → Option Nat := fun k =>
  let replay := image W (surv.filter fun r => okTrue (mvcc_durability.replay_frame r.2 s.metaTs))
  match replay k with
  | some (_, v) => some v
  | none => (image W s.ckpt k).map Prod.snd

/-! ## Steps -/

inductive Step (ids : List U64) (W : U64 → Nat → Option Nat) (syncMode : Bool) :
    Sys → Sys → Prop where
  | begin (s : Sys) (x next ck : U64) :
      x ∈ ids → s.pc x = .init → s.clock.val + 1 = next.val →
      rw_lock.try_read s.ckLock = ok (some ck) →
      Step ids W syncMode s (beginTx s x false next ck s.cmLock)
  | beginExcl (s : Sys) (x next ck cm : U64) :
      x ∈ ids → s.pc x = .init → s.clock.val + 1 = next.val →
      rw_lock.try_read s.ckLock = ok (some ck) → rw_lock.try_write s.cmLock = ok (some cm) →
      Step ids W syncMode s (beginTx s x true next ck cm)
  | prepare (s : Sys) (x next : U64) (excl : Bool) :
      s.pc x = .active excl → s.clock.val + 1 = next.val →
      Step ids W syncMode s (prepareTx s x excl next)
  | lock (s : Sys) (x e cm : U64) :
      s.pc x = .preparing false e → rw_lock.try_write s.cmLock = ok (some cm) →
      Step ids W syncMode s (lockCommit s x e cm)
  | lockExcl (s : Sys) (x e : U64) :
      s.pc x = .preparing true e → Step ids W syncMode s (lockCommit s x e s.cmLock)
  | append (s : Sys) (x e : U64) :
      s.pc x = .locked e → Step ids W syncMode s (appendRec s x e)
  | sync (s : Sys) : Step ids W syncMode s (syncLog s)
  | unlock (s : Sys) (x e cm : U64) :
      s.pc x = .appended e → (syncMode = true → (x, e) ∈ s.log.take s.durable) →
      rw_lock.unlock s.cmLock = ok cm → Step ids W syncMode s (unlockCommit s x e cm)
  | commit (s : Sys) (x e : U64) :
      s.pc x = .logged e → Step ids W syncMode s (commitEnd s x e)
  | finish (s : Sys) (x e ck : U64) :
      s.pc x = .committed e → rw_lock.unlock s.ckLock = ok ck →
      Step ids W syncMode s (finishTx s x e ck)
  | abort (s : Sys) (x ck : U64) :
      (s.pc x = .active false ∨ ∃ e, s.pc x = .preparing false e) →
      rw_lock.unlock s.ckLock = ok ck → Step ids W syncMode s (abortTx s x ck s.cmLock)
  | abortExcl (s : Sys) (x ck cm : U64) :
      (s.pc x = .active true ∨ ∃ e, s.pc x = .preparing true e) →
      rw_lock.unlock s.cmLock = ok cm → rw_lock.unlock s.ckLock = ok ck →
      Step ids W syncMode s (abortTx s x ck cm)
  | ckStart (s : Sys) (trunc : Bool) (f snap ck : U64) :
      s.ck = .idle → rw_lock.try_write s.ckLock = ok (some ck) → floorOf ids s f →
      mvcc_durability.checkpoint_snapshot_ts s.lastCommitted f = ok snap →
      Step ids W syncMode s (ckStart s trunc snap ck)
  | ckWrite (s : Sys) (trunc : Bool) (snap : U64) :
      s.ck = .locked trunc snap → Step ids W syncMode s (ckWrite ids s trunc snap)
  | ckTrunc (s : Sys) (trunc ok' : Bool) :
      s.ck = .written trunc →
      mvcc_durability.log_truncate_ok s.maxAppended
        (if trunc then core.num.U64.MAX else s.metaTs) = ok ok' →
      Step ids W syncMode s (ckTrunc s ok')
  | ckEnd (s : Sys) (ck : U64) :
      s.ck = .truncated → rw_lock.unlock s.ckLock = ok ck → Step ids W syncMode s (ckEnd s ck)

/-- The states that the system reaches from `Sys.init`. -/
def Reach (ids : List U64) (W : U64 → Nat → Option Nat) (syncMode : Bool) (s : Sys) : Prop :=
  Relation.ReflTransGen (Step ids W syncMode) Sys.init s

end TursoProtocols.MvccDur
