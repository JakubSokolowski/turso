import TursoProtocols.Trusted.MvccDurModel

/-! # The properties of the MVCC locks and of the MVCC durability

`MvccCheck.lean` fails the build unless each `Prop` definition in the namespace
`TursoProtocols.MvccDurProps` has a proof that uses only `propext`,
`Classical.choice` and `Quot.sound`. -/

open Aeneas Aeneas.Std Result
open turso_protocols TursoProtocols.MvccDur

namespace TursoProtocols.MvccDurProps

/-- At most one transaction holds `pager_commit_lock`. -/
property commit_lock_mutex (ids : List U64) (W : U64 → Nat → Option Nat) (syncMode : Bool)
    (s : Sys) (x y : U64)
  requires
    Reach ids W syncMode s
    holdsCommit (s.pc x) = true
    holdsCommit (s.pc y) = true
  ensures
    x = y

/-- While the checkpoint holds `blocking_checkpoint_lock`, no transaction holds
its read lock. -/
property checkpoint_excludes_transactions (ids : List U64) (W : U64 → Nat → Option Nat)
    (syncMode : Bool) (s : Sys) (x : U64)
  requires
    ids.length < 2 ^ 31
    Reach ids W syncMode s
    s.ck ≠ .idle
  ensures
    holdsRead (s.pc x) = false

/-- After a crash, the recovery gives the state of the checkpointed
transactions and of the transactions whose records the crash left in the
log. For each key, the newest of these transactions that wrote the key gives
its value. -/
property recovery_state (ids : List U64) (W : U64 → Nat → Option Nat) (syncMode : Bool)
    (s : Sys) (surv : List Rec) (k : Nat)
  requires
    ids.length < 2 ^ 31
    Reach ids W syncMode s
    Survivor s surv
  ensures
    recovered W s surv k = (image W (s.ckpt ++ surv) k).map Prod.snd

/-- A crash loses no synced record and no checkpointed record. -/
property synced_not_lost (ids : List U64) (W : U64 → Nat → Option Nat) (syncMode : Bool)
    (s : Sys) (surv : List Rec) (r : Rec)
  requires
    Reach ids W syncMode s
    Survivor s surv
    r ∈ s.log.take s.durable ∨ r ∈ s.ckpt
  ensures
    r ∈ s.ckpt ∨ r ∈ surv

/-- With `log_sync_required`, a crash after the commit gave back the commit
lock does not lose the commit. -/
property commit_survives (ids : List U64) (W : U64 → Nat → Option Nat) (s : Sys)
    (surv : List Rec) (x e : U64)
  requires
    ids.length < 2 ^ 31
    Reach ids W true s
    s.pc x = .logged e ∨ s.pc x = .committed e ∨ s.pc x = .done e
    Survivor s surv
  ensures
    (x, e) ∈ s.ckpt ∨ (x, e) ∈ surv

/-- A reachable state where a checkpoint truncated the log, a transaction
committed after it, and a crash leaves both in the recovered state. -/
property nonvacuous_recovery
  ensures
    ∃ s surv, Reach [1#u64, 2#u64] (fun _ _ => some 0) true s ∧ Survivor s surv ∧
      (∃ e, (1#u64, e) ∈ s.ckpt) ∧ (∃ e, (2#u64, e) ∈ surv) ∧
      ∃ k v, recovered (fun _ _ => some 0) s surv k = some v

/-- A reachable state where an exclusive transaction holds the commit lock
while another transaction holds the read lock. -/
property nonvacuous_locks
  ensures
    ∃ s, Reach [1#u64, 2#u64] (fun _ _ => some 0) false s ∧
      holdsCommit (s.pc 1#u64) = true ∧ holdsRead (s.pc 2#u64) = true

end TursoProtocols.MvccDurProps
