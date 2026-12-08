import TursoProtocols.Extracted.Funs
import TursoProtocols.Trusted.Dsl
import Mathlib.Logic.Relation

/-! # The MVCC commit dependency shell

The cores of `protocols/src/mvcc_txn.rs` decide: `register_dependency`,
`WaitCore`, `DrainCore` and `RemoveCore`. The shell in
`core/mvcc/database/mod.rs` runs their effects on the shared memory of the
transactions. This file models only that memory and how one effect changes it.
Each decision and the order of the effects come from the extracted cores.

The system is a set of transactions with the IDs `ids`. In one `Step`, the
scheduler picks one transaction and runs one effect of the core that it runs,
or starts a core where the shell starts it. The step is atomic.

## Not modeled

- Memory orderings. The model is sequentially consistent; the shell uses
  `Acquire`, `Release` and `AcqRel`.
- The row versions, the commit lock and the checkpoint lock. The flags that the
  shell reads from them (`holds_blocking_checkpoint_read`, the write set) are
  free choices of the step.
- The read-only commit fast path (core/mvcc/database/mod.rs:3620-3632) and the
  abandoned commit paths (core/mvcc/database/mod.rs:2285-2307,
  core/mvcc/database/mod.rs:7516-7545). Each commit drains its dependents.
- The assertion that a rolled back transaction is not in its own dependent set
  (core/mvcc/database/mod.rs:7614-7620).
- Liveness: the properties say what cannot happen. -/

open Aeneas Aeneas.Std Result
open turso_protocols

namespace TursoProtocols.MvccTxn

abbrev TxState := mvcc_visibility.TxState

/-- The shared memory of one transaction: its state, the abort flag, the
counter of commit dependencies, the set of dependents and the lock of that
set. The entry reference keeps the memory alive after the transaction leaves
the map. -/
@[rust "core/mvcc/database/mod.rs:1306-1310" "core/mvcc/database/mod.rs:1342-1349"
  "core/mvcc/database/mod.rs:1374-1375"]
structure Cell where
  state : TxState
  abortNow : Bool
  counter : U64
  depSet : List U64
  locked : Bool

/-- The memory of a new transaction. -/
def Cell.empty : Cell := ⟨.Active, false, 0#u64, [], false⟩

/-- Where a transaction is. A core that runs keeps the effect that it emitted
last; the next step of the transaction runs that effect. -/
inductive Pc where
  /-- The transaction did not begin. -/
  | init
  /-- The transaction runs statements, or waits for its next commit attempt. -/
  | idle
  /-- `register_commit_dependency` found the entry of `a` in the map, or not. -/
  | lookup (a : U64) (found : Bool)
  | wait (c : mvcc_txn.WaitCore) (e : mvcc_txn.WaitEffect)
  /-- The wait gave `Proceed`; the commit continues. -/
  | ready
  /-- `t` is the list of dependents that the drain took, and `pos` is the
  position of the walk over `t`. -/
  | drain (c : mvcc_txn.DrainCore) (t : List U64) (pos : Nat) (e : mvcc_txn.DrainEffect)
  /-- The abort drain ended; the rollback stores `Terminated`. -/
  | terminate
  /-- The drain ended; the shell calls `remove_tx`. -/
  | finishing
  | remove (c : mvcc_txn.RemoveCore) (e : mvcc_txn.RemoveEffect)
  /-- `remove_tx` ended. -/
  | gone

/-- The ghost log of events, for the witnesses. -/
inductive Ev where
  | registered (b a : U64)
  | cascaded (b a : U64)
  | waited (b : U64) (o : mvcc_txn.WaitOutcome)

/-- The system. `cell`, `live` (the map `txs`) and `fin` (the cache
`finalized_tx_states`) are the shared memory. `regs`, `everAborted`,
`proceeded` and `log` are ghost history: `regs b a` when `b` registered on `a`
or saw that `a` aborted, `everAborted a` when `a` stored `Aborted`, and
`proceeded b a` when the wait of `b` gave `Proceed` while `regs b a`. -/
@[rust "core/mvcc/database/mod.rs:7094-7102"]
structure Sys where
  cell : U64 → Cell
  live : U64 → Bool
  fin : U64 → Option TxState
  pc : U64 → Pc
  regs : U64 → U64 → Bool
  everAborted : U64 → Bool
  proceeded : U64 → U64 → Bool
  log : List Ev

/-- All memory is empty, and no transaction began. -/
def Sys.init : Sys :=
  ⟨fun _ => Cell.empty, fun _ => false, fun _ => none, fun _ => .init,
    fun _ _ => false, fun _ => false, fun _ _ => false, []⟩

def Sys.setPc (s : Sys) (x : U64) (p : Pc) : Sys := { s with pc := Function.update s.pc x p }

def Sys.modCell (s : Sys) (x : U64) (f : Cell → Cell) : Sys :=
  { s with cell := Function.update s.cell x (f (s.cell x)) }

/-! ## Leaves: how one effect changes the memory -/

/-- `begin_tx` puts a new transaction in the map. -/
leaf beginTx (rust := "core/mvcc/database/mod.rs:1306-1375") (s : Sys) (x : U64) : Sys :=
  { s with live := Function.update s.live x true, pc := Function.update s.pc x .idle }

/-- Prepare stores `Preparing ts`. -/
leaf storeState (rust := "core/mvcc/database/mod.rs:3516" "core/mvcc/database/mod.rs:3971-3974"
    "core/mvcc/database/mod.rs:7447") (s : Sys) (x : U64) (st : TxState) : Sys :=
  s.modCell x fun c => { c with state := st }

/-- The value that the wait loads. -/
leaf waitInput (rust := "core/mvcc/database/mod.rs:11433-11438")
    (s : Sys) (x : U64) : mvcc_txn.WaitEffect → mvcc_txn.WaitInput
  | .LoadAbortNow => .AbortNow (s.cell x).abortNow
  | .LoadCounter => .Counter (s.cell x).counter

/-- The state that `register_commit_dependency` gives to the core: the state of
`a` when the lookup found `a`. -/
leaf depState (rust := "core/mvcc/database/mod.rs:11452-11457")
    (s : Sys) (a : U64) (found : Bool) : Option TxState :=
  if found then some (s.cell a).state else none

/-- The action of `register_commit_dependency`, under the lock of the set of
`a`. `Register` inserts `x` and adds 1 to the counter of `x` only when `x` is
new in the set. `Impossible` panics. -/
leaf applyDep (rust := "core/mvcc/database/mod.rs:11459-11495")
    (s : Sys) (x a : U64) : mvcc_txn.DepAction → Option Sys
  | .Resolved => some s
  | .Register =>
    if x ∈ (s.cell a).depSet then some s
    else some ((s.modCell a fun c => { c with depSet := c.depSet ++ [x] }).modCell x
      fun c => { c with counter := UScalar.wrapping_add c.counter 1#u64 })
  | .CascadeAbort => some (s.modCell x fun c => { c with abortNow := true })
  | .Impossible _ => none

/-- The walk over the taken dependents: index 0 starts the walk again, and each
effect takes the next dependent. -/
leaf walk (rust := "core/mvcc/database/mod.rs:7622" "core/mvcc/database/mod.rs:7626-7629"
    "core/mvcc/database/mod.rs:7646-7649") (pos : Nat) (idx : Usize) : Nat :=
  if idx.val = 0 then 0 else pos

/-- One effect of the drain. It gives the new memory, the input of the core,
the taken list and the next position of the walk. `l` is the order in which
the shell takes the set and `n` is its size. `none` is a blocked lock or a
failed `expect`. -/
leaf drainEffect (rust := "core/mvcc/database/mod.rs:7592-7660")
    (s : Sys) (x : U64) (t : List U64) (pos : Nat) (l : List U64) (n : Usize) :
    mvcc_txn.DrainEffect → Option (Sys × mvcc_txn.DrainInput × List U64 × Nat)
  | .LockDepSet =>
    if (s.cell x).locked then none
    else some (s.modCell x fun c => { c with locked := true }, .Ok, t, pos)
  | .TakeDependents => some (s.modCell x fun c => { c with depSet := [] }, .Taken n, l, pos)
  | .SetAbortNow idx =>
    let p := walk pos idx
    match t[p]? with
    | none => none
    | some b =>
      some (if s.live b then s.modCell b fun c => { c with abortNow := true } else s, .Ok, t, p + 1)
  | .StoreAborted => some (storeState s x .Aborted, .Ok, t, pos)
  | .UnlockDepSet => some (s.modCell x fun c => { c with locked := false }, .Ok, t, pos)
  | .ReleaseCommitLock => some (s, .Ok, t, pos)
  | .DecrementCounter idx =>
    let p := walk pos idx
    match t[p]? with
    | none => none
    | some b =>
      some (if s.live b then
          s.modCell b fun c => { c with counter := UScalar.wrapping_sub c.counter 1#u64 }
        else s, .Ok, t, p + 1)

/-- One effect of `remove_tx`. `b` is the flag that the shell reads from memory
outside the model, and `n` is the size of the set. `none` is a blocked lock. -/
leaf removeEffect (rust := "core/mvcc/database/mod.rs:7010-7091")
    (s : Sys) (x : U64) (b : Bool) (n : Usize) :
    mvcc_txn.RemoveEffect → Option (Sys × mvcc_txn.RemoveInput)
  | .RemoveSequenceAllocations => some (s, .Ok)
  | .LookupTx => some (s, .Flag (s.live x))
  | .LoadCheckpointRead => some (s, .Flag b)
  | .LoadState => some (s, .State (s.cell x).state)
  | .LoadHasWrites => some (s, .Flag b)
  | .InsertFinalized ts =>
    some ({ s with fin := Function.update s.fin x (some (.Committed ts)) }, .Ok)
  | .TakeDepSet =>
    if (s.cell x).locked then none
    else some (s.modCell x fun c => { c with depSet := [] }, .Taken n)
  | .RemoveTx => some ({ s with live := Function.update s.live x false }, .Ok)
  | .UnlockCheckpointRead => some (s, .Ok)

/-! ## Ghost history and the next place -/

/-- Notes a registration or a cascade abort of `x` on `a`. -/
def noteDep (s : Sys) (x a : U64) : mvcc_txn.DepAction → Sys
  | .Register =>
    { s with
      regs := Function.update s.regs x (Function.update (s.regs x) a true)
      log := s.log ++ [.registered x a] }
  | .CascadeAbort =>
    { s with
      regs := Function.update s.regs x (Function.update (s.regs x) a true)
      log := s.log ++ [.cascaded x a] }
  | _ => s

/-- Notes that `x` stored `Aborted`. -/
def noteAbort (s : Sys) (x : U64) : mvcc_txn.DrainEffect → Sys
  | .StoreAborted => { s with everAborted := Function.update s.everAborted x true }
  | _ => s

/-- The state after the wait of `x` gives the step `r`. On `Proceed` the commit
continues; on `Yield` and `Abort` the transaction is idle again, and can wait
again or roll back. -/
@[rust "core/mvcc/database/mod.rs:3678"]
def afterWait (s : Sys) (x : U64) (c : mvcc_txn.WaitCore) : mvcc_txn.WaitStep → Sys
  | .Emit e => s.setPc x (.wait c e)
  | .Done .Proceed =>
    { (s.setPc x .ready) with
      proceeded := Function.update s.proceeded x (fun a => s.proceeded x a || s.regs x a)
      log := s.log ++ [.waited x .Proceed] }
  | .Done o => { (s.setPc x .idle) with log := s.log ++ [.waited x o] }

/-- The next place after a drain step. At the end, the rollback stores
`Terminated` and the commit removes the transaction. `Impossible` panics. -/
@[rust "core/mvcc/database/mod.rs:7398" "core/mvcc/database/mod.rs:7584-7586"
  "core/mvcc/database/mod.rs:7605-7611"]
def drainNext (c : mvcc_txn.DrainCore) (t : List U64) (pos : Nat) : mvcc_txn.DrainStep → Option Pc
  | .Emit e => some (.drain c t pos e)
  | .Done => some (if c.aborted then .terminate else .finishing)
  | .Impossible _ => none

/-- The next place after a step of `remove_tx`. `Impossible` panics. -/
@[rust "core/mvcc/database/mod.rs:7078-7088"]
def removeNext (c : mvcc_txn.RemoveCore) : mvcc_txn.RemoveStep → Option Pc
  | .Emit e => some (.remove c e)
  | .Done => some .gone
  | .Impossible _ => none

/-! ## Steps -/

/-- One step of the transaction `x`. The cores are the extracted Rust: each
`= ok` premise is a call of a core function. -/
@[rust "core/mvcc/database/mod.rs:2566" "core/mvcc/database/mod.rs:3678"
  "core/mvcc/database/mod.rs:3997" "core/mvcc/database/mod.rs:7197-7200"
  "core/mvcc/database/mod.rs:7379-7456"]
inductive Step (ids : List U64) : Sys → Sys → Prop where
  /-- A transaction with an ID of `ids` begins. -/
  | begin (s : Sys) (x : U64) :
      x ∈ ids → s.pc x = .init → Step ids s (beginTx s x)
  /-- Prepare: an active transaction stores `Preparing ts`. -/
  | prepare (s : Sys) (x ts : U64) :
      s.pc x = .idle → (s.cell x).state = .Active →
      Step ids s (storeState s x (.Preparing ts))
  /-- `register_commit_dependency` looks `a` up in the map. -/
  | lookup (s : Sys) (x a : U64) :
      s.pc x = .idle → Step ids s (s.setPc x (.lookup a (s.live a)))
  /-- Under the lock of the set of `a`: read the state of `a`, decide, act and
  unlock. -/
  | register (s s' : Sys) (x a : U64) (found : Bool) (act : mvcc_txn.DepAction) :
      s.pc x = .lookup a found → (found = true → (s.cell a).locked = false) →
      mvcc_txn.register_dependency x a (depState s a found) = ok act →
      applyDep s x a act = some s' →
      Step ids s ((noteDep s' x a act).setPc x .idle)
  /-- The commit of a preparing transaction checks its dependencies. -/
  | waitStart (s : Sys) (x : U64) (c0 c : mvcc_txn.WaitCore) (e : mvcc_txn.WaitEffect) :
      s.pc x = .idle → (∃ ts, (s.cell x).state = .Preparing ts) →
      mvcc_txn.WaitCore.new = ok c0 → mvcc_txn.WaitCore.step c0 .Start = ok (.Emit e, c) →
      Step ids s (s.setPc x (.wait c e))
  | wait (s : Sys) (x : U64) (c c' : mvcc_txn.WaitCore) (e : mvcc_txn.WaitEffect)
      (r : mvcc_txn.WaitStep) :
      s.pc x = .wait c e → mvcc_txn.WaitCore.step c (waitInput s x e) = ok (r, c') →
      Step ids s (afterWait s x c' r)
  /-- CommitEnd stores `Committed ts` and then drains the dependents. -/
  | commit (s : Sys) (x ts : U64) (c0 c : mvcc_txn.DrainCore) (e : mvcc_txn.DrainEffect) :
      s.pc x = .ready → (∃ p, (s.cell x).state = .Preparing p) →
      mvcc_txn.DrainCore.commit = ok c0 → mvcc_txn.DrainCore.step c0 .Start = ok (.Emit e, c) →
      Step ids s ((storeState s x (.Committed ts)).setPc x (.drain c [] 0 e))
  /-- The rollback gives the state of the transaction to the abort drain. -/
  | rollback (s : Sys) (x : U64) (c0 c : mvcc_txn.DrainCore) (e : mvcc_txn.DrainEffect) :
      (s.pc x = .idle ∨ s.pc x = .ready) →
      mvcc_txn.DrainCore.abort (s.cell x).state = ok c0 →
      mvcc_txn.DrainCore.step c0 .Start = ok (.Emit e, c) →
      Step ids s (s.setPc x (.drain c [] 0 e))
  | drain (s s1 : Sys) (x : U64) (c c' : mvcc_txn.DrainCore) (t t' l : List U64) (pos pos' : Nat)
      (e : mvcc_txn.DrainEffect) (n : Usize) (inp : mvcc_txn.DrainInput)
      (r : mvcc_txn.DrainStep) (p : Pc) :
      s.pc x = .drain c t pos e → l.Perm (s.cell x).depSet → n.val = l.length →
      drainEffect s x t pos l n e = some (s1, inp, t', pos') →
      mvcc_txn.DrainCore.step c inp = ok (r, c') → drainNext c' t' pos' r = some p →
      Step ids s ((noteAbort s1 x e).setPc x p)
  /-- The rollback stores `Terminated` after the drain. -/
  | terminate (s : Sys) (x : U64) :
      s.pc x = .terminate → Step ids s ((storeState s x .Terminated).setPc x .finishing)
  | removeStart (s : Sys) (x : U64) (c0 c : mvcc_txn.RemoveCore) (e : mvcc_txn.RemoveEffect) :
      s.pc x = .finishing → mvcc_txn.RemoveCore.new = ok c0 →
      mvcc_txn.RemoveCore.step c0 .Start = ok (.Emit e, c) →
      Step ids s (s.setPc x (.remove c e))
  | remove (s s1 : Sys) (x : U64) (c c' : mvcc_txn.RemoveCore) (e : mvcc_txn.RemoveEffect)
      (b : Bool) (n : Usize) (inp : mvcc_txn.RemoveInput) (r : mvcc_txn.RemoveStep) (p : Pc) :
      s.pc x = .remove c e → n.val = (s.cell x).depSet.length →
      removeEffect s x b n e = some (s1, inp) →
      mvcc_txn.RemoveCore.step c inp = ok (r, c') → removeNext c' r = some p →
      Step ids s (s1.setPc x p)

/-- The states that the transactions `ids` reach from the empty memory. -/
def Reach (ids : List U64) (s : Sys) : Prop := Relation.ReflTransGen (Step ids) Sys.init s

/-! ## Words of the properties -/

/-- The dependents of a drain that the drain did not decrement yet. -/
def pendTaken : Pc → List U64
  | .drain _ t _ (.DecrementCounter idx) => t.drop idx.val
  | .drain _ t _ _ => t
  | _ => []

/-- `b` waits for `a`: `b` is in the set of `a`, or `a` took `b` from the set
and did not decrement the counter of `b` yet. -/
abbrev pending (s : Sys) (a b : U64) : Prop :=
  b ∈ (s.cell a).depSet ∨ b ∈ pendTaken (s.pc a)

end TursoProtocols.MvccTxn
