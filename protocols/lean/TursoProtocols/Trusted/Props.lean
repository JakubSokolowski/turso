import TursoProtocols.Trusted.Model
import TursoProtocols.Trusted.CommitEnv

/-! # The properties that the proofs prove

Each property is a closed `Prop` over the names of `Extracted/` and `Trusted/`
only. `Proofs/Top.lean` proves each one, and `Check.lean` fails the build
unless each proof uses only the standard axioms. Put only properties in this
namespace: `Check.lean` refuses any other constant. To trust the result, read
this file and the other files of `Trusted/`. -/

open Aeneas Aeneas.Std
open turso_protocols
open TursoProtocols.System

namespace TursoProtocols.Props

/-- Durability: with the WAL fsync gate, in every reachable state, a crash
recovers the result of a prefix `S` of the transactions that wrote a commit
frame, in write order, and `S` holds every acked transaction. -/
def DurableReach : Prop :=
  ∀ (scripts : List (List Tx)) (pages errs ckpts : Nat) (reads : List Nat) (s : Sys),
    GoodScripts scripts → Reach scripts pages errs ckpts reads s → s.wal.length < 2^32 →
    ∃ S : List Tx, recover s = applyTxs (List.replicate pages 0) S ∧ ids S <+: s.written ∧
      (∀ t ∈ S, InS scripts t) ∧ ∀ a ∈ s.acked, a ∈ ids S

/-- With the WAL fsync gate, a WAL fsync that reports success makes each frame
below its end durable. -/
def FsyncOkDurable : Prop :=
  ∀ (scripts : List (List Tx)) (pages errs ckpts : Nat) (reads : List Nat) (s s' : Sys) (j : Nat),
    Reach scripts pages errs ckpts reads s →
    (Label.kcheck j, s') ∈ succs gateOpts s →
    (s'.ops.getD j ⟨0, 0, none⟩).res = some true →
    ∀ i (h : i < s'.wal.length), i < (s.ops.getD j ⟨0, 0, none⟩).upto → s'.wal[i].st = .durable

/-- The step that starts a new WAL generation begins and ends with every reader
idle. -/
def RestartSafe : Prop :=
  ∀ (scripts : List (List Tx)) (pages errs ckpts : Nat) (reads : List Nat) (s s' : Sys),
    GoodScripts scripts → Reach scripts pages errs ckpts reads s → RestartStep s s' →
    ∀ r, (s.rdr r).st = .idle ∧ (s'.rdr r).st = .idle

/-- A reader on read slot `k ≥ 1` with read mark `m`: the slot still has mark
`m`, the backfill count is at most `m`, the database file holds the frames of
this WAL generation only up to `m`, and each WAL checkpoint copies no frame
after `m`. -/
def ReaderSafe : Prop :=
  ∀ (scripts : List (List Tx)) (pages errs ckpts : Nat) (reads : List Nat) (s : Sys)
    (r k m sn : Nat),
    GoodScripts scripts → Reach scripts pages errs ckpts reads s →
    (s.rdr r).st = .active k m sn → k ≠ 0 →
    (s.marks.getD k wal_read.READMARK_NOT_USED).val = m ∧ s.nbackfill ≤ m ∧
    (∃ B kd j, kd ≤ j ∧ j ≤ m ∧
      s.dbDur = applyC ((s.wal.take kd).map cnt) (applyTxs (List.replicate pages 0) B) ∧
      merge s.dbDur s.dbVol = applyC ((s.wal.take j).map cnt) (applyTxs (List.replicate pages 0) B)) ∧
    ∀ i c w ret, (s.conn i).job = .wck c w ret → c.phase ≠ .Start →
      c.min_frame.val = s.nbackfill + 1 ∧ c.max_frame.val ≤ m

/-- While a reader holds read slot 0, no checkpoint holds the guard, so no
checkpoint copies frames. -/
def Reader0Safe : Prop :=
  ∀ (scripts : List (List Tx)) (pages errs ckpts : Nat) (reads : List Nat) (s : Sys)
    (r m sn : Nat),
    GoodScripts scripts → Reach scripts pages errs ckpts reads s →
    (s.rdr r).st = .active 0 m sn →
    m = s.nbackfill ∧ s.ckptLock = false ∧ (∀ i, guardOf (s.conn i).job = false) ∧
    (∀ i c w ret, (s.conn i).job = .wck c w ret → c.phase = .Start) ∧
    (∀ i c ret, (s.conn i).job = .pck c ret → c.wal.guard_held = false ∧ c.wal.backfilled.val = 0)

/-- Across one step in which a reader stays active with the same slot, mark and
snapshot, its slot keeps its read mark (slot `k ≥ 1`) or the backfill count
stays the same (slot 0). -/
def ReaderPinned : Prop :=
  ∀ (scripts : List (List Tx)) (pages errs ckpts : Nat) (reads : List Nat) (s s' : Sys)
    (r k m sn : Nat),
    GoodScripts scripts → Reach scripts pages errs ckpts reads s → Step gateOpts s s' →
    (s.rdr r).st = .active k m sn → (s'.rdr r).st = .active k m sn →
    (k = 0 → s'.nbackfill = s.nbackfill) ∧
    (k ≠ 0 → (s'.marks.getD k wal_read.READMARK_NOT_USED).val =
      (s.marks.getD k wal_read.READMARK_NOT_USED).val)

/-- View stability: in a run in which a reader on read slot `k ≥ 1` stays active
with mark `m`, the reader keeps its snapshot `sn`, its view stays the same, and
the view is the database after a prefix `S` of the written transactions. -/
def ViewStable : Prop :=
  ∀ (scripts : List (List Tx)) (pages errs ckpts : Nat) (reads : List Nat) (s s' : Sys)
    (r k m sn : Nat),
    GoodScripts scripts → Reach scripts pages errs ckpts reads s →
    (s.rdr r).st = .active k m sn → k ≠ 0 →
    Relation.ReflTransGen (StepA r k m) s s' →
    (s'.rdr r).st = .active k m sn ∧ view s' sn = view s sn ∧
    ∃ S, view s sn = applyTxs (List.replicate pages 0) S ∧ ids S <+: s.written ∧
      ∀ t ∈ S, InS scripts t

/-- View stability on read slot 0: a reader takes slot 0 only when the max frame
equals the backfill count (protocols/src/wal_read.rs:66), and then it reads only
the database file (`ReadSlot::DbFile`, :74). A checkpoint takes slot 0
exclusively (`acquire_guard`, protocols/src/wal_checkpoint.rs:311). So in a run
in which a reader stays active on slot 0 with mark `m`, the reader keeps its
snapshot `sn` and the database file that it reads stays the same. -/
def View0Stable : Prop :=
  ∀ (scripts : List (List Tx)) (pages errs ckpts : Nat) (reads : List Nat) (s s' : Sys)
    (r m sn : Nat),
    GoodScripts scripts → Reach scripts pages errs ckpts reads s →
    (s.rdr r).st = .active 0 m sn →
    Relation.ReflTransGen (StepA r 0 m) s s' →
    (s'.rdr r).st = .active 0 m sn ∧ merge s'.dbDur s'.dbVol = merge s.dbDur s.dbVol

/-! ## The WAL commit core alone

In each property below, `env l e` is the result that the shell gives for the
effect `e` when `l` is the call log so far. `env` gives only results that
`step_once` accepts (`CommitEnv.valid`), and the run starts from a fresh core
and an empty log. -/

open turso_protocols.wal_commit in
/-- Durability order: with `sync_full` in commit mode, the core never publishes
frames or the commit while a frame write, or a dirty WAL at the start, is not
synced. -/
def DurabilityOrder : Prop :=
  ∀ (env : List CommitEnv.Call → Effect → EffectResult) (cfg : CommitCfg) (c0 : CommitCore)
    (s0 s' : CommitEnv.St) (n : Nat) (t : Step),
    (∀ l e, CommitEnv.valid e (env l e) = true) →
    cfg.mode = .Commit → cfg.sync_full = true → CommitCore.new cfg = .ok c0 → s0.log = [] →
    CommitEnv.run env n c0 s0 = .ok (some t, s') →
    (CommitEnv.durOrder s0.dirty s'.log).1 = false

open turso_protocols.wal_commit in
/-- fsyncgate: with `sync_full` in commit mode, when an earlier WAL sync failed,
the core does not sync again and does not publish. -/
def SyncFailedNoSync : Prop :=
  ∀ (env : List CommitEnv.Call → Effect → EffectResult) (cfg : CommitCfg) (c0 : CommitCore)
    (s0 s' : CommitEnv.St) (n : Nat) (t : Step),
    (∀ l e, CommitEnv.valid e (env l e) = true) →
    cfg.mode = .Commit → cfg.sync_full = true → s0.syncFailed = true →
    CommitCore.new cfg = .ok c0 → s0.log = [] →
    CommitEnv.run env n c0 s0 = .ok (some t, s') →
    ∀ x ∈ s'.log, CommitEnv.syncOrPub x = false

open turso_protocols.wal_commit in
/-- An error result of an effect other than `Checkpoint` makes the run end with
`Failed`. -/
def ErrFails : Prop :=
  ∀ (env : List CommitEnv.Call → Effect → EffectResult) (cfg : CommitCfg) (c0 : CommitCore)
    (s0 s' : CommitEnv.St) (n : Nat) (t : Step),
    (∀ l e, CommitEnv.valid e (env l e) = true) →
    CommitCore.new cfg = .ok c0 → s0.log = [] →
    CommitEnv.run env n c0 s0 = .ok (some t, s') →
    (∃ x ∈ s'.log, CommitEnv.errNC x = true) →
    ∃ e, t = .Failed e

open turso_protocols.wal_commit in
/-- In append mode, the core does not publish the commit, and a run that ends
with `Done` gives `Appended`. -/
def AppendNoCommit : Prop :=
  ∀ (env : List CommitEnv.Call → Effect → EffectResult) (cfg : CommitCfg) (c0 : CommitCore)
    (s0 s' : CommitEnv.St) (n : Nat) (t : Step),
    (∀ l e, CommitEnv.valid e (env l e) = true) →
    cfg.mode = .Append → CommitCore.new cfg = .ok c0 → s0.log = [] →
    CommitEnv.run env n c0 s0 = .ok (some t, s') →
    CommitEnv.Call.publishCommit ∉ s'.log ∧ ∀ o, t = .Done o → o = .Appended

open turso_protocols.wal_commit in
/-- With `release_locks`, a run that ends with `Done` releases the locks. -/
def ReleaseOnDone : Prop :=
  ∀ (env : List CommitEnv.Call → Effect → EffectResult) (cfg : CommitCfg) (c0 : CommitCore)
    (s0 s' : CommitEnv.St) (n : Nat) (t : Step) (o : Outcome),
    (∀ l e, CommitEnv.valid e (env l e) = true) →
    cfg.release_locks = true → CommitCore.new cfg = .ok c0 → s0.log = [] →
    CommitEnv.run env n c0 s0 = .ok (some t, s') → t = .Done o →
    CommitEnv.Call.releaseLocks ∈ s'.log

open turso_protocols.wal_commit in
/-- Every run that ends emits at most 8 effects. -/
def EffectBound : Prop :=
  ∀ (env : List CommitEnv.Call → Effect → EffectResult) (cfg : CommitCfg) (c0 : CommitCore)
    (s0 s' : CommitEnv.St) (n : Nat) (t : Step),
    (∀ l e, CommitEnv.valid e (env l e) = true) →
    CommitCore.new cfg = .ok c0 → s0.log = [] →
    CommitEnv.run env n c0 s0 = .ok (some t, s') →
    s'.log.countP CommitEnv.isEffect ≤ 8

end TursoProtocols.Props
