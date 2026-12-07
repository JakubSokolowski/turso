import TursoProtocols.Trusted.Leaves
import Mathlib.Logic.Relation

/-! # One-process system model of the WAL commit and checkpoint cores

N connections run `CommitCore.step_once` (the Aeneas translation of
`protocols/src/wal_commit.rs`) and the two checkpoint cores `WalCkptCore` and
`PagerCkptCore` (the translation of `protocols/src/wal_checkpoint.rs`) over one
shared WAL state. The leaves (the WAL file, the database file, the kernel fsync
behavior, the shared-memory locks) are small hand models. `succs` lists every next state; the bounded search
(`TursoProtocols/Search/Main.lean`) and the proofs use the same `succs`. -/

open Aeneas Aeneas.Std Result
open turso_protocols turso_protocols.wal_commit
open turso_protocols.wal_checkpoint (WalCkptCore PagerCkptCore CkptMode)

namespace TursoProtocols.System

def commitCfg : CommitCfg :=
  { mode := .Commit, sync_full := true, data_sync_retry := true, ckpt_threshold := u32 1,
    auto_ckpt := true, release_locks := true }

def appendCfg : CommitCfg :=
  { mode := .Append, sync_full := false, data_sync_retry := true, ckpt_threshold := u32 0,
    auto_ckpt := false, release_locks := false }

/-- A fresh core. `CommitCore.new` is the translation; it only fails on the
append assertion, which these configurations meet. -/
def newCore (cfg : CommitCfg) : CommitCore :=
  match (CommitCore.new cfg).match with
  | .ok c => c
  | _ => { phase := .Failed .Aborted, cfg, range := none, pages := u32 0, result := none }

def applyTxs (db : List Nat) (txs : List Tx) : List Nat :=
  txs.foldl (fun db t => t.writes.foldl (fun db p => db.set p t.id) db) db

/-- The durability property at a state, for a crash at that state: the
recovered database is the result of some subsequence of the transactions that
wrote a commit frame, in write order, that contains every acked one. -/
def durableOk (txs : List Tx) (pages : Nat) (s : Sys) : Bool :=
  let rec subs : List Nat → List (List Nat)
    | [] => [[]]
    | x :: xs => let r := subs xs; r.map (x :: ·) ++ r
  let rec_ := recover s
  (subs s.written).any fun S =>
    s.acked.all (S.contains ·) &&
    applyTxs (List.replicate pages 0) (S.filterMap fun i => txs.find? (·.id == i)) == rec_

/-! ## Steps -/

inductive Label
  | begin (i : Nat) | core (i : Nat) (e : String) | ckptStart (i : Nat) (m : CkptMode)
  | kfail (j : Nat) | kcheck (j : Nat) | deliver (j : Nat) | wck (i : Nat) (e : String)
  | pck (i : Nat) (e : String) | ckDb (i : Nat) (ok : Bool) | panic (i : Nat)
  | rbegin (r : Nat) | rend (r : Nat) | rpanic (r : Nat)
  deriving BEq, Hashable, Repr

def complete (c : CommitCore) (r : EffectResult) : CommitCore :=
  match (CommitCore.complete c r).match with
  | .ok c => c
  | _ => { c with phase := .Failed .Aborted }

def inFlight (s : Sys) : Bool := !s.ops.isEmpty

/-- Ends the checkpoint of connection `i` with result `ok`. The cores release
the checkpoint guard themselves. -/
def ckptEnd (s : Sys) (i : Nat) (ret : Option (Tx × CommitCore)) (ok : Bool) : Sys :=
  s.updConn i fun c => { c with job := match ret with
    | some (tx, core) => .core tx false (complete core (if ok then .Ok else .Err .Effect)) false
    | none => .idle }

/-- A fresh WAL checkpoint core (`checkpoint_inner`, core/storage/wal.rs:5192-5197). -/
def newWck (m : CkptMode) : WalCkptCore :=
  { phase := .Start, cfg := { mode := m, sync_off := false, held_lock := false },
    min_frame := u64 0, max_frame := u64 0, wal_max := u64 0, guard_held := false,
    restart_held := false, result := none }

/-- Starts a checkpoint in mode `m` on connection `i`. -/
def ckptStart (s : Sys) (i : Nat) (m : CkptMode) (ret : Option (Tx × CommitCore)) : Sys :=
  s.updConn i fun c => { c with job := .wck (newWck m) false ret }

def completeW (c : WalCkptCore) (r : wal_checkpoint.WalCkptEffectResult) : WalCkptCore :=
  match (WalCkptCore.complete c r).match with
  | .ok c => c
  | _ => { c with phase := .Failed }

def completeP (c : PagerCkptCore) (r : wal_checkpoint.PagerCkptEffectResult) : PagerCkptCore :=
  match (PagerCkptCore.complete c r).match with
  | .ok c => c
  | _ => { c with phase := .Failed }

/-- The frames at positions `mn..mx` (1-based). -/
def frameRange (s : Sys) (mn mx : Nat) : List Frame := (s.wal.take mx).drop (mn - 1)

/-- Handles effect `e` that the WAL checkpoint core of connection `i` emitted
(`run_checkpoint_effect`, core/storage/wal.rs:5261-5312). -/
def wckEffect (s : Sys) (i : Nat) (c : WalCkptCore) (ret : Option (Tx × CommitCore))
    (e : wal_checkpoint.WalCkptEffect) : Sys :=
  let set (s : Sys) (c : WalCkptCore) (w : Bool) := s.updConn i fun k => { k with job := .wck c w ret }
  match e with
  | .PrepareBackfill mn mx =>
    -- `try_iter_latest_frames`: the latest frame of each page in the range.
    let n := ((frameRange s mn.bv.toNat mx.bv.toNat).map (·.page)).eraseDups.length
    set s (completeW c (.Pages (u64 n))) false
  | .SyncWal =>
    match submitSync s i with
    | none => set s (completeW c .Err) false
    | some s => set s c true
  | .Backfill =>
    -- `backfill_step` writes the frames into the database file (page cache).
    let db := (frameRange s c.min_frame.bv.toNat c.max_frame.bv.toNat).foldl
      (fun db f => db.set f.page (some f.val)) s.dbVol
    set { s with dbVol := db } (completeW c .Ok) false

/-- A fresh pager checkpoint core (`Pager::checkpoint_inner`, core/storage/pager.rs:5081-5087). -/
def newPck (m : CkptMode) (r : wal_checkpoint.CkptResult) : PagerCkptCore :=
  { phase := .Start, cfg := { mode := m, sync_off := false }, wal := r, result := none }

/-- One `step_once` of the WAL checkpoint core of connection `i`. -/
def wckStep (o : Opts) (s : Sys) (i : Nat) (c : WalCkptCore) (ret : Option (Tx × CommitCore)) :
    Label × Sys :=
  match (WalCkptCore.step_once walCkInst c s.ck).match with
  | .ok (none, c', k) => (.wck i "", (s.setCk k).updConn i fun k => { k with job := .wck c' false ret })
  | .ok (some (.Emit e), c', k) => (.wck i (reprStr e), wckEffect (s.setCk k) i c' ret e)
  | .ok (some (.Done r), _, k) =>
    -- The mutation `restartEarly` starts the new WAL generation (and truncates
    -- the WAL file) before the pager syncs the database file.
    let (r, s') :=
      if o.restartEarly && r.restart_held then
        match (wal_checkpoint.finish_restart restartInst k).match with
        | .ok k2 =>
          let s2 := s.setCk k2
          ({ r with restart_held := false },
           if c.cfg.mode matches .Truncate _ then { s2 with wal := [] } else s2)
        | _ => (r, s.setCk k)
      else (r, s.setCk k)
    (.wck i "done", s'.updConn i fun k => { k with job := .pck (newPck c.cfg.mode r) ret })
  | .ok (some (.Failed _), _, k) => (.wck i "failed", ckptEnd (s.setCk k) i ret false)
  | _ => (.panic i, s)

/-- One `step_once` of the pager checkpoint core of connection `i`, with the
effect leaves (`checkpoint_effect_phase`, core/storage/pager.rs:5198-5231). -/
def pckStep (s : Sys) (i : Nat) (c : PagerCkptCore) (ret : Option (Tx × CommitCore)) :
    List (Label × Sys) :=
  let set (s : Sys) (c : PagerCkptCore) := s.updConn i fun k => { k with job := .pck c ret }
  match (PagerCkptCore.step_once pagerCkInst c s.ck).match with
  | .ok (none, c', k) => [(.pck i "", set (s.setCk k) c')]
  | .ok (some (.Emit .SyncDb), c', k) =>
    let s' := s.setCk k
    let okS := { s' with dbDur := s'.dbDur.zipWith (fun d v => v.getD d) s'.dbVol,
                         dbVol := s'.dbVol.map fun _ => none }
    let errS := { s' with dbVol := s'.dbVol.map fun _ => none, errs := s'.errs - 1 }
    [(.ckDb i true, set okS (completeP c' .Ok))] ++
      (if s'.errs > 0 then [(.ckDb i false, set errS (completeP c' .Err))] else [])
  | .ok (some (.Emit .TruncateWal), c', k) =>
    -- `checkpoint_truncate_wal_file`: truncate the WAL file to 0 and sync it.
    [(.pck i "TruncateWal", set { s.setCk k with wal := [] } (completeP c' .Ok))]
  | .ok (some (.Emit e), c', k) =>
    -- `TruncateDb`: the database file has a fixed size in the model.
    -- `PublishProof`: reads the database header.
    [(.pck i (reprStr e), set (s.setCk k) (completeP c' .Ok))]
  | .ok (some .Done, _, k) => [(.pck i "done", ckptEnd (s.setCk k) i ret true)]
  | .ok (some (.Failed _), _, k) => [(.pck i "failed", ckptEnd (s.setCk k) i ret false)]
  | _ => [(.panic i, s)]

/-- Handles effect `e` that the core of connection `i` emitted. -/
def effect (s : Sys) (i : Nat) (tx : Tx) (sp : Bool) (c : CommitCore) (e : Effect) : Sys :=
  let setCore (s : Sys) (c : CommitCore) (w : Bool) := s.updConn i fun k => { k with job := .core tx sp c w }
  let pages := if sp then tx.spill else tx.pages
  match e with
  | .ReadDbSize => setCore s (complete c (.DbSize (u32 1))) false
  | .LoadDirtyPages => setCore s (complete c (.Pages (u32 pages.length))) false
  | .WriteFrames r _ =>
    let s := writeFrames s r.first.bv.toNat pages tx.id (!sp)
    let s := if sp then s else { s with written := s.written ++ [tx.id] }
    let s := s.updConn i fun k => { k with dirty := true }
    setCore s (complete c .Ok) false
  | .SyncWal =>
    match submitSync s i with
      | none => setCore s (complete c (.Err .SyncFailed)) false
      | some s => setCore s c true
  -- The auto-checkpoint after a commit is PASSIVE.
  | .Checkpoint => ckptStart s i (.Passive none) (some (tx, c))
  | _ => setCore s (complete c .Ok) false

/-- One `step_once` of the core of connection `i`. -/
def coreStep (o : Opts) (s : Sys) (i : Nat) (tx : Tx) (sp : Bool) (c : CommitCore) : Label × Sys :=
  match (CommitCore.step_once inst c { s with cur := i }).match with
  | .ok (none, c', s') => (.core i "", s'.updConn i fun k => { k with job := .core tx sp c' false })
  | .ok (some (.Emit e), c', s') => (.core i (reprStr e), effect s' i tx sp c' e)
  | .ok (some (.Done _), _, s') =>
    if sp then
      (.core i "spill done", s'.updConn i fun k => { k with job := .core tx false (newCore commitCfg) false })
    else
      (.core i "ACK", { s' with acked := s'.acked ++ [tx.id] }.updConn i fun k =>
        { k with job := .idle, script := k.script.drop 1 })
  | .ok (some (.Failed err), _, s') =>
    (.core i s!"failed {reprStr err}", { s' with writer := none }.updConn i fun k =>
      { k with job := .idle, script := k.script.drop 1 })
  | _ => (.panic i, s)

/-- Connection `i` takes the write lock and starts `tx`. -/
def beginTx (s : Sys) (i : Nat) (tx : Tx) : Sys :=
  let cfg := if tx.spill.isEmpty then commitCfg else appendCfg
  let job := Job.core tx (!tx.spill.isEmpty) (newCore cfg) false
  let s := s.updConn i fun k => { k with localMax := s.maxFrame, job }
  { s with writer := some i }

/-- The modes of a standalone checkpoint. -/
def ckModes : List CkptMode := [.Passive none, .Full, .Restart, .Truncate none]

def Job.isCkpt : Job → Bool
  | .wck .. | .pck .. => true
  | _ => false

/-- Reader `r` starts a read transaction (`WalFile::try_begin_read_tx`,
core/storage/wal.rs:3632-3714): it loads the snapshot and runs the extracted
`claim_read_slot` on it in one step. `none` is a retry (`begin_read_tx`,
:3718-3740): the reader stays idle. -/
def rbeginStep (s : Sys) (r : Nat) : Label × Sys :=
  match (wal_read.claim_read_slot slotsInst s.ck s.maxFrame (u64 s.nbackfill)).match with
  | .ok (some .DbFile, k) =>
    (.rbegin r, (s.setCk k).updRdr r fun d => { d with st := .active 0 s.nbackfill s.maxFrame.val })
  | .ok (some (.Mark i), k) =>
    (.rbegin r, (s.setCk k).updRdr r fun d =>
      { d with st := .active i.val (k.marks.getD i.val wal_read.READMARK_NOT_USED).val s.maxFrame.val })
  | .ok (none, k) => (.rbegin r, s.setCk k)
  | _ => (.rpanic r, s)

/-- Reader `r` ends its read transaction (`end_read_tx`, core/storage/wal.rs:3749-3766
and :1384-1390): it unlocks its slot, which drops one shared holder. -/
def rendStep (s : Sys) (r slot : Nat) : Sys :=
  { s with slotR := s.slotR.modify slot (· - 1) }.updRdr r fun d => { left := d.left - 1, st := .idle }

/-- The steps of the reader connections. -/
def rdrSuccs (s : Sys) : List (Label × Sys) :=
  (List.range s.rdrs.length).flatMap fun r =>
    match (s.rdr r).st with
    | .idle => if (s.rdr r).left = 0 then [] else [rbeginStep s r]
    | .active slot _ _ => [(.rend r, rendStep s r slot)]

/-- Every next state of `s`. -/
def succs (o : Opts) (s : Sys) : List (Label × Sys) :=
  let perConn := (List.range s.conns.length).flatMap fun i =>
    let k := s.conn i
    match k.job with
    | .idle =>
      (match k.script with
        | tx :: _ =>
          if s.writer.isNone && !s.ckW then
            [(.begin i, beginTx s i tx)]
          else []
        | [] => []) ++
      (if s.ckpts > 0 then
        ckModes.map fun m => (.ckptStart i m, ckptStart { s with ckpts := s.ckpts - 1 } i m none)
       else [])
    | .core tx sp c false => [coreStep o s i tx sp c]
    | .core _ _ _ true => []
    | .wck _ true _ => []
    | .wck c false ret => [wckStep o s i c ret]
    | .pck c ret => pckStep s i c ret
  -- With the gate, an op with `res = some _` holds the gate until its completion.
  let gateFree := s.ops.all (·.res.isNone)
  let perOp := (List.range s.ops.length).flatMap fun j =>
    let op := s.ops.getD j ⟨0, 0, none⟩
    let deliver (s : Sys) (ok : Bool) : Sys :=
      let s := { s with ops := s.ops.eraseIdx j }
      let s := if !ok && (o.ckptMarks || !(s.conn op.owner).job.isCkpt) then
        { s with syncFailed := true } else s
      match (s.conn op.owner).job with
      | .core tx sp c _ =>
        s.updConn op.owner fun k => { k with job := .core tx sp (complete c (if ok then .Ok else .Err .Effect)) false }
      | .wck c true ret =>
        s.updConn op.owner fun k => { k with job := .wck (completeW c (if ok then .Ok else .Err)) false ret }
      | _ => s
    let check (s : Sys) : Bool × Sys :=
      if s.errPending then (false, { s with errPending := false })
      else (true, { s with wal := makeDurable s.wal op.upto })
    match op.res with
    | none =>
      let fail := if s.errs > 0 then
        [(.kfail j, { s with wal := dropVolatile s.wal, errPending := true, errs := s.errs - 1 })]
        else []
      let (b, s2) := check s
      let run := if o.splitCheck then [(.kcheck j, { s2 with ops := s2.ops.set j { op with res := some b } })]
                 else [(.deliver j, deliver s2 b)]
      fail ++ (if !o.serialSync then run
               else if !gateFree then []
               else if s.syncFailed then [(.deliver j, deliver s false)]
               else run)
    | some b => [(.deliver j, deliver s b)]
  perConn ++ perOp ++ rdrSuccs s

/-- The initial state. `reads`: the number of read transactions of each reader
connection. -/
def init (scripts : List (List Tx)) (pages errs ckpts : Nat) (reads : List Nat := []) : Sys :=
  { conns := scripts.map fun sc => ⟨sc, .idle, ⟨0⟩, false⟩, wal := [], seq := 0, ops := [],
    errPending := false, errs, dbDur := List.replicate pages 0,
    dbVol := List.replicate pages none, maxFrame := ⟨0⟩, nbackfill := 0, syncFailed := false,
    writer := none, ckptLock := false, ckW := false, marks := restartMarks,
    slotW := List.replicate 5 false, ckpts, cur := 0, written := [], acked := [],
    slotR := List.replicate 5 0, rdrs := reads.map fun n => ⟨n, .idle⟩ }

/-! ## Frame contents, the database and runs -/

abbrev Cnt := Nat × Nat × Bool

/-- The contents of a frame: page, value, commit mark. -/
def cnt (f : Frame) : Cnt := (f.page, f.val, f.commit)

def applyC (l : List Cnt) (d : List Nat) : List Nat := l.foldl (fun d x => d.set x.1 x.2.1) d

/-- The page-cache view of the database file. -/
def merge (d : List Nat) (v : List (Option Nat)) : List Nat := List.zipWith (fun d v => v.getD d) d v

/-- The database that a reader with snapshot `sn` reads: the page-cache view of
the database file with the WAL frames `1..sn` on top. -/
def view (s : Sys) (sn : Nat) : List Nat := applyC ((s.wal.take sn).map cnt) (merge s.dbDur s.dbVol)

/-- Turso with the WAL fsync gate. -/
def gateOpts : Opts := { serialSync := true }

/-- One step of the system. -/
def Step (o : Opts) (a b : Sys) : Prop := ∃ l, (l, b) ∈ succs o a

/-- The state `s` is reachable by the gated system. -/
abbrev Reach (scripts : List (List Tx)) (pages errs ckpts : Nat) (reads : List Nat) (s : Sys) : Prop :=
  Relation.ReflTransGen (Step gateOpts) (init scripts pages errs ckpts reads) s

/-- One step of a run in which reader `r` stays active on slot `k` with read mark `m`. -/
def StepA (r k m : Nat) (s s' : Sys) : Prop :=
  Step gateOpts s s' ∧ ∃ sn, (s'.rdr r).st = .active k m sn

/-- `t` is a transaction of one of the scripts. -/
def InS (sc : List (List Tx)) (t : Tx) : Prop := ∃ l ∈ sc, t ∈ l

/-- The scripts that the theorem covers: each transaction has commit pages,
and the page counts fit in a `u32`. -/
def GoodScripts (sc : List (List Tx)) : Prop :=
  ∀ l ∈ sc, ∀ t ∈ l, t.pages ≠ [] ∧ t.spill.length < 2 ^ 32 ∧ t.pages.length < 2 ^ 32

def ids (P : List Tx) : List Nat := P.map (·.id)

/-- The job holds the checkpoint guard. -/
def guardOf : Job → Bool
  | .wck c _ _ => c.guard_held
  | .pck c _ => c.wal.guard_held
  | _ => false

/-- The step that starts a new WAL generation. `apply_restart` (Leaves.lean,
`applyRestart`: max frame 0, backfill count 0, new read marks) runs only in
`PagerCkptCore::finish_restart`, which the pager checkpoint core calls in the
phases `TruncateWal` and `Finalize` and which restarts only when
`wal.restart_held` is set (Extracted/Funs.lean, `wal_checkpoint.PagerCkptCore.finish_restart`).
The other caller, the `restartEarly` branch of `wckStep`, is off in `gateOpts`. -/
def RestartStep (s s' : Sys) : Prop :=
  ∃ i c ret l, (s.conn i).job = .pck c ret ∧ c.wal.restart_held = true ∧
    (c.phase = .TruncateWal ∨ c.phase = .Finalize) ∧ (l, s') ∈ pckStep s i c ret

end TursoProtocols.System
