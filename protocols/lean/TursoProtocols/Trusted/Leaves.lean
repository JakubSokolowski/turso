import TursoProtocols.Trusted.State
import TursoProtocols.Extracted.Funs

/-! # The hand-written I/O leaves of the system model

The shared-memory state as the extracted cores see it (the instances of the
`*Shared` traits), the WAL file writes, the kernel fsync and crash behavior,
and the frame verdicts of recovery. Each leaf names the Rust code that it
models. The external functions of the extracted code are axioms in
`Trusted/External.lean`. -/

open Aeneas Aeneas.Std Result
open turso_protocols turso_protocols.wal_commit
open turso_protocols.wal_checkpoint (WalCkptCore PagerCkptCore CkptMode)

namespace TursoProtocols.System

/-- The shared WAL state as the core sees it (`PagerCommitShared`,
core/storage/pager.rs:1731-1783). -/
def inst : WalCommitShared Sys where
  wal_initialized s := ok (true, s)
  mark_initialized s := ok s
  local_max_frame s := ok ((s.conn s.cur).localMax, s)
  is_dirty s := ok ((s.conn s.cur).dirty, s)
  clear_dirty s := ok (s.updConn s.cur fun c => { c with dirty := false })
  publish_frames s r := ok (s.updConn s.cur fun c => { c with localMax := r.last })
  publish_commit s := ok { s with maxFrame := (s.conn s.cur).localMax }
  release_locks s := ok { s with writer := none }
  -- `should_checkpoint`, core/storage/wal.rs:4376-4382
  should_checkpoint s t := ok (t.bv.toNat > 0 && s.maxFrame.bv.toNat > t.bv.toNat + s.nbackfill, s)
  sync_failed s := ok (s.syncFailed, s)
  mark_sync_failed s := ok { s with syncFailed := true }

/-! ## The shared state of the checkpoint cores

The shell side of `protocols/src/wal_checkpoint.rs`: `WalCkptShell`,
`RestartShell` and `PagerCkptShell` (core/storage/wal.rs:385-494,
core/storage/pager.rs:1267-1285) over the in-process coordination. -/

/-- The read marks after a WAL restart (`restart_wal_header`,
core/storage/wal.rs:6253-6279): slot 0 and slot 1 are 0, the others unused. -/
def restartMarks : List Std.U32 :=
  [u32 0, u32 0, wal_read.READMARK_NOT_USED, wal_read.READMARK_NOT_USED, wal_read.READMARK_NOT_USED]

/-- Releases the exclusive locks of read slots 1..4 (`end_restart`). -/
def unlockRestart (s : CkSh) : CkSh :=
  { s with slotW := s.slotW.mapIdx fun i b => if i == 0 then b else false }

/-- The read slots of the in-process coordination (`ReadLockSlots`,
core/storage/wal.rs:301-331) over `TursoRwLock` (:545-716): `read` fails only
when the slot is held exclusively, `write` fails when the slot has any holder,
`unlock` drops the exclusive lock if it is held and else one shared holder.
`ckptLock` stands also for the exclusive lock on read slot 0 that the checkpoint
guard takes (`acquire_checkpoint_guard`, :1400-1409), so `try_read_slot 0` fails
under the guard. A reader claims its slot in one step (`rbegin`), with the
snapshot that it loads in the same step, so `snapshot_unchanged` is true.
`register_reader` is true in one process (:1369-1382). -/
def slotsInst : wal_read.ReadSlotsShared CkSh where
  try_read_slot s i :=
    if s.slotW.getD i.val false || (i.val == 0 && s.ckptLock) then ok (false, s)
    else ok (true, { s with slotR := s.slotR.modify i.val (· + 1) })
  try_write_slot s i :=
    if s.slotW.getD i.val false || s.slotR.getD i.val 0 != 0 then ok (false, s)
    else ok (true, { s with slotW := s.slotW.set i.val true })
  unlock_slot s i :=
    if s.slotW.getD i.val false then ok { s with slotW := s.slotW.set i.val false }
    else ok { s with slotR := s.slotR.modify i.val (· - 1) }
  slot_mark s i := ok (s.marks.getD i.val wal_read.READMARK_NOT_USED, s)
  set_slot_mark s i m := ok { s with marks := s.marks.set i.val m }
  snapshot_unchanged s := ok (true, s)
  register_reader s _ := ok (true, s)


/-- `CkptSlotsShared for WalCkptShell` (core/storage/wal.rs:418-428) in one
process. -/
def ckSlotsInst : wal_checkpoint.CkptSlotsShared CkSh where
  wal_readReadSlotsSharedInst := slotsInst
  extra_reader_limit s m := ok (m, s)
  cross_process_wal_readers s := ok (false, s)
  restart_clears_marks s := ok (true, s)

def releaseGuard (s : CkSh) : CkSh := { s with ckptLock := false, ckW := false }

def walCkInst : wal_checkpoint.WalCkptShared CkSh where
  CkptSlotsSharedInst := ckSlotsInst
  max_frame s := ok (s.maxFrame, s)
  nbackfills s := ok (u64 s.nbackfill, s)
  -- `acquire_checkpoint_guard` (core/storage/wal.rs:1400-1420): the checkpoint lock,
  -- the exclusive lock on read slot 0 (:1405), then the WAL write lock when `writer`.
  acquire_guard s w :=
    if s.ckptLock || s.slotR.getD 0 0 != 0 || (w && s.writer.isSome) then ok (false, s)
    else ok (true, { s with ckptLock := true, ckW := w })
  release_guard s := ok (releaseGuard s)
  frame_cap s := ok (none, s)
  end_restart s := ok (unlockRestart s)
  bump_epoch s := ok s


/-- `apply_restart` (core/storage/wal.rs:1469, `restart_wal_header`
:6253-6279): a new WAL generation in memory. The frames of the WAL file stay;
the next commit writes from position 1 and starts a new checksum chain. -/
def applyRestart (s : CkSh) : CkSh :=
  { s with maxFrame := u64 0, nbackfill := 0, marks := restartMarks }


/-- `RestartShared for RestartShell` (core/storage/wal.rs:478-494). -/
def restartInst : wal_checkpoint.RestartShared CkSh where
  apply_restart s := ok (applyRestart s)
  bump_epoch s := ok s
  end_restart s := ok (unlockRestart s)

def pagerCkInst : wal_checkpoint.PagerCkptShared CkSh where
  finish_restart s := wal_checkpoint.finish_restart restartInst s
  end_restart s := ok (unlockRestart s)
  -- `WalFile::publish_backfill` (core/storage/wal.rs:4442-4454) asserts the range.
  publish_backfill s m :=
    if s.nbackfill ≤ m.bv.toNat && m.bv.toNat ≤ s.maxFrame.bv.toNat then
      ok { s with nbackfill := m.bv.toNat }
    else fail .panic
  -- `CheckpointResult::release_guard` (core/storage/wal.rs:144-147) drops the
  -- restart slots and the guard.
  release_guard s := ok (releaseGuard (unlockRestart s))

/-- Writes `pages` (values `v`) as frames from position `first` (1-based). The
last frame has the commit mark when `commit` (`prepare_frames`,
core/storage/wal.rs:4819). -/
def writeFrames (s : Sys) (first : Nat) (pages : List Nat) (v : Nat) (commit : Bool) : Sys :=
  let n := pages.length
  (List.range n).foldl (fun s j =>
    let pos := first + j
    let prev := if pos ≤ 1 then 0 else (s.wal.getD (pos - 2) default).seq
    let f : Frame := { page := pages.getD j 0, val := v, commit := commit && j + 1 == n,
                       seq := s.seq + 1, prev, st := .volatile }
    let wal := if pos - 1 < s.wal.length then s.wal.set (pos - 1) f else s.wal ++ [f]
    { s with wal, seq := s.seq + 1 }) s
where
  default : Frame := ⟨0, 0, false, 0, 0, .lost⟩


/-- A failed writeback: the kernel drops the dirty pages of the WAL file
(Linux writeback error). This models the kernel, not Turso code. -/
def dropVolatile (w : List Frame) : List Frame :=
  w.map fun f => if f.st == .volatile then { f with st := .lost } else f


/-- A successful fsync of the WAL file (`sync_wal_file`, core/storage/wal.rs:5558)
makes the frames below `upto` durable. This models the kernel, not Turso code. -/
def makeDurable (w : List Frame) (upto : Nat) : List Frame :=
  w.mapIdx fun i f => if i < upto && f.st == .volatile then { f with st := .durable } else f


/-- The frame decode and checksum leaf of recovery: the `FrameVerdict` that
`process_frames` (core/storage/sqlite3_ondisk.rs:1865-1916) gives for each frame
of `w`. `p` is the `seq` of the frame before. The checksum of a frame starts from
the checksum of the frame before it (`st.cumulative_checksum`, :1897), so a frame
passes the salt and checksum check (:1886-1910) when it is durable and its `prev`
is `p`. Model page `n` is page number `n + 1` on disk (saturated, because a model
page is a `Nat`). A commit frame has `db_size > 0`. -/
def verdicts : List Frame → Nat → List wal_recovery.FrameVerdict
  | [], _ => []
  | f :: fs, p =>
    { checksum_ok := f.st == .durable && f.prev == p,
      page := u32 (min (f.page + 1) (2^32 - 1)),
      db_size := if f.commit then 1#u32 else 0#u32 } :: verdicts fs f.seq

/-- Recovery: the extracted `wal_recovery::scan` (protocols/src/wal_recovery.rs)
reads the verdicts of the WAL frames and returns the last commit frame `m`.
Frames 1..m are applied over the durable database file. The proofs cover a WAL of
fewer than 2^32 frames, where the scan does not fail; otherwise recovery gives the
database file. -/
def recover (s : Sys) : List Nat :=
  let vs := verdicts s.wal 0
  if h : vs.length ≤ Usize.max then
    match (wal_recovery.scan (Slice.from vs h)).match with
    | .ok m => (s.wal.take m.val).foldl (fun db f => db.set f.page f.val) s.dbDur
    | _ => s.dbDur
  else s.dbDur

/-- Submits a WAL fsync for connection `i`. `none`: the shell refuses it
because an earlier WAL fsync failed (`sync_wal_file`, core/storage/wal.rs:5570-5574). -/
def submitSync (s : Sys) (i : Nat) : Option Sys :=
  if s.syncFailed then none
  else some { s with ops := s.ops ++ [⟨i, s.wal.length, none⟩] }

end TursoProtocols.System
