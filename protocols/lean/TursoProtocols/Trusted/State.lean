import TursoProtocols.Extracted.Types

/-! # The state of the system model

The state of N connections, the shared WAL state, the WAL file, the database
file and the reader connections. `Trusted/Leaves.lean` gives the hand-written
I/O leaves over this state, and `Trusted/Model.lean` gives the steps. -/

open Aeneas Aeneas.Std Result
open turso_protocols turso_protocols.wal_commit
open turso_protocols.wal_checkpoint (WalCkptCore PagerCkptCore CkptMode)

namespace TursoProtocols.System

instance {ty} : Hashable (UScalar ty) := ⟨fun x => hash x.bv.toNat⟩
instance {ty} : Repr (UScalar ty) := ⟨fun x _ => repr x.bv.toNat⟩

deriving instance BEq, Hashable, Repr for IoError
deriving instance BEq, Hashable, Repr for FrameRange
deriving instance BEq, Hashable, Repr for Mode
deriving instance BEq, Hashable, Repr for CommitCfg
deriving instance BEq, Hashable, Repr for Effect
deriving instance BEq, Hashable, Repr for EffectResult
deriving instance BEq, Hashable, Repr for CommitError
deriving instance BEq, Hashable, Repr for Outcome
deriving instance BEq, Hashable, Repr for Step
deriving instance BEq, Hashable, Repr for Phase
deriving instance BEq, Hashable, Repr for CommitCore
deriving instance BEq, Hashable, Repr for wal_checkpoint.CkptMode
deriving instance BEq, Hashable, Repr for wal_checkpoint.CkptError
deriving instance BEq, Hashable, Repr for wal_checkpoint.CkptResult
deriving instance BEq, Hashable, Repr for wal_checkpoint.WalCkptCfg
deriving instance BEq, Hashable, Repr for wal_checkpoint.WalCkptPhase
deriving instance BEq, Hashable, Repr for wal_checkpoint.WalCkptEffect
deriving instance BEq, Hashable, Repr for wal_checkpoint.WalCkptEffectResult
deriving instance BEq, Hashable, Repr for wal_checkpoint.WalCkptStep
deriving instance BEq, Hashable, Repr for wal_checkpoint.WalCkptCore
deriving instance BEq, Hashable, Repr for wal_checkpoint.PagerCkptCfg
deriving instance BEq, Hashable, Repr for wal_checkpoint.PagerCkptPhase
deriving instance BEq, Hashable, Repr for wal_checkpoint.PagerCkptEffect
deriving instance BEq, Hashable, Repr for wal_checkpoint.PagerCkptEffectResult
deriving instance BEq, Hashable, Repr for wal_checkpoint.PagerCkptStep
deriving instance BEq, Hashable, Repr for wal_checkpoint.PagerCkptCore

def u32 (n : Nat) : Std.U32 := ⟨BitVec.ofNat _ n⟩
def u64 (n : Nat) : Std.U64 := ⟨BitVec.ofNat _ n⟩

/-- The durability of a WAL frame. `lost`: a failed writeback dropped it; the
page cache still holds its bytes, but a crash loses them. -/
inductive FSt | durable | volatile | lost
  deriving BEq, Hashable, Repr

/-- A WAL frame. `seq` is a unique write number and `prev` is the `seq` of the
frame before it at write time: recovery uses them as the checksum chain. -/
structure Frame where
  page : Nat
  val : Nat
  commit : Bool
  seq : Nat
  prev : Nat
  st : FSt
  deriving BEq, Hashable, Repr

/-- A write transaction. `spill` pages go out first as an append run (a cache
spill); `pages` go out with the commit. Each page gets the value `id`. -/
structure Tx where
  id : Nat
  spill : List Nat
  pages : List Nat
  deriving BEq, Hashable, Repr

def Tx.writes (t : Tx) : List Nat := t.spill ++ t.pages

/-- An in-flight WAL fsync. `upto`: the WAL length when it was submitted.
`res`: none until the kernel checks the writeback error state. -/
structure Op where
  owner : Nat
  upto : Nat
  res : Option Bool
  deriving BEq, Hashable, Repr

inductive Job
  | idle
  /-- The connection runs a core for `tx`; `spill` when the core is the append run.
  `waiting`: its `SyncWal` is in flight. -/
  | core (tx : Tx) (spill : Bool) (c : CommitCore) (waiting : Bool)
  /-- The WAL part of a checkpoint (`WalFile::checkpoint_inner`). `waiting`: its
  `SyncWal` is in flight. `ret`: the commit core that emitted `Effect::Checkpoint`. -/
  | wck (c : WalCkptCore) (waiting : Bool) (ret : Option (Tx × CommitCore))
  /-- The pager tail of a checkpoint (`Pager::checkpoint`, `CheckpointPhase::Step`). -/
  | pck (c : PagerCkptCore) (ret : Option (Tx × CommitCore))
  deriving BEq, Hashable, Repr

structure Conn where
  script : List Tx
  job : Job
  /-- The WAL position of this connection (WalFile.max_frame). -/
  localMax : Std.U64
  /-- Frames of this connection that no successful fsync covered (WalFile.dirty). -/
  dirty : Bool
  deriving BEq, Hashable, Repr

/-- The read transaction of a reader connection (`WalFile::begin_read_tx` ..
`end_read_tx`, core/storage/wal.rs:3632-3766). -/
inductive RSt
  | idle
  /-- The reader holds read slot `slot` in shared mode. `mark`: the read mark of
  the slot when the reader took it. `snap`: the max frame of its snapshot. -/
  | active (slot mark snap : Nat)
  deriving BEq, Hashable, Repr

structure Rdr where
  /-- The read transactions that the reader can still start. -/
  left : Nat
  st : RSt
  deriving BEq, Hashable, Repr

structure Sys where
  conns : List Conn
  wal : List Frame
  seq : Nat
  ops : List Op
  /-- A writeback error that no fsync reported yet (Linux errseq on the shared fd). -/
  errPending : Bool
  /-- The number of I/O errors that the environment can still inject. -/
  errs : Nat
  /-- The database file: durable value and page-cache value of each page. -/
  dbDur : List Nat
  dbVol : List (Option Nat)
  /-- Shared committed max frame (WalSharedRuntime snapshot). -/
  maxFrame : Std.U64
  nbackfill : Nat
  syncFailed : Bool
  writer : Option Nat
  /-- The checkpoint lock (a part of the checkpoint guard). -/
  ckptLock : Bool
  /-- The checkpoint guard holds the WAL write lock (FULL, RESTART, TRUNCATE). -/
  ckW : Bool
  /-- The read marks of the read slots 0..4. -/
  marks : List Std.U32
  /-- The exclusive lock of each read slot. -/
  slotW : List Bool
  /-- Standalone checkpoints that idle connections can still start. -/
  ckpts : Nat
  /-- The connection that runs `step_once` now: the shared-state methods use it. -/
  cur : Nat
  /-- Transactions that wrote their commit frame, in write order. -/
  written : List Nat
  /-- Transactions whose commit returned `Done`. -/
  acked : List Nat
  /-- The number of shared holders of each read slot (the reader count of
  `TursoRwLock`, core/storage/wal.rs:545-716). -/
  slotR : List Nat
  /-- The reader connections. -/
  rdrs : List Rdr
  deriving BEq, Hashable, Repr

/-- Choices of the model. The defaults model Turso; the other values are the
mutations and the candidate fixes. -/
structure Opts where
  /-- The completion of a failed checkpoint WAL fsync calls `mark_sync_failed`
  (`start_sync`, core/storage/wal.rs:5013-5036, the call at :5022). -/
  ckptMarks : Bool := true
  /-- The kernel error check and the completion callback are separate steps
  (two threads, or io_uring). With false, they are one atomic step. -/
  splitCheck : Bool := true
  /-- The fix: a process-wide WAL fsync gate. One WAL fsync (commit or
  checkpoint) holds the gate at a time; waiters take it in any order. The fsync
  checks `sync_failed` when it takes the gate and is refused (Err) when it is
  set. A failed fsync sets `sync_failed`. The completion releases the gate.
  Taking the gate and the kernel check are one step: between the two, no other
  WAL fsync can run and nothing sets `sync_failed`. -/
  serialSync : Bool := false
  /-- The mutation: when the WAL checkpoint core ends with the restart slots
  held, the shell restarts the WAL (and truncates the file for TRUNCATE) at once,
  before the pager core syncs the database file. -/
  restartEarly : Bool := false
  deriving BEq, Hashable, Repr

def setAt {α} (l : List α) (i : Nat) (f : α → α) : List α :=
  l.modify i f

def Sys.conn (s : Sys) (i : Nat) : Conn :=
  s.conns.getD i ⟨[], .idle, ⟨0⟩, false⟩

def Sys.updConn (s : Sys) (i : Nat) (f : Conn → Conn) : Sys :=
  { s with conns := setAt s.conns i f }

/-- The part of `Sys` that the checkpoint cores read and write. The cores run
on this part only, so they cannot change the WAL file, the fsyncs or the
database file. -/
structure CkSh where
  maxFrame : Std.U64
  nbackfill : Nat
  writer : Option Nat
  ckptLock : Bool
  ckW : Bool
  marks : List Std.U32
  slotW : List Bool
  slotR : List Nat

def Sys.ck (s : Sys) : CkSh :=
  ⟨s.maxFrame, s.nbackfill, s.writer, s.ckptLock, s.ckW, s.marks, s.slotW, s.slotR⟩

/-- Writes back the checkpoint part. The cores only read `writer`. -/
def Sys.setCk (s : Sys) (c : CkSh) : Sys :=
  { s with maxFrame := c.maxFrame, nbackfill := c.nbackfill, ckptLock := c.ckptLock,
           ckW := c.ckW, marks := c.marks, slotW := c.slotW, slotR := c.slotR }

def Sys.rdr (s : Sys) (r : Nat) : Rdr := s.rdrs.getD r ⟨0, .idle⟩

def Sys.updRdr (s : Sys) (r : Nat) (f : Rdr → Rdr) : Sys :=
  { s with rdrs := setAt s.rdrs r f }

end TursoProtocols.System
