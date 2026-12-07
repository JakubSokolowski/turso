import TursoProtocols.Proofs.System.EndToEnd.StepCore
import TursoProtocols.Proofs.System.EndToEnd.Base

/-! # Witness runs

Two concrete runs of the system model with one writer that commits one
transaction. `Proofs/Top.lean` uses them to prove the reachability properties of
`Trusted/Props.lean`. -/

open Aeneas Aeneas.Std Result
open turso_protocols turso_protocols.wal_commit

namespace TursoProtocols.System.Witness
open TursoProtocols.System TursoProtocols.System.EndToEnd

attribute [local simp] CommitCore.step_once CommitCore.emit CommitCore.take_result
  CommitCore.after_sync CommitCore.after_header CommitCore.sync_error CommitCore.committed_range
  CommitCore.complete core.option.Option.expect core.option.Option.take
  core.option.Option.is_some core.option.Option.is_none System.inst lift bind_tc_eq

theorem step_of {o : Opts} {s t : Sys} {i : Nat} (x : Label × Sys) (ht : x.2 = t)
    (hx : (succs o s)[i]? = some x) : Step o s t :=
  ⟨x.1, ht ▸ List.mem_of_getElem? hx⟩

theorem step0 {o : Opts} {s t : Sys} (x : Label × Sys) (ht : x.2 = t)
    (hx : (succs o s)[0]? = some x) : Step o s t :=
  step_of x ht hx

def tx1 : Tx := ⟨1, [], [0]⟩
def r1 : FrameRange := ⟨1#u64, 1#u64⟩

theorem e_begin (s : Sys) (i : Nat) (tx : Tx) (h : tx.spill = []) :
    (Label.begin i, beginTx s i tx).2 =
      { (s.updConn i fun k => { k with localMax := s.maxFrame, job := .core tx false ⟨.CheckHeader, commitCfg, none, 0#u32, none⟩ false }) with writer := some i } := by
  simp [beginTx, h, newCore_commit]

theorem add01 : (0#u64 : U64) + 1#u64 = ok 1#u64 := rfl
theorem add01' : (0#u64 : U64) + core.convert.num.FromU64U32.from (u32 1) = ok 1#u64 := rfl

theorem e_rr (s : Sys) (i : Nat) (tx : Tx) (h : (s.conn i).localMax = 0#u64) :
    (coreStep gateOpts s i tx false ⟨.ReserveRange (u32 1) (u32 1), commitCfg, none, 0#u32, none⟩).2 =
      setJ (({ writeFrames { s with cur := i } 1 tx.pages tx.id true with
          written := (writeFrames { s with cur := i } 1 tx.pages tx.id true).written ++ [tx.id] }).updConn i fun k => { k with dirty := true })
        i tx false ⟨.AwaitWrites, commitCfg, some r1, 0#u32, some .Ok⟩ false := by
  have hl : ({ s with cur := i }.conn { s with cur := i }.cur).localMax = 0#u64 := h
  rw [coreStep_emit gateOpts s i tx false _ ⟨.AwaitWrites, commitCfg, some r1, 0#u32, none⟩ { s with cur := i }
    (.WriteFrames r1 (u32 1)) (by simp [hl, add01, add01', r1])]
  simp [effect, complete, r1]

/-- The state after the kernel check of the first WAL fsync in flight. -/
def kc (s : Sys) : Sys :=
  { s with wal := makeDurable s.wal (s.ops.getD 0 ⟨0, 0, none⟩).upto,
           ops := s.ops.set 0 { s.ops.getD 0 ⟨0, 0, none⟩ with res := some true } }

theorem step_kcheck {s : Sys} (h : (succs gateOpts s)[0]? = some (.kcheck 0, kc s)) :
    Step gateOpts s (kc s) :=
  step_of _ rfl h

theorem step_deliver {s : Sys} {tx : Tx} {c c' : CommitCore} (hc : complete c .Ok = c')
    (h : (succs gateOpts s)[0]? = some (.deliver 0, setJ { s with ops := s.ops.eraseIdx 0 } 0 tx false (complete c .Ok) false)) :
    Step gateOpts s (setJ { s with ops := s.ops.eraseIdx 0 } 0 tx false c' false) :=
  step_of _ (by rw [hc]) h

theorem complete_sync (r : FrameRange) :
    complete ⟨.AwaitSync, commitCfg, some r, 0#u32, none⟩ .Ok = ⟨.AwaitSync, commitCfg, some r, 0#u32, some .Ok⟩ := by
  simp [complete]

theorem e_d1' (s : Sys) (i : Nat) (tx : Tx) rg pg
    (h : ¬(0 < (u32 1).val ∧ (u32 1).val + s.nbackfill < s.maxFrame.val)) :
    (coreStep gateOpts s i tx false ⟨.CheckCheckpoint, commitCfg, rg, pg, none⟩).2 =
      setJ { s with cur := i } i tx false ⟨.Done .Committed, commitCfg, rg, pg, none⟩ false := by
  simp [coreStep, commitCfg, h]

theorem wit_a : ∃ s, Reach [[tx1]] 1 0 0 [] s ∧ s.acked ≠ [] := by
  refine ⟨?s, ?h, ?p⟩
  case h =>
    refine .head (step0 _ (e_begin _ 0 tx1 rfl) rfl) ?_
    refine .head (step0 _ (e_c1 _ 0 tx1) rfl) ?_
    refine .head (step0 _ (e_c2 _ 0 tx1) rfl) ?_
    refine .head (step0 _ (e_c3 _ 0 tx1) rfl) ?_
    refine .head (step0 _ (e_c4 _ 0 tx1 (u32_ne0 (by decide) (by decide))) rfl) ?_
    refine .head (step0 _ (e_rr _ 0 tx1 rfl) rfl) ?_
    refine .head (step0 _ (e_c6 _ 0 tx1 r1) rfl) ?_
    refine .head (step0 _ (e_c7 _ 0 tx1 r1 rfl) rfl) ?_
    refine .head (step_kcheck rfl) ?_
    refine .head (step_deliver (tx := tx1) (complete_sync r1) rfl) ?_
    refine .head (step0 _ (e_c9 _ 0 tx1 r1) rfl) ?_
    refine .head (step0 _ (e_c11 _ 0 tx1 r1) rfl) ?_
    refine .head (step0 _ (e_c12 _ 0 tx1 r1) rfl) ?_
    refine .head (step0 _ (e_c14 _ 0 tx1 r1) rfl) ?_
    refine .head (step0 _ (e_d1' _ 0 tx1 _ _ (by decide)) rfl) ?_
    refine .head (step0 _ (e_d3 _ 0 tx1 _ _ _ _) rfl) ?_
    exact .refl
  case p => decide

theorem crs_db0 (c : CkSh) (hw : c.slotW.getD 0 false = false) (hl : c.ckptLock = false) :
    wal_read.claim_read_slot slotsInst c 0#u64 0#u64 =
      ok (some .DbFile, { c with slotR := c.slotR.modify 0 (· + 1) }) := by
  have hw' : c.slotW[0]?.getD false = false := by simpa [List.getD_eq_getElem?_getD] using hw
  unfold wal_read.claim_read_slot
  simp [lift, massert, slotsInst, hw', hl]

theorem e_rb0 (s : Sys) (r : Nat) (hm : s.maxFrame = 0#u64) (hn : s.nbackfill = 0)
    (hw : s.slotW.getD 0 false = false) (hl : s.ckptLock = false) :
    rbeginStep s r = (.rbegin r, (s.setCk { s.ck with slotR := s.slotR.modify 0 (· + 1) }).updRdr r
      fun d => { d with st := .active 0 0 0 }) := by
  unfold rbeginStep
  rw [show s.ck = { s.ck with maxFrame := 0#u64 } by simp [Sys.ck, hm]]
  rw [hm, hn, show u64 0 = 0#u64 from rfl, crs_db0 _ hw hl]
  simp [Sys.ck]

theorem stepA_of {r k m sn : Nat} {s t : Sys} (h : Step gateOpts s t)
    (hr : (t.rdr r).st = .active k m sn) : StepA r k m s t :=
  ⟨h, sn, hr⟩

theorem wit_c : ∃ s s', Reach [[tx1]] 1 0 0 [1] s ∧ s.readerState 0 = .active 0 0 0 ∧
    ActiveRun 0 0 0 s s' ∧ s.written.length < s'.written.length := by
  refine ⟨?s, ?s', ?h, ?a, ?r, ?p⟩
  case h =>
    refine .head (step_of (i := 1) _ (congrArg Prod.snd (e_rb0 _ 0 rfl rfl rfl rfl)) rfl) ?_
    exact .refl
  case a => rfl
  case r =>
    refine .head (stepA_of (step0 _ (e_begin _ 0 tx1 rfl) rfl) rfl) ?_
    refine .head (stepA_of (step0 _ (e_c1 _ 0 tx1) rfl) rfl) ?_
    refine .head (stepA_of (step0 _ (e_c2 _ 0 tx1) rfl) rfl) ?_
    refine .head (stepA_of (step0 _ (e_c3 _ 0 tx1) rfl) rfl) ?_
    refine .head (stepA_of (step0 _ (e_c4 _ 0 tx1 (u32_ne0 (by decide) (by decide))) rfl) rfl) ?_
    refine .head (stepA_of (step0 _ (e_rr _ 0 tx1 rfl) rfl) rfl) ?_
    exact .refl
  case p => decide

end TursoProtocols.System.Witness
