import TursoProtocols.Proofs.Mvcc.SysTheorems
import TursoProtocols.Proofs.Mvcc.SysNoPanicCore
import TursoProtocols.Proofs.Mvcc.SysNoPanicScan

/-! # No step of the version store panics

The proof is an induction on the steps. A step that is not a panic step sets
no pc and not the garbage collection to `panicked`. Each panic step has a
premise that the lemmas of `SysNoPanicCore.lean`, `SysNoPanicScan.lean` and
`SysNoPanic.lean` refute in a reachable state. -/

open Aeneas Aeneas.Std Result
open turso_protocols TursoProtocols.MvccSys TursoProtocols.MvccSysProps

namespace TursoProtocols.Proofs.MvccSys

/-- No transaction and not the garbage collection is at `panicked`. -/
def NoPanicked (s : Sys) : Prop := (∀ y, s.pc y ≠ .panicked) ∧ s.gc ≠ .panicked

theorem runVerdict_pc_gc {s s' : Sys} {x : U64} {vd : mvcc_visibility.Verdict} {b : Bool}
    (h : runVerdict s x vd = .go (s', b)) : s'.pc = s.pc ∧ s'.gc = s.gc := by
  cases vd <;> simp [runVerdict] at h <;> obtain ⟨rfl, -⟩ := h <;> exact ⟨rfl, rfl⟩

theorem beginVisible_pc_gc {s s' : Sys} {x : U64} {v : Ver} {b : Bool}
    (h : beginVisible s x v = .go (s', b)) : s'.pc = s.pc ∧ s'.gc = s.gc := by
  unfold beginVisible at h; split at h
  · exact runVerdict_pc_gc h
  · cases h

theorem endVisible_pc_gc {s s' : Sys} {x : U64} {v : Ver} {b : Bool}
    (h : endVisible s x v = .go (s', b)) : s'.pc = s.pc ∧ s'.gc = s.gc := by
  unfold endVisible at h; split at h
  · exact runVerdict_pc_gc h
  · cases h

theorem chkFrom_ne_panicked (s : Sys) (ks : List Nat) : chkFrom s ks ≠ .panicked := by
  cases ks <;> simp [chkFrom]

theorem NoPanicked.setPc {s : Sys} {x : U64} {p : Pc} (h : NoPanicked s) (hp : p ≠ .panicked) :
    NoPanicked (s.setPc x p) := by
  refine ⟨fun y => ?_, h.2⟩
  by_cases hxy : y = x
  · subst hxy; simpa [Sys.setPc] using hp
  · simpa [Sys.setPc, hxy] using h.1 y

theorem NoPanicked.of_eq {s t : Sys} (h : NoPanicked s) (hp : t.pc = s.pc) (hg : t.gc = s.gc) :
    NoPanicked t := ⟨fun y => hp ▸ h.1 y, hg ▸ h.2⟩

theorem NoPanicked.visible {s s' : Sys} {x : U64} {p : Pc} (hs : NoPanicked s)
    (h : s'.pc = s.pc ∧ s'.gc = s.gc) (hp : p ≠ .panicked) : NoPanicked (s'.setPc x p) :=
  (hs.of_eq h.1 h.2).setPc hp

theorem NoPanicked.visibleNote {s s' : Sys} {x : U64} {p : Pc} {e : Ev} (hs : NoPanicked s)
    (h : s'.pc = s.pc ∧ s'.gc = s.gc) (hp : p ≠ .panicked) : NoPanicked ((s'.note e).setPc x p) :=
  (hs.of_eq (t := s'.note e) h.1 h.2).setPc hp

/-- An effect of `tick` sets no pc and not the garbage collection to
`panicked`. -/
theorem tick_noPanicked {s t : Sys} {x : U64} {p : Pc} (hs : NoPanicked s)
    (h : tick s x p = .go t) : NoPanicked t := by
  cases p <;> simp only [tick] at h
  all_goals (repeat' split at h)
  all_goals cases h
  all_goals first
    | (refine (hs.of_eq rfl rfl).setPc ?_; simp [chkFrom_ne_panicked])
    | (refine hs.visible (beginVisible_pc_gc ‹_›) ?_; simp)
    | (refine hs.visible (endVisible_pc_gc ‹_›) ?_; simp)
    | (refine hs.visibleNote (endVisible_pc_gc ‹_›) ?_; simp)

/-- A panic of `tick` does not occur in a reachable state. -/
theorem tick_ne_panic {ids : List U64} {s : Sys} {x : U64} (hr : Reach ids s) :
    tick s x (s.pc x) ≠ .panic := by
  intro ht
  rcases tick_panic_core hr ht with ⟨k, i, hq | hq | hq | hq⟩ | ⟨k, i, hn, ⟨vis, hq⟩ | ⟨ks, hq⟩ | ⟨ks, hq⟩⟩
  · rcases i with _ | i
    · rw [hq] at ht; simp [tick] at ht
    obtain ⟨v, hv⟩ := scan_read_some hr hq
    have hb := read_begin_no_panic hr hq hv
    rw [hq] at ht; simp only [tick, hv] at ht
    rcases hvis : beginVisible s x v with ⟨s', _ | _⟩ | _ | _ <;> simp_all
  · obtain ⟨v, hv⟩ := scan_readEnd_some hr hq
    have hb := read_end_no_panic hr hq hv
    rw [hq] at ht; simp only [tick, hv] at ht
    rcases hvis : endVisible s x v with ⟨s', _ | _⟩ | _ | _ <;> simp_all
  · rcases i with _ | i
    · rw [hq] at ht; simp [tick] at ht
    obtain ⟨v, hv⟩ := scan_delBegin_some hr hq
    have hb := del_begin_no_panic hr hq hv
    rw [hq] at ht; simp only [tick, hv] at ht
    rcases hvis : beginVisible s x v with ⟨s', _ | _⟩ | _ | _ <;> simp_all
  · obtain ⟨v, hv⟩ := scan_delEnd_some hr hq
    have hb := del_end_no_panic hr hq hv
    rw [hq] at ht; simp only [tick, hv] at ht
    rcases hvis : endVisible s x v with ⟨s', _⟩ | _ | _ <;> simp_all
  · obtain ⟨v, hv⟩ := scan_delDecide_some hr hq; rw [hn] at hv; cases hv
  · obtain ⟨v, hv⟩ := scan_chk_some hr hq; rw [hn] at hv; cases hv
  · obtain ⟨v, hv⟩ := scan_chkBegin_some hr hq; rw [hn] at hv; cases hv

theorem NoPanicked.reach {ids : List U64} {s : Sys} (h : Reach ids s) : NoPanicked s := by
  induction h with
  | refl => exact ⟨fun _ => by simp [Sys.init], by simp [Sys.init]⟩
  | tail hr hs ih =>
    cases hs with
    | begin x =>
      refine ⟨fun y => ?_, ih.2⟩
      by_cases hxy : y = x
      · subst hxy; simp [beginTx]
      · simpa [beginTx, Function.update_of_ne hxy] using ih.1 y
    | skip => exact ih
    | readStart => exact ih.setPc (by simp)
    | delStart => exact ih.setPc (by simp)
    | insert _ x k _ _ _ _ hins =>
      unfold insertVer at hins; simp only at hins
      split at hins
      · cases hins; exact ih.of_eq rfl rfl
      all_goals cases hins
    | insertPanic x k hx _ _ _ hins => exact absurd hins (insertVer_no_panic hr hx)
    | prepare _ x next _ _ _ hp =>
      unfold prepareTx at hp; split_ifs at hp
      all_goals (cases hp; exact ih.setPc (by simp))
    | preparePanic x next hx _ _ hp => exact absurd hp (prepare_no_panic hr hx)
    | commit => exact ih.setPc (by simp)
    | rollback => exact ih.setPc (by simp)
    | tick _ x _ ht => exact tick_noPanicked ih ht
    | tickPanic x _ ht => exact absurd ht (tick_ne_panic hr)
    | gcStart => exact ⟨ih.1, by simp [sampleLwm]⟩
    | gcChain => exact ⟨ih.1, by simp [gcKey]⟩
    | gcChainPanic _ l p _ _ _ _ _ _ hg => exact absurd hg (gcVersionChain_no_panic l p _)
    | gcScanEnd => exact ⟨ih.1, by simp⟩
    | gcPrune => exact ih
    | gcEnd => exact ⟨ih.1, by simp⟩

theorem no_panic_holds : no_panic := by
  intro ids s hr
  exact NoPanicked.reach hr

end TursoProtocols.Proofs.MvccSys
