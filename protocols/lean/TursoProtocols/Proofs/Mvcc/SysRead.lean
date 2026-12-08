import TursoProtocols.Proofs.Mvcc.SysFcw

/-! # A read sees the snapshot at the begin timestamp of the reader

While a read of `x` scans, it keeps a fact about each version that it passed:
the begin field takes effect after the begin of `x`, or the end field takes
effect at or before it. The read that finds a version knows that its begin field
took effect before the begin of `x` and that its end field takes effect after
it. Each later step keeps these facts while `x` has no dependency that rolled
back. A commit of `x` needs each dependency to be committed. -/

open Aeneas Aeneas.Std Result
open turso_protocols TursoProtocols.MvccSys TursoProtocols.MvccSysProps

namespace TursoProtocols.Proofs.MvccSys

/-- The field `f` takes effect after the begin of `x`, or never. -/
def Late (s : Sys) (x : U64) (f : Option Mvcc.Field) : Prop :=
  f = none ∨ (∃ t, f = some (.ts t) ∧ (s.tx x).begin.val < t.val) ∨
  ∃ d, f = some (.tx d) ∧ ((s.tx d).state = .Aborted ∨ (s.tx d).state = .Terminated ∨
    ∀ ed, (s.tx d).endTs = some ed → (s.tx x).begin.val < ed.val)

/-- The end field `f` takes effect at or before the begin of `x`. -/
def Ee (s : Sys) (x : U64) (f : Option Mvcc.Field) : Prop :=
  (∃ e, f = some (.ts e) ∧ e.val ≤ (s.tx x).begin.val) ∨
  ∃ d ed, f = some (.tx d) ∧ (s.deps x d = true ∨ isCommitted s d) ∧
    (s.tx d).endTs = some ed ∧ ed.val ≤ (s.tx x).begin.val

/-- What one step keeps about the memory of transactions. -/
structure SM (s t : Sys) : Prop where
  mo : Mono s t
  endNew : ∀ d ed, (t.tx d).endTs = some ed → (s.tx d).endTs = some ed ∨ s.clock.val ≤ ed.val
  wr : ∀ y, (s.tx y).wrote = true → (t.tx y).wrote = true
  dc : ∀ y c, (t.tx y).state = .Committed c → ∀ a, t.deps y a = true →
    ((s.tx y).state = .Committed c ∧ s.deps y a = true) ∨ isCommitted s a

theorem SM.modX {s t : Sys} {x : U64}
    (htx : ∀ y, y ≠ x → t.tx y = s.tx y) (hd : t.deps = s.deps)
    (hb : s.pc x ≠ .init → (t.tx x).begin = (s.tx x).begin)
    (he : ∀ e, (s.tx x).endTs = some e → (t.tx x).endTs = some e)
    (hen : ∀ ed, (t.tx x).endTs = some ed → (s.tx x).endTs = some ed ∨ s.clock.val ≤ ed.val)
    (hc : ∀ c, (s.tx x).state = .Committed c → (t.tx x).state = .Committed c)
    (ha : (s.tx x).state = .Aborted ∨ (s.tx x).state = .Terminated →
      (t.tx x).state = .Aborted ∨ (t.tx x).state = .Terminated)
    (hw : (s.tx x).wrote = true → (t.tx x).wrote = true)
    (hdc : ∀ c, (t.tx x).state = .Committed c →
      (s.tx x).state = .Committed c ∨ ∀ a, s.deps x a = true → isCommitted s a) : SM s t := by
  refine ⟨⟨fun y hy => ?_, fun y e h => ?_, fun y a h => by rw [hd]; exact h, fun a c h => ?_,
    fun a h => ?_⟩, fun d ed h => ?_, fun y h => ?_, fun y c h a hda => ?_⟩
  · by_cases hyx : y = x
    · subst hyx; exact hb hy
    · rw [htx y hyx]
  · by_cases hyx : y = x
    · subst hyx; exact he e h
    · rw [htx y hyx]; exact h
  · by_cases hyx : a = x
    · subst hyx; exact hc c h
    · rw [htx a hyx]; exact h
  · by_cases hyx : a = x
    · subst hyx; exact ha h
    · rw [htx a hyx]; exact h
  · by_cases hyx : d = x
    · subst hyx; exact hen ed h
    · rw [htx d hyx] at h; exact Or.inl h
  · by_cases hyx : y = x
    · subst hyx; exact hw h
    · rw [htx y hyx]; exact h
  · rw [hd] at hda
    by_cases hyx : y = x
    · subst hyx
      rcases hdc c h with h1 | h1
      · exact Or.inl ⟨h1, hda⟩
      · exact Or.inr (h1 a hda)
    · rw [htx y hyx] at h; exact Or.inl ⟨h, hda⟩

theorem SM.same {s t : Sys} (ht : t.tx = s.tx) (hg : ∀ y a, s.deps y a = true → t.deps y a = true)
    (hf : ∀ y, t.deps y = s.deps y ∨ ∀ c, (s.tx y).state ≠ .Committed c) : SM s t := by
  refine ⟨⟨fun y _ => by rw [ht], fun y e h => by rw [ht]; exact h, hg,
    fun a c h => by rw [ht]; exact h, fun a h => by rw [ht]; exact h⟩,
    fun d ed h => by rw [ht] at h; exact Or.inl h, fun y h => by rw [ht]; exact h,
    fun y c h a hda => ?_⟩
  rw [ht] at h
  rcases hf y with h1 | h1
  · rw [h1] at hda; exact Or.inl ⟨h, hda⟩
  · exact absurd h (h1 c)

theorem Late.mono {s t : Sys} {x : U64} {f : Option Mvcc.Field} (sm : SM s t) (htu : TU s)
    (hx : s.pc x ≠ .init) (h : Late s x f) : Late t x f := by
  have hb := htu.beginLt x hx
  unfold Late at *; rw [sm.mo.begin x hx]
  rcases h with h | ⟨u, h1, h2⟩ | ⟨d, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨u, h1, h2⟩)
  · refine Or.inr (Or.inr ⟨d, h1, ?_⟩)
    rcases h2 with h2 | h2 | h2
    · rcases sm.mo.ab d (Or.inl h2) with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3)
    · rcases sm.mo.ab d (Or.inr h2) with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3)
    · refine Or.inr (Or.inr fun ed hed => ?_)
      rcases sm.endNew d ed hed with h3 | h3
      · exact h2 ed h3
      · omega

theorem Ee.mono {s t : Sys} {x : U64} {f : Option Mvcc.Field} (mo : Mono s t)
    (hx : s.pc x ≠ .init) (h : Ee s x f) : Ee t x f := by
  unfold Ee at *; rw [mo.begin x hx]
  rcases h with h | ⟨d, ed, h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨d, ed, h1, h2.imp (mo.dg _ _) mo.isC, mo.endTs _ _ h3, h4⟩

theorem bv_ee {s : Sys} {x : U64} {f : Option Mvcc.Field} (h : BeginVis s x f)
    (hne : f ≠ some (.tx x)) : EndEarly s x f := by
  rcases h with h | ⟨t, h1, h2⟩ | ⟨a, ea, h1, -, h3, h4, h5⟩
  · exact absurd h hne
  · exact Or.inl ⟨t, h1, h2⟩
  · exact Or.inr ⟨a, ea, h1, h3, h4, h5⟩

theorem bv_false {s s' : Sys} {x : U64} {v : Ver} (hb : beginVisible s x v = .go (s', false))
    (hlive : ∀ d, v.begin = some (.tx d) → s.live d = true)
    (hb4 : ∀ a, (s.tx a).state = .Active → (s.tx a).endTs = none)
    (hb4p : ∀ a e, (s.tx a).state = .Preparing e → (s.tx a).endTs = some e)
    (hb4c : ∀ a e, (s.tx a).state = .Committed e → (s.tx a).endTs = some e) :
    Late s x v.begin := by
  unfold beginVisible at hb
  rcases hv : v.begin with _ | ⟨t⟩ | ⟨d⟩
  · exact Or.inl rfl
  · rw [hv] at hb
    simp only [Mvcc.markOf, mvcc_visibility.begin_visible, mvcc_visibility.visible_after] at hb
    split_ifs at hb with h1 h2 <;> simp [Result.match.ok, runVerdict] at hb
    refine Or.inr (Or.inl ⟨t, rfl, ?_⟩)
    simp [Sys.reader] at h1 h2
    omega
  · rw [hv] at hb
    have hl := hlive d hv
    simp only [Mvcc.markOf, Sys.table, hl, ite_true, mvcc_visibility.begin_visible] at hb
    refine Or.inr (Or.inr ⟨d, rfl, ?_⟩)
    cases hst : (s.tx d).state with
    | Active => exact Or.inr (Or.inr fun ed hed => by rw [hb4 d hst] at hed; cases hed)
    | Preparing e =>
      rw [hst] at hb; simp only at hb
      split_ifs at hb with h1 h2 h3 <;> simp [Result.match.ok, runVerdict] at hb
      refine Or.inr (Or.inr fun ed hed => ?_)
      rw [hb4p d e hst] at hed; cases hed
      simp [Sys.reader] at h2 h3
      omega
    | Aborted => exact Or.inl rfl
    | Terminated => exact Or.inr (Or.inl rfl)
    | Committed c =>
      rw [hst] at hb; simp only [mvcc_visibility.visible_after] at hb
      split_ifs at hb with h1 h2 <;> simp [Result.match.ok, runVerdict] at hb
      refine Or.inr (Or.inr fun ed hed => ?_)
      rw [hb4c d c hst] at hed; cases hed
      simp [Sys.reader] at h1 h2
      omega

theorem ev_late {s s' : Sys} {x : U64} {v : Ver} (hb : endVisible s x v = .go (s', true))
    (hlive : ∀ d, v.end = some (.tx d) → s.live d = true)
    (hb4 : ∀ a, (s.tx a).state = .Active → (s.tx a).endTs = none)
    (hb4p : ∀ a e, (s.tx a).state = .Preparing e → (s.tx a).endTs = some e)
    (hb4c : ∀ a e, (s.tx a).state = .Committed e → (s.tx a).endTs = some e) :
    Late s x v.end := by
  have hts := ev_true hb
  unfold endVisible at hb
  rcases hv : v.end with _ | ⟨t⟩ | ⟨d⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨t, rfl, hts t hv⟩)
  · rw [hv] at hb
    have hl := hlive d hv
    simp only [Mvcc.markOf, Sys.table, hl, ite_true, mvcc_visibility.end_visible] at hb
    refine Or.inr (Or.inr ⟨d, rfl, ?_⟩)
    cases hst : (s.tx d).state with
    | Active => exact Or.inr (Or.inr fun ed hed => by rw [hb4 d hst] at hed; cases hed)
    | Preparing e =>
      rw [hst] at hb; simp only at hb
      split_ifs at hb with h1 h2 <;> simp [Result.match.ok, runVerdict] at hb
      refine Or.inr (Or.inr fun ed hed => ?_)
      rw [hb4p d e hst] at hed; cases hed
      simp [Sys.reader] at h2
      exact h2
    | Aborted => exact Or.inl rfl
    | Terminated => exact Or.inr (Or.inl rfl)
    | Committed c =>
      rw [hst] at hb; simp only [mvcc_visibility.hidden_after] at hb
      split_ifs at hb with h1 <;> simp [Result.match.ok, runVerdict] at hb
      refine Or.inr (Or.inr fun ed hed => ?_)
      rw [hb4c d c hst] at hed; cases hed
      simp [Sys.reader] at h1
      exact h1

theorem ev_ee {s s' : Sys} {x : U64} {v : Ver} (hb : endVisible s x v = .go (s', false))
    (hlive : ∀ d, v.end = some (.tx d) → s.live d = true)
    (hb4p : ∀ a e, (s.tx a).state = .Preparing e → (s.tx a).endTs = some e)
    (hb4c : ∀ a e, (s.tx a).state = .Committed e → (s.tx a).endTs = some e)
    (hne : v.end ≠ some (.tx x)) : Ee s' x v.end := by
  unfold endVisible at hb
  rcases hv : v.end with _ | ⟨t⟩ | ⟨d⟩
  · rw [hv] at hb
    simp [Mvcc.markOf, mvcc_visibility.end_visible, Result.match.ok, runVerdict] at hb
  · rw [hv] at hb
    simp only [Mvcc.markOf, mvcc_visibility.end_visible, mvcc_visibility.hidden_after] at hb
    split_ifs at hb with h1 <;> simp [Result.match.ok, runVerdict] at hb
    obtain ⟨rfl, -⟩ := hb
    simp [Sys.reader] at h1
    exact Or.inl ⟨t, rfl, h1⟩
  · rw [hv] at hb
    have hl := hlive d hv
    have hdx : d ≠ x := fun e => hne (by rw [hv, e])
    simp only [Mvcc.markOf, Sys.table, hl, ite_true, mvcc_visibility.end_visible] at hb
    cases hst : (s.tx d).state with
    | Active =>
      rw [hst] at hb; simp only at hb
      split_ifs at hb with h1 <;> simp [Result.match.ok, runVerdict] at hb
      simp only [Sys.reader, bne_iff_ne, ne_eq, Decidable.not_not] at h1; exact absurd h1.symm hdx
    | Preparing e =>
      rw [hst] at hb; simp only at hb
      split_ifs at hb with h1 h2 <;> simp [Result.match.ok, runVerdict] at hb
      obtain ⟨rfl, -⟩ := hb
      simp [Sys.reader] at h2
      exact Or.inr ⟨d, e, rfl, Or.inl (by simp), hb4p d e hst, h2⟩
    | Aborted => rw [hst] at hb; simp [Result.match.ok, runVerdict] at hb
    | Terminated => rw [hst] at hb; simp [Result.match.ok, runVerdict] at hb
    | Committed c =>
      rw [hst] at hb; simp only [mvcc_visibility.hidden_after] at hb
      split_ifs at hb with h1 <;> simp [Result.match.ok, runVerdict] at hb
      obtain ⟨rfl, -⟩ := hb
      simp [Sys.reader] at h1
      exact Or.inr ⟨d, c, rfl, Or.inr ⟨c, hst⟩, hb4c d c hst, h1⟩

theorem SM.wrote {s t : Sys} {x : U64}
    (htx : t.tx = Function.update s.tx x { s.tx x with wrote := true }) (hd : t.deps = s.deps) :
    SM s t :=
  SM.modX (x := x) (fun y hy => by rw [htx]; simp [hy]) hd (fun _ => by rw [htx]; simp)
    (fun e h => by rw [htx]; simpa using h) (fun ed h => by rw [htx] at h; simp at h; exact Or.inl h)
    (fun c h => by rw [htx]; simpa using h) (fun h => by rw [htx]; simpa using h)
    (fun _ => by rw [htx]; simp) (fun c h => by rw [htx] at h; simp at h; exact Or.inl h)

theorem rv_lp {s s' : Sys} {x : U64} {vd : mvcc_visibility.Verdict} {b : Bool}
    (h : runVerdict s x vd = .go (s', b)) :
    s'.log = s.log ∧ s'.pc = s.pc ∧ ∀ y, y ≠ x → s'.deps y = s.deps y := by
  cases vd <;> simp [runVerdict] at h <;> obtain ⟨rfl, -⟩ := h <;>
    exact ⟨rfl, rfl, fun y hy => by simp [Function.update_of_ne hy]⟩

theorem bvis_lp {s s' : Sys} {x : U64} {v : Ver} {b : Bool}
    (h : beginVisible s x v = .go (s', b)) :
    s'.log = s.log ∧ s'.pc = s.pc ∧ ∀ y, y ≠ x → s'.deps y = s.deps y := by
  unfold beginVisible at h; split at h
  · exact rv_lp h
  · cases h

theorem evis_lp {s s' : Sys} {x : U64} {v : Ver} {b : Bool}
    (h : endVisible s x v = .go (s', b)) :
    s'.log = s.log ∧ s'.pc = s.pc ∧ ∀ y, y ≠ x → s'.deps y = s.deps y := by
  unfold endVisible at h; split at h
  · exact rv_lp h
  · cases h

theorem dgu {s : Sys} {x a : U64} : ∀ y a', s.deps y a' = true →
    Function.update s.deps x (Function.update (s.deps x) a true) y a' = true := by
  intro y a' hy
  by_cases hyx : y = x
  · subst hyx; simp only [Function.update_self, Function.update_apply]; split_ifs <;> simp_all
  · simp [Function.update_apply, hyx, hy]

theorem deps_fin {s t : Sys} {x : U64} (hA : ∀ c, (s.tx x).state ≠ .Committed c)
    (hg : ∀ y a, s.deps y a = true → t.deps y a = true)
    (ho : ∀ y, y ≠ x → t.deps y = s.deps y) :
    (∀ y a, s.deps y a = true → t.deps y a = true) ∧
    ∀ y, t.deps y = s.deps y ∨ ∀ c, (s.tx y).state ≠ .Committed c := by
  refine ⟨hg, fun y => ?_⟩
  by_cases hy : y = x
  · right; subst hy; exact hA
  · exact Or.inl (ho y hy)

/-- A tick changes only the dependencies of `x`, and only at a scan. -/
theorem tick_deps {s t : Sys} {x : U64} {p : Pc} (hst : PcSt p (s.tx x).state)
    (h : tick s x p = .go t) :
    (∀ y a, s.deps y a = true → t.deps y a = true) ∧
    ∀ y, t.deps y = s.deps y ∨ ∀ c, (s.tx y).state ≠ .Committed c := by
  cases p <;> simp only [tick] at h
  all_goals (repeat' split at h)
  all_goals cases h
  all_goals first
    | exact ⟨fun _ _ h => h, fun _ => Or.inl rfl⟩
    | exact deps_fin (x := x) (fun c hc => by simp only [PcSt] at hst; rw [hst] at hc; cases hc) (beginVisible_move ‹beginVisible _ _ _ = _› _).dg
        (fun y hy => by simpa [Sys.setPc] using (bvis_lp ‹beginVisible _ _ _ = _›).2.2 y hy)
    | exact deps_fin (x := x) (fun c hc => by simp only [PcSt] at hst; rw [hst] at hc; cases hc) ((endVisible_move ‹endVisible _ _ _ = _› _).2 _ _).dg
        (fun y hy => by simpa [Sys.setPc, Sys.note] using (evis_lp ‹endVisible _ _ _ = _›).2.2 y hy)
    | exact deps_fin (x := x) (fun c hc => by simp only [PcSt] at hst; rw [hst] at hc; cases hc) (endVisible_move ‹endVisible _ _ _ = _› _).1.dg
        (fun y hy => by simpa [Sys.setPc] using (evis_lp ‹endVisible _ _ _ = _›).2.2 y hy)
    | exact deps_fin (x := x) (fun c hc => by obtain ⟨e, he⟩ := hst; rw [hc] at he; cases he) dgu
        (fun y hy => by simp [Sys.setPc, Function.update_of_ne hy])
    | (exfalso; simp_all)

theorem SM.tickDelDecide {s t : Sys} {x : U64} {i : Nat} {vis : Bool}
    (ht : tick s x (.delDecide i vis) = .go t) : SM s t := by
  have same : SM s (s.setPc x .idle) := SM.same rfl (fun _ _ h => h) (fun _ => Or.inl rfl)
  simp only [tick] at ht
  rcases hv : s.chain[i]? with _ | v <;> simp only [hv] at ht
  · cases ht
  split at ht
  · split at ht
    · cases ht; exact same
    · cases ht; exact SM.wrote rfl rfl
    · cases ht; exact SM.same rfl (fun _ _ h => h) (fun _ => Or.inl rfl)
    · cases ht
  · cases ht

theorem SM.step {ids : List U64} {s t : Sys} (hi : Inv s) (hs : Step ids s t) : SM s t := by
  have same : ∀ q, SM s q → SM s q := fun _ h => h
  have triv : ∀ x p, SM s (s.setPc x p) := fun _ _ => SM.same rfl (fun _ _ h => h) (fun _ => Or.inl rfl)
  cases hs with
  | begin x next _ hx _ =>
    have h0 := hi.initTx x hx
    refine SM.modX (x := x) (fun y hy => by simp [beginTx, Function.update_of_ne hy]) rfl
      (fun h => absurd hx h) ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [beginTx, h0, Tx.empty]
  | skip next _ => exact SM.same rfl (fun _ _ h => h) (fun _ => Or.inl rfl)
  | readStart x _ _ _ => exact triv _ _
  | delStart x _ _ _ => exact triv _ _
  | insert _ x _ _ _ _ hi' =>
    obtain ⟨k, _, rfl⟩ := insertVer_eq hi'
    exact SM.wrote rfl rfl
  | insertPanic x _ => exact triv _ _
  | prepare _ x next _ hact _ hp =>
    unfold prepareTx at hp
    by_cases hb : s.clock ≤ (s.tx x).begin
    · simp [hb] at hp
    simp only [hb, ite_false] at hp
    cases hp
    have he := (hi.b4 x).1 hact
    refine SM.modX (x := x) (fun y hy => by simp [Sys.setPc, Sys.modTx, hy]) rfl
      (fun _ => by simp [Sys.setPc, Sys.modTx]) (fun e h => by rw [he] at h; cases h)
      (fun ed h => by simp [Sys.setPc, Sys.modTx] at h; subst h; exact Or.inr (le_refl _))
      (fun c h => by rw [hact] at h; cases h) (fun h => by rw [hact] at h; simp at h)
      (fun _ => by simp [Sys.setPc, Sys.modTx]; assumption) (fun c h => by simp [Sys.setPc, Sys.modTx] at h)
  | preparePanic x _ _ => exact triv _ _
  | commit x e _ hxe hdeps =>
    refine SM.modX (x := x) (fun y hy => by simp [Sys.setPc, Sys.modTx, hy]) rfl
      (fun _ => by simp [Sys.setPc, Sys.modTx]) (fun e h => by simp [Sys.setPc, Sys.modTx]; exact h)
      (fun ed h => by simp [Sys.setPc, Sys.modTx] at h; exact Or.inl h)
      (fun c h => by rw [hxe] at h; cases h) (fun h => by rw [hxe] at h; simp at h)
      (fun _ => by simp [Sys.setPc, Sys.modTx]; assumption) (fun c _ => Or.inr hdeps)
  | rollback x _ _ hnc =>
    refine SM.modX (x := x) (fun y hy => by simp [Sys.setPc, Sys.modTx, hy]) rfl
      (fun _ => by simp [Sys.setPc, Sys.modTx]) (fun e h => by simp [Sys.setPc, Sys.modTx]; exact h)
      (fun ed h => by simp [Sys.setPc, Sys.modTx] at h; exact Or.inl h)
      (fun c h => absurd h (hnc c)) (fun _ => by simp [Sys.setPc, Sys.modTx])
      (fun _ => by simp [Sys.setPc, Sys.modTx]; assumption) (fun c h => by simp [Sys.setPc, Sys.modTx] at h)
  | tick _ x hlk ht =>
    have hst := hi.pcst x
    generalize hq : s.pc x = q at hlk ht hst
    cases q with
    | delDecide i vis => exact SM.tickDelDecide ht
    | rewrite =>
      obtain ⟨e, he⟩ := hst
      simp only [tick, he, rewriteChain_eq] at ht
      cases ht; exact SM.same rfl (fun _ _ h => h) (fun _ => Or.inl rfl)
    | rbChain =>
      simp only [tick, rollbackChain_eq] at ht
      cases ht; exact SM.same rfl (fun _ _ h => h) (fun _ => Or.inl rfl)
    | terminate =>
      simp only [tick] at ht; cases ht
      have hab : (s.tx x).state = .Aborted := hst
      refine SM.modX (x := x) (fun y hy => by simp [Sys.setPc, Sys.modTx, hy]) rfl
        (fun _ => by simp [Sys.setPc, Sys.modTx]) (fun e h => by simp [Sys.setPc, Sys.modTx]; exact h)
        (fun ed h => by simp [Sys.setPc, Sys.modTx] at h; exact Or.inl h)
        (fun c h => by rw [hab] at h; cases h) (fun _ => by simp [Sys.setPc, Sys.modTx])
        (fun _ => by simp [Sys.setPc, Sys.modTx]; assumption)
        (fun c h => by simp [Sys.setPc, Sys.modTx] at h)
    | finishing =>
      simp only [tick] at ht; cases ht
      exact SM.same rfl (fun _ _ h => h) (fun _ => Or.inl rfl)
    | _ =>
      obtain ⟨h1, -⟩ := tick_same ht (by simp) (by simp) (by simp) (by simp)
      obtain ⟨h2, h3⟩ := tick_deps hst ht
      exact SM.same h1 h2 h3
  | tickPanic x _ _ => exact triv _ _

theorem step_pcI {ids : List U64} {s t : Sys} (hs : Step ids s t) (z : U64)
    (hz : s.pc z ≠ .init) : t.pc z ≠ .init := by
  cases hs with
  | tick _ x _ ht => exact fun h => hz ((tick_frame rfl ht).pc z |>.1 h)
  | insert _ x _ _ _ _ hi =>
    obtain ⟨k, -, rfl⟩ := insertVer_eq hi; simpa [Sys.modTx] using hz
  | prepare _ x next _ _ _ hp =>
    unfold prepareTx at hp; split at hp
    · cases hp
    · cases hp; simp only [Sys.setPc, Sys.modTx, Function.update_apply]; split_ifs <;> simp_all
  | begin x next _ _ _ =>
    simp only [beginTx, Function.update_apply]; split_ifs <;> simp_all
  | skip next _ => exact hz
  | _ => simp only [Sys.setPc, Sys.modTx, Function.update_apply]; split_ifs <;> simp_all

/-! ## The read invariant -/

/-- What a read of `x` that gave `r` knows about the chain `ch`. -/
def Snap (s : Sys) (ch : List Ver) (x : U64) (r : Option Nat) : Prop :=
  (∀ i, r = some i → ∃ v ∈ ch, v.id = i ∧ EndEarly s x v.begin ∧ Late s x v.end) ∧
  (r = none → ∀ v ∈ ch, Late s x v.begin ∨ Ee s x v.end)

/-- What the read scan of `x` knows at its place. -/
def Scan (s : Sys) (x : U64) : Pc → Prop
  | .read n => ∀ j v, n ≤ j → s.chain[j]? = some v → Late s x v.begin ∨ Ee s x v.end
  | .readEnd i => (∀ j v, i < j → s.chain[j]? = some v → Late s x v.begin ∨ Ee s x v.end) ∧
      ∃ v, s.chain[i]? = some v ∧ EndEarly s x v.begin
  | _ => True

structure RInv (s : Sys) : Prop where
  ne : ∀ x r w, Ev.read x r w ∈ s.log → s.pc x ≠ .init
  snap : ∀ x r, Ev.read x r false ∈ s.log → ¬ blocked s x → Snap s s.chain x r
  dc : ∀ y c, (s.tx y).state = .Committed c → ∀ a, s.deps y a = true → isCommitted s a
  scan : ∀ x, (s.tx x).wrote = false → ¬ blocked s x → Scan s x (s.pc x)

theorem RInv.init : RInv Sys.init where
  ne _ _ _ h := by simp [Sys.init] at h
  snap _ _ h := by simp [Sys.init] at h
  dc _ _ h := by simp [Sys.init, Tx.empty] at h
  scan _ _ _ := by simp [Sys.init, Scan]

theorem scan_triv {s : Sys} {x : U64} {p : Pc} (h : ∀ n, p ≠ .read n ∧ p ≠ .readEnd n) :
    Scan s x p := by
  cases p with
  | read n => exact absurd rfl (h n).1
  | readEnd n => exact absurd rfl (h n).2
  | _ => trivial

theorem Mono.setPc (s : Sys) (x : U64) (p : Pc) : Mono s (s.setPc x p) :=
  ⟨fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩

theorem Mono.noteSetPc (s : Sys) (e : Ev) (x : U64) (p : Pc) : Mono s ((s.note e).setPc x p) :=
  ⟨fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩

theorem SM.wrF {s t : Sys} (sm : SM s t) {z : U64} (hw : (t.tx z).wrote = false) :
    (s.tx z).wrote = false := by
  cases hs : (s.tx z).wrote
  · rfl
  · rw [sm.wr z hs] at hw; cases hw

theorem SM.nb {s t : Sys} (sm : SM s t) {z : U64} (hb : ¬ blocked t z) : ¬ blocked s z :=
  fun h => hb (sm.mo.blocked h)

theorem Snap.mono {s t : Sys} {ch : List Ver} {x : U64} {r : Option Nat} (sm : SM s t) (htu : TU s)
    (hx : s.pc x ≠ .init) (h : Snap s ch x r) : Snap t ch x r :=
  ⟨fun i hi => let ⟨v, hv, h1, h2, h3⟩ := h.1 i hi
     ⟨v, hv, h1, sm.mo.endEarly hx h2, Late.mono sm htu hx h3⟩,
   fun hr v hv => (h.2 hr v hv).imp (Late.mono sm htu hx) (Ee.mono sm.mo hx)⟩

theorem Scan.mono {s t : Sys} {x : U64} {p : Pc} (sm : SM s t) (htu : TU s)
    (hc : t.chain = s.chain) (hp : s.pc x = p) (h : Scan s x p) : Scan t x p := by
  cases p with
  | read n =>
    have hx : s.pc x ≠ .init := by rw [hp]; simp
    intro j v hj hv; rw [hc] at hv
    exact (h j v hj hv).imp (Late.mono sm htu hx) (Ee.mono sm.mo hx)
  | readEnd i =>
    have hx : s.pc x ≠ .init := by rw [hp]; simp
    obtain ⟨h1, v, h2, h3⟩ := h
    refine ⟨fun j u hj hu => ?_, v, by rw [hc]; exact h2, sm.mo.endEarly hx h3⟩
    rw [hc] at hu
    exact (h1 j u hj hu).imp (Late.mono sm htu hx) (Ee.mono sm.mo hx)
  | _ => trivial

theorem RInv.dcStep {s t : Sys} (h : RInv s) (sm : SM s t) :
    ∀ y c, (t.tx y).state = .Committed c → ∀ a, t.deps y a = true → isCommitted t a := by
  intro y c hc a ha
  rcases sm.dc y c hc a ha with ⟨h1, h2⟩ | h1
  · exact sm.mo.isC (h.dc y c h1 a h2)
  · exact sm.mo.isC h1

/-- A step that keeps the chain and moves only `x`. -/
theorem RInv.quiet {s t : Sys} {x : U64} (h : RInv s) (hi : Inv s) (sm : SM s t)
    (hpcI : ∀ z, s.pc z ≠ .init → t.pc z ≠ .init) (hc : t.chain = s.chain)
    (hpc : ∀ z, z ≠ x → t.pc z = s.pc z)
    (hlog : ∀ z r w, Ev.read z r w ∈ t.log → Ev.read z r w ∈ s.log ∨
      (z = x ∧ t.pc x ≠ .init ∧ (w = false → ¬ blocked t x → Snap t t.chain x r)))
    (hx : (t.tx x).wrote = false → ¬ blocked t x → Scan t x (t.pc x)) : RInv t where
  ne z r w hz := by
    rcases hlog z r w hz with h1 | ⟨rfl, h2, -⟩
    · exact hpcI z (h.ne z r w h1)
    · exact h2
  snap z r hz hb := by
    rcases hlog z r false hz with h1 | ⟨rfl, -, h2⟩
    · rw [hc]; exact (h.snap z r h1 (sm.nb hb)).mono sm hi.tu (h.ne z r false h1)
    · exact h2 rfl hb
  dc := h.dcStep sm
  scan z hw hb := by
    by_cases hzx : z = x
    · subst hzx; exact hx hw hb
    · rw [hpc z hzx]
      exact (h.scan z (sm.wrF hw) (sm.nb hb)).mono sm hi.tu hc rfl

/-- A step that changes the chain while no scan reads it. -/
theorem RInv.chg {s t : Sys} (h : RInv s) (hi : Inv s) (sm : SM s t)
    (hpcI : ∀ z, s.pc z ≠ .init → t.pc z ≠ .init) (hlog : t.log = s.log)
    (hrd : ∀ z, readerAt (t.pc z) = false)
    (hsnap : ∀ z r, ¬ blocked t z → Snap t s.chain z r → Snap t t.chain z r) : RInv t where
  ne z r w hz := hpcI z (h.ne z r w (hlog ▸ hz))
  snap z r hz hb := by
    rw [hlog] at hz
    exact hsnap z r hb ((h.snap z r hz (sm.nb hb)).mono sm hi.tu (h.ne z r false hz))
  dc := h.dcStep sm
  scan z _ _ := by
    have := hrd z
    exact scan_triv fun n => ⟨fun e => by rw [e] at this; simp [readerAt] at this,
      fun e => by rw [e] at this; simp [readerAt] at this⟩

/-! ## The chain changes -/

theorem Snap.sub {t : Sys} {ch ch' : List Ver} {x : U64} {r : Option Nat}
    (h1 : ∀ v ∈ ch, v ∈ ch') (h2 : ∀ v ∈ ch', v ∈ ch ∨ Late t x v.begin) (h : Snap t ch x r) :
    Snap t ch' x r :=
  ⟨fun i hi => let ⟨v, hv, h3⟩ := h.1 i hi; ⟨v, h1 v hv, h3⟩,
   fun hr v hv => (h2 v hv).elim (h.2 hr v) Or.inl⟩

theorem Snap.mark {s t : Sys} {x z : U64} {i : Nat} {v : Ver} {r : Option Nat}
    (hv : s.chain[i]? = some v) (hct : t.chain = s.chain.set i { v with «end» := some (.tx x) })
    (hlx : Late t z (some (.tx x))) (hnee : ¬ Ee t z v.end)
    (h : Snap t s.chain z r) : Snap t t.chain z r := by
  have hil : i < s.chain.length := (List.getElem?_eq_some_iff.1 hv).1
  rw [hct]
  refine ⟨fun j hj => ?_, fun hr u hu => ?_⟩
  · obtain ⟨u, hu, h1, h2, h3⟩ := h.1 j hj
    rcases mem_set_or (a := { v with «end» := some (.tx x) }) hv hu with hu2 | hu2
    · exact ⟨u, hu2, h1, h2, h3⟩
    · subst hu2
      exact ⟨{ u with «end» := some (.tx x) },
        mem_of_get (l := s.chain.set i { u with «end» := some (.tx x) }) (i := i)
          (List.getElem?_set_self hil), h1, h2, hlx⟩
  · rcases List.mem_or_eq_of_mem_set hu with hu2 | hu2
    · exact h.2 hr u hu2
    · subst hu2
      rcases h.2 hr v (mem_of_get hv) with h1 | h1
      · exact Or.inl h1
      · exact absurd h1 hnee

theorem late_rwF {t : Sys} {x e z : U64} (hst : (t.tx x).state = .Committed e)
    (hen : (t.tx x).endTs = some e) {f : Option Mvcc.Field} (h : Late t z f) :
    Late t z (rwF x e f) := by
  rcases f with _ | ⟨c⟩ | ⟨y⟩
  · exact h
  · exact h
  · simp only [rwF]
    split_ifs with hyx
    · subst hyx
      rcases h with h | ⟨u, h, -⟩ | ⟨d, h, h2⟩
      · cases h
      · cases h
      · cases h
        rcases h2 with h2 | h2 | h2
        · rw [hst] at h2; cases h2
        · rw [hst] at h2; cases h2
        · exact Or.inr (Or.inl ⟨e, rfl, h2 e hen⟩)
    · exact h

theorem ee_rwF {t : Sys} {x e z : U64} (hst : (t.tx x).state = .Committed e)
    (hen : (t.tx x).endTs = some e) {f : Option Mvcc.Field} (h : Ee t z f) :
    Ee t z (rwF x e f) := by
  rcases f with _ | ⟨c⟩ | ⟨y⟩
  · exact h
  · exact h
  · simp only [rwF]
    split_ifs with hyx
    · subst hyx
      rcases h with ⟨u, h, -⟩ | ⟨d, ed, h, -, h3, h4⟩
      · cases h
      · cases h
        rw [hen] at h3; cases h3
        exact Or.inl ⟨e, rfl, h4⟩
    · exact h

theorem endEarly_rwF {t : Sys} {x e z : U64} (hst : (t.tx x).state = .Committed e)
    (hen : (t.tx x).endTs = some e) {f : Option Mvcc.Field} (h : EndEarly t z f) :
    EndEarly t z (rwF x e f) := by
  rcases f with _ | ⟨c⟩ | ⟨y⟩
  · exact h
  · exact h
  · simp only [rwF]
    split_ifs with hyx
    · subst hyx
      rcases h with ⟨u, h, -⟩ | ⟨d, ed, h, -, h3, h4⟩
      · cases h
      · cases h
        rw [hen] at h3; cases h3
        exact Or.inl ⟨e, rfl, h4⟩
    · exact h

theorem Snap.rw {t : Sys} {ch : List Ver} {x e z : U64} {r : Option Nat}
    (hst : (t.tx x).state = .Committed e) (hen : (t.tx x).endTs = some e)
    (h : Snap t ch z r) : Snap t (rwC x e ch) z r :=
  ⟨fun i hi => let ⟨v, hv, h1, h2, h3⟩ := h.1 i hi
     ⟨⟨v.id, rwF x e v.begin, rwF x e v.end⟩, by unfold rwC; exact List.mem_map_of_mem hv, h1,
       endEarly_rwF hst hen h2, late_rwF hst hen h3⟩,
   fun hr v' hv' => by
     obtain ⟨v, hv, rfl⟩ := mem_rwC hv'
     exact (h.2 hr v hv).imp (late_rwF hst hen) (ee_rwF hst hen)⟩

theorem noDep {t : Sys} {x z : U64} (hab : (t.tx x).state = .Aborted) (hb : ¬ blocked t z)
    (h : t.deps z x = true ∨ isCommitted t x) : False := by
  rcases h with h | ⟨c, hc⟩
  · exact hb ⟨x, h, Or.inl hab⟩
  · rw [hab] at hc; cases hc

theorem clrEnd_id (x : U64) (u : Ver) : (clrEnd x u).id = u.id := by
  unfold clrEnd; split <;> rfl

theorem Snap.rb {t : Sys} {ch : List Ver} {x z : U64} {r : Option Nat}
    (hab : (t.tx x).state = .Aborted) (hb : ¬ blocked t z)
    (h : Snap t ch z r) : Snap t (rbC x ch) z r := by
  refine ⟨fun i hi => ?_, fun hr w hw => ?_⟩
  · obtain ⟨v, hv, h1, h2, h3⟩ := h.1 i hi
    have hnb : isTxOf x v.begin = false := by
      cases hh : isTxOf x v.begin
      · rfl
      · exfalso
        rw [isTxOf_iff.1 hh] at h2
        rcases h2 with ⟨u, h2, -⟩ | ⟨d, ed, h2, h4, -⟩
        · cases h2
        · cases h2; exact noDep hab hb h4
    refine ⟨clrEnd x v, mem_rbC' hv hnb, by rw [clrEnd_id]; exact h1, by rw [clrEnd_begin]; exact h2, ?_⟩
    rcases clrEnd_end (x := x) (u := v) with h4 | ⟨h4, -⟩
    · rw [h4]; exact h3
    · rw [h4]; exact Or.inl rfl
  · obtain ⟨u, hu, -, rfl⟩ := mem_rbC hw
    rw [clrEnd_begin]
    rcases h.2 hr u hu with h1 | h1
    · exact Or.inl h1
    · right
      rcases clrEnd_end (x := x) (u := u) with h4 | ⟨-, h4⟩
      · rw [h4]; exact h1
      · exfalso
        rw [h4] at h1
        rcases h1 with ⟨e, h1, -⟩ | ⟨d, ed, h1, h2, -⟩
        · cases h1
        · cases h1; exact noDep hab hb h2


/-! ## One step -/

/-- A tick moves only `x`, and only a read scan logs a read of `x`. -/
theorem tick_lp {s t : Sys} {x : U64} {p : Pc} (h : tick s x p = .go t) :
    (∀ z, z ≠ x → t.pc z = s.pc z) ∧
    (∀ z r w, Ev.read z r w ∈ t.log → Ev.read z r w ∈ s.log ∨
      (z = x ∧ (p = .read 0 ∨ ∃ i, p = .readEnd i))) ∧
    (∀ n, t.pc x = .read n ∨ t.pc x = .readEnd n → ∃ m, p = .read m ∨ p = .readEnd m) := by
  cases p <;> simp only [tick] at h
  all_goals (repeat' split at h)
  all_goals cases h
  all_goals first
    | ((refine ⟨fun z hz => ?_, fun z r w hm => ?_, fun n hn => ?_⟩ <;>
        simp_all [Sys.setPc, Sys.note, Sys.modTx, removeTx]); done)
    | (have hb := bvis_lp ‹beginVisible _ _ _ = _›
       (refine ⟨fun z hz => ?_, fun z r w hm => ?_, fun n hn => ?_⟩ <;>
        simp_all [Sys.setPc, Sys.note, Sys.modTx, removeTx]); done)
    | (have hb := evis_lp ‹endVisible _ _ _ = _›
       (refine ⟨fun z hz => ?_, fun z r w hm => ?_, fun n hn => ?_⟩ <;>
        simp_all [Sys.setPc, Sys.note, Sys.modTx, removeTx]); done)
    | (obtain ⟨⟩ := ‹Pc.read _ = Pc.read 0›
       refine ⟨fun z hz => by simp [Sys.setPc, Sys.note, Function.update_of_ne hz],
         fun z r w hm => ?_, fun n _ => ⟨0, Or.inl rfl⟩⟩
       simp only [Sys.setPc, Sys.note, List.mem_append, List.mem_singleton, Ev.read.injEq] at hm
       rcases hm with hm | ⟨rfl, -, -⟩
       · exact Or.inl hm
       · exact Or.inr ⟨rfl, Or.inl rfl⟩)
    | (have hb := evis_lp ‹endVisible _ _ _ = _›
       refine ⟨fun z hz => by simp [Sys.setPc, Sys.note, Function.update_of_ne hz, hb.2.1],
         fun z r w hm => ?_, fun n _ => ⟨_, Or.inr rfl⟩⟩
       simp only [Sys.setPc, Sys.note, List.mem_append, List.mem_singleton, Ev.read.injEq, hb.1] at hm
       rcases hm with hm | ⟨rfl, -, -⟩
       · exact Or.inl hm
       · exact Or.inr ⟨rfl, Or.inr ⟨_, rfl⟩⟩)

theorem RInv.setPc {s : Sys} {x : U64} {p : Pc} (h : RInv s) (hi : Inv s) (sm : SM s (s.setPc x p))
    (hpcI : ∀ z, s.pc z ≠ .init → (s.setPc x p).pc z ≠ .init)
    (hp : ∀ n, p ≠ .read n ∧ p ≠ .readEnd n) : RInv (s.setPc x p) :=
  h.quiet (x := x) hi sm hpcI rfl (fun z hz => by simp [Sys.setPc, Function.update_of_ne hz])
    (fun _ _ _ hm => Or.inl hm)
    (fun _ _ => by rw [show (s.setPc x p).pc x = p by simp [Sys.setPc]]; exact scan_triv hp)

theorem RInv.tickRead {s t : Sys} {x : U64} {n : Nat} (h : RInv s) (hi : Inv s) (sm : SM s t)
    (hpcI : ∀ z, s.pc z ≠ .init → t.pc z ≠ .init)
    (hq : s.pc x = .read n) (ht : tick s x (.read n) = .go t) : RInv t := by
  have hxI : s.pc x ≠ .init := by rw [hq]; simp
  have hpc := (tick_lp ht).1
  have hc := (tick_same ht (by simp) (by simp) (by simp) (by simp)).2
  have hb4 := fun a => (hi.b4 a).1
  have hb4p := fun a => (hi.b4 a).2.1
  have hb4c := fun a => (hi.b4 a).2.2
  cases n with
  | zero =>
    simp only [tick] at ht; cases ht
    refine h.quiet hi sm hpcI hc hpc (fun z r w hm => ?_) (fun _ _ => by simp [Sys.setPc, Scan])
    simp only [Sys.setPc, Sys.note, List.mem_append, List.mem_singleton, Ev.read.injEq] at hm
    rcases hm with hm | ⟨hz, rfl, rfl⟩
    · exact Or.inl hm
    refine Or.inr ⟨hz, by simp [Sys.setPc], fun hw hb => ⟨fun i hi0 => (by cases hi0), fun _ v hv => ?_⟩⟩
    have hsc := h.scan x hw (sm.nb hb)
    rw [hq] at hsc
    rw [hc] at hv
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hv
    exact (hsc j v (Nat.zero_le _) hj).imp (Late.mono sm hi.tu hxI) (Ee.mono sm.mo hxI)
  | succ i =>
    simp only [tick] at ht
    rcases hv : s.chain[i]? with _ | v <;> simp only [hv] at ht
    · cases ht
    have hvm := mem_of_get hv
    have hnw : (s.tx x).wrote = false → (v.begin = some (.tx x) ∨ v.end = some (.tx x)) → False :=
      fun hw hm => by rw [(hi.fo v hvm x hm).2.1] at hw; cases hw
    split at ht
    · rename_i s' hb
      cases ht
      refine h.quiet hi sm hpcI hc hpc (fun z r w hm => Or.inl ?_) (fun hw hbl => ?_)
      · simp only [Sys.setPc, (bvis_lp hb).1] at hm; exact hm
      rw [show (s'.setPc x (.readEnd i)).pc x = .readEnd i by simp [Sys.setPc]]
      have hw' := sm.wrF hw
      have hsc := h.scan x hw' (sm.nb hbl)
      rw [hq] at hsc
      refine ⟨fun j u hj hu => ?_, v, by rw [hc]; exact hv, ?_⟩
      · rw [hc] at hu
        exact (hsc j u hj hu).imp (Late.mono sm hi.tu hxI) (Ee.mono sm.mo hxI)
      · have hbv := bv_true hb (fun d hd => (hi.fo v hvm d (Or.inl hd)).1) hb4p hb4c
        exact (Mono.setPc s' x _).endEarly (by rw [(bvis_lp hb).2.1]; exact hxI)
          (bv_ee hbv fun e => hnw hw' (Or.inl e))
    · rename_i s' hb
      cases ht
      refine h.quiet hi sm hpcI hc hpc (fun z r w hm => Or.inl ?_) (fun hw hbl => ?_)
      · simp only [Sys.setPc, (bvis_lp hb).1] at hm; exact hm
      rw [show (s'.setPc x (.read i)).pc x = .read i by simp [Sys.setPc]]
      have hsc := h.scan x (sm.wrF hw) (sm.nb hbl)
      rw [hq] at hsc
      intro j u hj hu
      rw [hc] at hu
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact (hsc j u hj hu).imp (Late.mono sm hi.tu hxI) (Ee.mono sm.mo hxI)
      · rw [hv, Option.some_inj] at hu; subst hu
        exact Or.inl (Late.mono sm hi.tu hxI
          (bv_false hb (fun d hd => (hi.fo v hvm d (Or.inl hd)).1) hb4 hb4p hb4c))
    · cases ht
    · cases ht

theorem RInv.tickReadEnd {s t : Sys} {x : U64} {i : Nat} (h : RInv s) (hi : Inv s) (sm : SM s t)
    (hpcI : ∀ z, s.pc z ≠ .init → t.pc z ≠ .init)
    (hq : s.pc x = .readEnd i) (ht : tick s x (.readEnd i) = .go t) : RInv t := by
  have hxI : s.pc x ≠ .init := by rw [hq]; simp
  have hpc := (tick_lp ht).1
  have hc := (tick_same ht (by simp) (by simp) (by simp) (by simp)).2
  have hb4 := fun a => (hi.b4 a).1
  have hb4p := fun a => (hi.b4 a).2.1
  have hb4c := fun a => (hi.b4 a).2.2
  simp only [tick] at ht
  rcases hv : s.chain[i]? with _ | v <;> simp only [hv] at ht
  · cases ht
  have hvm := mem_of_get hv
  split at ht
  · rename_i s' hb
    cases ht
    refine h.quiet hi sm hpcI hc hpc (fun z r w hm => ?_) (fun _ _ => by simp [Sys.setPc, Scan])
    simp only [Sys.setPc, Sys.note, List.mem_append, List.mem_singleton, Ev.read.injEq,
      (evis_lp hb).1] at hm
    rcases hm with hm | ⟨hz, rfl, rfl⟩
    · exact Or.inl hm
    refine Or.inr ⟨hz, by simp [Sys.setPc], fun hw hbl => ⟨fun j hj => ?_, fun hr => by cases hr⟩⟩
    have hsc := h.scan x hw (sm.nb hbl)
    rw [hq] at hsc
    obtain ⟨-, v', hv', hee⟩ := hsc
    rw [hv, Option.some_inj] at hv'; subst hv'
    cases hj
    refine ⟨v, by rw [hc]; exact hvm, rfl, sm.mo.endEarly hxI hee, Late.mono sm hi.tu hxI ?_⟩
    exact ev_late hb (fun d hd => (hi.fo v hvm d (Or.inr hd)).1) hb4 hb4p hb4c
  · rename_i s' hb
    cases ht
    refine h.quiet hi sm hpcI hc hpc (fun z r w hm => Or.inl ?_) (fun hw hbl => ?_)
    · simp only [Sys.setPc, (evis_lp hb).1] at hm; exact hm
    rw [show (s'.setPc x (.read i)).pc x = .read i by simp [Sys.setPc]]
    have hw' := sm.wrF hw
    have hsc := h.scan x hw' (sm.nb hbl)
    rw [hq] at hsc
    intro j u hj hu
    rw [hc] at hu
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact (hsc.1 j u hj hu).imp (Late.mono sm hi.tu hxI) (Ee.mono sm.mo hxI)
    · rw [hv, Option.some_inj] at hu; subst hu
      have hne : v.end ≠ some (.tx x) := fun e => by
        rw [(hi.fo v hvm x (Or.inr e)).2.1] at hw'; cases hw'
      exact Or.inr (Ee.mono (Mono.setPc s' x _) (by rw [(evis_lp hb).2.1]; exact hxI)
        (ev_ee hb (fun d hd => (hi.fo v hvm d (Or.inr hd)).1) hb4p hb4c hne))
  · cases ht
  · cases ht

theorem RInv.mark {s : Sys} {x : U64} {i : Nat} {v : Ver} (h : RInv s) (hi : Inv s)
    (sm : SM s (({ s with chain := s.chain.set i { v with «end» := some (.tx x) } }.modTx x
      fun t => { t with wrote := true }).setPc x .idle))
    (hpcI : ∀ z, s.pc z ≠ .init → (({ s with chain := s.chain.set i { v with «end» := some (.tx x) } }.modTx x
      fun t => { t with wrote := true }).setPc x .idle).pc z ≠ .init)
    (hp : s.pc x = .delDecide i true) (hv : s.chain[i]? = some v)
    (hc : Mvcc.conflict s.table (s.reader x) v.rv = .ok false) :
    RInv (({ s with chain := s.chain.set i { v with «end» := some (.tx x) } }.modTx x
      fun t => { t with wrote := true }).setPc x .idle) := by
  have hvm := mem_of_get hv
  have hact : (s.tx x).state = .Active := by have := hi.pcst x; rw [hp] at this; exact this
  have hen : (s.tx x).endTs = none := (hi.b4 x).1 hact
  have hds : DsAt s x (.delDecide i true) := hp ▸ hi.ds x
  obtain ⟨w0, hv0, _, hts⟩ := hds
  rw [hv, Option.some_inj] at hv0; subst hv0
  have hcf := conflict_false hc (fun d hd => (hi.fo v hvm d (Or.inr hd)).1) hts
  refine h.chg hi sm hpcI rfl (fun z => ?_) (fun z r hb hS => Snap.mark hv rfl ?_ ?_ hS)
  · by_cases hzx : z = x
    · rw [hzx]; simp [Sys.setPc, readerAt]
    · simp only [Sys.setPc, Sys.modTx, Function.update_of_ne hzx]
      exact (hi.lk x z (Ne.symm hzx) (by rw [hp]; rfl)).1
  · refine Or.inr (Or.inr ⟨x, rfl, Or.inr (Or.inr fun ed hed => ?_)⟩)
    simp [Sys.setPc, Sys.modTx, hen] at hed
  · rintro (⟨e, he, -⟩ | ⟨d, ed, hd, h2, h3, -⟩)
    · rcases hcf with h1 | h1 | ⟨d, h1, -, -⟩ <;> rw [h1] at he <;> cases he
    · rcases hcf with h1 | h1 | ⟨d', h1, hdx, hab⟩
      · rw [h1] at hd; cases hd
      · rw [h1] at hd; cases hd
        simp [Sys.setPc, Sys.modTx, hen] at h3
      · rw [h1] at hd; injection hd with hd; injection hd with hd; subst hd
        rcases h2 with h2 | ⟨c, h2⟩
        · exact hb ⟨d', h2, by simpa [Sys.setPc, Sys.modTx, hdx] using hab⟩
        · simp only [Sys.setPc, Sys.modTx, Function.update_of_ne hdx] at h2
          rcases hab with hab | hab <;> rw [hab] at h2 <;> cases h2

theorem RInv.tickDelDecide {s t : Sys} {x : U64} {i : Nat} {vis : Bool} (h : RInv s) (hi : Inv s)
    (sm : SM s t) (hpcI : ∀ z, s.pc z ≠ .init → t.pc z ≠ .init)
    (hp : s.pc x = .delDecide i vis) (ht : tick s x (.delDecide i vis) = .go t) : RInv t := by
  simp only [tick] at ht
  rcases hv : s.chain[i]? with _ | v <;> simp only [hv] at ht
  · cases ht
  split at ht
  · rename_i c hc
    have hc' := match_ok hc
    split at ht
    · cases ht; exact h.setPc hi sm hpcI fun n => ⟨by simp, by simp⟩
    · rename_i hm
      have hm' := match_ok hm
      cases vis
      · simp [mvcc_versions.delete_step, mvcc_versions.delete_checks_conflict] at hm'
        split_ifs at hm' <;> simp at hm'
      · cases c
        · simp [mvcc_versions.delete_checks_conflict] at hc'
          cases ht
          exact h.mark hi sm hpcI hp hv hc'
        · simp [mvcc_versions.delete_step, mvcc_versions.delete_checks_conflict] at hm'
    · cases ht; exact h.setPc hi sm hpcI fun n => ⟨by simp, by simp⟩
    · cases ht
  · cases ht

theorem RInv.step {ids : List U64} {s t : Sys} (hi : Inv s) (h : RInv s) (hs : Step ids s t) :
    RInv t := by
  have sm := SM.step hi hs
  have hpcI := step_pcI hs
  cases hs with
  | begin x next _ hx _ =>
    refine h.quiet (x := x) hi sm hpcI rfl (fun z hz => by simp [beginTx, Function.update_of_ne hz])
      (fun _ _ _ hm => Or.inl hm) (fun _ _ => by simp [beginTx, Scan])
  | skip next _ =>
    refine h.quiet (x := next) hi sm hpcI rfl (fun _ _ => rfl) (fun _ _ _ hm => Or.inl hm)
      (fun hw hb => (h.scan next (sm.wrF hw) (sm.nb hb)).mono sm hi.tu rfl rfl)
  | readStart x _ _ _ =>
    refine h.quiet (x := x) hi sm hpcI rfl (fun z hz => by simp [Sys.setPc, Function.update_of_ne hz])
      (fun _ _ _ hm => Or.inl hm) (fun _ _ => ?_)
    rw [show (s.setPc x (.read s.chain.length)).pc x = .read s.chain.length by simp [Sys.setPc]]
    intro j v hj hv
    rw [show (s.setPc x (.read s.chain.length)).chain = s.chain from rfl,
      List.getElem?_eq_none hj] at hv
    cases hv
  | delStart x _ _ _ => exact h.setPc hi sm hpcI fun n => ⟨by simp, by simp⟩
  | insert _ x _ hact _ _ hi' =>
    obtain ⟨k, hk, rfl⟩ := insertVer_eq hi'
    have hen : (s.tx x).endTs = none := (hi.b4 x).1 hact
    refine h.chg hi sm hpcI rfl (fun z => (‹lockFree s› z).1) (fun z r _ hS => Snap.sub
      (fun v hv => (List.mem_insertIdx hk).2 (Or.inr hv)) (fun v hv => ?_) hS)
    rcases (List.mem_insertIdx hk).1 hv with rfl | hv
    · refine Or.inr (Or.inr (Or.inr ⟨x, rfl, Or.inr (Or.inr fun ed hed => ?_)⟩))
      simp [Sys.modTx, hen] at hed
    · exact Or.inl hv
  | insertPanic x _ => exact h.setPc hi sm hpcI fun n => ⟨by simp, by simp⟩
  | prepare _ x next _ _ _ hp =>
    unfold prepareTx at hp
    split at hp
    · cases hp
    cases hp
    refine h.quiet (x := x) hi sm hpcI rfl
      (fun z hz => by simp [Sys.setPc, Sys.modTx, Function.update_of_ne hz])
      (fun _ _ _ hm => Or.inl hm) (fun _ _ => ?_)
    cases (s.tx x).wrote <;> simp [Sys.setPc, Scan]
  | preparePanic x _ _ => exact h.setPc hi sm hpcI fun n => ⟨by simp, by simp⟩
  | commit x e _ _ _ =>
    refine h.quiet (x := x) hi sm hpcI rfl
      (fun z hz => by simp [Sys.setPc, Sys.modTx, Function.update_of_ne hz])
      (fun _ _ _ hm => Or.inl hm) (fun _ _ => ?_)
    cases (s.tx x).wrote <;> simp [Sys.setPc, Scan]
  | rollback x _ _ _ =>
    refine h.quiet (x := x) hi sm hpcI rfl
      (fun z hz => by simp [Sys.setPc, Sys.modTx, Function.update_of_ne hz])
      (fun _ _ _ hm => Or.inl hm) (fun _ _ => ?_)
    cases (s.tx x).wrote <;> simp [Sys.setPc, Scan]
  | tick _ x hlk ht =>
    have hst := hi.pcst x
    generalize hq : s.pc x = q at hlk ht hst
    cases q with
    | read n => exact h.tickRead hi sm hpcI hq ht
    | readEnd i => exact h.tickReadEnd hi sm hpcI hq ht
    | delDecide i vis => exact h.tickDelDecide hi sm hpcI hq ht
    | rewrite =>
      obtain ⟨e, he⟩ := hst
      simp only [tick, he, rewriteChain_eq] at ht
      cases ht
      refine h.chg hi sm hpcI rfl (fun z => ?_)
        (fun z r _ hS => Snap.rw he ((hi.b4 x).2.2 e he) hS)
      by_cases hzx : z = x
      · rw [hzx]; simp [Sys.setPc, readerAt]
      · simp only [Sys.setPc, Function.update_of_ne hzx]; exact (hlk z).1
    | rbChain =>
      simp only [tick, rollbackChain_eq] at ht
      cases ht
      refine h.chg hi sm hpcI rfl (fun z => ?_) (fun z r hb hS => Snap.rb hst hb hS)
      by_cases hzx : z = x
      · rw [hzx]; simp [Sys.setPc, readerAt]
      · simp only [Sys.setPc, Function.update_of_ne hzx]; exact (hlk z).1
    | terminate =>
      simp only [tick] at ht; cases ht
      refine h.quiet (x := x) hi sm hpcI rfl
        (fun z hz => by simp [Sys.setPc, Sys.modTx, Function.update_of_ne hz])
        (fun _ _ _ hm => Or.inl hm) (fun _ _ => by simp [Sys.setPc, Scan])
    | _ =>
      obtain ⟨hpc, hlp, hrd⟩ := tick_lp ht
      refine h.quiet (x := x) hi sm hpcI (tick_same ht (by simp) (by simp) (by simp) (by simp)).2
        hpc (fun z r w hm => ?_) (fun _ _ => scan_triv fun n => ⟨fun e => ?_, fun e => ?_⟩)
      · rcases hlp z r w hm with h1 | ⟨-, h1 | ⟨_, h1⟩⟩
        · exact Or.inl h1
        all_goals cases h1
      · obtain ⟨m, h1 | h1⟩ := hrd n (Or.inl e) <;> cases h1
      · obtain ⟨m, h1 | h1⟩ := hrd n (Or.inr e) <;> cases h1
  | tickPanic x _ _ => exact h.setPc hi sm hpcI fun n => ⟨by simp, by simp⟩

theorem RInv.reach {ids : List U64} {s : Sys} (h : Reach ids s) : RInv s := by
  induction h with
  | refl => exact RInv.init
  | tail hr hs ih => exact ih.step (Inv.reach hr) hs

/-! ## The property -/

theorem endEarly_res {s : Sys} {x : U64} {f : Option Mvcc.Field} (hi : Inv s)
    (hdc : ∀ a, s.deps x a = true → isCommitted s a) (h : EndEarly s x f) :
    ∃ c, resolve s f = some c ∧ c < (s.tx x).begin := by
  rcases h with ⟨e, rfl, h⟩ | ⟨d, ed, rfl, h2, h3, h4⟩
  · exact ⟨e, rfl, h⟩
  · obtain ⟨c, hc⟩ := h2.elim (hdc d) id
    rw [(hi.b4 d).2.2 c hc] at h3; cases h3
    exact ⟨_, by simp [resolve, hc], h4⟩

theorem late_res {s : Sys} {x : U64} {f : Option Mvcc.Field} (hi : Inv s) (h : Late s x f) :
    ∀ e, resolve s f = some e → (s.tx x).begin < e := by
  intro e he
  rcases h with rfl | ⟨t, rfl, h⟩ | ⟨d, rfl, h⟩
  · cases he
  · cases he; exact h
  · simp only [resolve] at he
    rcases h with h | h | h
    · simp [h] at he
    · simp [h] at he
    · cases hst : (s.tx d).state <;> simp [hst] at he
      subst he; exact h _ ((hi.b4 d).2.2 _ hst)

theorem ee_res {s : Sys} {x : U64} {f : Option Mvcc.Field} (hi : Inv s)
    (hdc : ∀ a, s.deps x a = true → isCommitted s a) (h : Ee s x f) :
    ∃ e, resolve s f = some e ∧ e.val ≤ (s.tx x).begin.val := by
  rcases h with ⟨e, rfl, h⟩ | ⟨d, ed, rfl, h2, h3, h4⟩
  · exact ⟨e, rfl, h⟩
  · obtain ⟨c, hc⟩ := h2.elim (hdc d) id
    rw [(hi.b4 d).2.2 c hc] at h3; cases h3
    exact ⟨_, by simp [resolve, hc], h4⟩

theorem read_sees_snapshot_holds : read_sees_snapshot := by
  intro ids s x r c hr hlog hc
  have hi := Inv.reach hr
  have hR := RInv.reach hr
  have hdc := hR.dc x c hc
  have hnb : ¬ blocked s x := fun ⟨d, hd, hab⟩ => by
    obtain ⟨c', hc'⟩ := hdc d hd
    rcases hab with hab | hab <;> rw [hab] at hc' <;> cases hc'
  have hS := hR.snap x r hlog hnb
  refine ⟨fun i hi' => ?_, fun hr' v hv hl => ?_⟩
  · obtain ⟨v, hv, h1, h2, h3⟩ := hS.1 i hi'
    exact ⟨v, hv, h1, endEarly_res hi hdc h2, late_res hi h3⟩
  · obtain ⟨⟨b, hb, hbl⟩, hend⟩ := hl
    rcases hS.2 hr' v hv with h1 | h1
    · have := late_res hi h1 b hb
      exact absurd (lt_trans this hbl) (lt_irrefl _)
    · obtain ⟨e, he, hle⟩ := ee_res hi hdc h1
      have := hend e he
      exact absurd hle (Nat.not_le.2 this)

end TursoProtocols.Proofs.MvccSys
