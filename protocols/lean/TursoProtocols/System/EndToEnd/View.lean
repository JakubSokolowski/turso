import TursoProtocols.System.EndToEnd.Readers

/-! # The view of a reader stays the same

`view_stable`: while a reader on a read slot `k ≥ 1` stays active with the same
slot and read mark, the database that it reads (the database file with the WAL
frames `1..snapshot` on top, the last write of each page wins) is the same in
each state, and it is the database after a prefix of the written transactions. -/

open Aeneas Aeneas.Std Result
open turso_protocols turso_protocols.wal_commit

namespace TursoProtocols.System.EndToEnd
open TursoProtocols.System TursoProtocols.System.Durability

/-- The database that a reader with snapshot `sn` reads: the page-cache view of
the database file with the WAL frames `1..sn` on top. -/
def view (s : Sys) (sn : Nat) : List Nat := applyC ((s.wal.take sn).map cnt) (merge s.dbDur s.dbVol)

attribute [local simp] CommitCore.step_once CommitCore.emit CommitCore.take_result
  CommitCore.after_sync CommitCore.after_header CommitCore.sync_error CommitCore.committed_range
  CommitCore.complete core.option.Option.expect core.option.Option.take
  core.option.Option.is_some core.option.Option.is_none System.inst lift bind_tc_eq
  Sys.updConn

theorem step_once_rdrs {c : CommitCore} {s : Sys} {o c' s'}
    (h : CommitCore.step_once System.inst c s = ok (o, c', s')) : s'.rdrs = s.rdrs := by
  rcases c with ⟨ph, cfg, _ | rng, pg, res⟩ <;>
    cases ph <;> rcases res with _ | (_ | d | n | e) <;> crunch h <;> simp_all

theorem foldl_rdrs {α : Type} (f : Sys → α → Sys) (hf : ∀ s a, (f s a).rdrs = s.rdrs) :
    ∀ (l : List α) (s : Sys), (l.foldl f s).rdrs = s.rdrs := by
  intro l
  induction l with
  | nil => intro s; rfl
  | cons a l ih => intro s; rw [List.foldl_cons, ih, hf]

theorem writeFrames_rdrs (s : Sys) (first : Nat) (pages : List Nat) (v : Nat) (commit : Bool) :
    (writeFrames s first pages v commit).rdrs = s.rdrs := by
  unfold writeFrames; dsimp only; apply foldl_rdrs; intro _ _; rfl

theorem effect_rdrs (s : Sys) (i tx sp c e) : (effect s i tx sp c e).rdrs = s.rdrs := by
  unfold effect
  split <;> (repeat' split) <;> first
    | rfl
    | (simp only [Sys.updConn]; done)
    | (simp only [Sys.updConn, writeFrames_rdrs]; done)
    | (rename_i h; unfold submitSync at h; split at h <;> cases h; rfl)

theorem coreStep_rdrs (o : Opts) (s : Sys) (i tx sp c) : (coreStep o s i tx sp c).2.rdrs = s.rdrs := by
  unfold coreStep
  cases e : CommitCore.step_once System.inst c { s with cur := i } with
  | ret v =>
    obtain ⟨o', c', s'⟩ := v
    have h : s'.rdrs = s.rdrs := step_once_rdrs (s := { s with cur := i }) e
    simp only [Result.match.ok]
    split <;> first
      | rfl
      | (rename_i heq; simp only [MatchResult.ok.injEq, Prod.mk.injEq] at heq
         obtain ⟨-, -, rfl⟩ := heq; (try split) <;> simp only [Sys.updConn, effect_rdrs, h])
  | vis _ _ => simp only [Result.match.vis]
  | div => simp only [Result.match.div]

theorem ite_rdrs (c : Prop) [Decidable c] (a b : Sys) {r : List Rdr} (ha : a.rdrs = r) (hb : b.rdrs = r) :
    (if c then a else b).rdrs = r := by
  split <;> assumption

/-- Each step that is not a step of a reader connection keeps the reader
connections. -/
theorem succs_rdrs {s : Sys} {x : Label × Sys} (hx : x ∈ succs gateOpts s) :
    x ∈ rdrSuccs s ∨ x.2.rdrs = s.rdrs := by
  unfold succs at hx
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx
  rcases hx with (⟨i, hi, hx⟩ | ⟨j, hj, hx⟩) | hx
  · right
    split at hx
    · rcases List.mem_append.1 hx with hx | hx
      · split at hx
        · split at hx
          · rw [List.mem_singleton] at hx; subst hx; rfl
          · simp at hx
        · simp at hx
      · split at hx
        · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx; rfl
        · simp at hx
    · rw [List.mem_singleton] at hx; subst hx; exact coreStep_rdrs _ _ _ _ _ _
    · simp at hx
    · simp at hx
    · rw [List.mem_singleton] at hx; subst hx; exact wckStep_rdrs _ _ _ _ _
    · exact pckStep_rdrs _ _ _ _ _ hx
  · right
    simp only [gateOpts] at hx
    split at hx
    · rcases List.mem_append.1 hx with hx | hx
      · split at hx
        · rw [List.mem_singleton] at hx; subst hx; rfl
        · simp at hx
      · repeat' split at hx
        all_goals first
          | (simp at hx; done)
          | (rw [List.mem_singleton] at hx; subst hx; (try dsimp only) <;> (try (repeat' split)) <;> (try simp only [Sys.updConn]) <;> (try exact ite_rdrs _ _ _ rfl rfl))
    · rw [List.mem_singleton] at hx; subst hx; (try dsimp only) <;> (try (repeat' split)) <;> (try simp only [Sys.updConn]) <;> (try exact ite_rdrs _ _ _ rfl rfl)
  · left; exact hx

theorem rdr_updRdr (s : Sys) (r r' : Nat) (f : Rdr → Rdr) :
    (s.updRdr r f).rdr r' = if r = r' ∧ r' < s.rdrs.length then f (s.rdr r') else s.rdr r' := by
  by_cases h : r = r'
  · subst h
    by_cases hl : r < s.rdrs.length
    · simp [Sys.updRdr, Sys.rdr, setAt, List.getD_eq_getElem?_getD, hl]
    · simp [Sys.updRdr, Sys.rdr, setAt, List.getD_eq_getElem?_getD, hl]
  · simp [Sys.updRdr, Sys.rdr, setAt, List.getD_eq_getElem?_getD, h]

/-- After `rbeginStep s r'`, an active reader was active with the same state, or
it is `r'`, which has just started: its snapshot is the max frame of `s`, and the
mark of a slot `k ≥ 1` is at most the snapshot (`CrsPost`). -/
theorem rbegin_rdr {sc z} {s : Sys} {B g P} (hG : G sc z s B g P) {r' r k m sn : Nat}
    (hid : (s.rdr r').st = .idle) (h : ((rbeginStep s r').2.rdr r).st = .active k m sn) :
    (s.rdr r).st = .active k m sn ∨ ((s.rdr r).st = .idle ∧ sn = mf s ∧ (k ≠ 0 → m ≤ sn)) := by
  unfold rbeginStep at h
  cases e : wal_read.claim_read_slot slotsInst s.ck s.maxFrame (u64 s.nbackfill) with
  | ret v =>
    obtain ⟨res, k'⟩ := v
    have hk := CkLoops.claim_read_slot_spec _ _ _ _ _ hG.guard.len.1 hG.guard.len.2 e
    rw [e] at h
    rcases res with _ | _ | i
    · exact .inl h
    · simp only [Result.match.ok, rdr_updRdr] at h
      split at h
      · rename_i hc
        obtain ⟨rfl, rfl, rfl⟩ := RSt.active.inj h
        exact .inr ⟨hc.1 ▸ hid, rfl, fun h0 => absurd rfl h0⟩
      · exact .inl h
    · simp only [Result.match.ok, rdr_updRdr] at h
      split at h
      · rename_i hc
        obtain ⟨rfl, rfl, rfl⟩ := RSt.active.inj h
        exact .inr ⟨hc.1 ▸ hid, rfl, fun _ => hk.2.2.2.2.2.2.2.2.2.2.2⟩
      · exact .inl h
  | vis _ _ => rw [e] at h; exact .inl h
  | div => rw [e] at h; exact .inl h

/-- After one step, an active reader was active with the same slot, mark and
snapshot, or it has just started: its snapshot is the max frame of the earlier
state, and the mark of a slot `k ≥ 1` is at most the snapshot. -/
theorem succs_rdr {sc z} {s : Sys} {B g P} (hG : G sc z s B g P) {x : Label × Sys}
    (hx : x ∈ succs gateOpts s) {r k m sn : Nat} (h : (x.2.rdr r).st = .active k m sn) :
    (s.rdr r).st = .active k m sn ∨ ((s.rdr r).st = .idle ∧ sn = mf s ∧ (k ≠ 0 → m ≤ sn)) := by
  rcases succs_rdrs hx with hx | e
  · simp only [rdrSuccs, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨r', -, hx⟩ := hx
    split at hx
    · rename_i hid
      split at hx
      · simp at hx
      · rw [List.mem_singleton] at hx; subst hx; exact rbegin_rdr hG hid h
    · rw [List.mem_singleton] at hx; subst hx
      left
      simp only [rendStep, rdr_updRdr] at h
      split at h
      · cases h
      · exact h
  · left; simpa only [Sys.rdr, e] using h

/-- The snapshot invariant for the current generation `P`: an active reader on a
slot `k ≥ 1` has a read mark at most its snapshot, and the snapshot of each
active reader is the end of the frames of a prefix `Q` of `P`. -/
def SnapInv (s : Sys) (P : List Tx) : Prop :=
  ∀ r k m sn, (s.rdr r).st = .active k m sn → (k ≠ 0 → m ≤ sn) ∧ ∃ Q, Q <+: P ∧ (flat Q).length = sn

theorem snap_reach {scripts : List (List Tx)} {pages errs ckpts : Nat} {reads : List Nat}
    {s : Sys} (hgd : GoodScripts scripts) (h : Reach scripts pages errs ckpts reads s) :
    ∃ B g P, G scripts (List.replicate pages 0) s B g P ∧ SnapInv s P := by
  induction h with
  | refl =>
    refine ⟨[], 0, [], G_init scripts pages errs ckpts reads, fun r k m sn hst => ?_⟩
    have : ((init scripts pages errs ckpts reads).rdr r).st = .idle := by
      unfold Sys.rdr init
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases reads[r]? <;> rfl
    rw [this] at hst; cases hst
  | tail hr hn ih =>
    obtain ⟨B, g, P, hG, hS⟩ := ih
    obtain ⟨l, hl⟩ := hn
    obtain ⟨B', g', P', hgh, hG'⟩ := step_keeps_gh hgd _ B g P _ (gate_reach hr) hG hl
    refine ⟨B', g', P', hG', fun r k m sn hst => ?_⟩
    rcases hgh with ⟨-, hp⟩ | hid
    · rcases succs_rdr hG hl hst with h0 | ⟨-, hsn, hm⟩
      · obtain ⟨a, Q, hQ, hq⟩ := hS r k m sn h0
        exact ⟨a, Q, hQ.trans hp, hq⟩
      · exact ⟨hm, P, hp, by rw [hG.lenP, hsn]⟩
    · rw [(hid r).2] at hst; cases hst

/-- In a state with `G`, the view of a reader on slot `k ≥ 1` with mark `m ≤ sn`,
whose snapshot `sn` ends the frames of a prefix `Q` of `P`, is the database after
the transactions `B ++ Q`. The database file holds the frames up to `j ≤ m`
(`TgtLe`), so the WAL frames `1..sn` cover each page that it changed. -/
theorem view_of_G {sc z} {s : Sys} {B g P} (hG : G sc z s B g P) {k m sn : Nat}
    (hk : k ≠ 0) (h5 : k < 5) (hmk : (s.marks.getD k wal_read.READMARK_NOT_USED).val = m)
    (hmsn : m ≤ sn) {Q : List Tx} (hQ : Q <+: P) (hsn : (flat Q).length = sn) :
    view s sn = applyTxs z (B ++ Q) := by
  obtain ⟨kd, j, d1, d2, d3, d4, d5, d6⟩ := hG.db
  have hjm : j ≤ m := hmk ▸ d3.2 k (Nat.pos_of_ne_zero hk) h5
  have hfq : flat Q <+: flat P := by
    obtain ⟨t, rfl⟩ := hQ; exact ⟨flat t, by simp [flat]⟩
  have hsnP : sn ≤ mf s := hG.lenP ▸ hsn ▸ hfq.length_le
  have htake : (flat P).take sn = (s.wal.take sn).map cnt := by
    rw [← hG.shape, ← List.map_take, List.take_take, Nat.min_eq_left hsnP]
  have hq : (flat P).take sn = flat Q := by rw [← hsn]; exact (List.prefix_iff_eq_take.1 hfq).symm
  unfold view
  rw [d5, ← htake, applyC_take_le _ (by omega), hq, applyC_flat, applyTxs_append]

/-- One step of a run in which reader `r` stays active on slot `k` with read mark `m`. -/
def StepA (r k m : Nat) (s s' : Sys) : Prop :=
  Step gateOpts s s' ∧ ∃ sn, (s'.rdr r).st = .active k m sn

/-- View stability: take a reachable state `s` with a reader `r` on read slot
`k ≥ 1` with read mark `m` and snapshot `sn`, and a run from `s` to `s'` in which
`r` stays active on slot `k` with mark `m`. Then `r` keeps the snapshot `sn`, its
view (the database file with the WAL frames `1..sn` on top) is the same in `s`
and `s'`, and this view is the database after a prefix `S` of the written
transactions. -/
theorem view_stable {scripts : List (List Tx)} {pages errs ckpts : Nat} {reads : List Nat}
    {s s' : Sys} (hgd : GoodScripts scripts) (h : Reach scripts pages errs ckpts reads s)
    {r k m sn : Nat} (hst : (s.rdr r).st = .active k m sn) (hk : k ≠ 0)
    (hseg : Relation.ReflTransGen (StepA r k m) s s') :
    (s'.rdr r).st = .active k m sn ∧ view s' sn = view s sn ∧
    ∃ S, view s sn = applyTxs (List.replicate pages 0) S ∧ ids S <+: s.written ∧
      ∀ t ∈ S, InS scripts t := by
  obtain ⟨B, g, P, hG, hS⟩ := snap_reach hgd h
  obtain ⟨hmsn, Q, hQ, hsn⟩ := hS r k m sn hst
  have key : ∀ t, Relation.ReflTransGen (StepA r k m) s t →
      Reach scripts pages errs ckpts reads t ∧ (t.rdr r).st = .active k m sn ∧
      ∃ g' P', P <+: P' ∧ G scripts (List.replicate pages 0) t B g' P' := by
    intro t ht
    induction ht with
    | refl => exact ⟨h, hst, g, P, List.prefix_refl _, hG⟩
    | tail _ hn ih =>
      obtain ⟨hr, ha, g', P', hp, hG'⟩ := ih
      obtain ⟨⟨l, hl⟩, sn', ha'⟩ := hn
      have e : sn' = sn := by
        rcases succs_rdr hG' hl ha' with h0 | ⟨h0, -⟩
        · rw [ha] at h0; cases h0; rfl
        · rw [ha] at h0; cases h0
      subst e
      obtain ⟨B'', g'', P'', hgh, hG''⟩ := step_keeps_gh hgd _ B g' P' _ (gate_reach hr) hG' hl
      rcases hgh with ⟨rfl, hp'⟩ | hid
      · exact ⟨hr.tail ⟨l, hl⟩, ha', g'', P'', hp.trans hp', hG''⟩
      · rw [(hid r).1] at ha; cases ha
  have vw : ∀ t, Relation.ReflTransGen (StepA r k m) s t →
      view t sn = applyTxs (List.replicate pages 0) (B ++ Q) := fun t ht => by
    obtain ⟨-, ha, g', P', hp, hG'⟩ := key t ht
    have hok := hG'.rd.ok _ (rdr_mem ha)
    rw [ha] at hok
    obtain ⟨h5, -, hm⟩ := hok
    exact view_of_G hG' hk h5 (hm hk) (hmsn hk) (hQ.trans hp) hsn
  refine ⟨(key s' hseg).2.1, by rw [vw s' hseg, vw s .refl], B ++ Q, vw s .refl, ?_, ?_⟩
  · exact (((List.prefix_append_right_inj B).2 hQ).map _).trans hG.wr
  · exact fun t ht => hG.pin t (by
      rcases List.mem_append.1 ht with ht | ht
      · exact List.mem_append_left _ ht
      · exact List.mem_append_right _ (hQ.subset ht))

end TursoProtocols.System.EndToEnd
