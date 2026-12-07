import TursoProtocols.Proofs.System.EndToEnd.CoreCk

/-! # Each step of the gated system keeps `G`, and the end-to-end theorem -/

open Aeneas Aeneas.Std Result
open turso_protocols turso_protocols.wal_commit

namespace TursoProtocols.System.EndToEnd
open TursoProtocols.System TursoProtocols.System.Durability

theorem not_writer_of_job {sc z} {s : Sys} {B g P} {i : Nat} (hG : G sc z s B g P)
    (hj : ∀ tx sp c b, (s.conn i).job ≠ .core tx sp c b) : s.writer ≠ some i := by
  intro hw
  obtain ⟨-, tx, sp, c, b, h, -⟩ := hG.wtr i hw
  exact hj tx sp c b h

/-- The checkpoint facts stay when the read marks change and keep each bound of
`TgtLe`. -/
theorem CkJ.tgt {s s' : Sys} {k j : Nat} {J : Job} (h : CkJ s k j J)
    (hnb : s'.nbackfill = s.nbackfill) (hm : s'.maxFrame = s.maxFrame) (hc : s'.ckW = s.ckW)
    (hT : ∀ x, TgtLe s x → TgtLe s' x) : CkJ s' k j J := by
  cases J with
  | wck c w ret =>
    unfold CkJ at h ⊢; unfold WckInv at h ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    refine ⟨a1, a2, a3, a4, a5, a6, a7, fun hp => ?_⟩
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a8 hp
    refine ⟨b1, by rw [hnb]; exact b2, by rw [hnb]; exact b3, hT _ b4, ?_, ?_⟩
    · simp only [mf, hm, hc]; exact b5
    · simp only [hnb]; exact b6
  | pck c ret => simp only [CkJ, PckInv, mf, hm, hc] at h ⊢; exact h
  | idle => trivial
  | core => trivial

/-- `G` holds after `claim_read_slot` and a change of the reader connections:
the claim changes only the read marks, which keep each bound of `TgtLe`, and the
shared holders of the read slots. -/
theorem G_crs {sc z} {s : Sys} {B g P} {res} {k : CkSh} (hG : G sc z s B g P)
    (hk : CkLoops.CrsPost s.ck s.maxFrame (u64 s.nbackfill) res k)
    (hmx : (UScalar.cast .U32 s.maxFrame).val = s.maxFrame.val)
    (hR : k.slotR.length = s.slotR.length) (rd : List Rdr)
    (hrd : RdP k.marks s.nbackfill k.ckptLock k.slotW k.slotR rd) :
    G sc z { s.setCk k with rdrs := rd } B g P := by
  obtain ⟨m, nb, wr, cl, cw, mk, sl, sr⟩ := k
  obtain ⟨h1, h2, -, h4, h5, h6, h7, -⟩ := hk
  simp only [Sys.ck] at h1 h2 h4 h5 h6 h7 hR
  subst h1 h2 h4 h5 h6
  have hML : mk.length = s.marks.length := by
    rcases h7 with rfl | ⟨i, -, -, -, -, rfl⟩
    · rfl
    · exact List.length_set
  have hT : ∀ x, TgtLe s x →
      TgtLe { s.setCk ⟨s.maxFrame, s.nbackfill, wr, s.ckptLock, s.ckW, mk, s.slotW, sr⟩ with rdrs := rd } x := by
    intro x ⟨hx1, hx2⟩
    refine ⟨hx1, fun n a b => ?_⟩
    show x ≤ (mk.getD n _).val
    rcases h7 with rfl | ⟨i, -, -, -, -, rfl⟩
    · exact hx2 n a b
    · by_cases hni : n = i
      · subst hni
        rw [CkLoops.getD_set_eq _ _ _ _ (by rw [hG.guard.len.2]; omega), hmx]
        exact hx1
      · rw [CkLoops.getD_set_ne _ _ _ _ _ hni]; exact hx2 n a b
  obtain ⟨k, j, d1, d2, d3, d4, d5, d6⟩ := hG.db
  exact { hG with
    db := ⟨k, j, d1, d2, hT j d3, d4, d5, fun n hn => (d6 n hn).tgt rfl rfl rfl hT⟩
    wtr := fun w hw' => by
      obtain ⟨a, tx, sp, c, b, h1, h2, h3⟩ := hG.wtr w hw'
      exact ⟨a, tx, sp, c, b, h1, h2, h3.congr rfl rfl (sameF_refl _) id rfl id⟩
    guard := hG.guard.congr rfl (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ => rfl) rfl hML hR
    rd := hrd }

/-- `claim_read_slot` changes a read mark only on a slot without shared holders. -/
theorem crs_marks {s : Sys} {res} {k : CkSh}
    (hk : CkLoops.CrsPost s.ck s.maxFrame (u64 s.nbackfill) res k) :
    ∀ n, n ≠ 0 → n < 5 → s.slotR.getD n 0 ≠ 0 →
      k.marks.getD n wal_read.READMARK_NOT_USED = s.marks.getD n wal_read.READMARK_NOT_USED := by
  intro n _ _ hr
  rcases hk.2.2.2.2.2.2.1 with h | ⟨i, -, -, -, hi0, h⟩
  · rw [h]; rfl
  · have hni : n ≠ i := by rintro rfl; exact hr hi0
    rw [h, CkLoops.getD_set_ne _ _ _ _ _ hni]; rfl

/-- A reader that starts a read transaction keeps `G`. -/
theorem G_rbegin {sc z} {s : Sys} {B g P} (hG : G sc z s B g P) (r : Nat) (hr : r < s.rdrs.length)
    (hid : (s.rdr r).st = .idle) :
    G sc z (rbeginStep s r).2 B g P := by
  have hid' : s.rdrs[r].st = .idle := by
    have e : s.rdr r = s.rdrs[r] := by simp [Sys.rdr, List.getD_eq_getElem?_getD, hr]
    rw [← e]; exact hid
  unfold rbeginStep
  cases e : wal_read.claim_read_slot slotsInst s.ck s.maxFrame (u64 s.nbackfill) with
  | ret v =>
    obtain ⟨res, k⟩ := v
    have hk := CkLoops.claim_read_slot_spec _ _ _ _ _ hG.guard.len.1 hG.guard.len.2 e
    have hmx := CkLoops.claim_read_slot_cast _ _ _ _ _ e
    have h' : RdP k.marks s.nbackfill k.ckptLock k.slotW s.slotR s.rdrs :=
      hG.rd.frame (crs_marks hk) (fun _ => rfl) (by rw [hk.2.2.2.1]; exact hG.rd.lock)
        (by rw [hk.2.2.2.2.2.1]; exact hG.rd.w)
    rcases res with _ | _ | i
    · simp only [Result.match.ok]
      have hR : k.slotR.length = s.slotR.length := by rw [hk.2.2.2.2.2.2.2]; rfl
      exact G_crs hG hk hmx hR s.rdrs (by rw [hk.2.2.2.2.2.2.2]; exact h')
    · simp only [Result.match.ok]
      obtain ⟨-, hcl, hsw, hsr⟩ := hk.2.2.2.2.2.2.2
      have hR : k.slotR.length = s.slotR.length := by
        rw [hsr]; exact List.length_modify _ _ _
      exact G_crs hG hk hmx hR _ (by
        rw [hsr]
        exact h'.take (k := 0) (m := s.nbackfill) (sn := s.maxFrame.val) hr hid' (by omega) hG.guard.rd
          (by rw [hk.2.2.2.2.2.1]; exact hsw) (fun _ => by rw [hk.2.2.2.1]; exact hcl) (fun _ => rfl)
          (fun h => absurd rfl h) (fun _ _ _ _ => rfl))
    · simp only [Result.match.ok]
      obtain ⟨hi1, hi5, hsw, hsr, -⟩ := hk.2.2.2.2.2.2.2
      have hR : k.slotR.length = s.slotR.length := by
        rw [hsr]; exact List.length_modify _ _ _
      exact G_crs hG hk hmx hR _ (by
        rw [hsr]
        exact h'.take (k := i.val) (m := (k.marks.getD i.val wal_read.READMARK_NOT_USED).val)
          (sn := s.maxFrame.val) hr hid' hi5 hG.guard.rd
          (by rw [hk.2.2.2.2.2.1]; exact hsw) (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
          (fun _ => rfl) (fun _ _ _ _ => rfl))
  | vis _ _ => simp only [Result.match.vis]; exact hG
  | div => simp only [Result.match.div]; exact hG

/-- A reader that ends its read transaction keeps `G`: the step changes only the
shared holders of the read slots and the reader connections. -/
theorem G_rend {sc z} {s : Sys} {B g P} (hG : G sc z s B g P) (r slot : Nat) {m sn : Nat}
    (hr : r < s.rdrs.length) (hst : (s.rdr r).st = .active slot m sn) :
    G sc z (rendStep s r slot) B g P :=
  have hst' : s.rdrs[r].st = .active slot m sn := by
    have e : s.rdr r = s.rdrs[r] := by simp [Sys.rdr, List.getD_eq_getElem?_getD, hr]
    rw [← e]; exact hst
  { hG with
    rd := hG.rd.drop hr hst' _ (fun _ => rfl)
    wtr := fun w hw' => by
      obtain ⟨a, tx, sp, c, b, h1, h2, h3⟩ := hG.wtr w hw'
      exact ⟨a, tx, sp, c, b, h1, h2, h3.congr rfl rfl (sameF_refl _) id rfl id⟩
    guard := hG.guard.congr rfl (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ => rfl) rfl rfl
      (hsr := List.length_modify _ _ _) }

/-- A step of the pager checkpoint core changes no reader. -/
theorem pckStep_rdrs (s : Sys) (i c ret) : ∀ x ∈ pckStep s i c ret, x.2.rdrs = s.rdrs := by
  intro x hx
  unfold pckStep at hx
  split at hx
  · simp at hx; subst hx; rfl
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · subst hx; rfl
    · split at hx
      · simp at hx; subst hx; rfl
      · simp at hx
  all_goals (simp at hx; subst hx; rfl)

/-- A step of the WAL checkpoint core changes no reader. -/
theorem wckStep_rdrs (o : Opts) (s : Sys) (i c ret) : (wckStep o s i c ret).2.rdrs = s.rdrs := by
  unfold wckStep
  split <;> (try simp only [wckEffect]) <;> (repeat' split)
  all_goals first
    | rfl
    | (rename_i h; unfold submitSync at h; split at h <;> cases h; rfl)

/-- The step lemma with the relation of the ghost generations: each step keeps `G`
for new `B' g' P'`. The earlier generations stay and the current generation only
grows, or no reader is active before and after the step. -/
def StepKeepsGh (sc : List (List Tx)) (z : List Nat) : Prop :=
  ∀ (s : Sys) (B : List Tx) (g : Nat) (P : List Tx) (x : Label × Sys), GateInv s →
    G sc z s B g P → x ∈ succs gateOpts s → ∃ B' g' P',
      ((B' = B ∧ P <+: P') ∨ ∀ r, (s.rdr r).st = .idle ∧ (x.2.rdr r).st = .idle) ∧
      G sc z x.2 B' g' P'

/-- Each step of the gated system keeps `G`. -/
theorem step_keeps_gh {sc : List (List Tx)} {z : List Nat} (hgd : GoodScripts sc) : StepKeepsGh sc z := by
  intro s B g P x hg hG hx
  unfold succs at hx
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hx
  rcases hx with (⟨i, hi, hx⟩ | ⟨j, hj, hx⟩) | hx
  rotate_right
  · simp only [rdrSuccs, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨r, hr, hx⟩ := hx
    split at hx
    · split at hx
      · simp at hx
      · rw [List.mem_singleton] at hx; subst hx; exact ⟨B, g, P, .inl ⟨rfl, List.prefix_refl _⟩, G_rbegin hG r hr (by assumption)⟩
    · rw [List.mem_singleton] at hx; subst hx; exact ⟨B, g, P, .inl ⟨rfl, List.prefix_refl _⟩, G_rend hG r _ hr (by assumption)⟩
  swap
  · generalize hop : s.ops.getD j ⟨0, 0, none⟩ = op at hx
    simp only [gateOpts] at hx
    split at hx
    · rename_i hres
      rcases List.mem_append.1 hx with hx | hx
      · by_cases he : s.errs > 0
        · simp only [he, ite_true, List.mem_singleton] at hx
          subst hx
          exact ⟨B, g, P, .inl ⟨rfl, List.prefix_refl _⟩, G_kfail hG⟩
        · simp [he] at hx
      · by_cases hgf : (s.ops.all fun x => x.res.isNone) = true
        · by_cases hsf : s.syncFailed = true
          · simp only [hgf, hsf, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.mem_singleton] at hx
            subst hx
            exact ⟨B, g, P, .inl ⟨rfl, List.prefix_refl _⟩, G_deliver false hG hj hop (by simp)⟩
          · by_cases hep : s.errPending = true
            · simp only [hgf, hsf, hep, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
                List.mem_singleton] at hx
              subst hx
              have hsf' : s.syncFailed = false := by simpa using hsf
              have h := G_kcheck_err hG hj hop
              simp only [hsf'] at h
              exact ⟨B, g, P, .inl ⟨rfl, List.prefix_refl _⟩, h⟩
            · simp only [hgf, hsf, hep, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
                List.mem_singleton] at hx
              subst hx
              have hnl : ¬ Lost s := fun hl => by
                rcases hg hl with h | h | ⟨op', hop', h⟩
                · exact hsf h
                · exact hep h
                · have := List.all_eq_true.1 hgf op' hop'
                  simp [h] at this
              have hsf' : s.syncFailed = false := by simpa using hsf
              have hep' : s.errPending = false := by simpa using hep
              have h := G_kcheck_ok hgd hG hnl hsf' hj hop
              simp only [hsf', hep'] at h
              exact ⟨B, g, P, .inl ⟨rfl, List.prefix_refl _⟩, h⟩
        · simp [hgf] at hx
    · rename_i b hres
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨B, g, P, .inl ⟨rfl, List.prefix_refl _⟩, G_deliver b hG hj hop (fun h => h ▸ hres)⟩
  rcases hjob : (s.conn i).job with _ | ⟨tx, sp, c, _ | _⟩ | ⟨c, _ | _, ret⟩ | ⟨c, ret⟩ <;>
    simp only [hjob] at hx
  · have hw : s.writer ≠ some i := not_writer_of_job hG (by simp [hjob])
    have hown := hG.ops.not_owner (i := i) (by simp [hjob]) (by simp [hjob])
    rcases List.mem_append.1 hx with hx | hx
    · rcases hscr : (s.conn i).script with _ | ⟨tx, rest⟩ <;> rw [hscr] at hx
      · simp at hx
      · cases hwn : s.writer <;> cases hck : s.ckW <;> simp [hwn, hck] at hx
        subst hx
        refine ⟨B, g, P, .inl ⟨rfl, List.prefix_refl _⟩, ?_⟩
        show G sc z (beginTx s i tx) B g P
        unfold beginTx
        exact G_begin hG hi hjob hscr hwn hck rfl rfl rfl
    · by_cases hc : s.ckpts > 0
      · simp only [hc, ite_true] at hx
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
        have hjob' : (Sys.conn { s with ckpts := s.ckpts - 1 } i).job = .idle := hjob
        exact ⟨B, g, P, .inl ⟨rfl, List.prefix_refl _⟩, G_ckptStart (G_frame hG rfl) hi hw hown hm (.inl rfl)
          (by rw [hjob']; rfl) (by rw [hjob']; rfl)⟩
      · simp [hc] at hx
  · rw [List.mem_singleton] at hx
    subst hx
    by_cases hw : s.writer = some i
    · obtain ⟨P', hp, h⟩ := G_wcore hgd hG hw hjob
      exact ⟨B, g, P', .inl ⟨rfl, hp⟩, h⟩
    · exact ⟨B, g, P, .inl ⟨rfl, List.prefix_refl _⟩, G_ncore hG hi hw hjob⟩
  · simp at hx
  · rw [List.mem_singleton] at hx
    subst hx
    obtain ⟨B', g', P', hgh, h⟩ := G_wckStep hG hi (not_writer_of_job hG (by simp [hjob])) hjob
    refine ⟨B', g', P', ?_, h⟩
    rcases hgh with hgh | hgh
    · exact .inl hgh
    · exact .inr fun r => ⟨hgh r, by simp only [Sys.rdr, wckStep_rdrs]; exact hgh r⟩
  · simp at hx
  · obtain ⟨B', g', P', hgh, h⟩ := G_pckStep hG hi (not_writer_of_job hG (by simp [hjob])) hjob x hx
    refine ⟨B', g', P', ?_, h⟩
    rcases hgh with hgh | hgh
    · exact .inl hgh
    · exact .inr fun r => ⟨hgh r, by simp only [Sys.rdr, pckStep_rdrs s i c ret x hx]; exact hgh r⟩

/-- The step lemma without the relation of the ghost generations. -/
theorem step_keeps {sc : List (List Tx)} {z : List Nat} (hgd : GoodScripts sc) : StepKeepsG sc z :=
  fun s B g P x hg hG hx =>
    let ⟨B', g', P', _, h⟩ := step_keeps_gh hgd s B g P x hg hG hx
    ⟨B', g', P', h⟩

/-- With the WAL fsync gate, after a crash at any reachable state with a WAL of
fewer than 2^32 frames, recovery gives the database after a prefix of the written
transactions, and that prefix holds every acknowledged transaction. Recovery runs
the extracted `wal_recovery::scan`; the frame bound keeps its frame counters in
range. `reads` gives any number of reader connections, which run the extracted
`claim_read_slot` concurrently with the writers and checkpoints. -/
theorem durable_reach {scripts : List (List Tx)} {pages errs ckpts : Nat} {reads : List Nat}
    {s : Sys}
    (hgd : GoodScripts scripts)
    (h : Relation.ReflTransGen (Step gateOpts) (init scripts pages errs ckpts reads) s)
    (hb : s.wal.length < 2^32) :
    ∃ S : List Tx, recover s = applyTxs (List.replicate pages 0) S ∧ ids S <+: s.written ∧
      (∀ t ∈ S, InS scripts t) ∧ ∀ a ∈ s.acked, a ∈ ids S :=
  durable_reach_of_step hgd (step_keeps hgd) h hb

end TursoProtocols.System.EndToEnd
