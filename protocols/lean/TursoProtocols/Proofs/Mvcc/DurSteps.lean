import TursoProtocols.Proofs.Mvcc.DurInv

/-! # Each step keeps the invariants of the durability model -/

open Aeneas Aeneas.Std Result
open turso_protocols TursoProtocols.MvccDur

namespace TursoProtocols.Proofs.MvccDur

variable {ids : List U64} {sm : Bool} {s : Sys}

theorem inv_begin (hb : ids.length < 2 ^ 31) (I : Inv ids sm s) {x next ck cm : U64} {b : Bool}
    (hx : x ∈ ids) (hpc : s.pc x = .init) (hn : s.clock.val + 1 = next.val)
    (ht : rw_lock.try_read s.ckLock = ok (some ck)) : Inv ids sm (beginTx s x b next ck cm) := by
  obtain ⟨hidle, hck⟩ := ck_read (p := .active b) I.ckw hb ht hx (by simp [hpc, holdsRead]) rfl
  unfold beginTx Sys.setPc
  constructor <;> dsimp only
  case dom => upd_split x
              · intro h; exact absurd hx h
              · exact I.dom y
  case ckw => exact hck
  case excl => intro h; exact absurd hidle h
  case clk => intro _ _; omega
  case lcClk => rcases I.lcClk with h | h <;> [exact Or.inl h; (right; omega)]
  case tsClk => upd_split x
                · simp [tsOf]
                · intro e h; have := I.tsClk y e h; omega
  case tsUniq => exact uniq_same I.tsUniq (Or.inr rfl)
  case tsMeta => upd_split x
                 · simp [tsOf]
                 · exact I.tsMeta y
  case lcDone => upd_split x
                 · simp
                 · exact I.lcDone y
  case metaLc => exact I.metaLc
  case snapLc => exact I.snapLc
  case ckDone => upd_split x
                 · simp
                 · exact I.ckDone y
  case recs => exact recs_upd I.recs (by simp [hpc, recOf])
  case ckptMeta => exact I.ckptMeta
  case logMeta => exact I.logMeta
  case sync => intro hs; upd_split x
               · simp
               · exact I.sync hs y

theorem inv_prepare (I : Inv ids sm s) {x next : U64} {b : Bool}
    (hpc : s.pc x = .active b) (hn : s.clock.val + 1 = next.val) :
    Inv ids sm (prepareTx s x b next) := by
  have hidle := idle_of I (x := x) (by simp [hpc, holdsRead])
  have hx := mem_ids I (x := x) (by simp [hpc])
  have hc := I.clk x (by simp [hpc])
  unfold prepareTx Sys.setPc
  constructor <;> dsimp only
  case dom => upd_split x
              · intro h; exact absurd hx h
              · exact I.dom y
  case ckw => exact ck_same I.ckw (by simp [hpc, holdsRead])
  case excl => intro h; exact absurd hidle h
  case clk => intro _ _; omega
  case lcClk => rcases I.lcClk with h | h <;> [exact Or.inl h; (right; omega)]
  case tsClk => upd_split x
                · simp only [tsOf, Option.some.injEq]; intro e h; subst h; omega
                · intro e h; have := I.tsClk y e h; omega
  case tsUniq =>
    intro a c e ha hc'
    by_cases hax : a = x <;> by_cases hcx : c = x
    · rw [hax, hcx]
    · rw [hax, Function.update_self] at ha; rw [Function.update_of_ne hcx] at hc'
      simp only [tsOf, Option.some.injEq] at ha; subst ha
      have := I.tsClk c _ hc'; omega
    · rw [hcx, Function.update_self] at hc'; rw [Function.update_of_ne hax] at ha
      simp only [tsOf, Option.some.injEq] at hc'; subst hc'
      have := I.tsClk a _ ha; omega
    · rw [Function.update_of_ne hax] at ha; rw [Function.update_of_ne hcx] at hc'
      exact I.tsUniq a c e ha hc'
  case tsMeta => upd_split x
                 · simp only [tsOf, Option.some.injEq]; intro e _ h; subst h
                   have := I.metaLc; rcases I.lcClk with h | h <;> omega
                 · exact I.tsMeta y
  case lcDone => upd_split x
                 · simp
                 · exact I.lcDone y
  case metaLc => exact I.metaLc
  case snapLc => exact I.snapLc
  case ckDone => upd_split x
                 · simp
                 · exact I.ckDone y
  case recs => exact recs_upd I.recs (by simp [hpc, recOf])
  case ckptMeta => exact I.ckptMeta
  case logMeta => exact I.logMeta
  case sync => intro hs; upd_split x
               · simp
               · exact I.sync hs y

theorem inv_lock (I : Inv ids sm s) {x e cm : U64} {b : Bool}
    (hpc : s.pc x = .preparing b e) : Inv ids sm (lockCommit s x e cm) := by
  have hidle := idle_of I (x := x) (by simp [hpc, holdsRead])
  have hx := mem_ids I (x := x) (by simp [hpc])
  unfold lockCommit Sys.setPc
  constructor <;> dsimp only
  case dom => upd_split x
              · intro h; exact absurd hx h
              · exact I.dom y
  case ckw => exact ck_same I.ckw (by simp [hpc, holdsRead])
  case excl => intro h; exact absurd hidle h
  case clk => exact fun _ _ => I.clk x (by simp [hpc])
  case lcClk => exact I.lcClk
  case tsClk => upd_split x
                · exact fun e' h => I.tsClk x e' (by simpa [hpc, tsOf] using h)
                · exact I.tsClk y
  case tsUniq => exact uniq_same I.tsUniq (Or.inl (by simp [hpc, tsOf]))
  case tsMeta => upd_split x
                 · exact fun e' _ h => I.tsMeta x e' (by simp [hpc, holdsRead]) (by simpa [hpc, tsOf] using h)
                 · exact I.tsMeta y
  case lcDone => upd_split x
                 · simp
                 · exact I.lcDone y
  case metaLc => exact I.metaLc
  case snapLc => exact I.snapLc
  case ckDone => upd_split x
                 · simp
                 · exact I.ckDone y
  case recs => exact recs_upd I.recs (by simp [hpc, recOf])
  case ckptMeta => exact I.ckptMeta
  case logMeta => exact I.logMeta
  case sync => intro hs; upd_split x
               · simp
               · exact I.sync hs y

theorem inv_append (I : Inv ids sm s) {x e : U64}
    (hpc : s.pc x = .locked e) : Inv ids sm (appendRec s x e) := by
  have hidle := idle_of I (x := x) (by simp [hpc, holdsRead])
  have hx := mem_ids I (x := x) (by simp [hpc])
  have hm := I.tsMeta x e (by simp [hpc, holdsRead]) (by simp [hpc, tsOf])
  unfold appendRec Sys.setPc
  constructor <;> dsimp only
  case dom => upd_split x
              · intro h; exact absurd hx h
              · exact I.dom y
  case ckw => exact ck_same I.ckw (by simp [hpc, holdsRead])
  case excl => intro h; exact absurd hidle h
  case clk => exact fun _ _ => I.clk x (by simp [hpc])
  case lcClk => exact I.lcClk
  case tsClk => upd_split x
                · exact fun e' h => I.tsClk x e' (by simpa [hpc, tsOf] using h)
                · exact I.tsClk y
  case tsUniq => exact uniq_same I.tsUniq (Or.inl (by simp [hpc, tsOf]))
  case tsMeta => upd_split x
                 · exact fun e' _ h => I.tsMeta x e' (by simp [hpc, holdsRead]) (by simpa [hpc, tsOf] using h)
                 · exact I.tsMeta y
  case lcDone => upd_split x
                 · simp
                 · exact I.lcDone y
  case metaLc => exact I.metaLc
  case snapLc => exact I.snapLc
  case ckDone => upd_split x
                 · simp
                 · exact I.ckDone y
  case recs =>
    intro r hr
    by_cases hnew : r = (x, e)
    · subst hnew; simp [recOf]
    · refine recs_upd (M := fun r => r ∈ s.ckpt ∨ InL s r) I.recs (by simp [hpc, recOf]) r ?_
      rcases hr with hr | (hr | ⟨old, ho, hr⟩)
      · exact Or.inl hr
      · simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | hr
        · exact Or.inr (Or.inl hr)
        · exact absurd hr hnew
      · exact Or.inr (Or.inr ⟨old, ho, hr⟩)
  case ckptMeta => exact I.ckptMeta
  case logMeta =>
    intro r hr hle
    rcases hr with hr | hr
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | hr
      · exact I.logMeta r (Or.inl hr) hle
      · subst hr; dsimp only at hle; omega
    · exact I.logMeta r (Or.inr hr) hle
  case sync =>
    intro hs; upd_split x
    · simp
    · intro e' h
      rcases I.sync hs y e' h with h | h
      · left; rw [List.take_append]; exact List.mem_append_left _ h
      · exact Or.inr h

theorem inv_sync (I : Inv ids sm s) : Inv ids sm (syncLog s) := by
  unfold syncLog
  have hL : ∀ r, InL { s with durable := s.log.length, olds := [] } r → InL s r := by
    intro r hr; rcases hr with hr | ⟨_, ho, _⟩
    · exact Or.inl hr
    · simp at ho
  constructor <;> dsimp only
  case dom => exact I.dom
  case ckw => exact I.ckw
  case excl => exact I.excl
  case clk => exact I.clk
  case lcClk => exact I.lcClk
  case tsClk => exact I.tsClk
  case tsUniq => exact I.tsUniq
  case tsMeta => exact I.tsMeta
  case lcDone => exact I.lcDone
  case metaLc => exact I.metaLc
  case snapLc => exact I.snapLc
  case ckDone => exact I.ckDone
  case recs => exact fun r hr => I.recs r (hr.imp_right (hL r))
  case ckptMeta => exact I.ckptMeta
  case logMeta => exact fun r hr => I.logMeta r (hL r hr)
  case sync =>
    intro hs y e h
    rcases I.sync hs y e h with h | h
    · left; rw [List.take_length]; exact List.mem_of_mem_take h
    · exact Or.inr h

theorem inv_unlock (I : Inv ids sm s) {x e cm : U64} (hpc : s.pc x = .appended e)
    (hsy : sm = true → (x, e) ∈ s.log.take s.durable) : Inv ids sm (unlockCommit s x e cm) := by
  have hidle := idle_of I (x := x) (by simp [hpc, holdsRead])
  have hx := mem_ids I (x := x) (by simp [hpc])
  unfold unlockCommit Sys.setPc
  constructor <;> dsimp only
  case dom => upd_split x
              · intro h; exact absurd hx h
              · exact I.dom y
  case ckw => exact ck_same I.ckw (by simp [hpc, holdsRead])
  case excl => intro h; exact absurd hidle h
  case clk => exact fun _ _ => I.clk x (by simp [hpc])
  case lcClk => exact I.lcClk
  case tsClk => upd_split x
                · exact fun e' h => I.tsClk x e' (by simpa [hpc, tsOf] using h)
                · exact I.tsClk y
  case tsUniq => exact uniq_same I.tsUniq (Or.inl (by simp [hpc, tsOf]))
  case tsMeta => upd_split x
                 · exact fun e' _ h => I.tsMeta x e' (by simp [hpc, holdsRead]) (by simpa [hpc, tsOf] using h)
                 · exact I.tsMeta y
  case lcDone => upd_split x
                 · simp
                 · exact I.lcDone y
  case metaLc => exact I.metaLc
  case snapLc => exact I.snapLc
  case ckDone => upd_split x
                 · simp
                 · exact I.ckDone y
  case recs => exact recs_upd I.recs (by simp [hpc, recOf])
  case ckptMeta => exact I.ckptMeta
  case logMeta => exact I.logMeta
  case sync => intro hs; upd_split x
               · simp only [TPc.logged.injEq, reduceCtorEq, or_false, false_or]
                 intro e' h; subst h; exact Or.inl (hsy hs)
               · exact I.sync hs y

theorem inv_commit (I : Inv ids sm s) {x e : U64} (hpc : s.pc x = .logged e) :
    Inv ids sm (commitEnd s x e) := by
  have hidle := idle_of I (x := x) (by simp [hpc, holdsRead])
  have hx := mem_ids I (x := x) (by simp [hpc])
  have he := I.tsClk x e (by simp [hpc, tsOf])
  unfold commitEnd Sys.setPc
  constructor <;> dsimp only
  case dom => upd_split x
              · intro h; exact absurd hx h
              · exact I.dom y
  case ckw => exact ck_same I.ckw (by simp [hpc, holdsRead])
  case excl => intro h; exact absurd hidle h
  case clk => exact fun _ _ => I.clk x (by simp [hpc])
  case lcClk => split_ifs <;> rcases I.lcClk with h | h <;> omega
  case tsClk => upd_split x
                · exact fun e' h => I.tsClk x e' (by simpa [hpc, tsOf] using h)
                · exact I.tsClk y
  case tsUniq => exact uniq_same I.tsUniq (Or.inl (by simp [hpc, tsOf]))
  case tsMeta => upd_split x
                 · exact fun e' _ h => I.tsMeta x e' (by simp [hpc, holdsRead]) (by simpa [hpc, tsOf] using h)
                 · exact I.tsMeta y
  case lcDone => upd_split x
                 · simp only [TPc.committed.injEq, reduceCtorEq, or_false]
                   intro e' h; subst h; split_ifs <;> omega
                 · intro e' h; have := I.lcDone y e' h; split_ifs <;> omega
  case metaLc => have := I.metaLc; split_ifs <;> omega
  case snapLc => intro t snap h; rw [hidle] at h; cases h
  case ckDone => upd_split x
                 · simp
                 · exact I.ckDone y
  case recs => exact recs_upd I.recs (by simp [hpc, recOf])
  case ckptMeta => exact I.ckptMeta
  case logMeta => exact I.logMeta
  case sync => intro hs; upd_split x
               · simp only [TPc.committed.injEq, reduceCtorEq, or_false, false_or]
                 intro e' h; subst h; exact I.sync hs x e (Or.inl hpc)
               · exact I.sync hs y

theorem inv_finish (I : Inv ids sm s) {x e ck : U64} (hpc : s.pc x = .committed e)
    (hu : rw_lock.unlock s.ckLock = ok ck) : Inv ids sm (finishTx s x e ck) := by
  have hidle := idle_of I (x := x) (by simp [hpc, holdsRead])
  have hx := mem_ids I (x := x) (by simp [hpc])
  unfold finishTx Sys.setPc
  constructor <;> dsimp only
  case dom => upd_split x
              · intro h; exact absurd hx h
              · exact I.dom y
  case ckw => exact ck_unlockR I.ckw hidle hu hx (by simp [hpc, holdsRead]) (by simp [holdsRead])
  case excl => intro h; exact absurd hidle h
  case clk => exact fun _ _ => I.clk x (by simp [hpc])
  case lcClk => exact I.lcClk
  case tsClk => upd_split x
                · exact fun e' h => I.tsClk x e' (by simpa [hpc, tsOf] using h)
                · exact I.tsClk y
  case tsUniq => exact uniq_same I.tsUniq (Or.inl (by simp [hpc, tsOf]))
  case tsMeta => upd_split x
                 · simp [holdsRead]
                 · exact I.tsMeta y
  case lcDone => upd_split x
                 · simp only [TPc.done.injEq, reduceCtorEq, false_or]
                   intro e' h; subst h; exact I.lcDone x e (Or.inl hpc)
                 · exact I.lcDone y
  case metaLc => exact I.metaLc
  case snapLc => exact I.snapLc
  case ckDone => intro y e' h; rw [hidle] at h; simp [wrote] at h
  case recs => exact recs_upd I.recs (by simp [hpc, recOf])
  case ckptMeta => exact I.ckptMeta
  case logMeta => exact I.logMeta
  case sync => intro hs; upd_split x
               · simp only [TPc.done.injEq, reduceCtorEq, false_or]
                 intro e' h; subst h; exact I.sync hs x e (Or.inr (Or.inl hpc))
               · exact I.sync hs y

theorem inv_abort (I : Inv ids sm s) {x ck cm : U64} {b : Bool}
    (hpc : s.pc x = .active b ∨ ∃ e, s.pc x = .preparing b e)
    (hu : rw_lock.unlock s.ckLock = ok ck) : Inv ids sm (abortTx s x ck cm) := by
  have hr : holdsRead (s.pc x) = true := by rcases hpc with h | ⟨e, h⟩ <;> simp [h, holdsRead]
  have hidle := idle_of I hr
  have hx := mem_ids I (x := x) (by rcases hpc with h | ⟨e, h⟩ <;> simp [h])
  have hrec : recOf (s.pc x) = none := by rcases hpc with h | ⟨e, h⟩ <;> simp [h, recOf]
  unfold abortTx Sys.setPc
  constructor <;> dsimp only
  case dom => upd_split x
              · intro h; exact absurd hx h
              · exact I.dom y
  case ckw => exact ck_unlockR I.ckw hidle hu hx hr (by simp [holdsRead])
  case excl => intro h; exact absurd hidle h
  case clk => exact fun _ _ => I.clk x (by rcases hpc with h | ⟨e, h⟩ <;> simp [h])
  case lcClk => exact I.lcClk
  case tsClk => upd_split x
                · simp [tsOf]
                · exact I.tsClk y
  case tsUniq => exact uniq_same I.tsUniq (Or.inr rfl)
  case tsMeta => upd_split x
                 · simp [holdsRead]
                 · exact I.tsMeta y
  case lcDone => upd_split x
                 · simp
                 · exact I.lcDone y
  case metaLc => exact I.metaLc
  case snapLc => exact I.snapLc
  case ckDone => upd_split x
                 · simp
                 · exact I.ckDone y
  case recs => exact recs_upd I.recs (by simp [hrec])
  case ckptMeta => exact I.ckptMeta
  case logMeta => exact I.logMeta
  case sync => intro hs; upd_split x
               · simp
               · exact I.sync hs y

theorem inv_ckStart (hb : ids.length < 2 ^ 31) (I : Inv ids sm s) {trunc : Bool} {f snap ck : U64}
    (hck : s.ck = .idle) (ht : rw_lock.try_write s.ckLock = ok (some ck)) (hf : floorOf ids s f)
    (hs : mvcc_durability.checkpoint_snapshot_ts s.lastCommitted f = ok snap) :
    Inv ids sm (ckStart s trunc snap ck) := by
  obtain ⟨h0, hw⟩ := ck_write (ck' := .locked trunc snap) I.ckw hb ht (by simp)
  have hnone : ∀ x, holdsRead (s.pc x) = false := by
    intro x
    by_cases hx : x ∈ ids
    · exact readers_zero h0 x hx
    · simp [I.dom x hx, holdsRead]
  have hfm : f.val = U64.max := by
    rcases hf.2 with h | ⟨x, _, h⟩
    · exact h
    · have := holdsRead_of_preparingAt h; simp [hnone x] at this
  have hsnap : snap = s.lastCommitted := by
    refine snap_of_max hfm ?_ hs
    have := s.clock.hBounds
    rw [U64.max_eq]
    simp only [UScalarTy.U64_numBits_eq] at this
    rcases I.lcClk with h | h <;> omega
  unfold ckStart
  constructor <;> dsimp only
  case dom => exact I.dom
  case ckw => exact hw
  case excl => exact fun _ => hnone
  case clk => exact I.clk
  case lcClk => exact I.lcClk
  case tsClk => exact I.tsClk
  case tsUniq => exact I.tsUniq
  case tsMeta => exact I.tsMeta
  case lcDone => exact I.lcDone
  case metaLc => exact I.metaLc
  case snapLc => intro t sn h; simp only [CkPc.locked.injEq] at h; rw [← h.2, hsnap]
  case ckDone => intro _ _ h; simp [wrote] at h
  case recs => exact I.recs
  case ckptMeta => exact I.ckptMeta
  case logMeta => exact I.logMeta
  case sync => exact I.sync

theorem inv_ckWrite (I : Inv ids sm s) {trunc : Bool} {snap : U64}
    (hck : s.ck = .locked trunc snap) : Inv ids sm (ckWrite ids s trunc snap) := by
  have hne : s.ck ≠ .idle := by simp [hck]
  have hnone := I.excl hne
  have hsnap := I.snapLc trunc snap hck
  have hle : s.metaTs.val ≤ snap.val := hsnap ▸ I.metaLc
  unfold ckWrite
  constructor <;> dsimp only
  case dom => exact I.dom
  case ckw => exact ck_move I.ckw hne (by simp)
  case excl => exact fun _ => hnone
  case clk => exact I.clk
  case lcClk => exact I.lcClk
  case tsClk => exact I.tsClk
  case tsUniq => exact I.tsUniq
  case tsMeta => intro x e h; simp [hnone x] at h
  case lcDone => exact I.lcDone
  case metaLc => split_ifs <;> [rw [← hsnap]; exact I.metaLc]
  case snapLc => intro _ _ h; cases h
  case ckDone =>
    intro x e _ hpc
    refine List.mem_append_right _ (collect_of (mem_ids I (by simp [hpc])) hpc ?_)
    rw [hsnap]; exact I.lcDone x e (Or.inr hpc)
  case recs =>
    intro r hr
    rcases hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact I.recs r (Or.inl hr)
      · simp [(mem_collect hr).1, recOf]
    · exact I.recs r (Or.inr hr)
  case ckptMeta =>
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · have := I.ckptMeta r hr; split_ifs <;> omega
    · have := (mem_collect hr).2; split_ifs <;> omega
  case logMeta =>
    intro r hr hrl
    by_cases hm : r.2.val ≤ s.metaTs.val
    · exact List.mem_append_left _ (I.logMeta r hr hm)
    · have hrs : r.2.val ≤ snap.val := by split_ifs at hrl <;> omega
      have hrec := I.recs r (Or.inr hr)
      have hd := holdsRead_of_recOf hrec (hnone r.1)
      refine List.mem_append_right _ ?_
      have := collect_of (ids := ids) (s := s) (snap := snap) (mem_ids I (by simp [hd])) hd hrs
      exact this
  case sync =>
    intro hs x e h
    exact (I.sync hs x e h).imp_right (List.mem_append_left _)

theorem inv_ckTrunc (I : Inv ids sm s) {trunc ok' : Bool}
    (hck : s.ck = .written trunc) : Inv ids sm (ckTrunc s ok') := by
  have hne : s.ck ≠ .idle := by simp [hck]
  have hnone := I.excl hne
  have hw : wrote s.ck = true := by simp [hck, wrote]
  unfold ckTrunc
  cases ok'
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor <;> dsimp only
    case dom => exact I.dom
    case ckw => exact ck_move I.ckw hne (by simp)
    case excl => exact fun _ => hnone
    case clk => exact I.clk
    case lcClk => exact I.lcClk
    case tsClk => exact I.tsClk
    case tsUniq => exact I.tsUniq
    case tsMeta => exact I.tsMeta
    case lcDone => exact I.lcDone
    case metaLc => exact I.metaLc
    case snapLc => intro _ _ h; cases h
    case ckDone => exact fun x e _ => I.ckDone x e hw
    case recs => exact I.recs
    case ckptMeta => exact I.ckptMeta
    case logMeta => exact I.logMeta
    case sync => exact I.sync
  · simp only [↓reduceIte]
    have hL : ∀ r, (r ∈ ([] : List Rec) ∨ ∃ old ∈ s.log :: s.olds, r ∈ old) → InL s r := by
      intro r hr
      rcases hr with hr | ⟨old, ho, hr⟩
      · simp at hr
      · rcases List.mem_cons.1 ho with ho | ho
        · subst ho; exact Or.inl hr
        · exact Or.inr ⟨old, ho, hr⟩
    constructor <;> dsimp only
    case dom => exact I.dom
    case ckw => exact ck_move I.ckw hne (by simp)
    case excl => exact fun _ => hnone
    case clk => exact I.clk
    case lcClk => exact I.lcClk
    case tsClk => exact I.tsClk
    case tsUniq => exact I.tsUniq
    case tsMeta => exact I.tsMeta
    case lcDone => exact I.lcDone
    case metaLc => exact I.metaLc
    case snapLc => intro _ _ h; cases h
    case ckDone => exact fun x e _ => I.ckDone x e hw
    case recs => exact fun r hr => I.recs r (hr.imp_right (hL r))
    case ckptMeta => exact I.ckptMeta
    case logMeta => exact fun r hr => I.logMeta r (hL r hr)
    case sync =>
      intro _ x e h
      right
      rcases h with h | h | h
      · have := hnone x; simp [h, holdsRead] at this
      · have := hnone x; simp [h, holdsRead] at this
      · exact I.ckDone x e hw h

theorem inv_ckEnd (I : Inv ids sm s) {ck : U64} (hck : s.ck = .truncated)
    (hu : rw_lock.unlock s.ckLock = ok ck) : Inv ids sm (ckEnd s ck) := by
  have hne : s.ck ≠ .idle := by simp [hck]
  have hnone := I.excl hne
  unfold ckEnd
  constructor <;> dsimp only
  case dom => exact I.dom
  case ckw => exact ck_unlockW I.ckw hne (readers_none hnone) hu
  case excl => intro h; exact absurd rfl h
  case clk => exact I.clk
  case lcClk => exact I.lcClk
  case tsClk => exact I.tsClk
  case tsUniq => exact I.tsUniq
  case tsMeta => exact I.tsMeta
  case lcDone => exact I.lcDone
  case metaLc => exact I.metaLc
  case snapLc => intro _ _ h; cases h
  case ckDone => intro _ _ h; simp [wrote] at h
  case recs => exact I.recs
  case ckptMeta => exact I.ckptMeta
  case logMeta => exact I.logMeta
  case sync => exact I.sync

theorem inv_init : Inv ids sm Sys.init := by
  constructor <;> simp [Sys.init, tsOf, holdsRead, InL, wrote]
  case ckw => simp [CkOk, readers, holdsRead, ckBit]

theorem inv_step (hb : ids.length < 2 ^ 31) {W : U64 → Nat → Option Nat} {s s' : Sys}
    (I : Inv ids sm s) (h : Step ids W sm s s') : Inv ids sm s' := by
  cases h with
  | begin x next ck hx hpc hn ht => exact inv_begin hb I hx hpc hn ht
  | beginExcl x next ck cm hx hpc hn ht _ => exact inv_begin hb I hx hpc hn ht
  | prepare x next b hpc hn => exact inv_prepare I hpc hn
  | lock x e cm hpc _ => exact inv_lock I hpc
  | lockExcl x e hpc => exact inv_lock I hpc
  | append x e hpc => exact inv_append I hpc
  | sync => exact inv_sync I
  | unlock x e cm hpc hsy _ => exact inv_unlock I hpc hsy
  | commit x e hpc => exact inv_commit I hpc
  | finish x e ck hpc hu => exact inv_finish I hpc hu
  | abort x ck hpc hu => exact inv_abort I hpc hu
  | abortExcl x ck cm hpc _ hu => exact inv_abort I hpc hu
  | ckStart trunc f snap ck hck ht hf hs => exact inv_ckStart hb I hck ht hf hs
  | ckWrite trunc snap hck => exact inv_ckWrite I hck
  | ckTrunc trunc ok' hck _ => exact inv_ckTrunc I hck
  | ckEnd ck hck hu => exact inv_ckEnd I hck hu

theorem inv_reach (hb : ids.length < 2 ^ 31) {W : U64 → Nat → Option Nat} {s : Sys}
    (h : Reach ids W sm s) : Inv ids sm s := by
  induction h with
  | refl => exact inv_init
  | tail _ hst ih => exact inv_step hb ih hst

theorem cinv_step {W : U64 → Nat → Option Nat} {s s' : Sys}
    (C : CInv s) (h : Step ids W sm s s') : CInv s' := by
  cases h with
  | begin x next ck hx hpc hn ht =>
    exact ⟨cm_same C.cm (by simp [hpc, holdsCommit]), C.oldsDur⟩
  | beginExcl x next ck cm hx hpc hn ht hc =>
    exact ⟨(cm_acq C.cm hc (by simp [holdsCommit])).2, C.oldsDur⟩
  | prepare x next b hpc hn =>
    exact ⟨cm_same C.cm (by cases b <;> simp [hpc, holdsCommit]), C.oldsDur⟩
  | lock x e cm hpc hc =>
    exact ⟨(cm_acq C.cm hc (by simp [holdsCommit])).2, C.oldsDur⟩
  | lockExcl x e hpc => exact ⟨cm_same C.cm (by simp [hpc, holdsCommit]), C.oldsDur⟩
  | append x e hpc => exact ⟨cm_same C.cm (by simp [hpc, holdsCommit]), C.oldsDur⟩
  | sync => exact ⟨C.cm, fun h => absurd rfl h⟩
  | unlock x e cm hpc _ hu =>
    exact ⟨cm_rel C.cm (by simp [hpc, holdsCommit]) hu (by simp [holdsCommit]), C.oldsDur⟩
  | commit x e hpc => exact ⟨cm_same C.cm (by simp [hpc, holdsCommit]), C.oldsDur⟩
  | finish x e ck hpc hu => exact ⟨cm_same C.cm (by simp [hpc, holdsCommit]), C.oldsDur⟩
  | abort x ck hpc hu =>
    exact ⟨cm_same C.cm (by rcases hpc with h | ⟨e, h⟩ <;> simp [h, holdsCommit]), C.oldsDur⟩
  | abortExcl x ck cm hpc hc _ =>
    exact ⟨cm_rel C.cm (by rcases hpc with h | ⟨e, h⟩ <;> simp [h, holdsCommit]) hc
      (by simp [holdsCommit]), C.oldsDur⟩
  | ckStart trunc f snap ck _ _ _ _ => exact ⟨C.cm, C.oldsDur⟩
  | ckWrite trunc snap _ => exact ⟨C.cm, C.oldsDur⟩
  | ckTrunc trunc ok' _ _ =>
    cases ok'
    · exact ⟨C.cm, C.oldsDur⟩
    · exact ⟨C.cm, fun _ => rfl⟩
  | ckEnd ck _ _ => exact ⟨C.cm, C.oldsDur⟩

theorem cinv_reach {W : U64 → Nat → Option Nat} {s : Sys} (h : Reach ids W sm s) : CInv s := by
  induction h with
  | refl => exact ⟨Or.inr ⟨fun _ => rfl, rfl⟩, fun h => absurd rfl h⟩
  | tail _ hst ih => exact cinv_step ih hst

end TursoProtocols.Proofs.MvccDur
