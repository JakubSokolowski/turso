import TursoProtocols.System.EndToEnd.Main

/-! # Reader safety in every reachable state

`restart_safe`: the step that starts a new WAL generation runs with no active
reader. `reader_safe`: a reader on a read slot `k ≥ 1` with read mark `m` sees
a backfill count of at most `m`, and the database file and every WAL checkpoint
hold or copy no frame after `m`. `reader0_safe`: while a reader holds read slot
0, no checkpoint holds the guard, so no checkpoint copies frames.

The gap: these theorems bound counters (the backfill count, the read marks and
the copy range of each checkpoint) and the frames that the database file holds
in each state. They do not state that the view of a reader (the database file
with the WAL frames `1..m` on top) stays the same across steps. That needs a
step lemma that relates the ghost generations `B P` of `G` across one step, and
`StepKeepsG` only gives some new `B' P'`. -/

open Aeneas Aeneas.Std Result
open turso_protocols

namespace TursoProtocols.System.EndToEnd
open TursoProtocols.System TursoProtocols.System.Durability

theorem rdr_mem {s : Sys} {r k m sn : Nat} (h : (s.rdr r).st = .active k m sn) : s.rdr r ∈ s.rdrs := by
  by_cases hr : r < s.rdrs.length
  · have e : s.rdr r = s.rdrs[r] := by simp [Sys.rdr, List.getD_eq_getElem?_getD, hr]
    rw [e]; exact List.getElem_mem hr
  · have e : s.rdr r = ⟨0, .idle⟩ := by simp [Sys.rdr, List.getD_eq_getElem?_getD, hr]
    rw [e] at h; cases h

theorem conn_job_of_ne_idle {s : Sys} {i : Nat} (h : (s.conn i).job ≠ .idle) : i < s.conns.length := by
  by_contra hi
  apply h
  simp [Sys.conn, List.getD_eq_getElem?_getD, hi]

/-- In a state of `G`, no reader is active while a connection holds the read
slots 1..4 for a restart: the restart also holds the guard, which holds read
slot 0. -/
theorem G_restart_idle {sc z} {s : Sys} {B g P} (hG : G sc z s B g P) {i : Nat}
    (hi : i < s.conns.length) (hr : restartOf (s.conn i).job = true) : ∀ r, (s.rdr r).st = .idle := by
  intro r
  cases hst : (s.rdr r).st with
  | idle => rfl
  | active k m sn =>
    exfalso
    obtain ⟨hk, hpos⟩ := hG.rd.held (rdr_mem hst) hst
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact hpos (hG.rd.lock (hG.guard.lock.2 ⟨i, hi, hG.guard.rst i hi hr⟩))
    · exact hpos (hG.rd.w k (hG.guard.rsl i hi hr k hk1 hk))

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

/-- The step that starts a new WAL generation. `apply_restart` (Model.lean,
`applyRestart`: max frame 0, backfill count 0, new read marks) runs only in
`PagerCkptCore::finish_restart`, which the pager checkpoint core calls in the
phases `TruncateWal` and `Finalize` and which restarts only when
`wal.restart_held` is set (Funs.lean, `wal_checkpoint.PagerCkptCore.finish_restart`).
The other caller, the `restartEarly` branch of `wckStep`, is off in `gateOpts`. -/
def RestartStep (s s' : Sys) : Prop :=
  ∃ i c ret l, (s.conn i).job = .pck c ret ∧ c.wal.restart_held = true ∧
    (c.phase = .TruncateWal ∨ c.phase = .Finalize) ∧ (l, s') ∈ pckStep s i c ret

/-- The state `s` is reachable by the gated system. -/
abbrev Reach (scripts : List (List Tx)) (pages errs ckpts : Nat) (reads : List Nat) (s : Sys) : Prop :=
  Relation.ReflTransGen (Step gateOpts) (init scripts pages errs ckpts reads) s

/-- The restart is safe for readers: in every reachable state, while a
connection holds the read slots 1..4 for a restart, no reader holds a read slot
(not slot 0, and not a slot `k ≥ 1` with any mark). So the step that starts a
new WAL generation begins and ends with every reader idle. -/
theorem restart_safe {scripts : List (List Tx)} {pages errs ckpts : Nat} {reads : List Nat}
    {s s' : Sys} (hgd : GoodScripts scripts) (h : Reach scripts pages errs ckpts reads s)
    (hx : RestartStep s s') : ∀ r, (s.rdr r).st = .idle ∧ (s'.rdr r).st = .idle := by
  obtain ⟨B, g, P, hG⟩ := G_reach (step_keeps hgd) h
  obtain ⟨i, c, ret, l, hj, hrh, -, hl⟩ := hx
  have hi : i < s.conns.length := conn_job_of_ne_idle (by rw [hj]; simp)
  have hidle := G_restart_idle hG hi (by rw [hj]; exact hrh)
  have e : s'.rdrs = s.rdrs := pckStep_rdrs s i c ret _ hl
  intro r
  exact ⟨hidle r, by simp only [Sys.rdr, e]; exact hidle r⟩

/-- A reader on read slot `k ≥ 1` with read mark `m`, in every reachable state:
the slot still has mark `m`, the backfill count is at most `m`, the database
file (durable `kd`, page cache `j`) holds the frames of this WAL generation only
up to `j ≤ m` over the earlier generations `B`, and each WAL checkpoint core
after `Start` copies the frames `nbackfill + 1 .. max_frame` with
`max_frame ≤ m` (the `Backfill` effect copies `frameRange min_frame max_frame`
of the core, see `G_bf`). -/
theorem reader_safe {scripts : List (List Tx)} {pages errs ckpts : Nat} {reads : List Nat}
    {s : Sys} (hgd : GoodScripts scripts) (h : Reach scripts pages errs ckpts reads s)
    {r k m sn : Nat} (hst : (s.rdr r).st = .active k m sn) (hk : k ≠ 0) :
    (s.marks.getD k wal_read.READMARK_NOT_USED).val = m ∧ s.nbackfill ≤ m ∧
    (∃ B kd j, kd ≤ j ∧ j ≤ m ∧
      s.dbDur = applyC ((s.wal.take kd).map cnt) (applyTxs (List.replicate pages 0) B) ∧
      merge s.dbDur s.dbVol = applyC ((s.wal.take j).map cnt) (applyTxs (List.replicate pages 0) B)) ∧
    ∀ i c w ret, (s.conn i).job = .wck c w ret → c.phase ≠ .Start →
      c.min_frame.val = s.nbackfill + 1 ∧ c.max_frame.val ≤ m := by
  obtain ⟨B, g, P, hG⟩ := G_reach (step_keeps hgd) h
  have hok := hG.rd.ok _ (rdr_mem hst)
  rw [hst] at hok
  obtain ⟨h5, -, hm⟩ := hok
  have hm := hm hk
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
  obtain ⟨kd, j, d1, d2, d3, d4, d5, d6⟩ := hG.db
  have hjm : j ≤ m := hm ▸ d3.2 k hk1 h5
  have htake : ∀ x ≤ mf s, (flat P).take x = (s.wal.take x).map cnt := fun x hx => by
    rw [← hG.shape, ← List.map_take, List.take_take, Nat.min_eq_left hx]
  refine ⟨hm, by omega, ⟨B, kd, j, d2, hjm, ?_, ?_⟩, fun i c w ret hj hp => ?_⟩
  · rw [d4, htake kd (by have := d3.1; omega)]
  · rw [d5, htake j d3.1]
  · have hi : i < s.conns.length := conn_job_of_ne_idle (by rw [hj]; simp)
    have hinv := d6 i hi
    rw [hj] at hinv
    obtain ⟨-, -, -, -, -, -, -, a8⟩ := hinv
    obtain ⟨-, b2, -, b4, -⟩ := a8 hp
    exact ⟨b2, hm ▸ b4.2 k hk1 h5⟩

/-- A reader on read slot 0 reads only the database file, with mark equal to the
backfill count. In every reachable state while it holds slot 0, the checkpoint
lock is free and no connection holds the guard, so each WAL checkpoint core is
at `Start` (it has not taken the guard, so it copies no frame) and each pager
checkpoint core has no guard and backfilled nothing. -/
theorem reader0_safe {scripts : List (List Tx)} {pages errs ckpts : Nat} {reads : List Nat}
    {s : Sys} (hgd : GoodScripts scripts) (h : Reach scripts pages errs ckpts reads s)
    {r m sn : Nat} (hst : (s.rdr r).st = .active 0 m sn) :
    m = s.nbackfill ∧ s.ckptLock = false ∧ (∀ i, guardOf (s.conn i).job = false) ∧
    (∀ i c w ret, (s.conn i).job = .wck c w ret → c.phase = .Start) ∧
    (∀ i c ret, (s.conn i).job = .pck c ret → c.wal.guard_held = false ∧ c.wal.backfilled.val = 0) := by
  obtain ⟨B, g, P, hG⟩ := G_reach (step_keeps hgd) h
  have hok := hG.rd.ok _ (rdr_mem hst)
  rw [hst] at hok
  have hpos := (hG.rd.held (rdr_mem hst) hst).2
  have hcl : s.ckptLock = false := by
    cases e : s.ckptLock
    · rfl
    · exact absurd (hG.rd.lock e) hpos
  have hng : ∀ i, guardOf (s.conn i).job = false := fun i => by
    cases e : guardOf (s.conn i).job
    · rfl
    · have hi : i < s.conns.length := conn_job_of_ne_idle (by intro h0; rw [h0] at e; cases e)
      have := hG.guard.lock.2 ⟨i, hi, e⟩
      rw [hcl] at this; cases this
  obtain ⟨_, _, -, -, -, -, -, d6⟩ := hG.db
  refine ⟨hok.2.1 rfl, hcl, hng, fun i c w ret hj => ?_, fun i c ret hj => ?_⟩
  · have hi : i < s.conns.length := conn_job_of_ne_idle (by rw [hj]; simp)
    have hinv := d6 i hi
    rw [hj] at hinv
    obtain ⟨-, -, -, -, -, -, -, a8⟩ := hinv
    by_contra hp
    have := (a8 hp).1
    have hg := hng i
    rw [hj] at hg
    simp only [guardOf] at hg
    rw [hg] at this; cases this
  · have hi : i < s.conns.length := conn_job_of_ne_idle (by rw [hj]; simp)
    have hinv := d6 i hi
    rw [hj] at hinv
    have hg := hng i
    rw [hj] at hg
    simp only [guardOf] at hg
    exact ⟨hg, (hinv.2.2.2.2.1 hg).1⟩

/-- Across every step from a reachable state in which a reader keeps its slot,
the value that its mark stands for stays: the backfill count for slot 0, the
read mark of the slot for a slot `k ≥ 1`. -/
theorem reader_pinned {scripts : List (List Tx)} {pages errs ckpts : Nat} {reads : List Nat}
    {s s' : Sys} (hgd : GoodScripts scripts) (h : Reach scripts pages errs ckpts reads s)
    (hx : Step gateOpts s s') {r k m sn : Nat} (hst : (s.rdr r).st = .active k m sn)
    (hst' : (s'.rdr r).st = .active k m sn) :
    (k = 0 → s'.nbackfill = s.nbackfill) ∧
    (k ≠ 0 → (s'.marks.getD k wal_read.READMARK_NOT_USED).val =
      (s.marks.getD k wal_read.READMARK_NOT_USED).val) := by
  obtain ⟨B, g, P, hG⟩ := G_reach (step_keeps hgd) h
  obtain ⟨B', g', P', hG'⟩ := G_reach (step_keeps hgd) (h.tail hx)
  have hok := hG.rd.ok _ (rdr_mem hst)
  have hok' := hG'.rd.ok _ (rdr_mem hst')
  rw [hst] at hok
  rw [hst'] at hok'
  exact ⟨fun h0 => (hok'.2.1 h0).symm.trans (hok.2.1 h0),
    fun h0 => (hok'.2.2 h0).trans (hok.2.2 h0).symm⟩

end TursoProtocols.System.EndToEnd
