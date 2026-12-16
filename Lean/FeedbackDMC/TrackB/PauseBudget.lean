module

public import FeedbackDMC.TrackB.CoupledProcess

/-!
# Pathwise Pause Budgets and Direct-Atom Modification Bound (DG §§1–3)

Formalizes Lemma DG of G19 on the finite coupled trajectory space `CoupledSpace X Y n`:
- Elementary harmonic sum bound `harmonic_sum_le` (`∑_{r < k} 1/(r+1) ≤ 1 + ln(max k 1)`)
  and DG Eq. (2) per-atom modification bound (`segData_direct_modCount_div_n_le`,
  `segPost_direct_modCount_div_n_le`)
- Positive-probability pause witness (`evalStep_pause_witness`) partitioning every realized
  running pause into ordinary rank-forbidden, ordinary direct-forbidden, and averaged pauses
- **DG §1 (`ordinary_rank_pause_bound`)**: ancestor upper-value charging per `(segment, rankSlot)`
  via `RateChecks.Boundary.charge_intervals` (`≤ C^2 * t + O(1/n)`)
- **DG §2 (`ordinary_direct_pause_bound`)**: balanced modification count (`card_balancedModInput_ge`)
  and departure-ordered harmonic charging via `RateChecks.Boundary.charge_by_departure`
  (`≤ C^2 * t + O(1/n)`)
- **DG §3 (`averaged_pause_bound`)**: DG Eq. (3) uniform-mix column drop and non-renewable
  global `globalZStar` charging via `RateChecks.Boundary.{target_in_band, capped_drop, charge_intervals}`
  (per RT-5, `≤ 12 * C^2 * t + Nseg / n`)
- Combined pathwise and expected pause budgets (`pauseFrac_le_explicit`,
  `expected_pauseFrac_le_explicit`, `expected_pauseFrac_le_360`, `expected_pauseFrac_le_1000`).
-/

@[expose] public section

namespace FeedbackDMC.TrackB

open Finset BigOperators Classical

/-! ### 1. Elementary Inequalities and DG Eq. (2) Per-Atom Modification Bound -/

/-- Harmonic sum upper bound: `∑_{r < k} 1 / (r + 1) ≤ 1 + ln (max k 1)`. -/
lemma harmonic_sum_le (k : ℕ) :
    ∑ r ∈ Finset.range k, (1 : ℝ) / ((r : ℝ) + 1) ≤ 1 + Real.log ((max k 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    cases m with
    | zero => simp
    | succ m' =>
      have hm1 : max (m' + 1) 1 = m' + 1 := Nat.max_eq_left (by omega)
      have hm2 : max (m' + 2) 1 = m' + 2 := Nat.max_eq_left (by omega)
      rw [hm1] at ih
      rw [hm2]
      have hpos1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
      have hlog : (1 : ℝ) / (((m' + 1 : ℕ) : ℝ) + 1) ≤
          Real.log ((m' + 2 : ℕ) : ℝ) - Real.log ((m' + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at h1
        have halg : ((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ) - 1 =
            -((1 : ℝ) / (((m' + 1 : ℕ) : ℝ) + 1)) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- For any real `x ≥ 1`, `x / 2 ≤ ⌊x⌋₊`. -/
lemma half_le_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (Nat.floor x : ℝ) := by
  by_cases h2 : x < 2
  · have hfl : 1 ≤ Nat.floor x := Nat.floor_pos.mpr hx
    have hflR : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hfl
    linarith
  · have hlt := Nat.lt_floor_add_one x
    linarith

/-- **DG Eq. (2)** on `SegData`: every currently alive direct-atom ancestor `u ∈ seg.dirAlive`
    has modification fraction `modCount u / n ≤ t * ((s - s0) / n) + (1 + ln K) / n`. -/
lemma segData_direct_modCount_div_n_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n}
    {st : TrackA.GameState ctx.p.K} {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    {u : Fin seg.st0.recs.length} (hu : u ∈ seg.dirAlive) :
    (seg.modCount u : ℝ) / (ctx.n : ℝ) ≤
      ctx.p.t * (((s - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) +
      (1 + Real.log (ctx.p.K : ℝ)) / (ctx.n : ℝ) := by
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  have hne : seg.dirAlive.Nonempty := ⟨u, hu⟩
  have h1 := balanced_le_mean_add_one seg.modCount seg.hdir_bal hu
  have h2 := seg.hdir_mean hne
  have hc_pos : (0 : ℝ) < (seg.dirAlive.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hc_ge1 : (1 : ℝ) ≤ (seg.dirAlive.card : ℝ) := by exact_mod_cast hne.card_pos
  have hstart_pos : (0 : ℝ) < (seg.dirStartCard : ℝ) :=
    lt_of_lt_of_le hc_pos (by exact_mod_cast seg.hdirAlive_card_le)
  have hratio_le : (seg.dirStartCard : ℝ) / (seg.dirAlive.card : ℝ) ≤ (ctx.p.K : ℝ) := by
    rw [div_le_iff₀ hc_pos]
    have hK : (seg.dirStartCard : ℝ) ≤ (ctx.p.K : ℝ) := by exact_mod_cast seg.hdirStartCard_le
    nlinarith [show (0 : ℝ) ≤ (ctx.p.K : ℝ) by positivity]
  have hlog_le : Real.log ((seg.dirStartCard : ℝ) / (seg.dirAlive.card : ℝ)) ≤ Real.log (ctx.p.K : ℝ) :=
    Real.log_le_log (div_pos hstart_pos hc_pos) hratio_le
  have htot : (seg.modCount u : ℝ) ≤
      ctx.p.t * ((s - seg.s0 : ℕ) : ℝ) + (1 + Real.log (ctx.p.K : ℝ)) := by linarith
  have hdiv := div_le_div_of_nonneg_right htot hn_pos.le
  rw [add_div, mul_div_assoc] at hdiv
  exact hdiv

/-- **DG Eq. (2)** on `SegPost`: every surviving direct-atom ancestor `u ∈ post.dirAlive'`
    has modification fraction `modCount' u / n ≤ t * ((s + 1 - s0) / n) + (1 + ln K) / n`. -/
lemma segPost_direct_modCount_div_n_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {hs_lt : s < ctx.n}
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {seg : SegData ctx s hs st j hj yPref} {e : X × Option Y}
    (post : SegPost ctx hs_lt strat seg e)
    {u : Fin seg.st0.recs.length} (hu : u ∈ post.dirAlive') :
    (post.modCount' u : ℝ) / (ctx.n : ℝ) ≤
      ctx.p.t * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) +
      (1 + Real.log (ctx.p.K : ℝ)) / (ctx.n : ℝ) := by
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  have hne : post.dirAlive'.Nonempty := ⟨u, hu⟩
  have h1 := balanced_le_mean_add_one post.modCount' post.hdir_bal' hu
  have h2 := post.hdir_mean' hne
  have hc_pos : (0 : ℝ) < (post.dirAlive'.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hc_ge1 : (1 : ℝ) ≤ (post.dirAlive'.card : ℝ) := by exact_mod_cast hne.card_pos
  have hstart_pos : (0 : ℝ) < (seg.dirStartCard : ℝ) :=
    lt_of_lt_of_le hc_pos (by exact_mod_cast post.hdirAlive'_card_le)
  have hratio_le : (seg.dirStartCard : ℝ) / (post.dirAlive'.card : ℝ) ≤ (ctx.p.K : ℝ) := by
    rw [div_le_iff₀ hc_pos]
    have hK : (seg.dirStartCard : ℝ) ≤ (ctx.p.K : ℝ) := by exact_mod_cast seg.hdirStartCard_le
    nlinarith [show (0 : ℝ) ≤ (ctx.p.K : ℝ) by positivity]
  have hlog_le : Real.log ((seg.dirStartCard : ℝ) / (post.dirAlive'.card : ℝ)) ≤ Real.log (ctx.p.K : ℝ) :=
    Real.log_le_log (div_pos hstart_pos hc_pos) hratio_le
  have htot : (post.modCount' u : ℝ) ≤
      ctx.p.t * (((s + 1) - seg.s0 : ℕ) : ℝ) + (1 + Real.log (ctx.p.K : ℝ)) := by linarith
  have hdiv := div_le_div_of_nonneg_right htot hn_pos.le
  rw [add_div, mul_div_assoc] at hdiv
  exact hdiv

/-! ### 2. Positive-Probability Pause Characterization & Trajectory Helpers -/

/-- Shorthand for simulator state at step `s ≤ ctx.n` along coupled trajectory `ω`. -/
noncomputable abbrev simAt {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) (s : ℕ) (hs : s ≤ ctx.n) :
    SimState ctx s hs :=
  runPrefix ctx s hs (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)

lemma simAt_succ {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) {s : ℕ} (hs : s + 1 ≤ ctx.n) :
    simAt ctx ω (s + 1) hs = stepSimState ctx hs (simAt ctx ω s (Nat.le_of_succ_le hs)) (ω ⟨s, hs⟩) := rfl

lemma simAt_completedSegs_mono {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (s₁ s₂ : ℕ) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ ctx.n) :
    (simAt ctx ω s₁ (h12.trans h2)).completedSegs ≤ (simAt ctx ω s₂ h2).completedSegs :=
  runPrefix_completedSegs_mono ctx ω s₁ s₂ h12 h2

def isFinishedEarly {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (sim : SimState ctx s hs) : Prop :=
  match sim.phase with | .finishedEarly _ _ _ _ => True | _ => False

lemma getElem_eq_of_state_eq {K : ℕ} {st₁ st₂ : TrackA.GameState K} (h : st₁ = st₂)
    (i : Fin st₁.recs.length) :
    st₁.recs[i] = st₂.recs[(⟨i.1, h ▸ i.2⟩ : Fin st₂.recs.length)] := by
  subst h; rfl

lemma mem_activeIndices_of_state_eq {K : ℕ} {C : ℝ} {st₁ st₂ : TrackA.GameState K} (h : st₁ = st₂)
    {i : Fin st₁.recs.length} (hi : i ∈ activeIndices C st₁) :
    (⟨i.1, h ▸ i.2⟩ : Fin st₂.recs.length) ∈ activeIndices C st₂ := by
  subst h; exact hi

lemma evalStep_assignOf_cloudDist_active {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (a : X)
    {i : Fin (evalStep ctx hs_lt strat seg).reorg.next.recs.length}
    (hi : i ∈ activeIndices ctx.p.C (evalStep ctx hs_lt strat seg).reorg.next) :
    ((evalStep ctx hs_lt strat seg).assignOf a).cloudDist i =
      (evalStep ctx hs_lt strat seg).piVirtSlot (seg.b0.slotOf ((evalStep ctx hs_lt strat seg).ancMid i)) := by
  unfold evalStep; dsimp only
  split
  · rfl
  · rename_i h; exact absurd hi h

lemma evalStep_assignOf_atomInput_active {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (a : X)
    {i : Fin (evalStep ctx hs_lt strat seg).reorg.next.recs.length}
    (hi : i ∈ activeIndices ctx.p.C (evalStep ctx hs_lt strat seg).reorg.next)
    {u : Fin seg.st0.recs.length} (hu : (evalStep ctx hs_lt strat seg).ancMid i = u) :
    ((evalStep ctx hs_lt strat seg).assignOf a).atomInput i =
      match seg.st0.recs[u], seg.b0.binned.ref u with
      | .cloud _ _, .cloud (.rank _ _ _) =>
          Classical.choose (TrackA.simplex_exists_pos
            ((evalStep ctx hs_lt strat seg).piTildeSlot (seg.b0.slotOf u)))
      | .atom _, .atom (.rank _ _ _) => a
      | .atom _, .atom (.direct _) => (evalStep ctx hs_lt strat seg).aVirt u
      | _, _ => Classical.choice ‹Nonempty X› := by
  subst hu
  unfold evalStep; dsimp only
  split
  · rfl
  · rename_i h; exact absurd hi h

lemma evalStep_piHid_active {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    (hact : slotIsActive seg.b0 (evalStep ctx hs_lt strat seg).ancMid .rankAtom) :
    (evalStep ctx hs_lt strat seg).piHid = (evalStep ctx hs_lt strat seg).piTildeSlot .rankAtom := by
  have hact' : slotIsActive seg.b0 (fun i => seg.anc ((maxStrategyUncons hs_lt strat).fst.parent i)) .rankAtom := hact
  unfold evalStep; dsimp only; simp only [hact', ↓reduceIte]

lemma evalStep_piVirtSlot_rankCloud_ord {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    (hord : ¬ seg.b0.binned.isAveragedSeg)
    (bs : Fin (Nat.floor (ctx.R / ctx.p.w) + 1)) (br : Fin (Nat.floor ((ctx.R + 1) / ctx.p.w) + 1)) :
    (evalStep ctx hs_lt strat seg).piVirtSlot (.rankCloud bs br) =
      (evalStep ctx hs_lt strat seg).piTildeSlot (.rankCloud bs br) := by
  unfold evalStep; dsimp only; simp only [hord, ↓reduceIte]

lemma evalStep_piVirtSlot_rankCloud_avg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    (havg : seg.b0.binned.isAveragedSeg)
    (bs : Fin (Nat.floor (ctx.R / ctx.p.w) + 1)) (br : Fin (Nat.floor ((ctx.R + 1) / ctx.p.w) + 1)) :
    (evalStep ctx hs_lt strat seg).piVirtSlot (.rankCloud bs br) =
      mixUnifDist ((evalStep ctx hs_lt strat seg).piTildeSlot (.rankCloud bs br)) ctx.p.ht_pos.le ctx.p.t_le_one := by
  unfold evalStep; dsimp only; simp only [havg, ↓reduceIte]

lemma evalStep_piVirtSlot_avgCloud {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) :
    (evalStep ctx hs_lt strat seg).piVirtSlot .avgCloud =
      mixUnifDist ((evalStep ctx hs_lt strat seg).piSlot .avgCloud) ctx.p.ht_pos.le ctx.p.t_le_one := rfl

lemma stepSegPost_anc'_eq {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ ctx.R)
    (hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ ctx.R)
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y)
    (i : Fin (stepSegPost ctx hs_lt hrate hupper strat seg e).st'.recs.length) :
    let post := stepSegPost ctx hs_lt hrate hupper strat seg e
    post.anc' i = seg.anc (post.info.reorg.parent (post.upd.parent ⟨i.1, post.hst' ▸ i.2⟩)) := rfl

lemma stepSegPost_upd_Q {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ ctx.R)
    (hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ ctx.R)
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y) :
    (stepSegPost ctx hs_lt hrate hupper strat seg e).upd.Q = (evalStep ctx hs_lt strat seg).QOf e.1 := rfl

lemma coupledStepProb_pos_of_dist_pos {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {ω : CoupledSpace X Y ctx.n}
    (hω : 0 < coupledDist ctx ω) (s : Fin ctx.n) :
    0 < coupledStepProb ctx s (trajPref ω s) (ω s) := by
  by_contra hnp
  have hz : coupledStepProb ctx s (trajPref ω s) (ω s) = 0 :=
    le_antisymm (not_lt.mp hnp) (coupledStepProb_nonneg ctx s (trajPref ω s) (ω s))
  have hprod0 : coupledDist ctx ω = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ s) hz
  linarith

/-- Positive-probability running pause implies `e.2 = none`, `0 < piHid e.1`, and `δ < QOf(allowᶜ)`. -/
lemma evalStep_pause_witness {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) {e : X × Option Y}
    (hpos : 0 < (evalStep ctx hs_lt strat seg).stepProb e)
    (hpause : (evalStep ctx hs_lt strat seg).isJoint e ≠ true) :
    let info := evalStep ctx hs_lt strat seg
    e.2 = none ∧ 0 < info.piHid e.1 ∧ info.δ < ∑ y ∈ info.allowᶜ, info.QOf e.1 y := by
  dsimp only
  set info := evalStep ctx hs_lt strat seg
  rcases e with ⟨a, oy⟩
  cases oy with
  | some y =>
    have hsp : 0 < coupledStepProbOf info.piHid info.go info.Qs' (a, some y) := hpos
    unfold coupledStepProbOf at hsp; dsimp only at hsp
    by_cases hga : info.go a = true
    · simp only [hga, ↓reduceIte] at hsp
      have hqs_pos : 0 < info.Qs' a y := by
        by_contra hnp
        have hz : info.Qs' a y = 0 := le_antisymm (not_lt.mp hnp) ((info.Qs' a).nonneg y)
        rw [hz, mul_zero] at hsp; linarith
      have hy_allow : y ∈ info.allow := by
        by_contra hnot
        have hq0 : info.Qs' a y = 0 := by
          change (if h : info.go a = true then condDist (info.QOf a) info.allow _ else Simplex.uniform) y = 0
          simp only [hga, ↓reduceDIte, condDist, hnot, ↓reduceIte]
        linarith
      have hji : info.isJoint (a, some y) = true := by
        change decide (info.go a = true ∧ y ∈ info.allow) = true
        exact decide_eq_true ⟨hga, hy_allow⟩
      exact absurd hji hpause
    · simp only [hga, Bool.false_eq_true, ↓reduceIte] at hsp
      exact absurd hsp (lt_irrefl 0)
  | none =>
    have hsp : 0 < coupledStepProbOf info.piHid info.go info.Qs' (a, none) := hpos
    unfold coupledStepProbOf at hsp; dsimp only at hsp
    by_cases hga : info.go a = true
    · simp only [hga, ↓reduceIte] at hsp; exact absurd hsp (lt_irrefl 0)
    · simp only [hga, Bool.false_eq_true, ↓reduceIte] at hsp
      have hgt : info.δ < ∑ y ∈ info.allowᶜ, info.QOf a y := by
        by_contra hle; push Not at hle
        have hgo_t : info.go a = true := by
          change decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ) = true
          exact decide_eq_true hle
        exact hga hgo_t
      exact ⟨rfl, hsp, hgt⟩

/-- In an ordinary segment, `δ < QOf(allowᶜ)` yields a forbidden output `y` with `QOf a y > t^12 / m`
    forbidden by either an active rank slot or an active direct-atom ancestor. -/
lemma exists_forbidden_col_of_ord_pause {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    (hord : ¬ seg.b0.binned.isAveragedSeg) {a : X}
    (hgt : (evalStep ctx hs_lt strat seg).δ <
      ∑ y ∈ (evalStep ctx hs_lt strat seg).allowᶜ, (evalStep ctx hs_lt strat seg).QOf a y) :
    let info := evalStep ctx hs_lt strat seg
    ∃ y : Y, ctx.p.t ^ 12 / (Fintype.card Y : ℝ) < info.QOf a y ∧
      ((∃ slot : RefSlot ctx.R ctx.p.w ctx.p.K,
          slotIsRankSlot slot ∧ slotIsActive seg.b0 info.ancMid slot ∧
          ∀ a' : X, ctx.p.ξ ≤ info.piSlot slot a' → ctx.W.prob a' y = 0) ∨
       (∃ u ∈ info.dirAncNow, ctx.W.prob (info.aTrue u) y = 0)) := by
  classical
  dsimp only
  set info := evalStep ctx hs_lt strat seg
  have hm_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hδ_eq : info.δ = ctx.p.t ^ 12 := by
    change (if seg.b0.binned.isAveragedSeg then ctx.p.t ^ 2 else ctx.p.ξ) = ctx.p.t ^ 12
    simp only [hord, ↓reduceIte]; rfl
  rw [hδ_eq] at hgt
  have hex_y : ∃ y ∈ info.allowᶜ, ctx.p.t ^ 12 / (Fintype.card Y : ℝ) < info.QOf a y := by
    by_contra hall; push Not at hall
    have hsum_le : ∑ y ∈ info.allowᶜ, info.QOf a y ≤ ctx.p.t ^ 12 := by
      calc ∑ y ∈ info.allowᶜ, info.QOf a y
          ≤ ∑ _y ∈ info.allowᶜ, (ctx.p.t ^ 12 / (Fintype.card Y : ℝ)) := Finset.sum_le_sum hall
        _ = (info.allowᶜ.card : ℝ) * (ctx.p.t ^ 12 / (Fintype.card Y : ℝ)) := by simp
        _ ≤ (Fintype.card Y : ℝ) * (ctx.p.t ^ 12 / (Fintype.card Y : ℝ)) := by
            have hcle : (info.allowᶜ.card : ℝ) ≤ (Fintype.card Y : ℝ) := by
              exact_mod_cast (Finset.card_le_univ info.allowᶜ)
            exact mul_le_mul_of_nonneg_right hcle (by have := ctx.p.ht_pos; positivity)
        _ = ctx.p.t ^ 12 := mul_div_cancel₀ _ hm_pos.ne'
    linarith
  obtain ⟨y, hy_compl, hy_Q⟩ := hex_y
  have hy_not : y ∉ info.allow := Finset.mem_compl.mp hy_compl
  have hallow_def : info.allow = Finset.univ.filter (fun o =>
      (∀ slot : RefSlot ctx.R ctx.p.w ctx.p.K,
        slotIsRankSlot slot → slotIsActive seg.b0 info.ancMid slot →
        ∃ a' : X, ctx.p.ξ ≤ info.piSlot slot a' ∧ 0 < ctx.W.prob a' o) ∧
      (∀ u ∈ info.dirAncNow, 0 < ctx.W.prob (info.aTrue u) o)) := by
    change (if seg.b0.binned.isAveragedSeg then commonCols ctx.W else _) = _
    simp only [hord, ↓reduceIte]; rfl
  rw [hallow_def, Finset.mem_filter] at hy_not
  push Not at hy_not
  have hfail := hy_not (Finset.mem_univ y)
  refine ⟨y, hy_Q, ?_⟩
  by_cases h1 : ∀ slot : RefSlot ctx.R ctx.p.w ctx.p.K,
      slotIsRankSlot slot → slotIsActive seg.b0 info.ancMid slot →
      ∃ a' : X, ctx.p.ξ ≤ info.piSlot slot a' ∧ 0 < ctx.W.prob a' y
  · right
    have h2 := hfail h1
    obtain ⟨u, hu, hw0⟩ := h2
    exact ⟨u, hu, le_antisymm hw0 (ctx.W.nonneg _ y)⟩
  · left
    push Not at h1
    obtain ⟨slot, hrk, hact, hall0⟩ := h1
    exact ⟨slot, hrk, hact, fun a' hξ => le_antisymm (hall0 a' hξ) (ctx.W.nonneg a' y)⟩

/-- `.finishedEarly` is absorbing along `simAt`. -/
lemma simAt_finishedEarly_mono {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    ∀ (s₁ s₂ : ℕ) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ ctx.n),
      isFinishedEarly (simAt ctx ω s₁ (h12.trans h2)) →
      isFinishedEarly (simAt ctx ω s₂ h2) := by
  intro s₁ s₂ h12
  induction h12 with
  | refl => intro _ h; exact h
  | @step m h1m ih =>
    intro h2 hstart
    have hprev := ih (Nat.le_of_succ_le h2) hstart
    rw [simAt_succ]
    cases hph : (simAt ctx ω m (Nat.le_of_succ_le h2)).phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt h2 hs_eq)
    | finishedEarly _ _ _ _ =>
      rw [stepSimState_eq_early ctx h2 (simAt ctx ω m (Nat.le_of_succ_le h2)) (ω ⟨m, h2⟩) hph]
      trivial
    | running _ _ => unfold isFinishedEarly at hprev; rw [hph] at hprev; exact False.elim hprev

/-- If `simAt s₁` is running in segment `r` and `simAt s₂` (`s₁ < s₂`) is also running in segment `r`,
    then at step `s₁`, `¬ segShouldEnd post₁`. -/
lemma not_segShouldEnd_of_later_same_seg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    {s₁ s₂ : ℕ} (h12 : s₁ < s₂) (hs₂ : s₂ < ctx.n)
    {seg₁ : SegData ctx s₁ (lt_trans h12 hs₂).le (simAt ctx ω s₁ (lt_trans h12 hs₂).le).st
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).j (simAt ctx ω s₁ (lt_trans h12 hs₂).le).hj
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).yPref}
    (hph₁ : (simAt ctx ω s₁ (lt_trans h12 hs₂).le).phase = .running (lt_trans h12 hs₂) seg₁)
    {seg₂ : SegData ctx s₂ hs₂.le (simAt ctx ω s₂ hs₂.le).st
      (simAt ctx ω s₂ hs₂.le).j (simAt ctx ω s₂ hs₂.le).hj (simAt ctx ω s₂ hs₂.le).yPref}
    (hph₂ : (simAt ctx ω s₂ hs₂.le).phase = .running hs₂ seg₂)
    (hidx : seg₁.segIdx = seg₂.segIdx) :
    ¬ segShouldEnd (stepSegPost ctx (lt_trans h12 hs₂)
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).hrate (simAt ctx ω s₁ (lt_trans h12 hs₂).le).hupper
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).strat seg₁ (ω ⟨s₁, lt_trans h12 hs₂⟩)) := by
  intro hend
  have hmono := simAt_completedSegs_mono ctx ω (s₁ + 1) s₂ h12 hs₂.le
  have hcs₂ : (simAt ctx ω s₂ hs₂.le).completedSegs = seg₂.segIdx :=
    (simAt ctx ω s₂ hs₂.le).completedSegs_eq_of_running hph₂
  have hcs₁ : (simAt ctx ω (s₁ + 1) (lt_trans h12 hs₂)).completedSegs = seg₁.segIdx + 1 := by
    rw [simAt_succ, stepSimState_eq_running ctx (lt_trans h12 hs₂) (simAt ctx ω s₁ (lt_trans h12 hs₂).le)
      (ω ⟨s₁, lt_trans h12 hs₂⟩) hph₁]
    dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]
    simp only [hend, ↓reduceIte]
  omega

/-- Single-step smoothed-channel penalty at a forbidden output `y` (`W(y|a') = 0`, `Q(y) > t^12 / m`). -/
lemma smooth_log_sum_le_neg_A_of_zero {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (Q : Simplex Y) {y : Y}
    (hQ : p.t ^ 12 / (Fintype.card Y : ℝ) < Q y) {a' : X} (hw0 : W.prob a' y = 0) :
    ∑ o : Y, Q o * Real.log ((W.smooth p.A p.A_nonneg).prob a' o) ≤
      -(p.A * p.t ^ 12 / (Fintype.card Y : ℝ)) := by
  have hm_ge1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := p.cardY_ge_one
  have hprob_le : (W.smooth p.A p.A_nonneg).prob a' y ≤ Real.exp (-p.A) := by
    dsimp [DMC.smooth]; rw [hw0, mul_zero, zero_add]
    exact div_le_self (Real.exp_pos _).le hm_ge1
  have hlog_le : Real.log ((W.smooth p.A p.A_nonneg).prob a' y) ≤ -p.A := by
    have h1 := Real.log_le_log (W.smooth_isStrictlyPositive p.A p.A_nonneg a' y) hprob_le
    rwa [Real.log_exp] at h1
  have hterm_np : ∀ o : Y, Q o * Real.log ((W.smooth p.A p.A_nonneg).prob a' o) ≤ 0 := fun o =>
    mul_nonpos_of_nonneg_of_nonpos (Q.nonneg o) ((W.smooth p.A p.A_nonneg).log_prob_le_zero a' o)
  have hle_single : ∑ o : Y, Q o * Real.log ((W.smooth p.A p.A_nonneg).prob a' o) ≤
      Q y * Real.log ((W.smooth p.A p.A_nonneg).prob a' y) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun o => Q o * Real.log ((W.smooth p.A p.A_nonneg).prob a' o)) (Finset.mem_univ y)
    have hrest : ∑ o ∈ Finset.univ.erase y, Q o * Real.log ((W.smooth p.A p.A_nonneg).prob a' o) ≤ 0 :=
      Finset.sum_nonpos (fun o _ => hterm_np o)
    linarith
  have hmul : Q y * Real.log ((W.smooth p.A p.A_nonneg).prob a' y) ≤ -(p.A * p.t ^ 12 / (Fintype.card Y : ℝ)) := by
    have h1 : Q y * Real.log ((W.smooth p.A p.A_nonneg).prob a' y) ≤ Q y * (-p.A) :=
      mul_le_mul_of_nonneg_left hlog_le (Q.nonneg y)
    have h2 : Q y * (-p.A) ≤ (p.t ^ 12 / (Fintype.card Y : ℝ)) * (-p.A) := by
      nlinarith [p.A_pos]
    linarith [show (p.t ^ 12 / (Fintype.card Y : ℝ)) * (-p.A) = -(p.A * p.t ^ 12 / (Fintype.card Y : ℝ)) by ring]
  exact hle_single.trans hmul

/-- Single-step smoothed-channel `f_price(..., 1)` penalty when every `a'` in support of `π̃` has `W(y|a') = 0`. -/
lemma smooth_f_price_one_le_neg_A {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (π : Simplex X) (Q : Simplex Y) {y : Y}
    (hQ : p.t ^ 12 / (Fintype.card Y : ℝ) < Q y)
    (hzero : ∀ a' : X, 0 < π a' → W.prob a' y = 0) :
    TrackA.f_price (W.smooth p.A p.A_nonneg) π Q 1 ≤
      -(p.A * p.t ^ 12 / (Fintype.card Y : ℝ)) := by
  have hpos_sm := W.smooth_isStrictlyPositive p.A p.A_nonneg
  have hm_ge1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := p.cardY_ge_one
  have hell_np : ∀ o : Y, TrackA.ell (W.smooth p.A p.A_nonneg) π 1 o ≤ 0 := fun o =>
    (TrackA.ell_bounds (W.smooth p.A p.A_nonneg) hpos_sm π zero_lt_one o).2
  have hsum_y : ∑ a' : X, π a' * ((W.smooth p.A p.A_nonneg).prob a' y) ^ (1 / (1 : ℝ)) ≤ Real.exp (-p.A) := by
    calc ∑ a' : X, π a' * ((W.smooth p.A p.A_nonneg).prob a' y) ^ (1 / (1 : ℝ))
        ≤ ∑ a' : X, π a' * Real.exp (-p.A) := by
          apply Finset.sum_le_sum; intro a' _
          rw [div_one, Real.rpow_one]
          rcases eq_or_lt_of_le (π.nonneg a') with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ hpos.le
            dsimp [DMC.smooth]; rw [hzero a' hpos, mul_zero, zero_add]
            exact div_le_self (Real.exp_pos _).le hm_ge1
      _ = Real.exp (-p.A) := by rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
  have hsum_y_pos : 0 < ∑ a' : X, π a' * ((W.smooth p.A p.A_nonneg).prob a' y) ^ (1 / (1 : ℝ)) := by
    obtain ⟨a₀, ha₀⟩ := TrackA.simplex_exists_pos π
    exact lt_of_lt_of_le (mul_pos ha₀ (Real.rpow_pos_of_pos (hpos_sm a₀ y) _))
      (Finset.single_le_sum (fun a' _ => mul_nonneg (π.nonneg a') (Real.rpow_nonneg (hpos_sm a' y).le _))
        (Finset.mem_univ a₀))
  have hell_y : TrackA.ell (W.smooth p.A p.A_nonneg) π 1 y ≤ -p.A := by
    unfold TrackA.ell
    rw [one_mul]
    have h1 := Real.log_le_log hsum_y_pos hsum_y
    rwa [Real.log_exp] at h1
  unfold TrackA.f_price
  have hle_single : ∑ o : Y, Q o * TrackA.ell (W.smooth p.A p.A_nonneg) π 1 o ≤
      Q y * TrackA.ell (W.smooth p.A p.A_nonneg) π 1 y := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun o => Q o * TrackA.ell (W.smooth p.A p.A_nonneg) π 1 o) (Finset.mem_univ y)
    have hrest : ∑ o ∈ Finset.univ.erase y, Q o * TrackA.ell (W.smooth p.A p.A_nonneg) π 1 o ≤ 0 :=
      Finset.sum_nonpos (fun o _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg o) (hell_np o))
    linarith
  have hmul : Q y * TrackA.ell (W.smooth p.A p.A_nonneg) π 1 y ≤ -(p.A * p.t ^ 12 / (Fintype.card Y : ℝ)) := by
    have h1 : Q y * TrackA.ell (W.smooth p.A p.A_nonneg) π 1 y ≤ Q y * (-p.A) :=
      mul_le_mul_of_nonneg_left hell_y (Q.nonneg y)
    nlinarith [p.A_pos, show (p.t ^ 12 / (Fintype.card Y : ℝ)) * (-p.A) = -(p.A * p.t ^ 12 / (Fintype.card Y : ℝ)) by ring]
  exact hle_single.trans hmul

/-! ### 3. DG §1: Ordinary Segment Rank-Reference Pause Budget -/

/-- Active descendants of a reference slot `slot` in state `st`. -/
noncomputable def rankSlotDesc {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    {st0 st : TrackA.GameState p.K} {w0 : Fin M → ℝ}
    (b0 : BinnedMatch p n M T st0 w0) (anc : Fin st.recs.length → Fin st0.recs.length)
    (slot : RefSlot R p.w p.K) : Finset (Fin st.recs.length) := by
  classical
  exact (activeIndices p.C st).filter (fun i => b0.slotOf (anc i) = slot)

lemma rankSlotDesc_nonempty_iff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    {st0 st : TrackA.GameState p.K} {w0 : Fin M → ℝ}
    (b0 : BinnedMatch p n M T st0 w0) (anc : Fin st.recs.length → Fin st0.recs.length)
    (slot : RefSlot R p.w p.K) :
    (rankSlotDesc b0 anc slot).Nonempty ↔ slotIsActive b0 anc slot := by
  classical
  simp [rankSlotDesc, slotIsActive, Finset.Nonempty]

/-- Maximum `upperVal` among active descendants of `slot` (or sentinel `-5C` if empty). -/
noncomputable def rankSlotPot {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    {st0 st : TrackA.GameState p.K} {w0 : Fin M → ℝ}
    (b0 : BinnedMatch p n M T st0 w0) (anc : Fin st.recs.length → Fin st0.recs.length)
    (slot : RefSlot R p.w p.K) : ℝ := by
  classical
  exact if h : (rankSlotDesc b0 anc slot).Nonempty then
    (rankSlotDesc b0 anc slot).sup' h (fun i => (st.recs[i]).upperVal)
  else -5 * p.C

lemma neg_five_C_le_rankSlotPot {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    {st0 st : TrackA.GameState p.K} {w0 : Fin M → ℝ}
    (b0 : BinnedMatch p n M T st0 w0) (anc : Fin st.recs.length → Fin st0.recs.length)
    (slot : RefSlot R p.w p.K) :
    -5 * p.C ≤ rankSlotPot b0 anc slot := by
  classical
  unfold rankSlotPot
  split_ifs with hne
  · obtain ⟨i, hi⟩ := hne
    have hact : -5 * p.C ≤ (st.recs[i]).score := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hrate_nn : 0 ≤ (st.recs[i]).rate := by
      cases hg : st.recs[i] with
      | cloud x s => exact st.rate_nonneg x s (hg ▸ List.getElem_mem _)
      | atom x => exact le_rfl
    have hle : (st.recs[i]).score ≤ (st.recs[i]).upperVal := by
      cases hg : st.recs[i] with
      | cloud x s =>
        simp only [hg, TrackA.Record.score, TrackA.Record.rate, TrackA.Record.upperVal] at hrate_nn ⊢
        linarith
      | atom x => exact le_rfl
    exact (hact.trans hle).trans (Finset.le_sup' (fun j => (st.recs[j]).upperVal) hi)
  · exact le_rfl

lemma rankSlotPot_le_R {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    {st0 st : TrackA.GameState p.K} {w0 : Fin M → ℝ}
    (b0 : BinnedMatch p n M T st0 w0) (anc : Fin st.recs.length → Fin st0.recs.length)
    (hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ R)
    (slot : RefSlot R p.w p.K) :
    rankSlotPot b0 anc slot ≤ R := by
  classical
  unfold rankSlotPot
  split_ifs with hne
  · exact Finset.sup'_le _ _ (fun i _ => hupper i)
  · linarith [p.C_pos, p.hR]

/-- Single-step monotonicity of `rankSlotPot` across `stepSegPost`. -/
lemma rankSlotPot_post_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ ctx.R)
    (hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ ctx.R)
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y)
    (slot : RefSlot ctx.R ctx.p.w ctx.p.K) :
    let post := stepSegPost ctx hs_lt hrate hupper strat seg e
    rankSlotPot seg.b0 post.anc' slot ≤ rankSlotPot seg.b0 seg.anc slot := by
  classical
  dsimp only
  set post := stepSegPost ctx hs_lt hrate hupper strat seg e
  have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
  have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
  unfold rankSlotPot
  by_cases hne' : (rankSlotDesc seg.b0 post.anc' slot).Nonempty
  · by_cases hne : (rankSlotDesc seg.b0 seg.anc slot).Nonempty
    · simp only [hne', hne, ↓reduceDIte]
      apply Finset.sup'_le; intro i hi
      have hi_act : i ∈ activeIndices ctx.p.C post.st' := (Finset.mem_filter.mp hi).1
      have hi_sl : seg.b0.slotOf (post.anc' i) = slot := (Finset.mem_filter.mp hi).2
      have hmid_act : post.upd.parent i ∈ activeIndices ctx.p.C post.info.reorg.next :=
        update_parent_mem_activeIndices hpos_sm hh_nn post.upd hi_act
      have hp_act : post.info.reorg.parent (post.upd.parent i) ∈ activeIndices ctx.p.C st :=
        reorg_parent_mem_activeIndices post.info.reorg hmid_act
      have hp_mem : post.info.reorg.parent (post.upd.parent i) ∈ rankSlotDesc seg.b0 seg.anc slot :=
        Finset.mem_filter.mpr ⟨hp_act, hi_sl⟩
      have hup_le : (post.st'.recs[i]).upperVal ≤ (st.recs[post.info.reorg.parent (post.upd.parent i)]).upperVal :=
        (update_upperVal_le hpos_sm hh_nn post.upd i).trans
          (reorg_upperVal_le post.info.reorg (post.upd.parent i))
      exact hup_le.trans (Finset.le_sup' (fun l => (st.recs[l]).upperVal) hp_mem)
    · obtain ⟨i, hi⟩ := hne'
      have hi_act : i ∈ activeIndices ctx.p.C post.st' := (Finset.mem_filter.mp hi).1
      have hi_sl : seg.b0.slotOf (post.anc' i) = slot := (Finset.mem_filter.mp hi).2
      have hmid_act : post.upd.parent i ∈ activeIndices ctx.p.C post.info.reorg.next :=
        update_parent_mem_activeIndices hpos_sm hh_nn post.upd hi_act
      have hp_act : post.info.reorg.parent (post.upd.parent i) ∈ activeIndices ctx.p.C st :=
        reorg_parent_mem_activeIndices post.info.reorg hmid_act
      exact absurd ⟨post.info.reorg.parent (post.upd.parent i), Finset.mem_filter.mpr ⟨hp_act, hi_sl⟩⟩ hne
  · simp only [hne', ↓reduceDIte]
    exact neg_five_C_le_rankSlotPot seg.b0 seg.anc slot

/-- **DG §1 single-step drop**: when ordinary-segment rank slot `slot` forbids `y` with `QOf a y > t^12 / m`
    and still has an active descendant after the update, `rankSlotPot` drops by at least `A * t^12 / (m * n)`. -/
lemma rankSlotPot_post_drop {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ ctx.R)
    (hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ ctx.R)
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y)
    (hord : ¬ seg.b0.binned.isAveragedSeg)
    (hpiHid_pos : 0 < (evalStep ctx hs_lt strat seg).piHid e.1)
    {slot : RefSlot ctx.R ctx.p.w ctx.p.K} (hrk : slotIsRankSlot slot)
    {y : Y} (hQ : ctx.p.t ^ 12 / (Fintype.card Y : ℝ) < (evalStep ctx hs_lt strat seg).QOf e.1 y)
    (hzero : ∀ a' : X, ctx.p.ξ ≤ (evalStep ctx hs_lt strat seg).piSlot slot a' → ctx.W.prob a' y = 0)
    (hne' : (rankSlotDesc seg.b0 (stepSegPost ctx hs_lt hrate hupper strat seg e).anc' slot).Nonempty) :
    rankSlotPot seg.b0 (stepSegPost ctx hs_lt hrate hupper strat seg e).anc' slot +
        ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ)) ≤
      rankSlotPot seg.b0 seg.anc slot := by
  let post := stepSegPost ctx hs_lt hrate hupper strat seg e
  have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
  have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
  have hne : (rankSlotDesc seg.b0 seg.anc slot).Nonempty := by
    obtain ⟨i, hi⟩ := hne'
    let iu : Fin post.upd.next.recs.length := ⟨i.1, post.hst' ▸ i.2⟩
    have hmid_act := update_parent_mem_activeIndices hpos_sm hh_nn post.upd
      (mem_activeIndices_of_state_eq post.hst' (Finset.mem_filter.mp hi).1)
    have hp_act := reorg_parent_mem_activeIndices post.info.reorg hmid_act
    have hanc_i : post.anc' i = seg.anc (post.info.reorg.parent (post.upd.parent iu)) :=
      stepSegPost_anc'_eq ctx hs_lt hrate hupper strat seg e i
    exact ⟨post.info.reorg.parent (post.upd.parent iu),
      Finset.mem_filter.mpr ⟨hp_act, hanc_i ▸ (Finset.mem_filter.mp hi).2⟩⟩
  have hdrop_eq : (1 / (ctx.n : ℝ)) * (-(ctx.p.A * ctx.p.t ^ 12 / (Fintype.card Y : ℝ))) =
      -(ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ))) := by ring
  unfold rankSlotPot
  simp only [hne', hne, ↓reduceDIte]
  rw [← le_sub_iff_add_le, Finset.sup'_le_iff]
  intro i hi
  let iu : Fin post.upd.next.recs.length := ⟨i.1, post.hst' ▸ i.2⟩
  have hrec_eq : post.st'.recs[i] = post.upd.next.recs[iu] := getElem_eq_of_state_eq post.hst' i
  have hanc_i : post.anc' i = seg.anc (post.info.reorg.parent (post.upd.parent iu)) :=
    stepSegPost_anc'_eq ctx hs_lt hrate hupper strat seg e i
  have hi_act : i ∈ activeIndices ctx.p.C post.st' := (Finset.mem_filter.mp hi).1
  have hi_sl : seg.b0.slotOf (post.anc' i) = slot := (Finset.mem_filter.mp hi).2
  have hmid_act : post.upd.parent iu ∈ activeIndices ctx.p.C post.info.reorg.next :=
    update_parent_mem_activeIndices hpos_sm hh_nn post.upd (mem_activeIndices_of_state_eq post.hst' hi_act)
  have hp_act : post.info.reorg.parent (post.upd.parent iu) ∈ activeIndices ctx.p.C st :=
    reorg_parent_mem_activeIndices post.info.reorg hmid_act
  have hu_act : post.anc' i ∈ activeIndices ctx.p.C seg.st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi_act).2).trans (post.hanc_score' i)⟩
  have hp_mem : post.info.reorg.parent (post.upd.parent iu) ∈ rankSlotDesc seg.b0 seg.anc slot :=
    Finset.mem_filter.mpr ⟨hp_act, hanc_i ▸ hi_sl⟩
  suffices hstep : (post.st'.recs[i]).upperVal ≤
      (st.recs[post.info.reorg.parent (post.upd.parent iu)]).upperVal -
        ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ)) by
    have hsup := Finset.le_sup' (f := fun l => (st.recs[l]).upperVal) hp_mem
    linarith
  have hvu := post.upd.valid iu
  have hvr := post.info.reorg.valid (post.upd.parent iu)
  have hcl := binned_slot_classify seg.b0 hu_act
  have hQ_eq : post.upd.Q = (evalStep ctx hs_lt strat seg).QOf e.1 :=
    stepSegPost_upd_Q ctx hs_lt hrate hupper strat seg e
  have hpiT_zero : ∀ a' : X, 0 < (evalStep ctx hs_lt strat seg).piTildeSlot slot a' → ctx.W.prob a' y = 0 := fun a' hp => by
    have hξ : ctx.p.ξ ≤ (evalStep ctx hs_lt strat seg).piSlot slot a' :=
      (pruneDist_pos_iff ((evalStep ctx hs_lt strat seg).piSlot slot) ctx.p.ξ_pos
        (by linarith [ctx.p.d_mul_ξ_le_half]) a').mp hp
    exact hzero a' hξ
  cases hgi : post.upd.next.recs[iu] with
  | cloud x' s' =>
    cases hgm : post.info.reorg.next.recs[post.upd.parent iu] with
    | atom _ => simp only [hgi, hgm] at hvu
    | cloud xm sm =>
      cases hgp : st.recs[post.info.reorg.parent (post.upd.parent iu)] with
      | atom _ => simp only [hgm, hgp] at hvr
      | cloud xp sp =>
        simp only [hgm, hgp] at hvr; rcases hvr with ⟨rfl, rfl⟩
        simp only [hgi, hgm] at hvu
        have hcl_u : (seg.st0.recs[post.anc' i]).isCloud = true :=
          post.hanc_cloud' i (by rw [hrec_eq, hgi]; rfl)
        cases hgu : seg.st0.recs[post.anc' i] with
        | atom _ => simp [hgu, TrackA.Record.isCloud] at hcl_u
        | cloud x0 s0_r =>
          cases hru : seg.b0.binned.ref (post.anc' i) with
          | atom _ =>
            have hv0 := seg.b0.binned.valid (post.anc' i) hu_act; simp [hgu, hru] at hv0
          | cloud cref =>
            cases cref with
            | avg =>
              simp only [hgu, hru] at hcl; rw [hcl] at hi_sl; rw [← hi_sl] at hrk; exact False.elim hrk
            | rank k hk1 hkM =>
              simp only [hgu, hru] at hcl; obtain ⟨bs, br, hbsbr⟩ := hcl
              have hslot_eq : slot = .rankCloud bs br := hi_sl.symm.trans hbsbr
              have hcd : (post.info.assignOf e.1).cloudDist (post.upd.parent iu) =
                  (evalStep ctx hs_lt strat seg).piTildeSlot slot := by
                have h1 := evalStep_assignOf_cloudDist_active hs_lt strat seg e.1 hmid_act
                have hanc_mid : (evalStep ctx hs_lt strat seg).ancMid (post.upd.parent iu) = post.anc' i := hanc_i.symm
                have h2 := evalStep_piVirtSlot_rankCloud_ord hs_lt strat seg hord bs br
                change ((evalStep ctx hs_lt strat seg).assignOf e.1).cloudDist (post.upd.parent iu) = _
                rw [h1, hanc_mid, hi_sl, hslot_eq, h2]
              have hfg := TrackA.F_gain_test (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) hpos_sm
                ((evalStep ctx hs_lt strat seg).piTildeSlot slot) ((evalStep ctx hs_lt strat seg).QOf e.1) le_rfl hvu.1
              have hfp := smooth_f_price_one_le_neg_A ctx.p ((evalStep ctx hs_lt strat seg).piTildeSlot slot)
                ((evalStep ctx hs_lt strat seg).QOf e.1) hQ hpiT_zero
              have hx_eq : x' = xm + (1 / (ctx.n : ℝ)) *
                  TrackA.F_gain (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ((evalStep ctx hs_lt strat seg).piTildeSlot slot)
                    ((evalStep ctx hs_lt strat seg).QOf e.1) (post.upd.spend iu) := by
                rw [← hcd, ← hQ_eq]; exact hvu.2.2.2.1
              have hup_i : (post.st'.recs[i]).upperVal = x' + s' := by rw [hrec_eq, hgi]; rfl
              rw [hup_i, hx_eq, hvu.2.2.2.2]
              change _ ≤ xm + sm - _
              have hmul := mul_le_mul_of_nonneg_left (hfg.trans hfp) hh_nn
              linarith [hdrop_eq]
  | atom x' =>
    cases hgm : post.info.reorg.next.recs[post.upd.parent iu] with
    | cloud _ _ => simp only [hgi, hgm] at hvu
    | atom xm =>
      simp only [hgi, hgm] at hvu
      have hxm_le_up : xm ≤ (st.recs[post.info.reorg.parent (post.upd.parent iu)]).upperVal := by
        cases hgp : st.recs[post.info.reorg.parent (post.upd.parent iu)] with
        | cloud xp sp =>
          simp only [hgm, hgp] at hvr; subst hvr
          have hsp_nn : 0 ≤ sp := st.rate_nonneg xm sp (hgp ▸ List.getElem_mem _)
          change xm ≤ xm + sp; linarith
        | atom xp =>
          simp only [hgm, hgp] at hvr; subst hvr; exact le_rfl
      have hup_i : (post.st'.recs[i]).upperVal = x' := by rw [hrec_eq, hgi]; rfl
      have hw0_at : ctx.W.prob ((post.info.assignOf e.1).atomInput (post.upd.parent iu)) y = 0 := by
        have hanc_mid : (evalStep ctx hs_lt strat seg).ancMid (post.upd.parent iu) = post.anc' i := hanc_i.symm
        have h1 := evalStep_assignOf_atomInput_active hs_lt strat seg e.1 hmid_act hanc_mid
        have hv0 := seg.b0.binned.valid (post.anc' i) hu_act
        cases hgu : seg.st0.recs[post.anc' i] with
        | cloud x0 s0_r =>
          cases hru : seg.b0.binned.ref (post.anc' i) with
          | atom _ => simp [hgu, hru] at hv0
          | cloud cref =>
            cases cref with
            | avg =>
              simp only [hgu, hru] at hcl; rw [hcl] at hi_sl; rw [← hi_sl] at hrk; exact False.elim hrk
            | rank k hk1 hkM =>
              have hai_eq : (post.info.assignOf e.1).atomInput (post.upd.parent iu) =
                  Classical.choose (TrackA.simplex_exists_pos ((evalStep ctx hs_lt strat seg).piTildeSlot slot)) := by
                change ((evalStep ctx hs_lt strat seg).assignOf e.1).atomInput (post.upd.parent iu) = _
                rw [h1, hgu, hru, hi_sl]
              rw [hai_eq]
              exact hpiT_zero _ (Classical.choose_spec (TrackA.simplex_exists_pos ((evalStep ctx hs_lt strat seg).piTildeSlot slot)))
        | atom x0 =>
          cases hru : seg.b0.binned.ref (post.anc' i) with
          | cloud _ => simp [hgu, hru] at hv0
          | atom aref =>
            cases aref with
            | direct _ =>
              simp only [hgu, hru] at hcl; rw [hcl] at hi_sl; rw [← hi_sl] at hrk; exact False.elim hrk
            | rank k hk1 hkM =>
              simp only [hgu, hru] at hcl
              have hslot_eq : slot = .rankAtom := hi_sl.symm.trans hcl
              have hai_eq : (post.info.assignOf e.1).atomInput (post.upd.parent iu) = e.1 := by
                change ((evalStep ctx hs_lt strat seg).assignOf e.1).atomInput (post.upd.parent iu) = e.1
                rw [h1, hgu, hru]
              rw [hai_eq]
              have hact_ra : slotIsActive seg.b0 (evalStep ctx hs_lt strat seg).ancMid .rankAtom :=
                ⟨post.upd.parent iu, hmid_act, hanc_mid ▸ hcl⟩
              have hpi_ra := evalStep_piHid_active hs_lt strat seg hact_ra
              rw [hpi_ra, ← hslot_eq] at hpiHid_pos
              exact hpiT_zero e.1 hpiHid_pos
      have hpen := smooth_log_sum_le_neg_A_of_zero ctx.p ((evalStep ctx hs_lt strat seg).QOf e.1) hQ hw0_at
      rw [hup_i, hvu, hQ_eq]
      have hmul := mul_le_mul_of_nonneg_left hpen hh_nn
      linarith [hdrop_eq]

noncomputable def rankPotOf {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n}
    (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K)
    (sim : SimState ctx s hs) : ℝ :=
  match sim.phase with
  | .running _ seg =>
      if seg.segIdx < r.1 then ctx.R
      else if seg.segIdx = r.1 then rankSlotPot seg.b0 seg.anc slot
      else -5 * ctx.p.C
  | _ => -5 * ctx.p.C

def slotActiveOf {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n}
    (slot : RefSlot ctx.R ctx.p.w ctx.p.K) (sim : SimState ctx s hs) : Prop :=
  match sim.phase with
  | .running _ seg => slotIsActive seg.b0 seg.anc slot
  | _ => False

/-- Non-dependent global potential for `(segment r, rank slot)` across `0 ≤ s ≤ ctx.n`. -/
noncomputable def segRankPotAt {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K) (s : ℕ) : ℝ :=
  if h : s < ctx.n then rankPotOf r slot (simAt ctx ω s h.le) else -5 * ctx.p.C

/-- Predicate: step `s` is an ordinary-segment pause in segment `r` charged to rank slot `slot`. -/
def isOrdRankPauseFor {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K) (s : Fin ctx.n) : Prop :=
  match (simAt ctx ω s.1 s.2.le).phase with
  | .running hs_lt seg =>
      let info := evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg
      seg.segIdx = r.1 ∧ ¬ seg.b0.binned.isAveragedSeg ∧
      slotIsRankSlot slot ∧ slotIsActive seg.b0 info.ancMid slot ∧
      0 < info.piHid (ω s).1 ∧
      ∃ y : Y, ctx.p.t ^ 12 / (Fintype.card Y : ℝ) < info.QOf (ω s).1 y ∧
        ∀ a' : X, ctx.p.ξ ≤ info.piSlot slot a' → ctx.W.prob a' y = 0
  | _ => False

/-- Predicate: step `s` is in segment `r` and `slot` has an active descendant at start of step `s`. -/
def slotActiveInSeg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K) (s : ℕ) : Prop :=
  ∃ h : s < ctx.n,
    match (simAt ctx ω s h.le).phase with
    | .running _ seg => seg.segIdx = r.1 ∧ slotIsActive seg.b0 seg.anc slot
    | _ => False

/-- Backward propagation of `slotActiveInSeg` inside a segment `r`. -/
lemma slotActiveInSeg_back {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K)
    {s₁ s₂ : ℕ} (h12 : s₁ < s₂) (hs₂ : s₂ < ctx.n)
    {seg₁ : SegData ctx s₁ (lt_trans h12 hs₂).le (simAt ctx ω s₁ (lt_trans h12 hs₂).le).st
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).j (simAt ctx ω s₁ (lt_trans h12 hs₂).le).hj
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).yPref}
    (hph₁ : (simAt ctx ω s₁ (lt_trans h12 hs₂).le).phase = .running (lt_trans h12 hs₂) seg₁)
    (hr₁ : seg₁.segIdx = r.1)
    (hact₂ : slotActiveInSeg ctx ω r slot s₂) :
    let post₁ := stepSegPost ctx (lt_trans h12 hs₂)
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).hrate (simAt ctx ω s₁ (lt_trans h12 hs₂).le).hupper
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).strat seg₁ (ω ⟨s₁, lt_trans h12 hs₂⟩)
    ¬ segShouldEnd post₁ ∧ (rankSlotDesc seg₁.b0 post₁.anc' slot).Nonempty := by
  classical
  -- First show `slotActiveInSeg` propagates from `s₂` back to `s₁ + 1`.
  have hstep_back : ∀ (u : ℕ) (hu : u + 1 < ctx.n),
      s₁ ≤ u → slotActiveInSeg ctx ω r slot (u + 1) →
      ∃ seg_u, (simAt ctx ω u (Nat.lt_of_succ_lt hu).le).phase = .running (Nat.lt_of_succ_lt hu) seg_u ∧
        seg_u.segIdx = r.1 ∧
        let post_u := stepSegPost ctx (Nat.lt_of_succ_lt hu)
          (simAt ctx ω u (Nat.lt_of_succ_lt hu).le).hrate (simAt ctx ω u (Nat.lt_of_succ_lt hu).le).hupper
          (simAt ctx ω u (Nat.lt_of_succ_lt hu).le).strat seg_u (ω ⟨u, Nat.lt_of_succ_lt hu⟩)
        ¬ segShouldEnd post_u ∧ slotIsActive seg_u.b0 post_u.anc' slot ∧ slotIsActive seg_u.b0 seg_u.anc slot := by
    intro u hu hs1u ⟨_, hact_u1⟩
    have hlt_u : u < ctx.n := Nat.lt_of_succ_lt hu
    have hmono1 := simAt_completedSegs_mono ctx ω s₁ u hs1u hlt_u.le
    have hcs1 : (simAt ctx ω s₁ (lt_trans h12 hs₂).le).completedSegs = r.1 :=
      ((simAt ctx ω s₁ (lt_trans h12 hs₂).le).completedSegs_eq_of_running hph₁).trans hr₁
    cases hphu : (simAt ctx ω u hlt_u.le).phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hlt_u hs_eq)
    | finishedEarly _ _ _ _ =>
      have hearly := simAt_finishedEarly_mono ctx ω u (u + 1) (Nat.le_succ u) hu.le
        (by unfold isFinishedEarly; rw [hphu]; trivial)
      cases hphu1 : (simAt ctx ω (u + 1) hu.le).phase with
      | running _ _ => unfold isFinishedEarly at hearly; rw [hphu1] at hearly; exact False.elim hearly
      | finishedNormal _ _ => rw [hphu1] at hact_u1; exact False.elim hact_u1
      | finishedEarly _ _ _ _ => rw [hphu1] at hact_u1; exact False.elim hact_u1
    | running _ seg_u =>
      have hcs_u : (simAt ctx ω u hlt_u.le).completedSegs = seg_u.segIdx :=
        (simAt ctx ω u hlt_u.le).completedSegs_eq_of_running hphu
      cases hphu1 : (simAt ctx ω (u + 1) hu.le).phase with
      | finishedNormal _ _ => rw [hphu1] at hact_u1; exact False.elim hact_u1
      | finishedEarly _ _ _ _ => rw [hphu1] at hact_u1; exact False.elim hact_u1
      | running _ seg_u1 =>
        rw [hphu1] at hact_u1
        have hcs_u1 : (simAt ctx ω (u + 1) hu.le).completedSegs = seg_u1.segIdx :=
          (simAt ctx ω (u + 1) hu.le).completedSegs_eq_of_running hphu1
        have hmono_uu1 := simAt_completedSegs_mono ctx ω u (u + 1) (Nat.le_succ u) hu.le
        have hidx_u : seg_u.segIdx = r.1 := by omega
        have hnot_end := not_segShouldEnd_of_later_same_seg ctx ω (Nat.lt_succ_self u) hu hphu hphu1 (by omega)
        have hact_post : slotIsActive seg_u.b0
            (stepSegPost ctx hlt_u (simAt ctx ω u hlt_u.le).hrate (simAt ctx ω u hlt_u.le).hupper
              (simAt ctx ω u hlt_u.le).strat seg_u (ω ⟨u, hlt_u⟩)).anc' slot := by
          have hact_match : slotActiveOf slot (simAt ctx ω (u + 1) hu.le) := by
            unfold slotActiveOf; rw [hphu1]; exact hact_u1.2
          rw [simAt_succ, stepSimState_eq_running ctx hlt_u (simAt ctx ω u hlt_u.le) (ω ⟨u, hlt_u⟩) hphu] at hact_match
          dsimp only [slotActiveOf, stepSimStateRunning, stepSimStateRunningOfPost] at hact_match
          simp only [hnot_end, ↓reduceDIte] at hact_match
          exact hact_match
        have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
        have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
        have hact_prev : slotIsActive seg_u.b0 seg_u.anc slot := by
          set post_u := stepSegPost ctx hlt_u (simAt ctx ω u hlt_u.le).hrate (simAt ctx ω u hlt_u.le).hupper
            (simAt ctx ω u hlt_u.le).strat seg_u (ω ⟨u, hlt_u⟩)
          obtain ⟨i, hi, hsi⟩ := hact_post
          let iu : Fin post_u.upd.next.recs.length := ⟨i.1, post_u.hst' ▸ i.2⟩
          have hmid := update_parent_mem_activeIndices hpos_sm hh_nn post_u.upd
            (mem_activeIndices_of_state_eq post_u.hst' hi)
          have hp := reorg_parent_mem_activeIndices post_u.info.reorg hmid
          have hanc_i := stepSegPost_anc'_eq ctx hlt_u (simAt ctx ω u hlt_u.le).hrate
            (simAt ctx ω u hlt_u.le).hupper (simAt ctx ω u hlt_u.le).strat seg_u (ω ⟨u, hlt_u⟩) i
          exact ⟨post_u.info.reorg.parent (post_u.upd.parent iu), hp, hanc_i ▸ hsi⟩
        exact ⟨seg_u, rfl, hidx_u, hnot_end, hact_post, hact_prev⟩
  -- Induct down from `s₂` to `s₁ + 1`.
  have hact_s11 : slotActiveInSeg ctx ω r slot (s₁ + 1) := by
    suffices h : ∀ (d : ℕ) (hd : s₁ + 1 + d < ctx.n),
        slotActiveInSeg ctx ω r slot (s₁ + 1 + d) → slotActiveInSeg ctx ω r slot (s₁ + 1) by
      have heq : s₁ + 1 + (s₂ - (s₁ + 1)) = s₂ := by omega
      exact h (s₂ - (s₁ + 1)) (by omega) (heq.symm ▸ hact₂)
    intro d
    induction d with
    | zero => intro _ ha; exact ha
    | succ d ih =>
      intro hd ha
      have hback := hstep_back (s₁ + 1 + d) hd (by omega) ha
      obtain ⟨seg_u, hphu, hidx_u, _, _, hact_prev⟩ := hback
      apply ih (by omega)
      refine ⟨by omega, ?_⟩
      rw [hphu]; exact ⟨hidx_u, hact_prev⟩
  obtain ⟨seg_u, hphu, _, hnot_end, hact_post, _⟩ := hstep_back s₁ (lt_of_le_of_lt h12 hs₂) le_rfl hact_s11
  have hseg_eq : seg_u = seg₁ := by
    have h := hphu.symm.trans hph₁
    cases h; rfl
  subst seg_u
  exact ⟨hnot_end, (rankSlotDesc_nonempty_iff seg₁.b0 _ slot).mpr hact_post⟩

/-- Per-`(segment, rankSlot)` ordinary rank-pause count bound (DG §1 line 25):
    `# {s | isOrdRankPauseFor r slot s} / n ≤ 6 * C * m / (A * t^12) + 1 / n`. -/
lemma ordinary_rank_pause_per_slot {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K) :
    (((Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPauseFor ctx ω r slot s)).card : ℝ) / (ctx.n : ℝ)) ≤
      6 * ctx.p.C * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 12) + 1 / (ctx.n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  have hm_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdrop_pos : 0 < ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ)) := by
    have := ctx.p.A_pos; have := ctx.p.ht_pos; positivity
  let S := Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPauseFor ctx ω r slot s)
  by_cases hS : S.Nonempty
  · -- Separate the unique maximum element `s_max` of `S` (allowed 1/n grace) from `S.erase s_max`.
    obtain ⟨s_max, hs_max_mem, hs_max_ge⟩ := Finset.exists_max_image S Fin.val hS
    let S' := S.erase s_max
    have hcard_split : (S.card : ℝ) = (S'.card : ℝ) + 1 := by
      have hc := Finset.card_erase_add_one hs_max_mem
      have : S.card = S'.card + 1 := hc.symm
      exact_mod_cast this
    -- Define per-step drop `d : ℕ → ℝ` for `RateChecks.Boundary.charge_intervals`.
    let d : ℕ → ℝ := fun u =>
      if h : u < ctx.n then
        if (⟨u, h⟩ : Fin ctx.n) ∈ S' then
          ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ))
        else 0
      else 0
    -- Verify step inequality `segRankPotAt (u + 1) + d u ≤ segRankPotAt u` for every `u < ctx.n`.
    have hstep : ∀ u < ctx.n,
        segRankPotAt ctx ω r slot (u + 1) + d u ≤ segRankPotAt ctx ω r slot u := by
      intro u hu
      have hdu_le : ∀ (hnot : ¬ (⟨u, hu⟩ : Fin ctx.n) ∈ S'), d u = 0 := fun hnot => by
        dsimp only [d]; simp only [hu, hnot, ↓reduceDIte, ↓reduceIte]
      have hpot_u1_le_R : segRankPotAt ctx ω r slot (u + 1) ≤ ctx.R := by
        unfold segRankPotAt
        split_ifs with h1
        · unfold rankPotOf
          cases hph : (simAt ctx ω (u + 1) h1.le).phase with
          | running _ seg =>
            dsimp only; split_ifs
            · exact le_rfl
            · exact rankSlotPot_le_R seg.b0 seg.anc (simAt ctx ω (u + 1) h1.le).hupper slot
            · linarith [ctx.p.C_pos, ctx.p.hR]
          | _ => linarith [ctx.p.C_pos, ctx.p.hR]
        · linarith [ctx.p.C_pos, ctx.p.hR]
      unfold segRankPotAt
      simp only [hu, ↓reduceDIte]
      cases hphu : (simAt ctx ω u hu.le).phase with
      | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hu hs_eq)
      | finishedEarly _ _ _ _ =>
        have hnot : (⟨u, hu⟩ : Fin ctx.n) ∉ S' := fun hm => by
          have hp := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2
          unfold isOrdRankPauseFor at hp; rw [hphu] at hp; exact hp
        rw [hdu_le hnot, add_zero]
        have hrhs : rankPotOf r slot (simAt ctx ω u hu.le) = -5 * ctx.p.C := by
          unfold rankPotOf; rw [hphu]
        rw [hrhs]
        by_cases h1 : u + 1 < ctx.n
        · simp only [h1, ↓reduceDIte]
          have hearly := simAt_finishedEarly_mono ctx ω u (u + 1) (Nat.le_succ u) h1.le
            (by unfold isFinishedEarly; rw [hphu]; trivial)
          unfold rankPotOf
          cases hph1 : (simAt ctx ω (u + 1) h1.le).phase with
          | running _ _ => unfold isFinishedEarly at hearly; rw [hph1] at hearly; exact False.elim hearly
          | finishedNormal _ _ => exact le_rfl
          | finishedEarly _ _ _ _ => exact le_rfl
        · simp only [h1, ↓reduceDIte]; exact le_rfl
      | running hs_lt seg =>
        have hrhs_eq : rankPotOf r slot (simAt ctx ω u hu.le) =
            if seg.segIdx < r.1 then ctx.R
            else if seg.segIdx = r.1 then rankSlotPot seg.b0 seg.anc slot
            else -5 * ctx.p.C := by
          unfold rankPotOf; rw [hphu]
        rw [hrhs_eq]
        by_cases hlt : seg.segIdx < r.1
        · have hnot : (⟨u, hu⟩ : Fin ctx.n) ∉ S' := fun hm => by
            have hp := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2
            unfold isOrdRankPauseFor at hp; rw [hphu] at hp; omega
          simp only [hlt, ↓reduceIte, hdu_le hnot, add_zero]
          exact hpot_u1_le_R
        · by_cases heq : seg.segIdx = r.1
          · simp only [heq, lt_self_iff_false, ↓reduceIte]
            by_cases hmem : (⟨u, hu⟩ : Fin ctx.n) ∈ S'
            · have hdu_eq : d u = ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ)) := by
                dsimp only [d]; simp only [hu, hmem, ↓reduceDIte, ↓reduceIte]
              rw [hdu_eq]
              have hp_u := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).2
              unfold isOrdRankPauseFor at hp_u; rw [hphu] at hp_u; dsimp only at hp_u
              obtain ⟨_, hord, hrk, _, hpi_pos, y, hQy, hzero⟩ := hp_u
              have hu_lt_max : u < s_max.1 := by
                have hne : (⟨u, hu⟩ : Fin ctx.n) ≠ s_max := (Finset.mem_erase.mp hmem).1
                have hle : u ≤ s_max.1 := hs_max_ge ⟨u, hu⟩ (Finset.mem_of_mem_erase hmem)
                exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
              have hact_max : slotActiveInSeg ctx ω r slot s_max.1 := by
                have hp_m := (Finset.mem_filter.mp hs_max_mem).2
                unfold isOrdRankPauseFor at hp_m
                refine ⟨s_max.2, ?_⟩
                cases hphm : (simAt ctx ω s_max.1 s_max.2.le).phase with
                | running hs_m seg_m =>
                  rw [hphm] at hp_m; dsimp only at hp_m
                  refine ⟨hp_m.1, ?_⟩
                  obtain ⟨i, hi, hsi⟩ := hp_m.2.2.2.1
                  exact ⟨(evalStep ctx hs_m (simAt ctx ω s_max.1 s_max.2.le).strat seg_m).reorg.parent i,
                    reorg_parent_mem_activeIndices _ hi, hsi⟩
                | _ => rw [hphm] at hp_m; exact False.elim hp_m
              have hback := slotActiveInSeg_back ctx ω r slot hu_lt_max s_max.2 hphu heq hact_max
              have hu1_lt : u + 1 < ctx.n := lt_of_le_of_lt hu_lt_max s_max.2
              have hpot_next : (if h : u + 1 < ctx.n then rankPotOf r slot (simAt ctx ω (u + 1) h.le) else -5 * ctx.p.C) =
                  rankSlotPot seg.b0 (stepSegPost ctx hu (simAt ctx ω u hu.le).hrate (simAt ctx ω u hu.le).hupper
                    (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩)).anc' slot := by
                simp only [hu1_lt, ↓reduceDIte]
                rw [simAt_succ, stepSimState_eq_running ctx hu (simAt ctx ω u hu.le) (ω ⟨u, hu⟩) hphu]
                dsimp only [rankPotOf, stepSimStateRunning, stepSimStateRunningOfPost]
                simp only [hback.1, ↓reduceDIte]
                dsimp only [mkContSeg]
                simp only [heq, lt_self_iff_false, ↓reduceIte]
              rw [hpot_next]
              exact rankSlotPot_post_drop hu (simAt ctx ω u hu.le).hrate (simAt ctx ω u hu.le).hupper
                (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩) hord hpi_pos hrk hQy hzero hback.2
            · rw [hdu_le hmem, add_zero]
              by_cases hu1_lt : u + 1 < ctx.n
              · simp only [hu1_lt, ↓reduceDIte]
                rw [simAt_succ, stepSimState_eq_running ctx hu (simAt ctx ω u hu.le) (ω ⟨u, hu⟩) hphu]
                dsimp only [rankPotOf, stepSimStateRunning, stepSimStateRunningOfPost]
                by_cases hend : segShouldEnd (stepSegPost ctx hu (simAt ctx ω u hu.le).hrate
                    (simAt ctx ω u hu.le).hupper (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩))
                · by_cases hlast : u + 1 = ctx.n
                  · simp only [hend, hlast, ↓reduceDIte]
                    exact neg_five_C_le_rankSlotPot seg.b0 seg.anc slot
                  · by_cases hbig : 10 * ctx.p.C ≤ (stepSegPost ctx hu (simAt ctx ω u hu.le).hrate
                        (simAt ctx ω u hu.le).hupper (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩)).endRematch.maxCost
                    · simp only [hend, hlast, hbig, ↓reduceDIte]
                      exact neg_five_C_le_rankSlotPot seg.b0 seg.anc slot
                    · simp only [hend, hlast, hbig, ↓reduceDIte]
                      rw [mkNewSeg_segIdx]
                      have hnew_gt : ¬ seg.segIdx + 1 < r.1 ∧ ¬ seg.segIdx + 1 = r.1 := by omega
                      simp only [hnew_gt.1, hnew_gt.2, ↓reduceIte]
                      exact neg_five_C_le_rankSlotPot seg.b0 seg.anc slot
                · simp only [hend, ↓reduceDIte]
                  dsimp only [mkContSeg]
                  simp only [heq, lt_self_iff_false, ↓reduceIte]
                  exact rankSlotPot_post_le hu (simAt ctx ω u hu.le).hrate
                    (simAt ctx ω u hu.le).hupper (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩) slot
              · simp only [hu1_lt, ↓reduceDIte]
                exact neg_five_C_le_rankSlotPot seg.b0 seg.anc slot
          · have hnot : (⟨u, hu⟩ : Fin ctx.n) ∉ S' := fun hm => by
              have hp := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2
              unfold isOrdRankPauseFor at hp; rw [hphu] at hp; exact heq hp.1
            simp only [hlt, heq, ↓reduceIte, hdu_le hnot, add_zero]
            by_cases hu1_lt : u + 1 < ctx.n
            · simp only [hu1_lt, ↓reduceDIte]
              have hmono := simAt_completedSegs_mono ctx ω u (u + 1) (Nat.le_succ u) hu1_lt.le
              have hcs_u : (simAt ctx ω u hu.le).completedSegs = seg.segIdx :=
                (simAt ctx ω u hu.le).completedSegs_eq_of_running hphu
              unfold rankPotOf
              cases hph1 : (simAt ctx ω (u + 1) hu1_lt.le).phase with
              | running _ seg' =>
                have hcs_u1 : (simAt ctx ω (u + 1) hu1_lt.le).completedSegs = seg'.segIdx :=
                  (simAt ctx ω (u + 1) hu1_lt.le).completedSegs_eq_of_running hph1
                have hgt1 : ¬ seg'.segIdx < r.1 ∧ ¬ seg'.segIdx = r.1 := by omega
                dsimp only; simp only [hgt1.1, hgt1.2, ↓reduceIte]; exact le_rfl
              | _ => exact le_rfl
            · simp only [hu1_lt, ↓reduceDIte]; exact le_rfl
    -- Apply `RateChecks.Boundary.charge_intervals`.
    have hch := RateChecks.Boundary.charge_intervals (segRankPotAt ctx ω r slot) d ctx.n hstep
    have hpot0 : segRankPotAt ctx ω r slot 0 ≤ ctx.R := by
      unfold segRankPotAt; split_ifs with h0
      · unfold rankPotOf
        cases hph : (simAt ctx ω 0 h0.le).phase with
        | running _ seg =>
          dsimp only; split_ifs
          · exact le_rfl
          · exact rankSlotPot_le_R seg.b0 seg.anc (simAt ctx ω 0 h0.le).hupper slot
          · linarith [ctx.p.C_pos, ctx.p.hR]
        | _ => linarith [ctx.p.C_pos, ctx.p.hR]
      · linarith [ctx.p.C_pos, ctx.p.hR]
    have hpotn : segRankPotAt ctx ω r slot ctx.n = -5 * ctx.p.C := by
      unfold segRankPotAt; simp
    have hsum_d : ∑ u ∈ Finset.range ctx.n, d u =
        (S'.card : ℝ) * (ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ))) := by
      rw [← Fin.sum_univ_eq_sum_range (fun u => d u) ctx.n]
      have hterm : ∀ u : Fin ctx.n, d u.1 =
          if u ∈ S' then ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ)) else 0 := by
        intro u; dsimp only [d]; simp only [u.2, ↓reduceDIte]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hpotn, hsum_d] at hch
    have h6C : (S'.card : ℝ) * (ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ))) ≤ 6 * ctx.p.C := by
      linarith [ctx.p.R_le_C]
    have hS'_div : (S'.card : ℝ) / (ctx.n : ℝ) ≤
        6 * ctx.p.C * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 12) := by
      have hAt_pos : 0 < ctx.p.A * ctx.p.t ^ 12 := mul_pos ctx.p.A_pos (pow_pos ctx.p.ht_pos 12)
      rw [div_le_div_iff₀ hn_pos hAt_pos]
      have hmul := mul_le_mul_of_nonneg_left h6C (mul_pos hm_pos hn_pos).le
      have halg : (Fintype.card Y : ℝ) * (ctx.n : ℝ) *
          ((S'.card : ℝ) * (ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ)))) =
          (S'.card : ℝ) * (ctx.p.A * ctx.p.t ^ 12) := by
        field_simp [hm_pos.ne', hn_pos.ne']
      rw [halg] at hmul
      linarith
    rw [hcard_split, add_div]
    linarith
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change (S.card : ℝ) / (ctx.n : ℝ) ≤ _
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    have := ctx.p.C_pos; have := ctx.p.A_pos; have := ctx.p.ht_pos; positivity

/-- Number of rank slots in `RefSlot R p.w p.K` is at most `5 * C^2 / t^160`. -/
lemma card_rankSlots_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) :
    ((Finset.univ.filter (fun slot : RefSlot R p.w p.K => slotIsRankSlot slot)).card : ℝ) ≤
      5 * p.C ^ 2 / p.t ^ 160 := by
  classical
  let e := refSlotEquiv R p.w p.K
  let rankSet : Finset (RefSlot R p.w p.K) := Finset.univ.filter (fun slot => slotIsRankSlot slot)
  let cloudSet : Finset (RefSlot R p.w p.K) :=
    Finset.univ.image (fun pair : Fin (Nat.floor (R / p.w) + 1) × Fin (Nat.floor ((R + 1) / p.w) + 1) =>
      RefSlot.rankCloud pair.1 pair.2)
  have hsub : rankSet ⊆ insert RefSlot.rankAtom cloudSet := by
    intro slot hslot
    have hrk := (Finset.mem_filter.mp hslot).2
    cases slot with
    | rankCloud bs br =>
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(bs, br), Finset.mem_univ _, rfl⟩)
    | rankAtom => exact Finset.mem_insert_self _ _
    | avgCloud => exact False.elim hrk
    | direct _ => exact False.elim hrk
  have hcard_le : rankSet.card ≤
      (Nat.floor (R / p.w) + 1) * (Nat.floor ((R + 1) / p.w) + 1) + 1 := by
    calc rankSet.card
        ≤ (insert RefSlot.rankAtom cloudSet).card := Finset.card_le_card hsub
      _ ≤ cloudSet.card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin (Nat.floor (R / p.w) + 1) × Fin (Nat.floor ((R + 1) / p.w) + 1))).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = (Nat.floor (R / p.w) + 1) * (Nat.floor ((R + 1) / p.w) + 1) + 1 := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hbins := rankCloud_bins_le p
  have h1_le : (1 : ℝ) ≤ p.C ^ 2 / p.t ^ 160 := by
    rw [one_le_div (pow_pos p.ht_pos 160)]
    have h1 : p.t ^ 160 ≤ 1 := pow_le_one₀ p.ht_pos.le p.t_le_one
    have hC1 : (1 : ℝ) ≤ p.C := by linarith [p.C_ge_103]
    nlinarith
  have hcast : (rankSet.card : ℝ) ≤
      (((Nat.floor (R / p.w) + 1) * (Nat.floor ((R + 1) / p.w) + 1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcard_le
  change (rankSet.card : ℝ) ≤ _
  linarith [show 4 * p.C ^ 2 / p.t ^ 160 + p.C ^ 2 / p.t ^ 160 = 5 * p.C ^ 2 / p.t ^ 160 by ring]

/-- Predicate: step `s` is an ordinary-segment rank-forbidden pause. -/
def isOrdRankPause {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) (s : Fin ctx.n) : Prop :=
  ∃ r : Fin (Nseg ctx.p), ∃ slot : RefSlot ctx.R ctx.p.w ctx.p.K, isOrdRankPauseFor ctx ω r slot s

/-- **DG §1 total ordinary rank-pause budget**:
    `# {s | isOrdRankPause s} / n ≤ C^2 * t + Nseg * (5 C^2 / t^160) / n`. -/
theorem ordinary_rank_pause_bound {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    (((Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPause ctx ω s)).card : ℝ) / (ctx.n : ℝ)) ≤
      ctx.p.C ^ 2 * ctx.p.t +
      (Nseg ctx.p : ℝ) * (5 * ctx.p.C ^ 2 / ctx.p.t ^ 160) / (ctx.n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  let rankSlots : Finset (RefSlot ctx.R ctx.p.w ctx.p.K) :=
    Finset.univ.filter (fun slot => slotIsRankSlot slot)
  have hsub : Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPause ctx ω s) ⊆
      Finset.univ.biUnion (fun r : Fin (Nseg ctx.p) =>
        rankSlots.biUnion (fun slot =>
          Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPauseFor ctx ω r slot s))) := by
    intro s hs
    obtain ⟨r, slot, hr⟩ := (Finset.mem_filter.mp hs).2
    have hrk : slot ∈ rankSlots := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold isOrdRankPauseFor at hr
      cases hph : (simAt ctx ω s.1 s.2.le).phase with
      | running _ seg => rw [hph] at hr; exact hr.2.2.1
      | _ => rw [hph] at hr; exact False.elim hr
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
      Finset.mem_biUnion.mpr ⟨slot, hrk, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hr⟩⟩⟩
  have hcard : ((Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPause ctx ω s)).card : ℝ) / (ctx.n : ℝ) ≤
      ∑ r : Fin (Nseg ctx.p), ∑ slot ∈ rankSlots,
        (((Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPauseFor ctx ω r slot s)).card : ℝ) / (ctx.n : ℝ)) := by
    have hnat : (Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPause ctx ω s)).card ≤
        ∑ r : Fin (Nseg ctx.p), ∑ slot ∈ rankSlots,
          (Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPauseFor ctx ω r slot s)).card := by
      calc (Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPause ctx ω s)).card
          ≤ (Finset.univ.biUnion (fun r : Fin (Nseg ctx.p) =>
              rankSlots.biUnion (fun slot =>
                Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPauseFor ctx ω r slot s)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ r : Fin (Nseg ctx.p),
              (rankSlots.biUnion (fun slot =>
                Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPauseFor ctx ω r slot s))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r : Fin (Nseg ctx.p), ∑ slot ∈ rankSlots,
              (Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPauseFor ctx ω r slot s)).card :=
            Finset.sum_le_sum (fun r _ => Finset.card_biUnion_le)
    have hR : ((Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPause ctx ω s)).card : ℝ) ≤
        ∑ r : Fin (Nseg ctx.p), ∑ slot ∈ rankSlots,
          ((Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPauseFor ctx ω r slot s)).card : ℝ) := by
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hR hn_pos.le
    simpa only [Finset.sum_div] using hdiv
  have hper : ∑ r : Fin (Nseg ctx.p), ∑ slot ∈ rankSlots,
        (((Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPauseFor ctx ω r slot s)).card : ℝ) / (ctx.n : ℝ)) ≤
      (Nseg ctx.p : ℝ) * (rankSlots.card : ℝ) *
        (6 * ctx.p.C * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 12) + 1 / (ctx.n : ℝ)) := by
    calc _ ≤ ∑ _r : Fin (Nseg ctx.p), ∑ _slot ∈ rankSlots,
              (6 * ctx.p.C * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 12) + 1 / (ctx.n : ℝ)) :=
            Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun slot _ => ordinary_rank_pause_per_slot ctx ω r slot))
      _ = (Nseg ctx.p : ℝ) * (rankSlots.card : ℝ) *
            (6 * ctx.p.C * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 12) + 1 / (ctx.n : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hslots := card_rankSlots_le ctx.p
  have hN := Nseg_cast_le_Nstar ctx.p
  have hA := ctx.p.hA_ge
  have ht := ctx.p.ht_pos
  have hC := ctx.p.C_pos
  have hterm1 : (Nseg ctx.p : ℝ) * (rankSlots.card : ℝ) *
      (6 * ctx.p.C * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 12)) ≤ ctx.p.C ^ 2 * ctx.p.t := by
    have h1 : (Nseg ctx.p : ℝ) * (rankSlots.card : ℝ) ≤ (4 / ctx.p.t ^ 60) * (5 * ctx.p.C ^ 2 / ctx.p.t ^ 160) :=
      mul_le_mul hN hslots (Nat.cast_nonneg _) (by positivity)
    have h2 : 6 * ctx.p.C * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 12) ≤
        6 * ctx.p.C ^ 2 * ctx.p.t ^ 228 := by
      have hmC : (Fintype.card Y : ℝ) ≤ ctx.p.C := ctx.p.m_le_C
      have hAt : 1 / ctx.p.t ^ 228 ≤ ctx.p.A * ctx.p.t ^ 12 := by
        have hmul := mul_le_mul_of_nonneg_right hA (pow_nonneg ht.le 12)
        have hsimp : 1 / ctx.p.t ^ 240 * ctx.p.t ^ 12 = 1 / ctx.p.t ^ 228 := by field_simp [ht.ne']
        linarith
      calc 6 * ctx.p.C * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 12)
          ≤ 6 * ctx.p.C * ctx.p.C / (1 / ctx.p.t ^ 228) := by
            apply div_le_div₀ (by positivity) (by nlinarith) (by positivity) hAt
        _ = 6 * ctx.p.C ^ 2 * ctx.p.t ^ 228 := by field_simp [ht.ne']
    have h3 : (Nseg ctx.p : ℝ) * (rankSlots.card : ℝ) *
        (6 * ctx.p.C * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 12)) ≤
        (4 / ctx.p.t ^ 60) * (5 * ctx.p.C ^ 2 / ctx.p.t ^ 160) * (6 * ctx.p.C ^ 2 * ctx.p.t ^ 228) :=
      mul_le_mul h1 h2 (by have := ctx.p.A_pos; positivity) (by positivity)
    have h4 : (4 / ctx.p.t ^ 60) * (5 * ctx.p.C ^ 2 / ctx.p.t ^ 160) * (6 * ctx.p.C ^ 2 * ctx.p.t ^ 228) =
        120 * (ctx.p.C * ctx.p.t) ^ 2 * ctx.p.t ^ 5 * (ctx.p.C ^ 2 * ctx.p.t) := by
      field_simp [ht.ne']; ring
    rw [h4] at h3
    have hCt2 : (ctx.p.C * ctx.p.t) ^ 2 ≤ 1 := by
      have h1' := ctx.p.C_mul_t_le_one
      have h0' : 0 ≤ ctx.p.C * ctx.p.t := by positivity
      nlinarith
    have ht5 : ctx.p.t ^ 5 ≤ (1 / 100 : ℝ) ^ 5 :=
      pow_le_pow_left₀ ht.le ctx.p.t_le_inv_100 5
    have hcoeff : 120 * (ctx.p.C * ctx.p.t) ^ 2 * ctx.p.t ^ 5 ≤ 1 := by
      have h1' : 120 * (ctx.p.C * ctx.p.t) ^ 2 * ctx.p.t ^ 5 ≤ 120 * 1 * (1 / 100 : ℝ) ^ 5 := by
        have hnn : 0 ≤ ctx.p.t ^ 5 := pow_nonneg ht.le 5
        nlinarith
      norm_num at h1'
      linarith
    nlinarith [show 0 ≤ ctx.p.C ^ 2 * ctx.p.t by positivity]
  have hterm2 : (Nseg ctx.p : ℝ) * (rankSlots.card : ℝ) * (1 / (ctx.n : ℝ)) ≤
      (Nseg ctx.p : ℝ) * (5 * ctx.p.C ^ 2 / ctx.p.t ^ 160) / (ctx.n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hslots (Nat.cast_nonneg (Nseg ctx.p))
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 / (ctx.n : ℝ) by positivity)
    linarith [show (Nseg ctx.p : ℝ) * (5 * ctx.p.C ^ 2 / ctx.p.t ^ 160) * (1 / (ctx.n : ℝ)) =
      (Nseg ctx.p : ℝ) * (5 * ctx.p.C ^ 2 / ctx.p.t ^ 160) / (ctx.n : ℝ) by ring]
  have hsplit : (Nseg ctx.p : ℝ) * (rankSlots.card : ℝ) *
      (6 * ctx.p.C * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 12) + 1 / (ctx.n : ℝ)) =
      (Nseg ctx.p : ℝ) * (rankSlots.card : ℝ) *
        (6 * ctx.p.C * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 12)) +
      (Nseg ctx.p : ℝ) * (rankSlots.card : ℝ) * (1 / (ctx.n : ℝ)) := by ring
  linarith

/-! ### 4. DG §2: Ordinary Segment Direct-Atom Pause Budget (`charge_by_departure`) -/

/-- Unique active atom score for direct-atom ancestor `u ∈ seg.dirAlive` (or `-5C` if absent). -/
noncomputable def dirAtomScoreOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R}
    {st0 st : TrackA.GameState p.K}
    (anc : Fin st.recs.length → Fin st0.recs.length) (u : Fin st0.recs.length) : ℝ := by
  classical
  exact if h : ∃ i ∈ activeAtomIndices p.C st, anc i = u then
    (st.recs[Classical.choose h]).score
  else -5 * p.C

lemma dirAtomScoreOf_eq_of_mem {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R}
    {st0 st : TrackA.GameState p.K}
    {anc : Fin st.recs.length → Fin st0.recs.length}
    (hinj : ∀ i₁ i₂, (st0.recs[anc i₁]).isCloud = false → anc i₁ = anc i₂ → i₁ = i₂)
    {u : Fin st0.recs.length} (hu_at : (st0.recs[u]).isCloud = false)
    {i : Fin st.recs.length} (hi : i ∈ activeAtomIndices p.C st) (hanc : anc i = u) :
    dirAtomScoreOf (p := p) (st0 := st0) anc u = (st.recs[i]).score := by
  classical
  have hex : ∃ l ∈ activeAtomIndices p.C st, anc l = u := ⟨i, hi, hanc⟩
  unfold dirAtomScoreOf
  simp only [hex, ↓reduceDIte]
  have hsp := Classical.choose_spec hex
  have hcl : (st0.recs[anc (Classical.choose hex)]).isCloud = false :=
    (congrArg (fun x : Fin st0.recs.length => (st0.recs[x]).isCloud) hsp.2).symm ▸ hu_at
  have heq : Classical.choose hex = i := hinj _ _ hcl (hsp.2.trans hanc.symm)
  exact congrArg (fun x : Fin st.recs.length => (st.recs[x]).score) heq

lemma dirAtomScoreOf_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R}
    {st0 st : TrackA.GameState p.K}
    (anc : Fin st.recs.length → Fin st0.recs.length)
    (hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ R) (u : Fin st0.recs.length) :
    -5 * p.C ≤ dirAtomScoreOf (p := p) (st0 := st0) anc u ∧
    dirAtomScoreOf (p := p) (st0 := st0) anc u ≤ R := by
  classical
  unfold dirAtomScoreOf
  split_ifs with hex
  · have hsp := Classical.choose_spec hex
    have hact : -5 * p.C ≤ (st.recs[Classical.choose hex]).score := (Finset.mem_filter.mp hsp.1).2.2
    have hat : (st.recs[Classical.choose hex]).isCloud = false := (Finset.mem_filter.mp hsp.1).2.1
    have hle : (st.recs[Classical.choose hex]).score = (st.recs[Classical.choose hex]).upperVal := by
      cases hg : st.recs[Classical.choose hex] with
      | cloud _ _ => simp [hg, TrackA.Record.isCloud] at hat
      | atom _ => rfl
    exact ⟨hact, hle ▸ hupper (Classical.choose hex)⟩
  · exact ⟨le_rfl, by linarith [p.C_pos, p.hR]⟩

def dirAliveOf {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n}
    (idx : Fin ctx.p.K) (sim : SimState ctx s hs) : Prop :=
  match sim.phase with
  | .running _ seg =>
      ∃ hl : idx.1 < seg.st0.recs.length,
        (⟨idx.1, hl⟩ : Fin seg.st0.recs.length) ∈ seg.dirAlive
  | _ => False

noncomputable def dirScoreOf {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n}
    (r : Fin (Nseg ctx.p)) (idx : Fin ctx.p.K)
    (sim : SimState ctx s hs) : ℝ :=
  match sim.phase with
  | .running _ seg =>
      if seg.segIdx < r.1 then ctx.R
      else if seg.segIdx = r.1 then
        if hl : idx.1 < seg.st0.recs.length then
          if (⟨idx.1, hl⟩ : Fin seg.st0.recs.length) ∈ seg.dirAlive then
            dirAtomScoreOf (p := ctx.p) (st0 := seg.st0) seg.anc ⟨idx.1, hl⟩
          else -5 * ctx.p.C
        else -5 * ctx.p.C
      else -5 * ctx.p.C
  | _ => -5 * ctx.p.C

/-- Predicate: `idx : Fin K` is in `info.dirAncNow` at step `s` of segment `r`. -/
def dirAliveNowAt {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (idx : Fin ctx.p.K) (s : Fin ctx.n) : Prop :=
  match (simAt ctx ω s.1 s.2.le).phase with
  | .running hs_lt seg =>
      seg.segIdx = r.1 ∧
      ∃ h : idx.1 < seg.st0.recs.length,
        (⟨idx.1, h⟩ : Fin seg.st0.recs.length) ∈
          (evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).dirAncNow
  | _ => False

/-- Predicate: `idx : Fin K` is in `seg.dirAlive` at step `s` of segment `r`. -/
def dirAliveAt {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (idx : Fin ctx.p.K) (s : ℕ) : Prop :=
  ∃ h : s < ctx.n,
    match (simAt ctx ω s h.le).phase with
    | .running _ seg =>
        seg.segIdx = r.1 ∧
        ∃ hl : idx.1 < seg.st0.recs.length,
          (⟨idx.1, hl⟩ : Fin seg.st0.recs.length) ∈ seg.dirAlive
    | _ => False

/-- Non-dependent score potential of direct-atom slot `idx : Fin K` in segment `r` at step `0 ≤ s ≤ n`. -/
noncomputable def dirScoreAt {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (idx : Fin ctx.p.K) (s : ℕ) : ℝ :=
  if h : s < ctx.n then dirScoreOf r idx (simAt ctx ω s h.le) else -5 * ctx.p.C

/-- Non-dependent nonnegative single-step virtual score loss of direct-atom slot `idx : Fin K`
    at step `s` of ordinary segment `r`. -/
noncomputable def dirStepLossAt {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (idx : Fin ctx.p.K) (s : Fin ctx.n) : ℝ :=
  match (simAt ctx ω s.1 s.2.le).phase with
  | .running hs_lt seg =>
      if seg.segIdx = r.1 ∧ ¬ seg.b0.binned.isAveragedSeg then
        let info := evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg
        if hl : idx.1 < seg.st0.recs.length then
          if (⟨idx.1, hl⟩ : Fin seg.st0.recs.length) ∈ info.dirAncNow then
            -(1 / (ctx.n : ℝ)) *
              ∑ o : Y, info.QOf (ω s).1 o *
                Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt ⟨idx.1, hl⟩) o)
          else 0
        else 0
      else 0
  | _ => 0

lemma dirStepLossAt_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (idx : Fin ctx.p.K) (s : Fin ctx.n) :
    0 ≤ dirStepLossAt ctx ω r idx s := by
  unfold dirStepLossAt
  cases hph : (simAt ctx ω s.1 s.2.le).phase with
  | running hs_lt seg =>
    dsimp only
    split_ifs with h1 hl hm
    · set info := evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg
      have hsum : ∑ o : Y, info.QOf (ω s).1 o *
          Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt ⟨idx.1, hl⟩) o) ≤ 0 :=
        Finset.sum_nonpos (fun o _ => mul_nonpos_of_nonneg_of_nonpos
          ((info.QOf (ω s).1).nonneg o)
          ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).log_prob_le_zero (info.aVirt ⟨idx.1, hl⟩) o))
      have hh : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
      nlinarith
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  | _ => exact le_rfl

lemma dirStepLossAt_le_step_max {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (idx : Fin ctx.p.K) (s : Fin ctx.n) :
    dirStepLossAt ctx ω r idx s ≤ (ctx.p.A + Real.log (Fintype.card Y : ℝ)) / (ctx.n : ℝ) := by
  have hlogm_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
  have hL_sm := smooth_L_le ctx.W ctx.p.A ctx.p.A_nonneg
  unfold dirStepLossAt
  cases hph : (simAt ctx ω s.1 s.2.le).phase with
  | running hs_lt seg =>
    dsimp only
    split_ifs with h1 hl hm
    · set info := evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg
      have hlo : -(ctx.p.A + Real.log (Fintype.card Y : ℝ)) ≤
          ∑ o : Y, info.QOf (ω s).1 o *
            Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt ⟨idx.1, hl⟩) o) := by
        calc -(ctx.p.A + Real.log (Fintype.card Y : ℝ))
            ≤ -(ctx.W.smooth ctx.p.A ctx.p.A_nonneg).L := by linarith
          _ = ∑ o : Y, info.QOf (ω s).1 o * (-(ctx.W.smooth ctx.p.A ctx.p.A_nonneg).L) := by
              rw [← Finset.sum_mul, (info.QOf (ω s).1).sum_eq_one, one_mul]
          _ ≤ ∑ o : Y, info.QOf (ω s).1 o *
                Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt ⟨idx.1, hl⟩) o) :=
              Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left
                ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).neg_L_le_log (hpos_sm _ o))
                ((info.QOf (ω s).1).nonneg o))
      have hh : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlo hh
      linarith [show (1 / (ctx.n : ℝ)) * (ctx.p.A + Real.log (Fintype.card Y : ℝ)) =
        (ctx.p.A + Real.log (Fintype.card Y : ℝ)) / (ctx.n : ℝ) by ring]
    · have := ctx.p.A_pos; positivity
    · have := ctx.p.A_pos; positivity
    · have := ctx.p.A_pos; positivity
  | _ => have := ctx.p.A_pos; positivity

/-- Single-step exact score identity for a surviving direct-atom ancestor across `stepSegPost`. -/
lemma dirAtomScoreOf_post_eq {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ ctx.R)
    (hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ ctx.R)
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y)
    {u : Fin seg.st0.recs.length}
    (hmem' : u ∈ (stepSegPost ctx hs_lt hrate hupper strat seg e).dirAlive') :
    let post := stepSegPost ctx hs_lt hrate hupper strat seg e
    let info := evalStep ctx hs_lt strat seg
    dirAtomScoreOf (p := ctx.p) (st0 := seg.st0) post.anc' u =
      dirAtomScoreOf (p := ctx.p) (st0 := seg.st0) seg.anc u +
        (1 / (ctx.n : ℝ)) *
          ∑ o : Y, info.QOf e.1 o *
            Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt u) o) := by
  dsimp only
  let post := stepSegPost ctx hs_lt hrate hupper strat seg e
  have hmem'_eq : u ∈ activeDirectAncs seg.b0 post.anc' := post.hdirAlive'_eq ▸ hmem'
  have hmf := Finset.mem_filter.mp hmem'_eq
  obtain ⟨i', hi'_at, hi'_anc⟩ := Finset.mem_image.mp hmf.1
  let iu : Fin post.upd.next.recs.length := ⟨i'.1, post.hst' ▸ i'.2⟩
  have hrec_eq : post.st'.recs[i'] = post.upd.next.recs[iu] := getElem_eq_of_state_eq post.hst' i'
  have hanc_i : post.anc' i' = seg.anc (post.info.reorg.parent (post.upd.parent iu)) :=
    stepSegPost_anc'_eq ctx hs_lt hrate hupper strat seg e i'
  have hanc_p : seg.anc (post.info.reorg.parent (post.upd.parent iu)) = u := hanc_i.symm.trans hi'_anc
  have hu_st0_at : (seg.st0.recs[u]).isCloud = false := by
    have hmf2 := hmf.2
    cases hg0 : seg.st0.recs[u] with
    | atom _ => rfl
    | cloud _ _ => simp [hg0] at hmf2
  have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
  have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
  have hi'_act_u : iu ∈ activeIndices ctx.p.C post.upd.next :=
    mem_activeIndices_of_state_eq post.hst' ((activeIndices_split ctx.p.C _ i').mpr (Or.inr hi'_at))
  have hmid_act : post.upd.parent iu ∈ activeIndices ctx.p.C post.info.reorg.next :=
    update_parent_mem_activeIndices hpos_sm hh_nn post.upd hi'_act_u
  have hp_act : post.info.reorg.parent (post.upd.parent iu) ∈ activeIndices ctx.p.C st :=
    reorg_parent_mem_activeIndices post.info.reorg hmid_act
  have hvu := post.upd.valid iu
  have hvr := post.info.reorg.valid (post.upd.parent iu)
  have hc_at : (post.upd.next.recs[iu]).isCloud = false := by
    rw [← hrec_eq]; exact isAtom_of_mem_activeAtomIndices hi'_at
  cases hgi : post.upd.next.recs[iu] with
  | cloud _ _ => simp [hgi, TrackA.Record.isCloud] at hc_at
  | atom x' =>
    cases hgm : post.info.reorg.next.recs[post.upd.parent iu] with
    | cloud _ _ => simp only [hgi, hgm] at hvu
    | atom xm =>
      simp only [hgi, hgm] at hvu
      have hgp : st.recs[post.info.reorg.parent (post.upd.parent iu)] = .atom xm := by
        cases hg : st.recs[post.info.reorg.parent (post.upd.parent iu)] with
        | cloud _ _ =>
          have hc := seg.hanc_cloud _ (by rw [hg]; rfl)
          have hc' : (seg.st0.recs[u]).isCloud = true :=
            (congrArg (fun x : Fin seg.st0.recs.length => (seg.st0.recs[x]).isCloud) hanc_p).symm.trans hc
          rw [hc'] at hu_st0_at; cases hu_st0_at
        | atom xp =>
          simp only [hgm, hg] at hvr; subst hvr; rfl
      have hp_at : post.info.reorg.parent (post.upd.parent iu) ∈ activeAtomIndices ctx.p.C st :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hgp]; rfl, (Finset.mem_filter.mp hp_act).2⟩
      have hai : (post.info.assignOf e.1).atomInput (post.upd.parent iu) =
          (evalStep ctx hs_lt strat seg).aVirt u := by
        have hanc_mid : (evalStep ctx hs_lt strat seg).ancMid (post.upd.parent iu) = u := hanc_p
        have h1 := evalStep_assignOf_atomInput_active hs_lt strat seg e.1 hmid_act hanc_mid
        have hmf2 := hmf.2
        cases hg0 : seg.st0.recs[u] with
        | cloud _ _ => simp [hg0] at hmf2
        | atom _ =>
          cases hr0 : seg.b0.binned.ref u with
          | cloud _ => simp [hg0, hr0] at hmf2
          | atom a0 =>
            cases a0 with
            | rank _ _ _ => simp [hg0, hr0] at hmf2
            | direct msg =>
              change ((evalStep ctx hs_lt strat seg).assignOf e.1).atomInput (post.upd.parent iu) = _
              rw [h1, hg0, hr0]
      have hQ_eq : post.upd.Q = (evalStep ctx hs_lt strat seg).QOf e.1 :=
        stepSegPost_upd_Q ctx hs_lt hrate hupper strat seg e
      rw [dirAtomScoreOf_eq_of_mem post.hanc_atom_inj' hu_st0_at hi'_at hi'_anc,
        dirAtomScoreOf_eq_of_mem seg.hanc_atom_inj hu_st0_at hp_at hanc_p, hrec_eq, hgi, hgp]
      change x' = xm + _
      rw [hvu, hai, hQ_eq]

/-- Single-step score monotonicity for a surviving direct-atom ancestor across `stepSegPost`. -/
lemma dirAtomScoreOf_post_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ ctx.R)
    (hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ ctx.R)
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y)
    {u : Fin seg.st0.recs.length}
    (hmem' : u ∈ (stepSegPost ctx hs_lt hrate hupper strat seg e).dirAlive') :
    let post := stepSegPost ctx hs_lt hrate hupper strat seg e
    dirAtomScoreOf (p := ctx.p) (st0 := seg.st0) post.anc' u ≤
      dirAtomScoreOf (p := ctx.p) (st0 := seg.st0) seg.anc u := by
  dsimp only
  rw [dirAtomScoreOf_post_eq hs_lt hrate hupper strat seg e hmem']
  have hsum : ∑ o : Y, (evalStep ctx hs_lt strat seg).QOf e.1 o *
      Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob ((evalStep ctx hs_lt strat seg).aVirt u) o) ≤ 0 :=
    Finset.sum_nonpos (fun o _ => mul_nonpos_of_nonneg_of_nonpos
      (((evalStep ctx hs_lt strat seg).QOf e.1).nonneg o)
      ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).log_prob_le_zero _ o))
  have hh : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
  nlinarith

/-- Backward propagation of `dirAliveAt` inside segment `r`. -/
lemma dirAliveAt_back {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (idx : Fin ctx.p.K)
    {s₁ s₂ : ℕ} (h12 : s₁ < s₂) (hs₂ : s₂ < ctx.n)
    {seg₁ : SegData ctx s₁ (lt_trans h12 hs₂).le (simAt ctx ω s₁ (lt_trans h12 hs₂).le).st
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).j (simAt ctx ω s₁ (lt_trans h12 hs₂).le).hj
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).yPref}
    (hph₁ : (simAt ctx ω s₁ (lt_trans h12 hs₂).le).phase = .running (lt_trans h12 hs₂) seg₁)
    (hr₁ : seg₁.segIdx = r.1)
    (halive₂ : dirAliveAt ctx ω r idx s₂) :
    let post₁ := stepSegPost ctx (lt_trans h12 hs₂)
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).hrate (simAt ctx ω s₁ (lt_trans h12 hs₂).le).hupper
      (simAt ctx ω s₁ (lt_trans h12 hs₂).le).strat seg₁ (ω ⟨s₁, lt_trans h12 hs₂⟩)
    ¬ segShouldEnd post₁ ∧
    ∃ hl : idx.1 < seg₁.st0.recs.length,
      (⟨idx.1, hl⟩ : Fin seg₁.st0.recs.length) ∈ post₁.dirAlive' := by
  classical
  have hstep_back : ∀ (u : ℕ) (hu : u + 1 < ctx.n),
      s₁ ≤ u → dirAliveAt ctx ω r idx (u + 1) →
      ∃ seg_u, (simAt ctx ω u (Nat.lt_of_succ_lt hu).le).phase = .running (Nat.lt_of_succ_lt hu) seg_u ∧
        seg_u.segIdx = r.1 ∧
        let post_u := stepSegPost ctx (Nat.lt_of_succ_lt hu)
          (simAt ctx ω u (Nat.lt_of_succ_lt hu).le).hrate (simAt ctx ω u (Nat.lt_of_succ_lt hu).le).hupper
          (simAt ctx ω u (Nat.lt_of_succ_lt hu).le).strat seg_u (ω ⟨u, Nat.lt_of_succ_lt hu⟩)
        ¬ segShouldEnd post_u ∧
        ∃ hl : idx.1 < seg_u.st0.recs.length,
          (⟨idx.1, hl⟩ : Fin seg_u.st0.recs.length) ∈ post_u.dirAlive' ∧
          (⟨idx.1, hl⟩ : Fin seg_u.st0.recs.length) ∈ seg_u.dirAlive := by
    intro u hu hs1u ⟨_, ha_u1⟩
    have hlt_u : u < ctx.n := Nat.lt_of_succ_lt hu
    have hmono1 := simAt_completedSegs_mono ctx ω s₁ u hs1u hlt_u.le
    have hcs1 : (simAt ctx ω s₁ (lt_trans h12 hs₂).le).completedSegs = r.1 :=
      ((simAt ctx ω s₁ (lt_trans h12 hs₂).le).completedSegs_eq_of_running hph₁).trans hr₁
    cases hphu : (simAt ctx ω u hlt_u.le).phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hlt_u hs_eq)
    | finishedEarly _ _ _ _ =>
      have hearly := simAt_finishedEarly_mono ctx ω u (u + 1) (Nat.le_succ u) hu.le
        (by unfold isFinishedEarly; rw [hphu]; trivial)
      cases hphu1 : (simAt ctx ω (u + 1) hu.le).phase with
      | running _ _ => unfold isFinishedEarly at hearly; rw [hphu1] at hearly; exact False.elim hearly
      | finishedNormal _ _ => rw [hphu1] at ha_u1; exact False.elim ha_u1
      | finishedEarly _ _ _ _ => rw [hphu1] at ha_u1; exact False.elim ha_u1
    | running _ seg_u =>
      have hcs_u : (simAt ctx ω u hlt_u.le).completedSegs = seg_u.segIdx :=
        (simAt ctx ω u hlt_u.le).completedSegs_eq_of_running hphu
      cases hphu1 : (simAt ctx ω (u + 1) hu.le).phase with
      | finishedNormal _ _ => rw [hphu1] at ha_u1; exact False.elim ha_u1
      | finishedEarly _ _ _ _ => rw [hphu1] at ha_u1; exact False.elim ha_u1
      | running _ seg_u1 =>
        rw [hphu1] at ha_u1
        have hcs_u1 : (simAt ctx ω (u + 1) hu.le).completedSegs = seg_u1.segIdx :=
          (simAt ctx ω (u + 1) hu.le).completedSegs_eq_of_running hphu1
        have hmono_uu1 := simAt_completedSegs_mono ctx ω u (u + 1) (Nat.le_succ u) hu.le
        have hidx_u : seg_u.segIdx = r.1 := by omega
        have hnot_end := not_segShouldEnd_of_later_same_seg ctx ω (Nat.lt_succ_self u) hu hphu hphu1 (by omega)
        have ha_post : ∃ hl : idx.1 < seg_u.st0.recs.length,
            (⟨idx.1, hl⟩ : Fin seg_u.st0.recs.length) ∈
              (stepSegPost ctx hlt_u (simAt ctx ω u hlt_u.le).hrate (simAt ctx ω u hlt_u.le).hupper
                (simAt ctx ω u hlt_u.le).strat seg_u (ω ⟨u, hlt_u⟩)).dirAlive' := by
          have hmatch : dirAliveOf idx (simAt ctx ω (u + 1) hu.le) := by
            unfold dirAliveOf; rw [hphu1]; exact ha_u1.2
          rw [simAt_succ, stepSimState_eq_running ctx hlt_u (simAt ctx ω u hlt_u.le) (ω ⟨u, hlt_u⟩) hphu] at hmatch
          dsimp only [dirAliveOf, stepSimStateRunning, stepSimStateRunningOfPost] at hmatch
          simp only [hnot_end, ↓reduceDIte] at hmatch
          exact hmatch
        obtain ⟨hl, hmem'⟩ := ha_post
        set post_u := stepSegPost ctx hlt_u (simAt ctx ω u hlt_u.le).hrate (simAt ctx ω u hlt_u.le).hupper
          (simAt ctx ω u hlt_u.le).strat seg_u (ω ⟨u, hlt_u⟩)
        exact ⟨seg_u, rfl, hidx_u, hnot_end, hl, hmem', post_u.hdirAncNow_sub (post_u.hdirAlive'_sub hmem')⟩
  have ha_s11 : dirAliveAt ctx ω r idx (s₁ + 1) := by
    suffices h : ∀ (d : ℕ) (hd : s₁ + 1 + d < ctx.n),
        dirAliveAt ctx ω r idx (s₁ + 1 + d) → dirAliveAt ctx ω r idx (s₁ + 1) by
      have heq : s₁ + 1 + (s₂ - (s₁ + 1)) = s₂ := by omega
      exact h (s₂ - (s₁ + 1)) (by omega) (heq.symm ▸ halive₂)
    intro d
    induction d with
    | zero => intro _ ha; exact ha
    | succ d ih =>
      intro hd ha
      obtain ⟨seg_u, hphu, hidx_u, _, hl, _, hmem_prev⟩ := hstep_back (s₁ + 1 + d) hd (by omega) ha
      apply ih (by omega)
      refine ⟨by omega, ?_⟩
      rw [hphu]; exact ⟨hidx_u, hl, hmem_prev⟩
  obtain ⟨seg_u, hphu, _, hnot_end, hl, hmem', _⟩ := hstep_back s₁ (lt_of_le_of_lt h12 hs₂) le_rfl ha_s11
  have hseg_eq : seg_u = seg₁ := by
    have h := hphu.symm.trans hph₁
    cases h; rfl
  subst seg_u
  exact ⟨hnot_end, hl, hmem'⟩

/-- If `dirAliveNowAt r idx s₂` holds and `s₁ ≤ s₂` is in segment `r`, then `dirAliveNowAt r idx s₁` holds! -/
lemma dirAliveNowAt_of_le_in_seg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (idx : Fin ctx.p.K)
    {s₁ s₂ : Fin ctx.n} (h12 : s₁.1 ≤ s₂.1)
    {seg₁ : SegData ctx s₁.1 s₁.2.le (simAt ctx ω s₁.1 s₁.2.le).st
      (simAt ctx ω s₁.1 s₁.2.le).j (simAt ctx ω s₁.1 s₁.2.le).hj (simAt ctx ω s₁.1 s₁.2.le).yPref}
    (hph₁ : (simAt ctx ω s₁.1 s₁.2.le).phase = .running s₁.2 seg₁)
    (hr₁ : seg₁.segIdx = r.1)
    (ha₂ : dirAliveNowAt ctx ω r idx s₂) :
    dirAliveNowAt ctx ω r idx s₁ := by
  rcases eq_or_lt_of_le h12 with heq | hlt
  · have : s₁ = s₂ := Fin.ext heq; rwa [this]
  · have halive₂ : dirAliveAt ctx ω r idx s₂.1 := by
      unfold dirAliveNowAt at ha₂
      refine ⟨s₂.2, ?_⟩
      cases hph₂ : (simAt ctx ω s₂.1 s₂.2.le).phase with
      | running hs₂ seg₂ =>
        rw [hph₂] at ha₂
        obtain ⟨hr₂, hl, hmem⟩ := ha₂
        set post₂ := stepSegPost ctx hs₂ (simAt ctx ω s₂.1 s₂.2.le).hrate (simAt ctx ω s₂.1 s₂.2.le).hupper
          (simAt ctx ω s₂.1 s₂.2.le).strat seg₂ (ω s₂)
        exact ⟨hr₂, hl, post₂.hdirAncNow_sub (post₂.hinfo.symm ▸ hmem)⟩
      | _ => rw [hph₂] at ha₂; exact False.elim ha₂
    obtain ⟨_, hl, hmem'⟩ := dirAliveAt_back ctx ω r idx hlt s₂.2 hph₁ hr₁ halive₂
    set post₁ := stepSegPost ctx s₁.2 (simAt ctx ω s₁.1 s₁.2.le).hrate (simAt ctx ω s₁.1 s₁.2.le).hupper
      (simAt ctx ω s₁.1 s₁.2.le).strat seg₁ (ω s₁)
    unfold dirAliveNowAt; rw [hph₁]
    exact ⟨hr₁, hl, post₁.hinfo ▸ post₁.hdirAlive'_sub hmem'⟩

/-- **DG §2 per-ancestor total loss bound**:
    for every `idx : Fin K`, `∑ s : Fin n, dirStepLossAt ctx ω r idx s ≤ 6 * C + (A + ln m) / n`. -/
lemma sum_dirStepLossAt_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (idx : Fin ctx.p.K) :
    ∑ s : Fin ctx.n, dirStepLossAt ctx ω r idx s ≤
      6 * ctx.p.C + (ctx.p.A + Real.log (Fintype.card Y : ℝ)) / (ctx.n : ℝ) := by
  classical
  let Aset : Finset (Fin ctx.n) := Finset.univ.filter (fun s : Fin ctx.n => dirAliveNowAt ctx ω r idx s)
  have hzero_outside : ∀ s : Fin ctx.n, s ∉ Aset → dirStepLossAt ctx ω r idx s = 0 := by
    intro s hs
    have hna : ¬ dirAliveNowAt ctx ω r idx s := fun ha => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    unfold dirStepLossAt; unfold dirAliveNowAt at hna
    cases hph : (simAt ctx ω s.1 s.2.le).phase with
    | running hs_lt seg =>
      rw [hph] at hna; dsimp only
      split_ifs with h1 hl hm
      · exact absurd ⟨h1.1, hl, hm⟩ hna
      · rfl
      · rfl
      · rfl
    | _ => rfl
  by_cases hAne : Aset.Nonempty
  · obtain ⟨s_last, hs_last_mem, hs_last_ge⟩ := Finset.exists_max_image Aset Fin.val hAne
    let d : ℕ → ℝ := fun u =>
      if h : u < ctx.n then
        if (⟨u, h⟩ : Fin ctx.n) = s_last then 0 else dirStepLossAt ctx ω r idx ⟨u, h⟩
      else 0
    -- Verify `dirScoreAt (u + 1) + d u ≤ dirScoreAt u` for every `u < ctx.n`.
    have hstep : ∀ u < ctx.n,
        dirScoreAt ctx ω r idx (u + 1) + d u ≤ dirScoreAt ctx ω r idx u := by
      intro u hu
      have hsc_u1_le_R : dirScoreAt ctx ω r idx (u + 1) ≤ ctx.R := by
        unfold dirScoreAt
        split_ifs with h1
        · unfold dirScoreOf
          cases hph : (simAt ctx ω (u + 1) h1.le).phase with
          | running _ seg =>
            dsimp only; split_ifs
            · exact le_rfl
            · exact (dirAtomScoreOf_bounds (p := ctx.p) (st0 := seg.st0)
                seg.anc (simAt ctx ω (u + 1) h1.le).hupper _).2
            · linarith [ctx.p.C_pos, ctx.p.hR]
            · linarith [ctx.p.C_pos, ctx.p.hR]
            · linarith [ctx.p.C_pos, ctx.p.hR]
          | _ => linarith [ctx.p.C_pos, ctx.p.hR]
        · linarith [ctx.p.C_pos, ctx.p.hR]
      have hsc_u_ge_5C : -5 * ctx.p.C ≤ dirScoreAt ctx ω r idx u := by
        unfold dirScoreAt; simp only [hu, ↓reduceDIte]
        unfold dirScoreOf
        cases hph : (simAt ctx ω u hu.le).phase with
        | running _ seg =>
          dsimp only; split_ifs
          · linarith [ctx.p.C_pos, ctx.p.hR]
          · exact (dirAtomScoreOf_bounds (p := ctx.p) (st0 := seg.st0)
              seg.anc (simAt ctx ω u hu.le).hupper _).1
          · exact le_rfl
          · exact le_rfl
          · exact le_rfl
        | _ => exact le_rfl
      have hdu0_of_not : ∀ (hnot : (⟨u, hu⟩ : Fin ctx.n) ∉ Aset), d u = 0 := fun hnot => by
        dsimp only [d]; simp only [hu, ↓reduceDIte]
        split_ifs
        · rfl
        · exact hzero_outside ⟨u, hu⟩ hnot
      cases hphu : (simAt ctx ω u hu.le).phase with
      | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hu hs_eq)
      | finishedEarly _ _ _ _ =>
        have hnot : (⟨u, hu⟩ : Fin ctx.n) ∉ Aset := fun hm => by
          have ha := (Finset.mem_filter.mp hm).2; unfold dirAliveNowAt at ha; rw [hphu] at ha; exact ha
        rw [hdu0_of_not hnot, add_zero]
        have h1 : dirScoreAt ctx ω r idx u = -5 * ctx.p.C := by
          unfold dirScoreAt dirScoreOf; simp only [hu, ↓reduceDIte, hphu]
        have h2 : dirScoreAt ctx ω r idx (u + 1) = -5 * ctx.p.C := by
          unfold dirScoreAt
          split_ifs with hu1
          · have hearly := simAt_finishedEarly_mono ctx ω u (u + 1) (Nat.le_succ u) hu1.le
              (by unfold isFinishedEarly; rw [hphu]; trivial)
            unfold dirScoreOf
            cases hph1 : (simAt ctx ω (u + 1) hu1.le).phase with
            | running _ _ => unfold isFinishedEarly at hearly; rw [hph1] at hearly; exact False.elim hearly
            | finishedNormal _ _ => rfl
            | finishedEarly _ _ _ _ => rfl
          · rfl
        linarith
      | running hs_lt seg =>
        by_cases hlt : seg.segIdx < r.1
        · have hnot : (⟨u, hu⟩ : Fin ctx.n) ∉ Aset := fun hm => by
            have ha := (Finset.mem_filter.mp hm).2; unfold dirAliveNowAt at ha; rw [hphu] at ha; omega
          rw [hdu0_of_not hnot, add_zero]
          have h1 : dirScoreAt ctx ω r idx u = ctx.R := by
            unfold dirScoreAt dirScoreOf; simp only [hu, ↓reduceDIte, hphu, hlt, ↓reduceIte]
          rw [h1]; exact hsc_u1_le_R
        · by_cases heq : seg.segIdx = r.1
          · by_cases hmem : (⟨u, hu⟩ : Fin ctx.n) ∈ Aset ∧ (⟨u, hu⟩ : Fin ctx.n) ≠ s_last
            · -- `u < s_last` and `idx ∈ dirAncNow` at step `u`, so `idx` survives in `post.dirAlive'`!
              have hu_lt : u < s_last.1 := by
                have hle := hs_last_ge ⟨u, hu⟩ hmem.1
                exact lt_of_le_of_ne hle (fun h => hmem.2 (Fin.ext h))
              have halive_last : dirAliveAt ctx ω r idx s_last.1 := by
                have ha := (Finset.mem_filter.mp hs_last_mem).2
                unfold dirAliveNowAt at ha
                refine ⟨s_last.2, ?_⟩
                cases hphl : (simAt ctx ω s_last.1 s_last.2.le).phase with
                | running hsl seg_l =>
                  rw [hphl] at ha; obtain ⟨hrl, hl, hml⟩ := ha
                  set post_l := stepSegPost ctx hsl (simAt ctx ω s_last.1 s_last.2.le).hrate
                    (simAt ctx ω s_last.1 s_last.2.le).hupper (simAt ctx ω s_last.1 s_last.2.le).strat seg_l (ω s_last)
                  exact ⟨hrl, hl, post_l.hdirAncNow_sub (post_l.hinfo.symm ▸ hml)⟩
                | _ => rw [hphl] at ha; exact False.elim ha
              obtain ⟨hnot_end, hl, hmem'⟩ := dirAliveAt_back ctx ω r idx hu_lt s_last.2 hphu heq halive_last
              let post := stepSegPost ctx hu (simAt ctx ω u hu.le).hrate (simAt ctx ω u hu.le).hupper
                (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩)
              let info := evalStep ctx hu (simAt ctx ω u hu.le).strat seg
              have hmem_now : (⟨idx.1, hl⟩ : Fin seg.st0.recs.length) ∈ info.dirAncNow := post.hdirAlive'_sub hmem'
              have hmem_prev : (⟨idx.1, hl⟩ : Fin seg.st0.recs.length) ∈ seg.dirAlive := post.hdirAncNow_sub hmem_now
              have hu1_lt : u + 1 < ctx.n := lt_of_le_of_lt hu_lt s_last.2
              have hsc_u : dirScoreAt ctx ω r idx u =
                  dirAtomScoreOf (p := ctx.p) (st0 := seg.st0) seg.anc ⟨idx.1, hl⟩ := by
                unfold dirScoreAt dirScoreOf
                simp only [hu, ↓reduceDIte, hphu, heq, lt_self_iff_false, ↓reduceIte, hl, hmem_prev]
              have hsc_u1 : dirScoreAt ctx ω r idx (u + 1) =
                  dirAtomScoreOf (p := ctx.p) (st0 := seg.st0) post.anc' ⟨idx.1, hl⟩ := by
                unfold dirScoreAt; simp only [hu1_lt, ↓reduceDIte]
                rw [simAt_succ, stepSimState_eq_running ctx hu (simAt ctx ω u hu.le) (ω ⟨u, hu⟩) hphu]
                dsimp only [dirScoreOf, stepSimStateRunning, stepSimStateRunningOfPost]
                simp only [hnot_end, ↓reduceDIte]
                dsimp only [mkContSeg]
                simp only [heq, lt_self_iff_false, ↓reduceIte, hl, ↓reduceDIte]
                have hmem'' : (⟨idx.1, hl⟩ : Fin seg.st0.recs.length) ∈ post.dirAlive' := hmem'
                change (if (⟨idx.1, hl⟩ : Fin seg.st0.recs.length) ∈ post.dirAlive' then
                  dirAtomScoreOf (p := ctx.p) (st0 := seg.st0) post.anc' ⟨idx.1, hl⟩ else -5 * ctx.p.C) = _
                simp only [hmem'', ↓reduceIte]
              have hsc_step := dirAtomScoreOf_post_eq hu (simAt ctx ω u hu.le).hrate
                (simAt ctx ω u hu.le).hupper (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩) hmem'
              have hdu_le : d u ≤ -(1 / (ctx.n : ℝ)) *
                  ∑ o : Y, info.QOf (ω ⟨u, hu⟩).1 o *
                    Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt ⟨idx.1, hl⟩) o) := by
                dsimp only [d]; simp only [hu, hmem.2, ↓reduceDIte, ↓reduceIte]
                unfold dirStepLossAt; rw [hphu]; dsimp only
                by_cases h1 : seg.segIdx = r.1 ∧ ¬ seg.b0.binned.isAveragedSeg
                · simp only [h1, hl, ↓reduceDIte]
                  have hmn : (⟨idx.1, hl⟩ : Fin seg.st0.recs.length) ∈
                      (evalStep ctx hu (simAt ctx ω u hu.le).strat seg).dirAncNow := hmem_now
                  simp only [hmn, ↓reduceIte]; exact le_rfl
                · simp only [h1, ↓reduceIte]
                  have hsum : ∑ o : Y, info.QOf (ω ⟨u, hu⟩).1 o *
                      Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt ⟨idx.1, hl⟩) o) ≤ 0 :=
                    Finset.sum_nonpos (fun o _ => mul_nonpos_of_nonneg_of_nonpos
                      ((info.QOf (ω ⟨u, hu⟩).1).nonneg o)
                      ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).log_prob_le_zero _ o))
                  have hh : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
                  nlinarith
              rw [hsc_u, hsc_u1]; linarith [hsc_step, hdu_le]
            · -- Either `u = s_last` or `u ∉ Aset`: in BOTH cases `d u = 0` AND `dirScoreAt (u + 1) ≤ dirScoreAt u`!
              have hdu0 : d u = 0 := by
                dsimp only [d]; simp only [hu, ↓reduceDIte]
                split_ifs with heq_last
                · rfl
                · exact hzero_outside ⟨u, hu⟩ (fun hm => hmem ⟨hm, heq_last⟩)
              rw [hdu0, add_zero]
              by_cases hu1_lt : u + 1 < ctx.n
              · have hmono_sc : dirScoreAt ctx ω r idx (u + 1) ≤ dirScoreAt ctx ω r idx u := by
                  have hrhs_eq : dirScoreOf r idx (simAt ctx ω u hu.le) =
                      if hl : idx.1 < seg.st0.recs.length then
                        if (⟨idx.1, hl⟩ : Fin seg.st0.recs.length) ∈ seg.dirAlive then
                          dirAtomScoreOf (p := ctx.p) (st0 := seg.st0) seg.anc ⟨idx.1, hl⟩
                        else -5 * ctx.p.C
                      else -5 * ctx.p.C := by
                    unfold dirScoreOf; rw [hphu]; simp only [heq, lt_self_iff_false, ↓reduceIte]
                  unfold dirScoreAt; simp only [hu1_lt, hu, ↓reduceDIte]
                  rw [simAt_succ, stepSimState_eq_running ctx hu (simAt ctx ω u hu.le) (ω ⟨u, hu⟩) hphu]
                  by_cases hend : segShouldEnd (stepSegPost ctx hu (simAt ctx ω u hu.le).hrate
                      (simAt ctx ω u hu.le).hupper (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩))
                  · dsimp only [dirScoreOf, stepSimStateRunning, stepSimStateRunningOfPost]
                    by_cases hlast : u + 1 = ctx.n
                    · simp only [hend, hlast, ↓reduceDIte]
                      have h5 := hsc_u_ge_5C; unfold dirScoreAt at h5; simp only [hu, ↓reduceDIte] at h5; exact h5
                    · by_cases hbig : 10 * ctx.p.C ≤ (stepSegPost ctx hu (simAt ctx ω u hu.le).hrate
                          (simAt ctx ω u hu.le).hupper (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩)).endRematch.maxCost
                      · simp only [hend, hlast, hbig, ↓reduceDIte]
                        have h5 := hsc_u_ge_5C; unfold dirScoreAt at h5; simp only [hu, ↓reduceDIte] at h5; exact h5
                      · simp only [hend, hlast, hbig, ↓reduceDIte]
                        rw [mkNewSeg_segIdx]
                        have hnew_gt : ¬ seg.segIdx + 1 < r.1 ∧ ¬ seg.segIdx + 1 = r.1 := by omega
                        simp only [hnew_gt.1, hnew_gt.2, ↓reduceIte]
                        have h5 := hsc_u_ge_5C; unfold dirScoreAt at h5; simp only [hu, ↓reduceDIte] at h5; exact h5
                  · rw [hrhs_eq]
                    dsimp only [dirScoreOf, stepSimStateRunning, stepSimStateRunningOfPost]
                    simp only [hend, ↓reduceDIte]
                    dsimp only [mkContSeg]
                    change (if seg.segIdx < r.1 then ctx.R
                      else if seg.segIdx = r.1 then
                        if hl : idx.1 < seg.st0.recs.length then
                          if (⟨idx.1, hl⟩ : Fin seg.st0.recs.length) ∈
                              (stepSegPost ctx hu (simAt ctx ω u hu.le).hrate (simAt ctx ω u hu.le).hupper
                                (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩)).dirAlive' then
                            dirAtomScoreOf (p := ctx.p) (st0 := seg.st0)
                              (stepSegPost ctx hu (simAt ctx ω u hu.le).hrate (simAt ctx ω u hu.le).hupper
                                (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩)).anc' ⟨idx.1, hl⟩
                          else -5 * ctx.p.C
                        else -5 * ctx.p.C
                      else -5 * ctx.p.C) ≤ _
                    simp only [heq, lt_self_iff_false, ↓reduceIte]
                    split_ifs with hl hmem' hmem_prev
                    · exact dirAtomScoreOf_post_le hu (simAt ctx ω u hu.le).hrate (simAt ctx ω u hu.le).hupper
                        (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩) hmem'
                    · let post := stepSegPost ctx hu (simAt ctx ω u hu.le).hrate (simAt ctx ω u hu.le).hupper
                        (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩)
                      exact absurd (post.hdirAncNow_sub (post.hdirAlive'_sub hmem')) hmem_prev
                    · exact (dirAtomScoreOf_bounds (p := ctx.p) (st0 := seg.st0)
                        seg.anc (simAt ctx ω u hu.le).hupper _).1
                    · exact le_rfl
                    · exact le_rfl
                exact hmono_sc
              · have h1 : dirScoreAt ctx ω r idx (u + 1) = -5 * ctx.p.C := by
                  unfold dirScoreAt; simp only [hu1_lt, ↓reduceDIte]
                rw [h1]; exact hsc_u_ge_5C
          · have hnot : (⟨u, hu⟩ : Fin ctx.n) ∉ Aset := fun hm => by
              have ha := (Finset.mem_filter.mp hm).2; unfold dirAliveNowAt at ha; rw [hphu] at ha; exact heq ha.1
            rw [hdu0_of_not hnot, add_zero]
            have h1 : dirScoreAt ctx ω r idx u = -5 * ctx.p.C := by
              unfold dirScoreAt dirScoreOf; simp only [hu, ↓reduceDIte, hphu, hlt, heq, ↓reduceIte]
            have h2 : dirScoreAt ctx ω r idx (u + 1) = -5 * ctx.p.C := by
              unfold dirScoreAt; split_ifs with hu1
              · have hmono := simAt_completedSegs_mono ctx ω u (u + 1) (Nat.le_succ u) hu1.le
                have hcs_u : (simAt ctx ω u hu.le).completedSegs = seg.segIdx :=
                  (simAt ctx ω u hu.le).completedSegs_eq_of_running hphu
                unfold dirScoreOf
                cases hph1 : (simAt ctx ω (u + 1) hu1.le).phase with
                | running _ seg' =>
                  have hcs_u1 : (simAt ctx ω (u + 1) hu1.le).completedSegs = seg'.segIdx :=
                    (simAt ctx ω (u + 1) hu1.le).completedSegs_eq_of_running hph1
                  have hgt1 : ¬ seg'.segIdx < r.1 ∧ ¬ seg'.segIdx = r.1 := by omega
                  dsimp only; simp only [hgt1.1, hgt1.2, ↓reduceIte]
                | _ => rfl
              · rfl
            linarith
    have hch := RateChecks.Boundary.charge_intervals (dirScoreAt ctx ω r idx) d ctx.n hstep
    have hsc0 : dirScoreAt ctx ω r idx 0 ≤ ctx.R := by
      unfold dirScoreAt; split_ifs with h0
      · unfold dirScoreOf
        cases hph : (simAt ctx ω 0 h0.le).phase with
        | running _ seg =>
          dsimp only; split_ifs
          · exact le_rfl
          · exact (dirAtomScoreOf_bounds (p := ctx.p) (st0 := seg.st0)
              seg.anc (simAt ctx ω 0 h0.le).hupper _).2
          · linarith [ctx.p.C_pos, ctx.p.hR]
          · linarith [ctx.p.C_pos, ctx.p.hR]
          · linarith [ctx.p.C_pos, ctx.p.hR]
        | _ => linarith [ctx.p.C_pos, ctx.p.hR]
      · linarith [ctx.p.C_pos, ctx.p.hR]
    have hscn : dirScoreAt ctx ω r idx ctx.n = -5 * ctx.p.C := by unfold dirScoreAt; simp
    rw [hscn] at hch
    have hsum_split : ∑ s : Fin ctx.n, dirStepLossAt ctx ω r idx s =
        (∑ u ∈ Finset.range ctx.n, d u) + dirStepLossAt ctx ω r idx s_last := by
      rw [← Fin.sum_univ_eq_sum_range (fun u => d u) ctx.n,
        ← Finset.sum_erase_add Finset.univ (fun s => dirStepLossAt ctx ω r idx s) (Finset.mem_univ s_last)]
      congr 1
      rw [← Finset.sum_erase_add Finset.univ (fun s : Fin ctx.n => d s.1) (Finset.mem_univ s_last)]
      have hlast0 : d s_last.1 = 0 := by dsimp only [d]; simp [s_last.2]
      rw [hlast0, add_zero]
      apply Finset.sum_congr rfl; intro s hs
      have hne : s ≠ s_last := (Finset.mem_erase.mp hs).1
      dsimp only [d]; simp only [s.2, ↓reduceDIte, hne, ↓reduceIte]
    have hlast_le := dirStepLossAt_le_step_max ctx ω r idx s_last
    linarith [ctx.p.R_le_C]
  · have hzero : ∑ s : Fin ctx.n, dirStepLossAt ctx ω r idx s = 0 :=
      Finset.sum_eq_zero (fun s _ => hzero_outside s (by rw [Finset.not_nonempty_iff_eq_empty.mp hAne]; exact Finset.notMem_empty _))
    rw [hzero]
    have hlogm_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    have := ctx.p.C_pos; have := ctx.p.A_pos; positivity

/-- Predicate: step `s` is an ordinary-segment direct-atom pause in segment `r`. -/
def isOrdDirPauseInSeg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    (r : Fin (Nseg ctx.p)) (s : Fin ctx.n) : Prop :=
  match (simAt ctx ω s.1 s.2.le).phase with
  | .running hs_lt seg =>
      let info := evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg
      seg.segIdx = r.1 ∧ ¬ seg.b0.binned.isAveragedSeg ∧
      ∃ y : Y, ctx.p.t ^ 12 / (Fintype.card Y : ℝ) < info.QOf (ω s).1 y ∧
        ∃ u ∈ info.dirAncNow, ctx.W.prob (info.aTrue u) y = 0
  | _ => False

/-- **DG §2 per-segment direct-atom pause bound** via `RateChecks.Boundary.charge_by_departure`. -/
lemma ordinary_direct_pause_per_seg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) (r : Fin (Nseg ctx.p)) :
    (((Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPauseInSeg ctx ω r s)).card : ℝ) / (ctx.n : ℝ)) ≤
      (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) *
        (6 * ctx.p.C + (ctx.p.A + Real.log (Fintype.card Y : ℝ)) / (ctx.n : ℝ)) *
        (1 + Real.log (ctx.p.K : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  have hd_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hAt13_pos : 0 < ctx.p.A * ctx.p.t ^ 13 := mul_pos ctx.p.A_pos (pow_pos ctx.p.ht_pos 13)
  have hdrop_pos : 0 < ctx.p.A * ctx.p.t ^ 13 / (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (ctx.n : ℝ)) := by
    positivity
  -- Collect all direct-atom indices `idx : Fin K` that ever appear in `info.dirAncNow` during segment `r`.
  let everSet : Finset (Fin ctx.p.K) :=
    Finset.univ.filter (fun idx : Fin ctx.p.K => ∃ s : Fin ctx.n, dirAliveNowAt ctx ω r idx s)
  let k := everSet.card
  let eK : Fin k ≃ everSet := (Fintype.equivFinOfCardEq (Fintype.card_coe everSet)).symm
  -- Departure time of each `i : Fin k` = largest step `s.1` where `dirAliveNowAt` holds.
  let lastOf : Fin k → ℕ := fun i =>
    let S := Finset.univ.filter (fun s : Fin ctx.n => dirAliveNowAt ctx ω r (eK i).1 s)
    if h : S.Nonempty then S.sup' h Fin.val else 0
  let σ : Equiv.Perm (Fin k) := Tuple.sort lastOf
  have hmono_dep : Monotone (lastOf ∘ σ) := Tuple.monotone_sort lastOf
  let idxOf : Fin k → Fin ctx.p.K := fun i => (eK (σ i)).1
  have hidx_inj : Function.Injective idxOf := fun i₁ i₂ h =>
    σ.injective (eK.injective (Subtype.ext h))
  -- Instantiate `RateChecks.Boundary.charge_by_departure` on `ι := Fin k`, `β := Fin ctx.n`.
  let cost : Fin k → Fin ctx.n → ℝ := fun i s => dirStepLossAt ctx ω r (idxOf i) s
  let pop : Fin ctx.n → ℝ := fun s =>
    if isOrdDirPauseInSeg ctx ω r s then
      ctx.p.A * ctx.p.t ^ 13 / (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (ctx.n : ℝ))
    else 0
  let denom : Fin ctx.n → ℝ := fun s =>
    match (simAt ctx ω s.1 s.2.le).phase with
    | .running hs_lt seg =>
        max (((evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).dirAncNow.card : ℝ)) 1
    | _ => 1
  let rankFn : Fin k → ℝ := fun i => ((k - i.1 : ℕ) : ℝ)
  let T : ℝ := 6 * ctx.p.C + (ctx.p.A + Real.log (Fintype.card Y : ℝ)) / (ctx.n : ℝ)
  have hc : ∀ i s, 0 ≤ cost i s := fun i s => dirStepLossAt_nonneg ctx ω r (idxOf i) s
  have hr : ∀ i : Fin k, 0 < rankFn i := fun i => by
    dsimp [rankFn]; exact Nat.cast_pos.mpr (by have := i.2; omega)
  have hu : ∀ i : Fin k, ∑ s : Fin ctx.n, cost i s ≤ T := fun i => sum_dirStepLossAt_le ctx ω r (idxOf i)
  have hv : ∀ (i : Fin k) (s : Fin ctx.n), 0 < cost i s → rankFn i ≤ denom s := by
    intro i s hpos
    -- `0 < cost i s` forces `simAt s` to be running in segment `r` with `dirAliveNowAt r (idxOf i) s`.
    have ha_i : dirAliveNowAt ctx ω r (idxOf i) s := by
      by_contra hna
      have hz : cost i s = 0 := by
        dsimp [cost]; unfold dirStepLossAt; unfold dirAliveNowAt at hna
        cases hph : (simAt ctx ω s.1 s.2.le).phase with
        | running hs_lt seg =>
          rw [hph] at hna; dsimp only
          split_ifs with h1 hl hm
          · exact absurd ⟨h1.1, hl, hm⟩ hna
          · rfl
          · rfl
          · rfl
        | _ => rfl
      linarith
    cases hph : (simAt ctx ω s.1 s.2.le).phase with
    | finishedNormal _ _ => unfold dirAliveNowAt at ha_i; rw [hph] at ha_i; exact False.elim ha_i
    | finishedEarly _ _ _ _ => unfold dirAliveNowAt at ha_i; rw [hph] at ha_i; exact False.elim ha_i
    | running hs_lt seg =>
      have ha_i' : seg.segIdx = r.1 ∧ ∃ hl : (idxOf i).1 < seg.st0.recs.length,
          (⟨(idxOf i).1, hl⟩ : Fin seg.st0.recs.length) ∈
            (evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).dirAncNow := by
        unfold dirAliveNowAt at ha_i; rw [hph] at ha_i; exact ha_i
      -- Every `j : Fin k` with `i ≤ j` has `s.1 ≤ lastOf (σ i) ≤ lastOf (σ j)`, hence `idxOf j ∈ info.dirAncNow`!
      have hsub_ge : ∀ j : Fin k, i ≤ j →
          ∃ hl : (idxOf j).1 < seg.st0.recs.length,
            (⟨(idxOf j).1, hl⟩ : Fin seg.st0.recs.length) ∈
              (evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).dirAncNow := by
        intro j hij
        have hS_i_ne : (Finset.univ.filter (fun u : Fin ctx.n => dirAliveNowAt ctx ω r (idxOf i) u)).Nonempty :=
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_i⟩⟩
        have hs_le_li : s.1 ≤ lastOf (σ i) := by
          dsimp [lastOf]; simp only [show (eK (σ i)).1 = idxOf i from rfl, hS_i_ne, ↓reduceDIte]
          exact Finset.le_sup' Fin.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_i⟩)
        have hli_le_lj : lastOf (σ i) ≤ lastOf (σ j) := hmono_dep hij
        have hS_j_ne : (Finset.univ.filter (fun u : Fin ctx.n => dirAliveNowAt ctx ω r (idxOf j) u)).Nonempty := by
          obtain ⟨u, hu⟩ := (Finset.mem_filter.mp (eK (σ j)).2).2
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
        obtain ⟨u_max, hu_max_mem, hu_max_eq⟩ := Finset.exists_mem_eq_sup' hS_j_ne Fin.val
        have hlj_eq : lastOf (σ j) = u_max.1 := by
          dsimp [lastOf]; simp only [show (eK (σ j)).1 = idxOf j from rfl, hS_j_ne, ↓reduceDIte]
          exact hu_max_eq
        have ha_j_s := dirAliveNowAt_of_le_in_seg ctx ω r (idxOf j) (by omega : s.1 ≤ u_max.1)
          hph ha_i'.1 (Finset.mem_filter.mp hu_max_mem).2
        unfold dirAliveNowAt at ha_j_s; rw [hph] at ha_j_s
        exact ha_j_s.2
      -- Map `{j : Fin k | i ≤ j}` injectively into `info.dirAncNow`.
      let geSet : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => i.1 ≤ j.1)
      have hge_card : geSet.card = k - i.1 := by
        have hbij : geSet.card = (Finset.univ : Finset (Fin (k - i.1))).card := by
          apply Finset.card_bij (fun j hj => ⟨j.1 - i.1, by have := (Finset.mem_filter.mp hj).2; have := j.2; omega⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ hj₁ j₂ hj₂ h
            have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
          · intro m _
            refine ⟨⟨i.1 + m.1, by have := m.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      let f : Fin k → Fin seg.st0.recs.length := fun j =>
        if hl : (idxOf j).1 < seg.st0.recs.length then ⟨(idxOf j).1, hl⟩
        else ⟨0, seg.st0.len_pos⟩
      have hcard_le : geSet.card ≤ (evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).dirAncNow.card := by
        apply Finset.card_le_card_of_injOn f
        · intro j hj
          obtain ⟨hl, hmem⟩ := hsub_ge j (Finset.mem_filter.mp hj).2
          dsimp [f]; simp only [hl, ↓reduceDIte]; exact hmem
        · intro j₁ hj₁ j₂ hj₂ hfeq
          obtain ⟨hl₁, _⟩ := hsub_ge j₁ (Finset.mem_filter.mp hj₁).2
          obtain ⟨hl₂, _⟩ := hsub_ge j₂ (Finset.mem_filter.mp hj₂).2
          dsimp [f] at hfeq; simp only [hl₁, hl₂, ↓reduceDIte] at hfeq
          exact hidx_inj (Fin.ext (congrArg (Fin.val (n := seg.st0.recs.length)) hfeq))
      dsimp only [rankFn, denom]; rw [hph]
      exact (by exact_mod_cast (hge_card ▸ hcard_le) : ((k - i.1 : ℕ) : ℝ) ≤
        ((evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).dirAncNow.card : ℝ)).trans (le_max_left _ _)
  have hx : ∀ s : Fin ctx.n, pop s ≤ (∑ i : Fin k, cost i s) / denom s := by
    intro s
    by_cases hp : isOrdDirPauseInSeg ctx ω r s
    · dsimp only [pop]; simp only [hp, ↓reduceIte]
      unfold isOrdDirPauseInSeg at hp
      cases hph : (simAt ctx ω s.1 s.2.le).phase with
      | finishedNormal _ _ => rw [hph] at hp; exact False.elim hp
      | finishedEarly _ _ _ _ => rw [hph] at hp; exact False.elim hp
      | running hs_lt seg =>
        rw [hph] at hp; dsimp only at hp
        obtain ⟨hr_eq, hord, y, hQy, u₀, hu₀, hwu₀⟩ := hp
        set info := evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg
        set k₀ := info.dirAncNow.card
        have hk₀_pos : 0 < k₀ := Finset.card_pos.mpr ⟨u₀, hu₀⟩
        have hk₀_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_pos
        have hdenom_eq : denom s = (k₀ : ℝ) := by
          dsimp only [denom]; rw [hph]; exact max_eq_left hk₀_ge1
        -- Count how many `u ∈ info.dirAncNow` have `W.prob (info.aVirt u) y = 0`.
        let badSet : Finset (Fin seg.st0.recs.length) :=
          info.dirAncNow.filter (fun u => ctx.W.prob (info.aVirt u) y = 0)
        have hbad_card : (ctx.p.t / (2 * (Fintype.card X : ℝ))) * (k₀ : ℝ) ≤ (badSet.card : ℝ) := by
          have hm_eq : info.modSet = pickSmallest seg.modCount
              (Fintype.card X * Nat.floor (ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ))) info.dirAncNow := by
            change (if seg.b0.binned.isAveragedSeg then ∅ else _) = _
            simp only [hord, ↓reduceIte]; rfl
          have haV_eq : info.aVirt = balancedModInput info.modSet info.aTrue := by
            change (if seg.b0.binned.isAveragedSeg then info.aTrue else _) = _
            simp only [hord, ↓reduceIte]
            rw [hm_eq]; rfl
          by_cases hbig : 1 ≤ ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ)
          · have hfl_ge := half_le_floor_of_one_le hbig
            have hms_le_k0 : Fintype.card X * Nat.floor (ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ)) ≤ k₀ := by
              have hfl : (Nat.floor (ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ)) : ℝ) ≤
                  ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ) :=
                Nat.floor_le (by have := ctx.p.ht_pos; positivity)
              have h1 : ((Fintype.card X * Nat.floor (ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ)) : ℕ) : ℝ) ≤ (k₀ : ℝ) := by
                push_cast
                calc (Fintype.card X : ℝ) * (Nat.floor (ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ)) : ℝ)
                    ≤ (Fintype.card X : ℝ) * (ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ)) :=
                      mul_le_mul_of_nonneg_left hfl hd_pos.le
                  _ = ctx.p.t * (k₀ : ℝ) := by field_simp [hd_pos.ne']
                  _ ≤ 1 * (k₀ : ℝ) := mul_le_mul_of_nonneg_right ctx.p.t_le_one (Nat.cast_nonneg k₀)
                  _ = (k₀ : ℝ) := one_mul _
              exact_mod_cast h1
            have hms_card : info.modSet.card =
                Fintype.card X * Nat.floor (ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ)) := by
              rw [hm_eq, card_pickSmallest, min_eq_left hms_le_k0]
            have hbal := card_balancedModInput_ge info.modSet info.aTrue (info.aTrue u₀)
            rw [hms_card, Nat.mul_div_cancel_left _ Fintype.card_pos] at hbal
            have hsub_bad : info.modSet.filter (fun u => balancedModInput info.modSet info.aTrue u = info.aTrue u₀) ⊆ badSet := by
              intro u hu
              have h1 := Finset.mem_filter.mp hu
              refine Finset.mem_filter.mpr ⟨?_, ?_⟩
              · rw [hm_eq] at h1; exact pickSmallest_subset _ _ _ h1.1
              · rw [haV_eq, h1.2]; exact hwu₀
            have hcard_ge : (Nat.floor (ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ)) : ℝ) ≤ (badSet.card : ℝ) := by
              exact_mod_cast (hbal.trans (Finset.card_le_card hsub_bad))
            linarith [show ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ) / 2 =
              (ctx.p.t / (2 * (Fintype.card X : ℝ))) * (k₀ : ℝ) by ring]
          · push Not at hbig
            have hfl0 : Nat.floor (ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ)) = 0 :=
              Nat.floor_eq_zero.mpr hbig
            have hms_empty : info.modSet = ∅ := by
              rw [hm_eq, hfl0, mul_zero]; rfl
            have hu₀_bad : u₀ ∈ badSet := by
              refine Finset.mem_filter.mpr ⟨hu₀, ?_⟩
              rw [haV_eq, hms_empty]; unfold balancedModInput; simp [hwu₀]
            have h1_le : (1 : ℝ) ≤ (badSet.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨u₀, hu₀_bad⟩)
            have hlt_half : (ctx.p.t / (2 * (Fintype.card X : ℝ))) * (k₀ : ℝ) < 1 / 2 := by
              linarith [show (ctx.p.t / (2 * (Fintype.card X : ℝ))) * (k₀ : ℝ) =
                (ctx.p.t * (k₀ : ℝ) / (Fintype.card X : ℝ)) / 2 by ring]
            linarith
        -- Every `u ∈ badSet` corresponds to a distinct `i : Fin k` with `cost i s ≥ A * t^12 / (m * n)`!
        let badIdx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k =>
          ∃ hl : (idxOf i).1 < seg.st0.recs.length, (⟨(idxOf i).1, hl⟩ : Fin seg.st0.recs.length) ∈ badSet)
        have hbadIdx_card : badSet.card ≤ badIdx.card := by
          have hk_pos : 0 < k := by
            have hu₀_ev : (⟨u₀.1, lt_of_lt_of_le u₀.2 seg.st0.len_le⟩ : Fin ctx.p.K) ∈ everSet :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, by unfold dirAliveNowAt; rw [hph]; exact ⟨hr_eq, u₀.2, hu₀⟩⟩
            exact Finset.card_pos.mpr ⟨_, hu₀_ev⟩
          let g : Fin seg.st0.recs.length → Fin k := fun u =>
            let idx : Fin ctx.p.K := ⟨u.1, lt_of_lt_of_le u.2 seg.st0.len_le⟩
            if hm : idx ∈ everSet then σ.symm (eK.symm ⟨idx, hm⟩) else ⟨0, hk_pos⟩
          apply Finset.card_le_card_of_injOn g
          · intro u hu
            have hu_now : u ∈ info.dirAncNow := (Finset.mem_filter.mp hu).1
            let idx : Fin ctx.p.K := ⟨u.1, lt_of_lt_of_le u.2 seg.st0.len_le⟩
            have hmem_ev : idx ∈ everSet :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, by unfold dirAliveNowAt; rw [hph]; exact ⟨hr_eq, u.2, hu_now⟩⟩
            have hidx_eq : idxOf (g u) = idx := by
              change idxOf (if hm : idx ∈ everSet then σ.symm (eK.symm ⟨idx, hm⟩) else ⟨0, hk_pos⟩) = idx
              simp only [hmem_ev, ↓reduceDIte]
              dsimp only [idxOf]
              simp only [Equiv.apply_symm_apply]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hl : (idxOf (g u)).1 < seg.st0.recs.length := by rw [hidx_eq]; exact u.2
            refine ⟨hl, ?_⟩
            have hfin : (⟨(idxOf (g u)).1, hl⟩ : Fin seg.st0.recs.length) = u :=
              Fin.ext (congrArg (Fin.val (n := ctx.p.K)) hidx_eq)
            rwa [hfin]
          · intro u₁ hu₁ u₂ hu₂ hgeq
            have h1 : (⟨u₁.1, lt_of_lt_of_le u₁.2 seg.st0.len_le⟩ : Fin ctx.p.K) ∈ everSet :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, by unfold dirAliveNowAt; rw [hph]; exact ⟨hr_eq, u₁.2, (Finset.mem_filter.mp hu₁).1⟩⟩
            have h2 : (⟨u₂.1, lt_of_lt_of_le u₂.2 seg.st0.len_le⟩ : Fin ctx.p.K) ∈ everSet :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, by unfold dirAliveNowAt; rw [hph]; exact ⟨hr_eq, u₂.2, (Finset.mem_filter.mp hu₂).1⟩⟩
            have h3 := congrArg idxOf hgeq
            dsimp only [g, idxOf] at h3; simp only [h1, h2, ↓reduceDIte, Equiv.apply_symm_apply] at h3
            exact Fin.ext (congrArg (Fin.val (n := ctx.p.K)) h3)
        have hsum_ge : (badSet.card : ℝ) * (ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ))) ≤
            ∑ i : Fin k, cost i s := by
          calc (badSet.card : ℝ) * (ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ)))
              ≤ (badIdx.card : ℝ) * (ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hbadIdx_card) (by have := ctx.p.A_pos; have := ctx.p.ht_pos; positivity)
            _ = ∑ _i ∈ badIdx, (ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ))) := by simp
            _ ≤ ∑ i ∈ badIdx, cost i s := by
                apply Finset.sum_le_sum; intro i hi
                obtain ⟨hl, hmb⟩ := (Finset.mem_filter.mp hi).2
                have hm_now : (⟨(idxOf i).1, hl⟩ : Fin seg.st0.recs.length) ∈
                    (evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).dirAncNow := (Finset.mem_filter.mp hmb).1
                have hw0 : ctx.W.prob (info.aVirt ⟨(idxOf i).1, hl⟩) y = 0 := (Finset.mem_filter.mp hmb).2
                have hpen := smooth_log_sum_le_neg_A_of_zero ctx.p (info.QOf (ω s).1) hQy hw0
                dsimp only [cost]; unfold dirStepLossAt; rw [hph]; dsimp only
                simp only [hr_eq, hord, not_false_eq_true, and_self, ↓reduceIte, hl, ↓reduceDIte, hm_now]
                have hh : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
                have hmul := mul_le_mul_of_nonneg_left hpen hh
                linarith [show -(1 / (ctx.n : ℝ)) * -(ctx.p.A * ctx.p.t ^ 12 / (Fintype.card Y : ℝ)) =
                  ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ)) by ring]
            _ ≤ ∑ i : Fin k, cost i s :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hc i s)
        rw [hdenom_eq, le_div_iff₀ (by linarith : (0 : ℝ) < (k₀ : ℝ))]
        have hmul := mul_le_mul_of_nonneg_right hbad_card
          (show 0 ≤ ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ)) by
            have := ctx.p.A_pos; have := ctx.p.ht_pos; positivity)
        have halg : (ctx.p.t / (2 * (Fintype.card X : ℝ))) * (k₀ : ℝ) *
            (ctx.p.A * ctx.p.t ^ 12 / ((Fintype.card Y : ℝ) * (ctx.n : ℝ))) =
            ctx.p.A * ctx.p.t ^ 13 / (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (ctx.n : ℝ)) * (k₀ : ℝ) := by
          ring
        linarith
    · dsimp only [pop]; simp only [hp, ↓reduceIte]
      have hden_pos : 0 < denom s := by
        dsimp only [denom]
        cases (simAt ctx ω s.1 s.2.le).phase with
        | running _ _ => exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        | _ => exact zero_lt_one
      exact div_nonneg (Finset.sum_nonneg (fun i _ => hc i s)) hden_pos.le
  -- Apply `RateChecks.Boundary.charge_by_departure`!
  have hcbd := RateChecks.Boundary.charge_by_departure cost pop denom rankFn hc hr hu hv hx
  have hlhs : ∑ s : Fin ctx.n, pop s =
      ((Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPauseInSeg ctx ω r s)).card : ℝ) *
        (ctx.p.A * ctx.p.t ^ 13 / (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (ctx.n : ℝ))) := by
    dsimp only [pop]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hrhs : ∑ i : Fin k, T / rankFn i ≤ T * (1 + Real.log (ctx.p.K : ℝ)) := by
    have hT_nn : 0 ≤ T := by
      have hlogm_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
      have := ctx.p.C_pos; have := ctx.p.A_pos; positivity
    have hrev : ∑ i : Fin k, T / rankFn i = T * ∑ r ∈ Finset.range k, (1 : ℝ) / ((r : ℝ) + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun r => (1 : ℝ) / ((r : ℝ) + 1)) k, Finset.mul_sum]
      rw [← Equiv.sum_comp Fin.revPerm]
      apply Finset.sum_congr rfl; intro i _
      dsimp only [rankFn]
      rw [Fin.revPerm_apply, Fin.val_rev]
      have hsub : ((k - (k - (i.1 + 1)) : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by
        have := i.2; have hnat : k - (k - (i.1 + 1)) = i.1 + 1 := by omega
        rw [hnat, Nat.cast_add, Nat.cast_one]
      rw [hsub]; ring
    rw [hrev]
    have hharm := harmonic_sum_le k
    have hk_le_K : max k 1 ≤ ctx.p.K := by
      have hk1 : k ≤ ctx.p.K := by
        calc everSet.card ≤ (Finset.univ : Finset (Fin ctx.p.K)).card := Finset.card_le_univ _
          _ = ctx.p.K := by rw [Finset.card_univ, Fintype.card_fin]
      have hK1 := ctx.p.K_pos
      omega
    have hlog_le : Real.log ((max k 1 : ℕ) : ℝ) ≤ Real.log (ctx.p.K : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < max k 1 by omega)) (by exact_mod_cast hk_le_K)
    exact mul_le_mul_of_nonneg_left (by linarith) hT_nn
  rw [hlhs] at hcbd
  have hcomb : ((Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPauseInSeg ctx ω r s)).card : ℝ) *
      (ctx.p.A * ctx.p.t ^ 13 / (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (ctx.n : ℝ))) ≤
      T * (1 + Real.log (ctx.p.K : ℝ)) := hcbd.trans hrhs
  have hmul := mul_le_mul_of_nonneg_left hcomb
    (show 0 ≤ 2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13) by positivity)
  have halg : (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) *
      (((Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPauseInSeg ctx ω r s)).card : ℝ) *
        (ctx.p.A * ctx.p.t ^ 13 / (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (ctx.n : ℝ)))) =
      ((Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPauseInSeg ctx ω r s)).card : ℝ) / (ctx.n : ℝ) := by
    field_simp [hd_pos.ne', hm_pos.ne', hn_pos.ne', ctx.p.A_pos.ne', ctx.p.ht_pos.ne']
  rw [halg] at hmul
  linarith [show (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) *
      (T * (1 + Real.log (ctx.p.K : ℝ))) =
      (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) * T *
        (1 + Real.log (ctx.p.K : ℝ)) by ring]

/-- Predicate: step `s` is an ordinary-segment direct-atom pause in some segment. -/
def isOrdDirPause {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) (s : Fin ctx.n) : Prop :=
  ∃ r : Fin (Nseg ctx.p), isOrdDirPauseInSeg ctx ω r s

/-- **DG §2 total ordinary direct-atom pause budget**:
    `# {s | isOrdDirPause s} / n ≤ C^2 * t + O(1/n)`. -/
theorem ordinary_direct_pause_bound {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    (((Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPause ctx ω s)).card : ℝ) / (ctx.n : ℝ)) ≤
      ctx.p.C ^ 2 * ctx.p.t +
      (Nseg ctx.p : ℝ) *
        (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) *
        ((ctx.p.A + Real.log (Fintype.card Y : ℝ)) / (ctx.n : ℝ)) *
        (1 + Real.log (ctx.p.K : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  have hsub : Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPause ctx ω s) ⊆
      Finset.univ.biUnion (fun r : Fin (Nseg ctx.p) =>
        Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPauseInSeg ctx ω r s)) := by
    intro s hs
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hr⟩⟩
  have hcard : ((Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPause ctx ω s)).card : ℝ) / (ctx.n : ℝ) ≤
      ∑ r : Fin (Nseg ctx.p),
        (((Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPauseInSeg ctx ω r s)).card : ℝ) / (ctx.n : ℝ)) := by
    have hnat : (Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPause ctx ω s)).card ≤
        ∑ r : Fin (Nseg ctx.p),
          (Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPauseInSeg ctx ω r s)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hR : ((Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPause ctx ω s)).card : ℝ) ≤
        ∑ r : Fin (Nseg ctx.p),
          ((Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPauseInSeg ctx ω r s)).card : ℝ) := by
      exact_mod_cast hnat
    simpa only [Finset.sum_div] using div_le_div_of_nonneg_right hR hn_pos.le
  have hper : ∑ r : Fin (Nseg ctx.p),
        (((Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPauseInSeg ctx ω r s)).card : ℝ) / (ctx.n : ℝ)) ≤
      (Nseg ctx.p : ℝ) *
        (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) *
        (6 * ctx.p.C + (ctx.p.A + Real.log (Fintype.card Y : ℝ)) / (ctx.n : ℝ)) *
        (1 + Real.log (ctx.p.K : ℝ)) := by
    calc _ ≤ ∑ _r : Fin (Nseg ctx.p),
              (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) *
                (6 * ctx.p.C + (ctx.p.A + Real.log (Fintype.card Y : ℝ)) / (ctx.n : ℝ)) *
                (1 + Real.log (ctx.p.K : ℝ)) :=
            Finset.sum_le_sum (fun r _ => ordinary_direct_pause_per_seg ctx ω r)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- Bound the main term using `K ≤ A^20`, `1 + 20 ln A ≤ 21 √A`, and `√A ≥ t^{-120}`.
  have ht := ctx.p.ht_pos
  have hA := ctx.p.A_pos
  have hC := ctx.p.C_pos
  have hlogK_le : 1 + Real.log (ctx.p.K : ℝ) ≤ 21 * Real.sqrt ctx.p.A := by
    have hKpos : (0 : ℝ) < (ctx.p.K : ℝ) := by exact_mod_cast ctx.p.K_pos
    have hlog1 : Real.log (ctx.p.K : ℝ) ≤ 20 * Real.log ctx.p.A := by
      have h := Real.log_le_log hKpos ctx.p.hK_le
      rwa [Real.log_pow] at h
    have h21 := one_add_twenty_log_le_sqrt ctx.p.A_ge_10000
    linarith
  have hsqrtA_ge : 1 / ctx.p.t ^ 120 ≤ Real.sqrt ctx.p.A := by
    have hsq : (1 / ctx.p.t ^ 120) ^ 2 = 1 / ctx.p.t ^ 240 := by field_simp [ht.ne']
    rw [← Real.sqrt_sq (show 0 ≤ 1 / ctx.p.t ^ 120 by positivity), hsq]
    exact Real.sqrt_le_sqrt ctx.p.hA_ge
  have hmain : (Nseg ctx.p : ℝ) *
      (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) *
      (6 * ctx.p.C) * (1 + Real.log (ctx.p.K : ℝ)) ≤ ctx.p.C ^ 2 * ctx.p.t := by
    have hN : (Nseg ctx.p : ℝ) ≤ 4 / ctx.p.t ^ 60 := Nseg_cast_le_Nstar ctx.p
    have hdC := ctx.p.d_le_C
    have hmC := ctx.p.m_le_C
    have hlogK_nn : 0 ≤ 1 + Real.log (ctx.p.K : ℝ) := by
      have h1 : (1 : ℝ) ≤ (ctx.p.K : ℝ) := by exact_mod_cast ctx.p.K_pos
      linarith [Real.log_nonneg h1]
    have hsqrt_pos : 0 < Real.sqrt ctx.p.A := Real.sqrt_pos.mpr hA
    have h1 : (Nseg ctx.p : ℝ) *
        (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) *
        (6 * ctx.p.C) * (1 + Real.log (ctx.p.K : ℝ)) ≤
        (4 / ctx.p.t ^ 60) * (2 * ctx.p.C ^ 2 / (ctx.p.A * ctx.p.t ^ 13)) * (6 * ctx.p.C) * (21 * Real.sqrt ctx.p.A) := by
      have hdm : 2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ 2 * ctx.p.C ^ 2 := by
        have h1' : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ ctx.p.C * ctx.p.C :=
          mul_le_mul hdC hmC (Nat.cast_nonneg _) hC.le
        linarith [show ctx.p.C * ctx.p.C = ctx.p.C ^ 2 by ring]
      have h2 := div_le_div_of_nonneg_right hdm (show 0 ≤ ctx.p.A * ctx.p.t ^ 13 by positivity)
      have h3 := mul_le_mul hN h2 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 6 * ctx.p.C by positivity)
      exact mul_le_mul h4 hlogK_le hlogK_nn (by positivity)
    have h2 : (4 / ctx.p.t ^ 60) * (2 * ctx.p.C ^ 2 / (ctx.p.A * ctx.p.t ^ 13)) *
        (6 * ctx.p.C) * (21 * Real.sqrt ctx.p.A) =
        1008 * ctx.p.C ^ 3 / (Real.sqrt ctx.p.A * ctx.p.t ^ 73) := by
      have hsq : Real.sqrt ctx.p.A * Real.sqrt ctx.p.A = ctx.p.A := Real.mul_self_sqrt hA.le
      have hcancel : Real.sqrt ctx.p.A / ctx.p.A = 1 / Real.sqrt ctx.p.A := by
        rw [div_eq_div_iff hA.ne' hsqrt_pos.ne', one_mul, hsq]
      calc (4 / ctx.p.t ^ 60) * (2 * ctx.p.C ^ 2 / (ctx.p.A * ctx.p.t ^ 13)) *
              (6 * ctx.p.C) * (21 * Real.sqrt ctx.p.A)
          = (1008 * ctx.p.C ^ 3 / ctx.p.t ^ 73) * (Real.sqrt ctx.p.A / ctx.p.A) := by
            field_simp [ht.ne', hA.ne']; norm_num
        _ = (1008 * ctx.p.C ^ 3 / ctx.p.t ^ 73) * (1 / Real.sqrt ctx.p.A) := by rw [hcancel]
        _ = 1008 * ctx.p.C ^ 3 / (Real.sqrt ctx.p.A * ctx.p.t ^ 73) := by
            field_simp [ht.ne', hsqrt_pos.ne']
    rw [h2] at h1
    have h3 : 1008 * ctx.p.C ^ 3 / (Real.sqrt ctx.p.A * ctx.p.t ^ 73) ≤ 1008 * ctx.p.C ^ 3 * ctx.p.t ^ 47 := by
      have hden : 1 / ctx.p.t ^ 47 ≤ Real.sqrt ctx.p.A * ctx.p.t ^ 73 := by
        have hmul := mul_le_mul_of_nonneg_right hsqrtA_ge (pow_nonneg ht.le 73)
        have hsimp : 1 / ctx.p.t ^ 120 * ctx.p.t ^ 73 = 1 / ctx.p.t ^ 47 := by field_simp [ht.ne']
        linarith
      calc 1008 * ctx.p.C ^ 3 / (Real.sqrt ctx.p.A * ctx.p.t ^ 73)
          ≤ 1008 * ctx.p.C ^ 3 / (1 / ctx.p.t ^ 47) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 1008 * ctx.p.C ^ 3 * ctx.p.t ^ 47 := by field_simp [ht.ne']
    have h4 : 1008 * ctx.p.C ^ 3 * ctx.p.t ^ 47 =
        (1008 * (ctx.p.C * ctx.p.t) * ctx.p.t ^ 45) * (ctx.p.C ^ 2 * ctx.p.t) := by ring
    rw [h4] at h3
    have ht45 : ctx.p.t ^ 45 ≤ (1 / 100 : ℝ) ^ 2 := by
      have h1' : ctx.p.t ^ 45 ≤ ctx.p.t ^ 2 := ctx.p.pow_le_pow_of_ge (by omega)
      exact h1'.trans (pow_le_pow_left₀ ht.le ctx.p.t_le_inv_100 2)
    have hcoeff : 1008 * (ctx.p.C * ctx.p.t) * ctx.p.t ^ 45 ≤ 1 := by
      have h1' : 1008 * (ctx.p.C * ctx.p.t) * ctx.p.t ^ 45 ≤ 1008 * 1 * (1 / 100 : ℝ) ^ 2 := by
        have hCt := ctx.p.C_mul_t_le_one
        have hct_nn : 0 ≤ ctx.p.C * ctx.p.t := by positivity
        nlinarith [pow_nonneg ht.le 45]
      norm_num at h1'; linarith
    have h5 : (1008 * (ctx.p.C * ctx.p.t) * ctx.p.t ^ 45) * (ctx.p.C ^ 2 * ctx.p.t) ≤ ctx.p.C ^ 2 * ctx.p.t := by
      nlinarith [show 0 ≤ ctx.p.C ^ 2 * ctx.p.t by positivity]
    exact (h1.trans h3).trans h5
  have hsplit : (Nseg ctx.p : ℝ) *
      (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) *
      (6 * ctx.p.C + (ctx.p.A + Real.log (Fintype.card Y : ℝ)) / (ctx.n : ℝ)) *
      (1 + Real.log (ctx.p.K : ℝ)) =
      (Nseg ctx.p : ℝ) *
        (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) *
        (6 * ctx.p.C) * (1 + Real.log (ctx.p.K : ℝ)) +
      (Nseg ctx.p : ℝ) *
        (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (ctx.p.A * ctx.p.t ^ 13)) *
        ((ctx.p.A + Real.log (Fintype.card Y : ℝ)) / (ctx.n : ℝ)) *
        (1 + Real.log (ctx.p.K : ℝ)) := by ring
  linarith

/-! ### 5. DG §3: Averaged Segment Global `globalZStar` Charging (RT-5) -/

/-- **DG §3 line 65**: On any non-common column `y ∉ commonCols W`, a `t`-uniformly mixed input
    satisfies `ell (W^A) (mixUnifDist π t) P0 y ≤ -P0 * t / (2 * d)`. -/
lemma ell_smooth_mixUnif_nonCommon_le {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (π : Simplex X) {y : Y}
    (hy : y ∉ commonCols W) :
    TrackA.ell (W.smooth p.A p.A_nonneg) (mixUnifDist π p.ht_pos.le p.t_le_one) p.P0 y ≤
      -(p.P0 * p.t / (2 * (Fintype.card X : ℝ))) := by
  have hd_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm_ge1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := p.cardY_ge_one
  have hpos_sm := W.smooth_isStrictlyPositive p.A p.A_nonneg
  have hP0_pos := p.P0_pos
  -- Extract `a_bad : X` with `W.prob a_bad y = 0`.
  rw [mem_commonCols_iff] at hy; push Not at hy
  obtain ⟨a_bad, hbad⟩ := hy
  have hw_bad : W.prob a_bad y = 0 := le_antisymm hbad (W.nonneg a_bad y)
  -- On `a_bad`, `(W^A)(y | a_bad)^{1/P0} ≤ 1/2`.
  have hpow_bad : ((W.smooth p.A p.A_nonneg).prob a_bad y) ^ (1 / p.P0) ≤ 1 / 2 := by
    have hp_le : (W.smooth p.A p.A_nonneg).prob a_bad y ≤ Real.exp (-p.A) := by
      dsimp [DMC.smooth]; rw [hw_bad, mul_zero, zero_add]
      exact div_le_self (Real.exp_pos _).le hm_ge1
    have h1 := Real.rpow_le_rpow (hpos_sm a_bad y).le hp_le (one_div_nonneg.mpr hP0_pos.le)
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h1
    have h2 : Real.exp (-p.A * (1 / p.P0)) ≤ 1 / 2 := by
      have hlog2 := p.log_two_le_A_div_P0
      have h3 : Real.exp (-p.A * (1 / p.P0)) ≤ Real.exp (-Real.log 2) :=
        Real.exp_le_exp.mpr (by rw [neg_mul, mul_one_div]; linarith)
      rw [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at h3
      exact h3
    exact h1.trans h2
  -- Bound the weighted sum `Z ≤ 1 - t / (2 * d)`.
  let πm := mixUnifDist π p.ht_pos.le p.t_le_one
  have hπm_bad : p.t / (Fintype.card X : ℝ) ≤ πm a_bad := by
    dsimp [πm, mixUnifDist]
    have h1t : 0 ≤ (1 - p.t) * π a_bad := mul_nonneg (sub_nonneg.mpr p.t_le_one) (π.nonneg a_bad)
    linarith
  have hZ_pos : 0 < ∑ a : X, πm a * ((W.smooth p.A p.A_nonneg).prob a y) ^ (1 / p.P0) := by
    obtain ⟨a₀, ha₀⟩ := TrackA.simplex_exists_pos πm
    exact lt_of_lt_of_le (mul_pos ha₀ (Real.rpow_pos_of_pos (hpos_sm a₀ y) _))
      (Finset.single_le_sum (fun a _ => mul_nonneg (πm.nonneg a) (Real.rpow_nonneg (hpos_sm a y).le _))
        (Finset.mem_univ a₀))
  have hZ_le : ∑ a : X, πm a * ((W.smooth p.A p.A_nonneg).prob a y) ^ (1 / p.P0) ≤
      1 - p.t / (2 * (Fintype.card X : ℝ)) := by
    have hrew : 1 - ∑ a : X, πm a * ((W.smooth p.A p.A_nonneg).prob a y) ^ (1 / p.P0) =
        ∑ a : X, πm a * (1 - ((W.smooth p.A p.A_nonneg).prob a y) ^ (1 / p.P0)) := by
      have h1 : ∀ a : X, πm a * (1 - ((W.smooth p.A p.A_nonneg).prob a y) ^ (1 / p.P0)) =
          πm a - πm a * ((W.smooth p.A p.A_nonneg).prob a y) ^ (1 / p.P0) := fun a => by ring
      simp_rw [h1, Finset.sum_sub_distrib, πm.sum_eq_one]
    have hterm_nn : ∀ a : X, 0 ≤ πm a * (1 - ((W.smooth p.A p.A_nonneg).prob a y) ^ (1 / p.P0)) := fun a =>
      mul_nonneg (πm.nonneg a) (sub_nonneg.mpr (Real.rpow_le_one (hpos_sm a y).le
        ((W.smooth p.A p.A_nonneg).prob_le_one a y) (one_div_nonneg.mpr hP0_pos.le)))
    have hsingle := Finset.single_le_sum (fun a _ => hterm_nn a) (Finset.mem_univ a_bad)
    have hbad_ge : p.t / (2 * (Fintype.card X : ℝ)) ≤
        πm a_bad * (1 - ((W.smooth p.A p.A_nonneg).prob a_bad y) ^ (1 / p.P0)) := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - ((W.smooth p.A p.A_nonneg).prob a_bad y) ^ (1 / p.P0) := by linarith
      have h2 := mul_le_mul hπm_bad h1 (by norm_num) (πm.nonneg a_bad)
      linarith [show p.t / (Fintype.card X : ℝ) * (1 / 2) = p.t / (2 * (Fintype.card X : ℝ)) by ring]
    linarith
  have hlog : Real.log (∑ a : X, πm a * ((W.smooth p.A p.A_nonneg).prob a y) ^ (1 / p.P0)) ≤
      -(p.t / (2 * (Fintype.card X : ℝ))) := by
    have h1 := Real.log_le_sub_one_of_pos hZ_pos
    linarith
  unfold TrackA.ell
  have hmul := mul_le_mul_of_nonneg_left hlog hP0_pos.le
  linarith [show p.P0 * -(p.t / (2 * (Fintype.card X : ℝ))) = -(p.P0 * p.t / (2 * (Fintype.card X : ℝ))) by ring]

/-- **DG Eq. (3)**: When `Q((commonCols W)ᶜ) > t^2`, `f_price (W^A) (mixUnifDist π t) Q P0 ≤ -1 / (2 * d * t)`. -/
lemma f_price_smooth_mixUnif_avg_pause_le {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (π : Simplex X) (Q : Simplex Y)
    (hQ : p.t ^ 2 < ∑ y ∈ (commonCols W)ᶜ, Q y) :
    TrackA.f_price (W.smooth p.A p.A_nonneg) (mixUnifDist π p.ht_pos.le p.t_le_one) Q p.P0 ≤
      -(1 / (2 * (Fintype.card X : ℝ) * p.t)) := by
  have hd_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos_sm := W.smooth_isStrictlyPositive p.A p.A_nonneg
  have hP0_pos := p.P0_pos
  have ht := p.ht_pos
  unfold TrackA.f_price
  rw [← Finset.sum_add_sum_compl (commonCols W)]
  have hcom_np : ∑ y ∈ commonCols W,
      Q y * TrackA.ell (W.smooth p.A p.A_nonneg) (mixUnifDist π p.ht_pos.le p.t_le_one) p.P0 y ≤ 0 :=
    Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y)
      (TrackA.ell_bounds (W.smooth p.A p.A_nonneg) hpos_sm _ hP0_pos y).2)
  have hbad_le : ∑ y ∈ (commonCols W)ᶜ,
      Q y * TrackA.ell (W.smooth p.A p.A_nonneg) (mixUnifDist π p.ht_pos.le p.t_le_one) p.P0 y ≤
      -(1 / (2 * (Fintype.card X : ℝ) * p.t)) := by
    calc ∑ y ∈ (commonCols W)ᶜ,
          Q y * TrackA.ell (W.smooth p.A p.A_nonneg) (mixUnifDist π p.ht_pos.le p.t_le_one) p.P0 y
        ≤ ∑ y ∈ (commonCols W)ᶜ, Q y * (-(p.P0 * p.t / (2 * (Fintype.card X : ℝ)))) :=
          Finset.sum_le_sum (fun y hy => mul_le_mul_of_nonneg_left
            (ell_smooth_mixUnif_nonCommon_le p π (Finset.mem_compl.mp hy)) (Q.nonneg y))
      _ = (∑ y ∈ (commonCols W)ᶜ, Q y) * (-(p.P0 * p.t / (2 * (Fintype.card X : ℝ)))) := by
          rw [← Finset.sum_mul]
      _ ≤ p.t ^ 2 * (-(p.P0 * p.t / (2 * (Fintype.card X : ℝ)))) := by
          have hc : 0 < p.P0 * p.t / (2 * (Fintype.card X : ℝ)) := by positivity
          nlinarith
      _ = -(1 / (2 * (Fintype.card X : ℝ) * p.t)) := by
          unfold TrackBParams.P0; field_simp [hd_pos.ne', ht.ne']
  linarith

/-- Global `Z_*` potential along coupled trajectory `ω` at step `0 ≤ s ≤ ctx.n`. -/
noncomputable def ZstarAt {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) (s : ℕ) : ℝ :=
  if h : s ≤ ctx.n then
    globalZStar ctx.p.C ctx.p.P0 ctx.p.t (simAt ctx ω s h).st
  else -5 * ctx.p.C

lemma ZstarAt_mono_step {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) {s : ℕ} (hs : s < ctx.n) :
    ZstarAt ctx ω (s + 1) ≤ ZstarAt ctx ω s := by
  have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
  have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
  have hs1 : s + 1 ≤ ctx.n := hs
  unfold ZstarAt
  simp only [hs1, hs.le, ↓reduceDIte]
  rw [simAt_succ]
  cases hph : (simAt ctx ω s hs.le).phase with
  | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hs hs_eq)
  | finishedEarly _ _ _ _ =>
    rw [stepSimState_eq_early ctx hs (simAt ctx ω s hs.le) (ω ⟨s, hs⟩) hph]
    exact (globalZStar_update_le hpos_sm ctx.p.P0_pos.le hh_nn _).trans (globalZStar_reorg_le _ _ _ _)
  | running _ seg =>
    rw [stepSimState_eq_running ctx hs (simAt ctx ω s hs.le) (ω ⟨s, hs⟩) hph]
    dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]
    rw [(stepSegPost ctx hs (simAt ctx ω s hs.le).hrate (simAt ctx ω s hs.le).hupper
      (simAt ctx ω s hs.le).strat seg (ω ⟨s, hs⟩)).hst']
    exact (globalZStar_update_le hpos_sm ctx.p.P0_pos.le hh_nn _).trans (globalZStar_reorg_le _ _ _ _)

/-- **DG §3 + RT-5**: At any non-boundary averaged-segment pause step `s`, `globalZStar` drops by
    at least `1 / (2 * d * t * n)` via `RateChecks.Boundary.{target_in_band, capped_drop}`! -/
lemma globalZStar_drop_of_avg_nonBoundary_pause {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ ctx.R)
    (hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ ctx.R)
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y)
    (havg : seg.b0.binned.isAveragedSeg)
    (hnot_end : ¬ segShouldEnd (stepSegPost ctx hs_lt hrate hupper strat seg e))
    (hQ : ctx.p.t ^ 2 < ∑ y ∈ (commonCols ctx.W)ᶜ, (evalStep ctx hs_lt strat seg).QOf e.1 y) :
    globalZStar ctx.p.C ctx.p.P0 ctx.p.t (stepSegPost ctx hs_lt hrate hupper strat seg e).st' +
        1 / (2 * (Fintype.card X : ℝ) * ctx.p.t * (ctx.n : ℝ)) ≤
      globalZStar ctx.p.C ctx.p.P0 ctx.p.t st := by
  let post := stepSegPost ctx hs_lt hrate hupper strat seg e
  have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
  have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
  have hne0 : (activeCloudIndices ctx.p.C seg.st0).Nonempty := (seg.havg_peak_ok havg).1
  have hne' : (activeCloudIndices ctx.p.C post.st').Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun hem => hnot_end (Or.inr (Or.inr ⟨havg, Or.inl hem⟩)))
  have hpeak_ge : peakCloudScore ctx.p.C seg.st0 hne0 - ctx.p.t / 4 ≤ peakCloudScore ctx.p.C post.st' hne' := by
    by_contra hlt; push Not at hlt
    exact hnot_end (Or.inr (Or.inr ⟨havg, Or.inr ⟨hne0, hne', hlt⟩⟩))
  obtain ⟨i_pk, hi_pk_mem, hi_pk_eq⟩ := Finset.exists_mem_eq_sup' hne'
    (fun i : Fin post.st'.recs.length => (post.st'.recs[i]).score)
  have hpk_le_cap : (post.st'.recs[i_pk]).score ≤
      cappedCloudVal ctx.p.P0 ctx.p.t (post.st'.recs[i_pk]).score (post.st'.recs[i_pk]).rate := by
    unfold cappedCloudVal
    have hr_nn : 0 ≤ (post.st'.recs[i_pk]).rate := by
      cases hg : post.st'.recs[i_pk] with
      | cloud x s => exact post.st'.rate_nonneg x s (hg ▸ List.getElem_mem _)
      | atom _ => exact le_rfl
    have hmin_nn : 0 ≤ min (ctx.p.P0 * (post.st'.recs[i_pk]).rate) (ctx.p.t / 4) :=
      le_min (mul_nonneg ctx.p.P0_pos.le hr_nn) (by linarith [ctx.p.ht_pos])
    linarith
  have hZ'_eq_sup : globalZStar ctx.p.C ctx.p.P0 ctx.p.t post.st' =
      (activeCloudIndices ctx.p.C post.st').sup' hne'
        (fun i => cappedCloudVal ctx.p.P0 ctx.p.t (post.st'.recs[i]).score (post.st'.recs[i]).rate) := by
    unfold globalZStar
    have hne_eq : ((TrackA.cloudIndices post.st').filter (fun i => -5 * ctx.p.C ≤ (post.st'.recs[i]).score)) =
        activeCloudIndices ctx.p.C post.st' := rfl
    simp only [hne_eq, hne', ↓reduceDIte]
    apply max_eq_right
    have hact_pk : -5 * ctx.p.C ≤ (post.st'.recs[i_pk]).score := (Finset.mem_filter.mp hi_pk_mem).2
    exact (hact_pk.trans hpk_le_cap).trans
      (Finset.le_sup' (fun i => cappedCloudVal ctx.p.P0 ctx.p.t (post.st'.recs[i]).score (post.st'.recs[i]).rate) hi_pk_mem)
  obtain ⟨istar, histar_mem, histar_eq⟩ := Finset.exists_mem_eq_sup' hne'
    (fun i : Fin post.st'.recs.length => cappedCloudVal ctx.p.P0 ctx.p.t (post.st'.recs[i]).score (post.st'.recs[i]).rate)
  have hZ'_ge_M : peakCloudScore ctx.p.C seg.st0 hne0 - ctx.p.t / 4 ≤
      globalZStar ctx.p.C ctx.p.P0 ctx.p.t post.st' := by
    rw [hZ'_eq_sup]
    have hle := Finset.le_sup'
      (fun i : Fin post.st'.recs.length => cappedCloudVal ctx.p.P0 ctx.p.t (post.st'.recs[i]).score (post.st'.recs[i]).rate)
      hi_pk_mem
    have hpk_val : peakCloudScore ctx.p.C post.st' hne' = (post.st'.recs[i_pk]).score := hi_pk_eq
    linarith
  let iu : Fin post.upd.next.recs.length := ⟨istar.1, post.hst' ▸ istar.2⟩
  have hrec_eq : post.st'.recs[istar] = post.upd.next.recs[iu] := getElem_eq_of_state_eq post.hst' istar
  have hanc_i : post.anc' istar = seg.anc (post.info.reorg.parent (post.upd.parent iu)) :=
    stepSegPost_anc'_eq ctx hs_lt hrate hupper strat seg e istar
  have hcl_star := isCloud_of_mem_activeCloudIndices histar_mem
  have histar_act : istar ∈ activeIndices ctx.p.C post.st' :=
    (activeIndices_split ctx.p.C post.st' istar).mpr (Or.inl histar_mem)
  have hmid_act : post.upd.parent iu ∈ activeIndices ctx.p.C post.info.reorg.next :=
    update_parent_mem_activeIndices hpos_sm hh_nn post.upd (mem_activeIndices_of_state_eq post.hst' histar_act)
  have hp_act : post.info.reorg.parent (post.upd.parent iu) ∈ activeIndices ctx.p.C st :=
    reorg_parent_mem_activeIndices post.info.reorg hmid_act
  have hu0_act : post.anc' istar ∈ activeIndices ctx.p.C seg.st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp histar_act).2).trans (post.hanc_score' istar)⟩
  have hvu := post.upd.valid iu
  have hvr := post.info.reorg.valid (post.upd.parent iu)
  cases hgi : post.upd.next.recs[iu] with
  | atom _ =>
    rw [hrec_eq, hgi] at hcl_star; simp [TrackA.Record.isCloud] at hcl_star
  | cloud x' s' =>
    cases hgm : post.info.reorg.next.recs[post.upd.parent iu] with
    | atom _ => simp only [hgi, hgm] at hvu
    | cloud xm sm =>
      cases hgp : st.recs[post.info.reorg.parent (post.upd.parent iu)] with
      | atom _ => simp only [hgm, hgp] at hvr
      | cloud xp sp =>
        simp only [hgm, hgp] at hvr; rcases hvr with ⟨rfl, rfl⟩
        simp only [hgi, hgm] at hvu
        have hZ'_eq_star : globalZStar ctx.p.C ctx.p.P0 ctx.p.t post.st' =
            x' + min (ctx.p.P0 * s') (ctx.p.t / 4) := by
          rw [hZ'_eq_sup, histar_eq, hrec_eq, hgi]; rfl
        have hx'_band : peakCloudScore ctx.p.C seg.st0 hne0 - ctx.p.t / 2 ≤ x' :=
          RateChecks.Boundary.target_in_band hZ'_ge_M (le_of_eq hZ'_eq_star)
        have hu0_cl : post.anc' istar ∈ activeCloudIndices ctx.p.C seg.st0 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hu0_act).2⟩
          exact post.hanc_cloud' istar (by rw [hrec_eq, hgi]; rfl)
        have hu0_sc : peakCloudScore ctx.p.C seg.st0 hne0 - ctx.p.t ≤ (seg.st0.recs[post.anc' istar]).score := by
          have h1 := post.hanc_score' istar
          rw [hrec_eq, hgi] at h1
          change x' ≤ (seg.st0.recs[post.anc' istar]).score at h1
          linarith [ctx.p.ht_pos]
        have hu0_rate : (seg.st0.recs[post.anc' istar]).rate < ctx.p.s0 :=
          seg.hpeak0_small havg hne0 (post.anc' istar) hu0_cl hu0_sc
        have hsm_lt_s0 : sm < ctx.p.s0 := by
          have h1 := seg.hanc_rate (post.info.reorg.parent (post.upd.parent iu))
          rw [hgp] at h1
          change sm ≤ (seg.st0.recs[seg.anc (post.info.reorg.parent (post.upd.parent iu))]).rate at h1
          have hrate_eq : (seg.st0.recs[seg.anc (post.info.reorg.parent (post.upd.parent iu))]).rate =
              (seg.st0.recs[post.anc' istar]).rate :=
            congrArg (fun u => (seg.st0.recs[u]).rate) hanc_i.symm
          linarith
        have hP0_sm : ctx.p.P0 * sm ≤ ctx.p.t / 4 := by
          have h1 := mul_le_mul_of_nonneg_left hsm_lt_s0.le ctx.p.P0_pos.le
          linarith [ctx.p.P0_mul_s0_lt_quarter_t]
        have hex_mix : ∃ π : Simplex X,
            (post.info.assignOf e.1).cloudDist (post.upd.parent iu) =
              mixUnifDist π ctx.p.ht_pos.le ctx.p.t_le_one := by
          have h1 := evalStep_assignOf_cloudDist_active hs_lt strat seg e.1 hmid_act
          have hanc_mid : (evalStep ctx hs_lt strat seg).ancMid (post.upd.parent iu) = post.anc' istar := hanc_i.symm
          have hcl0 := binned_slot_classify seg.b0 hu0_act
          have hv0 := seg.b0.binned.valid (post.anc' istar) hu0_act
          cases hgu0 : seg.st0.recs[post.anc' istar] with
          | atom _ =>
            have hc := isCloud_of_mem_activeCloudIndices hu0_cl; simp [hgu0, TrackA.Record.isCloud] at hc
          | cloud _ _ =>
            cases hru0 : seg.b0.binned.ref (post.anc' istar) with
            | atom _ => simp [hgu0, hru0] at hv0
            | cloud cref =>
              cases cref with
              | avg =>
                simp only [hgu0, hru0] at hcl0
                refine ⟨(evalStep ctx hs_lt strat seg).piSlot .avgCloud, ?_⟩
                change ((evalStep ctx hs_lt strat seg).assignOf e.1).cloudDist (post.upd.parent iu) = _
                rw [h1, hanc_mid, hcl0, evalStep_piVirtSlot_avgCloud]
              | rank _ _ _ =>
                simp only [hgu0, hru0] at hcl0; obtain ⟨bs, br, hbsbr⟩ := hcl0
                refine ⟨(evalStep ctx hs_lt strat seg).piTildeSlot (.rankCloud bs br), ?_⟩
                change ((evalStep ctx hs_lt strat seg).assignOf e.1).cloudDist (post.upd.parent iu) = _
                rw [h1, hanc_mid, hbsbr, evalStep_piVirtSlot_rankCloud_avg hs_lt strat seg havg bs br]
        obtain ⟨π, hπ_eq⟩ := hex_mix
        have hfg := TrackA.F_gain_test (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) hpos_sm
          (mixUnifDist π ctx.p.ht_pos.le ctx.p.t_le_one) ((evalStep ctx hs_lt strat seg).QOf e.1)
          ctx.p.P0_ge_one hvu.1
        have hfp := f_price_smooth_mixUnif_avg_pause_le ctx.p π ((evalStep ctx hs_lt strat seg).QOf e.1) hQ
        have hQ_eq : post.upd.Q = (evalStep ctx hs_lt strat seg).QOf e.1 :=
          stepSegPost_upd_Q ctx hs_lt hrate hupper strat seg e
        have hdrop_lin : x' + ctx.p.P0 * s' ≤ xm + ctx.p.P0 * sm -
            1 / (2 * (Fintype.card X : ℝ) * ctx.p.t * (ctx.n : ℝ)) := by
          rw [hπ_eq, hQ_eq] at hvu
          have hmul := mul_le_mul_of_nonneg_left (hfg.trans hfp) hh_nn
          have halg : (1 / (ctx.n : ℝ)) * -(1 / (2 * (Fintype.card X : ℝ) * ctx.p.t)) =
              -(1 / (2 * (Fintype.card X : ℝ) * ctx.p.t * (ctx.n : ℝ))) := by ring
          have hlin : x' + ctx.p.P0 * s' = xm + ctx.p.P0 * sm +
              (1 / (ctx.n : ℝ)) *
                (TrackA.F_gain (ctx.W.smooth ctx.p.A ctx.p.A_nonneg)
                    (mixUnifDist π ctx.p.ht_pos.le ctx.p.t_le_one)
                    ((evalStep ctx hs_lt strat seg).QOf e.1) (post.upd.spend iu) -
                  ctx.p.P0 * post.upd.spend iu) := by
            rw [hvu.2.2.2.1, hvu.2.2.2.2]; ring
          linarith [hlin, hmul, halg]
        have hZ_before_ge : xm + min (ctx.p.P0 * sm) (ctx.p.t / 4) ≤
            globalZStar ctx.p.C ctx.p.P0 ctx.p.t st := by
          have hp_sc : -5 * ctx.p.C ≤ xm := by
            have h := (Finset.mem_filter.mp hp_act).2
            rw [hgp] at h; exact h
          exact cappedCloudVal_le_globalZStar ctx.p.C ctx.p.P0 ctx.p.t st _ hgp hp_sc
        have hcap := RateChecks.Boundary.capped_drop hdrop_lin hP0_sm hZ_before_ge (le_of_eq hZ'_eq_star)
        linarith

/-- Predicate: step `s` is an averaged-segment pause (`isAveragedSeg` and `t^2 < QOf(commonColsᶜ)`). -/
def isAvgPause {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) (s : Fin ctx.n) : Prop :=
  match (simAt ctx ω s.1 s.2.le).phase with
  | .running hs_lt seg =>
      seg.b0.binned.isAveragedSeg ∧
      ctx.p.t ^ 2 < ∑ y ∈ (commonCols ctx.W)ᶜ, (evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).QOf (ω s).1 y
  | _ => False

/-- Predicate: step `s` is a segment-boundary step (`running` with `segShouldEnd post`). -/
def isSegEndStep {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) (s : Fin ctx.n) : Prop :=
  match (simAt ctx ω s.1 s.2.le).phase with
  | .running hs_lt seg =>
      segShouldEnd (stepSegPost ctx hs_lt (simAt ctx ω s.1 s.2.le).hrate (simAt ctx ω s.1 s.2.le).hupper
        (simAt ctx ω s.1 s.2.le).strat seg (ω s))
  | _ => False

/-- Total number of segment-boundary steps along any trajectory `ω` equals `(finalState ctx ω).completedSegs ≤ Nseg`. -/
lemma card_segEndSteps_le_Nseg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    (Finset.univ.filter (fun s : Fin ctx.n => isSegEndStep ctx ω s)).card ≤ Nseg ctx.p := by
  classical
  have hrec : ∀ (k : ℕ) (hk : k ≤ ctx.n),
      (∑ u : Fin k, if isSegEndStep ctx ω ⟨u.1, lt_of_lt_of_le u.2 hk⟩ then (1 : ℕ) else 0) =
        (simAt ctx ω k hk).completedSegs := by
    intro k
    induction k with
    | zero => intro _; simp [simAt, runPrefix, initSimState]
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      change (simAt ctx ω k (Nat.le_of_succ_le hk)).completedSegs +
          (if isSegEndStep ctx ω ⟨k, hk⟩ then 1 else 0) =
        (stepSimState ctx hk (simAt ctx ω k (Nat.le_of_succ_le hk)) (ω ⟨k, hk⟩)).completedSegs
      unfold isSegEndStep
      cases hph : (simAt ctx ω k (Nat.le_of_succ_le hk)).phase with
      | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hk hs_eq)
      | finishedEarly _ _ _ _ =>
        rw [stepSimState_eq_early ctx hk (simAt ctx ω k (Nat.le_of_succ_le hk)) (ω ⟨k, hk⟩) hph]
        simp [stepSimStateEarly]
      | running _ seg =>
        rw [stepSimState_eq_running ctx hk (simAt ctx ω k (Nat.le_of_succ_le hk)) (ω ⟨k, hk⟩) hph]
        dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]
        have hc : (simAt ctx ω k (Nat.le_of_succ_le hk)).completedSegs = seg.segIdx :=
          (simAt ctx ω k (Nat.le_of_succ_le hk)).completedSegs_eq_of_running hph
        split_ifs <;> omega
  have htot := hrec ctx.n le_rfl
  have hcard_eq : (Finset.univ.filter (fun s : Fin ctx.n => isSegEndStep ctx ω s)).card =
      ∑ u : Fin ctx.n, if isSegEndStep ctx ω u then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole]; simp
  rw [hcard_eq, htot]
  exact (finalState ctx ω).hcompletedSegs

/-- **DG §3 total averaged-segment pause budget**:
    `# {s | isAvgPause s} / n ≤ 12 * C^2 * t + Nseg / n`. -/
theorem averaged_pause_bound {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    (((Finset.univ.filter (fun s : Fin ctx.n => isAvgPause ctx ω s)).card : ℝ) / (ctx.n : ℝ)) ≤
      12 * ctx.p.C ^ 2 * ctx.p.t + (Nseg ctx.p : ℝ) / (ctx.n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  have hd_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht := ctx.p.ht_pos
  let S_nb : Finset (Fin ctx.n) := Finset.univ.filter (fun s : Fin ctx.n => isAvgPause ctx ω s ∧ ¬ isSegEndStep ctx ω s)
  let S_bd : Finset (Fin ctx.n) := Finset.univ.filter (fun s : Fin ctx.n => isSegEndStep ctx ω s)
  have hsub : Finset.univ.filter (fun s : Fin ctx.n => isAvgPause ctx ω s) ⊆ S_nb ∪ S_bd := by
    intro s hs
    have ha := (Finset.mem_filter.mp hs).2
    by_cases hbd : isSegEndStep ctx ω s
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hbd⟩)
  have hsplit_card : ((Finset.univ.filter (fun s : Fin ctx.n => isAvgPause ctx ω s)).card : ℝ) ≤
      (S_nb.card : ℝ) + (S_bd.card : ℝ) := by
    have hnat : (Finset.univ.filter (fun s : Fin ctx.n => isAvgPause ctx ω s)).card ≤ S_nb.card + S_bd.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le S_nb S_bd)
    exact_mod_cast hnat
  -- Charge `S_nb` against `ZstarAt` via `RateChecks.Boundary.charge_intervals`.
  let d : ℕ → ℝ := fun u =>
    if h : u < ctx.n then
      if (⟨u, h⟩ : Fin ctx.n) ∈ S_nb then 1 / (2 * (Fintype.card X : ℝ) * ctx.p.t * (ctx.n : ℝ)) else 0
    else 0
  have hstep : ∀ u < ctx.n, ZstarAt ctx ω (u + 1) + d u ≤ ZstarAt ctx ω u := by
    intro u hu
    by_cases hmem : (⟨u, hu⟩ : Fin ctx.n) ∈ S_nb
    · have hdu : d u = 1 / (2 * (Fintype.card X : ℝ) * ctx.p.t * (ctx.n : ℝ)) := by
        dsimp only [d]; simp only [hu, hmem, ↓reduceDIte, ↓reduceIte]
      rw [hdu]
      obtain ⟨havg_p, hnot_bd⟩ := (Finset.mem_filter.mp hmem).2
      unfold isAvgPause at havg_p; unfold isSegEndStep at hnot_bd
      cases hph : (simAt ctx ω u hu.le).phase with
      | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hu hs_eq)
      | finishedEarly _ _ _ _ => rw [hph] at havg_p; exact False.elim havg_p
      | running hs_lt seg =>
        rw [hph] at havg_p hnot_bd
        have hst_next : (simAt ctx ω (u + 1) hu).st = (stepSegPost ctx hu (simAt ctx ω u hu.le).hrate
            (simAt ctx ω u hu.le).hupper (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩)).st' := by
          rw [simAt_succ, stepSimState_eq_running ctx hu (simAt ctx ω u hu.le) (ω ⟨u, hu⟩) hph]
          dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]
        have hu1 : u + 1 ≤ ctx.n := hu
        unfold ZstarAt; simp only [hu1, hu.le, ↓reduceDIte, hst_next]
        exact globalZStar_drop_of_avg_nonBoundary_pause hu (simAt ctx ω u hu.le).hrate (simAt ctx ω u hu.le).hupper
          (simAt ctx ω u hu.le).strat seg (ω ⟨u, hu⟩) havg_p.1 hnot_bd havg_p.2
    · have hdu : d u = 0 := by dsimp only [d]; simp only [hu, hmem, ↓reduceDIte, ↓reduceIte]
      rw [hdu, add_zero]
      exact ZstarAt_mono_step ctx ω hu
  have hch := RateChecks.Boundary.charge_intervals (ZstarAt ctx ω) d ctx.n hstep
  have hZ0 : ZstarAt ctx ω 0 ≤ ctx.p.t / 4 := by
    unfold ZstarAt; simp only [Nat.zero_le, ↓reduceDIte]
    exact globalZStar_initState_le ctx.p.K_pos ctx.p.C_pos.le ht.le ctx.p.hR
  have hZn : -5 * ctx.p.C ≤ ZstarAt ctx ω ctx.n := by
    unfold ZstarAt; simp only [le_rfl, ↓reduceDIte]
    exact neg_five_C_le_globalZStar _ _ _ _
  have hsum_d : ∑ u ∈ Finset.range ctx.n, d u =
      (S_nb.card : ℝ) * (1 / (2 * (Fintype.card X : ℝ) * ctx.p.t * (ctx.n : ℝ))) := by
    rw [← Fin.sum_univ_eq_sum_range (fun u => d u) ctx.n]
    have hterm : ∀ u : Fin ctx.n, d u.1 =
        if u ∈ S_nb then 1 / (2 * (Fintype.card X : ℝ) * ctx.p.t * (ctx.n : ℝ)) else 0 := by
      intro u; dsimp only [d]; simp only [u.2, ↓reduceDIte]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_d] at hch
  have hnb_le : (S_nb.card : ℝ) / (ctx.n : ℝ) ≤ 12 * ctx.p.C ^ 2 * ctx.p.t := by
    have hmul := mul_le_mul_of_nonneg_left (show (S_nb.card : ℝ) *
        (1 / (2 * (Fintype.card X : ℝ) * ctx.p.t * (ctx.n : ℝ))) ≤ 5 * ctx.p.C + ctx.p.t / 4 by linarith)
      (show 0 ≤ 2 * (Fintype.card X : ℝ) * ctx.p.t by positivity)
    have halg : (2 * (Fintype.card X : ℝ) * ctx.p.t) *
        ((S_nb.card : ℝ) * (1 / (2 * (Fintype.card X : ℝ) * ctx.p.t * (ctx.n : ℝ)))) =
        (S_nb.card : ℝ) / (ctx.n : ℝ) := by
      field_simp [hd_pos.ne', ht.ne', hn_pos.ne']
    rw [halg] at hmul
    have hdC : (Fintype.card X : ℝ) ≤ ctx.p.C := ctx.p.d_le_C
    have htC : ctx.p.t / 4 ≤ ctx.p.C := by linarith [ctx.p.t_le_one, ctx.p.C_ge_103]
    have h2 : 2 * (Fintype.card X : ℝ) * ctx.p.t * (5 * ctx.p.C + ctx.p.t / 4) ≤
        2 * ctx.p.C * ctx.p.t * (6 * ctx.p.C) := by
      have h1' : 2 * (Fintype.card X : ℝ) * ctx.p.t ≤ 2 * ctx.p.C * ctx.p.t := by nlinarith [ht]
      have h2' : 0 ≤ 2 * (Fintype.card X : ℝ) * ctx.p.t := by positivity
      nlinarith [ctx.p.C_pos, ht]
    linarith [show 2 * ctx.p.C * ctx.p.t * (6 * ctx.p.C) = 12 * ctx.p.C ^ 2 * ctx.p.t by ring]
  have hbd_le : (S_bd.card : ℝ) / (ctx.n : ℝ) ≤ (Nseg ctx.p : ℝ) / (ctx.n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_segEndSteps_le_Nseg ctx ω) hn_pos.le
  have hdiv := div_le_div_of_nonneg_right hsplit_card hn_pos.le
  rw [add_div] at hdiv
  linarith

/-! ### 6. Combined Pathwise and Expected Pause Budgets (DG Eq. (1)) -/

/-- Explicit `O(1/n)` finite-blocklength pause-budget overhead (depends ONLY on `p, W, n`, never `enc`). -/
noncomputable def pauseErr {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n : ℕ) : ℝ :=
  (Nseg p : ℝ) * (5 * p.C ^ 2 / p.t ^ 160) / (n : ℝ) +
  (Nseg p : ℝ) *
    (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (p.A * p.t ^ 13)) *
    ((p.A + Real.log (Fintype.card Y : ℝ)) / (n : ℝ)) *
    (1 + Real.log (p.K : ℝ)) +
  (Nseg p : ℝ) / (n : ℝ)

lemma pauseErr_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n : ℕ) :
    0 ≤ pauseErr p n := by
  have hlogm : 0 ≤ Real.log (Fintype.card Y : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hlogK : 0 ≤ Real.log (p.K : ℝ) := Real.log_nonneg (by exact_mod_cast p.K_pos)
  have := p.C_pos; have := p.ht_pos; have := p.A_pos
  unfold pauseErr; positivity

/-- **DG Eq. (1) Pathwise Pause Budget (Explicit)**:
    on every positive-probability coupled trajectory `ω`,
    `U(ω) = cumPause / n ≤ 14 * C^2 * t + pauseErr p n`. -/
theorem pauseFrac_le_explicit {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {ω : CoupledSpace X Y ctx.n} (hω : 0 < coupledDist ctx ω) :
    ((finalState ctx ω).cumPause : ℝ) / (ctx.n : ℝ) ≤
      14 * ctx.p.C ^ 2 * ctx.p.t + pauseErr ctx.p ctx.n := by
  classical
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  let P_all := Finset.univ.filter (fun s : Fin ctx.n => stepIsPause ctx s (trajPref ω s) (ω s) ≠ 0)
  let P_rk := Finset.univ.filter (fun s : Fin ctx.n => isOrdRankPause ctx ω s)
  let P_dir := Finset.univ.filter (fun s : Fin ctx.n => isOrdDirPause ctx ω s)
  let P_avg := Finset.univ.filter (fun s : Fin ctx.n => isAvgPause ctx ω s)
  -- Express `cumPause / n = P_all.card / n`.
  have hcum_eq : ((finalState ctx ω).cumPause : ℝ) / (ctx.n : ℝ) = (P_all.card : ℝ) / (ctx.n : ℝ) := by
    have h1 := runPrefix_cumPause_div_eq ctx ω ctx.n le_rfl
    change ((finalState ctx ω).cumPause : ℝ) / (ctx.n : ℝ) = _ at h1
    rw [h1]
    have hterm : ∀ s : Fin ctx.n, stepIsPause ctx s (trajPref ω s) (ω s) =
        if s ∈ P_all then 1 / (ctx.n : ℝ) else 0 := by
      intro s
      simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hph : (runPrefix ctx s.1 s.2.le (trajPref ω s)).phase with
      | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt s.2 hs_eq)
      | finishedEarly _ _ _ _ =>
        rw [stepIsPause_eq_zero_of_finishedEarly ctx s (trajPref ω s) (ω s) hph]; simp
      | running hs_lt seg =>
        rw [stepIsPause_eq_of_running ctx s (trajPref ω s) (ω s) hph]
        by_cases hji : (evalStep ctx hs_lt (runPrefix ctx s.1 s.2.le (trajPref ω s)).strat seg).isJoint (ω s) = true
        · simp [hji]
        · simp [hji]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  -- Show `P_all ⊆ P_rk ∪ P_dir ∪ P_avg` using `evalStep_pause_witness`.
  have hsub : P_all ⊆ P_rk ∪ P_dir ∪ P_avg := by
    intro s hs
    have hne0 : stepIsPause ctx s (trajPref ω s) (ω s) ≠ 0 := (Finset.mem_filter.mp hs).2
    have hsp_pos : 0 < coupledStepProb ctx s (trajPref ω s) (ω s) :=
      coupledStepProb_pos_of_dist_pos hω s
    cases hph : (simAt ctx ω s.1 s.2.le).phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt s.2 hs_eq)
    | finishedEarly _ _ _ _ =>
      rw [stepIsPause_eq_zero_of_finishedEarly ctx s (trajPref ω s) (ω s) hph] at hne0
      exact absurd rfl hne0
    | running hs_lt seg =>
      rw [stepIsPause_eq_of_running ctx s (trajPref ω s) (ω s) hph] at hne0
      have hnj : (evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).isJoint (ω s) ≠ true := fun hj =>
        hne0 (ite_eq_left_iff.mpr (fun h => absurd hj h))
      have hsp' : 0 < (evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).stepProb (ω s) := by
        unfold coupledStepProb at hsp_pos; dsimp only at hsp_pos
        have hph' : (runPrefix ctx s.1 s.2.le (trajPref ω s)).phase = .running hs_lt seg := hph
        rw [hph'] at hsp_pos; exact hsp_pos
      obtain ⟨_, hpi_pos, hgt_δ⟩ := evalStep_pause_witness ctx hs_lt _ seg hsp' hnj
      by_cases havg : seg.b0.binned.isAveragedSeg
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        unfold isAvgPause; rw [hph]
        have hδ_eq : (evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).δ = ctx.p.t ^ 2 := by
          change (if seg.b0.binned.isAveragedSeg then ctx.p.t ^ 2 else ctx.p.ξ) = ctx.p.t ^ 2
          simp only [havg, ↓reduceIte]
        have hallow_eq : (evalStep ctx hs_lt (simAt ctx ω s.1 s.2.le).strat seg).allow = commonCols ctx.W := by
          change (if seg.b0.binned.isAveragedSeg then commonCols ctx.W else _) = commonCols ctx.W
          simp only [havg, ↓reduceIte]
        rw [hδ_eq, hallow_eq] at hgt_δ
        exact ⟨havg, hgt_δ⟩
      · obtain ⟨y, hQy, hcases⟩ := exists_forbidden_col_of_ord_pause ctx hs_lt _ seg havg hgt_δ
        rcases hcases with ⟨slot, hrk, hact, hzero⟩ | ⟨u, hu, hwu⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
          refine ⟨⟨seg.segIdx, seg.hsegIdx⟩, slot, ?_⟩
          unfold isOrdRankPauseFor; rw [hph]
          exact ⟨rfl, havg, hrk, hact, hpi_pos, y, hQy, hzero⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
          refine ⟨⟨seg.segIdx, seg.hsegIdx⟩, ?_⟩
          unfold isOrdDirPauseInSeg; rw [hph]
          exact ⟨rfl, havg, y, hQy, u, hu, hwu⟩
  have hcard_le : (P_all.card : ℝ) / (ctx.n : ℝ) ≤
      (P_rk.card : ℝ) / (ctx.n : ℝ) + (P_dir.card : ℝ) / (ctx.n : ℝ) + (P_avg.card : ℝ) / (ctx.n : ℝ) := by
    have hnat : P_all.card ≤ P_rk.card + P_dir.card + P_avg.card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hR : (P_all.card : ℝ) ≤ (P_rk.card : ℝ) + (P_dir.card : ℝ) + (P_avg.card : ℝ) := by exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hR hn_pos.le
    simpa only [add_div] using hdiv
  have h1 := ordinary_rank_pause_bound ctx ω
  have h2 := ordinary_direct_pause_bound ctx ω
  have h3 := averaged_pause_bound ctx ω
  rw [hcum_eq]
  unfold pauseErr
  linarith

/-- **DG Expected Pause Budget (Explicit)**:
    `E[U] ≤ 14 * C^2 * t + pauseErr p n`. -/
theorem expected_pauseFrac_le_explicit {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) :
    ∑ ω : CoupledSpace X Y ctx.n,
        coupledDist ctx ω * (((finalState ctx ω).cumPause : ℝ) / (ctx.n : ℝ)) ≤
      14 * ctx.p.C ^ 2 * ctx.p.t + pauseErr ctx.p ctx.n := by
  calc ∑ ω : CoupledSpace X Y ctx.n,
          coupledDist ctx ω * (((finalState ctx ω).cumPause : ℝ) / (ctx.n : ℝ))
      ≤ ∑ ω : CoupledSpace X Y ctx.n,
          coupledDist ctx ω * (14 * ctx.p.C ^ 2 * ctx.p.t + pauseErr ctx.p ctx.n) := by
        apply Finset.sum_le_sum; intro ω _
        rcases eq_or_lt_of_le ((coupledDist ctx).nonneg ω) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (pauseFrac_le_explicit ctx hpos) hpos.le
    _ = 14 * ctx.p.C ^ 2 * ctx.p.t + pauseErr ctx.p ctx.n := by
        rw [← Finset.sum_mul, (coupledDist ctx).sum_eq_one, one_mul]

/-- **DG Expected Pause Budget (`E[U] ≤ 360 * C^2 * t`)** once `pauseErr p n ≤ 346 * C^2 * t`. -/
theorem expected_pauseFrac_le_360 {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y)
    (herr : pauseErr ctx.p ctx.n ≤ 346 * ctx.p.C ^ 2 * ctx.p.t) :
    ∑ ω : CoupledSpace X Y ctx.n,
        coupledDist ctx ω * (((finalState ctx ω).cumPause : ℝ) / (ctx.n : ℝ)) ≤
      360 * ctx.p.C ^ 2 * ctx.p.t := by
  linarith [expected_pauseFrac_le_explicit ctx]

/-- **DG Eq. (1) Expected Pause Budget (`E[U] ≤ 1000 * C^3 * t`)** once `pauseErr p n ≤ 346 * C^2 * t`. -/
theorem expected_pauseFrac_le_1000 {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y)
    (herr : pauseErr ctx.p ctx.n ≤ 346 * ctx.p.C ^ 2 * ctx.p.t) :
    ∑ ω : CoupledSpace X Y ctx.n,
        coupledDist ctx ω * (((finalState ctx ω).cumPause : ℝ) / (ctx.n : ℝ)) ≤
      1000 * ctx.p.C ^ 3 * ctx.p.t := by
  have h360 := expected_pauseFrac_le_360 ctx herr
  have hC1 : (1 : ℝ) ≤ ctx.p.C := by linarith [ctx.p.C_ge_103]
  have hnn : 0 ≤ ctx.p.C ^ 2 * ctx.p.t := by have := ctx.p.C_pos; have := ctx.p.ht_pos; positivity
  nlinarith [show ctx.p.C ^ 3 * ctx.p.t = ctx.p.C * (ctx.p.C ^ 2 * ctx.p.t) by ring]

end FeedbackDMC.TrackB
