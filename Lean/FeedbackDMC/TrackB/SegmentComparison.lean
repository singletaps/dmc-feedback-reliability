module

public import FeedbackDMC.TrackB.PauseBudget

/-!
# Cross-Clock Comparison, End-of-Segment Restoration, and Main Theorem (DH §§1–7)

Formalizes Lemma DH of G19 and the final Track B comparison theorem:
- **DH §1 (`dhBSeg`, `dh_eq1_segPost_slot_bound`)**: unified slot-level virtual-vs-real score
  drift bound across all active `RefSlot`s (incorporating DG Eq. (2) for direct atoms)
- **DH §§3–4 (`dhPerSegErr`, `dh_segPost_cost_drift_le`)**: end-of-segment cost drift bound
  covering all 5 ancestor/descendant transitions (rank cloud → cloud with large/small spend via
  `RateChecks.Boundary.{large_spend, small_spend}`, averaged cloud → cloud, rank/direct atom →
  atom, rank cloud → newborn atom via `RateChecks.Boundary.newborn_cost`, and averaged cloud →
  newborn atom)
- **DH §5 (`simAt_hasActiveCore`, `dh_eq5_pathwise_boundaryPot_le`, `dh_eq5_expected_boundaryPot_le`)**:
  cross-segment telescoping of `boundaryPot = D + Z` to `s = n`
- **DH §6 (`dh_terminal_gap_le`)**: terminal comparison for both early termination
  (`D_τ ≥ 10 C` absorbing RT-1 `-L' = -(L + ln(2m))` and RT-2 uncounted virtual entropy)
  and normal completion (combining `terminalVal_attained_by_active_eps` with `padPathFrom_mlTail_ge`)
- **DH §7 (`gibbs_variational_support_le`, `dh_fixed_n_comparison_enc`,
  `dh_dual_clock_comparison_enc`, `dh_dual_clock_comparison`)**: support-safe Gibbs variational
  inequality, fixed-`n` explicit encoder bound, asymptotic `LargeN` / `o_n(1)` decay with
  `T n = min (M n) ⌊exp(n σ / 2)⌋₊` (supporting `R = 0` per RT-8), and the main Track B
  comparison theorem.
-/

@[expose] public section

namespace FeedbackDMC.TrackB

open Finset BigOperators Classical

/-! ### 1. DH §1 Unified Slot-Level Drift Bound -/

/-- Unified DH §1 slot-level RHS for a `SegPost` at virtual step `s → s + 1`. -/
noncomputable def dhBSeg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {hs_lt : s < ctx.n}
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {seg : SegData ctx s hs st j hj yPref} {e : X × Option Y}
    (post : SegPost ctx hs_lt strat seg e) : ℝ :=
  60 * ctx.p.C ^ 2 * ctx.p.t * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) +
  (1 + Real.log (Fintype.card Y : ℝ)) * post.segOneSubPGo' +
  ctx.W.L * (1 + Real.log (ctx.p.K : ℝ)) / (ctx.n : ℝ) +
  post.segErr

lemma dhBSeg_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {hs_lt : s < ctx.n}
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {seg : SegData ctx s hs st j hj yPref} {e : X × Option Y}
    (post : SegPost ctx hs_lt strat seg e) :
    0 ≤ dhBSeg post := by
  have hlogm : 0 ≤ Real.log (Fintype.card Y : ℝ) := Real.log_nonneg ctx.p.cardY_ge_one
  have hlogK : 0 ≤ Real.log (ctx.p.K : ℝ) := Real.log_nonneg (by exact_mod_cast ctx.p.K_pos)
  have herr_nn : 0 ≤ post.segErr := by
    rw [post.hsegErr_eq]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have := ctx.p.C_pos; have := ctx.p.ht_pos; have := ctx.W.L_nonneg
  have := post.hsegOneSubPGo'_nn
  unfold dhBSeg; positivity

/-- **DH §1**: On every active reference slot at `SegPost`,
    `segVirtScore' slot + segZ' - segRealScore' slot ≤ dhBSeg post`. -/
lemma dh_eq1_segPost_slot_bound {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {hs_lt : s < ctx.n}
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {seg : SegData ctx s hs st j hj yPref} {e : X × Option Y}
    (post : SegPost ctx hs_lt strat seg e)
    {slot : RefSlot ctx.R ctx.p.w ctx.p.K}
    (hact : slotIsActive seg.b0 post.anc' slot) :
    post.segVirtScore' slot + post.segZ' - post.segRealScore' slot ≤ dhBSeg post := by
  have hEq := post.hslot_eq' slot hact
  have hdrift := post.hdrift_le' slot
  have hdisc : post.segDisc' slot ≤ post.segErr := by
    rw [post.hsegErr_eq]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (fun sl _ => abs_nonneg (post.segDisc' sl)) (Finset.mem_univ slot))
  have hlogK : 0 ≤ Real.log (ctx.p.K : ℝ) := Real.log_nonneg (by exact_mod_cast ctx.p.K_pos)
  have hu_nn : 0 ≤ ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) := by positivity
  have hL_term_nn : 0 ≤ ctx.W.L * (1 + Real.log (ctx.p.K : ℝ)) / (ctx.n : ℝ) := by
    have := ctx.W.L_nonneg; positivity
  have hC2t_nn : 0 ≤ ctx.p.C ^ 2 * ctx.p.t * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) := by
    have := ctx.p.C_pos; have := ctx.p.ht_pos; positivity
  cases slot with
  | rankCloud _ _ => unfold dhBSeg; linarith
  | avgCloud => unfold dhBSeg; linarith
  | rankAtom => unfold dhBSeg; linarith
  | direct idx =>
    dsimp only at hdrift
    by_cases hlt : idx.1 < seg.st0.recs.length
    · simp only [hlt, ↓reduceDIte] at hdrift
      -- Show `⟨idx.1, hlt⟩ ∈ post.dirAlive'` from `hact`.
      obtain ⟨i, hi_act, hslot_i⟩ := hact
      have hu_act : post.anc' i ∈ activeIndices ctx.p.C seg.st0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi_act).2).trans (post.hanc_score' i)⟩
      have hcl := binned_slot_classify seg.b0 hu_act
      have hanc_eq : post.anc' i = ⟨idx.1, hlt⟩ ∧
          (seg.st0.recs[post.anc' i]).isCloud = false ∧
          ∃ msg, seg.b0.binned.ref (post.anc' i) = .atom (.direct msg) := by
        cases hgu : seg.st0.recs[post.anc' i] with
        | cloud _ _ =>
          cases hru : seg.b0.binned.ref (post.anc' i) with
          | atom _ => simp [hgu, hru] at hcl
          | cloud cref =>
            cases cref with
            | rank _ _ _ =>
              simp only [hgu, hru] at hcl
              obtain ⟨bs, br, hsb⟩ := hcl; rw [hslot_i] at hsb; cases hsb
            | avg =>
              simp only [hgu, hru] at hcl; rw [hslot_i] at hcl; cases hcl
        | atom _ =>
          cases hru : seg.b0.binned.ref (post.anc' i) with
          | cloud _ => simp [hgu, hru] at hcl
          | atom aref =>
            cases aref with
            | rank _ _ _ =>
              simp only [hgu, hru] at hcl; rw [hslot_i] at hcl; cases hcl
            | direct msg =>
              simp only [hgu, hru] at hcl
              rw [hslot_i] at hcl
              have hval : idx.1 = (post.anc' i).1 := by
                have := RefSlot.direct.inj hcl
                exact congrArg Fin.val this
              exact ⟨Fin.ext hval.symm, rfl, msg, rfl⟩
      have hi_at : i ∈ activeAtomIndices ctx.p.C post.st' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hi_act).2⟩
        cases hc : (post.st'.recs[i]).isCloud
        · rfl
        · have := post.hanc_cloud' i hc; rw [hanc_eq.2.1] at this; cases this
      have hu_alive : (⟨idx.1, hlt⟩ : Fin seg.st0.recs.length) ∈ post.dirAlive' := by
        rw [post.hdirAlive'_eq]
        obtain ⟨msg, hrm⟩ := hanc_eq.2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, hi_at, hanc_eq.1⟩, ?_⟩
        rw [← hanc_eq.1]
        cases hgu : seg.st0.recs[post.anc' i] with
        | cloud _ _ => have := hanc_eq.2.1; rw [hgu] at this; cases this
        | atom _ => simp [hrm]
      have hdg2 := segPost_direct_modCount_div_n_le post hu_alive
      have hL_le : ctx.W.L ≤ 10 * ctx.p.C ^ 2 := by
        have hLC := ctx.p.L_le_C; have hC1 : (1 : ℝ) ≤ ctx.p.C := by linarith [ctx.p.C_ge_103]
        nlinarith [ctx.W.L_nonneg]
      have hmul_dg2 := mul_le_mul_of_nonneg_left hdg2 ctx.W.L_nonneg
      have hLt : ctx.W.L * (ctx.p.t * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ))) ≤
          10 * ctx.p.C ^ 2 * ctx.p.t * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) := by
        have htu : 0 ≤ ctx.p.t * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) := by
          have := ctx.p.ht_pos; positivity
        nlinarith
      unfold dhBSeg
      have halg : ctx.W.L * ((1 + Real.log (ctx.p.K : ℝ)) / (ctx.n : ℝ)) =
          ctx.W.L * (1 + Real.log (ctx.p.K : ℝ)) / (ctx.n : ℝ) := by ring
      linarith
    · simp only [hlt, ↓reduceDIte] at hdrift
      unfold dhBSeg; linarith

/-! ### 2. DH §§3–4 End-of-Segment Cost Drift Bound -/

/-- Explicit per-segment `o_n(1)` overhead in DH §§3–4 (depends ONLY on `p, W, n`, never `enc`). -/
noncomputable def dhPerSegErr {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n : ℕ) : ℝ :=
  W.L * (1 + Real.log (p.K : ℝ)) / (n : ℝ) +
  epsBin p n * (2 + p.t ^ 62) +
  (p.P / (2 * p.σ)) * (epsBin p n) ^ 2 +
  (p.P / p.σ) * (p.J + 2 * p.C) * p.H * epsBin p n

lemma dhPerSegErr_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n : ℕ) :
    0 ≤ dhPerSegErr p n := by
  have hlogK : 0 ≤ Real.log (p.K : ℝ) := Real.log_nonneg (by exact_mod_cast p.K_pos)
  have := p.C_pos; have := p.ht_pos; have := p.P_pos; have := p.σ_pos
  have := p.H_pos; have := p.J_nonneg; have := W.L_nonneg; have := epsBin_nonneg p n
  unfold dhPerSegErr; positivity

private lemma dh_small_spend_extra_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {u : ℝ} (hu0 : 0 ≤ u) (huH : u ≤ p.H) :
    p.t ^ 62 * (p.J + 2 * p.C) * u + (p.P / (2 * p.σ)) * ((p.J + 2 * p.C) * u) ^ 2 ≤
      300 * p.C ^ 2 * p.t * u := by
  have ht := p.ht_pos
  have ht1 := p.t_le_one
  have ht100 := p.t_le_inv_100
  have hC1 : (1 : ℝ) ≤ p.C := by linarith [p.C_ge_103]
  have hC0 := p.C_pos
  have hJ2C : p.J + 2 * p.C ≤ 22 * p.C / p.t ^ 9 := by
    have hJ := p.J_le
    have ht9 : p.t ^ 9 ≤ 1 := pow_le_one₀ ht.le ht1
    have h2C : 2 * p.C ≤ 2 * p.C / p.t ^ 9 := by
      rw [le_div_iff₀ (pow_pos ht 9)]; nlinarith
    linarith [show 20 * p.C / p.t ^ 9 + 2 * p.C / p.t ^ 9 = 22 * p.C / p.t ^ 9 by ring]
  have h1 : p.t ^ 62 * (p.J + 2 * p.C) ≤ p.C ^ 2 * p.t := by
    have h1a : p.t ^ 62 * (p.J + 2 * p.C) ≤ p.t ^ 62 * (22 * p.C / p.t ^ 9) :=
      mul_le_mul_of_nonneg_left hJ2C (pow_pos ht 62).le
    have h1b : p.t ^ 62 * (22 * p.C / p.t ^ 9) = 22 * p.C * p.t ^ 53 := by
      have hne : p.t ^ 9 ≠ 0 := (pow_pos ht 9).ne'
      field_simp [hne]
    have ht52 : p.t ^ 52 ≤ (1 / 100 : ℝ) := (p.pow_le_t (b := 52) (by omega)).trans ht100
    have hpow : p.t ^ 53 = p.t ^ 52 * p.t := by ring
    rw [h1b, hpow] at h1a
    nlinarith [mul_le_mul_of_nonneg_right ht52 ht.le, mul_le_mul_of_nonneg_right hC1 hC0.le]
  have h2 : (p.P / (2 * p.σ)) * (p.J + 2 * p.C) ^ 2 * u ≤ 299 * p.C ^ 2 * p.t := by
    have hsq : (p.J + 2 * p.C) ^ 2 ≤ (22 * p.C / p.t ^ 9) ^ 2 :=
      pow_le_pow_left₀ (by linarith [p.J_nonneg]) hJ2C 2
    have hPσ : 0 ≤ p.P / (2 * p.σ) := by have := p.P_pos; have := p.σ_pos; positivity
    have h2a : (p.P / (2 * p.σ)) * (p.J + 2 * p.C) ^ 2 * u ≤
        (p.P / (2 * p.σ)) * (22 * p.C / p.t ^ 9) ^ 2 * p.H :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq hPσ) huH hu0 (by positivity)
    have h2b : (p.P / (2 * p.σ)) * (22 * p.C / p.t ^ 9) ^ 2 * p.H = 242 * p.C ^ 2 * p.t ^ 24 := by
      unfold TrackBParams.P TrackBParams.σ TrackBParams.H
      have hne : p.t ≠ 0 := ht.ne'
      field_simp [hne]; ring
    have ht24 : p.t ^ 24 ≤ p.t := p.pow_le_t (b := 24) (by omega)
    rw [h2b] at h2a
    nlinarith [sq_nonneg p.C]
  have hterm1 : p.t ^ 62 * (p.J + 2 * p.C) * u ≤ p.C ^ 2 * p.t * u :=
    mul_le_mul_of_nonneg_right h1 hu0
  have hterm2 : (p.P / (2 * p.σ)) * ((p.J + 2 * p.C) * u) ^ 2 ≤ 299 * p.C ^ 2 * p.t * u := by
    have heq : (p.P / (2 * p.σ)) * ((p.J + 2 * p.C) * u) ^ 2 =
        ((p.P / (2 * p.σ)) * (p.J + 2 * p.C) ^ 2 * u) * u := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right h2 hu0
  linarith

/-- **DH §§3–4 Per-Segment Cost Drift Bound**:
    for any `SegPost` with active end state (`(activeIndices C post.st').Nonempty`),
    `post.endRematch.maxCost + post.segZ' ≤ seg.m0_raw.maxCost + P * w + 360 * C^2 * t * u + (1 + log m) * segOneSubPGo' + segErr + dhPerSegErr p n`. -/
theorem dh_segPost_cost_drift_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {hs_lt : s < ctx.n}
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {seg : SegData ctx s hs st j hj yPref} {e : X × Option Y}
    (post : SegPost ctx hs_lt strat seg e)
    (hne' : (activeIndices ctx.p.C post.st').Nonempty) :
    post.endRematch.maxCost + post.segZ' ≤
      seg.m0_raw.maxCost + ctx.p.P * ctx.p.w +
      360 * ctx.p.C ^ 2 * ctx.p.t * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) +
      (1 + Real.log (Fintype.card Y : ℝ)) * post.segOneSubPGo' +
      post.segErr + dhPerSegErr ctx.p ctx.n := by
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  set u : ℝ := (((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)
  set u_real : ℝ := ((post.j' - seg.j0 : ℕ) : ℝ) / (ctx.n : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have huH : u ≤ ctx.p.H := by
    have h1 : (s + 1) - seg.s0 ≤ Hsteps ctx.p ctx.n := by
      have := seg.hs0; have := seg.hsegStep_lt; omega
    have h2 : (((s + 1) - seg.s0 : ℕ) : ℝ) ≤ (ctx.n : ℝ) * ctx.p.H :=
      (Nat.cast_le.mpr h1).trans ctx.hLN.Hsteps_le
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  have hureal_le : u_real ≤ u :=
    div_le_div_of_nonneg_right (by exact_mod_cast post.hseg_real_le') hn_pos.le
  have hlogm_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) := Real.log_nonneg ctx.p.cardY_ge_one
  have hlogK_nn : 0 ≤ Real.log (ctx.p.K : ℝ) := Real.log_nonneg (by exact_mod_cast ctx.p.K_pos)
  have herr_nn : 0 ≤ post.segErr := by
    rw [post.hsegErr_eq]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hper_nn : 0 ≤ dhPerSegErr ctx.p ctx.n := dhPerSegErr_nonneg ctx.p ctx.n
  have hdrift_nn : 0 ≤ 360 * ctx.p.C ^ 2 * ctx.p.t * u +
      (1 + Real.log (Fintype.card Y : ℝ)) * post.segOneSubPGo' +
      post.segErr + dhPerSegErr ctx.p ctx.n := by
    have := ctx.p.C_pos; have := ctx.p.ht_pos; have := post.hsegOneSubPGo'_nn; positivity
  have hz_u : post.segZ' ≤ Real.log (Fintype.card Y : ℝ) * u := by
    simpa only [mul_comm] using post.hsegZ'_le
  have hdhB_eq : dhBSeg post =
      60 * ctx.p.C ^ 2 * ctx.p.t * u +
      (1 + Real.log (Fintype.card Y : ℝ)) * post.segOneSubPGo' +
      ctx.W.L * (1 + Real.log (ctx.p.K : ℝ)) / (ctx.n : ℝ) +
      post.segErr := rfl
  have hdhB_le_full : dhBSeg post + epsBin ctx.p ctx.n ≤
      360 * ctx.p.C ^ 2 * ctx.p.t * u +
      (1 + Real.log (Fintype.card Y : ℝ)) * post.segOneSubPGo' +
      post.segErr + dhPerSegErr ctx.p ctx.n := by
    have hε_nn := epsBin_nonneg ctx.p ctx.n
    have ht62_nn : 0 ≤ ctx.p.t ^ 62 := pow_nonneg ctx.p.ht_pos.le 62
    have hPσ_nn : 0 ≤ ctx.p.P / (2 * ctx.p.σ) := by have := ctx.p.P_pos; have := ctx.p.σ_pos; positivity
    have hPσ2_nn : 0 ≤ (ctx.p.P / ctx.p.σ) * (ctx.p.J + 2 * ctx.p.C) * ctx.p.H * epsBin ctx.p ctx.n := by
      have := ctx.p.P_pos; have := ctx.p.σ_pos; have := ctx.p.J_nonneg
      have := ctx.p.C_pos; have := ctx.p.H_pos; positivity
    have h300_nn : 0 ≤ 300 * ctx.p.C ^ 2 * ctx.p.t * u := by
      have := ctx.p.C_pos; have := ctx.p.ht_pos; positivity
    rw [hdhB_eq]; unfold dhPerSegErr
    nlinarith only [hε_nn, ht62_nn, hPσ_nn, hPσ2_nn, h300_nn, sq_nonneg (epsBin ctx.p ctx.n)]
  -- Suffices to show `cost i + segZ' ≤ seg.b0.binned.cost (post.anc' i) + drift` for every active `i`.
  have hstep_cost : ∀ i ∈ activeIndices ctx.p.C post.st',
      post.endRematch.cost i + post.segZ' ≤
        seg.b0.binned.cost (post.anc' i) +
        360 * ctx.p.C ^ 2 * ctx.p.t * u +
        (1 + Real.log (Fintype.card Y : ℝ)) * post.segOneSubPGo' +
        post.segErr + dhPerSegErr ctx.p ctx.n := by
    intro i hi
    have hu_act : post.anc' i ∈ activeIndices ctx.p.C seg.st0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (post.hanc_score' i)⟩
    have hvu := seg.b0.binned.valid (post.anc' i) hu_act
    have hspec := post.endRematch_spec i hi
    have hvirt := post.hanc_virt' i hi
    have hsurv := post.hslot_surv' i hi
    have hcl := binned_slot_classify seg.b0 hu_act
    have hscore_le : (post.st'.recs[i]).score ≤ (seg.st0.recs[post.anc' i]).score := post.hanc_score' i
    have hrate_le : (post.st'.recs[i]).rate ≤ (seg.st0.recs[post.anc' i]).rate := post.hanc_rate' i
    set w0 := realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0
    set w1 := realWeights ctx post.j' (post.hj'.trans hs_lt) post.yPref'
    set mult : Fin ctx.M → ℝ := fun m =>
      segFactor ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt) post.yPref'
    have hseg_le : post.j' - seg.j0 ≤ ctx.n := by have := post.hj'; omega
    have hmult_nn : ∀ m, 0 ≤ mult m := fun m =>
      segFactor_nonneg ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt) post.yPref'
    have hmult_le : ∀ m, mult m ≤ 1 := fun m =>
      segFactor_le_one ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt) post.yPref'
    have hw1_eq : ∀ m, w1 m = w0 m * mult m := fun m =>
      prefixProb_eq_mul_segFactor ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt)
        seg.yPref0 post.yPref' post.hyPref0'
    have hmult_lo : ∀ m, 0 < mult m → ctx.W.minPos ^ (post.j' - seg.j0) ≤ mult m := fun m hm =>
      segFactor_pos_ge_minPos_pow ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt)
        post.yPref' hm
    have hCH_le_t : ctx.p.C * ctx.p.H ≤ ctx.p.t := by
      have hCt := ctx.p.C_mul_t_le_one
      have ht59 : ctx.p.t ^ 59 ≤ ctx.p.t := ctx.p.pow_le_t (b := 59) (by omega)
      unfold TrackBParams.H
      have hpow : ctx.p.C * ctx.p.t ^ 60 = (ctx.p.C * ctx.p.t) * ctx.p.t ^ 59 := by ring
      rw [hpow]; nlinarith only [hCt, ht59, ctx.p.ht_pos, pow_pos ctx.p.ht_pos 59]
    cases hg1 : post.st'.recs[i] with
    | cloud x' s' =>
      have hcl0 : (seg.st0.recs[post.anc' i]).isCloud = true :=
        post.hanc_cloud' i (by rw [hg1]; rfl)
      cases hgu : seg.st0.recs[post.anc' i] with
      | atom _ => simp [hgu, TrackA.Record.isCloud] at hcl0
      | cloud x0 s0_r =>
        have hx_le : x' ≤ x0 := by simpa [hg1, hgu, TrackA.Record.score] using hscore_le
        have hs_le : s' ≤ s0_r := by simpa [hg1, hgu, TrackA.Record.rate] using hrate_le
        have ha_mono : aBonus ctx.p.t ctx.p.s0 s' ≤ aBonus ctx.p.t ctx.p.s0 s0_r :=
          aBonus_mono ctx.p.ht_pos.le ctx.p.s0_pos hs_le
        cases hru : seg.b0.binned.ref (post.anc' i) with
        | atom _ => simp [hgu, hru] at hvu
        | cloud cref =>
          cases cref with
          | rank k hk1 hkM =>
            -- Case 1: Rank cloud → cloud (both `r' ≥ σ` and `r' < σ` → `.avg`).
            simp only [hg1, hgu, hru] at hspec hvirt hsurv hvu hcl
            obtain ⟨res, hbin_eq, href1⟩ := hspec
            have hbin_sp := segEndBinOf_cloud_rank_spec ctx.hLN (post.j' - seg.j0) hseg_le
              hmult_nn hmult_le hw1_eq hmult_lo post.hanc_score' (segPost_survival post) hi hgu hru
            obtain ⟨res', hbin_eq', hk'_le, _, hsc_ge, hc_lo, hc_le0, hBq_le, _, _, _, _, havg_ge, _⟩ := hbin_sp
            have hres_eq : res' = res := Option.some.inj (hbin_eq'.symm.trans hbin_eq)
            subst res'
            set slot := seg.b0.slotOf (post.anc' i)
            set q := seg.b0.priceOf slot
            have hpb := seg.b0.price_bounds slot
            have hact_slot : slotIsActive seg.b0 post.anc' slot := ⟨i, hi, rfl⟩
            have hdh1 := dh_eq1_segPost_slot_bound post hact_slot
            set r0 : ℝ := Real.log (k : ℝ) / (ctx.n : ℝ)
            set r' : ℝ := Real.log (res.k' : ℝ) / (ctx.n : ℝ)
            set Δ : ℝ := r0 - r'
            set b : ℝ := s0_r - s'
            have hBq_le' : B_q ctx.n q (topSet w0 k) mult - epsBin ctx.p ctx.n ≤ res.c - q * Δ := hBq_le
            have hc_lo' : -ctx.W.L * u_real ≤ res.c := hc_lo
            have hvirt' : x' - x0 - q * b ≤ post.segVirtScore' slot := hvirt
            have hsurv_eq' : post.segRealScore' slot = B_q ctx.n q (topSet w0 k) mult := hsurv.2.1
            have hsurv_lo' : -ctx.p.J * u ≤ post.segRealScore' slot := hsurv.2.2
            have hb0 : 0 ≤ b := sub_nonneg.mpr hs_le
            have hΔ0 : 0 ≤ Δ := by
              have hk'1 := res.hk'1
              have hk'pos : (0 : ℝ) < (res.k' : ℝ) := by exact_mod_cast (show 0 < res.k' by omega)
              have hkleR : (res.k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'_le
              have hlog := Real.log_le_log hk'pos hkleR
              have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
              dsimp only [Δ, r0, r']; linarith only [hdiv]
            -- Unify `cost i` across `r' ≥ σ` and `r' < σ` via `psiDE_ge_P_sub_3Pσ`.
            have hcost_i_le : post.endRematch.cost i ≤
                x' + aBonus ctx.p.t ctx.p.s0 s' + psiDE ctx.p.P ctx.p.σ (s' - r') -
                  (rankScore ctx.n w0 k hk1 hkM + res.c) := by
              unfold MatchState.cost
              rw [hg1, href1]
              dsimp only [r']
              by_cases hsig : ctx.p.σ ≤ Real.log (res.k' : ℝ) / (ctx.n : ℝ)
              · simp only [hsig, ↓reduceIte, rankCloudCost]; linarith only [hsc_ge]
              · simp only [hsig, ↓reduceIte, avgCloudCost]
                have hpsi := psiDE_ge_P_sub_3Pσ ctx.p.P_ge_one ctx.p.σ_pos (s' := s') (le_of_not_ge hsig)
                linarith only [havg_ge, hpsi]
            have hcost_u_eq : seg.b0.binned.cost (post.anc' i) =
                x0 + aBonus ctx.p.t ctx.p.s0 s0_r + psiDE ctx.p.P ctx.p.σ (s0_r - r0) -
                  rankScore ctx.n w0 k hk1 hkM := by
              unfold MatchState.cost; rw [hgu, hru]; rfl
            set f : ℝ := psiDE ctx.p.P ctx.p.σ (s' - r') - psiDE ctx.p.P ctx.p.σ (s0_r - r0)
            have hdiff_eq : (s' - r') - (s0_r - r0) = Δ - b := by dsimp [Δ, b]; ring
            have hcore_bound : (x' - x0) + f - res.c + post.segZ' ≤
                360 * ctx.p.C ^ 2 * ctx.p.t * u +
                (1 + Real.log (Fintype.card Y : ℝ)) * post.segOneSubPGo' +
                post.segErr + dhPerSegErr ctx.p ctx.n := by
              by_cases hlarge : Δ + (ctx.W.L + Real.log (Fintype.card Y : ℝ)) * u ≤ b
              · -- Subcase 1a: Large spend (`RateChecks.Boundary.large_spend`).
                have hΔb : s' - r' ≤ s0_r - r0 := by
                  have hnn : 0 ≤ (ctx.W.L + Real.log (Fintype.card Y : ℝ)) * u := by
                    have := ctx.W.L_nonneg; positivity
                  linarith only [hlarge, hnn, hdiff_eq]
                have hf_le : f ≤ Δ - b := by
                  have hsub := psiDE_sub_ge_sub ctx.p.P_ge_one ctx.p.σ_pos hΔb
                  have hf_def : f = psiDE ctx.p.P ctx.p.σ (s' - r') - psiDE ctx.p.P ctx.p.σ (s0_r - r0) := rfl
                  linarith only [hsub, hf_def, hdiff_eq]
                have hc_lo_u : -(ctx.W.L * u) ≤ res.c := by
                  have hmul := mul_le_mul_of_nonneg_left hureal_le ctx.W.L_nonneg
                  linarith only [hc_lo', hmul]
                have hls := RateChecks.Boundary.large_spend (d := Δ) (L := ctx.W.L)
                  (m := Real.log (Fintype.card Y : ℝ)) (u := u) (b := b) (x := x' - x0) (f := f)
                  (q := res.c) (z := post.segZ') hlarge (by linarith only [hx_le]) hf_le
                  (by linarith only [hc_lo_u]) hz_u
                linarith only [hls, hdrift_nn]
              · -- Subcase 1b: Small spend (`RateChecks.Boundary.small_spend` + `psiDE_taylor_upper`).
                push Not at hlarge
                have hΔ_le : Δ ≤ ctx.p.J * u + epsBin ctx.p ctx.n := by
                  have h1 : q * Δ ≤ -B_q ctx.n q (topSet w0 k) mult + epsBin ctx.p ctx.n := by
                    linarith only [hBq_le', hc_le0]
                  have h2 : Δ ≤ q * Δ := by nlinarith only [hpb.1, hΔ0]
                  have h3 : -B_q ctx.n q (topSet w0 k) mult ≤ ctx.p.J * u := by
                    linarith only [hsurv_eq', hsurv_lo']
                  linarith only [h1, h2, h3]
                have habs_le : |Δ - b| ≤ (ctx.p.J + 2 * ctx.p.C) * u + epsBin ctx.p ctx.n := by
                  rw [abs_le]
                  have hLC := ctx.p.L_le_C
                  have hmC := ctx.p.log_m_le_C
                  constructor
                  · have h1 : b - Δ ≤ (ctx.W.L + Real.log (Fintype.card Y : ℝ)) * u := by linarith only [hlarge]
                    have h2 : (ctx.W.L + Real.log (Fintype.card Y : ℝ)) * u ≤ 2 * ctx.p.C * u := by
                      nlinarith only [hLC, hmC, hu0]
                    have h3 : 0 ≤ ctx.p.J * u + epsBin ctx.p ctx.n := by
                      have := ctx.p.J_nonneg; have := epsBin_nonneg ctx.p ctx.n; positivity
                    linarith only [h1, h2, h3]
                  · have h1 : 0 ≤ 2 * ctx.p.C * u := by have := ctx.p.C_pos; positivity
                    linarith only [hΔ_le, hb0, h1]
                have htaylor := psiDE_taylor_upper ctx.p.P_ge_one ctx.p.σ_pos (s0_r - r0) (Δ - b)
                have harg_eq : (s0_r - r0) + (Δ - b) = s' - r' := by linarith only [hdiff_eq]
                rw [harg_eq] at htaylor
                have hu_cl : post.anc' i ∈ activeCloudIndices ctx.p.C seg.st0 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hgu]; rfl⟩,
                    (Finset.mem_filter.mp hu_act).2⟩
                have hslope : |psiDE' ctx.p.P ctx.p.σ (s0_r - r0) - q| ≤ ctx.p.t ^ 62 :=
                  (seg.b0.rankCloud_bin_spec (post.anc' i) hu_cl x0 s0_r k hk1 hkM hgu hru).2
                have hlin : psiDE' ctx.p.P ctx.p.σ (s0_r - r0) * (Δ - b) ≤
                    q * (Δ - b) + ctx.p.t ^ 62 * |Δ - b| := by
                  have h1 : (psiDE' ctx.p.P ctx.p.σ (s0_r - r0) - q) * (Δ - b) ≤
                      |psiDE' ctx.p.P ctx.p.σ (s0_r - r0) - q| * |Δ - b| := by
                    calc (psiDE' ctx.p.P ctx.p.σ (s0_r - r0) - q) * (Δ - b)
                        ≤ |(psiDE' ctx.p.P ctx.p.σ (s0_r - r0) - q) * (Δ - b)| := le_abs_self _
                      _ = |psiDE' ctx.p.P ctx.p.σ (s0_r - r0) - q| * |Δ - b| := abs_mul _ _
                  have h2 := mul_le_mul_of_nonneg_right hslope (abs_nonneg (Δ - b))
                  linarith only [h1, h2]
                set v : ℝ := ctx.p.t ^ 62 * |Δ - b| + (ctx.p.P / (2 * ctx.p.σ)) * (Δ - b) ^ 2
                have hf_le : f ≤ q * (Δ - b) + v := by
                  have hf_def : f = psiDE ctx.p.P ctx.p.σ (s' - r') - psiDE ctx.p.P ctx.p.σ (s0_r - r0) := rfl
                  have hv_def : v = ctx.p.t ^ 62 * |Δ - b| + (ctx.p.P / (2 * ctx.p.σ)) * (Δ - b) ^ 2 := rfl
                  linarith only [htaylor, hlin, hf_def, hv_def]
                have hss := RateChecks.Boundary.small_spend (x := x' - x0) (q := q) (b := b)
                  (z := post.segZ') (y := post.segRealScore' slot) (a := dhBSeg post)
                  (w := epsBin ctx.p ctx.n) (s := res.c) (d := Δ) (f := f) (v := v)
                  (by linarith only [hvirt', hdh1]) (by linarith only [hsurv_eq', hBq_le']) hf_le
                -- Expand `v` using `habs_le` and `dh_small_spend_extra_le`.
                have hsq_le : (Δ - b) ^ 2 ≤ ((ctx.p.J + 2 * ctx.p.C) * u + epsBin ctx.p ctx.n) ^ 2 := by
                  rw [← sq_abs (Δ - b)]
                  exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
                have hPσ_nn : 0 ≤ ctx.p.P / (2 * ctx.p.σ) := by
                  have := ctx.p.P_pos; have := ctx.p.σ_pos; positivity
                have hv_le : v ≤
                    ctx.p.t ^ 62 * (ctx.p.J + 2 * ctx.p.C) * u +
                    (ctx.p.P / (2 * ctx.p.σ)) * ((ctx.p.J + 2 * ctx.p.C) * u) ^ 2 +
                    ctx.p.t ^ 62 * epsBin ctx.p ctx.n +
                    (ctx.p.P / ctx.p.σ) * (ctx.p.J + 2 * ctx.p.C) * ctx.p.H * epsBin ctx.p ctx.n +
                    (ctx.p.P / (2 * ctx.p.σ)) * (epsBin ctx.p ctx.n) ^ 2 := by
                  have hterm1 : ctx.p.t ^ 62 * |Δ - b| ≤
                      ctx.p.t ^ 62 * (ctx.p.J + 2 * ctx.p.C) * u + ctx.p.t ^ 62 * epsBin ctx.p ctx.n := by
                    have hmul := mul_le_mul_of_nonneg_left habs_le (pow_nonneg ctx.p.ht_pos.le 62)
                    linarith only [hmul]
                  have hterm2 : (ctx.p.P / (2 * ctx.p.σ)) * (Δ - b) ^ 2 ≤
                      (ctx.p.P / (2 * ctx.p.σ)) * ((ctx.p.J + 2 * ctx.p.C) * u) ^ 2 +
                      (ctx.p.P / ctx.p.σ) * (ctx.p.J + 2 * ctx.p.C) * ctx.p.H * epsBin ctx.p ctx.n +
                      (ctx.p.P / (2 * ctx.p.σ)) * (epsBin ctx.p ctx.n) ^ 2 := by
                    have h2a := mul_le_mul_of_nonneg_left hsq_le hPσ_nn
                    have hexp : (ctx.p.P / (2 * ctx.p.σ)) * ((ctx.p.J + 2 * ctx.p.C) * u + epsBin ctx.p ctx.n) ^ 2 =
                        (ctx.p.P / (2 * ctx.p.σ)) * ((ctx.p.J + 2 * ctx.p.C) * u) ^ 2 +
                        (ctx.p.P / ctx.p.σ) * (ctx.p.J + 2 * ctx.p.C) * u * epsBin ctx.p ctx.n +
                        (ctx.p.P / (2 * ctx.p.σ)) * (epsBin ctx.p ctx.n) ^ 2 := by
                      have hσne : ctx.p.σ ≠ 0 := ctx.p.σ_pos.ne'
                      field_simp [hσne]; ring
                    have hcross : (ctx.p.P / ctx.p.σ) * (ctx.p.J + 2 * ctx.p.C) * u * epsBin ctx.p ctx.n ≤
                        (ctx.p.P / ctx.p.σ) * (ctx.p.J + 2 * ctx.p.C) * ctx.p.H * epsBin ctx.p ctx.n := by
                      have hc_nn : 0 ≤ (ctx.p.P / ctx.p.σ) * (ctx.p.J + 2 * ctx.p.C) := by
                        have := ctx.p.P_pos; have := ctx.p.σ_pos; have := ctx.p.J_nonneg; have := ctx.p.C_pos; positivity
                      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huH hc_nn) (epsBin_nonneg ctx.p ctx.n)
                    linarith only [h2a, hexp, hcross]
                  have hv_def : v = ctx.p.t ^ 62 * |Δ - b| + (ctx.p.P / (2 * ctx.p.σ)) * (Δ - b) ^ 2 := rfl
                  linarith only [hterm1, hterm2, hv_def]
                have hextra := dh_small_spend_extra_le ctx.p hu0 huH
                have hε_nn := epsBin_nonneg ctx.p ctx.n
                have hper_def : dhPerSegErr ctx.p ctx.n =
                    ctx.W.L * (1 + Real.log (ctx.p.K : ℝ)) / (ctx.n : ℝ) +
                    epsBin ctx.p ctx.n * (2 + ctx.p.t ^ 62) +
                    (ctx.p.P / (2 * ctx.p.σ)) * (epsBin ctx.p ctx.n) ^ 2 +
                    (ctx.p.P / ctx.p.σ) * (ctx.p.J + 2 * ctx.p.C) * ctx.p.H * epsBin ctx.p ctx.n := rfl
                linarith only [hss, hv_le, hextra, hdhB_eq, hper_def, hε_nn]
            have hf_def : f = psiDE ctx.p.P ctx.p.σ (s' - r') - psiDE ctx.p.P ctx.p.σ (s0_r - r0) := rfl
            linarith only [hcost_i_le, hcost_u_eq, ha_mono, hcore_bound, hf_def]
          | avg =>
            -- Case 2: Averaged cloud → cloud.
            simp only [hg1, hgu, hru] at hspec hvirt hsurv hvu hcl
            have hact_avg : slotIsActive seg.b0 post.anc' .avgCloud := ⟨i, hi, hcl⟩
            have hdh1 := dh_eq1_segPost_slot_bound post hact_avg
            have hmult_pos : ∀ m ∈ topSet w0 ctx.T, 0 < mult m := fun m hm => by
              have h1 := hsurv.1 m hm
              rw [hw1_eq m] at h1
              by_contra hnp
              have hz : mult m = 0 := le_antisymm (not_lt.mp hnp) (hmult_nn m)
              rw [hz, mul_zero] at h1; linarith
            have havg_step := (avgTopScore_ge_add_B_avg (n := ctx.n) ctx.hLN.hT1 ctx.hLN.hT_le w0 w1 mult
              hvu.2.2 hmult_pos (fun m _ => hw1_eq m)).2
            have hcost_i_eq : post.endRematch.cost i =
                x' + aBonus ctx.p.t ctx.p.s0 s' + ctx.p.P * s' - 3 * ctx.p.P * ctx.p.σ -
                  avgTopScore ctx.n w1 ctx.T := by
              unfold MatchState.cost; rw [hg1, hspec]; rfl
            have hcost_u_eq : seg.b0.binned.cost (post.anc' i) =
                x0 + aBonus ctx.p.t ctx.p.s0 s0_r + ctx.p.P * s0_r - 3 * ctx.p.P * ctx.p.σ -
                  avgTopScore ctx.n w0 ctx.T := by
              unfold MatchState.cost; rw [hgu, hru]; rfl
            have hε_nn := epsBin_nonneg ctx.p ctx.n
            rw [hsurv.2.1] at hdh1
            linarith only [hcost_i_eq, hcost_u_eq, ha_mono, hvirt, hdh1, havg_step, hdhB_le_full, hε_nn]
    | atom x' =>
      cases hgu : seg.st0.recs[post.anc' i] with
      | atom x0 =>
        cases hru : seg.b0.binned.ref (post.anc' i) with
        | cloud _ => simp [hgu, hru] at hvu
        | atom aref =>
          cases aref with
          | rank k hk1 hkM =>
            -- Case 3a: Rank atom → atom (rank or direct).
            simp only [hg1, hgu, hru] at hspec hvirt hsurv hvu hcl
            obtain ⟨res, hbin_eq, hbranch⟩ := hspec
            have hbin_sp := segEndBinOf_atom_rank_spec ctx.hLN (post.j' - seg.j0) hseg_le
              hmult_nn hmult_le hw1_eq hmult_lo post.hanc_score' (segPost_survival post) hi hgu hru
            obtain ⟨res', hbin_eq', _, _, hsc_ge, _, _, hBq_le, _, _, _, _, _, htop2K⟩ := hbin_sp
            have hres_eq : res' = res := Option.some.inj (hbin_eq'.symm.trans hbin_eq)
            subst res'
            have hact_ra : slotIsActive seg.b0 post.anc' .rankAtom := ⟨i, hi, hcl⟩
            have hdh1 := dh_eq1_segPost_slot_bound post hact_ra
            have hcost_u_eq : seg.b0.binned.cost (post.anc' i) =
                x0 - 6 * ctx.p.t - Real.log (k : ℝ) / (ctx.n : ℝ) - rankScore ctx.n w0 k hk1 hkM := by
              unfold MatchState.cost; rw [hgu, hru]; rfl
            have hcost_i_le : post.endRematch.cost i ≤
                x' - 6 * ctx.p.t - Real.log (res.k' : ℝ) / (ctx.n : ℝ) -
                  (rankScore ctx.n w0 k hk1 hkM + res.c) := by
              rcases hbranch with ⟨_, href1⟩ | ⟨hltσ, msg, hmsg, href1⟩
              · unfold MatchState.cost; rw [hg1, href1]; unfold rankAtomCost; linarith only [hsc_ge]
              · unfold MatchState.cost; rw [hg1, href1]; unfold directAtomCost
                have h2K := (htop2K msg hmsg).2
                linarith only [hltσ, h2K, ctx.p.σ_pos]
            rw [hsurv.2.1] at hdh1
            linarith only [hcost_i_le, hcost_u_eq, hvirt, hdh1, hBq_le, hdhB_le_full]
          | direct msg =>
            -- Case 3b: Direct atom → direct atom.
            simp only [hg1, hgu, hru] at hspec hvirt hsurv hvu hcl
            have hact_d : slotIsActive seg.b0 post.anc' (seg.b0.slotOf (post.anc' i)) := ⟨i, hi, rfl⟩
            have hdh1 := dh_eq1_segPost_slot_bound post hact_d
            have hmult_pos : 0 < mult msg := by
              have h1 := hsurv.1; rw [hw1_eq msg] at h1
              by_contra hnp
              have hz : mult msg = 0 := le_antisymm (not_lt.mp hnp) (hmult_nn msg)
              rw [hz, mul_zero] at h1; linarith
            have hsc_eq : realScore ctx.n w1 msg = realScore ctx.n w0 msg + B_dir ctx.n mult msg := by
              unfold realScore B_dir
              rw [hw1_eq msg, Real.log_mul hvu.ne' hmult_pos.ne', add_div]
            have hcost_i_eq : post.endRematch.cost i =
                x' - 6 * ctx.p.t - 2 * ctx.p.σ - realScore ctx.n w1 msg := by
              unfold MatchState.cost; rw [hg1, hspec]; rfl
            have hcost_u_eq : seg.b0.binned.cost (post.anc' i) =
                x0 - 6 * ctx.p.t - 2 * ctx.p.σ - realScore ctx.n w0 msg := by
              unfold MatchState.cost; rw [hgu, hru]; rfl
            have hε_nn := epsBin_nonneg ctx.p ctx.n
            rw [hsurv.2] at hdh1
            linarith only [hcost_i_eq, hcost_u_eq, hsc_eq, hvirt, hdh1, hdhB_le_full, hε_nn]
      | cloud x0 s0_r =>
        have hx_le : x' ≤ x0 := by simpa [hg1, hgu, TrackA.Record.score] using hscore_le
        have hs0_nn : 0 ≤ s0_r := seg.st0.rate_nonneg_of_get (post.anc' i) hgu
        have ha_nn : 0 ≤ aBonus ctx.p.t ctx.p.s0 s0_r := aBonus_nonneg ctx.p.ht_pos.le ctx.p.s0_pos s0_r
        cases hru : seg.b0.binned.ref (post.anc' i) with
        | atom _ => simp [hgu, hru] at hvu
        | cloud cref =>
          cases cref with
          | rank k hk1 hkM =>
            -- Case 4: Newborn atom from rank cloud (`RateChecks.Boundary.newborn_cost`, drift ≤ 0).
            simp only [hg1, hgu, hru] at hspec hvirt hsurv hvu hcl
            obtain ⟨res, hbin_eq, hbranch⟩ := hspec
            have hbin_sp := segEndBinOf_cloud_rank_spec ctx.hLN (post.j' - seg.j0) hseg_le
              hmult_nn hmult_le hw1_eq hmult_lo post.hanc_score' (segPost_survival post) hi hgu hru
            obtain ⟨res', hbin_eq', hk'_le, _, hsc_ge, hc_lo, hc_le0, hBq_le, _, _, _, _, _, htop2K⟩ := hbin_sp
            have hres_eq : res' = res := Option.some.inj (hbin_eq'.symm.trans hbin_eq)
            subst res'
            set slot := seg.b0.slotOf (post.anc' i)
            set q := seg.b0.priceOf slot
            have hpb := seg.b0.price_bounds slot
            set r0 : ℝ := Real.log (k : ℝ) / (ctx.n : ℝ)
            set r' : ℝ := Real.log (res.k' : ℝ) / (ctx.n : ℝ)
            set Δ : ℝ := r0 - r'
            have hBq_le' : B_q ctx.n q (topSet w0 k) mult - epsBin ctx.p ctx.n ≤ res.c - q * Δ := hBq_le
            have hc_lo' : -ctx.W.L * u_real ≤ res.c := hc_lo
            have hsurv_eq' : post.segRealScore' slot = B_q ctx.n q (topSet w0 k) mult := hsurv.2.1
            have hsurv_lo' : -ctx.p.J * u ≤ post.segRealScore' slot := hsurv.2.2
            have hΔ_le : Δ ≤ 3 * ctx.p.t := by
              have hΔ_le1 : Δ ≤ ctx.p.J * ctx.p.H + epsBin ctx.p ctx.n := by
                have h1 : q * Δ ≤ -B_q ctx.n q (topSet w0 k) mult + epsBin ctx.p ctx.n := by
                  linarith only [hBq_le', hc_le0]
                have hΔ0 : 0 ≤ Δ := by
                  have hk'1 := res.hk'1
                  have hk'pos : (0 : ℝ) < (res.k' : ℝ) := by exact_mod_cast (show 0 < res.k' by omega)
                  have hkleR : (res.k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'_le
                  have hlog := Real.log_le_log hk'pos hkleR
                  have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
                  dsimp only [Δ, r0, r']; linarith only [hdiv]
                have h2 : Δ ≤ q * Δ := by nlinarith only [hpb.1, hΔ0]
                have h3 : -B_q ctx.n q (topSet w0 k) mult ≤ ctx.p.J * ctx.p.H := by
                  have hmul := mul_le_mul_of_nonneg_left huH ctx.p.J_nonneg
                  linarith only [hsurv_eq', hsurv_lo', hmul]
                linarith only [h1, h2, h3]
              have hbin := ctx.hLN.hbin
              have hσ_le : ctx.p.σ / 4 ≤ 3 * ctx.p.t := by
                have h10 := ctx.p.pow_le_t (b := 10) (by omega)
                unfold TrackBParams.σ; linarith only [h10, ctx.p.ht_pos]
              linarith only [hΔ_le1, hbin, hσ_le]
            have hz_c_le : post.segZ' - res.c ≤ ctx.p.t := by
              have hz_le : post.segZ' ≤ ctx.p.C * ctx.p.H := by
                have h2 := mul_le_mul ctx.p.log_m_le_C huH hu0 ctx.p.C_pos.le
                linarith only [hz_u, h2]
              have hnc_le : -res.c ≤ ctx.p.C * ctx.p.H := by
                have h1 : -res.c ≤ ctx.W.L * u_real := by linarith only [hc_lo']
                have h2 : ctx.W.L * u_real ≤ ctx.p.C * ctx.p.H :=
                  mul_le_mul ctx.p.L_le_C (hureal_le.trans huH) (by positivity) ctx.p.C_pos.le
                linarith only [h1, h2]
              have h2CH : 2 * (ctx.p.C * ctx.p.H) ≤ ctx.p.t := by
                have hCt := ctx.p.C_mul_t_le_one
                have ht58 : ctx.p.t ^ 58 ≤ (1 / 100 : ℝ) :=
                  (ctx.p.pow_le_t (b := 58) (by omega)).trans ctx.p.t_le_inv_100
                unfold TrackBParams.H
                have hpow : 2 * (ctx.p.C * ctx.p.t ^ 60) = 2 * (ctx.p.C * ctx.p.t) * (ctx.p.t ^ 58 * ctx.p.t) := by ring
                have h1 : ctx.p.t ^ 58 * ctx.p.t ≤ (1 / 100 : ℝ) * ctx.p.t :=
                  mul_le_mul_of_nonneg_right ht58 ctx.p.ht_pos.le
                have h2 : 0 ≤ ctx.p.t ^ 58 * ctx.p.t := mul_nonneg (pow_nonneg ctx.p.ht_pos.le 58) ctx.p.ht_pos.le
                rw [hpow]
                nlinarith only [hCt, h1, h2, ctx.p.ht_pos]
              linarith only [hz_le, hnc_le, h2CH]
            have hcost_i_le : post.endRematch.cost i ≤
                x' - 6 * ctx.p.t - (r0 - Δ) - (rankScore ctx.n w0 k hk1 hkM + res.c) := by
              have hr'_eq : r0 - Δ = r' := by dsimp [Δ]; ring
              rw [hr'_eq]; dsimp only [r']
              rcases hbranch with ⟨_, href1⟩ | ⟨hltσ, msg, hmsg, href1⟩
              · unfold MatchState.cost; rw [hg1, href1]; unfold rankAtomCost; linarith only [hsc_ge]
              · unfold MatchState.cost; rw [hg1, href1]; unfold directAtomCost
                have h2K := (htop2K msg hmsg).2
                linarith only [hltσ, h2K, ctx.p.σ_pos]
            have hcost_u_eq : seg.b0.binned.cost (post.anc' i) =
                (x0 + aBonus ctx.p.t ctx.p.s0 s0_r) + psiDE ctx.p.P ctx.p.σ (s0_r - r0) -
                  rankScore ctx.n w0 k hk1 hkM := by
              unfold MatchState.cost; rw [hgu, hru]; unfold rankCloudCost; ring
            have hpsi_ge : -r0 ≤ psiDE ctx.p.P ctx.p.σ (s0_r - r0) := by
              have hlin := psiDE_ge_linear ctx.p.P_ge_one ctx.p.σ_pos (s0_r - r0)
              linarith only [hlin, hs0_nn]
            have hnb := RateChecks.Boundary.newborn_cost (t := ctx.p.t) (r := Δ) (z := post.segZ' - res.c)
              (d := r0) (f := psiDE ctx.p.P ctx.p.σ (s0_r - r0)) (X := x')
              (x := x0 + aBonus ctx.p.t ctx.p.s0 s0_r) (Y := rankScore ctx.n w0 k hk1 hkM)
              ctx.p.ht_pos.le hΔ_le hz_c_le hpsi_ge (by linarith only [hx_le, ha_nn])
            linarith only [hcost_i_le, hcost_u_eq, hnb, hdrift_nn]
          | avg =>
            -- Case 5: Newborn atom from averaged cloud (drift ≤ 0).
            simp only [hg1, hgu, hru] at hspec hvirt hsurv hvu hcl
            obtain ⟨msg, hmsg, href1⟩ := hspec
            have hmult_pos : ∀ m ∈ topSet w0 ctx.T, 0 < mult m := fun m hm => by
              have h1 := hsurv.1 m hm
              rw [hw1_eq m] at h1
              by_contra hnp
              have hz : mult m = 0 := le_antisymm (not_lt.mp hnp) (hmult_nn m)
              rw [hz, mul_zero] at h1; linarith
            have havg_step := avgTopScore_ge_add_B_avg (n := ctx.n) ctx.hLN.hT1 ctx.hLN.hT_le w0 w1 mult
              hvu.2.2 hmult_pos (fun m _ => hw1_eq m)
            have hw1_lo : ∀ m ∈ topSet w1 ctx.T, ctx.W.minPos ^ ctx.n ≤ w1 m := fun m hm => by
              have hpos_m := havg_step.1 m hm
              have hpow_j := prefixProb_pos_ge_minPos_pow ctx.W ctx.enc m post.j' (post.hj'.trans hs_lt) post.yPref' hpos_m
              have hpow_n : ctx.W.minPos ^ ctx.n ≤ ctx.W.minPos ^ post.j' :=
                pow_le_pow_of_le_one ctx.W.minPos_pos.le ctx.W.minPos_le_one (post.hj'.trans hs_lt)
              exact hpow_n.trans hpow_j
            have h2K_ge := realScore_top2K_ge_avgTopScore_sub ctx.W ctx.hLN.hn ctx.p.K_pos
              ctx.hLN.hT_ge ctx.hLN.hT_le w1
              (fun m => prefixProb_nonneg ctx.W ctx.enc m post.j' (post.hj'.trans hs_lt) post.yPref')
              (fun m => prefixProb_le_one ctx.W ctx.enc m post.j' (post.hj'.trans hs_lt) post.yPref')
              hw1_lo msg hmsg
            have hcost_i_eq : post.endRematch.cost i =
                x' - 6 * ctx.p.t - 2 * ctx.p.σ - realScore ctx.n w1 msg := by
              unfold MatchState.cost; rw [hg1, href1]; rfl
            have hcost_u_eq : seg.b0.binned.cost (post.anc' i) =
                x0 + aBonus ctx.p.t ctx.p.s0 s0_r + ctx.p.P * s0_r - 3 * ctx.p.P * ctx.p.σ -
                  avgTopScore ctx.n w0 ctx.T := by
              unfold MatchState.cost; rw [hgu, hru]; rfl
            have h3Pσ : 3 * ctx.p.P * ctx.p.σ ≤ ctx.p.t := by
              have ht100 := ctx.p.t_le_inv_100
              unfold TrackBParams.P TrackBParams.σ
              have hne : ctx.p.t ≠ 0 := ctx.p.ht_pos.ne'
              have heq : 3 * (1 / ctx.p.t ^ 8) * ctx.p.t ^ 10 = 3 * ctx.p.t ^ 2 := by
                field_simp [hne]
              rw [heq]; nlinarith only [ht100, ctx.p.ht_pos]
            have hz_le_t : post.segZ' ≤ ctx.p.t := by
              have h2 := mul_le_mul ctx.p.log_m_le_C huH hu0 ctx.p.C_pos.le
              linarith only [hz_u, h2, hCH_le_t]
            have hLu_le_t : ctx.W.L * u ≤ ctx.p.t := by
              have h1 := mul_le_mul ctx.p.L_le_C huH hu0 ctx.p.C_pos.le
              linarith only [h1, hCH_le_t]
            have hPs0_nn : 0 ≤ ctx.p.P * s0_r := mul_nonneg ctx.p.P_pos.le hs0_nn
            have hsurv_eq' : post.segRealScore' .avgCloud = B_avg ctx.n (topSet w0 ctx.T) mult := hsurv.2.1
            have hsurv_lo' : -ctx.W.L * u ≤ post.segRealScore' .avgCloud := hsurv.2.2
            have hB_lo : -(ctx.W.L * u) ≤ B_avg ctx.n (topSet w0 ctx.T) mult := by
              linarith only [hsurv_eq', hsurv_lo']
            linarith only [hcost_i_eq, hcost_u_eq, hx_le, ha_nn, hPs0_nn, h3Pσ, hz_le_t, hLu_le_t,
              hB_lo, havg_step.2, h2K_ge, ctx.hLN.hKL_T, ctx.p.σ_pos, ctx.p.ht_pos, hdrift_nn]
  -- Maximize over active `i ∈ activeIndices C post.st'`.
  have hmax_le : post.endRematch.maxCost ≤
      seg.m0_raw.maxCost + ctx.p.P * ctx.p.w +
      360 * ctx.p.C ^ 2 * ctx.p.t * u +
      (1 + Real.log (Fintype.card Y : ℝ)) * post.segOneSubPGo' +
      post.segErr + dhPerSegErr ctx.p ctx.n - post.segZ' := by
    rw [MatchState.maxCost_le_iff _ hne']
    intro i hi
    have hu_act : post.anc' i ∈ activeIndices ctx.p.C seg.st0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (post.hanc_score' i)⟩
    have hc_u : seg.b0.binned.cost (post.anc' i) ≤ seg.b0.binned.maxCost :=
      seg.b0.binned.cost_le_maxCost hu_act
    have hb0 := seg.hb0_cost
    have hi_le := hstep_cost i hi
    linarith only [hc_u, hb0, hi_le]
  linarith only [hmax_le]

/-! ### 3. Active-Core Propagation and DH §5 Cross-Segment Telescoping -/

lemma SimState.completedSteps_eq_of_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (sim : SimState ctx s hs)
    {hs_lt : s < ctx.n} {seg : SegData ctx s hs sim.st sim.j sim.hj sim.yPref}
    (hph : sim.phase = .running hs_lt seg) :
    sim.completedSteps = seg.s0 :=
  sim.hcompletedSteps_run hs_lt seg hph

lemma SimState.completedOneSubPGo_add_eq_of_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (sim : SimState ctx s hs)
    {hs_lt : s < ctx.n} {seg : SegData ctx s hs sim.st sim.j sim.hj sim.yPref}
    (hph : sim.phase = .running hs_lt seg) :
    sim.completedOneSubPGo + seg.segOneSubPGo = sim.cumOneSubPGo :=
  sim.hcompletedOneSubPGo_run hs_lt seg hph

lemma SimState.cumZ_eq_of_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (sim : SimState ctx s hs)
    {hs_lt : s < ctx.n} {seg : SegData ctx s hs sim.st sim.j sim.hj sim.yPref}
    (hph : sim.phase = .running hs_lt seg) :
    sim.cumZ = seg.cumZ0 + seg.segZ :=
  sim.hcumZ_seg hs_lt seg hph

lemma SimState.uncountedVirtEnt_eq_zero_of_finishedNormal {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (sim : SimState ctx s hs)
    {hs_eq : s = ctx.n}
    {m : MatchState ctx.p ctx.n ctx.M ctx.T sim.st (realWeights ctx sim.j (sim.hj.trans hs) sim.yPref)}
    (hph : sim.phase = .finishedNormal hs_eq m) :
    sim.uncountedVirtEnt = 0 :=
  sim.huncounted_zero_norm hs_eq m hph

lemma SimState.j_add_cumPause_eq_of_finishedNormal {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (sim : SimState ctx s hs)
    {hs_eq : s = ctx.n}
    {m : MatchState ctx.p ctx.n ctx.M ctx.T sim.st (realWeights ctx sim.j (sim.hj.trans hs) sim.yPref)}
    (hph : sim.phase = .finishedNormal hs_eq m) :
    sim.j + sim.cumPause = s :=
  sim.hcumPause_norm hs_eq m hph

/-- Backward propagation of `hasActiveCore` from `s = n` to every prefix `s ≤ n`. -/
lemma simAt_hasActiveCore {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    ∀ (k s : ℕ) (hsk : s + k = ctx.n),
      hasActiveCore ctx.p.C (simAt ctx ω s (by omega)).st
  | 0, s, hsk => by
    have hsn : s = ctx.n := by omega
    subst hsn
    exact finalState_hasActiveCore ctx ω
  | k + 1, s, hsk => by
    have hs_lt : s < ctx.n := by omega
    have hnext := simAt_hasActiveCore ctx ω k (s + 1) (by omega)
    have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
    have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
    set sim := simAt ctx ω s hs_lt.le
    have hnext' : hasActiveCore ctx.p.C (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).st := hnext
    cases hph : sim.phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hs_lt hs_eq)
    | finishedEarly _ _ _ _ =>
      rw [stepSimState_eq_early ctx hs_lt sim (ω ⟨s, hs_lt⟩) hph] at hnext'
      exact hasActiveCore_of_reorg ctx.p.C (maxStrategyUncons hs_lt sim.strat).1
        (hasActiveCore_of_update hpos_sm ctx.p.C hh_nn _ hnext')
    | running _ seg =>
      rw [stepSimState_eq_running ctx hs_lt sim (ω ⟨s, hs_lt⟩) hph] at hnext'
      set post := stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩)
      have hst_core : hasActiveCore ctx.p.C post.st' := hnext'
      rw [post.hst'] at hst_core
      exact hasActiveCore_of_reorg ctx.p.C post.info.reorg
        (hasActiveCore_of_update hpos_sm ctx.p.C hh_nn post.upd hst_core)

lemma boundaryPot_initSimState_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) :
    boundaryPot (initSimState ctx) ≤ 3 * ctx.p.t := by
  have hw0 : realWeights ctx 0 (Nat.zero_le ctx.n) Fin.elim0 = fun _ => 1 := by
    funext m; simp [realWeights, prefixProb]
  have h1 : boundaryPot (initSimState ctx) =
      (initMatchState ctx.p ctx.hLN.hM1 ctx.hLN.hT1 ctx.hLN.hT_le (n := ctx.n)).maxCost := by
    unfold boundaryPot initSimState startFreshSegData; dsimp only
    rw [add_zero]
    have hgen : ∀ (w' : Fin ctx.M → ℝ) (h : w' = fun _ => 1),
        (h ▸ initMatchState ctx.p ctx.hLN.hM1 ctx.hLN.hT1 ctx.hLN.hT_le (n := ctx.n) :
          MatchState ctx.p ctx.n ctx.M ctx.T (TrackA.initState ctx.p.K ctx.p.K_pos ctx.R ctx.p.hR) w').maxCost =
        (initMatchState ctx.p ctx.hLN.hM1 ctx.hLN.hT1 ctx.hLN.hT_le (n := ctx.n)).maxCost := by
      intro w' h; subst h; rfl
    exact hgen _ hw0
  rw [h1]
  have h2 := initMatchState_cost_le ctx.p ctx.hLN.hM1 ctx.hLN.hT1 ctx.hLN.hT_le (n := ctx.n)
  linarith [ctx.hLN.hRn_close]

/-- **DH §5 Pathwise Prefix Telescoping**: bounds `boundaryPot (simAt ctx ω s hs)` for all `s ≤ n`. -/
lemma dh_eq5_prefix_boundaryPot_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    ∀ (s : ℕ) (hs : s ≤ ctx.n),
      let sim := simAt ctx ω s hs
      boundaryPot sim ≤
        boundaryPot (initSimState ctx) +
        (sim.completedSegs : ℝ) * (ctx.p.P * ctx.p.w + dhPerSegErr ctx.p ctx.n) +
        360 * ctx.p.C ^ 2 * ctx.p.t * ((sim.completedSteps : ℝ) / (ctx.n : ℝ)) +
        (1 + Real.log (Fintype.card Y : ℝ)) * sim.completedOneSubPGo +
        sim.cumSegErr
  | 0, _ => by
    dsimp only [simAt, runPrefix]
    have h0 : (initSimState ctx).completedSegs = 0 := rfl
    have h1 : (initSimState ctx).completedSteps = 0 := rfl
    have h2 : (initSimState ctx).completedOneSubPGo = 0 := rfl
    have h3 : (initSimState ctx).cumSegErr = 0 := rfl
    rw [h0, h1, h2, h3]; simp
  | s + 1, hs => by
    have hs_lt : s < ctx.n := hs
    have ih := dh_eq5_prefix_boundaryPot_le ctx ω s hs_lt.le
    dsimp only at ih ⊢
    rw [simAt_succ]
    set sim := simAt ctx ω s hs_lt.le
    have hcore_next : hasActiveCore ctx.p.C (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).st :=
      simAt_hasActiveCore ctx ω (ctx.n - (s + 1)) (s + 1) (by omega)
    cases hph : sim.phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hs_lt hs_eq)
    | finishedEarly st_t m hD hcore_imp =>
      have hstep := stepSimState_eq_early ctx hs_lt sim (ω ⟨s, hs_lt⟩) hph
      have hbp_eq : boundaryPot (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)) = boundaryPot sim := by
        rw [hstep]; unfold boundaryPot; rw [hph]; rfl
      have hcs_eq : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).completedSegs = sim.completedSegs := by
        rw [hstep]; rfl
      have hcst_eq : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).completedSteps = sim.completedSteps := by
        rw [hstep]; rfl
      have hcp_eq : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).completedOneSubPGo = sim.completedOneSubPGo := by
        rw [hstep]; rfl
      have hce_eq : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).cumSegErr = sim.cumSegErr := by
        rw [hstep]; rfl
      rw [hbp_eq, hcs_eq, hcst_eq, hcp_eq, hce_eq]
      exact ih
    | running _ seg =>
      let post := stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩)
      have hstep : stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩) =
          stepSimStateRunningOfPost ctx hs_lt sim (ω ⟨s, hs_lt⟩) seg hph post :=
        stepSimState_eq_running ctx hs_lt sim (ω ⟨s, hs_lt⟩) hph
      have hbp_old : boundaryPot sim = seg.m0_raw.maxCost + seg.cumZ0 := by
        unfold boundaryPot; rw [hph]
      by_cases hend : segShouldEnd post
      · have hne' : (activeIndices ctx.p.C post.st').Nonempty := by
          apply activeIndices_nonempty_of_core
          rw [hstep] at hcore_next
          exact hcore_next
        have hdrift := dh_segPost_cost_drift_le post hne'
        have hcs_old : sim.completedSegs = seg.segIdx := sim.completedSegs_eq_of_running hph
        have hcst_old : sim.completedSteps = seg.s0 := sim.completedSteps_eq_of_running hph
        have hcp_old : sim.completedOneSubPGo + seg.segOneSubPGo = sim.cumOneSubPGo :=
          sim.completedOneSubPGo_add_eq_of_running hph
        have hcz_old : sim.cumZ = seg.cumZ0 + seg.segZ := sim.cumZ_eq_of_running hph
        have hbp_new : boundaryPot (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)) =
            post.endRematch.maxCost + (seg.cumZ0 + post.segZ') := by
          rw [hstep]; unfold boundaryPot stepSimStateRunningOfPost; dsimp only
          by_cases hlast : s + 1 = ctx.n
          · simp only [hend, hlast, ↓reduceDIte]
            change post.endRematch.maxCost + (sim.cumZ + 1 / (ctx.n : ℝ) * post.info.stepZ (ω ⟨s, hs_lt⟩)) =
              post.endRematch.maxCost + (seg.cumZ0 + post.segZ')
            rw [post.hsegZ'_eq, hcz_old]; ring
          · by_cases hbig : 10 * ctx.p.C ≤ post.endRematch.maxCost
            · simp only [hend, hlast, hbig, ↓reduceDIte]
              change post.endRematch.maxCost + (sim.cumZ + 1 / (ctx.n : ℝ) * post.info.stepZ (ω ⟨s, hs_lt⟩)) =
                post.endRematch.maxCost + (seg.cumZ0 + post.segZ')
              rw [post.hsegZ'_eq, hcz_old]; ring
            · simp only [hend, hlast, hbig, ↓reduceDIte]
              rw [mkNewSeg_m0_raw_maxCost, mkNewSeg_cumZ0, post.hsegZ'_eq, hcz_old]; ring
        have hcs_new : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).completedSegs = sim.completedSegs + 1 := by
          rw [hcs_old, hstep]; dsimp only [stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
        have hcst_new : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).completedSteps = s + 1 := by
          rw [hstep]; dsimp only [stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
        have hcp_new : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).completedOneSubPGo =
            sim.completedOneSubPGo + post.segOneSubPGo' := by
          have h1 : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).completedOneSubPGo =
              sim.cumOneSubPGo + (1 / (ctx.n : ℝ)) * (1 - post.info.pGo) := by
            rw [hstep]; dsimp only [stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
          rw [h1, post.hsegOneSubPGo'_eq, ← hcp_old]; ring
        have hce_new : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).cumSegErr = sim.cumSegErr + post.segErr := by
          rw [hstep]; dsimp only [stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
        have hsteps_add : ((s + 1 : ℕ) : ℝ) / (ctx.n : ℝ) =
            (sim.completedSteps : ℝ) / (ctx.n : ℝ) + ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) := by
          rw [hcst_old, ← add_div]
          congr 1
          have hnat : seg.s0 + ((s + 1) - seg.s0) = s + 1 := by have := seg.hs0; omega
          exact_mod_cast hnat.symm
        rw [hbp_new, hcs_new, hcst_new, hcp_new, hce_new, Nat.cast_add, Nat.cast_one, hsteps_add]
        rw [hbp_old] at ih
        linarith
      · have hbp_eq : boundaryPot (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)) = boundaryPot sim := by
          rw [hbp_old, hstep]; unfold boundaryPot stepSimStateRunningOfPost; dsimp only
          simp only [hend, ↓reduceDIte]; rfl
        have hcs_eq : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).completedSegs = sim.completedSegs := by
          rw [hstep]; dsimp only [stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
        have hcst_eq : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).completedSteps = sim.completedSteps := by
          rw [hstep]; dsimp only [stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
        have hcp_eq : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).completedOneSubPGo = sim.completedOneSubPGo := by
          rw [hstep]; dsimp only [stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
        have hce_eq : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).cumSegErr = sim.cumSegErr := by
          rw [hstep]; dsimp only [stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
        rw [hbp_eq, hcs_eq, hcst_eq, hcp_eq, hce_eq]
        exact ih

/-- **DH §5 Pathwise Terminal Potential Bound** at `s = n`. -/
lemma dh_eq5_pathwise_boundaryPot_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    boundaryPot (finalState ctx ω) ≤
      7 * ctx.p.t +
      360 * ctx.p.C ^ 2 * ctx.p.t +
      (Nseg ctx.p : ℝ) * dhPerSegErr ctx.p ctx.n +
      (1 + Real.log (Fintype.card Y : ℝ)) * (finalState ctx ω).cumOneSubPGo +
      (finalState ctx ω).cumSegErr := by
  have hpref := dh_eq5_prefix_boundaryPot_le ctx ω ctx.n le_rfl
  dsimp only at hpref
  change boundaryPot (finalState ctx ω) ≤
      boundaryPot (initSimState ctx) +
      ((finalState ctx ω).completedSegs : ℝ) * (ctx.p.P * ctx.p.w + dhPerSegErr ctx.p ctx.n) +
      360 * ctx.p.C ^ 2 * ctx.p.t * (((finalState ctx ω).completedSteps : ℝ) / (ctx.n : ℝ)) +
      (1 + Real.log (Fintype.card Y : ℝ)) * (finalState ctx ω).completedOneSubPGo +
      (finalState ctx ω).cumSegErr at hpref
  have hinit := boundaryPot_initSimState_le ctx
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  have hseg_le : ((finalState ctx ω).completedSegs : ℝ) ≤ (Nseg ctx.p : ℝ) := by
    exact_mod_cast (finalState ctx ω).hcompletedSegs
  have hpw_nn : 0 ≤ ctx.p.P * ctx.p.w + dhPerSegErr ctx.p ctx.n := by
    have := ctx.p.P_pos; have := ctx.p.w_pos; have := dhPerSegErr_nonneg ctx.p ctx.n; positivity
  have hNpw : (Nseg ctx.p : ℝ) * (ctx.p.P * ctx.p.w) ≤ 4 * ctx.p.t := by
    have h1 := Nseg_cast_le_Nstar ctx.p
    have h2 := ctx.p.Nstar_mul_P_mul_w
    have ht12 := ctx.p.pow_le_t (b := 12) (by omega)
    have h3 : (Nseg ctx.p : ℝ) * (ctx.p.P * ctx.p.w) ≤ ctx.p.Nstar * (ctx.p.P * ctx.p.w) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg ctx.p.P_pos.le ctx.p.w_pos.le)
    linarith [show ctx.p.Nstar * (ctx.p.P * ctx.p.w) = ctx.p.Nstar * ctx.p.P * ctx.p.w by ring]
  have hsteps_le : (((finalState ctx ω).completedSteps : ℝ) / (ctx.n : ℝ)) ≤ 1 :=
    (div_le_one hn_pos).mpr (by exact_mod_cast (finalState ctx ω).hcompletedSteps)
  have h360_nn : 0 ≤ 360 * ctx.p.C ^ 2 * ctx.p.t := by
    have := ctx.p.C_pos; have := ctx.p.ht_pos; positivity
  have hlogm_nn : 0 ≤ 1 + Real.log (Fintype.card Y : ℝ) := by
    linarith [Real.log_nonneg ctx.p.cardY_ge_one]
  have hpgo_le := mul_le_mul_of_nonneg_left (finalState ctx ω).hcompletedOneSubPGo_le hlogm_nn
  have hseg_mul := mul_le_mul_of_nonneg_right hseg_le hpw_nn
  have hst_mul := mul_le_mul_of_nonneg_left hsteps_le h360_nn
  linarith

/-- **DH §5 Expected Boundary Potential Bound**:
    `E[boundaryPot (finalState ctx ω)]` bounded via DG pause budget + DF §6 martingale `L¹` bound. -/
theorem dh_eq5_expected_boundaryPot_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) :
    ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * boundaryPot (finalState ctx ω) ≤
      7 * ctx.p.t +
      360 * ctx.p.C ^ 2 * ctx.p.t +
      (Nseg ctx.p : ℝ) * dhPerSegErr ctx.p ctx.n +
      (1 + Real.log (Fintype.card Y : ℝ)) *
        (14 * ctx.p.C ^ 2 * ctx.p.t + pauseErr ctx.p ctx.n) +
      (Nseg ctx.p : ℝ) * (Fintype.card (RefSlot ctx.R ctx.p.w ctx.p.K) : ℝ) *
        (2 * (ctx.p.A + ctx.p.J + 3 * ctx.p.C)) / Real.sqrt (ctx.n : ℝ) := by
  have hsum : ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * boundaryPot (finalState ctx ω) ≤
      (7 * ctx.p.t + 360 * ctx.p.C ^ 2 * ctx.p.t + (Nseg ctx.p : ℝ) * dhPerSegErr ctx.p ctx.n) +
      (1 + Real.log (Fintype.card Y : ℝ)) *
        (∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * (finalState ctx ω).cumOneSubPGo) +
      (∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * (finalState ctx ω).cumSegErr) := by
    calc ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * boundaryPot (finalState ctx ω)
        ≤ ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω *
            ((7 * ctx.p.t + 360 * ctx.p.C ^ 2 * ctx.p.t + (Nseg ctx.p : ℝ) * dhPerSegErr ctx.p ctx.n) +
             (1 + Real.log (Fintype.card Y : ℝ)) * (finalState ctx ω).cumOneSubPGo +
             (finalState ctx ω).cumSegErr) :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
            (by linarith [dh_eq5_pathwise_boundaryPot_le ctx ω]) ((coupledDist ctx).nonneg ω))
      _ = _ := by
          have h1 : ∀ ω : CoupledSpace X Y ctx.n,
              coupledDist ctx ω *
                ((7 * ctx.p.t + 360 * ctx.p.C ^ 2 * ctx.p.t + (Nseg ctx.p : ℝ) * dhPerSegErr ctx.p ctx.n) +
                 (1 + Real.log (Fintype.card Y : ℝ)) * (finalState ctx ω).cumOneSubPGo +
                 (finalState ctx ω).cumSegErr) =
              coupledDist ctx ω *
                (7 * ctx.p.t + 360 * ctx.p.C ^ 2 * ctx.p.t + (Nseg ctx.p : ℝ) * dhPerSegErr ctx.p ctx.n) +
              (1 + Real.log (Fintype.card Y : ℝ)) * (coupledDist ctx ω * (finalState ctx ω).cumOneSubPGo) +
              coupledDist ctx ω * (finalState ctx ω).cumSegErr := fun ω => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            (coupledDist ctx).sum_eq_one, one_mul]
  have hpgo : ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * (finalState ctx ω).cumOneSubPGo ≤
      14 * ctx.p.C ^ 2 * ctx.p.t + pauseErr ctx.p ctx.n := by
    rw [expected_cumOneSubPGo_eq_pauseFrac ctx]
    exact expected_pauseFrac_le_explicit ctx
  have herr := expected_cumSegErr_le ctx
  have hlogm_nn : 0 ≤ 1 + Real.log (Fintype.card Y : ℝ) := by
    linarith [Real.log_nonneg ctx.p.cardY_ge_one]
  linarith [mul_le_mul_of_nonneg_left hpgo hlogm_nn]

/-! ### 4. DH §6 Terminal Comparison (Normal & Early Termination) -/

private lemma terminalVal_le_of_upperVal_le {K : ℕ} {R : ℝ} (st : TrackA.GameState K)
    (hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ R) :
    TrackA.terminalVal st ≤ R := by
  have hcm : TrackA.cloudMax st ≤ R :=
    Finset.sup'_le _ _ (fun i _ => hupper i)
  unfold TrackA.terminalVal TrackA.secondMax
  split_ifs with hap
  · refine max_le hcm (Finset.sup'_le _ _ (fun p hp => ?_))
    have hp1_at : (st.recs[p.1]).isCloud = false := (Finset.mem_filter.mp hp).2.2.1
    have hsc_eq : (st.recs[p.1]).score = (st.recs[p.1]).upperVal := by
      cases hg : st.recs[p.1] with
      | atom _ => rfl
      | cloud _ _ => rw [hg] at hp1_at; cases hp1_at
    exact (min_le_left _ _).trans (hsc_eq ▸ hupper p.1)
  · exact hcm

private lemma tailMass_ge_half_mul_rankWeight {M : ℕ} {w : Fin M → ℝ}
    (hnn : ∀ i, 0 ≤ w i) {k : ℕ} (hk2 : 2 ≤ k) (hkM : k ≤ M) :
    ((k : ℝ) / 2) * rankWeight w k (by omega) hkM ≤ tailMass w := by
  have hM : 0 < M := by omega
  have hm0_top : ∀ j, w j ≤ w (descPerm w ⟨0, hM⟩) := fun j => by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      descPerm_antitone w (show (⟨0, hM⟩ : Fin M) ≤ (descPerm w).symm j from Nat.zero_le _)
  rw [tailMass_eq_sum_erase_sup hM w hm0_top]
  let S_rest : Finset (Fin M) :=
    (Finset.univ.filter (fun r : Fin M => 1 ≤ r.1 ∧ r.1 < k)).image (descPerm w)
  have hsub : S_rest ⊆ Finset.univ.erase (descPerm w ⟨0, hM⟩) := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    have hr1 : 1 ≤ r.1 := (Finset.mem_filter.mp hr).2.1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have := (descPerm w).injective heq
    have : r.1 = 0 := congrArg Fin.val this
    omega
  have hcard : S_rest.card = k - 1 := by
    rw [Finset.card_image_of_injective _ (descPerm w).injective]
    have hbij : (Finset.univ.filter (fun r : Fin M => 1 ≤ r.1 ∧ r.1 < k)).card =
        (Finset.Ico 1 k).card := by
      apply Finset.card_bij (fun r _ => r.1)
      · intro r hr; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro m hm
        have hm' := Finset.mem_Ico.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hge : ∀ i ∈ S_rest, rankWeight w k (by omega) hkM ≤ w i := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    have hrk : r.1 < k := (Finset.mem_filter.mp hr).2.2
    exact descPerm_antitone w (show r ≤ ⟨k - 1, by omega⟩ by simp only [Fin.le_def]; omega)
  have hrw_nn : 0 ≤ rankWeight w k (by omega) hkM := hnn _
  have hhalf : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  calc ((k : ℝ) / 2) * rankWeight w k (by omega) hkM
      ≤ ((k - 1 : ℕ) : ℝ) * rankWeight w k (by omega) hkM :=
        mul_le_mul_of_nonneg_right hhalf hrw_nn
    _ = (S_rest.card : ℝ) * rankWeight w k (by omega) hkM := by rw [hcard]
    _ = ∑ _i ∈ S_rest, rankWeight w k (by omega) hkM := by simp
    _ ≤ ∑ i ∈ S_rest, w i := Finset.sum_le_sum hge
    _ ≤ ∑ i ∈ Finset.univ.erase (descPerm w ⟨0, hM⟩), w i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i)

private lemma avgTopScore_le_log_tailMass_div_n_add {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M T : ℕ} (hn : 0 < n) (hT2 : 2 ≤ T) (hTM : T ≤ M)
    {w : Fin M → ℝ} (hnn : ∀ i, 0 ≤ w i) (hle1 : ∀ i, w i ≤ 1)
    (htail_lo : W.minPos ^ n ≤ tailMass w)
    (hpos_T : ∀ i ∈ topSet w T, 0 < w i) :
    avgTopScore n w T ≤ Real.log (tailMass w) / (n : ℝ) + W.L / (T : ℝ) := by
  have hM : 0 < M := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have htail_pos : 0 < tailMass w := lt_of_lt_of_le (pow_pos W.minPos_pos n) htail_lo
  have hm0_mem : descPerm w ⟨0, hM⟩ ∈ topSet w T :=
    Finset.mem_image.mpr ⟨⟨0, hM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  have hlog_tail_lo : -W.L ≤ Real.log (tailMass w) / (n : ℝ) := by
    have hlog := Real.log_le_log (pow_pos W.minPos_pos n) htail_lo
    rw [Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hnR.le
    rw [mul_div_cancel_left₀ _ hnR.ne'] at hdiv
    unfold DMC.L; linarith
  have hsplit : ∑ i ∈ topSet w T, realScore n w i =
      realScore n w (descPerm w ⟨0, hM⟩) +
      ∑ i ∈ (topSet w T).erase (descPerm w ⟨0, hM⟩), realScore n w i :=
    (Finset.add_sum_erase (topSet w T) (fun i => realScore n w i) hm0_mem).symm
  have hm0_np : realScore n w (descPerm w ⟨0, hM⟩) ≤ 0 := realScore_le_zero hnn hle1 _
  have hrest_le : ∀ i ∈ (topSet w T).erase (descPerm w ⟨0, hM⟩),
      realScore n w i ≤ Real.log (tailMass w) / (n : ℝ) := by
    intro i hi
    have hi_ne : i ≠ descPerm w ⟨0, hM⟩ := Finset.ne_of_mem_erase hi
    have hi_T : i ∈ topSet w T := Finset.mem_of_mem_erase hi
    have hwi_le : w i ≤ tailMass w := by
      have hm0_top : ∀ j, w j ≤ w (descPerm w ⟨0, hM⟩) := fun j => by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
          descPerm_antitone w (show (⟨0, hM⟩ : Fin M) ≤ (descPerm w).symm j from Nat.zero_le _)
      rw [tailMass_eq_sum_erase_sup hM w hm0_top]
      exact Finset.single_le_sum (fun m _ => hnn m) (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩)
    unfold realScore
    exact div_le_div_of_nonneg_right (Real.log_le_log (hpos_T i hi_T) hwi_le) hnR.le
  have hcard_erase : ((topSet w T).erase (descPerm w ⟨0, hM⟩)).card = T - 1 := by
    rw [Finset.card_erase_of_mem hm0_mem, card_topSet w hTM]
  have hsum_rest : ∑ i ∈ (topSet w T).erase (descPerm w ⟨0, hM⟩), realScore n w i ≤
      ((T - 1 : ℕ) : ℝ) * (Real.log (tailMass w) / (n : ℝ)) := by
    calc ∑ i ∈ (topSet w T).erase (descPerm w ⟨0, hM⟩), realScore n w i
        ≤ ∑ _i ∈ (topSet w T).erase (descPerm w ⟨0, hM⟩), (Real.log (tailMass w) / (n : ℝ)) :=
          Finset.sum_le_sum hrest_le
      _ = ((T - 1 : ℕ) : ℝ) * (Real.log (tailMass w) / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
  have hTm1 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have htot : ∑ i ∈ topSet w T, realScore n w i ≤
      (T : ℝ) * (Real.log (tailMass w) / (n : ℝ)) + W.L := by
    rw [hsplit]
    rw [hTm1] at hsum_rest
    linarith
  unfold avgTopScore
  have hdiv := div_le_div_of_nonneg_right htot hTR.le
  rw [add_div, mul_div_cancel_left₀ _ hTR.ne'] at hdiv
  exact hdiv

/-- **DH §6 Pathwise Terminal Comparison** (unifying early termination and normal completion):
    for every coupled trajectory `ω`,
    `cumVirtEnt + terminalVal st - (cumRealEnt + log(mlTail(realOutSeq)) / n) ≤ boundaryPot + 8 t + (L + log(2m)) * (cumPause / n) + (L / T + log 2 / n)`. -/
theorem dh_terminal_gap_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    let sim := finalState ctx ω
    sim.cumVirtEnt + TrackA.terminalVal sim.st -
      (sim.cumRealEnt + Real.log (mlTail ctx.W ctx.enc (realOutSeq ctx ω)) / (ctx.n : ℝ)) ≤
      boundaryPot sim + 8 * ctx.p.t +
      (ctx.W.L + Real.log (2 * (Fintype.card Y : ℝ))) * ((sim.cumPause : ℝ) / (ctx.n : ℝ)) +
      (ctx.W.L / (ctx.T : ℝ) + Real.log 2 / (ctx.n : ℝ)) := by
  dsimp only
  set sim := finalState ctx ω
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  have hm_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2m_ge1 : (1 : ℝ) ≤ 2 * (Fintype.card Y : ℝ) := by linarith [ctx.p.cardY_ge_one]
  have hL'_nn : 0 ≤ ctx.W.L + Real.log (2 * (Fintype.card Y : ℝ)) :=
    add_nonneg ctx.W.L_nonneg (Real.log_nonneg h2m_ge1)
  have hsplit := sim.hvirt_split
  have hpad := padPathFrom_mlTail_ge ctx.W ctx.hpi ctx.enc sim.j sim.hj sim.yPref
  have hc_pos : 0 < ctx.W.minPos / (2 * (Fintype.card Y : ℝ)) := div_pos ctx.W.minPos_pos (by positivity)
  have hcore := finalState_hasActiveCore ctx ω
  set w_j := realWeights ctx sim.j sim.hj sim.yPref
  have hwj_nn : ∀ msg, 0 ≤ w_j msg := fun msg => prefixProb_nonneg ctx.W ctx.enc msg sim.j sim.hj sim.yPref
  have hwj_le1 : ∀ msg, w_j msg ≤ 1 := fun msg => prefixProb_le_one ctx.W ctx.enc msg sim.j sim.hj sim.yPref
  have htail_ge_of_match : ∀ {st_m : TrackA.GameState ctx.p.K}
      (m : MatchState ctx.p ctx.n ctx.M ctx.T st_m w_j),
      hasActiveCore ctx.p.C st_m → ctx.W.minPos ^ sim.j ≤ tailMass w_j := by
    intro st_m m hcm
    obtain ⟨m₁, m₂, hmne, hp1, hp2⟩ := m.exists_two_alive hcm ctx.hLN.hn ctx.hLN.hT2
    have h1 := prefixProb_pos_ge_minPos_pow ctx.W ctx.enc m₁ sim.j sim.hj sim.yPref hp1
    have h2 := prefixProb_pos_ge_minPos_pow ctx.W ctx.enc m₂ sim.j sim.hj sim.yPref hp2
    exact (le_min h1 h2).trans (tailMass_ge_min_two hwj_nn hmne)
  cases hph : sim.phase with
  | running hs_lt _ => exact False.elim (Nat.lt_irrefl ctx.n hs_lt)
  | finishedEarly st_t m hD hcore_imp =>
    -- Early termination (`D_τ ≥ 10 C`): RT-1 `-L' = -(L + log(2m))` and RT-2 uncounted entropy covered by `10 C`.
    have hbp : boundaryPot sim = m.maxCost + sim.cumZ := by unfold boundaryPot; rw [hph]
    have htail_lo : ctx.W.minPos ^ sim.j ≤ tailMass w_j := htail_ge_of_match m (hcore_imp hcore)
    have hpow_le : (ctx.W.minPos / (2 * (Fintype.card Y : ℝ))) ^ sim.j ≤ ctx.W.minPos ^ sim.j :=
      pow_le_pow_left₀ hc_pos.le (div_le_self ctx.W.minPos_pos.le h2m_ge1) sim.j
    have hml_ge : (ctx.W.minPos / (2 * (Fintype.card Y : ℝ))) ^ ctx.n ≤
        mlTail ctx.W ctx.enc (realOutSeq ctx ω) := by
      have hsub_add : (ctx.n - sim.j) + sim.j = ctx.n := Nat.sub_add_cancel sim.hj
      calc (ctx.W.minPos / (2 * (Fintype.card Y : ℝ))) ^ ctx.n
          = (ctx.W.minPos / (2 * (Fintype.card Y : ℝ))) ^ (ctx.n - sim.j) *
            (ctx.W.minPos / (2 * (Fintype.card Y : ℝ))) ^ sim.j := by rw [← pow_add, hsub_add]
        _ ≤ (ctx.W.minPos / (2 * (Fintype.card Y : ℝ))) ^ (ctx.n - sim.j) * tailMass w_j :=
            mul_le_mul_of_nonneg_left (hpow_le.trans htail_lo) (pow_nonneg hc_pos.le _)
        _ ≤ mlTail ctx.W ctx.enc (realOutSeq ctx ω) := hpad
    have hlog_ml : -(ctx.W.L + Real.log (2 * (Fintype.card Y : ℝ))) ≤
        Real.log (mlTail ctx.W ctx.enc (realOutSeq ctx ω)) / (ctx.n : ℝ) := by
      have hlog := Real.log_le_log (pow_pos hc_pos ctx.n) hml_ge
      rw [Real.log_pow, Real.log_div ctx.W.minPos_pos.ne' (by positivity)] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
      rw [mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
      unfold DMC.L; linarith
    have hunc_le : sim.uncountedVirtEnt ≤ ctx.p.C := by
      have h1 := sim.huncounted_le
      rw [div_self hn_pos.ne', one_mul] at h1
      exact h1.trans ctx.p.log_m_le_C
    have hterm_le : TrackA.terminalVal sim.st ≤ ctx.p.C :=
      (terminalVal_le_of_upperVal_le sim.st sim.hupper).trans ctx.p.R_le_C
    have hL'_le : ctx.W.L + Real.log (2 * (Fintype.card Y : ℝ)) ≤ 3 * ctx.p.C := by
      rw [Real.log_mul (by norm_num) hm_pos.ne']
      have h1 := log_two_le_one
      have h2 := ctx.p.L_le_C
      have h3 := ctx.p.log_m_le_C
      have h4 := ctx.p.C_ge_103
      linarith
    have hextra_nn : 0 ≤ 8 * ctx.p.t +
        (ctx.W.L + Real.log (2 * (Fintype.card Y : ℝ))) * ((sim.cumPause : ℝ) / (ctx.n : ℝ)) +
        (ctx.W.L / (ctx.T : ℝ) + Real.log 2 / (ctx.n : ℝ)) := by
      have := ctx.p.ht_pos; have := ctx.W.L_nonneg
      have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    linarith [ctx.p.C_pos]
  | finishedNormal hs_eq m =>
    -- Normal completion (`s = n`, `uncountedVirtEnt = 0`, `j + cumPause = n`).
    have hbp : boundaryPot sim = m.maxCost + sim.cumZ := by unfold boundaryPot; rw [hph]
    have hunc0 : sim.uncountedVirtEnt = 0 := sim.uncountedVirtEnt_eq_zero_of_finishedNormal hph
    have hjp : sim.j + sim.cumPause = ctx.n := sim.j_add_cumPause_eq_of_finishedNormal hph
    have hnj_eq : ctx.n - sim.j = sim.cumPause := by omega
    have htail_lo_j : ctx.W.minPos ^ sim.j ≤ tailMass w_j := htail_ge_of_match m hcore
    have htail_lo_n : ctx.W.minPos ^ ctx.n ≤ tailMass w_j :=
      (pow_le_pow_of_le_one ctx.W.minPos_pos.le ctx.W.minPos_le_one sim.hj).trans htail_lo_j
    have htail_pos : 0 < tailMass w_j := lt_of_lt_of_le (pow_pos ctx.W.minPos_pos ctx.n) htail_lo_n
    -- Pad-cost lower bound on `log(mlTail) / n`.
    have hlog_ml_ge : Real.log (tailMass w_j) / (ctx.n : ℝ) -
        (ctx.W.L + Real.log (2 * (Fintype.card Y : ℝ))) * ((sim.cumPause : ℝ) / (ctx.n : ℝ)) ≤
        Real.log (mlTail ctx.W ctx.enc (realOutSeq ctx ω)) / (ctx.n : ℝ) := by
      rw [hnj_eq] at hpad
      have hlog := Real.log_le_log (mul_pos (pow_pos hc_pos sim.cumPause) htail_pos) hpad
      rw [Real.log_mul (pow_pos hc_pos sim.cumPause).ne' htail_pos.ne', Real.log_pow,
        Real.log_div ctx.W.minPos_pos.ne' (by positivity)] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
      rw [add_div, mul_div_assoc] at hdiv
      change _ ≤ Real.log (mlTail ctx.W ctx.enc (padPathFrom ctx.W ctx.hpi ctx.enc sim.j sim.hj sim.yPref)) / (ctx.n : ℝ)
      have halg : (sim.cumPause : ℝ) * ((Real.log ctx.W.minPos - Real.log (2 * (Fintype.card Y : ℝ))) / (ctx.n : ℝ)) =
          -((-Real.log ctx.W.minPos + Real.log (2 * (Fintype.card Y : ℝ))) * ((sim.cumPause : ℝ) / (ctx.n : ℝ))) := by ring
      unfold DMC.L
      linarith
    -- Attain `terminalVal sim.st` by an active cloud or pair of distinct active atoms.
    have h1 := finalState_realizedPayoff_ge ctx ω
    have hV := V_KD_smooth_ge_neg_L_sub_one ctx.W ctx.hpi (n := ctx.n) ctx.p.log_two_le_A ctx.p.hK_ge ctx.p.hR
    have hcv := sim.hcumVirtEnt_le
    rw [div_self hn_pos.ne', one_mul] at hcv
    have hinv_le : 1 / (ctx.n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ctx.hLN.hn) hn_pos.le
    have hterm_lo : -ctx.W.L - 2 - Real.log (Fintype.card Y : ℝ) ≤ TrackA.terminalVal sim.st := by
      linarith
    have hatt := terminalVal_attained_by_active_eps ctx.W ctx.p.hR sim.st sim.hrate hterm_lo
    have hlog2_nn : 0 ≤ Real.log 2 / (ctx.n : ℝ) :=
      div_nonneg (Real.log_nonneg (by norm_num)) hn_pos.le
    have hLT_nn : 0 ≤ ctx.W.L / (ctx.T : ℝ) := div_nonneg ctx.W.L_nonneg (Nat.cast_nonneg _)
    -- Helper for any rank reference `(k, hk1, hkM)` with `σ ≤ log k / n` and `0 < rankWeight`:
    have hrank_tail : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ ctx.M),
        0 < rankWeight w_j k hk1 hkM → ctx.p.σ ≤ Real.log (k : ℝ) / (ctx.n : ℝ) →
        rankScore ctx.n w_j k hk1 hkM + Real.log (k : ℝ) / (ctx.n : ℝ) ≤
          Real.log (tailMass w_j) / (ctx.n : ℝ) + Real.log 2 / (ctx.n : ℝ) := by
      intro k hk1 hkM hrw_pos hsig
      have hk2 : 2 ≤ k := by
        by_contra hlt; have hk1' : k = 1 := by omega
        subst hk1'; simp at hsig; linarith [ctx.p.σ_pos]
      have htail_half := tailMass_ge_half_mul_rankWeight hwj_nn hk2 hkM
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hlog := Real.log_le_log (mul_pos (div_pos hk_pos two_pos) hrw_pos) htail_half
      rw [Real.log_mul (div_pos hk_pos two_pos).ne' hrw_pos.ne',
        Real.log_div hk_pos.ne' (by norm_num)] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
      unfold rankScore realScore
      unfold rankWeight at hdiv
      rw [add_div, sub_div] at hdiv
      linarith
    have hterm_gap : TrackA.terminalVal sim.st - Real.log (tailMass w_j) / (ctx.n : ℝ) ≤
        m.maxCost + 8 * ctx.p.t + (ctx.W.L / (ctx.T : ℝ) + Real.log 2 / (ctx.n : ℝ)) := by
      rcases hatt with ⟨i, hi_cl, htv_eq⟩ | ⟨i₁, hi₁_at, i₂, hi₂_at, hne, htv_eq⟩
      · have hi_act : i ∈ activeIndices ctx.p.C sim.st := (activeIndices_split ctx.p.C sim.st i).mpr (Or.inl hi_cl)
        have hvi := m.valid i hi_act
        have hci := m.cost_le_maxCost hi_act
        cases hgi : sim.st.recs[i] with
        | atom _ => have := isCloud_of_mem_activeCloudIndices hi_cl; simp [hgi, TrackA.Record.isCloud] at this
        | cloud x s =>
          have hup : (sim.st.recs[i]).upperVal = x + s := by rw [hgi]; rfl
          have hs_nn : 0 ≤ s := sim.st.rate_nonneg_of_get i hgi
          have ha_nn : 0 ≤ aBonus ctx.p.t ctx.p.s0 s := aBonus_nonneg ctx.p.ht_pos.le ctx.p.s0_pos s
          cases hri : m.ref i with
          | atom _ => simp [hgi, hri] at hvi
          | cloud cref =>
            cases cref with
            | rank k hk1 hkM =>
              simp only [hgi, hri] at hvi
              have hcost_eq : m.cost i = x + aBonus ctx.p.t ctx.p.s0 s +
                  psiDE ctx.p.P ctx.p.σ (s - Real.log (k : ℝ) / (ctx.n : ℝ)) -
                  rankScore ctx.n w_j k hk1 hkM := by
                unfold MatchState.cost; rw [hgi, hri]; rfl
              have hpsi := psiDE_ge_linear ctx.p.P_ge_one ctx.p.σ_pos (s - Real.log (k : ℝ) / (ctx.n : ℝ))
              have hrt := hrank_tail k hk1 hkM hvi.1 hvi.2
              linarith [ctx.p.ht_pos]
            | avg =>
              simp only [hgi, hri] at hvi
              have hcost_eq : m.cost i = x + aBonus ctx.p.t ctx.p.s0 s +
                  ctx.p.P * s - 3 * ctx.p.P * ctx.p.σ - avgTopScore ctx.n w_j ctx.T := by
                unfold MatchState.cost; rw [hgi, hri]; rfl
              have havg_le := avgTopScore_le_log_tailMass_div_n_add ctx.W ctx.hLN.hn ctx.hLN.hT2
                ctx.hLN.hT_le hwj_nn hwj_le1 htail_lo_n hvi.2.2
              have hs_le_Ps : s ≤ ctx.p.P * s := by nlinarith [ctx.p.P_ge_one]
              have h3Pσ : 3 * ctx.p.P * ctx.p.σ ≤ 3 * ctx.p.t := by
                unfold TrackBParams.P TrackBParams.σ
                have hne_t : ctx.p.t ≠ 0 := ctx.p.ht_pos.ne'
                have heq : 3 * (1 / ctx.p.t ^ 8) * ctx.p.t ^ 10 = 3 * ctx.p.t ^ 2 := by
                  field_simp [hne_t]
                rw [heq]; nlinarith [ctx.p.ht_pos, ctx.p.t_le_one]
              linarith [ctx.p.ht_pos]
      · have ha₁ : i₁ ∈ activeIndices ctx.p.C sim.st := (activeIndices_split ctx.p.C sim.st i₁).mpr (Or.inr hi₁_at)
        have ha₂ : i₂ ∈ activeIndices ctx.p.C sim.st := (activeIndices_split ctx.p.C sim.st i₂).mpr (Or.inr hi₂_at)
        have hv₁ := m.valid i₁ ha₁
        have hv₂ := m.valid i₂ ha₂
        have hc₁ := m.cost_le_maxCost ha₁
        have hc₂ := m.cost_le_maxCost ha₂
        cases hg₁ : sim.st.recs[i₁] with
        | cloud _ _ => have := isAtom_of_mem_activeAtomIndices hi₁_at; simp [hg₁, TrackA.Record.isCloud] at this
        | atom x₁ =>
          cases hg₂ : sim.st.recs[i₂] with
          | cloud _ _ => have := isAtom_of_mem_activeAtomIndices hi₂_at; simp [hg₂, TrackA.Record.isCloud] at this
          | atom x₂ =>
            have htv1 : TrackA.terminalVal sim.st ≤ x₁ := by
              rw [htv_eq, hg₁, hg₂]; exact min_le_left x₁ x₂
            have htv2 : TrackA.terminalVal sim.st ≤ x₂ := by
              rw [htv_eq, hg₁, hg₂]; exact min_le_right x₁ x₂
            cases hr₁ : m.ref i₁ with
            | cloud _ => simp [hg₁, hr₁] at hv₁
            | atom a₁ =>
              cases a₁ with
              | rank k hk1 hkM =>
                simp only [hg₁, hr₁] at hv₁
                have hcost_eq : m.cost i₁ = x₁ - 6 * ctx.p.t - Real.log (k : ℝ) / (ctx.n : ℝ) -
                    rankScore ctx.n w_j k hk1 hkM := by
                  unfold MatchState.cost; rw [hg₁, hr₁]; rfl
                have hrt := hrank_tail k hk1 hkM hv₁.1 hv₁.2
                linarith [ctx.p.ht_pos]
              | direct msg₁ =>
                cases hr₂ : m.ref i₂ with
                | cloud _ => simp [hg₂, hr₂] at hv₂
                | atom a₂ =>
                  cases a₂ with
                  | rank k hk1 hkM =>
                    simp only [hg₂, hr₂] at hv₂
                    have hcost_eq : m.cost i₂ = x₂ - 6 * ctx.p.t - Real.log (k : ℝ) / (ctx.n : ℝ) -
                        rankScore ctx.n w_j k hk1 hkM := by
                      unfold MatchState.cost; rw [hg₂, hr₂]; rfl
                    have hrt := hrank_tail k hk1 hkM hv₂.1 hv₂.2
                    linarith [ctx.p.ht_pos]
                  | direct msg₂ =>
                    simp only [hg₁, hr₁] at hv₁; simp only [hg₂, hr₂] at hv₂
                    have hmne : msg₁ ≠ msg₂ := fun h => hne (m.direct_inj i₁ i₂ ha₁ ha₂ msg₁ msg₂ hr₁ hr₂ h)
                    have hmin_le := tailMass_ge_min_two hwj_nn hmne
                    have h2σ : 2 * ctx.p.σ ≤ 2 * ctx.p.t := by
                      have := ctx.p.pow_le_t (b := 10) (by omega)
                      unfold TrackBParams.σ; linarith
                    rcases le_total (w_j msg₁) (w_j msg₂) with h12 | h21
                    · have hw1_le : w_j msg₁ ≤ tailMass w_j := by rwa [min_eq_left h12] at hmin_le
                      have hsc_le : realScore ctx.n w_j msg₁ ≤ Real.log (tailMass w_j) / (ctx.n : ℝ) :=
                        div_le_div_of_nonneg_right (Real.log_le_log hv₁ hw1_le) hn_pos.le
                      have hcost_eq : m.cost i₁ = x₁ - 6 * ctx.p.t - 2 * ctx.p.σ - realScore ctx.n w_j msg₁ := by
                        unfold MatchState.cost; rw [hg₁, hr₁]; rfl
                      linarith
                    · have hw2_le : w_j msg₂ ≤ tailMass w_j := by rwa [min_eq_right h21] at hmin_le
                      have hsc_le : realScore ctx.n w_j msg₂ ≤ Real.log (tailMass w_j) / (ctx.n : ℝ) :=
                        div_le_div_of_nonneg_right (Real.log_le_log hv₂ hw2_le) hn_pos.le
                      have hcost_eq : m.cost i₂ = x₂ - 6 * ctx.p.t - 2 * ctx.p.σ - realScore ctx.n w_j msg₂ := by
                        unfold MatchState.cost; rw [hg₂, hr₂]; rfl
                      linarith
    linarith

/-! ### 5. DH §7 Support-Safe Gibbs Inequality, Fixed-`n` Bound, and Main Theorem -/

/-- **DH §7 Support-Safe Gibbs Variational Inequality**:
    for any distribution `P : Simplex α` and nonnegative `B : α → ℝ` that is strictly positive
    on the support of `P` (`∀ a, 0 < P a → 0 < B a`),
    `(∑ a, P a * log (B a)) + entropy P ≤ log (∑ a, B a)`. -/
theorem gibbs_variational_support_le {α : Type*} [Fintype α]
    (P : Simplex α) (B : α → ℝ)
    (hB_nn : ∀ a, 0 ≤ B a)
    (hB_supp : ∀ a, 0 < P a → 0 < B a) :
    (∑ a : α, P a * Real.log (B a)) + entropy P ≤ Real.log (∑ a : α, B a) := by
  have hZ_pos : 0 < ∑ a : α, B a := by
    obtain ⟨a₀, ha₀⟩ := TrackA.simplex_exists_pos P
    exact lt_of_lt_of_le (hB_supp a₀ ha₀)
      (Finset.single_le_sum (fun a _ => hB_nn a) (Finset.mem_univ a₀))
  let Q : α → ℝ := fun a => B a / ∑ b : α, B b
  have hQ_nn : ∀ a, 0 ≤ Q a := fun a => div_nonneg (hB_nn a) hZ_pos.le
  have hQ_pos : ∀ a, 0 < P a → 0 < Q a := fun a ha => div_pos (hB_supp a ha) hZ_pos
  have hQ_sum : ∑ a : α, Q a ≤ 1 := by
    dsimp [Q]; rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hkl := klDiv_nonneg P hQ_nn hQ_pos hQ_sum
  have hexpand : klDiv P Q =
      Real.log (∑ b : α, B b) - entropy P - ∑ a : α, P a * Real.log (B a) := by
    unfold klDiv entropy
    have hterm : ∀ a : α, P a * Real.log (P a / Q a) =
        P a * Real.log (P a) - P a * Real.log (B a) + P a * Real.log (∑ b : α, B b) := by
      intro a
      by_cases hp0 : P a = 0
      · simp [hp0]
      · have hpa : 0 < P a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hp0)
        have hba : 0 < B a := hB_supp a hpa
        dsimp [Q]
        rw [Real.log_div hpa.ne' (div_pos hba hZ_pos).ne', Real.log_div hba.ne' hZ_pos.ne']
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_eq_one, one_mul]
    ring
  linarith

/-- Total finite-blocklength `o_n(1)` overhead in DH §7 (depends ONLY on `p, W, n, T`, never `enc`). -/
noncomputable def dhTotalErr {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n T : ℕ) : ℝ :=
  1 / (n : ℝ) +
  W.L / (T : ℝ) +
  Real.log 2 / (n : ℝ) +
  (Nseg p : ℝ) * dhPerSegErr p n +
  (1 + Real.log (Fintype.card Y : ℝ) + W.L + Real.log (2 * (Fintype.card Y : ℝ))) * pauseErr p n +
  (Nseg p : ℝ) * (Fintype.card (RefSlot R p.w p.K) : ℝ) *
    (2 * (p.A + p.J + 3 * p.C)) / Real.sqrt (n : ℝ)

/-- **DH §7 Fixed-`n` Uniform Encoder Comparison**:
    for ANY `LargeN W R p n M T` and ANY deterministic feedback encoder `enc : FeedbackEncoder X Y n M`,
    `V_KD (W.smooth p.A) p.K n R ≤ (1/n) * log (∑ y, mlTail W enc y) + 50000 * C^4 * t + dhTotalErr p n T`. -/
theorem dh_fixed_n_comparison_enc {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R : ℝ}
    (p : TrackBParams W R) {n M T : ℕ}
    (hLN : LargeN W R p n M T)
    (enc : FeedbackEncoder X Y n M) :
    TrackA.V_KD (W.smooth p.A p.A_nonneg) p.K n p.K_pos R p.hR ≤
      Real.log (∑ y : Fin n → Y, mlTail W enc y) / (n : ℝ) +
      50000 * p.C ^ 4 * p.t + dhTotalErr p n T := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hLN.hn
  have hpos_sm := W.smooth_isStrictlyPositive p.A p.A_nonneg
  obtain ⟨strat0, hstrat0⟩ := TrackA.V_KD_achievable (W.smooth p.A p.A_nonneg) hpos_sm
    p.K n p.K_pos R p.hR (ε := 1 / (n : ℝ)) (by positivity)
  let ctx : CoupledCtx X Y :=
    { W := W, hpi := hpi, R := R, p := p, n := n, M := M, T := T,
      hLN := hLN, enc := enc, strat0 := strat0, hstrat0 := hstrat0 }
  -- Step 1: Expected `V_KD - 1/n ≤ E[cumVirtEnt + terminalVal]`.
  have hV_exp : TrackA.V_KD (W.smooth p.A p.A_nonneg) p.K n p.K_pos R p.hR - 1 / (n : ℝ) ≤
      ∑ ω : CoupledSpace X Y n, coupledDist ctx ω *
        ((finalState ctx ω).cumVirtEnt + TrackA.terminalVal (finalState ctx ω).st) := by
    calc TrackA.V_KD (W.smooth p.A p.A_nonneg) p.K n p.K_pos R p.hR - 1 / (n : ℝ)
        = ∑ ω : CoupledSpace X Y n, coupledDist ctx ω *
            (TrackA.V_KD (W.smooth p.A p.A_nonneg) p.K n p.K_pos R p.hR - 1 / (n : ℝ)) := by
          rw [← Finset.sum_mul, (coupledDist ctx).sum_eq_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
            (finalState_realizedPayoff_ge ctx ω) ((coupledDist ctx).nonneg ω))
  -- Step 2: Expected DH §6 terminal gap.
  have hgap_exp :
      (∑ ω : CoupledSpace X Y n, coupledDist ctx ω *
          ((finalState ctx ω).cumVirtEnt + TrackA.terminalVal (finalState ctx ω).st)) -
      ((∑ ω : CoupledSpace X Y n, coupledDist ctx ω * (finalState ctx ω).cumRealEnt) +
       (∑ ω : CoupledSpace X Y n, coupledDist ctx ω *
          (Real.log (mlTail W enc (realOutSeq ctx ω)) / (n : ℝ)))) ≤
      (∑ ω : CoupledSpace X Y n, coupledDist ctx ω * boundaryPot (finalState ctx ω)) +
      8 * p.t +
      (W.L + Real.log (2 * (Fintype.card Y : ℝ))) *
        (∑ ω : CoupledSpace X Y n, coupledDist ctx ω * (((finalState ctx ω).cumPause : ℝ) / (n : ℝ))) +
      (W.L / (T : ℝ) + Real.log 2 / (n : ℝ)) := by
    have hL : (∑ ω : CoupledSpace X Y n, coupledDist ctx ω *
          ((finalState ctx ω).cumVirtEnt + TrackA.terminalVal (finalState ctx ω).st)) -
        ((∑ ω : CoupledSpace X Y n, coupledDist ctx ω * (finalState ctx ω).cumRealEnt) +
         (∑ ω : CoupledSpace X Y n, coupledDist ctx ω *
            (Real.log (mlTail W enc (realOutSeq ctx ω)) / (n : ℝ)))) =
        ∑ ω : CoupledSpace X Y n, coupledDist ctx ω *
          ((finalState ctx ω).cumVirtEnt + TrackA.terminalVal (finalState ctx ω).st -
            ((finalState ctx ω).cumRealEnt + Real.log (mlTail W enc (realOutSeq ctx ω)) / (n : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro ω _; ring
    rw [hL]
    calc ∑ ω : CoupledSpace X Y n, coupledDist ctx ω *
            ((finalState ctx ω).cumVirtEnt + TrackA.terminalVal (finalState ctx ω).st -
              ((finalState ctx ω).cumRealEnt + Real.log (mlTail W enc (realOutSeq ctx ω)) / (n : ℝ)))
        ≤ ∑ ω : CoupledSpace X Y n, coupledDist ctx ω *
            (boundaryPot (finalState ctx ω) + 8 * p.t +
             (W.L + Real.log (2 * (Fintype.card Y : ℝ))) * (((finalState ctx ω).cumPause : ℝ) / (n : ℝ)) +
             (W.L / (T : ℝ) + Real.log 2 / (n : ℝ))) :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
            (dh_terminal_gap_le ctx ω) ((coupledDist ctx).nonneg ω))
      _ = _ := by
          have hr : ∀ ω : CoupledSpace X Y n,
              coupledDist ctx ω *
                (boundaryPot (finalState ctx ω) + 8 * p.t +
                 (W.L + Real.log (2 * (Fintype.card Y : ℝ))) * (((finalState ctx ω).cumPause : ℝ) / (n : ℝ)) +
                 (W.L / (T : ℝ) + Real.log 2 / (n : ℝ))) =
              coupledDist ctx ω * boundaryPot (finalState ctx ω) +
              coupledDist ctx ω * (8 * p.t) +
              (W.L + Real.log (2 * (Fintype.card Y : ℝ))) *
                (coupledDist ctx ω * (((finalState ctx ω).cumPause : ℝ) / (n : ℝ))) +
              coupledDist ctx ω * (W.L / (T : ℝ) + Real.log 2 / (n : ℝ)) := fun ω => by ring
          have hsum1 : ∑ i : CoupledSpace X Y n, (coupledDist ctx).val i = 1 := (coupledDist ctx).sum_eq_one
          simp_rw [hr, Finset.sum_add_distrib]
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hsum1, one_mul]
  -- Step 3: Support-safe Gibbs variational inequality + `CondKey` real entropy lower bound.
  let PY : Simplex (Fin n → Y) := pushforwardDist (coupledDist ctx) (realOutSeq ctx)
  have hPY_supp : ∀ y : Fin n → Y, 0 < PY y → 0 < mlTail W enc y := by
    intro y hy
    have hex : ∃ ω : CoupledSpace X Y n, realOutSeq ctx ω = y := by
      by_contra hall; push Not at hall
      have h0 : PY y = 0 := by
        dsimp [PY, pushforwardDist, fiberMass]
        apply Finset.sum_eq_zero; intro ω _
        simp [hall ω]
      linarith
    obtain ⟨ω, rfl⟩ := hex
    exact finalState_mlTail_pos ctx ω
  have hgibbs := gibbs_variational_support_le PY (mlTail W enc) (mlTail_nonneg W enc) hPY_supp
  have hml_push : ∑ ω : CoupledSpace X Y n, coupledDist ctx ω *
      (Real.log (mlTail W enc (realOutSeq ctx ω)) / (n : ℝ)) =
      (∑ y : Fin n → Y, PY y * Real.log (mlTail W enc y)) / (n : ℝ) := by
    rw [Finset.sum_div]
    have hpush_sum : ∑ y : Fin n → Y, PY y * Real.log (mlTail W enc y) =
        ∑ ω : CoupledSpace X Y n, coupledDist ctx ω * Real.log (mlTail W enc (realOutSeq ctx ω)) := by
      have h1 : ∀ y : Fin n → Y, PY y * Real.log (mlTail W enc y) =
          ∑ ω : CoupledSpace X Y n, if realOutSeq ctx ω = y then
            coupledDist ctx ω * Real.log (mlTail W enc (realOutSeq ctx ω)) else 0 := by
        intro y
        dsimp [PY, pushforwardDist, fiberMass]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro ω _
        split_ifs with h
        · rw [h]
        · ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ω _
      rw [Finset.sum_eq_single (realOutSeq ctx ω)]
      · simp
      · intro y _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← Finset.sum_div, hpush_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro ω _; ring
  have hreal_gibbs :
      (∑ ω : CoupledSpace X Y n, coupledDist ctx ω * (finalState ctx ω).cumRealEnt) +
      (∑ ω : CoupledSpace X Y n, coupledDist ctx ω *
          (Real.log (mlTail W enc (realOutSeq ctx ω)) / (n : ℝ))) ≤
      Real.log (∑ y : Fin n → Y, mlTail W enc y) / (n : ℝ) := by
    have hent := expected_cumRealEnt_le_entropy ctx
    have hdiv := div_le_div_of_nonneg_right hgibbs hn_pos.le
    rw [add_div] at hdiv
    rw [hml_push]; linarith
  -- Step 4: Combine with DH §5 expected boundary potential + DG pause budget.
  have hbp_exp := dh_eq5_expected_boundaryPot_le ctx
  have hpause_exp := expected_pauseFrac_le_explicit ctx
  have hL'_nn : 0 ≤ W.L + Real.log (2 * (Fintype.card Y : ℝ)) :=
    add_nonneg W.L_nonneg (Real.log_nonneg (by linarith [p.cardY_ge_one]))
  have hL'_mul := mul_le_mul_of_nonneg_left hpause_exp hL'_nn
  -- Collapse the `O(C^4 * t)` main term (`≤ 50000 * C^4 * t`).
  have hmain_le :
      7 * p.t + 8 * p.t + 360 * p.C ^ 2 * p.t +
      (1 + Real.log (Fintype.card Y : ℝ) + W.L + Real.log (2 * (Fintype.card Y : ℝ))) *
        (14 * p.C ^ 2 * p.t) ≤ 50000 * p.C ^ 4 * p.t := by
    have hC1 : (1 : ℝ) ≤ p.C := by linarith [p.C_ge_103]
    have hC2 : (1 : ℝ) ≤ p.C ^ 2 := by nlinarith
    have hC4_ge_1 : (1 : ℝ) ≤ p.C ^ 4 := by nlinarith
    have hC4_ge_C2 : p.C ^ 2 ≤ p.C ^ 4 := by nlinarith
    have hC4_ge_C3 : p.C ^ 3 ≤ p.C ^ 4 := by nlinarith
    have hm_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcoef : 1 + Real.log (Fintype.card Y : ℝ) + W.L + Real.log (2 * (Fintype.card Y : ℝ)) ≤ 4 * p.C := by
      rw [Real.log_mul (by norm_num) hm_pos.ne']
      linarith [log_two_le_one, p.log_m_le_C, p.L_le_C, p.C_ge_103]
    have h14_nn : 0 ≤ 14 * p.C ^ 2 * p.t := by have := p.C_pos; have := p.ht_pos; positivity
    have hprod : (1 + Real.log (Fintype.card Y : ℝ) + W.L + Real.log (2 * (Fintype.card Y : ℝ))) *
        (14 * p.C ^ 2 * p.t) ≤ 56 * p.C ^ 3 * p.t := by
      calc _ ≤ (4 * p.C) * (14 * p.C ^ 2 * p.t) := mul_le_mul_of_nonneg_right hcoef h14_nn
        _ = 56 * p.C ^ 3 * p.t := by ring
    nlinarith [p.ht_pos]
  unfold dhTotalErr
  linarith

/-! ### 6. Asymptotic `LargeN` Construction, `o_n(1)` Decay, and Final Main Theorem -/

private lemma tendsto_div_nat_zero (c : ℝ) :
    Filter.Tendsto (fun n : ℕ => c / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ => c * ((n : ℝ)⁻¹)) Filter.atTop (nhds (c * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
  simpa only [div_eq_mul_inv, mul_zero] using h2

private lemma tendsto_div_sqrt_nat_zero (c : ℝ) :
    Filter.Tendsto (fun n : ℕ => c / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr (fun b => by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max b 0 ^ 2))] with n hn
      have h2 : (max b 0) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have h3 : max b 0 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (le_max_right b 0)]
        exact Real.sqrt_le_sqrt h2
      exact (le_max_left b 0).trans h3)
  have h2 : Filter.Tendsto (fun n : ℕ => c * (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds (c * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
  simpa only [div_eq_mul_inv, mul_zero] using h2

private lemma tendsto_epsBin_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) :
    Filter.Tendsto (fun n : ℕ => epsBin p n) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hP := p.P_pos
  have hL := W.L_nonneg
  set δ : ℝ := ε / (2 * p.P * (W.L + 5))
  have hδ : 0 < δ := by positivity
  have hN1 : ∀ᶠ n : ℕ in Filter.atTop,
      (1 + p.P * Real.log (1 / δ)) / (n : ℝ) < ε / 2 := by
    have h0 := (Metric.tendsto_atTop.mp (tendsto_div_nat_zero (1 + p.P * Real.log (1 / δ))))
      (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := h0
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hN1.and (Filter.eventually_ge_atTop 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hsmall, hn1⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (epsBin_nonneg p n)]
  set u : ℝ := ((Nat.ceil ((n : ℝ) * W.L) + 3 : ℕ) : ℝ)
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ (n : ℝ) * (W.L + 5) := by
    have hceil : (Nat.ceil ((n : ℝ) * W.L) : ℝ) ≤ (n : ℝ) * W.L + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have : u = (Nat.ceil ((n : ℝ) * W.L) : ℝ) + 3 := by push_cast [u]; rfl
    nlinarith
  have hlog_u : Real.log u ≤ u * δ + Real.log (1 / δ) := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hu_pos hδ)
    rw [Real.log_mul hu_pos.ne' hδ.ne'] at h1
    rw [Real.log_div one_ne_zero hδ.ne', Real.log_one, zero_sub]
    linarith
  have h1 : epsBin p n ≤ (1 + p.P * Real.log (1 / δ)) / (n : ℝ) + p.P * (W.L + 5) * δ := by
    unfold epsBin
    change (1 + p.P * Real.log u) / (n : ℝ) ≤ _
    have hnum : 1 + p.P * Real.log u ≤ (1 + p.P * Real.log (1 / δ)) + p.P * ((n : ℝ) * (W.L + 5) * δ) := by
      have hm1 := mul_le_mul_of_nonneg_left hlog_u hP.le
      have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_le hδ.le) hP.le
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hn_pos.le
    have hrhs : ((1 + p.P * Real.log (1 / δ)) + p.P * ((n : ℝ) * (W.L + 5) * δ)) / (n : ℝ) =
        (1 + p.P * Real.log (1 / δ)) / (n : ℝ) + p.P * (W.L + 5) * δ := by
      rw [add_div]
      congr 1
      field_simp [hn_pos.ne']
    linarith
  have h2 : p.P * (W.L + 5) * δ = ε / 2 := by
    dsimp [δ]
    have hne : p.P * (W.L + 5) ≠ 0 := by positivity
    field_simp [hne]
  linarith

private lemma tendsto_dhPerSegErr_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) :
    Filter.Tendsto (fun n : ℕ => dhPerSegErr p n) Filter.atTop (nhds 0) := by
  have h1 := tendsto_div_nat_zero (W.L * (1 + Real.log (p.K : ℝ)))
  have hε := tendsto_epsBin_zero p
  have h2 : Filter.Tendsto (fun n : ℕ => epsBin p n * (2 + p.t ^ 62)) Filter.atTop (nhds (0 * (2 + p.t ^ 62))) :=
    hε.mul tendsto_const_nhds
  have h3 : Filter.Tendsto (fun n : ℕ => (p.P / (2 * p.σ)) * (epsBin p n) ^ 2) Filter.atTop
      (nhds ((p.P / (2 * p.σ)) * (0 : ℝ) ^ 2)) :=
    tendsto_const_nhds.mul (hε.pow 2)
  have h4 : Filter.Tendsto (fun n : ℕ => (p.P / p.σ) * (p.J + 2 * p.C) * p.H * epsBin p n) Filter.atTop
      (nhds ((p.P / p.σ) * (p.J + 2 * p.C) * p.H * 0)) :=
    tendsto_const_nhds.mul hε
  simpa only [dhPerSegErr, zero_mul, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using
    ((h1.add h2).add h3).add h4

private lemma tendsto_pauseErr_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) :
    Filter.Tendsto (fun n : ℕ => pauseErr p n) Filter.atTop (nhds 0) := by
  have h1 := tendsto_div_nat_zero ((Nseg p : ℝ) * (5 * p.C ^ 2 / p.t ^ 160))
  have h2a := tendsto_div_nat_zero (p.A + Real.log (Fintype.card Y : ℝ))
  have h2 : Filter.Tendsto (fun n : ℕ =>
      (Nseg p : ℝ) * (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (p.A * p.t ^ 13)) *
        ((p.A + Real.log (Fintype.card Y : ℝ)) / (n : ℝ)) * (1 + Real.log (p.K : ℝ)))
      Filter.atTop (nhds 0) := by
    have ht := ((tendsto_const_nhds (x := (Nseg p : ℝ) * (2 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (p.A * p.t ^ 13)))).mul h2a).mul
      (tendsto_const_nhds (x := 1 + Real.log (p.K : ℝ)))
    simpa only [mul_zero, zero_mul] using ht
  have h3 := tendsto_div_nat_zero (Nseg p : ℝ)
  simpa only [pauseErr, add_zero] using (h1.add h2).add h3

/-- Choice of averaging-set size `T_n = min (M n) ⌊exp(n σ / 2)⌋₊` (handles both `R > 0` and `R = 0`, RT-8). -/
noncomputable def avgSizeOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (M : ℕ → ℕ) (n : ℕ) : ℕ :=
  min (M n) (Nat.floor (Real.exp ((n : ℝ) * (p.σ / 2))))

/-- Eventually both `LargeN W R p n (M n) (avgSizeOf p M n)` and `dhTotalErr ≤ 50000 * C^4 * t` hold. -/
lemma eventually_largeN_and_small_err {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R : ℝ} (p : TrackBParams W R)
    (M : ℕ → ℕ)
    (hM_top : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hM_rate : Filter.Tendsto (fun n => Real.log (M n : ℝ) / (n : ℝ)) Filter.atTop (nhds R)) :
    ∀ᶠ n in Filter.atTop,
      LargeN W R p n (M n) (avgSizeOf p M n) ∧
      dhTotalErr p n (avgSizeOf p M n) ≤ 50000 * p.C ^ 4 * p.t := by
  have hσ2 : 0 < p.σ / 2 := half_pos p.σ_pos
  have hexp_top : Filter.Tendsto (fun n : ℕ => Nat.floor (Real.exp ((n : ℝ) * (p.σ / 2))))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil (((b : ℝ) + 1) / (p.σ / 2)), fun n hn => ?_⟩
    have hnR : ((b : ℝ) + 1) / (p.σ / 2) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hmul : (b : ℝ) + 1 ≤ (n : ℝ) * (p.σ / 2) := (div_le_iff₀ hσ2).mp hnR
    have hexp : (b : ℝ) + 1 ≤ Real.exp ((n : ℝ) * (p.σ / 2)) :=
      (by linarith : (b : ℝ) + 1 ≤ (n : ℝ) * (p.σ / 2) + 1).trans (Real.add_one_le_exp _)
    exact Nat.le_floor (by linarith)
  have hT_top : Filter.Tendsto (avgSizeOf p M) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp hM_top b
    obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atTop.mp hexp_top b
    exact ⟨max N₁ N₂, fun n hn => le_min (hN₁ n (le_of_max_le_left hn)) (hN₂ n (le_of_max_le_right hn))⟩
  have hT_cast_top : Filter.Tendsto (fun n : ℕ => (avgSizeOf p M n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hT_top
  have hL_div_T : Filter.Tendsto (fun n : ℕ => W.L / (avgSizeOf p M n : ℝ)) Filter.atTop (nhds 0) := by
    have h := tendsto_const_nhds (x := W.L).mul (tendsto_inv_atTop_zero.comp hT_cast_top)
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using h
  -- Prove `Tendsto (fun n => dhTotalErr p n (avgSizeOf p M n)) atTop (nhds 0)`.
  have herr_zero : Filter.Tendsto (fun n : ℕ => dhTotalErr p n (avgSizeOf p M n)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_div_nat_zero 1
    have h3 := tendsto_div_nat_zero (Real.log 2)
    have h4 : Filter.Tendsto (fun n : ℕ => (Nseg p : ℝ) * dhPerSegErr p n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (Nseg p : ℝ))).mul (tendsto_dhPerSegErr_zero p)
    have h5 : Filter.Tendsto (fun n : ℕ =>
        (1 + Real.log (Fintype.card Y : ℝ) + W.L + Real.log (2 * (Fintype.card Y : ℝ))) * pauseErr p n)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_pauseErr_zero p)
    have h6 := tendsto_div_sqrt_nat_zero
      ((Nseg p : ℝ) * (Fintype.card (RefSlot R p.w p.K) : ℝ) * (2 * (p.A + p.J + 3 * p.C)))
    simpa only [dhTotalErr, add_zero] using ((((h1.add hL_div_T).add h3).add h4).add h5).add h6
  -- Assemble all `∀ᶠ` conditions.
  have h_hn : ∀ᶠ n : ℕ in Filter.atTop, 0 < n := Filter.eventually_gt_atTop 0
  have h_M2 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ M n := hM_top.eventually (Filter.eventually_ge_atTop 2)
  have h_Tge : ∀ᶠ n : ℕ in Filter.atTop, 2 * p.K ≤ avgSizeOf p M n :=
    hT_top.eventually (Filter.eventually_ge_atTop (2 * p.K))
  have h_rate_close : ∀ᶠ n : ℕ in Filter.atTop,
      |Real.log (M n : ℝ) / (n : ℝ) - R| < min 1 (p.t / p.P) := by
    have hpos : 0 < min 1 (p.t / p.P) := lt_min zero_lt_one (div_pos p.ht_pos p.P_pos)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hM_rate _ hpos
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simpa only [Real.dist_eq] using hN n hn
  have h_Hge : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ (n : ℝ) * p.H := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 / p.H))] with n hn
    have h1 : 2 / p.H ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    exact (div_le_iff₀ p.H_pos).mp h1
  have h_bin : ∀ᶠ n : ℕ in Filter.atTop, p.J * p.H + epsBin p n < p.σ / 4 := by
    have hgap : 0 < p.σ / 4 - p.J * p.H := sub_pos.mpr p.J_mul_H_lt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_epsBin_zero p) _ hgap
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (epsBin_nonneg p n)] at hd
    linarith
  have h_KL_T : ∀ᶠ n : ℕ in Filter.atTop, 2 * (p.K : ℝ) * W.L / (avgSizeOf p M n : ℝ) ≤ p.t := by
    have hKWL : Filter.Tendsto (fun n : ℕ => 2 * (p.K : ℝ) * W.L / (avgSizeOf p M n : ℝ)) Filter.atTop (nhds 0) := by
      have h := tendsto_const_nhds (x := 2 * (p.K : ℝ) * W.L).mul (tendsto_inv_atTop_zero.comp hT_cast_top)
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using h
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hKWL p.t p.ht_pos
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  have h_err_le : ∀ᶠ n : ℕ in Filter.atTop, dhTotalErr p n (avgSizeOf p M n) ≤ 50000 * p.C ^ 4 * p.t := by
    have hpos : 0 < 50000 * p.C ^ 4 * p.t := by have := p.C_pos; have := p.ht_pos; positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp herr_zero _ hpos
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  filter_upwards [h_hn, h_M2, h_Tge, h_rate_close, h_Hge, h_bin, h_KL_T, h_err_le] with
      n hn hM2 hTge hrc hHge hbin hKLT herr
  refine ⟨?_, herr⟩
  refine
    { hn := hn
      hM2 := hM2
      hT_ge := hTge
      hT_le := min_le_left _ _
      hRn_le := by
        have h1 : |Real.log (M n : ℝ) / (n : ℝ) - R| < 1 := lt_of_lt_of_le hrc (min_le_left _ _)
        linarith [(abs_lt.mp h1).2]
      hRn_close := by
        have h1 : |Real.log (M n : ℝ) / (n : ℝ) - R| < p.t / p.P := lt_of_lt_of_le hrc (min_le_right _ _)
        have h2 : |R - Real.log (M n : ℝ) / (n : ℝ)| * p.P ≤ p.t :=
          (le_div_iff₀ p.P_pos).mp (by rw [abs_sub_comm]; exact h1.le)
        linarith [mul_comm (|R - Real.log (M n : ℝ) / (n : ℝ)|) p.P]
      hH_ge := hHge
      hbin := hbin
      hT_exp := by
        have h1 : (avgSizeOf p M n : ℝ) ≤ (Nat.floor (Real.exp ((n : ℝ) * (p.σ / 2))) : ℝ) := by
          exact_mod_cast (min_le_right (M n) _)
        have h2 : (Nat.floor (Real.exp ((n : ℝ) * (p.σ / 2))) : ℝ) ≤ Real.exp ((n : ℝ) * (p.σ / 2)) :=
          Nat.floor_le (Real.exp_pos _).le
        have h3 : Real.exp ((n : ℝ) * (p.σ / 2)) ≤ Real.exp ((n : ℝ) * (3 * p.σ / 4)) := by
          apply Real.exp_le_exp.mpr
          have := p.σ_pos; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact h1.trans (h2.trans h3)
      hKL_T := hKLT }

/-- **Main Track B Comparison Theorem (Uniform over All Deterministic Encoders)**:
    for any pairwise-intersecting `W`, rate `R ≥ 0`, parameter bundle `p : TrackBParams W R`,
    and rate-`R` message sequence `M` with `M n → ∞`, eventually in `n`, for EVERY deterministic
    feedback encoder `enc : FeedbackEncoder X Y n (M n)`,
    `V_KD (W.smooth p.A) p.K n R ≤ (1/n) * log (∑ y, mlTail W enc y) + 100000 * p.C ^ 4 * p.t`. -/
theorem dh_dual_clock_comparison_enc {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R : ℝ} (hR : 0 ≤ R)
    (p : TrackBParams W R)
    (M : ℕ → ℕ)
    (hM_top : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hM_rate : Filter.Tendsto (fun n => Real.log (M n : ℝ) / (n : ℝ)) Filter.atTop (nhds R)) :
    ∀ᶠ n in Filter.atTop,
      ∀ enc : FeedbackEncoder X Y n (M n),
        TrackA.V_KD (W.smooth p.A p.A_nonneg) p.K n p.K_pos R hR ≤
          Real.log (∑ y : Fin n → Y, mlTail W enc y) / (n : ℝ) +
          100000 * p.C ^ 4 * p.t := by
  filter_upwards [eventually_largeN_and_small_err W p M hM_top hM_rate] with n ⟨hLN, herr⟩ enc
  have h1 := dh_fixed_n_comparison_enc W hpi p hLN enc
  linarith

/-- **Main Track B Comparison Theorem (`dh_dual_clock_comparison`)**:
    for any pairwise-intersecting `W`, rate `R ≥ 0`, parameter bundle `p : TrackBParams W R`
    (carrying `3 ≤ p.K ≤ p.A ^ 20`), and rate-`R` message sequence `M` with `M n → ∞`,
    eventually in `n`,
    `V_KD (W.smooth p.A) p.K n R ≤ (log (M n) / n - expAvReal W n (M n)) + 100000 * p.C ^ 4 * p.t`. -/
theorem dh_dual_clock_comparison {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R : ℝ} (hR : 0 ≤ R)
    (p : TrackBParams W R)
    (M : ℕ → ℕ)
    (hM_top : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hM_rate : Filter.Tendsto (fun n => Real.log (M n : ℝ) / (n : ℝ)) Filter.atTop (nhds R)) :
    ∀ᶠ n in Filter.atTop,
      TrackA.V_KD (W.smooth p.A p.A_nonneg) p.K n p.K_pos R hR ≤
        (Real.log (M n : ℝ) / (n : ℝ) - expAvReal W n (M n)) +
        100000 * p.C ^ 4 * p.t := by
  filter_upwards [eventually_largeN_and_small_err W p M hM_top hM_rate] with n ⟨hLN, herr⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hLN.hn
  have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hLN.hM1
  obtain ⟨C, hC⟩ := optAvgErr_attained W n (M n) hLN.hM1
  have hml_le : (∑ y : Fin n → Y, mlTail W C.enc y) / (M n : ℝ) ≤ optAvgErr W n (M n) := by
    rw [← hC]; exact ml_decoding_le W C
  have hopt_pos : 0 < optAvgErr W n (M n) :=
    optAvgErr_pos_of_pairwiseIntersecting W hpi n (M n) hLN.hM2
  have hml_pos : 0 < ∑ y : Fin n → Y, mlTail W C.enc y := by
    obtain ⟨dec, hdec⟩ := exists_ml_decoder W hLN.hM1 C.enc
    have hge : optAvgErr W n (M n) ≤ (∑ y : Fin n → Y, mlTail W C.enc y) / (M n : ℝ) := by
      rw [← hdec]; exact optAvgErr_le W ⟨C.enc, dec⟩
    have hpos_div : 0 < (∑ y : Fin n → Y, mlTail W C.enc y) / (M n : ℝ) :=
      lt_of_lt_of_le hopt_pos hge
    exact (div_pos_iff_of_pos_right hM_pos).mp hpos_div
  have hlog_ml_le : Real.log (∑ y : Fin n → Y, mlTail W C.enc y) / (n : ℝ) ≤
      Real.log (M n : ℝ) / (n : ℝ) - expAvReal W n (M n) := by
    have hlog := Real.log_le_log (div_pos hml_pos hM_pos) hml_le
    rw [Real.log_div hml_pos.ne' hM_pos.ne'] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
    rw [sub_div] at hdiv
    unfold expAvReal
    linarith [show -(1 / (n : ℝ)) * Real.log (optAvgErr W n (M n)) =
      -(Real.log (optAvgErr W n (M n)) / (n : ℝ)) by ring]
  have hcmp := dh_fixed_n_comparison_enc W hpi p hLN C.enc
  linarith

end FeedbackDMC.TrackB
