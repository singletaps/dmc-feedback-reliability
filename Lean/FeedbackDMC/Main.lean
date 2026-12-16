module

public import FeedbackDMC.TrackA.MainFormulaCT
public import FeedbackDMC.TrackA.BinaryDepthCZ
public import FeedbackDMC.TrackB.MainTheoremDD
public import FeedbackDMC.TrackC.OddCycleJump
public import FeedbackDMC.TrackC.Smoothing
public import FeedbackDMC.TrackC.DelayStability
public import FeedbackDMC.TrackC.DelayedRateLimit
public import FeedbackDMC.TrackD.CriticalMainDP
public import FeedbackDMC.TrackD.UniversalComparisonDY
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Grand Unified Theorem: Fixed-Length Causal Noiseless-Feedback Reliability Function of Every Finite DMC

This module unifies all four formalization tracks (`TrackA`, `TrackB`, `TrackC`, `TrackD`)
into an operational characterization of the fixed-length causal noiseless-feedback
reliability function of **every** finite discrete memoryless channel `W : DMC X Y`
(allowing arbitrary zero transitions, asymmetric rows, and all-zero columns), directly from
the literal operational definition of `FeedbackEncoder` / `FeedbackCode` in `FeedbackCode.lean`.

Source: G20, DP §4 and the G19 DI §§1–3 definitions. See PAPER_MAP.md.

## Unified Results (`namespace FeedbackDMC`)
1. `feedbackReliabilityExact`: unified `ENNReal`-valued reliability function for exact integer
   message counts `M_n = exactMsgCount n R = ⌈exp(n R)⌉` for positive rates in five regimes. At zero the one-message rule gives ⊤.
   - `r(W) = 1` (pairwise-intersecting supports): `TrackB.E_smooth W R` (`DD`, specializing to
     `TrackA.E_game W R` when `W` is strictly positive via `CT`),
   - `r(W) ≥ 2, 0 < R < R₀(W)`: `⊤` (eventually zero error, `ZeroError`),
   - `r(W) ≥ 2, R > R₀(W)`: `spherePackingExp W R` (`SuperCritical`),
   - `r(W) = κ(W) ≥ 2, R = R₀(W)`: `⊤` (zero error at every blocklength `n`, `ZeroError`),
   - `2 ≤ r(W) < κ(W), R = R₀(W)`: `ENNReal.ofReal (TrackD.criticalExp W)` (exact rational LP
     limit `lim_{e↓0} P_e`, `CriticalMainDP`).
2. `general_finite_dmc_exact_reliability`: for EVERY finite DMC `W` and EVERY `R > 0`, BOTH
   `expAv W n (exactMsgCount n R)` and `expMax W n (exactMsgCount n R)` converge to the exact
   same limit `feedbackReliabilityExact W R`.
3. `general_finite_dmc_exact_classification`: complete 5-branch operational + quantitative
   classification for exact message counts.
4. `general_finite_dmc_rateLimit_DI2`: complete `DI (2)` rate-limit classification for EVERY
   finite DMC `W` and EVERY `R ≥ 0`.
5. `general_finite_dmc_smoothing_limit`: complete smoothing limit `lim_{A→∞} E_{W^A}(R)` for
   EVERY finite DMC `W` and EVERY `R ≥ 0` (`DD` for `r = 1`, `DI (1)` for `r ≥ 2`).
6. Selected consequences of G17–G20. The umbrella module also imports FixedMessages
   (operational P and CY) and DelayedRateLimit (DI §4 for disjoint supports).
-/

@[expose] public section

namespace FeedbackDMC

open Filter Topology

/-! ### 1. Unified Reliability Functions (`ENNReal`) -/

/-- The unified exact-message-count (`M_n = ⌈exp(n R)⌉`) feedback reliability function of any
    finite DMC `W` at any rate `R ≥ 0`. -/
noncomputable def feedbackReliabilityExact {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) (hR : 0 ≤ R) : ENNReal := by
  classical
  exact
    if R = 0 then
      ⊤
    else if disjointSupportCount W = 1 then
      ENNReal.ofReal (@TrackB.E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)
    else if R < R0 W then
      ⊤
    else if R0 W < R then
      spherePackingExp W R
    else if (disjointSupportCount W : ℝ) = kappa W then
      ⊤
    else
      ENNReal.ofReal (TrackD.criticalExp W)

/-- The unified rate-limit (`liminf (log M_n / n) ≥ R`) feedback reliability function `ℰ(W, R)`
    of any finite DMC `W` at any rate `R ≥ 0` (`DI (2)`). -/
noncomputable def feedbackReliabilityRateLimit {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) (hR : 0 ≤ R) : ENNReal := by
  classical
  exact
    if disjointSupportCount W = 1 then
      ENNReal.ofReal (@TrackB.E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)
    else if R ≤ R0 W then
      ⊤
    else
      spherePackingExp W R

/-- The unified smoothing limit `E^+(W, R) = lim_{A→∞} E_{W^A}(R)` of any finite DMC `W` at any
    rate `R ≥ 0` (`DD` for `r = 1`, `DI (1)` for `r ≥ 2`). -/
noncomputable def feedbackReliabilitySmoothLimit {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) (hR : 0 ≤ R) : ENNReal := by
  classical
  exact
    if disjointSupportCount W = 1 then
      ENNReal.ofReal (@TrackB.E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)
    else
      spherePackingExp W R

/-! ### 2. Grand Unified Theorem 1: Exact Message Count `M_n = ⌈exp(n R)⌉` -/

/-- **GRAND UNIFIED THEOREM (Exact Message Count `M_n = ⌈exp(n R)⌉`)**:
    For **every** finite DMC `W : DMC X Y` (allowing arbitrary zero transitions, asymmetric rows,
    and all-zero columns) and **every** fixed positive rate `R > 0`, BOTH the average-error
    exponent `expAv W n (exactMsgCount n R)` and the maximal-error exponent
    `expMax W n (exactMsgCount n R)` converge to the exact same limit
    `feedbackReliabilityExact W R hR.le`. -/
theorem general_finite_dmc_exact_reliability
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n : ℕ => expAv W n (exactMsgCount n R)) atTop
      (𝓝 (feedbackReliabilityExact W R hR.le)) ∧
    Tendsto (fun n : ℕ => expMax W n (exactMsgCount n R)) atTop
      (𝓝 (feedbackReliabilityExact W R hR.le)) := by
  classical
  have hr1 : 1 ≤ disjointSupportCount W := one_le_disjointSupportCount W
  by_cases hreq1 : disjointSupportCount W = 1
  · -- Branch 1: `r(W) = 1` (`W.PairwiseIntersecting`) via Track B `DD`
    have hpi : W.PairwiseIntersecting :=
      (disjointSupportCount_eq_one_iff_pairwiseIntersecting W).mp hreq1
    have hDD := TrackB.main_theorem_DD_exactMsgCount W hpi hR
    simpa [feedbackReliabilityExact, hR.ne', hreq1] using ⟨hDD.2.2.1, hDD.2.2.2⟩
  · have hr2 : 2 ≤ disjointSupportCount W := by omega
    by_cases hlt : R < R0 W
    · -- Branch 2: `r(W) ≥ 2` and `0 < R < R₀(W)` via Track C `ZeroError`
      have hz := TrackC.zero_error_of_lt_R0 W hr2 hR.le hlt
      have htop_av : Tendsto (fun n : ℕ => expAv W n (exactMsgCount n R)) atTop (𝓝 ⊤) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hz] with n hn
        exact hn.2.2.symm
      have htop_max : Tendsto (fun n : ℕ => expMax W n (exactMsgCount n R)) atTop (𝓝 ⊤) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hz] with n hn
        exact hn.2.1.symm
      simpa [feedbackReliabilityExact, hR.ne', hreq1, hlt] using ⟨htop_av, htop_max⟩
    · by_cases hgt : R0 W < R
      · -- Branch 3: `r(W) ≥ 2` and `R > R₀(W)` via Track C `SuperCritical`
        have hsc := TrackC.superCritical_exactMsgCount_tendsto W hr2 hgt
        simpa [feedbackReliabilityExact, hR.ne', hreq1, hlt, hgt] using ⟨hsc.1, hsc.2.1⟩
      · have hReq : R = R0 W := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        by_cases hκeq : (disjointSupportCount W : ℝ) = kappa W
        · -- Branch 4: `r(W) = κ(W) ≥ 2` and `R = R₀(W)` via Track C `ZeroError`
          have htop_av : Tendsto (fun n : ℕ => expAv W n (exactMsgCount n R)) atTop (𝓝 ⊤) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop 1] with n _
            rw [hReq]
            exact (TrackC.expAv_eq_top_of_optMaxErr_eq_zero W
              (exactMsgCount_pos n (R0 W))
              (TrackC.zero_error_of_disjoint_eq_kappa W hr2 hκeq n)).symm
          have htop_max : Tendsto (fun n : ℕ => expMax W n (exactMsgCount n R)) atTop (𝓝 ⊤) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop 1] with n _
            rw [hReq]
            exact (TrackC.expMax_eq_top_of_optMaxErr_eq_zero W
              (TrackC.zero_error_of_disjoint_eq_kappa W hr2 hκeq n)).symm
          simpa [feedbackReliabilityExact, hR.ne', hreq1, hlt, hgt, hκeq] using ⟨htop_av, htop_max⟩
        · -- Branch 5: `2 ≤ r(W) < κ(W)` and `R = R₀(W)` via Track D `CriticalMainDP`
          have hle_κ : (disjointSupportCount W : ℝ) ≤ kappa W := disjointSupportCount_le_kappa W
          have hlt_κ : (disjointSupportCount W : ℝ) < kappa W := lt_of_le_of_ne hle_κ hκeq
          have hDP := TrackD.critical_exact_limit_DP W hr2 hlt_κ
          rw [show feedbackReliabilityExact W R hR.le = ENNReal.ofReal (TrackD.criticalExp W) by
            simp [feedbackReliabilityExact, hR.ne', hreq1, hlt, hgt, hκeq]]
          rw [hReq]
          exact ⟨hDP.2.2.2, hDP.2.2.1⟩

/-- **Complete 5-Branch Exact Classification Theorem**:
    explicitly exposes the five exhaustive regimes of `general_finite_dmc_exact_reliability`
    together with their exact structural characterizations (`CT`, `DD`, `ZeroError`, `SuperCritical`,
    `DP`). -/
theorem general_finite_dmc_exact_classification
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 < R) :
    -- Branch 1: `r(W) = 1`
    (disjointSupportCount W = 1 →
      feedbackReliabilityExact W R hR.le =
        ENNReal.ofReal (@TrackB.E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR.le) ∧
      (W.IsStrictlyPositive →
        @TrackB.E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR.le =
          @TrackA.E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR.le)) ∧
    -- Branch 2: `r(W) ≥ 2, R < R₀(W)`
    (2 ≤ disjointSupportCount W → R < R0 W →
      feedbackReliabilityExact W R hR.le = ⊤ ∧
      ∀ᶠ n in atTop, optMaxErr W n (exactMsgCount n R) = 0) ∧
    -- Branch 3: `r(W) ≥ 2, R > R₀(W)`
    (2 ≤ disjointSupportCount W → R0 W < R →
      feedbackReliabilityExact W R hR.le = spherePackingExp W R ∧
      spherePackingExp W R = ENNReal.ofReal (spherePackingReal W R)) ∧
    -- Branch 4: `r(W) = κ(W) ≥ 2, R = R₀(W)`
    (2 ≤ disjointSupportCount W → (disjointSupportCount W : ℝ) = kappa W → R = R0 W →
      feedbackReliabilityExact W R hR.le = ⊤ ∧
      ∀ n : ℕ, optMaxErr W n (exactMsgCount n R) = 0) ∧
    -- Branch 5: `2 ≤ r(W) < κ(W), R = R₀(W)`
    (2 ≤ disjointSupportCount W → (disjointSupportCount W : ℝ) < kappa W → R = R0 W →
      feedbackReliabilityExact W R hR.le = ENNReal.ofReal (TrackD.criticalExp W) ∧
      (∀ (e : ℚ), 0 < e → e < 1 / 100 → Nonempty (TrackD.DQParams W e)) ∧
      (∀ {e : ℚ} (P : TrackD.DQParams W e),
        |TrackD.P_e P - TrackD.criticalExp W| ≤ 10 * (e : ℝ)) ∧
      spherePackingReal W (R0 W) ≤ TrackD.criticalExp W ∧
      TrackD.criticalExp W ≤ max (spherePackingReal W (R0 W)) (TrackD.B_star W)) := by
  classical
  have : Nonempty Y := nonempty_Y_of_dmc W
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hr1
    refine ⟨by simp [feedbackReliabilityExact, hR.ne', hr1], fun hpos =>
      TrackB.E_smooth_eq_E_game_of_strictlyPositive W hpos R hR.le⟩
  · intro hr2 hlt
    have hne1 : disjointSupportCount W ≠ 1 := by omega
    refine ⟨by simp [feedbackReliabilityExact, hR.ne', hne1, hlt], ?_⟩
    filter_upwards [TrackC.zero_error_of_lt_R0 W hr2 hR.le hlt] with n hn
    exact hn.1
  · intro hr2 hgt
    have hne1 : disjointSupportCount W ≠ 1 := by omega
    have hnlt : ¬ R < R0 W := not_lt_of_gt hgt
    refine ⟨by simp [feedbackReliabilityExact, hR.ne', hne1, hnlt, hgt],
      spherePackingExp_eq_ofReal_of_gt_R0 W hgt⟩
  · intro hr2 hκeq hReq
    have hne1 : disjointSupportCount W ≠ 1 := by omega
    have hnlt : ¬ R < R0 W := by linarith
    have hngt : ¬ R0 W < R := by linarith
    refine ⟨by simp [feedbackReliabilityExact, hR.ne', hne1, hnlt, hngt, hκeq], fun n => ?_⟩
    rw [hReq]
    exact TrackC.zero_error_of_disjoint_eq_kappa W hr2 hκeq n
  · intro hr2 hκlt hReq
    have hne1 : disjointSupportCount W ≠ 1 := by omega
    have hnlt : ¬ R < R0 W := by linarith
    have hngt : ¬ R0 W < R := by linarith
    have hκne : (disjointSupportCount W : ℝ) ≠ kappa W := ne_of_lt hκlt
    have hcls := TrackD.critical_full_classification_DP W hr2 hκlt
    exact ⟨by simp [feedbackReliabilityExact, hR.ne', hne1, hnlt, hngt, hκne],
      hcls.1.2.2.1, fun P => TrackD.criticalExp_approx_any_DQParams W hr2 hκlt P,
      hcls.1.2.2.2.2.1, hcls.1.2.2.2.2.2⟩

/-! ### 3. Grand Unified Theorem 2: Rate-Limit Reliability Function (`DI (2)`) -/

/-- **GRAND UNIFIED THEOREM (`DI (2)` Rate-Limit Classification)**:
    For **every** finite DMC `W : DMC X Y` and **every** `R ≥ 0`:
    1. (**Achievability**) There exists a sequence `M : ℕ → ℕ` with `∀ n, 1 ≤ M n`, `M → ∞`, and
       `(ln M_n) / n → R` whose BOTH `expAv` and `expMax` converge to
       `feedbackReliabilityRateLimit W R hR` (for eventual zero error when `r(W) ≥ 2, R ≤ R₀(W)`, see
       `TrackC.delayed_zero_error_rate_limit` with delay one).
    2. (**Converse**) For EVERY sequence `M : ℕ → ℕ` with `M → ∞` and
       `∀ δ > 0, ∀ᶠ n, R - δ ≤ (ln M_n) / n` (i.e. `liminf (ln M_n / n) ≥ R`),
       `limsup_n expAv W n (M n) ≤ feedbackReliabilityRateLimit W R hR` and
       `limsup_n expMax W n (M n) ≤ feedbackReliabilityRateLimit W R hR`. -/
theorem general_finite_dmc_rateLimit_DI2
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 ≤ R) :
    -- (1) Achievability
    (∃ M : ℕ → ℕ, (∀ n, 1 ≤ M n) ∧ Tendsto M atTop atTop ∧
      Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R) ∧
      Tendsto (fun n : ℕ => expAv W n (M n)) atTop
        (𝓝 (feedbackReliabilityRateLimit W R hR)) ∧
      Tendsto (fun n : ℕ => expMax W n (M n)) atTop
        (𝓝 (feedbackReliabilityRateLimit W R hR))) ∧
    -- (2) Converse over all rate-liminf ≥ R sequences with M_n → ∞
    (∀ M : ℕ → ℕ, Tendsto M atTop atTop →
      (∀ δ > 0, ∀ᶠ n : ℕ in atTop, R - δ ≤ Real.log (M n : ℝ) / (n : ℝ)) →
      Filter.limsup (fun n : ℕ => expAv W n (M n)) atTop ≤
        feedbackReliabilityRateLimit W R hR ∧
      Filter.limsup (fun n : ℕ => expMax W n (M n)) atTop ≤
        feedbackReliabilityRateLimit W R hR) := by
  classical
  have : Nonempty Y := nonempty_Y_of_dmc W
  have hr1 : 1 ≤ disjointSupportCount W := one_le_disjointSupportCount W
  by_cases hreq1 : disjointSupportCount W = 1
  · -- `r(W) = 1`: both achievability and converse come from Track B `DD`
    have hpi : W.PairwiseIntersecting :=
      (disjointSupportCount_eq_one_iff_pairwiseIntersecting W).mp hreq1
    rw [show feedbackReliabilityRateLimit W R hR = ENNReal.ofReal (TrackB.E_smooth W R hR) by
      simp [feedbackReliabilityRateLimit, hreq1]]
    constructor
    · refine ⟨fun n => TrackA.canonicalMsgCount n R,
        fun n => le_trans (by omega : 1 ≤ n + 2) (TrackA.canonicalMsgCount_ge n R),
        TrackA.tendsto_canonicalMsgCount_atTop R,
        TrackA.tendsto_log_canonicalMsgCount_div hR, ?_⟩
      have hDD := TrackB.main_theorem_DD W hpi hR
        (TrackA.tendsto_canonicalMsgCount_atTop R)
        (TrackA.tendsto_log_canonicalMsgCount_div hR)
      exact ⟨hDD.2.2.1, hDD.2.2.2⟩
    · intro M hM_top hM_lb
      have hup_av : Filter.limsup (fun n : ℕ => expAv W n (M n)) atTop ≤
          ENNReal.ofReal (TrackB.E_smooth W R hR) := by
        refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
        by_cases hb_top : b = ⊤
        · rw [hb_top]; exact le_top
        · have hb_gt : TrackB.E_smooth W R hR < b.toReal := by
            have h1 : ENNReal.ofReal (TrackB.E_smooth W R hR) < ENNReal.ofReal b.toReal := by
              rwa [ENNReal.ofReal_toReal hb_top]
            exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.lt_of_ne' (by
              intro h0
              have : b = 0 := (ENNReal.toReal_eq_zero_iff b).mp h0 |>.resolve_right hb_top
              rw [this] at hb
              exact not_lt_bot hb))).mp h1
          let ε : ℝ := b.toReal - TrackB.E_smooth W R hR
          have hε : 0 < ε := sub_pos.mpr hb_gt
          have hev := TrackB.dd_rate_liminf_upper W hpi hR hM_top hM_lb ε hε
          refine limsup_le_of_le (by isBoundedDefault) ?_
          filter_upwards [hev, hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hn hMn
          have hpos : 0 < optAvgErr W n (M n) := optAvgErr_pos_of_pairwiseIntersecting W hpi n (M n) hMn
          rw [expAv_eq_ofReal W hpos]
          calc ENNReal.ofReal (expAvReal W n (M n))
              ≤ ENNReal.ofReal (TrackB.E_smooth W R hR + ε) := ENNReal.ofReal_le_ofReal hn
            _ = ENNReal.ofReal b.toReal := by dsimp only [ε]; ring_nf
            _ = b := ENNReal.ofReal_toReal hb_top
      have hup_max : Filter.limsup (fun n : ℕ => expMax W n (M n)) atTop ≤
          Filter.limsup (fun n : ℕ => expAv W n (M n)) atTop := by
        refine limsup_le_limsup ?_
        filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop 1)] with n hMn
        exact expMax_le_expAv W n (M n) hMn
      exact ⟨hup_av, hup_max.trans hup_av⟩
  · have hr2 : 2 ≤ disjointSupportCount W := by omega
    by_cases hle : R ≤ R0 W
    · -- `r(W) ≥ 2, R ≤ R₀(W)`: value is `⊤`, converse is automatic, achievability by `ZeroError`
      rw [show feedbackReliabilityRateLimit W R hR = ⊤ by
        simp [feedbackReliabilityRateLimit, hreq1, hle]]
      refine ⟨?_, fun _ _ _ => ⟨le_top, le_top⟩⟩
      rcases lt_or_eq_of_le hle with hlt | hReq
      · rcases eq_or_lt_of_le hR with rfl | hRpos
        · -- `R = 0 < R₀(W)`
          obtain ⟨M, hM1, hMtop, hMrate, hzero⟩ := TrackC.exists_zero_error_seq_at_zero W hr2
          refine ⟨M, hM1, hMtop, hMrate, ?_, ?_⟩
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [hzero] with n hz
            exact (TrackC.expAv_eq_top_of_optMaxErr_eq_zero W (hM1 n) hz).symm
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [hzero] with n hz
            exact (TrackC.expMax_eq_top_of_optMaxErr_eq_zero W hz).symm
        · -- `0 < R < R₀(W)`
          have hz := TrackC.zero_error_of_lt_R0 W hr2 hR hlt
          refine ⟨fun n => exactMsgCount n R, fun n => exactMsgCount_pos n R,
            TrackA.tendsto_exactMsgCount_atTop hRpos,
            TrackA.tendsto_log_exactMsgCount_div hR, ?_, ?_⟩
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [hz] with n hn
            exact hn.2.2.symm
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [hz] with n hn
            exact hn.2.1.symm
      · -- `R = R₀(W)`
        obtain ⟨M, hM1, hMrate, hzero⟩ := TrackC.exists_zero_error_seq_at_R0 W hr2
        have hR0_pos : 0 < R0 W := R0_pos_of_two_le_disjoint W hr2
        have hMtop : Tendsto M atTop atTop := by
          rw [Filter.tendsto_atTop]
          intro B
          have hev_rate := hMrate.eventually (lt_mem_nhds (show R0 W / 2 < R0 W by linarith))
          let N : ℕ := max 1 (Nat.ceil (Real.log ((B : ℝ) + 1) / (R0 W / 2)) + 1)
          filter_upwards [hev_rate, Filter.eventually_ge_atTop N] with n hn_r hn_N
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlog_ge : (n : ℝ) * (R0 W / 2) < Real.log (M n : ℝ) := by
            have := (lt_div_iff₀ hn_pos).mp hn_r; linarith
          have hB_le : Real.log ((B : ℝ) + 1) ≤ (n : ℝ) * (R0 W / 2) := by
            have h1 : Real.log ((B : ℝ) + 1) / (R0 W / 2) ≤ (n : ℝ) := by
              have hc : Nat.ceil (Real.log ((B : ℝ) + 1) / (R0 W / 2)) ≤ n := by omega
              exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hc)
            exact (div_le_iff₀ (by linarith)).mp h1
          have hlt_log : Real.log ((B : ℝ) + 1) < Real.log (M n : ℝ) := lt_of_le_of_lt hB_le hlog_ge
          have hMpos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM1 n)
          have hB_lt : (B : ℝ) + 1 < (M n : ℝ) := (Real.log_lt_log_iff (by positivity) hMpos).mp hlt_log
          exact_mod_cast (show (B : ℝ) ≤ (M n : ℝ) by linarith)
        refine ⟨M, hM1, hMtop, hReq ▸ hMrate, ?_, ?_⟩
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hzero] with n hz
          exact (TrackC.expAv_eq_top_of_optMaxErr_eq_zero W (hM1 n) hz).symm
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hzero] with n hz
          exact (TrackC.expMax_eq_top_of_optMaxErr_eq_zero W hz).symm
    · -- `r(W) ≥ 2, R > R₀(W)`: value is `spherePackingExp W R`
      have hgt : R0 W < R := lt_of_not_ge hle
      have hRpos : 0 < R := lt_trans (R0_pos_of_two_le_disjoint W hr2) hgt
      rw [show feedbackReliabilityRateLimit W R hR = spherePackingExp W R by
        simp [feedbackReliabilityRateLimit, hreq1, hle]]
      constructor
      · have hsc := TrackC.superCritical_exactMsgCount_tendsto W hr2 hgt
        exact ⟨fun n => exactMsgCount n R, fun n => exactMsgCount_pos n R,
          TrackA.tendsto_exactMsgCount_atTop hRpos,
          TrackA.tendsto_log_exactMsgCount_div hR, hsc.1, hsc.2.1⟩
      · intro M hM_top hM_lb
        have hM_lb' : ∀ R' < R, ∀ᶠ n : ℕ in atTop, R' ≤ Real.log (M n : ℝ) / (n : ℝ) := by
          intro R' hR'
          have h := hM_lb (R - R') (sub_pos.mpr hR')
          filter_upwards [h] with n hn
          linarith
        have hup_av : Filter.limsup (fun n : ℕ => expAv W n (M n)) atTop ≤
            spherePackingExp W R :=
          TrackC.limsup_expAv_le_spherePacking W hgt M
            (hM_top.eventually (Filter.eventually_ge_atTop 1)) hM_lb'
        have hup_max : Filter.limsup (fun n : ℕ => expMax W n (M n)) atTop ≤
            Filter.limsup (fun n : ℕ => expAv W n (M n)) atTop := by
          refine limsup_le_limsup ?_
          filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop 1)] with n hMn
          exact expMax_le_expAv W n (M n) hMn
        exact ⟨hup_av, hup_max.trans hup_av⟩

/-! ### 4. Grand Unified Theorem 3: Smoothing Limit `E^+(W, R) = lim_{A→∞} E_{W^A}(R)` -/

/-- **GRAND UNIFIED SMOOTHING LIMIT THEOREM (`DD` + `DI (1)`)**:
    For **every** finite DMC `W : DMC X Y` and **every** `R ≥ 0`, the exact Track A reliability
    exponents `ENNReal.ofReal (E_game (W.smooth A) R)` of the smoothed positive channels converge
    as `A → ∞` to `feedbackReliabilitySmoothLimit W R hR` (`E_smooth W R` when `r(W) = 1`, and
    `spherePackingExp W R` when `r(W) ≥ 2`). -/
theorem general_finite_dmc_smoothing_limit
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun A : ℝ =>
      ENNReal.ofReal (@TrackB.E_smooth_A X Y _ _ _ (nonempty_Y_of_dmc W) W
        (max A 0) (le_max_right A 0) R hR))
      atTop (𝓝 (feedbackReliabilitySmoothLimit W R hR)) := by
  classical
  have : Nonempty Y := nonempty_Y_of_dmc W
  have hr1 : 1 ≤ disjointSupportCount W := one_le_disjointSupportCount W
  by_cases hreq1 : disjointSupportCount W = 1
  · have hpi : W.PairwiseIntersecting :=
      (disjointSupportCount_eq_one_iff_pairwiseIntersecting W).mp hreq1
    rw [show feedbackReliabilitySmoothLimit W R hR = ENNReal.ofReal (TrackB.E_smooth W R hR) by
      simp [feedbackReliabilitySmoothLimit, hreq1]]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (TrackB.tendsto_E_smooth_A_E_smooth W hpi R hR)
  · have hr2 : 2 ≤ disjointSupportCount W := by omega
    rw [show feedbackReliabilitySmoothLimit W R hR = spherePackingExp W R by
      simp [feedbackReliabilitySmoothLimit, hreq1]]
    let M : ℕ → ℕ := fun n => TrackA.canonicalMsgCount n R
    have hM1 : ∀ n, 1 ≤ M n := fun n => le_trans (by omega : 1 ≤ n + 2) (TrackA.canonicalMsgCount_ge n R)
    have hM_top : Tendsto M atTop atTop := TrackA.tendsto_canonicalMsgCount_atTop R
    have hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R) :=
      TrackA.tendsto_log_canonicalMsgCount_div hR
    have hDI1 := (TrackC.disjoint_smoothing_eq_spherePacking W hr2 hR M hM1 hM_rate).2.2.2.2.2
    refine hDI1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with A hA
    have hmax : max A 0 = A := max_eq_left hA
    simp only [hA, ↓reduceDIte]
    have hCT := (TrackA.main_formula_CT (W.smooth A hA) (W.smooth_isStrictlyPositive A hA) hR
      hM_top hM_rate).2.2.1
    rw [hCT.limsup_eq]
    congr 1
    simp [TrackB.E_smooth_A, hmax]

/-! ### 5. Flagship Component Re-Exports (G17–G20) -/

/-- **G18 `CT` (Code-Tree-Free Strictly Positive DMC Formula)**: re-export. -/
theorem theorem_CT_strictly_positive
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => expAvReal W n (M n)) atTop
      (𝓝 (@TrackA.E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)) ∧
    Tendsto (fun n : ℕ => expMaxReal W n (M n)) atTop
      (𝓝 (@TrackA.E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)) := by
  have h := TrackA.main_formula_CT W hpos hR hM_top hM_rate
  exact ⟨h.1, h.2.1⟩

/-- **G18 `CZ` (Binary Strictly Positive DMC Needing Arbitrarily Many Layers)**: re-export. -/
theorem theorem_CZ_binary_arbitrary_depth (K : ℕ) (hK : 3 ≤ K) :
    let W := TrackA.czChannel K hK
    W.IsStrictlyPositive ∧
      ∃ (R_max Δ : ℝ), 0 < R_max ∧ 0 < Δ ∧
        ∀ (R : ℝ) (hR : 0 ≤ R), R ≤ R_max →
          TrackA.E_layer W K (by omega) R hR ≥ TrackA.E_layer W (K + 1) (by omega) R hR + Δ / 2 ∧
          TrackA.E_layer W (K + 1) (by omega) R hR < TrackA.E_layer W K (by omega) R hR ∧
          TrackA.E_game W R hR ≤ TrackA.E_layer W (K + 1) (by omega) R hR :=
  TrackA.binary_arbitrary_depth_CZ K hK

/-- **G17 `CR` (Duplicated 5-Cycle Strict Critical Jump `log 4 < log 32` at `R₀ = log(5/2)`)**:
    re-export. -/
theorem theorem_CR_odd_cycle_five_jump :
    disjointSupportCount TrackC.oddCycleFive = 2 ∧
    kappa TrackC.oddCycleFive = 5 / 2 ∧
    R0 TrackC.oddCycleFive = Real.log (5 / 2) ∧
    spherePackingReal TrackC.oddCycleFive (R0 TrackC.oddCycleFive) = Real.log 4 ∧
    Tendsto (fun n : ℕ =>
        expAvReal TrackC.oddCycleFive n (exactMsgCount n (R0 TrackC.oddCycleFive)))
      atTop (𝓝 (Real.log 32)) ∧
    Tendsto (fun n : ℕ =>
        expMaxReal TrackC.oddCycleFive n (exactMsgCount n (R0 TrackC.oddCycleFive)))
      atTop (𝓝 (Real.log 32)) ∧
    Real.log 4 < Real.log 32 :=
  TrackC.oddCycleFive_jump

/-- **G19 `DI §5` (Two-Sided Channel Continuity at `r(W) = 1`)**: re-export. -/
theorem theorem_DI5_channel_continuity
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hr : disjointSupportCount W = 1) (R : ℝ) (hR : 0 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < W.minPos ∧
      ∀ U : DMC X Y, TrackC.channelDist U W < δ →
        disjointSupportCount U = 1 ∧
        |TrackB.E_smooth U R hR - TrackB.E_smooth W R hR| ≤ ε :=
  TrackB.E_smooth_continuous_in_channel_DI5 W hr R hR hε

/-- **G20 `DZ` (Explicit 16×13 Asymmetric Channel Exact Critical Formula)**: re-export. -/
theorem theorem_DZ_asymmetric_16x13 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    kappa (TrackD.asymmetric47DMC ε hε0 hε1) = 4 ∧
    disjointSupportCount (TrackD.asymmetric47DMC ε hε0 hε1) = 2 ∧
    spherePackingReal (TrackD.asymmetric47DMC ε hε0 hε1) (Real.log 4) =
      Real.log (47 / 36) + (-Real.log ε) / 4 ∧
    Tendsto (fun n : ℕ => expMaxReal (TrackD.asymmetric47DMC ε hε0 hε1) n (4 ^ n)) atTop
      (𝓝 (Real.log (47 / 36) + (-Real.log ε) * TrackD.beta4)) ∧
    Tendsto (fun n : ℕ => expAvReal (TrackD.asymmetric47DMC ε hε0 hε1) n (4 ^ n)) atTop
      (𝓝 (Real.log (47 / 36) + (-Real.log ε) * TrackD.beta4)) ∧
    1 / 2 + 1 / 32000 < TrackD.beta4 ∧ TrackD.beta4 < 1 := by
  have hinv := TrackD.asymmetric47DMC_invariants ε hε0 hε1
  have hsp := TrackD.asymmetric47DMC_spherePackingReal ε hε0 hε1
  have hlim := TrackD.asymmetric47DMC_exact_limits ε hε0 hε1
  have hb := TrackD.beta4_bounds
  exact ⟨hinv.1, hinv.2.2.1, hsp, hlim.1, hlim.2, hb.1, hb.2⟩

/-! ### Exact counts at zero and the rational formulation of the critical branch -/

/-- With the literal ceiling at rate zero there is one message. This is distinct from
the zero-rate convention of CT, DD and DI (2), which requires diverging message counts. -/
theorem exact_zero_rate {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] (W : DMC X Y) :
    feedbackReliabilityExact W 0 le_rfl = ⊤ ∧
    ∀ n : ℕ, exactMsgCount n 0 = 1 ∧ optAvgErr W n (exactMsgCount n 0) = 0 ∧
      optMaxErr W n (exactMsgCount n 0) = 0 ∧
      expAv W n (exactMsgCount n 0) = ⊤ ∧ expMax W n (exactMsgCount n 0) = ⊤ := by
  refine ⟨by simp [feedbackReliabilityExact], ?_⟩
  intro n
  have hc : exactMsgCount n 0 = 1 := by simp [exactMsgCount]
  rw [hc]
  obtain ⟨C, hC⟩ := optMaxErr_attained W n 1 (by decide)
  have hz : optMaxErr W n 1 = 0 := by
    refine le_antisymm ?_ (optMaxErr_nonneg W n 1 (by decide))
    rw [← hC, maxErr, dite_eq_left (by decide : 0 < 1)]
    refine Finset.sup'_le _ _ fun m _ => ?_
    have h : ∀ y, C.dec y = m := fun _ => Subsingleton.elim _ _
    simp [condErr, h]
  exact ⟨rfl, TrackC.optAvgErr_eq_zero_of_optMaxErr_eq_zero W le_rfl hz, hz,
    TrackC.expAv_eq_top_of_optMaxErr_eq_zero W le_rfl hz,
    TrackC.expMax_eq_top_of_optMaxErr_eq_zero W hz⟩

/-- Exact integer counts for all nonnegative rates, including the one-message case. -/
theorem general_finite_dmc_exact_reliability_nonneg
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => expAv W n (exactMsgCount n R)) atTop
      (𝓝 (feedbackReliabilityExact W R hR)) ∧
    Tendsto (fun n : ℕ => expMax W n (exactMsgCount n R)) atTop
      (𝓝 (feedbackReliabilityExact W R hR)) := by
  rcases hR.eq_or_lt with rfl | hp
  · obtain ⟨hv,hn⟩ := exact_zero_rate W
    rw [hv]
    exact ⟨tendsto_const_nhds.congr fun n => (hn n).2.2.2.1.symm,
      tendsto_const_nhds.congr fun n => (hn n).2.2.2.2.symm⟩
  · exact general_finite_dmc_exact_reliability W hp

/-- G20 DP (1)–(2) directly in terms of the maximum feasible rational target in DQ (5).
The statement does not define the common value using an operational limsup. -/
theorem critical_rational_limit
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W)
    (hk : (disjointSupportCount W : ℝ) < kappa W) :
    (∀ e : ℚ, 0 < e → e < 1 / 100 → Nonempty (TrackD.DQParams W e)) ∧
    ∃ v : ℝ, 0 ≤ v ∧
      Tendsto (fun n : ℕ => expAv W n (Nat.ceil (kappa W ^ n))) atTop (𝓝 (ENNReal.ofReal v)) ∧
      Tendsto (fun n : ℕ => expMax W n (Nat.ceil (kappa W ^ n))) atTop (𝓝 (ENNReal.ofReal v)) ∧
      (∀ (e : ℚ) (P : TrackD.DQParams W e),
        IsGreatest {b : ℚ | b ∈ P.targetGrid ∧ TrackD.DQFeasible_rat P b} (TrackD.P_eQ P) ∧
        |(TrackD.P_eQ P : ℝ) - v| ≤ 10 * (e : ℝ)) ∧
      ∀ (e : ℕ → ℚ), Tendsto (fun j => (e j : ℝ)) atTop (𝓝 0) →
        ∀ P : (j : ℕ) → TrackD.DQParams W (e j),
          Tendsto (fun j => (TrackD.P_eQ (P j) : ℝ)) atTop (𝓝 v) := by
  have hc (n : ℕ) : exactMsgCount n (R0 W) = Nat.ceil (kappa W ^ n) := by
    rw [exactMsgCount, R0, Real.exp_nat_mul, Real.exp_log (kappa_pos W)]
  obtain ⟨_,_,hm,ha⟩ := TrackD.critical_exact_limit_DP W hr hk
  refine ⟨TrackD.exists_DQParams_unconditional W hr hk, TrackD.criticalExp W,
    (TrackD.criticalExp_bounds W hr hk).1, ?_, ?_, ?_, ?_⟩
  · simpa only [hc] using ha
  · simpa only [hc] using hm
  · intro e P
    refine ⟨⟨⟨TrackD.P_eQ_mem_targetGrid P, TrackD.DQFeasible_rat_P_eQ P⟩,
      fun _ hb => TrackD.le_P_eQ P hb.1 hb.2⟩, ?_⟩
    rw [← TrackD.P_e_eq_cast_P_eQ]
    exact TrackD.criticalExp_approx_any_DQParams W hr hk P
  · intro e he P
    simpa only [TrackD.P_e_eq_cast_P_eQ] using TrackD.criticalExp_tendsto_P_e W hr hk e he P

end FeedbackDMC
