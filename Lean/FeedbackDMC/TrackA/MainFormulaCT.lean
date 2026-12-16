module

public import FeedbackDMC.TrackA.AchievabilityCV
public import FeedbackDMC.TrackA.ConverseCW
public import FeedbackDMC.TrackA.LayersCY

/-!
# Theorem `CT`: Code-Tree-Free Full-Rate Variational Formula (`不含码树的全速率公式.md`)

Assembles the achievability bound (`AchievabilityCV`), the fixed-capacity converse
(`ConverseCW`), the inner time-mesh limit (`RecordGame`), the rate-modulus & layer
structure (`GridApproxCX`, `LayersCY`), and `RateChecks.Records.record_formula` to
establish Theorem `CT` for every strictly positive finite DMC `W` and rate `R ≥ 0`:

1. **Full-rate convergence (CT Eq. (1))**: for any message sequence `M : ℕ → ℕ` with
   `M n → ∞` and `ln (M n) / n → R ≥ 0`,
   - `main_formula_CT_avg`: `expAvReal W n (M n) → E_game W R hR`,
   - `main_formula_CT_max`: `expMaxReal W n (M n) → E_game W R hR` (via Markov expurgation),
   - `main_formula_CT`: all four metrics (`expAvReal`, `expMaxReal`, `expAv`, `expMax`)
     converge to `E_game W R hR` (and `ENNReal.ofReal (E_game W R hR)`), deriving
     `Nonempty Y` internally from `W`,
   - `main_formula_CT_exactMsgCount`: specialization to `M n = exactMsgCount n R = ⌈e^{n R}⌉`
     for every positive rate `R > 0`.
2. **Explicit two-sided truncations & capacity hierarchy (CT Eq. (2)–(3))**:
   - `E_game_nonneg`, `E_game_le_spherePacking`, `E_layer_tendsto_E_game`,
   - `E_layer_truncation_CT`: `0 ≤ E_layer W K _ R hR - E_game W R hR ≤ 100 * (C_const W R)^2 * η`
     for `0 < η ≤ 1/16` and `K ≥ K0_param W R η`,
   - `E_game_ge_sub_V_KD_CT` (CT Eq. (2)), `E_game_le_sub_V_KD_CT` (CT Eq. (3)), and
     `E_game_V_KD_approx_CT` (combined explicit `(K, D)` approximation).
3. **Regularity & operational comparison helpers**:
   - `E_game_anti_R`: monotonicity in rate `R ≥ 0`,
   - `E_game_rate_sqrt_bound`, `E_game_abs_sub_le`, `E_game_continuous`: uniform
     `1/2`-Hölder modulus `|E_game R₁ - E_game R₂| ≤ W.L * √(2 * |R₁ - R₂|)` and global
     continuity on `ℝ` via `max R 0`,
   - Operational comparison bridges (`E_game_le_of_eventually_expAvReal_le`,
     `E_game_ge_of_eventually_expAvReal_ge`, `E_game_le_of_optAvgErr_ge`,
     `E_game_ge_of_optAvgErr_le`, `E_game_le_E_game_of_eventually_expAvReal_le`,
     `E_game_le_E_game_of_optAvgErr_ge`) for downstream tracks.
-/

@[expose] public section

namespace FeedbackDMC.TrackA

open Finset BigOperators Filter Topology

/-! ### 1. Constants, Message-Count Sequences, and Expurgation Helpers -/

/-- The CT/CV constant `C_const` and the CW constant `C_const_CW` coincide definitionally. -/
lemma C_const_CW_eq_C_const {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R : ℝ) : C_const_CW W R = C_const W R := rfl

private lemma tendsto_const_div_natCast (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_const_div_natCast_add_one (c : ℝ) :
    Tendsto (fun d : ℕ => c / ((d : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_log_double_div {R : ℝ} {M : ℕ → ℕ}
    (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => Real.log (((2 * M n : ℕ) : ℝ)) / (n : ℝ)) atTop (𝓝 R) := by
  have hsum : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ) + Real.log 2 / (n : ℝ))
      atTop (𝓝 R) := by
    simpa [add_zero] using hM_rate.add (tendsto_const_div_natCast (Real.log 2))
  refine hsum.congr' ?_
  filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop 1)] with n hM1
  have hMpos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hMpos.ne', add_div, add_comm]

private lemma expMaxReal_ge_expAvReal_double {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (hpos_max : 0 < optMaxErr W n M) :
    expAvReal W n (2 * M) - Real.log 2 / (n : ℝ) ≤ expMaxReal W n M := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle : optMaxErr W n M ≤ 2 * optAvgErr W n (2 * M) :=
    optMaxErr_le_two_optAvgErr_double W n M hM
  have hpos_2av : 0 < optAvgErr W n (2 * M) := by linarith
  have hlog : Real.log (optMaxErr W n M) ≤ Real.log 2 + Real.log (optAvgErr W n (2 * M)) := by
    calc Real.log (optMaxErr W n M)
        ≤ Real.log (2 * optAvgErr W n (2 * M)) := Real.log_le_log hpos_max hle
      _ = Real.log 2 + Real.log (optAvgErr W n (2 * M)) :=
          Real.log_mul (by norm_num) hpos_2av.ne'
  unfold expAvReal expMaxReal
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
  have hdiv : (1 / (n : ℝ)) * Real.log 2 = Real.log 2 / (n : ℝ) := by ring
  linarith

/-- For every positive rate `R > 0`, `exactMsgCount n R = ⌈exp (n * R)⌉ → ∞`. -/
lemma tendsto_exactMsgCount_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n : ℕ => exactMsgCount n R) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  refine ⟨Nat.ceil ((N : ℝ) / R), fun n hn => ?_⟩
  have h1 : (N : ℝ) / R ≤ (n : ℝ) :=
    (Nat.le_ceil ((N : ℝ) / R)).trans (Nat.cast_le.mpr hn)
  have h2 : (N : ℝ) ≤ (n : ℝ) * R := (div_le_iff₀ hR).mp h1
  have h3 : (N : ℝ) ≤ Real.exp ((n : ℝ) * R) := by
    linarith [Real.add_one_le_exp ((n : ℝ) * R)]
  have h4 : (N : ℝ) ≤ (exactMsgCount n R : ℝ) :=
    h3.trans (Nat.le_ceil (Real.exp ((n : ℝ) * R)))
  exact_mod_cast h4

/-- For every `R ≥ 0`, `ln (exactMsgCount n R) / n → R`. -/
lemma tendsto_log_exactMsgCount_div {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => Real.log (exactMsgCount n R : ℝ) / (n : ℝ)) atTop (𝓝 R) := by
  have hhi : Tendsto (fun n : ℕ => R + Real.log 2 / (n : ℝ)) atTop (𝓝 R) := by
    simpa [add_zero] using tendsto_const_nhds.add (tendsto_const_div_natCast (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : Real.exp ((n : ℝ) * R) ≤ (exactMsgCount n R : ℝ) :=
      Nat.le_ceil (Real.exp ((n : ℝ) * R))
    have hlog : (n : ℝ) * R ≤ Real.log (exactMsgCount n R : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hle
      rwa [Real.log_exp] at h
    rw [le_div_iff₀ hnR]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) :=
      Real.one_le_exp (mul_nonneg hnR.le hR)
    have hceil_lt : (exactMsgCount n R : ℝ) < Real.exp ((n : ℝ) * R) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hle2 : (exactMsgCount n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by linarith
    have hMpos : (0 : ℝ) < (exactMsgCount n R : ℝ) :=
      Nat.cast_pos.mpr (exactMsgCount_pos n R)
    have hlog : Real.log (exactMsgCount n R : ℝ) ≤ Real.log 2 + (n : ℝ) * R := by
      calc Real.log (exactMsgCount n R : ℝ)
          ≤ Real.log (2 * Real.exp ((n : ℝ) * R)) := Real.log_le_log hMpos hle2
        _ = Real.log 2 + Real.log (Real.exp ((n : ℝ) * R)) :=
            Real.log_mul (by norm_num) (Real.exp_pos _).ne'
        _ = Real.log 2 + (n : ℝ) * R := by rw [Real.log_exp]
    rw [div_le_iff₀ hnR]
    have hmul : (R + Real.log 2 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * R + Real.log 2 := by
      field_simp [hnR.ne']
    linarith

/-- Canonical diverging message-count sequence `⌈exp(n R)⌉ + n + 2` that works uniformly
    for all `R ≥ 0` (including `R = 0`) and is monotone in `R`. -/
noncomputable def canonicalMsgCount (n : ℕ) (R : ℝ) : ℕ :=
  exactMsgCount n R + n + 2

lemma canonicalMsgCount_ge (n : ℕ) (R : ℝ) : n + 2 ≤ canonicalMsgCount n R := by
  unfold canonicalMsgCount; omega

lemma canonicalMsgCount_mono_R {n : ℕ} {R₁ R₂ : ℝ} (hle : R₁ ≤ R₂) :
    canonicalMsgCount n R₁ ≤ canonicalMsgCount n R₂ := by
  unfold canonicalMsgCount exactMsgCount
  have hexp : Real.exp ((n : ℝ) * R₁) ≤ Real.exp ((n : ℝ) * R₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))
  have hceil : Nat.ceil (Real.exp ((n : ℝ) * R₁)) ≤ Nat.ceil (Real.exp ((n : ℝ) * R₂)) :=
    Nat.ceil_mono hexp
  omega

lemma tendsto_canonicalMsgCount_atTop (R : ℝ) :
    Tendsto (fun n : ℕ => canonicalMsgCount n R) atTop atTop :=
  tendsto_atTop_mono (fun n => by dsimp; have := canonicalMsgCount_ge n R; omega) tendsto_id

private lemma tendsto_log_add_four_div :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 4) / (n : ℝ)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => (2 * Real.sqrt ((n : ℝ) + 4)) / (n : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (16 / ε ^ 2)
    refine ⟨max 4 N, fun n hn => ?_⟩
    have hn4 : 4 ≤ n := (le_max_left 4 N).trans hn
    have hnN : N ≤ n := (le_max_right 4 N).trans hn
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hval_nn : 0 ≤ (2 * Real.sqrt ((n : ℝ) + 4)) / (n : ℝ) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
    have hlt_sq : 16 / ε ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr hnN)
    have h16 : 16 < (n : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hlt_sq
    have hnum_sq : (2 * Real.sqrt ((n : ℝ) + 4)) ^ 2 < ((n : ℝ) * ε) ^ 2 := by
      calc (2 * Real.sqrt ((n : ℝ) + 4)) ^ 2
          = 4 * ((n : ℝ) + 4) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
        _ ≤ 8 * (n : ℝ) := by linarith
        _ < 16 * (n : ℝ) := by linarith
        _ < ((n : ℝ) * ε ^ 2) * (n : ℝ) := mul_lt_mul_of_pos_right h16 hn_pos
        _ = ((n : ℝ) * ε) ^ 2 := by ring
    have hnum_lt : 2 * Real.sqrt ((n : ℝ) + 4) < (n : ℝ) * ε := by
      nlinarith [show 0 ≤ 2 * Real.sqrt ((n : ℝ) + 4) by positivity,
        show 0 ≤ (n : ℝ) * ε by positivity]
    exact (div_lt_iff₀ hn_pos).mpr (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hspos : 0 < Real.sqrt ((n : ℝ) + 4) := Real.sqrt_pos.mpr (by linarith)
    have hlog_sq : Real.log ((n : ℝ) + 4) = 2 * Real.log (Real.sqrt ((n : ℝ) + 4)) := by
      rw [Real.log_sqrt (by linarith)]; ring
    have hlog_le : Real.log (Real.sqrt ((n : ℝ) + 4)) ≤ Real.sqrt ((n : ℝ) + 4) := by
      linarith [Real.log_le_sub_one_of_pos hspos]
    exact div_le_div_of_nonneg_right (by linarith) hnR.le

lemma tendsto_log_canonicalMsgCount_div {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => Real.log (canonicalMsgCount n R : ℝ) / (n : ℝ)) atTop (𝓝 R) := by
  have hhi : Tendsto (fun n : ℕ => R + Real.log ((n : ℝ) + 4) / (n : ℝ)) atTop (𝓝 R) := by
    simpa [add_zero] using tendsto_const_nhds.add tendsto_log_add_four_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : Real.exp ((n : ℝ) * R) ≤ (canonicalMsgCount n R : ℝ) := by
      have h1 : Real.exp ((n : ℝ) * R) ≤ (exactMsgCount n R : ℝ) :=
        Nat.le_ceil (Real.exp ((n : ℝ) * R))
      have h2 : (exactMsgCount n R : ℝ) ≤ (canonicalMsgCount n R : ℝ) := by
        unfold canonicalMsgCount; exact_mod_cast (by omega : exactMsgCount n R ≤ _)
      exact h1.trans h2
    have hlog : (n : ℝ) * R ≤ Real.log (canonicalMsgCount n R : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hle
      rwa [Real.log_exp] at h
    rw [le_div_iff₀ hnR]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) :=
      Real.one_le_exp (mul_nonneg hnR.le hR)
    have hceil_lt : (exactMsgCount n R : ℝ) < Real.exp ((n : ℝ) * R) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hcast : (canonicalMsgCount n R : ℝ) = (exactMsgCount n R : ℝ) + (n : ℝ) + 2 := by
      unfold canonicalMsgCount; push_cast; ring
    have hle_prod : (canonicalMsgCount n R : ℝ) ≤ ((n : ℝ) + 4) * Real.exp ((n : ℝ) * R) := by
      rw [hcast]
      nlinarith
    have hMpos : (0 : ℝ) < (canonicalMsgCount n R : ℝ) := by
      have := canonicalMsgCount_ge n R
      exact Nat.cast_pos.mpr (by omega)
    have hlog : Real.log (canonicalMsgCount n R : ℝ) ≤ Real.log ((n : ℝ) + 4) + (n : ℝ) * R := by
      calc Real.log (canonicalMsgCount n R : ℝ)
          ≤ Real.log (((n : ℝ) + 4) * Real.exp ((n : ℝ) * R)) := Real.log_le_log hMpos hle_prod
        _ = Real.log ((n : ℝ) + 4) + Real.log (Real.exp ((n : ℝ) * R)) :=
            Real.log_mul (by positivity) (Real.exp_pos _).ne'
        _ = Real.log ((n : ℝ) + 4) + (n : ℝ) * R := by rw [Real.log_exp]
    rw [div_le_iff₀ hnR]
    have hmul : (R + Real.log ((n : ℝ) + 4) / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) * R + Real.log ((n : ℝ) + 4) := by
      field_simp [hnR.ne']
    linarith

/-! ### 2. Main Theorem `CT`: Full-Rate Reliability Formula (CT Eq. (1)) -/

/-- **Theorem `CT` (Average-Error Exponent)**:
    For every strictly positive finite DMC `W`, rate `R ≥ 0`, and message sequence `M : ℕ → ℕ`
    with `M n → ∞` and `ln (M n) / n → R`, the optimal average-error exponent converges to
    `E_game W R hR = R - sup_{K ≥ 1} inf_{D ≥ 1} (V_{K, D}(R) + L / D)`. -/
theorem main_formula_CT_avg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => expAvReal W n (M n)) atTop
      (𝓝 (@E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)) := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  have hR_shift : Tendsto (fun n : ℕ => Real.log (M (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 R) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hM_rate
  have he : Tendsto (fun d : ℕ => W.L / ((d : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_div_natCast_add_one W.L
  have hb : ∀ k d : ℕ,
      -W.L ≤ V_KD W (k + 1) (d + 1) (Nat.succ_pos k) R hR + W.L / ((d : ℝ) + 1) := by
    intro k d
    have h1 := (V_KD_bounds_tight W hpos (k + 1) (d + 1) (Nat.succ_pos k) R hR).1
    have h2 : 0 ≤ W.L / ((d : ℝ) + 1) := div_nonneg W.L_nonneg (by positivity)
    linarith
  have ht : ∀ k d : ℕ, V_KD W (k + 1) (d + 1) (Nat.succ_pos k) R hR ≤ R :=
    fun k d => (V_KD_bounds_tight W hpos (k + 1) (d + 1) (Nat.succ_pos k) R hR).2
  have hr : ∀ k d : ℕ, ∀ t > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      V_KD W (k + 1) (n + 1) (Nat.succ_pos k) R hR ≤
        V_KD W (k + 1) (d + 1) (Nat.succ_pos k) R hR + W.L / ((d : ℝ) + 1) + t :=
    fun k d _ htp => V_KD_refine_eventually W hpos (k + 1) (Nat.succ_pos k) R hR d htp
  have cv : ∀ t > (0 : ℝ), ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      U_n W (n + 1) (M (n + 1)) ≤ V_KD W (k + 1) (n + 1) (Nat.succ_pos k) R hR + t :=
    achievability_CV_record_formula W hpos hR hM_top hM_rate
  have cw : ∀ k : ℕ, ∀ t > (0 : ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      V_KD W (k + 1) (d + 1) (Nat.succ_pos k) R hR ≤ U_n W (n + 1) (M (n + 1)) + t := by
    intro k t htp
    have hcw := converse_CW_eventually W hpos R hR M hM_top hM_rate (k + 1) (Nat.succ_pos k) t htp
    rw [Filter.eventually_atTop] at hcw ⊢
    obtain ⟨D₀, hD₀⟩ := hcw
    refine ⟨D₀, fun d hd => ?_⟩
    have hn := hD₀ (d + 1) (by omega)
    rw [Filter.eventually_atTop] at hn ⊢
    obtain ⟨N₀, hN₀⟩ := hn
    exact ⟨N₀, fun n hn' => hN₀ (n + 1) (by omega)⟩
  have hrec := RateChecks.Records.record_formula (L := -W.L) (B := R) hR_shift he hb ht hr cv cw
  have hshift : Tendsto (fun n : ℕ => expAvReal W (n + 1) (M (n + 1))) atTop (𝓝 (E_game W R hR)) := by
    refine hrec.congr' ?_
    have hev_M : ∀ᶠ n : ℕ in atTop, 2 ≤ M (n + 1) :=
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr hM_top).eventually (Filter.eventually_ge_atTop 2)
    filter_upwards [hev_M] with n hM2
    have hU := U_n_eq_rate_sub_expAvReal W hpos (Nat.succ_pos n) hM2
    linarith
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

/-- Convergence of the real code-tree DP root value `U_n W n (M n)` to `R - E_game W R hR`. -/
theorem tendsto_U_n_sub_E_game {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => U_n W n (M n)) atTop (𝓝 (R - E_game W R hR)) := by
  have hav : Tendsto (fun n : ℕ => expAvReal W n (M n)) atTop (𝓝 (E_game W R hR)) :=
    main_formula_CT_avg W hpos hR hM_top hM_rate
  have hsub := hM_rate.sub hav
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hn hM2
  exact (U_n_eq_rate_sub_expAvReal W hpos (by omega) hM2).symm

/-- **Theorem `CT` (Max-Error Exponent)**:
    Under the same hypotheses as `main_formula_CT_avg`, Markov expurgation (`M_n ↔ 2 M_n`)
    yields convergence of the optimal maximum-error exponent to the identical limit `E_game W R hR`. -/
theorem main_formula_CT_max {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => expMaxReal W n (M n)) atTop
      (𝓝 (@E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)) := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  have hav : Tendsto (fun n : ℕ => expAvReal W n (M n)) atTop (𝓝 (E_game W R hR)) :=
    main_formula_CT_avg W hpos hR hM_top hM_rate
  have hM2_top : Tendsto (fun n : ℕ => 2 * M n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) hM_top
  have hM2_rate : Tendsto (fun n : ℕ => Real.log (((2 * M n : ℕ) : ℝ)) / (n : ℝ)) atTop (𝓝 R) :=
    tendsto_log_double_div hM_top hM_rate
  have hav2 : Tendsto (fun n : ℕ => expAvReal W n (2 * M n)) atTop (𝓝 (E_game W R hR)) :=
    main_formula_CT_avg W hpos hR hM2_top hM2_rate
  have hlo : Tendsto (fun n : ℕ => expAvReal W n (2 * M n) - Real.log 2 / (n : ℝ))
      atTop (𝓝 (E_game W R hR)) := by
    simpa [sub_zero] using hav2.sub (tendsto_const_div_natCast (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hav ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1,
      hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hn hM2
    have hpos_av : 0 < optAvgErr W n (M n) := optAvgErr_pos_of_pos W hpos n (M n) hM2
    have hpos_max : 0 < optMaxErr W n (M n) :=
      lt_of_lt_of_le hpos_av (optAvgErr_le_optMaxErr W n (M n) (by omega))
    exact expMaxReal_ge_expAvReal_double W (by omega) (by omega) hpos_max
  · filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hM2
    exact expMaxReal_le_expAvReal W (by omega) (optAvgErr_pos_of_pos W hpos n (M n) hM2)

/-- **Full Theorem `CT` (`main_formula_CT`)**:
    For every strictly positive finite DMC `W` (automatically deriving `Nonempty Y` from `W`
    and `Nonempty X`), rate `R ≥ 0`, and message sequence `M n → ∞` with `ln (M n) / n → R`,
    all four error-exponent metrics (`expAvReal`, `expMaxReal` in `ℝ`, and `expAv`, `expMax`
    in `ENNReal`) converge to `E_game W R hR` (resp. `ENNReal.ofReal (E_game W R hR)`). -/
theorem main_formula_CT {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => expAvReal W n (M n)) atTop
      (𝓝 (@E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)) ∧
    Tendsto (fun n : ℕ => expMaxReal W n (M n)) atTop
      (𝓝 (@E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)) ∧
    Tendsto (fun n : ℕ => expAv W n (M n)) atTop
      (𝓝 (ENNReal.ofReal (@E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR))) ∧
    Tendsto (fun n : ℕ => expMax W n (M n)) atTop
      (𝓝 (ENNReal.ofReal (@E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR))) := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  have hav : Tendsto (fun n : ℕ => expAvReal W n (M n)) atTop (𝓝 (E_game W R hR)) :=
    main_formula_CT_avg W hpos hR hM_top hM_rate
  have hmax : Tendsto (fun n : ℕ => expMaxReal W n (M n)) atTop (𝓝 (E_game W R hR)) :=
    main_formula_CT_max W hpos hR hM_top hM_rate
  have hev_av_pos : ∀ᶠ n : ℕ in atTop, 0 < optAvgErr W n (M n) := by
    filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hM2
    exact optAvgErr_pos_of_pos W hpos n (M n) hM2
  have hev_max_pos : ∀ᶠ n : ℕ in atTop, 0 < optMaxErr W n (M n) := by
    filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop 2), hev_av_pos] with n hM2 hp
    exact lt_of_lt_of_le hp (optAvgErr_le_optMaxErr W n (M n) (by omega))
  have havE : Tendsto (fun n : ℕ => expAv W n (M n)) atTop
      (𝓝 (ENNReal.ofReal (E_game W R hR))) := by
    refine ((ENNReal.continuous_ofReal.tendsto (E_game W R hR)).comp hav).congr' ?_
    filter_upwards [hev_av_pos] with n hp
    exact (expAv_eq_ofReal W hp).symm
  have hmaxE : Tendsto (fun n : ℕ => expMax W n (M n)) atTop
      (𝓝 (ENNReal.ofReal (E_game W R hR))) := by
    refine ((ENNReal.continuous_ofReal.tendsto (E_game W R hR)).comp hmax).congr' ?_
    filter_upwards [hev_max_pos] with n hp
    exact (expMax_eq_ofReal W hp).symm
  exact ⟨hav, hmax, havE, hmaxE⟩

/-- **Positive-Rate Specialization of Theorem `CT`**:
    For every strictly positive finite DMC `W` and positive rate `R > 0`, the canonical
    message count `M_n = exactMsgCount n R = ⌈exp (n * R)⌉` achieves `E_game W R hR.le`
    in all four metrics. -/
theorem main_formula_CT_exactMsgCount {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n : ℕ => expAvReal W n (exactMsgCount n R)) atTop
      (𝓝 (@E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR.le)) ∧
    Tendsto (fun n : ℕ => expMaxReal W n (exactMsgCount n R)) atTop
      (𝓝 (@E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR.le)) ∧
    Tendsto (fun n : ℕ => expAv W n (exactMsgCount n R)) atTop
      (𝓝 (ENNReal.ofReal (@E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR.le))) ∧
    Tendsto (fun n : ℕ => expMax W n (exactMsgCount n R)) atTop
      (𝓝 (ENNReal.ofReal (@E_game X Y _ _ _ (nonempty_Y_of_dmc W) W R hR.le))) :=
  main_formula_CT W hpos hR.le (tendsto_exactMsgCount_atTop hR)
    (tendsto_log_exactMsgCount_div hR.le)

/-! ### 3. Explicit Two-Sided Truncations and Capacity Hierarchy (CT Eq. (2)–(3)) -/

/-- Nonnegativity of the full-rate game reliability exponent `0 ≤ E_game W R hR`. -/
theorem E_game_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ E_game W R hR :=
  (E_game_bounds W hpos R hR).1

/-- Sphere-packing upper bound `E_game W R hR ≤ spherePackingReal W R` (via Layer 1 = `E_sp`). -/
theorem E_game_le_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    E_game W R hR ≤ spherePackingReal W R := by
  calc E_game W R hR
      ≤ E_layer W 1 le_rfl R hR := E_game_le_E_layer W hpos 1 le_rfl R hR
    _ = spherePackingReal W R := E_layer_one_eq_spherePacking W hpos R hR

/-- Monotone convergence of the capacity-`K` layer exponents `E_layer W (k + 1) _ R hR`
    down to `E_game W R hR`. -/
theorem E_layer_tendsto_E_game {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun k : ℕ => E_layer W (k + 1) (Nat.succ_pos k) R hR) atTop (𝓝 (E_game W R hR)) :=
  tendsto_E_layer_E_game W hpos R hR

/-- Every positive mesh size `D ≥ 1` gives an explicit upper bound on `v_K`:
    `v_K W K hK R hR ≤ V_KD W K D hK R hR + W.L / D`. -/
lemma v_K_le_V_KD_add_L_div {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {K D : ℕ} (hK : 1 ≤ K) (hD : 1 ≤ D)
    (R : ℝ) (hR : 0 ≤ R) :
    v_K W K hK R hR ≤ V_KD W K D hK R hR + W.L / (D : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  have hbdd : BddBelow (Set.range (fun j : ℕ =>
      V_KD W K (j + 1) hK R hR + W.L / ((j : ℝ) + 1))) := by
    refine ⟨-W.L, ?_⟩
    rintro _ ⟨j, rfl⟩
    have h1 := (V_KD_bounds_tight W hpos K (j + 1) hK R hR).1
    have h2 : 0 ≤ W.L / ((j : ℝ) + 1) := div_nonneg W.L_nonneg (by positivity)
    linarith
  have hle := ciInf_le hbdd d
  simpa [v_K, Nat.cast_succ] using hle

/-- **Explicit Layer Truncation Bound (CT §1)**:
    For every `0 < η ≤ 1 / 16` and capacity `K ≥ K0_param W R η`,
    `0 ≤ E_layer W K _ R hR - E_game W R hR ≤ 100 * (C_const W R)^2 * η`. -/
theorem E_layer_truncation_CT {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hR : 0 ≤ R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K : ℕ} (hK : K0_param W R η ≤ K) :
    0 ≤ E_layer W K (le_trans (K0_param_pos W R η) hK) R hR - E_game W R hR ∧
    E_layer W K (le_trans (K0_param_pos W R η) hK) R hR - E_game W R hR ≤
      100 * (C_const W R) ^ 2 * η := by
  have hK1 : 1 ≤ K := le_trans (K0_param_pos W R η) hK
  refine ⟨sub_nonneg.mpr (E_game_le_E_layer W hpos K hK1 R hR), ?_⟩
  let M : ℕ → ℕ := fun n => canonicalMsgCount n R
  have hM_top : Tendsto M atTop atTop := tendsto_canonicalMsgCount_atTop R
  have hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R) :=
    tendsto_log_canonicalMsgCount_div hR
  have hU := tendsto_U_n_sub_E_game W hpos hR hM_top hM_rate
  have hV : Tendsto (fun n : ℕ => V_KD W K n hK1 R hR + 100 * (C_const W R) ^ 2 * η)
      atTop (𝓝 (v_K W K hK1 R hR + 100 * (C_const W R) ^ 2 * η)) :=
    (tendsto_V_KD_v_K W hpos K hK1 R hR).add tendsto_const_nhds
  have hev := achievability_CV W hpos hR hη0 hη1 hK hM_top hM_rate
  have hlim : R - E_game W R hR ≤ v_K W K hK1 R hR + 100 * (C_const W R) ^ 2 * η :=
    le_of_tendsto_of_tendsto hU hV hev
  unfold E_layer
  linarith

/-- **CT Eq. (2) Lower Truncation Bound**:
    For `0 < η ≤ 1 / 16`, `K ≥ K0_param W R η`, and any positive integer `D ≥ 1`,
    `E_game W R hR ≥ R - V_KD W K D _ R hR - W.L / D - 100 * (C_const W R)^2 * η`. -/
theorem E_game_ge_sub_V_KD_CT {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hR : 0 ≤ R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K D : ℕ} (hK : K0_param W R η ≤ K) (hD : 1 ≤ D) :
    R - V_KD W K D (le_trans (K0_param_pos W R η) hK) R hR - W.L / (D : ℝ) -
        100 * (C_const W R) ^ 2 * η ≤
      E_game W R hR := by
  have hK1 : 1 ≤ K := le_trans (K0_param_pos W R η) hK
  have htrunc := (E_layer_truncation_CT W hpos hR hη0 hη1 hK).2
  have hmesh := v_K_le_V_KD_add_L_div W hpos hK1 hD R hR
  unfold E_layer at htrunc
  linarith

/-- **CT Eq. (3) Upper Truncation Bound**:
    For any `K ≥ 1`, `0 < η ≤ 1 / 16`, and `D ≥ 1` satisfying
    `64 * (C_const W R)^2 * η^(-6) * ln (2 * K * D) ≤ D`,
    `E_game W R hR ≤ R - V_KD W K D hK R hR + 100 * (C_const W R)^2 * η`. -/
theorem E_game_le_sub_V_KD_CT {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hR : 0 ≤ R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K D : ℕ} (hK : 1 ≤ K) (hD1 : 1 ≤ D)
    (hD : 64 * (C_const W R) ^ 2 * η ^ (-6 : ℤ) * Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ)) :
    E_game W R hR ≤ R - V_KD W K D hK R hR + 100 * (C_const W R) ^ 2 * η := by
  let M : ℕ → ℕ := fun n => canonicalMsgCount n R
  have hM_top : Tendsto M atTop atTop := tendsto_canonicalMsgCount_atTop R
  have hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R) :=
    tendsto_log_canonicalMsgCount_div hR
  have hU : Tendsto (fun n : ℕ => U_n W n (M n) + 100 * (C_const W R) ^ 2 * η)
      atTop (𝓝 ((R - E_game W R hR) + 100 * (C_const W R) ^ 2 * η)) :=
    (tendsto_U_n_sub_E_game W hpos hR hM_top hM_rate).add tendsto_const_nhds
  have hD_cw : 64 * (C_const_CW W R) ^ 2 * η ^ (-6 : ℤ) *
      Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ) := hD
  have hev := converse_CW W hpos R hR K hK η hη0 hη1 D hD1 hD_cw M hM_top hM_rate
  have hlim : V_KD W K D hK R hR ≤ (R - E_game W R hR) + 100 * (C_const W R) ^ 2 * η :=
    ge_of_tendsto hU hev
  linarith

/-- **Combined Two-Sided `(K, D)` Approximation (CT Eq. (2)–(3))**:
    When `0 < η ≤ 1 / 16`, `K ≥ K0_param W R η`, and `D ≥ 64 * C^2 * η^(-6) * ln (2 K D)`,
    `|R - V_KD W K D _ R hR - E_game W R hR| ≤ W.L / D + 100 * (C_const W R)^2 * η`. -/
theorem E_game_V_KD_approx_CT {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hR : 0 ≤ R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K D : ℕ} (hK : K0_param W R η ≤ K) (hD1 : 1 ≤ D)
    (hD : 64 * (C_const W R) ^ 2 * η ^ (-6 : ℤ) * Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ)) :
    |R - V_KD W K D (le_trans (K0_param_pos W R η) hK) R hR - E_game W R hR| ≤
      W.L / (D : ℝ) + 100 * (C_const W R) ^ 2 * η := by
  have hK1 : 1 ≤ K := le_trans (K0_param_pos W R η) hK
  have hlo := E_game_ge_sub_V_KD_CT W hpos hR hη0 hη1 hK hD1
  have hhi := E_game_le_sub_V_KD_CT W hpos hR hη0 hη1 hK1 hD1 hD
  have hLD : 0 ≤ W.L / (D : ℝ) := div_nonneg W.L_nonneg (Nat.cast_nonneg D)
  rw [abs_le]
  constructor <;> linarith

/-! ### 4. Rate Monotonicity, Global Continuity, and Operational Comparison Bridges -/

/-- Antitonicity of `E_game W R hR` in the rate `R ≥ 0` (via `main_formula_CT_avg`
    and message-deletion monotonicity `optAvgErr_mono_M`). -/
theorem E_game_anti_R {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive)
    {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) (hle : R₁ ≤ R₂) :
    E_game W R₂ h2 ≤ E_game W R₁ h1 := by
  have ht1 : Tendsto (fun n : ℕ => expAvReal W n (canonicalMsgCount n R₁))
      atTop (𝓝 (E_game W R₁ h1)) :=
    main_formula_CT_avg W hpos h1 (tendsto_canonicalMsgCount_atTop R₁)
      (tendsto_log_canonicalMsgCount_div h1)
  have ht2 : Tendsto (fun n : ℕ => expAvReal W n (canonicalMsgCount n R₂))
      atTop (𝓝 (E_game W R₂ h2)) :=
    main_formula_CT_avg W hpos h2 (tendsto_canonicalMsgCount_atTop R₂)
      (tendsto_log_canonicalMsgCount_div h2)
  refine le_of_tendsto_of_tendsto ht2 ht1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hM1 : 2 ≤ canonicalMsgCount n R₁ := by have := canonicalMsgCount_ge n R₁; omega
  have hmono : canonicalMsgCount n R₁ ≤ canonicalMsgCount n R₂ := canonicalMsgCount_mono_R hle
  have herr : optAvgErr W n (canonicalMsgCount n R₁) ≤ optAvgErr W n (canonicalMsgCount n R₂) :=
    optAvgErr_mono_M W (by omega) hmono
  have hp1 : 0 < optAvgErr W n (canonicalMsgCount n R₁) :=
    optAvgErr_pos_of_pos W hpos n (canonicalMsgCount n R₁) hM1
  have hlog : Real.log (optAvgErr W n (canonicalMsgCount n R₁)) ≤
      Real.log (optAvgErr W n (canonicalMsgCount n R₂)) :=
    Real.log_le_log hp1 herr
  unfold expAvReal
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
  linarith

/-- Quantitative square-root rate modulus for `E_game`: for `0 ≤ R₁ ≤ R₂`,
    `E_game W R₁ h1 - E_game W R₂ h2 ≤ W.L * √(2 * (R₂ - R₁))`. -/
theorem E_game_rate_sqrt_bound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive)
    {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) (hle : R₁ ≤ R₂) :
    E_game W R₁ h1 - E_game W R₂ h2 ≤ W.L * Real.sqrt (2 * (R₂ - R₁)) := by
  have ht := (E_layer_tendsto_E_game W hpos R₁ h1).sub (E_layer_tendsto_E_game W hpos R₂ h2)
  refine le_of_tendsto ht (Eventually.of_forall fun k => ?_)
  have hv := v_K_rate_sqrt_bound W hpos (k + 1) (Nat.succ_pos k) h1 h2 hle
  unfold E_layer
  linarith

/-- Two-sided uniform `1/2`-Hölder modulus of `E_game` on `R ≥ 0`:
    `|E_game W R₁ h1 - E_game W R₂ h2| ≤ W.L * √(2 * |R₁ - R₂|)`. -/
theorem E_game_abs_sub_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive)
    {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) :
    |E_game W R₁ h1 - E_game W R₂ h2| ≤ W.L * Real.sqrt (2 * |R₁ - R₂|) := by
  rcases le_total R₁ R₂ with hle | hle
  · have ha := E_game_anti_R W hpos h1 h2 hle
    have hu := E_game_rate_sqrt_bound W hpos h1 h2 hle
    rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_sub_comm R₁ R₂,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hu
  · have ha := E_game_anti_R W hpos h2 h1 hle
    have hu := E_game_rate_sqrt_bound W hpos h2 h1 hle
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hu

/-- Global continuity of `R ↦ E_game W (max R 0) (le_max_right R 0)` on `ℝ`. -/
theorem E_game_continuous {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) :
    Continuous (fun R : ℝ => E_game W (max R 0) (le_max_right R 0)) := by
  rw [Metric.continuous_iff]
  intro R₀ ε hε
  have hL1 : 0 < W.L + 1 := by linarith [W.L_nonneg]
  let δ : ℝ := (ε / (W.L + 1)) ^ 2 / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, fun R hR => ?_⟩
  rw [Real.dist_eq] at hR ⊢
  have hmax_le : |max R 0 - max R₀ 0| ≤ |R - R₀| := by
    have h1 : R - R₀ ≤ |R - R₀| := le_abs_self _
    have h2 : -(R - R₀) ≤ |R - R₀| := neg_le_abs _
    rw [abs_le]
    constructor
    · have : max R₀ 0 ≤ max R 0 + |R - R₀| :=
        max_le (by linarith [le_max_left R 0]) (by linarith [le_max_right R 0, abs_nonneg (R - R₀)])
      linarith
    · have : max R 0 ≤ max R₀ 0 + |R - R₀| :=
        max_le (by linarith [le_max_left R₀ 0]) (by linarith [le_max_right R₀ 0, abs_nonneg (R - R₀)])
      linarith
  have hmod := E_game_abs_sub_le W hpos (le_max_right R 0) (le_max_right R₀ 0)
  have h2lt : 2 * |max R 0 - max R₀ 0| < (ε / (W.L + 1)) ^ 2 := by
    have hlt : |max R 0 - max R₀ 0| < δ := lt_of_le_of_lt hmax_le hR
    dsimp [δ] at hlt
    linarith
  have hsq_lt : Real.sqrt (2 * |max R 0 - max R₀ 0|) < ε / (W.L + 1) := by
    rw [Real.sqrt_lt' (div_pos hε hL1)]
    exact h2lt
  have hL_le : W.L * Real.sqrt (2 * |max R 0 - max R₀ 0|) < W.L * (ε / (W.L + 1)) + ε / (W.L + 1) := by
    have hmul : W.L * Real.sqrt (2 * |max R 0 - max R₀ 0|) ≤ W.L * (ε / (W.L + 1)) :=
      mul_le_mul_of_nonneg_left hsq_lt.le W.L_nonneg
    linarith [div_pos hε hL1]
  have hrhs : W.L * (ε / (W.L + 1)) + ε / (W.L + 1) = ε := by
    field_simp [hL1.ne']
  linarith

/-- Operational upper bound on `E_game`: if `expAvReal W n (M n) ≤ c` eventually along any
    rate-`R` diverging message sequence, then `E_game W R hR ≤ c`. -/
theorem E_game_le_of_eventually_expAvReal_le {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W : DMC X Y) (hpos : W.IsStrictlyPositive)
    {R c : ℝ} (hR : 0 ≤ R) {M : ℕ → ℕ}
    (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R))
    (hbd : ∀ᶠ n : ℕ in atTop, expAvReal W n (M n) ≤ c) :
    E_game W R hR ≤ c :=
  le_of_tendsto (main_formula_CT_avg W hpos hR hM_top hM_rate) hbd

/-- Operational lower bound on `E_game`: if `c ≤ expAvReal W n (M n)` eventually along any
    rate-`R` diverging message sequence, then `c ≤ E_game W R hR`. -/
theorem E_game_ge_of_eventually_expAvReal_ge {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W : DMC X Y) (hpos : W.IsStrictlyPositive)
    {R c : ℝ} (hR : 0 ≤ R) {M : ℕ → ℕ}
    (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R))
    (hbd : ∀ᶠ n : ℕ in atTop, c ≤ expAvReal W n (M n)) :
    c ≤ E_game W R hR :=
  ge_of_tendsto (main_formula_CT_avg W hpos hR hM_top hM_rate) hbd

/-- Operational upper bound on `E_game` from an eventual error-probability lower bound
    `exp (-n * c) ≤ optAvgErr W n (M n)`. -/
theorem E_game_le_of_optAvgErr_ge {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W : DMC X Y) (hpos : W.IsStrictlyPositive)
    {R c : ℝ} (hR : 0 ≤ R) {M : ℕ → ℕ}
    (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R))
    (hbd : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) * c) ≤ optAvgErr W n (M n)) :
    E_game W R hR ≤ c := by
  refine E_game_le_of_eventually_expAvReal_le W hpos hR hM_top hM_rate ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hbd] with n hn herr
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : -(n : ℝ) * c ≤ Real.log (optAvgErr W n (M n)) := by
    have h := Real.log_le_log (Real.exp_pos _) herr
    rwa [Real.log_exp] at h
  unfold expAvReal
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
  have halg : (1 / (n : ℝ)) * (-(n : ℝ) * c) = -c := by field_simp [hnR.ne']
  linarith

/-- Operational lower bound on `E_game` from an eventual error-probability upper bound
    `optAvgErr W n (M n) ≤ exp (-n * c)`. -/
theorem E_game_ge_of_optAvgErr_le {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W : DMC X Y) (hpos : W.IsStrictlyPositive)
    {R c : ℝ} (hR : 0 ≤ R) {M : ℕ → ℕ}
    (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R))
    (hbd : ∀ᶠ n : ℕ in atTop, optAvgErr W n (M n) ≤ Real.exp (-(n : ℝ) * c)) :
    c ≤ E_game W R hR := by
  refine E_game_ge_of_eventually_expAvReal_ge W hpos hR hM_top hM_rate ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    hM_top.eventually (Filter.eventually_ge_atTop 2), hbd] with n hn hM2 herr
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < optAvgErr W n (M n) := optAvgErr_pos_of_pos W hpos n (M n) hM2
  have hlog : Real.log (optAvgErr W n (M n)) ≤ -(n : ℝ) * c := by
    have h := Real.log_le_log hp herr
    rwa [Real.log_exp] at h
  unfold expAvReal
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
  have halg : (1 / (n : ℝ)) * (-(n : ℝ) * c) = -c := by field_simp [hnR.ne']
  linarith

/-- Channel comparison for `E_game` from an eventual exponent inequality along a rate-`R` sequence. -/
theorem E_game_le_E_game_of_eventually_expAvReal_le
    {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Nonempty X₁] [Fintype Y₁] [Nonempty Y₁]
    [Fintype X₂] [Nonempty X₂] [Fintype Y₂] [Nonempty Y₂]
    (W₁ : DMC X₁ Y₁) (hpos₁ : W₁.IsStrictlyPositive)
    (W₂ : DMC X₂ Y₂) (hpos₂ : W₂.IsStrictlyPositive)
    {R : ℝ} (hR : 0 ≤ R) {M : ℕ → ℕ}
    (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R))
    (hle : ∀ᶠ n : ℕ in atTop, expAvReal W₁ n (M n) ≤ expAvReal W₂ n (M n)) :
    E_game W₁ R hR ≤ E_game W₂ R hR :=
  le_of_tendsto_of_tendsto (main_formula_CT_avg W₁ hpos₁ hR hM_top hM_rate)
    (main_formula_CT_avg W₂ hpos₂ hR hM_top hM_rate) hle

/-- Channel comparison for `E_game` from pointwise average-error dominance
    `optAvgErr W₂ n M ≤ optAvgErr W₁ n M` (e.g. channel smoothing monotonicity in Track B). -/
theorem E_game_le_E_game_of_optAvgErr_ge
    {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Nonempty X₁] [Fintype Y₁] [Nonempty Y₁]
    [Fintype X₂] [Nonempty X₂] [Fintype Y₂] [Nonempty Y₂]
    (W₁ : DMC X₁ Y₁) (hpos₁ : W₁.IsStrictlyPositive)
    (W₂ : DMC X₂ Y₂) (hpos₂ : W₂.IsStrictlyPositive)
    {R : ℝ} (hR : 0 ≤ R)
    (hle : ∀ n M : ℕ, 0 < n → 2 ≤ M → optAvgErr W₂ n M ≤ optAvgErr W₁ n M) :
    E_game W₁ R hR ≤ E_game W₂ R hR := by
  refine E_game_le_E_game_of_eventually_expAvReal_le W₁ hpos₁ W₂ hpos₂ hR
    (tendsto_canonicalMsgCount_atTop R) (tendsto_log_canonicalMsgCount_div hR) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hM2 : 2 ≤ canonicalMsgCount n R := by have := canonicalMsgCount_ge n R; omega
  have hp2 : 0 < optAvgErr W₂ n (canonicalMsgCount n R) :=
    optAvgErr_pos_of_pos W₂ hpos₂ n (canonicalMsgCount n R) hM2
  have hlog : Real.log (optAvgErr W₂ n (canonicalMsgCount n R)) ≤
      Real.log (optAvgErr W₁ n (canonicalMsgCount n R)) :=
    Real.log_le_log hp2 (hle n (canonicalMsgCount n R) (by omega) hM2)
  unfold expAvReal
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
  linarith

end FeedbackDMC.TrackA
