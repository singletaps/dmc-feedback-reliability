module

public import FeedbackDMC.TrackB.SegmentComparison
public import FeedbackDMC.TrackA.MainFormulaCT
public import FeedbackDMC.TrackC.DelayStability
public import RateChecks.BoundaryLimit
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Track B Main Theorem: Full-Rate Zero-Transition Smoothing Theorem (`DD`) & Continuity (`DI §5`)

Completes Track B by combining:
- `TrackB.Smoothing` (easy direction `expAvReal_smooth_le`, monotonicity `expAvReal_smooth_mono`,
  uniform padding upper bound `expAvReal_smooth_le_uniform`, and expurgation `expMaxReal_ge_expAvReal_double`),
- `TrackB.SegmentComparison` (`dh_dual_clock_comparison`),
- `TrackA.MainFormulaCT` (`main_formula_CT`, `E_layer_truncation_CT`), and
- `RateChecks.Boundary.smoothing_limit`.

Main results (`namespace FeedbackDMC.TrackB`):
1. `E_smooth_A` & `E_smooth`: monotone smoothed exponent family `E_{W^A}(R)` and its limit `E^+(W, R)`.
2. `main_theorem_DD`: for every pairwise-intersecting finite DMC `W` (`r(W) = 1`), every `R ≥ 0`,
   and every message sequence `M_n → ∞` with `(ln M_n) / n → R`, all four operational exponents
   (`expAvReal`, `expMaxReal`, `expAv`, `expMax`) converge to `E_smooth W R`.
3. `main_theorem_DD_exactMsgCount`: positive-rate specialization to `M_n = exactMsgCount n R`.
4. `E_smooth_quantitative_DD`: explicit DD quantitative smoothing bound
   `0 ≤ E_smooth W R - E_smooth_A W A R ≤ 10^6 * (C_DD W R)^4 * t` whenever
   `0 < t ≤ 1 / C_DD W R` and `A ≥ t^{-240}`.
5. `E_smooth_eq_E_game_of_strictlyPositive`: consistency with Track A `CT` when `W.IsStrictlyPositive`.
6. `E_smooth_continuous_in_channel_DI5`: two-sided channel continuity of `E_smooth W R` at every
   `r(W) = 1` channel (`DI §5`).
-/

@[expose] public section

namespace FeedbackDMC.TrackB

open Filter Topology

/-! ### 1. Smoothed Exponent Family `E_smooth_A` and Limit `E_smooth` -/

/-- The exact Track A reliability exponent of the smoothed channel `W.smooth A hA` at rate `R ≥ 0`. -/
noncomputable def E_smooth_A {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) (R : ℝ) (hR : 0 ≤ R) : ℝ :=
  TrackA.E_game (W.smooth A hA) R hR

/-- Real supremum for pairwise-intersecting rows and `R ≥ 0`. For the general
    extended-real limit use `FeedbackDMC.feedbackReliabilitySmoothLimit` in Main. -/
noncomputable def E_smooth {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R : ℝ) (hR : 0 ≤ R) : ℝ :=
  ⨆ k : ℕ, E_smooth_A W (k : ℝ) (Nat.cast_nonneg k) R hR

lemma C_DD_ge_103 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 ≤ R) :
    (103 : ℝ) ≤ C_DD W R := by
  unfold C_DD
  have hX : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast (Fintype.card_pos (α := X))
  have hY : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Y))
  have hL : 0 ≤ W.L := W.L_nonneg
  have hmin : (1 : ℝ) ≤ 1 / W.minPos := (one_le_div W.minPos_pos).mpr W.minPos_le_one
  linarith

lemma C_DD_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 ≤ R) :
    0 < C_DD W R :=
  lt_of_lt_of_le (by norm_num) (C_DD_ge_103 W hR)

lemma E_smooth_A_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ E_smooth_A W A hA R hR :=
  TrackA.E_game_nonneg (W.smooth A hA) (W.smooth_isStrictlyPositive A hA) R hR

lemma E_smooth_A_mono {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hle : A₁ ≤ A₂)
    (R : ℝ) (hR : 0 ≤ R) :
    E_smooth_A W A₁ hA₁ R hR ≤ E_smooth_A W A₂ hA₂ R hR := by
  rcases eq_or_lt_of_le hA₂ with rfl | hA₂_pos
  · have h10 : A₁ = 0 := le_antisymm hle hA₁
    subst h10; exact le_rfl
  · unfold E_smooth_A
    refine TrackA.E_game_le_E_game_of_eventually_expAvReal_le
      (W.smooth A₁ hA₁) (W.smooth_isStrictlyPositive A₁ hA₁)
      (W.smooth A₂ hA₂) (W.smooth_isStrictlyPositive A₂ hA₂)
      hR (TrackA.tendsto_canonicalMsgCount_atTop R)
      (TrackA.tendsto_log_canonicalMsgCount_div hR) ?_
    filter_upwards with n
    exact expAvReal_smooth_mono W hA₁ hA₂_pos hle
      (le_trans (by omega : 2 ≤ n + 2) (TrackA.canonicalMsgCount_ge n R))

lemma E_smooth_A_le_uniform {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) (A : ℝ) (hA : 0 ≤ A)
    (R : ℝ) (hR : 0 ≤ R) :
    E_smooth_A W A hA R hR ≤ W.L + Real.log (2 * (Fintype.card Y : ℝ)) := by
  unfold E_smooth_A
  let M : ℕ → ℕ := fun n => TrackA.canonicalMsgCount n R
  have hlim := TrackA.main_formula_CT_avg (W.smooth A hA) (W.smooth_isStrictlyPositive A hA) hR
    (TrackA.tendsto_canonicalMsgCount_atTop R) (TrackA.tendsto_log_canonicalMsgCount_div hR)
  have htop : Tendsto (fun n : ℕ => W.L + Real.log (2 * (Fintype.card Y : ℝ)) + Real.log 2 / (n : ℝ))
      atTop (𝓝 (W.L + Real.log (2 * (Fintype.card Y : ℝ)))) := by
    have h0 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto hlim htop ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact expAvReal_smooth_le_uniform W hpi A hA hn
    (le_trans (by omega : 2 ≤ n + 2) (TrackA.canonicalMsgCount_ge n R))

lemma E_smooth_A_bddAbove {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) (R : ℝ) (hR : 0 ≤ R) :
    BddAbove (Set.range fun k : ℕ => E_smooth_A W (k : ℝ) (Nat.cast_nonneg k) R hR) := by
  refine ⟨W.L + Real.log (2 * (Fintype.card Y : ℝ)), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact E_smooth_A_le_uniform W hpi (k : ℝ) (Nat.cast_nonneg k) R hR

lemma E_smooth_A_le_E_smooth {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) (A : ℝ) (hA : 0 ≤ A)
    (R : ℝ) (hR : 0 ≤ R) :
    E_smooth_A W A hA R hR ≤ E_smooth W R hR := by
  let k : ℕ := Nat.ceil A
  have hk : A ≤ (k : ℝ) := Nat.le_ceil A
  exact (E_smooth_A_mono W hA (Nat.cast_nonneg k) hk R hR).trans
    (le_ciSup (E_smooth_A_bddAbove W hpi R hR) k)

lemma E_smooth_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ E_smooth W R hR :=
  (E_smooth_A_nonneg W 0 le_rfl R hR).trans (E_smooth_A_le_E_smooth W hpi 0 le_rfl R hR)

lemma E_smooth_le_uniform {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) (R : ℝ) (hR : 0 ≤ R) :
    E_smooth W R hR ≤ W.L + Real.log (2 * (Fintype.card Y : ℝ)) :=
  ciSup_le fun k => E_smooth_A_le_uniform W hpi (k : ℝ) (Nat.cast_nonneg k) R hR

lemma tendsto_E_smooth_A_E_smooth {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun A : ℝ => E_smooth_A W (max A 0) (le_max_right A 0) R hR)
      atTop (𝓝 (E_smooth W R hR)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k, hk⟩ : ∃ k : ℕ, a < E_smooth_A W (k : ℝ) (Nat.cast_nonneg k) R hR := by
      by_contra h
      push Not at h
      exact not_le_of_gt ha (ciSup_le h)
    filter_upwards [Filter.eventually_ge_atTop (k : ℝ)] with A hA
    have hle : (k : ℝ) ≤ max A 0 := le_trans hA (le_max_left A 0)
    exact lt_of_lt_of_le hk (E_smooth_A_mono W (Nat.cast_nonneg k) (le_max_right A 0) hle R hR)
  · intro b hb
    filter_upwards with A
    exact lt_of_le_of_lt (E_smooth_A_le_E_smooth W hpi (max A 0) (le_max_right A 0) R hR) hb

lemma ofReal_E_smooth_le_spherePackingExp {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R : ℝ) (hR : 0 ≤ R) :
    ENNReal.ofReal (E_smooth W R hR) ≤ spherePackingExp W R := by
  by_cases hfin : spherePackingExp W R = ⊤
  · rw [hfin]; exact le_top
  · have hle_real : E_smooth W R hR ≤ (spherePackingExp W R).toReal := by
      refine ciSup_le fun k => ?_
      have h1 : E_smooth_A W (k : ℝ) (Nat.cast_nonneg k) R hR ≤
          spherePackingReal (W.smooth (k : ℝ) (Nat.cast_nonneg k)) R :=
        TrackA.E_game_le_spherePacking (W.smooth (k : ℝ) (Nat.cast_nonneg k))
          (W.smooth_isStrictlyPositive (k : ℝ) (Nat.cast_nonneg k)) R hR
      have hsp := spherePackingExp_smooth_le W (k : ℝ) (Nat.cast_nonneg k) R
      have h2 : spherePackingReal (W.smooth (k : ℝ) (Nat.cast_nonneg k)) R ≤
          (spherePackingExp W R).toReal :=
        ENNReal.toReal_mono hfin hsp
      exact h1.trans h2
    calc ENNReal.ofReal (E_smooth W R hR)
        ≤ ENNReal.ofReal (spherePackingExp W R).toReal := ENNReal.ofReal_le_ofReal hle_real
      _ = spherePackingExp W R := ENNReal.ofReal_toReal hfin

lemma E_smooth_le_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R : ℝ} (hR : 0 ≤ R) (hR0 : R0 W ≤ R) :
    E_smooth W R hR ≤ spherePackingReal W R := by
  have hfin : spherePackingExp W R ≠ ⊤ := spherePackingExp_ne_top_of_ge_R0 W hR0
  have h1 := ofReal_E_smooth_le_spherePackingExp W R hR
  have h2 := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_ofReal (E_smooth_nonneg W hpi R hR)] at h2

/-! ### 2. Parameter Construction and Two-Sided Fixed-`A` Comparison -/

/-- Construct a valid `TrackBParams W R` for any `0 < t ≤ 1 / C_DD W R` and `A ≥ 1 / t ^ 240`,
    choosing `K = max 3 (K0_param (W.smooth A) R (1 / A^3))` so that both `3 ≤ K ≤ A^20` and the
    Track A layer truncation error at `η = 1 / A^3` is at most `400 * (C_DD W R)^4 * t`. -/
noncomputable def mkTrackBParams_DD {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R t A : ℝ} (hR : 0 ≤ R) (ht_pos : 0 < t)
    (ht_le : t ≤ 1 / C_DD W R) (hA_ge : 1 / t ^ 240 ≤ A) :
    TrackBParams W R := by
  have hC103 : (103 : ℝ) ≤ C_DD W R := C_DD_ge_103 W hR
  have hCpos : 0 < C_DD W R := by linarith
  have hinv_t_ge_C : C_DD W R ≤ 1 / t := by
    rw [le_div_iff₀ ht_pos]
    have h := (le_div_iff₀ hCpos).mp ht_le
    linarith
  have hinv_t_ge_103 : (103 : ℝ) ≤ 1 / t := hC103.trans hinv_t_ge_C
  have hinv_t_ge_one : (1 : ℝ) ≤ 1 / t := by linarith
  have hpow239 : (10000 : ℝ) ≤ (1 / t) ^ 239 := by
    have h2 : (10000 : ℝ) ≤ (103 : ℝ) ^ 2 := by norm_num
    have h3 : (103 : ℝ) ^ 2 ≤ (1 / t) ^ 2 := pow_le_pow_left₀ (by norm_num) hinv_t_ge_103 2
    have h4 : (1 / t) ^ 2 ≤ (1 / t) ^ 239 := pow_le_pow_right₀ hinv_t_ge_one (by omega)
    linarith
  have hA_ge_10000C : 10000 * C_DD W R ≤ A := by
    have h1 : 10000 * C_DD W R ≤ (1 / t) ^ 239 * (1 / t) :=
      mul_le_mul hpow239 hinv_t_ge_C hCpos.le (by positivity)
    have h2 : (1 / t) ^ 239 * (1 / t) = 1 / t ^ 240 := by
      rw [← pow_succ, one_div_pow]
    linarith
  have hA_ge_10000 : (10000 : ℝ) ≤ A := by nlinarith
  have hA_nonneg : 0 ≤ A := by linarith
  let W_A := W.smooth A hA_nonneg
  let η : ℝ := 1 / A ^ 3
  let K : ℕ := max 3 (TrackA.K0_param W_A R η)
  have hA_pos : 0 < A := by linarith
  have hA_ge_one : (1 : ℝ) ≤ A := by linarith
  have hY_le_C : (Fintype.card Y : ℝ) ≤ C_DD W R := by
    unfold C_DD
    have hX : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast (Fintype.card_pos (α := X))
    have hmin : (1 : ℝ) ≤ 1 / W.minPos := (one_le_div W.minPos_pos).mpr W.minPos_le_one
    linarith [W.L_nonneg]
  have hlogY_le_C : Real.log (Fintype.card Y : ℝ) ≤ C_DD W R := by
    have hmpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith [Real.log_le_sub_one_of_pos hmpos, hY_le_C]
  have hWA_L_le : W_A.L ≤ 2 * A := by
    have h1 := smooth_L_le W A hA_nonneg
    linarith
  have hWA_C_le : TrackA.C_const W_A R ≤ 2 * A := by
    unfold TrackA.C_const
    have hrest : 2 + R + (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) ≤ C_DD W R := by
      unfold C_DD
      have hmin : (1 : ℝ) ≤ 1 / W.minPos := (one_le_div W.minPos_pos).mpr W.minPos_le_one
      linarith [W.L_nonneg]
    have h1 := smooth_L_le W A hA_nonneg
    linarith
  have hK_le : (K : ℝ) ≤ A ^ 20 := by
    dsimp only [K]
    rw [Nat.cast_max, max_le_iff]
    constructor
    · norm_num
      calc (3 : ℝ) ≤ 10000 := by norm_num
        _ ≤ A := hA_ge_10000
        _ = A ^ 1 := (pow_one A).symm
        _ ≤ A ^ 20 := pow_le_pow_right₀ hA_ge_one (by omega)
    · unfold TrackA.K0_param TrackA.J_param TrackA.mu_param TrackA.beta_param
      push_cast
      have hA12_pos : 0 < A ^ 12 := by positivity
      have hA18_pos : 0 < A ^ 18 := by positivity
      have hterm1_eq : (1 + W_A.L) / (η ^ 4 / 64) = 64 * (1 + W_A.L) * A ^ 12 := by
        dsimp only [η]; field_simp [hA_pos.ne']
      have hterm2_eq : 4 * TrackA.C_const W_A R / (η ^ 4 / 64 * η ^ 2 / 16) =
          4096 * TrackA.C_const W_A R * A ^ 18 := by
        dsimp only [η]; field_simp [hA_pos.ne']; ring
      have hterm1_nn : 0 ≤ (1 + W_A.L) / (η ^ 4 / 64) := by
        rw [hterm1_eq]; have := W_A.L_nonneg; positivity
      have hterm2_nn : 0 ≤ 4 * TrackA.C_const W_A R / (η ^ 4 / 64 * η ^ 2 / 16) := by
        rw [hterm2_eq]
        have := TrackA.C_const_pos W_A hR
        positivity
      have hc1 : (Nat.ceil ((1 + W_A.L) / (η ^ 4 / 64)) : ℝ) < (1 + W_A.L) / (η ^ 4 / 64) + 1 :=
        Nat.ceil_lt_add_one hterm1_nn
      have hc2 : (Nat.ceil (4 * TrackA.C_const W_A R / (η ^ 4 / 64 * η ^ 2 / 16)) : ℝ) <
          4 * TrackA.C_const W_A R / (η ^ 4 / 64 * η ^ 2 / 16) + 1 :=
        Nat.ceil_lt_add_one hterm2_nn
      have hA13_le : A ^ 13 ≤ A ^ 19 := pow_le_pow_right₀ hA_ge_one (by omega)
      have h1_le_A19 : (1 : ℝ) ≤ A ^ 19 := one_le_pow₀ hA_ge_one
      have ht1_bd : 64 * (1 + W_A.L) * A ^ 12 ≤ 192 * A ^ 19 := by
        have h1 : 1 + W_A.L ≤ 3 * A := by linarith
        have h2 : 64 * (1 + W_A.L) * A ^ 12 ≤ 64 * (3 * A) * A ^ 12 := by nlinarith
        have h3 : 64 * (3 * A) * A ^ 12 = 192 * A ^ 13 := by ring
        nlinarith
      have ht2_bd : 4096 * TrackA.C_const W_A R * A ^ 18 ≤ 8192 * A ^ 19 := by
        have h2 : 4096 * TrackA.C_const W_A R * A ^ 18 ≤ 4096 * (2 * A) * A ^ 18 := by nlinarith
        have h3 : 4096 * (2 * A) * A ^ 18 = 8192 * A ^ 19 := by ring
        linarith
      have hA20 : 10000 * A ^ 19 ≤ A ^ 20 := by
        have : A ^ 20 = A * A ^ 19 := by ring
        nlinarith
      dsimp only [TrackA.mu_param]
      rw [hterm1_eq] at hc1 ⊢
      rw [hterm2_eq] at hc2 ⊢
      linarith
  exact
    { hR := hR
      t := t
      A := A
      K := K
      ht_pos := ht_pos
      ht_le := ht_le
      hA_ge := hA_ge
      hK_ge := le_max_left 3 _
      hK_le := hK_le }

lemma mkTrackBParams_DD_K_ge_K0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R t A : ℝ} (hR : 0 ≤ R) (ht_pos : 0 < t)
    (ht_le : t ≤ 1 / C_DD W R) (hA_ge : 1 / t ^ 240 ≤ A) :
    let p := mkTrackBParams_DD W hR ht_pos ht_le hA_ge
    TrackA.K0_param (W.smooth p.A p.A_nonneg) R (1 / p.A ^ 3) ≤ p.K :=
  le_max_right 3 _

/-- Easy direction (`DD` lower bound): for every `A ≥ 0` and `δ > 0`, eventually
    `E_smooth_A W A R - δ ≤ expAvReal W n (M n)`. -/
theorem dd_smooth_lower_eventually {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R : ℝ} (hR : 0 ≤ R)
    (A : ℝ) (hA : 0 ≤ A)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, E_smooth_A W A hA R hR - δ ≤ expAvReal W n (M n) := by
  have hlim := TrackA.main_formula_CT_avg (W.smooth A hA) (W.smooth_isStrictlyPositive A hA) hR
    hM_top hM_rate
  have hev_M : ∀ᶠ n : ℕ in atTop, 2 ≤ M n := hM_top.eventually (Filter.eventually_ge_atTop 2)
  have hev_lim : ∀ᶠ n : ℕ in atTop, E_smooth_A W A hA R hR - δ < expAvReal (W.smooth A hA) n (M n) :=
    hlim.eventually (lt_mem_nhds (by unfold E_smooth_A; linarith))
  filter_upwards [hev_M, hev_lim] with n hMn hln
  exact le_trans hln.le (expAvReal_smooth_le W hpi A hA hMn)

/-- Hard direction (`DD` upper bound): for every `0 < t ≤ 1 / C_DD W R`, `A ≥ 1 / t ^ 240`,
    and `δ > 0`, eventually `expAvReal W n (M n) ≤ E_smooth_A W A R + 10^6 * (C_DD W R)^4 * t + δ`. -/
theorem dd_smooth_upper_eventually {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R t A : ℝ} (hR : 0 ≤ R)
    (ht_pos : 0 < t) (ht_le : t ≤ 1 / C_DD W R) (hA_ge : 1 / t ^ 240 ≤ A)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      expAvReal W n (M n) ≤
        E_smooth_A W A (by
          have h := (mkTrackBParams_DD W hR ht_pos ht_le hA_ge).A_nonneg
          exact h) R hR + 10 ^ 6 * (C_DD W R) ^ 4 * t + δ := by
  classical
  let p := mkTrackBParams_DD W hR ht_pos ht_le hA_ge
  have hA_eq : p.A = A := rfl
  have hA_nn : 0 ≤ A := p.A_nonneg
  have hA_10000 : (10000 : ℝ) ≤ A := p.A_ge_10000
  have hA_pos : 0 < A := by linarith
  have hC103 : (103 : ℝ) ≤ C_DD W R := C_DD_ge_103 W hR
  have hCpos : 0 < C_DD W R := by linarith
  let W_A := W.smooth A hA_nn
  have hpos_A : W_A.IsStrictlyPositive := W.smooth_isStrictlyPositive A hA_nn
  let η : ℝ := 1 / A ^ 3
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 / 16 := by
    dsimp only [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (16 : ℝ) ≤ A ^ 3 := by
      calc (16 : ℝ) ≤ 10000 ^ 3 := by norm_num
        _ ≤ A ^ 3 := pow_le_pow_left₀ (by norm_num) hA_10000 3
    linarith
  have hK0 : TrackA.K0_param W_A R η ≤ p.K :=
    mkTrackBParams_DD_K_ge_K0 W hR ht_pos ht_le hA_ge
  have htrunc := (TrackA.E_layer_truncation_CT W_A hpos_A hR hη0 hη1 hK0).2
  -- Bound `C_const W_A R ≤ 2 * A` and `100 * (C_const W_A R)^2 * η ≤ 400 * t ≤ 400 * C^4 * t`.
  have hC_WA_le : TrackA.C_const W_A R ≤ 2 * A := by
    have hinv_t_ge_C : C_DD W R ≤ 1 / t := by
      rw [le_div_iff₀ ht_pos]; linarith [(le_div_iff₀ hCpos).mp ht_le]
    have hinv_t_ge_1 : (1 : ℝ) ≤ 1 / t := by linarith
    have hC_le_A : 4 * C_DD W R ≤ A := by
      have h1 : (4 : ℝ) ≤ (1 / t) ^ 239 := by
        calc (4 : ℝ) ≤ 103 := by norm_num
          _ ≤ 1 / t := by linarith
          _ = (1 / t) ^ 1 := (pow_one _).symm
          _ ≤ (1 / t) ^ 239 := pow_le_pow_right₀ hinv_t_ge_1 (by omega)
      have h2 : 4 * C_DD W R ≤ (1 / t) ^ 239 * (1 / t) :=
        mul_le_mul h1 hinv_t_ge_C hCpos.le (by positivity)
      have h3 : (1 / t) ^ 239 * (1 / t) = 1 / t ^ 240 := by rw [← pow_succ, one_div_pow]
      linarith
    have hY_le_C : (Fintype.card Y : ℝ) ≤ C_DD W R := by
      unfold C_DD
      have hX : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast (Fintype.card_pos (α := X))
      have hmin : (1 : ℝ) ≤ 1 / W.minPos := (one_le_div W.minPos_pos).mpr W.minPos_le_one
      linarith [W.L_nonneg]
    have hlogY_le_C : Real.log (Fintype.card Y : ℝ) ≤ C_DD W R := by
      have hmpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      linarith [Real.log_le_sub_one_of_pos hmpos, hY_le_C]
    have hrest : 2 + R + (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) ≤ C_DD W R := by
      unfold C_DD
      have hmin : (1 : ℝ) ≤ 1 / W.minPos := (one_le_div W.minPos_pos).mpr W.minPos_le_one
      linarith [W.L_nonneg]
    unfold TrackA.C_const
    linarith [smooth_L_le W A hA_nn]
  have htrunc_bd : 100 * (TrackA.C_const W_A R) ^ 2 * η ≤ 400 * (C_DD W R) ^ 4 * t := by
    have hC_nn : 0 ≤ TrackA.C_const W_A R := (TrackA.C_const_pos W_A hR).le
    have hsq : (TrackA.C_const W_A R) ^ 2 ≤ (2 * A) ^ 2 := by nlinarith
    have h1 : 100 * (TrackA.C_const W_A R) ^ 2 * η ≤ 100 * (2 * A) ^ 2 * (1 / A ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) hη0.le
    have h2 : 100 * (2 * A) ^ 2 * (1 / A ^ 3) = 400 / A := by
      field_simp [hA_pos.ne']; ring
    have hinv_t_ge_1 : (1 : ℝ) ≤ 1 / t := by
      have ht_le_1 : t ≤ 1 := by
        have h := (le_div_iff₀ hCpos).mp ht_le
        nlinarith
      exact (le_div_iff₀ ht_pos).mpr (by linarith)
    have h1_div_t_le_A : 1 / t ≤ A := by
      calc 1 / t = (1 / t) ^ 1 := (pow_one _).symm
        _ ≤ (1 / t) ^ 240 := pow_le_pow_right₀ hinv_t_ge_1 (by omega)
        _ = 1 / t ^ 240 := by rw [one_div_pow]
        _ ≤ A := hA_ge
    have h400 : 400 / A ≤ 400 * t := by
      rw [div_le_iff₀ hA_pos]
      have hmul := mul_le_mul_of_nonneg_right h1_div_t_le_A ht_pos.le
      rw [one_div_mul_cancel ht_pos.ne'] at hmul
      linarith
    have hC4 : (1 : ℝ) ≤ (C_DD W R) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  have hv_lim := TrackA.tendsto_V_KD_v_K W_A hpos_A p.K p.K_pos R hR
  have hev_V : ∀ᶠ n : ℕ in atTop,
      TrackA.v_K W_A p.K p.K_pos R hR - δ / 2 < TrackA.V_KD W_A p.K n p.K_pos R hR :=
    hv_lim.eventually (lt_mem_nhds (by linarith))
  have hev_R : ∀ᶠ n : ℕ in atTop,
      Real.log (M n : ℝ) / (n : ℝ) < R + δ / 2 :=
    hM_rate.eventually (gt_mem_nhds (by linarith))
  have hev_dh := dh_dual_clock_comparison W hpi hR p M hM_top hM_rate
  filter_upwards [hev_V, hev_R, hev_dh] with n hVn hRn hdh
  have hE_layer_def : TrackA.E_layer W_A p.K p.K_pos R hR = R - TrackA.v_K W_A p.K p.K_pos R hR := rfl
  have hC4_pos : 0 < (C_DD W R) ^ 4 * t := by positivity
  -- Combine `V_KD ≤ log M / n - expAvReal + 100000 C^4 t`, `v_K - δ/2 < V_KD`, and `E_layer - E_game ≤ 400 C^4 t`.
  change expAvReal W n (M n) ≤ TrackA.E_game W_A R hR + 10 ^ 6 * (C_DD W R) ^ 4 * t + δ
  have h1 : TrackA.v_K W_A p.K p.K_pos R hR - δ / 2 ≤
      (Real.log (M n : ℝ) / (n : ℝ) - expAvReal W n (M n)) + 100000 * (C_DD W R) ^ 4 * t := by
    exact le_trans hVn.le hdh
  have h2 : TrackA.E_layer W_A p.K p.K_pos R hR - TrackA.E_game W_A R hR ≤
      400 * (C_DD W R) ^ 4 * t := by
    exact htrunc.trans htrunc_bd
  linarith

/-! ### 3. Main Theorem `DD` — Full-Rate Convergence & Quantitative Smoothing Bound -/

/-- **Main Theorem `DD` (Average Error)**: for any pairwise-intersecting finite DMC `W` (`r(W) = 1`),
    rate `R ≥ 0`, and message sequence `M_n → ∞` with `(ln M_n) / n → R`,
    `expAvReal W n (M n) → E_smooth W R`. -/
theorem main_theorem_DD_avg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => expAvReal W n (M n)) atTop
      (𝓝 (@E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)) := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  let C : ℝ := C_DD W R
  have hCpos : 0 < C := C_DD_pos W hR
  let tSeq : ℕ → ℝ := fun k => 1 / (((k : ℝ) + 1) * C)
  let ASeq : ℕ → ℝ := fun k => max (k : ℝ) (1 / (tSeq k) ^ 240)
  have ht_pos (k : ℕ) : 0 < tSeq k := by dsimp only [tSeq]; positivity
  have ht_le (k : ℕ) : tSeq k ≤ 1 / C := by
    dsimp only [tSeq]
    exact one_div_le_one_div_of_le hCpos (by nlinarith)
  have hA_ge (k : ℕ) : 1 / (tSeq k) ^ 240 ≤ ASeq k := le_max_right _ _
  have hA_nn (k : ℕ) : 0 ≤ ASeq k := le_trans (Nat.cast_nonneg k) (le_max_left _ _)
  let g : ℕ → ℝ := fun k => E_smooth_A W (ASeq k) (hA_nn k) R hR
  let err : ℕ → ℝ := fun k => 10 ^ 6 * C ^ 4 * tSeq k
  have hgb (k : ℕ) : g k ≤ W.L + Real.log (2 * (Fintype.card Y : ℝ)) :=
    E_smooth_A_le_uniform W hpi (ASeq k) (hA_nn k) R hR
  have herr : Tendsto err atTop (𝓝 0) := by
    have ht0 : Tendsto tSeq atTop (𝓝 0) := by
      dsimp only [tSeq]
      have hmul : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * C) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hCpos
      exact tendsto_const_nhds.div_atTop hmul
    simpa [err] using tendsto_const_nhds.mul ht0
  have hlo (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n : ℕ in atTop, g k - δ ≤ expAvReal W n (M n) :=
    dd_smooth_lower_eventually W hpi hR (ASeq k) (hA_nn k) hM_top hM_rate hδ
  have hhi (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n : ℕ in atTop, expAvReal W n (M n) ≤ g k + err k + δ :=
    dd_smooth_upper_eventually W hpi hR (ht_pos k) (ht_le k) (hA_ge k) hM_top hM_rate hδ
  have hlim := (RateChecks.Boundary.smoothing_limit hgb herr hlo hhi).1
  -- Show `⨆ k, g k = E_smooth W R hR`.
  have hsup_eq : (⨆ k : ℕ, g k) = E_smooth W R hR := by
    apply le_antisymm
    · exact ciSup_le fun k => E_smooth_A_le_E_smooth W hpi (ASeq k) (hA_nn k) R hR
    · refine ciSup_le fun k => ?_
      have hgb' : BddAbove (Set.range g) := ⟨W.L + Real.log (2 * (Fintype.card Y : ℝ)), by
        rintro _ ⟨j, rfl⟩; exact hgb j⟩
      exact (E_smooth_A_mono W (Nat.cast_nonneg k) (hA_nn k) (le_max_left _ _) R hR).trans
        (le_ciSup hgb' k)
  rw [hsup_eq] at hlim
  exact hlim

/-- **Main Theorem `DD` (Maximal Error)**: under the same hypotheses,
    `expMaxReal W n (M n) → E_smooth W R`. -/
theorem main_theorem_DD_max {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => expMaxReal W n (M n)) atTop
      (𝓝 (@E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)) := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  let M2 : ℕ → ℕ := fun n => 2 * M n
  have hM2_top : Tendsto M2 atTop atTop := by
    rw [Filter.tendsto_atTop] at hM_top ⊢
    intro b
    filter_upwards [hM_top b] with n hn
    dsimp only [M2]; omega
  have hM2_rate : Tendsto (fun n : ℕ => Real.log (M2 n : ℝ) / (n : ℝ)) atTop (𝓝 R) := by
    have h0 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ) + Real.log (M n : ℝ) / (n : ℝ))
        atTop (𝓝 R) := by simpa using h0.add hM_rate
    refine hadd.congr' ?_
    filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop 1)] with n hMn
    have hMpos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hMn
    dsimp only [M2]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hMpos.ne', add_div]
  have hav := main_theorem_DD_avg W hpi hR hM_top hM_rate
  have hav2 := main_theorem_DD_avg W hpi hR hM2_top hM2_rate
  have hlog2 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => expAvReal W n (M2 n) - Real.log 2 / (n : ℝ))
      atTop (𝓝 (E_smooth W R hR)) := by simpa using hav2.sub hlog2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hav ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1,
      hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hn hMn
    have hpos_avg : 0 < optAvgErr W n (M n) := optAvgErr_pos_of_pairwiseIntersecting W hpi n (M n) hMn
    have hpos_max : 0 < optMaxErr W n (M n) :=
      lt_of_lt_of_le hpos_avg (optAvgErr_le_optMaxErr W n (M n) (by omega))
    exact expMaxReal_ge_expAvReal_double W hn (by omega) hpos_max
  · filter_upwards [Filter.eventually_ge_atTop 1,
      hM_top.eventually (Filter.eventually_ge_atTop 2)] with n hn hMn
    have hpos_avg : 0 < optAvgErr W n (M n) := optAvgErr_pos_of_pairwiseIntersecting W hpi n (M n) hMn
    have hle := optAvgErr_le_optMaxErr W n (M n) (by omega)
    have hlog := Real.log_le_log hpos_avg hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    unfold expMaxReal expAvReal
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (1 : ℝ) / (n : ℝ) by positivity)
    linarith

/-- **Main Theorem `DD` (Full 4-Metric Form: `ℝ` and `ENNReal`, Average and Maximal Error)**
    for any pairwise-intersecting finite DMC `W` (`r(W) = 1`), rate `R ≥ 0`, and any message
    sequence `M_n → ∞` with `(ln M_n) / n → R`. -/
theorem main_theorem_DD {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => expAvReal W n (M n)) atTop
      (𝓝 (@E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)) ∧
    Tendsto (fun n : ℕ => expMaxReal W n (M n)) atTop
      (𝓝 (@E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR)) ∧
    Tendsto (fun n : ℕ => expAv W n (M n)) atTop
      (𝓝 (ENNReal.ofReal (@E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR))) ∧
    Tendsto (fun n : ℕ => expMax W n (M n)) atTop
      (𝓝 (ENNReal.ofReal (@E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR))) := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  have hav := main_theorem_DD_avg W hpi hR hM_top hM_rate
  have hmax := main_theorem_DD_max W hpi hR hM_top hM_rate
  refine ⟨hav, hmax, ?_, ?_⟩
  · refine (ENNReal.continuous_ofReal.tendsto _ |>.comp hav).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1,
      hM_top.eventually (Filter.eventually_ge_atTop 2)] with n _ hMn
    have hpos : 0 < optAvgErr W n (M n) := optAvgErr_pos_of_pairwiseIntersecting W hpi n (M n) hMn
    exact (expAv_eq_ofReal W hpos).symm
  · refine (ENNReal.continuous_ofReal.tendsto _ |>.comp hmax).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1,
      hM_top.eventually (Filter.eventually_ge_atTop 2)] with n _ hMn
    have hpos : 0 < optMaxErr W n (M n) :=
      lt_of_lt_of_le (optAvgErr_pos_of_pairwiseIntersecting W hpi n (M n) hMn)
        (optAvgErr_le_optMaxErr W n (M n) (by omega))
    exact (expMax_eq_ofReal W hpos).symm

/-- **Main Theorem `DD` for Exact Message Count `M_n = ⌈exp(n R)⌉`** (`R > 0`, `r(W) = 1`). -/
theorem main_theorem_DD_exactMsgCount {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n : ℕ => expAvReal W n (exactMsgCount n R)) atTop
      (𝓝 (@E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR.le)) ∧
    Tendsto (fun n : ℕ => expMaxReal W n (exactMsgCount n R)) atTop
      (𝓝 (@E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR.le)) ∧
    Tendsto (fun n : ℕ => expAv W n (exactMsgCount n R)) atTop
      (𝓝 (ENNReal.ofReal (@E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR.le))) ∧
    Tendsto (fun n : ℕ => expMax W n (exactMsgCount n R)) atTop
      (𝓝 (ENNReal.ofReal (@E_smooth X Y _ _ _ (nonempty_Y_of_dmc W) W R hR.le))) :=
  main_theorem_DD W hpi hR.le (TrackA.tendsto_exactMsgCount_atTop hR)
    (TrackA.tendsto_log_exactMsgCount_div hR.le)

/-- **Explicit DD Quantitative Smoothing Bound (DD Eq. (3))**:
    for any pairwise-intersecting `W`, `R ≥ 0`, `0 < t ≤ 1 / C_DD W R`, and `A ≥ t^{-240}`,
    `0 ≤ E_smooth W R - E_smooth_A W A R ≤ 10^6 * (C_DD W R)^4 * t`. -/
theorem E_smooth_quantitative_DD {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R t A : ℝ} (hR : 0 ≤ R)
    (ht_pos : 0 < t) (ht_le : t ≤ 1 / C_DD W R) (hA_ge : 1 / t ^ 240 ≤ A) :
    let hA_nn : 0 ≤ A := (mkTrackBParams_DD W hR ht_pos ht_le hA_ge).A_nonneg
    0 ≤ E_smooth W R hR - E_smooth_A W A hA_nn R hR ∧
    E_smooth W R hR - E_smooth_A W A hA_nn R hR ≤ 10 ^ 6 * (C_DD W R) ^ 4 * t := by
  have hA_nn : 0 ≤ A := (mkTrackBParams_DD W hR ht_pos ht_le hA_ge).A_nonneg
  refine ⟨sub_nonneg.mpr (E_smooth_A_le_E_smooth W hpi A hA_nn R hR), ?_⟩
  by_contra hbad
  push Not at hbad
  let δ : ℝ := (E_smooth W R hR - (E_smooth_A W A hA_nn R hR + 10 ^ 6 * (C_DD W R) ^ 4 * t)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let M : ℕ → ℕ := fun n => TrackA.canonicalMsgCount n R
  have hlim := main_theorem_DD_avg W hpi hR (TrackA.tendsto_canonicalMsgCount_atTop R)
    (TrackA.tendsto_log_canonicalMsgCount_div hR)
  have hup := dd_smooth_upper_eventually W hpi hR ht_pos ht_le hA_ge
    (TrackA.tendsto_canonicalMsgCount_atTop R) (TrackA.tendsto_log_canonicalMsgCount_div hR) hδ
  have hlow : ∀ᶠ n : ℕ in atTop,
      E_smooth_A W A hA_nn R hR + 10 ^ 6 * (C_DD W R) ^ 4 * t + δ < expAvReal W n (M n) :=
    hlim.eventually (lt_mem_nhds (by dsimp only [δ]; linarith))
  obtain ⟨n, hn1, hn2⟩ := (hup.and hlow).exists
  exact not_lt_of_ge hn1 hn2

/-- **Consistency with Track A `CT`**: for every strictly positive DMC `W`, `E_smooth W R = E_game W R`. -/
theorem E_smooth_eq_E_game_of_strictlyPositive {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    E_smooth W R hR = TrackA.E_game W R hR := by
  have hpi : W.PairwiseIntersecting := W.isStrictlyPositive_implies_pairwiseIntersecting hpos
  let M : ℕ → ℕ := fun n => TrackA.canonicalMsgCount n R
  have h1 := main_theorem_DD_avg W hpi hR (TrackA.tendsto_canonicalMsgCount_atTop R)
    (TrackA.tendsto_log_canonicalMsgCount_div hR)
  have h2 := TrackA.main_formula_CT_avg W hpos hR (TrackA.tendsto_canonicalMsgCount_atTop R)
    (TrackA.tendsto_log_canonicalMsgCount_div hR)
  exact tendsto_nhds_unique h1 h2

/-- Monotonicity of `E_smooth W R` in rate `R`. -/
theorem E_smooth_anti_R {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂)
    (hle : R₁ ≤ R₂) :
    E_smooth W R₂ h2 ≤ E_smooth W R₁ h1 := by
  refine ciSup_le fun k => ?_
  have hmono := TrackA.E_game_anti_R (W.smooth (k : ℝ) (Nat.cast_nonneg k))
    (W.smooth_isStrictlyPositive (k : ℝ) (Nat.cast_nonneg k)) h1 h2 hle
  exact hmono.trans (le_ciSup (E_smooth_A_bddAbove W hpi R₁ h1) k)

/-- **Rate-Liminf Upper Bound for `r(W) = 1` (`DI §2`)**:
    for any message sequence `M` with `M n → ∞` and `R ≤ liminf (log M n / n)` (in the concrete
    form `∀ R' < R, ∀ᶠ n, R' ≤ log M n / n` when `R > 0`, or just `M n → ∞` when `R = 0`),
    eventually `expAvReal W n (M n) ≤ E_smooth W R + ε` for every `ε > 0`. -/
theorem dd_rate_liminf_upper {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_lb : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, R - δ ≤ Real.log (M n : ℝ) / (n : ℝ)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, expAvReal W n (M n) ≤ E_smooth W R hR + ε := by
  intro ε hε
  let M' : ℕ → ℕ := fun n => min (M n) (TrackA.canonicalMsgCount n R)
  have hM'_top : Tendsto M' atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [hM_top.eventually (Filter.eventually_ge_atTop b),
      (TrackA.tendsto_canonicalMsgCount_atTop R).eventually (Filter.eventually_ge_atTop b)] with n h1 h2
    exact le_min h1 h2
  have hM'_rate : Tendsto (fun n : ℕ => Real.log (M' n : ℝ) / (n : ℝ)) atTop (𝓝 R) := by
    have hcan := TrackA.tendsto_log_canonicalMsgCount_div hR
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h1 := hM_lb (δ / 2) (by linarith)
    have h2 := (Metric.tendsto_nhds.mp hcan) (δ / 2) (by linarith)
    filter_upwards [h1, h2, Filter.eventually_ge_atTop 1,
      hM_top.eventually (Filter.eventually_ge_atTop 1)] with n hn1 hn2 hn_pos hMn1
    rw [Real.dist_eq] at hn2 ⊢
    dsimp only [M']
    by_cases hle : M n ≤ TrackA.canonicalMsgCount n R
    · rw [min_eq_left hle]
      have hlog_le : Real.log (M n : ℝ) / (n : ℝ) ≤
          Real.log (TrackA.canonicalMsgCount n R : ℝ) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        exact Real.log_le_log (Nat.cast_pos.mpr hMn1) (by exact_mod_cast hle)
      rw [abs_lt] at hn2 ⊢
      constructor <;> linarith
    · rw [min_eq_right (le_of_not_ge hle)]
      rw [abs_lt] at hn2 ⊢
      constructor <;> linarith
  have hlim' := main_theorem_DD_avg W hpi hR hM'_top hM'_rate
  filter_upwards [hlim'.eventually (gt_mem_nhds (show E_smooth W R hR < E_smooth W R hR + ε by linarith)),
    Filter.eventually_ge_atTop 1, hM'_top.eventually (Filter.eventually_ge_atTop 2)] with n hn hn_pos hM'2
  have hle_M : M' n ≤ M n := min_le_left _ _
  have hmono_err : optAvgErr W n (M' n) ≤ optAvgErr W n (M n) :=
    optAvgErr_mono_M W (by omega) hle_M
  have hpos' : 0 < optAvgErr W n (M' n) :=
    optAvgErr_pos_of_pairwiseIntersecting W hpi n (M' n) hM'2
  have hlog := Real.log_le_log hpos' hmono_err
  have hexp_le : expAvReal W n (M n) ≤ expAvReal W n (M' n) := by
    unfold expAvReal
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (1 : ℝ) / (n : ℝ) by positivity)
    linarith
  exact hexp_le.trans hn.le

/-! ### 4. Two-Sided Channel Continuity at `r(W) = 1` (`DI §5`) -/

private lemma channelDist_smooth_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (U W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) :
    TrackC.channelDist (U.smooth A hA) (W.smooth A hA) ≤ TrackC.channelDist U W := by
  unfold TrackC.channelDist
  refine Finset.sup'_le _ _ fun p hp => ?_
  dsimp only [DMC.smooth]
  have hsub : ((1 - Real.exp (-A)) * U.prob p.1 p.2 + Real.exp (-A) / (Fintype.card Y : ℝ)) -
      ((1 - Real.exp (-A)) * W.prob p.1 p.2 + Real.exp (-A) / (Fintype.card Y : ℝ)) =
      (1 - Real.exp (-A)) * (U.prob p.1 p.2 - W.prob p.1 p.2) := by ring
  rw [hsub, abs_mul]
  have h1_nn : 0 ≤ 1 - Real.exp (-A) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h1_le : 1 - Real.exp (-A) ≤ 1 := by linarith [Real.exp_pos (-A)]
  rw [abs_of_nonneg h1_nn]
  have hle_dist : |U.prob p.1 p.2 - W.prob p.1 p.2| ≤ TrackC.channelDist U W :=
    TrackC.abs_prob_sub_le_channelDist U W p.1 p.2
  calc (1 - Real.exp (-A)) * |U.prob p.1 p.2 - W.prob p.1 p.2|
      ≤ 1 * |U.prob p.1 p.2 - W.prob p.1 p.2| :=
        mul_le_mul_of_nonneg_right h1_le (abs_nonneg _)
    _ = |U.prob p.1 p.2 - W.prob p.1 p.2| := one_mul _
    _ ≤ TrackC.channelDist U W := hle_dist

private lemma channelDist_comm {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (U W : DMC X Y) :
    TrackC.channelDist U W = TrackC.channelDist W U := by
  unfold TrackC.channelDist
  congr 1; funext p; exact abs_sub_comm _ _

/-- **Two-Sided Channel Continuity at `r(W) = 1` (`DI §5`)**:
    for every `W : DMC X Y` with `disjointSupportCount W = 1`, rate `R ≥ 0`, and tolerance `ε > 0`,
    there exists `δ > 0` (`δ < W.minPos`) such that every `U : DMC X Y` with `channelDist U W < δ`
    satisfies `disjointSupportCount U = 1` and `|E_smooth U R - E_smooth W R| ≤ ε`. -/
theorem E_smooth_continuous_in_channel_DI5 {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hr : disjointSupportCount W = 1) (R : ℝ) (hR : 0 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < W.minPos ∧
      ∀ U : DMC X Y, TrackC.channelDist U W < δ →
        disjointSupportCount U = 1 ∧ |E_smooth U R hR - E_smooth W R hR| ≤ ε := by
  have hpiW : W.PairwiseIntersecting :=
    (disjointSupportCount_eq_one_iff_pairwiseIntersecting W).mp hr
  -- Step 1: pick `A ≥ 0` so `E_smooth W R - E_smooth_A W A R ≤ ε / 2`.
  have hCpos : 0 < C_DD W R := C_DD_pos W hR
  let t : ℝ := min (1 / C_DD W R) (ε / (2 * 10 ^ 6 * (C_DD W R) ^ 4))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_le : t ≤ 1 / C_DD W R := min_le_left _ _
  let A : ℝ := 1 / t ^ 240
  have hA_ge : 1 / t ^ 240 ≤ A := le_rfl
  have hA_nn : 0 ≤ A := (mkTrackBParams_DD W hR ht_pos ht_le hA_ge).A_nonneg
  have hquant := (E_smooth_quantitative_DD W hpiW hR ht_pos ht_le hA_ge).2
  have hquant_half : E_smooth W R hR - E_smooth_A W A hA_nn R hR ≤ ε / 2 := by
    have ht2 : t ≤ ε / (2 * 10 ^ 6 * (C_DD W R) ^ 4) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left ht2
      (show 0 ≤ 10 ^ 6 * (C_DD W R) ^ 4 by positivity)
    have hsimp : 10 ^ 6 * (C_DD W R) ^ 4 * (ε / (2 * 10 ^ 6 * (C_DD W R) ^ 4)) = ε / 2 := by
      field_simp [hCpos.ne']
    linarith
  -- Step 2: pick `δ > 0` small enough that `-log(1 - δ / m_min) ≤ ε / 2` for both `W.minPos` and `e^{-A} / |Y|`.
  let mA : ℝ := Real.exp (-A) / (Fintype.card Y : ℝ)
  have hmA_pos : 0 < mA := div_pos (Real.exp_pos _) (Nat.cast_pos.mpr Fintype.card_pos)
  let m0 : ℝ := min W.minPos mA
  have hm0_pos : 0 < m0 := lt_min W.minPos_pos hmA_pos
  let η : ℝ := 1 - Real.exp (-(ε / 2))
  have hη_pos : 0 < η := by
    dsimp only [η]; linarith [Real.exp_lt_one_iff.mpr (show -(ε / 2) < 0 by linarith)]
  have hη_lt_one : η < 1 := by dsimp only [η]; linarith [Real.exp_pos (-(ε / 2))]
  let δ : ℝ := (η / 2) * m0
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_m0 : δ < m0 := by
    dsimp only [δ]; nlinarith
  have hδ_lt_W : δ < W.minPos := lt_of_lt_of_le hδ_lt_m0 (min_le_left _ _)
  have hδ_lt_mA : δ < mA := lt_of_lt_of_le hδ_lt_m0 (min_le_right _ _)
  refine ⟨δ, hδ_pos, hδ_lt_W, fun U hΔ => ?_⟩
  have hpertW := TrackC.channel_perturbation_upper_of_r_eq_one U W hr (lt_trans hΔ hδ_lt_W)
  have hrU : disjointSupportCount U = 1 := hpertW.1
  have hpiU : U.PairwiseIntersecting :=
    (disjointSupportCount_eq_one_iff_pairwiseIntersecting U).mp hrU
  refine ⟨hrU, ?_⟩
  -- Helper: if `Δ < m0` and `m0 ≤ r`, then `-log(1 - Δ / r) ≤ ε / 2`.
  have hlog_bd : ∀ r : ℝ, m0 ≤ r → -Real.log (1 - TrackC.channelDist U W / r) ≤ ε / 2 := by
    intro r hr_ge
    have hr_pos : 0 < r := lt_of_lt_of_le hm0_pos hr_ge
    have hdiv_le : TrackC.channelDist U W / r ≤ η := by
      have h1 : TrackC.channelDist U W ≤ η * m0 := by dsimp only [δ] at hΔ; nlinarith
      have h2 : η * m0 ≤ η * r := mul_le_mul_of_nonneg_left hr_ge hη_pos.le
      exact (div_le_iff₀ hr_pos).mpr (h1.trans h2)
    have h1sub : Real.exp (-(ε / 2)) ≤ 1 - TrackC.channelDist U W / r := by
      dsimp only [η] at hdiv_le; linarith
    have hlog := Real.log_le_log (Real.exp_pos _) h1sub
    rw [Real.log_exp] at hlog
    linarith
  -- Upper bound: `E_smooth U R ≤ E_smooth W R + ε / 2 ≤ E_smooth W R + ε`.
  have hupper : E_smooth U R hR ≤ E_smooth W R hR + ε := by
    let M : ℕ → ℕ := fun n => TrackA.canonicalMsgCount n R
    have hlimU := main_theorem_DD_avg U hpiU hR (TrackA.tendsto_canonicalMsgCount_atTop R)
      (TrackA.tendsto_log_canonicalMsgCount_div hR)
    have hlimW := main_theorem_DD_avg W hpiW hR (TrackA.tendsto_canonicalMsgCount_atTop R)
      (TrackA.tendsto_log_canonicalMsgCount_div hR)
    have hlimW' : Tendsto (fun n : ℕ => expAvReal W n (M n) -
        Real.log (1 - TrackC.channelDist U W / W.minPos)) atTop
        (𝓝 (E_smooth W R hR - Real.log (1 - TrackC.channelDist U W / W.minPos))) :=
      hlimW.sub tendsto_const_nhds
    have hle_lim : E_smooth U R hR ≤
        E_smooth W R hR - Real.log (1 - TrackC.channelDist U W / W.minPos) := by
      refine le_of_tendsto_of_tendsto hlimU hlimW' ?_
      filter_upwards with n
      exact hpertW.2 n (M n) (le_trans (by omega : 2 ≤ n + 2) (TrackA.canonicalMsgCount_ge n R))
    have hlb := hlog_bd W.minPos (min_le_left _ _)
    linarith
  -- Lower bound: `E_smooth W R - ε ≤ E_smooth_A W A R - ε/2 ≤ E_smooth_A U A R ≤ E_smooth U R`.
  have hlower : E_smooth W R hR - ε ≤ E_smooth U R hR := by
    have hU_A_min : mA ≤ (U.smooth A hA_nn).minPos := smooth_minPos_ge U A hA_nn
    have hdist_A : TrackC.channelDist (W.smooth A hA_nn) (U.smooth A hA_nn) ≤
        TrackC.channelDist U W := by
      rw [channelDist_comm U W]
      exact channelDist_smooth_le W U A hA_nn
    have hdist_lt : TrackC.channelDist (W.smooth A hA_nn) (U.smooth A hA_nn) <
        (U.smooth A hA_nn).minPos :=
      lt_of_le_of_lt hdist_A (lt_trans hΔ (lt_of_lt_of_le hδ_lt_mA hU_A_min))
    have hpertA := TrackC.channel_perturbation_upper (W.smooth A hA_nn) (U.smooth A hA_nn) hdist_lt
    let M : ℕ → ℕ := fun n => TrackA.canonicalMsgCount n R
    have hlimWA := TrackA.main_formula_CT_avg (W.smooth A hA_nn) (W.smooth_isStrictlyPositive A hA_nn)
      hR (TrackA.tendsto_canonicalMsgCount_atTop R) (TrackA.tendsto_log_canonicalMsgCount_div hR)
    have hlimUA := TrackA.main_formula_CT_avg (U.smooth A hA_nn) (U.smooth_isStrictlyPositive A hA_nn)
      hR (TrackA.tendsto_canonicalMsgCount_atTop R) (TrackA.tendsto_log_canonicalMsgCount_div hR)
    have hlimUA' : Tendsto (fun n : ℕ => expAvReal (U.smooth A hA_nn) n (M n) -
        Real.log (1 - TrackC.channelDist (W.smooth A hA_nn) (U.smooth A hA_nn) /
          (U.smooth A hA_nn).minPos)) atTop
        (𝓝 (E_smooth_A U A hA_nn R hR -
          Real.log (1 - TrackC.channelDist (W.smooth A hA_nn) (U.smooth A hA_nn) /
            (U.smooth A hA_nn).minPos))) :=
      hlimUA.sub tendsto_const_nhds
    have hWA_le_UA : E_smooth_A W A hA_nn R hR ≤ E_smooth_A U A hA_nn R hR -
        Real.log (1 - TrackC.channelDist (W.smooth A hA_nn) (U.smooth A hA_nn) /
          (U.smooth A hA_nn).minPos) := by
      refine le_of_tendsto_of_tendsto hlimWA hlimUA' ?_
      filter_upwards with n
      have hposUA : 0 < optAvgErr (U.smooth A hA_nn) n (M n) :=
        optAvgErr_pos_of_pairwiseIntersecting (U.smooth A hA_nn)
          ((U.smooth A hA_nn).isStrictlyPositive_implies_pairwiseIntersecting
            (U.smooth_isStrictlyPositive A hA_nn))
          n (M n) (le_trans (by omega : 2 ≤ n + 2) (TrackA.canonicalMsgCount_ge n R))
      exact hpertA.2.2.2 n (M n) hposUA
    have hUA_pos : 0 < (U.smooth A hA_nn).minPos := (U.smooth A hA_nn).minPos_pos
    have hratio_le : TrackC.channelDist (W.smooth A hA_nn) (U.smooth A hA_nn) /
        (U.smooth A hA_nn).minPos ≤ TrackC.channelDist U W / (U.smooth A hA_nn).minPos :=
      div_le_div_of_nonneg_right hdist_A hUA_pos.le
    have h1_pos : 0 < 1 - TrackC.channelDist U W / (U.smooth A hA_nn).minPos := by
      have hlt : TrackC.channelDist U W < (U.smooth A hA_nn).minPos :=
        lt_trans hΔ (lt_of_lt_of_le hδ_lt_mA hU_A_min)
      have : TrackC.channelDist U W / (U.smooth A hA_nn).minPos < 1 := (div_lt_one hUA_pos).mpr hlt
      linarith
    have hlog_mono : -Real.log (1 - TrackC.channelDist (W.smooth A hA_nn) (U.smooth A hA_nn) /
        (U.smooth A hA_nn).minPos) ≤
        -Real.log (1 - TrackC.channelDist U W / (U.smooth A hA_nn).minPos) := by
      have h := Real.log_le_log h1_pos (by linarith : 1 - TrackC.channelDist U W /
        (U.smooth A hA_nn).minPos ≤ 1 - TrackC.channelDist (W.smooth A hA_nn) (U.smooth A hA_nn) /
          (U.smooth A hA_nn).minPos)
      linarith
    have hlbA := hlog_bd (U.smooth A hA_nn).minPos ((min_le_right _ _).trans hU_A_min)
    have hUA_le_U := E_smooth_A_le_E_smooth U hpiU A hA_nn R hR
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end FeedbackDMC.TrackB
