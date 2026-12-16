module

public import FeedbackDMC.FeedbackCode
public import FeedbackDMC.Analytic
public import FeedbackDMC.SupportGeom
public import RateChecks.Delay
public import Mathlib.Order.LiminfLimsup

/-!
# General Positive-Rate Feedback Sphere-Packing Converse with Zero Transitions (Lemma R Part 2)

Formalizes the positive-rate feedback sphere-packing converse for **all** finite DMCs
(allowing arbitrary zero transitions and all-zero output columns):

1. **First-order optimality & Gallager auxiliary family (`§1`)**:
   For any `W : DMC X Y` (`[Nonempty X]`) and `ρ > 0`, let `π*` attain `gallagerZ W ρ`, and set
   `Q_ρ(y) = (∑_x π*(x) W(y|x)^(1/(1+ρ)))^(1+ρ) / Z_W(ρ)`.
   Using the right-derivative `HasDerivWithinAt` at `0⁺` (which handles `m_y = 0` cleanly since
   `1 + ρ > 1` gives `t^(1+ρ) / t = t^ρ → 0`), we prove for every `x : X`:
   - `(gallagerZ W ρ)^(1/(1+ρ)) ≤ ∑ y, W(y|x)^(1/(1+ρ)) * Q_ρ(y)^(ρ/(1+ρ))`
   - Defining the tilted kernel `V_{ρ, x}(y) ∝ W(y|x)^(1/(1+ρ)) * Q_ρ(y)^(ρ/(1+ρ))`:
     `klDiv V_{ρ, x} (W.prob x) + ρ * klDiv V_{ρ, x} Q_ρ ≤ gallagerG W ρ`.
2. **Smooth potential (`§2`)**:
   Purely algebraic increment bound `smoothPot A η (z + w) ≤ smoothPot A η z + smoothSlope A η z * w + η * w^2 / 2`
   via `RateChecks.delay_remainder`.
3. **Finite price grid, blockwise pricing, common reference mixture & martingale concentration (`§3–5`)**:
   Deterministic pathwise bounds for `D_n` and `I_n`, finite-sum common reference mixture
   `commonRefProb` on `Fin n → Y`, causal `L²` Chebyshev concentration via
   `FeedbackDMC.causal_chebyshev`, and change of measure (zero `MeasureTheory`).
4. **Main converse theorems (`§6`)**:
   - `converse_R_weighted_finite`: finite-blocklength lower bound for any weighted prior `w` with
     `∀ m, w m ≤ exp(-n * R)`
   - `converse_R_finite`: finite-blocklength lower bound for `optAvgErr W n M` whenever
     `exp(n * R) ≤ M`
   - `converse_R_of_rate_lb`, `eventually_expAvReal_le_spherePacking`,
     `limsup_expAv_le_spherePacking`, `converse_lemma_R_part2`.
-/

@[expose] public section

namespace FeedbackDMC.TrackC

open Finset BigOperators Filter Topology

/-! ### 1. First-Order Optimality for Gallager Saddle Point & Auxiliary Family -/

/-- Right-derivative of `t ↦ ((1 - t) * m + t * a)^p` at `t = 0` within `[0, 1]` for `p > 1`,
    valid unconditionally even when `m = 0` (since `t^p / t = t^(p - 1) → 0`). -/
lemma hasDerivWithinAt_convex_rpow {m a p : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hp : 1 < p) :
    HasDerivWithinAt (fun t : ℝ => ((1 - t) * m + t * a) ^ p)
      (p * m ^ (p - 1) * (a - m)) (Set.Icc (0 : ℝ) 1) 0 := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hm with rfl | hmpos
  · simp only [mul_zero, zero_add, sub_zero, Real.zero_rpow hp1.ne', zero_mul]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hcont : ContinuousAt (fun t : ℝ => t ^ (p - 1) * a ^ p) 0 :=
      (Real.continuous_rpow_const hp1.le).continuousAt.mul continuousAt_const
    have ht0 : Tendsto (fun t : ℝ => t ^ (p - 1) * a ^ p)
        (nhdsWithin (0 : ℝ) (Set.Icc (0 : ℝ) 1 \ {0})) (nhds 0) := by
      have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Icc (0 : ℝ) 1 \ {0}))
      simpa [Real.zero_rpow hp1.ne'] using h1
    refine ht0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm (Set.mem_singleton_iff.not.mp ht.2))
    rw [slope_def_field]
    simp only [zero_mul, Real.zero_rpow hp0.ne', sub_zero]
    rw [Real.mul_rpow htpos.le ha, mul_div_right_comm]
    congr 1
    rw [Real.rpow_sub htpos, Real.rpow_one]
  · have hlin : HasDerivAt (fun t : ℝ => (1 - t) * m + t * a) (a - m) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (1 - t) * m) (-m) 0 := by
        have := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul_const m
        simpa using this
      have h2 : HasDerivAt (fun t : ℝ => t * a) a 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
      have h3 := h1.add h2
      convert h3 using 1
      ring
    have hrpow := hlin.rpow_const (p := p) (Or.inl (by simpa using hmpos.ne'))
    convert hrpow.hasDerivWithinAt using 1
    simp; ring

/-- First-order optimality condition at any minimizer `π` of `gallagerObj W ρ` (`ρ > 0`):
    for every input `x₀ : X`, `Z_W(ρ) ≤ ∑_y m_y^ρ * W(y | x₀)^(1/(1+ρ))`. -/
theorem gallager_first_order {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) {π : Simplex X}
    (hπ : gallagerObj W ρ π = gallagerZ W ρ) (x₀ : X) :
    gallagerZ W ρ ≤
      ∑ y : Y, (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ ρ *
        (W.prob x₀ y) ^ (1 / (1 + ρ)) := by
  classical
  have hp : 1 < 1 + ρ := by linarith
  have hp0 : 0 < 1 + ρ := by linarith
  let α : ℝ := 1 / (1 + ρ)
  let p : ℝ := 1 + ρ
  let m : Y → ℝ := fun y => ∑ x : X, π x * (W.prob x y) ^ α
  let a : Y → ℝ := fun y => (W.prob x₀ y) ^ α
  have hm_nn : ∀ y, 0 ≤ m y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)
  have ha_nn : ∀ y, 0 ≤ a y := fun y => Real.rpow_nonneg (W.nonneg x₀ y) _
  let g : ℝ → ℝ := fun t => ∑ y : Y, ((1 - t) * m y + t * a y) ^ p
  have hg_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, g 0 ≤ g t := by
    intro t ht
    let πt : Simplex X :=
      { val := fun x => (1 - t) * π x + t * (if x = x₀ then 1 else 0)
        nonneg := fun x => by
          have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have h2 : (0 : ℝ) ≤ if x = x₀ then 1 else 0 := by split_ifs <;> norm_num
          exact add_nonneg (mul_nonneg h1 (π.nonneg x)) (mul_nonneg ht.1 h2)
        sum_eq_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, π.sum_eq_one]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring }
    have hgt : g t = gallagerObj W ρ πt := by
      unfold gallagerObj
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      dsimp only [πt, m, a]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single x₀]
      · simp [α]
      · intro x _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ x₀)).elim
    have hg0 : g 0 = gallagerObj W ρ π := by
      simp [g, gallagerObj, m, α, p]
    rw [hg0, hgt, hπ]
    exact gallagerZ_le W ρ πt
  let D : ℝ := ∑ y : Y, p * (m y) ^ ρ * (a y - m y)
  have hp_sub : p - 1 = ρ := by dsimp [p]; ring
  have hderiv : HasDerivWithinAt g D (Set.Icc (0 : ℝ) 1) 0 := by
    have hsum := HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset Y))
      (fun y _ => hasDerivWithinAt_convex_rpow (hm_nn y) (ha_nn y) hp)
    simpa [g, D, hp_sub] using hsum
  have hD_nonneg : 0 ≤ D := by
    rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 \ {0} := fun t ht =>
      ⟨⟨ht.1.le, ht.2.le⟩, Set.mem_singleton_iff.not.mpr ht.1.ne'⟩
    have htend : Tendsto (slope g 0) (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1)) (nhds D) :=
      hderiv.mono_left (nhdsWithin_mono 0 hsub)
    have : (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
      exact nhdsGT_neBot 0
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hg_ge t ⟨ht.1.le, ht.2.le⟩)) (by linarith [ht.1])
  have hD_eq : D = p * ((∑ y : Y, (m y) ^ ρ * a y) - gallagerZ W ρ) := by
    have hterm : ∀ y : Y, p * (m y) ^ ρ * (a y - m y) =
        p * ((m y) ^ ρ * a y - (m y) ^ p) := by
      intro y
      have hpow : (m y) ^ ρ * m y = (m y) ^ p := by
        rcases eq_or_lt_of_le (hm_nn y) with hm0 | hmpos
        · rw [← hm0, Real.zero_rpow hρ.ne', Real.zero_rpow hp0.ne', zero_mul]
        · rw [← Real.rpow_add_one hmpos.ne']
          congr 1; dsimp [p]; ring
      linear_combination -p * hpow
    dsimp only [D]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [← hπ]
    rfl
  rw [hD_eq] at hD_nonneg
  have hsub_nn : 0 ≤ (∑ y : Y, (m y) ^ ρ * a y) - gallagerZ W ρ :=
    nonneg_of_mul_nonneg_right hD_nonneg hp0
  linarith

/-- Gallager saddle-point output distribution `Q_ρ` constructed from a specific minimizer `π`
    of `gallagerObj W ρ` (`ρ > 0`). -/
noncomputable def gallagerOutDistOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) (π : Simplex X)
    (hπ : gallagerObj W ρ π = gallagerZ W ρ) : Simplex Y where
  val y := (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) / gallagerZ W ρ
  nonneg y :=
    div_nonneg
      (Real.rpow_nonneg
        (Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _))
        (1 + ρ))
      (gallagerZ_pos W hρ.le).le
  sum_eq_one := by
    rw [← Finset.sum_div]
    change gallagerObj W ρ π / gallagerZ W ρ = 1
    rw [hπ, div_self (gallagerZ_pos W hρ.le).ne']

lemma gallagerOutDistOf_supp_subset_activeOutputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) (π : Simplex X)
    (hπ : gallagerObj W ρ π = gallagerZ W ρ) {y : Y}
    (hy : 0 < gallagerOutDistOf W hρ π hπ y) :
    y ∈ W.activeOutputs := by
  by_contra hnot
  rw [W.mem_activeOutputs_iff] at hnot
  push Not at hnot
  have hp0 : 0 < 1 + ρ := by linarith
  have hα0 : 0 < 1 / (1 + ρ) := div_pos one_pos hp0
  have hsum0 : ∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : W.prob x y = 0 := le_antisymm (hnot x) (W.nonneg x y)
    rw [h0, Real.zero_rpow hα0.ne', mul_zero]
  have hq0 : gallagerOutDistOf W hρ π hπ y = 0 := by
    dsimp [gallagerOutDistOf]
    rw [hsum0, Real.zero_rpow hp0.ne', zero_div]
  linarith

/-- Saddle-point lower bound for every input `x : X`:
    `Z_W(ρ)^(1/(1+ρ)) ≤ ∑_y W(y | x)^(1/(1+ρ)) * Q_ρ(y)^(ρ/(1+ρ))`. -/
theorem gallager_saddle_sum_ge_of {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) (π : Simplex X)
    (hπ : gallagerObj W ρ π = gallagerZ W ρ) (x : X) :
    (gallagerZ W ρ) ^ (1 / (1 + ρ)) ≤
      ∑ y : Y, (W.prob x y) ^ (1 / (1 + ρ)) *
        (gallagerOutDistOf W hρ π hπ y) ^ (ρ / (1 + ρ)) := by
  have hp0 : 0 < 1 + ρ := by linarith
  have hZpos : 0 < gallagerZ W ρ := gallagerZ_pos W hρ.le
  let Z : ℝ := gallagerZ W ρ
  let m : Y → ℝ := fun y => ∑ x' : X, π x' * (W.prob x' y) ^ (1 / (1 + ρ))
  have hm_nn : ∀ y, 0 ≤ m y := fun y =>
    Finset.sum_nonneg fun x' _ => mul_nonneg (π.nonneg x') (Real.rpow_nonneg (W.nonneg x' y) _)
  have hterm : ∀ y : Y,
      (W.prob x y) ^ (1 / (1 + ρ)) * (gallagerOutDistOf W hρ π hπ y) ^ (ρ / (1 + ρ)) =
        ((m y) ^ ρ * (W.prob x y) ^ (1 / (1 + ρ))) / Z ^ (ρ / (1 + ρ)) := by
    intro y
    change (W.prob x y) ^ (1 / (1 + ρ)) * ((m y) ^ (1 + ρ) / Z) ^ (ρ / (1 + ρ)) = _
    rw [Real.div_rpow (Real.rpow_nonneg (hm_nn y) (1 + ρ)) hZpos.le,
      ← Real.rpow_mul (hm_nn y)]
    have hexp : (1 + ρ) * (ρ / (1 + ρ)) = ρ := mul_div_cancel₀ ρ hp0.ne'
    rw [hexp]
    ring
  simp_rw [hterm, ← Finset.sum_div]
  have hZpow_pos : 0 < Z ^ (ρ / (1 + ρ)) := Real.rpow_pos_of_pos hZpos _
  rw [le_div_iff₀ hZpow_pos]
  have hmul : Z ^ (1 / (1 + ρ)) * Z ^ (ρ / (1 + ρ)) = Z := by
    rw [← Real.rpow_add hZpos]
    have hsum : 1 / (1 + ρ) + ρ / (1 + ρ) = 1 := by field_simp [hp0.ne']
    rw [hsum, Real.rpow_one]
  rw [hmul]
  exact gallager_first_order W hρ hπ x

/-- Canonical Gallager saddle-point output distribution `Q_ρ` for `ρ > 0`. -/
noncomputable def gallagerOutDist {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) : Simplex Y :=
  gallagerOutDistOf W hρ
    (Classical.choose (gallagerZ_attained W hρ.le))
    (Classical.choose_spec (gallagerZ_attained W hρ.le))

lemma gallagerOutDist_supp_subset_activeOutputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) {y : Y} (hy : 0 < gallagerOutDist W hρ y) :
    y ∈ W.activeOutputs :=
  gallagerOutDistOf_supp_subset_activeOutputs W hρ _ _ hy

theorem gallager_saddle_sum_ge {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) (x : X) :
    (gallagerZ W ρ) ^ (1 / (1 + ρ)) ≤
      ∑ y : Y, (W.prob x y) ^ (1 / (1 + ρ)) * (gallagerOutDist W hρ y) ^ (ρ / (1 + ρ)) :=
  gallager_saddle_sum_ge_of W hρ _ _ x

/-- Tilted normalization constant `c_{ρ, x} = ∑_y W(y | x)^(1/(1+ρ)) * Q_ρ(y)^(ρ/(1+ρ))`
    for `ρ > 0`. -/
noncomputable def tiltedNorm {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) (x : X) : ℝ :=
  ∑ y : Y, (W.prob x y) ^ (1 / (1 + ρ)) * (gallagerOutDist W hρ y) ^ (ρ / (1 + ρ))

lemma tiltedNorm_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) (x : X) : 0 < tiltedNorm W hρ x :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (gallagerZ_pos W hρ.le) _) (gallager_saddle_sum_ge W hρ x)

/-- Tilted channel row `V_{ρ, x}(y) = W(y | x)^(1/(1+ρ)) * Q_ρ(y)^(ρ/(1+ρ)) / c_{ρ, x}`
    for `ρ > 0`. -/
noncomputable def tiltedKernel {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) (x : X) : Simplex Y where
  val y :=
    (W.prob x y) ^ (1 / (1 + ρ)) * (gallagerOutDist W hρ y) ^ (ρ / (1 + ρ)) / tiltedNorm W hρ x
  nonneg y :=
    div_nonneg
      (mul_nonneg (Real.rpow_nonneg (W.nonneg x y) _)
        (Real.rpow_nonneg ((gallagerOutDist W hρ).nonneg y) _))
      (tiltedNorm_pos W hρ x).le
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self (tiltedNorm_pos W hρ x).ne'

lemma tiltedKernel_pos_implies {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) (x : X) {y : Y}
    (hpos : 0 < tiltedKernel W hρ x y) :
    0 < W.prob x y ∧ 0 < gallagerOutDist W hρ y := by
  have hp0 : 0 < 1 + ρ := by linarith
  have hα0 : 0 < 1 / (1 + ρ) := div_pos one_pos hp0
  have hβ0 : 0 < ρ / (1 + ρ) := div_pos hρ hp0
  constructor
  · rcases eq_or_lt_of_le (W.nonneg x y) with h0 | hgt
    · exfalso
      have hv0 : tiltedKernel W hρ x y = 0 := by
        dsimp [tiltedKernel]
        rw [← h0, Real.zero_rpow hα0.ne', zero_mul, zero_div]
      linarith
    · exact hgt
  · rcases eq_or_lt_of_le ((gallagerOutDist W hρ).nonneg y) with h0 | hgt
    · exfalso
      have hv0 : tiltedKernel W hρ x y = 0 := by
        dsimp [tiltedKernel]
        rw [← h0, Real.zero_rpow hβ0.ne', mul_zero, zero_div]
      linarith
    · exact hgt

/-- Exact divergence tradeoff for the tilted kernel (`ρ > 0`):
    `D(V_{ρ, x} ‖ W_x) + ρ * D(V_{ρ, x} ‖ Q_ρ) = -(1 + ρ) * ln c_{ρ, x} ≤ G_W(ρ)`. -/
theorem gallager_tilted_tradeoff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) (x : X) :
    klDiv (tiltedKernel W hρ x) (W.prob x) +
      ρ * klDiv (tiltedKernel W hρ x) (gallagerOutDist W hρ) ≤ gallagerG W ρ := by
  have hp0 : 0 < 1 + ρ := by linarith
  have hcpos : 0 < tiltedNorm W hρ x := tiltedNorm_pos W hρ x
  let V : Simplex Y := tiltedKernel W hρ x
  let Q : Simplex Y := gallagerOutDist W hρ
  let c : ℝ := tiltedNorm W hρ x
  have hpoint : ∀ y : Y,
      V y * Real.log (V y / W.prob x y) + ρ * (V y * Real.log (V y / Q y)) =
        V y * (-(1 + ρ) * Real.log c) := by
    intro y
    rcases eq_or_lt_of_le (V.nonneg y) with hv0 | hvpos
    · simp [← hv0]
    · obtain ⟨hwpos, hqpos⟩ := tiltedKernel_pos_implies W hρ x hvpos
      have hVeq : V y = (W.prob x y) ^ (1 / (1 + ρ)) * (Q y) ^ (ρ / (1 + ρ)) / c := rfl
      have hlogV : Real.log (V y) =
          (1 / (1 + ρ)) * Real.log (W.prob x y) + (ρ / (1 + ρ)) * Real.log (Q y) - Real.log c := by
        rw [hVeq, Real.log_div (mul_pos (Real.rpow_pos_of_pos hwpos _)
            (Real.rpow_pos_of_pos hqpos _)).ne' hcpos.ne',
          Real.log_mul (Real.rpow_pos_of_pos hwpos _).ne' (Real.rpow_pos_of_pos hqpos _).ne',
          Real.log_rpow hwpos, Real.log_rpow hqpos]
      rw [Real.log_div hvpos.ne' hwpos.ne', Real.log_div hvpos.ne' hqpos.ne', hlogV]
      have hlin : ((1 / (1 + ρ)) * Real.log (W.prob x y) + (ρ / (1 + ρ)) * Real.log (Q y) -
            Real.log c - Real.log (W.prob x y)) +
          ρ * ((1 / (1 + ρ)) * Real.log (W.prob x y) + (ρ / (1 + ρ)) * Real.log (Q y) -
            Real.log c - Real.log (Q y)) = -(1 + ρ) * Real.log c := by
        field_simp [hp0.ne']
        ring
      linear_combination V y * hlin
  have hsum : klDiv V (W.prob x) + ρ * klDiv V Q = -(1 + ρ) * Real.log c := by
    unfold klDiv
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hpoint, ← Finset.sum_mul, V.sum_eq_one, one_mul]
  rw [hsum]
  have hZpos : 0 < gallagerZ W ρ := gallagerZ_pos W hρ.le
  have hZpow_pos : 0 < (gallagerZ W ρ) ^ (1 / (1 + ρ)) := Real.rpow_pos_of_pos hZpos _
  have hlog_le : Real.log ((gallagerZ W ρ) ^ (1 / (1 + ρ))) ≤ Real.log c :=
    Real.log_le_log hZpow_pos (gallager_saddle_sum_ge W hρ x)
  rw [Real.log_rpow hZpos] at hlog_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le hp0.le
  have hcancel : (1 + ρ) * (1 / (1 + ρ) * Real.log (gallagerZ W ρ)) = Real.log (gallagerZ W ρ) := by
    field_simp [hp0.ne']
  rw [hcancel] at hmul
  unfold gallagerG
  linarith

/-- Unified auxiliary output distribution `Q_ρ` for all `ρ : ℝ` (`Q_0 = uniform`, `Q_ρ = gallagerOutDist` for `ρ > 0`). -/
noncomputable def auxOut {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) : Simplex Y :=
  letI : Nonempty Y := nonempty_Y_of_dmc W
  if hρ : 0 < ρ then gallagerOutDist W hρ else Simplex.uniform

/-- Unified auxiliary channel kernel `V_{ρ, x}` for all `ρ : ℝ` (`V_{0, x} = W_x`, `V_{ρ, x} = tiltedKernel` for `ρ > 0`). -/
noncomputable def auxKernel {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) (x : X) : Simplex Y :=
  if hρ : 0 < ρ then tiltedKernel W hρ x else ⟨fun y => W.prob x y, W.nonneg x, W.row_sum x⟩

/-- Auxiliary cost `d_{ρ, x} = D(V_{ρ, x} ‖ W_x)`. -/
noncomputable def auxD {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) (x : X) : ℝ :=
  klDiv (auxKernel W ρ x) (W.prob x)

/-- Auxiliary information `i_{ρ, x} = D(V_{ρ, x} ‖ Q_ρ)`. -/
noncomputable def auxI {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) (x : X) : ℝ :=
  klDiv (auxKernel W ρ x) (auxOut W ρ)

lemma auxKernel_pos_implies {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) (x : X) {y : Y} (hpos : 0 < auxKernel W ρ x y) :
    0 < W.prob x y ∧ 0 < auxOut W ρ y := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  unfold auxKernel at hpos
  unfold auxOut
  by_cases hρ : 0 < ρ
  · simp only [hρ, ↓reduceDIte] at hpos ⊢
    exact tiltedKernel_pos_implies W hρ x hpos
  · simp only [hρ, ↓reduceDIte] at hpos ⊢
    refine ⟨hpos, ?_⟩
    dsimp [Simplex.uniform]
    positivity

lemma auxD_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) (x : X) : 0 ≤ auxD W ρ x :=
  klDiv_nonneg (auxKernel W ρ x) (W.nonneg x)
    (fun _ hy => (auxKernel_pos_implies W ρ x hy).1) (W.row_sum x).le

lemma auxI_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) (x : X) : 0 ≤ auxI W ρ x :=
  klDiv_nonneg (auxKernel W ρ x) (auxOut W ρ).nonneg
    (fun _ hy => (auxKernel_pos_implies W ρ x hy).2) (auxOut W ρ).sum_eq_one.le

lemma aux_kl_tradeoff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) :
    auxD W ρ x + ρ * auxI W ρ x ≤ gallagerG W ρ := by
  rcases eq_or_lt_of_le hρ with rfl | hρpos
  · have hD0 : auxD W 0 x = 0 := by
      unfold auxD klDiv auxKernel
      simp only [lt_irrefl, ↓reduceDIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      change W.prob x y * Real.log (W.prob x y / W.prob x y) = 0
      rcases eq_or_lt_of_le (W.nonneg x y) with h0 | hpos
      · simp [← h0]
      · rw [div_self hpos.ne', Real.log_one, mul_zero]
    rw [hD0, zero_mul, add_zero, gallagerG_zero]
  · unfold auxD auxI auxKernel auxOut
    simp only [hρpos, ↓reduceDIte]
    exact gallager_tilted_tradeoff W hρpos x

/-! ### 2. Purely Algebraic Smooth Potential via `RateChecks.delay_remainder` -/

/-- Clipped linear slope `u(z) = min A (max 0 (η z)) ∈ [0, A]`. -/
def smoothSlope (A η z : ℝ) : ℝ := min A (max 0 (η * z))

/-- Smooth dual potential `P(z) = max_{0 ≤ u ≤ A} (u z - u^2 / (2 η))`. -/
noncomputable def smoothPot (A η z : ℝ) : ℝ :=
  smoothSlope A η z * z - (smoothSlope A η z) ^ 2 / (2 * η)

lemma smoothSlope_nonneg {A η z : ℝ} (hA : 0 ≤ A) : 0 ≤ smoothSlope A η z :=
  le_min hA (le_max_left _ _)

lemma smoothSlope_le {A η z : ℝ} : smoothSlope A η z ≤ A :=
  min_le_left _ _

lemma smoothSlope_eq_A_of_ge {A η z : ℝ} (hη : 0 < η) (hz : A / η ≤ z) :
    smoothSlope A η z = A := by
  have h1 : A ≤ η * z := by
    have := (div_le_iff₀ hη).mp hz
    linarith
  unfold smoothSlope
  exact min_eq_left (h1.trans (le_max_right _ _))

lemma smoothPot_zero {A η : ℝ} (hA : 0 ≤ A) : smoothPot A η 0 = 0 := by
  unfold smoothPot smoothSlope
  have h1 : min A (max (0 : ℝ) (η * 0)) = 0 := by
    rw [mul_zero, max_self, min_eq_right hA]
  rw [h1]
  ring

lemma smoothPot_nonneg {A η z : ℝ} (hA : 0 ≤ A) (hη : 0 < η) : 0 ≤ smoothPot A η z := by
  unfold smoothPot smoothSlope
  by_cases h1 : η * z ≤ 0
  · rw [max_eq_left h1, min_eq_right hA]; norm_num
  · push Not at h1
    rw [max_eq_right h1.le]
    by_cases h2 : η * z ≤ A
    · rw [min_eq_right h2]
      have hEq : η * z * z - (η * z) ^ 2 / (2 * η) = η * z ^ 2 / 2 := by
        field_simp [hη.ne']; ring
      rw [hEq]; positivity
    · push Not at h2
      rw [min_eq_left h2.le]
      have hEq : A * z - A ^ 2 / (2 * η) = A * (2 * (η * z) - A) / (2 * η) := by
        field_simp [hη.ne']
      rw [hEq]
      exact div_nonneg (mul_nonneg hA (by linarith)) (by positivity)

lemma smoothPot_quad_gap {A η z v : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (hv0 : 0 ≤ v) (hvA : v ≤ A) :
    v * z - v ^ 2 / (2 * η) ≤ smoothPot A η z - (v - smoothSlope A η z) ^ 2 / (2 * η) := by
  let u : ℝ := smoothSlope A η z
  have hid : (u * z - u ^ 2 / (2 * η) - (v - u) ^ 2 / (2 * η)) - (v * z - v ^ 2 / (2 * η)) =
      (u - v) * (z - u / η) := by
    field_simp [hη.ne']; ring
  suffices h : 0 ≤ (u - v) * (z - u / η) by
    change v * z - v ^ 2 / (2 * η) ≤ u * z - u ^ 2 / (2 * η) - (v - u) ^ 2 / (2 * η)
    linarith
  dsimp only [u, smoothSlope]
  by_cases h1 : η * z ≤ 0
  · rw [max_eq_left h1, min_eq_right hA, zero_div, sub_zero]
    have hz : z ≤ 0 := nonpos_of_mul_nonpos_right h1 hη
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hz
  · push Not at h1
    rw [max_eq_right h1.le]
    by_cases h2 : η * z ≤ A
    · rw [min_eq_right h2, mul_div_cancel_left₀ z hη.ne', sub_self, mul_zero]
    · push Not at h2
      rw [min_eq_left h2.le]
      have hz : A / η ≤ z := (div_le_iff₀ hη).mpr (by linarith)
      exact mul_nonneg (by linarith) (by linarith)

/-- Purely algebraic smooth potential increment bound via `RateChecks.delay_remainder`. -/
lemma smoothPot_add_le {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (z w : ℝ) :
    smoothPot A η (z + w) ≤ smoothPot A η z + smoothSlope A η z * w + η * w ^ 2 / 2 := by
  let u : ℝ := smoothSlope A η z
  let v : ℝ := smoothSlope A η (z + w)
  have hgap := smoothPot_quad_gap (z := z) (v := v) hA hη (smoothSlope_nonneg hA) smoothSlope_le
  have hrem := RateChecks.delay_remainder w (v - u) (one_div_pos.mpr hη)
  have hrem' : w * (v - u) - (v - u) ^ 2 / (2 * η) ≤ η * w ^ 2 / 2 := by
    have hL : w * (v - u) - 1 / η * (v - u) ^ 2 / 2 = w * (v - u) - (v - u) ^ 2 / (2 * η) := by
      field_simp [hη.ne']
    have hR : w ^ 2 / (2 * (1 / η)) = η * w ^ 2 / 2 := by
      field_simp [hη.ne']
    linarith
  have hexpand : smoothPot A η (z + w) = (v * z - v ^ 2 / (2 * η)) + v * w := by
    dsimp [smoothPot, v]; ring
  linarith

/-! ### 3. Finite Price Grid, Ceiling Rounding, and Uniform Grid Bounds -/

/-- Uniformly spaced finite price grid `0, A/K, ..., A` on `Fin (K + 1)`. -/
noncomputable def gridPrice (A : ℝ) (K : ℕ) (k : Fin (K + 1)) : ℝ :=
  (k.1 : ℝ) * A / (K : ℝ)

lemma gridPrice_nonneg {A : ℝ} (hA : 0 ≤ A) (K : ℕ) (k : Fin (K + 1)) :
    0 ≤ gridPrice A K k := by
  unfold gridPrice; positivity

lemma gridPrice_le {A : ℝ} (hA : 0 ≤ A) {K : ℕ} (hK : 0 < K) (k : Fin (K + 1)) :
    gridPrice A K k ≤ A := by
  unfold gridPrice
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [div_le_iff₀ hKR]
  have hk : (k.1 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ k.2)
  nlinarith

lemma gridPrice_last {A : ℝ} {K : ℕ} (hK : 0 < K) :
    gridPrice A K (Fin.last K) = A := by
  unfold gridPrice
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [hKR]

/-- Ceiling rounding from `[0, A]` onto `Fin (K + 1)`. -/
noncomputable def roundToGrid (A : ℝ) (K : ℕ) (u : ℝ) : Fin (K + 1) :=
  ⟨min K (Nat.ceil (u * (K : ℝ) / A)), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

lemma roundToGrid_eq_last {A : ℝ} (hA : 0 < A) (K : ℕ) :
    roundToGrid A K A = Fin.last K := by
  apply Fin.ext
  dsimp [roundToGrid]
  have hmul : A * (K : ℝ) / A = (K : ℝ) := by field_simp [hA.ne']
  rw [hmul, Nat.ceil_natCast, min_self]

lemma le_gridPrice_roundToGrid {A : ℝ} (hA : 0 < A) {K : ℕ} (hK : 0 < K)
    {u : ℝ} (huA : u ≤ A) :
    u ≤ gridPrice A K (roundToGrid A K u) := by
  unfold gridPrice roundToGrid
  dsimp only
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [le_div_iff₀ hKR]
  by_cases hle : Nat.ceil (u * (K : ℝ) / A) ≤ K
  · rw [min_eq_right hle]
    have hceil : u * (K : ℝ) / A ≤ (Nat.ceil (u * (K : ℝ) / A) : ℝ) := Nat.le_ceil _
    have := (div_le_iff₀ hA).mp hceil
    linarith
  · push Not at hle
    rw [min_eq_left hle.le]
    nlinarith

lemma gridPrice_roundToGrid_le {A lam : ℝ} (hA : 0 < A) {K : ℕ} (hK : 0 < K)
    (hstep : A / (K : ℝ) ≤ lam) {u : ℝ} (hu0 : 0 ≤ u) :
    gridPrice A K (roundToGrid A K u) ≤ u + lam := by
  unfold gridPrice roundToGrid
  dsimp only
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hnn : 0 ≤ u * (K : ℝ) / A := by positivity
  have hmin_le : ((min K (Nat.ceil (u * (K : ℝ) / A)) : ℕ) : ℝ) ≤ (Nat.ceil (u * (K : ℝ) / A) : ℝ) :=
    Nat.cast_le.mpr (Nat.min_le_right _ _)
  have hceil_lt : (Nat.ceil (u * (K : ℝ) / A) : ℝ) < u * (K : ℝ) / A + 1 :=
    Nat.ceil_lt_add_one hnn
  have h1 : ((min K (Nat.ceil (u * (K : ℝ) / A)) : ℕ) : ℝ) * A / (K : ℝ) ≤
      (u * (K : ℝ) / A + 1) * A / (K : ℝ) := by
    apply div_le_div_of_nonneg_right _ hKR.le
    exact mul_le_mul_of_nonneg_right (hmin_le.trans hceil_lt.le) hA.le
  have h2 : (u * (K : ℝ) / A + 1) * A / (K : ℝ) = u + A / (K : ℝ) := by
    field_simp [hA.ne', hKR.ne']
  linarith

/-- Single-step rounded price tradeoff (`Lemma R (1)`):
    `d_{ρ, x} + u (i_{ρ, x} - r) ≤ E_sp(W, r) + λ r` for `ρ = gridPrice (roundToGrid u)`. -/
lemma grid_step_tradeoff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {r A lam u : ℝ} (hr : R0 W < r) (hA : 0 < A) {K : ℕ} (hK : 0 < K)
    (hstep : A / (K : ℝ) ≤ lam) (hu0 : 0 ≤ u) (huA : u ≤ A) (x : X) :
    let ρ := gridPrice A K (roundToGrid A K u)
    auxD W ρ x + u * (auxI W ρ x - r) ≤ spherePackingReal W r + lam * r := by
  dsimp only
  set ρ := gridPrice A K (roundToGrid A K u)
  have hrpos : 0 < r := lt_of_le_of_lt (R0_nonneg W) hr
  have hρ_nn : 0 ≤ ρ := gridPrice_nonneg hA.le K _
  have hu_le : u ≤ ρ := le_gridPrice_roundToGrid hA hK huA
  have hρ_le : ρ ≤ u + lam := gridPrice_roundToGrid_le hA hK hstep hu0
  have hI_nn : 0 ≤ auxI W ρ x := auxI_nonneg W ρ x
  have h1 : u * auxI W ρ x ≤ ρ * auxI W ρ x := mul_le_mul_of_nonneg_right hu_le hI_nn
  have h2 : (ρ - u) * r ≤ lam * r := mul_le_mul_of_nonneg_right (by linarith) hrpos.le
  have h3 := aux_kl_tradeoff W hρ_nn x
  have h4 := le_spherePackingReal W hr.le hρ_nn
  linarith

/-- Uniform positive constant `L_G ≥ 1` bounding `auxD`, `auxI`, and both log-likelihood ratios
    over all grid indices `k : Fin (K + 1)`, inputs `x : X`, and positive auxiliary transitions. -/
noncomputable def gridBound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A : ℝ) (K : ℕ) : ℝ := by
  classical
  have : Nonempty Y := nonempty_Y_of_dmc W
  let f : Fin (K + 1) × X × Y → ℝ := fun p =>
    let ρ := gridPrice A K p.1
    let x := p.2.1
    let y := p.2.2
    let v := auxKernel W ρ x y
    max (max (auxD W ρ x) (auxI W ρ x))
      (max (if 0 < v then |Real.log (v / W.prob x y)| else 0)
           (if 0 < v then |Real.log (v / auxOut W ρ y)| else 0))
  exact 1 + Finset.univ.sup' Finset.univ_nonempty f

lemma one_le_gridBound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A : ℝ) (K : ℕ) : 1 ≤ gridBound W A K := by
  classical
  have : Nonempty Y := nonempty_Y_of_dmc W
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  unfold gridBound
  have hmem : ((0 : Fin (K + 1)), (x₀, y₀)) ∈ (Finset.univ : Finset (Fin (K + 1) × X × Y)) :=
    Finset.mem_univ _
  have h0 : 0 ≤ max (max (auxD W (gridPrice A K 0) x₀) (auxI W (gridPrice A K 0) x₀))
      (max (if 0 < auxKernel W (gridPrice A K 0) x₀ y₀ then
              |Real.log (auxKernel W (gridPrice A K 0) x₀ y₀ / W.prob x₀ y₀)| else 0)
           (if 0 < auxKernel W (gridPrice A K 0) x₀ y₀ then
              |Real.log (auxKernel W (gridPrice A K 0) x₀ y₀ / auxOut W (gridPrice A K 0) y₀)| else 0)) :=
    le_trans (auxD_nonneg W _ x₀) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hle := Finset.le_sup' (f := fun p : Fin (K + 1) × X × Y =>
    max (max (auxD W (gridPrice A K p.1) p.2.1) (auxI W (gridPrice A K p.1) p.2.1))
      (max (if 0 < auxKernel W (gridPrice A K p.1) p.2.1 p.2.2 then
              |Real.log (auxKernel W (gridPrice A K p.1) p.2.1 p.2.2 / W.prob p.2.1 p.2.2)| else 0)
           (if 0 < auxKernel W (gridPrice A K p.1) p.2.1 p.2.2 then
              |Real.log (auxKernel W (gridPrice A K p.1) p.2.1 p.2.2 / auxOut W (gridPrice A K p.1) p.2.2)| else 0)))
    hmem
  linarith

lemma gridBound_spec {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A : ℝ) (K : ℕ) (k : Fin (K + 1)) (x : X) (y : Y) :
    let ρ := gridPrice A K k
    let v := auxKernel W ρ x y
    auxD W ρ x ≤ gridBound W A K ∧
    auxI W ρ x ≤ gridBound W A K ∧
    (if 0 < v then |Real.log (v / W.prob x y)| else 0) ≤ gridBound W A K ∧
    (if 0 < v then |Real.log (v / auxOut W ρ y)| else 0) ≤ gridBound W A K := by
  classical
  have : Nonempty Y := nonempty_Y_of_dmc W
  dsimp only
  unfold gridBound
  have hsup := Finset.le_sup' (f := fun p : Fin (K + 1) × X × Y =>
    max (max (auxD W (gridPrice A K p.1) p.2.1) (auxI W (gridPrice A K p.1) p.2.1))
      (max (if 0 < auxKernel W (gridPrice A K p.1) p.2.1 p.2.2 then
              |Real.log (auxKernel W (gridPrice A K p.1) p.2.1 p.2.2 / W.prob p.2.1 p.2.2)| else 0)
           (if 0 < auxKernel W (gridPrice A K p.1) p.2.1 p.2.2 then
              |Real.log (auxKernel W (gridPrice A K p.1) p.2.1 p.2.2 / auxOut W (gridPrice A K p.1) p.2.2)| else 0)))
    (Finset.mem_univ (k, (x, y)))
  have h1 : auxD W (gridPrice A K k) x ≤ _ := (le_max_left _ _).trans ((le_max_left _ _).trans hsup)
  have h2 : auxI W (gridPrice A K k) x ≤ _ := (le_max_right _ _).trans ((le_max_left _ _).trans hsup)
  have h3 : (if 0 < auxKernel W (gridPrice A K k) x y then
      |Real.log (auxKernel W (gridPrice A K k) x y / W.prob x y)| else 0) ≤ _ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hsup)
  have h4 : (if 0 < auxKernel W (gridPrice A K k) x y then
      |Real.log (auxKernel W (gridPrice A K k) x y / auxOut W (gridPrice A K k) y)| else 0) ≤ _ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hsup)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 4. Blockwise Pricing State Machine & Deterministic Pathwise Bounds -/

/-- Causal state tracking cumulative predictable cost `D`, information `I`, and active grid index `k`. -/
structure PriceState (K : ℕ) where
  D : ℝ
  I : ℝ
  k : Fin (K + 1)

/-- Prefix of `y : Fin n → Y` of length `t ≤ n`. -/
def prefixAt {Y : Type*} {n : ℕ} (y : Fin n → Y) (t : ℕ) (ht : t ≤ n) : Fin t → Y :=
  fun u => y ⟨u.1, lt_of_lt_of_le u.2 ht⟩

/-- Causal blockwise pricing state after `t` steps (`0 ≤ t ≤ n`).
    The active grid index `k` is updated only when `t % b = 0`. -/
noncomputable def priceState {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) :
    (t : ℕ) → t ≤ n → (Fin t → Y) → PriceState K
  | 0, _, _ =>
    ⟨0, 0, roundToGrid A K (smoothSlope A η 0)⟩
  | t + 1, ht, pref =>
    let initPref : Fin t → Y := fun u => pref u.castSucc
    let prev := priceState W A η r K b n pol t (Nat.le_of_succ_le ht) initPref
    let x := pol ⟨t, ht⟩ initPref
    let ρ := gridPrice A K prev.k
    let D' := prev.D + auxD W ρ x
    let I' := prev.I + auxI W ρ x
    let k' :=
      if (t + 1) % b = 0 then
        roundToGrid A K (smoothSlope A η (I' - r * ((t + 1 : ℕ) : ℝ)))
      else prev.k
    ⟨D', I', k'⟩

/-- Grid index selected causally for step `s : Fin n` from prefix `pref : Fin s.1 → Y`. -/
noncomputable def stepGridIdx {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (s : Fin n) (pref : Fin s.1 → Y) : Fin (K + 1) :=
  (priceState W A η r K b n pol s.1 s.2.le pref).k

/-- Non-dependent evaluation of `priceState` along a full trajectory `y : Fin n → Y`. -/
noncomputable def stateAt {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) (t : ℕ) : PriceState K :=
  if ht : t ≤ n then priceState W A η r K b n pol t ht (prefixAt y t ht)
  else priceState W A η r K b n pol n le_rfl y

lemma stateAt_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) :
    stateAt W A η r K b n pol y 0 = ⟨0, 0, roundToGrid A K (smoothSlope A η 0)⟩ := by
  simp [stateAt, priceState]

lemma stateAt_n {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) :
    stateAt W A η r K b n pol y n = priceState W A η r K b n pol n le_rfl y := by
  simp only [stateAt, le_refl, ↓reduceDIte]
  rfl

lemma stateAt_k_eq_stepGridIdx {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) (s : Fin n) :
    (stateAt W A η r K b n pol y s.1).k =
      stepGridIdx W A η r K b n pol s (trajPref y s) := by
  simp only [stateAt, s.2.le, ↓reduceDIte]
  rfl

lemma stateAt_succ_D {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) {t : ℕ} (ht : t + 1 ≤ n) :
    (stateAt W A η r K b n pol y (t + 1)).D =
      (stateAt W A η r K b n pol y t).D +
        auxD W (gridPrice A K (stateAt W A η r K b n pol y t).k)
          (pol ⟨t, ht⟩ (trajPref y ⟨t, ht⟩)) := by
  simp only [stateAt, ht, Nat.le_of_succ_le ht, ↓reduceDIte]
  rfl

lemma stateAt_succ_I {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) {t : ℕ} (ht : t + 1 ≤ n) :
    (stateAt W A η r K b n pol y (t + 1)).I =
      (stateAt W A η r K b n pol y t).I +
        auxI W (gridPrice A K (stateAt W A η r K b n pol y t).k)
          (pol ⟨t, ht⟩ (trajPref y ⟨t, ht⟩)) := by
  simp only [stateAt, ht, Nat.le_of_succ_le ht, ↓reduceDIte]
  rfl

lemma stateAt_succ_k {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) {t : ℕ} (ht : t + 1 ≤ n) :
    (stateAt W A η r K b n pol y (t + 1)).k =
      if (t + 1) % b = 0 then
        roundToGrid A K (smoothSlope A η
          ((stateAt W A η r K b n pol y (t + 1)).I - r * ((t + 1 : ℕ) : ℝ)))
      else (stateAt W A η r K b n pol y t).k := by
  simp only [stateAt, ht, Nat.le_of_succ_le ht, ↓reduceDIte]
  rfl

lemma stateAt_D_eq_sum {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) :
    ∀ (t : ℕ) (ht : t ≤ n),
      (stateAt W A η r K b n pol y t).D =
        ∑ s : Fin t,
          auxD W (gridPrice A K
            (stepGridIdx W A η r K b n pol ⟨s.1, lt_of_lt_of_le s.2 ht⟩
              (trajPref y ⟨s.1, lt_of_lt_of_le s.2 ht⟩)))
            (pol ⟨s.1, lt_of_lt_of_le s.2 ht⟩ (trajPref y ⟨s.1, lt_of_lt_of_le s.2 ht⟩))
  | 0, _ => by simp [stateAt_zero]
  | t + 1, ht => by
    rw [Fin.sum_univ_castSucc, stateAt_succ_D W A η r K b n pol y ht,
      stateAt_D_eq_sum W A η r K b n pol y t (Nat.le_of_succ_le ht),
      stateAt_k_eq_stepGridIdx W A η r K b n pol y ⟨t, ht⟩]
    rfl

lemma stateAt_I_eq_sum {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) :
    ∀ (t : ℕ) (ht : t ≤ n),
      (stateAt W A η r K b n pol y t).I =
        ∑ s : Fin t,
          auxI W (gridPrice A K
            (stepGridIdx W A η r K b n pol ⟨s.1, lt_of_lt_of_le s.2 ht⟩
              (trajPref y ⟨s.1, lt_of_lt_of_le s.2 ht⟩)))
            (pol ⟨s.1, lt_of_lt_of_le s.2 ht⟩ (trajPref y ⟨s.1, lt_of_lt_of_le s.2 ht⟩))
  | 0, _ => by simp [stateAt_zero]
  | t + 1, ht => by
    rw [Fin.sum_univ_castSucc, stateAt_succ_I W A η r K b n pol y ht,
      stateAt_I_eq_sum W A η r K b n pol y t (Nat.le_of_succ_le ht),
      stateAt_k_eq_stepGridIdx W A η r K b n pol y ⟨t, ht⟩]
    rfl

lemma stateAt_k_at_block_start {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (y : Fin n → Y) (t : ℕ) (ht : t ≤ n) (hmod : t % b = 0) :
    (stateAt W A η r K b n pol y t).k =
      roundToGrid A K (smoothSlope A η ((stateAt W A η r K b n pol y t).I - r * (t : ℝ))) := by
  cases t with
  | zero => simp [stateAt_zero]
  | succ t' => rw [stateAt_succ_k W A η r K b n pol y ht]; simp [hmod]

lemma stateAt_k_const_of_no_boundary {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (y : Fin n → Y) (t₀ : ℕ) :
    ∀ (t : ℕ), t ≤ n → t₀ ≤ t →
      (∀ m : ℕ, t₀ < m → m ≤ t → m % b ≠ 0) →
      (stateAt W A η r K b n pol y t).k = (stateAt W A η r K b n pol y t₀).k
  | 0, _, hle, _ => by
    have ht0 : t₀ = 0 := Nat.eq_zero_of_le_zero hle
    subst ht0; rfl
  | t + 1, ht, hle, hno => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : t₀ ≤ t := Nat.le_of_lt_succ hlt
      have hmod : (t + 1) % b ≠ 0 := hno (t + 1) hlt le_rfl
      rw [stateAt_succ_k W A η r K b n pol y ht]
      simp only [hmod, ↓reduceIte]
      exact stateAt_k_const_of_no_boundary W A η r K b n pol y t₀ t (Nat.le_of_succ_le ht)
        hle' (fun m hm1 hm2 => hno m hm1 (Nat.le_succ_of_le hm2))

lemma stateAt_k_block_const {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (y : Fin n → Y) (j : ℕ) {s : ℕ} (hs : s ≤ n) (hlo : j * b ≤ s) (hhi : s < (j + 1) * b) :
    (stateAt W A η r K b n pol y s).k = (stateAt W A η r K b n pol y (j * b)).k := by
  refine stateAt_k_const_of_no_boundary W A η r K b n pol y (j * b) s hs hlo ?_
  intro m hm1 hm2
  have hm_lt : m - j * b < b := by
    have : (j + 1) * b = j * b + b := by ring
    omega
  have hm_pos : 0 < m - j * b := by omega
  have hm_eq : m = j * b + (m - j * b) := by omega
  rw [hm_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm_lt]
  omega

/-- Stepwise accumulation across a constant-price segment `[t₀, t₀ + d]`. -/
private lemma block_segment_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {r A lam η : ℝ} (hr : R0 W < r) (hA : 0 < A) {K b n : ℕ}
    (hK : 0 < K) (hstep : A / (K : ℝ) ≤ lam)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (y : Fin n → Y) (t₀ : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (huA : u ≤ A) :
    ∀ (d : ℕ), t₀ + d ≤ n →
      (∀ i < d, (stateAt W A η r K b n pol y (t₀ + i)).k = roundToGrid A K u) →
      let st0 := stateAt W A η r K b n pol y t₀
      let st1 := stateAt W A η r K b n pol y (t₀ + d)
      let z0 := st0.I - r * (t₀ : ℝ)
      let z1 := st1.I - r * ((t₀ + d : ℕ) : ℝ)
      (st1.D - st0.D) + u * (z1 - z0) ≤ (d : ℝ) * (spherePackingReal W r + lam * r) ∧
      |z1 - z0| ≤ (d : ℝ) * (gridBound W A K + r)
  | 0, _, _ => by
    simp only [sub_self, mul_zero, add_zero, Nat.cast_zero, zero_mul, abs_zero,
      le_refl, and_self]
  | d + 1, hd, hk => by
    have hd' : t₀ + d ≤ n := by omega
    have ih := block_segment_bounds W hr hA hK hstep pol y t₀ hu0 huA d hd'
      (fun i hi => hk i (Nat.lt_succ_of_lt hi))
    dsimp only at ih ⊢
    have hk_last : (stateAt W A η r K b n pol y (t₀ + d)).k = roundToGrid A K u :=
      hk d (Nat.lt_succ_self d)
    let st0 := stateAt W A η r K b n pol y t₀
    let st_d := stateAt W A η r K b n pol y (t₀ + d)
    let st_s := stateAt W A η r K b n pol y (t₀ + (d + 1))
    let x_d := pol ⟨t₀ + d, hd⟩ (trajPref y ⟨t₀ + d, hd⟩)
    let ρ := gridPrice A K (roundToGrid A K u)
    have hD_step : st_s.D = st_d.D + auxD W ρ x_d := by
      have h := stateAt_succ_D W A η r K b n pol y (t := t₀ + d) hd
      rw [hk_last] at h
      exact h
    have hI_step : st_s.I = st_d.I + auxI W ρ x_d := by
      have h := stateAt_succ_I W A η r K b n pol y (t := t₀ + d) hd
      rw [hk_last] at h
      exact h
    have htrade := grid_step_tradeoff W hr hA hK hstep hu0 huA x_d
    have hrpos : 0 < r := lt_of_le_of_lt (R0_nonneg W) hr
    have hI_nn : 0 ≤ auxI W ρ x_d := auxI_nonneg W ρ x_d
    have hI_le : auxI W ρ x_d ≤ gridBound W A K :=
      (gridBound_spec W A K (roundToGrid A K u) x_d (Classical.choice (nonempty_Y_of_dmc W))).2.1
    have habs_step : |auxI W ρ x_d - r| ≤ gridBound W A K + r := by
      rw [abs_le]
      constructor <;> linarith
    have hcast : ((t₀ + (d + 1) : ℕ) : ℝ) = ((t₀ + d : ℕ) : ℝ) + 1 := by push_cast; ring
    have hz_step : (st_s.I - r * ((t₀ + (d + 1) : ℕ) : ℝ)) -
        (st_d.I - r * ((t₀ + d : ℕ) : ℝ)) = auxI W ρ x_d - r := by
      rw [hI_step, hcast]; ring
    have hcast_d : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    constructor
    · have h1 : (st_s.D - st0.D) + u * ((st_s.I - r * ((t₀ + (d + 1) : ℕ) : ℝ)) -
          (st0.I - r * (t₀ : ℝ))) =
          ((st_d.D - st0.D) + u * ((st_d.I - r * ((t₀ + d : ℕ) : ℝ)) -
            (st0.I - r * (t₀ : ℝ)))) + (auxD W ρ x_d + u * (auxI W ρ x_d - r)) := by
        rw [hD_step]; linear_combination u * hz_step
      rw [h1, hcast_d]
      linarith [ih.1, htrade]
    · have htri : |(st_s.I - r * ((t₀ + (d + 1) : ℕ) : ℝ)) - (st0.I - r * (t₀ : ℝ))| ≤
          |(st_d.I - r * ((t₀ + d : ℕ) : ℝ)) - (st0.I - r * (t₀ : ℝ))| + |auxI W ρ x_d - r| := by
        have hsplit : (st_s.I - r * ((t₀ + (d + 1) : ℕ) : ℝ)) - (st0.I - r * (t₀ : ℝ)) =
            ((st_d.I - r * ((t₀ + d : ℕ) : ℝ)) - (st0.I - r * (t₀ : ℝ))) + (auxI W ρ x_d - r) := by
          linarith [hz_step]
        rw [hsplit]
        exact abs_add_le _ _
      rw [hcast_d]
      linarith [ih.2, habs_step]

/-- Along any segment where the price is fixed at the ceiling `A` (with `∀ x, auxI W A x ≤ r`),
    the drift `z = I - r t` is nonincreasing. -/
private lemma block_segment_z_noninc_at_A {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {r A η : ℝ} {K b n : ℕ} (hK : 0 < K)
    (hI_A : ∀ x : X, auxI W A x ≤ r)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (y : Fin n → Y) (t₀ : ℕ) :
    ∀ (d : ℕ), t₀ + d ≤ n →
      (∀ i < d, (stateAt W A η r K b n pol y (t₀ + i)).k = Fin.last K) →
      (stateAt W A η r K b n pol y (t₀ + d)).I - r * ((t₀ + d : ℕ) : ℝ) ≤
        (stateAt W A η r K b n pol y t₀).I - r * (t₀ : ℝ)
  | 0, _, _ => by simp
  | d + 1, hd, hk => by
    have hd' : t₀ + d ≤ n := by omega
    have ih := block_segment_z_noninc_at_A W hK hI_A pol y t₀ d hd'
      (fun i hi => hk i (Nat.lt_succ_of_lt hi))
    have hk_last : (stateAt W A η r K b n pol y (t₀ + d)).k = Fin.last K :=
      hk d (Nat.lt_succ_self d)
    let x_d := pol ⟨t₀ + d, hd⟩ (trajPref y ⟨t₀ + d, hd⟩)
    have hI_step : (stateAt W A η r K b n pol y (t₀ + (d + 1))).I =
        (stateAt W A η r K b n pol y (t₀ + d)).I + auxI W A x_d := by
      have h := stateAt_succ_I W A η r K b n pol y (t := t₀ + d) hd
      rw [hk_last, gridPrice_last hK] at h
      exact h
    have hcast : ((t₀ + (d + 1) : ℕ) : ℝ) = ((t₀ + d : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hI_step, hcast]
    linarith [ih, hI_A x_d]

/-- Deterministic pathwise upper bound on `D_t + P(z_t)` at block boundaries `t_j = min (j * b) n`. -/
lemma pathwise_D_pot_bound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {r A lam η : ℝ} (hr : R0 W < r) (hA : 0 < A) (hη : 0 < η)
    {K n : ℕ} (b : ℕ) (hK : 0 < K) (hstep : A / (K : ℝ) ≤ lam)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) :
    ∀ j : ℕ,
      let t := min (j * b) n
      let st := stateAt W A η r K b n pol y t
      st.D + smoothPot A η (st.I - r * (t : ℝ)) ≤
        (t : ℝ) * (spherePackingReal W r + lam * r) +
          (j : ℝ) * (η * ((b : ℝ) * (gridBound W A K + r)) ^ 2 / 2)
  | 0 => by
    simp only [Nat.zero_min, stateAt_zero, Nat.cast_zero, mul_zero, sub_zero,
      zero_mul, add_zero, zero_add]
    rw [smoothPot_zero hA.le]
  | j + 1 => by
    have ih := pathwise_D_pot_bound W hr hA hη b hK hstep pol y j
    dsimp only at ih ⊢
    set t₀ := min (j * b) n
    set t₁ := min ((j + 1) * b) n
    have hC_nn : 0 ≤ gridBound W A K + r := by
      have := one_le_gridBound W A K; have := R0_nonneg W; linarith
    have hquad_nn : 0 ≤ η * ((b : ℝ) * (gridBound W A K + r)) ^ 2 / 2 := by positivity
    by_cases hlt : j * b < n
    · have ht0_eq : t₀ = j * b := min_eq_left hlt.le
      have hle01 : t₀ ≤ t₁ := min_le_min_right n (Nat.mul_le_mul_right b (Nat.le_succ j))
      let d := t₁ - t₀
      have hd_eq : t₀ + d = t₁ := Nat.add_sub_cancel' hle01
      have hd_le_n : t₀ + d ≤ n := hd_eq.le.trans (min_le_right _ _)
      have hd_le_b : d ≤ b := by
        have h1 : t₁ ≤ (j + 1) * b := min_le_left _ _
        have h2 : (j + 1) * b = j * b + b := by ring
        omega
      let st0 := stateAt W A η r K b n pol y t₀
      let st1 := stateAt W A η r K b n pol y t₁
      let z0 := st0.I - r * (t₀ : ℝ)
      let z1 := st1.I - r * (t₁ : ℝ)
      let u := smoothSlope A η z0
      have hk_const : ∀ i < d, (stateAt W A η r K b n pol y (t₀ + i)).k = roundToGrid A K u := by
        intro i hi
        have hs_le : t₀ + i ≤ n := by omega
        have hlo : j * b ≤ t₀ + i := by omega
        have hhi : t₀ + i < (j + 1) * b := by
          have h2 : (j + 1) * b = j * b + b := by ring
          omega
        have h1 := stateAt_k_block_const W A η r K b n pol y j hs_le hlo hhi
        have h2 := stateAt_k_at_block_start W A η r K b n pol y (j * b) hlt.le
          (Nat.mul_mod_left j b)
        rw [h1, h2, ← ht0_eq]
      have hseg := block_segment_bounds W hr hA hK hstep pol y t₀
        (smoothSlope_nonneg hA.le) smoothSlope_le d hd_le_n hk_const
      dsimp only at hseg
      rw [hd_eq] at hseg
      have hpot := smoothPot_add_le hA.le hη z0 (z1 - z0)
      have hz_add : z0 + (z1 - z0) = z1 := by ring
      rw [hz_add] at hpot
      have hsq : (z1 - z0) ^ 2 ≤ ((b : ℝ) * (gridBound W A K + r)) ^ 2 := by
        rw [← sq_abs (z1 - z0)]
        have habs_le : |z1 - z0| ≤ (b : ℝ) * (gridBound W A K + r) :=
          hseg.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd_le_b) hC_nn)
        exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      have hquad_le : η * (z1 - z0) ^ 2 / 2 ≤ η * ((b : ℝ) * (gridBound W A K + r)) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hη.le) (by norm_num)
      have hcast_t : (t₁ : ℝ) = (t₀ : ℝ) + (d : ℝ) := by exact_mod_cast hd_eq.symm
      have hcast_j : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      change st1.D + smoothPot A η z1 ≤
        (t₁ : ℝ) * (spherePackingReal W r + lam * r) +
          ((j + 1 : ℕ) : ℝ) * (η * ((b : ℝ) * (gridBound W A K + r)) ^ 2 / 2)
      rw [hcast_t, hcast_j]
      change st0.D + smoothPot A η z0 ≤ _ at ih
      linarith [hseg.1, hpot, hquad_le, ih]
    · push Not at hlt
      have ht0_eq : t₀ = n := min_eq_right hlt
      have ht1_eq : t₁ = n := min_eq_right (le_trans hlt (Nat.mul_le_mul_right b (Nat.le_succ j)))
      have heq : t₁ = t₀ := ht1_eq.trans ht0_eq.symm
      have hcast_j : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [heq, hcast_j]
      linarith

/-- Deterministic pathwise upper bound on `z_t = I_t - r * t` at block boundaries `t_j = min (j * b) n`. -/
lemma pathwise_z_bound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {r A lam η : ℝ} (hr : R0 W < r) (hA : 0 < A) (hη : 0 < η)
    {K n : ℕ} (b : ℕ) (hK : 0 < K) (hstep : A / (K : ℝ) ≤ lam)
    (hI_A : ∀ x : X, auxI W A x ≤ r)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) :
    ∀ j : ℕ,
      let t := min (j * b) n
      (stateAt W A η r K b n pol y t).I - r * (t : ℝ) ≤
        A / η + (b : ℝ) * (gridBound W A K + r)
  | 0 => by
    simp only [Nat.zero_mul, Nat.zero_min, stateAt_zero, Nat.cast_zero, mul_zero, sub_zero]
    have h1 : 0 ≤ gridBound W A K + r := by
      have := one_le_gridBound W A K; have := R0_nonneg W; linarith
    positivity
  | j + 1 => by
    have ih := pathwise_z_bound W hr hA hη b hK hstep hI_A pol y j
    dsimp only at ih ⊢
    set t₀ := min (j * b) n
    set t₁ := min ((j + 1) * b) n
    by_cases hlt : j * b < n
    · have ht0_eq : t₀ = j * b := min_eq_left hlt.le
      have hle01 : t₀ ≤ t₁ := min_le_min_right n (Nat.mul_le_mul_right b (Nat.le_succ j))
      let d := t₁ - t₀
      have hd_eq : t₀ + d = t₁ := Nat.add_sub_cancel' hle01
      have hd_le_n : t₀ + d ≤ n := hd_eq.le.trans (min_le_right _ _)
      have hd_le_b : d ≤ b := by
        have h1 : t₁ ≤ (j + 1) * b := min_le_left _ _
        have h2 : (j + 1) * b = j * b + b := by ring
        omega
      let st0 := stateAt W A η r K b n pol y t₀
      let st1 := stateAt W A η r K b n pol y t₁
      let z0 := st0.I - r * (t₀ : ℝ)
      let z1 := st1.I - r * (t₁ : ℝ)
      let u := smoothSlope A η z0
      have hk_const : ∀ i < d, (stateAt W A η r K b n pol y (t₀ + i)).k = roundToGrid A K u := by
        intro i hi
        have hs_le : t₀ + i ≤ n := by omega
        have hlo : j * b ≤ t₀ + i := by omega
        have hhi : t₀ + i < (j + 1) * b := by
          have h2 : (j + 1) * b = j * b + b := by ring
          omega
        have h1 := stateAt_k_block_const W A η r K b n pol y j hs_le hlo hhi
        have h2 := stateAt_k_at_block_start W A η r K b n pol y (j * b) hlt.le
          (Nat.mul_mod_left j b)
        rw [h1, h2, ← ht0_eq]
      by_cases hge : A / η ≤ z0
      · have hu_eq : u = A := smoothSlope_eq_A_of_ge hη hge
        have hround : roundToGrid A K u = Fin.last K := by rw [hu_eq, roundToGrid_eq_last hA K]
        have hkA : ∀ i < d, (stateAt W A η r K b n pol y (t₀ + i)).k = Fin.last K := fun i hi => by
          rw [hk_const i hi, hround]
        have hdec := block_segment_z_noninc_at_A W hK hI_A pol y t₀ d hd_le_n hkA
        rw [hd_eq] at hdec
        exact hdec.trans ih
      · push Not at hge
        have hseg := block_segment_bounds W hr hA hK hstep pol y t₀
          (smoothSlope_nonneg hA.le) smoothSlope_le d hd_le_n hk_const
        dsimp only at hseg
        rw [hd_eq] at hseg
        have hC_nn : 0 ≤ gridBound W A K + r := by
          have := one_le_gridBound W A K; have := R0_nonneg W; linarith
        have hdb : (d : ℝ) * (gridBound W A K + r) ≤ (b : ℝ) * (gridBound W A K + r) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd_le_b) hC_nn
        have hle_abs : z1 - z0 ≤ |z1 - z0| := le_abs_self _
        linarith [hseg.2, hdb, hle_abs]
    · push Not at hlt
      have ht0_eq : t₀ = n := min_eq_right hlt
      have ht1_eq : t₁ = n := min_eq_right (le_trans hlt (Nat.mul_le_mul_right b (Nat.le_succ j)))
      have heq : t₁ = t₀ := ht1_eq.trans ht0_eq.symm
      rw [heq]
      exact ih

/-- Final deterministic pathwise bounds at `t = n` (using `N_B = n / b + 1` blocks). -/
theorem pathwise_D_I_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {r A lam η : ℝ} (hr : R0 W < r) (hA : 0 < A) (hη : 0 < η)
    {K b n : ℕ} (hK : 0 < K) (hb : 0 < b) (hstep : A / (K : ℝ) ≤ lam)
    (hI_A : ∀ x : X, auxI W A x ≤ r)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) :
    let NB := n / b + 1
    let st := stateAt W A η r K b n pol y n
    st.D ≤ (n : ℝ) * (spherePackingReal W r + lam * r) +
      (NB : ℝ) * (η * ((b : ℝ) * (gridBound W A K + r)) ^ 2 / 2) ∧
    st.I ≤ r * (n : ℝ) + A / η + (b : ℝ) * (gridBound W A K + r) := by
  dsimp only
  set NB := n / b + 1
  have hn_le : n ≤ NB * b := by
    have h := (Nat.lt_mul_div_succ n hb).le
    rw [mul_comm] at h
    exact h
  have hmin : min (NB * b) n = n := min_eq_right hn_le
  have hD := pathwise_D_pot_bound W hr hA hη b hK hstep pol y NB
  have hZ := pathwise_z_bound W hr hA hη b hK hstep hI_A pol y NB
  dsimp only at hD hZ
  rw [hmin] at hD hZ
  have hpot_nn : 0 ≤ smoothPot A η ((stateAt W A η r K b n pol y n).I - r * (n : ℝ)) :=
    smoothPot_nonneg hA.le hη
  exact ⟨by linarith, by linarith⟩

/-! ### 5. Common Reference Mixture `ℚ`, Martingale Concentration, and Change of Measure -/

/-- Common message-independent reference distribution `ℚ` on `Fin n → Y`:
    uniform average over all blockwise grid-price schedules `ks : Fin (n / b + 1) → Fin (K + 1)`. -/
noncomputable def commonRefProb {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A : ℝ) (K b n : ℕ) (y : Fin n → Y) : ℝ :=
  let NB := n / b + 1
  (((K + 1 : ℕ) : ℝ) ^ NB)⁻¹ *
    ∑ ks : Fin NB → Fin (K + 1),
      ∏ s : Fin n, auxOut W (gridPrice A K (ks ⟨s.1 / b, Nat.lt_succ_of_le (Nat.div_le_div_right s.2.le)⟩)) (y s)

lemma commonRefProb_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A : ℝ) (K b n : ℕ) (y : Fin n → Y) :
    0 ≤ commonRefProb W A K b n y := by
  unfold commonRefProb
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
  exact Finset.sum_nonneg fun ks _ => Finset.prod_nonneg fun s _ => (auxOut W _).nonneg _

lemma commonRefProb_sum_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A : ℝ) (K b n : ℕ) :
    ∑ y : Fin n → Y, commonRefProb W A K b n y = 1 := by
  unfold commonRefProb
  set NB := n / b + 1
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ ks : Fin NB → Fin (K + 1),
      ∑ y : Fin n → Y,
        ∏ s : Fin n, auxOut W (gridPrice A K (ks ⟨s.1 / b, Nat.lt_succ_of_le (Nat.div_le_div_right s.2.le)⟩)) (y s) = 1 := by
    intro ks
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun s _ => (auxOut W _).sum_eq_one
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) ^ NB := by positivity
  exact inv_mul_cancel₀ hpos.ne'

/-- Along any trajectory `y`, the actual causal block-constant price sequence is one term
    of the uniform mixture `commonRefProb`. -/
lemma commonRefProb_ge_actual {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ) (hb : 0 < b)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X) (y : Fin n → Y) :
    (((K + 1 : ℕ) : ℝ) ^ (n / b + 1))⁻¹ *
      (∏ s : Fin n, auxOut W (gridPrice A K (stepGridIdx W A η r K b n pol s (trajPref y s))) (y s)) ≤
      commonRefProb W A K b n y := by
  unfold commonRefProb
  set NB := n / b + 1
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by positivity))
  let ks₀ : Fin NB → Fin (K + 1) := fun j => (stateAt W A η r K b n pol y (j.1 * b)).k
  have hmatch :
      (∏ s : Fin n, auxOut W (gridPrice A K (stepGridIdx W A η r K b n pol s (trajPref y s))) (y s)) =
      ∏ s : Fin n, auxOut W (gridPrice A K (ks₀ ⟨s.1 / b, Nat.lt_succ_of_le (Nat.div_le_div_right s.2.le)⟩)) (y s) := by
    refine Finset.prod_congr rfl fun s _ => ?_
    have hlo : (s.1 / b) * b ≤ s.1 := by
      have := Nat.div_add_mod s.1 b
      rw [mul_comm]; omega
    have hhi : s.1 < (s.1 / b + 1) * b := by
      have := Nat.div_add_mod s.1 b
      have hmod := Nat.mod_lt s.1 hb
      have hmul : (s.1 / b + 1) * b = b * (s.1 / b) + b := by ring
      omega
    have hk_eq := stateAt_k_block_const W A η r K b n pol y (s.1 / b) s.2.le hlo hhi
    rw [← stateAt_k_eq_stepGridIdx W A η r K b n pol y s, hk_eq]
  rw [hmatch]
  exact Finset.single_le_sum
    (f := fun ks : Fin NB → Fin (K + 1) =>
      ∏ s : Fin n, auxOut W (gridPrice A K (ks ⟨s.1 / b, Nat.lt_succ_of_le (Nat.div_le_div_right s.2.le)⟩)) (y s))
    (fun ks _ => Finset.prod_nonneg fun s _ => (auxOut W _).nonneg _)
    (Finset.mem_univ ks₀)

/-- Auxiliary causal transition kernel induced by a policy `pol` and the blockwise pricing state. -/
noncomputable def auxStepProb {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (s : Fin n) (pref : Fin s.1 → Y) (a : Y) : ℝ :=
  auxKernel W (gridPrice A K (stepGridIdx W A η r K b n pol s pref)) (pol s pref) a

/-- Bounded martingale difference for `log(V/W) - d` (0 on zero-probability transitions). -/
noncomputable def martDiffD {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (s : Fin n) (pref : Fin s.1 → Y) (a : Y) : ℝ :=
  let ρ := gridPrice A K (stepGridIdx W A η r K b n pol s pref)
  let x := pol s pref
  let v := auxKernel W ρ x a
  (if 0 < v then Real.log (v / W.prob x a) else 0) - auxD W ρ x

/-- Bounded martingale difference for `log(V/Q) - i` (0 on zero-probability transitions). -/
noncomputable def martDiffI {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (s : Fin n) (pref : Fin s.1 → Y) (a : Y) : ℝ :=
  let ρ := gridPrice A K (stepGridIdx W A η r K b n pol s pref)
  let x := pol s pref
  let v := auxKernel W ρ x a
  (if 0 < v then Real.log (v / auxOut W ρ a) else 0) - auxI W ρ x

private lemma auxStepProb_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ) (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (s : Fin n) (pref : Fin s.1 → Y) (a : Y) :
    0 ≤ auxStepProb W A η r K b n pol s pref a :=
  (auxKernel W _ _).nonneg a

private lemma auxStepProb_sum_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ) (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (s : Fin n) (pref : Fin s.1 → Y) :
    ∑ a : Y, auxStepProb W A η r K b n pol s pref a = 1 :=
  (auxKernel W _ _).sum_eq_one

private lemma martDiffD_mean_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ) (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (s : Fin n) (pref : Fin s.1 → Y) :
    ∑ a : Y, auxStepProb W A η r K b n pol s pref a *
      martDiffD W A η r K b n pol s pref a = 0 := by
  let ρ := gridPrice A K (stepGridIdx W A η r K b n pol s pref)
  let x := pol s pref
  let V := auxKernel W ρ x
  have h1 : ∀ a : Y, V a * ((if 0 < V a then Real.log (V a / W.prob x a) else 0) - auxD W ρ x) =
      V a * Real.log (V a / W.prob x a) - V a * auxD W ρ x := by
    intro a
    rcases eq_or_lt_of_le (V.nonneg a) with h0 | hpos
    · simp [← h0]
    · simp [hpos, mul_sub]
  change ∑ a : Y, V a * ((if 0 < V a then Real.log (V a / W.prob x a) else 0) - auxD W ρ x) = 0
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, V.sum_eq_one, one_mul]
  exact sub_self _

private lemma martDiffI_mean_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ) (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (s : Fin n) (pref : Fin s.1 → Y) :
    ∑ a : Y, auxStepProb W A η r K b n pol s pref a *
      martDiffI W A η r K b n pol s pref a = 0 := by
  let ρ := gridPrice A K (stepGridIdx W A η r K b n pol s pref)
  let x := pol s pref
  let V := auxKernel W ρ x
  have h1 : ∀ a : Y, V a * ((if 0 < V a then Real.log (V a / auxOut W ρ a) else 0) - auxI W ρ x) =
      V a * Real.log (V a / auxOut W ρ a) - V a * auxI W ρ x := by
    intro a
    rcases eq_or_lt_of_le (V.nonneg a) with h0 | hpos
    · simp [← h0]
    · simp [hpos, mul_sub]
  change ∑ a : Y, V a * ((if 0 < V a then Real.log (V a / auxOut W ρ a) else 0) - auxI W ρ x) = 0
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, V.sum_eq_one, one_mul]
  exact sub_self _

private lemma martDiffD_abs_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ) (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (s : Fin n) (pref : Fin s.1 → Y) (a : Y) :
    |martDiffD W A η r K b n pol s pref a| ≤ 2 * gridBound W A K := by
  dsimp only [martDiffD]
  set k := stepGridIdx W A η r K b n pol s pref
  set ρ := gridPrice A K k
  set x := pol s pref
  have hsp := gridBound_spec W A K k x a
  dsimp only at hsp
  have hDnn := auxD_nonneg W ρ x
  have h1 : |(if 0 < auxKernel W ρ x a then Real.log (auxKernel W ρ x a / W.prob x a) else 0)| ≤
      gridBound W A K := by
    split_ifs with h
    · have hbd := hsp.2.2.1
      change (if 0 < auxKernel W ρ x a then |Real.log (auxKernel W ρ x a / W.prob x a)| else 0) ≤
        gridBound W A K at hbd
      simp only [h, ↓reduceIte] at hbd
      exact hbd
    · rw [abs_zero]; linarith [one_le_gridBound W A K]
  calc |(if 0 < auxKernel W ρ x a then Real.log (auxKernel W ρ x a / W.prob x a) else 0) - auxD W ρ x|
      ≤ |(if 0 < auxKernel W ρ x a then Real.log (auxKernel W ρ x a / W.prob x a) else 0)| +
          |auxD W ρ x| := abs_sub _ _
    _ = |(if 0 < auxKernel W ρ x a then Real.log (auxKernel W ρ x a / W.prob x a) else 0)| +
          auxD W ρ x := by rw [abs_of_nonneg hDnn]
    _ ≤ gridBound W A K + gridBound W A K := add_le_add h1 hsp.1
    _ = 2 * gridBound W A K := by ring

private lemma martDiffI_abs_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A η r : ℝ) (K b n : ℕ) (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (s : Fin n) (pref : Fin s.1 → Y) (a : Y) :
    |martDiffI W A η r K b n pol s pref a| ≤ 2 * gridBound W A K := by
  dsimp only [martDiffI]
  set k := stepGridIdx W A η r K b n pol s pref
  set ρ := gridPrice A K k
  set x := pol s pref
  have hsp := gridBound_spec W A K k x a
  dsimp only at hsp
  have hInn := auxI_nonneg W ρ x
  have h1 : |(if 0 < auxKernel W ρ x a then Real.log (auxKernel W ρ x a / auxOut W ρ a) else 0)| ≤
      gridBound W A K := by
    split_ifs with h
    · have hbd := hsp.2.2.2
      change (if 0 < auxKernel W ρ x a then |Real.log (auxKernel W ρ x a / auxOut W ρ a)| else 0) ≤
        gridBound W A K at hbd
      simp only [h, ↓reduceIte] at hbd
      exact hbd
    · rw [abs_zero]; linarith [one_le_gridBound W A K]
  calc |(if 0 < auxKernel W ρ x a then Real.log (auxKernel W ρ x a / auxOut W ρ a) else 0) - auxI W ρ x|
      ≤ |(if 0 < auxKernel W ρ x a then Real.log (auxKernel W ρ x a / auxOut W ρ a) else 0)| +
          |auxI W ρ x| := abs_sub _ _
    _ = |(if 0 < auxKernel W ρ x a then Real.log (auxKernel W ρ x a / auxOut W ρ a) else 0)| +
          auxI W ρ x := by rw [abs_of_nonneg hInn]
    _ ≤ gridBound W A K + gridBound W A K := add_le_add h1 hsp.2.1
    _ = 2 * gridBound W A K := by ring

/-- Core fixed-grid weighted-prior finite-blocklength converse inequality. -/
private lemma fixed_grid_weighted_lower_bound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {r R A lam η Δ : ℝ} (hr : R0 W < r) (hA : 0 < A) (hη : 0 < η) (hΔ : 0 < Δ)
    {K b n M : ℕ} (hK : 0 < K) (hb : 0 < b) (hstep : A / (K : ℝ) ≤ lam)
    (hI_A : ∀ x : X, auxI W A x ≤ r)
    (C : FeedbackCode X Y n M) (w : Simplex (Fin M))
    (hw : ∀ m : Fin M, w m ≤ Real.exp (-(n : ℝ) * R)) :
    let NB := n / b + 1
    let LG := gridBound W A K
    let CG := LG + r
    let errD := (NB : ℝ) * (η * ((b : ℝ) * CG) ^ 2 / 2) + Δ
    let errI := A / η + (b : ℝ) * CG + (NB : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) + Δ
    (1 - 2 * ((n : ℝ) * (2 * LG) ^ 2 / Δ ^ 2) -
        Real.exp ((n : ℝ) * (r - R) + errI)) *
      Real.exp (-((n : ℝ) * (spherePackingReal W r + lam * r) + errD)) ≤
      ∑ m : Fin M, w m * condErr W C m := by
  classical
  dsimp only
  set NB := n / b + 1
  set LG := gridBound W A K
  set CG := LG + r
  set errD := (NB : ℝ) * (η * ((b : ℝ) * CG) ^ 2 / 2) + Δ
  set errI := A / η + (b : ℝ) * CG + (NB : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) + Δ
  set E_bar := (n : ℝ) * (spherePackingReal W r + lam * r) + errD
  set I_bar := r * (n : ℝ) + errI
  let pol : Fin M → (s : Fin n) → (Fin s.1 → Y) → X := fun m s pref => C.enc.encode s m pref
  let V : Fin M → (Fin n → Y) → ℝ := fun m y =>
    causalProb (auxStepProb W A η r K b n (pol m)) y
  let Qref : (Fin n → Y) → ℝ := commonRefProb W A K b n
  let Good : Fin M → (Fin n → Y) → Prop := fun m y =>
    0 < V m y ∧
    |∑ s : Fin n, martDiffD W A η r K b n (pol m) s (trajPref y s) (y s)| < Δ ∧
    |∑ s : Fin n, martDiffI W A η r K b n (pol m) s (trajPref y s) (y s)| < Δ
  have hLG_nn : 0 ≤ 2 * LG := by linarith [one_le_gridBound W A K]
  -- Step 1: Under `V m`, the good set has mass at least `1 - 2 * (n * (2 LG)^2 / Δ^2)`.
  have hGood_mass : ∀ m : Fin M,
      1 - 2 * ((n : ℝ) * (2 * LG) ^ 2 / Δ ^ 2) ≤
        ∑ y : Fin n → Y, if Good m y then V m y else 0 := by
    intro m
    have hVsum : ∑ y : Fin n → Y, V m y = 1 :=
      causalProb_sum_one n (auxStepProb W A η r K b n (pol m))
        (auxStepProb_sum_one W A η r K b n (pol m))
    have hchebD := causal_chebyshev (auxStepProb W A η r K b n (pol m))
      (auxStepProb_nonneg W A η r K b n (pol m))
      (auxStepProb_sum_one W A η r K b n (pol m))
      (martDiffD W A η r K b n (pol m))
      (martDiffD_mean_zero W A η r K b n (pol m))
      hLG_nn hΔ (martDiffD_abs_le W A η r K b n (pol m))
    have hchebI := causal_chebyshev (auxStepProb W A η r K b n (pol m))
      (auxStepProb_nonneg W A η r K b n (pol m))
      (auxStepProb_sum_one W A η r K b n (pol m))
      (martDiffI W A η r K b n (pol m))
      (martDiffI_mean_zero W A η r K b n (pol m))
      hLG_nn hΔ (martDiffI_abs_le W A η r K b n (pol m))
    have hpt : ∀ y : Fin n → Y,
        V m y ≤ (if Good m y then V m y else 0) +
          (if Δ ≤ |∑ s : Fin n, martDiffD W A η r K b n (pol m) s (trajPref y s) (y s)| then V m y else 0) +
          (if Δ ≤ |∑ s : Fin n, martDiffI W A η r K b n (pol m) s (trajPref y s) (y s)| then V m y else 0) := by
      intro y
      have hVnn : 0 ≤ V m y := causalProb_nonneg (auxStepProb_nonneg W A η r K b n (pol m)) y
      rcases eq_or_lt_of_le hVnn with hV0 | hVpos
      · have h1 : 0 ≤ if Good m y then V m y else 0 := by split_ifs <;> linarith
        have h2 : 0 ≤ if Δ ≤ |∑ s : Fin n, martDiffD W A η r K b n (pol m) s (trajPref y s) (y s)| then V m y else 0 := by
          split_ifs <;> linarith
        have h3 : 0 ≤ if Δ ≤ |∑ s : Fin n, martDiffI W A η r K b n (pol m) s (trajPref y s) (y s)| then V m y else 0 := by
          split_ifs <;> linarith
        linarith
      · by_cases hD : Δ ≤ |∑ s : Fin n, martDiffD W A η r K b n (pol m) s (trajPref y s) (y s)|
        · simp only [hD, ↓reduceIte]
          have h1 : 0 ≤ if Good m y then V m y else 0 := by split_ifs <;> linarith
          have h2 : 0 ≤ if Δ ≤ |∑ s : Fin n, martDiffI W A η r K b n (pol m) s (trajPref y s) (y s)| then V m y else 0 := by
            split_ifs <;> linarith
          linarith
        · by_cases hI : Δ ≤ |∑ s : Fin n, martDiffI W A η r K b n (pol m) s (trajPref y s) (y s)|
          · simp only [hI, ↓reduceIte]
            have h1 : 0 ≤ if Good m y then V m y else 0 := by split_ifs <;> linarith
            have h2 : 0 ≤ if Δ ≤ |∑ s : Fin n, martDiffD W A η r K b n (pol m) s (trajPref y s) (y s)| then V m y else 0 := by
              simp only [hD, ↓reduceIte]; exact le_rfl
            linarith
          · have hG : Good m y := ⟨hVpos, lt_of_not_ge hD, lt_of_not_ge hI⟩
            simp only [hG, hD, hI, ↓reduceIte]; linarith
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hpt y)
    simp_rw [Finset.sum_add_distrib] at hsum_le
    rw [hVsum] at hsum_le
    linarith [hchebD, hchebI]
  -- Step 2: Pointwise likelihood-ratio inequalities on `Good m y`.
  have hGood_bounds : ∀ (m : Fin M) (y : Fin n → Y), Good m y →
      V m y * Real.exp (-E_bar) ≤ pathProb W C.enc m y ∧
      V m y ≤ Qref y * Real.exp I_bar := by
    intro m y ⟨hVpos, hDlt, hIlt⟩
    have hstep_pos : ∀ s : Fin n, 0 < auxStepProb W A η r K b n (pol m) s (trajPref y s) (y s) := by
      intro s
      rcases eq_or_lt_of_le (auxStepProb_nonneg W A η r K b n (pol m) s (trajPref y s) (y s)) with h0 | hp
      · exfalso
        have hV0 : V m y = 0 := Finset.prod_eq_zero (Finset.mem_univ s) h0.symm
        linarith
      · exact hp
    have hW_step_pos : ∀ s : Fin n, 0 < W.prob (pol m s (trajPref y s)) (y s) := fun s =>
      (auxKernel_pos_implies W _ _ (hstep_pos s)).1
    have hQ_step_pos : ∀ s : Fin n,
        0 < auxOut W (gridPrice A K (stepGridIdx W A η r K b n (pol m) s (trajPref y s))) (y s) :=
      fun s => (auxKernel_pos_implies W _ _ (hstep_pos s)).2
    have hW_pos : 0 < pathProb W C.enc m y := Finset.prod_pos fun s _ => hW_step_pos s
    have hQprod_pos : 0 < ∏ s : Fin n,
        auxOut W (gridPrice A K (stepGridIdx W A η r K b n (pol m) s (trajPref y s))) (y s) :=
      Finset.prod_pos fun s _ => hQ_step_pos s
    have hpath := pathwise_D_I_bounds W hr hA hη hK hb hstep hI_A (pol m) y
    have hDsum := stateAt_D_eq_sum W A η r K b n (pol m) y n le_rfl
    have hIsum := stateAt_I_eq_sum W A η r K b n (pol m) y n le_rfl
    constructor
    · -- Cost change-of-measure
      have hlog_eq : ∑ s : Fin n, martDiffD W A η r K b n (pol m) s (trajPref y s) (y s) =
          Real.log (V m y / pathProb W C.enc m y) -
            (stateAt W A η r K b n (pol m) y n).D := by
        dsimp only [martDiffD]
        rw [Finset.sum_sub_distrib, ← hDsum]
        congr 1
        have hif : ∀ s : Fin n,
            (if 0 < auxKernel W (gridPrice A K (stepGridIdx W A η r K b n (pol m) s (trajPref y s)))
                (pol m s (trajPref y s)) (y s) then
              Real.log (auxKernel W (gridPrice A K (stepGridIdx W A η r K b n (pol m) s (trajPref y s)))
                (pol m s (trajPref y s)) (y s) / W.prob (pol m s (trajPref y s)) (y s)) else 0) =
            Real.log (auxStepProb W A η r K b n (pol m) s (trajPref y s) (y s) /
              W.prob (pol m s (trajPref y s)) (y s)) := fun s => by
          change (if 0 < auxStepProb W A η r K b n (pol m) s (trajPref y s) (y s) then
            Real.log (auxStepProb W A η r K b n (pol m) s (trajPref y s) (y s) /
              W.prob (pol m s (trajPref y s)) (y s)) else 0) = _
          simp only [hstep_pos s, ↓reduceIte]
        simp_rw [hif]
        rw [← Real.log_prod (fun s _ => (div_pos (hstep_pos s) (hW_step_pos s)).ne'),
          Finset.prod_div_distrib]
        rfl
      have hlog_le : Real.log (V m y / pathProb W C.enc m y) ≤ E_bar := by
        have hle1 : ∑ s : Fin n, martDiffD W A η r K b n (pol m) s (trajPref y s) (y s) ≤ Δ :=
          (le_abs_self _).trans hDlt.le
        rw [hlog_eq] at hle1
        dsimp only [E_bar, errD, CG, LG, NB]
        linarith [hpath.1]
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (div_pos hVpos hW_pos), div_le_iff₀ hW_pos] at hexp
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-E_bar)).le
      have hcancel : pathProb W C.enc m y * Real.exp E_bar * Real.exp (-E_bar) =
          pathProb W C.enc m y := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith
    · -- Information bound against common reference `Qref`
      set Qprod := ∏ s : Fin n,
        auxOut W (gridPrice A K (stepGridIdx W A η r K b n (pol m) s (trajPref y s))) (y s)
      have hlog_eq : ∑ s : Fin n, martDiffI W A η r K b n (pol m) s (trajPref y s) (y s) =
          Real.log (V m y / Qprod) -
            (stateAt W A η r K b n (pol m) y n).I := by
        dsimp only [martDiffI]
        rw [Finset.sum_sub_distrib, ← hIsum]
        congr 1
        have hif : ∀ s : Fin n,
            (if 0 < auxKernel W (gridPrice A K (stepGridIdx W A η r K b n (pol m) s (trajPref y s)))
                (pol m s (trajPref y s)) (y s) then
              Real.log (auxKernel W (gridPrice A K (stepGridIdx W A η r K b n (pol m) s (trajPref y s)))
                (pol m s (trajPref y s)) (y s) /
                auxOut W (gridPrice A K (stepGridIdx W A η r K b n (pol m) s (trajPref y s))) (y s))
              else 0) =
            Real.log (auxStepProb W A η r K b n (pol m) s (trajPref y s) (y s) /
              auxOut W (gridPrice A K (stepGridIdx W A η r K b n (pol m) s (trajPref y s))) (y s)) :=
          fun s => by
            change (if 0 < auxStepProb W A η r K b n (pol m) s (trajPref y s) (y s) then
              Real.log (auxStepProb W A η r K b n (pol m) s (trajPref y s) (y s) /
                auxOut W (gridPrice A K (stepGridIdx W A η r K b n (pol m) s (trajPref y s))) (y s))
              else 0) = _
            simp only [hstep_pos s, ↓reduceIte]
        simp_rw [hif]
        rw [← Real.log_prod (fun s _ => (div_pos (hstep_pos s) (hQ_step_pos s)).ne'),
          Finset.prod_div_distrib]
        rfl
      have hQge := commonRefProb_ge_actual W A η r K b n hb (pol m) y
      have hKpow_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) ^ NB := by positivity
      have hQref_pos : 0 < Qref y :=
        lt_of_lt_of_le (mul_pos (inv_pos.mpr hKpow_pos) hQprod_pos) hQge
      have hdiv_le : V m y / Qref y ≤ ((K + 1 : ℕ) : ℝ) ^ NB * (V m y / Qprod) := by
        rw [div_le_iff₀ hQref_pos]
        have h1 : V m y = (((K + 1 : ℕ) : ℝ) ^ NB * (V m y / Qprod)) *
            ((((K + 1 : ℕ) : ℝ) ^ NB)⁻¹ * Qprod) := by
          field_simp [hKpow_pos.ne', hQprod_pos.ne']
        calc V m y = (((K + 1 : ℕ) : ℝ) ^ NB * (V m y / Qprod)) *
              ((((K + 1 : ℕ) : ℝ) ^ NB)⁻¹ * Qprod) := h1
          _ ≤ (((K + 1 : ℕ) : ℝ) ^ NB * (V m y / Qprod)) * Qref y :=
              mul_le_mul_of_nonneg_left hQge (by positivity)
      have hlog_ref : Real.log (V m y / Qref y) ≤ I_bar := by
        have hle1 : ∑ s : Fin n, martDiffI W A η r K b n (pol m) s (trajPref y s) (y s) ≤ Δ :=
          (le_abs_self _).trans hIlt.le
        rw [hlog_eq] at hle1
        have hlog1 := Real.log_le_log (div_pos hVpos hQref_pos) hdiv_le
        rw [Real.log_mul hKpow_pos.ne' (div_pos hVpos hQprod_pos).ne', Real.log_pow] at hlog1
        dsimp only [I_bar, errI, CG, LG, NB]
        linarith [hpath.2]
      have hexp := Real.exp_le_exp.mpr hlog_ref
      rw [Real.exp_log (div_pos hVpos hQref_pos), div_le_iff₀ hQref_pos] at hexp
      linarith
  -- Step 3: Upper bound the correctly decoded good mass via `commonRefProb`.
  have hcorr_ub :
      (∑ m : Fin M, w m * ∑ y : Fin n → Y, if Good m y ∧ C.dec y = m then V m y else 0) ≤
        Real.exp ((n : ℝ) * (r - R) + errI) := by
    have hstep1 : ∀ m : Fin M,
        w m * (∑ y : Fin n → Y, if Good m y ∧ C.dec y = m then V m y else 0) ≤
          Real.exp (-(n : ℝ) * R) *
            ∑ y : Fin n → Y, if C.dec y = m then Qref y * Real.exp I_bar else 0 := by
      intro m
      have hsum_le : (∑ y : Fin n → Y, if Good m y ∧ C.dec y = m then V m y else 0) ≤
          ∑ y : Fin n → Y, if C.dec y = m then Qref y * Real.exp I_bar else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hdec : C.dec y = m
        · simp only [hdec, and_true, ↓reduceIte]
          split_ifs with hG
          · exact (hGood_bounds m y hG).2
          · exact mul_nonneg (commonRefProb_nonneg W A K b n y) (Real.exp_pos _).le
        · simp [hdec]
      have hnn1 : 0 ≤ ∑ y : Fin n → Y, if Good m y ∧ C.dec y = m then V m y else 0 :=
        Finset.sum_nonneg fun y _ => by
          split_ifs
          · exact causalProb_nonneg (auxStepProb_nonneg W A η r K b n (pol m)) y
          · exact le_rfl
      exact (mul_le_mul_of_nonneg_left hsum_le (w.nonneg m)).trans
        (mul_le_mul_of_nonneg_right (hw m) (le_trans hnn1 hsum_le))
    calc (∑ m : Fin M, w m * ∑ y : Fin n → Y, if Good m y ∧ C.dec y = m then V m y else 0)
        ≤ ∑ m : Fin M, Real.exp (-(n : ℝ) * R) *
            ∑ y : Fin n → Y, if C.dec y = m then Qref y * Real.exp I_bar else 0 :=
          Finset.sum_le_sum fun m _ => hstep1 m
      _ = Real.exp (-(n : ℝ) * R) *
            ∑ y : Fin n → Y, ∑ m : Fin M, if C.dec y = m then Qref y * Real.exp I_bar else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = Real.exp (-(n : ℝ) * R) * ∑ y : Fin n → Y, (Qref y * Real.exp I_bar) := by
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          simp
      _ = Real.exp (-(n : ℝ) * R) * Real.exp I_bar := by
          rw [← Finset.sum_mul, commonRefProb_sum_one W A K b n, one_mul]
      _ = Real.exp ((n : ℝ) * (r - R) + errI) := by
          rw [← Real.exp_add]
          congr 1; dsimp only [I_bar]; ring
  -- Step 4: Combine good-mass lower bound, correct-mass upper bound, and cost change of measure.
  have hgood_avg :
      1 - 2 * ((n : ℝ) * (2 * LG) ^ 2 / Δ ^ 2) ≤
        ∑ m : Fin M, w m * ∑ y : Fin n → Y, if Good m y then V m y else 0 := by
    calc 1 - 2 * ((n : ℝ) * (2 * LG) ^ 2 / Δ ^ 2)
        = ∑ m : Fin M, w m * (1 - 2 * ((n : ℝ) * (2 * LG) ^ 2 / Δ ^ 2)) := by
          rw [← Finset.sum_mul, w.sum_eq_one, one_mul]
      _ ≤ ∑ m : Fin M, w m * ∑ y : Fin n → Y, if Good m y then V m y else 0 :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hGood_mass m) (w.nonneg m)
  have hsplit : ∀ m : Fin M,
      (∑ y : Fin n → Y, if Good m y then V m y else 0) =
        (∑ y : Fin n → Y, if Good m y ∧ C.dec y = m then V m y else 0) +
        (∑ y : Fin n → Y, if Good m y ∧ C.dec y ≠ m then V m y else 0) := by
    intro m
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hG : Good m y <;> by_cases hD : C.dec y = m <;> simp [hG, hD]
  have herr_V_lb :
      1 - 2 * ((n : ℝ) * (2 * LG) ^ 2 / Δ ^ 2) - Real.exp ((n : ℝ) * (r - R) + errI) ≤
        ∑ m : Fin M, w m * ∑ y : Fin n → Y, if Good m y ∧ C.dec y ≠ m then V m y else 0 := by
    have hsum_split :
        (∑ m : Fin M, w m * ∑ y : Fin n → Y, if Good m y then V m y else 0) =
        (∑ m : Fin M, w m * ∑ y : Fin n → Y, if Good m y ∧ C.dec y = m then V m y else 0) +
        (∑ m : Fin M, w m * ∑ y : Fin n → Y, if Good m y ∧ C.dec y ≠ m then V m y else 0) := by
      simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    linarith
  have hchange :
      (∑ m : Fin M, w m * ∑ y : Fin n → Y, if Good m y ∧ C.dec y ≠ m then V m y else 0) *
          Real.exp (-E_bar) ≤
        ∑ m : Fin M, w m * condErr W C m := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (w.nonneg m)
    rw [Finset.sum_mul]
    unfold condErr
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hD : C.dec y = m
    · simp [hD]
    · simp only [hD, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
      split_ifs with hG
      · exact (hGood_bounds m y hG).1
      · rw [zero_mul]; exact pathProb_nonneg W C.enc m y
  exact (mul_le_mul_of_nonneg_right herr_V_lb (Real.exp_pos (-E_bar)).le).trans hchange

/-! ### 6. Main Finite-Blocklength and Asymptotic Converse Theorems (Lemma R Part 2) -/

/-- **Weighted-prior finite-blocklength converse (Lemma R Part 2)**:
    For ANY finite DMC `W`, rate `R > R0 W`, and `ε > 0`, there exists `N₀` such that for all
    `n ≥ N₀`, all `M`, all codes `C : FeedbackCode X Y n M`, and all priors `w : Simplex (Fin M)`
    with `∀ m, w m ≤ exp (-n * R)`:
    `exp (-n * (E_sp(W, R) + ε)) ≤ ∑ m, w m * condErr W C m`. -/
theorem converse_R_weighted_finite {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R ε : ℝ} (hR : R0 W < R) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (M : ℕ) (C : FeedbackCode X Y n M) (w : Simplex (Fin M)),
      (∀ m : Fin M, w m ≤ Real.exp (-(n : ℝ) * R)) →
      Real.exp (-(n : ℝ) * (spherePackingReal W R + ε)) ≤ ∑ m : Fin M, w m * condErr W C m := by
  -- 1. Choose `r ∈ (R0 W, R)` with `E_sp(W, r) ≤ E_sp(W, R) + ε / 3` by continuity on `(R0, ∞)`.
  have hcontAt : ContinuousAt (spherePackingReal W) R :=
    (spherePackingReal_continuousOn_Ioi W).continuousAt (isOpen_Ioi.mem_nhds hR)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcontAt (ε / 3) (by positivity)
  let r : ℝ := max ((R0 W + R) / 2) (R - δ / 2)
  have hR0_r : R0 W < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_R : r < R := max_lt (by linarith) (by linarith)
  have hr_pos : 0 < r := lt_of_le_of_lt (R0_nonneg W) hR0_r
  have hgap : 0 < R - r := sub_pos.mpr hr_R
  have hdist : dist r R < δ := by
    rw [Real.dist_eq, abs_lt]
    have h1 : R - δ / 2 ≤ r := le_max_right _ _
    constructor <;> linarith
  have hEr : spherePackingReal W r ≤ spherePackingReal W R + ε / 3 := by
    have h1 := hδ hdist
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  -- 2. Choose `A ≥ 1` with `gallagerG W A / A < r`, hence `∀ x, auxI W A x ≤ r`.
  have hA_ev : ∀ᶠ ρ : ℝ in atTop, 1 ≤ ρ ∧ gallagerG W ρ / ρ < r :=
    (eventually_ge_atTop (1 : ℝ)).and
      ((gallagerG_div_tendsto_R0 W).eventually (isOpen_Iio.mem_nhds hR0_r))
  obtain ⟨A, hA1, hGA⟩ := hA_ev.exists
  have hA_pos : 0 < A := by linarith
  have hI_A : ∀ x : X, auxI W A x ≤ r := by
    intro x
    have h1 := aux_kl_tradeoff W hA_pos.le x
    have h2 := auxD_nonneg W A x
    have h3 : gallagerG W A < r * A := (div_lt_iff₀ hA_pos).mp hGA
    have h4 : A * auxI W A x ≤ r * A := by linarith
    have h5 : A * auxI W A x ≤ A * r := by linarith
    exact le_of_mul_le_mul_left h5 hA_pos
  -- 3. Fix price grid spacing `λ = (ε / 3) / r` and grid count `K`.
  let lam : ℝ := (ε / 3) / r
  have hlam_pos : 0 < lam := div_pos (by positivity) hr_pos
  have hlam_r : lam * r = ε / 3 := div_mul_cancel₀ (ε / 3) hr_pos.ne'
  let K : ℕ := max 1 (Nat.ceil (A / lam))
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hK_step : A / (K : ℝ) ≤ lam := by
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    rw [div_le_iff₀ hKR]
    have h1 : A / lam ≤ (K : ℝ) :=
      (Nat.le_ceil (A / lam)).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 := (div_le_iff₀ hlam_pos).mp h1
    linarith
  -- 4. Explicit threshold `N₀` using `q = √(√n)` (`q^4 = n`).
  let LG : ℝ := gridBound W A K
  let CG : ℝ := LG + r
  have hLG1 : 1 ≤ LG := one_le_gridBound W A K
  have hCG_pos : 0 < CG := by linarith
  have hlogK_nn : 0 ≤ Real.log ((K + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 K)
  let CI : ℝ := A + 2 * CG + 2 * Real.log ((K + 1 : ℕ) : ℝ) + 1
  have hCI_pos : 0 < CI := by positivity
  let CD : ℝ := Real.log 2 + 4 * CG ^ 2 + 1
  have hCD_pos : 0 < CD := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  let Mq : ℝ := max 1 (max (2 * CI / (R - r))
    (max (32 * LG ^ 2) (max (2 * Real.log 4 / (R - r)) (3 * CD / ε))))
  have hMq1 : 1 ≤ Mq := le_max_left _ _
  refine ⟨Nat.ceil (Mq ^ 4) + 1, fun n hn M C w hw => ?_⟩
  have hn_ge : Mq ^ 4 ≤ (n : ℝ) :=
    (Nat.le_ceil (Mq ^ 4)).trans (by exact_mod_cast Nat.le_of_succ_le hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
  let s : ℝ := Real.sqrt (n : ℝ)
  let q : ℝ := Real.sqrt s
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = s := Real.sq_sqrt hs_nn
  have hq4 : q ^ 4 = (n : ℝ) := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [hq2]
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hMq_le_q : Mq ≤ q := by
    have hpow : Mq ^ 4 ≤ q ^ 4 := by rw [hq4]; exact hn_ge
    exact le_of_pow_le_pow_left₀ (by norm_num) hq_nn hpow
  have hq1 : 1 ≤ q := hMq1.trans hMq_le_q
  have hq_pos : 0 < q := by linarith only [hq1]
  have hq12 : q ≤ q ^ 2 := by nlinarith only [hq1]
  have hq23 : q ^ 2 ≤ q ^ 3 := by nlinarith only [hq1, hq12]
  have hq34 : q ^ 3 ≤ q ^ 4 := by nlinarith only [hq1, hq23]
  have hq3_ge1 : 1 ≤ q ^ 3 := le_trans hq1 (hq12.trans hq23)
  let b : ℕ := Nat.ceil q
  have hb_pos : 0 < b := Nat.ceil_pos.mpr hq_pos
  have hq_le_b : q ≤ (b : ℝ) := Nat.le_ceil q
  have hb_le_2q : (b : ℝ) ≤ 2 * q := by
    have hlt := Nat.ceil_lt_add_one hq_nn
    linarith only [hlt, hq1]
  let η : ℝ := (q ^ 2)⁻¹
  have hη_pos : 0 < η := inv_pos.mpr (sq_pos_of_pos hq_pos)
  let Δ : ℝ := q ^ 3
  have hΔ_pos : 0 < Δ := pow_pos hq_pos 3
  -- Invoke the fixed-grid lower bound at `(b, η, Δ)`.
  have hmain := fixed_grid_weighted_lower_bound W hR0_r hA_pos hη_pos hΔ_pos hK_pos hb_pos
    hK_step hI_A C w hw
  dsimp only at hmain
  set NB := n / b + 1
  set errD := (NB : ℝ) * (η * ((b : ℝ) * CG) ^ 2 / 2) + Δ
  set errI := A / η + (b : ℝ) * CG + (NB : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) + Δ
  -- Bound `NB ≤ 2 * q^3`.
  have hNB_le : (NB : ℝ) ≤ 2 * q ^ 3 := by
    have hdiv : ((n / b : ℕ) : ℝ) ≤ (n : ℝ) / (b : ℝ) := Nat.cast_div_le
    have hdiv2 : (n : ℝ) / (b : ℝ) ≤ (n : ℝ) / q :=
      div_le_div_of_nonneg_left hn_pos.le hq_pos hq_le_b
    have hdiv3 : (n : ℝ) / q = q ^ 3 := by
      rw [← hq4]; field_simp [hq_pos.ne']
    have hNB_cast : (NB : ℝ) = ((n / b : ℕ) : ℝ) + 1 := by simp [NB]
    linarith only [hdiv, hdiv2, hdiv3, hq3_ge1, hNB_cast]
  -- Bound `errI ≤ CI * q^3 ≤ n * (R - r) / 2`.
  have herrI_le_CI : errI ≤ CI * q ^ 3 := by
    have h1 : A / η = A * q ^ 2 := by dsimp [η]; field_simp [hq_pos.ne']
    have h2 : A * q ^ 2 ≤ A * q ^ 3 := mul_le_mul_of_nonneg_left hq23 hA_pos.le
    have h3 : (b : ℝ) * CG ≤ 2 * CG * q := by nlinarith only [hb_le_2q, hCG_pos]
    have h4 : 2 * CG * q ≤ 2 * CG * q ^ 3 := by
      have : q ≤ q ^ 3 := hq12.trans hq23
      nlinarith only [this, hCG_pos]
    have h5 : (NB : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) ≤ 2 * Real.log ((K + 1 : ℕ) : ℝ) * q ^ 3 := by
      have := mul_le_mul_of_nonneg_right hNB_le hlogK_nn
      linarith only [this]
    dsimp only [errI, CI, Δ]
    linarith only [h1, h2, h3, h4, h5]
  have herrI_half : errI ≤ (n : ℝ) * (R - r) / 2 := by
    have hq_CI : 2 * CI / (R - r) ≤ q :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hMq_le_q
    have hCI_le : CI ≤ q * (R - r) / 2 := by
      have := (div_le_iff₀ hgap).mp hq_CI
      linarith only [this]
    calc errI ≤ CI * q ^ 3 := herrI_le_CI
      _ ≤ (q * (R - r) / 2) * q ^ 3 := mul_le_mul_of_nonneg_right hCI_le (by positivity)
      _ = (n : ℝ) * (R - r) / 2 := by rw [← hq4]; ring
  -- Bound Chebyshev tail `2 * (n * (2 LG)^2 / Δ^2) ≤ 1 / 4`.
  have hcheb_le : 2 * ((n : ℝ) * (2 * LG) ^ 2 / Δ ^ 2) ≤ 1 / 4 := by
    have hq_LG : 32 * LG ^ 2 ≤ q :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hMq_le_q
    have hq2_LG : 32 * LG ^ 2 ≤ q ^ 2 := hq_LG.trans hq12
    have hEq : 2 * ((n : ℝ) * (2 * LG) ^ 2 / Δ ^ 2) = (8 * LG ^ 2) / q ^ 2 := by
      dsimp only [Δ]
      rw [← hq4]
      field_simp [hq_pos.ne']
      ring
    rw [hEq, div_le_iff₀ (sq_pos_of_pos hq_pos)]
    linarith only [hq2_LG]
  -- Bound `exp (n * (r - R) + errI) ≤ 1 / 4`.
  have hexp_corr_le : Real.exp ((n : ℝ) * (r - R) + errI) ≤ 1 / 4 := by
    have hq_log4 : 2 * Real.log 4 / (R - r) ≤ q :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hMq_le_q
    have hlog4_le : Real.log 4 ≤ q * (R - r) / 2 := by
      have := (div_le_iff₀ hgap).mp hq_log4
      linarith only [this]
    have hq_le_n : q ≤ (n : ℝ) := by rw [← hq4]; exact hq12.trans (hq23.trans hq34)
    have hlog4_n : Real.log 4 ≤ (n : ℝ) * (R - r) / 2 := by
      nlinarith only [hlog4_le, hq_le_n, hgap]
    have harg : (n : ℝ) * (r - R) + errI ≤ -Real.log 4 := by
      linarith only [herrI_half, hlog4_n]
    calc Real.exp ((n : ℝ) * (r - R) + errI)
        ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr harg
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  -- Hence the prefactor is at least `1 / 2`.
  have hpref : (1 / 2 : ℝ) ≤
      1 - 2 * ((n : ℝ) * (2 * LG) ^ 2 / Δ ^ 2) - Real.exp ((n : ℝ) * (r - R) + errI) := by
    linarith only [hcheb_le, hexp_corr_le]
  -- Bound `log 2 + errD ≤ n * (ε / 3)`.
  have herrD_le : Real.log 2 + errD ≤ (n : ℝ) * (ε / 3) := by
    have hb_sq : ((b : ℝ) * CG) ^ 2 ≤ (2 * q * CG) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hb_le_2q hCG_pos.le) 2
    have hterm1 : (NB : ℝ) * (η * ((b : ℝ) * CG) ^ 2 / 2) ≤ 4 * CG ^ 2 * q ^ 3 := by
      have h1 : η * ((b : ℝ) * CG) ^ 2 / 2 ≤ η * (2 * q * CG) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb_sq hη_pos.le) (by norm_num)
      have h2 : η * (2 * q * CG) ^ 2 / 2 = 2 * CG ^ 2 := by
        dsimp only [η]; field_simp [hq_pos.ne']
      rw [h2] at h1
      calc (NB : ℝ) * (η * ((b : ℝ) * CG) ^ 2 / 2)
          ≤ (2 * q ^ 3) * (2 * CG ^ 2) :=
            mul_le_mul hNB_le h1 (by positivity) (by positivity)
        _ = 4 * CG ^ 2 * q ^ 3 := by ring
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2_q3 : Real.log 2 ≤ Real.log 2 * q ^ 3 := by nlinarith only [hlog2_nn, hq3_ge1]
    have hsum_le : Real.log 2 + errD ≤ CD * q ^ 3 := by
      dsimp only [errD, CD, Δ]; linarith only [hterm1, hlog2_q3]
    have hq_CD : 3 * CD / ε ≤ q :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hMq_le_q
    have hCD_le : CD ≤ q * (ε / 3) := by
      have := (div_le_iff₀ hε).mp hq_CD
      linarith only [this]
    calc Real.log 2 + errD ≤ CD * q ^ 3 := hsum_le
      _ ≤ (q * (ε / 3)) * q ^ 3 := mul_le_mul_of_nonneg_right hCD_le (by positivity)
      _ = (n : ℝ) * (ε / 3) := by rw [← hq4]; ring
  -- Final exponent assembly!
  have hexp_bound : Real.exp (-(n : ℝ) * (spherePackingReal W R + ε)) ≤
      (1 / 2 : ℝ) * Real.exp (-((n : ℝ) * (spherePackingReal W r + lam * r) + errD)) := by
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [hhalf, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hE_tot : (n : ℝ) * (spherePackingReal W r + lam * r) + errD + Real.log 2 ≤
        (n : ℝ) * (spherePackingReal W R + ε) := by
      rw [hlam_r]
      nlinarith only [hEr, herrD_le, hn_pos]
    linarith only [hE_tot]
  exact hexp_bound.trans
    ((mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le).trans hmain)

/-- **Finite-blocklength sphere-packing converse (`Lemma R Part 2`)**:
    For any finite DMC `W`, `R > R0 W`, and `ε > 0`, there exists `N₀ : ℕ` such that for all
    `n ≥ N₀` and ALL `M : ℕ` with `exp (n * R) ≤ M`:
    `exp (-n * (spherePackingReal W R + ε)) ≤ optAvgErr W n M`. -/
theorem converse_R_finite {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R ε : ℝ} (hR : R0 W < R) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ M : ℕ, Real.exp ((n : ℝ) * R) ≤ (M : ℝ) →
      Real.exp (-(n : ℝ) * (spherePackingReal W R + ε)) ≤ optAvgErr W n M := by
  obtain ⟨N₀, hN₀⟩ := converse_R_weighted_finite W hR hε
  refine ⟨N₀, fun n hn M hM => ?_⟩
  have hMposR : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hM
  have hMpos : 0 < M := Nat.cast_pos.mp hMposR
  have : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
  obtain ⟨C, hC⟩ := optAvgErr_attained W n M hMpos
  rw [← hC]
  let w : Simplex (Fin M) := Simplex.uniform
  have hw : ∀ m : Fin M, w m ≤ Real.exp (-(n : ℝ) * R) := by
    intro m
    dsimp only [w, Simplex.uniform]
    rw [Fintype.card_fin, neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hM
  have havg : ∑ m : Fin M, w m * condErr W C m = avgErr W C := by
    dsimp only [w, Simplex.uniform, avgErr]
    rw [Fintype.card_fin, ← Finset.mul_sum, one_div, inv_mul_eq_div]
  rw [← havg]
  exact hN₀ n hn M C w hw

/-- Asymptotic per-sequence converse under any rate lower bound `∀ R' < R, ∀ᶠ n, R' ≤ log(M n) / n`
    (equivalent to `liminf (log(M n) / n) ≥ R`). -/
theorem converse_R_of_rate_lb {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R ε : ℝ} (hR : R0 W < R) (hε : 0 < ε)
    (M : ℕ → ℕ) (hM_pos : ∀ᶠ n in atTop, 1 ≤ M n)
    (hM_rate : ∀ R' < R, ∀ᶠ n in atTop, R' ≤ Real.log (M n : ℝ) / (n : ℝ)) :
    ∀ᶠ n in atTop,
      0 < optAvgErr W n (M n) ∧
      expAvReal W n (M n) ≤ spherePackingReal W R + ε ∧
      expAv W n (M n) ≤ spherePackingExp W R + ENNReal.ofReal ε := by
  have hcontAt : ContinuousAt (spherePackingReal W) R :=
    (spherePackingReal_continuousOn_Ioi W).continuousAt (isOpen_Ioi.mem_nhds hR)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcontAt (ε / 2) (by positivity)
  let R' : ℝ := max ((R0 W + R) / 2) (R - δ / 2)
  have hR0_R' : R0 W < R' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR'_R : R' < R := max_lt (by linarith) (by linarith)
  have hdist : dist R' R < δ := by
    rw [Real.dist_eq, abs_lt]
    have h1 : R - δ / 2 ≤ R' := le_max_right _ _
    constructor <;> linarith
  have hER' : spherePackingReal W R' ≤ spherePackingReal W R + ε / 2 := by
    have h1 := hδ hdist
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  obtain ⟨N₀, hN₀⟩ := converse_R_finite W hR0_R' (by positivity : 0 < ε / 2)
  filter_upwards [eventually_ge_atTop (max 1 N₀), hM_pos, hM_rate R' hR'_R] with n hn hMn hrate
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
  have hnN0 : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hMnR : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hMn
  have hexp_le : Real.exp ((n : ℝ) * R') ≤ (M n : ℝ) := by
    have hlog : (n : ℝ) * R' ≤ Real.log (M n : ℝ) := by
      have := (le_div_iff₀ hnR).mp hrate
      linarith
    calc Real.exp ((n : ℝ) * R') ≤ Real.exp (Real.log (M n : ℝ)) := Real.exp_le_exp.mpr hlog
      _ = (M n : ℝ) := Real.exp_log hMnR
  have hopt_lb := hN₀ n hnN0 (M n) hexp_le
  have hopt_pos : 0 < optAvgErr W n (M n) := lt_of_lt_of_le (Real.exp_pos _) hopt_lb
  have hexpAvReal_le : expAvReal W n (M n) ≤ spherePackingReal W R + ε := by
    have hlog := Real.log_le_log (Real.exp_pos _) hopt_lb
    rw [Real.log_exp] at hlog
    unfold expAvReal
    have h1 : -(1 / (n : ℝ)) * Real.log (optAvgErr W n (M n)) ≤ spherePackingReal W R' + ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (by positivity : 0 ≤ 1 / (n : ℝ))
      have hR_eq : (1 / (n : ℝ)) * -(-(n : ℝ) * (spherePackingReal W R' + ε / 2)) =
          spherePackingReal W R' + ε / 2 := by
        field_simp [hnR.ne']
      linarith
    linarith
  refine ⟨hopt_pos, hexpAvReal_le, ?_⟩
  rw [expAv_eq_ofReal W hopt_pos, spherePackingExp_eq_ofReal_of_gt_R0 W hR,
    ← ENNReal.ofReal_add (spherePackingReal_nonneg W R) hε.le]
  exact ENNReal.ofReal_le_ofReal hexpAvReal_le

/-- Eventually `expAvReal W n (M n) ≤ spherePackingReal W R + ε` for every `ε > 0`. -/
theorem eventually_expAvReal_le_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R ε : ℝ} (hR : R0 W < R) (hε : 0 < ε)
    (M : ℕ → ℕ) (hM_pos : ∀ᶠ n in atTop, 1 ≤ M n)
    (hM_rate : ∀ R' < R, ∀ᶠ n in atTop, R' ≤ Real.log (M n : ℝ) / (n : ℝ)) :
    ∀ᶠ n in atTop, expAvReal W n (M n) ≤ spherePackingReal W R + ε :=
  (converse_R_of_rate_lb W hR hε M hM_pos hM_rate).mono fun _ h => h.2.1

/-- **Asymptotic sphere-packing converse in `ENNReal`**:
    `limsup_n expAv W n (M n) ≤ spherePackingExp W R` for any `R > R0 W` and sequence `M`
    with rate lower bound `∀ R' < R, ∀ᶠ n, R' ≤ log(M n) / n`. -/
theorem limsup_expAv_le_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : R0 W < R)
    (M : ℕ → ℕ) (hM_pos : ∀ᶠ n in atTop, 1 ≤ M n)
    (hM_rate : ∀ R' < R, ∀ᶠ n in atTop, R' ≤ Real.log (M n : ℝ) / (n : ℝ)) :
    Filter.limsup (fun n => expAv W n (M n)) Filter.atTop ≤ spherePackingExp W R := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hev := (converse_R_of_rate_lb W hR hεR M hM_pos hM_rate).mono fun _ h => h.2.2
  rw [ENNReal.ofReal_coe_nnreal] at hev
  exact Filter.limsup_le_of_le (by isBoundedDefault) hev

/-- Specialization of `limsup_expAv_le_spherePacking` when `∀ᶠ n, R ≤ log(M n) / n`. -/
theorem limsup_expAv_le_spherePacking_of_eventually_rate {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] (W : DMC X Y) {R : ℝ} (hR : R0 W < R)
    (M : ℕ → ℕ) (hM_pos : ∀ᶠ n in atTop, 1 ≤ M n)
    (hM_rate : ∀ᶠ n in atTop, R ≤ Real.log (M n : ℝ) / (n : ℝ)) :
    Filter.limsup (fun n => expAv W n (M n)) Filter.atTop ≤ spherePackingExp W R :=
  limsup_expAv_le_spherePacking W hR M hM_pos
    (fun _ hR' => hM_rate.mono fun _ h => hR'.le.trans h)

/-- Specialization of `limsup_expAv_le_spherePacking` when the `ENNReal` rate `liminf` is `≥ R`. -/
theorem limsup_expAv_le_spherePacking_of_liminf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : R0 W < R)
    (M : ℕ → ℕ) (hM_pos : ∀ᶠ n in atTop, 1 ≤ M n)
    (hM_liminf : ENNReal.ofReal R ≤
      Filter.liminf (fun n => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) Filter.atTop) :
    Filter.limsup (fun n => expAv W n (M n)) Filter.atTop ≤ spherePackingExp W R := by
  refine limsup_expAv_le_spherePacking W hR M hM_pos fun R' hR' => ?_
  have hR_pos : 0 < R := lt_of_le_of_lt (R0_nonneg W) hR
  by_cases hR'_pos : 0 < R'
  · have hlt : ENNReal.ofReal R' < ENNReal.ofReal R :=
      (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hR'
    have hev := Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt hM_liminf)
    filter_upwards [hev] with n hn
    by_contra hnot
    push Not at hnot
    have hle : ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ)) ≤ ENNReal.ofReal R' :=
      ENNReal.ofReal_le_ofReal hnot.le
    exact not_lt_of_ge hle hn
  · push Not at hR'_pos
    filter_upwards [hM_pos] with n hMn
    have hlog_nn : 0 ≤ Real.log (M n : ℝ) := Real.log_nonneg (by exact_mod_cast hMn)
    exact hR'_pos.trans (div_nonneg hlog_nn (Nat.cast_nonneg n))

/-- **Lemma R Part 2 for `exactMsgCount n R = ⌈exp(n R)⌉`**:
    For ANY finite DMC `W` and any rate `R > R0 W`:
    `limsup_n expAv W n (exactMsgCount n R) ≤ spherePackingExp W R`. -/
theorem converse_lemma_R_part2 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : R0 W < R) :
    Filter.limsup (fun n => expAv W n (exactMsgCount n R)) Filter.atTop ≤
      spherePackingExp W R := by
  refine limsup_expAv_le_spherePacking_of_eventually_rate W hR (fun n => exactMsgCount n R)
    (Eventually.of_forall fun n => exactMsgCount_pos n R) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hceil : Real.exp ((n : ℝ) * R) ≤ (exactMsgCount n R : ℝ) := Nat.le_ceil _
  have hlog := Real.log_le_log (Real.exp_pos _) hceil
  rw [Real.log_exp] at hlog
  rw [le_div_iff₀ hnR]
  linarith

end FeedbackDMC.TrackC
