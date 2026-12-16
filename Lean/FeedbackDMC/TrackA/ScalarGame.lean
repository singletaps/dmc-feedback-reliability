module

public import FeedbackDMC.Analytic
public import RateChecks.RecordScalar

/-!
# Scalar Price Transform, Auxiliary Barrier, and Multi-Price Functional (CU §1, §4, §5)

Formalizes the scalar analytic foundation of the finite-dimensional Record Game:
- Tilted log-partition function `Z_y(t)` and its first/second derivatives
- Price functional `ell W π q y`, infinite-price limit `ell_inf W π y`,
  and `Q`-averaged price function `f_price W π Q q`
- Per-column Hoeffding variance bound `ell_var_bound` (valid on any positive column,
  reusable on zero-transition channels in Track B)
- Uniform Lipschitz bounds in `Q`, `π`, and `log q`
- Clipped scalar gain `F_gain W π Q b := RateChecks.Records.gain (f_price W π Q) b`,
  reusing `RateChecks.RecordScalar` for bounds, test inequality, monotonicity,
  concavity, modulus, and exact Fenchel duality (`F_gain_exact_dual`, CU §1 Eq. (1))
- CU §4 smooth log-barrier `psi` and slope `q_deriv` with Eq. (3)
- CU §5 multi-price functional `multiLogSumExp`, `H_star`, Gibbs dual, and
  pure-row sufficiency at price `q = 1`.
-/

@[expose] public section

namespace FeedbackDMC.TrackA

open Finset BigOperators

/-! ### 1. Core Definitions: `Z_y`, `ell`, `ell_inf`, `f_price`, `f_inf`, `F_gain` -/

/-- Tilted log-partition function `Z_y(t) = ln ∑_a π(a) W(y | a)^t`. -/
noncomputable def Z_y {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (y : Y) (t : ℝ) : ℝ :=
  Real.log (∑ a : X, π a * (W.prob a y) ^ t)

/-- First derivative of `Z_y`: tilted mean of `ln W(y | a)`. -/
noncomputable def Z_y_deriv {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (y : Y) (t : ℝ) : ℝ :=
  (∑ a : X, π a * (W.prob a y) ^ t * Real.log (W.prob a y)) /
    (∑ a : X, π a * (W.prob a y) ^ t)

/-- Second derivative of `Z_y`: tilted variance of `ln W(y | a)`. -/
noncomputable def Z_y_second_deriv {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (y : Y) (t : ℝ) : ℝ :=
  let S := ∑ a : X, π a * (W.prob a y) ^ t
  let N := ∑ a : X, π a * (W.prob a y) ^ t * Real.log (W.prob a y)
  let Q2 := ∑ a : X, π a * (W.prob a y) ^ t * (Real.log (W.prob a y)) ^ 2
  (Q2 * S - N ^ 2) / S ^ 2

/-- Price-`q` log-power functional `ℓ_{π, q}(y) = q * ln ∑_a π(a) W(y | a)^{1/q}`. -/
noncomputable def ell {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (q : ℝ) (y : Y) : ℝ :=
  q * Real.log (∑ a : X, π a * (W.prob a y) ^ (1 / q))

/-- Infinite-price limit `ℓ_{π, ∞}(y) = ∑_a π(a) ln W(y | a)`. -/
noncomputable def ell_inf {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (y : Y) : ℝ :=
  ∑ a : X, π a * Real.log (W.prob a y)

/-- Derivative of `q ↦ ell W π q y` on `(0, ∞)`. -/
noncomputable def ell_deriv {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (y : Y) (q : ℝ) : ℝ :=
  Z_y W π y (1 / q) - Z_y_deriv W π y (1 / q) / q

/-- `Q`-averaged price function `f_{π, Q}(q) = ∑_y Q(y) ℓ_{π, q}(y)`. -/
noncomputable def f_price {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (Q : Simplex Y) (q : ℝ) : ℝ :=
  ∑ y : Y, Q y * ell W π q y

/-- `Q`-averaged infinite-price value `f_{π, Q}(∞) = ∑_y Q(y) ℓ_{π, ∞}(y)`. -/
noncomputable def f_inf {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (Q : Simplex Y) : ℝ :=
  ∑ y : Y, Q y * ell_inf W π y

/-- Derivative of `q ↦ f_price W π Q q` on `(0, ∞)`. -/
noncomputable def f_price_deriv {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (Q : Simplex Y) (q : ℝ) : ℝ :=
  ∑ y : Y, Q y * ell_deriv W π y q

/-- Clipped scalar support transform `F(π, Q, b) = min(0, inf_{q ≥ 1} (f_{π, Q}(q) + q b))`. -/
noncomputable def F_gain {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (Q : Simplex Y) (b : ℝ) : ℝ :=
  RateChecks.Records.gain (f_price W π Q) b

/-! ### 2. Basic Identities and Per-Column Bounds -/

lemma ell_eq_mul_Z_y {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (q : ℝ) (y : Y) :
    ell W π q y = q * Z_y W π y (1 / q) := rfl

lemma simplex_exists_pos {α : Type*} [Fintype α] (p : Simplex α) :
    ∃ a : α, 0 < p a := by
  by_contra h
  push Not at h
  have hz : ∑ a : α, p a = 0 :=
    Finset.sum_eq_zero (fun a _ => le_antisymm (h a) (p.nonneg a))
  linarith [p.sum_eq_one]

lemma sum_pi_rpow_eq_sum_exp {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} (hcol : ∀ a, 0 < W.prob a y) (t : ℝ) :
    (∑ a : X, π a * (W.prob a y) ^ t) =
      ∑ a : X, π a * Real.exp (t * Real.log (W.prob a y)) := by
  apply Finset.sum_congr rfl
  intro a _
  rw [Real.rpow_def_of_pos (hcol a), mul_comm (Real.log (W.prob a y)) t]

lemma sum_pi_rpow_pos {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} (hcol : ∀ a, 0 < W.prob a y) (t : ℝ) :
    0 < ∑ a : X, π a * (W.prob a y) ^ t := by
  obtain ⟨a₀, ha₀⟩ := simplex_exists_pos π
  exact lt_of_lt_of_le (mul_pos ha₀ (Real.rpow_pos_of_pos (hcol a₀) t))
    (Finset.single_le_sum (fun a _ => mul_nonneg (π.nonneg a) (Real.rpow_nonneg (W.nonneg a y) t))
      (Finset.mem_univ a₀))

lemma Z_y_eq_log_sum_exp {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} (hcol : ∀ a, 0 < W.prob a y) (t : ℝ) :
    Z_y W π y t = Real.log (∑ a : X, π a * Real.exp (t * Real.log (W.prob a y))) := by
  unfold Z_y
  rw [sum_pi_rpow_eq_sum_exp W π hcol t]

lemma ell_pure {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (W : DMC X Y) (a₀ : X) {q : ℝ} (hq : q ≠ 0) {y : Y} (hwy : 0 < W.prob a₀ y) :
    ell W (Simplex.pure a₀) q y = Real.log (W.prob a₀ y) := by
  unfold ell
  have hsum : ∑ a : X, Simplex.pure a₀ a * (W.prob a y) ^ (1 / q) = (W.prob a₀ y) ^ (1 / q) := by
    rw [Finset.sum_eq_single a₀]
    · simp [Simplex.pure]
    · intro a _ ha; simp [Simplex.pure, ha]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  rw [hsum, Real.rpow_def_of_pos hwy, Real.log_exp]
  field_simp [hq]

lemma ell_inf_pure {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (W : DMC X Y) (a₀ : X) (y : Y) :
    ell_inf W (Simplex.pure a₀) y = Real.log (W.prob a₀ y) := by
  unfold ell_inf
  rw [Finset.sum_eq_single a₀]
  · simp [Simplex.pure]
  · intro a _ ha; simp [Simplex.pure, ha]
  · intro h; exact absurd (Finset.mem_univ a₀) h

/-- Per-column bounds on `ell` valid whenever every entry in column `y` is at least `w_* > 0`. -/
lemma ell_bounds_of_col {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} {w_min : ℝ} (hw : 0 < w_min)
    (hcol : ∀ a, w_min ≤ W.prob a y) {q : ℝ} (hq : 0 < q) :
    Real.log w_min ≤ ell W π q y ∧ ell W π q y ≤ 0 := by
  have hcol_pos : ∀ a, 0 < W.prob a y := fun a => lt_of_lt_of_le hw (hcol a)
  have hqinv : 0 < 1 / q := one_div_pos.mpr hq
  have hlo : w_min ^ (1 / q) ≤ ∑ a : X, π a * (W.prob a y) ^ (1 / q) := by
    calc w_min ^ (1 / q)
        = ∑ a : X, π a * w_min ^ (1 / q) := by rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
      _ ≤ ∑ a : X, π a * (W.prob a y) ^ (1 / q) := by
          apply Finset.sum_le_sum; intro a _
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hw.le (hcol a) hqinv.le) (π.nonneg a)
  have hhi : ∑ a : X, π a * (W.prob a y) ^ (1 / q) ≤ 1 := by
    calc ∑ a : X, π a * (W.prob a y) ^ (1 / q)
        ≤ ∑ a : X, π a * (1 : ℝ) := by
          apply Finset.sum_le_sum; intro a _
          apply mul_le_mul_of_nonneg_left _ (π.nonneg a)
          exact Real.rpow_le_one (W.nonneg a y) (W.prob_le_one a y) hqinv.le
      _ = 1 := by simp [π.sum_eq_one]
  constructor
  · have hlog := Real.log_le_log (Real.rpow_pos_of_pos hw (1 / q)) hlo
    rw [Real.rpow_def_of_pos hw, Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hq.le
    unfold ell
    have hcancel : q * (Real.log w_min * (1 / q)) = Real.log w_min := by field_simp [hq.ne']
    linarith
  · unfold ell
    have hlog_le : Real.log (∑ a : X, π a * (W.prob a y) ^ (1 / q)) ≤ 0 :=
      Real.log_nonpos (sum_pi_rpow_pos W π hcol_pos (1 / q)).le hhi
    exact mul_nonpos_of_nonneg_of_nonpos hq.le hlog_le

/-- Global bounds `-W.L ≤ ell W π q y ≤ 0` for strictly positive channels and `q > 0`. -/
lemma ell_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) {q : ℝ} (hq : 0 < q) (y : Y) :
    -W.L ≤ ell W π q y ∧ ell W π q y ≤ 0 := by
  have h := ell_bounds_of_col W π W.minPos_pos (fun a => W.minPos_le (hpos a y)) hq
  unfold DMC.L
  simpa using h

lemma ell_inf_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (y : Y) :
    -W.L ≤ ell_inf W π y ∧ ell_inf W π y ≤ 0 := by
  unfold ell_inf
  constructor
  · calc -W.L = ∑ a : X, π a * (-W.L) := by rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
      _ ≤ ∑ a : X, π a * Real.log (W.prob a y) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos a y)) (π.nonneg a))
  · exact Finset.sum_nonpos (fun a _ => mul_nonpos_of_nonneg_of_nonpos (π.nonneg a) (W.log_prob_le_zero a y))

/-- Per-column Jensen lower bound: `ell_inf W π y ≤ ell W π q y`. -/
lemma ell_ge_ell_inf_of_col {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} (hcol : ∀ a, 0 < W.prob a y) {q : ℝ} (hq : 0 < q) :
    ell_inf W π y ≤ ell W π q y := by
  let x : X → ℝ := fun a => (1 / q) * Real.log (W.prob a y)
  let μ : ℝ := ∑ a : X, π a * x a
  have hexp_ge : 1 ≤ ∑ a : X, π a * Real.exp (x a - μ) := by
    calc (1 : ℝ)
        = ∑ a : X, π a * (1 + (x a - μ)) := by
          have h1 : ∀ a : X, π a * (1 + (x a - μ)) = π a + π a * x a - μ * π a := fun a => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, π.sum_eq_one]
          dsimp [μ]; ring
      _ ≤ ∑ a : X, π a * Real.exp (x a - μ) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (x a - μ)]) (π.nonneg a))
  have hsum_ge : Real.exp μ ≤ ∑ a : X, π a * Real.exp (x a) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos μ).le
    rw [mul_one, Finset.mul_sum] at hmul
    refine hmul.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro a _
    rw [← mul_assoc, mul_comm (Real.exp μ) (π a), mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hlog : μ ≤ Real.log (∑ a : X, π a * Real.exp (x a)) := by
    have h := Real.log_le_log (Real.exp_pos μ) hsum_ge
    rwa [Real.log_exp] at h
  have hmul_q := mul_le_mul_of_nonneg_left hlog hq.le
  have hEqL : q * μ = ell_inf W π y := by
    dsimp [μ, x]; unfold ell_inf
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; field_simp [hq.ne']
  rw [hEqL] at hmul_q
  unfold ell
  rw [sum_pi_rpow_eq_sum_exp W π hcol (1 / q)]
  exact hmul_q

/-- Global Jensen lower bound: `ell_inf W π y ≤ ell W π q y`. -/
lemma ell_ge_ell_inf {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) {q : ℝ} (hq : 0 < q) (y : Y) :
    ell_inf W π y ≤ ell W π q y :=
  ell_ge_ell_inf_of_col W π (fun a => hpos a y) hq

/-- Tight per-column Hoeffding bound: on ANY column `y` with `∀ a, w_* ≤ W(y | a)`,
    `ell W π q y - ell_inf W π y ≤ (ln (1 / w_*))^2 / (8 * q)`. -/
theorem ell_var_bound_tight {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} {w_min : ℝ} (hw : 0 < w_min)
    (hcol : ∀ a, w_min ≤ W.prob a y) {q : ℝ} (hq : 0 < q) :
    ell W π q y - ell_inf W π y ≤ (Real.log (1 / w_min)) ^ 2 / (8 * q) := by
  have hcol_pos : ∀ a, 0 < W.prob a y := fun a => lt_of_lt_of_le hw (hcol a)
  let x : X → ℝ := fun a => (1 / q) * Real.log (W.prob a y)
  have hlo : ∀ a : X, Real.log w_min / q ≤ x a := by
    intro a
    dsimp [x]
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.log_le_log hw (hcol a)) hq.le
  have hhi : ∀ a : X, x a ≤ 0 := by
    intro a
    dsimp [x]
    exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hq.le) (W.log_prob_le_zero a y)
  have hhoeff := hoeffding_log_mgf π x hlo hhi
  have hmul := mul_le_mul_of_nonneg_left hhoeff hq.le
  have hlin : q * ∑ a : X, π a * x a = ell_inf W π y := by
    dsimp [x]; unfold ell_inf
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; field_simp [hq.ne']
  have hquad : q * ((0 - Real.log w_min / q) ^ 2 / 8) = (Real.log (1 / w_min)) ^ 2 / (8 * q) := by
    rw [one_div, Real.log_inv]
    field_simp [hq.ne']
    ring
  rw [mul_add, hlin, hquad] at hmul
  unfold ell
  rw [sum_pi_rpow_eq_sum_exp W π hcol_pos (1 / q)]
  linarith

/-- Per-column Hoeffding variance bound (CU §1 & Track B DF §4):
    on ANY column `y` with `∀ a, w_* ≤ W(y | a)` (no global positivity needed),
    `ell W π q y - ell_inf W π y ≤ (ln (1 / w_*))^2 / (2 * q)`. -/
theorem ell_var_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} {w_min : ℝ} (hw : 0 < w_min)
    (hcol : ∀ a, w_min ≤ W.prob a y) {q : ℝ} (hq : 0 < q) :
    ell W π q y - ell_inf W π y ≤ (Real.log (1 / w_min)) ^ 2 / (2 * q) := by
  have htight := ell_var_bound_tight W π hw hcol hq
  have hsq : 0 ≤ (Real.log (1 / w_min)) ^ 2 := sq_nonneg _
  have hdiv : (Real.log (1 / w_min)) ^ 2 / (8 * q) ≤ (Real.log (1 / w_min)) ^ 2 / (2 * q) := by
    apply div_le_div_of_nonneg_left hsq (by positivity) (by linarith)
  exact htight.trans hdiv

/-- Global CU §1 upper bound: `ell W π q y - ell_inf W π y ≤ W.L^2 / (2 * q)`. -/
lemma ell_sub_ell_inf_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) {q : ℝ} (hq : 0 < q) (y : Y) :
    ell W π q y - ell_inf W π y ≤ W.L ^ 2 / (2 * q) := by
  have h := ell_var_bound W π W.minPos_pos (fun a => W.minPos_le (hpos a y)) hq
  have hL : Real.log (1 / W.minPos) = W.L := by
    rw [one_div, Real.log_inv]; rfl
  rwa [hL] at h

/-! ### 3. Derivatives, Convexity, Monotonicity, and Lipschitz Bounds -/

lemma Z_y_hasDerivAt {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} (hcol : ∀ a, 0 < W.prob a y) (t : ℝ) :
    HasDerivAt (Z_y W π y) (Z_y_deriv W π y t) t := by
  let S : ℝ → ℝ := fun s => ∑ a : X, π a * Real.exp (s * Real.log (W.prob a y))
  let N : ℝ → ℝ := fun s => ∑ a : X, π a * Real.exp (s * Real.log (W.prob a y)) * Real.log (W.prob a y)
  have hS_eq : ∀ s, ∑ a : X, π a * (W.prob a y) ^ s = S s :=
    fun s => sum_pi_rpow_eq_sum_exp W π hcol s
  have hN_eq : ∑ a : X, π a * (W.prob a y) ^ t * Real.log (W.prob a y) = N t := by
    apply Finset.sum_congr rfl; intro a _
    rw [Real.rpow_def_of_pos (hcol a), mul_comm (Real.log _)]
  have hS_pos : 0 < S t := by rw [← hS_eq t]; exact sum_pi_rpow_pos W π hcol t
  have hS_deriv : HasDerivAt S (N t) t := by
    have hterm : ∀ a : X, HasDerivAt (fun s => π a * Real.exp (s * Real.log (W.prob a y)))
        (π a * Real.exp (t * Real.log (W.prob a y)) * Real.log (W.prob a y)) t := by
      intro a
      have h1 : HasDerivAt (fun s => s * Real.log (W.prob a y)) (Real.log (W.prob a y)) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.log (W.prob a y))
      simpa [mul_assoc, mul_left_comm, mul_comm] using h1.exp.const_mul (π a)
    simpa [S, N] using HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hterm a)
  have hZ_eq : Z_y W π y = fun s => Real.log (S s) := by
    funext s; unfold Z_y; rw [hS_eq s]
  rw [hZ_eq]
  unfold Z_y_deriv
  rw [hS_eq t, hN_eq]
  exact hS_deriv.log hS_pos.ne'

lemma Z_y_deriv_hasDerivAt {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} (hcol : ∀ a, 0 < W.prob a y) (t : ℝ) :
    HasDerivAt (Z_y_deriv W π y) (Z_y_second_deriv W π y t) t := by
  let S : ℝ → ℝ := fun s => ∑ a : X, π a * Real.exp (s * Real.log (W.prob a y))
  let N : ℝ → ℝ := fun s => ∑ a : X, π a * Real.exp (s * Real.log (W.prob a y)) * Real.log (W.prob a y)
  let Q2 : ℝ → ℝ := fun s => ∑ a : X, π a * Real.exp (s * Real.log (W.prob a y)) * (Real.log (W.prob a y)) ^ 2
  have hS_eq : ∀ s, ∑ a : X, π a * (W.prob a y) ^ s = S s :=
    fun s => sum_pi_rpow_eq_sum_exp W π hcol s
  have hN_eq : ∀ s, ∑ a : X, π a * (W.prob a y) ^ s * Real.log (W.prob a y) = N s := by
    intro s; apply Finset.sum_congr rfl; intro a _
    rw [Real.rpow_def_of_pos (hcol a), mul_comm (Real.log _)]
  have hQ2_eq : ∑ a : X, π a * (W.prob a y) ^ t * (Real.log (W.prob a y)) ^ 2 = Q2 t := by
    apply Finset.sum_congr rfl; intro a _
    rw [Real.rpow_def_of_pos (hcol a), mul_comm (Real.log _)]
  have hS_pos : 0 < S t := by rw [← hS_eq t]; exact sum_pi_rpow_pos W π hcol t
  have hS_deriv : HasDerivAt S (N t) t := by
    have hterm : ∀ a : X, HasDerivAt (fun s => π a * Real.exp (s * Real.log (W.prob a y)))
        (π a * Real.exp (t * Real.log (W.prob a y)) * Real.log (W.prob a y)) t := by
      intro a
      have h1 : HasDerivAt (fun s => s * Real.log (W.prob a y)) (Real.log (W.prob a y)) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.log (W.prob a y))
      simpa [mul_assoc, mul_left_comm, mul_comm] using h1.exp.const_mul (π a)
    simpa [S, N] using HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hterm a)
  have hN_deriv : HasDerivAt N (Q2 t) t := by
    have hterm : ∀ a : X, HasDerivAt (fun s => π a * Real.exp (s * Real.log (W.prob a y)) * Real.log (W.prob a y))
        (π a * Real.exp (t * Real.log (W.prob a y)) * (Real.log (W.prob a y)) ^ 2) t := by
      intro a
      have h1 : HasDerivAt (fun s => s * Real.log (W.prob a y)) (Real.log (W.prob a y)) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.log (W.prob a y))
      have h2 := (h1.exp.const_mul (π a)).mul_const (Real.log (W.prob a y))
      convert h2 using 1; ring
    simpa [N, Q2] using HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hterm a)
  have hEq : Z_y_deriv W π y = fun s => N s / S s := by
    funext s; unfold Z_y_deriv; rw [hS_eq s, hN_eq s]
  rw [hEq]
  unfold Z_y_second_deriv
  dsimp only
  rw [hS_eq t, hN_eq t, hQ2_eq]
  have h := hN_deriv.div hS_deriv hS_pos.ne'
  convert h using 1; ring

lemma Z_y_deriv_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (y : Y) (t : ℝ) :
    -W.L ≤ Z_y_deriv W π y t ∧ Z_y_deriv W π y t ≤ 0 := by
  have hS : 0 < ∑ a : X, π a * (W.prob a y) ^ t := sum_pi_rpow_pos W π (fun a => hpos a y) t
  unfold Z_y_deriv
  constructor
  · rw [le_div_iff₀ hS]
    calc -W.L * ∑ a : X, π a * (W.prob a y) ^ t
        = ∑ a : X, π a * (W.prob a y) ^ t * (-W.L) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ ≤ ∑ a : X, π a * (W.prob a y) ^ t * Real.log (W.prob a y) := by
          apply Finset.sum_le_sum; intro a _
          exact mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos a y))
            (mul_nonneg (π.nonneg a) (Real.rpow_nonneg (W.nonneg a y) t))
  · exact div_nonpos_of_nonpos_of_nonneg
      (Finset.sum_nonpos (fun a _ => mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (π.nonneg a) (Real.rpow_nonneg (W.nonneg a y) t)) (W.log_prob_le_zero a y)))
      hS.le

lemma Z_y_second_deriv_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (y : Y) (t : ℝ) :
    0 ≤ Z_y_second_deriv W π y t ∧ Z_y_second_deriv W π y t ≤ W.L ^ 2 := by
  let S := ∑ a : X, π a * (W.prob a y) ^ t
  let N := ∑ a : X, π a * (W.prob a y) ^ t * Real.log (W.prob a y)
  let Q2 := ∑ a : X, π a * (W.prob a y) ^ t * (Real.log (W.prob a y)) ^ 2
  have hS : 0 < S := sum_pi_rpow_pos W π (fun a => hpos a y) t
  let p : Simplex X :=
    { val := fun a => π a * (W.prob a y) ^ t / S
      nonneg := fun a => div_nonneg (mul_nonneg (π.nonneg a) (Real.rpow_nonneg (W.nonneg a y) t)) hS.le
      sum_eq_one := by rw [← Finset.sum_div, div_self hS.ne'] }
  have hEq : Z_y_second_deriv W π y t =
      (∑ a : X, p a * (Real.log (W.prob a y)) ^ 2) - (∑ a : X, p a * Real.log (W.prob a y)) ^ 2 := by
    have h1 : ∑ a : X, p a * (Real.log (W.prob a y)) ^ 2 = Q2 / S := by
      dsimp [p, Q2]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; ring
    have h2 : ∑ a : X, p a * Real.log (W.prob a y) = N / S := by
      dsimp [p, N]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; ring
    rw [h1, h2]
    unfold Z_y_second_deriv
    change (Q2 * S - N ^ 2) / S ^ 2 = Q2 / S - (N / S) ^ 2
    field_simp [hS.ne']
  rw [hEq]
  constructor
  · let μ : ℝ := ∑ a : X, p a * Real.log (W.prob a y)
    have hvar : (∑ a : X, p a * (Real.log (W.prob a y)) ^ 2) - μ ^ 2 =
        ∑ a : X, p a * (Real.log (W.prob a y) - μ) ^ 2 := by
      have hterm : ∀ a : X, p a * (Real.log (W.prob a y) - μ) ^ 2 =
          p a * (Real.log (W.prob a y)) ^ 2 - 2 * μ * (p a * Real.log (W.prob a y)) + μ ^ 2 * p a := by
        intro a; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_eq_one]
      dsimp [μ]; ring
    rw [hvar]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (p.nonneg a) (sq_nonneg _))
  · have hv := bounded_variance_le p (fun a => Real.log (W.prob a y)) (a := -W.L) (b := 0)
      (fun a => W.neg_L_le_log (hpos a y)) (fun a => W.log_prob_le_zero a y)
    nlinarith [sq_nonneg W.L]

lemma ell_hasDerivAt {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} (hcol : ∀ a, 0 < W.prob a y) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun u => ell W π u y) (ell_deriv W π y q) q := by
  have h1 : HasDerivAt (fun u : ℝ => (1 : ℝ) / u) (-(1 / q ^ 2)) q := by
    simpa [one_div] using hasDerivAt_inv hq.ne'
  have h2 : HasDerivAt (fun u => Z_y W π y (1 / u)) (Z_y_deriv W π y (1 / q) * (-(1 / q ^ 2))) q :=
    (Z_y_hasDerivAt W π hcol (1 / q)).comp q h1
  have h3 := (hasDerivAt_id q).mul h2
  convert h3 using 1
  · funext u; rfl
  · unfold ell_deriv; dsimp [id]; field_simp [hq.ne']; ring

lemma ell_deriv_hasDerivAt {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} (hcol : ∀ a, 0 < W.prob a y) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (ell_deriv W π y) (Z_y_second_deriv W π y (1 / q) / q ^ 3) q := by
  have hinv : HasDerivAt (fun u : ℝ => (1 : ℝ) / u) (-(1 / q ^ 2)) q := by
    simpa [one_div] using hasDerivAt_inv hq.ne'
  have hZ : HasDerivAt (fun u => Z_y W π y (1 / u)) (Z_y_deriv W π y (1 / q) * (-(1 / q ^ 2))) q :=
    (Z_y_hasDerivAt W π hcol (1 / q)).comp q hinv
  have hZd : HasDerivAt (fun u => Z_y_deriv W π y (1 / u))
      (Z_y_second_deriv W π y (1 / q) * (-(1 / q ^ 2))) q :=
    (Z_y_deriv_hasDerivAt W π hcol (1 / q)).comp q hinv
  have hquot := hZd.div (hasDerivAt_id q) hq.ne'
  have hsub := hZ.fun_sub hquot
  convert hsub using 1
  · funext u; rfl
  · dsimp [id]; field_simp [hq.ne']; ring

/-- CU §1 derivative bounds: `-W.L / q ≤ ell_deriv W π y q ≤ 0` for `q > 0`. -/
lemma ell_deriv_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (y : Y) {q : ℝ} (hq : 0 < q) :
    -W.L / q ≤ ell_deriv W π y q ∧ ell_deriv W π y q ≤ 0 := by
  constructor
  · have h1 := (ell_bounds W hpos π hq y).1
    have h2 := (Z_y_deriv_bounds W hpos π y (1 / q)).2
    rw [ell_eq_mul_Z_y] at h1
    have hmul : -W.L ≤ q * ell_deriv W π y q := by
      unfold ell_deriv
      have hEq : q * (Z_y W π y (1 / q) - Z_y_deriv W π y (1 / q) / q) =
          q * Z_y W π y (1 / q) - Z_y_deriv W π y (1 / q) := by field_simp [hq.ne']
      rw [hEq]; linarith
    exact (div_le_iff₀ hq).mpr (by linarith)
  · -- Consider `g(t) = Z_y(t) - t * Z_y'(t)` on `[0, 1/q]`: `g(0) = 0` and `g'(t) = -t * Z_y''(t) ≤ 0`.
    let g : ℝ → ℝ := fun t => Z_y W π y t - t * Z_y_deriv W π y t
    have hg_deriv : ∀ t, HasDerivAt g (-t * Z_y_second_deriv W π y t) t := by
      intro t
      have h1 := Z_y_hasDerivAt W π (fun a => hpos a y) t
      have h2 := (hasDerivAt_id t).mul (Z_y_deriv_hasDerivAt W π (fun a => hpos a y) t)
      have h3 := h1.fun_sub h2
      convert h3 using 1
      · funext s; rfl
      · dsimp [id]; ring
    have hg_anti : AntitoneOn g (Set.Icc 0 (1 / q)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / q))
      · exact (continuous_iff_continuousAt.mpr (fun t => (hg_deriv t).continuousAt)).continuousOn
      · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hg_deriv t).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have h2 := (Z_y_second_deriv_bounds W hpos π y t).1
        nlinarith
    have h0le : 0 ≤ (1 : ℝ) / q := one_div_nonneg.mpr hq.le
    have hle : g (1 / q) ≤ g 0 :=
      hg_anti (Set.left_mem_Icc.mpr h0le) (Set.right_mem_Icc.mpr h0le) h0le
    have hg0 : g 0 = 0 := by
      dsimp [g]; unfold Z_y
      simp [π.sum_eq_one]
    have hg1 : g (1 / q) = ell_deriv W π y q := by
      dsimp [g]; unfold ell_deriv; ring
    linarith

lemma ell_deriv_monotoneOn {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (y : Y) :
    MonotoneOn (ell_deriv W π y) (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro q hq
    exact (ell_deriv_hasDerivAt W π (fun a => hpos a y) hq).continuousAt.continuousWithinAt
  · intro q hq
    exact (ell_deriv_hasDerivAt W π (fun a => hpos a y) (interior_subset hq)).differentiableAt.differentiableWithinAt
  · intro q hq
    have hqp : 0 < q := by simpa [interior_Ioi] using hq
    rw [(ell_deriv_hasDerivAt W π (fun a => hpos a y) hqp).deriv]
    exact div_nonneg (Z_y_second_deriv_bounds W hpos π y (1 / q)).1 (by positivity)

lemma ell_antitoneOn {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (y : Y) :
    AntitoneOn (fun q => ell W π q y) (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro q hq
    exact (ell_hasDerivAt W π (fun a => hpos a y) hq).continuousAt.continuousWithinAt
  · intro q hq
    exact (ell_hasDerivAt W π (fun a => hpos a y) (interior_subset hq)).differentiableAt.differentiableWithinAt
  · intro q hq
    have hqp : 0 < q := by simpa [interior_Ioi] using hq
    rw [(ell_hasDerivAt W π (fun a => hpos a y) hqp).deriv]
    exact (ell_deriv_bounds W hpos π y hqp).2

/-- Tangent supporting-line inequality (convexity of `q ↦ ell W π q y` on `(0, ∞)`). -/
lemma ell_tangent_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (y : Y)
    {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    ell W π q y + ell_deriv W π y q * (u - q) ≤ ell W π u y := by
  let g : ℝ → ℝ := fun t => ell W π t y - ell W π q y - ell_deriv W π y q * (t - q)
  have hg_deriv : ∀ t > 0, HasDerivAt g (ell_deriv W π y t - ell_deriv W π y q) t := by
    intro t ht
    have h1 := ell_hasDerivAt W π (fun a => hpos a y) ht
    have h2 : HasDerivAt (fun s => ell_deriv W π y q * (s - q)) (ell_deriv W π y q) t := by
      simpa using ((hasDerivAt_id t).sub_const q).const_mul (ell_deriv W π y q)
    exact (h1.sub_const _).fun_sub h2
  have hgq : g q = 0 := by dsimp [g]; ring
  have hmono := ell_deriv_monotoneOn W hpos π y
  rcases le_total q u with hqu | huq
  · have hinc : MonotoneOn g (Set.Icc q u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc q u)
      · intro t ht
        exact (hg_deriv t (lt_of_lt_of_le hq ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hg_deriv t (lt_of_lt_of_le hq (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts : t ∈ Set.Icc q u := interior_subset ht
        have htp : 0 < t := lt_of_lt_of_le hq hts.1
        rw [(hg_deriv t htp).deriv]
        linarith [hmono hq htp hts.1]
    have hle := hinc (Set.left_mem_Icc.mpr hqu) (Set.right_mem_Icc.mpr hqu) hqu
    dsimp [g] at hle; linarith
  · have hdec : AntitoneOn g (Set.Icc u q) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc u q)
      · intro t ht
        exact (hg_deriv t (lt_of_lt_of_le hu ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hg_deriv t (lt_of_lt_of_le hu (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts : t ∈ Set.Icc u q := interior_subset ht
        have htp : 0 < t := lt_of_lt_of_le hu hts.1
        rw [(hg_deriv t htp).deriv]
        linarith [hmono htp hq hts.2]
    have hle := hdec (Set.left_mem_Icc.mpr huq) (Set.right_mem_Icc.mpr huq) huq
    dsimp [g] at hle; linarith

/-- Log-ratio Lipschitz bound in `q` (CU §1): `|ell(q₁) - ell(q₂)| ≤ L |ln(q₁ / q₂)|`. -/
lemma abs_ell_sub_ell_le_log_ratio {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (y : Y)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    |ell W π q₁ y - ell W π q₂ y| ≤ W.L * |Real.log (q₁ / q₂)| := by
  have hmono_aux : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ell W π a y - ell W π b y ≤ W.L * Real.log (b / a) := by
    intro a b ha hab
    let g : ℝ → ℝ := fun t => ell W π t y + W.L * Real.log t
    have hg_deriv : ∀ t > 0, HasDerivAt g (ell_deriv W π y t + W.L / t) t := by
      intro t ht
      have h1 := ell_hasDerivAt W π (fun x => hpos x y) ht
      have h2 := (Real.hasDerivAt_log ht.ne').const_mul W.L
      have h3 := h1.fun_add h2
      convert h3 using 1; ring
    have hg_inc : MonotoneOn g (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · intro t ht
        exact (hg_deriv t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hg_deriv t (lt_of_lt_of_le ha (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htp : 0 < t := lt_of_lt_of_le ha (interior_subset ht).1
        rw [(hg_deriv t htp).deriv]
        have hlb := (ell_deriv_bounds W hpos π y htp).1
        linarith [show -W.L / t + W.L / t = 0 by ring]
    have hle := hg_inc (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    have hb : 0 < b := lt_of_lt_of_le ha hab
    dsimp [g] at hle
    rw [Real.log_div hb.ne' ha.ne']
    linarith
  rcases le_total q₁ q₂ with hle | hle
  · have hdiff : 0 ≤ ell W π q₁ y - ell W π q₂ y :=
      sub_nonneg.mpr (ell_antitoneOn W hpos π y hq₁ hq₂ hle)
    rw [abs_of_nonneg hdiff]
    have hlog : Real.log (q₂ / q₁) = -Real.log (q₁ / q₂) := by
      rw [← Real.log_inv, inv_div]
    have hlog_nn : 0 ≤ Real.log (q₂ / q₁) :=
      Real.log_nonneg ((one_le_div hq₁).mpr hle)
    have habs : |Real.log (q₁ / q₂)| = Real.log (q₂ / q₁) := by
      rw [show Real.log (q₁ / q₂) = -Real.log (q₂ / q₁) by linarith, abs_neg, abs_of_nonneg hlog_nn]
    rw [habs]
    exact hmono_aux hq₁ hle
  · have hdiff : 0 ≤ ell W π q₂ y - ell W π q₁ y :=
      sub_nonneg.mpr (ell_antitoneOn W hpos π y hq₂ hq₁ hle)
    rw [abs_sub_comm, abs_of_nonneg hdiff]
    have hlog_nn : 0 ≤ Real.log (q₁ / q₂) :=
      Real.log_nonneg ((one_le_div hq₂).mpr hle)
    rw [abs_of_nonneg hlog_nn]
    exact hmono_aux hq₂ hle

/-- Uniform Lipschitz bound in `π` for all `q ≥ 1`:
    `|ell W π₁ q y - ell W π₂ q y| ≤ W.L * exp(W.L) * ∑ a, |π₁ a - π₂ a|`. -/
lemma abs_ell_sub_pi_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π₁ π₂ : Simplex X) {q : ℝ} (hq : 1 ≤ q) (y : Y) :
    |ell W π₁ q y - ell W π₂ q y| ≤ W.L * Real.exp W.L * ∑ a : X, |π₁ a - π₂ a| := by
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let S₁ := ∑ a : X, π₁ a * (W.prob a y) ^ (1 / q)
  let S₂ := ∑ a : X, π₂ a * (W.prob a y) ^ (1 / q)
  have hS_lo : ∀ (π : Simplex X), Real.exp (-W.L) ≤ ∑ a : X, π a * (W.prob a y) ^ (1 / q) := by
    intro π
    calc Real.exp (-W.L)
        = ∑ a : X, π a * Real.exp (-W.L) := by rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
      _ ≤ ∑ a : X, π a * (W.prob a y) ^ (1 / q) := by
          apply Finset.sum_le_sum; intro a _
          apply mul_le_mul_of_nonneg_left _ (π.nonneg a)
          rw [Real.rpow_def_of_pos (hpos a y)]
          apply Real.exp_le_exp.mpr
          have hlog_lo : -W.L ≤ Real.log (W.prob a y) := W.neg_L_le_log (hpos a y)
          have hlog_hi : Real.log (W.prob a y) ≤ 0 := W.log_prob_le_zero a y
          have hinv_le : 1 / q ≤ 1 := div_le_one_of_le₀ hq hqp.le
          have h1 : Real.log (W.prob a y) * 1 ≤ Real.log (W.prob a y) * (1 / q) :=
            mul_le_mul_of_nonpos_left hinv_le hlog_hi
          linarith
  have hS1_lo : Real.exp (-W.L) ≤ S₁ := hS_lo π₁
  have hS2_lo : Real.exp (-W.L) ≤ S₂ := hS_lo π₂
  have hS1_pos : 0 < S₁ := lt_of_lt_of_le (Real.exp_pos _) hS1_lo
  have hS2_pos : 0 < S₂ := lt_of_lt_of_le (Real.exp_pos _) hS2_lo
  -- Bound `|log S₁ - log S₂| ≤ exp(W.L) * |S₁ - S₂|` via `log(x / y) ≤ x / y - 1`.
  have hlog_lip : |Real.log S₁ - Real.log S₂| ≤ Real.exp W.L * |S₁ - S₂| := by
    have hone : ∀ {u v : ℝ}, Real.exp (-W.L) ≤ u → Real.exp (-W.L) ≤ v →
        Real.log u - Real.log v ≤ Real.exp W.L * |u - v| := by
      intro u v hu hv
      have hup : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
      have hvp : 0 < v := lt_of_lt_of_le (Real.exp_pos _) hv
      have h1 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hup hvp)
      rw [Real.log_div hup.ne' hvp.ne'] at h1
      have h2 : u / v - 1 = (u - v) / v := by field_simp [hvp.ne']
      rw [h2] at h1
      have h3 : (u - v) / v ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hvp.le
      have h4 : |u - v| / v ≤ |u - v| / Real.exp (-W.L) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (Real.exp_pos _) hv
      have h5 : |u - v| / Real.exp (-W.L) = Real.exp W.L * |u - v| := by
        rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
      linarith
    rw [abs_le]
    constructor
    · have h := hone hS2_lo hS1_lo
      rw [abs_sub_comm] at h; linarith
    · exact hone hS1_lo hS2_lo
  -- Bound `|S₁ - S₂| ≤ (W.L / q) * ∑ a, |π₁ a - π₂ a|` via `(W^{1/q} - 1)`.
  have hS_diff : S₁ - S₂ = ∑ a : X, (π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1) := by
    have h1 : ∀ a : X, (π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1) =
        π₁ a * (W.prob a y) ^ (1 / q) - π₂ a * (W.prob a y) ^ (1 / q) - (π₁ a - π₂ a) := fun a => by ring
    simp_rw [h1, Finset.sum_sub_distrib, π₁.sum_eq_one, π₂.sum_eq_one, sub_self, sub_zero]
    rfl
  have hterm_bd : ∀ a : X, |(W.prob a y) ^ (1 / q) - 1| ≤ W.L / q := by
    intro a
    rw [Real.rpow_def_of_pos (hpos a y)]
    have hle1 : Real.exp (Real.log (W.prob a y) * (1 / q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (W.log_prob_le_zero a y) (by positivity))
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    have hexp := Real.add_one_le_exp (Real.log (W.prob a y) * (1 / q))
    have hlog_lo : -(W.L / q) ≤ Real.log (W.prob a y) * (1 / q) := by
      rw [← neg_div, mul_one_div]
      exact div_le_div_of_nonneg_right (W.neg_L_le_log (hpos a y)) hqp.le
    linarith
  have hS_abs : |S₁ - S₂| ≤ (W.L / q) * ∑ a : X, |π₁ a - π₂ a| := by
    rw [hS_diff]
    calc |∑ a : X, (π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1)|
        ≤ ∑ a : X, |(π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : X, |π₁ a - π₂ a| * (W.L / q) := by
          apply Finset.sum_le_sum; intro a _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hterm_bd a) (abs_nonneg _)
      _ = (W.L / q) * ∑ a : X, |π₁ a - π₂ a| := by rw [← Finset.sum_mul, mul_comm]
  unfold ell
  change |q * Real.log S₁ - q * Real.log S₂| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos hqp]
  have h1 := mul_le_mul_of_nonneg_left hlog_lip hqp.le
  have h2 := mul_le_mul_of_nonneg_left hS_abs (mul_nonneg hqp.le (Real.exp_pos W.L).le)
  have hEq : q * Real.exp W.L * ((W.L / q) * ∑ a : X, |π₁ a - π₂ a|) =
      W.L * Real.exp W.L * ∑ a : X, |π₁ a - π₂ a| := by field_simp [hqp.ne']
  linarith

/-! ### 4. Properties of `f_price` and `F_gain` (CU §1) -/

lemma f_price_pure {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (a₀ : X) (Q : Simplex Y) {q : ℝ} (hq : q ≠ 0) :
    f_price W (Simplex.pure a₀) Q q = ∑ y : Y, Q y * Real.log (W.prob a₀ y) := by
  unfold f_price
  apply Finset.sum_congr rfl; intro y _
  rw [ell_pure W a₀ hq (hpos a₀ y)]

lemma f_price_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y) {q : ℝ} (hq : 0 < q) :
    -W.L ≤ f_price W π Q q ∧ f_price W π Q q ≤ 0 := by
  unfold f_price
  constructor
  · calc -W.L = ∑ y : Y, Q y * (-W.L) := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]
      _ ≤ ∑ y : Y, Q y * ell W π q y :=
          Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ell_bounds W hpos π hq y).1 (Q.nonneg y))
  · exact Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y) (ell_bounds W hpos π hq y).2)

lemma f_price_antitone {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) :
    f_price W π Q q₂ ≤ f_price W π Q q₁ := by
  unfold f_price
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hle
  exact Finset.sum_le_sum (fun y _ =>
    mul_le_mul_of_nonneg_left (ell_antitoneOn W hpos π y hq₁ hq₂ hle) (Q.nonneg y))

lemma f_price_ge_f_inf {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y) {q : ℝ} (hq : 0 < q) :
    f_inf W π Q ≤ f_price W π Q q := by
  unfold f_inf f_price
  exact Finset.sum_le_sum (fun y _ =>
    mul_le_mul_of_nonneg_left (ell_ge_ell_inf W hpos π hq y) (Q.nonneg y))

lemma f_price_sub_f_inf_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y) {q : ℝ} (hq : 0 < q) :
    f_price W π Q q - f_inf W π Q ≤ W.L ^ 2 / (2 * q) := by
  unfold f_price f_inf
  rw [← Finset.sum_sub_distrib]
  calc ∑ y : Y, (Q y * ell W π q y - Q y * ell_inf W π y)
      = ∑ y : Y, Q y * (ell W π q y - ell_inf W π y) := by
        apply Finset.sum_congr rfl; intro y _; ring
    _ ≤ ∑ y : Y, Q y * (W.L ^ 2 / (2 * q)) :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ell_sub_ell_inf_le W hpos π hq y) (Q.nonneg y))
    _ = W.L ^ 2 / (2 * q) := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]

lemma f_price_lipschitz_in_Q {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q₁ Q₂ : Simplex Y)
    {q : ℝ} (hq : 0 < q) :
    |f_price W π Q₁ q - f_price W π Q₂ q| ≤ W.L * ∑ y : Y, |Q₁ y - Q₂ y| := by
  unfold f_price
  rw [← Finset.sum_sub_distrib]
  calc |∑ y : Y, (Q₁ y * ell W π q y - Q₂ y * ell W π q y)|
      = |∑ y : Y, (Q₁ y - Q₂ y) * ell W π q y| := by
        congr 1; apply Finset.sum_congr rfl; intro y _; ring
    _ ≤ ∑ y : Y, |(Q₁ y - Q₂ y) * ell W π q y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : Y, |Q₁ y - Q₂ y| * W.L := by
        apply Finset.sum_le_sum; intro y _
        rw [abs_mul]
        have hbd := ell_bounds W hpos π hq y
        have habs : |ell W π q y| ≤ W.L := abs_le.mpr ⟨hbd.1, by linarith [hbd.2, W.L_nonneg]⟩
        exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = W.L * ∑ y : Y, |Q₁ y - Q₂ y| := by rw [← Finset.sum_mul, mul_comm]

lemma f_price_lipschitz_in_pi {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π₁ π₂ : Simplex X) (Q : Simplex Y)
    {q : ℝ} (hq : 1 ≤ q) :
    |f_price W π₁ Q q - f_price W π₂ Q q| ≤ W.L * Real.exp W.L * ∑ a : X, |π₁ a - π₂ a| := by
  unfold f_price
  rw [← Finset.sum_sub_distrib]
  calc |∑ y : Y, (Q y * ell W π₁ q y - Q y * ell W π₂ q y)|
      = |∑ y : Y, Q y * (ell W π₁ q y - ell W π₂ q y)| := by
        congr 1; apply Finset.sum_congr rfl; intro y _; ring
    _ ≤ ∑ y : Y, |Q y * (ell W π₁ q y - ell W π₂ q y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : Y, Q y * (W.L * Real.exp W.L * ∑ a : X, |π₁ a - π₂ a|) := by
        apply Finset.sum_le_sum; intro y _
        rw [abs_mul, abs_of_nonneg (Q.nonneg y)]
        exact mul_le_mul_of_nonneg_left (abs_ell_sub_pi_le W hpos π₁ π₂ hq y) (Q.nonneg y)
    _ = W.L * Real.exp W.L * ∑ a : X, |π₁ a - π₂ a| := by
        rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]

lemma f_price_hasDerivAt {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {q : ℝ} (hq : 0 < q) :
    HasDerivAt (f_price W π Q) (f_price_deriv W π Q q) q := by
  unfold f_price f_price_deriv
  simpa using HasDerivAt.fun_sum (u := Finset.univ)
    (fun y _ => (ell_hasDerivAt W π (fun a => hpos a y) hq).const_mul (Q y))

lemma f_price_deriv_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {q : ℝ} (hq : 0 < q) :
    -W.L / q ≤ f_price_deriv W π Q q ∧ f_price_deriv W π Q q ≤ 0 := by
  unfold f_price_deriv
  constructor
  · calc -W.L / q = ∑ y : Y, Q y * (-W.L / q) := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]
      _ ≤ ∑ y : Y, Q y * ell_deriv W π y q :=
          Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ell_deriv_bounds W hpos π y hq).1 (Q.nonneg y))
  · exact Finset.sum_nonpos (fun y _ =>
      mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y) (ell_deriv_bounds W hpos π y hq).2)

lemma f_price_tangent_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    f_price W π Q q + f_price_deriv W π Q q * (u - q) ≤ f_price W π Q u := by
  unfold f_price f_price_deriv
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro y _
  have h := mul_le_mul_of_nonneg_left (ell_tangent_le W hpos π y hq hu) (Q.nonneg y)
  linarith

lemma f_price_sub_mul_deriv_nonpos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {q : ℝ} (hq : 0 < q) :
    f_price W π Q q - q * f_price_deriv W π Q q ≤ 0 := by
  unfold f_price f_price_deriv
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonpos; intro y _
  have hEq : Q y * ell W π q y - q * (Q y * ell_deriv W π y q) = Q y * Z_y_deriv W π y (1 / q) := by
    rw [ell_eq_mul_Z_y]; unfold ell_deriv; field_simp [hq.ne']; ring
  rw [hEq]
  exact mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y) (Z_y_deriv_bounds W hpos π y (1 / q)).2

/-- `F_gain_test`: for `q ≥ 1` and `b ≥ 0`, `F_gain W π Q b - q * b ≤ f_price W π Q q`. -/
theorem F_gain_test {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {q b : ℝ} (hq : 1 ≤ q) (hb : 0 ≤ b) :
    F_gain W π Q b - q * b ≤ f_price W π Q q :=
  RateChecks.Records.gain_test W.L_nonneg
    (fun _ hu => (f_price_bounds W hpos π Q (lt_of_lt_of_le zero_lt_one hu)).1) hb hq

/-- `F_gain_bounds`: for `b ≥ 0`, `-W.L ≤ F_gain W π Q b ≤ 0`. -/
theorem F_gain_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {b : ℝ} (hb : 0 ≤ b) :
    -W.L ≤ F_gain W π Q b ∧ F_gain W π Q b ≤ 0 :=
  RateChecks.Records.gain_bounds W.L_nonneg
    (fun _ hu => (f_price_bounds W hpos π Q (lt_of_lt_of_le zero_lt_one hu)).1) hb

lemma F_gain_lower {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (Q : Simplex Y) {b z : ℝ}
    (hz : z ≤ 0) (hs : ∀ u ≥ 1, z ≤ f_price W π Q u + u * b) :
    z ≤ F_gain W π Q b :=
  RateChecks.Records.gain_lower hz hs

/-- `F_gain` is nondecreasing in `b ≥ 0`. -/
lemma F_gain_mono_b {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hle : b₁ ≤ b₂) :
    F_gain W π Q b₁ ≤ F_gain W π Q b₂ :=
  RateChecks.Records.gain_mono W.L_nonneg
    (fun _ hu => (f_price_bounds W hpos π Q (lt_of_lt_of_le zero_lt_one hu)).1) hb₁ hle

/-- At `b = 0`, `F_gain W π Q 0 = f_inf W π Q`. -/
lemma F_gain_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y) :
    F_gain W π Q 0 = f_inf W π Q := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set ε := F_gain W π Q 0 - f_inf W π Q
    have hε : 0 < ε := sub_pos.mpr hlt
    let q : ℝ := max 1 (W.L ^ 2 / ε)
    have hq1 : 1 ≤ q := le_max_left _ _
    have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have htest := F_gain_test W hpos π Q hq1 le_rfl
    have hvar := f_price_sub_f_inf_le W hpos π Q hqp
    have hq_ge : W.L ^ 2 / ε ≤ q := le_max_right _ _
    have hbound : W.L ^ 2 / (2 * q) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : W.L ^ 2 ≤ q * ε := (div_le_iff₀ hε).mp hq_ge
      linarith
    linarith
  · apply F_gain_lower
    · unfold f_inf
      exact Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y)
        (ell_inf_bounds W hpos π y).2)
    · intro u hu
      have h := f_price_ge_f_inf W hpos π Q (lt_of_lt_of_le zero_lt_one hu)
      linarith

/-- Modulus of continuity of `F_gain` in `b` (via `RateChecks.Records.gain_modulus`). -/
theorem F_gain_modulus {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {b₁ b₂ T : ℝ} (hb₁ : 0 ≤ b₁) (hle : b₁ ≤ b₂) (hT : 1 ≤ T) :
    F_gain W π Q b₂ - F_gain W π Q b₁ ≤ T * (b₂ - b₁) + W.L ^ 2 / (2 * T) := by
  have hTp : 0 < T := lt_of_lt_of_le zero_lt_one hT
  refine RateChecks.Records.gain_modulus W.L_nonneg
    (fun u hu => (f_price_bounds W hpos π Q (lt_of_lt_of_le zero_lt_one hu)).1)
    hb₁ hle hT (by positivity) ?_
  intro u hu
  have h1 := f_price_sub_f_inf_le W hpos π Q hTp
  have h2 := f_price_ge_f_inf W hpos π Q (lt_of_lt_of_le hTp hu)
  linarith

/-- Joint concavity of `F_gain` in `(Q, b)` (binary convex combination). -/
lemma F_gain_concave_Qb {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X)
    (Q₁ Q₂ : Simplex Y) {b₁ b₂ t : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Qt : Simplex Y :=
      { val := fun y => t * Q₁ y + (1 - t) * Q₂ y
        nonneg := fun y => add_nonneg (mul_nonneg ht.1 (Q₁.nonneg y))
          (mul_nonneg (sub_nonneg.mpr ht.2) (Q₂.nonneg y))
        sum_eq_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Q₁.sum_eq_one, Q₂.sum_eq_one]; ring }
    t * F_gain W π Q₁ b₁ + (1 - t) * F_gain W π Q₂ b₂ ≤
      F_gain W π Qt (t * b₁ + (1 - t) * b₂) := by
  dsimp only
  have hcomb : f_price W π
      { val := fun y => t * Q₁ y + (1 - t) * Q₂ y
        nonneg := fun y => add_nonneg (mul_nonneg ht.1 (Q₁.nonneg y))
          (mul_nonneg (sub_nonneg.mpr ht.2) (Q₂.nonneg y))
        sum_eq_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Q₁.sum_eq_one, Q₂.sum_eq_one]; ring } =
      fun u => t * f_price W π Q₁ u + (1 - t) * f_price W π Q₂ u := by
    funext u; unfold f_price
    have h : ∀ y : Y, (t * Q₁ y + (1 - t) * Q₂ y) * ell W π u y =
        t * (Q₁ y * ell W π u y) + (1 - t) * (Q₂ y * ell W π u y) := fun y => by ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold F_gain
  rw [hcomb]
  exact RateChecks.Records.gain_concave W.L_nonneg
    (fun _ hu => (f_price_bounds W hpos π Q₁ (lt_of_lt_of_le zero_lt_one hu)).1)
    (fun _ hu => (f_price_bounds W hpos π Q₂ (lt_of_lt_of_le zero_lt_one hu)).1)
    hb₁ hb₂ ht

/-- Finite-sum Jensen concavity of `F_gain` in `(Q, b)`. -/
lemma F_gain_concave_sum {X Y ι : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype ι]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X)
    (w : Simplex ι) (Qs : ι → Simplex Y) (bs : ι → ℝ) (hbs : ∀ i, 0 ≤ bs i) :
    let Qavg : Simplex Y :=
      { val := fun y => ∑ i : ι, w i * Qs i y
        nonneg := fun y => Finset.sum_nonneg (fun i _ => mul_nonneg (w.nonneg i) ((Qs i).nonneg y))
        sum_eq_one := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (Qs _).sum_eq_one, mul_one, w.sum_eq_one] }
    ∑ i : ι, w i * F_gain W π (Qs i) (bs i) ≤ F_gain W π Qavg (∑ i : ι, w i * bs i) := by
  dsimp only
  apply F_gain_lower
  · exact Finset.sum_nonpos (fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (w.nonneg i) (F_gain_bounds W hpos π (Qs i) (hbs i)).2)
  · intro u hu
    calc ∑ i : ι, w i * F_gain W π (Qs i) (bs i)
        ≤ ∑ i : ι, w i * (f_price W π (Qs i) u + u * bs i) := by
          apply Finset.sum_le_sum; intro i _
          have ht := F_gain_test W hpos π (Qs i) hu (hbs i)
          exact mul_le_mul_of_nonneg_left (by linarith) (w.nonneg i)
      _ = f_price W π
            { val := fun y => ∑ i : ι, w i * Qs i y
              nonneg := fun y => Finset.sum_nonneg (fun i _ => mul_nonneg (w.nonneg i) ((Qs i).nonneg y))
              sum_eq_one := by
                rw [Finset.sum_comm]
                simp_rw [← Finset.mul_sum, (Qs _).sum_eq_one, mul_one, w.sum_eq_one] } u +
            u * ∑ i : ι, w i * bs i := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · unfold f_price
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            apply Finset.sum_congr rfl; intro i _; ring
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring

private lemma abs_gain_sub_gain_le {f₁ f₂ : ℝ → ℝ} {L C b : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hf₁ : ∀ u ≥ 1, -L ≤ f₁ u) (hf₂ : ∀ u ≥ 1, -L ≤ f₂ u)
    (hdiff : ∀ u ≥ 1, |f₁ u - f₂ u| ≤ C) :
    |RateChecks.Records.gain f₁ b - RateChecks.Records.gain f₂ b| ≤ C := by
  have hone : ∀ {g₁ g₂ : ℝ → ℝ}, (∀ u ≥ 1, -L ≤ g₁ u) → (∀ u ≥ 1, -L ≤ g₂ u) →
      (∀ u ≥ 1, g₁ u - g₂ u ≤ C) →
      RateChecks.Records.gain g₁ b - RateChecks.Records.gain g₂ b ≤ C := by
    intro g₁ g₂ hg₁ hg₂ hd
    rw [sub_le_iff_le_add]
    have hle : RateChecks.Records.gain g₁ b - C ≤ RateChecks.Records.gain g₂ b := by
      apply RateChecks.Records.gain_lower
      · linarith [(RateChecks.Records.gain_bounds hL hg₁ hb).2]
      · intro u hu
        have ht := RateChecks.Records.gain_test hL hg₁ hb hu
        have hdu := hd u hu
        linarith
    linarith
  rw [abs_le]
  constructor
  · have h := hone hf₂ hf₁ (fun u hu => by linarith [(abs_le.mp (hdiff u hu)).1])
    linarith
  · exact hone hf₁ hf₂ (fun u hu => (abs_le.mp (hdiff u hu)).2)

lemma F_gain_lipschitz_in_Q {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q₁ Q₂ : Simplex Y)
    {b : ℝ} (hb : 0 ≤ b) :
    |F_gain W π Q₁ b - F_gain W π Q₂ b| ≤ W.L * ∑ y : Y, |Q₁ y - Q₂ y| := by
  apply abs_gain_sub_gain_le W.L_nonneg
    (mul_nonneg W.L_nonneg (Finset.sum_nonneg (fun y _ => abs_nonneg _))) hb
  · intro u hu; exact (f_price_bounds W hpos π Q₁ (lt_of_lt_of_le zero_lt_one hu)).1
  · intro u hu; exact (f_price_bounds W hpos π Q₂ (lt_of_lt_of_le zero_lt_one hu)).1
  · intro u hu; exact f_price_lipschitz_in_Q W hpos π Q₁ Q₂ (lt_of_lt_of_le zero_lt_one hu)

lemma F_gain_lipschitz_in_pi {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π₁ π₂ : Simplex X) (Q : Simplex Y)
    {b : ℝ} (hb : 0 ≤ b) :
    |F_gain W π₁ Q b - F_gain W π₂ Q b| ≤ W.L * Real.exp W.L * ∑ a : X, |π₁ a - π₂ a| := by
  apply abs_gain_sub_gain_le W.L_nonneg
    (mul_nonneg (mul_nonneg W.L_nonneg (Real.exp_pos _).le)
      (Finset.sum_nonneg (fun a _ => abs_nonneg _))) hb
  · intro u hu; exact (f_price_bounds W hpos π₁ Q (lt_of_lt_of_le zero_lt_one hu)).1
  · intro u hu; exact (f_price_bounds W hpos π₂ Q (lt_of_lt_of_le zero_lt_one hu)).1
  · intro u hu; exact f_price_lipschitz_in_pi W hpos π₁ π₂ Q hu

/-- **CU §1 Eq. (1) Exact Fenchel Duality**:
    for every `q ≥ 1`, `max_{0 ≤ b ≤ L} (F_gain W π Q b - q * b) = f_price W π Q q`,
    attained at `b = -f_price_deriv W π Q q ∈ [0, W.L / q] ⊆ [0, W.L]`. -/
theorem F_gain_exact_dual {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {q : ℝ} (hq : 1 ≤ q) :
    IsGreatest ((fun b => F_gain W π Q b - q * b) '' Set.Icc 0 W.L) (f_price W π Q q) := by
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let b : ℝ := -f_price_deriv W π Q q
  have hbd := f_price_deriv_bounds W hpos π Q hqp
  have hb0 : 0 ≤ b := by dsimp [b]; linarith [hbd.2]
  have hb_div : b ≤ W.L / q := by dsimp [b]; linarith [hbd.1, neg_div q W.L]
  have hbL : b ≤ W.L := hb_div.trans (div_le_self W.L_nonneg hq)
  have hz : f_price W π Q q + q * b ≤ 0 := by
    dsimp [b]
    have h := f_price_sub_mul_deriv_nonpos W hpos π Q hqp
    linarith
  have hs : ∀ u ≥ 1, f_price W π Q q - b * (u - q) ≤ f_price W π Q u := by
    intro u hu
    dsimp [b]
    have h := f_price_tangent_le W hpos π Q hqp (lt_of_lt_of_le zero_lt_one hu)
    linarith
  exact RateChecks.Records.gain_dual W.L_nonneg
    (fun u hu => (f_price_bounds W hpos π Q (lt_of_lt_of_le zero_lt_one hu)).1)
    hq ⟨hb0, hbL⟩ hz hs

/-- Explicit witness form of CU §1 Eq. (1): `b = -f_price_deriv W π Q q ∈ [0, W.L / q]`
    achieves `F_gain W π Q b - q * b = f_price W π Q q`. -/
theorem F_gain_exact_dual_exists {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {q : ℝ} (hq : 1 ≤ q) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ W.L / q ∧ b ≤ W.L ∧ F_gain W π Q b - q * b = f_price W π Q q := by
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let b : ℝ := -f_price_deriv W π Q q
  have hbd := f_price_deriv_bounds W hpos π Q hqp
  have hb0 : 0 ≤ b := by dsimp [b]; linarith [hbd.2]
  have hb_div : b ≤ W.L / q := by dsimp [b]; linarith [hbd.1, neg_div q W.L]
  have hbL : b ≤ W.L := hb_div.trans (div_le_self W.L_nonneg hq)
  have hz : f_price W π Q q + q * b ≤ 0 := by
    dsimp [b]; linarith [f_price_sub_mul_deriv_nonpos W hpos π Q hqp]
  have hs : ∀ u ≥ 1, f_price W π Q q - b * (u - q) ≤ f_price W π Q u := by
    intro u hu; dsimp [b]
    linarith [f_price_tangent_le W hpos π Q hqp (lt_of_lt_of_le zero_lt_one hu)]
  refine ⟨b, hb0, hb_div, hbL, ?_⟩
  exact RateChecks.Records.gain_support W.L_nonneg
    (fun u hu => (f_price_bounds W hpos π Q (lt_of_lt_of_le zero_lt_one hu)).1)
    hb0 hq hz hs

/-! ### 5. CU §4 Auxiliary Smooth Barrier `psi` and Slope `q_deriv` -/

/-- CU §4 three-piece `C^1` convex barrier function `ψ(t)` with parameters `P = 1/η`, `σ = η^2`. -/
noncomputable def psi (η : ℝ) (t : ℝ) : ℝ :=
  let P := 1 / η
  let σ := η ^ 2
  let t₁ := σ * (1 - 1 / P)
  if t ≤ 0 then t
  else if t ≤ t₁ then -σ * Real.log (1 - t / σ)
  else σ * Real.log P + P * (t - t₁)

/-- Derivative `q(t) = ψ'(t)` of the CU §4 barrier. -/
noncomputable def q_deriv (η : ℝ) (t : ℝ) : ℝ :=
  let P := 1 / η
  let σ := η ^ 2
  let t₁ := σ * (1 - 1 / P)
  if t ≤ 0 then 1
  else if t ≤ t₁ then (1 - t / σ)⁻¹
  else P

lemma q_deriv_bounds {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    1 ≤ q_deriv η t ∧ q_deriv η t ≤ 1 / η := by
  have hP : 1 < 1 / η := (one_lt_div hη0).mpr hη1
  have hσ : 0 < η ^ 2 := sq_pos_of_pos hη0
  have ht1_eq : η ^ 2 * (1 - 1 / (1 / η)) = η ^ 2 * (1 - η) := by rw [one_div_one_div]
  unfold q_deriv
  dsimp only
  split_ifs with h1 h2
  · exact ⟨le_rfl, hP.le⟩
  · push Not at h1
    have hpos_den : η ≤ 1 - t / η ^ 2 := by
      have ht2 : t ≤ η ^ 2 * (1 - η) := by rwa [ht1_eq] at h2
      have hdiv : t / η ^ 2 ≤ 1 - η := (div_le_iff₀ hσ).mpr (by linarith)
      linarith
    have hden_le : 1 - t / η ^ 2 ≤ 1 := by
      have : 0 < t / η ^ 2 := div_pos h1 hσ
      linarith
    have hden_pos : 0 < 1 - t / η ^ 2 := lt_of_lt_of_le hη0 hpos_den
    constructor
    · exact (one_le_inv₀ hden_pos).mpr hden_le
    · rw [one_div]; exact inv_anti₀ hη0 hpos_den
  · exact ⟨hP.le, le_rfl⟩

lemma q_deriv_eq_clamped {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (x : ℝ) :
    q_deriv η x = (1 - max 0 (min x (η ^ 2 * (1 - 1 / (1 / η)))) / η ^ 2)⁻¹ := by
  set t₁ := η ^ 2 * (1 - 1 / (1 / η))
  have ht1_pos : 0 < t₁ := by
    dsimp [t₁]; rw [one_div_one_div]; exact mul_pos (sq_pos_of_pos hη0) (sub_pos.mpr hη1)
  unfold q_deriv; dsimp only
  split_ifs with h1 h2
  · have : max 0 (min x t₁) = 0 := max_eq_left (min_le_of_left_le h1)
    rw [this]; norm_num
  · push Not at h1
    have : max 0 (min x t₁) = x := by rw [min_eq_left h2, max_eq_right h1.le]
    rw [this]
  · push Not at h2
    have : max 0 (min x t₁) = t₁ := by rw [min_eq_right h2.le, max_eq_right ht1_pos.le]
    rw [this]
    dsimp [t₁]
    rw [one_div_one_div]
    have hEq : 1 - η ^ 2 * (1 - η) / η ^ 2 = η := by field_simp [hη0.ne']; ring
    rw [hEq, one_div]

lemma q_deriv_mono {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : Monotone (q_deriv η) := by
  intro u v huv
  have hσ : 0 < η ^ 2 := sq_pos_of_pos hη0
  set t₁ := η ^ 2 * (1 - 1 / (1 / η))
  have ht1_eq : t₁ = η ^ 2 * (1 - η) := by dsimp [t₁]; rw [one_div_one_div]
  have ht1_pos : 0 < t₁ := by rw [ht1_eq]; exact mul_pos hσ (sub_pos.mpr hη1)
  rw [q_deriv_eq_clamped hη0 hη1 u, q_deriv_eq_clamped hη0 hη1 v]
  have hv_le : max 0 (min v t₁) ≤ t₁ := max_le ht1_pos.le (min_le_right _ _)
  have hv_den : 0 < 1 - max 0 (min v t₁) / η ^ 2 := by
    have hv' : max 0 (min v t₁) ≤ η ^ 2 * (1 - η) := by rwa [← ht1_eq]
    have hdiv : max 0 (min v t₁) / η ^ 2 ≤ 1 - η := (div_le_iff₀ hσ).mpr (by linarith)
    linarith
  have hmono_c : max 0 (min u t₁) ≤ max 0 (min v t₁) :=
    max_le_max_left 0 (min_le_min_right t₁ huv)
  exact inv_anti₀ hv_den (by
    change 1 - max 0 (min v t₁) / η ^ 2 ≤ 1 - max 0 (min u t₁) / η ^ 2
    linarith [div_le_div_of_nonneg_right hmono_c hσ.le])

lemma q_deriv_lipschitz {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (u v : ℝ) :
    |q_deriv η u - q_deriv η v| ≤ (1 / η) ^ 2 / η ^ 2 * |u - v| := by
  have hσ : 0 < η ^ 2 := sq_pos_of_pos hη0
  have ht1_pos : 0 < η ^ 2 * (1 - 1 / (1 / η)) := by
    rw [one_div_one_div]; exact mul_pos hσ (sub_pos.mpr hη1)
  have hlip_le : ∀ {a b : ℝ}, a ≤ b →
      q_deriv η b - q_deriv η a ≤ (1 / η) ^ 2 / η ^ 2 * (b - a) := by
    intro a b hab
    set t₁ := η ^ 2 * (1 - 1 / (1 / η))
    set a' := max 0 (min a t₁)
    set b' := max 0 (min b t₁)
    rw [q_deriv_eq_clamped hη0 hη1 a, q_deriv_eq_clamped hη0 hη1 b]
    have ha'_le : a' ≤ t₁ := max_le ht1_pos.le (min_le_right _ _)
    have hb'_le : b' ≤ t₁ := max_le ht1_pos.le (min_le_right _ _)
    have ha'_den : η ≤ 1 - a' / η ^ 2 := by
      have : a' ≤ η ^ 2 * (1 - η) := by simpa [t₁, one_div_one_div] using ha'_le
      have hdiv : a' / η ^ 2 ≤ 1 - η := (div_le_iff₀ hσ).mpr (by linarith)
      linarith
    have hb'_den : η ≤ 1 - b' / η ^ 2 := by
      have : b' ≤ η ^ 2 * (1 - η) := by simpa [t₁, one_div_one_div] using hb'_le
      have hdiv : b' / η ^ 2 ≤ 1 - η := (div_le_iff₀ hσ).mpr (by linarith)
      linarith
    have hda : 0 < 1 - a' / η ^ 2 := lt_of_lt_of_le hη0 ha'_den
    have hdb : 0 < 1 - b' / η ^ 2 := lt_of_lt_of_le hη0 hb'_den
    have hdiff_id : (1 - b' / η ^ 2)⁻¹ - (1 - a' / η ^ 2)⁻¹ =
        (b' - a') / (η ^ 2 * (1 - a' / η ^ 2) * (1 - b' / η ^ 2)) := by
      have hsub : (1 - a' / η ^ 2) - (1 - b' / η ^ 2) = (b' - a') / η ^ 2 := by ring
      rw [inv_sub_inv hdb.ne' hda.ne', hsub, div_div, mul_comm (1 - b' / η ^ 2), mul_assoc]
    rw [hdiff_id]
    have hba'_nn : 0 ≤ b' - a' := by
      have : min a t₁ ≤ min b t₁ := min_le_min_right t₁ hab
      linarith [max_le_max_left 0 this]
    have hba'_le : b' - a' ≤ b - a := by
      have hmin_le : min b t₁ - min a t₁ ≤ b - a := by
        rcases le_total a t₁ with ha | ha <;> rcases le_total b t₁ with hb | hb
        · rw [min_eq_left ha, min_eq_left hb]
        · rw [min_eq_left ha, min_eq_right hb]; linarith
        · rw [min_eq_right ha, min_eq_left hb]; linarith
        · rw [min_eq_right ha, min_eq_right hb]; linarith
      have hmax_le : ∀ {x y : ℝ}, x ≤ y → max 0 y - max 0 x ≤ y - x := by
        intro x y hxy
        rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
        · rw [max_eq_left hx, max_eq_left hy]; linarith
        · rw [max_eq_left hx, max_eq_right hy]; linarith
        · rw [max_eq_right hx, max_eq_left hy]; linarith
        · rw [max_eq_right hx, max_eq_right hy]
      exact (hmax_le (min_le_min_right t₁ hab)).trans hmin_le
    have hden_ge : η ^ 2 * η ^ 2 ≤ η ^ 2 * (1 - a' / η ^ 2) * (1 - b' / η ^ 2) := by
      have hprod : η ^ 2 ≤ (1 - a' / η ^ 2) * (1 - b' / η ^ 2) := by nlinarith
      nlinarith
    calc (b' - a') / (η ^ 2 * (1 - a' / η ^ 2) * (1 - b' / η ^ 2))
        ≤ (b' - a') / (η ^ 2 * η ^ 2) :=
          div_le_div_of_nonneg_left hba'_nn (by positivity) hden_ge
      _ ≤ (b - a) / (η ^ 2 * η ^ 2) :=
          div_le_div_of_nonneg_right hba'_le (by positivity)
      _ = (1 / η) ^ 2 / η ^ 2 * (b - a) := by field_simp [hη0.ne']
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (q_deriv_mono hη0 hη1 huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hlip_le huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (q_deriv_mono hη0 hη1 hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hlip_le hvu

lemma psi_hasDerivAt {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    HasDerivAt (psi η) (q_deriv η t) t := by
  have hσ : 0 < η ^ 2 := sq_pos_of_pos hη0
  set t₁ : ℝ := η ^ 2 * (1 - 1 / (1 / η))
  have ht1_eq : t₁ = η ^ 2 * (1 - η) := by dsimp [t₁]; rw [one_div_one_div]
  have ht1_pos : 0 < t₁ := by rw [ht1_eq]; exact mul_pos hσ (sub_pos.mpr hη1)
  let f₁ : ℝ → ℝ := fun s => s
  let f₂ : ℝ → ℝ := fun s => -(η ^ 2) * Real.log (1 - s / η ^ 2)
  let f₃ : ℝ → ℝ := fun s => η ^ 2 * Real.log (1 / η) + (1 / η) * (s - t₁)
  have hf1_d : ∀ s, HasDerivAt f₁ 1 s := fun s => hasDerivAt_id s
  have hf2_d : ∀ s < η ^ 2, HasDerivAt f₂ ((1 - s / η ^ 2)⁻¹) s := by
    intro s hs
    have hden : 0 < 1 - s / η ^ 2 := by
      have : s / η ^ 2 < 1 := (div_lt_one hσ).mpr hs
      linarith
    have hinner : HasDerivAt (fun u => 1 - u / η ^ 2) (-(1 / η ^ 2)) s := by
      have h := ((hasDerivAt_id s).div_const (η ^ 2)).const_sub 1
      convert h using 1
      funext u; rfl
    have hlog := (hinner.log hden.ne').const_mul (-(η ^ 2))
    convert hlog using 1
    field_simp [hσ.ne', hden.ne']
  have hf3_d : ∀ s, HasDerivAt f₃ (1 / η) s := by
    intro s
    have h := (((hasDerivAt_id s).sub_const t₁).const_mul (1 / η)).const_add (η ^ 2 * Real.log (1 / η))
    simpa [f₃] using h
  have ht1_lt : t₁ < η ^ 2 := by rw [ht1_eq]; nlinarith
  -- Glue left/right derivatives at both knots and use open intervals away from knots.
  have hval_t1 : f₂ t₁ = f₃ t₁ := by
    dsimp [f₂, f₃]
    have hsub : 1 - t₁ / η ^ 2 = η := by rw [ht1_eq]; field_simp [hη0.ne']; ring
    rw [hsub, sub_self, mul_zero, add_zero, one_div, Real.log_inv]
    ring
  have hderiv_t1 : (1 - t₁ / η ^ 2)⁻¹ = 1 / η := by
    have hsub : 1 - t₁ / η ^ 2 = η := by rw [ht1_eq]; field_simp [hη0.ne']; ring
    rw [hsub, one_div]
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hq : q_deriv η t = 1 := by unfold q_deriv; simp [ht0.le]
    rw [hq]
    refine (hf1_d t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht0] with s hs
    unfold psi; simp [hs.le, f₁]
  · have hq : q_deriv η 0 = 1 := by unfold q_deriv; simp
    rw [hq]
    have hleft : HasDerivWithinAt (psi η) 1 (Set.Iic 0) 0 := by
      refine (hf1_d 0).hasDerivWithinAt.congr ?_ ?_
      · intro s hs; unfold psi; simp [Set.mem_Iic.mp hs, f₁]
      · unfold psi; simp [f₁]
    have hright : HasDerivWithinAt (psi η) 1 (Set.Ici 0) 0 := by
      have hd2 : HasDerivWithinAt f₂ 1 (Set.Ici 0) 0 := by
        simpa using (hf2_d 0 hσ).hasDerivWithinAt
      refine hd2.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds ht1_pos))] with s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hsp
        · unfold psi; simp [f₂]
        · unfold psi
          have hns : ¬ (s ≤ 0) := not_le_of_gt hsp
          have hlt : s ≤ t₁ := hs.2.le
          simp only [hns, ↓reduceIte]
          change (if s ≤ t₁ then f₂ s else f₃ s) = f₂ s
          simp [hlt]
      · unfold psi; simp [f₂]
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · rcases lt_trichotomy t t₁ with htt1 | rfl | htt1
    · have hq : q_deriv η t = (1 - t / η ^ 2)⁻¹ := by
        unfold q_deriv
        have h1 : ¬ (t ≤ 0) := not_le_of_gt ht0
        simp only [h1, ↓reduceIte]
        change (if t ≤ t₁ then (1 - t / η ^ 2)⁻¹ else 1 / η) = _
        simp [htt1.le]
      rw [hq]
      refine (hf2_d t (lt_trans htt1 ht1_lt)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 htt1] with s hs
      unfold psi
      have h1 : ¬ (s ≤ 0) := not_le_of_gt hs.1
      simp only [h1, ↓reduceIte]
      change (if s ≤ t₁ then f₂ s else f₃ s) = f₂ s
      simp [hs.2.le]
    · have hq : q_deriv η t₁ = 1 / η := by
        unfold q_deriv
        have h1 : ¬ (t₁ ≤ 0) := not_le_of_gt ht1_pos
        simp only [h1, ↓reduceIte]
        change (if t₁ ≤ t₁ then (1 - t₁ / η ^ 2)⁻¹ else 1 / η) = _
        simp [hderiv_t1]
      rw [hq]
      have hleft : HasDerivWithinAt (psi η) (1 / η) (Set.Iic t₁) t₁ := by
        have hd2 : HasDerivWithinAt f₂ (1 / η) (Set.Iic t₁) t₁ := by
          rw [← hderiv_t1]; exact (hf2_d t₁ ht1_lt).hasDerivWithinAt
        refine hd2.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ioi_mem_nhds ht1_pos))] with s hs
          have hle : s ≤ t₁ := hs.1
          unfold psi
          have h1 : ¬ (s ≤ 0) := not_le_of_gt hs.2
          simp only [h1, ↓reduceIte]
          change (if s ≤ t₁ then f₂ s else f₃ s) = f₂ s
          simp [hle]
        · unfold psi
          have h1 : ¬ (t₁ ≤ 0) := not_le_of_gt ht1_pos
          simp only [h1, ↓reduceIte]
          change (if t₁ ≤ t₁ then f₂ t₁ else f₃ t₁) = f₂ t₁
          simp
      have hright : HasDerivWithinAt (psi η) (1 / η) (Set.Ici t₁) t₁ := by
        refine (hf3_d t₁).hasDerivWithinAt.congr ?_ ?_
        · intro s hs
          have hge : t₁ ≤ s := Set.mem_Ici.mp hs
          unfold psi
          have h1 : ¬ (s ≤ 0) := not_le_of_gt (lt_of_lt_of_le ht1_pos hge)
          simp only [h1, ↓reduceIte]
          change (if s ≤ t₁ then f₂ s else f₃ s) = f₃ s
          rcases eq_or_lt_of_le hge with rfl | hgt
          · simp [hval_t1]
          · simp [not_le_of_gt hgt]
        · unfold psi
          have h1 : ¬ (t₁ ≤ 0) := not_le_of_gt ht1_pos
          simp only [h1, ↓reduceIte]
          change (if t₁ ≤ t₁ then f₂ t₁ else f₃ t₁) = f₃ t₁
          simp [hval_t1]
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      exact hunion
    · have hq : q_deriv η t = 1 / η := by
        unfold q_deriv
        have h1 : ¬ (t ≤ 0) := not_le_of_gt ht0
        have h2 : ¬ (t ≤ t₁) := not_le_of_gt htt1
        simp only [h1, ↓reduceIte]
        change (if t ≤ t₁ then (1 - t / η ^ 2)⁻¹ else 1 / η) = _
        simp [h2]
      rw [hq]
      refine (hf3_d t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds htt1] with s hs
      unfold psi
      have h1 : ¬ (s ≤ 0) := not_le_of_gt (lt_trans ht1_pos hs)
      have h2 : ¬ (s ≤ t₁) := not_le_of_gt hs
      simp only [h1, ↓reduceIte]
      change (if s ≤ t₁ then f₂ s else f₃ s) = f₃ s
      simp [h2]

lemma psi_mono {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : Monotone (psi η) := by
  apply monotone_of_deriv_nonneg
  · exact fun t => (psi_hasDerivAt hη0 hη1 t).differentiableAt
  · intro t
    rw [(psi_hasDerivAt hη0 hη1 t).deriv]
    linarith [(q_deriv_bounds hη0 hη1 t).1]

lemma psi_ge_id {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) : t ≤ psi η t := by
  let g : ℝ → ℝ := fun s => psi η s - s
  have hg_d : ∀ s, HasDerivAt g (q_deriv η s - 1) s :=
    fun s => (psi_hasDerivAt hη0 hη1 s).fun_sub (hasDerivAt_id s)
  have hg_mono : Monotone g := by
    apply monotone_of_deriv_nonneg
    · exact fun s => (hg_d s).differentiableAt
    · intro s; rw [(hg_d s).deriv]; linarith [(q_deriv_bounds hη0 hη1 s).1]
  rcases le_total t 0 with ht | ht
  · unfold psi; simp [ht]
  · have h := hg_mono ht
    have hg0 : g 0 = 0 := by dsimp [g]; unfold psi; simp
    dsimp [g] at h; linarith

lemma psi_ge_linear {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    (1 / η) * t - (1 / η) * η ^ 2 ≤ psi η t := by
  set t₁ : ℝ := η ^ 2 * (1 - 1 / (1 / η))
  have ht1_eq : t₁ = η ^ 2 * (1 - η) := by dsimp [t₁]; rw [one_div_one_div]
  have hP : 1 < 1 / η := (one_lt_div hη0).mpr hη1
  let g : ℝ → ℝ := fun s => psi η s - (1 / η) * s
  have hg_d : ∀ s, HasDerivAt g (q_deriv η s - 1 / η) s :=
    fun s => (psi_hasDerivAt hη0 hη1 s).fun_sub (by simpa using (hasDerivAt_id s).const_mul (1 / η))
  have hg_anti : Antitone g := by
    apply antitone_of_deriv_nonpos
    · exact fun s => (hg_d s).differentiableAt
    · intro s; rw [(hg_d s).deriv]; linarith [(q_deriv_bounds hη0 hη1 s).2]
  have hge_t1 : -(1 / η) * η ^ 2 ≤ g t₁ := by
    have hpsi_t1 : psi η t₁ = η ^ 2 * Real.log (1 / η) := by
      have ht1_pos : 0 < t₁ := by rw [ht1_eq]; exact mul_pos (sq_pos_of_pos hη0) (sub_pos.mpr hη1)
      unfold psi
      have h1 : ¬ (t₁ ≤ 0) := not_le_of_gt ht1_pos
      simp only [h1, ↓reduceIte]
      have hsub : 1 - t₁ / η ^ 2 = η := by rw [ht1_eq]; field_simp [hη0.ne']; ring
      change (if t₁ ≤ t₁ then -(η ^ 2) * Real.log (1 - t₁ / η ^ 2) else _) = _
      simp only [le_rfl, ↓reduceIte, hsub, one_div, Real.log_inv]
      ring
    dsimp [g]
    rw [hpsi_t1, ht1_eq]
    have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg hP.le
    have hmul : (1 / η) * (η ^ 2 * (1 - η)) = (1 / η) * η ^ 2 - η ^ 2 := by
      field_simp [hη0.ne']
    rw [hmul]
    nlinarith [sq_nonneg η]
  rcases le_total t t₁ with ht | ht
  · have h := hg_anti ht
    dsimp [g] at h hge_t1; linarith
  · have ht1_pos : 0 < t₁ := by rw [ht1_eq]; exact mul_pos (sq_pos_of_pos hη0) (sub_pos.mpr hη1)
    have hpsi_gt : psi η t = η ^ 2 * Real.log (1 / η) + (1 / η) * (t - t₁) := by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · have h1 : ¬ (t₁ ≤ 0) := not_le_of_gt ht1_pos
        unfold psi
        simp only [h1, ↓reduceIte]
        have hsub : 1 - t₁ / η ^ 2 = η := by rw [ht1_eq]; field_simp [hη0.ne']; ring
        change (if t₁ ≤ t₁ then -(η ^ 2) * Real.log (1 - t₁ / η ^ 2) else _) = _
        simp only [le_rfl, ↓reduceIte, hsub, sub_self, mul_zero, add_zero, one_div, Real.log_inv]
        ring
      · unfold psi
        have h1 : ¬ (t ≤ 0) := not_le_of_gt (lt_trans ht1_pos hgt)
        have h2 : ¬ (t ≤ t₁) := not_le_of_gt hgt
        simp only [h1, ↓reduceIte]
        change (if t ≤ t₁ then _ else η ^ 2 * Real.log (1 / η) + (1 / η) * (t - t₁)) = _
        simp [h2]
    rw [hpsi_gt, ht1_eq]
    have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg hP.le
    have hmul : (1 / η) * (t - η ^ 2 * (1 - η)) = (1 / η) * t - (1 / η) * η ^ 2 + η ^ 2 := by
      field_simp [hη0.ne']; ring
    rw [hmul]
    nlinarith [sq_nonneg η]

lemma psi_lipschitz {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (u v : ℝ) :
    |psi η u - psi η v| ≤ (1 / η) * |u - v| := by
  have hone : ∀ {a b : ℝ}, a ≤ b → psi η b - psi η a ≤ (1 / η) * (b - a) := by
    intro a b hab
    let g : ℝ → ℝ := fun s => psi η s - (1 / η) * s
    have hg_d : ∀ s, HasDerivAt g (q_deriv η s - 1 / η) s :=
      fun s => (psi_hasDerivAt hη0 hη1 s).fun_sub (by simpa using (hasDerivAt_id s).const_mul (1 / η))
    have hg_anti : Antitone g := by
      apply antitone_of_deriv_nonpos
      · exact fun s => (hg_d s).differentiableAt
      · intro s; rw [(hg_d s).deriv]; linarith [(q_deriv_bounds hη0 hη1 s).2]
    have h := hg_anti hab
    dsimp [g] at h; linarith
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (psi_mono hη0 hη1 huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hone huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (psi_mono hη0 hη1 hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hone hvu

/-- CU §4 Eq. (3) first inequality: `|ln q(u) - ln q(v)| ≤ |ψ(u) - ψ(v)| / η^2`. -/
lemma abs_log_q_deriv_sub_le_psi {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (u v : ℝ) :
    |Real.log (q_deriv η u) - Real.log (q_deriv η v)| ≤ |psi η u - psi η v| / η ^ 2 := by
  have hσ : 0 < η ^ 2 := sq_pos_of_pos hη0
  set t₁ : ℝ := η ^ 2 * (1 - 1 / (1 / η))
  have ht1_eq : t₁ = η ^ 2 * (1 - η) := by dsimp [t₁]; rw [one_div_one_div]
  have ht1_pos : 0 < t₁ := by rw [ht1_eq]; exact mul_pos hσ (sub_pos.mpr hη1)
  have hlog_eq : ∀ x, Real.log (q_deriv η x) = psi η (max 0 (min x t₁)) / η ^ 2 := by
    intro x
    by_cases h1 : x ≤ 0
    · have hc : max 0 (min x t₁) = 0 := max_eq_left (min_le_of_left_le h1)
      rw [hc]
      unfold q_deriv psi; simp [h1]
    · push Not at h1
      by_cases h2 : x ≤ t₁
      · have hc : max 0 (min x t₁) = x := by rw [min_eq_left h2, max_eq_right h1.le]
        rw [hc]
        have h1' : ¬ (x ≤ 0) := not_le_of_gt h1
        unfold q_deriv psi
        simp only [h1', ↓reduceIte]
        change Real.log (if x ≤ t₁ then (1 - x / η ^ 2)⁻¹ else 1 / η) =
          (if x ≤ t₁ then -(η ^ 2) * Real.log (1 - x / η ^ 2) else _) / η ^ 2
        simp only [h2, ↓reduceIte, Real.log_inv]
        field_simp [hσ.ne']
      · push Not at h2
        have hc : max 0 (min x t₁) = t₁ := by rw [min_eq_right h2.le, max_eq_right ht1_pos.le]
        rw [hc]
        have h1x : ¬ (x ≤ 0) := not_le_of_gt h1
        have h2x : ¬ (x ≤ t₁) := not_le_of_gt h2
        have h1t : ¬ (t₁ ≤ 0) := not_le_of_gt ht1_pos
        have hsub : 1 - t₁ / η ^ 2 = η := by rw [ht1_eq]; field_simp [hη0.ne']; ring
        unfold q_deriv psi
        simp only [h1x, h1t, ↓reduceIte]
        change Real.log (if x ≤ t₁ then (1 - x / η ^ 2)⁻¹ else 1 / η) =
          (if t₁ ≤ t₁ then -(η ^ 2) * Real.log (1 - t₁ / η ^ 2) else _) / η ^ 2
        simp only [h2x, le_rfl, ↓reduceIte, hsub, one_div, Real.log_inv]
        field_simp [hσ.ne']
  have hone : ∀ {a b : ℝ}, a ≤ b →
      Real.log (q_deriv η b) - Real.log (q_deriv η a) ≤ (psi η b - psi η a) / η ^ 2 := by
    intro a b hab
    rw [hlog_eq a, hlog_eq b, ← sub_div]
    apply div_le_div_of_nonneg_right _ hσ.le
    set a' := max 0 (min a t₁)
    set b' := max 0 (min b t₁)
    rcases le_total b 0 with hb0 | hb0
    · have ha' : a' = 0 := max_eq_left (min_le_of_left_le (hab.trans hb0))
      have hb' : b' = 0 := max_eq_left (min_le_of_left_le hb0)
      rw [ha', hb', sub_self]
      exact sub_nonneg.mpr (psi_mono hη0 hη1 hab)
    · rcases le_total t₁ a with hat1 | hat1
      · have ha' : a' = t₁ := by dsimp [a']; rw [min_eq_right hat1, max_eq_right ht1_pos.le]
        have hb' : b' = t₁ := by dsimp [b']; rw [min_eq_right (hat1.trans hab), max_eq_right ht1_pos.le]
        rw [ha', hb', sub_self]
        exact sub_nonneg.mpr (psi_mono hη0 hη1 hab)
      · have ha_le : a ≤ a' := by dsimp [a']; rw [min_eq_left hat1]; exact le_max_right 0 a
        have hb_ge : b' ≤ b := by
          dsimp [b']
          exact max_le hb0 (min_le_left b t₁)
        have h1 := psi_mono hη0 hη1 ha_le
        have h2 := psi_mono hη0 hη1 hb_ge
        linarith
  have hlog_mono : Monotone (fun x => Real.log (q_deriv η x)) := by
    intro a b hab
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (q_deriv_bounds hη0 hη1 a).1)
      (q_deriv_mono hη0 hη1 hab)
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hlog_mono huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (psi_mono hη0 hη1 huv))]
    exact hone huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (hlog_mono hvu)),
      abs_of_nonneg (sub_nonneg.mpr (psi_mono hη0 hη1 hvu))]
    exact hone hvu

/-- CU §4 Eq. (3) combined inequality: `|ln q(u) - ln q(v)| ≤ (1 / η) * |u - v| / η^2`. -/
lemma abs_log_q_deriv_sub_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (u v : ℝ) :
    |Real.log (q_deriv η u) - Real.log (q_deriv η v)| ≤ (1 / η) * |u - v| / η ^ 2 := by
  exact (abs_log_q_deriv_sub_le_psi hη0 hη1 u v).trans
    (div_le_div_of_nonneg_right (psi_lipschitz hη0 hη1 u v) (sq_nonneg η))

/-! ### 6. CU §5 Multi-Price Functional `H_star` and Pure-Row Sufficiency -/

/-- Extended price `q ∈ [1, ∞]`. -/
inductive ExtPrice where
  | finite (q : ℝ) : ExtPrice
  | infty : ExtPrice

/-- Validity predicate for an extended price (`q ≥ 1` when finite). -/
def ExtPrice.Valid : ExtPrice → Prop
  | .finite q => 1 ≤ q
  | .infty => True

/-- Extended price functional `ℓ_{π, q}(y)` for `q ∈ [1, ∞]`. -/
noncomputable def ellExt {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) (p : ExtPrice) (y : Y) : ℝ :=
  match p with
  | .finite q => ell W π q y
  | .infty => ell_inf W π y

lemma ellExt_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X)
    {p : ExtPrice} (hp : p.Valid) (y : Y) :
    -W.L ≤ ellExt W π p y ∧ ellExt W π p y ≤ 0 := by
  cases p with
  | finite q => exact ell_bounds W hpos π (lt_of_lt_of_le zero_lt_one hp) y
  | infty => exact ell_inf_bounds W hpos π y

/-- Multi-price log-sum-exp objective `ln ∑_y exp(∑_j λ_j ℓ_{π_j, q_j}(y))`. -/
noncomputable def multiLogSumExp {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    (W : DMC X Y) (lam : Simplex ι) (q : ι → ExtPrice) (pis : ι → Simplex X) : ℝ :=
  Real.log (∑ y : Y, Real.exp (∑ j : ι, lam j * ellExt W (pis j) (q j) y))

/-- Multi-price minimax value `H_* = inf_{π_j} ln ∑_y exp(∑_j λ_j ℓ_{π_j, q_j}(y))` (CU §5 Eq. (4)). -/
noncomputable def H_star {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    (W : DMC X Y) (lam : Simplex ι) (q : ι → ExtPrice) : ℝ :=
  sInf (Set.range (multiLogSumExp W lam q))

lemma multiLogSumExp_bounds {X Y ι : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype ι]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (lam : Simplex ι)
    {q : ι → ExtPrice} (hq : ∀ j, (q j).Valid) (pis : ι → Simplex X) :
    -W.L ≤ multiLogSumExp W lam q pis ∧ multiLogSumExp W lam q pis ≤ Real.log (Fintype.card Y : ℝ) := by
  have hsum_bd : ∀ y : Y, -W.L ≤ ∑ j : ι, lam j * ellExt W (pis j) (q j) y ∧
      ∑ j : ι, lam j * ellExt W (pis j) (q j) y ≤ 0 := by
    intro y
    constructor
    · calc -W.L = ∑ j : ι, lam j * (-W.L) := by rw [← Finset.sum_mul, lam.sum_eq_one, one_mul]
        _ ≤ ∑ j : ι, lam j * ellExt W (pis j) (q j) y :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
              (ellExt_bounds W hpos (pis j) (hq j) y).1 (lam.nonneg j))
    · exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (lam.nonneg j)
        (ellExt_bounds W hpos (pis j) (hq j) y).2)
  have hpos_sum : 0 < ∑ y : Y, Real.exp (∑ j : ι, lam j * ellExt W (pis j) (q j) y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  unfold multiLogSumExp
  constructor
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hlo : Real.exp (-W.L) ≤ ∑ y : Y, Real.exp (∑ j : ι, lam j * ellExt W (pis j) (q j) y) :=
      (Real.exp_le_exp.mpr (hsum_bd y₀).1).trans
        (Finset.single_le_sum
          (f := fun y : Y => Real.exp (∑ j : ι, lam j * ellExt W (pis j) (q j) y))
          (fun y _ => (Real.exp_pos _).le) (Finset.mem_univ y₀))
    have hlog := Real.log_le_log (Real.exp_pos _) hlo
    rwa [Real.log_exp] at hlog
  · apply Real.log_le_log hpos_sum
    calc ∑ y : Y, Real.exp (∑ j : ι, lam j * ellExt W (pis j) (q j) y)
        ≤ ∑ _y : Y, (1 : ℝ) :=
          Finset.sum_le_sum (fun y _ => Real.exp_le_one_iff.mpr (hsum_bd y).2)
      _ = (Fintype.card Y : ℝ) := by simp

lemma H_star_le_multiLogSumExp {X Y ι : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype ι]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (lam : Simplex ι)
    {q : ι → ExtPrice} (hq : ∀ j, (q j).Valid) (pis : ι → Simplex X) :
    H_star W lam q ≤ multiLogSumExp W lam q pis := by
  apply csInf_le
  · refine ⟨-W.L, ?_⟩
    rintro _ ⟨pis', rfl⟩
    exact (multiLogSumExp_bounds W hpos lam hq pis').1
  · exact ⟨pis, rfl⟩

lemma H_star_bounds {X Y ι : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype ι]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (lam : Simplex ι)
    {q : ι → ExtPrice} (hq : ∀ j, (q j).Valid) :
    -W.L ≤ H_star W lam q ∧ H_star W lam q ≤ Real.log (Fintype.card Y : ℝ) := by
  have : Nonempty (ι → Simplex X) := ⟨fun _ => Simplex.uniform⟩
  constructor
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨pis, rfl⟩
    exact (multiLogSumExp_bounds W hpos lam hq pis).1
  · exact (H_star_le_multiLogSumExp W hpos lam hq (fun _ => Simplex.uniform)).trans
      (multiLogSumExp_bounds W hpos lam hq _).2

lemma abs_H_star_le {X Y ι : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype ι]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (lam : Simplex ι)
    {q : ι → ExtPrice} (hq : ∀ j, (q j).Valid) :
    |H_star W lam q| ≤ W.L + Real.log (Fintype.card Y : ℝ) := by
  have hbd := H_star_bounds W hpos lam hq
  have hlog_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  rw [abs_le]
  constructor <;> linarith [W.L_nonneg]

/-- Gibbs variational dual for `multiLogSumExp` (CU §5). -/
lemma multiLogSumExp_gibbs_le {X Y ι : Type*} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype ι]
    (W : DMC X Y) (lam : Simplex ι) (q : ι → ExtPrice) (pis : ι → Simplex X) (Q : Simplex Y) :
    entropy Q + ∑ y : Y, Q y * (∑ j : ι, lam j * ellExt W (pis j) (q j) y) ≤
      multiLogSumExp W lam q pis :=
  gibbs_variational_le (fun y => ∑ j : ι, lam j * ellExt W (pis j) (q j) y) Q

lemma multiLogSumExp_gibbs_attained {X Y ι : Type*} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype ι]
    (W : DMC X Y) (lam : Simplex ι) (q : ι → ExtPrice) (pis : ι → Simplex X) :
    ∃ Q : Simplex Y,
      entropy Q + ∑ y : Y, Q y * (∑ j : ι, lam j * ellExt W (pis j) (q j) y) =
        multiLogSumExp W lam q pis :=
  gibbs_variational_attained (fun y => ∑ j : ι, lam j * ellExt W (pis j) (q j) y)

/-- Elementary weighted power concavity `(∑ π_a u_a)^α ≥ ∑ π_a u_a^α` for `α ∈ [0, 1]`, `u_a > 0`. -/
private lemma sum_rpow_le_rpow_sum {X : Type*} [Fintype X]
    (π : Simplex X) (u : X → ℝ) (hu : ∀ a, 0 < u a) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∑ a : X, π a * (u a) ^ α ≤ (∑ a : X, π a * u a) ^ α := by
  have hS : 0 < ∑ a : X, π a * u a := by
    obtain ⟨a₀, ha₀⟩ := simplex_exists_pos π
    exact lt_of_lt_of_le (mul_pos ha₀ (hu a₀))
      (Finset.single_le_sum (fun a _ => mul_nonneg (π.nonneg a) (hu a).le) (Finset.mem_univ a₀))
  -- For `r > 0`, `r^α ≤ 1 + α * (r - 1)` via `log_le_sub_one_of_pos`.
  have hbern : ∀ r : ℝ, 0 < r → r ^ α ≤ 1 + α * (r - 1) := by
    intro r hr
    let s := (1 - α) + α * r
    have hs : 0 < s := by
      rcases eq_or_lt_of_le hα0 with rfl | hαp
      · dsimp [s]; norm_num
      · dsimp [s]; nlinarith [sub_nonneg.mpr hα1]
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos zero_lt_one hs)) (sub_nonneg.mpr hα1)
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr hs)) hα0
    rw [Real.log_div one_ne_zero hs.ne', Real.log_one, zero_sub] at h1
    rw [Real.log_div hr.ne' hs.ne'] at h2
    have hsum_rhs : (1 - α) * (1 / s - 1) + α * (r / s - 1) = 0 := by
      have : (1 - α) * (1 / s - 1) + α * (r / s - 1) = ((1 - α) + α * r) / s - 1 := by ring
      rw [this, show (1 - α) + α * r = s from rfl, div_self hs.ne', sub_self]
    have hlog : α * Real.log r ≤ Real.log s := by linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hs, mul_comm α (Real.log r), ← Real.rpow_def_of_pos hr] at hexp
    dsimp [s] at hexp; linarith
  have hS_pow : 0 < (∑ a : X, π a * u a) ^ α := Real.rpow_pos_of_pos hS α
  rw [← div_le_one hS_pow, Finset.sum_div]
  calc ∑ a : X, π a * (u a) ^ α / (∑ b : X, π b * u b) ^ α
      = ∑ a : X, π a * (u a / ∑ b : X, π b * u b) ^ α := by
        apply Finset.sum_congr rfl; intro a _
        rw [mul_div_assoc, Real.div_rpow (hu a).le hS.le]
    _ ≤ ∑ a : X, π a * (1 + α * (u a / (∑ b : X, π b * u b) - 1)) := by
        apply Finset.sum_le_sum; intro a _
        exact mul_le_mul_of_nonneg_left (hbern _ (div_pos (hu a) hS)) (π.nonneg a)
    _ = 1 := by
        have hterm : ∀ a : X, π a * (1 + α * (u a / (∑ b : X, π b * u b) - 1)) =
            (1 - α) * π a + α * (π a * u a) / (∑ b : X, π b * u b) := by
          intro a; field_simp [hS.ne']; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          ← Finset.mul_sum, π.sum_eq_one, mul_div_cancel_right₀ _ hS.ne']
        ring

/-- **CU §5 Pure-Row Sufficiency at `q_j = 1`**:
    Whenever coordinate `j₀` has price `ExtPrice.finite 1`, replacing `pis j₀` with a suitable
    pure row `Simplex.pure a₀` does not increase `multiLogSumExp`. -/
theorem multiLogSumExp_pure_at_one {X Y ι : Type*}
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype ι] [DecidableEq ι]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (lam : Simplex ι)
    (q : ι → ExtPrice) (pis : ι → Simplex X) {j₀ : ι} (hq1 : q j₀ = ExtPrice.finite 1) :
    ∃ a₀ : X,
      multiLogSumExp W lam q (Function.update pis j₀ (Simplex.pure a₀)) ≤
        multiLogSumExp W lam q pis := by
  let c : Y → ℝ := fun y =>
    Real.exp (∑ j ∈ Finset.univ.erase j₀, lam j * ellExt W (pis j) (q j) y)
  have hc_pos : ∀ y, 0 < c y := fun y => Real.exp_pos _
  let π := pis j₀
  let α := lam j₀
  have hα0 : 0 ≤ α := lam.nonneg j₀
  have hα1 : α ≤ 1 := lam.le_one j₀
  -- Rewrite the inside of `log` for any distribution `ρ` at coordinate `j₀`.
  have hrewrite : ∀ (ρ : Simplex X) (y : Y),
      Real.exp (∑ j : ι, lam j * ellExt W (Function.update pis j₀ ρ j) (q j) y) =
        c y * (∑ a : X, ρ a * W.prob a y) ^ α := by
    intro ρ y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Real.exp_add]
    have hrest : (∑ j ∈ Finset.univ.erase j₀, lam j * ellExt W (Function.update pis j₀ ρ j) (q j) y) =
        ∑ j ∈ Finset.univ.erase j₀, lam j * ellExt W (pis j) (q j) y := by
      apply Finset.sum_congr rfl; intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, mul_comm]
    congr 1
    rw [Function.update_self, hq1]
    change Real.exp (α * ell W ρ 1 y) = _
    unfold ell
    simp only [div_one, one_mul, Real.rpow_one]
    have hS : 0 < ∑ a : X, ρ a * W.prob a y := by
      obtain ⟨a₁, ha₁⟩ := simplex_exists_pos ρ
      exact lt_of_lt_of_le (mul_pos ha₁ (hpos a₁ y))
        (Finset.single_le_sum (fun a _ => mul_nonneg (ρ.nonneg a) (W.nonneg a y)) (Finset.mem_univ a₁))
    rw [Real.rpow_def_of_pos hS, mul_comm]
  have hpure_term : ∀ (a₀ : X) (y : Y),
      (∑ a : X, Simplex.pure a₀ a * W.prob a y) ^ α = (W.prob a₀ y) ^ α := by
    intro a₀ y
    congr 1
    rw [Finset.sum_eq_single a₀]
    · simp [Simplex.pure]
    · intro a _ ha; simp [Simplex.pure, ha]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  -- Concavity gives `∑_y c_y (∑_a π_a W(y|a))^α ≥ ∑_a π_a (∑_y c_y W(y|a)^α)`.
  have hge_avg : ∑ a : X, π a * (∑ y : Y, c y * (W.prob a y) ^ α) ≤
      ∑ y : Y, c y * (∑ a : X, π a * W.prob a y) ^ α := by
    calc ∑ a : X, π a * (∑ y : Y, c y * (W.prob a y) ^ α)
        = ∑ y : Y, c y * (∑ a : X, π a * (W.prob a y) ^ α) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _
          apply Finset.sum_congr rfl; intro a _; ring
      _ ≤ ∑ y : Y, c y * (∑ a : X, π a * W.prob a y) ^ α := by
          apply Finset.sum_le_sum; intro y _
          exact mul_le_mul_of_nonneg_left
            (sum_rpow_le_rpow_sum π (fun a => W.prob a y) (fun a => hpos a y) hα0 hα1)
            (hc_pos y).le
  -- Choose `a₀` minimizing `∑_y c_y W(y | a)^α`.
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image (Finset.univ : Finset X)
    (fun a => ∑ y : Y, c y * (W.prob a y) ^ α) Finset.univ_nonempty
  refine ⟨a₀, ?_⟩
  have hmin_le : ∑ y : Y, c y * (W.prob a₀ y) ^ α ≤
      ∑ a : X, π a * (∑ y : Y, c y * (W.prob a y) ^ α) := by
    calc ∑ y : Y, c y * (W.prob a₀ y) ^ α
        = ∑ a : X, π a * (∑ y : Y, c y * (W.prob a₀ y) ^ α) := by
          rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
      _ ≤ ∑ a : X, π a * (∑ y : Y, c y * (W.prob a y) ^ α) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (ha₀ a (Finset.mem_univ a)) (π.nonneg a))
  unfold multiLogSumExp
  have hpis_upd : Function.update pis j₀ π = pis := Function.update_eq_self j₀ pis
  have hL : (∑ y : Y, Real.exp (∑ j : ι, lam j * ellExt W (Function.update pis j₀ (Simplex.pure a₀) j) (q j) y)) =
      ∑ y : Y, c y * (W.prob a₀ y) ^ α := by
    apply Finset.sum_congr rfl; intro y _
    rw [hrewrite (Simplex.pure a₀) y, hpure_term a₀ y]
  have hR : (∑ y : Y, Real.exp (∑ j : ι, lam j * ellExt W (pis j) (q j) y)) =
      ∑ y : Y, c y * (∑ a : X, π a * W.prob a y) ^ α := by
    apply Finset.sum_congr rfl; intro y _
    conv_lhs => rw [← hpis_upd]
    exact hrewrite π y
  rw [hL, hR]
  apply Real.log_le_log
  · exact Finset.sum_pos (fun y _ => mul_pos (hc_pos y) (Real.rpow_pos_of_pos (hpos a₀ y) α)) Finset.univ_nonempty
  · exact hmin_le.trans hge_avg

end FeedbackDMC.TrackA
