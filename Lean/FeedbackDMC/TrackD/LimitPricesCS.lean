module

public import FeedbackDMC.Analytic
public import FeedbackDMC.SupportGeom
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Sequences

/-!
# Limit Prices, Tilted Divergence Cost, Uniform Taylor Bound, and CS §1–4 Minimax Characterization

Formalizes the analytic endpoint characterization (`CS` §1–4) for finite asymmetric DMCs:
1. Tilted kernel `tiltedKernel`, simplex lift `tiltedSimplex`, divergence cost `divCost`,
   closed-form bilinear-plus-entropy representation on `coreBalancedInputs W × optOutputDists W`,
   convexity in `Q`, bounds `0 ≤ divCost ≤ W.L`, and uniform equicontinuity in `Q` over `Π_*`.
2. Uniform 2nd-order Taylor bound (`rpow_taylor_remainder_uniform`, Catch #9):
   `|s ^ (1 - α) * w ^ α - s - α * s * log (w / s)| ≤ (W.L ^ 2 + 3) * α ^ 2`
   for `s ∈ [0, 1]`, `w ∈ [W.minPos, 1]`, `α ∈ [0, 1/2]`.
3. Sharp endpoint finiteness `B_finite`: `spherePackingExp W (R0 W) ≠ ⊤` and
   `spherePackingReal W (R0 W) ≤ W.L`.
4. `CS` §3–4 KKT / limit-price characterization linking `gallagerG W ρ - ρ * R0 W` (as `ρ → ∞`)
   and `B = spherePackingReal W (R0 W)` to `divCost` on `optInputDists W × optOutputDists W`.
5. Exact finite-dimensional minimax saddle-point theorem (`divCost_saddle_point`) on
   `inputPolytope W A × optOutputDists W` for every `A ⊇ activeOptimalOutputs W` (in particular
   both `Π = optInputDists W` and `Π_* = coreBalancedInputs W`), via `geometric_hahn_banach_open`.
-/

@[expose] public section

namespace FeedbackDMC.TrackD

open Finset BigOperators Filter Topology

/-! ### 1. Tilted Kernel, Divergence Cost, and Closed-Form Representation -/

/-- Function-level KL divergence `∑_y P(y) ln(P(y) / Q(y))`. -/
noncomputable def klDivFun {Y : Type*} [Fintype Y] (P Q : Y → ℝ) : ℝ :=
  ∑ y : Y, P y * Real.log (P y / Q y)

/-- Tilted conditional kernel `V_{Q,x}(y) = Q(y) / Q(S_x)` on `S_x`, `0` outside `S_x`. -/
noncomputable def tiltedKernel {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (Q : Y → ℝ) (x : X) (y : Y) : ℝ := by
  classical
  exact if 0 < W.prob x y then Q y / rowSuppMass W Q x else 0

lemma rowSuppMass_pos_of_mem_optOutputDists {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) (x : X) :
    0 < rowSuppMass W Q x :=
  lt_of_lt_of_le (div_pos one_pos (kappa_pos W)) (hQ x)

/-- `tiltedKernel W Q x` packaged as a `Simplex Y` whenever `Q ∈ optOutputDists W`. -/
noncomputable def tiltedSimplex {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) (x : X) : Simplex Y where
  val y := tiltedKernel W Q x y
  nonneg y := by
    classical
    unfold tiltedKernel
    split_ifs
    · exact div_nonneg (Q.nonneg y) (rowSuppMass_pos_of_mem_optOutputDists W hQ x).le
    · exact le_rfl
  sum_eq_one := by
    classical
    unfold tiltedKernel
    have hpos : 0 < rowSuppMass W Q x := rowSuppMass_pos_of_mem_optOutputDists W hQ x
    have hrewrite : (∑ y : Y, if 0 < W.prob x y then Q y / rowSuppMass W Q x else 0) =
        (∑ y : Y, if 0 < W.prob x y then Q y else 0) / rowSuppMass W Q x := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [hrewrite, ← rowSuppMass_eq_sum_ite, div_self hpos.ne']

@[simp]
lemma tiltedSimplex_apply {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) (x : X) (y : Y) :
    tiltedSimplex W hQ x y = tiltedKernel W Q x y := rfl

/-- Average tilted divergence cost `d(U, Q) = ∑_x U(x) D(V_{Q,x} ‖ W_x)`. -/
noncomputable def divCost {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (U : X → ℝ) (Q : Y → ℝ) : ℝ :=
  ∑ x : X, U x * klDivFun (tiltedKernel W Q x) (W.prob x)

lemma divCost_eq_sum_klDiv {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U : X → ℝ) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) :
    divCost W U Q = ∑ x : X, U x * klDiv (tiltedSimplex W hQ x) (W.prob x) := rfl

lemma klDiv_tiltedSimplex_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) (x : X) :
    0 ≤ klDiv (tiltedSimplex W hQ x) (W.prob x) := by
  apply klDiv_nonneg (tiltedSimplex W hQ x) (W.nonneg x) _ (le_of_eq (W.row_sum x))
  intro y hy
  classical
  change 0 < if 0 < W.prob x y then Q y / rowSuppMass W Q x else 0 at hy
  by_contra hnot
  simp only [hnot, ↓reduceIte] at hy
  exact lt_irrefl 0 hy

lemma klDiv_tiltedSimplex_le_L {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) (x : X) :
    klDiv (tiltedSimplex W hQ x) (W.prob x) ≤ W.L := by
  classical
  let V : Simplex Y := tiltedSimplex W hQ x
  have hterm : ∀ y : Y, V y * Real.log (V y / W.prob x y) ≤ V y * W.L := by
    intro y
    by_cases hV : V y = 0
    · simp [hV]
    · have hVp : 0 < V y := lt_of_le_of_ne (V.nonneg y) (Ne.symm hV)
      have hWp : 0 < W.prob x y := by
        change 0 < if 0 < W.prob x y then Q y / rowSuppMass W Q x else 0 at hVp
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hVp
        exact lt_irrefl 0 hVp
      have hVle1 : V y ≤ 1 := V.le_one y
      have hlogV : Real.log (V y) ≤ 0 := Real.log_nonpos hVp.le hVle1
      have hlogW : -W.L ≤ Real.log (W.prob x y) := W.neg_L_le_log hWp
      have hdiv : Real.log (V y / W.prob x y) ≤ W.L := by
        rw [Real.log_div hVp.ne' hWp.ne']
        linarith
      exact mul_le_mul_of_nonneg_left hdiv hVp.le
  calc klDiv V (W.prob x)
      = ∑ y : Y, V y * Real.log (V y / W.prob x y) := rfl
    _ ≤ ∑ y : Y, V y * W.L := Finset.sum_le_sum fun y _ => hterm y
    _ = W.L := by rw [← Finset.sum_mul, V.sum_eq_one, one_mul]

lemma divCost_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) :
    0 ≤ divCost W U Q := by
  rw [divCost_eq_sum_klDiv W U hQ]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (U.nonneg x) (klDiv_tiltedSimplex_nonneg W hQ x)

lemma divCost_le_L {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) :
    divCost W U Q ≤ W.L := by
  rw [divCost_eq_sum_klDiv W U hQ]
  calc ∑ x : X, U x * klDiv (tiltedSimplex W hQ x) (W.prob x)
      ≤ ∑ x : X, U x * W.L :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (klDiv_tiltedSimplex_le_L W hQ x) (U.nonneg x)
    _ = W.L := by rw [← Finset.sum_mul, U.sum_eq_one, one_mul]

/-- Closed-form expression for `divCost` on `coreBalancedInputs W × optOutputDists W` (`DQ` (1)). -/
theorem divCost_eq_closedForm {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {U : Simplex X} (hU : U ∈ coreBalancedInputs W)
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) :
    divCost W U Q =
      (∑ y : Y, Q y * Real.log (kappa W * Q y)) -
        kappa W * ∑ y : Y, Q y * ∑ x : X, if 0 < W.prob x y then U x * Real.log (W.prob x y) else 0 := by
  classical
  have hsup : U ∈ supportOptInputs W := coreBalancedInputs_subset_supportOptInputs W hU
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hterm_x : ∀ x : X,
      U x * klDivFun (tiltedKernel W Q x) (W.prob x) =
        ∑ y : Y, if 0 < W.prob x y then
          U x * (kappa W * Q y * Real.log (kappa W * Q y)) -
          U x * (kappa W * Q y * Real.log (W.prob x y))
        else 0 := by
    intro x
    rcases eq_or_lt_of_le (U.nonneg x) with hUx0 | hUxpos
    · rw [← hUx0, zero_mul]
      symm
      exact Finset.sum_eq_zero fun y _ => by split_ifs <;> simp
    · have hrow : rowSuppMass W Q x = 1 / kappa W := hsup x hUxpos Q hQ
      unfold klDivFun tiltedKernel
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hWpos
      · rw [hrow, one_div, div_inv_eq_mul, mul_comm (Q y) (kappa W)]
        by_cases hQy : Q y = 0
        · simp [hQy]
        · have hQpos : 0 < Q y := lt_of_le_of_ne (Q.nonneg y) (Ne.symm hQy)
          have hκQ_pos : 0 < kappa W * Q y := mul_pos hκ_pos hQpos
          rw [Real.log_div hκQ_pos.ne' hWpos.ne']
          ring
      · simp
  unfold divCost
  simp_rw [hterm_x]
  rw [Finset.sum_comm]
  have hsplit :
      (∑ y : Y, ∑ x : X, if 0 < W.prob x y then
          U x * (kappa W * Q y * Real.log (kappa W * Q y)) -
          U x * (kappa W * Q y * Real.log (W.prob x y))
        else 0) =
      (∑ y : Y, ∑ x : X, if 0 < W.prob x y then U x * (kappa W * Q y * Real.log (kappa W * Q y)) else 0) -
      (∑ y : Y, ∑ x : X, if 0 < W.prob x y then U x * (kappa W * Q y * Real.log (W.prob x y)) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    have hpull : (∑ x : X, if 0 < W.prob x y then U x * (kappa W * Q y * Real.log (kappa W * Q y)) else 0) =
        colLoad W U y * (kappa W * Q y * Real.log (kappa W * Q y)) := by
      unfold colLoad
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hpull]
    by_cases hy : y ∈ activeOptimalOutputs W
    · rw [hU y hy]
      field_simp [hκ_pos.ne']
    · have hQy0 : Q y = 0 := optOutput_eq_zero_of_not_mem_activeOptimalOutputs W hQ hy
      simp [hQy0]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring

/-- Equivalence of `coreBalancedInputs W` (`Π_*`) with the `≤`-form polytope on `Y_*`. -/
lemma mem_coreBalancedInputs_iff_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) :
    U ∈ coreBalancedInputs W ↔ ∀ y ∈ activeOptimalOutputs W, colLoad W U y ≤ 1 / kappa W := by
  constructor
  · intro hU y hy
    exact le_of_eq (hU y hy)
  · intro hU y hy
    obtain ⟨qInt, hq0, hq1, _, hQmem, hqSupp⟩ := exists_rat_interior_optOutput W
    let QInt : Simplex Y := Simplex.ofRat qInt hq0 hq1
    have hlo : 1 / kappa W ≤ ∑ x : X, U x * rowSuppMass W QInt x := by
      calc 1 / kappa W = ∑ x : X, U x * (1 / kappa W) := by rw [← Finset.sum_mul, U.sum_eq_one, one_mul]
        _ ≤ ∑ x : X, U x * rowSuppMass W QInt x :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hQmem x) (U.nonneg x)
    have hhi : ∑ y' : Y, colLoad W U y' * QInt y' ≤ 1 / kappa W := by
      calc ∑ y' : Y, colLoad W U y' * QInt y'
          ≤ ∑ y' : Y, (1 / kappa W) * QInt y' := by
            refine Finset.sum_le_sum fun y' _ => ?_
            by_cases hy' : y' ∈ activeOptimalOutputs W
            · exact mul_le_mul_of_nonneg_right (hU y' hy') (QInt.nonneg y')
            · have h0 : QInt y' = 0 := optOutput_eq_zero_of_not_mem_activeOptimalOutputs W hQmem hy'
              simp [h0]
        _ = 1 / kappa W := by rw [← Finset.mul_sum, QInt.sum_eq_one, mul_one]
    have hbilin := sum_mul_rowSuppMass_eq_sum_colLoad_mul W U QInt
    have heq : ∑ y' : Y, colLoad W U y' * QInt y' = 1 / kappa W := by linarith
    have hsum0 : ∑ y' : Y, (1 / kappa W - colLoad W U y') * QInt y' = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, QInt.sum_eq_one, mul_one]
      linarith
    have hnn : ∀ y' ∈ (Finset.univ : Finset Y), 0 ≤ (1 / kappa W - colLoad W U y') * QInt y' := by
      intro y' _
      by_cases hy' : y' ∈ activeOptimalOutputs W
      · exact mul_nonneg (sub_nonneg.mpr (hU y' hy')) (QInt.nonneg y')
      · have h0 : QInt y' = 0 := optOutput_eq_zero_of_not_mem_activeOptimalOutputs W hQmem hy'
        simp [h0]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 y (Finset.mem_univ y)
    have hQpos : 0 < QInt y := Rat.cast_pos.mpr ((hqSupp y).mpr hy)
    rcases mul_eq_zero.mp hterm with hdiff | hQ0
    · linarith
    · linarith

/-- Uniform equicontinuity of `Q ↦ divCost W U Q` over all `U ∈ coreBalancedInputs W`. -/
theorem divCost_uniform_equicontinuous {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Q₁ Q₂ : Simplex Y}, Q₁ ∈ optOutputDists W → Q₂ ∈ optOutputDists W →
        (∀ y : Y, |Q₁ y - Q₂ y| < δ) →
        ∀ {U : Simplex X}, U ∈ coreBalancedInputs W →
          |divCost W U Q₁ - divCost W U Q₂| ≤ ε := by
  classical
  have : Nonempty Y := nonempty_Y_of_dmc W
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let g : ℝ → ℝ := fun t => t * Real.log (kappa W * t)
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
    have h2 : Continuous (fun t : ℝ => t * Real.log (kappa W)) := continuous_id.mul continuous_const
    have hEq : g = fun t => t * Real.log t + t * Real.log (kappa W) := by
      funext t
      dsimp only [g]
      by_cases ht : t = 0
      · simp [ht]
      · rw [Real.log_mul (kappa_pos W).ne' ht]
        ring
    rw [hEq]
    exact h1.add h2
  have hg_uc : UniformContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hg_uc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hg_uc (ε / (2 * (Fintype.card Y : ℝ))) (by positivity)
  let δ₂ : ℝ := ε / (2 * (Fintype.card Y : ℝ) * (W.L + 1))
  have hδ₂_pos : 0 < δ₂ := by
    have hL : 0 ≤ W.L := W.L_nonneg
    positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
  intro Q₁ Q₂ hQ₁ hQ₂ hdist U hU
  rw [divCost_eq_closedForm W hU hQ₁, divCost_eq_closedForm W hU hQ₂]
  let c : Y → ℝ := fun y => ∑ x : X, if 0 < W.prob x y then U x * Real.log (W.prob x y) else 0
  have hdiff :
      ((∑ y : Y, g (Q₁ y)) - kappa W * ∑ y : Y, Q₁ y * c y) -
      ((∑ y : Y, g (Q₂ y)) - kappa W * ∑ y : Y, Q₂ y * c y) =
      (∑ y : Y, (g (Q₁ y) - g (Q₂ y))) -
      (∑ y : Y, kappa W * (Q₁ y - Q₂ y) * c y) := by
    have h1 : (∑ y : Y, g (Q₁ y)) - (∑ y : Y, g (Q₂ y)) = ∑ y : Y, (g (Q₁ y) - g (Q₂ y)) :=
      (Finset.sum_sub_distrib _ _).symm
    have h2 : kappa W * (∑ y : Y, Q₁ y * c y) - kappa W * (∑ y : Y, Q₂ y * c y) =
        ∑ y : Y, kappa W * (Q₁ y - Q₂ y) * c y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  change |((∑ y : Y, g (Q₁ y)) - kappa W * ∑ y : Y, Q₁ y * c y) -
          ((∑ y : Y, g (Q₂ y)) - kappa W * ∑ y : Y, Q₂ y * c y)| ≤ ε
  rw [hdiff]
  have htri :
      |(∑ y : Y, (g (Q₁ y) - g (Q₂ y))) - (∑ y : Y, kappa W * (Q₁ y - Q₂ y) * c y)| ≤
      (∑ y : Y, |g (Q₁ y) - g (Q₂ y)|) + (∑ y : Y, |kappa W * (Q₁ y - Q₂ y) * c y|) :=
    (abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
  have hpart1 : ∑ y : Y, |g (Q₁ y) - g (Q₂ y)| ≤ ε / 2 := by
    have hpt : ∀ y : Y, |g (Q₁ y) - g (Q₂ y)| ≤ ε / (2 * (Fintype.card Y : ℝ)) := by
      intro y
      have h1 : Q₁ y ∈ Set.Icc (0 : ℝ) 1 := ⟨Q₁.nonneg y, Q₁.le_one y⟩
      have h2 : Q₂ y ∈ Set.Icc (0 : ℝ) 1 := ⟨Q₂.nonneg y, Q₂.le_one y⟩
      have hd : dist (Q₁ y) (Q₂ y) < δ₁ := by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le (hdist y) (min_le_left _ _)
      have hlt := hδ₁ (Q₁ y) h1 (Q₂ y) h2 hd
      rw [Real.dist_eq] at hlt
      exact hlt.le
    calc ∑ y : Y, |g (Q₁ y) - g (Q₂ y)|
        ≤ ∑ _y : Y, (ε / (2 * (Fintype.card Y : ℝ))) := Finset.sum_le_sum fun y _ => hpt y
      _ = (Fintype.card Y : ℝ) * (ε / (2 * (Fintype.card Y : ℝ))) := by simp
      _ = ε / 2 := by field_simp [hYpos.ne']
  have hpart2 : ∑ y : Y, |kappa W * (Q₁ y - Q₂ y) * c y| ≤ ε / 2 := by
    have hpt : ∀ y : Y, |kappa W * (Q₁ y - Q₂ y) * c y| ≤ ε / (2 * (Fintype.card Y : ℝ)) := by
      intro y
      by_cases hy : y ∈ activeOptimalOutputs W
      · have hc_abs : |c y| ≤ W.L / kappa W := by
          dsimp only [c]
          calc |∑ x : X, if 0 < W.prob x y then U x * Real.log (W.prob x y) else 0|
              ≤ ∑ x : X, |if 0 < W.prob x y then U x * Real.log (W.prob x y) else 0| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ x : X, if 0 < W.prob x y then U x * W.L else 0 := by
                refine Finset.sum_le_sum fun x _ => ?_
                split_ifs with hpos
                · rw [abs_mul, abs_of_nonneg (U.nonneg x)]
                  have hlog_abs : |Real.log (W.prob x y)| ≤ W.L := by
                    rw [abs_le]
                    exact ⟨W.neg_L_le_log hpos, (W.log_prob_le_zero x y).trans W.L_nonneg⟩
                  exact mul_le_mul_of_nonneg_left hlog_abs (U.nonneg x)
                · simp
            _ = colLoad W U y * W.L := by
                unfold colLoad
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => ?_
                split_ifs <;> simp
            _ = W.L / kappa W := by rw [hU y hy]; ring
        have hκ_pos : 0 < kappa W := kappa_pos W
        have hlt2 : |Q₁ y - Q₂ y| < δ₂ := lt_of_lt_of_le (hdist y) (min_le_right _ _)
        calc |kappa W * (Q₁ y - Q₂ y) * c y|
            = kappa W * |Q₁ y - Q₂ y| * |c y| := by
              rw [abs_mul, abs_mul, abs_of_pos hκ_pos]
          _ ≤ kappa W * |Q₁ y - Q₂ y| * (W.L / kappa W) := by
              exact mul_le_mul_of_nonneg_left hc_abs (mul_nonneg hκ_pos.le (abs_nonneg _))
          _ = |Q₁ y - Q₂ y| * W.L := by field_simp [hκ_pos.ne']
          _ ≤ δ₂ * (W.L + 1) := by
              have h1 : |Q₁ y - Q₂ y| * W.L ≤ δ₂ * W.L :=
                mul_le_mul_of_nonneg_right hlt2.le W.L_nonneg
              have h2 : δ₂ * W.L ≤ δ₂ * (W.L + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) hδ₂_pos.le
              exact h1.trans h2
          _ = ε / (2 * (Fintype.card Y : ℝ)) := by
              dsimp only [δ₂]
              have hL1 : (0 : ℝ) < W.L + 1 := by linarith [W.L_nonneg]
              field_simp [hYpos.ne', hL1.ne']
      · have h1 : Q₁ y = 0 := optOutput_eq_zero_of_not_mem_activeOptimalOutputs W hQ₁ hy
        have h2 : Q₂ y = 0 := optOutput_eq_zero_of_not_mem_activeOptimalOutputs W hQ₂ hy
        rw [h1, h2, sub_self, mul_zero, zero_mul, abs_zero]
        positivity
    calc ∑ y : Y, |kappa W * (Q₁ y - Q₂ y) * c y|
        ≤ ∑ _y : Y, (ε / (2 * (Fintype.card Y : ℝ))) := Finset.sum_le_sum fun y _ => hpt y
      _ = (Fintype.card Y : ℝ) * (ε / (2 * (Fintype.card Y : ℝ))) := by simp
      _ = ε / 2 := by field_simp [hYpos.ne']
  linarith

/-! ### 2. Uniform Second-Order Taylor Lemma (Catch #9) -/

private lemma sqrt_mul_log_sq_le_three {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    s ^ ((1 : ℝ) / 2) * (Real.log s) ^ 2 ≤ 3 := by
  let v : ℝ := -Real.log s / 2
  have hv0 : 0 ≤ v := by
    dsimp only [v]
    have hlog : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs1
    linarith
  have hs_rpow : s ^ ((1 : ℝ) / 2) = Real.exp (-v) := by
    rw [Real.rpow_def_of_pos hs0]
    congr 1
    dsimp only [v]
    ring
  have hlog_sq : (Real.log s) ^ 2 = 4 * v ^ 2 := by
    dsimp only [v]
    ring
  rw [hs_rpow, hlog_sq, Real.exp_neg]
  have hexp_pos : 0 < Real.exp v := Real.exp_pos v
  rw [inv_mul_le_iff₀ hexp_pos]
  have hsum := Real.sum_le_exp_of_nonneg hv0 4
  have hsum_eval : ∑ i ∈ Finset.range 4, v ^ i / (Nat.factorial i : ℝ) =
      1 + v + v ^ 2 / 2 + v ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum_eval] at hsum
  have hpoly : 4 * v ^ 2 ≤ 3 * (1 + v + v ^ 2 / 2 + v ^ 3 / 6) := by
    have hdiff : 3 * (1 + v + v ^ 2 / 2 + v ^ 3 / 6) - 4 * v ^ 2 =
        (v ^ 3 - 5 * v ^ 2 + 6 * v + 6) / 2 := by ring
    suffices h : 0 ≤ v ^ 3 - 5 * v ^ 2 + 6 * v + 6 by linarith
    by_cases hv : v ≤ 24
    · have hid : v ^ 3 - 5 * v ^ 2 + 6 * v + 6 = v * (v - 5 / 2) ^ 2 + (6 - v / 4) := by ring
      rw [hid]
      have h1 : 0 ≤ v * (v - 5 / 2) ^ 2 := mul_nonneg hv0 (sq_nonneg _)
      linarith
    · push Not at hv
      have hid : v ^ 3 - 5 * v ^ 2 + 6 * v + 6 = v ^ 2 * (v - 5) + 6 * v + 6 := by ring
      rw [hid]
      have h1 : 0 ≤ v ^ 2 * (v - 5) := mul_nonneg (sq_nonneg v) (by linarith)
      linarith
  linarith

/-- **Uniform 2nd-order Taylor remainder (Catch #9)**:
    For all `s ∈ [0, 1]`, `w ∈ [W.minPos, 1]`, `α ∈ [0, 1/2]`,
    `0 ≤ s^(1 - α) * w^α - s - α * s * log(w / s) ≤ (W.L^2 + 3) * α^2`. -/
theorem rpow_taylor_two_sided {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {s w α : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw0 : W.minPos ≤ w) (hw1 : w ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    0 ≤ s ^ (1 - α) * w ^ α - s - α * s * Real.log (w / s) ∧
    s ^ (1 - α) * w ^ α - s - α * s * Real.log (w / s) ≤ (W.L ^ 2 + 3) * α ^ 2 := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · have h1m : 1 - α ≠ 0 := by linarith
    rw [Real.zero_rpow h1m, zero_mul, sub_zero, mul_zero, zero_mul, sub_zero]
    exact ⟨le_rfl, by positivity⟩
  · have hw_pos : 0 < w := lt_of_lt_of_le W.minPos_pos hw0
    let c : ℝ := Real.log (w / s)
    let f : ℝ → ℝ := fun t => s * Real.exp (t * c)
    let f' : ℝ → ℝ := fun t => s * c * Real.exp (t * c)
    let f'' : ℝ → ℝ := fun t => s * c ^ 2 * Real.exp (t * c)
    have hf_eq : ∀ t : ℝ, f t = s ^ (1 - t) * w ^ t := by
      intro t
      dsimp only [f, c]
      rw [Real.rpow_def_of_pos hs_pos, Real.rpow_def_of_pos hw_pos,
        Real.log_div hw_pos.ne' hs_pos.ne', ← Real.exp_add]
      conv_lhs => lhs; rw [← Real.exp_log hs_pos]
      rw [← Real.exp_add]
      congr 1
      ring
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
      intro t
      have h1 : HasDerivAt (fun u => u * c) c t := by
        simpa using (hasDerivAt_id t).mul_const c
      have h2 := h1.exp.const_mul s
      convert h2 using 1
      dsimp only [f']
      ring
    have hf'_deriv : ∀ t : ℝ, HasDerivAt f' (f'' t) t := by
      intro t
      have h1 : HasDerivAt (fun u => u * c) c t := by
        simpa using (hasDerivAt_id t).mul_const c
      have h2 := h1.exp.const_mul (s * c)
      convert h2 using 1
      dsimp only [f'']
      ring
    let M : ℝ := 2 * W.L ^ 2 + 6
    have hf''_bounds : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ f'' t ∧ f'' t ≤ M := by
      intro t ht
      constructor
      · dsimp only [f'']
        exact mul_nonneg (mul_nonneg hs_pos.le (sq_nonneg c)) (Real.exp_pos _).le
      · have hrew : f'' t = s ^ (1 - t) * w ^ t * (Real.log w - Real.log s) ^ 2 := by
          have h := hf_eq t
          dsimp only [f'', c]
          rw [Real.log_div hw_pos.ne' hs_pos.ne']
          have h1 : s * (Real.log w - Real.log s) ^ 2 * Real.exp (t * (Real.log w - Real.log s)) =
              f t * (Real.log w - Real.log s) ^ 2 := by
            dsimp only [f, c]
            rw [Real.log_div hw_pos.ne' hs_pos.ne']
            ring
          rw [h1, h]
        rw [hrew]
        have hs_le : s ^ (1 - t) ≤ s ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hs_pos hs1 (by linarith [ht.2])
        have hw_le : w ^ t ≤ 1 := Real.rpow_le_one hw_pos.le hw1 ht.1
        have hprod_le : s ^ (1 - t) * w ^ t ≤ s ^ ((1 : ℝ) / 2) := by
          calc s ^ (1 - t) * w ^ t ≤ s ^ (1 - t) * 1 :=
                mul_le_mul_of_nonneg_left hw_le (Real.rpow_nonneg hs_pos.le _)
            _ = s ^ (1 - t) := mul_one _
            _ ≤ s ^ ((1 : ℝ) / 2) := hs_le
        have hsq : (Real.log w - Real.log s) ^ 2 ≤ 2 * (Real.log w) ^ 2 + 2 * (Real.log s) ^ 2 := by
          nlinarith [sq_nonneg (Real.log w + Real.log s)]
        have hlogw_sq : (Real.log w) ^ 2 ≤ W.L ^ 2 := by
          have h1 : -W.L ≤ Real.log w := by
            unfold DMC.L
            rw [neg_neg]
            exact Real.log_le_log W.minPos_pos hw0
          have h2 : Real.log w ≤ 0 := Real.log_nonpos hw_pos.le hw1
          nlinarith [W.L_nonneg]
        have hs_half_le1 : s ^ ((1 : ℝ) / 2) ≤ 1 :=
          Real.rpow_le_one hs_pos.le hs1 (by norm_num)
        have hlogs_bd : s ^ ((1 : ℝ) / 2) * (Real.log s) ^ 2 ≤ 3 :=
          sqrt_mul_log_sq_le_three hs_pos hs1
        have hs_half_nn : 0 ≤ s ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hs_pos.le _
        calc s ^ (1 - t) * w ^ t * (Real.log w - Real.log s) ^ 2
            ≤ s ^ ((1 : ℝ) / 2) * (Real.log w - Real.log s) ^ 2 :=
              mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
          _ ≤ s ^ ((1 : ℝ) / 2) * (2 * (Real.log w) ^ 2 + 2 * (Real.log s) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hs_half_nn
          _ = 2 * (s ^ ((1 : ℝ) / 2) * (Real.log w) ^ 2) +
              2 * (s ^ ((1 : ℝ) / 2) * (Real.log s) ^ 2) := by ring
          _ ≤ 2 * (1 * W.L ^ 2) + 2 * 3 := by
              have h1 : s ^ ((1 : ℝ) / 2) * (Real.log w) ^ 2 ≤ 1 * W.L ^ 2 :=
                mul_le_mul hs_half_le1 hlogw_sq (sq_nonneg _) zero_le_one
              linarith
          _ = M := by dsimp only [M]; ring
    have hf'_mono : MonotoneOn f' (Set.Icc (0 : ℝ) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact (continuous_iff_continuousAt.mpr fun t => (hf'_deriv t).continuousAt).continuousOn
      · exact fun t _ => (hf'_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hf'_deriv t).deriv]
        exact (hf''_bounds t (interior_subset ht)).1
    let g₁ : ℝ → ℝ := fun t => f' t - f' 0 - M * t
    have hg₁_deriv : ∀ t, HasDerivAt g₁ (f'' t - M) t := by
      intro t
      have h1 := ((hf'_deriv t).sub_const (f' 0)).fun_sub ((hasDerivAt_id t).const_mul M)
      simpa [g₁] using h1
    have hg₁_anti : AntitoneOn g₁ (Set.Icc (0 : ℝ) (1 / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
      · exact (continuous_iff_continuousAt.mpr fun t => (hg₁_deriv t).continuousAt).continuousOn
      · exact fun t _ => (hg₁_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hg₁_deriv t).deriv]
        linarith [(hf''_bounds t (interior_subset ht)).2]
    let hlo : ℝ → ℝ := fun t => f t - f 0 - f' 0 * t
    have hhlo_deriv : ∀ t, HasDerivAt hlo (f' t - f' 0) t := by
      intro t
      have h1 := ((hf_deriv t).sub_const (f 0)).fun_sub ((hasDerivAt_id t).const_mul (f' 0))
      simpa [hlo] using h1
    have hhlo_mono : MonotoneOn hlo (Set.Icc (0 : ℝ) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact (continuous_iff_continuousAt.mpr fun t => (hhlo_deriv t).continuousAt).continuousOn
      · exact fun t _ => (hhlo_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hhlo_deriv t).deriv]
        have hmem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
        linarith [hf'_mono ⟨le_rfl, by norm_num⟩ hmem hmem.1]
    let hhi : ℝ → ℝ := fun t => f t - f 0 - f' 0 * t - (M / 2) * t ^ 2
    have hhhi_deriv : ∀ t, HasDerivAt hhi (f' t - f' 0 - M * t) t := by
      intro t
      have h1 := (((hf_deriv t).sub_const (f 0)).fun_sub ((hasDerivAt_id t).const_mul (f' 0))).fun_sub
        ((hasDerivAt_pow 2 t).const_mul (M / 2))
      have hval : f' t - f' 0 - M * t = f' t - f' 0 * 1 - M / 2 * ((2 : ℕ) * t ^ (2 - 1)) := by
        norm_num; ring
      rw [hval]
      exact h1
    have hhhi_anti : AntitoneOn hhi (Set.Icc (0 : ℝ) (1 / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
      · exact (continuous_iff_continuousAt.mpr fun t => (hhhi_deriv t).continuousAt).continuousOn
      · exact fun t _ => (hhhi_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hhhi_deriv t).deriv]
        have hmem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
        have h0 := hg₁_anti ⟨le_rfl, by norm_num⟩ hmem hmem.1
        dsimp only [g₁] at h0
        linarith
    have hα_mem : α ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hα0, hα1⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
    have h1 := hhlo_mono h0_mem hα_mem hα0
    have h2 := hhhi_anti h0_mem hα_mem hα0
    have hf0 : f 0 = s := by simp [f]
    have hf'0 : f' 0 = s * Real.log (w / s) := by simp [f', c]
    have hfα : f α = s ^ (1 - α) * w ^ α := hf_eq α
    dsimp only [hlo, hhi, M] at h1 h2
    rw [hfα, hf0, hf'0] at h1 h2
    constructor <;> linarith

/-- Uniform absolute 2nd-order Taylor remainder (Catch #9). -/
theorem rpow_taylor_remainder_uniform {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {s w α : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw0 : W.minPos ≤ w) (hw1 : w ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    |s ^ (1 - α) * w ^ α - s - α * s * Real.log (w / s)| ≤ (W.L ^ 2 + 3) * α ^ 2 := by
  obtain ⟨hlo, hhi⟩ := rpow_taylor_two_sided W hs0 hs1 hw0 hw1 hα0 hα1
  rw [abs_of_nonneg hlo]
  exact hhi

/-! ### 3. Tight Endpoint Bound and `B_finite` -/

/-- Tight lower bound `w_* * κ^{-ρ} ≤ Z_W(ρ)` for all `ρ ≥ 0`, proved via Hölder with `Q ∈ 𝒬`. -/
theorem gallagerZ_ge_minPos_mul_kappa_neg_rho {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    W.minPos * (kappa W) ^ (-ρ) ≤ gallagerZ W ρ := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · rw [neg_zero, Real.rpow_zero, mul_one, gallagerZ_zero]
    exact W.minPos_le_one
  · obtain ⟨Q, hQ⟩ := optOutputDists_nonempty W
    have hp_pos : 0 < 1 + ρ := by linarith
    have hα_pos : 0 < 1 / (1 + ρ) := div_pos one_pos hp_pos
    have hα_le1 : 1 / (1 + ρ) ≤ 1 := div_le_one_of_le₀ (by linarith) hp_pos.le
    have h1m_pos : 0 < ρ / (1 + ρ) := div_pos hρ_pos hp_pos
    have h1m_eq : 1 - 1 / (1 + ρ) = ρ / (1 + ρ) := by field_simp [hp_pos.ne']; ring
    have hκ_pos : 0 < kappa W := kappa_pos W
    apply le_gallagerZ W ρ
    intro π
    let s : Y → ℝ := fun y => ∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))
    have hs_nn : ∀ y, 0 ≤ s y := fun y =>
      Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)
    let p : ℝ := 1 + ρ
    let q : ℝ := (1 + ρ) / ρ
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨by dsimp only [p]; linarith, ?_⟩
      dsimp only [p, q]
      field_simp [hp_pos.ne', hρ_pos.ne']
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset Y))
      (f := s) (g := fun y => (Q y) ^ (ρ / (1 + ρ))) hpq
      (fun y _ => hs_nn y) (fun y _ => Real.rpow_nonneg (Q.nonneg y) _)
    have hQ_norm : (∑ y : Y, ((Q y) ^ (ρ / (1 + ρ))) ^ q) ^ (1 / q) = 1 := by
      have hterm : ∀ y : Y, ((Q y) ^ (ρ / (1 + ρ))) ^ q = Q y := by
        intro y
        rw [← Real.rpow_mul (Q.nonneg y)]
        have hexp : ρ / (1 + ρ) * q = 1 := by
          dsimp only [q]
          field_simp [hp_pos.ne', hρ_pos.ne']
        rw [hexp, Real.rpow_one]
      simp_rw [hterm, Q.sum_eq_one, Real.one_rpow]
    rw [hQ_norm, mul_one] at hholder
    have hrow_lb : ∀ x : X,
        W.minPos ^ (1 / (1 + ρ)) * (kappa W) ^ (-(ρ / (1 + ρ))) ≤
          ∑ y : Y, (W.prob x y) ^ (1 / (1 + ρ)) * (Q y) ^ (ρ / (1 + ρ)) := by
      intro x
      have hQx_pos : 0 < rowSuppMass W Q x := rowSuppMass_pos_of_mem_optOutputDists W hQ x
      have hterm_ge : ∀ y ∈ W.supp x,
          W.minPos ^ (1 / (1 + ρ)) * (rowSuppMass W Q x) ^ (-(1 / (1 + ρ))) * Q y ≤
            (W.prob x y) ^ (1 / (1 + ρ)) * (Q y) ^ (ρ / (1 + ρ)) := by
        intro y hy
        have hWpos : 0 < W.prob x y := (W.mem_supp_iff x y).mp hy
        have hWge : W.minPos ^ (1 / (1 + ρ)) ≤ (W.prob x y) ^ (1 / (1 + ρ)) :=
          Real.rpow_le_rpow W.minPos_pos.le (W.minPos_le hWpos) hα_pos.le
        have hQle : Q y ≤ rowSuppMass W Q x :=
          Finset.single_le_sum (fun y' _ => Q.nonneg y') hy
        have hQpow : (rowSuppMass W Q x) ^ (-(1 / (1 + ρ))) * Q y ≤ (Q y) ^ (ρ / (1 + ρ)) := by
          rcases eq_or_lt_of_le (Q.nonneg y) with hQ0 | hQpos
          · rw [← hQ0, mul_zero, Real.zero_rpow h1m_pos.ne']
          · have hratio_le : Q y / rowSuppMass W Q x ≤ 1 := (div_le_one hQx_pos).mpr hQle
            have hrpow := Real.rpow_le_rpow_of_exponent_ge (div_pos hQpos hQx_pos) hratio_le
              (by linarith [hα_pos, h1m_eq] : ρ / (1 + ρ) ≤ 1)
            rw [Real.rpow_one, Real.div_rpow hQpos.le hQx_pos.le] at hrpow
            have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hQx_pos.le (ρ / (1 + ρ)))
            have hcancel : (rowSuppMass W Q x) ^ (ρ / (1 + ρ)) * ((Q y) ^ (ρ / (1 + ρ)) /
                (rowSuppMass W Q x) ^ (ρ / (1 + ρ))) = (Q y) ^ (ρ / (1 + ρ)) := by
              field_simp [(Real.rpow_pos_of_pos hQx_pos _).ne']
            rw [hcancel] at hmul
            have hL : (rowSuppMass W Q x) ^ (ρ / (1 + ρ)) * (Q y / rowSuppMass W Q x) =
                (rowSuppMass W Q x) ^ (-(1 / (1 + ρ))) * Q y := by
              have hexp : (rowSuppMass W Q x) ^ (ρ / (1 + ρ)) / rowSuppMass W Q x =
                  (rowSuppMass W Q x) ^ (-(1 / (1 + ρ))) := by
                conv_lhs => rhs; rw [← Real.rpow_one (rowSuppMass W Q x)]
                rw [← Real.rpow_sub hQx_pos]
                congr 1
                field_simp [hp_pos.ne']
                ring
              rw [mul_div_assoc', ← hexp]
              ring
            linarith
        calc W.minPos ^ (1 / (1 + ρ)) * (rowSuppMass W Q x) ^ (-(1 / (1 + ρ))) * Q y
            = W.minPos ^ (1 / (1 + ρ)) * ((rowSuppMass W Q x) ^ (-(1 / (1 + ρ))) * Q y) := by ring
          _ ≤ (W.prob x y) ^ (1 / (1 + ρ)) * (Q y) ^ (ρ / (1 + ρ)) :=
              mul_le_mul hWge hQpow
                (mul_nonneg (Real.rpow_nonneg hQx_pos.le _) (Q.nonneg y))
                (Real.rpow_nonneg hWpos.le _)
      have hsum_supp :
          W.minPos ^ (1 / (1 + ρ)) * (rowSuppMass W Q x) ^ (ρ / (1 + ρ)) ≤
            ∑ y ∈ W.supp x, (W.prob x y) ^ (1 / (1 + ρ)) * (Q y) ^ (ρ / (1 + ρ)) := by
        calc W.minPos ^ (1 / (1 + ρ)) * (rowSuppMass W Q x) ^ (ρ / (1 + ρ))
            = W.minPos ^ (1 / (1 + ρ)) * (rowSuppMass W Q x) ^ (-(1 / (1 + ρ))) *
                rowSuppMass W Q x := by
              rw [mul_assoc]
              congr 1
              conv_rhs => rhs; rw [← Real.rpow_one (rowSuppMass W Q x)]
              rw [← Real.rpow_add hQx_pos]
              congr 1
              field_simp [hp_pos.ne']
              ring
          _ = ∑ y ∈ W.supp x,
                W.minPos ^ (1 / (1 + ρ)) * (rowSuppMass W Q x) ^ (-(1 / (1 + ρ))) * Q y := by
              unfold rowSuppMass
              rw [Finset.mul_sum]
          _ ≤ ∑ y ∈ W.supp x, (W.prob x y) ^ (1 / (1 + ρ)) * (Q y) ^ (ρ / (1 + ρ)) :=
              Finset.sum_le_sum fun y hy => hterm_ge y hy
      have hQ_ge : (kappa W) ^ (-(ρ / (1 + ρ))) ≤ (rowSuppMass W Q x) ^ (ρ / (1 + ρ)) := by
        have h1 : (1 / kappa W) ^ (ρ / (1 + ρ)) ≤ (rowSuppMass W Q x) ^ (ρ / (1 + ρ)) :=
          Real.rpow_le_rpow (div_nonneg zero_le_one hκ_pos.le) (hQ x) h1m_pos.le
        rw [one_div, Real.inv_rpow hκ_pos.le, ← Real.rpow_neg hκ_pos.le] at h1
        exact h1
      have hsub : ∑ y ∈ W.supp x, (W.prob x y) ^ (1 / (1 + ρ)) * (Q y) ^ (ρ / (1 + ρ)) ≤
          ∑ y : Y, (W.prob x y) ^ (1 / (1 + ρ)) * (Q y) ^ (ρ / (1 + ρ)) :=
        Finset.sum_le_univ_sum_of_nonneg fun y =>
          mul_nonneg (Real.rpow_nonneg (W.nonneg x y) _) (Real.rpow_nonneg (Q.nonneg y) _)
      exact (mul_le_mul_of_nonneg_left hQ_ge (Real.rpow_nonneg W.minPos_pos.le _)).trans
        (hsum_supp.trans hsub)
    have hinner_ge : W.minPos ^ (1 / (1 + ρ)) * (kappa W) ^ (-(ρ / (1 + ρ))) ≤
        ∑ y : Y, s y * (Q y) ^ (ρ / (1 + ρ)) := by
      have hexpand : ∑ y : Y, s y * (Q y) ^ (ρ / (1 + ρ)) =
          ∑ x : X, π x * ∑ y : Y, (W.prob x y) ^ (1 / (1 + ρ)) * (Q y) ^ (ρ / (1 + ρ)) := by
        dsimp only [s]
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hexpand]
      calc W.minPos ^ (1 / (1 + ρ)) * (kappa W) ^ (-(ρ / (1 + ρ)))
          = ∑ x : X, π x * (W.minPos ^ (1 / (1 + ρ)) * (kappa W) ^ (-(ρ / (1 + ρ)))) := by
            rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
        _ ≤ ∑ x : X, π x * ∑ y : Y, (W.prob x y) ^ (1 / (1 + ρ)) * (Q y) ^ (ρ / (1 + ρ)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow_lb x) (π.nonneg x)
    have hcomb := hinner_ge.trans hholder
    have hraise := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg W.minPos_pos.le _) (Real.rpow_nonneg hκ_pos.le _))
      hcomb hp_pos.le
    have hLHS : (W.minPos ^ (1 / (1 + ρ)) * (kappa W) ^ (-(ρ / (1 + ρ)))) ^ p =
        W.minPos * (kappa W) ^ (-ρ) := by
      rw [Real.mul_rpow (Real.rpow_nonneg W.minPos_pos.le _) (Real.rpow_nonneg hκ_pos.le _),
        ← Real.rpow_mul W.minPos_pos.le, ← Real.rpow_mul hκ_pos.le]
      dsimp only [p]
      have h1 : 1 / (1 + ρ) * (1 + ρ) = 1 := one_div_mul_cancel hp_pos.ne'
      have h2 : -(ρ / (1 + ρ)) * (1 + ρ) = -ρ := by field_simp [hp_pos.ne']
      rw [h1, h2, Real.rpow_one]
    have hRHS : ((∑ y : Y, (s y) ^ p) ^ (1 / p)) ^ p = gallagerObj W ρ π := by
      have hsum_nn : 0 ≤ ∑ y : Y, (s y) ^ p :=
        Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hs_nn y) p
      rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      rfl
    rw [hLHS, hRHS] at hraise
    exact hraise

/-- Tight upper bound `G_W(ρ) - ρ * R₀(W) ≤ W.L` for all `ρ ≥ 0`. -/
theorem gallagerG_sub_mul_R0_le_L {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gallagerG W ρ - ρ * R0 W ≤ W.L := by
  have hlo := gallagerZ_ge_minPos_mul_kappa_neg_rho W hρ
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hrpow_pos : 0 < (kappa W) ^ (-ρ) := Real.rpow_pos_of_pos hκ_pos _
  have hlog := Real.log_le_log (mul_pos W.minPos_pos hrpow_pos) hlo
  rw [Real.log_mul W.minPos_pos.ne' hrpow_pos.ne', Real.log_rpow hκ_pos] at hlog
  unfold gallagerG R0 DMC.L
  linarith

/-- Sharp endpoint finiteness: `E_sp(W, R₀) ≠ ⊤` and `B = E_sp(W, R₀) ≤ W.L`. -/
theorem B_finite {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    spherePackingExp W (R0 W) ≠ ⊤ ∧ spherePackingReal W (R0 W) ≤ W.L := by
  refine ⟨spherePackingExp_ne_top_of_ge_R0 W le_rfl, ?_⟩
  have hle : spherePackingExp W (R0 W) ≤ ENNReal.ofReal W.L := by
    refine iSup₂_le fun ρ hρ => ENNReal.ofReal_le_ofReal (gallagerG_sub_mul_R0_le_L W hρ)
  rw [spherePackingExp_eq_ofReal_of_ge_R0 W le_rfl] at hle
  exact (ENNReal.ofReal_le_ofReal_iff W.L_nonneg).mp hle

/-! ### 4. CS §3–4 Limit-Price Characterization -/

/-- KKT first-order optimality inequality for `gallagerZ W ρ` (`CS` §3). -/
theorem gallager_kkt_ineq {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Q : Simplex Y, ∀ x : X,
      (kappa W)⁻¹ * Real.exp ((1 / (1 + ρ)) * (R0 W - (gallagerG W ρ - ρ * R0 W))) ≤
        ∑ y ∈ W.supp x, (Q y) ^ (1 - 1 / (1 + ρ)) * (W.prob x y) ^ (1 / (1 + ρ)) := by
  classical
  have hp_pos : 0 < 1 + ρ := by linarith
  let p : ℝ := 1 + ρ
  let α : ℝ := 1 / (1 + ρ)
  have hα_pos : 0 < α := div_pos one_pos hp_pos
  obtain ⟨π, hπ⟩ := gallagerZ_attained W hρ.le
  let Z : ℝ := gallagerZ W ρ
  have hZ_pos : 0 < Z := gallagerZ_pos W hρ.le
  let a : Y → ℝ := fun y => ∑ x : X, π x * (W.prob x y) ^ α
  have ha_nn : ∀ y, 0 ≤ a y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)
  have hsum_a : ∑ y : Y, (a y) ^ p = Z := hπ
  let Q : Simplex Y :=
    { val := fun y => (a y) ^ p / Z
      nonneg := fun y => div_nonneg (Real.rpow_nonneg (ha_nn y) p) hZ_pos.le
      sum_eq_one := by rw [← Finset.sum_div, hsum_a, div_self hZ_pos.ne'] }
  refine ⟨Q, fun x₀ => ?_⟩
  let b : Y → ℝ := fun y => (W.prob x₀ y) ^ α
  have hb_nn : ∀ y, 0 ≤ b y := fun y => Real.rpow_nonneg (W.nonneg x₀ y) _
  let g : ℝ → ℝ := fun t => ∑ y : Y, ((1 - t) * a y + t * b y) ^ p
  have hg_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, g 0 ≤ g t := by
    intro t ht
    let πt : Simplex X :=
      { val := fun x => (1 - t) * π x + t * (if x = x₀ then 1 else 0)
        nonneg := fun x => by
          have h1 : 0 ≤ (1 - t) * π x := mul_nonneg (by linarith [ht.2]) (π.nonneg x)
          have h2 : 0 ≤ t * (if x = x₀ then (1 : ℝ) else 0) :=
            mul_nonneg ht.1 (by split_ifs <;> norm_num)
          linarith
        sum_eq_one := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, π.sum_eq_one,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring }
    have hgt : g t = gallagerObj W ρ πt := by
      unfold g gallagerObj
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      have h1 : ∑ x : X, πt x * (W.prob x y) ^ α =
          (1 - t) * a y + t * b y := by
        dsimp only [πt, a, b]
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single x₀]
        · simp
        · intro x _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ x₀)).elim
      exact h1.symm
    have hg0 : g 0 = Z := by
      simp only [g, sub_zero, one_mul, zero_mul, add_zero]
      exact hsum_a
    rw [hg0, hgt]
    exact gallagerZ_le W ρ πt
  have hterm_deriv : ∀ y : Y,
      HasDerivWithinAt (fun t => ((1 - t) * a y + t * b y) ^ p)
        (p * (a y) ^ (p - 1) * (b y - a y)) (Set.Ici 0) 0 := by
    intro y
    rcases eq_or_lt_of_le (ha_nn y) with ha0 | hapos
    · have hzero_deriv : p * (a y) ^ (p - 1) * (b y - a y) = 0 := by
        rw [← ha0, Real.zero_rpow (by dsimp only [p]; linarith : p - 1 ≠ 0)]
        ring
      rw [hzero_deriv, hasDerivWithinAt_iff_tendsto_slope]
      have hslope : ∀ t ∈ Set.Ioi (0 : ℝ),
          slope (fun u => ((1 - u) * a y + u * b y) ^ p) 0 t =
            t ^ ρ * (b y) ^ p := by
        intro t ht
        have htpos : 0 < t := ht
        have hp_ne : p ≠ 0 := hp_pos.ne'
        rw [slope_def_field, ← ha0]
        simp only [mul_zero, zero_add, zero_mul, sub_zero]
        rw [Real.zero_rpow hp_ne, sub_zero, Real.mul_rpow htpos.le (hb_nn y),
          mul_div_right_comm, ← Real.rpow_sub_one htpos.ne']
        congr 2
        dsimp only [p]
        ring
      have htend : Tendsto (fun t : ℝ => t ^ ρ * (b y) ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hpow : Tendsto (fun t : ℝ => t ^ ρ) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ ρ)) :=
          ((Real.continuous_rpow_const hρ.le).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        rw [Real.zero_rpow hρ.ne'] at hpow
        simpa using hpow.mul_const ((b y) ^ p)
      have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
        ext u; simp [lt_iff_le_and_ne, ne_comm]
      rw [hset]
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hslope t ht).symm
    · have hlin : HasDerivAt (fun t : ℝ => (1 - t) * a y + t * b y) (b y - a y) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (1 - t) * a y) (-a y) 0 := by
          have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 0)
          simpa using hsub.mul_const (a y)
        have h2 : HasDerivAt (fun t : ℝ => t * b y) (b y) 0 := by
          simpa using (hasDerivAt_id 0).mul_const (b y)
        have hadd := h1.fun_add h2
        have hval_d : -a y + b y = b y - a y := by ring
        rw [hval_d] at hadd
        exact hadd
      have hval : (1 - (0 : ℝ)) * a y + (0 : ℝ) * b y = a y := by ring
      have hrp := hlin.rpow_const (p := p) (Or.inl (by rw [hval]; exact hapos.ne'))
      rw [hval] at hrp
      have hderiv_eq : (b y - a y) * p * (a y) ^ (p - 1) = p * (a y) ^ (p - 1) * (b y - a y) := by ring
      rw [hderiv_eq] at hrp
      exact hrp.hasDerivWithinAt
  have hg_deriv : HasDerivWithinAt g (∑ y : Y, p * (a y) ^ (p - 1) * (b y - a y)) (Set.Ici 0) 0 :=
    HasDerivWithinAt.fun_sum fun y _ => hterm_deriv y
  have hderiv_nn : 0 ≤ ∑ y : Y, p * (a y) ^ (p - 1) * (b y - a y) := by
    have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
      ext u; simp [lt_iff_le_and_ne, ne_comm]
    rw [hasDerivWithinAt_iff_tendsto_slope, hset] at hg_deriv
    refine ge_of_tendsto hg_deriv ?_
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hg_ge t ⟨ht.1.le, ht.2.le⟩)) ht.1.le
  have hsum_ge : Z ≤ ∑ y : Y, (a y) ^ ρ * b y := by
    have hrewrite : (∑ y : Y, p * (a y) ^ (p - 1) * (b y - a y)) =
        p * ((∑ y : Y, (a y) ^ ρ * b y) - Z) := by
      rw [mul_sub, Finset.mul_sum]
      have hZ_eq : p * Z = ∑ y : Y, p * (a y) ^ (p - 1) * a y := by
        rw [← hsum_a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_assoc]
        congr 1
        rcases eq_or_lt_of_le (ha_nn y) with ha0 | hapos
        · rw [← ha0, Real.zero_rpow hp_pos.ne', mul_zero]
        · conv_rhs => rhs; rw [← Real.rpow_one (a y)]
          rw [← Real.rpow_add hapos]
          congr 1; ring
      rw [hZ_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hp1 : p - 1 = ρ := by dsimp only [p]; ring
      rw [hp1]
      ring
    rw [hrewrite] at hderiv_nn
    have hsub : 0 ≤ (∑ y : Y, (a y) ^ ρ * b y) - Z :=
      nonneg_of_mul_nonneg_right hderiv_nn hp_pos
    linarith
  have hQ_rpow : ∀ y : Y, (a y) ^ ρ = Z ^ (1 - α) * (Q y) ^ (1 - α) := by
    intro y
    have h1m : 1 - α = ρ / p := by dsimp only [α, p]; field_simp [hp_pos.ne']; ring
    dsimp only [Q]
    rw [Real.div_rpow (Real.rpow_nonneg (ha_nn y) p) hZ_pos.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hZ_pos _).ne',
      ← Real.rpow_mul (ha_nn y), h1m, mul_div_cancel₀ _ hp_pos.ne']
  have hdivZ : Z ^ α ≤ ∑ y : Y, (Q y) ^ (1 - α) * b y := by
    have h1 : Z ≤ Z ^ (1 - α) * ∑ y : Y, (Q y) ^ (1 - α) * b y := by
      calc Z ≤ ∑ y : Y, (a y) ^ ρ * b y := hsum_ge
        _ = ∑ y : Y, (Z ^ (1 - α) * (Q y) ^ (1 - α)) * b y := by simp_rw [hQ_rpow]
        _ = Z ^ (1 - α) * ∑ y : Y, (Q y) ^ (1 - α) * b y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
    have hZ1m_pos : 0 < Z ^ (1 - α) := Real.rpow_pos_of_pos hZ_pos _
    have hZ_split : Z = Z ^ (1 - α) * Z ^ α := by
      rw [← Real.rpow_add hZ_pos, sub_add_cancel, Real.rpow_one]
    conv_lhs at h1 => rw [hZ_split]
    exact le_of_mul_le_mul_left h1 hZ1m_pos
  have hZ_exp : Z ^ α = (kappa W)⁻¹ * Real.exp (α * (R0 W - (gallagerG W ρ - ρ * R0 W))) := by
    rw [Real.rpow_def_of_pos hZ_pos]
    have hκ_pos : 0 < kappa W := kappa_pos W
    have hκ_inv : (kappa W)⁻¹ = Real.exp (-R0 W) := by
      rw [Real.exp_neg, R0, Real.exp_log hκ_pos]
    rw [hκ_inv, ← Real.exp_add]
    congr 1
    have hlogZ : Real.log Z = -gallagerG W ρ := by
      dsimp only [Z, gallagerG]
      ring
    rw [hlogZ]
    dsimp only [α]
    field_simp [hp_pos.ne']
    ring
  rw [← hZ_exp]
  refine hdivZ.trans (le_of_eq ?_)
  symm
  apply Finset.sum_subset (Finset.subset_univ (W.supp x₀))
  intro y _ hy
  rw [W.mem_supp_iff, not_lt] at hy
  have h0 : W.prob x₀ y = 0 := le_antisymm hy (W.nonneg x₀ y)
  change (Q y) ^ (1 - α) * (W.prob x₀ y) ^ α = 0
  rw [h0, Real.zero_rpow hα_pos.ne', mul_zero]

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i t hi ih =>
    have hfun : (fun a => ∑ j ∈ insert i t, f j a) = fun a => f i a + ∑ j ∈ t, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (L i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i t hi ih =>
    have hfun : (fun a => ∑ j ∈ insert i t, f j a) = fun a => f i a + ∑ j ∈ t, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Compactness of the simplex `{ u : α → ℝ | (∀ a, 0 ≤ u a) ∧ ∑ a, u a = 1 }`. -/
lemma isCompact_simplexSet {α : Type*} [Fintype α] :
    IsCompact { u : α → ℝ | (∀ a, 0 ≤ u a) ∧ ∑ a : α, u a = 1 } := by
  have hEq : { u : α → ℝ | (∀ a, 0 ≤ u a) ∧ ∑ a : α, u a = 1 } =
      (Set.univ.pi fun _ : α => Set.Icc (0 : ℝ) 1) ∩ { u : α → ℝ | ∑ a : α, u a = 1 } := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      true_implies]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨fun a => ⟨h0 a, ?_⟩, h1⟩
      have := Finset.single_le_sum (fun a' _ => h0 a') (Finset.mem_univ a)
      linarith
    · rintro ⟨hI, h1⟩
      exact ⟨fun a => (hI a).1, h1⟩
  rw [hEq]
  refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
  exact isClosed_eq (continuous_sum_finset Finset.univ (fun a (u : α → ℝ) => u a) fun a _ => continuous_apply a) continuous_const

/-- **CS §3 core theorem**: If `L` is an upper cluster bound for `G_W(ρ) - ρ R₀` as `ρ → ∞`,
    then there exists `Q₀ ∈ 𝒬` with `divCost W U Q₀ ≤ L` for all `U ∈ Π`. -/
theorem exists_optOutput_divCost_le_of_frequently_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (L : ℝ)
    (hfreq : ∀ ε > 0, ∀ M : ℝ, ∃ ρ ≥ M, gallagerG W ρ - ρ * R0 W ≤ L + ε) :
    ∃ Q₀ ∈ optOutputDists W, ∀ U ∈ optInputDists W, divCost W U Q₀ ≤ L := by
  classical
  have : Nonempty Y := nonempty_Y_of_dmc W
  have hseq : ∀ k : ℕ, ∃ ρ : ℝ, max (1 : ℝ) (k : ℝ) ≤ ρ ∧
      gallagerG W ρ - ρ * R0 W ≤ L + 1 / ((k : ℝ) + 1) := by
    intro k
    exact hfreq (1 / ((k : ℝ) + 1)) (by positivity) (max 1 (k : ℝ))
  choose ρ hρ_ge hρ_le using hseq
  have hρ_pos : ∀ k, 0 < ρ k := fun k => lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (hρ_ge k))
  have hQ_ex : ∀ k : ℕ, ∃ Q : Simplex Y, ∀ x : X,
      (kappa W)⁻¹ * Real.exp ((1 / (1 + ρ k)) * (R0 W - (gallagerG W (ρ k) - ρ k * R0 W))) ≤
        ∑ y ∈ W.supp x, (Q y) ^ (1 - 1 / (1 + ρ k)) * (W.prob x y) ^ (1 / (1 + ρ k)) :=
    fun k => gallager_kkt_ineq W (hρ_pos k)
  choose Q hQ_kkt using hQ_ex
  have hcomp : IsCompact { q : Y → ℝ | (∀ y, 0 ≤ q y) ∧ ∑ y : Y, q y = 1 } := isCompact_simplexSet
  obtain ⟨q₀, hq₀_mem, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (x := fun k => (Q k).val) (fun k => ⟨(Q k).nonneg, (Q k).sum_eq_one⟩)
  let Q₀ : Simplex Y := ⟨q₀, hq₀_mem.1, hq₀_mem.2⟩
  have hQ_coord : ∀ y : Y, Tendsto (fun k => Q (φ k) y) atTop (nhds (Q₀ y)) :=
    fun y => (continuous_apply y).continuousAt.tendsto.comp hφ_tend
  let α : ℕ → ℝ := fun k => 1 / (1 + ρ (φ k))
  have hα_pos : ∀ k, 0 < α k := fun k => div_pos one_pos (by linarith [hρ_pos (φ k)])
  have hα_le_half : ∀ k, α k ≤ 1 / 2 := fun k => by
    dsimp only [α]
    have h1 : (1 : ℝ) ≤ ρ (φ k) := le_trans (le_max_left _ _) (hρ_ge (φ k))
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hα_tend : Tendsto α atTop (nhds 0) := by
    have hρ_tend : Tendsto (fun k : ℕ => 1 + ρ (φ k)) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
      have hk : ((φ k : ℕ) : ℝ) ≤ ρ (φ k) := le_trans (le_max_right _ _) (hρ_ge (φ k))
      change ((φ k : ℕ) : ℝ) ≤ 1 + ρ (φ k)
      linarith
    exact tendsto_const_nhds.div_atTop hρ_tend
  have hinv_k_tend : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => (φ k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  let b : ℕ → ℝ := fun k => gallagerG W (ρ (φ k)) - ρ (φ k) * R0 W
  have hb_lo : ∀ k, R0 W - Real.log (W.activeOutputs.card : ℝ) ≤ b k := fun k => by
    dsimp only [b]
    have hbnd := (gallagerG_bounds W (hρ_pos (φ k)).le).1
    linarith
  have hb_hi : ∀ k, b k ≤ W.L := fun k => gallagerG_sub_mul_R0_le_L W (hρ_pos (φ k)).le
  have hQ₀_mem : Q₀ ∈ optOutputDists W := by
    intro x
    let g_term : ℕ → ℝ := fun k =>
      rowSuppMass W (Q (φ k)) x +
      α k * (∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y)) +
      (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * (α k) ^ 2
    have hle_k : ∀ k : ℕ, (kappa W)⁻¹ * Real.exp (α k * (R0 W - W.L)) ≤ g_term k := by
      intro k
      have hkkt := hQ_kkt (φ k) x
      have hexp_le : Real.exp (α k * (R0 W - W.L)) ≤ Real.exp (α k * (R0 W - b k)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hb_hi k]) (hα_pos k).le)
      have hlhs : (kappa W)⁻¹ * Real.exp (α k * (R0 W - W.L)) ≤
          ∑ y ∈ W.supp x, (Q (φ k) y) ^ (1 - α k) * (W.prob x y) ^ (α k) :=
        (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (kappa_pos W).le)).trans hkkt
      have htaylor : ∑ y ∈ W.supp x, (Q (φ k) y) ^ (1 - α k) * (W.prob x y) ^ (α k) ≤ g_term k := by
        have hpt : ∀ y ∈ W.supp x,
            (Q (φ k) y) ^ (1 - α k) * (W.prob x y) ^ (α k) ≤
              Q (φ k) y + α k * Q (φ k) y * Real.log (W.prob x y / Q (φ k) y) +
              (W.L ^ 2 + 3) * (α k) ^ 2 := by
          intro y hy
          have hWp : 0 < W.prob x y := (W.mem_supp_iff x y).mp hy
          have h2 := (rpow_taylor_two_sided W ((Q (φ k)).nonneg y) ((Q (φ k)).le_one y)
            (W.minPos_le hWp) (W.prob_le_one x y) (hα_pos k).le (hα_le_half k)).2
          linarith
        calc ∑ y ∈ W.supp x, (Q (φ k) y) ^ (1 - α k) * (W.prob x y) ^ (α k)
            ≤ ∑ y ∈ W.supp x, (Q (φ k) y + α k * Q (φ k) y * Real.log (W.prob x y / Q (φ k) y) +
                (W.L ^ 2 + 3) * (α k) ^ 2) := Finset.sum_le_sum hpt
          _ = rowSuppMass W (Q (φ k)) x +
              α k * (∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y)) +
              ((W.supp x).card : ℝ) * ((W.L ^ 2 + 3) * (α k) ^ 2) := by
                simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_const,
                  nsmul_eq_mul]
                unfold rowSuppMass
                ring
          _ ≤ g_term k := by
                dsimp only [g_term]
                have hcard : ((W.supp x).card : ℝ) ≤ (Fintype.card Y : ℝ) := by
                  exact_mod_cast Finset.card_le_univ (W.supp x)
                have hnn : 0 ≤ (W.L ^ 2 + 3) * (α k) ^ 2 := by positivity
                nlinarith
      exact hlhs.trans htaylor
    have hlhs_tend : Tendsto (fun k => (kappa W)⁻¹ * Real.exp (α k * (R0 W - W.L)))
        atTop (nhds (1 / kappa W)) := by
      have h1 : Tendsto (fun k => α k * (R0 W - W.L)) atTop (nhds 0) := by
        simpa using hα_tend.mul_const (R0 W - W.L)
      have h2 : Tendsto (fun k => Real.exp (α k * (R0 W - W.L))) atTop (nhds 1) := by
        have hcomp := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp h1
        rw [Real.exp_zero] at hcomp
        exact hcomp
      simpa [one_div] using h2.const_mul (kappa W)⁻¹
    have hlog_term_tend : ∀ y ∈ W.supp x,
        Tendsto (fun k => Q (φ k) y * Real.log (W.prob x y / Q (φ k) y))
          atTop (nhds (Q₀ y * Real.log (W.prob x y) - Q₀ y * Real.log (Q₀ y))) := by
      intro y hy
      have hWp : 0 < W.prob x y := (W.mem_supp_iff x y).mp hy
      have hEq : ∀ k, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y) =
          Q (φ k) y * Real.log (W.prob x y) - Q (φ k) y * Real.log (Q (φ k) y) := by
        intro k
        by_cases hq : Q (φ k) y = 0
        · simp [hq]
        · rw [Real.log_div hWp.ne' hq]; ring
      simp_rw [hEq]
      exact ((hQ_coord y).mul_const (Real.log (W.prob x y))).sub
        (Real.continuous_mul_log.continuousAt.tendsto.comp (hQ_coord y))
    have hsum_log_tend :
        Tendsto (fun k => ∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y))
          atTop (nhds (∑ y ∈ W.supp x, (Q₀ y * Real.log (W.prob x y) - Q₀ y * Real.log (Q₀ y)))) :=
      tendsto_sum_finset (W.supp x)
        (fun y k => Q (φ k) y * Real.log (W.prob x y / Q (φ k) y))
        (fun y => Q₀ y * Real.log (W.prob x y) - Q₀ y * Real.log (Q₀ y))
        fun y hy => hlog_term_tend y hy
    have hrhs_tend : Tendsto g_term atTop (nhds (rowSuppMass W Q₀ x)) := by
      dsimp only [g_term]
      have h1 : Tendsto (fun k => rowSuppMass W (Q (φ k)) x) atTop (nhds (rowSuppMass W Q₀ x)) :=
        tendsto_sum_finset (W.supp x) (fun y k => Q (φ k) y) (fun y => Q₀ y) fun y _ => hQ_coord y
      have h2 : Tendsto (fun k => α k * ∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y))
          atTop (nhds 0) := by
        simpa using hα_tend.mul hsum_log_tend
      have h3 : Tendsto (fun k => (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * (α k) ^ 2)
          atTop (nhds 0) := by
        simpa using ((hα_tend.pow 2).const_mul ((Fintype.card Y : ℝ) * (W.L ^ 2 + 3)))
      simpa using (h1.add h2).add h3
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hle_k)
  refine ⟨Q₀, hQ₀_mem, fun U hU => ?_⟩
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hstep_k : ∀ k : ℕ,
      (kappa W)⁻¹ * (R0 W - L - 1 / ((φ k : ℝ) + 1)) ≤
        (∑ x : X, U x * ∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y)) +
        (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * α k := by
    intro k
    have hsum_kkt : (kappa W)⁻¹ * Real.exp (α k * (R0 W - b k)) ≤
        ∑ x : X, U x * ∑ y ∈ W.supp x, (Q (φ k) y) ^ (1 - α k) * (W.prob x y) ^ (α k) := by
      calc (kappa W)⁻¹ * Real.exp (α k * (R0 W - b k))
          = ∑ x : X, U x * ((kappa W)⁻¹ * Real.exp (α k * (R0 W - b k))) := by
            rw [← Finset.sum_mul, U.sum_eq_one, one_mul]
        _ ≤ ∑ x : X, U x * ∑ y ∈ W.supp x, (Q (φ k) y) ^ (1 - α k) * (W.prob x y) ^ (α k) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hQ_kkt (φ k) x) (U.nonneg x)
    have hlin_exp : (kappa W)⁻¹ + (kappa W)⁻¹ * (α k * (R0 W - b k)) ≤
        (kappa W)⁻¹ * Real.exp (α k * (R0 W - b k)) := by
      have h1 := Real.add_one_le_exp (α k * (R0 W - b k))
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hκ_pos.le)
      linarith
    have htaylor_sum :
        ∑ x : X, U x * ∑ y ∈ W.supp x, (Q (φ k) y) ^ (1 - α k) * (W.prob x y) ^ (α k) ≤
        (∑ x : X, U x * rowSuppMass W (Q (φ k)) x) +
        α k * (∑ x : X, U x * ∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y)) +
        (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * (α k) ^ 2 := by
      have hper_x : ∀ x : X,
          ∑ y ∈ W.supp x, (Q (φ k) y) ^ (1 - α k) * (W.prob x y) ^ (α k) ≤
            rowSuppMass W (Q (φ k)) x +
            α k * (∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y)) +
            (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * (α k) ^ 2 := by
        intro x
        have hpt : ∀ y ∈ W.supp x,
            (Q (φ k) y) ^ (1 - α k) * (W.prob x y) ^ (α k) ≤
              Q (φ k) y + α k * Q (φ k) y * Real.log (W.prob x y / Q (φ k) y) +
              (W.L ^ 2 + 3) * (α k) ^ 2 := by
          intro y hy
          have hWp : 0 < W.prob x y := (W.mem_supp_iff x y).mp hy
          have h2 := (rpow_taylor_two_sided W ((Q (φ k)).nonneg y) ((Q (φ k)).le_one y)
            (W.minPos_le hWp) (W.prob_le_one x y) (hα_pos k).le (hα_le_half k)).2
          linarith
        calc ∑ y ∈ W.supp x, (Q (φ k) y) ^ (1 - α k) * (W.prob x y) ^ (α k)
            ≤ ∑ y ∈ W.supp x, (Q (φ k) y + α k * Q (φ k) y * Real.log (W.prob x y / Q (φ k) y) +
                (W.L ^ 2 + 3) * (α k) ^ 2) := Finset.sum_le_sum hpt
          _ = rowSuppMass W (Q (φ k)) x +
              α k * (∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y)) +
              ((W.supp x).card : ℝ) * ((W.L ^ 2 + 3) * (α k) ^ 2) := by
                simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_const,
                  nsmul_eq_mul]
                unfold rowSuppMass
                ring
          _ ≤ rowSuppMass W (Q (φ k)) x +
              α k * (∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y)) +
              (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * (α k) ^ 2 := by
                have hcard : ((W.supp x).card : ℝ) ≤ (Fintype.card Y : ℝ) := by
                  exact_mod_cast Finset.card_le_univ (W.supp x)
                have hnn : 0 ≤ (W.L ^ 2 + 3) * (α k) ^ 2 := by positivity
                nlinarith
      calc ∑ x : X, U x * ∑ y ∈ W.supp x, (Q (φ k) y) ^ (1 - α k) * (W.prob x y) ^ (α k)
          ≤ ∑ x : X, U x * (rowSuppMass W (Q (φ k)) x +
              α k * (∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y)) +
              (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * (α k) ^ 2) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hper_x x) (U.nonneg x)
        _ = (∑ x : X, U x * rowSuppMass W (Q (φ k)) x) +
            α k * (∑ x : X, U x * ∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y)) +
            (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * (α k) ^ 2 := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, U.sum_eq_one, one_mul]
              congr 2
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
    have hzero_ord : ∑ x : X, U x * rowSuppMass W (Q (φ k)) x ≤ (kappa W)⁻¹ := by
      rw [sum_mul_rowSuppMass_eq_sum_colLoad_mul]
      calc ∑ y : Y, colLoad W U y * Q (φ k) y
          ≤ ∑ y : Y, (1 / kappa W) * Q (φ k) y :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hU y) ((Q (φ k)).nonneg y)
        _ = (kappa W)⁻¹ := by rw [← Finset.mul_sum, (Q (φ k)).sum_eq_one, mul_one, one_div]
    have hcomb : α k * ((kappa W)⁻¹ * (R0 W - b k)) ≤
        α k * ((∑ x : X, U x * ∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y)) +
          (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * α k) := by
      have hmul := (hlin_exp.trans hsum_kkt).trans htaylor_sum
      have hlin : α k * ((Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * α k) =
          (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * (α k) ^ 2 := by ring
      linarith
    have hdiv := le_of_mul_le_mul_left hcomb (hα_pos k)
    have hbk : R0 W - L - 1 / ((φ k : ℝ) + 1) ≤ R0 W - b k := by
      have h := hρ_le (φ k)
      dsimp only [b]
      linarith
    exact (mul_le_mul_of_nonneg_left hbk (inv_nonneg.mpr hκ_pos.le)).trans hdiv
  have hlhs_tend : Tendsto (fun k => (kappa W)⁻¹ * (R0 W - L - 1 / ((φ k : ℝ) + 1)))
      atTop (nhds ((kappa W)⁻¹ * (R0 W - L))) := by
    have h1 : Tendsto (fun k => R0 W - L - 1 / ((φ k : ℝ) + 1)) atTop (nhds (R0 W - L)) := by
      simpa using tendsto_const_nhds.sub hinv_k_tend
    exact h1.const_mul (kappa W)⁻¹
  have hrhs_tend :
      Tendsto (fun k =>
        (∑ x : X, U x * ∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y)) +
        (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * α k)
      atTop
      (nhds (∑ x : X, U x * ∑ y ∈ W.supp x, (Q₀ y * Real.log (W.prob x y) - Q₀ y * Real.log (Q₀ y)))) := by
    have hsum_tend :
        Tendsto (fun k => ∑ x : X, U x * ∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y))
          atTop (nhds (∑ x : X, U x * ∑ y ∈ W.supp x,
            (Q₀ y * Real.log (W.prob x y) - Q₀ y * Real.log (Q₀ y)))) := by
      refine tendsto_sum_finset Finset.univ
        (fun x k => U x * ∑ y ∈ W.supp x, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y))
        (fun x => U x * ∑ y ∈ W.supp x, (Q₀ y * Real.log (W.prob x y) - Q₀ y * Real.log (Q₀ y)))
        fun x _ => ?_
      refine (tendsto_sum_finset (W.supp x)
        (fun y k => Q (φ k) y * Real.log (W.prob x y / Q (φ k) y))
        (fun y => Q₀ y * Real.log (W.prob x y) - Q₀ y * Real.log (Q₀ y))
        fun y hy => ?_).const_mul (U x)
      have hWp : 0 < W.prob x y := (W.mem_supp_iff x y).mp hy
      have hEq : ∀ k, Q (φ k) y * Real.log (W.prob x y / Q (φ k) y) =
          Q (φ k) y * Real.log (W.prob x y) - Q (φ k) y * Real.log (Q (φ k) y) := by
        intro k
        by_cases hq : Q (φ k) y = 0
        · simp [hq]
        · rw [Real.log_div hWp.ne' hq]; ring
      simp_rw [hEq]
      exact ((hQ_coord y).mul_const (Real.log (W.prob x y))).sub
        (Real.continuous_mul_log.continuousAt.tendsto.comp (hQ_coord y))
    have herr_tend : Tendsto (fun k => (Fintype.card Y : ℝ) * (W.L ^ 2 + 3) * α k) atTop (nhds 0) := by
      simpa using hα_tend.const_mul ((Fintype.card Y : ℝ) * (W.L ^ 2 + 3))
    simpa using hsum_tend.add herr_tend
  have hlim : (kappa W)⁻¹ * (R0 W - L) ≤
      ∑ x : X, U x * ∑ y ∈ W.supp x, (Q₀ y * Real.log (W.prob x y) - Q₀ y * Real.log (Q₀ y)) :=
    le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hstep_k)
  have hU_core : U ∈ coreBalancedInputs W := optInputDists_subset_coreBalancedInputs W hU
  have hrewrite_lim :
      kappa W * (∑ x : X, U x * ∑ y ∈ W.supp x,
        (Q₀ y * Real.log (W.prob x y) - Q₀ y * Real.log (Q₀ y))) =
      R0 W - divCost W U Q₀ := by
    rw [divCost_eq_closedForm W hU_core hQ₀_mem]
    have h1 : (∑ x : X, U x * ∑ y ∈ W.supp x, (Q₀ y * Real.log (W.prob x y) - Q₀ y * Real.log (Q₀ y))) =
        (∑ y : Y, Q₀ y * ∑ x : X, if 0 < W.prob x y then U x * Real.log (W.prob x y) else 0) -
        (∑ y : Y, colLoad W U y * (Q₀ y * Real.log (Q₀ y))) := by
      have hstep : ∀ x : X,
          U x * ∑ y ∈ W.supp x, (Q₀ y * Real.log (W.prob x y) - Q₀ y * Real.log (Q₀ y)) =
          (∑ y : Y, if 0 < W.prob x y then U x * (Q₀ y * Real.log (W.prob x y)) else 0) -
          (∑ y : Y, if 0 < W.prob x y then U x * (Q₀ y * Real.log (Q₀ y)) else 0) := by
        intro x
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        unfold DMC.supp
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      simp_rw [hstep, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        unfold colLoad
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
    rw [h1, mul_sub]
    have h2 : kappa W * ∑ y : Y, colLoad W U y * (Q₀ y * Real.log (Q₀ y)) =
        (∑ y : Y, Q₀ y * Real.log (kappa W * Q₀ y)) - R0 W := by
      have hterm : ∀ y : Y,
          kappa W * (colLoad W U y * (Q₀ y * Real.log (Q₀ y))) =
            Q₀ y * Real.log (kappa W * Q₀ y) - Q₀ y * R0 W := by
        intro y
        by_cases hy : y ∈ activeOptimalOutputs W
        · rw [hU_core y hy]
          by_cases hq : Q₀ y = 0
          · simp [hq]
          · have hqpos : 0 < Q₀ y := lt_of_le_of_ne (Q₀.nonneg y) (Ne.symm hq)
            rw [Real.log_mul hκ_pos.ne' hqpos.ne']
            unfold R0
            field_simp [hκ_pos.ne']
            ring
        · have hq0 : Q₀ y = 0 := optOutput_eq_zero_of_not_mem_activeOptimalOutputs W hQ₀_mem hy
          simp [hq0]
      rw [Finset.mul_sum]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Q₀.sum_eq_one, one_mul]
    rw [h2]
    ring
  have hmul := mul_le_mul_of_nonneg_left hlim hκ_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hκ_pos.ne', one_mul, hrewrite_lim] at hmul
  linarith

/-- `CS` §3 applied at `L = liminf_{ρ → ∞} (G_W(ρ) - ρ R₀)`. -/
theorem exists_optOutput_divCost_le_liminf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ Q₀ ∈ optOutputDists W, ∀ U ∈ optInputDists W,
      divCost W U Q₀ ≤ Filter.liminf (fun ρ : ℝ => gallagerG W ρ - ρ * R0 W) Filter.atTop := by
  let f : ℝ → ℝ := fun ρ => gallagerG W ρ - ρ * R0 W
  have hbdd_below : IsCoboundedUnder (· ≥ ·) atTop f := by
    refine IsCoboundedUnder.of_frequently_le (a := W.L) ?_
    exact (eventually_ge_atTop (0 : ℝ) |>.mono fun ρ hρ => gallagerG_sub_mul_R0_le_L W hρ).frequently
  apply exists_optOutput_divCost_le_of_frequently_le W (Filter.liminf f atTop)
  intro ε hε M
  have hlt : Filter.liminf f atTop < Filter.liminf f atTop + ε := by linarith
  have hfreq := Filter.frequently_lt_of_liminf_lt hbdd_below hlt
  have hboth := hfreq.and_eventually (eventually_ge_atTop M)
  obtain ⟨ρ, hρ_lt, hρ_ge⟩ := hboth.exists
  exact ⟨ρ, hρ_ge, hρ_lt.le⟩

/-- `liminf_{ρ → ∞} (G_W(ρ) - ρ R₀) ≤ B = E_sp(W, R₀)`. -/
lemma liminf_gallager_sub_mul_R0_le_B {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    Filter.liminf (fun ρ : ℝ => gallagerG W ρ - ρ * R0 W) Filter.atTop ≤
      spherePackingReal W (R0 W) := by
  let f : ℝ → ℝ := fun ρ => gallagerG W ρ - ρ * R0 W
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop f := by
    refine ⟨R0 W - Real.log (W.activeOutputs.card : ℝ), ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    have hb := (gallagerG_bounds W hρ).1
    dsimp only [f]; linarith
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop f := by
    refine ⟨spherePackingReal W (R0 W), ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    exact le_spherePackingReal W le_rfl hρ
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop f :=
    IsCoboundedUnder.of_frequently_ge (a := R0 W - Real.log (W.activeOutputs.card : ℝ))
      ((eventually_ge_atTop (0 : ℝ) |>.mono fun ρ hρ => by
        have hb := (gallagerG_bounds W hρ).1; dsimp only [f]; linarith).frequently)
  calc Filter.liminf f atTop
      ≤ Filter.limsup f atTop := Filter.liminf_le_limsup hbdd_le hbdd_ge
    _ ≤ spherePackingReal W (R0 W) := by
        refine Filter.limsup_le_of_le hcobdd_le ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
        exact le_spherePackingReal W le_rfl hρ

/-- `CS` §3 corollary: there exists `Q₀ ∈ 𝒬` with `divCost W U Q₀ ≤ B` for all `U ∈ Π`. -/
theorem exists_optOutput_divCost_le_B {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ Q₀ ∈ optOutputDists W, ∀ U ∈ optInputDists W,
      divCost W U Q₀ ≤ spherePackingReal W (R0 W) := by
  obtain ⟨Q₀, hQ₀, hle⟩ := exists_optOutput_divCost_le_liminf W
  exact ⟨Q₀, hQ₀, fun U hU => (hle U hU).trans (liminf_gallager_sub_mul_R0_le_B W)⟩

private lemma log_one_add_ge_sub_two_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    t - 2 * t ^ 2 ≤ Real.log (1 + t) := by
  have h1 : 0 < 1 + t := by linarith [(abs_le.mp ht).1]
  have h2 : Real.log ((1 + t)⁻¹) ≤ (1 + t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h2
  have h3 : t - 2 * t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
    have hmul : (t - 2 * t ^ 2) * (1 + t) ≤ t := by
      have hid : t - (t - 2 * t ^ 2) * (1 + t) = t ^ 2 * (1 + 2 * t) := by ring
      have hpos : 0 ≤ t ^ 2 * (1 + 2 * t) :=
        mul_nonneg (sq_nonneg t) (by linarith [(abs_le.mp ht).1])
      linarith
    have hrew : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1.ne']; ring
    rw [hrew, le_div_iff₀ h1]
    exact hmul
  linarith

/-- **CS §4 upper bound**: For every `Q ∈ 𝒬`, `limsup_{ρ → ∞} (G_W(ρ) - ρ R₀)` is bounded above
    by `sup_{U ∈ Π} divCost W U Q` (and attained at some `U ∈ Π`). -/
theorem exists_optInput_limsup_le_divCost {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ U₀ ∈ optInputDists W, ∀ Q ∈ optOutputDists W,
      Filter.limsup (fun ρ : ℝ => gallagerG W ρ - ρ * R0 W) Filter.atTop ≤ divCost W U₀ Q := by
  classical
  have : Nonempty Y := nonempty_Y_of_dmc W
  let f : ℝ → ℝ := fun ρ => gallagerG W ρ - ρ * R0 W
  have hbdd_above : IsCoboundedUnder (· ≤ ·) atTop f :=
    IsCoboundedUnder.of_frequently_ge (a := R0 W - Real.log (W.activeOutputs.card : ℝ))
      ((eventually_ge_atTop (0 : ℝ) |>.mono fun ρ hρ => by
        have hb := (gallagerG_bounds W hρ).1; dsimp only [f]; linarith).frequently)
  let Lsup : ℝ := Filter.limsup f atTop
  have hseq : ∀ k : ℕ, ∃ ρ : ℝ, max (1 : ℝ) (k : ℝ) ≤ ρ ∧
      Lsup - 1 / ((k : ℝ) + 1) ≤ f ρ := by
    intro k
    have hlt : Lsup - 1 / ((k : ℝ) + 1) < Lsup := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hfreq := Filter.frequently_lt_of_lt_limsup hbdd_above hlt
    obtain ⟨ρ, hρ_gt, hρ_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop (max (1 : ℝ) (k : ℝ)))).exists
    exact ⟨ρ, hρ_ge, hρ_gt.le⟩
  choose ρ hρ_ge hρ_ge_L using hseq
  have hρ_pos : ∀ k, 0 < ρ k := fun k => lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (hρ_ge k))
  have hπ_ex : ∀ k, ∃ π : Simplex X, gallagerObj W (ρ k) π = gallagerZ W (ρ k) :=
    fun k => gallagerZ_attained W (hρ_pos k).le
  choose π hπ_opt using hπ_ex
  have hcomp : IsCompact { u : X → ℝ | (∀ x, 0 ≤ u x) ∧ ∑ x : X, u x = 1 } := isCompact_simplexSet
  obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (x := fun k => (π k).val) (fun k => ⟨(π k).nonneg, (π k).sum_eq_one⟩)
  let U₀ : Simplex X := ⟨u₀, hu₀_mem.1, hu₀_mem.2⟩
  have hπ_coord : ∀ x : X, Tendsto (fun k => π (φ k) x) atTop (nhds (U₀ x)) :=
    fun x => (continuous_apply x).continuousAt.tendsto.comp hφ_tend
  have hlam_tend : ∀ y : Y, Tendsto (fun k => colLoad W (π (φ k)) y) atTop (nhds (colLoad W U₀ y)) := by
    intro y
    unfold colLoad
    refine tendsto_sum_finset Finset.univ
      (fun x k => if 0 < W.prob x y then π (φ k) x else 0)
      (fun x => if 0 < W.prob x y then U₀ x else 0) fun x _ => ?_
    split_ifs
    · exact hπ_coord x
    · exact tendsto_const_nhds
  let p : ℕ → ℝ := fun k => 1 + ρ (φ k)
  have hp_pos : ∀ k, 0 < p k := fun k => by dsimp only [p]; linarith [hρ_pos (φ k)]
  have hp_tend : Tendsto p atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    have hk : ((φ k : ℕ) : ℝ) ≤ ρ (φ k) := le_trans (le_max_right _ _) (hρ_ge (φ k))
    change ((φ k : ℕ) : ℝ) ≤ 1 + ρ (φ k)
    linarith
  have hinv_p_tend : Tendsto (fun k => 1 / p k) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hp_tend
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hC_pos : 0 < (W.activeOutputs.card : ℝ) / W.minPos :=
    div_pos (Nat.cast_pos.mpr W.activeOutputs_nonempty.card_pos) W.minPos_pos
  have hlam_ub : ∀ k y, colLoad W (π (φ k)) y ≤
      ((W.activeOutputs.card : ℝ) / W.minPos) ^ (1 / p k) / kappa W := by
    intro k y
    have hZ_ub : gallagerZ W (ρ (φ k)) ≤ (W.activeOutputs.card : ℝ) * (kappa W) ^ (-p k) :=
      (gallagerZ_bounds W (hρ_pos (φ k)).le).2
    have hinner : colLoad W (π (φ k)) y * W.minPos ^ (1 / p k) ≤
        ∑ x : X, π (φ k) x * (W.prob x y) ^ (1 / p k) := by
      unfold colLoad
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hWp
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow W.minPos_pos.le (W.minPos_le hWp) (div_nonneg zero_le_one (hp_pos k).le))
          ((π (φ k)).nonneg x)
      · rw [zero_mul]
        exact mul_nonneg ((π (φ k)).nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (colLoad_nonneg W (π (φ k)).nonneg y) (Real.rpow_nonneg W.minPos_pos.le _))
      hinner (hp_pos k).le
    rw [Real.mul_rpow (colLoad_nonneg W (π (φ k)).nonneg y) (Real.rpow_nonneg W.minPos_pos.le _),
      ← Real.rpow_mul W.minPos_pos.le, one_div_mul_cancel (hp_pos k).ne', Real.rpow_one] at hpow
    have hterm_le : (∑ x : X, π (φ k) x * (W.prob x y) ^ (1 / p k)) ^ p k ≤ gallagerZ W (ρ (φ k)) := by
      rw [← hπ_opt (φ k)]
      exact Finset.single_le_sum (fun y' _ => Real.rpow_nonneg
        (Finset.sum_nonneg fun x _ => mul_nonneg ((π (φ k)).nonneg x) (Real.rpow_nonneg (W.nonneg x y') _)) _)
        (Finset.mem_univ y)
    have hcomb : (colLoad W (π (φ k)) y) ^ p k ≤
        ((W.activeOutputs.card : ℝ) / W.minPos) * (kappa W) ^ (-p k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ W.minPos_pos]
      exact (hpow.trans hterm_le).trans hZ_ub
    have hraise := Real.rpow_le_rpow
      (Real.rpow_nonneg (colLoad_nonneg W (π (φ k)).nonneg y) _) hcomb
      (div_nonneg zero_le_one (hp_pos k).le)
    rw [← Real.rpow_mul (colLoad_nonneg W (π (φ k)).nonneg y), mul_one_div_cancel (hp_pos k).ne',
      Real.rpow_one, Real.mul_rpow hC_pos.le (Real.rpow_nonneg hκ_pos.le _),
      ← Real.rpow_mul hκ_pos.le, neg_mul, mul_one_div_cancel (hp_pos k).ne',
      Real.rpow_neg_one, div_eq_mul_inv] at hraise
    exact hraise
  have hU₀_mem : U₀ ∈ optInputDists W := by
    intro y
    have hrhs_tend : Tendsto (fun k => ((W.activeOutputs.card : ℝ) / W.minPos) ^ (1 / p k) / kappa W)
        atTop (nhds (1 / kappa W)) := by
      have h1 : Tendsto (fun k => ((W.activeOutputs.card : ℝ) / W.minPos) ^ (1 / p k)) atTop (nhds 1) := by
        have hcomp := (Real.continuousAt_const_rpow (a := (W.activeOutputs.card : ℝ) / W.minPos)
          (b := (0 : ℝ)) hC_pos.ne').tendsto.comp hinv_p_tend
        rw [Real.rpow_zero] at hcomp
        exact hcomp
      exact h1.div_const (kappa W)
    exact le_of_tendsto_of_tendsto (hlam_tend y) hrhs_tend (Eventually.of_forall fun k => hlam_ub k y)
  refine ⟨U₀, hU₀_mem, fun Q hQ => ?_⟩
  let S : Finset Y := Finset.univ.filter (fun y => 0 < Q y)
  have hS_pos : ∀ y ∈ S, 0 < Q y := fun y hy => (Finset.mem_filter.mp hy).2
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : ∑ y : Y, Q y = 0 := Finset.sum_eq_zero fun y _ => by
      have : ¬ (0 < Q y) := fun hp => by
        have : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hp⟩
        rw [h] at this; exact Finset.notMem_empty y this
      exact le_antisymm (not_lt.mp this) (Q.nonneg y)
    linarith [Q.sum_eq_one]
  let qMin : ℝ := S.inf' hS_ne (fun y => Q y)
  have hqMin_pos : 0 < qMin := (Finset.lt_inf'_iff hS_ne).mpr fun y hy => hS_pos y hy
  let Cconst : ℝ := Real.log ((W.activeOutputs.card : ℝ) / W.minPos)
  have hC_ge1 : (1 : ℝ) ≤ (W.activeOutputs.card : ℝ) / W.minPos := by
    rw [one_le_div W.minPos_pos]
    have h1 : (1 : ℝ) ≤ (W.activeOutputs.card : ℝ) := by
      exact_mod_cast W.activeOutputs_nonempty.card_pos
    exact W.minPos_le_one.trans h1
  have hCconst_nn : 0 ≤ Cconst := Real.log_nonneg hC_ge1
  let e_k : ℕ → ℝ := fun k => ((W.activeOutputs.card : ℝ) / W.minPos) ^ (1 / p k) - 1
  have he_nn : ∀ k, 0 ≤ e_k k := fun k => by
    dsimp only [e_k]
    have h := Real.one_le_rpow hC_ge1 (div_nonneg zero_le_one (hp_pos k).le)
    linarith
  have he_tend : Tendsto e_k atTop (nhds 0) := by
    have h1 : Tendsto (fun k => ((W.activeOutputs.card : ℝ) / W.minPos) ^ (1 / p k)) atTop (nhds 1) := by
      have hcomp := (Real.continuousAt_const_rpow (a := (W.activeOutputs.card : ℝ) / W.minPos)
        (b := (0 : ℝ)) hC_pos.ne').tendsto.comp hinv_p_tend
      rw [Real.rpow_zero] at hcomp
      exact hcomp
    have h2 : Tendsto e_k atTop (nhds (1 - 1)) := h1.sub tendsto_const_nhds
    simpa only [sub_self] using h2
  have hpe_le : ∀ᶠ k in atTop, p k * e_k k ≤ 2 * Cconst := by
    have h1 : ∀ᶠ k in atTop, Cconst / p k ≤ 1 := by
      filter_upwards [(tendsto_const_nhds.div_atTop hp_tend).eventually (gt_mem_nhds one_pos)] with k hk
      exact hk.le
    filter_upwards [h1] with k hk
    have hle : e_k k ≤ 2 * (Cconst / p k) := by
      dsimp only [e_k, Cconst]
      rw [Real.rpow_def_of_pos hC_pos]
      have hmul : Real.log ((W.activeOutputs.card : ℝ) / W.minPos) * (1 / p k) =
          Real.log ((W.activeOutputs.card : ℝ) / W.minPos) / p k := by ring
      rw [hmul]
      have h0 : 0 ≤ Real.log ((W.activeOutputs.card : ℝ) / W.minPos) / p k :=
        div_nonneg hCconst_nn (hp_pos k).le
      have hexp := Real.exp_bound (x := Real.log ((W.activeOutputs.card : ℝ) / W.minPos) / p k)
        (by rw [abs_of_nonneg h0]; exact hk) (by norm_num : 0 < 2)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one, Nat.reduceAdd] at hexp
      have hbd := (abs_le.mp hexp).2
      rw [abs_of_nonneg h0] at hbd
      have hsq : (Real.log ((W.activeOutputs.card : ℝ) / W.minPos) / p k) ^ 2 ≤
          Real.log ((W.activeOutputs.card : ℝ) / W.minPos) / p k := by nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (hp_pos k).le
    have hcancel : p k * (2 * (Cconst / p k)) = 2 * Cconst := by field_simp [(hp_pos k).ne']
    linarith
  have hlam_sum_ge : ∀ k, 1 ≤ ∑ y : Y, Q y * (kappa W * colLoad W (π (φ k)) y) := by
    intro k
    have h1 : ∑ y : Y, Q y * (kappa W * colLoad W (π (φ k)) y) =
        kappa W * ∑ x : X, π (φ k) x * rowSuppMass W Q x := by
      rw [sum_mul_rowSuppMass_eq_sum_colLoad_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1]
    have h2 : 1 / kappa W ≤ ∑ x : X, π (φ k) x * rowSuppMass W Q x := by
      calc 1 / kappa W = ∑ x : X, π (φ k) x * (1 / kappa W) := by
            rw [← Finset.sum_mul, (π (φ k)).sum_eq_one, one_mul]
        _ ≤ ∑ x : X, π (φ k) x * rowSuppMass W Q x :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hQ x) ((π (φ k)).nonneg x)
    have h3 := mul_le_mul_of_nonneg_left h2 hκ_pos.le
    rw [mul_one_div_cancel hκ_pos.ne'] at h3
    exact h3
  have ht_bounds : ∀ k, ∀ y ∈ S,
      -e_k k / qMin ≤ kappa W * colLoad W (π (φ k)) y - 1 ∧
      kappa W * colLoad W (π (φ k)) y - 1 ≤ e_k k := by
    intro k y hy
    have hhi_y : ∀ y' : Y, kappa W * colLoad W (π (φ k)) y' - 1 ≤ e_k k := by
      intro y'
      have h := mul_le_mul_of_nonneg_left (hlam_ub k y') hκ_pos.le
      rw [mul_div_cancel₀ _ hκ_pos.ne'] at h
      dsimp only [e_k]
      linarith
    refine ⟨?_, hhi_y y⟩
    have hsum_nn : 0 ≤ ∑ y' : Y, Q y' * (kappa W * colLoad W (π (φ k)) y' - 1) := by
      have hrew : ∑ y' : Y, Q y' * (kappa W * colLoad W (π (φ k)) y' - 1) =
          (∑ y' : Y, Q y' * (kappa W * colLoad W (π (φ k)) y')) - 1 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, Q.sum_eq_one]
      linarith [hlam_sum_ge k]
    have hsplit : Q y * (kappa W * colLoad W (π (φ k)) y - 1) +
        ∑ y' ∈ Finset.univ.erase y, Q y' * (kappa W * colLoad W (π (φ k)) y' - 1) =
        ∑ y' : Y, Q y' * (kappa W * colLoad W (π (φ k)) y' - 1) :=
      Finset.add_sum_erase Finset.univ
        (fun y' : Y => Q y' * (kappa W * colLoad W (π (φ k)) y' - 1)) (Finset.mem_univ y)
    have herase_le : ∑ y' ∈ Finset.univ.erase y, Q y' * (kappa W * colLoad W (π (φ k)) y' - 1) ≤ e_k k := by
      calc ∑ y' ∈ Finset.univ.erase y, Q y' * (kappa W * colLoad W (π (φ k)) y' - 1)
          ≤ ∑ y' ∈ Finset.univ.erase y, Q y' * e_k k :=
            Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (hhi_y y') (Q.nonneg y')
        _ ≤ ∑ y' : Y, Q y' * e_k k :=
            Finset.sum_le_univ_sum_of_nonneg fun y' => mul_nonneg (Q.nonneg y') (he_nn k)
        _ = e_k k := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]
    have hQy_ge : qMin ≤ Q y := Finset.inf'_le _ hy
    have hQy_pos : 0 < Q y := hS_pos y hy
    have h1 : -e_k k ≤ Q y * (kappa W * colLoad W (π (φ k)) y - 1) := by linarith
    have h2 : -e_k k / Q y ≤ kappa W * colLoad W (π (φ k)) y - 1 := (div_le_iff₀ hQy_pos).mpr (by linarith)
    have h3 : -e_k k / qMin ≤ -e_k k / Q y := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (he_nn k) hqMin_pos hQy_ge
    exact h3.trans h2
  have hev_small : ∀ᶠ k in atTop, e_k k / qMin ≤ 1 / 2 := by
    have ht : Tendsto (fun k => e_k k / qMin) atTop (nhds 0) := by
      simpa using he_tend.div_const qMin
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    exact hk.le
  have hmain_ev : ∀ᶠ k in atTop,
      f (ρ (φ k)) ≤
        (∑ y ∈ S, Q y * Real.log (kappa W * Q y)) -
        (∑ y ∈ S, Q y * ((1 / colLoad W (π (φ k)) y) *
          ∑ x : X, if 0 < W.prob x y then π (φ k) x * Real.log (W.prob x y) else 0)) +
        2 * p k * (e_k k / qMin) ^ 2 := by
    filter_upwards [hev_small] with k hk
    have hqMin_le1 : qMin ≤ 1 := by
      obtain ⟨y₀, hy₀⟩ := hS_ne
      exact (Finset.inf'_le (fun y => Q y) hy₀).trans (Q.le_one y₀)
    have ht_abs : ∀ y ∈ S, |kappa W * colLoad W (π (φ k)) y - 1| ≤ e_k k / qMin := by
      intro y hy
      obtain ⟨hlo, hhi⟩ := ht_bounds k y hy
      rw [abs_le]
      refine ⟨by rw [← neg_div]; exact hlo, hhi.trans ?_⟩
      exact le_div_self (he_nn k) hqMin_pos hqMin_le1
    have hlam_pos : ∀ y ∈ S, 0 < colLoad W (π (φ k)) y := by
      intro y hy
      have habs := (ht_abs y hy).trans hk
      have h1 : 1 / 2 ≤ kappa W * colLoad W (π (φ k)) y := by linarith [(abs_le.mp habs).1]
      exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h1) hκ_pos.le
    let s : Y → ℝ := fun y => ∑ x : X, π (φ k) x * (W.prob x y) ^ (1 / p k)
    have hs_pos : ∀ y ∈ S, 0 < s y := by
      intro y hy
      have hinner : colLoad W (π (φ k)) y * W.minPos ^ (1 / p k) ≤ s y := by
        unfold colLoad
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with hWp
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow W.minPos_pos.le (W.minPos_le hWp) (div_nonneg zero_le_one (hp_pos k).le))
            ((π (φ k)).nonneg x)
        · rw [zero_mul]
          exact mul_nonneg ((π (φ k)).nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)
      exact lt_of_lt_of_le (mul_pos (hlam_pos y hy) (Real.rpow_pos_of_pos W.minPos_pos _)) hinner
    -- Concavity of `log` across `y ∈ S` with weights `Q y`:
    have hQ_S_sum : ∑ y ∈ S, Q y = 1 := by
      rw [← Q.sum_eq_one]
      apply Finset.sum_subset (Finset.subset_univ S)
      intro y _ hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
      exact le_antisymm hy (Q.nonneg y)
    have hZ_ge_S : ∑ y ∈ S, (s y) ^ p k ≤ gallagerZ W (ρ (φ k)) := by
      rw [← hπ_opt (φ k)]
      exact Finset.sum_le_univ_sum_of_nonneg fun y =>
        Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
          mul_nonneg ((π (φ k)).nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)) _
    have hjensen_y :
        ∑ y ∈ S, Q y * Real.log ((s y) ^ p k / Q y) ≤ Real.log (gallagerZ W (ρ (φ k))) := by
      let M : ℝ := ∑ y ∈ S, (s y) ^ p k
      have hM_pos : 0 < M := Finset.sum_pos (fun y hy => Real.rpow_pos_of_pos (hs_pos y hy) _) hS_ne
      have hterm_log : ∀ y ∈ S,
          Q y * Real.log (((s y) ^ p k / Q y) / M) ≤ Q y * (((s y) ^ p k / Q y) / M - 1) := by
        intro y hy
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (div_pos (Real.rpow_pos_of_pos (hs_pos y hy) _) (hS_pos y hy)) hM_pos))
          (Q.nonneg y)
      have hsum_le0 : ∑ y ∈ S, Q y * Real.log (((s y) ^ p k / Q y) / M) ≤ 0 := by
        calc ∑ y ∈ S, Q y * Real.log (((s y) ^ p k / Q y) / M)
            ≤ ∑ y ∈ S, Q y * (((s y) ^ p k / Q y) / M - 1) := Finset.sum_le_sum hterm_log
          _ = (∑ y ∈ S, (s y) ^ p k) / M - ∑ y ∈ S, Q y := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, Finset.sum_div]
              congr 1
              refine Finset.sum_congr rfl fun y hy => ?_
              field_simp [(hS_pos y hy).ne', hM_pos.ne']
          _ = 0 := by rw [div_self hM_pos.ne', hQ_S_sum, sub_self]
      have hsplit_M : ∑ y ∈ S, Q y * Real.log (((s y) ^ p k / Q y) / M) =
          (∑ y ∈ S, Q y * Real.log ((s y) ^ p k / Q y)) - Real.log M := by
        have h1 : ∀ y ∈ S, Q y * Real.log (((s y) ^ p k / Q y) / M) =
            Q y * Real.log ((s y) ^ p k / Q y) - Q y * Real.log M := by
          intro y hy
          rw [Real.log_div (div_pos (Real.rpow_pos_of_pos (hs_pos y hy) _) (hS_pos y hy)).ne' hM_pos.ne',
            mul_sub]
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hQ_S_sum, one_mul]
      have hle_logM : ∑ y ∈ S, Q y * Real.log ((s y) ^ p k / Q y) ≤ Real.log M := by linarith
      exact hle_logM.trans (Real.log_le_log hM_pos hZ_ge_S)
    -- Concavity of `log` inside each column `y ∈ S` over `x` with `W.prob x y > 0`:
    have hjensen_x : ∀ y ∈ S,
        p k * Real.log (colLoad W (π (φ k)) y) +
          (1 / colLoad W (π (φ k)) y) *
            (∑ x : X, if 0 < W.prob x y then π (φ k) x * Real.log (W.prob x y) else 0) ≤
        p k * Real.log (s y) := by
      intro y hy
      let lam : ℝ := colLoad W (π (φ k)) y
      have hlam : 0 < lam := hlam_pos y hy
      let Sx : Finset X := Finset.univ.filter (fun x => 0 < W.prob x y)
      have hSx_sum : ∑ x ∈ Sx, π (φ k) x / lam = 1 := by
        rw [← Finset.sum_div]
        have hEq : ∑ x ∈ Sx, π (φ k) x = lam := by
          dsimp only [Sx, lam, colLoad]
          rw [Finset.sum_filter]
        rw [hEq, div_self hlam.ne']
      let M : ℝ := s y / lam
      have hM_pos : 0 < M := div_pos (hs_pos y hy) hlam
      have hsum_s : ∑ x ∈ Sx, (π (φ k) x / lam) * (W.prob x y) ^ (1 / p k) = M := by
        dsimp only [M, s, Sx]
        rw [Finset.sum_div]
        have hfilt : ∑ x ∈ Finset.univ.filter (fun x => 0 < W.prob x y),
            π (φ k) x / lam * (W.prob x y) ^ (1 / p k) =
            ∑ x : X, if 0 < W.prob x y then π (φ k) x * (W.prob x y) ^ (1 / p k) / lam else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
        rw [hfilt]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hWp
        · rfl
        · have h0 : W.prob x y = 0 := le_antisymm (not_lt.mp hWp) (W.nonneg x y)
          rw [h0, Real.zero_rpow (one_div_ne_zero (hp_pos k).ne'), mul_zero, zero_div]
      have hterm_x : ∀ x ∈ Sx,
          (π (φ k) x / lam) * Real.log ((W.prob x y) ^ (1 / p k) / M) ≤
            (π (φ k) x / lam) * ((W.prob x y) ^ (1 / p k) / M - 1) := by
        intro x hx
        have hWp : 0 < W.prob x y := (Finset.mem_filter.mp hx).2
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hWp _) hM_pos))
          (div_nonneg ((π (φ k)).nonneg x) hlam.le)
      have hsum_x_le0 : ∑ x ∈ Sx, (π (φ k) x / lam) * Real.log ((W.prob x y) ^ (1 / p k) / M) ≤ 0 := by
        calc ∑ x ∈ Sx, (π (φ k) x / lam) * Real.log ((W.prob x y) ^ (1 / p k) / M)
            ≤ ∑ x ∈ Sx, (π (φ k) x / lam) * ((W.prob x y) ^ (1 / p k) / M - 1) :=
              Finset.sum_le_sum hterm_x
          _ = (∑ x ∈ Sx, (π (φ k) x / lam) * (W.prob x y) ^ (1 / p k)) / M -
              ∑ x ∈ Sx, π (φ k) x / lam := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, Finset.sum_div]
              congr 1
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = 0 := by rw [hsum_s, div_self hM_pos.ne', hSx_sum, sub_self]
      have hsplit_x : ∑ x ∈ Sx, (π (φ k) x / lam) * Real.log ((W.prob x y) ^ (1 / p k) / M) =
          (∑ x ∈ Sx, (π (φ k) x / lam) * Real.log ((W.prob x y) ^ (1 / p k))) - Real.log M := by
        have h1 : ∀ x ∈ Sx, (π (φ k) x / lam) * Real.log ((W.prob x y) ^ (1 / p k) / M) =
            (π (φ k) x / lam) * Real.log ((W.prob x y) ^ (1 / p k)) - (π (φ k) x / lam) * Real.log M := by
          intro x hx
          have hWp : 0 < W.prob x y := (Finset.mem_filter.mp hx).2
          rw [Real.log_div (Real.rpow_pos_of_pos hWp _).ne' hM_pos.ne', mul_sub]
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hSx_sum, one_mul]
      have hconc : ∑ x ∈ Sx, (π (φ k) x / lam) * Real.log ((W.prob x y) ^ (1 / p k)) ≤
          Real.log (s y) - Real.log lam := by
        have h1 : ∑ x ∈ Sx, (π (φ k) x / lam) * Real.log ((W.prob x y) ^ (1 / p k)) ≤ Real.log M := by linarith
        dsimp only [M] at h1
        rw [Real.log_div (hs_pos y hy).ne' hlam.ne'] at h1
        exact h1
      have hmul := mul_le_mul_of_nonneg_left hconc (hp_pos k).le
      have hLHS : p k * ∑ x ∈ Sx, (π (φ k) x / lam) * Real.log ((W.prob x y) ^ (1 / p k)) =
          (1 / lam) * ∑ x : X, if 0 < W.prob x y then π (φ k) x * Real.log (W.prob x y) else 0 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        dsimp only [Sx]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hWp
        · rw [Real.log_rpow hWp]
          field_simp [(hp_pos k).ne', hlam.ne']
        · ring
      rw [hLHS] at hmul
      linarith
    have hlog_lam_lb :
        -p k * R0 W - 2 * p k * (e_k k / qMin) ^ 2 ≤
          p k * ∑ y ∈ S, Q y * Real.log (colLoad W (π (φ k)) y) := by
      have hterm : ∀ y ∈ S,
          Q y * ((kappa W * colLoad W (π (φ k)) y - 1) - 2 * (e_k k / qMin) ^ 2) ≤
            Q y * Real.log (kappa W * colLoad W (π (φ k)) y) := by
        intro y hy
        apply mul_le_mul_of_nonneg_left _ (Q.nonneg y)
        have h1 := log_one_add_ge_sub_two_sq ((ht_abs y hy).trans hk)
        have h2 : (kappa W * colLoad W (π (φ k)) y - 1) ^ 2 ≤ (e_k k / qMin) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (ht_abs y hy) 2
        have h3 : 1 + (kappa W * colLoad W (π (φ k)) y - 1) = kappa W * colLoad W (π (φ k)) y := by ring
        rw [h3] at h1
        linarith
      have hsum_t : -2 * (e_k k / qMin) ^ 2 ≤ ∑ y ∈ S, Q y * Real.log (kappa W * colLoad W (π (φ k)) y) := by
        have hsum_ge : 0 ≤ ∑ y ∈ S, Q y * (kappa W * colLoad W (π (φ k)) y - 1) := by
          have hsub : ∑ y ∈ S, Q y * (kappa W * colLoad W (π (φ k)) y - 1) =
              ∑ y : Y, Q y * (kappa W * colLoad W (π (φ k)) y - 1) := by
            apply Finset.sum_subset (Finset.subset_univ S)
            intro y _ hy
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
            rw [le_antisymm hy (Q.nonneg y), zero_mul]
          rw [hsub]
          simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, Q.sum_eq_one]
          linarith [hlam_sum_ge k]
        calc -2 * (e_k k / qMin) ^ 2
            = 0 - (∑ y ∈ S, Q y) * (2 * (e_k k / qMin) ^ 2) := by rw [hQ_S_sum]; ring
          _ ≤ (∑ y ∈ S, Q y * (kappa W * colLoad W (π (φ k)) y - 1)) -
              ∑ y ∈ S, Q y * (2 * (e_k k / qMin) ^ 2) := by rw [Finset.sum_mul]; linarith
          _ = ∑ y ∈ S, Q y * ((kappa W * colLoad W (π (φ k)) y - 1) - 2 * (e_k k / qMin) ^ 2) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun y _ => by ring
          _ ≤ ∑ y ∈ S, Q y * Real.log (kappa W * colLoad W (π (φ k)) y) := Finset.sum_le_sum hterm
      have hsplit : ∑ y ∈ S, Q y * Real.log (kappa W * colLoad W (π (φ k)) y) =
          R0 W + ∑ y ∈ S, Q y * Real.log (colLoad W (π (φ k)) y) := by
        have h1 : ∀ y ∈ S, Q y * Real.log (kappa W * colLoad W (π (φ k)) y) =
            Q y * R0 W + Q y * Real.log (colLoad W (π (φ k)) y) := by
          intro y hy
          rw [Real.log_mul hκ_pos.ne' (hlam_pos y hy).ne', mul_add]
          rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, hQ_S_sum, one_mul]
      rw [hsplit] at hsum_t
      have hmul := mul_le_mul_of_nonneg_left hsum_t (hp_pos k).le
      linarith
    have hcombine :
        -p k * R0 W - 2 * p k * (e_k k / qMin) ^ 2 +
          (∑ y ∈ S, Q y * ((1 / colLoad W (π (φ k)) y) *
            ∑ x : X, if 0 < W.prob x y then π (φ k) x * Real.log (W.prob x y) else 0)) -
          (∑ y ∈ S, Q y * Real.log (Q y)) ≤
        Real.log (gallagerZ W (ρ (φ k))) := by
      have hterm_log : ∀ y ∈ S,
          Q y * Real.log ((s y) ^ p k / Q y) =
            Q y * (p k * Real.log (s y)) - Q y * Real.log (Q y) := by
        intro y hy
        rw [Real.log_div (Real.rpow_pos_of_pos (hs_pos y hy) _).ne' (hS_pos y hy).ne',
          Real.log_rpow (hs_pos y hy), mul_sub]
      rw [Finset.sum_congr rfl hterm_log, Finset.sum_sub_distrib] at hjensen_y
      have hsum_jx :
          p k * (∑ y ∈ S, Q y * Real.log (colLoad W (π (φ k)) y)) +
            (∑ y ∈ S, Q y * ((1 / colLoad W (π (φ k)) y) *
              ∑ x : X, if 0 < W.prob x y then π (φ k) x * Real.log (W.prob x y) else 0)) ≤
          ∑ y ∈ S, Q y * (p k * Real.log (s y)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y hy => ?_
        have h := mul_le_mul_of_nonneg_left (hjensen_x y hy) (Q.nonneg y)
        linarith
      linarith
    have hlogκQ : ∑ y ∈ S, Q y * Real.log (kappa W * Q y) =
        R0 W + ∑ y ∈ S, Q y * Real.log (Q y) := by
      have h1 : ∀ y ∈ S, Q y * Real.log (kappa W * Q y) = Q y * R0 W + Q y * Real.log (Q y) := by
        intro y hy
        rw [Real.log_mul hκ_pos.ne' (hS_pos y hy).ne', mul_add]
        rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, hQ_S_sum, one_mul]
    dsimp only [f, gallagerG, p] at *
    linarith
  have herr_tend : Tendsto (fun k => 2 * p k * (e_k k / qMin) ^ 2) atTop (nhds 0) := by
    have h0 : Tendsto (fun k => (4 * Cconst / qMin ^ 2) * e_k k) atTop (nhds 0) := by
      simpa using he_tend.const_mul (4 * Cconst / qMin ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun k => mul_nonneg (mul_nonneg zero_le_two (hp_pos k).le) (sq_nonneg _)) ?_
    filter_upwards [hpe_le] with k hk
    have hrew : 2 * p k * (e_k k / qMin) ^ 2 = 2 * ((p k * e_k k) * (e_k k / qMin ^ 2)) := by ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_right hk (div_nonneg (he_nn k) (sq_nonneg qMin))
    have hEq : 2 * (2 * Cconst * (e_k k / qMin ^ 2)) = 4 * Cconst / qMin ^ 2 * e_k k := by ring
    linarith
  have hU₀_core : U₀ ∈ coreBalancedInputs W := optInputDists_subset_coreBalancedInputs W hU₀_mem
  have hrhs_tend :
      Tendsto (fun k =>
        (∑ y ∈ S, Q y * Real.log (kappa W * Q y)) -
        (∑ y ∈ S, Q y * ((1 / colLoad W (π (φ k)) y) *
          ∑ x : X, if 0 < W.prob x y then π (φ k) x * Real.log (W.prob x y) else 0)) +
        2 * p k * (e_k k / qMin) ^ 2)
      atTop (nhds (divCost W U₀ Q)) := by
    have h1 : Tendsto (fun k =>
        ∑ y ∈ S, Q y * ((1 / colLoad W (π (φ k)) y) *
          ∑ x : X, if 0 < W.prob x y then π (φ k) x * Real.log (W.prob x y) else 0))
        atTop (nhds (∑ y ∈ S, Q y * (kappa W *
          ∑ x : X, if 0 < W.prob x y then U₀ x * Real.log (W.prob x y) else 0))) := by
      refine tendsto_sum_finset S
        (fun y k => Q y * ((1 / colLoad W (π (φ k)) y) *
          ∑ x : X, if 0 < W.prob x y then π (φ k) x * Real.log (W.prob x y) else 0))
        (fun y => Q y * (kappa W *
          ∑ x : X, if 0 < W.prob x y then U₀ x * Real.log (W.prob x y) else 0))
        fun y hy => ?_
      have hy_act : y ∈ activeOptimalOutputs W :=
        (mem_activeOptimalOutputs_iff W y).mpr ⟨Q, hQ, hS_pos y hy⟩
      have hlam_lim : colLoad W U₀ y = 1 / kappa W := hU₀_core y hy_act
      have hlam_ne : colLoad W U₀ y ≠ 0 := by rw [hlam_lim]; exact one_div_ne_zero hκ_pos.ne'
      have hinv_t : Tendsto (fun k => 1 / colLoad W (π (φ k)) y) atTop (nhds (kappa W)) := by
        have ht := (hlam_tend y).inv₀ hlam_ne
        rw [hlam_lim, one_div, inv_inv] at ht
        simpa [one_div] using ht
      have hsum_t : Tendsto (fun k =>
          ∑ x : X, if 0 < W.prob x y then π (φ k) x * Real.log (W.prob x y) else 0)
          atTop (nhds (∑ x : X, if 0 < W.prob x y then U₀ x * Real.log (W.prob x y) else 0)) := by
        refine tendsto_sum_finset Finset.univ
          (fun x k => if 0 < W.prob x y then π (φ k) x * Real.log (W.prob x y) else 0)
          (fun x => if 0 < W.prob x y then U₀ x * Real.log (W.prob x y) else 0) fun x _ => ?_
        split_ifs
        · exact (hπ_coord x).mul_const _
        · exact tendsto_const_nhds
      exact (hinv_t.mul hsum_t).const_mul (Q y)
    have htarget :
        (∑ y ∈ S, Q y * Real.log (kappa W * Q y)) -
        (∑ y ∈ S, Q y * (kappa W *
          ∑ x : X, if 0 < W.prob x y then U₀ x * Real.log (W.prob x y) else 0)) =
        divCost W U₀ Q := by
      rw [divCost_eq_closedForm W hU₀_core hQ]
      have hS1 : ∑ y ∈ S, Q y * Real.log (kappa W * Q y) =
          ∑ y : Y, Q y * Real.log (kappa W * Q y) := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro y _ hy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
        rw [le_antisymm hy (Q.nonneg y), zero_mul]
      have hS2 : ∑ y ∈ S, Q y * (kappa W *
            ∑ x : X, if 0 < W.prob x y then U₀ x * Real.log (W.prob x y) else 0) =
          kappa W * ∑ y : Y, Q y *
            ∑ x : X, if 0 < W.prob x y then U₀ x * Real.log (W.prob x y) else 0 := by
        rw [Finset.mul_sum]
        have hsub : ∑ y ∈ S, Q y * (kappa W *
              ∑ x : X, if 0 < W.prob x y then U₀ x * Real.log (W.prob x y) else 0) =
            ∑ y : Y, Q y * (kappa W *
              ∑ x : X, if 0 < W.prob x y then U₀ x * Real.log (W.prob x y) else 0) := by
          apply Finset.sum_subset (Finset.subset_univ S)
          intro y _ hy
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
          rw [le_antisymm hy (Q.nonneg y), zero_mul]
        rw [hsub]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hS1, hS2]
    rw [← htarget]
    simpa using (tendsto_const_nhds.sub h1).add herr_tend
  have hlhs_tend : Tendsto (fun k => Lsup - 1 / ((φ k : ℝ) + 1)) atTop (nhds Lsup) := by
    have h1 : Tendsto (fun k : ℕ => (φ k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ => Lsup - (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds (Lsup - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1)
    simpa only [sub_zero] using h2
  refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
  filter_upwards [hmain_ev] with k hk
  exact (hρ_ge_L (φ k)).trans hk

/-! ### 5. Exact Finite-Dimensional Minimax Saddle Point for `divCost` -/

/-- Column-constrained input polytope `Π_A = { U ∈ Δ(X) | ∀ y ∈ A, λ_y(U) ≤ 1 / κ(W) }`. -/
def inputPolytope {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A : Finset Y) : Set (Simplex X) :=
  { U | ∀ y ∈ A, colLoad W U y ≤ 1 / kappa W }

lemma inputPolytope_univ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : inputPolytope W Finset.univ = optInputDists W := by
  ext U; simp [inputPolytope, optInputDists]

lemma inputPolytope_activeOptimalOutputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : inputPolytope W (activeOptimalOutputs W) = coreBalancedInputs W := by
  ext U; exact (mem_coreBalancedInputs_iff_le W U).symm

lemma optInputDists_subset_inputPolytope {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A : Finset Y) : optInputDists W ⊆ inputPolytope W A :=
  fun _ hU y _ => hU y

lemma inputPolytope_subset_coreBalancedInputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {A : Finset Y} (hA : activeOptimalOutputs W ⊆ A) :
    inputPolytope W A ⊆ coreBalancedInputs W :=
  fun U hU => (mem_coreBalancedInputs_iff_le W U).mpr fun y hy => hU y (hA hy)

private lemma isCompact_inputPolytopeSet {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (A : Finset Y) :
    IsCompact { u : X → ℝ | (∀ x, 0 ≤ u x) ∧ (∑ x : X, u x = 1) ∧
      ∀ y ∈ A, colLoad W u y ≤ 1 / kappa W } := by
  classical
  have hEq : { u : X → ℝ | (∀ x, 0 ≤ u x) ∧ (∑ x : X, u x = 1) ∧
        ∀ y ∈ A, colLoad W u y ≤ 1 / kappa W } =
      { u : X → ℝ | (∀ x, 0 ≤ u x) ∧ ∑ x : X, u x = 1 } ∩
      ⋂ y ∈ A, { u : X → ℝ | colLoad W u y ≤ 1 / kappa W } := by
    ext u; simp [and_assoc]
  rw [hEq]
  refine isCompact_simplexSet.inter_right (isClosed_biInter fun y _ => ?_)
  have hcont : Continuous (fun u : X → ℝ => colLoad W u y) := by
    unfold colLoad
    refine continuous_sum_finset Finset.univ (fun x (u : X → ℝ) => if 0 < W.prob x y then u x else 0) fun x _ => ?_
    split_ifs
    · exact continuous_apply x
    · exact continuous_const
  exact isClosed_le hcont continuous_const

private lemma isCompact_optOutputSet {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    IsCompact { q : Y → ℝ | (∀ y, 0 ≤ q y) ∧ (∑ y : Y, q y = 1) ∧
      ∀ x : X, 1 / kappa W ≤ rowSuppMass W q x } := by
  have hEq : { q : Y → ℝ | (∀ y, 0 ≤ q y) ∧ (∑ y : Y, q y = 1) ∧
        ∀ x : X, 1 / kappa W ≤ rowSuppMass W q x } =
      { q : Y → ℝ | (∀ y, 0 ≤ q y) ∧ ∑ y : Y, q y = 1 } ∩
      ⋂ x : X, { q : Y → ℝ | 1 / kappa W ≤ rowSuppMass W q x } := by
    ext q; simp [and_assoc]
  rw [hEq]
  refine isCompact_simplexSet.inter_right (isClosed_iInter fun x => ?_)
  have hcont : Continuous (fun q : Y → ℝ => rowSuppMass W q x) :=
    continuous_sum_finset (W.supp x) (fun y (q : Y → ℝ) => q y) fun y _ => continuous_apply y
  exact isClosed_le continuous_const hcont

/-- **Exact finite-dimensional minimax saddle-point theorem for `divCost`**:
    For any `A ⊇ activeOptimalOutputs W` (in particular `Π` and `Π_*`), there exists a saddle point
    `(U₀, Q₀) ∈ inputPolytope W A × optOutputDists W` of `divCost W`. -/
theorem divCost_saddle_point {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {A : Finset Y} (hA : activeOptimalOutputs W ⊆ A) :
    ∃ (U₀ : Simplex X) (Q₀ : Simplex Y),
      U₀ ∈ inputPolytope W A ∧ Q₀ ∈ optOutputDists W ∧
      (∀ Q ∈ optOutputDists W, divCost W U₀ Q₀ ≤ divCost W U₀ Q) ∧
      (∀ U ∈ inputPolytope W A, divCost W U Q₀ ≤ divCost W U₀ Q₀) := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hPA_ne : (inputPolytope W A).Nonempty :=
    (optInputDists_nonempty W).mono (optInputDists_subset_inputPolytope W A)
  have hQ_ne : (optOutputDists W).Nonempty := optOutputDists_nonempty W
  -- Upper minimax value `β = inf_{Q ∈ 𝒬} sup_{U ∈ Π_A} divCost W U Q`.
  let rowMax : Simplex Y → ℝ := fun Q => sSup ((fun U : Simplex X => divCost W U Q) '' inputPolytope W A)
  have hrowMax_bdd : ∀ Q ∈ optOutputDists W,
      BddAbove ((fun U : Simplex X => divCost W U Q) '' inputPolytope W A) := by
    intro Q hQ
    refine ⟨W.L, ?_⟩
    rintro _ ⟨U, _, rfl⟩
    exact divCost_le_L W U hQ
  have hdiv_le_rowMax : ∀ {Q : Simplex Y}, Q ∈ optOutputDists W →
      ∀ {U : Simplex X}, U ∈ inputPolytope W A → divCost W U Q ≤ rowMax Q :=
    fun {Q} hQ {U} hU => le_csSup (hrowMax_bdd Q hQ) ⟨U, hU, rfl⟩
  let β : ℝ := sInf (rowMax '' optOutputDists W)
  have hβ_bdd : BddBelow (rowMax '' optOutputDists W) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨U, hU⟩ := hPA_ne
    exact (divCost_nonneg W U hQ).trans (hdiv_le_rowMax hQ hU)
  -- Step 1: Compactness of `𝒬` yields `Q₀ ∈ 𝒬` with `∀ U ∈ Π_A, divCost W U Q₀ ≤ β`.
  have hQ₀_ex : ∃ Q₀ ∈ optOutputDists W, ∀ U ∈ inputPolytope W A, divCost W U Q₀ ≤ β := by
    have hseq : ∀ k : ℕ, ∃ Q ∈ optOutputDists W, rowMax Q < β + 1 / ((k : ℝ) + 1) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hlt : β < β + 1 / ((k : ℝ) + 1) := by linarith
      obtain ⟨_, ⟨Q, hQ, rfl⟩, hQlt⟩ := (csInf_lt_iff hβ_bdd (hQ_ne.image rowMax)).mp hlt
      exact ⟨Q, hQ, hQlt⟩
    choose Qseq hQseq_mem hQseq_lt using hseq
    obtain ⟨q₀, hq₀_mem, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_optOutputSet W).tendsto_subseq (x := fun k => (Qseq k).val)
        (fun k => ⟨(Qseq k).nonneg, (Qseq k).sum_eq_one, hQseq_mem k⟩)
    let Q₀ : Simplex Y := ⟨q₀, hq₀_mem.1, hq₀_mem.2.1⟩
    have hQ₀_mem : Q₀ ∈ optOutputDists W := hq₀_mem.2.2
    refine ⟨Q₀, hQ₀_mem, fun U hU => ?_⟩
    have hU_core : U ∈ coreBalancedInputs W := inputPolytope_subset_coreBalancedInputs W hA hU
    have hQ_coord : ∀ y : Y, Tendsto (fun k => Qseq (φ k) y) atTop (nhds (Q₀ y)) :=
      fun y => (continuous_apply y).continuousAt.tendsto.comp hφ_tend
    have hdiv_tend : Tendsto (fun k => divCost W U (Qseq (φ k))) atTop (nhds (divCost W U Q₀)) := by
      have hrew : ∀ k, divCost W U (Qseq (φ k)) =
          (∑ y : Y, Qseq (φ k) y * Real.log (kappa W * Qseq (φ k) y)) -
          kappa W * ∑ y : Y, Qseq (φ k) y *
            ∑ x : X, if 0 < W.prob x y then U x * Real.log (W.prob x y) else 0 :=
        fun k => divCost_eq_closedForm W hU_core (hQseq_mem (φ k))
      simp_rw [hrew]
      rw [divCost_eq_closedForm W hU_core hQ₀_mem]
      have h1 : Tendsto (fun k => ∑ y : Y, Qseq (φ k) y * Real.log (kappa W * Qseq (φ k) y))
          atTop (nhds (∑ y : Y, Q₀ y * Real.log (kappa W * Q₀ y))) := by
        refine tendsto_sum_finset Finset.univ
          (fun y k => Qseq (φ k) y * Real.log (kappa W * Qseq (φ k) y))
          (fun y => Q₀ y * Real.log (kappa W * Q₀ y)) fun y _ => ?_
        have hEq : ∀ q : ℝ, q * Real.log (kappa W * q) = q * Real.log q + q * Real.log (kappa W) := by
          intro q
          by_cases hq : q = 0
          · simp [hq]
          · rw [Real.log_mul hκ_pos.ne' hq]; ring
        simp_rw [hEq]
        exact (Real.continuous_mul_log.continuousAt.tendsto.comp (hQ_coord y)).add
          ((hQ_coord y).mul_const _)
      have h2 : Tendsto (fun k => kappa W * ∑ y : Y, Qseq (φ k) y *
            ∑ x : X, if 0 < W.prob x y then U x * Real.log (W.prob x y) else 0)
          atTop (nhds (kappa W * ∑ y : Y, Q₀ y *
            ∑ x : X, if 0 < W.prob x y then U x * Real.log (W.prob x y) else 0)) := by
        refine (tendsto_sum_finset Finset.univ
          (fun y k => Qseq (φ k) y * ∑ x : X, if 0 < W.prob x y then U x * Real.log (W.prob x y) else 0)
          (fun y => Q₀ y * ∑ x : X, if 0 < W.prob x y then U x * Real.log (W.prob x y) else 0)
          fun y _ => (hQ_coord y).mul_const _).const_mul (kappa W)
      exact h1.sub h2
    have hupper_tend : Tendsto (fun k => β + 1 / ((φ k : ℝ) + 1)) atTop (nhds β) := by
      have h1 : Tendsto (fun k : ℕ => (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun k : ℕ => β + (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds (β + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1)
      simpa only [add_zero] using h2
    exact le_of_tendsto_of_tendsto hdiv_tend hupper_tend
      (Eventually.of_forall fun k => (hdiv_le_rowMax (hQseq_mem (φ k)) hU).trans (hQseq_lt (φ k)).le)
  -- Step 2: Hahn-Banach separation gives for every `b < β` a `U ∈ Π_A` with `∀ Q ∈ 𝒬, b ≤ divCost W U Q`.
  let Xstar : Set X := { x | ∀ Q ∈ optOutputDists W, rowSuppMass W Q x = 1 / kappa W }
  let vCost : Simplex Y → X → ℝ := fun Q x =>
    if x ∈ Xstar then klDivFun (tiltedKernel W Q x) (W.prob x) else 0
  have hvCost_eq : ∀ {Q : Simplex Y}, Q ∈ optOutputDists W → ∀ {U : Simplex X},
      U ∈ inputPolytope W A → divCost W U Q = ∑ x : X, U x * vCost Q x := by
    intro Q hQ U hU
    have hsup : U ∈ supportOptInputs W :=
      coreBalancedInputs_subset_supportOptInputs W (inputPolytope_subset_coreBalancedInputs W hA hU)
    unfold divCost
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [vCost]
    split_ifs with hx
    · rfl
    · have hUx0 : U x = 0 := by
        rcases eq_or_lt_of_le (U.nonneg x) with h0 | hpos
        · exact h0.symm
        · exact (hx (hsup x hpos)).elim
      simp [hUx0]
  have hvCost_convex : ∀ x ∈ Xstar,
      ∀ {Q₁ Q₂ : Simplex Y}, Q₁ ∈ optOutputDists W → Q₂ ∈ optOutputDists W →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ (Q : Simplex Y), (∀ y, Q y = a * Q₁ y + b * Q₂ y) → Q ∈ optOutputDists W →
      vCost Q x ≤ a * vCost Q₁ x + b * vCost Q₂ x := by
    intro x hx Q₁ Q₂ hQ₁ hQ₂ a b ha hb hab Q hQmix hQmem
    dsimp only [vCost]
    simp only [hx, ↓reduceIte]
    have hrew : ∀ (Q' : Simplex Y), Q' ∈ optOutputDists W →
        klDivFun (tiltedKernel W Q' x) (W.prob x) =
        ∑ y ∈ W.supp x, ((kappa W * Q' y) * Real.log (kappa W * Q' y) -
          (kappa W * Q' y) * Real.log (W.prob x y)) := by
      intro Q' hQ'
      have hrow : rowSuppMass W Q' x = 1 / kappa W := hx Q' hQ'
      unfold klDivFun tiltedKernel DMC.supp
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hWp
      · rw [hrow, one_div, div_inv_eq_mul, mul_comm (Q' y) (kappa W)]
        by_cases hq : Q' y = 0
        · simp [hq]
        · have hqp : 0 < Q' y := lt_of_le_of_ne (Q'.nonneg y) (Ne.symm hq)
          rw [Real.log_div (mul_pos hκ_pos hqp).ne' hWp.ne', mul_sub]
      · simp
    rw [hrew Q hQmem, hrew Q₁ hQ₁, hrew Q₂ hQ₂, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hmix_y : kappa W * Q y = a * (kappa W * Q₁ y) + b * (kappa W * Q₂ y) := by
      rw [hQmix y]; ring
    have hconv := Real.convexOn_mul_log.2
      (Set.mem_Ici.mpr (mul_nonneg hκ_pos.le (Q₁.nonneg y)))
      (Set.mem_Ici.mpr (mul_nonneg hκ_pos.le (Q₂.nonneg y))) ha hb hab
    simp only [smul_eq_mul] at hconv
    rw [← hmix_y] at hconv
    rw [hmix_y]
    have hlin : (a * (kappa W * Q₁ y) + b * (kappa W * Q₂ y)) * Real.log (W.prob x y) =
        a * ((kappa W * Q₁ y) * Real.log (W.prob x y)) +
        b * ((kappa W * Q₂ y) * Real.log (W.prob x y)) := by ring
    rw [← hmix_y] at hlin ⊢
    linarith
  have hsep : ∀ b : ℝ, b < β → ∃ U ∈ inputPolytope W A, ∀ Q ∈ optOutputDists W, b ≤ divCost W U Q := by
    intro b hb_lt
    let O : Set (X → ℝ) := { w | ∀ U ∈ inputPolytope W A, ∑ x : X, U x * w x < b }
    let K : Set (X → ℝ) := { w | ∃ Q ∈ optOutputDists W, ∀ x ∈ Xstar, vCost Q x ≤ w x }
    have hO_conv : Convex ℝ O := by
      intro w₁ hw₁ w₂ hw₂ s t hs ht hst U hU
      have hcomb : ∑ x : X, U x * ((s • w₁ + t • w₂) x) =
          s * (∑ x : X, U x * w₁ x) + t * (∑ x : X, U x * w₂ x) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
      rw [hcomb]
      have h1 := hw₁ U hU
      have h2 := hw₂ U hU
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have ht1 : t = 1 := by linarith
        rw [ht1]; linarith
      · have hmul1 : s * (∑ x : X, U x * w₁ x) < s * b := mul_lt_mul_of_pos_left h1 hs_pos
        have hmul2 : t * (∑ x : X, U x * w₂ x) ≤ t * b := mul_le_mul_of_nonneg_left h2.le ht
        have hsum_b : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
        linarith
    have hO_open : IsOpen O := by
      rw [Metric.isOpen_iff]
      intro w hw
      let PAset : Set (X → ℝ) := { u | (∀ x, 0 ≤ u x) ∧ (∑ x : X, u x = 1) ∧
        ∀ y ∈ A, colLoad W u y ≤ 1 / kappa W }
      have hPA_comp : IsCompact PAset := isCompact_inputPolytopeSet W A
      have hPAset_ne : PAset.Nonempty := by
        obtain ⟨U, hU⟩ := hPA_ne
        exact ⟨U.val, U.nonneg, U.sum_eq_one, hU⟩
      have hlin_cont : Continuous (fun u : X → ℝ => ∑ x : X, u x * w x) :=
        continuous_sum_finset Finset.univ (fun x (u : X → ℝ) => u x * w x) fun x _ =>
          (continuous_apply x).mul continuous_const
      obtain ⟨uMax, huMax_mem, huMax⟩ := hPA_comp.exists_isMaxOn hPAset_ne hlin_cont.continuousOn
      let UMax : Simplex X := ⟨uMax, huMax_mem.1, huMax_mem.2.1⟩
      have hM_lt : ∑ x : X, uMax x * w x < b := hw UMax huMax_mem.2.2
      let δ : ℝ := (b - ∑ x : X, uMax x * w x) / 2
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      refine ⟨δ, hδ_pos, fun w' hw' U hU => ?_⟩
      have hle_M : ∑ x : X, U x * w x ≤ ∑ x : X, uMax x * w x :=
        huMax ⟨U.nonneg, U.sum_eq_one, hU⟩
      have hcoord : ∀ x : X, |w' x - w x| < δ := fun x => by
        have h1 : dist (w' x) (w x) ≤ dist w' w := dist_le_pi_dist w' w x
        rw [Real.dist_eq] at h1
        exact lt_of_le_of_lt h1 hw'
      have hdiff : ∑ x : X, U x * (w' x - w x) ≤ δ := by
        calc ∑ x : X, U x * (w' x - w x)
            ≤ ∑ x : X, U x * δ := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hcoord x).le) (U.nonneg x)
          _ = δ := by rw [← Finset.sum_mul, U.sum_eq_one, one_mul]
      have hsplit : ∑ x : X, U x * w' x = (∑ x : X, U x * w x) + ∑ x : X, U x * (w' x - w x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsplit]
      dsimp only [δ] at hdiff ⊢
      linarith
    have hK_conv : Convex ℝ K := by
      rintro w₁ ⟨Q₁, hQ₁, hw₁⟩ w₂ ⟨Q₂, hQ₂, hw₂⟩ s t hs ht hst
      let Q : Simplex Y :=
        { val := fun y => s * Q₁ y + t * Q₂ y
          nonneg := fun y => add_nonneg (mul_nonneg hs (Q₁.nonneg y)) (mul_nonneg ht (Q₂.nonneg y))
          sum_eq_one := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Q₁.sum_eq_one, Q₂.sum_eq_one]
            linarith }
      have hQ_mem : Q ∈ optOutputDists W := by
        intro x
        have hrew : rowSuppMass W Q x = s * rowSuppMass W Q₁ x + t * rowSuppMass W Q₂ x := by
          unfold rowSuppMass
          dsimp only [Q]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hrew]
        have h1 := mul_le_mul_of_nonneg_left (hQ₁ x) hs
        have h2 := mul_le_mul_of_nonneg_left (hQ₂ x) ht
        have hst_mul : s * (1 / kappa W) + t * (1 / kappa W) = 1 / kappa W := by
          rw [← add_mul, hst, one_mul]
        linarith
      refine ⟨Q, hQ_mem, fun x hx => ?_⟩
      have hcv := hvCost_convex x hx hQ₁ hQ₂ hs ht hst Q (fun _ => rfl) hQ_mem
      have h1 := mul_le_mul_of_nonneg_left (hw₁ x hx) hs
      have h2 := mul_le_mul_of_nonneg_left (hw₂ x hx) ht
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hdisj : Disjoint O K := by
      rw [Set.disjoint_left]
      rintro w hwO ⟨Q, hQ, hwK⟩
      let PAset : Set (X → ℝ) := { u | (∀ x, 0 ≤ u x) ∧ (∑ x : X, u x = 1) ∧
        ∀ y ∈ A, colLoad W u y ≤ 1 / kappa W }
      have hPA_comp : IsCompact PAset := isCompact_inputPolytopeSet W A
      have hPAset_ne : PAset.Nonempty := by
        obtain ⟨U, hU⟩ := hPA_ne
        exact ⟨U.val, U.nonneg, U.sum_eq_one, hU⟩
      have hlin_cont : Continuous (fun u : X → ℝ => ∑ x : X, u x * w x) :=
        continuous_sum_finset Finset.univ (fun x (u : X → ℝ) => u x * w x) fun x _ =>
          (continuous_apply x).mul continuous_const
      obtain ⟨uMax, huMax_mem, huMax⟩ := hPA_comp.exists_isMaxOn hPAset_ne hlin_cont.continuousOn
      let UMax : Simplex X := ⟨uMax, huMax_mem.1, huMax_mem.2.1⟩
      have hM_lt : ∑ x : X, uMax x * w x < b := hwO UMax huMax_mem.2.2
      have hrow_le : rowMax Q ≤ ∑ x : X, uMax x * w x := by
        apply csSup_le (hPA_ne.image _)
        rintro _ ⟨U, hU, rfl⟩
        dsimp only
        rw [hvCost_eq hQ hU]
        have hsup : U ∈ supportOptInputs W :=
          coreBalancedInputs_subset_supportOptInputs W (inputPolytope_subset_coreBalancedInputs W hA hU)
        have hle_w : ∑ x : X, U x * vCost Q x ≤ ∑ x : X, U x * w x := by
          refine Finset.sum_le_sum fun x _ => ?_
          rcases eq_or_lt_of_le (U.nonneg x) with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hwK x (hsup x hpos)) hpos.le
        exact hle_w.trans (huMax ⟨U.nonneg, U.sum_eq_one, hU⟩)
      have hβ_le : β ≤ rowMax Q := csInf_le hβ_bdd ⟨Q, hQ, rfl⟩
      linarith
    obtain ⟨f, c, hfO, hfK⟩ := geometric_hahn_banach_open hO_conv hO_open hK_conv hdisj
    let u : X → ℝ := fun x => f (Pi.single x 1)
    have hf_eq : ∀ w : X → ℝ, f w = ∑ x : X, u x * w x := by
      intro w
      have hw_sum : w = ∑ x : X, w x • Pi.single x (1 : ℝ) := by
        ext x
        simp [Pi.single_apply]
      conv_lhs => rw [hw_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    obtain ⟨Q_any, hQ_any⟩ := hQ_ne
    have hu_nn_star : ∀ x ∈ Xstar, 0 ≤ u x := by
      intro x hx
      by_contra hneg
      push Not at hneg
      let t : ℝ := (f (vCost Q_any) - c + 1) / (-u x)
      have ht_pos : 0 < t := by
        have hge : c ≤ f (vCost Q_any) := hfK (vCost Q_any) ⟨Q_any, hQ_any, fun _ _ => le_rfl⟩
        exact div_pos (by linarith) (by linarith)
      let w : X → ℝ := fun x' => vCost Q_any x' + if x' = x then t else 0
      have hwK : w ∈ K := ⟨Q_any, hQ_any, fun x' _ => by
        dsimp only [w]; split_ifs <;> linarith⟩
      have hfw : f w = f (vCost Q_any) + t * u x := by
        rw [hf_eq w, hf_eq (vCost Q_any)]
        simp only [w, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single x]
        · simp [mul_comm]
        · intro x' _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ x)).elim
      have hge := hfK w hwK
      rw [hfw] at hge
      have hmul : t * u x = -(f (vCost Q_any) - c + 1) := by
        dsimp only [t]
        have hu_ne : u x ≠ 0 := hneg.ne
        field_simp [hu_ne]
      linarith
    have hu_zero_out : ∀ x, x ∉ Xstar → u x = 0 := by
      intro x hx
      by_contra hne
      let t : ℝ := -(f (vCost Q_any) - c + 1) / u x
      let w : X → ℝ := fun x' => vCost Q_any x' + if x' = x then t else 0
      have hwK : w ∈ K := ⟨Q_any, hQ_any, fun x' hx' => by
        have hneq : x' ≠ x := fun heq => hx (heq ▸ hx')
        simp [w, hneq]⟩
      have hfw : f w = f (vCost Q_any) + t * u x := by
        rw [hf_eq w, hf_eq (vCost Q_any)]
        simp only [w, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single x]
        · simp [mul_comm]
        · intro x' _ hne'; simp [hne']
        · intro h; exact (h (Finset.mem_univ x)).elim
      have hge := hfK w hwK
      rw [hfw] at hge
      have hmul : t * u x = -(f (vCost Q_any) - c + 1) := div_mul_cancel₀ _ hne
      linarith
    have hu_nn : ∀ x : X, 0 ≤ u x := fun x => by
      by_cases hx : x ∈ Xstar
      · exact hu_nn_star x hx
      · rw [hu_zero_out x hx]
    have hS_pos : 0 < ∑ x : X, u x := by
      by_contra hnot
      push Not at hnot
      have hS0 : ∑ x : X, u x = 0 := le_antisymm hnot (Finset.sum_nonneg fun x _ => hu_nn x)
      have huz : ∀ x : X, u x = 0 := fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hu_nn x').mp hS0 x (Finset.mem_univ x)
      have h1 := hfO (fun _ => b - 1) (fun U _ => by simp [← Finset.sum_mul, U.sum_eq_one])
      have h2 := hfK (vCost Q_any) ⟨Q_any, hQ_any, fun _ _ => le_rfl⟩
      rw [hf_eq] at h1 h2
      simp [huz] at h1 h2
      linarith
    let S : ℝ := ∑ x : X, u x
    let U : Simplex X :=
      { val := fun x => u x / S
        nonneg := fun x => div_nonneg (hu_nn x) hS_pos.le
        sum_eq_one := by rw [← Finset.sum_div, div_self hS_pos.ne'] }
    have hU_mem : U ∈ inputPolytope W A := by
      intro y₀ hy₀
      by_contra hgt
      push Not at hgt
      let gap : ℝ := colLoad W U y₀ - 1 / kappa W
      have hgap_pos : 0 < gap := sub_pos.mpr hgt
      let t : ℝ := max 1 ((c / S - (b - 1) + 1) / gap)
      have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
      let wt : X → ℝ := fun x => (b - 1) + t * ((if 0 < W.prob x y₀ then (1 : ℝ) else 0) - 1 / kappa W)
      have hwt_O : wt ∈ O := by
        intro U' hU'
        have hsum : ∑ x : X, U' x * wt x = (b - 1) + t * (colLoad W U' y₀ - 1 / kappa W) := by
          dsimp only [wt, colLoad]
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, U'.sum_eq_one, one_mul]
          congr 1
          have h1 : (∑ x : X, U' x * (t * if 0 < W.prob x y₀ then (1 : ℝ) else 0)) =
              t * ∑ x : X, if 0 < W.prob x y₀ then U' x else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
          rw [h1]
        rw [hsum]
        have hle : colLoad W U' y₀ - 1 / kappa W ≤ 0 := sub_nonpos.mpr (hU' y₀ hy₀)
        nlinarith
      have hfwt := hfO wt hwt_O
      rw [hf_eq wt] at hfwt
      have hdiv : ∑ x : X, U x * wt x < c / S := by
        rw [lt_div_iff₀ hS_pos]
        have h1 : (∑ x : X, U x * wt x) * S = ∑ x : X, u x * wt x := by
          dsimp only [U]
          have hSne : S ≠ 0 := hS_pos.ne'
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by field_simp [hSne]
        linarith
      have hsumU : ∑ x : X, U x * wt x = (b - 1) + t * gap := by
        dsimp only [wt, gap, colLoad]
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, U.sum_eq_one, one_mul]
        congr 1
        have h1 : (∑ x : X, U x * (t * if 0 < W.prob x y₀ then (1 : ℝ) else 0)) =
            t * ∑ x : X, if 0 < W.prob x y₀ then U x else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
        rw [h1]
      have ht_ge : (c / S - (b - 1) + 1) / gap ≤ t := le_max_right _ _
      have hmul := (div_le_iff₀ hgap_pos).mp ht_ge
      linarith
    have hb_le_cS : b ≤ c / S := by
      by_contra hlt
      push Not at hlt
      let ε : ℝ := (b - c / S) / 2
      have hε_pos : 0 < ε := by dsimp only [ε]; linarith
      have hwO : (fun _ : X => b - ε) ∈ O := fun U' _ => by
        rw [← Finset.sum_mul, U'.sum_eq_one, one_mul]; linarith
      have hfw := hfO (fun _ => b - ε) hwO
      rw [hf_eq, ← Finset.sum_mul] at hfw
      have hdiv : b - ε < c / S := (lt_div_iff₀ hS_pos).mpr (by linarith)
      dsimp only [ε] at hdiv
      linarith
    refine ⟨U, hU_mem, fun Q hQ => ?_⟩
    have hfw := hfK (vCost Q) ⟨Q, hQ, fun _ _ => le_rfl⟩
    rw [hf_eq] at hfw
    have hdiv : c / S ≤ ∑ x : X, U x * vCost Q x := by
      rw [div_le_iff₀ hS_pos]
      have h1 : (∑ x : X, U x * vCost Q x) * S = ∑ x : X, u x * vCost Q x := by
        dsimp only [U]
        have hSne : S ≠ 0 := hS_pos.ne'
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by field_simp [hSne]
      linarith
    rw [hvCost_eq hQ hU_mem]
    exact hb_le_cS.trans hdiv
  -- Step 3: Compactness of `Π_A` yields `U₀ ∈ Π_A` with `∀ Q ∈ 𝒬, β ≤ divCost W U₀ Q`.
  have hU₀_ex : ∃ U₀ ∈ inputPolytope W A, ∀ Q ∈ optOutputDists W, β ≤ divCost W U₀ Q := by
    have hseq : ∀ k : ℕ, ∃ U ∈ inputPolytope W A, ∀ Q ∈ optOutputDists W,
        β - 1 / ((k : ℝ) + 1) ≤ divCost W U Q := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact hsep (β - 1 / ((k : ℝ) + 1)) (by linarith)
    choose Useq hUseq_mem hUseq_ge using hseq
    obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_inputPolytopeSet W A).tendsto_subseq (x := fun k => (Useq k).val)
        (fun k => ⟨(Useq k).nonneg, (Useq k).sum_eq_one, hUseq_mem k⟩)
    let U₀ : Simplex X := ⟨u₀, hu₀_mem.1, hu₀_mem.2.1⟩
    have hU₀_mem : U₀ ∈ inputPolytope W A := hu₀_mem.2.2
    refine ⟨U₀, hU₀_mem, fun Q hQ => ?_⟩
    have hU_coord : ∀ x : X, Tendsto (fun k => Useq (φ k) x) atTop (nhds (U₀ x)) :=
      fun x => (continuous_apply x).continuousAt.tendsto.comp hφ_tend
    have hdiv_tend : Tendsto (fun k => divCost W (Useq (φ k)) Q) atTop (nhds (divCost W U₀ Q)) := by
      unfold divCost
      refine tendsto_sum_finset Finset.univ
        (fun x k => Useq (φ k) x * klDivFun (tiltedKernel W Q x) (W.prob x))
        (fun x => U₀ x * klDivFun (tiltedKernel W Q x) (W.prob x))
        fun x _ => (hU_coord x).mul_const _
    have hlo_tend : Tendsto (fun k => β - 1 / ((φ k : ℝ) + 1)) atTop (nhds β) := by
      have h1 : Tendsto (fun k : ℕ => (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun k : ℕ => β - (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds (β - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1)
      simpa only [sub_zero] using h2
    exact le_of_tendsto_of_tendsto hlo_tend hdiv_tend
      (Eventually.of_forall fun k => hUseq_ge (φ k) Q hQ)
  obtain ⟨Q₀, hQ₀_mem, hQ₀_le⟩ := hQ₀_ex
  obtain ⟨U₀, hU₀_mem, hU₀_ge⟩ := hU₀_ex
  have hval : divCost W U₀ Q₀ = β := le_antisymm (hQ₀_le U₀ hU₀_mem) (hU₀_ge Q₀ hQ₀_mem)
  refine ⟨U₀, Q₀, hU₀_mem, hQ₀_mem, fun Q hQ => ?_, fun U hU => ?_⟩
  · rw [hval]; exact hU₀_ge Q hQ
  · rw [hval]; exact hQ₀_le U hU

end FeedbackDMC.TrackD
