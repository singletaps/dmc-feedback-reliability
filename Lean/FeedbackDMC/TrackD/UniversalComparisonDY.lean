module

public import FeedbackDMC.TrackD.CriticalMainDP
public import RateChecks.EndpointCopies
public import RateChecks.EndpointJump
public import RateChecks.TwoCliques
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Common-Copy Universal Comparison (`DY`), Strict Gain (`DX`), Double-`K_4` (`DW`), and 16×13 Asymmetric Channel (`DZ`)

Formalizes the flagship G20 corollary theorems (`DW`, `DX`, `DY`, `DZ`):

1. **Common-copy channel (`commonCopyDMC`) & support/cost decomposition (`DY` §2)**:
   Given any finite base DMC `W₀ : DMC X Y` and `ε ∈ (0, 1)`, `commonCopyDMC W₀ ε hε0 hε1`
   preserves `kappa`, `disjointSupportCount`, `zeroErrMaxMsg`, and `alphaPack`, and under full
   active base outputs (`∀ y : Y, y ∈ activeOptimalOutputs W₀`) satisfies `ZCols W = {none}`,
   `divCost W U Q = divCost W₀ (mergeInput U) Q₀ + D * copyFrac U` (`D = -Real.log ε`),
   `B_Y W = B_Y W₀ + D / κ ≤ E_sp(W, R₀)`, and `B_star W = B_Y W₀ + D`.
2. **Real-fraction planning tree & bilateral `DQ` bridge (`DY` §3)**:
   Defines `RealTreeOK` (real-proportion branching tree with optional depth-dependent mass caps)
   and proves monotonicity, 1-Lipschitzness in `t`, matched-parameter `DQParams` construction for
   pairs of common-copy channels sharing `(κ, α)`, and the bilateral bound (`DY` (4))
   `C_b + D * T(t) - ν - C_b * J * h - 2 * e ≤ P_e P ≤ C_b + D * T(t) + 4 * ν`.
3. **Universal comparison theorem & upper-endpoint characterization (`DY` §1, §5)**:
   Proves `criticalExp W = B_Y W₀ + D * universalF (kappa W₀) (alphaPack W₀) t` for `q ≤ t ≤ 1`,
   monotonicity and 1-Lipschitzness in `t`, `t ≤ F ≤ 1`, saturation `E = E_sp(W, R₀)` for `t ≥ 1`,
   and the exact characterization `F = 1 ↔ 1 - 1 / κ ≤ α` for `t < 1` (via early `S₀`-bounded
   `DR` extraction and `m₀`-attempt refutation).
4. **General strict gain over static mixing (`DY` §4 & `DX` §1–4)**:
   Constructs the `C¹` implicit two-curve family `(m ± r, p_±)`, restart strategy, and uniform
   Riemann discretization yielding `F > b₀ + K * d^2 / (200 * a)` whenever `a < 1 - q`, and
   `β_k > 1 / (k - 2) + 1 / (2000 * k^2)` for the double-`K_k` family (`k = 4`: `1/2 + 1/32000 < β_4 < 1`).
5. **Explicit 16×13 asymmetric channel (`DZ`) & double-`K_4` (`DW`)**:
   Constructs `asymmetric47DMC` and `doubleK4DMC`, proves `κ = 4`, `r = 2`, `α = 1/2`,
   `B_Y = ln(47/36)`, `E_sp(W, ln 4) = ln(47/36) + D / 4`, and
   `criticalExp = ln(47/36) + D * beta4` with `1/2 + 1/32000 < beta4 < 1` and exact convergence
   of `expMaxReal` and `expAvReal` at `M_n = 4^n`.
-/

@[expose] public section

namespace FeedbackDMC.TrackD

open Finset BigOperators Filter Topology

/-! ### 1. Common-Copy Channel Construction (`commonCopyDMC`) -/

section CommonCopyDef

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Common-copy channel (`DY` §1): base rows `Sum.inl x` run `W₀ x` on `some y`, while copy rows
    `Sum.inr x` run `ε * W₀ x` on `some y` and output the shared new symbol `none` (`z`) with
    probability `1 - ε`. -/
noncomputable def commonCopyDMC (W₀ : DMC X Y) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    DMC (X ⊕ X) (Option Y) where
  prob
    | Sum.inl x, some y => W₀.prob x y
    | Sum.inl _, none => 0
    | Sum.inr x, some y => ε * W₀.prob x y
    | Sum.inr _, none => 1 - ε
  nonneg u o := by
    cases u <;> cases o
    · exact le_rfl
    · exact W₀.nonneg _ _
    · linarith
    · exact mul_nonneg hε0.le (W₀.nonneg _ _)
  row_sum u := by
    cases u with
    | inl x =>
      rw [Fintype.sum_option]
      simp [W₀.row_sum x]
    | inr x =>
      rw [Fintype.sum_option]
      simp only [← Finset.mul_sum, W₀.row_sum x, mul_one]
      ring

@[simp]
lemma commonCopyDMC_prob_inl_some (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : X) (y : Y) :
    (commonCopyDMC W₀ ε hε0 hε1).prob (Sum.inl x) (some y) = W₀.prob x y := rfl

@[simp]
lemma commonCopyDMC_prob_inl_none (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : X) :
    (commonCopyDMC W₀ ε hε0 hε1).prob (Sum.inl x) none = 0 := rfl

@[simp]
lemma commonCopyDMC_prob_inr_some (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : X) (y : Y) :
    (commonCopyDMC W₀ ε hε0 hε1).prob (Sum.inr x) (some y) = ε * W₀.prob x y := rfl

@[simp]
lemma commonCopyDMC_prob_inr_none (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : X) :
    (commonCopyDMC W₀ ε hε0 hε1).prob (Sum.inr x) none = 1 - ε := rfl

lemma commonCopyDMC_suppMatQ_inl_some (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : X) (y : Y) :
    suppMatQ (commonCopyDMC W₀ ε hε0 hε1) (Sum.inl x) (some y) = suppMatQ W₀ x y := by
  classical
  unfold suppMatQ
  simp only [commonCopyDMC_prob_inl_some]
  by_cases h : 0 < W₀.prob x y <;> simp [h]

lemma commonCopyDMC_suppMatQ_inl_none (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : X) :
    suppMatQ (commonCopyDMC W₀ ε hε0 hε1) (Sum.inl x) none = 0 := by
  classical
  simp [suppMatQ]

lemma commonCopyDMC_suppMatQ_inr_some (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : X) (y : Y) :
    suppMatQ (commonCopyDMC W₀ ε hε0 hε1) (Sum.inr x) (some y) = suppMatQ W₀ x y := by
  classical
  unfold suppMatQ
  simp only [commonCopyDMC_prob_inr_some]
  by_cases h : 0 < W₀.prob x y
  · simp [h, mul_pos hε0 h]
  · have h0 : W₀.prob x y = 0 := le_antisymm (not_lt.mp h) (W₀.nonneg x y)
    simp [h0]

lemma commonCopyDMC_suppMatQ_inr_none (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : X) :
    suppMatQ (commonCopyDMC W₀ ε hε0 hε1) (Sum.inr x) none = 1 := by
  classical
  unfold suppMatQ
  have h : 0 < 1 - ε := sub_pos.mpr hε1
  simp [h]

/-- Merge base and copy rows of `U : Simplex (X ⊕ X)` back into a base input distribution `Simplex X`. -/
noncomputable def mergeInput (U : Simplex (X ⊕ X)) : Simplex X where
  val x := U (Sum.inl x) + U (Sum.inr x)
  nonneg x := add_nonneg (U.nonneg (Sum.inl x)) (U.nonneg (Sum.inr x))
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Fintype.sum_sum_type]
    exact U.sum_eq_one

@[simp]
lemma mergeInput_apply (U : Simplex (X ⊕ X)) (x : X) :
    mergeInput U x = U (Sum.inl x) + U (Sum.inr x) := rfl

/-- Total copy-row probability mass `p = ∑_x U(inr x) ∈ [0, 1]`. -/
noncomputable def copyFrac (U : Simplex (X ⊕ X)) : ℝ :=
  ∑ x : X, U (Sum.inr x)

lemma copyFrac_nonneg (U : Simplex (X ⊕ X)) : 0 ≤ copyFrac U :=
  Finset.sum_nonneg fun x _ => U.nonneg (Sum.inr x)

lemma copyFrac_le_one (U : Simplex (X ⊕ X)) : copyFrac U ≤ 1 := by
  have h1 : 0 ≤ ∑ x : X, U (Sum.inl x) := Finset.sum_nonneg fun x _ => U.nonneg (Sum.inl x)
  have hsum : (∑ x : X, U (Sum.inl x)) + copyFrac U = 1 := by
    unfold copyFrac
    rw [← Fintype.sum_sum_type]
    exact U.sum_eq_one
  linarith

/-- Split a base input distribution `π : Simplex X` with copy fraction `p ∈ [0, 1]`. -/
noncomputable def splitInput (π : Simplex X) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Simplex (X ⊕ X) where
  val
    | Sum.inl x => (1 - p) * π x
    | Sum.inr x => p * π x
  nonneg u := by
    cases u with
    | inl x => exact mul_nonneg (sub_nonneg.mpr hp1) (π.nonneg x)
    | inr x => exact mul_nonneg hp0 (π.nonneg x)
  sum_eq_one := by
    rw [Fintype.sum_sum_type]
    simp only [← Finset.mul_sum, π.sum_eq_one, mul_one]
    ring

@[simp]
lemma mergeInput_splitInput (π : Simplex X) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mergeInput (splitInput π p hp0 hp1) = π := by
  ext x
  simp [mergeInput, splitInput]
  ring

@[simp]
lemma copyFrac_splitInput (π : Simplex X) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    copyFrac (splitInput π p hp0 hp1) = p := by
  unfold copyFrac
  simp [splitInput, ← Finset.mul_sum, π.sum_eq_one]

/-- Lift a base output distribution `Q₀ : Simplex Y` onto `Option Y` with zero mass at `none`. -/
noncomputable def liftOutput (Q₀ : Simplex Y) : Simplex (Option Y) where
  val
    | some y => Q₀ y
    | none => 0
  nonneg o := by
    cases o with
    | none => exact le_rfl
    | some y => exact Q₀.nonneg y
  sum_eq_one := by
    rw [Fintype.sum_option]
    simp [Q₀.sum_eq_one]

@[simp]
lemma liftOutput_some (Q₀ : Simplex Y) (y : Y) : liftOutput Q₀ (some y) = Q₀ y := rfl

@[simp]
lemma liftOutput_none (Q₀ : Simplex Y) : liftOutput Q₀ none = 0 := rfl

end CommonCopyDef

/-! ### 2. Support & Cost Decomposition (`DY` §2) -/

section SupportAndCost

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

omit [Nonempty X] in
lemma commonCopyDMC_colLoad_some (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (U : Simplex (X ⊕ X)) (y : Y) :
    colLoad (commonCopyDMC W₀ ε hε0 hε1) U (some y) = colLoad W₀ (mergeInput U) y := by
  simp only [colLoad_eq_sum_mul_suppMat, Fintype.sum_sum_type,
    commonCopyDMC_suppMatQ_inl_some, commonCopyDMC_suppMatQ_inr_some,
    mergeInput_apply, add_mul, Finset.sum_add_distrib]

omit [Nonempty X] in
lemma commonCopyDMC_colLoad_none (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (U : Simplex (X ⊕ X)) :
    colLoad (commonCopyDMC W₀ ε hε0 hε1) U none = copyFrac U := by
  simp [colLoad_eq_sum_mul_suppMat, Fintype.sum_sum_type,
    commonCopyDMC_suppMatQ_inl_none, commonCopyDMC_suppMatQ_inr_none, copyFrac]

omit [Nonempty X] in
lemma commonCopyDMC_rowSuppMass_inl (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (Q : Option Y → ℝ) (x : X) :
    rowSuppMass (commonCopyDMC W₀ ε hε0 hε1) Q (Sum.inl x) =
      rowSuppMass W₀ (fun y => Q (some y)) x := by
  simp [rowSuppMass_eq_sum_mul_suppMat, Fintype.sum_option,
    commonCopyDMC_suppMatQ_inl_none, commonCopyDMC_suppMatQ_inl_some]

omit [Nonempty X] in
lemma commonCopyDMC_rowSuppMass_inr (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (Q : Option Y → ℝ) (x : X) :
    rowSuppMass (commonCopyDMC W₀ ε hε0 hε1) Q (Sum.inr x) =
      Q none + rowSuppMass W₀ (fun y => Q (some y)) x := by
  simp [rowSuppMass_eq_sum_mul_suppMat, Fintype.sum_option,
    commonCopyDMC_suppMatQ_inr_none, commonCopyDMC_suppMatQ_inr_some]

/-- `invKappaQ` is preserved by `commonCopyDMC`. -/
theorem commonCopyDMC_invKappaQ (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    invKappaQ (commonCopyDMC W₀ ε hε0 hε1) = invKappaQ W₀ := by
  obtain ⟨p₀, q₀, hp₀0, hp₀1, hq₀0, hq₀1, hp₀M, hq₀M⟩ := exists_rat_saddle W₀
  let p : X ⊕ X → ℚ
    | Sum.inl x => p₀ x
    | Sum.inr _ => 0
  let q : Option Y → ℚ
    | some y => q₀ y
    | none => 0
  refine invKappaQ_eq_of_saddle (commonCopyDMC W₀ ε hε0 hε1) (invKappaQ W₀) p q ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (x | x)
    · exact hp₀0 x
    · exact le_rfl
  · simp [p, Fintype.sum_sum_type, hp₀1]
  · rintro (_ | y)
    · exact le_rfl
    · exact hq₀0 y
  · simp [q, Fintype.sum_option, hq₀1]
  · rintro (_ | y)
    · simp only [Fintype.sum_sum_type, p, commonCopyDMC_suppMatQ_inl_none, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      exact (invKappaQ_pos W₀).le
    · simp only [Fintype.sum_sum_type, p, commonCopyDMC_suppMatQ_inl_some, zero_mul,
        Finset.sum_const_zero, add_zero]
      exact hp₀M y
  · rintro (x | x)
    · simp only [Fintype.sum_option, q, commonCopyDMC_suppMatQ_inl_none,
        commonCopyDMC_suppMatQ_inl_some, mul_zero, zero_add]
      exact hq₀M x
    · simp only [Fintype.sum_option, q, commonCopyDMC_suppMatQ_inr_none,
        commonCopyDMC_suppMatQ_inr_some, mul_zero, zero_add]
      exact hq₀M x

theorem commonCopyDMC_kappaQ (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    kappaQ (commonCopyDMC W₀ ε hε0 hε1) = kappaQ W₀ := by
  simp [kappaQ, commonCopyDMC_invKappaQ W₀ hε0 hε1]

theorem commonCopyDMC_kappa (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    kappa (commonCopyDMC W₀ ε hε0 hε1) = kappa W₀ := by
  simp [kappa, commonCopyDMC_kappaQ W₀ hε0 hε1]

theorem commonCopyDMC_R0 (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    R0 (commonCopyDMC W₀ ε hε0 hε1) = R0 W₀ := by
  simp [R0, commonCopyDMC_kappa W₀ hε0 hε1]

omit [Nonempty X] in
/-- Disjoint support count `r(W)` is preserved by `commonCopyDMC`. -/
theorem commonCopyDMC_disjointSupportCount (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    disjointSupportCount (commonCopyDMC W₀ ε hε0 hε1) = disjointSupportCount W₀ := by
  classical
  let W := commonCopyDMC W₀ ε hε0 hε1
  apply le_antisymm
  · obtain ⟨S, hScard, hSdisj⟩ := exists_disjointSupport_family W
    let proj : X ⊕ X → X := Sum.elim id id
    have hproj_disj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ → Disjoint (W₀.supp (proj u₁)) (W₀.supp (proj u₂)) := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [disjoint_supp_iff_not_common]
      rintro ⟨y, hy1, hy2⟩
      have hW1 : 0 < W.prob u₁ (some y) := by
        cases u₁ with
        | inl x => simpa [W, proj] using hy1
        | inr x => simpa [W, proj] using mul_pos hε0 hy1
      have hW2 : 0 < W.prob u₂ (some y) := by
        cases u₂ with
        | inl x => simpa [W, proj] using hy2
        | inr x => simpa [W, proj] using mul_pos hε0 hy2
      exact (disjoint_supp_iff_not_common W u₁ u₂).mp (hSdisj u₁ hu₁ u₂ hu₂ hne) ⟨some y, hW1, hW2⟩
    have hinj : Set.InjOn proj S := by
      intro u₁ hu₁ u₂ hu₂ heq
      by_contra hne
      have hdisj := hproj_disj u₁ hu₁ u₂ hu₂ hne
      rw [heq] at hdisj
      exact ne_of_disjoint_supp W₀ hdisj rfl
    have hcard_eq : (S.image proj).card = S.card := Finset.card_image_of_injOn hinj
    rw [← hScard, ← hcard_eq]
    refine card_le_disjointSupportCount W₀ (S.image proj) ?_
    intro x₁ hx₁ x₂ hx₂ hne
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hx₂
    exact hproj_disj u₁ hu₁ u₂ hu₂ (fun h => hne (congr_arg proj h))
  · obtain ⟨S₀, hS₀card, hS₀disj⟩ := exists_disjointSupport_family W₀
    have hinj : Function.Injective (Sum.inl : X → X ⊕ X) := Sum.inl_injective
    have hcard_eq : (S₀.image Sum.inl).card = S₀.card := Finset.card_image_of_injective S₀ hinj
    rw [← hS₀card, ← hcard_eq]
    refine card_le_disjointSupportCount W (S₀.image Sum.inl) ?_
    intro u₁ hu₁ u₂ hu₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hu₂
    have hneX : x₁ ≠ x₂ := fun h => hne (congr_arg Sum.inl h)
    rw [disjoint_supp_iff_not_common]
    rintro ⟨o, ho1, ho2⟩
    cases o with
    | none => simp [W] at ho1
    | some y =>
      exact (disjoint_supp_iff_not_common W₀ x₁ x₂).mp (hS₀disj x₁ hx₁ x₂ hx₂ hneX) ⟨y, ho1, ho2⟩

omit [Nonempty X] in
/-- One-step zero-error packing operator `T(b)` is preserved by `commonCopyDMC`. -/
theorem commonCopyDMC_zeroErrStep (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (b : ℕ) :
    zeroErrStep (commonCopyDMC W₀ ε hε0 hε1) b = zeroErrStep W₀ b := by
  classical
  let W := commonCopyDMC W₀ ε hε0 hε1
  apply le_antisymm
  · obtain ⟨n, hcol, hsum⟩ := zeroErrStep_attained W b
    let n₀ : X → ℕ := fun x => n (Sum.inl x) + n (Sum.inr x)
    have hsum_eq : ∑ x : X, n₀ x = ∑ u : X ⊕ X, n u := by
      simp [n₀, Fintype.sum_sum_type, Finset.sum_add_distrib]
    rw [← hsum, ← hsum_eq]
    refine sum_le_zeroErrStep W₀ b n₀ fun y => ?_
    have hy := hcol (some y)
    have hrew : (∑ u : X ⊕ X, if 0 < W.prob u (some y) then n u else 0) =
        ∑ x : X, if 0 < W₀.prob x y then n₀ x else 0 := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [W, n₀]
      by_cases h : 0 < W₀.prob x y
      · simp [h, mul_pos hε0 h]
      · have h0 : W₀.prob x y = 0 := le_antisymm (not_lt.mp h) (W₀.nonneg x y)
        simp [h0]
    omega
  · obtain ⟨n₀, hcol₀, hsum₀⟩ := zeroErrStep_attained W₀ b
    let n : X ⊕ X → ℕ
      | Sum.inl x => n₀ x
      | Sum.inr _ => 0
    have hsum_eq : ∑ u : X ⊕ X, n u = ∑ x : X, n₀ x := by
      simp [n, Fintype.sum_sum_type]
    rw [← hsum₀, ← hsum_eq]
    refine sum_le_zeroErrStep W b n fun o => ?_
    cases o with
    | none =>
      have hz : (∑ u : X ⊕ X, if 0 < W.prob u none then n u else 0) = 0 := by
        rw [Fintype.sum_sum_type]
        simp [W, n]
      omega
    | some y =>
      have hrew : (∑ u : X ⊕ X, if 0 < W.prob u (some y) then n u else 0) =
          ∑ x : X, if 0 < W₀.prob x y then n₀ x else 0 := by
        rw [Fintype.sum_sum_type]
        dsimp only [W, n]
        simp only [commonCopyDMC_prob_inl_some, ite_self, Finset.sum_const_zero, add_zero]
        exact Finset.sum_congr rfl fun x _ => by by_cases h : 0 < W₀.prob x y <;> simp [h]
      rw [hrew]
      exact hcol₀ y

theorem commonCopyDMC_zeroErrMaxMsg (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (j : ℕ) :
    zeroErrMaxMsg (commonCopyDMC W₀ ε hε0 hε1) j = zeroErrMaxMsg W₀ j := by
  rw [zeroErrMaxMsg_eq_iter, zeroErrMaxMsg_eq_iter]
  have hfun : zeroErrStep (commonCopyDMC W₀ ε hε0 hε1) = zeroErrStep W₀ :=
    funext (commonCopyDMC_zeroErrStep W₀ hε0 hε1)
  rw [hfun]

theorem commonCopyDMC_alphaPack (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    alphaPack (commonCopyDMC W₀ ε hε0 hε1) = alphaPack W₀ := by
  unfold alphaPack
  simp_rw [commonCopyDMC_zeroErrMaxMsg W₀ hε0 hε1, commonCopyDMC_kappa W₀ hε0 hε1]

/-- Every optimal output distribution `Q ∈ optOutputDists (commonCopyDMC W₀ ε)` puts zero mass
    on the common copy column `none`. -/
lemma commonCopyDMC_optOutput_none_eq_zero (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Q : Simplex (Option Y)} (hQ : Q ∈ optOutputDists (commonCopyDMC W₀ ε hε0 hε1)) :
    Q none = 0 := by
  obtain ⟨U₀, hU₀⟩ := optInputDists_nonempty W₀
  have hκ_pos : 0 < kappa W₀ := kappa_pos W₀
  have hκ_eq := commonCopyDMC_kappa W₀ hε0 hε1
  have hlo : 1 / kappa W₀ ≤ ∑ x : X, U₀ x * rowSuppMass W₀ (fun y => Q (some y)) x := by
    calc 1 / kappa W₀
        = ∑ x : X, U₀ x * (1 / kappa W₀) := by rw [← Finset.sum_mul, U₀.sum_eq_one, one_mul]
      _ ≤ ∑ x : X, U₀ x * rowSuppMass W₀ (fun y => Q (some y)) x := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (U₀.nonneg x)
          have hx := hQ (Sum.inl x)
          rw [hκ_eq, commonCopyDMC_rowSuppMass_inl] at hx
          exact hx
  have hhi : ∑ y : Y, colLoad W₀ U₀ y * Q (some y) ≤ (1 / kappa W₀) * (1 - Q none) := by
    have hsum_some : ∑ y : Y, Q (some y) = 1 - Q none := by
      have htot := Q.sum_eq_one
      rw [Fintype.sum_option] at htot
      linarith
    calc ∑ y : Y, colLoad W₀ U₀ y * Q (some y)
        ≤ ∑ y : Y, (1 / kappa W₀) * Q (some y) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hU₀ y) (Q.nonneg (some y))
      _ = (1 / kappa W₀) * ∑ y : Y, Q (some y) := (Finset.mul_sum _ _ _).symm
      _ = (1 / kappa W₀) * (1 - Q none) := by rw [hsum_some]
  have hbilin := sum_mul_rowSuppMass_eq_sum_colLoad_mul W₀ U₀ (fun y => Q (some y))
  have hineq : 1 / kappa W₀ ≤ (1 / kappa W₀) * (1 - Q none) := by linarith
  have hinv_pos : 0 < 1 / kappa W₀ := div_pos one_pos hκ_pos
  have h1le : 1 ≤ 1 - Q none := by nlinarith
  exact le_antisymm (by linarith) (Q.nonneg none)

/-- Restrict an optimal output distribution `Q ∈ optOutputDists (commonCopyDMC W₀ ε)` to `Simplex Y`. -/
noncomputable def restrictOptOutput (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Q : Simplex (Option Y)} (hQ : Q ∈ optOutputDists (commonCopyDMC W₀ ε hε0 hε1)) :
    Simplex Y where
  val y := Q (some y)
  nonneg y := Q.nonneg (some y)
  sum_eq_one := by
    have htot := Q.sum_eq_one
    rw [Fintype.sum_option, commonCopyDMC_optOutput_none_eq_zero W₀ hε0 hε1 hQ, zero_add] at htot
    exact htot

lemma restrictOptOutput_mem (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Q : Simplex (Option Y)} (hQ : Q ∈ optOutputDists (commonCopyDMC W₀ ε hε0 hε1)) :
    restrictOptOutput W₀ hε0 hε1 hQ ∈ optOutputDists W₀ := by
  intro x
  have hx := hQ (Sum.inl x)
  rw [commonCopyDMC_kappa W₀ hε0 hε1, commonCopyDMC_rowSuppMass_inl] at hx
  exact hx

lemma liftOutput_mem_optOutputDists (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Q₀ : Simplex Y} (hQ₀ : Q₀ ∈ optOutputDists W₀) :
    liftOutput Q₀ ∈ optOutputDists (commonCopyDMC W₀ ε hε0 hε1) := by
  rintro (x | x)
  · rw [commonCopyDMC_kappa W₀ hε0 hε1, commonCopyDMC_rowSuppMass_inl]
    exact hQ₀ x
  · rw [commonCopyDMC_kappa W₀ hε0 hε1, commonCopyDMC_rowSuppMass_inr, liftOutput_none, zero_add]
    exact hQ₀ x

/-- Active optimal outputs of `commonCopyDMC W₀ ε` are exactly `some y` for `y ∈ activeOptimalOutputs W₀`. -/
lemma mem_activeOptimalOutputs_commonCopyDMC_iff (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (o : Option Y) :
    o ∈ activeOptimalOutputs (commonCopyDMC W₀ ε hε0 hε1) ↔
      ∃ y ∈ activeOptimalOutputs W₀, o = some y := by
  rw [mem_activeOptimalOutputs_iff]
  cases o with
  | none =>
    simp only [reduceCtorEq, and_false, exists_false, iff_false]
    rintro ⟨Q, hQ, hpos⟩
    linarith [commonCopyDMC_optOutput_none_eq_zero W₀ hε0 hε1 hQ]
  | some y =>
    constructor
    · rintro ⟨Q, hQ, hpos⟩
      exact ⟨y, (mem_activeOptimalOutputs_iff W₀ y).mpr
        ⟨restrictOptOutput W₀ hε0 hε1 hQ, restrictOptOutput_mem W₀ hε0 hε1 hQ, hpos⟩, rfl⟩
    · rintro ⟨y', hy', heq⟩
      cases heq
      obtain ⟨Q₀, hQ₀, hpos⟩ := (mem_activeOptimalOutputs_iff W₀ y).mp hy'
      exact ⟨liftOutput Q₀, liftOutput_mem_optOutputDists W₀ hε0 hε1 hQ₀, hpos⟩

/-- Full base active optimal outputs holds iff there exists a strictly positive `Q ∈ optOutputDists W₀`. -/
lemma full_activeOptimalOutputs_iff_exists_pos (W₀ : DMC X Y) :
    (∀ y : Y, y ∈ activeOptimalOutputs W₀) ↔
      ∃ Q ∈ optOutputDists W₀, ∀ y : Y, 0 < Q y := by
  constructor
  · intro hfull
    obtain ⟨q, hq0, hq1, _, hQmem, hqSupp⟩ := exists_rat_interior_optOutput W₀
    exact ⟨Simplex.ofRat q hq0 hq1, hQmem, fun y => Rat.cast_pos.mpr ((hqSupp y).mpr (hfull y))⟩
  · rintro ⟨Q, hQ, hpos⟩ y
    exact (mem_activeOptimalOutputs_iff W₀ y).mpr ⟨Q, hQ, hpos y⟩

/-- Under full active base outputs, the unique non-core column of `commonCopyDMC W₀ ε` is `none`. -/
lemma commonCopyDMC_ZCols_eq_singleton (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀) :
    ZCols (commonCopyDMC W₀ ε hε0 hε1) = {none} := by
  ext o
  rw [mem_ZCols_iff, mem_activeOptimalOutputs_commonCopyDMC_iff W₀ hε0 hε1, Finset.mem_singleton]
  cases o with
  | none => simp
  | some y => simp [hfull y]

lemma mem_optInputDists_commonCopyDMC_iff (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (U : Simplex (X ⊕ X)) :
    U ∈ optInputDists (commonCopyDMC W₀ ε hε0 hε1) ↔
      mergeInput U ∈ optInputDists W₀ ∧ copyFrac U ≤ 1 / kappa W₀ := by
  unfold optInputDists
  simp only [Set.mem_ofPred_eq, commonCopyDMC_kappa W₀ hε0 hε1]
  constructor
  · intro hU
    refine ⟨fun y => ?_, ?_⟩
    · have hy := hU (some y)
      rwa [commonCopyDMC_colLoad_some] at hy
    · have hz := hU none
      rwa [commonCopyDMC_colLoad_none] at hz
  · rintro ⟨hm, hc⟩ o
    cases o with
    | none => rwa [commonCopyDMC_colLoad_none]
    | some y => rw [commonCopyDMC_colLoad_some]; exact hm y

lemma mem_coreBalancedInputs_commonCopyDMC_iff (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀) (U : Simplex (X ⊕ X)) :
    U ∈ coreBalancedInputs (commonCopyDMC W₀ ε hε0 hε1) ↔
      mergeInput U ∈ optInputDists W₀ := by
  rw [mem_coreBalancedInputs_iff_le]
  simp only [mem_activeOptimalOutputs_commonCopyDMC_iff W₀ hε0 hε1, commonCopyDMC_kappa W₀ hε0 hε1]
  constructor
  · intro h y
    have hy := h (some y) ⟨y, hfull y, rfl⟩
    rwa [commonCopyDMC_colLoad_some] at hy
  · intro hm o ho
    obtain ⟨y, _, rfl⟩ := ho
    rw [commonCopyDMC_colLoad_some]
    exact hm y

/-- Exact divergence cost decomposition (`DY` §2):
    for every `U : Simplex (X ⊕ X)` and `Q ∈ optOutputDists W`,
    `divCost W U Q = divCost W₀ (mergeInput U) Q₀ + (-Real.log ε) * copyFrac U`. -/
theorem commonCopyDMC_divCost_decomp (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (U : Simplex (X ⊕ X)) {Q : Simplex (Option Y)}
    (hQ : Q ∈ optOutputDists (commonCopyDMC W₀ ε hε0 hε1)) :
    divCost (commonCopyDMC W₀ ε hε0 hε1) U Q =
      divCost W₀ (mergeInput U) (restrictOptOutput W₀ hε0 hε1 hQ) +
        (-Real.log ε) * copyFrac U := by
  classical
  let W := commonCopyDMC W₀ ε hε0 hε1
  let Q₀ := restrictOptOutput W₀ hε0 hε1 hQ
  have hQ₀ : Q₀ ∈ optOutputDists W₀ := restrictOptOutput_mem W₀ hε0 hε1 hQ
  have hQnone : Q none = 0 := commonCopyDMC_optOutput_none_eq_zero W₀ hε0 hε1 hQ
  have hrow_inl : ∀ x : X, rowSuppMass W Q (Sum.inl x) = rowSuppMass W₀ Q₀ x :=
    fun x => commonCopyDMC_rowSuppMass_inl W₀ hε0 hε1 Q x
  have hrow_inr : ∀ x : X, rowSuppMass W Q (Sum.inr x) = rowSuppMass W₀ Q₀ x := by
    intro x
    rw [commonCopyDMC_rowSuppMass_inr, hQnone, zero_add]
    rfl
  have hkl_inl : ∀ x : X,
      klDivFun (tiltedKernel W Q (Sum.inl x)) (W.prob (Sum.inl x)) =
        klDivFun (tiltedKernel W₀ Q₀ x) (W₀.prob x) := by
    intro x
    unfold klDivFun
    rw [Fintype.sum_option]
    have hnone : tiltedKernel W Q (Sum.inl x) none = 0 := by simp [tiltedKernel, W]
    rw [hnone, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun y _ => ?_
    have ht : tiltedKernel W Q (Sum.inl x) (some y) = tiltedKernel W₀ Q₀ x y := by
      simp [tiltedKernel, W, hrow_inl x, Q₀, restrictOptOutput]
    rw [ht]
    rfl
  have hkl_inr : ∀ x : X,
      klDivFun (tiltedKernel W Q (Sum.inr x)) (W.prob (Sum.inr x)) =
        klDivFun (tiltedKernel W₀ Q₀ x) (W₀.prob x) + (-Real.log ε) := by
    intro x
    let V : Simplex Y := tiltedSimplex W₀ hQ₀ x
    unfold klDivFun
    rw [Fintype.sum_option]
    have hnone : tiltedKernel W Q (Sum.inr x) none = 0 := by
      simp [tiltedKernel, W, hQnone]
    rw [hnone, zero_mul, zero_add]
    have hterm : ∀ y : Y,
        tiltedKernel W Q (Sum.inr x) (some y) *
          Real.log (tiltedKernel W Q (Sum.inr x) (some y) / W.prob (Sum.inr x) (some y)) =
        V y * Real.log (V y / W₀.prob x y) + V y * (-Real.log ε) := by
      intro y
      have ht : tiltedKernel W Q (Sum.inr x) (some y) = V y := by
        show (if 0 < W.prob (Sum.inr x) (some y) then Q (some y) / rowSuppMass W Q (Sum.inr x) else 0) =
          if 0 < W₀.prob x y then Q₀ y / rowSuppMass W₀ Q₀ x else 0
        rw [commonCopyDMC_prob_inr_some, hrow_inr x]
        by_cases h : 0 < W₀.prob x y
        · simp [h, mul_pos hε0 h, Q₀, restrictOptOutput]
        · have h0 : W₀.prob x y = 0 := le_antisymm (not_lt.mp h) (W₀.nonneg x y)
          simp [h0]
      rw [ht, commonCopyDMC_prob_inr_some]
      rcases eq_or_lt_of_le (V.nonneg y) with hV0 | hVp
      · rw [← hV0]; simp
      · have hWp : 0 < W₀.prob x y := by
          change 0 < if 0 < W₀.prob x y then Q₀ y / rowSuppMass W₀ Q₀ x else 0 at hVp
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hVp
          exact lt_irrefl 0 hVp
        have hdiv : V y / (ε * W₀.prob x y) = (V y / W₀.prob x y) / ε := by
          field_simp [hε0.ne', hWp.ne']
        rw [hdiv, Real.log_div (div_pos hVp hWp).ne' hε0.ne']
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, V.sum_eq_one, one_mul]
    rfl
  change divCost W U Q = divCost W₀ (mergeInput U) Q₀ + (-Real.log ε) * copyFrac U
  unfold divCost
  rw [Fintype.sum_sum_type]
  simp_rw [hkl_inl, hkl_inr, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hmerge : (∑ x : X, U (Sum.inl x) * klDivFun (tiltedKernel W₀ Q₀ x) (W₀.prob x)) +
      (∑ x : X, U (Sum.inr x) * klDivFun (tiltedKernel W₀ Q₀ x) (W₀.prob x)) =
      ∑ x : X, mergeInput U x * klDivFun (tiltedKernel W₀ Q₀ x) (W₀.prob x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by rw [mergeInput_apply]; ring
  unfold copyFrac
  linarith

/-- Minimum tilted divergence decomposition: `D_*(U) = D_*^0(mergeInput U) + (-log ε) * copyFrac U`. -/
lemma commonCopyDMC_D_star (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (U : Simplex (X ⊕ X)) :
    D_star (commonCopyDMC W₀ ε hε0 hε1) U =
      D_star W₀ (mergeInput U) + (-Real.log ε) * copyFrac U := by
  let W := commonCopyDMC W₀ ε hε0 hε1
  apply le_antisymm
  · obtain ⟨Q₀, hQ₀⟩ := optOutputDists_nonempty W₀
    have hle : ∀ Q₀ ∈ optOutputDists W₀,
        D_star W U ≤ divCost W₀ (mergeInput U) Q₀ + (-Real.log ε) * copyFrac U := by
      intro Q₀ hQ₀
      have hlift : liftOutput Q₀ ∈ optOutputDists W := liftOutput_mem_optOutputDists W₀ hε0 hε1 hQ₀
      have h1 := D_star_le_divCost W U hlift
      rw [commonCopyDMC_divCost_decomp W₀ hε0 hε1 U hlift] at h1
      have hres : restrictOptOutput W₀ hε0 hε1 hlift = Q₀ := by ext y; rfl
      rwa [hres] at h1
    have h2 : D_star W U - (-Real.log ε) * copyFrac U ≤ D_star W₀ (mergeInput U) :=
      le_D_star W₀ (mergeInput U) fun Q₀ hQ₀ => by linarith [hle Q₀ hQ₀]
    linarith
  · apply le_D_star W U
    intro Q hQ
    rw [commonCopyDMC_divCost_decomp W₀ hε0 hε1 U hQ]
    have h1 := D_star_le_divCost W₀ (mergeInput U) (restrictOptOutput_mem W₀ hε0 hε1 hQ)
    linarith

/-- `B_Y (commonCopyDMC W₀ ε) = B_Y W₀ + (-Real.log ε) * (1 / kappa W₀)` (`DY` §2). -/
theorem commonCopyDMC_B_Y (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    B_Y (commonCopyDMC W₀ ε hε0 hε1) = B_Y W₀ + (-Real.log ε) * (1 / kappa W₀) := by
  let W := commonCopyDMC W₀ ε hε0 hε1
  have hD_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  have hq_nn : 0 ≤ 1 / kappa W₀ := div_nonneg zero_le_one (kappa_pos W₀).le
  have hq_le1 : 1 / kappa W₀ ≤ 1 := div_le_one_of_le₀ (one_le_kappa W₀) (kappa_pos W₀).le
  apply le_antisymm
  · obtain ⟨U, _, hU, _, hminQ, _⟩ := B_Y_saddle W
    obtain ⟨hm, hc⟩ := (mem_optInputDists_commonCopyDMC_iff W₀ hε0 hε1 U).mp hU
    obtain ⟨_, Q₀, _, hQ₀, _, hmaxU₀⟩ := B_Y_saddle W₀
    have hlift : liftOutput Q₀ ∈ optOutputDists W := liftOutput_mem_optOutputDists W₀ hε0 hε1 hQ₀
    have h1 := hminQ (liftOutput Q₀) hlift
    rw [commonCopyDMC_divCost_decomp W₀ hε0 hε1 U hlift] at h1
    have hres : restrictOptOutput W₀ hε0 hε1 hlift = Q₀ := by ext y; rfl
    rw [hres] at h1
    have h2 := hmaxU₀ (mergeInput U) hm
    have h3 : (-Real.log ε) * copyFrac U ≤ (-Real.log ε) * (1 / kappa W₀) :=
      mul_le_mul_of_nonneg_left hc hD_pos.le
    linarith
  · obtain ⟨π₀, _, hπ₀, _, hminQ₀, _⟩ := B_Y_saddle W₀
    let U := splitInput π₀ (1 / kappa W₀) hq_nn hq_le1
    have hU : U ∈ optInputDists W := by
      rw [mem_optInputDists_commonCopyDMC_iff W₀ hε0 hε1]
      simp [U, hπ₀]
    obtain ⟨_, Q, _, hQ, _, hmaxU⟩ := B_Y_saddle W
    have h1 := hmaxU U hU
    rw [commonCopyDMC_divCost_decomp W₀ hε0 hε1 U hQ] at h1
    simp only [U, mergeInput_splitInput, copyFrac_splitInput] at h1
    have h2 := hminQ₀ (restrictOptOutput W₀ hε0 hε1 hQ) (restrictOptOutput_mem W₀ hε0 hε1 hQ)
    linarith

/-- `B_star (commonCopyDMC W₀ ε) = B_Y W₀ + (-Real.log ε)` under full active base outputs (`DY` §2). -/
theorem commonCopyDMC_B_star (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀) :
    B_star (commonCopyDMC W₀ ε hε0 hε1) = B_Y W₀ + (-Real.log ε) := by
  let W := commonCopyDMC W₀ ε hε0 hε1
  have hD_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  apply le_antisymm
  · obtain ⟨U, _, hU, _, hminQ, _⟩ := B_star_saddle W
    have hm : mergeInput U ∈ optInputDists W₀ :=
      (mem_coreBalancedInputs_commonCopyDMC_iff W₀ hε0 hε1 hfull U).mp hU
    obtain ⟨_, Q₀, _, hQ₀, _, hmaxU₀⟩ := B_Y_saddle W₀
    have hlift : liftOutput Q₀ ∈ optOutputDists W := liftOutput_mem_optOutputDists W₀ hε0 hε1 hQ₀
    have h1 := hminQ (liftOutput Q₀) hlift
    rw [commonCopyDMC_divCost_decomp W₀ hε0 hε1 U hlift] at h1
    have hres : restrictOptOutput W₀ hε0 hε1 hlift = Q₀ := by ext y; rfl
    rw [hres] at h1
    have h2 := hmaxU₀ (mergeInput U) hm
    have h3 : (-Real.log ε) * copyFrac U ≤ (-Real.log ε) * 1 :=
      mul_le_mul_of_nonneg_left (copyFrac_le_one U) hD_pos.le
    linarith
  · obtain ⟨π₀, _, hπ₀, _, hminQ₀, _⟩ := B_Y_saddle W₀
    let U := splitInput π₀ 1 zero_le_one le_rfl
    have hU : U ∈ coreBalancedInputs W := by
      rw [mem_coreBalancedInputs_commonCopyDMC_iff W₀ hε0 hε1 hfull]
      simp [U, hπ₀]
    obtain ⟨_, Q, _, hQ, _, hmaxU⟩ := B_star_saddle W
    have h1 := hmaxU U hU
    rw [commonCopyDMC_divCost_decomp W₀ hε0 hε1 U hQ] at h1
    simp only [U, mergeInput_splitInput, copyFrac_splitInput, mul_one] at h1
    have h2 := hminQ₀ (restrictOptOutput W₀ hε0 hε1 hQ) (restrictOptOutput_mem W₀ hε0 hε1 hQ)
    linarith

/-- Normalized sphere-packing parameter `t = (E_sp(W, R₀) - C_b) / D` (`DY` §1). -/
noncomputable def normSpParam (W₀ : DMC X Y) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : ℝ :=
  (spherePackingReal (commonCopyDMC W₀ ε hε0 hε1) (R0 (commonCopyDMC W₀ ε hε0 hε1)) - B_Y W₀) /
    (-Real.log ε)

/-- Normalized critical exponent `(E_W(R₀) - C_b) / D` (`DY` §1). -/
noncomputable def normCritExp (W₀ : DMC X Y) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : ℝ :=
  (criticalExp (commonCopyDMC W₀ ε hε0 hε1) - B_Y W₀) / (-Real.log ε)

lemma one_div_kappa_le_normSpParam (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 / kappa W₀ ≤ normSpParam W₀ ε hε0 hε1 := by
  have hD_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  unfold normSpParam
  rw [le_div_iff₀ hD_pos]
  have h := B_Y_le_spherePackingReal (commonCopyDMC W₀ ε hε0 hε1)
  rw [commonCopyDMC_B_Y W₀ hε0 hε1] at h
  linarith

lemma spherePackingReal_eq_B_Y_add_mul_normSpParam (W₀ : DMC X Y) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    spherePackingReal (commonCopyDMC W₀ ε hε0 hε1) (R0 (commonCopyDMC W₀ ε hε0 hε1)) =
      B_Y W₀ + (-Real.log ε) * normSpParam W₀ ε hε0 hε1 := by
  have hD_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  unfold normSpParam
  rw [mul_div_cancel₀ _ hD_pos.ne']
  ring

lemma criticalExp_eq_B_Y_add_mul_normCritExp (W₀ : DMC X Y) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    criticalExp (commonCopyDMC W₀ ε hε0 hε1) =
      B_Y W₀ + (-Real.log ε) * normCritExp W₀ ε hε0 hε1 := by
  have hD_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  unfold normCritExp
  rw [mul_div_cancel₀ _ hD_pos.ne']
  ring

/-- Saturation when `t ≥ 1`: `criticalExp W = spherePackingReal W (R0 W)` (`DY` §1). -/
theorem commonCopyDMC_criticalExp_eq_sp_of_ge_one (W₀ : DMC X Y) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    (ht : 1 ≤ normSpParam W₀ ε hε0 hε1) :
    criticalExp (commonCopyDMC W₀ ε hε0 hε1) =
      spherePackingReal (commonCopyDMC W₀ ε hε0 hε1) (R0 (commonCopyDMC W₀ ε hε0 hε1)) := by
  let W := commonCopyDMC W₀ ε hε0 hε1
  have hD_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  have hrW : 2 ≤ disjointSupportCount W := by rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1]
  have hκW : (disjointSupportCount W : ℝ) < kappa W := by
    rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1, commonCopyDMC_kappa W₀ hε0 hε1]
  obtain ⟨_, hlb, hub⟩ := criticalExp_bounds W hrW hκW
  have hBstar_le : B_star W ≤ spherePackingReal W (R0 W) := by
    rw [commonCopyDMC_B_star W₀ hε0 hε1 hfull, spherePackingReal_eq_B_Y_add_mul_normSpParam W₀ hε0 hε1]
    nlinarith
  exact RateChecks.Boundary.critical_closure hlb hub hBstar_le

/-- Normalized bounds when `t ≤ 1`: `t ≤ normCritExp ≤ 1` (`DY` (1)). -/
theorem commonCopyDMC_normCritExp_bounds (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    (ht : normSpParam W₀ ε hε0 hε1 ≤ 1) :
    normSpParam W₀ ε hε0 hε1 ≤ normCritExp W₀ ε hε0 hε1 ∧
      normCritExp W₀ ε hε0 hε1 ≤ 1 := by
  let W := commonCopyDMC W₀ ε hε0 hε1
  have hD_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  have hrW : 2 ≤ disjointSupportCount W := by rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1]
  have hκW : (disjointSupportCount W : ℝ) < kappa W := by
    rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1, commonCopyDMC_kappa W₀ hε0 hε1]
  obtain ⟨_, hlb, hub⟩ := criticalExp_bounds W hrW hκW
  rw [commonCopyDMC_B_star W₀ hε0 hε1 hfull] at hub
  have hsp_eq := spherePackingReal_eq_B_Y_add_mul_normSpParam W₀ hε0 hε1
  have hcr_eq := criticalExp_eq_B_Y_add_mul_normCritExp W₀ hε0 hε1
  have hmax : max (spherePackingReal W (R0 W)) (B_Y W₀ + (-Real.log ε)) = B_Y W₀ + (-Real.log ε) :=
    max_eq_right (by nlinarith)
  rw [hmax] at hub
  constructor
  · nlinarith
  · nlinarith

end SupportAndCost

/-! ### 3. Real-Fraction Planning Tree (`RealTreeOK`) & Bilateral `DQ` Bridge (`DY` §3) -/

section RealTree

/-- Total mass of a finite list of `(mass, progress)` parcels. -/
def parcelMass (L : List (ℝ × ℝ)) : ℝ :=
  (L.map Prod.fst).sum

lemma parcelMass_nil : parcelMass [] = 0 := rfl

lemma parcelMass_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    parcelMass (p :: L) = p.1 + parcelMass L := rfl

lemma parcelMass_append (L₁ L₂ : List (ℝ × ℝ)) :
    parcelMass (L₁ ++ L₂) = parcelMass L₁ + parcelMass L₂ := by
  simp [parcelMass]

lemma parcelMass_nonneg {L : List (ℝ × ℝ)} (h : ∀ p ∈ L, 0 ≤ p.1) : 0 ≤ parcelMass L := by
  induction L with
  | nil => exact le_rfl
  | cons p t ih =>
    rw [parcelMass_cons]
    exact add_nonneg (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem p hq))

/-- Exit predicate for the real-fraction planning tree at depth `j` of `H`:
    parcel `(s, x)` remains active iff `x + (1 - j / H) * t < b`. -/
def isActiveParcel (H : ℕ) (t b : ℝ) (j : ℕ) (p : ℝ × ℝ) : Prop :=
  p.2 + (1 - (j : ℝ) / (H : ℝ)) * t < b

/-- Active parcels remaining after applying the exit test at depth `j`. -/
noncomputable def activeParcels (H : ℕ) (t b : ℝ) (j : ℕ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) := by
  classical
  exact L.filter (fun p => decide (isActiveParcel H t b j p))

lemma activeParcels_nil (H : ℕ) (t b : ℝ) (j : ℕ) : activeParcels H t b j [] = [] := by
  classical
  simp [activeParcels]

lemma mem_activeParcels_iff (H : ℕ) (t b : ℝ) (j : ℕ) (L : List (ℝ × ℝ)) (p : ℝ × ℝ) :
    p ∈ activeParcels H t b j L ↔ p ∈ L ∧ isActiveParcel H t b j p := by
  classical
  unfold activeParcels
  simp only [List.mem_filter, decide_eq_true_eq]

lemma activeParcels_cons_pos {H : ℕ} {t b : ℝ} {j : ℕ} {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (h : isActiveParcel H t b j p) :
    activeParcels H t b j (p :: L) = p :: activeParcels H t b j L := by
  classical
  unfold activeParcels
  simp [h]

lemma activeParcels_cons_neg {H : ℕ} {t b : ℝ} {j : ℕ} {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (h : ¬ isActiveParcel H t b j p) :
    activeParcels H t b j (p :: L) = activeParcels H t b j L := by
  classical
  unfold activeParcels
  simp [h]

lemma parcelMass_activeParcels_le (H : ℕ) (t b : ℝ) (j : ℕ) {L : List (ℝ × ℝ)}
    (hnn : ∀ p ∈ L, 0 ≤ p.1) :
    parcelMass (activeParcels H t b j L) ≤ parcelMass L := by
  induction L with
  | nil => simp [activeParcels_nil]
  | cons p rest ih =>
    have hp : 0 ≤ p.1 := hnn p List.mem_cons_self
    have hrest : ∀ q ∈ rest, 0 ≤ q.1 := fun q hq => hnn q (List.mem_cons_of_mem p hq)
    by_cases hact : isActiveParcel H t b j p
    · rw [activeParcels_cons_pos hact, parcelMass_cons, parcelMass_cons]
      linarith [ih hrest]
    · rw [activeParcels_cons_neg hact, parcelMass_cons]
      linarith [ih hrest]

/-- Valid finite split of a parcel of mass `s` into sub-parcels `(w, p)` with `w ≥ 0`, `p ∈ [0, 1]`,
    and `∑ w = s`. -/
def ValidParcelSplit (s : ℝ) (parts : List (ℝ × ℝ)) : Prop :=
  (∀ wp ∈ parts, 0 ≤ wp.1 ∧ 0 ≤ wp.2 ∧ wp.2 ≤ 1) ∧ (parts.map Prod.fst).sum = s

/-- Ordinary child parcel list produced by splitting `act` according to `splits`. -/
noncomputable def ordStepParcels (H : ℕ) (act : List (ℝ × ℝ)) (splits : List (List (ℝ × ℝ))) : List (ℝ × ℝ) :=
  (act.zip splits).flatMap fun ⟨p, parts⟩ =>
    parts.map fun wp => (wp.1, p.2 + wp.2 / (H : ℝ))

/-- Jump child parcel list produced by splitting `act` according to `splits`. -/
noncomputable def jumpStepParcels (κ : ℝ) (act : List (ℝ × ℝ)) (splits : List (List (ℝ × ℝ))) : List (ℝ × ℝ) :=
  (act.zip splits).flatMap fun ⟨p, parts⟩ =>
    parts.map fun wp => (κ * wp.2 * wp.1, p.2)

lemma ordStepParcels_nonneg {H : ℕ} {act : List (ℝ × ℝ)} {splits : List (List (ℝ × ℝ))}
    (h : List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) act splits) :
    ∀ q ∈ ordStepParcels H act splits, 0 ≤ q.1 := by
  induction h with
  | nil => intro q hq; simp [ordStepParcels] at hq
  | @cons p parts act' splits' hhead htail ih =>
    intro q hq
    simp only [ordStepParcels, List.zip_cons_cons, List.flatMap_cons, List.mem_append,
      List.mem_map] at hq
    rcases hq with ⟨wp, hwp, rfl⟩ | hmem
    · exact (hhead.1 wp hwp).1
    · exact ih q hmem

lemma jumpStepParcels_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {act : List (ℝ × ℝ)} {splits : List (List (ℝ × ℝ))}
    (h : List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) act splits) :
    ∀ q ∈ jumpStepParcels κ act splits, 0 ≤ q.1 := by
  induction h with
  | nil => intro q hq; simp [jumpStepParcels] at hq
  | @cons p parts act' splits' hhead htail ih =>
    intro q hq
    simp only [jumpStepParcels, List.zip_cons_cons, List.flatMap_cons, List.mem_append,
      List.mem_map] at hq
    rcases hq with ⟨wp, hwp, rfl⟩ | hmem
    · obtain ⟨hw, hp0, _⟩ := hhead.1 wp hwp
      exact mul_nonneg (mul_nonneg hκ hp0) hw
    · exact ih q hmem

lemma parcelMass_ordStepParcels {H : ℕ} {act : List (ℝ × ℝ)} {splits : List (List (ℝ × ℝ))}
    (h : List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) act splits) :
    parcelMass (ordStepParcels H act splits) = parcelMass act := by
  induction h with
  | nil => simp [ordStepParcels, parcelMass]
  | @cons p parts act' splits' hhead htail ih =>
    simp only [ordStepParcels, List.zip_cons_cons, List.flatMap_cons, parcelMass_append,
      parcelMass_cons]
    have h1 : parcelMass (parts.map fun wp => (wp.1, p.2 + wp.2 / (H : ℝ))) = p.1 := by
      unfold parcelMass
      rw [List.map_map]
      exact hhead.2
    rw [h1]
    exact congr_arg (p.1 + ·) ih

/-- **Real-fraction planning tree feasibility (`DY` §3 & `DW` §4)** with depth-dependent mass cap
    `S_cap : ℕ → ℝ`. Parameterized by remaining steps `rem` (current depth `j = H - rem`), jump
    count `l`, and incoming parcel list `L`. -/
def RealTreeOK (κ a_plus t b : ℝ) (H J : ℕ) (S_cap : ℕ → ℝ) :
    (rem : ℕ) → (l : ℕ) → List (ℝ × ℝ) → Prop
  | 0, l, L =>
      let act := activeParcels H t b H L
      parcelMass act ≤ S_cap H ∧ (l < J → parcelMass act ≤ a_plus)
  | rem + 1, l, L =>
      let j := H - (rem + 1)
      let act := activeParcels H t b j L
      parcelMass act ≤ S_cap j ∧
      (l < J →
        ∃ splits : List (List (ℝ × ℝ)),
          List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) act splits ∧
          RealTreeOK κ a_plus t b H J S_cap rem l (ordStepParcels H act splits) ∧
          RealTreeOK κ a_plus t b H J S_cap rem (l + 1) (jumpStepParcels κ act splits))

/-- Domination relation on parcel lists: `L₂` is obtained from `L₁` by dropping nonnegative-mass
    parcels, reducing parcel masses (keeping them `≥ 0`), increasing parcel progresses, and/or
    inserting zero-mass parcels. -/
inductive ListDom : List (ℝ × ℝ) → List (ℝ × ℝ) → Prop
  | nil : ListDom [] []
  | drop {L₂ L₁ : List (ℝ × ℝ)} {p₁ : ℝ × ℝ} (hp₁ : 0 ≤ p₁.1) (h : ListDom L₂ L₁) :
      ListDom L₂ (p₁ :: L₁)
  | zero {L₂ L₁ : List (ℝ × ℝ)} {x : ℝ} (h : ListDom L₂ L₁) :
      ListDom ((0, x) :: L₂) L₁
  | cons {L₂ L₁ : List (ℝ × ℝ)} {p₂ p₁ : ℝ × ℝ}
      (h0 : 0 ≤ p₂.1) (hs : p₂.1 ≤ p₁.1) (hx : p₁.2 ≤ p₂.2) (h : ListDom L₂ L₁) :
      ListDom (p₂ :: L₂) (p₁ :: L₁)

lemma ListDom.nil_left {L : List (ℝ × ℝ)} (h : ∀ p ∈ L, 0 ≤ p.1) : ListDom [] L := by
  induction L with
  | nil => exact .nil
  | cons p t ih =>
    exact .drop (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem p hq))

lemma ListDom.refl {L : List (ℝ × ℝ)} (h : ∀ p ∈ L, 0 ≤ p.1) : ListDom L L := by
  induction L with
  | nil => exact .nil
  | cons p t ih =>
    exact .cons (h p List.mem_cons_self) le_rfl le_rfl
      (ih fun q hq => h q (List.mem_cons_of_mem p hq))

lemma ListDom.append {L₂ L₁ M₂ M₁ : List (ℝ × ℝ)}
    (hL : ListDom L₂ L₁) (hM : ListDom M₂ M₁) : ListDom (L₂ ++ M₂) (L₁ ++ M₁) := by
  induction hL with
  | nil => simpa using hM
  | drop hp₁ _ ih => exact .drop hp₁ ih
  | zero _ ih => exact .zero ih
  | cons h0 hs hx _ ih => exact .cons h0 hs hx ih

lemma ListDom.parcelMass_le {L₂ L₁ : List (ℝ × ℝ)} (h : ListDom L₂ L₁) :
    parcelMass L₂ ≤ parcelMass L₁ := by
  induction h with
  | nil => exact le_rfl
  | drop hp₁ _ ih => rw [parcelMass_cons]; linarith
  | zero _ ih => rw [parcelMass_cons]; linarith
  | cons _ hs _ _ ih => rw [parcelMass_cons, parcelMass_cons]; linarith

lemma ListDom.activeParcels {H : ℕ} {t₁ b₁ t₂ b₂ : ℝ} {j : ℕ}
    (hact : ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ →
      isActiveParcel H t₂ b₂ j (0, x₂) → isActiveParcel H t₁ b₁ j (0, x₁))
    {L₂ L₁ : List (ℝ × ℝ)} (h : ListDom L₂ L₁) :
    ListDom (activeParcels H t₂ b₂ j L₂) (activeParcels H t₁ b₁ j L₁) := by
  induction h with
  | nil => simp [activeParcels_nil]; exact .nil
  | @drop L₂' L₁' p₁ hp₁ _ ih =>
    by_cases h1 : isActiveParcel H t₁ b₁ j p₁
    · rw [activeParcels_cons_pos h1]
      exact .drop hp₁ ih
    · rw [activeParcels_cons_neg h1]
      exact ih
  | @zero L₂' L₁' x _ ih =>
    by_cases h2 : isActiveParcel H t₂ b₂ j (0, x)
    · rw [activeParcels_cons_pos h2]
      exact .zero ih
    · rw [activeParcels_cons_neg h2]
      exact ih
  | @cons L₂' L₁' p₂ p₁ h0 hs hx _ ih =>
    by_cases h2 : isActiveParcel H t₂ b₂ j p₂
    · have h1 : isActiveParcel H t₁ b₁ j p₁ := hact p₁.2 p₂.2 hx h2
      rw [activeParcels_cons_pos h2, activeParcels_cons_pos h1]
      exact .cons h0 hs hx ih
    · rw [activeParcels_cons_neg h2]
      by_cases h1 : isActiveParcel H t₁ b₁ j p₁
      · rw [activeParcels_cons_pos h1]
        exact .drop (h0.trans hs) ih
      · rw [activeParcels_cons_neg h1]
        exact ih

private lemma ListDom.scale_splits {κ : ℝ} (hκ : 0 ≤ κ) {H : ℕ}
    {act₂ act₁ : List (ℝ × ℝ)} (hdom : ListDom act₂ act₁)
    {splits₁ : List (List (ℝ × ℝ))}
    (hval₁ : List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) act₁ splits₁) :
    ∃ splits₂ : List (List (ℝ × ℝ)),
      List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) act₂ splits₂ ∧
      ListDom (ordStepParcels H act₂ splits₂) (ordStepParcels H act₁ splits₁) ∧
      ListDom (jumpStepParcels κ act₂ splits₂) (jumpStepParcels κ act₁ splits₁) := by
  induction hdom generalizing splits₁ with
  | nil =>
    cases hval₁ with
    | nil => exact ⟨[], .nil, .nil, .nil⟩
  | @drop L₂' L₁' p₁ hp₁ _ ih =>
    cases hval₁ with
    | @cons _ parts₁ _ splits₁' hhead htail =>
      obtain ⟨splits₂, hval₂, hord, hjump⟩ := ih htail
      refine ⟨splits₂, hval₂, ?_, ?_⟩
      · conv_rhs => unfold ordStepParcels
        rw [List.zip_cons_cons, List.flatMap_cons]
        have hnn : ∀ q ∈ parts₁.map (fun wp => (wp.1, p₁.2 + wp.2 / (H : ℝ))), 0 ≤ q.1 := by
          intro q hq
          rw [List.mem_map] at hq
          obtain ⟨wp, hwp, rfl⟩ := hq
          exact (hhead.1 wp hwp).1
        have h1 := (ListDom.nil_left hnn).append hord
        simpa only [List.nil_append, ordStepParcels] using h1
      · conv_rhs => unfold jumpStepParcels
        rw [List.zip_cons_cons, List.flatMap_cons]
        have hnn : ∀ q ∈ parts₁.map (fun wp => (κ * wp.2 * wp.1, p₁.2)), 0 ≤ q.1 := by
          intro q hq
          rw [List.mem_map] at hq
          obtain ⟨wp, hwp, rfl⟩ := hq
          obtain ⟨hw, hp0, _⟩ := hhead.1 wp hwp
          exact mul_nonneg (mul_nonneg hκ hp0) hw
        have h1 := (ListDom.nil_left hnn).append hjump
        simpa only [List.nil_append, jumpStepParcels] using h1
  | @zero L₂' L₁' x _ ih =>
    obtain ⟨splits₂, hval₂, hord, hjump⟩ := ih hval₁
    have hnil : ValidParcelSplit (0 : ℝ) [] := ⟨fun _ h => by simp at h, by simp⟩
    refine ⟨[] :: splits₂, .cons hnil hval₂, ?_, ?_⟩
    · simpa [ordStepParcels] using hord
    · simpa [jumpStepParcels] using hjump
  | @cons L₂' L₁' p₂ p₁ h0 hs hx _ ih =>
    cases hval₁ with
    | @cons _ parts₁ _ splits₁' hhead htail =>
      obtain ⟨splits₂, hval₂, hord, hjump⟩ := ih htail
      let ρ : ℝ := if p₁.1 = 0 then 0 else p₂.1 / p₁.1
      have hρ0 : 0 ≤ ρ := by
        dsimp only [ρ]
        split_ifs with hz
        · exact le_rfl
        · exact div_nonneg h0 (h0.trans hs)
      have hρ1 : ρ ≤ 1 := by
        dsimp only [ρ]
        split_ifs with hz
        · exact zero_le_one
        · have hp1_pos : 0 < p₁.1 := lt_of_le_of_ne (h0.trans hs) (Ne.symm hz)
          exact (div_le_one hp1_pos).mpr hs
      let parts₂ : List (ℝ × ℝ) := parts₁.map (fun wp => (ρ * wp.1, wp.2))
      have hhead₂ : ValidParcelSplit p₂.1 parts₂ := by
        constructor
        · intro wp hwp
          rw [List.mem_map] at hwp
          obtain ⟨wp₁, hwp₁, rfl⟩ := hwp
          obtain ⟨hw, hp0, hp1⟩ := hhead.1 wp₁ hwp₁
          exact ⟨mul_nonneg hρ0 hw, hp0, hp1⟩
        · have hsum_map : ∀ l : List (ℝ × ℝ),
              ((l.map fun wp => (ρ * wp.1, wp.2)).map Prod.fst).sum = ρ * (l.map Prod.fst).sum := by
            intro l
            induction l with
            | nil => simp
            | cons a t iht => simp only [List.map_cons, List.sum_cons, mul_add, iht]
          rw [hsum_map parts₁, hhead.2]
          dsimp only [ρ]
          split_ifs with hz
          · have hp2 : p₂.1 = 0 := le_antisymm (hs.trans (le_of_eq hz)) h0
            simp [hp2]
          · exact div_mul_cancel₀ p₂.1 hz
      have hord_head : ListDom
          (parts₂.map fun wp => (wp.1, p₂.2 + wp.2 / (H : ℝ)))
          (parts₁.map fun wp => (wp.1, p₁.2 + wp.2 / (H : ℝ))) := by
        dsimp only [parts₂]
        have h1 : ∀ l : List (ℝ × ℝ), (∀ wp ∈ l, 0 ≤ wp.1) →
            ListDom ((l.map fun wp => (ρ * wp.1, wp.2)).map fun wp => (wp.1, p₂.2 + wp.2 / (H : ℝ)))
              (l.map fun wp => (wp.1, p₁.2 + wp.2 / (H : ℝ))) := by
          intro l hl
          induction l with
          | nil => exact .nil
          | cons a t iht =>
            have ha : 0 ≤ a.1 := hl a List.mem_cons_self
            exact .cons (mul_nonneg hρ0 ha) (by nlinarith) (by linarith)
              (iht fun q hq => hl q (List.mem_cons_of_mem a hq))
        exact h1 parts₁ fun wp hwp => (hhead.1 wp hwp).1
      have hjump_head : ListDom
          (parts₂.map fun wp => (κ * wp.2 * wp.1, p₂.2))
          (parts₁.map fun wp => (κ * wp.2 * wp.1, p₁.2)) := by
        dsimp only [parts₂]
        have h1 : ∀ l : List (ℝ × ℝ), (∀ wp ∈ l, 0 ≤ wp.1 ∧ 0 ≤ wp.2) →
            ListDom ((l.map fun wp => (ρ * wp.1, wp.2)).map fun wp => (κ * wp.2 * wp.1, p₂.2))
              (l.map fun wp => (κ * wp.2 * wp.1, p₁.2)) := by
          intro l hl
          induction l with
          | nil => exact .nil
          | cons a t iht =>
            obtain ⟨ha1, ha2⟩ := hl a List.mem_cons_self
            have hka : 0 ≤ κ * a.2 * a.1 := mul_nonneg (mul_nonneg hκ ha2) ha1
            exact .cons (by nlinarith) (by nlinarith) hx
              (iht fun q hq => hl q (List.mem_cons_of_mem a hq))
        exact h1 parts₁ fun wp hwp => ⟨(hhead.1 wp hwp).1, (hhead.1 wp hwp).2.1⟩
      refine ⟨parts₂ :: splits₂, .cons hhead₂ hval₂, ?_, ?_⟩
      · simp only [ordStepParcels, List.zip_cons_cons, List.flatMap_cons]
        exact hord_head.append hord
      · simp only [jumpStepParcels, List.zip_cons_cons, List.flatMap_cons]
        exact hjump_head.append hjump

/-- Master monotonicity / domination theorem for `RealTreeOK`. -/
theorem RealTreeOK_mono {κ a₁ a₂ t₁ b₁ t₂ b₂ : ℝ} {H J : ℕ} {S₁ S₂ : ℕ → ℝ}
    (hκ : 0 ≤ κ) (ha : a₁ ≤ a₂) (hS : ∀ j ≤ H, S₁ j ≤ S₂ j)
    (hact : ∀ j ≤ H, ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ →
      isActiveParcel H t₂ b₂ j (0, x₂) → isActiveParcel H t₁ b₁ j (0, x₁)) :
    ∀ {rem l : ℕ} {L₂ L₁ : List (ℝ × ℝ)},
      rem ≤ H → ListDom L₂ L₁ →
      RealTreeOK κ a₁ t₁ b₁ H J S₁ rem l L₁ →
      RealTreeOK κ a₂ t₂ b₂ H J S₂ rem l L₂
  | 0, l, L₂, L₁, _, hdom, hok => by
    have hactDom : ListDom (activeParcels H t₂ b₂ H L₂) (activeParcels H t₁ b₁ H L₁) :=
      hdom.activeParcels (hact H le_rfl)
    have hmass := hactDom.parcelMass_le
    exact ⟨hmass.trans (hok.1.trans (hS H le_rfl)), fun hl => (hmass.trans (hok.2 hl)).trans ha⟩
  | rem + 1, l, L₂, L₁, hrem, hdom, hok => by
    have hj_le : H - (rem + 1) ≤ H := Nat.sub_le H (rem + 1)
    have hactDom : ListDom (activeParcels H t₂ b₂ (H - (rem + 1)) L₂)
        (activeParcels H t₁ b₁ (H - (rem + 1)) L₁) :=
      hdom.activeParcels (hact (H - (rem + 1)) hj_le)
    have hmass := hactDom.parcelMass_le
    refine ⟨hmass.trans (hok.1.trans (hS _ hj_le)), fun hl => ?_⟩
    obtain ⟨splits₁, hval₁, hord₁, hjump₁⟩ := hok.2 hl
    obtain ⟨splits₂, hval₂, hordDom, hjumpDom⟩ := hactDom.scale_splits hκ hval₁
    exact ⟨splits₂, hval₂,
      RealTreeOK_mono hκ ha hS hact (Nat.le_of_succ_le hrem) hordDom hord₁,
      RealTreeOK_mono hκ ha hS hact (Nat.le_of_succ_le hrem) hjumpDom hjump₁⟩

lemma RealTreeOK_nil {κ a_plus t b : ℝ} {H J : ℕ} {S_cap : ℕ → ℝ}
    (ha : 0 ≤ a_plus) (hS : ∀ j ≤ H, 0 ≤ S_cap j) :
    ∀ (rem l : ℕ), rem ≤ H → RealTreeOK κ a_plus t b H J S_cap rem l []
  | 0, _, _ => by
    simp only [RealTreeOK, activeParcels_nil, parcelMass_nil]
    exact ⟨hS H le_rfl, fun _ => ha⟩
  | rem + 1, l, hrem => by
    simp only [RealTreeOK, activeParcels_nil, parcelMass_nil]
    refine ⟨hS (H - (rem + 1)) (Nat.sub_le _ _), fun _ => ⟨[], .nil, ?_, ?_⟩⟩
    · simpa [ordStepParcels] using RealTreeOK_nil ha hS rem l (Nat.le_of_succ_le hrem)
    · simpa [jumpStepParcels] using RealTreeOK_nil ha hS rem (l + 1) (Nat.le_of_succ_le hrem)

lemma RealTreeOK_of_le_t {κ a_plus t b : ℝ} {H J : ℕ} {S_cap : ℕ → ℝ}
    (hH : 0 < H) (ha : 0 ≤ a_plus) (hS : ∀ j ≤ H, 0 ≤ S_cap j) (hbt : b ≤ t) :
    RealTreeOK κ a_plus t b H J S_cap H 0 [(1, 0)] := by
  cases H with
  | zero => omega
  | succ H' =>
    have hnot : ¬ isActiveParcel (H' + 1) t b ((H' + 1) - (H' + 1)) (1, 0) := by
      unfold isActiveParcel
      simp only [Nat.sub_self, Nat.cast_zero, zero_div, sub_zero, one_mul, zero_add, not_lt]
      exact hbt
    have hact_nil : activeParcels (H' + 1) t b ((H' + 1) - (H' + 1)) [(1, 0)] = [] := by
      rw [activeParcels_cons_neg hnot, activeParcels_nil]
    simp only [RealTreeOK, hact_nil, parcelMass_nil]
    refine ⟨hS _ (Nat.sub_le _ _), fun _ => ⟨[], .nil, ?_, ?_⟩⟩
    · simpa [ordStepParcels] using RealTreeOK_nil ha hS H' 0 (Nat.le_succ H')
    · simpa [jumpStepParcels] using RealTreeOK_nil ha hS H' 1 (Nat.le_succ H')

lemma RealTreeOK_mono_b {κ a_plus t b₁ b₂ : ℝ} {H J : ℕ} {S_cap : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hb : b₂ ≤ b₁)
    (h : RealTreeOK κ a_plus t b₁ H J S_cap H 0 [(1, 0)]) :
    RealTreeOK κ a_plus t b₂ H J S_cap H 0 [(1, 0)] :=
  RealTreeOK_mono hκ le_rfl (fun _ _ => le_rfl)
    (fun _ _ _ _ hx h2 => by unfold isActiveParcel at *; linarith)
    le_rfl (ListDom.refl fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; norm_num) h

lemma RealTreeOK_mono_t {κ a_plus t₁ t₂ b : ℝ} {H J : ℕ} {S_cap : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hH : 0 < H) (ht : t₁ ≤ t₂)
    (h : RealTreeOK κ a_plus t₁ b H J S_cap H 0 [(1, 0)]) :
    RealTreeOK κ a_plus t₂ b H J S_cap H 0 [(1, 0)] :=
  RealTreeOK_mono hκ le_rfl (fun _ _ => le_rfl)
    (fun j hj x₁ x₂ hx h2 => by
      unfold isActiveParcel at *
      have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
      have h1m : 0 ≤ 1 - (j : ℝ) / (H : ℝ) :=
        sub_nonneg.mpr ((div_le_one hHpos).mpr (Nat.cast_le.mpr hj))
      have hmul := mul_le_mul_of_nonneg_left ht h1m
      linarith)
    le_rfl (ListDom.refl fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; norm_num) h

lemma RealTreeOK_lipschitz_t {κ a_plus t₁ t₂ b : ℝ} {H J : ℕ} {S_cap : ℕ → ℝ}
    (hκ : 0 ≤ κ) (ht : t₁ ≤ t₂)
    (h : RealTreeOK κ a_plus t₂ b H J S_cap H 0 [(1, 0)]) :
    RealTreeOK κ a_plus t₁ (b - (t₂ - t₁)) H J S_cap H 0 [(1, 0)] :=
  RealTreeOK_mono hκ le_rfl (fun _ _ => le_rfl)
    (fun j _ x₁ x₂ hx h2 => by
      unfold isActiveParcel at *
      by_contra hnot
      push Not at hnot
      have hs0 : 0 ≤ (j : ℝ) / (H : ℝ) := div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg H)
      have hfc := RateChecks.Endpoint.floor_change hs0 ht hnot
      linarith)
    le_rfl (ListDom.refl fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; norm_num) h

/-- No target `b > 1` is feasible for `RealTreeOK` when `t ≤ 1`, `a_plus < 1`, and `1 ≤ J`. -/
lemma RealTreeOK_not_gt_one {κ a_plus t b : ℝ} {H J : ℕ} {S_cap : ℕ → ℝ}
    (hH : 0 < H) (hJ : 1 ≤ J) (ht : t ≤ 1) (ha : a_plus < 1) (hb : 1 < b) :
    ¬ RealTreeOK κ a_plus t b H J S_cap H 0 [(1, 0)] := by
  have haux : ∀ (rem : ℕ) (hrem : rem ≤ H) (L : List (ℝ × ℝ)),
      (∀ p ∈ L, 0 ≤ p.1 ∧ p.2 ≤ ((H - rem : ℕ) : ℝ) / (H : ℝ)) →
      1 ≤ parcelMass L →
      ¬ RealTreeOK κ a_plus t b H J S_cap rem 0 L := by
    intro rem
    induction rem with
    | zero =>
      intro _ L hL hmass hok
      have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
      have hall_act : activeParcels H t b H L = L := by
        have h1 : ∀ l : List (ℝ × ℝ), (∀ p ∈ l, p.2 ≤ ((H - 0 : ℕ) : ℝ) / (H : ℝ)) →
            activeParcels H t b H l = l := by
          intro l hl
          induction l with
          | nil => exact activeParcels_nil H t b H
          | cons p rest ih =>
            have hp : p.2 ≤ 1 := by
              have := hl p List.mem_cons_self
              simpa [div_self hHpos.ne'] using this
            have hact : isActiveParcel H t b H p := by
              unfold isActiveParcel
              rw [div_self hHpos.ne']
              linarith
            rw [activeParcels_cons_pos hact, ih fun q hq => hl q (List.mem_cons_of_mem p hq)]
        exact h1 L fun p hp => (hL p hp).2
      have hterm := hok.2 hJ
      rw [hall_act] at hterm
      linarith
    | succ rem ih =>
      intro hrem L hL hmass hok
      have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
      let j := H - (rem + 1)
      have hj_le : j ≤ H := Nat.sub_le H (rem + 1)
      have hall_act : activeParcels H t b j L = L := by
        have h1 : ∀ l : List (ℝ × ℝ), (∀ p ∈ l, p.2 ≤ (j : ℝ) / (H : ℝ)) →
            activeParcels H t b j l = l := by
          intro l hl
          induction l with
          | nil => exact activeParcels_nil H t b j
          | cons p rest ih' =>
            have hp := hl p List.mem_cons_self
            have h1m : 0 ≤ 1 - (j : ℝ) / (H : ℝ) :=
              sub_nonneg.mpr ((div_le_one hHpos).mpr (Nat.cast_le.mpr hj_le))
            have hact : isActiveParcel H t b j p := by
              unfold isActiveParcel
              have hmul := mul_le_mul_of_nonneg_left ht h1m
              linarith
            rw [activeParcels_cons_pos hact, ih' fun q hq => hl q (List.mem_cons_of_mem p hq)]
        exact h1 L fun p hp => (hL p hp).2
      obtain ⟨splits, hval, hord, _⟩ := hok.2 hJ
      rw [hall_act] at hval hord
      have hord_mass : 1 ≤ parcelMass (ordStepParcels H L splits) := by
        rw [parcelMass_ordStepParcels hval]
        exact hmass
      have hord_bd : ∀ q ∈ ordStepParcels H L splits,
          0 ≤ q.1 ∧ q.2 ≤ ((H - rem : ℕ) : ℝ) / (H : ℝ) := by
        have hstep : ∀ {act : List (ℝ × ℝ)} {sp : List (List (ℝ × ℝ))},
            List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) act sp →
            (∀ p ∈ act, p.2 ≤ (j : ℝ) / (H : ℝ)) →
            ∀ q ∈ ordStepParcels H act sp,
              0 ≤ q.1 ∧ q.2 ≤ ((H - rem : ℕ) : ℝ) / (H : ℝ) := by
          intro act sp hfv hact_bd
          induction hfv with
          | nil => intro q hq; simp [ordStepParcels] at hq
          | @cons p parts act' sp' hhead htail ih' =>
            intro q hq
            simp only [ordStepParcels, List.zip_cons_cons, List.flatMap_cons, List.mem_append,
              List.mem_map] at hq
            rcases hq with ⟨wp, hwp, rfl⟩ | hmem
            · obtain ⟨hw, _, hp1⟩ := hhead.1 wp hwp
              refine ⟨hw, ?_⟩
              have hp2 := hact_bd p List.mem_cons_self
              have hj1 : ((H - rem : ℕ) : ℝ) = (j : ℝ) + 1 := by
                dsimp only [j]
                have : H - rem = (H - (rem + 1)) + 1 := by omega
                rw [this]; push_cast; rfl
              rw [hj1, add_div]
              have hdiv : wp.2 / (H : ℝ) ≤ 1 / (H : ℝ) :=
                div_le_div_of_nonneg_right hp1 hHpos.le
              linarith
            · exact ih' (fun q' hq' => hact_bd q' (List.mem_cons_of_mem p hq')) q hmem
        exact hstep hval (fun p hp => (hL p hp).2)
      exact ih (Nat.le_of_succ_le hrem) (ordStepParcels H L splits) hord_bd hord_mass hord
  refine haux H le_rfl [(1, 0)] ?_ (by simp [parcelMass])
  intro p hp
  simp only [List.mem_singleton] at hp
  rw [hp]
  simp

/-- Real-fraction planning tree value `T(t) ∈ [0, 1]` (`DY` §3). -/
noncomputable def realTreeVal (κ a_plus t : ℝ) (H J : ℕ) (S : ℝ) : ℝ :=
  sSup { b : ℝ | 0 ≤ b ∧ b ≤ 1 ∧ RealTreeOK κ a_plus t b H J (fun _ => S) H 0 [(1, 0)] }

lemma realTreeVal_bounds {κ a_plus t S : ℝ} {H J : ℕ}
    (hH : 0 < H) (ha : 0 ≤ a_plus) (hS : 0 ≤ S) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ realTreeVal κ a_plus t H J S ∧ realTreeVal κ a_plus t H J S ≤ 1 := by
  let E : Set ℝ := { b : ℝ | 0 ≤ b ∧ b ≤ 1 ∧ RealTreeOK κ a_plus t b H J (fun _ => S) H 0 [(1, 0)] }
  have ht_mem : t ∈ E := ⟨ht0, ht1, RealTreeOK_of_le_t hH ha (fun _ _ => hS) le_rfl⟩
  have hbdd : BddAbove E := ⟨1, fun _ hb => hb.2.1⟩
  exact ⟨le_csSup hbdd ht_mem, csSup_le ⟨t, ht_mem⟩ fun _ hb => hb.2.1⟩

lemma le_realTreeVal_of_ok {κ a_plus t b S : ℝ} {H J : ℕ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hok : RealTreeOK κ a_plus t b H J (fun _ => S) H 0 [(1, 0)]) :
    b ≤ realTreeVal κ a_plus t H J S := by
  refine le_csSup ⟨1, fun _ h => h.2.1⟩ ⟨hb0, hb1, hok⟩

lemma realTreeVal_lipschitz {κ a_plus t₁ t₂ S : ℝ} {H J : ℕ}
    (hκ : 0 ≤ κ) (hH : 0 < H) (ha : 0 ≤ a_plus) (hS : 0 ≤ S)
    (ht10 : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht21 : t₂ ≤ 1) :
    0 ≤ realTreeVal κ a_plus t₂ H J S - realTreeVal κ a_plus t₁ H J S ∧
      realTreeVal κ a_plus t₂ H J S - realTreeVal κ a_plus t₁ H J S ≤ t₂ - t₁ := by
  let E₁ : Set ℝ := { b : ℝ | 0 ≤ b ∧ b ≤ 1 ∧ RealTreeOK κ a_plus t₁ b H J (fun _ => S) H 0 [(1, 0)] }
  let E₂ : Set ℝ := { b : ℝ | 0 ≤ b ∧ b ≤ 1 ∧ RealTreeOK κ a_plus t₂ b H J (fun _ => S) H 0 [(1, 0)] }
  have hE1_ne : E₁.Nonempty := ⟨t₁, ht10, ht12.trans ht21, RealTreeOK_of_le_t hH ha (fun _ _ => hS) le_rfl⟩
  have hE2_ne : E₂.Nonempty := ⟨t₂, ht10.trans ht12, ht21, RealTreeOK_of_le_t hH ha (fun _ _ => hS) le_rfl⟩
  have hbdd1 : BddAbove E₁ := ⟨1, fun _ hb => hb.2.1⟩
  have hbdd2 : BddAbove E₂ := ⟨1, fun _ hb => hb.2.1⟩
  have hmono : realTreeVal κ a_plus t₁ H J S ≤ realTreeVal κ a_plus t₂ H J S :=
    csSup_le_csSup hbdd2 hE1_ne fun b hb => ⟨hb.1, hb.2.1, RealTreeOK_mono_t hκ hH ht12 hb.2.2⟩
  have hlip : realTreeVal κ a_plus t₂ H J S ≤ realTreeVal κ a_plus t₁ H J S + (t₂ - t₁) := by
    apply csSup_le hE2_ne
    intro b hb
    by_cases hneg : b - (t₂ - t₁) ≤ 0
    · have ht1_le : t₁ ≤ realTreeVal κ a_plus t₁ H J S :=
        (realTreeVal_bounds hH ha hS ht10 (ht12.trans ht21)).1
      linarith
    · push Not at hneg
      have hmem1 : b - (t₂ - t₁) ∈ E₁ :=
        ⟨hneg.le, by linarith [hb.2.1], RealTreeOK_lipschitz_t hκ ht12 hb.2.2⟩
      have hle : b - (t₂ - t₁) ≤ realTreeVal κ a_plus t₁ H J S := le_csSup hbdd1 hmem1
      linarith
  exact ⟨by linarith, by linarith⟩

/-- Sufficient condition for saturation (`DY` §2): when `1 - 1 / κ ≤ a_plus`,
    `b = 1 - J / H` is feasible on the real-fraction planning tree for any `t ≥ 0` and `S ≥ 1`. -/
theorem RealTreeOK_high_alpha {κ a_plus t S : ℝ} {H J : ℕ}
    (hκ : 1 < κ) (hH : 0 < H) (hS : 1 ≤ S)
    (ha : 1 - 1 / κ ≤ a_plus) :
    RealTreeOK κ a_plus t (1 - (J : ℝ) / (H : ℝ)) H J (fun _ => S) H 0 [(1, 0)] := by
  have hκ_pos : 0 < κ := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hq_nn : 0 ≤ 1 / κ := div_nonneg zero_le_one hκ_pos.le
  have h1mq_nn : 0 ≤ 1 - 1 / κ := sub_nonneg.mpr ((div_le_one hκ_pos).mpr hκ.le)
  let b : ℝ := 1 - (J : ℝ) / (H : ℝ)
  have hRec : ∀ (rem : ℕ), rem ≤ H →
      (∀ (l : ℕ) (s x : ℝ), 0 ≤ s → s ≤ 1 →
        (((H - rem : ℕ) : ℝ) - (l : ℝ)) / (H : ℝ) ≤ x →
        RealTreeOK κ a_plus t b H J (fun _ => S) rem l [(s, x)]) ∧
      (∀ (l : ℕ) (s_st x_st s_run x_run : ℝ),
        0 ≤ s_st → s_st ≤ 1 - 1 / κ → 0 ≤ s_run → s_run ≤ 1 / κ →
        s_st + s_run ≤ 1 →
        (((H - rem : ℕ) : ℝ) - (l : ℝ)) / (H : ℝ) ≤ x_run →
        RealTreeOK κ a_plus t b H J (fun _ => S) rem l [(s_st, x_st), (s_run, x_run)]) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      constructor
      · intro l s x hs0 hs1 hx
        have hmass_le : parcelMass (activeParcels H t b H [(s, x)]) ≤ 1 := by
          exact (parcelMass_activeParcels_le H t b H (by simp [hs0])).trans (by simp [parcelMass, hs1])
        refine ⟨hmass_le.trans hS, fun hl => ?_⟩
        have hnot : ¬ isActiveParcel H t b H (s, x) := by
          unfold isActiveParcel
          rw [div_self hHpos.ne', sub_self, zero_mul, add_zero, not_lt]
          have hlR : (l : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hl.le
          have h1 : b ≤ ((H : ℝ) - (l : ℝ)) / (H : ℝ) := by
            dsimp only [b]
            rw [sub_div, div_self hHpos.ne']
            have : (l : ℝ) / (H : ℝ) ≤ (J : ℝ) / (H : ℝ) := div_le_div_of_nonneg_right hlR hHpos.le
            linarith
          have hx' : ((H : ℝ) - (l : ℝ)) / (H : ℝ) ≤ x := by simpa using hx
          linarith
        rw [activeParcels_cons_neg hnot, activeParcels_nil, parcelMass_nil]
        linarith
      · intro l s_st x_st s_run x_run hst0 hst1 hrun0 _ hsum hx
        have hmass_le : parcelMass (activeParcels H t b H [(s_st, x_st), (s_run, x_run)]) ≤ 1 := by
          refine (parcelMass_activeParcels_le H t b H ?_).trans (by simp [parcelMass]; linarith)
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption
        refine ⟨hmass_le.trans hS, fun hl => ?_⟩
        have hnot_run : ¬ isActiveParcel H t b H (s_run, x_run) := by
          unfold isActiveParcel
          rw [div_self hHpos.ne', sub_self, zero_mul, add_zero, not_lt]
          have hlR : (l : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hl.le
          have h1 : b ≤ ((H : ℝ) - (l : ℝ)) / (H : ℝ) := by
            dsimp only [b]
            rw [sub_div, div_self hHpos.ne']
            have : (l : ℝ) / (H : ℝ) ≤ (J : ℝ) / (H : ℝ) := div_le_div_of_nonneg_right hlR hHpos.le
            linarith
          have hx' : ((H : ℝ) - (l : ℝ)) / (H : ℝ) ≤ x_run := by simpa using hx
          linarith
        have hact_le : parcelMass (activeParcels H t b H [(s_st, x_st), (s_run, x_run)]) ≤ s_st := by
          by_cases hst_act : isActiveParcel H t b H (s_st, x_st)
          · rw [activeParcels_cons_pos hst_act, activeParcels_cons_neg hnot_run, activeParcels_nil]
            simp [parcelMass]
          · rw [activeParcels_cons_neg hst_act, activeParcels_cons_neg hnot_run, activeParcels_nil,
              parcelMass_nil]
            exact hst0
        linarith
    | succ rem ih =>
      intro hrem
      obtain ⟨ihFresh, ihRun⟩ := ih (Nat.le_of_succ_le hrem)
      let j := H - (rem + 1)
      have hj1 : ((H - rem : ℕ) : ℝ) = (j : ℝ) + 1 := by
        dsimp only [j]
        have : H - rem = (H - (rem + 1)) + 1 := by omega
        rw [this]; push_cast; rfl
      constructor
      · intro l s x hs0 hs1 hx
        have hmass_le : parcelMass (activeParcels H t b j [(s, x)]) ≤ 1 := by
          exact (parcelMass_activeParcels_le H t b j (by simp [hs0])).trans (by simp [parcelMass, hs1])
        refine ⟨hmass_le.trans hS, fun hl => ?_⟩
        by_cases hact : isActiveParcel H t b j (s, x)
        · rw [activeParcels_cons_pos hact, activeParcels_nil]
          let parts : List (ℝ × ℝ) := [(s * (1 - 1 / κ), 0), (s * (1 / κ), 1)]
          refine ⟨[parts], .cons ?_ .nil, ?_, ?_⟩
          · constructor
            · intro wp hwp
              simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at hwp
              rcases hwp with rfl | rfl
              · exact ⟨mul_nonneg hs0 h1mq_nn, le_rfl, zero_le_one⟩
              · exact ⟨mul_nonneg hs0 hq_nn, zero_le_one, le_rfl⟩
            · simp [parts]; ring
          · have hord_eq : ordStepParcels H [(s, x)] [parts] =
                [(s * (1 - 1 / κ), x + 0 / (H : ℝ)), (s * (1 / κ), x + 1 / (H : ℝ))] := by
              simp [ordStepParcels, parts]
            rw [hord_eq]
            refine ihRun l (s * (1 - 1 / κ)) (x + 0 / (H : ℝ)) (s * (1 / κ)) (x + 1 / (H : ℝ))
              (mul_nonneg hs0 h1mq_nn) (by nlinarith) (mul_nonneg hs0 hq_nn) (by nlinarith)
              (by nlinarith) ?_
            rw [hj1]
            have hx' : ((j : ℝ) - (l : ℝ)) / (H : ℝ) ≤ x := hx
            have hrew : ((j : ℝ) + 1 - (l : ℝ)) / (H : ℝ) =
                ((j : ℝ) - (l : ℝ)) / (H : ℝ) + 1 / (H : ℝ) := by ring
            linarith
          · have hjump_eq : jumpStepParcels κ [(s, x)] [parts] =
                [(0, x), (s, x)] := by
              simp only [jumpStepParcels, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, parts, List.map_cons, List.map_nil, mul_zero,
                zero_mul, mul_one]
              congr 2
              field_simp [hκ_pos.ne']
            rw [hjump_eq]
            have hfresh := ihFresh (l + 1) s x hs0 hs1 (by
              rw [hj1]; push_cast
              have hx' : ((j : ℝ) - (l : ℝ)) / (H : ℝ) ≤ x := hx
              have hrew : ((j : ℝ) + 1 - ((l : ℝ) + 1)) / (H : ℝ) = ((j : ℝ) - (l : ℝ)) / (H : ℝ) := by ring
              linarith)
            exact RealTreeOK_mono hκ_pos.le le_rfl (fun _ _ => le_rfl)
              (fun _ _ _ _ hxx h2 => by unfold isActiveParcel at *; linarith)
              (Nat.le_of_succ_le hrem) (.zero (.cons hs0 le_rfl le_rfl .nil)) hfresh
        · rw [activeParcels_cons_neg hact, activeParcels_nil]
          refine ⟨[], .nil, ?_, ?_⟩
          · simpa [ordStepParcels] using RealTreeOK_nil (by linarith) (fun _ _ => by linarith) rem l
              (Nat.le_of_succ_le hrem)
          · simpa [jumpStepParcels] using RealTreeOK_nil (by linarith) (fun _ _ => by linarith) rem (l + 1)
              (Nat.le_of_succ_le hrem)
      · intro l s_st x_st s_run x_run hst0 hst1 hrun0 hrun1 hsum hx
        have hmass_le : parcelMass (activeParcels H t b j [(s_st, x_st), (s_run, x_run)]) ≤ 1 := by
          refine (parcelMass_activeParcels_le H t b j ?_).trans (by simp [parcelMass]; linarith)
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption
        refine ⟨hmass_le.trans hS, fun hl => ?_⟩
        have hfull_step : RealTreeOK κ a_plus t b H J (fun _ => S) rem l
              [(s_st, x_st + 0 / (H : ℝ)), (s_run, x_run + 1 / (H : ℝ))] ∧
            RealTreeOK κ a_plus t b H J (fun _ => S) rem (l + 1)
              [(0, x_st), (κ * s_run, x_run)] := by
          constructor
          · refine ihRun l s_st (x_st + 0 / (H : ℝ)) s_run (x_run + 1 / (H : ℝ))
              hst0 hst1 hrun0 hrun1 hsum ?_
            rw [hj1]
            have hx' : ((j : ℝ) - (l : ℝ)) / (H : ℝ) ≤ x_run := hx
            have hrew : ((j : ℝ) + 1 - (l : ℝ)) / (H : ℝ) =
                ((j : ℝ) - (l : ℝ)) / (H : ℝ) + 1 / (H : ℝ) := by ring
            linarith
          · have hκs_le : κ * s_run ≤ 1 := by
              have h1 := mul_le_mul_of_nonneg_left hrun1 hκ_pos.le
              have h2 : κ * (1 / κ) = 1 := mul_one_div_cancel hκ_pos.ne'
              linarith
            have hfresh := ihFresh (l + 1) (κ * s_run) x_run (mul_nonneg hκ_pos.le hrun0) hκs_le (by
              rw [hj1]; push_cast
              have hx' : ((j : ℝ) - (l : ℝ)) / (H : ℝ) ≤ x_run := hx
              have hrew : ((j : ℝ) + 1 - ((l : ℝ) + 1)) / (H : ℝ) = ((j : ℝ) - (l : ℝ)) / (H : ℝ) := by ring
              linarith)
            exact RealTreeOK_mono hκ_pos.le le_rfl (fun _ _ => le_rfl)
              (fun _ _ _ _ hxx h2 => by unfold isActiveParcel at *; linarith)
              (Nat.le_of_succ_le hrem) (.zero (.cons (mul_nonneg hκ_pos.le hrun0) le_rfl le_rfl .nil)) hfresh
        have hdom_act : ListDom (activeParcels H t b j [(s_st, x_st), (s_run, x_run)])
            [(s_st, x_st), (s_run, x_run)] := by
          have h1 : ∀ l : List (ℝ × ℝ), (∀ p ∈ l, 0 ≤ p.1) →
              ListDom (activeParcels H t b j l) l := by
            intro l hl
            induction l with
            | nil => rw [activeParcels_nil]; exact .nil
            | cons p rest iht =>
              have hp := hl p List.mem_cons_self
              have hrest := iht fun q hq => hl q (List.mem_cons_of_mem p hq)
              by_cases ha' : isActiveParcel H t b j p
              · rw [activeParcels_cons_pos ha']; exact .cons hp le_rfl le_rfl hrest
              · rw [activeParcels_cons_neg ha']; exact .drop hp hrest
          refine h1 _ fun p hp => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption
        let splitsFull : List (List (ℝ × ℝ)) := [[(s_st, 0)], [(s_run, 1)]]
        have hvalFull : List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts)
            [(s_st, x_st), (s_run, x_run)] splitsFull := by
          refine .cons ⟨fun wp hwp => by simp at hwp; rw [hwp]; exact ⟨hst0, le_rfl, zero_le_one⟩, by simp⟩
            (.cons ⟨fun wp hwp => by simp at hwp; rw [hwp]; exact ⟨hrun0, zero_le_one, le_rfl⟩, by simp⟩ .nil)
        obtain ⟨splits', hval', hordDom, hjumpDom⟩ := hdom_act.scale_splits hκ_pos.le hvalFull
        refine ⟨splits', hval', ?_, ?_⟩
        · have hord_eq : ordStepParcels H [(s_st, x_st), (s_run, x_run)] splitsFull =
              [(s_st, x_st + 0 / (H : ℝ)), (s_run, x_run + 1 / (H : ℝ))] := by
            simp [ordStepParcels, splitsFull]
          rw [hord_eq] at hordDom
          exact RealTreeOK_mono hκ_pos.le le_rfl (fun _ _ => le_rfl)
            (fun _ _ _ _ hxx h2 => by unfold isActiveParcel at *; linarith)
            (Nat.le_of_succ_le hrem) hordDom hfull_step.1
        · have hjump_eq : jumpStepParcels κ [(s_st, x_st), (s_run, x_run)] splitsFull =
              [(0, x_st), (κ * s_run, x_run)] := by
            simp [jumpStepParcels, splitsFull]
          rw [hjump_eq] at hjumpDom
          exact RealTreeOK_mono hκ_pos.le le_rfl (fun _ _ => le_rfl)
            (fun _ _ _ _ hxx h2 => by unfold isActiveParcel at *; linarith)
            (Nat.le_of_succ_le hrem) hjumpDom hfull_step.2
  exact (hRec H le_rfl).1 0 1 0 zero_le_one le_rfl (by simp)

end RealTree

/-! ### 4. Bilateral Bridge `DQSolution ↔ RealTreeOK` (`DY` §3) and Matched `DQParams` -/

section DQRealTreeBridge

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun a => f a + g a).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]; ring

private lemma list_sum_map_mul_left {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map fun a => c * f a).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [mul_add, ih]

private lemma list_sum_map_mul_right {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map fun a => f a * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons a t ih => simp [add_mul, ih]

private lemma list_sum_map_le {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private lemma list_sum_map_nonneg {α : Type*} (L : List α) (f : α → ℝ)
    (h : ∀ a ∈ L, 0 ≤ f a) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private lemma list_sum_map_eq_zero {α : Type*} (L : List α) (f : α → ℝ)
    (h : ∀ a ∈ L, f a = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self, zero_add]
    exact ih fun b hb => h b (List.mem_cons_of_mem a hb)

private lemma list_sum_finRange {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congr_arg (f 0 + ·) (ih (fun i => f i.succ))

private lemma finset_sum_list_sum {α ι : Type*} [Fintype ι] (L : List α) (f : ι → α → ℝ) :
    ∑ i : ι, (L.map (f i)).sum = (L.map fun a => ∑ i : ι, f i a).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma list_sum_flatMap {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map fun a => ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- **Forward projection (`DY` §3): `DQSolution P ℝ b → RealTreeOK`**.
    Works for any depth-dependent mass cap `S_cap : ℕ → ℝ` satisfied by `sol` (handling both
    `DY` §3 with `S_cap _ = P.S_int` and `DY` §5 with early `S₀` caps). -/
theorem dqSolution_to_realTreeOK (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    {e : ℚ} (P : DQParams (commonCopyDMC W₀ ε hε0 hε1) e)
    (b : ℚ) (sol : DQSolution P ℝ b) (S_cap : ℕ → ℝ)
    (hScap : ∀ π : DQNode P,
      ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * sol.mass π c ≤ S_cap π.depth) :
    RealTreeOK (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1)
      (((b : ℝ) - B_Y W₀ - 4 * (P.ν : ℝ)) / (-Real.log ε)) P.H P.J S_cap P.H 0 [(1, 0)] := by
  classical
  let W := commonCopyDMC W₀ ε hε0 hε1
  let D : ℝ := -Real.log ε
  have hD_pos : 0 < D := neg_pos.mpr (Real.log_neg hε0 hε1)
  let C_b : ℝ := B_Y W₀
  let t : ℝ := normSpParam W₀ ε hε0 hε1
  let b_tree : ℝ := ((b : ℝ) - C_b - 4 * (P.ν : ℝ)) / D
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hh_eq : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
  have hκ_eq : kappa W = kappa W₀ := commonCopyDMC_kappa W₀ hε0 hε1
  have hκQ_eq : (kappaQ W : ℝ) = kappa W₀ := by
    change kappa W = kappa W₀; exact hκ_eq
  have hnone_Z : (none : Option Y) ∈ ZCols W := by
    rw [commonCopyDMC_ZCols_eq_singleton W₀ hε0 hε1 hfull]; exact Finset.mem_singleton_self none
  let zCol : { o : Option Y // o ∈ ZCols W } := ⟨none, hnone_Z⟩
  -- Pick `Q₀ ∈ 𝒬⁰` minimizing `max_π d₀(π, Q)` to `C_b`, and approximate its lift on `P.gridQ`.
  obtain ⟨_, Q₀, _, hQ₀_mem, _, hQ₀_le⟩ := B_Y_saddle W₀
  let Qstar : Simplex (Option Y) := liftOutput Q₀
  have hQstar_mem : Qstar ∈ optOutputDists W := liftOutput_mem_optOutputDists W₀ hε0 hε1 hQ₀_mem
  obtain ⟨qstar, hqstar_net⟩ := P.hGrid_net Qstar hQstar_mem
  have hdHat_ub : ∀ U ∈ coreBalancedInputs W,
      ∑ u : X ⊕ X, (P.dHatCoeff qstar u : ℝ) * U u ≤ C_b + D * copyFrac U + 2 * (P.ν : ℝ) := by
    intro U hU
    have h1 := (abs_le.mp (P.hdHat_approx qstar U hU)).2
    have h2 := (abs_le.mp (hqstar_net U hU)).1
    have hdec := commonCopyDMC_divCost_decomp W₀ hε0 hε1 U hQstar_mem
    have hres : restrictOptOutput W₀ hε0 hε1 hQstar_mem = Q₀ := by ext y; rfl
    rw [hres] at hdec
    have hm : mergeInput U ∈ optInputDists W₀ :=
      (mem_coreBalancedInputs_commonCopyDMC_iff W₀ hε0 hε1 hfull U).mp hU
    have h3 := hQ₀_le (mergeInput U) hm
    linarith
  -- Exit implication via `RateChecks.Endpoint.copy_projection`.
  have hexit_imp : ∀ {j : ℕ} (_hj : j ≤ P.H) {x : ℝ} {c : P.CostIdx j},
      (P.costVal c : ℝ) ≤ ((j : ℝ) / (P.H : ℝ)) * C_b + D * x + 4 * (P.ν : ℝ) →
      isActiveParcel P.H t b_tree j (0, x) →
      P.isExited b j c = false := by
    intro j hj x c hcost hact
    have hjh_le1 : (j : ℝ) / (P.H : ℝ) ≤ 1 := (div_le_one hHpos).mpr (Nat.cast_le.mpr hj)
    have hB_le : (P.B_minus : ℝ) ≤ C_b + D * t := by
      have hsp := spherePackingReal_eq_B_Y_add_mul_normSpParam W₀ hε0 hε1
      have h1 := P.hB_le
      dsimp only [C_b, D, t] at *; linarith
    have hlt_b : (P.costVal c : ℝ) + (1 - (j : ℝ) / (P.H : ℝ)) * (P.B_minus : ℝ) < (b : ℝ) := by
      by_contra hge
      push Not at hge
      have hcp := RateChecks.Endpoint.copy_projection hcost hjh_le1 hge hB_le
      have hact' : x + (1 - (j : ℝ) / (P.H : ℝ)) * t < b_tree := hact
      have hmul := mul_lt_mul_of_pos_left hact' hD_pos
      have hDb : D * b_tree = (b : ℝ) - C_b - 4 * (P.ν : ℝ) := mul_div_cancel₀ _ hD_pos.ne'
      linarith
    have hrew : (j : ℝ) * (P.h : ℝ) = (j : ℝ) / (P.H : ℝ) := by rw [hh_eq]; ring
    have hltQ : P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus < b := by
      have hcast : ((P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus : ℚ) : ℝ) < (b : ℝ) := by
        push_cast; rw [hrew]; exact hlt_b
      exact Rat.cast_lt.mp hcast
    unfold DQParams.isExited
    simp [not_le.mpr hltQ]
  -- Inductive projection over remaining depth `rem` (`π.depth = P.H - rem`).
  let binMassOf : ∀ {j : ℕ}, P.CostIdx j → List (ℝ × ℝ × P.CostIdx j) → ℝ :=
    fun c L => (L.map fun u => if u.2.2 = c then u.1 else 0).sum
  have hRec : ∀ (rem : ℕ), rem ≤ P.H →
      ∀ (π : DQNode P), π.depth = P.H - rem →
      ∀ (L_lab : List (ℝ × ℝ × P.CostIdx π.depth)),
        (∀ u ∈ L_lab, 0 ≤ u.1) →
        (∀ c : P.CostIdx π.depth, binMassOf c L_lab ≤ sol.mass π c) →
        (∀ u ∈ L_lab, 0 < u.1 →
          (P.costVal u.2.2 : ℝ) ≤
            ((π.depth : ℝ) / (P.H : ℝ)) * C_b + D * u.2.1 +
              4 * ((π.depth : ℝ) / (P.H : ℝ)) * (P.ν : ℝ)) →
        RealTreeOK (kappa W₀) (P.a_plus : ℝ) t b_tree P.H P.J S_cap rem π.jumps
          (L_lab.map fun u => (u.1, u.2.1)) := by
    intro rem
    induction rem with
    | zero =>
      intro _ π hdep L_lab hnn hbin hcost
      have hdepH : π.depth = P.H := by simpa using hdep
      have hact_le_sol : parcelMass (activeParcels P.H t b_tree P.H (L_lab.map fun u => (u.1, u.2.1))) ≤
          ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * sol.mass π c := by
        have hact_eq : parcelMass (activeParcels P.H t b_tree P.H (L_lab.map fun u => (u.1, u.2.1))) =
            (L_lab.map fun u => if isActiveParcel P.H t b_tree P.H (u.1, u.2.1) then u.1 else 0).sum := by
          clear hbin hcost hnn
          induction L_lab with
          | nil => simp [activeParcels_nil, parcelMass_nil]
          | cons u rest ih =>
            simp only [List.map_cons]
            by_cases ha : isActiveParcel P.H t b_tree P.H (u.1, u.2.1)
            · rw [activeParcels_cons_pos ha, parcelMass_cons, List.sum_cons, ih]
              simp only [ha, ↓reduceIte]
            · rw [activeParcels_cons_neg ha, List.sum_cons, ih]
              simp only [ha, ↓reduceIte, zero_add]
        rw [hact_eq]
        have hstep1 : (L_lab.map fun u => if isActiveParcel P.H t b_tree P.H (u.1, u.2.1) then u.1 else 0).sum ≤
            (L_lab.map fun u => (P.activeCoeff b π.depth u.2.2 : ℝ) * u.1).sum := by
          refine list_sum_map_le L_lab _ _ fun u hu => ?_
          have hu0 := hnn u hu
          by_cases ha : isActiveParcel P.H t b_tree P.H (u.1, u.2.1)
          · simp only [ha, ↓reduceIte]
            rcases eq_or_lt_of_le hu0 with h0 | hpos
            · rw [← h0, mul_zero]
            · have hcost_u := hcost u hu hpos
              have hν0 : (0 : ℝ) ≤ (P.ν : ℝ) := (Rat.cast_pos.mpr P.hν_pos).le
              have hjh1 : (π.depth : ℝ) / (P.H : ℝ) ≤ 1 :=
                (div_le_one hHpos).mpr (Nat.cast_le.mpr π.depth_le_H)
              have hcost4 : (P.costVal u.2.2 : ℝ) ≤
                  ((π.depth : ℝ) / (P.H : ℝ)) * C_b + D * u.2.1 + 4 * (P.ν : ℝ) := by nlinarith
              have hdepH_R : (π.depth : ℝ) = (P.H : ℝ) := by exact_mod_cast hdepH
              have ha' : isActiveParcel P.H t b_tree π.depth (0, u.2.1) := by
                unfold isActiveParcel at *; rw [hdepH_R]; exact ha
              have hex := hexit_imp π.depth_le_H hcost4 ha'
              simp [DQParams.activeCoeff, hex]
          · simp only [ha, ↓reduceIte]
            have hcoeff : 0 ≤ (P.activeCoeff b π.depth u.2.2 : ℝ) := by
              unfold DQParams.activeCoeff; split_ifs <;> norm_num
            exact mul_nonneg hcoeff hu0
        have hstep2 : (L_lab.map fun u => (P.activeCoeff b π.depth u.2.2 : ℝ) * u.1).sum =
            ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * binMassOf c L_lab := by
          simp only [binMassOf, ← list_sum_map_mul_left, finset_sum_list_sum]
          congr 1; refine List.map_congr_left fun u _ => ?_
          rw [Finset.sum_eq_single u.2.2]
          · simp
          · intro c _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hstep3 : ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * binMassOf c L_lab ≤
            ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * sol.mass π c := by
          refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hbin c) ?_
          unfold DQParams.activeCoeff; split_ifs <;> norm_num
        linarith
      refine ⟨?_, fun hl => ?_⟩
      · exact hact_le_sol.trans ((hScap π).trans_eq (congr_arg S_cap hdepH))
      · let leaf : DQHorizonLeaf P := ⟨π, hdepH, hl⟩
        exact hact_le_sol.trans (sol.term_cap leaf)
    | succ rem ih =>
      intro hrem π hdep L_lab hnn hbin hcost
      let j : ℕ := P.H - (rem + 1)
      have hdep_j : π.depth = j := hdep
      have hdep_jR : (π.depth : ℝ) = (j : ℝ) := by exact_mod_cast hdep_j
      have hj_lt : j < P.H := by dsimp only [j]; omega
      have hact_le_sol : parcelMass (activeParcels P.H t b_tree j (L_lab.map fun u => (u.1, u.2.1))) ≤
          ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * sol.mass π c := by
        have hact_eq : parcelMass (activeParcels P.H t b_tree j (L_lab.map fun u => (u.1, u.2.1))) =
            (L_lab.map fun u => if isActiveParcel P.H t b_tree j (u.1, u.2.1) then u.1 else 0).sum := by
          clear hbin hcost hnn
          induction L_lab with
          | nil => simp [activeParcels_nil, parcelMass_nil]
          | cons u rest ih' =>
            simp only [List.map_cons]
            by_cases ha : isActiveParcel P.H t b_tree j (u.1, u.2.1)
            · rw [activeParcels_cons_pos ha, parcelMass_cons, List.sum_cons, ih']
              simp only [ha, ↓reduceIte]
            · rw [activeParcels_cons_neg ha, List.sum_cons, ih']
              simp only [ha, ↓reduceIte, zero_add]
        rw [hact_eq]
        have hstep1 : (L_lab.map fun u => if isActiveParcel P.H t b_tree j (u.1, u.2.1) then u.1 else 0).sum ≤
            (L_lab.map fun u => (P.activeCoeff b π.depth u.2.2 : ℝ) * u.1).sum := by
          refine list_sum_map_le L_lab _ _ fun u hu => ?_
          have hu0 := hnn u hu
          by_cases ha : isActiveParcel P.H t b_tree j (u.1, u.2.1)
          · simp only [ha, ↓reduceIte]
            rcases eq_or_lt_of_le hu0 with h0 | hpos
            · rw [← h0, mul_zero]
            · have hcost_u := hcost u hu hpos
              have hν0 : (0 : ℝ) ≤ (P.ν : ℝ) := (Rat.cast_pos.mpr P.hν_pos).le
              have hjh1 : (π.depth : ℝ) / (P.H : ℝ) ≤ 1 :=
                (div_le_one hHpos).mpr (Nat.cast_le.mpr π.depth_le_H)
              have hcost4 : (P.costVal u.2.2 : ℝ) ≤
                  ((π.depth : ℝ) / (P.H : ℝ)) * C_b + D * u.2.1 + 4 * (P.ν : ℝ) := by nlinarith
              have ha' : isActiveParcel P.H t b_tree π.depth (0, u.2.1) := by
                unfold isActiveParcel at *; rw [hdep_jR]; exact ha
              have hex := hexit_imp π.depth_le_H hcost4 ha'
              simp [DQParams.activeCoeff, hex]
          · simp only [ha, ↓reduceIte]
            have hcoeff : 0 ≤ (P.activeCoeff b π.depth u.2.2 : ℝ) := by
              unfold DQParams.activeCoeff; split_ifs <;> norm_num
            exact mul_nonneg hcoeff hu0
        have hstep2 : (L_lab.map fun u => (P.activeCoeff b π.depth u.2.2 : ℝ) * u.1).sum =
            ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * binMassOf c L_lab := by
          simp only [binMassOf, ← list_sum_map_mul_left, finset_sum_list_sum]
          congr 1; refine List.map_congr_left fun u _ => ?_
          rw [Finset.sum_eq_single u.2.2]
          · simp
          · intro c _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hstep3 : ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * binMassOf c L_lab ≤
            ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * sol.mass π c := by
          refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hbin c) ?_
          unfold DQParams.activeCoeff; split_ifs <;> norm_num
        linarith
      refine ⟨hact_le_sol.trans ((hScap π).trans_eq (congr_arg S_cap hdep_j)), fun hl => ?_⟩
      let πInt : DQInternalNode P := ⟨π, by rw [hdep_j]; exact hj_lt, hl⟩
      let actLab : List (ℝ × ℝ × P.CostIdx π.depth) :=
        L_lab.filter (fun u => decide (isActiveParcel P.H t b_tree j (u.1, u.2.1)))
      have hact_map : actLab.map (fun u => (u.1, u.2.1)) =
          activeParcels P.H t b_tree j (L_lab.map fun u => (u.1, u.2.1)) := by
        dsimp only [actLab]
        clear hbin hcost hnn hact_le_sol
        induction L_lab with
        | nil => simp [activeParcels_nil]
        | cons u rest ih' =>
          simp only [List.filter_cons, List.map_cons]
          by_cases ha : isActiveParcel P.H t b_tree j (u.1, u.2.1)
          · rw [activeParcels_cons_pos ha]
            simp only [decide_eq_true ha, ↓reduceIte, List.map_cons, ih']
          · rw [activeParcels_cons_neg ha]
            simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, ih']
      -- Per-bin allocation mass `w c v` and copy fraction `p c v`.
      let wAlloc : P.CostIdx π.depth → P.LevelIdx → ℝ := fun c v =>
        ∑ a : X ⊕ X, sol.alloc πInt qstar c v a
      let pCopy : P.CostIdx π.depth → P.LevelIdx → ℝ := fun c v =>
        if wAlloc c v = 0 then 0 else (∑ x₀ : X, sol.alloc πInt qstar c v (Sum.inr x₀)) / wAlloc c v
      have hw_nn : ∀ c v, 0 ≤ wAlloc c v := fun c v =>
        Finset.sum_nonneg fun a _ => sol.alloc_nonneg πInt qstar c v a
      have hp_bounds : ∀ c v, 0 ≤ pCopy c v ∧ pCopy c v ≤ 1 := by
        intro c v
        dsimp only [pCopy]
        split_ifs with hz
        · exact ⟨le_rfl, zero_le_one⟩
        · have hpos : 0 < wAlloc c v := lt_of_le_of_ne (hw_nn c v) (Ne.symm hz)
          have hnum_nn : 0 ≤ ∑ x₀ : X, sol.alloc πInt qstar c v (Sum.inr x₀) :=
            Finset.sum_nonneg fun x₀ _ => sol.alloc_nonneg πInt qstar c v (Sum.inr x₀)
          have hnum_le : ∑ x₀ : X, sol.alloc πInt qstar c v (Sum.inr x₀) ≤ wAlloc c v := by
            dsimp only [wAlloc]; rw [Fintype.sum_sum_type]
            have h1 : 0 ≤ ∑ x₀ : X, sol.alloc πInt qstar c v (Sum.inl x₀) :=
              Finset.sum_nonneg fun x₀ _ => sol.alloc_nonneg πInt qstar c v (Sum.inl x₀)
            linarith
          exact ⟨div_nonneg hnum_nn hpos.le, (div_le_one hpos).mpr hnum_le⟩
      have hlevel_ub : ∀ (c : P.CostIdx π.depth) (v : P.LevelIdx),
          0 < wAlloc c v → (P.levelVal v : ℝ) ≤ C_b + D * pCopy c v + 4 * (P.ν : ℝ) := by
        intro c v hwpos
        let U : Simplex (X ⊕ X) :=
          { val := fun a => sol.alloc πInt qstar c v a / wAlloc c v
            nonneg := fun a => div_nonneg (sol.alloc_nonneg πInt qstar c v a) hwpos.le
            sum_eq_one := by rw [← Finset.sum_div]; exact div_self hwpos.ne' }
        have hU_core : U ∈ coreBalancedInputs W := by
          intro o ho
          have hbal := sol.col_balance πInt qstar c v ⟨o, ho⟩
          rw [colLoad_eq_sum_mul_suppMat]
          have hrew : ∑ a : X ⊕ X, U a * (suppMatQ W a o : ℝ) =
              (∑ a : X ⊕ X, (suppMatQ W a o : ℝ) * sol.alloc πInt qstar c v a) / wAlloc c v := by
            dsimp only [U]; rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun a _ => by ring
          rw [hrew]
          have hκW_pos : 0 < kappa W := kappa_pos W
          have hbal' : kappa W * (∑ a : X ⊕ X, (suppMatQ W a o : ℝ) * sol.alloc πInt qstar c v a) =
              wAlloc c v := hbal
          field_simp [hκW_pos.ne', hwpos.ne']
          linarith
        have hcopy_eq : copyFrac U = pCopy c v := by
          unfold copyFrac; dsimp only [U, pCopy]
          simp only [hwpos.ne', ↓reduceIte, ← Finset.sum_div]
        have hband := (abs_le.mp (sol.cost_band πInt qstar c v)).1
        have hdiv_band : (P.levelVal v : ℝ) - 2 * (P.ν : ℝ) ≤
            ∑ a : X ⊕ X, (P.dHatCoeff qstar a : ℝ) * U a := by
          have hrew : ∑ a : X ⊕ X, (P.dHatCoeff qstar a : ℝ) * U a =
              (∑ a : X ⊕ X, (P.dHatCoeff qstar a : ℝ) * sol.alloc πInt qstar c v a) / wAlloc c v := by
            dsimp only [U]; rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun a _ => by ring
          rw [hrew, le_div_iff₀ hwpos]
          dsimp only [wAlloc] at hband ⊢
          linarith
        have hub := hdHat_ub U hU_core
        rw [hcopy_eq] at hub
        linarith
      -- Split each active labelled parcel `(s, x, c)` proportionally to `wAlloc c v / sol.mass π c`.
      let partOf : ℝ × ℝ × P.CostIdx π.depth → List (ℝ × ℝ) := fun u =>
        if u.1 = 0 then []
        else (List.finRange (P.maxLevelIdx + 1)).map fun v =>
          (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2), pCopy u.2.2 v)
      let splits : List (List (ℝ × ℝ)) := actLab.map partOf
      have hactLab_mem : ∀ u ∈ actLab, u ∈ L_lab ∧ isActiveParcel P.H t b_tree j (u.1, u.2.1) := by
        intro u hu
        dsimp only [actLab] at hu
        rw [List.mem_filter, decide_eq_true_eq] at hu
        exact hu
      have hact_bin_le : ∀ c : P.CostIdx π.depth, binMassOf c actLab ≤ sol.mass π c := by
        intro c
        have hle : binMassOf c actLab ≤ binMassOf c L_lab := by
          dsimp only [actLab, binMassOf]
          clear hbin hcost hact_le_sol hact_map hactLab_mem
          induction L_lab with
          | nil => exact le_rfl
          | cons u rest ih' =>
            have hu0 := hnn u List.mem_cons_self
            have hrest := ih' fun q hq => hnn q (List.mem_cons_of_mem u hq)
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases ha : isActiveParcel P.H t b_tree j (u.1, u.2.1)
            · simp only [decide_eq_true ha, ↓reduceIte, List.map_cons, List.sum_cons]; linarith
            · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
              have hterm_nn : 0 ≤ if u.2.2 = c then u.1 else 0 := by split_ifs <;> linarith
              linarith
        exact hle.trans (hbin c)
      have hpos_active_eq : ∀ u ∈ actLab, 0 < u.1 →
          P.activeCoeff b π.depth u.2.2 = 1 ∧ 0 < sol.mass π u.2.2 := by
        intro u hu hupos
        obtain ⟨huL, ha⟩ := hactLab_mem u hu
        have hcost_u := hcost u huL hupos
        have hν0 : (0 : ℝ) ≤ (P.ν : ℝ) := (Rat.cast_pos.mpr P.hν_pos).le
        have hjh1 : (π.depth : ℝ) / (P.H : ℝ) ≤ 1 :=
          (div_le_one hHpos).mpr (Nat.cast_le.mpr π.depth_le_H)
        have hcost4 : (P.costVal u.2.2 : ℝ) ≤
            ((π.depth : ℝ) / (P.H : ℝ)) * C_b + D * u.2.1 + 4 * (P.ν : ℝ) := by nlinarith
        have ha' : isActiveParcel P.H t b_tree π.depth (0, u.2.1) := by
          unfold isActiveParcel at *; rw [hdep_jR]; exact ha
        have hex := hexit_imp π.depth_le_H hcost4 ha'
        have hact1 : P.activeCoeff b π.depth u.2.2 = 1 := by simp [DQParams.activeCoeff, hex]
        have hu_le_bin : u.1 ≤ binMassOf u.2.2 L_lab := by
          dsimp only [binMassOf]
          clear hbin hcost hact_le_sol hact_map hactLab_mem hact_bin_le hu hupos hcost_u hcost4 ha ha' hex hact1
          induction L_lab with
          | nil => simp at huL
          | cons a rest ih' =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp huL with rfl | hmem
            · simp only [↓reduceIte]
              have hr_nn : 0 ≤ (rest.map fun q => if q.2.2 = u.2.2 then q.1 else 0).sum :=
                list_sum_map_nonneg rest _ fun q hq => by
                  split_ifs; exact hnn q (List.mem_cons_of_mem u hq); exact le_rfl
              linarith
            · have ha_nn : 0 ≤ if a.2.2 = u.2.2 then a.1 else 0 := by
                split_ifs; exact hnn a List.mem_cons_self; exact le_rfl
              linarith [ih' (fun q hq => hnn q (List.mem_cons_of_mem a hq)) hmem]
        exact ⟨hact1, lt_of_lt_of_le hupos (hu_le_bin.trans (hbin u.2.2))⟩
      have hval : List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts)
          (activeParcels P.H t b_tree j (L_lab.map fun u => (u.1, u.2.1))) splits := by
        rw [← hact_map]
        dsimp only [splits]
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro u hu
        dsimp only [partOf]
        split_ifs with h0
        · exact ⟨fun _ h => by simp at h, by simp [h0]⟩
        · have hu0 := hnn u (hactLab_mem u hu).1
          have hupos : 0 < u.1 := lt_of_le_of_ne hu0 (Ne.symm h0)
          obtain ⟨hact1, hMpos⟩ := hpos_active_eq u hu hupos
          constructor
          · intro wp hwp
            rw [List.mem_map] at hwp
            obtain ⟨v, _, rfl⟩ := hwp
            exact ⟨mul_nonneg hu0 (div_nonneg (hw_nn u.2.2 v) hMpos.le), hp_bounds u.2.2 v⟩
          · rw [List.map_map]
            have hcomp : (Prod.fst ∘ fun v : P.LevelIdx =>
                (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2), pCopy u.2.2 v)) =
                fun v : P.LevelIdx => u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2) := rfl
            rw [hcomp, list_sum_finRange, ← Finset.mul_sum, ← Finset.sum_div]
            have hcons := sol.mass_conserv πInt qstar u.2.2
            rw [hact1, Rat.cast_one, one_mul] at hcons
            change u.1 * ((∑ v : P.LevelIdx, wAlloc u.2.2 v) / sol.mass π u.2.2) = u.1
            rw [hcons, div_self hMpos.ne', mul_one]
      refine ⟨splits, hval, ?_, ?_⟩
      · -- Ordinary child `π.extendOrd qstar`
        let ordChild : DQNode P := πInt.extendOrd qstar
        have hord_dep : ordChild.depth = P.H - rem := by
          change π.depth + 1 = P.H - rem; omega
        have hord_jumps : ordChild.jumps = π.jumps := DQInternalNode.extendOrd_jumps πInt qstar
        let mkOrdIdx : P.CostIdx π.depth → P.LevelIdx → P.CostIdx ordChild.depth := fun c v =>
          ⟨c.1 + v.1, by
            have hc := c.2; have hv := v.2
            change c.1 + v.1 < (π.depth + 1) * P.maxLevelIdx + 1
            have : (π.depth + 1) * P.maxLevelIdx = π.depth * P.maxLevelIdx + P.maxLevelIdx :=
              Nat.add_one_mul _ _
            omega⟩
        let ordLab : List (ℝ × ℝ × P.CostIdx ordChild.depth) :=
          actLab.flatMap fun u =>
            if u.1 = 0 then []
            else (List.finRange (P.maxLevelIdx + 1)).map fun v =>
              (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2),
                u.2.1 + pCopy u.2.2 v / (P.H : ℝ), mkOrdIdx u.2.2 v)
        have hord_proj : ordLab.map (fun u => (u.1, u.2.1)) =
            ordStepParcels P.H (activeParcels P.H t b_tree j (L_lab.map fun u => (u.1, u.2.1))) splits := by
          rw [← hact_map]
          dsimp only [ordLab, ordStepParcels, splits, partOf]
          clear hval hact_bin_le hpos_active_eq hbin hcost hnn hact_le_sol hact_map hactLab_mem
          induction actLab with
          | nil => simp
          | cons u rest ih' =>
            simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.map_append]
            rw [ih']
            congr 1
            split_ifs
            · simp
            · simp [List.map_map, Function.comp_def]
        rw [← hord_proj, ← hord_jumps]
        refine ih (Nat.le_of_succ_le hrem) ordChild hord_dep ordLab ?_ ?_ ?_
        · intro q hq
          dsimp only [ordLab] at hq
          rw [List.mem_flatMap] at hq
          obtain ⟨u, hu, hq'⟩ := hq
          split_ifs at hq' with h0
          · simp at hq'
          · rw [List.mem_map] at hq'
            obtain ⟨v, _, rfl⟩ := hq'
            have hu0 := hnn u (hactLab_mem u hu).1
            have hMpos := (hpos_active_eq u hu (lt_of_le_of_ne hu0 (Ne.symm h0))).2
            exact mul_nonneg hu0 (div_nonneg (hw_nn u.2.2 v) hMpos.le)
        · intro c'
          dsimp only [binMassOf, ordLab]
          rw [list_sum_flatMap]
          have hterm_le : ∀ u ∈ actLab,
              ((if u.1 = 0 then [] else (List.finRange (P.maxLevelIdx + 1)).map fun v =>
                (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2),
                  u.2.1 + pCopy u.2.2 v / (P.H : ℝ), mkOrdIdx u.2.2 v)).map
                fun q => if q.2.2 = c' then q.1 else 0).sum =
              (if sol.mass π u.2.2 = 0 then 0 else u.1 / sol.mass π u.2.2) *
                (∑ v : P.LevelIdx, if u.2.2.1 + v.1 = c'.1 then wAlloc u.2.2 v else 0) := by
            intro u hu
            by_cases h0 : u.1 = 0
            · simp [h0]
            · have hu0 := hnn u (hactLab_mem u hu).1
              have hMpos := (hpos_active_eq u hu (lt_of_le_of_ne hu0 (Ne.symm h0))).2
              simp only [h0, hMpos.ne', ↓reduceIte, List.map_map]
              have hcomp : ((fun q : ℝ × ℝ × P.CostIdx ordChild.depth => if q.2.2 = c' then q.1 else 0) ∘
                  fun v : P.LevelIdx => (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2),
                    u.2.1 + pCopy u.2.2 v / (P.H : ℝ), mkOrdIdx u.2.2 v)) =
                  fun v : P.LevelIdx => (u.1 / sol.mass π u.2.2) *
                    (if u.2.2.1 + v.1 = c'.1 then wAlloc u.2.2 v else 0) := by
                funext v
                have hiff : mkOrdIdx u.2.2 v = c' ↔ u.2.2.1 + v.1 = c'.1 := by
                  constructor
                  · intro h; exact congr_arg Fin.val h
                  · intro h; exact Fin.ext h
                by_cases hcv : u.2.2.1 + v.1 = c'.1
                · simp [hiff.mpr hcv, hcv]; ring
                · simp [mt hiff.mp hcv, hcv]
              rw [hcomp, list_sum_finRange, ← Finset.mul_sum]
          have hsum_eq : (actLab.map fun u =>
              ((if u.1 = 0 then [] else (List.finRange (P.maxLevelIdx + 1)).map fun v =>
                (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2),
                  u.2.1 + pCopy u.2.2 v / (P.H : ℝ), mkOrdIdx u.2.2 v)).map
                fun q => if q.2.2 = c' then q.1 else 0).sum).sum =
              ∑ c : P.CostIdx π.depth,
                (if sol.mass π c = 0 then 0 else binMassOf c actLab / sol.mass π c) *
                  (∑ v : P.LevelIdx, if c.1 + v.1 = c'.1 then wAlloc c v else 0) := by
            have h1 : (actLab.map fun u =>
                ((if u.1 = 0 then [] else (List.finRange (P.maxLevelIdx + 1)).map fun v =>
                  (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2),
                    u.2.1 + pCopy u.2.2 v / (P.H : ℝ), mkOrdIdx u.2.2 v)).map
                  fun q => if q.2.2 = c' then q.1 else 0).sum).sum =
                (actLab.map fun u =>
                  (if sol.mass π u.2.2 = 0 then 0 else u.1 / sol.mass π u.2.2) *
                    (∑ v : P.LevelIdx, if u.2.2.1 + v.1 = c'.1 then wAlloc u.2.2 v else 0)).sum := by
              congr 1; exact List.map_congr_left hterm_le
            rw [h1]
            have h2 : ∑ c : P.CostIdx π.depth,
                (if sol.mass π c = 0 then 0 else binMassOf c actLab / sol.mass π c) *
                  (∑ v : P.LevelIdx, if c.1 + v.1 = c'.1 then wAlloc c v else 0) =
                (actLab.map fun u =>
                  ∑ c : P.CostIdx π.depth,
                    (if sol.mass π c = 0 then 0 else (if u.2.2 = c then u.1 else 0) / sol.mass π c) *
                      (∑ v : P.LevelIdx, if c.1 + v.1 = c'.1 then wAlloc c v else 0)).sum := by
              rw [← finset_sum_list_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [list_sum_map_mul_right]
              congr 1
              split_ifs with hM0
              · symm; exact list_sum_map_eq_zero actLab _ fun _ _ => rfl
              · dsimp only [binMassOf]
                simp_rw [div_eq_mul_inv]
                rw [list_sum_map_mul_right]
            rw [h2]
            congr 1; refine List.map_congr_left fun u _ => ?_
            rw [Finset.sum_eq_single u.2.2]
            · simp
            · intro c _ hne; simp [hne.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum_eq, sol.ord_trans πInt qstar c']
          refine Finset.sum_le_sum fun c _ => ?_
          have hsum_v_nn : 0 ≤ ∑ v : P.LevelIdx, if c.1 + v.1 = c'.1 then wAlloc c v else 0 :=
            Finset.sum_nonneg fun v _ => by split_ifs; exact hw_nn c v; exact le_rfl
          have hratio_le : (if sol.mass π c = 0 then 0 else binMassOf c actLab / sol.mass π c) ≤ 1 := by
            split_ifs with hM0
            · exact zero_le_one
            · have hMpos : 0 < sol.mass π c := lt_of_le_of_ne (sol.mass_nonneg π c) (Ne.symm hM0)
              exact (div_le_one hMpos).mpr (hact_bin_le c)
          calc (if sol.mass π c = 0 then 0 else binMassOf c actLab / sol.mass π c) *
                (∑ v : P.LevelIdx, if c.1 + v.1 = c'.1 then wAlloc c v else 0)
              ≤ 1 * (∑ v : P.LevelIdx, if c.1 + v.1 = c'.1 then wAlloc c v else 0) :=
                mul_le_mul_of_nonneg_right hratio_le hsum_v_nn
            _ = ∑ v : P.LevelIdx, if c.1 + v.1 = c'.1 then wAlloc c v else 0 := one_mul _
        · intro q hq hqpos
          dsimp only [ordLab] at hq
          rw [List.mem_flatMap] at hq
          obtain ⟨u, hu, hq'⟩ := hq
          split_ifs at hq' with h0
          · simp at hq'
          · rw [List.mem_map] at hq'
            obtain ⟨v, _, rfl⟩ := hq'
            have hu0 := hnn u (hactLab_mem u hu).1
            have hupos : 0 < u.1 := lt_of_le_of_ne hu0 (Ne.symm h0)
            have hMpos := (hpos_active_eq u hu hupos).2
            have hwpos : 0 < wAlloc u.2.2 v := by
              by_contra hle
              have hw0 : wAlloc u.2.2 v = 0 := le_antisymm (not_lt.mp hle) (hw_nn u.2.2 v)
              dsimp only at hqpos
              rw [hw0, zero_div, mul_zero] at hqpos
              exact lt_irrefl 0 hqpos
            have hcost_u := hcost u (hactLab_mem u hu).1 hupos
            have hlev := hlevel_ub u.2.2 v hwpos
            have hcost_add : (P.costVal (mkOrdIdx u.2.2 v) : ℝ) =
                (P.costVal u.2.2 : ℝ) + (1 / (P.H : ℝ)) * (P.levelVal v : ℝ) := by
              simp only [DQParams.costVal, DQParams.levelVal, mkOrdIdx, Rat.cast_mul, Rat.cast_natCast, hh_eq]
              push_cast; ring
            have hd_eq : (ordChild.depth : ℝ) = (π.depth : ℝ) + 1 := by
              change ((π.depth + 1 : ℕ) : ℝ) = (π.depth : ℝ) + 1; push_cast; rfl
            rw [hcost_add, hd_eq]
            have hmul := mul_le_mul_of_nonneg_left hlev (div_nonneg zero_le_one hHpos.le)
            have h1 : ((π.depth : ℝ) + 1) / (P.H : ℝ) = (π.depth : ℝ) / (P.H : ℝ) + 1 / (P.H : ℝ) := by ring
            rw [h1]
            dsimp only
            have hring : ((π.depth : ℝ) / (P.H : ℝ) + 1 / (P.H : ℝ)) * C_b +
                  D * (u.2.1 + pCopy u.2.2 v / (P.H : ℝ)) +
                  4 * ((π.depth : ℝ) / (P.H : ℝ) + 1 / (P.H : ℝ)) * (P.ν : ℝ) =
                ((π.depth : ℝ) / (P.H : ℝ)) * C_b + D * u.2.1 +
                  4 * ((π.depth : ℝ) / (P.H : ℝ)) * (P.ν : ℝ) +
                  (1 / (P.H : ℝ)) * (C_b + D * pCopy u.2.2 v + 4 * (P.ν : ℝ)) := by ring
            linarith
      · -- Jump child `π.extendJump qstar zCol`
        let jumpChild : DQNode P := πInt.extendJump qstar zCol
        have hjump_dep : jumpChild.depth = P.H - rem := by
          change π.depth + 1 = P.H - rem; omega
        have hjump_jumps : jumpChild.jumps = π.jumps + 1 :=
          DQInternalNode.extendJump_jumps πInt qstar zCol
        let mkJumpIdx : P.CostIdx π.depth → P.CostIdx jumpChild.depth := fun c =>
          ⟨c.1, by
            have hc := c.2
            change c.1 < (π.depth + 1) * P.maxLevelIdx + 1
            have : (π.depth + 1) * P.maxLevelIdx = π.depth * P.maxLevelIdx + P.maxLevelIdx :=
              Nat.add_one_mul _ _
            omega⟩
        let jumpLab : List (ℝ × ℝ × P.CostIdx jumpChild.depth) :=
          actLab.flatMap fun u =>
            if u.1 = 0 then []
            else (List.finRange (P.maxLevelIdx + 1)).map fun v =>
              (kappa W₀ * pCopy u.2.2 v * (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2)),
                u.2.1, mkJumpIdx u.2.2)
        have hjump_proj : jumpLab.map (fun u => (u.1, u.2.1)) =
            jumpStepParcels (kappa W₀) (activeParcels P.H t b_tree j (L_lab.map fun u => (u.1, u.2.1))) splits := by
          rw [← hact_map]
          dsimp only [jumpLab, jumpStepParcels, splits, partOf]
          clear hval hact_bin_le hpos_active_eq hbin hcost hnn hact_le_sol hact_map hactLab_mem
          induction actLab with
          | nil => simp
          | cons u rest ih' =>
            simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.map_append]
            rw [ih']
            congr 1
            split_ifs
            · simp
            · simp [List.map_map, Function.comp_def]
        rw [← hjump_proj, ← hjump_jumps]
        refine ih (Nat.le_of_succ_le hrem) jumpChild hjump_dep jumpLab ?_ ?_ ?_
        · intro q hq
          dsimp only [jumpLab] at hq
          rw [List.mem_flatMap] at hq
          obtain ⟨u, hu, hq'⟩ := hq
          split_ifs at hq' with h0
          · simp at hq'
          · rw [List.mem_map] at hq'
            obtain ⟨v, _, rfl⟩ := hq'
            have hu0 := hnn u (hactLab_mem u hu).1
            have hMpos := (hpos_active_eq u hu (lt_of_le_of_ne hu0 (Ne.symm h0))).2
            exact mul_nonneg (mul_nonneg (kappa_pos W₀).le (hp_bounds u.2.2 v).1)
              (mul_nonneg hu0 (div_nonneg (hw_nn u.2.2 v) hMpos.le))
        · intro c'
          dsimp only [binMassOf, jumpLab]
          rw [list_sum_flatMap]
          have hp_mul_w : ∀ (c : P.CostIdx π.depth) (v : P.LevelIdx),
              pCopy c v * wAlloc c v = ∑ a : X ⊕ X, (suppMatQ W a zCol.1 : ℝ) * sol.alloc πInt qstar c v a := by
            intro c v
            have hsupp_eq : ∑ a : X ⊕ X, (suppMatQ W a zCol.1 : ℝ) * sol.alloc πInt qstar c v a =
                ∑ x₀ : X, sol.alloc πInt qstar c v (Sum.inr x₀) := by
              rw [Fintype.sum_sum_type]
              simp [zCol, W, commonCopyDMC_suppMatQ_inl_none, commonCopyDMC_suppMatQ_inr_none]
            rw [hsupp_eq]
            dsimp only [pCopy]
            split_ifs with hz
            · rw [zero_mul]
              symm
              have hle : ∑ x₀ : X, sol.alloc πInt qstar c v (Sum.inr x₀) ≤ wAlloc c v := by
                dsimp only [wAlloc]; rw [Fintype.sum_sum_type]
                have h1 : 0 ≤ ∑ x₀ : X, sol.alloc πInt qstar c v (Sum.inl x₀) :=
                  Finset.sum_nonneg fun x₀ _ => sol.alloc_nonneg πInt qstar c v (Sum.inl x₀)
                linarith
              have hnn' : 0 ≤ ∑ x₀ : X, sol.alloc πInt qstar c v (Sum.inr x₀) :=
                Finset.sum_nonneg fun x₀ _ => sol.alloc_nonneg πInt qstar c v (Sum.inr x₀)
              linarith
            · exact div_mul_cancel₀ _ hz
          have hterm_eq : ∀ u ∈ actLab,
              ((if u.1 = 0 then [] else (List.finRange (P.maxLevelIdx + 1)).map fun v =>
                (kappa W₀ * pCopy u.2.2 v * (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2)),
                  u.2.1, mkJumpIdx u.2.2)).map
                fun q => if q.2.2 = c' then q.1 else 0).sum =
              (if sol.mass π u.2.2 = 0 then 0 else u.1 / sol.mass π u.2.2) *
                (if u.2.2.1 = c'.1 then
                  (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ a : X ⊕ X,
                    (suppMatQ W a zCol.1 : ℝ) * sol.alloc πInt qstar u.2.2 v a
                else 0) := by
            intro u hu
            by_cases h0 : u.1 = 0
            · simp [h0]
            · have hu0 := hnn u (hactLab_mem u hu).1
              have hMpos := (hpos_active_eq u hu (lt_of_le_of_ne hu0 (Ne.symm h0))).2
              simp only [h0, hMpos.ne', ↓reduceIte, List.map_map]
              have hiff : mkJumpIdx u.2.2 = c' ↔ u.2.2.1 = c'.1 := by
                constructor
                · intro h; exact congr_arg Fin.val h
                · intro h; exact Fin.ext h
              have hcomp : ((fun q : ℝ × ℝ × P.CostIdx jumpChild.depth => if q.2.2 = c' then q.1 else 0) ∘
                  fun v : P.LevelIdx =>
                    (kappa W₀ * pCopy u.2.2 v * (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2)),
                      u.2.1, mkJumpIdx u.2.2)) =
                  fun v : P.LevelIdx =>
                    if u.2.2.1 = c'.1 then
                      (u.1 / sol.mass π u.2.2) * ((kappaQ W : ℝ) * (pCopy u.2.2 v * wAlloc u.2.2 v))
                    else 0 := by
                funext v
                by_cases hc : u.2.2.1 = c'.1
                · simp only [Function.comp_apply, hiff.mpr hc, ↓reduceIte, hc, hκQ_eq]
                  ring
                · simp [mt hiff.mp hc, hc]
              rw [hcomp, list_sum_finRange]
              by_cases hc : u.2.2.1 = c'.1
              · simp only [hc, ↓reduceIte, ← Finset.mul_sum, hp_mul_w]
              · simp [hc]
          have hsum_eq : (actLab.map fun u =>
              ((if u.1 = 0 then [] else (List.finRange (P.maxLevelIdx + 1)).map fun v =>
                (kappa W₀ * pCopy u.2.2 v * (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2)),
                  u.2.1, mkJumpIdx u.2.2)).map
                fun q => if q.2.2 = c' then q.1 else 0).sum).sum =
              ∑ c : P.CostIdx π.depth,
                (if sol.mass π c = 0 then 0 else binMassOf c actLab / sol.mass π c) *
                  (if c.1 = c'.1 then
                    (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ a : X ⊕ X,
                      (suppMatQ W a zCol.1 : ℝ) * sol.alloc πInt qstar c v a
                  else 0) := by
            have h1 : (actLab.map fun u =>
                ((if u.1 = 0 then [] else (List.finRange (P.maxLevelIdx + 1)).map fun v =>
                  (kappa W₀ * pCopy u.2.2 v * (u.1 * (wAlloc u.2.2 v / sol.mass π u.2.2)),
                    u.2.1, mkJumpIdx u.2.2)).map
                  fun q => if q.2.2 = c' then q.1 else 0).sum).sum =
                (actLab.map fun u =>
                  (if sol.mass π u.2.2 = 0 then 0 else u.1 / sol.mass π u.2.2) *
                    (if u.2.2.1 = c'.1 then
                      (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ a : X ⊕ X,
                        (suppMatQ W a zCol.1 : ℝ) * sol.alloc πInt qstar u.2.2 v a
                    else 0)).sum := by
              congr 1; exact List.map_congr_left hterm_eq
            rw [h1]
            have h2 : ∑ c : P.CostIdx π.depth,
                (if sol.mass π c = 0 then 0 else binMassOf c actLab / sol.mass π c) *
                  (if c.1 = c'.1 then
                    (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ a : X ⊕ X,
                      (suppMatQ W a zCol.1 : ℝ) * sol.alloc πInt qstar c v a
                  else 0) =
                (actLab.map fun u =>
                  ∑ c : P.CostIdx π.depth,
                    (if sol.mass π c = 0 then 0 else (if u.2.2 = c then u.1 else 0) / sol.mass π c) *
                      (if c.1 = c'.1 then
                        (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ a : X ⊕ X,
                          (suppMatQ W a zCol.1 : ℝ) * sol.alloc πInt qstar c v a
                      else 0)).sum := by
              rw [← finset_sum_list_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [list_sum_map_mul_right]
              congr 1
              split_ifs with hM0
              · symm; exact list_sum_map_eq_zero actLab _ fun _ _ => rfl
              · dsimp only [binMassOf]
                simp_rw [div_eq_mul_inv]
                rw [list_sum_map_mul_right]
            rw [h2]
            congr 1; refine List.map_congr_left fun u _ => ?_
            rw [Finset.sum_eq_single u.2.2]
            · simp
            · intro c _ hne; simp [hne.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum_eq, sol.jump_trans πInt qstar zCol c']
          refine Finset.sum_le_sum fun c _ => ?_
          have hterm_nn : 0 ≤ if c.1 = c'.1 then
              (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ a : X ⊕ X,
                (suppMatQ W a zCol.1 : ℝ) * sol.alloc πInt qstar c v a else 0 := by
            split_ifs
            · exact mul_nonneg (Rat.cast_nonneg.mpr (kappaQ_pos W).le)
                (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun a _ =>
                  mul_nonneg (Rat.cast_nonneg.mpr (suppMatQ_nonneg W a zCol.1))
                    (sol.alloc_nonneg πInt qstar c v a))
            · exact le_rfl
          have hratio_le : (if sol.mass π c = 0 then 0 else binMassOf c actLab / sol.mass π c) ≤ 1 := by
            split_ifs with hM0
            · exact zero_le_one
            · have hMpos : 0 < sol.mass π c := lt_of_le_of_ne (sol.mass_nonneg π c) (Ne.symm hM0)
              exact (div_le_one hMpos).mpr (hact_bin_le c)
          calc (if sol.mass π c = 0 then 0 else binMassOf c actLab / sol.mass π c) * _
              ≤ 1 * _ := mul_le_mul_of_nonneg_right hratio_le hterm_nn
            _ = _ := one_mul _
        · intro q hq hqpos
          dsimp only [jumpLab] at hq
          rw [List.mem_flatMap] at hq
          obtain ⟨u, hu, hq'⟩ := hq
          split_ifs at hq' with h0
          · simp at hq'
          · rw [List.mem_map] at hq'
            obtain ⟨v, _, rfl⟩ := hq'
            have hu0 := hnn u (hactLab_mem u hu).1
            have hupos : 0 < u.1 := lt_of_le_of_ne hu0 (Ne.symm h0)
            have hcost_u := hcost u (hactLab_mem u hu).1 hupos
            have hcost_eq : (P.costVal (mkJumpIdx u.2.2) : ℝ) = (P.costVal u.2.2 : ℝ) := rfl
            have hd_eq : (jumpChild.depth : ℝ) = (π.depth : ℝ) + 1 := by
              change ((π.depth + 1 : ℕ) : ℝ) = (π.depth : ℝ) + 1; push_cast; rfl
            rw [hcost_eq, hd_eq]
            have h1 : ((π.depth : ℝ) + 1) / (P.H : ℝ) = (π.depth : ℝ) / (P.H : ℝ) + 1 / (P.H : ℝ) := by ring
            rw [h1]
            have hCb_nn : 0 ≤ C_b := B_Y_nonneg W₀
            have hν_nn : (0 : ℝ) ≤ (P.ν : ℝ) := (Rat.cast_pos.mpr P.hν_pos).le
            have hinvH : 0 ≤ 1 / (P.H : ℝ) := div_nonneg zero_le_one hHpos.le
            nlinarith
  have hroot := hRec P.H le_rfl (DQNode.root P) (by simp) [(1, 0, ⟨0, Nat.succ_pos _⟩)]
    (by intro u hu; simp only [List.mem_singleton] at hu; rw [hu]; norm_num)
    (by
      intro c
      dsimp only [binMassOf]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hrm := sol.root_mass c
      have h0 : c.1 = 0 := by have := c.2; change c.1 < 0 * P.maxLevelIdx + 1 at this; omega
      have hceq : (⟨0, Nat.succ_pos _⟩ : P.CostIdx (DQNode.root P).depth) = c := Fin.ext h0.symm
      rw [hrm]
      simp only [hceq, h0, ↓reduceIte]
      exact le_rfl)
    (by
      intro u hu _
      simp only [List.mem_singleton] at hu
      rw [hu]
      simp [DQParams.costVal])
  simpa using hroot

/-- **`DY` (4) Upper Bound**: when `t ≤ 1`,
    `P_e P ≤ C_b + D * realTreeVal (kappa W₀) P.a_plus t P.H P.J P.S_int + 4 * P.ν`. -/
theorem P_e_le_realTreeVal_add (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    (ht1 : normSpParam W₀ ε hε0 hε1 ≤ 1)
    {e : ℚ} (P : DQParams (commonCopyDMC W₀ ε hε0 hε1) e) :
    P_e P ≤ B_Y W₀ + (-Real.log ε) *
      realTreeVal (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) P.H P.J (P.S_int : ℝ) +
      4 * (P.ν : ℝ) := by
  let W := commonCopyDMC W₀ ε hε0 hε1
  have hD_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  have ht0 : 0 ≤ normSpParam W₀ ε hε0 hε1 :=
    (div_nonneg zero_le_one (kappa_pos W₀).le).trans (one_div_kappa_le_normSpParam W₀ hε0 hε1)
  have hT_bounds := realTreeVal_bounds (κ := kappa W₀) (a_plus := (P.a_plus : ℝ))
    (t := normSpParam W₀ ε hε0 hε1) (H := P.H) (J := P.J) (S := (P.S_int : ℝ))
    P.H_pos (Rat.cast_nonneg.mpr P.a_plus_pos.le) (Nat.cast_nonneg _) ht0 ht1
  rw [P_e_eq_cast_P_eQ]
  let b : ℚ := P_eQ P
  obtain ⟨solQ⟩ := (DQFeasible_rat_iff_solution P b).mp (DQFeasible_rat_P_eQ P)
  obtain ⟨sol⟩ := (DQSolution_rat_iff_real P b).mp ⟨solQ⟩
  let b_tree : ℝ := ((b : ℝ) - B_Y W₀ - 4 * (P.ν : ℝ)) / (-Real.log ε)
  have htree := dqSolution_to_realTreeOK W₀ hε0 hε1 hfull P b sol (fun _ => (P.S_int : ℝ)) sol.mass_cap
  by_cases hb_nn : 0 ≤ b_tree
  · have hb_le1 : b_tree ≤ 1 := by
      have hub := P_e_le_max_B_Bstar W P
      rw [P_e_eq_cast_P_eQ, commonCopyDMC_B_star W₀ hε0 hε1 hfull] at hub
      have hB_le : (P.B_minus : ℝ) ≤ B_Y W₀ + (-Real.log ε) := by
        have hsp := spherePackingReal_eq_B_Y_add_mul_normSpParam W₀ hε0 hε1
        have := P.hB_le; nlinarith
      have hν_nn : (0 : ℝ) ≤ (P.ν : ℝ) := (Rat.cast_pos.mpr P.hν_pos).le
      have hmax : max (P.B_minus : ℝ) (B_Y W₀ + (-Real.log ε) + 4 * (P.ν : ℝ)) =
          B_Y W₀ + (-Real.log ε) + 4 * (P.ν : ℝ) := max_eq_right (by linarith)
      rw [hmax] at hub
      dsimp only [b_tree, b]
      exact (div_le_one hD_pos).mpr (by linarith)
    have hleT := le_realTreeVal_of_ok hb_nn hb_le1 htree
    have hmul := mul_le_mul_of_nonneg_left hleT hD_pos.le
    have hDb : (-Real.log ε) * b_tree = (b : ℝ) - B_Y W₀ - 4 * (P.ν : ℝ) :=
      mul_div_cancel₀ _ hD_pos.ne'
    linarith
  · push Not at hb_nn
    have hneg : (b : ℝ) - B_Y W₀ - 4 * (P.ν : ℝ) < 0 := by
      rcases div_neg_iff.mp hb_nn with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
    have hT0 : 0 ≤ realTreeVal (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) P.H P.J (P.S_int : ℝ) :=
      ht0.trans hT_bounds.1
    nlinarith

private noncomputable def liftPairActive {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (t b_tree : ℝ) (b_dq : ℚ)
    (pickLevel : Fin P.gridSize → ℝ → P.LevelIdx) {j : ℕ} (q : Fin P.gridSize) :
    List (ℝ × ℝ × ℝ × P.CostIdx j) → List (List (ℝ × ℝ)) →
    List (ℝ × ℝ × ℝ × P.CostIdx j × P.LevelIdx × ℝ)
  | [], _ => []
  | a :: rest, splits => by
    classical
    exact if isActiveParcel P.H t b_tree j (a.1, a.2.1) then
      match splits with
      | [] => []
      | parts :: spRest =>
        let s_act : ℝ := if P.isExited b_dq j a.2.2.2 then 0 else a.2.2.1
        let ρ : ℝ := if a.1 = 0 then 0 else s_act / a.1
        (parts.map fun wp => (wp.1, a.2.1, ρ * wp.1, a.2.2.2, pickLevel q wp.2, wp.2)) ++
          liftPairActive P t b_tree b_dq pickLevel q rest spRest
    else
      liftPairActive P t b_tree b_dq pickLevel q rest splits

private lemma liftPairActive_nil {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (t b_tree : ℝ) (b_dq : ℚ)
    (pickLevel : Fin P.gridSize → ℝ → P.LevelIdx) {j : ℕ} (q : Fin P.gridSize)
    (splits : List (List (ℝ × ℝ))) :
    liftPairActive P t b_tree b_dq pickLevel q (j := j) [] splits = [] := rfl

private lemma liftPairActive_cons_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (t b_tree : ℝ) (b_dq : ℚ)
    (pickLevel : Fin P.gridSize → ℝ → P.LevelIdx) {j : ℕ} (q : Fin P.gridSize)
    (a : ℝ × ℝ × ℝ × P.CostIdx j) (rest : List (ℝ × ℝ × ℝ × P.CostIdx j))
    (parts : List (ℝ × ℝ)) (spRest : List (List (ℝ × ℝ)))
    (hact : isActiveParcel P.H t b_tree j (a.1, a.2.1)) :
    liftPairActive P t b_tree b_dq pickLevel q (a :: rest) (parts :: spRest) =
      (let s_act : ℝ := if P.isExited b_dq j a.2.2.2 then 0 else a.2.2.1
       let ρ : ℝ := if a.1 = 0 then 0 else s_act / a.1
       (parts.map fun wp => (wp.1, a.2.1, ρ * wp.1, a.2.2.2, pickLevel q wp.2, wp.2)) ++
         liftPairActive P t b_tree b_dq pickLevel q rest spRest) := by
  conv_lhs => unfold liftPairActive
  dsimp only
  simp only [hact, ↓reduceIte]

private lemma liftPairActive_cons_neg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (t b_tree : ℝ) (b_dq : ℚ)
    (pickLevel : Fin P.gridSize → ℝ → P.LevelIdx) {j : ℕ} (q : Fin P.gridSize)
    (a : ℝ × ℝ × ℝ × P.CostIdx j) (rest : List (ℝ × ℝ × ℝ × P.CostIdx j))
    (splits : List (List (ℝ × ℝ)))
    (hact : ¬ isActiveParcel P.H t b_tree j (a.1, a.2.1)) :
    liftPairActive P t b_tree b_dq pickLevel q (a :: rest) splits =
      liftPairActive P t b_tree b_dq pickLevel q rest splits := by
  conv_lhs => unfold liftPairActive
  dsimp only
  simp only [hact, ↓reduceIte]

private noncomputable def liftChooseSplits {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (κ t b_tree : ℝ) (j l : ℕ)
    (items : List (ℝ × ℝ × ℝ × P.CostIdx j)) : List (List (ℝ × ℝ)) := by
  classical
  let act := activeParcels P.H t b_tree j (items.map fun a => (a.1, a.2.1))
  exact if h : ∃ splits : List (List (ℝ × ℝ)),
      List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) act splits ∧
      RealTreeOK κ (P.a_plus : ℝ) t b_tree P.H P.J (fun _ => (P.S_int : ℝ)) (P.H - (j + 1)) l
        (ordStepParcels P.H act splits) ∧
      RealTreeOK κ (P.a_plus : ℝ) t b_tree P.H P.J (fun _ => (P.S_int : ℝ)) (P.H - (j + 1)) (l + 1)
        (jumpStepParcels κ act splits)
    then Classical.choose h else []

private noncomputable def liftOrdStep {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (κ t b_tree : ℝ) (b_dq : ℚ)
    (pickLevel : Fin P.gridSize → ℝ → P.LevelIdx) {j : ℕ} (l : ℕ) (q : Fin P.gridSize)
    (items : List (ℝ × ℝ × ℝ × P.CostIdx j)) : List (ℝ × ℝ × ℝ × P.CostIdx (j + 1)) :=
  (liftPairActive P t b_tree b_dq pickLevel q items (liftChooseSplits P κ t b_tree j l items)).map fun r =>
    (r.1, r.2.1 + r.2.2.2.2.2 / (P.H : ℝ), r.2.2.1,
      ⟨r.2.2.2.1.1 + r.2.2.2.2.1.1, by
        have hc := r.2.2.2.1.2; have hv := r.2.2.2.2.1.2
        have : (j + 1) * P.maxLevelIdx = j * P.maxLevelIdx + P.maxLevelIdx := Nat.add_one_mul _ _
        omega⟩)

private noncomputable def liftJumpStep {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (κ t b_tree : ℝ) (b_dq : ℚ)
    (pickLevel : Fin P.gridSize → ℝ → P.LevelIdx) {j : ℕ} (l : ℕ) (q : Fin P.gridSize)
    (items : List (ℝ × ℝ × ℝ × P.CostIdx j)) : List (ℝ × ℝ × ℝ × P.CostIdx (j + 1)) :=
  (liftPairActive P t b_tree b_dq pickLevel q items (liftChooseSplits P κ t b_tree j l items)).map fun r =>
    (κ * r.2.2.2.2.2 * r.1, r.2.1, κ * r.2.2.2.2.2 * r.2.2.1,
      ⟨r.2.2.2.1.1, by
        have hc := r.2.2.2.1.2
        have : (j + 1) * P.maxLevelIdx = j * P.maxLevelIdx + P.maxLevelIdx := Nat.add_one_mul _ _
        omega⟩)

private noncomputable def liftStateOfPath {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (κ t b_tree : ℝ) (b_dq : ℚ)
    (pickLevel : Fin P.gridSize → ℝ → P.LevelIdx) :
    (j : ℕ) → (Fin j → DQEdge P.gridSize { y : Y // y ∈ ZCols W }) →
    List (ℝ × ℝ × ℝ × P.CostIdx j)
  | 0, _ => [(1, 0, 1, ⟨0, Nat.succ_pos _⟩)]
  | j + 1, p =>
      let pPrev := fun i : Fin j => p i.castSucc
      let prev := liftStateOfPath P κ t b_tree b_dq pickLevel j pPrev
      let lPrev := pathJumps pPrev
      match p (Fin.last j) with
      | (q, none) => liftOrdStep P κ t b_tree b_dq pickLevel lPrev q prev
      | (q, some _) => liftJumpStep P κ t b_tree b_dq pickLevel lPrev q prev

private lemma liftStateOfPath_snoc_none {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (κ t b_tree : ℝ) (b_dq : ℚ)
    (pickLevel : Fin P.gridSize → ℝ → P.LevelIdx) {j : ℕ}
    (p : Fin j → DQEdge P.gridSize { y : Y // y ∈ ZCols W }) (q : Fin P.gridSize) :
    liftStateOfPath P κ t b_tree b_dq pickLevel (j + 1) (snocSeq p (q, none)) =
      liftOrdStep P κ t b_tree b_dq pickLevel (pathJumps p) q
        (liftStateOfPath P κ t b_tree b_dq pickLevel j p) := by
  conv_lhs => unfold liftStateOfPath
  dsimp only
  have hprev : (fun i : Fin j => snocSeq p (q, none) i.castSucc) = p :=
    funext fun i => snocSeq_castSucc p (q, none) i
  have hlast : snocSeq p (q, none) (Fin.last j) = (q, none) := snocSeq_last p (q, none)
  rw [hprev, hlast]

private lemma liftStateOfPath_snoc_some {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (κ t b_tree : ℝ) (b_dq : ℚ)
    (pickLevel : Fin P.gridSize → ℝ → P.LevelIdx) {j : ℕ}
    (p : Fin j → DQEdge P.gridSize { y : Y // y ∈ ZCols W }) (q : Fin P.gridSize)
    (y : { y : Y // y ∈ ZCols W }) :
    liftStateOfPath P κ t b_tree b_dq pickLevel (j + 1) (snocSeq p (q, some y)) =
      liftJumpStep P κ t b_tree b_dq pickLevel (pathJumps p) q
        (liftStateOfPath P κ t b_tree b_dq pickLevel j p) := by
  conv_lhs => unfold liftStateOfPath
  dsimp only
  have hprev : (fun i : Fin j => snocSeq p (q, some y) i.castSucc) = p :=
    funext fun i => snocSeq_castSucc p (q, some y) i
  have hlast : snocSeq p (q, some y) (Fin.last j) = (q, some y) := snocSeq_last p (q, some y)
  rw [hprev, hlast]

/-- **Backward lift (`DY` §3): `RealTreeOK → DQSolution P ℝ b_dq`**. -/
theorem realTreeOK_to_dqSolution (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    {e : ℚ} (P : DQParams (commonCopyDMC W₀ ε hε0 hε1) e)
    (b_tree : ℝ)
    (hTree : RealTreeOK (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) b_tree
      P.H P.J (fun _ => (P.S_int : ℝ)) P.H 0 [(1, 0)])
    (b_dq : ℚ)
    (hb_dq : (b_dq : ℝ) ≤ B_Y W₀ + (-Real.log ε) * b_tree - (P.ν : ℝ) -
      B_Y W₀ * (P.J : ℝ) * (P.h : ℝ) - (e : ℝ)) :
    Nonempty (DQSolution P ℝ b_dq) := by
  classical
  let W := commonCopyDMC W₀ ε hε0 hε1
  let D : ℝ := -Real.log ε
  have hD_pos : 0 < D := neg_pos.mpr (Real.log_neg hε0 hε1)
  let C_b : ℝ := B_Y W₀
  let t : ℝ := normSpParam W₀ ε hε0 hε1
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hh_eq : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
  have hν_pos : (0 : ℝ) < (P.ν : ℝ) := Rat.cast_pos.mpr P.hν_pos
  have hκ_eq : kappa W = kappa W₀ := commonCopyDMC_kappa W₀ hε0 hε1
  have hκQ_eq : (kappaQ W : ℝ) = kappa W₀ := by change kappa W = kappa W₀; exact hκ_eq
  obtain ⟨π₀, _, hπ₀_mem, _, hπ₀_ge, _⟩ := B_Y_saddle W₀
  let clamp01 : ℝ → ℝ := fun p => min 1 (max 0 p)
  have hclamp0 : ∀ p, 0 ≤ clamp01 p := fun p => le_min zero_le_one (le_max_left 0 p)
  have hclamp1 : ∀ p, clamp01 p ≤ 1 := fun p => min_le_left 1 _
  have hclamp_eq : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → clamp01 p = p := fun hp0 hp1 => by
    dsimp only [clamp01]; rw [max_eq_right hp0, min_eq_right hp1]
  let Uof : ℝ → Simplex (X ⊕ X) := fun p => splitInput π₀ (clamp01 p) (hclamp0 p) (hclamp1 p)
  have hUof_core : ∀ p : ℝ, Uof p ∈ coreBalancedInputs W := fun p => by
    rw [mem_coreBalancedInputs_commonCopyDMC_iff W₀ hε0 hε1 hfull]
    dsimp only [Uof]; rw [mergeInput_splitInput]; exact hπ₀_mem
  let dHatOf : Fin P.gridSize → ℝ → ℝ := fun q p =>
    ∑ a : X ⊕ X, (P.dHatCoeff q a : ℝ) * Uof p a
  let pickLevel : Fin P.gridSize → ℝ → P.LevelIdx := fun q p =>
    ⟨min (Nat.ceil (max 0 (dHatOf q p) / (P.ν : ℝ))) P.maxLevelIdx,
      Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hpick_props : ∀ (q : Fin P.gridSize) (p : ℝ),
      |dHatOf q p - (P.levelVal (pickLevel q p) : ℝ)| ≤ 2 * (P.ν : ℝ) ∧
      C_b + D * clamp01 p - (P.ν : ℝ) ≤ (P.levelVal (pickLevel q p) : ℝ) := by
    intro q p
    have hQgrid := P.hGrid_QSet q
    have hdiv_eq := commonCopyDMC_divCost_decomp W₀ hε0 hε1 (Uof p) hQgrid
    have hU_merge : mergeInput (Uof p) = π₀ := mergeInput_splitInput π₀ _ _ _
    have hU_copy : copyFrac (Uof p) = clamp01 p := copyFrac_splitInput π₀ _ _ _
    rw [hU_merge, hU_copy] at hdiv_eq
    have hdiv_ge : C_b + D * clamp01 p ≤ divCost W (Uof p) (P.gridQ q).toSimplex := by
      have h1 := hπ₀_ge (restrictOptOutput W₀ hε0 hε1 hQgrid) (restrictOptOutput_mem W₀ hε0 hε1 hQgrid)
      linarith
    have hdiv_nn : 0 ≤ divCost W (Uof p) (P.gridQ q).toSimplex := divCost_nonneg W (Uof p) hQgrid
    have hdiv_leL : divCost W (Uof p) (P.gridQ q).toSimplex ≤ W.L := divCost_le_L W (Uof p) hQgrid
    have happrox := abs_le.mp (P.hdHat_approx q (Uof p) (hUof_core p))
    have hd_lb : -(P.ν : ℝ) ≤ dHatOf q p := by dsimp only [dHatOf]; linarith
    have hd_cb : C_b + D * clamp01 p - (P.ν : ℝ) ≤ dHatOf q p := by dsimp only [dHatOf]; linarith
    have hd_ub : dHatOf q p ≤ W.L + (P.ν : ℝ) := by dsimp only [dHatOf]; linarith
    have hν_small : (P.ν : ℝ) < 1 := by
      have h1 : (P.ν : ℝ) ≤ (e : ℝ) / 10 := by
        have := Rat.cast_le (K := ℝ).mpr P.hν_le; simpa using this
      have h2 : (e : ℝ) < 1 / 100 := by
        have := Rat.cast_lt (K := ℝ).mpr P.he_small; simpa using this
      linarith
    have hC_gt : W.L + 2 * (P.ν : ℝ) < (P.C_int : ℝ) := by
      have hC := P.hC_int
      linarith [R0_nonneg W, Nat.cast_nonneg (α := ℝ) (Fintype.card (X ⊕ X)),
        Nat.cast_nonneg (α := ℝ) (Fintype.card (Option Y))]
    have hceil_le : Nat.ceil (max 0 (dHatOf q p) / (P.ν : ℝ)) ≤ P.maxLevelIdx := by
      have hval_lt : max 0 (dHatOf q p) / (P.ν : ℝ) + 1 ≤ (P.C_int : ℝ) / (P.ν : ℝ) := by
        rw [← div_self hν_pos.ne', ← add_div, div_le_div_iff_of_pos_right hν_pos]
        have hmax_le : max 0 (dHatOf q p) ≤ W.L + (P.ν : ℝ) :=
          max_le (by linarith [W.L_nonneg]) hd_ub
        linarith
      have hceil_lt : (Nat.ceil (max 0 (dHatOf q p) / (P.ν : ℝ)) : ℝ) < (P.C_int : ℝ) / (P.ν : ℝ) := by
        have h1 : (Nat.ceil (max 0 (dHatOf q p) / (P.ν : ℝ)) : ℝ) <
            max 0 (dHatOf q p) / (P.ν : ℝ) + 1 :=
          Nat.ceil_lt_add_one (div_nonneg (le_max_left 0 _) hν_pos.le)
        linarith
      have hceil_leQ : (Nat.ceil (max 0 (dHatOf q p) / (P.ν : ℝ)) : ℚ) ≤ (P.C_int : ℚ) / P.ν := by
        have hcast : ((Nat.ceil (max 0 (dHatOf q p) / (P.ν : ℝ)) : ℚ) : ℝ) ≤
            (((P.C_int : ℚ) / P.ν : ℚ) : ℝ) := by
          push_cast; exact hceil_lt.le
        exact Rat.cast_le.mp hcast
      unfold DQParams.maxLevelIdx
      exact Nat.le_floor hceil_leQ
    have hlev_eq : (P.levelVal (pickLevel q p) : ℝ) =
        (Nat.ceil (max 0 (dHatOf q p) / (P.ν : ℝ)) : ℝ) * (P.ν : ℝ) := by
      simp only [DQParams.levelVal, pickLevel, min_eq_left hceil_le, Rat.cast_mul, Rat.cast_natCast]
    have hlev_ge : max 0 (dHatOf q p) ≤ (P.levelVal (pickLevel q p) : ℝ) := by
      rw [hlev_eq]
      exact (div_le_iff₀ hν_pos).mp (Nat.le_ceil _)
    have hlev_lt : (P.levelVal (pickLevel q p) : ℝ) < max 0 (dHatOf q p) + (P.ν : ℝ) := by
      rw [hlev_eq]
      have h1 := Nat.ceil_lt_add_one (div_nonneg (le_max_left 0 (dHatOf q p)) hν_pos.le)
      have hmul := mul_lt_mul_of_pos_right h1 hν_pos
      have hrew : (max 0 (dHatOf q p) / (P.ν : ℝ) + 1) * (P.ν : ℝ) = max 0 (dHatOf q p) + (P.ν : ℝ) := by
        field_simp [hν_pos.ne']
      linarith
    constructor
    · rw [abs_le]
      by_cases hd0 : 0 ≤ dHatOf q p
      · rw [max_eq_right hd0] at hlev_ge hlev_lt
        constructor <;> linarith
      · push Not at hd0
        rw [max_eq_left hd0.le] at hlev_ge hlev_lt
        constructor <;> linarith
    · exact hd_cb.trans ((le_max_right 0 _).trans hlev_ge)
  have hlift_exit : ∀ {j l : ℕ} (_hj : j ≤ P.H) (_hl : l ≤ P.J) {x : ℝ} {c : P.CostIdx j},
      ((j - l : ℕ) : ℝ) * (P.h : ℝ) * C_b + D * x - (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) ≤ (P.costVal c : ℝ) →
      ¬ isActiveParcel P.H t b_tree j (0, x) →
      P.isExited b_dq j c = true := by
    intro j l hj hl x c hcost hnot
    unfold isActiveParcel at hnot
    push Not at hnot
    have hs0 : 0 ≤ (j : ℝ) / (P.H : ℝ) := div_nonneg (Nat.cast_nonneg j) hHpos.le
    have hs1 : (j : ℝ) / (P.H : ℝ) ≤ 1 := (div_le_one hHpos).mpr (Nat.cast_le.mpr hj)
    have hCb_nn : 0 ≤ C_b := B_Y_nonneg W₀
    have hcost_lo : ((j : ℝ) / (P.H : ℝ)) * C_b + D * x - (P.ν : ℝ) -
        C_b * (P.J : ℝ) * (P.h : ℝ) ≤ (P.costVal c : ℝ) := by
      have hjl : (j : ℝ) - (l : ℝ) ≤ ((j - l : ℕ) : ℝ) := by
        by_cases hlj : l ≤ j
        · rw [Nat.cast_sub hlj]
        · push Not at hlj
          have h1 : (j : ℝ) - (l : ℝ) ≤ 0 := by
            have : (j : ℝ) < (l : ℝ) := Nat.cast_lt.mpr hlj
            linarith
          exact h1.trans (Nat.cast_nonneg _)
      have hlJ : (l : ℝ) ≤ (P.J : ℝ) := Nat.cast_le.mpr hl
      have hh_nn : (0 : ℝ) ≤ (P.h : ℝ) := Rat.cast_nonneg.mpr P.h_pos.le
      have h1 : ((j : ℝ) / (P.H : ℝ)) * C_b - C_b * (P.J : ℝ) * (P.h : ℝ) ≤
          ((j - l : ℕ) : ℝ) * (P.h : ℝ) * C_b := by
        have hrew : ((j : ℝ) / (P.H : ℝ)) * C_b = (j : ℝ) * (P.h : ℝ) * C_b := by rw [hh_eq]; ring
        rw [hrew]
        have hmul1 : ((j : ℝ) - (l : ℝ)) * (P.h : ℝ) * C_b ≤ ((j - l : ℕ) : ℝ) * (P.h : ℝ) * C_b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjl hh_nn) hCb_nn
        have hmul2 : C_b * (l : ℝ) * (P.h : ℝ) ≤ C_b * (P.J : ℝ) * (P.h : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlJ hCb_nn) hh_nn
        linarith
      have h2 : (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) ≤ (P.ν : ℝ) := by
        have hjh : (j : ℝ) * (P.h : ℝ) ≤ 1 := by rw [hh_eq]; simpa [div_eq_mul_inv] using hs1
        nlinarith
      linarith
    have hht : C_b + D * t - (e : ℝ) ≤ (P.B_minus : ℝ) := by
      have hsp := spherePackingReal_eq_B_Y_add_mul_normSpParam W₀ hε0 hε1
      have ha := P.hB_approx
      dsimp only [C_b, D, t] at *; linarith
    have he0 : (0 : ℝ) ≤ (e : ℝ) := (Rat.cast_pos.mpr P.he_pos).le
    have hcl := RateChecks.Endpoint.copy_lift hcost_lo hs0 hs1 hD_pos.le he0 hnot hht
    have hleR : (b_dq : ℝ) ≤ (P.costVal c : ℝ) + (1 - (j : ℝ) * (P.h : ℝ)) * (P.B_minus : ℝ) := by
      have hrew : (j : ℝ) * (P.h : ℝ) = (j : ℝ) / (P.H : ℝ) := by rw [hh_eq]; ring
      rw [hrew]; linarith
    have hleQ : b_dq ≤ P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus := by
      have hcast : (b_dq : ℝ) ≤ ((P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus : ℚ) : ℝ) := by
        simpa using hleR
      exact Rat.cast_le.mp hcast
    unfold DQParams.isExited
    simp [hleQ]
  let LiftInv (j l : ℕ) (items : List (ℝ × ℝ × ℝ × P.CostIdx j)) : Prop :=
    RealTreeOK (kappa W₀) (P.a_plus : ℝ) t b_tree P.H P.J (fun _ => (P.S_int : ℝ))
      (P.H - j) l (items.map fun a => (a.1, a.2.1)) ∧
    (∀ a ∈ items, 0 ≤ a.2.2.1 ∧ a.2.2.1 ≤ a.1) ∧
    (∀ a ∈ items, 0 < a.2.2.1 →
      ((j - l : ℕ) : ℝ) * (P.h : ℝ) * C_b + D * a.2.1 - (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) ≤
        (P.costVal a.2.2.2 : ℝ))
  have hpair_props : ∀ {j l : ℕ} (hj : j < P.H) (hl : l < P.J) (q : Fin P.gridSize)
      (items : List (ℝ × ℝ × ℝ × P.CostIdx j)) (splits : List (List (ℝ × ℝ)))
      (hbd : ∀ a ∈ items, 0 ≤ a.2.2.1 ∧ a.2.2.1 ≤ a.1)
      (hcost : ∀ a ∈ items, 0 < a.2.2.1 →
        ((j - l : ℕ) : ℝ) * (P.h : ℝ) * C_b + D * a.2.1 - (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) ≤
          (P.costVal a.2.2.2 : ℝ))
      (hval : List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts)
        (activeParcels P.H t b_tree j (items.map fun a => (a.1, a.2.1))) splits),
      let sub := liftPairActive P t b_tree b_dq pickLevel q items splits
      (sub.map fun r => (r.1, r.2.1 + r.2.2.2.2.2 / (P.H : ℝ))) =
        ordStepParcels P.H (activeParcels P.H t b_tree j (items.map fun a => (a.1, a.2.1))) splits ∧
      (sub.map fun r => (kappa W₀ * r.2.2.2.2.2 * r.1, r.2.1)) =
        jumpStepParcels (kappa W₀) (activeParcels P.H t b_tree j (items.map fun a => (a.1, a.2.1))) splits ∧
      (∀ r ∈ sub, 0 ≤ r.2.2.1 ∧ r.2.2.1 ≤ r.1 ∧ 0 ≤ r.2.2.2.2.2 ∧ r.2.2.2.2.2 ≤ 1 ∧
        r.2.2.2.2.1 = pickLevel q r.2.2.2.2.2 ∧
        (0 < r.2.2.1 →
          ((j - l : ℕ) : ℝ) * (P.h : ℝ) * C_b + D * r.2.1 - (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) ≤
            (P.costVal r.2.2.2.1 : ℝ))) ∧
      (∀ c : P.CostIdx j,
        (sub.map fun r => if r.2.2.2.1 = c then r.2.2.1 else 0).sum =
        (items.map fun a => if a.2.2.2 = c then (P.activeCoeff b_dq j c : ℝ) * a.2.2.1 else 0).sum) := by
    intro j l hj hl q items
    induction items with
    | nil =>
      intro splits _ _ hval
      cases hval with
      | nil =>
        refine ⟨rfl, rfl, fun _ h => by rw [liftPairActive_nil] at h; simp at h,
          fun c => by rw [liftPairActive_nil]; simp⟩
    | cons a rest ih =>
      intro splits hbd hcost hval
      have ha_bd := hbd a List.mem_cons_self
      have hrest_bd : ∀ b ∈ rest, 0 ≤ b.2.2.1 ∧ b.2.2.1 ≤ b.1 :=
        fun b hb => hbd b (List.mem_cons_of_mem a hb)
      have hrest_cost : ∀ b ∈ rest, 0 < b.2.2.1 →
          ((j - l : ℕ) : ℝ) * (P.h : ℝ) * C_b + D * b.2.1 - (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) ≤
            (P.costVal b.2.2.2 : ℝ) :=
        fun b hb => hcost b (List.mem_cons_of_mem a hb)
      simp only [List.map_cons] at hval ⊢
      by_cases hact : isActiveParcel P.H t b_tree j (a.1, a.2.1)
      · rw [activeParcels_cons_pos hact] at hval ⊢
        cases hval with
        | @cons _ parts _ spRest hhead htail =>
          obtain ⟨hord_t, hjump_t, hmem_t, hcons_t⟩ := ih spRest hrest_bd hrest_cost htail
          let s_act : ℝ := if P.isExited b_dq j a.2.2.2 then 0 else a.2.2.1
          let ρ : ℝ := if a.1 = 0 then 0 else s_act / a.1
          have hs_act_nn : 0 ≤ s_act := by dsimp only [s_act]; split_ifs; exact le_rfl; exact ha_bd.1
          have hs_act_le : s_act ≤ a.1 := by
            dsimp only [s_act]; split_ifs; exact ha_bd.1.trans ha_bd.2; exact ha_bd.2
          have hρ0 : 0 ≤ ρ := by
            dsimp only [ρ]; split_ifs; exact le_rfl; exact div_nonneg hs_act_nn (ha_bd.1.trans ha_bd.2)
          have hρ1 : ρ ≤ 1 := by
            dsimp only [ρ]; split_ifs with hz
            · exact zero_le_one
            · exact (div_le_one (lt_of_le_of_ne (ha_bd.1.trans ha_bd.2) (Ne.symm hz))).mpr hs_act_le
          have hρ_mul : ρ * a.1 = s_act := by
            dsimp only [ρ]; split_ifs with hz
            · have hs0 : s_act = 0 := le_antisymm (hs_act_le.trans (le_of_eq hz)) hs_act_nn
              simp [hs0]
            · exact div_mul_cancel₀ s_act hz
          have hsub_eq := liftPairActive_cons_pos P t b_tree b_dq pickLevel q a rest parts spRest hact
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hsub_eq, List.map_append, hord_t]
            simp only [ordStepParcels, List.zip_cons_cons, List.flatMap_cons, List.map_map, Function.comp_def]
          · rw [hsub_eq, List.map_append, hjump_t]
            simp only [jumpStepParcels, List.zip_cons_cons, List.flatMap_cons, List.map_map, Function.comp_def]
          · intro r hr
            rw [hsub_eq, List.mem_append] at hr
            rcases hr with hr1 | hr2
            · rw [List.mem_map] at hr1
              obtain ⟨wp, hwp, rfl⟩ := hr1
              obtain ⟨hw0, hp0, hp1⟩ := hhead.1 wp hwp
              refine ⟨mul_nonneg hρ0 hw0, by nlinarith, hp0, hp1, rfl, fun hpos => ?_⟩
              have ha_pos : 0 < a.2.2.1 := by
                by_contra hle
                have ha0 : a.2.2.1 = 0 := le_antisymm (not_lt.mp hle) ha_bd.1
                have hs0 : s_act = 0 := by dsimp only [s_act]; split_ifs <;> linarith
                have hρ_z : ρ = 0 := by dsimp only [ρ]; split_ifs <;> simp [hs0]
                dsimp only at hpos
                change ρ * wp.1 > 0 at hpos
                rw [hρ_z, zero_mul] at hpos
                exact lt_irrefl 0 hpos
              exact hcost a List.mem_cons_self ha_pos
            · exact hmem_t r hr2
          · intro c
            rw [hsub_eq, List.map_append, List.sum_append, hcons_t c, List.sum_cons]
            congr 1
            rw [List.map_map]
            by_cases hac : a.2.2.2 = c
            · subst hac
              have hcomp : ((fun r : ℝ × ℝ × ℝ × P.CostIdx j × P.LevelIdx × ℝ =>
                  if r.2.2.2.1 = a.2.2.2 then r.2.2.1 else 0) ∘
                  fun wp : ℝ × ℝ => (wp.1, a.2.1, ρ * wp.1, a.2.2.2, pickLevel q wp.2, wp.2)) =
                  fun wp : ℝ × ℝ => ρ * wp.1 := by funext wp; simp
              rw [hcomp, list_sum_map_mul_left, hhead.2, hρ_mul]
              simp only [↓reduceIte, s_act, DQParams.activeCoeff]
              split_ifs <;> simp
            · simp only [hac, ↓reduceIte]
              exact list_sum_map_eq_zero parts _ fun wp _ => by simp [hac]
      · rw [activeParcels_cons_neg hact] at hval ⊢
        obtain ⟨hord_t, hjump_t, hmem_t, hcons_t⟩ := ih splits hrest_bd hrest_cost hval
        have hsub_eq := liftPairActive_cons_neg P t b_tree b_dq pickLevel q a rest splits hact
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hsub_eq]; exact hord_t
        · rw [hsub_eq]; exact hjump_t
        · intro r hr; rw [hsub_eq] at hr; exact hmem_t r hr
        · intro c
          rw [hsub_eq, hcons_t c, List.sum_cons]
          have hhead0 : (if a.2.2.2 = c then (P.activeCoeff b_dq j c : ℝ) * a.2.2.1 else 0) = 0 := by
            by_cases hac : a.2.2.2 = c
            · subst hac
              rcases eq_or_lt_of_le ha_bd.1 with h0 | hapos
              · simp [← h0]
              · have hex := hlift_exit hj.le hl.le (hcost a List.mem_cons_self hapos) hact
                simp [DQParams.activeCoeff, hex]
            · simp [hac]
          rw [hhead0, zero_add]
  have hstep_ok : ∀ {j l : ℕ} (hj : j < P.H) (hl : l < P.J) (q : Fin P.gridSize)
      (items : List (ℝ × ℝ × ℝ × P.CostIdx j)) (hinv : LiftInv j l items),
      let sub := liftPairActive P t b_tree b_dq pickLevel q items
        (liftChooseSplits P (kappa W₀) t b_tree j l items)
      LiftInv (j + 1) l (liftOrdStep P (kappa W₀) t b_tree b_dq pickLevel l q items) ∧
      LiftInv (j + 1) (l + 1) (liftJumpStep P (kappa W₀) t b_tree b_dq pickLevel l q items) ∧
      (∀ r ∈ sub, 0 ≤ r.2.2.1 ∧ 0 ≤ r.2.2.2.2.2 ∧ r.2.2.2.2.2 ≤ 1 ∧
        r.2.2.2.2.1 = pickLevel q r.2.2.2.2.2) ∧
      (∀ c : P.CostIdx j,
        (sub.map fun r => if r.2.2.2.1 = c then r.2.2.1 else 0).sum =
        (items.map fun a => if a.2.2.2 = c then (P.activeCoeff b_dq j c : ℝ) * a.2.2.1 else 0).sum) := by
    intro j l hj hl q items hinv
    have hrem : P.H - j = (P.H - (j + 1)) + 1 := by omega
    have hRT' : RealTreeOK (kappa W₀) (P.a_plus : ℝ) t b_tree P.H P.J (fun _ => (P.S_int : ℝ))
        ((P.H - (j + 1)) + 1) l (items.map fun a => (a.1, a.2.1)) := hrem ▸ hinv.1
    have hsub_eq : P.H - ((P.H - (j + 1)) + 1) = j := by omega
    have hex : ∃ splits : List (List (ℝ × ℝ)),
        List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts)
          (activeParcels P.H t b_tree j (items.map fun a => (a.1, a.2.1))) splits ∧
        RealTreeOK (kappa W₀) (P.a_plus : ℝ) t b_tree P.H P.J (fun _ => (P.S_int : ℝ)) (P.H - (j + 1)) l
          (ordStepParcels P.H (activeParcels P.H t b_tree j (items.map fun a => (a.1, a.2.1))) splits) ∧
        RealTreeOK (kappa W₀) (P.a_plus : ℝ) t b_tree P.H P.J (fun _ => (P.S_int : ℝ)) (P.H - (j + 1)) (l + 1)
          (jumpStepParcels (kappa W₀) (activeParcels P.H t b_tree j (items.map fun a => (a.1, a.2.1))) splits) := by
      have h := hRT'.2 hl
      rw [hsub_eq] at h
      exact h
    have hchoose : liftChooseSplits P (kappa W₀) t b_tree j l items = Classical.choose hex := by
      unfold liftChooseSplits
      simp only [hex, ↓reduceDIte]
    obtain ⟨hval, hordRT, hjumpRT⟩ := hchoose ▸ Classical.choose_spec hex
    obtain ⟨hord_eq, hjump_eq, hmem, hcons⟩ := hpair_props hj hl q items _ hinv.2.1 hinv.2.2 hval
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, hcons⟩
    · have hm : ((liftOrdStep P (kappa W₀) t b_tree b_dq pickLevel l q items).map fun a => (a.1, a.2.1)) =
          ordStepParcels P.H (activeParcels P.H t b_tree j (items.map fun a => (a.1, a.2.1)))
            (liftChooseSplits P (kappa W₀) t b_tree j l items) := by
        unfold liftOrdStep; rw [List.map_map]; exact hord_eq
      rw [hm]; exact hordRT
    · intro a ha
      unfold liftOrdStep at ha
      rw [List.mem_map] at ha
      obtain ⟨r, hr, rfl⟩ := ha
      exact ⟨(hmem r hr).1, (hmem r hr).2.1⟩
    · intro a ha hapos
      unfold liftOrdStep at ha
      rw [List.mem_map] at ha
      obtain ⟨r, hr, rfl⟩ := ha
      obtain ⟨_, _, hp0, hp1, hv_eq, hcost_r⟩ := hmem r hr
      have hcr := hcost_r hapos
      have hlev := (hpick_props q r.2.2.2.2.2).2
      rw [← hv_eq, hclamp_eq hp0 hp1] at hlev
      have hcost_add : (P.costVal (⟨r.2.2.2.1.1 + r.2.2.2.2.1.1, by
          have hc := r.2.2.2.1.2; have hv := r.2.2.2.2.1.2
          have : (j + 1) * P.maxLevelIdx = j * P.maxLevelIdx + P.maxLevelIdx := Nat.add_one_mul _ _
          omega⟩ : P.CostIdx (j + 1)) : ℝ) =
          (P.costVal r.2.2.2.1 : ℝ) + (P.h : ℝ) * (P.levelVal r.2.2.2.2.1 : ℝ) := by
        simp only [DQParams.costVal, DQParams.levelVal, Rat.cast_mul, Rat.cast_natCast]
        push_cast; ring
      dsimp only
      rw [hcost_add]
      have hsub_succ : (((j + 1) - l : ℕ) : ℝ) ≤ ((j - l : ℕ) : ℝ) + 1 := by
        by_cases hlj : l ≤ j
        · have : j + 1 - l = (j - l) + 1 := by omega
          rw [this]; push_cast; rfl
        · push Not at hlj
          have h1 : j + 1 - l ≤ 1 := by omega
          have h1R : (((j + 1) - l : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h1
          linarith [Nat.cast_nonneg (α := ℝ) (j - l)]
      have hh_nn : (0 : ℝ) ≤ (P.h : ℝ) := Rat.cast_nonneg.mpr P.h_pos.le
      have hmul_lev := mul_le_mul_of_nonneg_left hlev hh_nn
      have hmul_cb : (((j + 1) - l : ℕ) : ℝ) * (P.h : ℝ) * C_b ≤
          (((j - l : ℕ) : ℝ) + 1) * (P.h : ℝ) * C_b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub_succ hh_nn) (B_Y_nonneg W₀)
      have hD_rew : D * (r.2.1 + r.2.2.2.2.2 / (P.H : ℝ)) = D * r.2.1 + (P.h : ℝ) * (D * r.2.2.2.2.2) := by
        rw [hh_eq]; ring
      rw [hD_rew]
      push_cast
      linarith
    · have hm : ((liftJumpStep P (kappa W₀) t b_tree b_dq pickLevel l q items).map fun a => (a.1, a.2.1)) =
          jumpStepParcels (kappa W₀) (activeParcels P.H t b_tree j (items.map fun a => (a.1, a.2.1)))
            (liftChooseSplits P (kappa W₀) t b_tree j l items) := by
        unfold liftJumpStep; rw [List.map_map]; exact hjump_eq
      rw [hm]; exact hjumpRT
    · intro a ha
      unfold liftJumpStep at ha
      rw [List.mem_map] at ha
      obtain ⟨r, hr, rfl⟩ := ha
      obtain ⟨hr0, hr1, hp0, _, _, _⟩ := hmem r hr
      have hkp : 0 ≤ kappa W₀ * r.2.2.2.2.2 := mul_nonneg (kappa_pos W₀).le hp0
      exact ⟨mul_nonneg hkp hr0, mul_le_mul_of_nonneg_left hr1 hkp⟩
    · intro a ha hapos
      unfold liftJumpStep at ha
      rw [List.mem_map] at ha
      obtain ⟨r, hr, rfl⟩ := ha
      obtain ⟨hr0, _, hp0, _, _, hcost_r⟩ := hmem r hr
      have hrpos : 0 < r.2.2.1 := by
        by_contra hle
        have h0 : r.2.2.1 = 0 := le_antisymm (not_lt.mp hle) hr0
        dsimp only at hapos; rw [h0, mul_zero] at hapos; exact lt_irrefl 0 hapos
      have hcr := hcost_r hrpos
      have hsub_eq' : (j + 1) - (l + 1) = j - l := Nat.succ_sub_succ j l
      have hcost_eq : (P.costVal (⟨r.2.2.2.1.1, by
          have hc := r.2.2.2.1.2
          have : (j + 1) * P.maxLevelIdx = j * P.maxLevelIdx + P.maxLevelIdx := Nat.add_one_mul _ _
          omega⟩ : P.CostIdx (j + 1)) : ℝ) = (P.costVal r.2.2.2.1 : ℝ) := rfl
      dsimp only
      rw [hsub_eq', hcost_eq]
      have hhν : 0 ≤ (P.h : ℝ) * (P.ν : ℝ) := mul_nonneg (Rat.cast_nonneg.mpr P.h_pos.le) hν_pos.le
      push_cast
      linarith
    · intro r hr
      obtain ⟨h1, _, h3, h4, h5, _⟩ := hmem r hr
      exact ⟨h1, h3, h4, h5⟩
  -- Separate invariant induction on `liftStateOfPath`.
  have hpath_inv : ∀ (j : ℕ) (p : Fin j → DQEdge P.gridSize { o : Option Y // o ∈ ZCols W }),
      IsValidDQPath P.H P.J p →
      LiftInv j (pathJumps p) (liftStateOfPath P (kappa W₀) t b_tree b_dq pickLevel j p) := by
    intro j
    induction j with
    | zero =>
      intro p _
      have hp0 : pathJumps p = 0 := by
        unfold pathJumps
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _; exact Fin.elim0 s
      rw [hp0]
      unfold liftStateOfPath
      refine ⟨by simpa using hTree, ?_, ?_⟩
      · intro a ha; simp only [List.mem_singleton] at ha; rw [ha]; exact ⟨zero_le_one, le_rfl⟩
      · intro a ha _; simp only [List.mem_singleton] at ha; rw [ha]; simp [DQParams.costVal]
    | succ j ih =>
      intro p hvalid
      let pPrev : Fin j → DQEdge P.gridSize { o : Option Y // o ∈ ZCols W } := fun i => p i.castSucc
      have hprev_valid : IsValidDQPath P.H P.J pPrev := by
        refine ⟨Nat.le_of_succ_le hvalid.1, fun k hk => ?_⟩
        have hlt := hvalid.2 k (lt_trans hk (Nat.lt_succ_self j))
        have hcard : (Finset.univ.filter (fun s : Fin j => s.1 < k ∧ (pPrev s).2.isSome)).card =
            (Finset.univ.filter (fun s : Fin (j + 1) => s.1 < k ∧ (p s).2.isSome)).card := by
          refine Finset.card_bij (fun s _ => s.castSucc) ?_ ?_ ?_
          · intro s hs
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          · intro s₁ _ s₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
          · intro s hs
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
            refine ⟨⟨s.1, lt_trans h1 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, Fin.ext rfl⟩
        rw [hcard]; exact hlt
      have hl_prev : pathJumps pPrev < P.J := by
        have hlt := hvalid.2 j (Nat.lt_succ_self j)
        have hcard : pathJumps pPrev =
            (Finset.univ.filter (fun s : Fin (j + 1) => s.1 < j ∧ (p s).2.isSome)).card := by
          unfold pathJumps
          refine Finset.card_bij (fun s _ => s.castSucc) ?_ ?_ ?_
          · intro s hs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, (Finset.mem_filter.mp hs).2⟩
          · intro s₁ _ s₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
          · intro s hs
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
            refine ⟨⟨s.1, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, Fin.ext rfl⟩
        rw [hcard]; exact hlt
      have hprev_inv := ih pPrev hprev_valid
      have hj_lt : j < P.H := hvalid.1
      have hsplit_jumps : pathJumps p = pathJumps pPrev + if (p (Fin.last j)).2.isSome then 1 else 0 := by
        unfold pathJumps
        let S := Finset.univ.filter (fun s : Fin (j + 1) => (p s).2.isSome)
        have herase : (S.erase (Fin.last j)).card =
            (Finset.univ.filter (fun i : Fin j => (pPrev i).2.isSome)).card := by
          refine Finset.card_bij (fun s hs =>
            have hne : s ≠ Fin.last j := Finset.ne_of_mem_erase hs
            ⟨s.1, by have := s.2; have : s.1 ≠ j := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_
          · intro s hs
            have hne : s ≠ Fin.last j := Finset.ne_of_mem_erase hs
            have hsome := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).2
            have hlt : s.1 < j := by have := s.2; have : s.1 ≠ j := fun h => hne (Fin.ext h); omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [pPrev] using hsome⟩
          · intro s₁ _ s₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
          · intro i hi
            have hsome := (Finset.mem_filter.mp hi).2
            refine ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome⟩⟩, Fin.ext rfl⟩
        by_cases hlast : (p (Fin.last j)).2.isSome
        · have hmem : Fin.last j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
          have hadd := Finset.card_erase_add_one hmem
          change S.card = _ + _
          simp only [hlast, ↓reduceIte]; omega
        · have hnot : Fin.last j ∉ S := by simp [S, hlast]
          have her : S.erase (Fin.last j) = S := Finset.erase_eq_of_notMem hnot
          have h0 : (if (p (Fin.last j)).2.isSome then 1 else 0) = 0 := by simp [hlast]
          change S.card = _ + _
          rw [h0, add_zero, ← her]; exact herase
      unfold liftStateOfPath
      dsimp only
      cases hlast : p (Fin.last j) with
      | mk q opt =>
        cases opt with
        | none =>
          have hjp : pathJumps p = pathJumps pPrev := by rw [hsplit_jumps, hlast]; simp
          rw [hjp]
          exact (hstep_ok hj_lt hl_prev q _ hprev_inv).1
        | some y =>
          have hjp : pathJumps p = pathJumps pPrev + 1 := by rw [hsplit_jumps, hlast]; simp
          rw [hjp]
          exact (hstep_ok hj_lt hl_prev q _ hprev_inv).2.1
  let nodeItems (π : DQNode P) : List (ℝ × ℝ × ℝ × P.CostIdx π.depth) :=
    liftStateOfPath P (kappa W₀) t b_tree b_dq pickLevel π.depth π.1.2
  have hnode_inv : ∀ π : DQNode P, LiftInv π.depth π.jumps (nodeItems π) :=
    fun π => hpath_inv π.depth π.1.2 π.2
  let nodeSub (π : DQInternalNode P) (q : Fin P.gridSize) :=
    liftPairActive P t b_tree b_dq pickLevel q (nodeItems π.1)
      (liftChooseSplits P (kappa W₀) t b_tree π.1.depth π.1.jumps (nodeItems π.1))
  have hactive_mass_le : ∀ (π : DQNode P),
      (∑ c : P.CostIdx π.depth, (P.activeCoeff b_dq π.depth c : ℝ) *
        ((nodeItems π).map fun a => if a.2.2.2 = c then a.2.2.1 else 0).sum) ≤
      parcelMass (activeParcels P.H t b_tree π.depth ((nodeItems π).map fun a => (a.1, a.2.1))) := by
    intro π
    have hinv := hnode_inv π
    have hrew : (∑ c : P.CostIdx π.depth, (P.activeCoeff b_dq π.depth c : ℝ) *
        ((nodeItems π).map fun a => if a.2.2.2 = c then a.2.2.1 else 0).sum) =
        ((nodeItems π).map fun a => (P.activeCoeff b_dq π.depth a.2.2.2 : ℝ) * a.2.2.1).sum := by
      simp_rw [← list_sum_map_mul_left, finset_sum_list_sum]
      congr 1; refine List.map_congr_left fun a _ => ?_
      rw [Finset.sum_eq_single a.2.2.2]
      · simp
      · intro c _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hrew]
    have hact_eq : parcelMass (activeParcels P.H t b_tree π.depth
        ((nodeItems π).map fun a => (a.1, a.2.1))) =
        ((nodeItems π).map fun a =>
          if isActiveParcel P.H t b_tree π.depth (a.1, a.2.1) then a.1 else 0).sum := by
      generalize nodeItems π = L
      induction L with
      | nil => simp [activeParcels_nil, parcelMass_nil]
      | cons a rest ih' =>
        simp only [List.map_cons]
        by_cases ha : isActiveParcel P.H t b_tree π.depth (a.1, a.2.1)
        · rw [activeParcels_cons_pos ha, parcelMass_cons, List.sum_cons, ih']
          simp only [ha, ↓reduceIte]
        · rw [activeParcels_cons_neg ha, List.sum_cons, ih']
          simp only [ha, ↓reduceIte, zero_add]
    rw [hact_eq]
    refine list_sum_map_le _ _ _ fun a ha => ?_
    obtain ⟨ha0, hale⟩ := hinv.2.1 a ha
    by_cases hact : isActiveParcel P.H t b_tree π.depth (a.1, a.2.1)
    · simp only [hact, ↓reduceIte]
      have hcoeff_le1 : (P.activeCoeff b_dq π.depth a.2.2.2 : ℝ) ≤ 1 := by
        unfold DQParams.activeCoeff; split_ifs <;> norm_num
      nlinarith
    · simp only [hact, ↓reduceIte]
      rcases eq_or_lt_of_le ha0 with h0 | hapos
      · rw [← h0, mul_zero]
      · have hex := hlift_exit π.depth_le_H π.jumps_le_J (hinv.2.2 a ha hapos) hact
        simp [DQParams.activeCoeff, hex]
  refine ⟨{
    mass := fun π c => ((nodeItems π).map fun a => if a.2.2.2 = c then a.2.2.1 else 0).sum
    alloc := fun π q c v u =>
      ((nodeSub π q).map fun r =>
        if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * Uof r.2.2.2.2.2 u else 0).sum
    mass_nonneg := fun π c =>
      list_sum_map_nonneg _ _ fun a ha => by
        split_ifs
        · exact ((hnode_inv π).2.1 a ha).1
        · exact le_rfl
    alloc_nonneg := fun π q c v u =>
      list_sum_map_nonneg _ _ fun r hr => by
        split_ifs
        · exact mul_nonneg ((hstep_ok π.2.1 π.2.2 q _ (hnode_inv π.1)).2.2.1 r hr).1
            ((Uof r.2.2.2.2.2).nonneg u)
        · exact le_rfl
    root_mass := fun c => by
      dsimp only [nodeItems]
      change ([(1, 0, 1, ⟨0, Nat.succ_pos _⟩)].map fun a : ℝ × ℝ × ℝ × P.CostIdx 0 =>
        if a.2.2.2 = c then a.2.2.1 else 0).sum = if c.1 = 0 then 1 else 0
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h0 : c.1 = 0 := by have := c.2; change c.1 < 0 * P.maxLevelIdx + 1 at this; omega
      have heq : (⟨0, Nat.succ_pos _⟩ : P.CostIdx 0) = c := Fin.ext h0.symm
      simp [heq, h0]
    mass_cap := fun π => by
      refine (hactive_mass_le π).trans ?_
      have hRT := (hnode_inv π).1
      cases hrem : P.H - π.depth with
      | zero =>
        have hdH : π.depth = P.H := by have := π.depth_le_H; omega
        rw [hrem] at hRT
        simpa [hdH] using hRT.1
      | succ r' =>
        rw [hrem] at hRT
        have hsub : P.H - (r' + 1) = π.depth := by have := π.depth_le_H; omega
        simpa [hsub] using hRT.1
    term_cap := fun π => by
      refine (hactive_mass_le π.1).trans ?_
      have hRT := (hnode_inv π.1).1
      have hrem : P.H - π.1.depth = 0 := by rw [π.2.1]; exact Nat.sub_self P.H
      rw [hrem] at hRT
      have h := hRT.2 π.2.2
      simpa [π.2.1] using h
    mass_conserv := fun π q c => by
      have hcons := (hstep_ok π.2.1 π.2.2 q (nodeItems π.1) (hnode_inv π.1)).2.2.2 c
      have hinner : (fun r : ℝ × ℝ × ℝ × P.CostIdx π.1.depth × P.LevelIdx × ℝ =>
          ∑ v : P.LevelIdx, ∑ u : X ⊕ X,
            if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * Uof r.2.2.2.2.2 u else 0) =
          fun r => if r.2.2.2.1 = c then r.2.2.1 else 0 := by
        funext r
        rw [Finset.sum_eq_single r.2.2.2.2.1]
        · by_cases hc : r.2.2.2.1 = c
          · simp only [hc, and_self, ↓reduceIte, ← Finset.mul_sum, (Uof r.2.2.2.2.2).sum_eq_one, mul_one]
          · simp [hc]
        · intro v _ hne; exact Finset.sum_eq_zero fun u _ => by simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hL : (∑ v : P.LevelIdx, ∑ u : X ⊕ X,
          ((nodeSub π q).map fun r =>
            if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * Uof r.2.2.2.2.2 u else 0).sum) =
          ((nodeSub π q).map fun r => if r.2.2.2.1 = c then r.2.2.1 else 0).sum := by
        have h1 : ∀ v : P.LevelIdx,
            (∑ u : X ⊕ X, ((nodeSub π q).map fun r =>
              if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * Uof r.2.2.2.2.2 u else 0).sum) =
            ((nodeSub π q).map fun r =>
              ∑ u : X ⊕ X, if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * Uof r.2.2.2.2.2 u else 0).sum :=
          fun v => finset_sum_list_sum _ _
        simp_rw [h1, finset_sum_list_sum, hinner]
      rw [hL]
      change ((nodeSub π q).map fun r => if r.2.2.2.1 = c then r.2.2.1 else 0).sum = _
      rw [hcons, ← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun a _ => ?_
      split_ifs <;> simp
    col_balance := fun π q c v y => by
      simp_rw [← list_sum_map_mul_left, finset_sum_list_sum, ← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun r _ => ?_
      by_cases hcv : r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v
      · simp only [hcv, and_self, ↓reduceIte]
        have hU := hUof_core r.2.2.2.2.2 y.1 y.2
        rw [colLoad_eq_sum_mul_suppMat] at hU
        have hκW_pos : 0 < kappa W := kappa_pos W
        have h1 : (∑ u : X ⊕ X, (suppMatQ W u y.1 : ℝ) * (r.2.2.1 * Uof r.2.2.2.2.2 u)) =
            r.2.2.1 * (∑ u : X ⊕ X, Uof r.2.2.2.2.2 u * (suppMatQ W u y.1 : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
        rw [h1, hU, ← Finset.mul_sum, (Uof r.2.2.2.2.2).sum_eq_one, mul_one]
        change kappa W * (r.2.2.1 * (1 / kappa W)) = r.2.2.1
        field_simp [hκW_pos.ne']
      · simp [hcv]
    cost_band := fun π q c v => by
      dsimp only
      have hsub_mem := (hstep_ok π.2.1 π.2.2 q (nodeItems π.1) (hnode_inv π.1)).2.2.1
      have hp_eq : (∑ u : X ⊕ X, ((nodeSub π q).map fun r =>
          if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * Uof r.2.2.2.2.2 u else 0).sum) =
          ((nodeSub π q).map fun r =>
            if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 else 0).sum := by
        rw [finset_sum_list_sum]
        congr 1; refine List.map_congr_left fun r _ => ?_
        by_cases hcv : r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v
        · simp only [hcv, and_self, ↓reduceIte, ← Finset.mul_sum, (Uof r.2.2.2.2.2).sum_eq_one, mul_one]
        · simp [hcv]
      have hd_eq : (∑ u : X ⊕ X, (P.dHatCoeff q u : ℝ) *
          ((nodeSub π q).map fun r =>
            if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * Uof r.2.2.2.2.2 u else 0).sum) =
          ((nodeSub π q).map fun r =>
            if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * dHatOf q r.2.2.2.2.2 else 0).sum := by
        simp_rw [← list_sum_map_mul_left, finset_sum_list_sum]
        congr 1; refine List.map_congr_left fun r _ => ?_
        by_cases hcv : r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v
        · simp only [hcv, and_self, ↓reduceIte]
          dsimp only [dHatOf]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring
        · simp [hcv]
      rw [hp_eq, hd_eq, abs_le]
      have hterm_lo : ∀ r ∈ nodeSub π q,
          -(2 * (P.ν : ℝ)) * (if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 else 0) ≤
          (if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * dHatOf q r.2.2.2.2.2 else 0) -
            (P.levelVal v : ℝ) * (if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 else 0) := by
        intro r hr
        by_cases hcv : r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v
        · simp only [hcv, and_self, ↓reduceIte]
          obtain ⟨hr0, _, _, hv_eq⟩ := hsub_mem r hr
          have hb := (abs_le.mp (hpick_props q r.2.2.2.2.2).1).1
          rw [← hv_eq, hcv.2] at hb
          nlinarith
        · simp [hcv]
      have hterm_hi : ∀ r ∈ nodeSub π q,
          (if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * dHatOf q r.2.2.2.2.2 else 0) -
            (P.levelVal v : ℝ) * (if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 else 0) ≤
          (2 * (P.ν : ℝ)) * (if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 else 0) := by
        intro r hr
        by_cases hcv : r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v
        · simp only [hcv, and_self, ↓reduceIte]
          obtain ⟨hr0, _, _, hv_eq⟩ := hsub_mem r hr
          have hb := (abs_le.mp (hpick_props q r.2.2.2.2.2).1).2
          rw [← hv_eq, hcv.2] at hb
          nlinarith
        · simp [hcv]
      have hsum_lo := list_sum_map_le _ _ _ hterm_lo
      have hsum_hi := list_sum_map_le _ _ _ hterm_hi
      have hsub_sum : ∀ (L : List (ℝ × ℝ × ℝ × P.CostIdx π.1.depth × P.LevelIdx × ℝ))
          (f g : _ → ℝ), (L.map fun r => f r - g r).sum = (L.map f).sum - (L.map g).sum := by
        intro L f g
        induction L with
        | nil => simp
        | cons a t ih' => simp [ih']; ring
      rw [hsub_sum, list_sum_map_mul_left, list_sum_map_mul_left] at hsum_lo hsum_hi
      constructor <;> linarith
    ord_trans := fun π q c' => by
      have hord_items : nodeItems (π.extendOrd q) =
          liftOrdStep P (kappa W₀) t b_tree b_dq pickLevel π.1.jumps q (nodeItems π.1) :=
        liftStateOfPath_snoc_none P (kappa W₀) t b_tree b_dq pickLevel π.1.1.2 q
      have hL : ((nodeItems (π.extendOrd q)).map fun a => if a.2.2.2 = c' then a.2.2.1 else 0).sum =
          ((nodeSub π q).map fun r =>
            if (⟨r.2.2.2.1.1 + r.2.2.2.2.1.1, by
                have hc := r.2.2.2.1.2; have hv := r.2.2.2.2.1.2
                have : (π.1.depth + 1) * P.maxLevelIdx = π.1.depth * P.maxLevelIdx + P.maxLevelIdx :=
                  Nat.add_one_mul _ _
                omega⟩ : P.CostIdx (π.1.depth + 1)) = c' then r.2.2.1 else 0).sum := by
        rw [hord_items]
        exact congr_arg List.sum List.map_map
      change ((nodeItems (π.extendOrd q)).map fun a => if a.2.2.2 = c' then a.2.2.1 else 0).sum = _
      rw [hL]
      have hR : (∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
          if c.1 + v.1 = c'.1 then
            ∑ u : X ⊕ X, ((nodeSub π q).map fun r =>
              if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * Uof r.2.2.2.2.2 u else 0).sum
          else 0) =
          ((nodeSub π q).map fun r =>
            ∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
              if c.1 + v.1 = c'.1 then
                if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 else 0
              else 0).sum := by
        have hstep1 : ∀ c v,
            (∑ u : X ⊕ X, ((nodeSub π q).map fun r =>
              if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * Uof r.2.2.2.2.2 u else 0).sum) =
            ((nodeSub π q).map fun r =>
              if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 else 0).sum := by
          intro c v; rw [finset_sum_list_sum]
          congr 1; refine List.map_congr_left fun r _ => ?_
          by_cases hcv : r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v
          · simp only [hcv, and_self, ↓reduceIte, ← Finset.mul_sum, (Uof r.2.2.2.2.2).sum_eq_one, mul_one]
          · simp [hcv]
        simp_rw [hstep1]
        have hstep2 : ∀ c : P.CostIdx π.1.depth,
            (∑ v : P.LevelIdx, if c.1 + v.1 = c'.1 then
              ((nodeSub π q).map fun r =>
                if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 else 0).sum
            else 0) =
            ((nodeSub π q).map fun r =>
              ∑ v : P.LevelIdx, if c.1 + v.1 = c'.1 then
                if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 else 0
              else 0).sum := by
          intro c
          rw [← finset_sum_list_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs
          · rfl
          · symm; exact list_sum_map_eq_zero _ _ fun _ _ => rfl
        simp_rw [hstep2, finset_sum_list_sum]
      rw [hR]
      congr 1; refine List.map_congr_left fun r _ => ?_
      rw [Finset.sum_eq_single r.2.2.2.1]
      · rw [Finset.sum_eq_single r.2.2.2.2.1]
        · have hiff : (⟨r.2.2.2.1.1 + r.2.2.2.2.1.1, by
              have hc := r.2.2.2.1.2; have hv := r.2.2.2.2.1.2
              have : (π.1.depth + 1) * P.maxLevelIdx = π.1.depth * P.maxLevelIdx + P.maxLevelIdx :=
                Nat.add_one_mul _ _
              omega⟩ : P.CostIdx (π.1.depth + 1)) = c' ↔ r.2.2.2.1.1 + r.2.2.2.2.1.1 = c'.1 :=
            Fin.ext_iff
          by_cases hcv : r.2.2.2.1.1 + r.2.2.2.2.1.1 = c'.1
          · simp [hcv]
          · simp [mt hiff.mp hcv, hcv]
        · intro v _ hne
          simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hne
        exact Finset.sum_eq_zero fun v _ => by simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    jump_trans := fun π q y c' => by
      have hy_none : y.1 = none :=
        Finset.mem_singleton.mp (commonCopyDMC_ZCols_eq_singleton W₀ hε0 hε1 hfull ▸ y.2)
      have hjump_items : nodeItems (π.extendJump q y) =
          liftJumpStep P (kappa W₀) t b_tree b_dq pickLevel π.1.jumps q (nodeItems π.1) :=
        liftStateOfPath_snoc_some P (kappa W₀) t b_tree b_dq pickLevel π.1.1.2 q y
      have hL : ((nodeItems (π.extendJump q y)).map fun a => if a.2.2.2 = c' then a.2.2.1 else 0).sum =
          ((nodeSub π q).map fun r =>
            if (⟨r.2.2.2.1.1, by
                have hc := r.2.2.2.1.2
                have : (π.1.depth + 1) * P.maxLevelIdx = π.1.depth * P.maxLevelIdx + P.maxLevelIdx :=
                  Nat.add_one_mul _ _
                omega⟩ : P.CostIdx (π.1.depth + 1)) = c' then kappa W₀ * r.2.2.2.2.2 * r.2.2.1 else 0).sum := by
        rw [hjump_items]
        exact congr_arg List.sum List.map_map
      change ((nodeItems (π.extendJump q y)).map fun a => if a.2.2.2 = c' then a.2.2.1 else 0).sum = _
      rw [hL]
      have hsub_mem := (hstep_ok π.2.1 π.2.2 q (nodeItems π.1) (hnode_inv π.1)).2.2.1
      have hstep1 : ∀ c v,
          (∑ u : X ⊕ X, (suppMatQ W u y.1 : ℝ) *
            ((nodeSub π q).map fun r =>
              if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * Uof r.2.2.2.2.2 u else 0).sum) =
          ((nodeSub π q).map fun r =>
            if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * clamp01 r.2.2.2.2.2 else 0).sum := by
        intro c v
        simp_rw [← list_sum_map_mul_left, finset_sum_list_sum]
        congr 1; refine List.map_congr_left fun r _ => ?_
        by_cases hcv : r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v
        · simp only [hcv, and_self, ↓reduceIte, hy_none]
          rw [Fintype.sum_sum_type]
          simp only [W, commonCopyDMC_suppMatQ_inl_none, commonCopyDMC_suppMatQ_inr_none,
            Rat.cast_zero, Rat.cast_one, zero_mul, one_mul, Finset.sum_const_zero, zero_add,
            ← Finset.mul_sum]
          have hcf : ∑ x₀ : X, Uof r.2.2.2.2.2 (Sum.inr x₀) = clamp01 r.2.2.2.2.2 :=
            copyFrac_splitInput π₀ (clamp01 r.2.2.2.2.2) (hclamp0 _) (hclamp1 _)
          rw [hcf]
        · simp [hcv]
      have hR0 : (∑ c : P.CostIdx π.1.depth, if c.1 = c'.1 then
          (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ u : X ⊕ X, (suppMatQ W u y.1 : ℝ) *
            ((nodeSub π q).map fun r =>
              if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * Uof r.2.2.2.2.2 u else 0).sum
          else 0) =
          (∑ c : P.CostIdx π.1.depth, if c.1 = c'.1 then
          (kappaQ W : ℝ) * ∑ v : P.LevelIdx,
            ((nodeSub π q).map fun r =>
              if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * clamp01 r.2.2.2.2.2 else 0).sum
          else 0) :=
        Finset.sum_congr rfl fun c _ => by
          split_ifs
          · exact congr_arg _ (Finset.sum_congr rfl fun v _ => hstep1 c v)
          · rfl
      refine Eq.trans ?_ hR0.symm
      have hR : (∑ c : P.CostIdx π.1.depth, if c.1 = c'.1 then
          (kappaQ W : ℝ) * ∑ v : P.LevelIdx,
            ((nodeSub π q).map fun r =>
              if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * clamp01 r.2.2.2.2.2 else 0).sum
          else 0) =
          ((nodeSub π q).map fun r =>
            ∑ c : P.CostIdx π.1.depth, if c.1 = c'.1 then
              (kappaQ W : ℝ) * ∑ v : P.LevelIdx,
                if r.2.2.2.1 = c ∧ r.2.2.2.2.1 = v then r.2.2.1 * clamp01 r.2.2.2.2.2 else 0
            else 0).sum := by
        rw [← finset_sum_list_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs
        · rw [finset_sum_list_sum, list_sum_map_mul_left]
        · symm; exact list_sum_map_eq_zero _ _ fun _ _ => rfl
      rw [hR]
      congr 1; refine List.map_congr_left fun r hr => ?_
      obtain ⟨_, hp0, hp1, _⟩ := hsub_mem r hr
      rw [Finset.sum_eq_single r.2.2.2.1]
      · rw [Finset.sum_eq_single r.2.2.2.2.1]
        · have hiff : (⟨r.2.2.2.1.1, by
              have hc := r.2.2.2.1.2
              have : (π.1.depth + 1) * P.maxLevelIdx = π.1.depth * P.maxLevelIdx + P.maxLevelIdx :=
                Nat.add_one_mul _ _
              omega⟩ : P.CostIdx (π.1.depth + 1)) = c' ↔ r.2.2.2.1.1 = c'.1 :=
            Fin.ext_iff
          by_cases hc : r.2.2.2.1.1 = c'.1
          · simp only [↓reduceIte, hc, and_self, hκQ_eq, hclamp_eq hp0 hp1]
            ring
          · simp [mt hiff.mp hc, hc]
        · intro v _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hne; split_ifs; simp [hne.symm]; rfl
      · intro h; exact (h (Finset.mem_univ _)).elim }⟩

/-- **`DY` (4) Lower Bound**:
    `C_b + D * realTreeVal (kappa W₀) P.a_plus t P.H P.J P.S_int - P.ν - C_b * P.J * P.h - 2 * e ≤ P_e P`. -/
theorem realTreeVal_sub_le_P_e (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    {e : ℚ} (P : DQParams (commonCopyDMC W₀ ε hε0 hε1) e) :
    B_Y W₀ + (-Real.log ε) *
      realTreeVal (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) P.H P.J (P.S_int : ℝ) -
      (P.ν : ℝ) - B_Y W₀ * (P.J : ℝ) * (P.h : ℝ) - 2 * (e : ℝ) ≤ P_e P := by
  let W := commonCopyDMC W₀ ε hε0 hε1
  have hD_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  let E : Set ℝ := { b : ℝ | 0 ≤ b ∧ b ≤ 1 ∧
    RealTreeOK (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) b P.H P.J (fun _ => (P.S_int : ℝ))
      P.H 0 [(1, 0)] }
  have hE_ne : E.Nonempty := ⟨0, le_rfl, zero_le_one,
    RealTreeOK_of_le_t P.H_pos (Rat.cast_nonneg.mpr P.a_plus_pos.le) (fun _ _ => Nat.cast_nonneg _)
      ((div_nonneg zero_le_one (kappa_pos W₀).le).trans (one_div_kappa_le_normSpParam W₀ hε0 hε1))⟩
  suffices hsup : realTreeVal (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) P.H P.J (P.S_int : ℝ) ≤
      (P_e P - B_Y W₀ + (P.ν : ℝ) + B_Y W₀ * (P.J : ℝ) * (P.h : ℝ) + 2 * (e : ℝ)) / (-Real.log ε) by
    have hmul := mul_le_mul_of_nonneg_left hsup hD_pos.le
    rw [mul_div_cancel₀ _ hD_pos.ne'] at hmul
    linarith
  apply csSup_le hE_ne
  intro b_tree hb_tree
  rw [le_div_iff₀ hD_pos]
  let target : ℝ := B_Y W₀ + (-Real.log ε) * b_tree - (P.ν : ℝ) -
    B_Y W₀ * (P.J : ℝ) * (P.h : ℝ) - (e : ℝ)
  by_cases htar0 : target ≤ 0
  · have hPe0 : 0 ≤ P_e P := P_e_nonneg P
    dsimp only [target] at htar0; linarith
  · push Not at htar0
    let k : ℕ := Nat.floor (target / (e : ℝ))
    let b_dq : ℚ := (k : ℚ) * e
    have hb_le_tar : (b_dq : ℝ) ≤ target := by
      dsimp only [b_dq, k]
      push_cast
      exact (le_div_iff₀ he_pos).mp (Nat.floor_le (div_nonneg htar0.le he_pos.le))
    have htar_lt : target < (b_dq : ℝ) + (e : ℝ) := by
      dsimp only [b_dq, k]
      push_cast
      have h1 := Nat.lt_floor_add_one (target / (e : ℝ))
      have hmul := mul_lt_mul_of_pos_right h1 he_pos
      have hrew : (target / (e : ℝ)) * (e : ℝ) = target := div_mul_cancel₀ _ he_pos.ne'
      linarith
    have hb_mem : b_dq ∈ P.targetGrid := by
      unfold DQParams.targetGrid
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), rfl⟩
      have htar_le_C : target ≤ (P.C_int : ℝ) := by
        have hBstar : B_Y W₀ + (-Real.log ε) = B_star W := (commonCopyDMC_B_star W₀ hε0 hε1 hfull).symm
        have hleL : B_star W ≤ W.L := B_star_le_L W
        have hC := P.hC_int
        have hν0 : (0 : ℝ) ≤ (P.ν : ℝ) := (Rat.cast_pos.mpr P.hν_pos).le
        have hCbJ : 0 ≤ B_Y W₀ * (P.J : ℝ) * (P.h : ℝ) :=
          mul_nonneg (mul_nonneg (B_Y_nonneg W₀) (Nat.cast_nonneg _)) (Rat.cast_nonneg.mpr P.h_pos.le)
        dsimp only [target]
        nlinarith [hb_tree.2.1, R0_nonneg W, Nat.cast_nonneg (α := ℝ) (Fintype.card (X ⊕ X)),
          Nat.cast_nonneg (α := ℝ) (Fintype.card (Option Y))]
      have hk_leR : ((k : ℚ) : ℝ) ≤ (((P.C_int : ℚ) / e : ℚ) : ℝ) := by
        have h1 : (k : ℝ) ≤ target / (e : ℝ) := Nat.floor_le (div_nonneg htar0.le he_pos.le)
        have h2 : target / (e : ℝ) ≤ (P.C_int : ℝ) / (e : ℝ) := div_le_div_of_nonneg_right htar_le_C he_pos.le
        push_cast; exact h1.trans h2
      exact Rat.cast_le.mp hk_leR
    have hsol := realTreeOK_to_dqSolution W₀ hε0 hε1 hfull P b_tree hb_tree.2.2 b_dq hb_le_tar
    have hfeas : DQFeasible_rat P b_dq := (DQFeasible_rat_iff_solution P b_dq).mpr ((DQSolution_rat_iff_real P b_dq).mpr hsol)
    have hlePe := le_P_e P hb_mem hfeas
    dsimp only [target] at htar_lt
    linarith

/-- Helper: construct a `DQParams` for `commonCopyDMC W₀ ε` with custom lower bounds on
    `C_int`, `S_int`, `J`, `H` and custom upper bound `a_plus < a_plus_cap`, using `δ₀ = 1`. -/
theorem exists_DQParams_commonCopy_custom (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    (e : ℚ) (he_pos : 0 < e) (he_small : e < 1 / 100)
    (C_min S_min J_min H_min : ℕ) (a_plus_cap : ℝ) (ha_cap : alphaPack W₀ < a_plus_cap) :
    ∃ P : DQParams (commonCopyDMC W₀ ε hε0 hε1) e,
      C_min ≤ P.C_int ∧ S_min ≤ P.S_int ∧ J_min ≤ P.J ∧ H_min ≤ P.H ∧
      (P.a_plus : ℝ) < a_plus_cap := by
  classical
  let W := commonCopyDMC W₀ ε hε0 hε1
  have hrW : 2 ≤ disjointSupportCount W := by rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1]
  have hκW : (disjointSupportCount W : ℝ) < kappa W := by
    rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1, commonCopyDMC_kappa W₀ hε0 hε1]
  have hα_eq : alphaPack W = alphaPack W₀ := commonCopyDMC_alphaPack W₀ hε0 hε1
  have hα_pos : 0 < alphaPack W := alphaPack_pos W hrW
  have hα_lt1 : alphaPack W < 1 := alphaPack_lt_one W hκW
  obtain ⟨S₀, N₀, _, hDM⟩ := DM_converse W (Rat.cast_pos.mpr he_pos)
  -- 1. `C_int`
  let C_int : ℕ := max C_min
    (Nat.floor ((10 : ℝ) + (Fintype.card (X ⊕ X) : ℝ) + (Fintype.card (Option Y) : ℝ) + W.L + R0 W) + 1)
  have hC_int : (10 : ℝ) + (Fintype.card (X ⊕ X) : ℝ) + (Fintype.card (Option Y) : ℝ) + W.L + R0 W < (C_int : ℝ) := by
    have h1 := Nat.lt_floor_add_one
      ((10 : ℝ) + (Fintype.card (X ⊕ X) : ℝ) + (Fintype.card (Option Y) : ℝ) + W.L + R0 W)
    have h2 : ((Nat.floor ((10 : ℝ) + (Fintype.card (X ⊕ X) : ℝ) + (Fintype.card (Option Y) : ℝ) + W.L + R0 W) + 1 : ℕ) : ℝ) ≤
        (C_int : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2; linarith
  have hC_ge10 : (10 : ℚ) < (C_int : ℚ) := by
    have hR : (10 : ℝ) < (C_int : ℝ) := by
      linarith [hC_int, W.L_nonneg, R0_nonneg W,
        Nat.cast_nonneg (α := ℝ) (Fintype.card (X ⊕ X)), Nat.cast_nonneg (α := ℝ) (Fintype.card (Option Y))]
    exact_mod_cast hR
  -- 2. `S_int`
  let S_int : ℕ := max S_min (max 3 (S₀ + 1))
  have hS_ge : 3 ≤ S_int := (le_max_left 3 _).trans (le_max_right _ _)
  have hS_DM : ∃ N₀' : ℕ, ∀ j ≥ N₀', ∀ M : ℕ,
      ((S_int - 1 : ℕ) : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M := by
    refine ⟨N₀, fun j hj M hM => hDM j hj M ?_⟩
    have hle : S₀ ≤ S_int - 1 := by
      have : S₀ + 1 ≤ S_int := (le_max_right 3 _).trans (le_max_right _ _)
      omega
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (pow_nonneg (kappa_pos W).le j)).trans hM
  -- 3. `U0` on base rows only, with `δ0 = 1`
  obtain ⟨p₀, hp₀0, hp₀1, hp₀M, _⟩ := exists_rat_optInput W₀
  let u0Val : X ⊕ X → ℚ
    | Sum.inl x => p₀ x
    | Sum.inr _ => 0
  let U0 : SimplexQ (X ⊕ X) :=
    { val := u0Val
      nonneg := fun a => by cases a; exact hp₀0 _; exact le_rfl
      sum_eq_one := by simp [u0Val, Fintype.sum_sum_type, hp₀1] }
  have hU0_Pi : U0.toSimplex ∈ optInputDists W := by
    rw [mem_optInputDists_commonCopyDMC_iff W₀ hε0 hε1]
    constructor
    · intro y
      rw [colLoad_eq_sum_mul_suppMat, one_div_kappa_eq_invKappaQ]
      have hcast : ((∑ x : X, p₀ x * suppMatQ W₀ x y : ℚ) : ℝ) ≤ (invKappaQ W₀ : ℝ) :=
        Rat.cast_le.mpr (hp₀M y)
      simpa [U0, u0Val, mergeInput, Rat.cast_sum, Rat.cast_mul] using hcast
    · have hcf : copyFrac U0.toSimplex = 0 := by simp [copyFrac, U0, u0Val]
      rw [hcf]; exact div_nonneg zero_le_one (kappa_pos W₀).le
  have hU0_slack : ∀ o ∈ ZCols W, kappaQ W * (∑ a : X ⊕ X, U0 a * suppMatQ W a o) ≤ 1 - (1 : ℚ) := by
    intro o ho
    rw [commonCopyDMC_ZCols_eq_singleton W₀ hε0 hε1 hfull, Finset.mem_singleton] at ho
    subst ho
    simp [U0, u0Val, Fintype.sum_sum_type, W, commonCopyDMC_suppMatQ_inl_none]
  -- 4. `a0, ω, u, a_plus` with `a_plus < a_plus_cap`
  obtain ⟨a0, ha0_posR, ha0_lt⟩ := exists_rat_btwn hα_pos
  have ha0_pos : 0 < a0 := Rat.cast_pos.mp ha0_posR
  let θq : ℚ := e / (10 * (C_int : ℚ))
  have hθ_pos : 0 < θq := div_pos he_pos (by linarith)
  have hθ_lt1 : θq < 1 := (div_lt_one (by linarith : (0 : ℚ) < 10 * (C_int : ℚ))).mpr (by linarith)
  let ω : ℚ := θq * a0 / (200 * kappaQ W)
  have hκq_pos : 0 < kappaQ W := kappaQ_pos W
  have hω_pos : 0 < ω := div_pos (mul_pos hθ_pos ha0_pos) (by positivity)
  have hω_lt : ω < (e / (10 * (C_int : ℚ)) * 1) * a0 / (100 * kappaQ W) := by
    rw [mul_one]
    exact div_lt_div_of_pos_left (mul_pos hθ_pos ha0_pos) (by positivity) (by linarith)
  have hu_bd_pos : 0 < min (min (((ω * a0 / 100 : ℚ) : ℝ)) ((1 - alphaPack W) / 10))
      (a_plus_cap - alphaPack W) :=
    lt_min (lt_min (Rat.cast_pos.mpr (by positivity)) (by linarith)) (by linarith [hα_eq])
  obtain ⟨u, hu_posR, hu_lt_min⟩ := exists_rat_btwn hu_bd_pos
  have hu_pos : 0 < u := Rat.cast_pos.mp hu_posR
  have hu_lt1 : u < ω * a0 / 100 :=
    Rat.cast_lt.mp (lt_of_lt_of_le hu_lt_min ((min_le_left _ _).trans (min_le_left _ _)))
  have hu_lt2 : (u : ℝ) < (1 - alphaPack W) / 10 :=
    lt_of_lt_of_le hu_lt_min ((min_le_left _ _).trans (min_le_right _ _))
  have hu_lt_cap : (u : ℝ) < a_plus_cap - alphaPack W := lt_of_lt_of_le hu_lt_min (min_le_right _ _)
  obtain ⟨a_plus, ha_plus_gt, ha_plus_lt⟩ := exists_rat_btwn (by linarith : alphaPack W < alphaPack W + (u : ℝ))
  -- 5. `J, ν, H`
  let lamq : ℚ := 1 - θq
  have hlam_pos : 0 < lamq := sub_pos.mpr hθ_lt1
  have hlam_lt1 : lamq < 1 := sub_lt_self 1 hθ_pos
  have hS_posQ : (0 : ℚ) < (S_int : ℚ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨J₀, hJ₀⟩ := exists_pow_lt_of_lt_one (x := a0 / (8 * (S_int : ℚ))) (y := lamq)
    (div_pos ha0_pos (by positivity)) hlam_lt1
  let J : ℕ := max J_min (J₀ + 1)
  have hJ_pos : 1 ≤ J := le_trans (Nat.succ_le_succ (Nat.zero_le J₀)) (le_max_right _ _)
  have hJ_decay : 2 * (S_int : ℚ) * (1 - (e / (10 * (C_int : ℚ)) * 1)) ^ J ≤ a0 / 4 := by
    rw [mul_one]
    have hpow_le : lamq ^ J ≤ lamq ^ J₀ :=
      pow_le_pow_of_le_one hlam_pos.le hlam_lt1.le (le_trans (Nat.le_succ J₀) (le_max_right _ _))
    have hlt : lamq ^ J < a0 / (8 * (S_int : ℚ)) := lt_of_le_of_lt hpow_le hJ₀
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℚ) < 8 * (S_int : ℚ))).mp hlt
    linarith
  let ν : ℚ := min (e / 10) (u * e ^ 2 / (20 * (kappaQ W) ^ J * (S_int : ℚ) * (C_int : ℚ)))
  have hν_pos : 0 < ν := lt_min (by positivity) (by positivity)
  have hν_le : ν ≤ e / 10 := min_le_left _ _
  have hν_half : (kappaQ W) ^ J * (S_int : ℚ) * (10 * (C_int : ℚ) * ν) ≤ u * e ^ 2 / 2 := by
    have hle2 : ν ≤ u * e ^ 2 / (20 * (kappaQ W) ^ J * (S_int : ℚ) * (C_int : ℚ)) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : (0 : ℚ) < 20 * (kappaQ W) ^ J * (S_int : ℚ) * (C_int : ℚ))).mp hle2
    linarith
  let hReq1 : ℚ := (C_int : ℚ) * ((J + 1 : ℕ) : ℚ) / e
  let hReq2 : ℚ := (kappaQ W) ^ J * (S_int : ℚ) * ((C_int : ℚ) ^ 2) / (u * e ^ 2 / 2)
  let H : ℕ := max H_min (max (J + 1) (max (Nat.ceil hReq1) (Nat.ceil hReq2)))
  have hH_gt : J < H := lt_of_lt_of_le (Nat.lt_succ_self J) ((le_max_left _ _).trans (le_max_right _ _))
  have hH_posQ : (0 : ℚ) < (H : ℚ) := Nat.cast_pos.mpr (by omega)
  have hDQ2_a : (C_int : ℚ) * ((J + 1 : ℕ) : ℚ) * (1 / (H : ℚ)) ≤ e := by
    have hH1 : hReq1 ≤ (H : ℚ) := (Nat.le_ceil hReq1).trans
      (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
    have hmul := (div_le_iff₀ he_pos).mp hH1
    rw [mul_one_div, div_le_iff₀ hH_posQ]; linarith
  have hDQ2_b : (kappaQ W) ^ J * (S_int : ℚ) *
      (10 * (C_int : ℚ) * ν + ((C_int : ℚ) ^ 2) * (1 / (H : ℚ))) ≤ u * e ^ 2 := by
    have hH2 : hReq2 ≤ (H : ℚ) := (Nat.le_ceil hReq2).trans
      (Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
    have hmul := (div_le_iff₀ (by positivity : (0 : ℚ) < u * e ^ 2 / 2)).mp hH2
    have hsec : (kappaQ W) ^ J * (S_int : ℚ) * (((C_int : ℚ) ^ 2) * (1 / (H : ℚ))) ≤ u * e ^ 2 / 2 := by
      have hrew : (kappaQ W) ^ J * (S_int : ℚ) * (((C_int : ℚ) ^ 2) * (1 / (H : ℚ))) =
          ((kappaQ W) ^ J * (S_int : ℚ) * ((C_int : ℚ) ^ 2)) / (H : ℚ) := by ring
      rw [hrew, div_le_iff₀ hH_posQ]; linarith
    linarith
  -- 6. Borrow `B_minus` and the `ν`-grid directly from `exists_DQParams_unconditional` at `e' = 10 * ν`.
  let e' : ℚ := 10 * ν
  have he'_pos : 0 < e' := by dsimp only [e']; positivity
  have he'_le : e' ≤ e := by dsimp only [e']; linarith
  have he'_small : e' < 1 / 100 := lt_of_le_of_lt he'_le he_small
  obtain ⟨Ptmp⟩ := exists_DQParams_unconditional W hrW hκW e' he'_pos he'_small
  have hν_tmp : (Ptmp.ν : ℝ) ≤ (ν : ℝ) := by
    have h1 : Ptmp.ν ≤ ν := by have := Ptmp.hν_le; dsimp only [e'] at this; linarith
    exact_mod_cast h1
  refine ⟨{
    he_pos := he_pos
    he_small := he_small
    C_int := C_int
    hC_int := hC_int
    B_minus := Ptmp.B_minus
    hB_nonneg := Ptmp.hB_nonneg
    hB_le := Ptmp.hB_le
    hB_approx := Ptmp.hB_approx.trans (by
      have hcast : (e' : ℝ) ≤ (e : ℝ) := by exact_mod_cast he'_le
      linarith)
    S_int := S_int
    hS_ge := hS_ge
    hS_DM := hS_DM
    U0 := U0
    δ0 := 1
    hδ0_pos := one_pos
    hδ0_le := le_rfl
    hU0_Pi := hU0_Pi
    hU0_slack := hU0_slack
    a0 := a0
    ha0_pos := ha0_pos
    ha0_le := ha0_lt.le
    ω := ω
    hω_pos := hω_pos
    hω_lt := hω_lt
    u := u
    hu_pos := hu_pos
    hu_lt1 := hu_lt1
    hu_lt2 := hu_lt2
    a_plus := a_plus
    ha_plus_ge := ha_plus_gt.le
    ha_plus_le := ha_plus_lt.le
    J := J
    hJ_pos := hJ_pos
    hJ_decay := hJ_decay
    H := H
    hH_gt := hH_gt
    ν := ν
    hν_pos := hν_pos
    hν_le := hν_le
    hDQ2_a := hDQ2_a
    hDQ2_b := hDQ2_b
    gridSize := Ptmp.gridSize
    hGrid_pos := Ptmp.hGrid_pos
    gridQ := Ptmp.gridQ
    hGrid_QSet := Ptmp.hGrid_QSet
    hGrid_pos_YStar := Ptmp.hGrid_pos_YStar
    hGrid_net := fun Q hQ => by
      obtain ⟨q, hq⟩ := Ptmp.hGrid_net Q hQ
      exact ⟨q, fun U hU => (hq U hU).trans hν_tmp⟩
    dHatCoeff := Ptmp.dHatCoeff
    hdHat_approx := fun q U hU => (Ptmp.hdHat_approx q U hU).trans hν_tmp },
    le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, by linarith⟩

/-- **Matched `DQParams` construction for two common-copy channels sharing `(κ, α)` (`DY` §3)**:
    both `P₁` and `P₂` share the exact same `(H, J, S_int, a_plus, ν, C_int)`. -/
theorem exists_matched_DQParams_commonCopy
    {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Nonempty X₁] [Fintype Y₁]
    [Fintype X₂] [Nonempty X₂] [Fintype Y₂]
    (W₀₁ : DMC X₁ Y₁) {ε₁ : ℝ} (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1)
    (hr₁ : 2 ≤ disjointSupportCount W₀₁) (hκ₁ : (disjointSupportCount W₀₁ : ℝ) < kappa W₀₁)
    (hfull₁ : ∀ y : Y₁, y ∈ activeOptimalOutputs W₀₁)
    (W₀₂ : DMC X₂ Y₂) {ε₂ : ℝ} (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1)
    (hr₂ : 2 ≤ disjointSupportCount W₀₂) (hκ₂ : (disjointSupportCount W₀₂ : ℝ) < kappa W₀₂)
    (hfull₂ : ∀ y : Y₂, y ∈ activeOptimalOutputs W₀₂)
    (hκ_eq : kappa W₀₁ = kappa W₀₂) (hα_eq : alphaPack W₀₁ = alphaPack W₀₂)
    (e : ℚ) (he_pos : 0 < e) (he_small : e < 1 / 100) :
    ∃ (P₁ : DQParams (commonCopyDMC W₀₁ ε₁ hε₁0 hε₁1) e)
      (P₂ : DQParams (commonCopyDMC W₀₂ ε₂ hε₂0 hε₂1) e),
      P₁.H = P₂.H ∧ P₁.J = P₂.J ∧ P₁.S_int = P₂.S_int ∧
      P₁.a_plus = P₂.a_plus ∧ P₁.ν = P₂.ν ∧ P₁.C_int = P₂.C_int := by
  classical
  let W₁ := commonCopyDMC W₀₁ ε₁ hε₁0 hε₁1
  let W₂ := commonCopyDMC W₀₂ ε₂ hε₂0 hε₂1
  have hrW₂ : 2 ≤ disjointSupportCount W₂ := by rwa [commonCopyDMC_disjointSupportCount W₀₂ hε₂0 hε₂1]
  have hκW₂ : (disjointSupportCount W₂ : ℝ) < kappa W₂ := by
    rwa [commonCopyDMC_disjointSupportCount W₀₂ hε₂0 hε₂1, commonCopyDMC_kappa W₀₂ hε₂0 hε₂1]
  have hκQ_eq : kappaQ W₁ = kappaQ W₂ := by
    have hR : (kappaQ W₁ : ℝ) = (kappaQ W₂ : ℝ) := by
      change kappa W₁ = kappa W₂
      rw [commonCopyDMC_kappa W₀₁ hε₁0 hε₁1, commonCopyDMC_kappa W₀₂ hε₂0 hε₂1, hκ_eq]
    exact Rat.cast_injective hR
  have hαW_eq : alphaPack W₁ = alphaPack W₂ := by
    rw [commonCopyDMC_alphaPack W₀₁ hε₁0 hε₁1, commonCopyDMC_alphaPack W₀₂ hε₂0 hε₂1, hα_eq]
  obtain ⟨S₀₂, N₀₂, _, hDM₂⟩ := DM_converse W₂ (Rat.cast_pos.mpr he_pos)
  let C₂_min : ℕ :=
    Nat.floor ((10 : ℝ) + (Fintype.card (X₂ ⊕ X₂) : ℝ) + (Fintype.card (Option Y₂) : ℝ) + W₂.L + R0 W₂) + 1
  obtain ⟨P₁, hC₁_ge, hS₁_ge, _, _, _⟩ := exists_DQParams_commonCopy_custom W₀₁ hε₁0 hε₁1 hr₁ hκ₁ hfull₁
    e he_pos he_small C₂_min (max 3 (S₀₂ + 1)) 1 1 (alphaPack W₀₁ + 1) (by linarith)
  have hC₂_lt : (10 : ℝ) + (Fintype.card (X₂ ⊕ X₂) : ℝ) + (Fintype.card (Option Y₂) : ℝ) + W₂.L + R0 W₂ <
      (P₁.C_int : ℝ) := by
    have h1 := Nat.lt_floor_add_one
      ((10 : ℝ) + (Fintype.card (X₂ ⊕ X₂) : ℝ) + (Fintype.card (Option Y₂) : ℝ) + W₂.L + R0 W₂)
    have h2 : (C₂_min : ℝ) ≤ (P₁.C_int : ℝ) := Nat.cast_le.mpr hC₁_ge
    dsimp only [C₂_min] at h2; push_cast at h2; linarith
  have hS₂_DM : ∃ N₀' : ℕ, ∀ j ≥ N₀', ∀ M : ℕ,
      ((P₁.S_int - 1 : ℕ) : ℝ) * (kappa W₂) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W₂ (R0 W₂) + (e : ℝ))) ≤ optAvgErr W₂ j M := by
    refine ⟨N₀₂, fun j hj M hM => hDM₂ j hj M ?_⟩
    have hle : S₀₂ ≤ P₁.S_int - 1 := by
      have : S₀₂ + 1 ≤ P₁.S_int := (le_max_right 3 _).trans hS₁_ge
      omega
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (pow_nonneg (kappa_pos W₂).le j)).trans hM
  -- Construct `U0` on base rows of `W₂` with `δ0 = 1`.
  obtain ⟨p₀₂, hp₀0, hp₀1, hp₀M, _⟩ := exists_rat_optInput W₀₂
  let u0Val₂ : X₂ ⊕ X₂ → ℚ
    | Sum.inl x => p₀₂ x
    | Sum.inr _ => 0
  let U0₂ : SimplexQ (X₂ ⊕ X₂) :=
    { val := u0Val₂
      nonneg := fun a => by cases a; exact hp₀0 _; exact le_rfl
      sum_eq_one := by simp [u0Val₂, Fintype.sum_sum_type, hp₀1] }
  have hU0₂_Pi : U0₂.toSimplex ∈ optInputDists W₂ := by
    rw [mem_optInputDists_commonCopyDMC_iff W₀₂ hε₂0 hε₂1]
    constructor
    · intro y
      rw [colLoad_eq_sum_mul_suppMat, one_div_kappa_eq_invKappaQ]
      have hcast : ((∑ x : X₂, p₀₂ x * suppMatQ W₀₂ x y : ℚ) : ℝ) ≤ (invKappaQ W₀₂ : ℝ) :=
        Rat.cast_le.mpr (hp₀M y)
      simpa [U0₂, u0Val₂, mergeInput, Rat.cast_sum, Rat.cast_mul] using hcast
    · have hcf : copyFrac U0₂.toSimplex = 0 := by simp [copyFrac, U0₂, u0Val₂]
      rw [hcf]; exact div_nonneg zero_le_one (kappa_pos W₀₂).le
  have hU0₂_slack : ∀ o ∈ ZCols W₂, kappaQ W₂ * (∑ a : X₂ ⊕ X₂, U0₂ a * suppMatQ W₂ a o) ≤ 1 - P₁.δ0 := by
    intro o ho
    rw [commonCopyDMC_ZCols_eq_singleton W₀₂ hε₂0 hε₂1 hfull₂, Finset.mem_singleton] at ho
    subst ho
    have h0 : kappaQ W₂ * (∑ a : X₂ ⊕ X₂, U0₂ a * suppMatQ W₂ a none) = 0 := by
      simp [U0₂, u0Val₂, Fintype.sum_sum_type, W₂, commonCopyDMC_suppMatQ_inl_none]
    rw [h0]
    linarith [P₁.hδ0_le]
  let e' : ℚ := 10 * P₁.ν
  have he'_pos : 0 < e' := by dsimp only [e']; have := P₁.hν_pos; positivity
  have he'_le : e' ≤ e := by dsimp only [e']; linarith [P₁.hν_le]
  have he'_small : e' < 1 / 100 := lt_of_le_of_lt he'_le he_small
  obtain ⟨Ptmp₂⟩ := exists_DQParams_unconditional W₂ hrW₂ hκW₂ e' he'_pos he'_small
  have hν_tmp₂ : (Ptmp₂.ν : ℝ) ≤ (P₁.ν : ℝ) := by
    have h1 : Ptmp₂.ν ≤ P₁.ν := by have := Ptmp₂.hν_le; dsimp only [e'] at this; linarith
    exact_mod_cast h1
  let P₂ : DQParams W₂ e :=
    { he_pos := he_pos
      he_small := he_small
      C_int := P₁.C_int
      hC_int := hC₂_lt
      B_minus := Ptmp₂.B_minus
      hB_nonneg := Ptmp₂.hB_nonneg
      hB_le := Ptmp₂.hB_le
      hB_approx := Ptmp₂.hB_approx.trans (by
        have hcast : (e' : ℝ) ≤ (e : ℝ) := by exact_mod_cast he'_le
        linarith)
      S_int := P₁.S_int
      hS_ge := P₁.hS_ge
      hS_DM := hS₂_DM
      U0 := U0₂
      δ0 := P₁.δ0
      hδ0_pos := P₁.hδ0_pos
      hδ0_le := P₁.hδ0_le
      hU0_Pi := hU0₂_Pi
      hU0_slack := hU0₂_slack
      a0 := P₁.a0
      ha0_pos := P₁.ha0_pos
      ha0_le := hαW_eq ▸ P₁.ha0_le
      ω := P₁.ω
      hω_pos := P₁.hω_pos
      hω_lt := hκQ_eq ▸ P₁.hω_lt
      u := P₁.u
      hu_pos := P₁.hu_pos
      hu_lt1 := P₁.hu_lt1
      hu_lt2 := hαW_eq ▸ P₁.hu_lt2
      a_plus := P₁.a_plus
      ha_plus_ge := hαW_eq ▸ P₁.ha_plus_ge
      ha_plus_le := hαW_eq ▸ P₁.ha_plus_le
      J := P₁.J
      hJ_pos := P₁.hJ_pos
      hJ_decay := P₁.hJ_decay
      H := P₁.H
      hH_gt := P₁.hH_gt
      ν := P₁.ν
      hν_pos := P₁.hν_pos
      hν_le := P₁.hν_le
      hDQ2_a := P₁.hDQ2_a
      hDQ2_b := hκQ_eq ▸ P₁.hDQ2_b
      gridSize := Ptmp₂.gridSize
      hGrid_pos := Ptmp₂.hGrid_pos
      gridQ := Ptmp₂.gridQ
      hGrid_QSet := Ptmp₂.hGrid_QSet
      hGrid_pos_YStar := Ptmp₂.hGrid_pos_YStar
      hGrid_net := fun Q hQ => by
        obtain ⟨q, hq⟩ := Ptmp₂.hGrid_net Q hQ
        exact ⟨q, fun U hU => (hq U hU).trans hν_tmp₂⟩
      dHatCoeff := Ptmp₂.dHatCoeff
      hdHat_approx := fun q U hU => (Ptmp₂.hdHat_approx q U hU).trans hν_tmp₂ }
  exact ⟨P₁, P₂, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DQRealTreeBridge

/-! ### 5. Universal Comparison Theorem (`DY` §1) and Upper-Endpoint Characterization (`DY` §5) -/

section UniversalComparison

/-- Reindex a DMC along equivalences on its input and output alphabets. -/
noncomputable def reindexDMC {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') : DMC X' Y' where
  prob x' y' := W.prob (eX.symm x') (eY.symm y')
  nonneg x' y' := W.nonneg _ _
  row_sum x' := by
    rw [Equiv.sum_comp eY.symm (fun y => W.prob (eX.symm x') y)]
    exact W.row_sum _

/-- Reindex a probability simplex along an equivalence. -/
noncomputable def reindexSimplex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : Simplex α) : Simplex β where
  val b := P (e.symm b)
  nonneg b := P.nonneg _
  sum_eq_one := by
    rw [Equiv.sum_comp e.symm P.val]
    exact P.sum_eq_one

private lemma reindexDMC_suppMatQ {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') (x' : X') (y' : Y') :
    suppMatQ (reindexDMC W eX eY) x' y' = suppMatQ W (eX.symm x') (eY.symm y') := by
  classical
  unfold suppMatQ reindexDMC
  by_cases h : 0 < W.prob (eX.symm x') (eY.symm y') <;> simp [h]

private lemma reindexDMC_invKappaQ {X Y X' Y' : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Fintype X'] [Nonempty X'] [Fintype Y']
    (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') :
    invKappaQ (reindexDMC W eX eY) = invKappaQ W := by
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hpM, hqM⟩ := exists_rat_saddle W
  refine invKappaQ_eq_of_saddle (reindexDMC W eX eY) (invKappaQ W)
    (fun x' => p (eX.symm x')) (fun y' => q (eY.symm y'))
    (fun x' => hp0 _) ?_ (fun y' => hq0 _) ?_ ?_ ?_
  · rw [Equiv.sum_comp eX.symm p]; exact hp1
  · rw [Equiv.sum_comp eY.symm q]; exact hq1
  · intro y'
    simp_rw [reindexDMC_suppMatQ]
    rw [Equiv.sum_comp eX.symm (fun x => p x * suppMatQ W x (eY.symm y'))]
    exact hpM (eY.symm y')
  · intro x'
    simp_rw [reindexDMC_suppMatQ]
    rw [Equiv.sum_comp eY.symm (fun y => suppMatQ W (eX.symm x') y * q y)]
    exact hqM (eX.symm x')

private lemma reindexDMC_kappa {X Y X' Y' : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Fintype X'] [Nonempty X'] [Fintype Y']
    (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') :
    kappa (reindexDMC W eX eY) = kappa W := by
  unfold kappa kappaQ
  rw [reindexDMC_invKappaQ]

private lemma reindexDMC_disjointSupportCount {X Y X' Y' : Type*} [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') :
    disjointSupportCount (reindexDMC W eX eY) = disjointSupportCount W := by
  classical
  have hmem : ∀ (x' : X') (y' : Y'),
      y' ∈ (reindexDMC W eX eY).supp x' ↔ eY.symm y' ∈ W.supp (eX.symm x') := by
    intro x' y'
    unfold DMC.supp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  apply le_antisymm
  · obtain ⟨S', hScard, hSdisj⟩ := exists_disjointSupport_family (reindexDMC W eX eY)
    rw [← hScard]
    let S : Finset X := S'.image eX.symm
    have hcard : S.card = S'.card := Finset.card_image_of_injective S' eX.symm.injective
    rw [← hcard]
    refine card_le_disjointSupportCount W S fun x₁ hx₁ x₂ hx₂ hne => ?_
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨x₁', hx₁', rfl⟩ := hx₁
    obtain ⟨x₂', hx₂', rfl⟩ := hx₂
    have hne' : x₁' ≠ x₂' := fun h => hne (congr_arg eX.symm h)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have h1 : eY y ∈ (reindexDMC W eX eY).supp x₁' := by rw [hmem]; simpa using hy₁
    have h2 : eY y ∈ (reindexDMC W eX eY).supp x₂' := by rw [hmem]; simpa using hy₂
    exact Finset.disjoint_left.mp (hSdisj x₁' hx₁' x₂' hx₂' hne') h1 h2
  · obtain ⟨S, hScard, hSdisj⟩ := exists_disjointSupport_family W
    rw [← hScard]
    let S' : Finset X' := S.image eX
    have hcard : S'.card = S.card := Finset.card_image_of_injective S eX.injective
    rw [← hcard]
    refine card_le_disjointSupportCount (reindexDMC W eX eY) S' fun x₁' hx₁' x₂' hx₂' hne' => ?_
    rw [Finset.mem_image] at hx₁' hx₂'
    obtain ⟨x₁, hx₁, rfl⟩ := hx₁'
    obtain ⟨x₂, hx₂, rfl⟩ := hx₂'
    have hne : x₁ ≠ x₂ := fun h => hne' (congr_arg eX h)
    rw [Finset.disjoint_left]
    intro y' hy₁' hy₂'
    rw [hmem, Equiv.symm_apply_apply] at hy₁' hy₂'
    exact Finset.disjoint_left.mp (hSdisj x₁ hx₁ x₂ hx₂ hne) hy₁' hy₂'

private lemma reindexDMC_zeroErrStep {X Y X' Y' : Type*} [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') (b : ℕ) :
    zeroErrStep (reindexDMC W eX eY) b = zeroErrStep W b := by
  classical
  apply le_antisymm
  · obtain ⟨n', hn'_col, hn'_sum⟩ := zeroErrStep_attained (reindexDMC W eX eY) b
    rw [← hn'_sum]
    have hsum : ∑ x' : X', n' x' = ∑ x : X, n' (eX x) := (Equiv.sum_comp eX n').symm
    rw [hsum]
    refine sum_le_zeroErrStep W b (fun x => n' (eX x)) fun y => ?_
    have hcol := hn'_col (eY y)
    have hrew : (∑ x' : X', if 0 < (reindexDMC W eX eY).prob x' (eY y) then n' x' else 0) =
        ∑ x : X, if 0 < W.prob x y then n' (eX x) else 0 := by
      rw [← Equiv.sum_comp eX (fun x' => if 0 < (reindexDMC W eX eY).prob x' (eY y) then n' x' else 0)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [reindexDMC]
    rwa [hrew] at hcol
  · obtain ⟨n, hn_col, hn_sum⟩ := zeroErrStep_attained W b
    rw [← hn_sum]
    have hsum : ∑ x : X, n x = ∑ x' : X', n (eX.symm x') := (Equiv.sum_comp eX.symm n).symm
    rw [hsum]
    refine sum_le_zeroErrStep (reindexDMC W eX eY) b (fun x' => n (eX.symm x')) fun y' => ?_
    have hcol := hn_col (eY.symm y')
    have hrew : (∑ x' : X', if 0 < (reindexDMC W eX eY).prob x' y' then n (eX.symm x') else 0) =
        ∑ x : X, if 0 < W.prob x (eY.symm y') then n x else 0 :=
      Fintype.sum_equiv eX.symm _ _ fun _ => rfl
    rwa [hrew]

private lemma reindexDMC_alphaPack {X Y X' Y' : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Fintype X'] [Nonempty X'] [Fintype Y']
    (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') :
    alphaPack (reindexDMC W eX eY) = alphaPack W := by
  have hmax : ∀ j : ℕ, zeroErrMaxMsg (reindexDMC W eX eY) j = zeroErrMaxMsg W j := by
    intro j
    rw [zeroErrMaxMsg_eq_iter, zeroErrMaxMsg_eq_iter]
    have hfun : zeroErrStep (reindexDMC W eX eY) = zeroErrStep W :=
      funext (reindexDMC_zeroErrStep W eX eY)
    rw [hfun]
  unfold alphaPack
  simp_rw [hmax, reindexDMC_kappa]

private lemma reindexDMC_optInputDists_iff {X Y X' Y' : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Fintype X'] [Nonempty X'] [Fintype Y']
    (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') (U' : Simplex X') :
    U' ∈ optInputDists (reindexDMC W eX eY) ↔ reindexSimplex eX.symm U' ∈ optInputDists W := by
  unfold optInputDists
  rw [reindexDMC_kappa]
  constructor
  · intro hU y
    have hy := hU (eY y)
    rw [colLoad_eq_sum_mul_suppMat] at hy ⊢
    have hrew : (∑ x' : X', U' x' * (suppMatQ (reindexDMC W eX eY) x' (eY y) : ℝ)) =
        ∑ x : X, (reindexSimplex eX.symm U') x * (suppMatQ W x y : ℝ) := by
      refine Fintype.sum_equiv eX.symm _ _ fun x' => ?_
      rw [reindexDMC_suppMatQ]; simp [reindexSimplex]
    rwa [hrew] at hy
  · intro hU y'
    have hy := hU (eY.symm y')
    rw [colLoad_eq_sum_mul_suppMat] at hy ⊢
    have hrew : (∑ x' : X', U' x' * (suppMatQ (reindexDMC W eX eY) x' y' : ℝ)) =
        ∑ x : X, (reindexSimplex eX.symm U') x * (suppMatQ W x (eY.symm y') : ℝ) := by
      refine Fintype.sum_equiv eX.symm _ _ fun x' => ?_
      rw [reindexDMC_suppMatQ]; simp [reindexSimplex]
    rwa [hrew]

private lemma reindexDMC_optOutputDists_iff {X Y X' Y' : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Fintype X'] [Nonempty X'] [Fintype Y']
    (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') (Q' : Simplex Y') :
    Q' ∈ optOutputDists (reindexDMC W eX eY) ↔ reindexSimplex eY.symm Q' ∈ optOutputDists W := by
  unfold optOutputDists
  rw [reindexDMC_kappa]
  constructor
  · intro hQ x
    have hx := hQ (eX x)
    rw [rowSuppMass_eq_sum_mul_suppMat] at hx ⊢
    have hrew : (∑ y' : Y', (suppMatQ (reindexDMC W eX eY) (eX x) y' : ℝ) * Q' y') =
        ∑ y : Y, (suppMatQ W x y : ℝ) * (reindexSimplex eY.symm Q') y := by
      refine Fintype.sum_equiv eY.symm _ _ fun y' => ?_
      rw [reindexDMC_suppMatQ]; simp [reindexSimplex]
    rwa [hrew] at hx
  · intro hQ x'
    have hx := hQ (eX.symm x')
    rw [rowSuppMass_eq_sum_mul_suppMat] at hx ⊢
    have hrew : (∑ y' : Y', (suppMatQ (reindexDMC W eX eY) x' y' : ℝ) * Q' y') =
        ∑ y : Y, (suppMatQ W (eX.symm x') y : ℝ) * (reindexSimplex eY.symm Q') y := by
      refine Fintype.sum_equiv eY.symm _ _ fun y' => ?_
      rw [reindexDMC_suppMatQ]; simp [reindexSimplex]
    rwa [hrew]

private lemma reindexDMC_activeOptimalOutputs_iff {X Y X' Y' : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Fintype X'] [Nonempty X'] [Fintype Y']
    (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') (y' : Y') :
    y' ∈ activeOptimalOutputs (reindexDMC W eX eY) ↔ eY.symm y' ∈ activeOptimalOutputs W := by
  rw [mem_activeOptimalOutputs_iff, mem_activeOptimalOutputs_iff]
  constructor
  · rintro ⟨Q', hQ', hpos⟩
    refine ⟨reindexSimplex eY.symm Q', (reindexDMC_optOutputDists_iff W eX eY Q').mp hQ', ?_⟩
    simpa [reindexSimplex] using hpos
  · rintro ⟨Q, hQ, hpos⟩
    refine ⟨reindexSimplex eY Q, ?_, ?_⟩
    · rw [reindexDMC_optOutputDists_iff]
      convert hQ using 1
      ext y; simp [reindexSimplex]
    · simpa [reindexSimplex] using hpos

private lemma reindexDMC_divCost {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') (U' : Simplex X') (Q' : Simplex Y') :
    divCost (reindexDMC W eX eY) U' Q' = divCost W (reindexSimplex eX.symm U') (reindexSimplex eY.symm Q') := by
  classical
  unfold divCost
  refine Fintype.sum_equiv eX.symm _ _ fun x' => ?_
  have hU : U' x' = (reindexSimplex eX.symm U') (eX.symm x') := by simp [reindexSimplex]
  rw [hU]
  congr 1
  unfold klDivFun
  refine Fintype.sum_equiv eY.symm _ _ fun y' => ?_
  have hrow : rowSuppMass (reindexDMC W eX eY) Q' x' =
      rowSuppMass W (reindexSimplex eY.symm Q') (eX.symm x') := by
    rw [rowSuppMass_eq_sum_mul_suppMat, rowSuppMass_eq_sum_mul_suppMat]
    refine Fintype.sum_equiv eY.symm _ _ fun y₀' => ?_
    rw [reindexDMC_suppMatQ]; simp [reindexSimplex]
  have htk : tiltedKernel (reindexDMC W eX eY) Q' x' y' =
      tiltedKernel W (reindexSimplex eY.symm Q') (eX.symm x') (eY.symm y') := by
    unfold tiltedKernel
    rw [hrow]
    by_cases hp : 0 < W.prob (eX.symm x') (eY.symm y') <;> simp [reindexDMC, reindexSimplex, hp]
  rw [htk]
  rfl

private lemma reindexDMC_B_Y {X Y X' Y' : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Fintype X'] [Nonempty X'] [Fintype Y']
    (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') :
    B_Y (reindexDMC W eX eY) = B_Y W := by
  have hDstar : ∀ U' : Simplex X', D_star (reindexDMC W eX eY) U' = D_star W (reindexSimplex eX.symm U') := by
    intro U'
    unfold D_star
    congr 1
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨Q', hQ', rfl⟩
      exact ⟨reindexSimplex eY.symm Q', (reindexDMC_optOutputDists_iff W eX eY Q').mp hQ',
        (reindexDMC_divCost W eX eY U' Q').symm⟩
    · rintro ⟨Q, hQ, rfl⟩
      refine ⟨reindexSimplex eY Q, ?_, ?_⟩
      · rw [reindexDMC_optOutputDists_iff]
        convert hQ using 1
        ext y; simp [reindexSimplex]
      · rw [reindexDMC_divCost]
        have hQeq : reindexSimplex eY.symm (reindexSimplex eY Q) = Q := by ext y; simp [reindexSimplex]
        rw [hQeq]
  unfold B_Y
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨U', hU', rfl⟩
    exact ⟨reindexSimplex eX.symm U', (reindexDMC_optInputDists_iff W eX eY U').mp hU', (hDstar U').symm⟩
  · rintro ⟨U, hU, rfl⟩
    refine ⟨reindexSimplex eX U, ?_, ?_⟩
    · rw [reindexDMC_optInputDists_iff]
      convert hU using 1
      ext x; simp [reindexSimplex]
    · rw [hDstar]
      have hUeq : reindexSimplex eX.symm (reindexSimplex eX U) = U := by ext x; simp [reindexSimplex]
      rw [hUeq]

private lemma reindexDMC_spherePackingReal {X Y X' Y' : Type*} [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] (W : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y') (R : ℝ) :
    spherePackingReal (reindexDMC W eX eY) R = spherePackingReal W R := by
  have hZ : ∀ ρ : ℝ, gallagerZ (reindexDMC W eX eY) ρ = gallagerZ W ρ := by
    intro ρ
    unfold gallagerZ
    congr 1
    ext r
    simp only [Set.mem_range]
    constructor
    · rintro ⟨π', rfl⟩
      refine ⟨reindexSimplex eX.symm π', ?_⟩
      refine (Fintype.sum_equiv eY.symm _ _ fun y' => ?_).symm
      congr 1
      refine Fintype.sum_equiv eX.symm _ _ fun x' => ?_
      simp [reindexSimplex, reindexDMC]
    · rintro ⟨π, rfl⟩
      refine ⟨reindexSimplex eX π, ?_⟩
      refine Fintype.sum_equiv eY.symm _ _ fun y' => ?_
      congr 1
      refine Fintype.sum_equiv eX.symm _ _ fun x' => ?_
      simp [reindexSimplex, reindexDMC]
  unfold spherePackingReal spherePackingExp gallagerG
  simp_rw [hZ]

private lemma dmc_ext {X Y : Type*} [Fintype X] [Fintype Y] {W₁ W₂ : DMC X Y}
    (h : ∀ x y, W₁.prob x y = W₂.prob x y) : W₁ = W₂ := by
  cases W₁; cases W₂
  congr 1
  funext x y
  exact h x y

private lemma commonCopyDMC_reindexDMC_eq {X Y X' Y' : Type*} [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] (W₀ : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y')
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    commonCopyDMC (reindexDMC W₀ eX eY) ε hε0 hε1 =
      reindexDMC (commonCopyDMC W₀ ε hε0 hε1) (Equiv.sumCongr eX eX) (Equiv.optionCongr eY) := by
  refine dmc_ext fun a o => ?_
  cases a with
  | inl x' => cases o <;> rfl
  | inr x' => cases o <;> rfl

private lemma reindexDMC_normSpParam {X Y X' Y' : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Fintype X'] [Nonempty X'] [Fintype Y'] (W₀ : DMC X Y) (eX : X ≃ X') (eY : Y ≃ Y')
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    normSpParam (reindexDMC W₀ eX eY) ε hε0 hε1 = normSpParam W₀ ε hε0 hε1 := by
  unfold normSpParam
  rw [reindexDMC_B_Y, commonCopyDMC_R0, commonCopyDMC_R0, commonCopyDMC_reindexDMC_eq]
  have hR0 : R0 (reindexDMC W₀ eX eY) = R0 W₀ := by unfold R0; rw [reindexDMC_kappa]
  rw [hR0, reindexDMC_spherePackingReal]

private lemma commonCopyDMC_normCritExp_approx_realTreeVal
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    (ht1 : normSpParam W₀ ε hε0 hε1 ≤ 1)
    {e : ℚ} (P : DQParams (commonCopyDMC W₀ ε hε0 hε1) e) :
    realTreeVal (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) P.H P.J (P.S_int : ℝ) -
      15 * (e : ℝ) / (-Real.log ε) ≤ normCritExp W₀ ε hε0 hε1 ∧
    normCritExp W₀ ε hε0 hε1 ≤
      realTreeVal (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) P.H P.J (P.S_int : ℝ) +
        15 * (e : ℝ) / (-Real.log ε) := by
  let W := commonCopyDMC W₀ ε hε0 hε1
  have hD : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  have hrW : 2 ≤ disjointSupportCount W := by rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1]
  have hκW : (disjointSupportCount W : ℝ) < kappa W := by
    rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1, commonCopyDMC_kappa W₀ hε0 hε1]
  have happrox := abs_le.mp (criticalExp_approx_any_DQParams W hrW hκW P)
  have hub := P_e_le_realTreeVal_add W₀ hε0 hε1 hfull ht1 P
  have hlb := realTreeVal_sub_le_P_e W₀ hε0 hε1 hfull P
  have hν_le : (P.ν : ℝ) ≤ (e : ℝ) / 10 := by
    have := Rat.cast_le (K := ℝ).mpr P.hν_le; simpa using this
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  have hCb_le_C : B_Y W₀ ≤ (P.C_int : ℝ) := by
    have h1 : B_Y W₀ ≤ B_star W := by
      rw [commonCopyDMC_B_star W₀ hε0 hε1 hfull]; linarith
    have h2 : B_star W ≤ W.L := B_star_le_L W
    have h3 := P.hC_int
    have h4 : (0 : ℝ) ≤ (Fintype.card (X ⊕ X) : ℝ) + (Fintype.card (Option Y) : ℝ) + R0 W := by
      have := R0_nonneg W; positivity
    linarith
  have hCb_Jh : B_Y W₀ * (P.J : ℝ) * (P.h : ℝ) ≤ (e : ℝ) := by
    have hdq2a : (P.C_int : ℝ) * ((P.J : ℝ) + 1) * (P.h : ℝ) ≤ (e : ℝ) := by
      have := Rat.cast_le (K := ℝ).mpr P.hDQ2_a; simpa [DQParams.h] using this
    have hJ_le : (P.J : ℝ) ≤ (P.J : ℝ) + 1 := by linarith
    have hh_nn : (0 : ℝ) ≤ (P.h : ℝ) := Rat.cast_nonneg.mpr P.h_pos.le
    have hC_nn : (0 : ℝ) ≤ (P.C_int : ℝ) := Nat.cast_nonneg _
    have h1 : B_Y W₀ * (P.J : ℝ) ≤ (P.C_int : ℝ) * ((P.J : ℝ) + 1) :=
      mul_le_mul hCb_le_C hJ_le (Nat.cast_nonneg _) hC_nn
    exact (mul_le_mul_of_nonneg_right h1 hh_nn).trans hdq2a
  have hcrit_eq := criticalExp_eq_B_Y_add_mul_normCritExp W₀ hε0 hε1
  constructor
  · have h1 : (-Real.log ε) *
        (realTreeVal (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) P.H P.J (P.S_int : ℝ) -
          normCritExp W₀ ε hε0 hε1) ≤ 15 * (e : ℝ) := by linarith
    have h2 : realTreeVal (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) P.H P.J (P.S_int : ℝ) -
        normCritExp W₀ ε hε0 hε1 ≤ 15 * (e : ℝ) / (-Real.log ε) :=
      (le_div_iff₀ hD).mpr (by linarith)
    linarith
  · have h1 : (-Real.log ε) *
        (normCritExp W₀ ε hε0 hε1 -
          realTreeVal (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) P.H P.J (P.S_int : ℝ)) ≤
        15 * (e : ℝ) := by linarith
    have h2 : normCritExp W₀ ε hε0 hε1 -
        realTreeVal (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) P.H P.J (P.S_int : ℝ) ≤
        15 * (e : ℝ) / (-Real.log ε) :=
      (le_div_iff₀ hD).mpr (by linarith)
    linarith

/-- **Pairwise Monotonicity & 1-Lipschitz Comparison (`DY` §1, §3)**:
    For ANY two common-copy channels sharing `(κ, α)` with `t₁ ≤ t₂ ≤ 1`,
    `0 ≤ normCritExp₂ - normCritExp₁ ≤ t₂ - t₁`. -/
theorem commonCopyDMC_normCritExp_lipschitz
    {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Nonempty X₁] [Fintype Y₁]
    [Fintype X₂] [Nonempty X₂] [Fintype Y₂]
    (W₀₁ : DMC X₁ Y₁) {ε₁ : ℝ} (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1)
    (hr₁ : 2 ≤ disjointSupportCount W₀₁) (hκ₁ : (disjointSupportCount W₀₁ : ℝ) < kappa W₀₁)
    (hfull₁ : ∀ y : Y₁, y ∈ activeOptimalOutputs W₀₁)
    (W₀₂ : DMC X₂ Y₂) {ε₂ : ℝ} (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1)
    (hr₂ : 2 ≤ disjointSupportCount W₀₂) (hκ₂ : (disjointSupportCount W₀₂ : ℝ) < kappa W₀₂)
    (hfull₂ : ∀ y : Y₂, y ∈ activeOptimalOutputs W₀₂)
    (hκ_eq : kappa W₀₁ = kappa W₀₂) (hα_eq : alphaPack W₀₁ = alphaPack W₀₂)
    (ht_le : normSpParam W₀₁ ε₁ hε₁0 hε₁1 ≤ normSpParam W₀₂ ε₂ hε₂0 hε₂1)
    (ht₂ : normSpParam W₀₂ ε₂ hε₂0 hε₂1 ≤ 1) :
    0 ≤ normCritExp W₀₂ ε₂ hε₂0 hε₂1 - normCritExp W₀₁ ε₁ hε₁0 hε₁1 ∧
    normCritExp W₀₂ ε₂ hε₂0 hε₂1 - normCritExp W₀₁ ε₁ hε₁0 hε₁1 ≤
      normSpParam W₀₂ ε₂ hε₂0 hε₂1 - normSpParam W₀₁ ε₁ hε₁0 hε₁1 := by
  let D₁ : ℝ := -Real.log ε₁
  let D₂ : ℝ := -Real.log ε₂
  have hD₁ : 0 < D₁ := neg_pos.mpr (Real.log_neg hε₁0 hε₁1)
  have hD₂ : 0 < D₂ := neg_pos.mpr (Real.log_neg hε₂0 hε₂1)
  let t₁ : ℝ := normSpParam W₀₁ ε₁ hε₁0 hε₁1
  let t₂ : ℝ := normSpParam W₀₂ ε₂ hε₂0 hε₂1
  have ht₁_nn : 0 ≤ t₁ := (div_nonneg zero_le_one (kappa_pos W₀₁).le).trans (one_div_kappa_le_normSpParam W₀₁ hε₁0 hε₁1)
  have ht₁_le1 : t₁ ≤ 1 := ht_le.trans ht₂
  have happrox_both : ∀ δ : ℝ, 0 < δ →
      normCritExp W₀₁ ε₁ hε₁0 hε₁1 ≤ normCritExp W₀₂ ε₂ hε₂0 hε₂1 + δ ∧
      normCritExp W₀₂ ε₂ hε₂0 hε₂1 - normCritExp W₀₁ ε₁ hε₁0 hε₁1 ≤ (t₂ - t₁) + δ := by
    intro δ hδ
    let K_den : ℝ := 15 * (1 / D₁ + 1 / D₂) + 1
    have hK_pos : 0 < K_den := by positivity
    have hbd_pos : 0 < min (1 / 100 : ℝ) (δ / K_den) := lt_min (by norm_num) (div_pos hδ hK_pos)
    obtain ⟨e, he_posR, he_lt_min⟩ := exists_rat_btwn hbd_pos
    have he_pos : 0 < e := Rat.cast_pos.mp he_posR
    have he_small : e < 1 / 100 := by
      have h1 : (e : ℝ) < 1 / 100 := lt_of_lt_of_le he_lt_min (min_le_left _ _)
      have h2 : (e : ℝ) < ((1 / 100 : ℚ) : ℝ) := by push_cast; exact h1
      exact Rat.cast_lt.mp h2
    have he_δ : 15 * (e : ℝ) / D₁ + 15 * (e : ℝ) / D₂ < δ := by
      have h1 : (e : ℝ) < δ / K_den := lt_of_lt_of_le he_lt_min (min_le_right _ _)
      have h2 : (e : ℝ) * K_den < δ := (lt_div_iff₀ hK_pos).mp h1
      have h3 : 15 * (e : ℝ) / D₁ + 15 * (e : ℝ) / D₂ = (e : ℝ) * (15 * (1 / D₁ + 1 / D₂)) := by ring
      dsimp only [K_den] at h2
      nlinarith
    obtain ⟨P₁, P₂, hH, hJ, hS, ha, _, _⟩ := exists_matched_DQParams_commonCopy
      W₀₁ hε₁0 hε₁1 hr₁ hκ₁ hfull₁ W₀₂ hε₂0 hε₂1 hr₂ hκ₂ hfull₂ hκ_eq hα_eq e he_pos he_small
    obtain ⟨h1_lo, h1_hi⟩ := commonCopyDMC_normCritExp_approx_realTreeVal W₀₁ hε₁0 hε₁1 hr₁ hκ₁ hfull₁ ht₁_le1 P₁
    obtain ⟨h2_lo, h2_hi⟩ := commonCopyDMC_normCritExp_approx_realTreeVal W₀₂ hε₂0 hε₂1 hr₂ hκ₂ hfull₂ ht₂ P₂
    rw [← hκ_eq, ← hH, ← hJ, ← hS, ← ha] at h2_lo h2_hi
    have hlip := realTreeVal_lipschitz (κ := kappa W₀₁) (a_plus := (P₁.a_plus : ℝ))
      (t₁ := t₁) (t₂ := t₂) (H := P₁.H) (J := P₁.J) (S := (P₁.S_int : ℝ))
      (kappa_pos W₀₁).le P₁.H_pos (Rat.cast_nonneg.mpr P₁.a_plus_pos.le) (Nat.cast_nonneg _)
      ht₁_nn ht_le ht₂
    dsimp only [t₁, t₂, D₁, D₂] at hlip he_δ ⊢
    constructor <;> linarith
  constructor
  · have hle : normCritExp W₀₁ ε₁ hε₁0 hε₁1 ≤ normCritExp W₀₂ ε₂ hε₂0 hε₂1 :=
      le_of_forall_pos_le_add fun δ hδ => (happrox_both δ hδ).1
    linarith
  · exact le_of_forall_pos_le_add fun δ hδ => (happrox_both δ hδ).2

/-- **Pairwise Universality (`DY` §1)**:
    Any two common-copy channels with the same `(κ, α, t)` (`t ≤ 1`) have the exact same
    normalized critical exponent. -/
theorem commonCopyDMC_normCritExp_eq_of_same_triple
    {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Nonempty X₁] [Fintype Y₁]
    [Fintype X₂] [Nonempty X₂] [Fintype Y₂]
    (W₀₁ : DMC X₁ Y₁) {ε₁ : ℝ} (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1)
    (hr₁ : 2 ≤ disjointSupportCount W₀₁) (hκ₁ : (disjointSupportCount W₀₁ : ℝ) < kappa W₀₁)
    (hfull₁ : ∀ y : Y₁, y ∈ activeOptimalOutputs W₀₁)
    (W₀₂ : DMC X₂ Y₂) {ε₂ : ℝ} (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1)
    (hr₂ : 2 ≤ disjointSupportCount W₀₂) (hκ₂ : (disjointSupportCount W₀₂ : ℝ) < kappa W₀₂)
    (hfull₂ : ∀ y : Y₂, y ∈ activeOptimalOutputs W₀₂)
    (hκ_eq : kappa W₀₁ = kappa W₀₂) (hα_eq : alphaPack W₀₁ = alphaPack W₀₂)
    (ht_eq : normSpParam W₀₁ ε₁ hε₁0 hε₁1 = normSpParam W₀₂ ε₂ hε₂0 hε₂1)
    (ht1 : normSpParam W₀₁ ε₁ hε₁0 hε₁1 ≤ 1) :
    normCritExp W₀₁ ε₁ hε₁0 hε₁1 = normCritExp W₀₂ ε₂ hε₂0 hε₂1 := by
  have h1 := commonCopyDMC_normCritExp_lipschitz W₀₁ hε₁0 hε₁1 hr₁ hκ₁ hfull₁
    W₀₂ hε₂0 hε₂1 hr₂ hκ₂ hfull₂ hκ_eq hα_eq ht_eq.le (ht_eq ▸ ht1)
  linarith

/-- **Realizability predicate** for a triple `(κ, a, t)` in `Type 0`. -/
def IsRealizableCommonCopyTriple (κ a t : ℝ) : Prop :=
  ∃ (m k : ℕ) (_ : NeZero m) (W₀ : DMC (Fin m) (Fin k))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1),
    2 ≤ disjointSupportCount W₀ ∧ (disjointSupportCount W₀ : ℝ) < kappa W₀ ∧
    (∀ y : Fin k, y ∈ activeOptimalOutputs W₀) ∧
    kappa W₀ = κ ∧ alphaPack W₀ = a ∧ normSpParam W₀ ε hε0 hε1 = t

/-- **Universal normalized critical exponent `𝓕(κ, a, t)` (`DY` §1)**. -/
noncomputable def universalF (κ a t : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (m k : ℕ) (_ : NeZero m) (W₀ : DMC (Fin m) (Fin k))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1),
    2 ≤ disjointSupportCount W₀ ∧ (disjointSupportCount W₀ : ℝ) < kappa W₀ ∧
    (∀ y : Fin k, y ∈ activeOptimalOutputs W₀) ∧
    kappa W₀ = κ ∧ alphaPack W₀ = a ∧ normSpParam W₀ ε hε0 hε1 = t ∧
    v = normCritExp W₀ ε hε0 hε1 }

/-- Every valid common-copy channel in any universe gives a realizable triple `(κ, α, t)`. -/
lemma isRealizableCommonCopyTriple_of_dmc {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀) :
    IsRealizableCommonCopyTriple (kappa W₀) (alphaPack W₀) (normSpParam W₀ ε hε0 hε1) := by
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  have hm : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  refine ⟨Fintype.card X, Fintype.card Y, hm, reindexDMC W₀ eX eY, ε, hε0, hε1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [reindexDMC_disjointSupportCount]
  · rwa [reindexDMC_disjointSupportCount, reindexDMC_kappa]
  · intro y'; rw [reindexDMC_activeOptimalOutputs_iff]; exact hfull _
  · exact reindexDMC_kappa W₀ eX eY
  · exact reindexDMC_alphaPack W₀ eX eY
  · exact reindexDMC_normSpParam W₀ eX eY hε0 hε1

/-- **`DY` (1) Universal Representation**:
    For every common-copy channel `W = commonCopyDMC W₀ ε` with `t ≤ 1`,
    `normCritExp W₀ ε = universalF (kappa W₀) (alphaPack W₀) t`, and hence
    `criticalExp W = B_Y W₀ + (-Real.log ε) * universalF (kappa W₀) (alphaPack W₀) t`. -/
theorem universalF_eq_normCritExp {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    (ht1 : normSpParam W₀ ε hε0 hε1 ≤ 1) :
    universalF (kappa W₀) (alphaPack W₀) (normSpParam W₀ ε hε0 hε1) =
      normCritExp W₀ ε hε0 hε1 := by
  have hset : { v : ℝ | ∃ (m k : ℕ) (_ : NeZero m) (W₀' : DMC (Fin m) (Fin k))
      (ε' : ℝ) (hε'0 : 0 < ε') (hε'1 : ε' < 1),
      2 ≤ disjointSupportCount W₀' ∧ (disjointSupportCount W₀' : ℝ) < kappa W₀' ∧
      (∀ y : Fin k, y ∈ activeOptimalOutputs W₀') ∧
      kappa W₀' = kappa W₀ ∧ alphaPack W₀' = alphaPack W₀ ∧
      normSpParam W₀' ε' hε'0 hε'1 = normSpParam W₀ ε hε0 hε1 ∧
      v = normCritExp W₀' ε' hε'0 hε'1 } = {normCritExp W₀ ε hε0 hε1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, k, hm, W₀', ε', hε'0, hε'1, hr', hκ', hfull', hκeq, hαeq, hteq, rfl⟩
      have : NeZero m := hm
      exact commonCopyDMC_normCritExp_eq_of_same_triple W₀' hε'0 hε'1 hr' hκ' hfull'
        W₀ hε0 hε1 hr hκ hfull hκeq hαeq hteq (hteq.symm ▸ ht1)
    · rintro rfl
      obtain ⟨m, k, hm, W₀', ε', hε'0, hε'1, hr', hκ', hfull', hκeq, hαeq, hteq⟩ :=
        isRealizableCommonCopyTriple_of_dmc W₀ hε0 hε1 hr hκ hfull
      have : NeZero m := hm
      refine ⟨m, k, hm, W₀', ε', hε'0, hε'1, hr', hκ', hfull', hκeq, hαeq, hteq, ?_⟩
      exact commonCopyDMC_normCritExp_eq_of_same_triple W₀ hε0 hε1 hr hκ hfull
        W₀' hε'0 hε'1 hr' hκ' hfull' hκeq.symm hαeq.symm hteq.symm ht1
  unfold universalF
  rw [hset, csSup_singleton]

/-- **`DY` (1) Main Formula**: `criticalExp W = B_Y W₀ + (-Real.log ε) * universalF κ α t` for `t ≤ 1`. -/
theorem commonCopyDMC_criticalExp_eq_universalF {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    (ht1 : normSpParam W₀ ε hε0 hε1 ≤ 1) :
    criticalExp (commonCopyDMC W₀ ε hε0 hε1) =
      B_Y W₀ + (-Real.log ε) * universalF (kappa W₀) (alphaPack W₀) (normSpParam W₀ ε hε0 hε1) := by
  rw [universalF_eq_normCritExp W₀ hε0 hε1 hr hκ hfull ht1,
    ← criticalExp_eq_B_Y_add_mul_normCritExp W₀ hε0 hε1]

/-- **`DY` (1) Bounds on `universalF`**: `t ≤ universalF κ a t ≤ 1` for every realizable triple with `t ≤ 1`. -/
theorem universalF_bounds {κ a t : ℝ} (hreal : IsRealizableCommonCopyTriple κ a t) (ht1 : t ≤ 1) :
    t ≤ universalF κ a t ∧ universalF κ a t ≤ 1 := by
  obtain ⟨m, k, hm, W₀, ε, hε0, hε1, hr, hκ, hfull, rfl, rfl, rfl⟩ := hreal
  have : NeZero m := hm
  rw [universalF_eq_normCritExp W₀ hε0 hε1 hr hκ hfull ht1]
  exact commonCopyDMC_normCritExp_bounds W₀ hε0 hε1 hr hκ hfull ht1

/-- **`DY` (1) Monotonicity & 1-Lipschitzness of `universalF`** in `t` on realizable triples. -/
theorem universalF_lipschitz {κ a t₁ t₂ : ℝ}
    (h1 : IsRealizableCommonCopyTriple κ a t₁) (h2 : IsRealizableCommonCopyTriple κ a t₂)
    (ht_le : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    0 ≤ universalF κ a t₂ - universalF κ a t₁ ∧
    universalF κ a t₂ - universalF κ a t₁ ≤ t₂ - t₁ := by
  obtain ⟨m₁, k₁, hm₁, W₀₁, ε₁, hε₁0, hε₁1, hr₁, hκ₁, hfull₁, hκ1, hα1, ht1⟩ := h1
  obtain ⟨m₂, k₂, hm₂, W₀₂, ε₂, hε₂0, hε₂1, hr₂, hκ₂, hfull₂, hκ2, hα2, ht2⟩ := h2
  have : NeZero m₁ := hm₁
  have : NeZero m₂ := hm₂
  rw [← hκ1, ← hα1, ← ht1, universalF_eq_normCritExp W₀₁ hε₁0 hε₁1 hr₁ hκ₁ hfull₁ (ht1.symm ▸ ht_le.trans ht₂)]
  rw [hκ1, hα1, ← hκ2, ← hα2, ← ht2, universalF_eq_normCritExp W₀₂ hε₂0 hε₂1 hr₂ hκ₂ hfull₂ (ht2.symm ▸ ht₂)]
  exact commonCopyDMC_normCritExp_lipschitz W₀₁ hε₁0 hε₁1 hr₁ hκ₁ hfull₁
    W₀₂ hε₂0 hε₂1 hr₂ hκ₂ hfull₂ (hκ1.trans hκ2.symm) (hα1.trans hα2.symm)
    (by rw [ht1, ht2]; exact ht_le) (ht2.symm ▸ ht₂)

/-- **`DY` §1**: `universalF κ a 1 = 1` at any realizable triple with `t = 1`. -/
theorem universalF_at_one {κ a : ℝ} (hreal : IsRealizableCommonCopyTriple κ a 1) :
    universalF κ a 1 = 1 := by
  obtain ⟨hlo, hhi⟩ := universalF_bounds hreal le_rfl
  linarith

/-- **`DY` (2) Sufficiency**: if `1 - 1 / kappa W₀ ≤ alphaPack W₀` and `t ≤ 1`,
    then `normCritExp W₀ ε hε0 hε1 = 1`. -/
theorem commonCopyDMC_normCritExp_eq_one_of_ge {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    (hα : 1 - 1 / kappa W₀ ≤ alphaPack W₀)
    (ht1 : normSpParam W₀ ε hε0 hε1 ≤ 1) :
    normCritExp W₀ ε hε0 hε1 = 1 := by
  let W := commonCopyDMC W₀ ε hε0 hε1
  have hD : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  have hrW : 2 ≤ disjointSupportCount W := by rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1]
  have hκW : (disjointSupportCount W : ℝ) < kappa W := by
    rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1, commonCopyDMC_kappa W₀ hε0 hε1]
  have hle1 : normCritExp W₀ ε hε0 hε1 ≤ 1 :=
    (commonCopyDMC_normCritExp_bounds W₀ hε0 hε1 hr hκ hfull ht1).2
  apply le_antisymm hle1
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hbd_pos : 0 < min (1 / 100 : ℝ) (δ / (15 / (-Real.log ε) + 2)) :=
    lt_min (by norm_num) (div_pos hδ (by positivity))
  obtain ⟨e, he_posR, he_lt_min⟩ := exists_rat_btwn hbd_pos
  have he_pos : 0 < e := Rat.cast_pos.mp he_posR
  have he_small : e < 1 / 100 := by
    have h1 : (e : ℝ) < 1 / 100 := lt_of_lt_of_le he_lt_min (min_le_left _ _)
    have h2 : (e : ℝ) < ((1 / 100 : ℚ) : ℝ) := by push_cast; exact h1
    exact Rat.cast_lt.mp h2
  obtain ⟨P, _, _, _, _, _⟩ := exists_DQParams_commonCopy_custom W₀ hε0 hε1 hr hκ hfull
    e he_pos he_small 1 3 1 1 (alphaPack W₀ + 1) (by linarith)
  have ha_ge : 1 - 1 / kappa W₀ ≤ (P.a_plus : ℝ) := by
    have h1 : alphaPack W ≤ (P.a_plus : ℝ) := P.ha_plus_ge
    rw [commonCopyDMC_alphaPack W₀ hε0 hε1] at h1
    linarith
  have hS_ge1 : (1 : ℝ) ≤ (P.S_int : ℝ) := by
    have := P.hS_ge; exact_mod_cast (by omega : 1 ≤ P.S_int)
  have hκ_gt1 : 1 < kappa W₀ := by
    have : (2 : ℝ) ≤ (disjointSupportCount W₀ : ℝ) := by exact_mod_cast hr
    linarith
  have hok := RealTreeOK_high_alpha (t := normSpParam W₀ ε hε0 hε1) (J := P.J) hκ_gt1 P.H_pos hS_ge1 ha_ge
  have hJH_le1 : (P.J : ℝ) / (P.H : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr P.H_pos)).mpr (Nat.cast_le.mpr P.hH_gt.le)
  have hJH_nn : 0 ≤ (P.J : ℝ) / (P.H : ℝ) := by positivity
  have hT_ge : 1 - (P.J : ℝ) / (P.H : ℝ) ≤
      realTreeVal (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1) P.H P.J (P.S_int : ℝ) :=
    le_realTreeVal_of_ok (by linarith) (by linarith) hok
  have happrox := (commonCopyDMC_normCritExp_approx_realTreeVal W₀ hε0 hε1 hr hκ hfull ht1 P).1
  have hJH_le_e : (P.J : ℝ) / (P.H : ℝ) ≤ (e : ℝ) := by
    have hdq2a : (P.C_int : ℝ) * ((P.J : ℝ) + 1) * (P.h : ℝ) ≤ (e : ℝ) := by
      have := Rat.cast_le (K := ℝ).mpr P.hDQ2_a; simpa [DQParams.h] using this
    have hC1 : (1 : ℝ) ≤ (P.C_int : ℝ) := by
      have := P.hC_int; have := W.L_nonneg; have := R0_nonneg W
      have : (0 : ℝ) ≤ (Fintype.card (X ⊕ X) : ℝ) + (Fintype.card (Option Y) : ℝ) := by positivity
      linarith
    have hh_eq : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
    have h1 : (P.J : ℝ) * (P.h : ℝ) ≤ (P.C_int : ℝ) * ((P.J : ℝ) + 1) * (P.h : ℝ) := by
      have h1' : (P.J : ℝ) ≤ (P.C_int : ℝ) * ((P.J : ℝ) + 1) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1' (Rat.cast_nonneg.mpr P.h_pos.le)
    rw [hh_eq] at h1 hdq2a
    have hrew : (P.J : ℝ) * (1 / (P.H : ℝ)) = (P.J : ℝ) / (P.H : ℝ) := by ring
    linarith
  have he_δ : (e : ℝ) + 15 * (e : ℝ) / (-Real.log ε) < δ := by
    have h1 : (e : ℝ) < δ / (15 / (-Real.log ε) + 2) := lt_of_lt_of_le he_lt_min (min_le_right _ _)
    have hden : 0 < 15 / (-Real.log ε) + 2 := by positivity
    have h2 : (e : ℝ) * (15 / (-Real.log ε) + 2) < δ := (lt_div_iff₀ hden).mp h1
    have hrew : (e : ℝ) + 15 * (e : ℝ) / (-Real.log ε) = (e : ℝ) * (15 / (-Real.log ε) + 1) := by ring
    nlinarith
  linarith

end UniversalComparison

section UpperEndpointExclusion

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- Positive prefix probability is bounded below by `exp(-i * W.L)`. -/
private lemma exp_neg_mul_L_le_prefixProb_of_pos (W : DMC X Y) {n M i : ℕ}
    (enc : FeedbackEncoder X Y n M) (m : Fin M) (hi : i ≤ n) (y : Fin i → Y)
    (hpos : 0 < prefixProb W enc m i hi y) :
    Real.exp (-(i : ℝ) * W.L) ≤ prefixProb W enc m i hi y := by
  unfold prefixProb at hpos ⊢
  have hfac : ∀ s : Fin i, Real.exp (-W.L) ≤
      W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 hi⟩ m (fun u : Fin s.1 => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s) := by
    intro s
    have hsp : 0 < W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 hi⟩ m
        (fun u : Fin s.1 => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s) := by
      by_contra hle0
      have hz : W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 hi⟩ m
          (fun u : Fin s.1 => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s) = 0 :=
        le_antisymm (not_lt.mp hle0) (W.nonneg _ _)
      have hp0 : (∏ t : Fin i, W.prob (enc.encode ⟨t.1, lt_of_lt_of_le t.2 hi⟩ m
          (fun u : Fin t.1 => y ⟨u.1, lt_trans u.2 t.2⟩)) (y t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) hz
      linarith
    exact W.exp_neg_L_le hsp
  have hprod_le : ∀ (s : Finset (Fin i)) (f g : Fin i → ℝ),
      (∀ t ∈ s, 0 ≤ f t) → (∀ t ∈ s, f t ≤ g t) → ∏ t ∈ s, f t ≤ ∏ t ∈ s, g t := by
    classical
    intro s f g
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a t ha ih =>
      intro hf hfg
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa := hf a (Finset.mem_insert_self a t)
      have hft := fun x hx => hf x (Finset.mem_insert_of_mem hx)
      have hga := hfa.trans (hfg a (Finset.mem_insert_self a t))
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih hft fun x hx => hfg x (Finset.mem_insert_of_mem hx)) (Finset.prod_nonneg hft) hga
  calc Real.exp (-(i : ℝ) * W.L)
      = Real.exp ((i : ℝ) * (-W.L)) := by ring_nf
    _ = (Real.exp (-W.L)) ^ i := by rw [Real.exp_nat_mul]
    _ = ∏ _s : Fin i, Real.exp (-W.L) := by simp
    _ ≤ ∏ s : Fin i, W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 hi⟩ m
          (fun u : Fin s.1 => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s) :=
        hprod_le Finset.univ _ _ (fun _ _ => (Real.exp_pos _).le) (fun s _ => hfac s)

/-- **`DY` §5 Prefix Compatibility Cap**:
    For any code whose average error is strictly below
    `(1/2) * exp(-n * (B + δ + τ * (W.L + R0 W)))`, every prefix `y : Fin i → Y` with
    `i ≤ τ * n` and `N₀ ≤ n - i` has strictly fewer than `S₀ * κ^(n - i)` compatible messages. -/
private lemma prefix_compat_card_lt_of_high_exp (W : DMC X Y)
    (hκ1 : 1 ≤ kappa W)
    {δ τ : ℝ} (hδ : 0 < δ) (_hτ0 : 0 ≤ τ)
    {S₀ N₀ : ℕ} (hS₀ : 1 ≤ S₀)
    (hDM₀ : ∀ j ≥ N₀, ∀ M : ℕ, (S₀ : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + δ)) ≤ optAvgErr W j M)
    {n i : ℕ} (hi : i ≤ n) (hiτ : (i : ℝ) ≤ τ * (n : ℝ)) (hN₀ : N₀ ≤ n - i)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W)))
    (hcode : avgErr W code < (1 / 2 : ℝ) *
      Real.exp (-(n : ℝ) * (spherePackingReal W (R0 W) + δ + τ * (W.L + R0 W))))
    (y : Fin i → Y) :
    letI := Classical.decPred (fun m : Fin (exactMsgCount n (R0 W)) => 0 < prefixProb W code.enc m i hi y)
    ((Finset.univ.filter (fun m : Fin (exactMsgCount n (R0 W)) =>
      0 < prefixProb W code.enc m i hi y)).card : ℝ) <
      (S₀ : ℝ) * (kappa W) ^ (n - i) := by
  classical
  let M : ℕ := exactMsgCount n (R0 W)
  let q : ℕ := n - i
  let compat : Finset (Fin M) := Finset.univ.filter (fun m : Fin M => 0 < prefixProb W code.enc m i hi y)
  by_contra hge
  push Not at hge
  have hS₀_pos : (0 : ℝ) < (S₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_posR : (0 : ℝ) < (compat.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hS₀_pos (pow_pos (kappa_pos W) q)) hge
  have hcard_pos : 0 < compat.card := by exact_mod_cast hcard_posR
  let eC : Fin compat.card ≃ compat := (Fintype.equivFinOfCardEq (by simp)).symm
  let subEnc : FeedbackEncoder X Y q compat.card :=
    ⟨fun s m pref => code.enc.encode ⟨i + s.1, by omega⟩ (eC m).1 (concatUpTo y pref)⟩
  let subDec : FeedbackDecoder Y q compat.card := fun suf =>
    let d := code.dec (prefAppend hi y suf)
    if h : d ∈ compat then eC.symm ⟨d, h⟩ else ⟨0, hcard_pos⟩
  let subCode : FeedbackCode X Y q compat.card := ⟨subEnc, subDec⟩
  have hcond_le : ∀ m : Fin compat.card, condErr W subCode m ≤ remCondErr W code (eC m).1 i hi y := by
    intro m
    unfold condErr remCondErr
    refine Finset.sum_le_sum fun suf _ => ?_
    have hpath : pathProb W subCode.enc m suf = segProb W code.enc (eC m).1 hi le_rfl y suf := rfl
    rw [hpath]
    by_cases hdec : code.dec (prefAppend hi y suf) = (eC m).1
    · have hmem : code.dec (prefAppend hi y suf) ∈ compat := hdec ▸ (eC m).2
      have hsub_dec : subCode.dec suf = m := by
        dsimp only [subCode, subDec]
        simp only [hmem, ↓reduceDIte]
        have hsub : (⟨code.dec (prefAppend hi y suf), hmem⟩ : compat) = eC m := Subtype.ext hdec
        rw [hsub, Equiv.symm_apply_apply]
      simp [hdec, hsub_dec]
    · simp only [hdec, ↓reduceIte]
      split_ifs
      · exact segProb_nonneg W code.enc (eC m).1 hi le_rfl y suf
      · exact le_rfl
  have hdm := (hDM₀ q hN₀ compat.card hge).trans (optAvgErr_le W subCode)
  have hsum_rem_ge : (compat.card : ℝ) * Real.exp (-(q : ℝ) * (spherePackingReal W (R0 W) + δ)) ≤
      ∑ m ∈ compat, remCondErr W code m i hi y := by
    have h1 : (compat.card : ℝ) * avgErr W subCode = ∑ m : Fin compat.card, condErr W subCode m := by
      unfold avgErr; field_simp [hcard_posR.ne']
    have h2 : ∑ m : Fin compat.card, condErr W subCode m ≤ ∑ m : Fin compat.card, remCondErr W code (eC m).1 i hi y :=
      Finset.sum_le_sum fun m _ => hcond_le m
    have h3 : ∑ m : Fin compat.card, remCondErr W code (eC m).1 i hi y =
        ∑ m ∈ compat, remCondErr W code m i hi y := by
      rw [Equiv.sum_comp eC (fun x : compat => remCondErr W code x.1 i hi y)]
      exact Finset.sum_attach compat (fun m => remCondErr W code m i hi y)
    have h4 : (compat.card : ℝ) * Real.exp (-(q : ℝ) * (spherePackingReal W (R0 W) + δ)) ≤
        (compat.card : ℝ) * avgErr W subCode := mul_le_mul_of_nonneg_left hdm hcard_posR.le
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (exactMsgCount_pos n (R0 W))
  have hM_le : (M : ℝ) ≤ 2 * (kappa W) ^ n := by
    have hlt := exactMsgCount_lt_kappa_pow_add_one W n
    have h1 : (1 : ℝ) ≤ (kappa W) ^ n := one_le_pow₀ hκ1
    linarith
  have havg_lb : (M : ℝ)⁻¹ * Real.exp (-(i : ℝ) * W.L) * (∑ m ∈ compat, remCondErr W code m i hi y) ≤
      avgErr W code := by
    rw [← avgErr_eq_sum_prefix_remCondErr W code i hi, Finset.mul_sum]
    calc ∑ m ∈ compat, (M : ℝ)⁻¹ * Real.exp (-(i : ℝ) * W.L) * remCondErr W code m i hi y
        ≤ ∑ m ∈ compat, (M : ℝ)⁻¹ * prefixProb W code.enc m i hi y * remCondErr W code m i hi y := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hpm := (Finset.mem_filter.mp hm).2
          have hlb := exp_neg_mul_L_le_prefixProb_of_pos W code.enc m hi y hpm
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hM_pos.le))
            (remCondErr_nonneg W code m i hi y)
      _ ≤ ∑ m : Fin M, (M : ℝ)⁻¹ * prefixProb W code.enc m i hi y * remCondErr W code m i hi y := by
          refine Finset.sum_le_univ_sum_of_nonneg fun m => ?_
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hM_pos.le)
            (prefixProb_nonneg W code.enc m i hi y)) (remCondErr_nonneg W code m i hi y)
      _ ≤ ∑ m : Fin M, ∑ y' : Fin i → Y,
            (M : ℝ)⁻¹ * prefixProb W code.enc m i hi y' * remCondErr W code m i hi y' := by
          refine Finset.sum_le_sum fun m _ => ?_
          refine Finset.single_le_sum
            (f := fun y' : Fin i → Y => (M : ℝ)⁻¹ * prefixProb W code.enc m i hi y' * remCondErr W code m i hi y')
            (fun y' _ => ?_) (Finset.mem_univ y)
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hM_pos.le)
            (prefixProb_nonneg W code.enc m i hi y')) (remCondErr_nonneg W code m i hi y')
  have hS₀_ge1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀
  have hcard_lb : (kappa W) ^ q ≤ (compat.card : ℝ) := by
    have h1 : 1 * (kappa W) ^ q ≤ (S₀ : ℝ) * (kappa W) ^ q :=
      mul_le_mul_of_nonneg_right hS₀_ge1 (pow_nonneg (kappa_pos W).le q)
    linarith
  have hratio : (1 / 2 : ℝ) * Real.exp (-(i : ℝ) * R0 W) ≤ (M : ℝ)⁻¹ * (compat.card : ℝ) := by
    have hκp : 0 < (kappa W) ^ n := pow_pos (kappa_pos W) n
    have hinv : (2 * (kappa W) ^ n)⁻¹ ≤ (M : ℝ)⁻¹ :=
      inv_anti₀ hM_pos hM_le
    have hpow_split : (kappa W) ^ n = (kappa W) ^ i * (kappa W) ^ q := by
      rw [← pow_add]; congr 1; omega
    have hexp_i : Real.exp (-(i : ℝ) * R0 W) = ((kappa W) ^ i)⁻¹ := by
      rw [neg_mul, Real.exp_neg, exp_mul_R0_eq_kappa_pow]
    calc (1 / 2 : ℝ) * Real.exp (-(i : ℝ) * R0 W)
        = (2 * (kappa W) ^ n)⁻¹ * (kappa W) ^ q := by
          rw [hexp_i, hpow_split]
          have h1 : (kappa W) ^ i ≠ 0 := (pow_pos (kappa_pos W) i).ne'
          have h2 : (kappa W) ^ q ≠ 0 := (pow_pos (kappa_pos W) q).ne'
          field_simp [h1, h2]
      _ ≤ (M : ℝ)⁻¹ * (compat.card : ℝ) :=
          mul_le_mul hinv hcard_lb (pow_nonneg (kappa_pos W).le q) (inv_nonneg.mpr hM_pos.le)
  have hB_nn : 0 ≤ spherePackingReal W (R0 W) :=
    (B_Y_nonneg W).trans (B_Y_le_spherePackingReal W)
  have hexp_mono : Real.exp (-(n : ℝ) * (spherePackingReal W (R0 W) + δ + τ * (W.L + R0 W))) ≤
      Real.exp (-(i : ℝ) * R0 W) * Real.exp (-(i : ℝ) * W.L) *
        Real.exp (-(q : ℝ) * (spherePackingReal W (R0 W) + δ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hq_le : (q : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n i)
    have hLR_nn : 0 ≤ W.L + R0 W := add_nonneg W.L_nonneg (R0_nonneg W)
    nlinarith
  have hfinal : (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * (spherePackingReal W (R0 W) + δ + τ * (W.L + R0 W))) ≤
      avgErr W code := by
    calc (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * (spherePackingReal W (R0 W) + δ + τ * (W.L + R0 W)))
        ≤ (1 / 2 : ℝ) * (Real.exp (-(i : ℝ) * R0 W) * Real.exp (-(i : ℝ) * W.L) *
            Real.exp (-(q : ℝ) * (spherePackingReal W (R0 W) + δ))) :=
          mul_le_mul_of_nonneg_left hexp_mono (by norm_num)
      _ = ((1 / 2 : ℝ) * Real.exp (-(i : ℝ) * R0 W)) * Real.exp (-(i : ℝ) * W.L) *
            Real.exp (-(q : ℝ) * (spherePackingReal W (R0 W) + δ)) := by ring
      _ ≤ ((M : ℝ)⁻¹ * (compat.card : ℝ)) * Real.exp (-(i : ℝ) * W.L) *
            Real.exp (-(q : ℝ) * (spherePackingReal W (R0 W) + δ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = (M : ℝ)⁻¹ * Real.exp (-(i : ℝ) * W.L) *
            ((compat.card : ℝ) * Real.exp (-(q : ℝ) * (spherePackingReal W (R0 W) + δ))) := by ring
      _ ≤ (M : ℝ)⁻¹ * Real.exp (-(i : ℝ) * W.L) * (∑ m ∈ compat, remCondErr W code m i hi y) :=
          mul_le_mul_of_nonneg_left hsum_rem_ge (mul_nonneg (inv_nonneg.mpr hM_pos.le) (Real.exp_pos _).le)
      _ ≤ avgErr W code := havg_lb
  linarith

/-- Early-prefix mass cap `≤ S₀` on a `DRState` satisfying `DRInv`. -/
private lemma drInv_early_mass_le {W : DMC X Y} {e : ℚ} {P : DQParams W e}
    (b : ℚ) {S₀ : ℕ} {n j l : ℕ} (hj : j ≤ P.H)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W)))
    (hcompat : ∀ y : Fin (tBnd P n j) → Y,
      letI := Classical.decPred (fun m : Fin (exactMsgCount n (R0 W)) =>
        0 < prefixProb W code.enc m (tBnd P n j) (tBnd_le_n P n hj) y)
      ((Finset.univ.filter (fun m : Fin (exactMsgCount n (R0 W)) =>
        0 < prefixProb W code.enc m (tBnd P n j) (tBnd_le_n P n hj) y)).card : ℝ) <
        (S₀ : ℝ) * (kappa W) ^ (qRem P n j))
    {st : DRState P n j} (hinv : DRInv hj l code st) :
    letI := st.fintypeTimes
    (∑ c : P.CostIdx j, (P.activeCoeff b j c : ℝ) * st.binMass c) ≤ (S₀ : ℝ) := by
  classical
  let _ := st.fintypeTimes
  rw [st.sum_activeCoeff_binMass b]
  have hstep1 : (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times, ∑ y : Fin (tBnd P n j) → Y,
      st.muAct b i τ y) ≤
      ∑ τ : st.Times, ∑ y : Fin (tBnd P n j) → Y, ∑ i : Fin (exactMsgCount n (R0 W)), st.mu i τ y := by
    calc ∑ i, ∑ τ, ∑ y, st.muAct b i τ y
        ≤ ∑ i, ∑ τ, ∑ y, st.mu i τ y :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun y _ =>
            st.muAct_le_mu b i τ y
      _ = ∑ τ, ∑ i, ∑ y, st.mu i τ y := Finset.sum_comm
      _ = ∑ τ, ∑ y, ∑ i, st.mu i τ y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  refine hstep1.trans ?_
  have hinner : ∀ (τ : st.Times) (y : Fin (tBnd P n j) → Y),
      (∑ i : Fin (exactMsgCount n (R0 W)), st.mu i τ y) ≤ (S₀ : ℝ) * st.pRef τ y := by
    intro τ y
    let compat : Finset (Fin (exactMsgCount n (R0 W))) :=
      Finset.univ.filter (fun m => 0 < prefixProb W code.enc m (tBnd P n j) (tBnd_le_n P n hj) y)
    have hpt : ∀ i : Fin (exactMsgCount n (R0 W)),
        st.mu i τ y ≤ if i ∈ compat then ((kappa W) ^ (qRem P n j))⁻¹ * st.pRef τ y else 0 := by
      intro i
      by_cases hm : i ∈ compat
      · simp only [hm, ↓reduceIte]
        exact hinv.dr1 i τ y
      · simp only [hm, ↓reduceIte]
        have hp0 : prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n hj) y = 0 := by
          have hnot : ¬ 0 < prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n hj) y := by
            simpa [compat] using hm
          exact le_antisymm (not_lt.mp hnot) (prefixProb_nonneg W code.enc i _ _ y)
        have hle0 := hinv.dr2 i τ y
        rw [hp0, mul_zero, zero_mul] at hle0
        exact hle0
    have hsum_le : (∑ i : Fin (exactMsgCount n (R0 W)), st.mu i τ y) ≤
        (compat.card : ℝ) * (((kappa W) ^ (qRem P n j))⁻¹ * st.pRef τ y) := by
      calc ∑ i, st.mu i τ y
          ≤ ∑ i, if i ∈ compat then ((kappa W) ^ (qRem P n j))⁻¹ * st.pRef τ y else 0 :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = (compat.card : ℝ) * (((kappa W) ^ (qRem P n j))⁻¹ * st.pRef τ y) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (compat.card : ℝ) ≤ (S₀ : ℝ) * (kappa W) ^ (qRem P n j) := (hcompat y).le
    have hcoeff_nn : 0 ≤ ((kappa W) ^ (qRem P n j))⁻¹ * st.pRef τ y :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (kappa_pos W).le _)) (st.pRef_nonneg τ y)
    have hkp : (kappa W) ^ (qRem P n j) ≠ 0 := (pow_pos (kappa_pos W) _).ne'
    calc ∑ i, st.mu i τ y
        ≤ (compat.card : ℝ) * (((kappa W) ^ (qRem P n j))⁻¹ * st.pRef τ y) := hsum_le
      _ ≤ ((S₀ : ℝ) * (kappa W) ^ (qRem P n j)) * (((kappa W) ^ (qRem P n j))⁻¹ * st.pRef τ y) :=
          mul_le_mul_of_nonneg_right hcard_le hcoeff_nn
      _ = (S₀ : ℝ) * st.pRef τ y := by field_simp [hkp]
  calc ∑ τ, ∑ y, ∑ i, st.mu i τ y
      ≤ ∑ τ, ∑ y, (S₀ : ℝ) * st.pRef τ y :=
        Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun y _ => hinner τ y
    _ = (S₀ : ℝ) * ∑ τ, ∑ y, st.pRef τ y := by simp_rw [← Finset.mul_sum]
    _ = (S₀ : ℝ) := by rw [st.pRef_sum, mul_one]

private lemma tendsto_sum_dy {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (c i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun k => ∑ i ∈ insert a t, f i k) = fun k => f a k + ∑ i ∈ t, f i k := by
      funext k; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma forall₂_mem_zip {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ p ∈ l₁.zip l₂, R p.1 p.2 := by
  induction h with
  | nil => intro p hp; simp at hp
  | @cons a b l₁' l₂' hab _ ih =>
    intro p hp
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hab
    · exact ih p hp'

/-- **`DY` §5 Early-Capped `DR` Extraction**:
    Under the high-exponent assumption giving prefix compatibility cap `S₀` for `i ≤ τ * n`,
    extract a real `DQSolution P ℝ b` that additionally satisfies `≤ S₀` at every node with
    `π.depth / P.H ≤ τ`. -/
private theorem extract_DR_solution_earlyCap {W : DMC X Y}
    (hκ1 : 1 ≤ kappa W)
    {e : ℚ} (P : DQParams W e) (b : ℚ)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ0 : 0 ≤ τ)
    {S₀ N₀ : ℕ} (hS₀ : 1 ≤ S₀)
    (hDM₀ : ∀ j ≥ N₀, ∀ M : ℕ, (S₀ : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + δ)) ≤ optAvgErr W j M)
    (hinf : ∃ᶠ n in Filter.atTop,
      optAvgErr W n (exactMsgCount n (R0 W)) ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) ∧
      optAvgErr W n (exactMsgCount n (R0 W)) <
        (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * (spherePackingReal W (R0 W) + δ + τ * (W.L + R0 W)))) :
    ∃ sol : DQSolution P ℝ b,
      ∀ π : DQNode P, (π.depth : ℝ) / (P.H : ℝ) ≤ τ →
        ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * sol.mass π c ≤ (S₀ : ℝ) := by
  classical
  obtain ⟨N₀_P, hDM_P⟩ := P.hS_DM
  have hev_N₀_P : ∀ᶠ n in Filter.atTop, N₀_P ≤ tailLen n :=
    tendsto_tailLen_atTop.eventually (eventually_ge_atTop N₀_P)
  have hev_N₀ : ∀ᶠ n in Filter.atTop, N₀ ≤ tailLen n :=
    tendsto_tailLen_atTop.eventually (eventually_ge_atTop N₀)
  have hev_hi1 : ∀ᶠ n in Filter.atTop, hiErrBound W P n ≤ 1 :=
    (tendsto_hiErrBound_zero W P).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hgood_freq : ∃ᶠ n in Filter.atTop,
      (optAvgErr W n (exactMsgCount n (R0 W)) ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) ∧
       optAvgErr W n (exactMsgCount n (R0 W)) <
        (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * (spherePackingReal W (R0 W) + δ + τ * (W.L + R0 W)))) ∧
      ValidSchedule P n ∧ N₀_P ≤ tailLen n ∧ N₀ ≤ tailLen n ∧ hiErrBound W P n ≤ 1 := by
    have hev_all : ∀ᶠ n in Filter.atTop,
        ValidSchedule P n ∧ N₀_P ≤ tailLen n ∧ N₀ ≤ tailLen n ∧ hiErrBound W P n ≤ 1 :=
      (eventually_validSchedule P).and (hev_N₀_P.and (hev_N₀.and hev_hi1))
    exact hinf.and_eventually hev_all
  have hex_seq : ∃ seq : ℕ → ℕ, StrictMono seq ∧ ∀ k : ℕ,
      (optAvgErr W (seq k) (exactMsgCount (seq k) (R0 W)) ≤
        Real.exp (-(seq k : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) ∧
       optAvgErr W (seq k) (exactMsgCount (seq k) (R0 W)) <
        (1 / 2 : ℝ) * Real.exp (-(seq k : ℝ) * (spherePackingReal W (R0 W) + δ + τ * (W.L + R0 W)))) ∧
      ValidSchedule P (seq k) ∧ N₀_P ≤ tailLen (seq k) ∧ N₀ ≤ tailLen (seq k) ∧
      hiErrBound W P (seq k) ≤ 1 := by
    rw [Filter.frequently_atTop] at hgood_freq
    have h0 : ∃ n, _ := hgood_freq 0
    have hnext : ∀ m : ℕ, ∃ n, m < n ∧ _ := fun m => by
      obtain ⟨n, hmn, hn⟩ := hgood_freq (m + 1)
      exact ⟨n, by omega, hn⟩
    let seq : ℕ → ℕ := Nat.rec (Classical.choose h0) (fun _ prev => Classical.choose (hnext prev))
    refine ⟨seq, strictMono_nat_of_lt_succ fun k => (Classical.choose_spec (hnext (seq k))).1, fun k => ?_⟩
    cases k with
    | zero => exact (Classical.choose_spec h0).2
    | succ k => exact (Classical.choose_spec (hnext (seq k))).2
  obtain ⟨seq, hseq_mono, hseq_good⟩ := hex_seq
  have hseq_atTop : Tendsto seq atTop atTop := hseq_mono.tendsto_atTop
  have hcode_ex : ∀ k : ℕ, ∃ code : FeedbackCode X Y (seq k) (exactMsgCount (seq k) (R0 W)),
      avgErr W code ≤ Real.exp (-(seq k : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) ∧
      avgErr W code < (1 / 2 : ℝ) *
        Real.exp (-(seq k : ℝ) * (spherePackingReal W (R0 W) + δ + τ * (W.L + R0 W))) := by
    intro k
    obtain ⟨code, hcode⟩ := optAvgErr_attained W (seq k) (exactMsgCount (seq k) (R0 W))
      (exactMsgCount_pos (seq k) (R0 W))
    exact ⟨code, hcode.le.trans (hseq_good k).1.1, lt_of_eq_of_lt hcode (hseq_good k).1.2⟩
  choose code hcode_b hcode_hi using hcode_ex
  let vec : ℕ → DQVarIdx P → ℝ := fun k => drVec P (seq k) (code k) b (hseq_good k).2.1
  let Bbox : ℝ := kappa W * ((P.S_int : ℝ) + 1)
  have hbox_comp : IsCompact (Set.univ.pi fun _ : DQVarIdx P => Set.Icc (0 : ℝ) Bbox) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hvec_mem : ∀ k : ℕ, vec k ∈ Set.univ.pi fun _ : DQVarIdx P => Set.Icc (0 : ℝ) Bbox := by
    intro k idx _
    exact ⟨drVec_nonneg P (seq k) (code k) b (hseq_good k).2.1 idx,
      drVec_le_box P b hDM_P (hseq_good k).2.1 (hseq_good k).2.2.1 (hseq_good k).2.2.2.2
        (code k) (hcode_b k) idx⟩
  obtain ⟨xStar, _, φ, hφ_mono, hφ_tend⟩ := hbox_comp.tendsto_subseq hvec_mem
  have hsub_atTop : Tendsto (fun k => seq (φ k)) atTop atTop :=
    hseq_atTop.comp hφ_mono.tendsto_atTop
  have hcoord : ∀ idx : DQVarIdx P, Tendsto (fun k => vec (φ k) idx) atTop (nhds (xStar idx)) :=
    fun idx => (continuous_apply idx).continuousAt.tendsto.comp hφ_tend
  let sol : DQSolution P ℝ b := {
    mass := fun π c => xStar (.mass π c)
    alloc := fun π q c v x => xStar (.alloc π q c v x)
    mass_nonneg := fun π c =>
      ge_of_tendsto (hcoord (.mass π c))
        (Eventually.of_forall fun k => drVec_nonneg P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 (.mass π c))
    alloc_nonneg := fun π q c v x =>
      ge_of_tendsto (hcoord (.alloc π q c v x))
        (Eventually.of_forall fun k => drVec_nonneg P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 (.alloc π q c v x))
    root_mass := fun c => by
      have hconst : ∀ k, vec (φ k) (.mass (DQNode.root P) c) = if c.1 = 0 then (1 : ℝ) else 0 :=
        fun k => rootDRState_binMass P (seq (φ k)) c
      have ht := hcoord (.mass (DQNode.root P) c)
      simp_rw [hconst] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    mass_cap := fun π => by
      have hL : Tendsto (fun k => ∑ c : P.CostIdx π.depth,
          (P.activeCoeff b π.depth c : ℝ) * vec (φ k) (.mass π c)) atTop
          (nhds (∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * xStar (.mass π c))) :=
        tendsto_sum_dy Finset.univ
          (fun c k => (P.activeCoeff b π.depth c : ℝ) * vec (φ k) (.mass π c))
          (fun c => (P.activeCoeff b π.depth c : ℝ) * xStar (.mass π c))
          (fun c _ => tendsto_const_nhds.mul (hcoord (.mass π c)))
      have hR : Tendsto (fun k => (P.S_int : ℝ) + hiErrBound W P (seq (φ k))) atTop (nhds (P.S_int : ℝ)) := by
        simpa using tendsto_const_nhds.add ((tendsto_hiErrBound_zero W P).comp hsub_atTop)
      refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k => ?_)
      let st := drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π
      change ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * st.binMass c ≤ _
      rw [st.sum_activeCoeff_binMass b]
      exact drInv_active_mass_le b hDM_P (hseq_good (φ k)).2.1.tail_le (hseq_good (φ k)).2.2.1
        π.depth_le_H π.jumps_le_J (code (φ k)) (hcode_b (φ k))
        (drStateOfNode_DRInv P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π)
    term_cap := fun π => by
      have hL : Tendsto (fun k => ∑ c : P.CostIdx π.1.depth,
          (P.activeCoeff b π.1.depth c : ℝ) * vec (φ k) (.mass π.1 c)) atTop
          (nhds (∑ c : P.CostIdx π.1.depth, (P.activeCoeff b π.1.depth c : ℝ) * xStar (.mass π.1 c))) :=
        tendsto_sum_dy Finset.univ
          (fun c k => (P.activeCoeff b π.1.depth c : ℝ) * vec (φ k) (.mass π.1 c))
          (fun c => (P.activeCoeff b π.1.depth c : ℝ) * xStar (.mass π.1 c))
          (fun c _ => tendsto_const_nhds.mul (hcoord (.mass π.1 c)))
      have hexp0 : Tendsto (fun n : ℕ => Real.exp (-6 * (e : ℝ) * (n : ℝ) + (tailLen n : ℝ) * W.L))
          atTop (nhds 0) := by
        have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
        have hrat : Tendsto (fun n : ℕ => (((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ)) * W.L) atTop (nhds 0) := by
          simpa using tendsto_tailLen_div_n.mul tendsto_const_nhds
        have hlt3e : ∀ᶠ n in atTop, (((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ)) * W.L < 3 * (e : ℝ) :=
          hrat.eventually (gt_mem_nhds (by positivity))
        have hexp_lim : Tendsto (fun n : ℕ => Real.exp (-3 * (e : ℝ) * (n : ℝ))) atTop (nhds 0) := by
          have hneg : Tendsto (fun n : ℕ => -3 * (e : ℝ) * (n : ℝ)) atTop atBot := by
            have h1 := Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 3 * (e : ℝ)) tendsto_natCast_atTop_atTop
            exact (tendsto_neg_atTop_atBot.comp h1).congr fun n => by dsimp; ring
          exact Real.tendsto_exp_atBot.comp hneg
        refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_ hexp_lim
        filter_upwards [hlt3e, eventually_ge_atTop 1] with n h3e hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hrew : (((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ)) * W.L =
            (((tailLen n + 1 : ℕ) : ℝ) * W.L) / (n : ℝ) := by ring
        rw [hrew, div_lt_iff₀ hn_pos] at h3e
        have ht_le : (tailLen n : ℝ) * W.L ≤ ((tailLen n + 1 : ℕ) : ℝ) * W.L :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) W.L_nonneg
        exact Real.exp_le_exp.mpr (by linarith)
      have hR : Tendsto (fun k => normZeroErr W (tailLen (seq (φ k))) +
          Real.exp (-6 * (e : ℝ) * (seq (φ k) : ℝ) + (tailLen (seq (φ k)) : ℝ) * W.L))
          atTop (nhds (alphaPack W)) := by
        have h1 := (tendsto_alphaPack W).comp (tendsto_tailLen_atTop.comp hsub_atTop)
        have h2 := hexp0.comp hsub_atTop
        simpa [normZeroErr] using h1.add h2
      have hle_alpha : (∑ c : P.CostIdx π.1.depth,
          (P.activeCoeff b π.1.depth c : ℝ) * xStar (.mass π.1 c)) ≤ alphaPack W := by
        refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k => ?_)
        have hinv := drStateOfNode_DRInv P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1
        rcases π with ⟨node, hdH', hlJ'⟩
        rcases node with ⟨⟨⟨d, hd_lt⟩, p⟩, hvalid⟩
        dsimp only [DQNode.depth] at hdH'
        subst hdH'
        exact horizon_active_mass_le P b (hseq_good (φ k)).2.1.tail_le (le_of_lt hlJ')
          (code (φ k)) (hcode_b (φ k)) hinv
      exact hle_alpha.trans P.ha_plus_ge
    mass_conserv := fun π q c => by
      have hL : Tendsto (fun k => ∑ v : P.LevelIdx, ∑ x : X, vec (φ k) (.alloc π q c v x)) atTop
          (nhds (∑ v : P.LevelIdx, ∑ x : X, xStar (.alloc π q c v x))) :=
        tendsto_sum_dy Finset.univ
          (fun v k => ∑ x : X, vec (φ k) (.alloc π q c v x))
          (fun v => ∑ x : X, xStar (.alloc π q c v x))
          (fun v _ => tendsto_sum_dy Finset.univ
            (fun x k => vec (φ k) (.alloc π q c v x))
            (fun x => xStar (.alloc π q c v x))
            (fun x _ => hcoord (.alloc π q c v x)))
      have hR : Tendsto (fun k => (P.activeCoeff b π.1.depth c : ℝ) * vec (φ k) (.mass π.1 c)) atTop
          (nhds ((P.activeCoeff b π.1.depth c : ℝ) * xStar (.mass π.1 c))) :=
        tendsto_const_nhds.mul (hcoord (.mass π.1 c))
      have hdiff_tend := hR.sub hL
      have hbad_zero : Tendsto (fun k => badBlkBound W P (seq (φ k)) π.1.depth) atTop (nhds 0) :=
        (tendsto_badBlkBound_zero W P π.1.depth).comp hsub_atTop
      have hdiff_zero : (P.activeCoeff b π.1.depth c : ℝ) * xStar (.mass π.1 c) -
          ∑ v : P.LevelIdx, ∑ x : X, xStar (.alloc π q c v x) = 0 := by
        apply le_antisymm
        · refine le_of_tendsto_of_tendsto hdiff_tend hbad_zero (Eventually.of_forall fun k => ?_)
          exact (ordStepAlloc_mass_conserv_bounds P b hDM_P (hseq_good (φ k)).2.1 (hseq_good (φ k)).2.2.1
            (Nat.succ_le_of_lt π.2.1) π.1.jumps_le_J (code (φ k)) (hcode_b (φ k))
            (drStateOfNode_DRInv P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q c).2
        · refine ge_of_tendsto hdiff_tend (Eventually.of_forall fun k => ?_)
          exact (ordStepAlloc_mass_conserv_bounds P b hDM_P (hseq_good (φ k)).2.1 (hseq_good (φ k)).2.2.1
            (Nat.succ_le_of_lt π.2.1) π.1.jumps_le_J (code (φ k)) (hcode_b (φ k))
            (drStateOfNode_DRInv P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q c).1
      linarith
    col_balance := fun π q c v y => by
      have hL : Tendsto (fun k => (kappaQ W : ℝ) *
          ∑ x : X, (suppMatQ W x y.1 : ℝ) * vec (φ k) (.alloc π q c v x)) atTop
          (nhds ((kappaQ W : ℝ) * ∑ x : X, (suppMatQ W x y.1 : ℝ) * xStar (.alloc π q c v x))) :=
        tendsto_const_nhds.mul (tendsto_sum_dy Finset.univ
          (fun x k => (suppMatQ W x y.1 : ℝ) * vec (φ k) (.alloc π q c v x))
          (fun x => (suppMatQ W x y.1 : ℝ) * xStar (.alloc π q c v x))
          (fun x _ => tendsto_const_nhds.mul (hcoord (.alloc π q c v x))))
      have hR : Tendsto (fun k => ∑ x : X, vec (φ k) (.alloc π q c v x)) atTop
          (nhds (∑ x : X, xStar (.alloc π q c v x))) :=
        tendsto_sum_dy Finset.univ
          (fun x k => vec (φ k) (.alloc π q c v x))
          (fun x => xStar (.alloc π q c v x))
          (fun x _ => hcoord (.alloc π q c v x))
      have heq_k : ∀ k, (kappaQ W : ℝ) *
          ∑ x : X, (suppMatQ W x y.1 : ℝ) * vec (φ k) (.alloc π q c v x) =
          ∑ x : X, vec (φ k) (.alloc π q c v x) := fun k =>
        ordStepAlloc_col_balance P (seq (φ k)) (code (φ k)) b π.1.depth (Nat.succ_le_of_lt π.2.1)
          ((hseq_good (φ k)).2.1.blk_pos π.1.depth)
          (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q c v y
      simp_rw [heq_k] at hL
      exact tendsto_nhds_unique hL hR
    cost_band := fun π q c v => by
      dsimp only
      have hp : Tendsto (fun k => ∑ x : X, vec (φ k) (.alloc π q c v x)) atTop
          (nhds (∑ x : X, xStar (.alloc π q c v x))) :=
        tendsto_sum_dy Finset.univ
          (fun x k => vec (φ k) (.alloc π q c v x))
          (fun x => xStar (.alloc π q c v x))
          (fun x _ => hcoord (.alloc π q c v x))
      have hd : Tendsto (fun k => ∑ x : X, (P.dHatCoeff q x : ℝ) * vec (φ k) (.alloc π q c v x)) atTop
          (nhds (∑ x : X, (P.dHatCoeff q x : ℝ) * xStar (.alloc π q c v x))) :=
        tendsto_sum_dy Finset.univ
          (fun x k => (P.dHatCoeff q x : ℝ) * vec (φ k) (.alloc π q c v x))
          (fun x => (P.dHatCoeff q x : ℝ) * xStar (.alloc π q c v x))
          (fun x _ => tendsto_const_nhds.mul (hcoord (.alloc π q c v x)))
      have hL : Tendsto (fun k => |∑ x : X, (P.dHatCoeff q x : ℝ) * vec (φ k) (.alloc π q c v x) -
            (P.levelVal v : ℝ) * ∑ x : X, vec (φ k) (.alloc π q c v x)|) atTop
          (nhds |∑ x : X, (P.dHatCoeff q x : ℝ) * xStar (.alloc π q c v x) -
            (P.levelVal v : ℝ) * ∑ x : X, xStar (.alloc π q c v x)|) :=
        (hd.sub (tendsto_const_nhds.mul hp)).abs
      have hR : Tendsto (fun k => (2 * (P.ν : ℝ)) * ∑ x : X, vec (φ k) (.alloc π q c v x)) atTop
          (nhds ((2 * (P.ν : ℝ)) * ∑ x : X, xStar (.alloc π q c v x))) :=
        tendsto_const_nhds.mul hp
      refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k => ?_)
      exact ordStepAlloc_cost_band P (seq (φ k)) (code (φ k)) b π.1.depth
        (Nat.succ_le_of_lt π.2.1) ((hseq_good (φ k)).2.1.blk_pos π.1.depth)
        (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q c v
    ord_trans := fun π q c' => by
      have hL := hcoord (.mass (π.extendOrd q) c')
      have hR : Tendsto (fun k => ∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
          if c.1 + v.1 = c'.1 then ∑ x : X, vec (φ k) (.alloc π q c v x) else 0) atTop
          (nhds (∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
            if c.1 + v.1 = c'.1 then ∑ x : X, xStar (.alloc π q c v x) else 0)) :=
        tendsto_sum_dy Finset.univ _ _ fun c _ => tendsto_sum_dy Finset.univ _ _ fun v _ => by
          split_ifs
          · exact tendsto_sum_dy Finset.univ _ _ fun x _ => hcoord (.alloc π q c v x)
          · exact tendsto_const_nhds
      have heq_k : ∀ k, vec (φ k) (.mass (π.extendOrd q) c') =
          ∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
            if c.1 + v.1 = c'.1 then ∑ x : X, vec (φ k) (.alloc π q c v x) else 0 := fun k => by
        change (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 (π.extendOrd q)).binMass c' = _
        rw [drStateOfNode_extendOrd]
        exact ordStep_binMass_eq P (seq (φ k)) (code (φ k)) b π.1.depth
          (Nat.succ_le_of_lt π.2.1) ((hseq_good (φ k)).2.1.blk_pos π.1.depth)
          (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q c'
      simp_rw [heq_k] at hL
      exact tendsto_nhds_unique hL hR
    jump_trans := fun π q y_jump c' => by
      have hL := hcoord (.mass (π.extendJump q y_jump) c')
      have hR : Tendsto (fun k => ∑ c : P.CostIdx π.1.depth,
          if c.1 = c'.1 then
            (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ x : X,
              (suppMatQ W x y_jump.1 : ℝ) * vec (φ k) (.alloc π q c v x)
          else 0) atTop
          (nhds (∑ c : P.CostIdx π.1.depth,
            if c.1 = c'.1 then
              (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ x : X,
                (suppMatQ W x y_jump.1 : ℝ) * xStar (.alloc π q c v x)
            else 0)) :=
        tendsto_sum_dy Finset.univ _ _ fun c _ => by
          split_ifs
          · exact tendsto_const_nhds.mul (tendsto_sum_dy Finset.univ _ _ fun v _ =>
              tendsto_sum_dy Finset.univ _ _ fun x _ => tendsto_const_nhds.mul (hcoord (.alloc π q c v x)))
          · exact tendsto_const_nhds
      have hdiff_tend := (hL.sub hR).abs
      have habs_zero : |xStar (.mass (π.extendJump q y_jump) c') -
          ∑ c : P.CostIdx π.1.depth,
            if c.1 = c'.1 then
              (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ x : X,
                (suppMatQ W x y_jump.1 : ℝ) * xStar (.alloc π q c v x)
            else 0| = 0 := by
        apply le_antisymm _ (abs_nonneg _)
        refine le_of_forall_pos_le_add fun ε_t hε_t => ?_
        rw [zero_add]
        have hκ_pos : 0 < kappa W := kappa_pos W
        have hS1_pos : 0 < (P.S_int : ℝ) + 1 := by positivity
        let δ_proj : ℝ := ε_t / (kappa W * ((P.S_int : ℝ) + 1))
        have hδp_pos : 0 < δ_proj := by positivity
        obtain ⟨δ_psi, hδpsi_pos, hδpsi_imp⟩ := exists_delta_projCore_grid P hδp_pos
        let K : ℝ := 1 + (Fintype.card Y : ℝ) * ((Fintype.card X : ℝ) + 1)
        have hK_pos : 0 < K := by positivity
        have htol_ev : ∀ᶠ k in atTop,
            1 ≤ ((seq (φ k) - tailLen (seq (φ k)) : ℕ) : ℝ) / (P.H : ℝ) - 1 ∧
            1 / Real.sqrt (Real.sqrt (((seq (φ k) - tailLen (seq (φ k)) : ℕ) : ℝ) / (P.H : ℝ) - 1)) <
              δ_psi / (2 * K) := by
          have h1 := ((tendsto_blkLen_min_atTop P).comp hsub_atTop).eventually (eventually_ge_atTop (1 : ℝ))
          have h2 := ((tendsto_drTol_real_atTop.comp (tendsto_blkLen_min_atTop P)).comp hsub_atTop).eventually
            (gt_mem_nhds (by positivity : 0 < δ_psi / (2 * K)))
          exact h1.and h2
        have hRHS_lim : Tendsto (fun k =>
            kappa W * (badBlkBound W P (seq (φ k)) π.1.depth +
              ((P.S_int : ℝ) + hiErrBound W P (seq (φ k))) * δ_proj))
            atTop (nhds (kappa W * (0 + ((P.S_int : ℝ) + 0) * δ_proj))) := by
          have h1 := (tendsto_badBlkBound_zero W P π.1.depth).comp hsub_atTop
          have h2 := (tendsto_hiErrBound_zero W P).comp hsub_atTop
          exact tendsto_const_nhds.mul (h1.add ((tendsto_const_nhds.add h2).mul tendsto_const_nhds))
        have hle_lim : |xStar (.mass (π.extendJump q y_jump) c') -
            ∑ c : P.CostIdx π.1.depth,
              if c.1 = c'.1 then
                (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ x : X,
                  (suppMatQ W x y_jump.1 : ℝ) * xStar (.alloc π q c v x)
              else 0| ≤
            kappa W * (0 + ((P.S_int : ℝ) + 0) * δ_proj) := by
          refine le_of_tendsto_of_tendsto hdiff_tend hRHS_lim ?_
          filter_upwards [htol_ev] with k ⟨hmin1, hminTol⟩
          have hproj_k : ∀ (i : Fin (exactMsgCount (seq (φ k)) (R0 W)))
              (y : Fin (tBnd P (seq (φ k)) π.1.depth) → Y)
              (yblk : Fin (blkLen P (seq (φ k)) π.1.depth) → Y),
              IsGoodBlk P (code (φ k)) π.1.depth (Nat.succ_le_of_lt π.2.1)
                ((hseq_good (φ k)).2.1.blk_pos π.1.depth) q i y yblk →
              ∑ x : X, |empU (code (φ k)) π.1.depth (Nat.succ_le_of_lt π.2.1)
                  ((hseq_good (φ k)).2.1.blk_pos π.1.depth) i y yblk x -
                projCore W (empU (code (φ k)) π.1.depth (Nat.succ_le_of_lt π.2.1)
                  ((hseq_good (φ k)).2.1.blk_pos π.1.depth) i y yblk) x| ≤ δ_proj := by
            intro i y yblk hgood
            have hpsi := psiQ_empU_le_of_isGoodBlk hgood
            have hlb := blkLen_ge_sub_one P (seq (φ k)) π.1.depth
            have htol_le : drTol (blkLen P (seq (φ k)) π.1.depth) ≤
                1 / Real.sqrt (Real.sqrt (((seq (φ k) - tailLen (seq (φ k)) : ℕ) : ℝ) / (P.H : ℝ) - 1)) := by
              unfold drTol
              have hs1 : 0 < Real.sqrt (Real.sqrt (((seq (φ k) - tailLen (seq (φ k)) : ℕ) : ℝ) / (P.H : ℝ) - 1)) :=
                Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
              exact one_div_le_one_div_of_le hs1 (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlb))
            have htol_lt : drTol (blkLen P (seq (φ k)) π.1.depth) < δ_psi / (2 * K) :=
              lt_of_le_of_lt htol_le hminTol
            have hpsi_lt : psiQ W (P.gridQ q).toSimplex
                (empU (code (φ k)) π.1.depth (Nat.succ_le_of_lt π.2.1)
                  ((hseq_good (φ k)).2.1.blk_pos π.1.depth) i y yblk) < δ_psi := by
              have h1 : K * drTol (blkLen P (seq (φ k)) π.1.depth) < δ_psi / 2 := by
                have hm := mul_lt_mul_of_pos_left htol_lt hK_pos
                have hrew : K * (δ_psi / (2 * K)) = δ_psi / 2 := by field_simp [hK_pos.ne']
                linarith
              dsimp only [K] at h1
              linarith
            exact (hδpsi_imp q _ hpsi_lt).le
          have hjump := jumpStep_trans_diff_le P b hDM_P (hseq_good (φ k)).2.1 (hseq_good (φ k)).2.2.1
            (Nat.succ_le_of_lt π.2.1) π.1.jumps_le_J (code (φ k)) (hcode_b (φ k))
            (drStateOfNode_DRInv P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1)
            q y_jump c' hδp_pos.le hproj_k
          have hnode_eq : vec (φ k) (.mass (π.extendJump q y_jump) c') =
              (jumpStepDRState P (seq (φ k)) (code (φ k)) b π.1.depth (Nat.succ_le_of_lt π.2.1)
                ((hseq_good (φ k)).2.1.blk_pos π.1.depth)
                (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q y_jump).binMass c' := by
            change (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1
              (π.extendJump q y_jump)).binMass c' = _
            rw [drStateOfNode_extendJump]
            rfl
          rw [hnode_eq]
          exact hjump
        have hbound_eps : kappa W * (0 + ((P.S_int : ℝ) + 0) * δ_proj) ≤ ε_t := by
          dsimp only [δ_proj]
          have h1 : kappa W * ((P.S_int : ℝ) * (ε_t / (kappa W * ((P.S_int : ℝ) + 1)))) ≤
              kappa W * (((P.S_int : ℝ) + 1) * (ε_t / (kappa W * ((P.S_int : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hκ_pos.le
          have h2 : kappa W * (((P.S_int : ℝ) + 1) * (ε_t / (kappa W * ((P.S_int : ℝ) + 1)))) = ε_t := by
            field_simp [hκ_pos.ne', hS1_pos.ne']
          linarith
        exact hle_lim.trans hbound_eps
      exact sub_eq_zero.mp (abs_eq_zero.mp habs_zero)
  }
  refine ⟨sol, fun π hdep_τ => ?_⟩
  have hL : Tendsto (fun k => ∑ c : P.CostIdx π.depth,
      (P.activeCoeff b π.depth c : ℝ) * vec (φ k) (.mass π c)) atTop
      (nhds (∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * sol.mass π c)) :=
    tendsto_sum_dy Finset.univ
      (fun c k => (P.activeCoeff b π.depth c : ℝ) * vec (φ k) (.mass π c))
      (fun c => (P.activeCoeff b π.depth c : ℝ) * sol.mass π c)
      (fun c _ => tendsto_const_nhds.mul (hcoord (.mass π c)))
  refine le_of_tendsto hL (Eventually.of_forall fun k => ?_)
  let st := drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π
  change ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * st.binMass c ≤ (S₀ : ℝ)
  have hinv := drStateOfNode_DRInv P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π
  refine drInv_early_mass_le b π.depth_le_H (code (φ k)) (fun y => ?_) hinv
  have htBnd_le_τ : (tBnd P (seq (φ k)) π.depth : ℝ) ≤ τ * (seq (φ k) : ℝ) := by
    unfold tBnd
    have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
    have hdiv : ((π.depth * (seq (φ k) - tailLen (seq (φ k))) / P.H : ℕ) : ℝ) ≤
        ((π.depth * (seq (φ k) - tailLen (seq (φ k))) : ℕ) : ℝ) / (P.H : ℝ) :=
      Nat.cast_div_le
    have hsub : ((seq (φ k) - tailLen (seq (φ k)) : ℕ) : ℝ) ≤ (seq (φ k) : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    have hmul : ((π.depth * (seq (φ k) - tailLen (seq (φ k))) : ℕ) : ℝ) / (P.H : ℝ) =
        ((π.depth : ℝ) / (P.H : ℝ)) * ((seq (φ k) - tailLen (seq (φ k)) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hmul] at hdiv
    have h1 : ((π.depth : ℝ) / (P.H : ℝ)) * ((seq (φ k) - tailLen (seq (φ k)) : ℕ) : ℝ) ≤
        τ * (seq (φ k) : ℝ) :=
      mul_le_mul hdep_τ hsub (Nat.cast_nonneg _) hτ0
    exact hdiv.trans h1
  have hqRem_ge : N₀ ≤ qRem P (seq (φ k)) π.depth :=
    (hseq_good (φ k)).2.2.2.1.trans (tailLen_le_qRem P (hseq_good (φ k)).2.1.tail_le π.depth_le_H)
  exact prefix_compat_card_lt_of_high_exp W hκ1 hδ hτ0 hS₀ hDM₀
    (tBnd_le_n P (seq (φ k)) π.depth_le_H) htBnd_le_τ hqRem_ge (code (φ k)) (hcode_hi (φ k)) y

/-- Helper: slow parcels (`x ≤ j / H - e_slow`) persist along the ordinary branch until depth `H`
    and cannot exit, so their total mass is bounded by `a_plus`. -/
private lemma realTreeOK_slow_ordinary_le_a_plus
    {κ a_plus t b_tree e_slow : ℝ} {H J : ℕ} {S_cap : ℕ → ℝ}
    (hH : 0 < H) (ht1 : t ≤ 1) (hb_slow : 1 - e_slow < b_tree) :
    ∀ (rem : ℕ) (_hrem : rem ≤ H) {l : ℕ} (_hl : l < J) (L : List (ℝ × ℝ)),
      (∀ p ∈ L, 0 ≤ p.1) →
      RealTreeOK κ a_plus t b_tree H J S_cap rem l L →
      (L.map fun p => if p.2 ≤ ((H - rem : ℕ) : ℝ) / (H : ℝ) - e_slow then p.1 else 0).sum ≤ a_plus := by
  classical
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  intro rem
  induction rem with
  | zero =>
    intro _ l hl L hnn hok
    have hterm : parcelMass (activeParcels H t b_tree H L) ≤ a_plus := hok.2 hl
    have hact_eq : parcelMass (activeParcels H t b_tree H L) =
        (L.map fun p => if isActiveParcel H t b_tree H p then p.1 else 0).sum := by
      clear hnn hok hterm
      induction L with
      | nil => simp [activeParcels_nil, parcelMass_nil]
      | cons p rest ih =>
        by_cases ha : isActiveParcel H t b_tree H p
        · rw [activeParcels_cons_pos ha, parcelMass_cons, List.map_cons, List.sum_cons, ih]
          simp only [ha, ↓reduceIte]
        · rw [activeParcels_cons_neg ha, List.map_cons, List.sum_cons, ih]
          simp only [ha, ↓reduceIte, zero_add]
    rw [Nat.sub_zero, div_self hHpos.ne']
    refine le_trans ?_ (hact_eq ▸ hterm)
    refine list_sum_map_le L _ _ fun p hp => ?_
    by_cases hs : p.2 ≤ 1 - e_slow
    · have ha : isActiveParcel H t b_tree H p := by
        unfold isActiveParcel
        rw [div_self hHpos.ne', sub_self, zero_mul, add_zero]
        linarith
      simp only [hs, ha, ↓reduceIte]
      exact le_rfl
    · simp only [hs, ↓reduceIte]
      split_ifs
      · exact hnn p hp
      · exact le_rfl
  | succ rem ih =>
    intro hrem l hl L hnn hok
    let j : ℕ := H - (rem + 1)
    have hj_le : j ≤ H := Nat.sub_le H (rem + 1)
    have hj1 : H - rem = j + 1 := by dsimp only [j]; omega
    obtain ⟨splits, hval, hord, _⟩ := hok.2 hl
    have hord_nn : ∀ q ∈ ordStepParcels H (activeParcels H t b_tree j L) splits, 0 ≤ q.1 := by
      intro q hq
      unfold ordStepParcels at hq
      rw [List.mem_flatMap] at hq
      obtain ⟨⟨p, parts⟩, hmem, hq'⟩ := hq
      rw [List.mem_map] at hq'
      obtain ⟨wp, hwp, rfl⟩ := hq'
      have hvp := forall₂_mem_zip hval (p, parts) hmem
      exact (hvp.1 wp hwp).1
    have hih := ih (Nat.le_of_succ_le hrem) hl (ordStepParcels H (activeParcels H t b_tree j L) splits) hord_nn hord
    rw [hj1] at hih
    refine le_trans ?_ hih
    have hstep_slow : ∀ (L₀ : List (ℝ × ℝ)) (sp : List (List (ℝ × ℝ))),
        (∀ p ∈ L₀, 0 ≤ p.1) →
        List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) (activeParcels H t b_tree j L₀) sp →
        (L₀.map fun p => if p.2 ≤ (j : ℝ) / (H : ℝ) - e_slow then p.1 else 0).sum ≤
        ((ordStepParcels H (activeParcels H t b_tree j L₀) sp).map
          fun q => if q.2 ≤ ((j + 1 : ℕ) : ℝ) / (H : ℝ) - e_slow then q.1 else 0).sum := by
      intro L₀
      induction L₀ with
      | nil =>
        intro sp _ _
        simp [activeParcels_nil, ordStepParcels]
      | cons p rest ih' =>
        intro sp hnn₀ hval₀
        have hrest_nn : ∀ q ∈ rest, 0 ≤ q.1 := fun q hq => hnn₀ q (List.mem_cons_of_mem p hq)
        by_cases ha : isActiveParcel H t b_tree j p
        · rw [activeParcels_cons_pos ha] at hval₀ ⊢
          cases hval₀ with
          | @cons _ parts _ spRest hhead htail =>
            have hrest_le := ih' spRest hrest_nn htail
            conv_rhs => unfold ordStepParcels
            simp only [List.zip_cons_cons, List.flatMap_cons, List.map_append,
              List.sum_append, List.map_cons, List.sum_cons]
            have htail_eq : List.flatMap (fun x : (ℝ × ℝ) × List (ℝ × ℝ) =>
                List.map (fun wp => (wp.1, x.1.2 + wp.2 / (H : ℝ))) x.2)
                ((activeParcels H t b_tree j rest).zip spRest) =
                ordStepParcels H (activeParcels H t b_tree j rest) spRest := rfl
            rw [htail_eq]
            have hhead_le : (if p.2 ≤ (j : ℝ) / (H : ℝ) - e_slow then p.1 else 0) ≤
                ((parts.map fun wp => (wp.1, p.2 + wp.2 / (H : ℝ))).map
                  fun q => if q.2 ≤ ((j + 1 : ℕ) : ℝ) / (H : ℝ) - e_slow then q.1 else 0).sum := by
              rw [List.map_map]
              by_cases hs : p.2 ≤ (j : ℝ) / (H : ℝ) - e_slow
              · simp only [hs, ↓reduceIte]
                rw [← hhead.2]
                refine list_sum_map_le parts _ _ fun wp hwp => ?_
                obtain ⟨_, _, hp1⟩ := hhead.1 wp hwp
                have hnext : p.2 + wp.2 / (H : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (H : ℝ) - e_slow := by
                  have hdiv1 : wp.2 / (H : ℝ) ≤ 1 / (H : ℝ) := div_le_div_of_nonneg_right hp1 hHpos.le
                  have hrew : ((j + 1 : ℕ) : ℝ) / (H : ℝ) = (j : ℝ) / (H : ℝ) + 1 / (H : ℝ) := by
                    push_cast; ring
                  linarith
                simp only [Function.comp_apply, hnext, ↓reduceIte, le_rfl]
              · simp only [hs, ↓reduceIte]
                refine list_sum_map_nonneg parts _ fun wp hwp => ?_
                simp only [Function.comp_apply]
                split_ifs
                · exact (hhead.1 wp hwp).1
                · exact le_rfl
            linarith
        · rw [activeParcels_cons_neg ha] at hval₀ ⊢
          have hnot_slow : ¬ (p.2 ≤ (j : ℝ) / (H : ℝ) - e_slow) := by
            intro hs
            apply ha
            unfold isActiveParcel
            exact RateChecks.Endpoint.cannot_finish ht1
              ((div_le_one hHpos).mpr (Nat.cast_le.mpr hj_le)) hs hb_slow
          simp only [List.map_cons, List.sum_cons, hnot_slow, ↓reduceIte, zero_add]
          exact ih' sp hrest_nn hval₀
    exact hstep_slow L splits hnn hval

/-- **`DY` §5 `m₀`-Attempt Refutation on `RealTreeOK`**:
    If `a_plus < c ≤ 1 - (1 + γ) / (κ * (1 - ξ))`, `S₀ < (1 + γ) ^ m₀`, `m₀ < J`, `L_seg ≥ 1`,
    `m₀ * L_seg ≤ τ * H`, `b_tree > τ + (1 - τ) * t`, `b_tree > 1 - ξ * (L_seg / H)`,
    and `S_cap j = S₀` whenever `j / H ≤ τ`, then `RealTreeOK` from `[(1, 0)]` is IMPOSSIBLE. -/
private theorem realTreeOK_earlyCap_refute
    {κ a_plus t b_tree τ S₀ γ ξ c : ℝ} {H J m₀ L_seg : ℕ} {S_cap : ℕ → ℝ}
    (hκ : 0 < κ) (ht1 : t ≤ 1)
    (hH : 0 < H) (hL_pos : 0 < L_seg)
    (hm₀_lt_J : m₀ < J)
    (hmL_le_τ : ((m₀ * L_seg : ℕ) : ℝ) / (H : ℝ) ≤ τ)
    (hτ1 : τ ≤ 1)
    (hγ : 0 < γ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hac : a_plus < c) (hc_nn : 0 ≤ c)
    (hc_bound : (1 + γ) * (1 / κ) / (1 - ξ) ≤ 1 - c)
    (hS₀_lt : S₀ < (1 + γ) ^ m₀)
    (hScap_early : ∀ j : ℕ, (j : ℝ) / (H : ℝ) ≤ τ → S_cap j ≤ S₀)
    (hb_early : τ + (1 - τ) * t < b_tree)
    (hb_slow : 1 - ξ * ((L_seg : ℝ) / (H : ℝ)) < b_tree)
    (hRoot : RealTreeOK κ a_plus t b_tree H J S_cap H 0 [(1, 0)]) :
    False := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hmL_le_H : m₀ * L_seg ≤ H := by
    have h1 : ((m₀ * L_seg : ℕ) : ℝ) ≤ (H : ℝ) := by
      have h2 := (div_le_iff₀ hHpos).mp hmL_le_τ
      nlinarith
    exact_mod_cast h1
  -- Early no-exit helper: any parcel with `x ≤ j / H` and `j / H ≤ τ` is active.
  have hearly_active : ∀ (j : ℕ) (p : ℝ × ℝ), (j : ℝ) / (H : ℝ) ≤ τ → p.2 ≤ (j : ℝ) / (H : ℝ) →
      isActiveParcel H t b_tree j p := by
    intro j p hjτ hpx
    unfold isActiveParcel
    have h1 : p.2 + (1 - (j : ℝ) / (H : ℝ)) * t ≤ (j : ℝ) / (H : ℝ) + (1 - (j : ℝ) / (H : ℝ)) * t := by
      linarith
    have h2 : (j : ℝ) / (H : ℝ) + (1 - (j : ℝ) / (H : ℝ)) * t ≤ τ + (1 - τ) * t := by
      nlinarith
    linarith
  have hearly_activeParcels : ∀ (j : ℕ) (L : List (ℝ × ℝ)),
      (j : ℝ) / (H : ℝ) ≤ τ → (∀ p ∈ L, p.2 ≤ (j : ℝ) / (H : ℝ)) →
      activeParcels H t b_tree j L = L := by
    intro j L hjτ hpx
    induction L with
    | nil => exact activeParcels_nil H t b_tree j
    | cons p rest ih =>
      rw [activeParcels_cons_pos (hearly_active j p hjτ (hpx p List.mem_cons_self)),
        ih (fun q hq => hpx q (List.mem_cons_of_mem p hq))]
  -- Single attempt lemma: from `L` at `(j, l)` with `j + L_seg ≤ m₀ * L_seg`, `l < J`, `parcelMass L ≥ 1`,
  -- we MUST find a jump within `L_seg` steps multiplying mass by `≥ 1 + γ`.
  have hattempt : ∀ (j l : ℕ) (L : List (ℝ × ℝ)),
      j + L_seg ≤ m₀ * L_seg → l < J →
      (∀ p ∈ L, 0 ≤ p.1 ∧ p.2 ≤ (j : ℝ) / (H : ℝ)) →
      1 ≤ parcelMass L →
      RealTreeOK κ a_plus t b_tree H J S_cap (H - j) l L →
      ∃ j' : ℕ, j' ≤ j + L_seg ∧ ∃ L' : List (ℝ × ℝ),
        (∀ p ∈ L', 0 ≤ p.1 ∧ p.2 ≤ (j' : ℝ) / (H : ℝ)) ∧
        (1 + γ) * parcelMass L ≤ parcelMass L' ∧
        RealTreeOK κ a_plus t b_tree H J S_cap (H - j') (l + 1) L' := by
    intro j l L hjL hl hL_prop hs_ge1 hok
    let s : ℝ := parcelMass L
    have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs_ge1
    -- Flatten `L` to `L₀` where every parcel sits at `x = j / H` via `RealTreeOK_mono`.
    let L₀ : List (ℝ × ℝ) := L.map fun p => (p.1, (j : ℝ) / (H : ℝ))
    have hdom : ListDom L₀ L := by
      clear hok hs_ge1 hs_pos
      induction L with
      | nil => exact .nil
      | cons p rest ih =>
        exact .cons (hL_prop p List.mem_cons_self).1 le_rfl (hL_prop p List.mem_cons_self).2
          (ih fun q hq => hL_prop q (List.mem_cons_of_mem p hq))
    have hok₀ : RealTreeOK κ a_plus t b_tree H J S_cap (H - j) l L₀ :=
      RealTreeOK_mono hκ.le le_rfl (fun _ _ => le_rfl)
        (fun j' _ x₁ x₂ hx ha => by unfold isActiveParcel at *; linarith)
        (Nat.sub_le H j) hdom hok
    have hmass₀ : parcelMass L₀ = s := by
      dsimp only [L₀, s, parcelMass]; rw [List.map_map]; rfl
    -- Walk `k = 0 .. L_seg` ordinary steps starting from `L₀`.
    have hwalk : ∀ k : ℕ, k ≤ L_seg →
        (∃ j' : ℕ, j' ≤ j + k ∧ ∃ L' : List (ℝ × ℝ),
          (∀ p ∈ L', 0 ≤ p.1 ∧ p.2 ≤ (j' : ℝ) / (H : ℝ)) ∧
          (1 + γ) * s ≤ parcelMass L' ∧
          RealTreeOK κ a_plus t b_tree H J S_cap (H - j') (l + 1) L') ∨
        (∃ L_k : List (ℝ × ℝ),
          (∀ p ∈ L_k, 0 ≤ p.1 ∧ (j : ℝ) / (H : ℝ) ≤ p.2 ∧ p.2 ≤ ((j + k : ℕ) : ℝ) / (H : ℝ)) ∧
          parcelMass L_k = s ∧
          (L_k.map fun p => p.1 * (p.2 - (j : ℝ) / (H : ℝ))).sum ≤
            ((k : ℝ) / (H : ℝ)) * ((1 + γ) * (1 / κ) * s) ∧
          RealTreeOK κ a_plus t b_tree H J S_cap (H - (j + k)) l L_k) := by
      intro k
      induction k with
      | zero =>
        intro _
        right
        refine ⟨L₀, ?_, hmass₀, ?_, by simpa using hok₀⟩
        · intro p hp
          dsimp only [L₀] at hp
          rw [List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          exact ⟨(hL_prop q hq).1, le_rfl, by simp⟩
        · have hz : (L₀.map fun p => p.1 * (p.2 - (j : ℝ) / (H : ℝ))).sum = 0 :=
            list_sum_map_eq_zero L₀ _ fun p hp => by
              dsimp only [L₀] at hp; rw [List.mem_map] at hp
              obtain ⟨q, _, rfl⟩ := hp; ring
          rw [hz]; simp
      | succ k ih =>
        intro hk1
        rcases ih (Nat.le_of_succ_le hk1) with hgrow | ⟨L_k, hLk_prop, hLk_mass, hLk_gain, hLk_ok⟩
        · left
          obtain ⟨j', hj', rest⟩ := hgrow
          exact ⟨j', hj'.trans (Nat.le_succ _), rest⟩
        · have hjk_lt_H : j + k < H := by omega
          have hjk_τ : ((j + k : ℕ) : ℝ) / (H : ℝ) ≤ τ := by
            have h1 : j + k ≤ m₀ * L_seg := by omega
            exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) hHpos.le).trans hmL_le_τ
          have hrem_eq : H - (j + k) = (H - (j + (k + 1))) + 1 := by omega
          have hsub_eq : H - ((H - (j + (k + 1))) + 1) = j + k := by omega
          have hok_succ : RealTreeOK κ a_plus t b_tree H J S_cap ((H - (j + (k + 1))) + 1) l L_k :=
            hrem_eq ▸ hLk_ok
          have hstep := hok_succ.2 hl
          rw [hsub_eq] at hstep
          obtain ⟨splits, hval, hord_ok, hjump_ok⟩ := hstep
          have hact_eq : activeParcels H t b_tree (j + k) L_k = L_k :=
            hearly_activeParcels (j + k) L_k hjk_τ fun p hp => (hLk_prop p hp).2.2
          rw [hact_eq] at hval hord_ok hjump_ok
          by_cases hbig : (1 + γ) * s ≤ parcelMass (jumpStepParcels κ L_k splits)
          · left
            refine ⟨j + (k + 1), le_rfl, jumpStepParcels κ L_k splits, ?_, hbig, hjump_ok⟩
            intro q hq
            unfold jumpStepParcels at hq
            rw [List.mem_flatMap] at hq
            obtain ⟨⟨p, parts⟩, hmem, hq'⟩ := hq
            rw [List.mem_map] at hq'
            obtain ⟨wp, hwp, rfl⟩ := hq'
            have hp_mem : p ∈ L_k := (List.of_mem_zip hmem).1
            have hvp := forall₂_mem_zip hval (p, parts) hmem
            obtain ⟨hw0, hp0, _⟩ := hvp.1 wp hwp
            refine ⟨mul_nonneg (mul_nonneg hκ.le hp0) hw0, ?_⟩
            have hmono : ((j + k : ℕ) : ℝ) / (H : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) / (H : ℝ) :=
              div_le_div_of_nonneg_right (by push_cast; linarith) hHpos.le
            exact (hLk_prop p hp_mem).2.2.trans hmono
          · right
            push Not at hbig
            -- Analyze `ordStepParcels` mass and total progress gain.
            have hord_props : ∀ (L₁ : List (ℝ × ℝ)) (sp : List (List (ℝ × ℝ))),
                List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) L₁ sp →
                parcelMass (ordStepParcels H L₁ sp) = parcelMass L₁ ∧
                ((ordStepParcels H L₁ sp).map fun p => p.1 * (p.2 - (j : ℝ) / (H : ℝ))).sum =
                  (L₁.map fun p => p.1 * (p.2 - (j : ℝ) / (H : ℝ))).sum +
                    (1 / (H : ℝ)) * (1 / κ) * parcelMass (jumpStepParcels κ L₁ sp) := by
              intro L₁ sp hval₁
              induction hval₁ with
              | nil => simp [ordStepParcels, jumpStepParcels, parcelMass_nil]
              | @cons p parts L₁' sp' hhead _ ih' =>
                have hord_cons : ordStepParcels H (p :: L₁') (parts :: sp') =
                    (parts.map fun wp => (wp.1, p.2 + wp.2 / (H : ℝ))) ++ ordStepParcels H L₁' sp' := rfl
                have hjump_cons : jumpStepParcels κ (p :: L₁') (parts :: sp') =
                    (parts.map fun wp => (κ * wp.2 * wp.1, p.2)) ++ jumpStepParcels κ L₁' sp' := rfl
                rw [hord_cons, hjump_cons, parcelMass_append, parcelMass_cons, parcelMass_append,
                  List.map_append, List.sum_append, List.map_cons, List.sum_cons]
                have hm_head : parcelMass (parts.map fun wp => (wp.1, p.2 + wp.2 / (H : ℝ))) = p.1 := by
                  unfold parcelMass; rw [List.map_map]; exact hhead.2
                have hg_head : ((parts.map fun wp => (wp.1, p.2 + wp.2 / (H : ℝ))).map
                    fun q => q.1 * (q.2 - (j : ℝ) / (H : ℝ))).sum =
                    p.1 * (p.2 - (j : ℝ) / (H : ℝ)) +
                      (1 / (H : ℝ)) * (1 / κ) * parcelMass (parts.map fun wp => (κ * wp.2 * wp.1, p.2)) := by
                  rw [List.map_map]
                  unfold parcelMass
                  rw [List.map_map]
                  have hsplit : (parts.map ((fun q : ℝ × ℝ => q.1 * (q.2 - (j : ℝ) / (H : ℝ))) ∘
                      fun wp => (wp.1, p.2 + wp.2 / (H : ℝ)))).sum =
                      (parts.map fun wp => wp.1 * (p.2 - (j : ℝ) / (H : ℝ))).sum +
                      (parts.map fun wp => (1 / (H : ℝ)) * (1 / κ) * (κ * wp.2 * wp.1)).sum := by
                    clear ih' hhead hord_cons hjump_cons hm_head
                    induction parts with
                    | nil => simp
                    | cons wp rest ih'' =>
                      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
                      have hpt : wp.1 * (p.2 + wp.2 / (H : ℝ) - (j : ℝ) / (H : ℝ)) =
                          wp.1 * (p.2 - (j : ℝ) / (H : ℝ)) + (1 / (H : ℝ)) * (1 / κ) * (κ * wp.2 * wp.1) := by
                        field_simp [hHpos.ne', hκ.ne']; ring
                      rw [ih'', hpt]; ring
                  rw [hsplit, list_sum_map_mul_right, hhead.2, list_sum_map_mul_left]
                  rfl
                constructor <;> linarith [ih'.1, ih'.2]
            obtain ⟨hmass_next, hgain_next⟩ := hord_props L_k splits hval
            refine ⟨ordStepParcels H L_k splits, ?_, hmass_next.trans hLk_mass, ?_, hord_ok⟩
            · intro q hq
              unfold ordStepParcels at hq
              rw [List.mem_flatMap] at hq
              obtain ⟨⟨p, parts⟩, hmem, hq'⟩ := hq
              rw [List.mem_map] at hq'
              obtain ⟨wp, hwp, rfl⟩ := hq'
              have hp_mem : p ∈ L_k := (List.of_mem_zip hmem).1
              have hvp := forall₂_mem_zip hval (p, parts) hmem
              obtain ⟨hw0, hp0, hp1⟩ := hvp.1 wp hwp
              obtain ⟨_, hj_le_p, hp_le_jk⟩ := hLk_prop p hp_mem
              refine ⟨hw0, ?_, ?_⟩
              · have : 0 ≤ wp.2 / (H : ℝ) := div_nonneg hp0 hHpos.le
                linarith
              · have h1 : wp.2 / (H : ℝ) ≤ 1 / (H : ℝ) := div_le_div_of_nonneg_right hp1 hHpos.le
                have h2 : ((j + (k + 1) : ℕ) : ℝ) / (H : ℝ) = ((j + k : ℕ) : ℝ) / (H : ℝ) + 1 / (H : ℝ) := by
                  push_cast; ring
                linarith
            · have hmul : (1 / (H : ℝ)) * (1 / κ) * parcelMass (jumpStepParcels κ L_k splits) ≤
                  (1 / (H : ℝ)) * ((1 + γ) * (1 / κ) * s) := by
                have h1 := mul_le_mul_of_nonneg_left hbig.le (mul_nonneg (div_nonneg zero_le_one hHpos.le) (div_nonneg zero_le_one hκ.le))
                linarith
              have hrew : (((k + 1 : ℕ) : ℝ) / (H : ℝ)) * ((1 + γ) * (1 / κ) * s) =
                  ((k : ℝ) / (H : ℝ)) * ((1 + γ) * (1 / κ) * s) + (1 / (H : ℝ)) * ((1 + γ) * (1 / κ) * s) := by
                push_cast; ring
              linarith
    -- At `k = L_seg`, the non-growth branch yields `c * s ≤ a_plus`, contradicting `a_plus < c` and `1 ≤ s`.
    rcases hwalk L_seg le_rfl with hgrow | ⟨L_end, hLend_prop, hLend_mass, hLend_gain, hLend_ok⟩
    · exact hgrow
    · exfalso
      let e_slow : ℝ := ξ * ((L_seg : ℝ) / (H : ℝ))
      let slowM : ℝ := (L_end.map fun p => if p.2 ≤ ((j + L_seg : ℕ) : ℝ) / (H : ℝ) - e_slow then p.1 else 0).sum
      let fastM : ℝ := (L_end.map fun p => if ¬ (p.2 ≤ ((j + L_seg : ℕ) : ℝ) / (H : ℝ) - e_slow) then p.1 else 0).sum
      have hsf_sum : slowM + fastM = s := by
        rw [← hLend_mass]
        dsimp only [slowM, fastM, parcelMass]
        clear hLend_prop hLend_mass hLend_gain hLend_ok
        induction L_end with
        | nil => simp
        | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons]
          by_cases hs : p.2 ≤ ((j + L_seg : ℕ) : ℝ) / (H : ℝ) - e_slow
          · simp only [hs, not_true_eq_false, ↓reduceIte, zero_add]; linarith
          · simp only [hs, not_false_eq_true, ↓reduceIte, zero_add]; linarith
      have hfast_markov : (1 - ξ) * ((L_seg : ℝ) / (H : ℝ)) * fastM ≤
          (L_end.map fun p => p.1 * (p.2 - (j : ℝ) / (H : ℝ))).sum := by
        dsimp only [fastM]
        rw [← list_sum_map_mul_left]
        refine list_sum_map_le L_end _ _ fun p hp => ?_
        obtain ⟨hp0, hj_le_p, _⟩ := hLend_prop p hp
        by_cases hs : p.2 ≤ ((j + L_seg : ℕ) : ℝ) / (H : ℝ) - e_slow
        · simp only [hs, not_true_eq_false, ↓reduceIte, mul_zero]
          exact mul_nonneg hp0 (sub_nonneg.mpr hj_le_p)
        · simp only [hs, not_false_eq_true, ↓reduceIte]
          push Not at hs
          have hdiff : (1 - ξ) * ((L_seg : ℝ) / (H : ℝ)) ≤ p.2 - (j : ℝ) / (H : ℝ) := by
            have hrew : ((j + L_seg : ℕ) : ℝ) / (H : ℝ) - (j : ℝ) / (H : ℝ) = (L_seg : ℝ) / (H : ℝ) := by
              push_cast; ring
            dsimp only [e_slow] at hs
            linarith
          nlinarith
      have hLdivH_pos : 0 < (L_seg : ℝ) / (H : ℝ) := div_pos (Nat.cast_pos.mpr hL_pos) hHpos
      have h1ξ_pos : 0 < 1 - ξ := sub_pos.mpr hξ1
      have hfast_le : fastM ≤ (1 - c) * s := by
        have h1 : (1 - ξ) * ((L_seg : ℝ) / (H : ℝ)) * fastM ≤
            ((L_seg : ℝ) / (H : ℝ)) * ((1 + γ) * (1 / κ) * s) := hfast_markov.trans hLend_gain
        have h2 : (1 - ξ) * fastM ≤ (1 + γ) * (1 / κ) * s :=
          le_of_mul_le_mul_left (by linarith) hLdivH_pos
        have h3 : fastM ≤ ((1 + γ) * (1 / κ) / (1 - ξ)) * s := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h1ξ_pos]; linarith
        exact h3.trans (mul_le_mul_of_nonneg_right hc_bound hs_pos.le)
      have hslow_ge : c * s ≤ slowM := by linarith
      have hslow_le_a : slowM ≤ a_plus := by
        have hsub : H - (H - (j + L_seg)) = j + L_seg := by omega
        have hres := realTreeOK_slow_ordinary_le_a_plus hH ht1 hb_slow (H - (j + L_seg))
          (Nat.sub_le H _) hl L_end (fun p hp => (hLend_prop p hp).1) hLend_ok
        rwa [hsub] at hres
      have hcs : c ≤ c * s := by nlinarith
      linarith
  -- Iterate `hattempt` `m₀` times by induction on `k ≤ m₀`.
  have hiter : ∀ k : ℕ, k ≤ m₀ →
      ∃ j : ℕ, j ≤ k * L_seg ∧ ∃ L : List (ℝ × ℝ),
        (∀ p ∈ L, 0 ≤ p.1 ∧ p.2 ≤ (j : ℝ) / (H : ℝ)) ∧
        (1 + γ) ^ k ≤ parcelMass L ∧
        RealTreeOK κ a_plus t b_tree H J S_cap (H - j) k L := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, Nat.zero_le _, [(1, 0)], ?_, ?_, by simpa using hRoot⟩
      · intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; simp
      · simp [parcelMass]
    | succ k ih =>
      intro hk1
      obtain ⟨j, hj_le, L, hL_prop, hmass_ge, hok⟩ := ih (Nat.le_of_succ_le hk1)
      have hjL : j + L_seg ≤ m₀ * L_seg := by
        have h1 : (k + 1) * L_seg ≤ m₀ * L_seg := Nat.mul_le_mul_right L_seg hk1
        have h2 : (k + 1) * L_seg = k * L_seg + L_seg := Nat.add_one_mul k L_seg
        omega
      have hk_lt_J : k < J := lt_of_lt_of_le (Nat.lt_of_succ_le hk1) (le_of_lt hm₀_lt_J)
      have hge1 : 1 ≤ parcelMass L := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + γ)).trans hmass_ge
      obtain ⟨j', hj'_le, L', hL'_prop, hmass', hok'⟩ := hattempt j k L hjL hk_lt_J hL_prop hge1 hok
      refine ⟨j', ?_, L', hL'_prop, ?_, hok'⟩
      · have h2 : (k + 1) * L_seg = k * L_seg + L_seg := Nat.add_one_mul k L_seg
        omega
      · rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hmass_ge (by linarith)).trans hmass'
  obtain ⟨j_fin, hj_fin_le, L_fin, hLfin_prop, hmass_fin, hok_fin⟩ := hiter m₀ le_rfl
  have hj_fin_τ : (j_fin : ℝ) / (H : ℝ) ≤ τ :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj_fin_le) hHpos.le).trans hmL_le_τ
  have hact_fin : activeParcels H t b_tree j_fin L_fin = L_fin :=
    hearly_activeParcels j_fin L_fin hj_fin_τ fun p hp => (hLfin_prop p hp).2
  have hcap_fin : parcelMass (activeParcels H t b_tree j_fin L_fin) ≤ S_cap j_fin := by
    cases hrem : H - j_fin with
    | zero =>
      have hjH : j_fin = H := by omega
      rw [hrem] at hok_fin
      simpa [hjH] using hok_fin.1
    | succ r' =>
      have hsub : H - (r' + 1) = j_fin := by omega
      rw [hrem] at hok_fin
      simpa [hsub] using hok_fin.1
  rw [hact_fin] at hcap_fin
  have hScap_le := hScap_early j_fin hj_fin_τ
  linarith

/-- **`DY` (2) Necessity (`DY` §5)**:
    When `alphaPack W₀ < 1 - 1 / kappa W₀` and `normSpParam W₀ ε < 1`, the normalized
    critical exponent is STRICTLY less than `1`. -/
theorem commonCopyDMC_normCritExp_lt_one_of_lt (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    (hα : alphaPack W₀ < 1 - 1 / kappa W₀)
    (ht : normSpParam W₀ ε hε0 hε1 < 1) :
    normCritExp W₀ ε hε0 hε1 < 1 := by
  let W := commonCopyDMC W₀ ε hε0 hε1
  let D : ℝ := -Real.log ε
  have hD : 0 < D := neg_pos.mpr (Real.log_neg hε0 hε1)
  have hrW : 2 ≤ disjointSupportCount W := by rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1]
  have hκW : (disjointSupportCount W : ℝ) < kappa W := by
    rwa [commonCopyDMC_disjointSupportCount W₀ hε0 hε1, commonCopyDMC_kappa W₀ hε0 hε1]
  have hκ_gt2 : (2 : ℝ) < kappa W₀ := by
    have : (2 : ℝ) ≤ (disjointSupportCount W₀ : ℝ) := by exact_mod_cast hr
    linarith
  have hκW_ge1 : 1 ≤ kappa W := by rw [commonCopyDMC_kappa W₀ hε0 hε1]; linarith
  by_contra hge1
  push Not at hge1
  have hle1 : normCritExp W₀ ε hε0 hε1 ≤ 1 :=
    (commonCopyDMC_normCritExp_bounds W₀ hε0 hε1 hr hκ hfull ht.le).2
  have heq1 : normCritExp W₀ ε hε0 hε1 = 1 := le_antisymm hle1 hge1
  let A : ℝ := B_Y W₀ + D
  have hcritA : criticalExp W = A := by
    rw [criticalExp_eq_B_Y_add_mul_normCritExp W₀ hε0 hε1, heq1, mul_one]
  let B : ℝ := spherePackingReal W (R0 W)
  have hB_lt_A : B < A := by
    have hsp := spherePackingReal_eq_B_Y_add_mul_normSpParam W₀ hε0 hε1
    dsimp only [B, A, D]
    rw [hsp]; nlinarith
  let gap : ℝ := A - B
  have hgap : 0 < gap := sub_pos.mpr hB_lt_A
  -- Step 1: Fix `δ, τ, S₀, N₀` before choosing `e`.
  let δ : ℝ := gap / 4
  have hδ : 0 < δ := by positivity
  let τ : ℝ := min (1 / 4 : ℝ) (gap / (4 * (W.L + R0 W + 1)))
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos hgap (by have := W.L_nonneg; have := R0_nonneg W; positivity))
  have hτ1 : τ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hBδτ_le : B + δ + τ * (W.L + R0 W) ≤ A - gap / 2 := by
    have hτ_le : τ ≤ gap / (4 * (W.L + R0 W + 1)) := min_le_right _ _
    have hden_pos : 0 < W.L + R0 W + 1 := by have := W.L_nonneg; have := R0_nonneg W; linarith
    have hmul : τ * (W.L + R0 W) ≤ gap / 4 := by
      calc τ * (W.L + R0 W)
          ≤ (gap / (4 * (W.L + R0 W + 1))) * (W.L + R0 W) :=
            mul_le_mul_of_nonneg_right hτ_le (add_nonneg W.L_nonneg (R0_nonneg W))
        _ ≤ (gap / (4 * (W.L + R0 W + 1))) * (W.L + R0 W + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = gap / 4 := by field_simp [hden_pos.ne']
    dsimp only [δ, gap] at hmul ⊢
    linarith
  obtain ⟨S₀, N₀, hS₀_ge1, hDM₀⟩ := DM_converse W hδ
  -- Step 2: Fix `c, γ, ξ, m₀` strictly separating `alphaPack W₀` from `1 - 1 / κ`.
  let q : ℝ := 1 / kappa W₀
  let c : ℝ := (alphaPack W₀ + (1 - q)) / 2
  have hac : alphaPack W₀ < c := by dsimp only [c, q]; linarith
  have hc_lt : c < 1 - q := by dsimp only [c, q]; linarith
  have hc_nn : 0 ≤ c := le_trans (alphaPack_nonneg W₀) hac.le
  have hq_pos : 0 < q := div_pos one_pos (kappa_pos W₀)
  let ratio : ℝ := (1 - c) / q
  have hratio_gt1 : 1 < ratio := (one_lt_div hq_pos).mpr (by linarith)
  let η : ℝ := min (1 / 4 : ℝ) ((ratio - 1) / (2 * (ratio + 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hc_bound : (1 + η) * q / (1 - η) ≤ 1 - c := by
    have hη_le : η ≤ (ratio - 1) / (2 * (ratio + 1)) := min_le_right _ _
    have h1 : (1 + η) / (1 - η) ≤ ratio := by
      rw [div_le_iff₀ (sub_pos.mpr hη1)]
      have h2 : η * (2 * (ratio + 1)) ≤ ratio - 1 := (le_div_iff₀ (by linarith)).mp hη_le
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right h1 hq_pos.le
    have hrew1 : (1 + η) / (1 - η) * q = (1 + η) * q / (1 - η) := by ring
    have hrew2 : ratio * q = 1 - c := div_mul_cancel₀ (1 - c) hq_pos.ne'
    linarith
  obtain ⟨m₀_raw, hm₀_gt⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : (1 : ℝ) < 1 + η)).eventually
      (eventually_gt_atTop ((S₀ : ℝ) + 1))).exists
  let m₀ : ℕ := max 1 m₀_raw
  have hm₀_pos : 0 < m₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m₀_raw)
  have hS₀_lt : (S₀ : ℝ) < (1 + η) ^ m₀ := by
    have hpow := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + η) (le_max_right 1 m₀_raw)
    linarith
  -- Step 3: Choose small `e` and custom `P : DQParams W e` with `a_plus < c`, `J ≥ m₀ + 1`, `H ≥ ⌈2 m₀ / τ⌉₊`.
  let t : ℝ := normSpParam W₀ ε hε0 hε1
  have hτ_lt1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hmargin1 : 0 < 1 - (τ + (1 - τ) * t) := by
    have hrew : 1 - (τ + (1 - τ) * t) = (1 - τ) * (1 - t) := by ring
    rw [hrew]
    exact mul_pos (sub_pos.mpr hτ_lt1) (sub_pos.mpr ht)
  have hmargin2 : 0 < η * τ / (2 * (m₀ : ℝ)) := by
    have : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
    positivity
  let marg : ℝ := min (1 - (τ + (1 - τ) * t)) (η * τ / (2 * (m₀ : ℝ)))
  have hmarg : 0 < marg := lt_min hmargin1 hmargin2
  have he_bd_pos : 0 < min (1 / 100 : ℝ) (min (D * marg / 12) (gap / 100)) :=
    lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨e, he_posR, he_lt_min⟩ := exists_rat_btwn he_bd_pos
  have he_pos : 0 < e := Rat.cast_pos.mp he_posR
  have he_small : e < 1 / 100 := by
    have h1 : (e : ℝ) < 1 / 100 := lt_of_lt_of_le he_lt_min (min_le_left _ _)
    have h2 : (e : ℝ) < ((1 / 100 : ℚ) : ℝ) := by push_cast; exact h1
    exact Rat.cast_lt.mp h2
  have he_marg : 11 * (e : ℝ) < D * marg := by
    have h1 : (e : ℝ) < D * marg / 12 := lt_of_lt_of_le he_lt_min ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  let H_min : ℕ := Nat.ceil (2 * (m₀ : ℝ) / τ) + 1
  obtain ⟨P, _, _, hJ_ge, hH_ge, ha_lt_c⟩ := exists_DQParams_commonCopy_custom W₀ hε0 hε1 hr hκ hfull
    e he_pos he_small 1 3 (m₀ + 1) H_min c hac
  -- Pick rational `b` in `(A - 10 * e, A - 9 * e)`.
  obtain ⟨b, hb_lo, hb_hi⟩ := exists_rat_btwn (by linarith : A - 10 * (e : ℝ) < A - 9 * (e : ℝ))
  -- Verify `hinf` for `extract_DR_solution_earlyCap`.
  have htend_av : Tendsto (fun n => expAvReal W n (exactMsgCount n (R0 W))) atTop (𝓝 A) := by
    rw [← hcritA]; exact (critical_exact_limit_DP W hrW hκW).2.1
  have hev_b : ∀ᶠ n in Filter.atTop,
      optAvgErr W n (exactMsgCount n (R0 W)) ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) := by
    have hlt : (b : ℝ) + 8 * (e : ℝ) < A := by linarith
    have hev_exp := htend_av.eventually (lt_mem_nhds hlt)
    filter_upwards [hev_exp, eventually_ge_atTop 1] with n hgt hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hopt_pos : 0 < optAvgErr W n (exactMsgCount n (R0 W)) := optAvgErr_exactMsgCount_pos W hκW hn1
    unfold expAvReal at hgt
    have hmul : (n : ℝ) * ((b : ℝ) + 8 * (e : ℝ)) < -Real.log (optAvgErr W n (exactMsgCount n (R0 W))) := by
      have h := mul_lt_mul_of_pos_left hgt hn_pos
      have hrew : (n : ℝ) * (-(1 / (n : ℝ)) * Real.log (optAvgErr W n (exactMsgCount n (R0 W)))) =
          -Real.log (optAvgErr W n (exactMsgCount n (R0 W))) := by field_simp [hn_pos.ne']
      linarith
    calc optAvgErr W n (exactMsgCount n (R0 W))
        = Real.exp (Real.log (optAvgErr W n (exactMsgCount n (R0 W)))) := (Real.exp_log hopt_pos).symm
      _ ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  have hev_hi : ∀ᶠ n in Filter.atTop,
      optAvgErr W n (exactMsgCount n (R0 W)) <
        (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * (B + δ + τ * (W.L + R0 W))) := by
    have hlt : A - gap / 4 < A := by linarith
    have hev_exp := htend_av.eventually (lt_mem_nhds hlt)
    obtain ⟨N_log, hN_log⟩ := exists_nat_gt (Real.log 2 / (gap / 4))
    filter_upwards [hev_exp, eventually_ge_atTop (max 1 N_log)] with n hgt hn
    have hn1 : 1 ≤ n := (le_max_left 1 N_log).trans hn
    have hnN : N_log ≤ n := (le_max_right 1 N_log).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hopt_pos : 0 < optAvgErr W n (exactMsgCount n (R0 W)) := optAvgErr_exactMsgCount_pos W hκW hn1
    unfold expAvReal at hgt
    have hmul : (n : ℝ) * (A - gap / 4) < -Real.log (optAvgErr W n (exactMsgCount n (R0 W))) := by
      have h := mul_lt_mul_of_pos_left hgt hn_pos
      have hrew : (n : ℝ) * (-(1 / (n : ℝ)) * Real.log (optAvgErr W n (exactMsgCount n (R0 W)))) =
          -Real.log (optAvgErr W n (exactMsgCount n (R0 W))) := by field_simp [hn_pos.ne']
      linarith
    have hlog2 : Real.log 2 < (n : ℝ) * (gap / 4) := by
      have h1 : Real.log 2 / (gap / 4) < (n : ℝ) := lt_of_lt_of_le hN_log (Nat.cast_le.mpr hnN)
      exact (div_lt_iff₀ (by positivity)).mp h1
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
    rw [hhalf, ← Real.exp_add]
    calc optAvgErr W n (exactMsgCount n (R0 W))
        = Real.exp (Real.log (optAvgErr W n (exactMsgCount n (R0 W)))) := (Real.exp_log hopt_pos).symm
      _ < Real.exp (-Real.log 2 + -(n : ℝ) * (B + δ + τ * (W.L + R0 W))) := by
          refine Real.exp_lt_exp.mpr ?_
          have hmulB : (n : ℝ) * (B + δ + τ * (W.L + R0 W)) ≤ (n : ℝ) * (A - gap / 2) :=
            mul_le_mul_of_nonneg_left hBδτ_le hn_pos.le
          linarith
  have hinf := (hev_b.and hev_hi).frequently
  obtain ⟨sol, hsol_early⟩ := extract_DR_solution_earlyCap hκW_ge1 P b hδ hτ0.le hS₀_ge1 hDM₀ hinf
  -- Project `sol` to `RealTreeOK` with `S_cap j = if j / H ≤ τ then S₀ else P.S_int`.
  let S_cap : ℕ → ℝ := fun j => if (j : ℝ) / (P.H : ℝ) ≤ τ then (S₀ : ℝ) else (P.S_int : ℝ)
  have hScap_ok : ∀ π : DQNode P,
      ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * sol.mass π c ≤ S_cap π.depth := by
    intro π
    dsimp only [S_cap]
    split_ifs with hτ
    · exact hsol_early π hτ
    · exact sol.mass_cap π
  have hTree := dqSolution_to_realTreeOK W₀ hε0 hε1 hfull P b sol S_cap hScap_ok
  -- Check hypotheses of `realTreeOK_earlyCap_refute`.
  let L_seg : ℕ := Nat.floor (τ * (P.H : ℝ) / (m₀ : ℝ))
  have hm₀_posR : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hτH_ge2 : 2 ≤ τ * (P.H : ℝ) / (m₀ : ℝ) := by
    have h1 : 2 * (m₀ : ℝ) / τ ≤ (P.H : ℝ) := by
      have hceil : 2 * (m₀ : ℝ) / τ ≤ (Nat.ceil (2 * (m₀ : ℝ) / τ) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (2 * (m₀ : ℝ) / τ) : ℝ) ≤ (P.H : ℝ) :=
        Nat.cast_le.mpr (le_trans (Nat.le_succ _) hH_ge)
      linarith
    have h2 : 2 * (m₀ : ℝ) ≤ τ * (P.H : ℝ) := by
      have := (div_le_iff₀ hτ0).mp h1; linarith
    exact (le_div_iff₀ hm₀_posR).mpr h2
  have hL_pos : 0 < L_seg := by
    have h1 : 2 ≤ L_seg := Nat.le_floor hτH_ge2
    omega
  have hL_ge_half : τ / (2 * (m₀ : ℝ)) ≤ (L_seg : ℝ) / (P.H : ℝ) := by
    have hfl : τ * (P.H : ℝ) / (m₀ : ℝ) - 1 < (L_seg : ℝ) := by
      have := Nat.lt_floor_add_one (τ * (P.H : ℝ) / (m₀ : ℝ))
      dsimp only [L_seg]; linarith
    have hhalf : τ * (P.H : ℝ) / (2 * (m₀ : ℝ)) ≤ (L_seg : ℝ) := by
      have hdiv2 : τ * (P.H : ℝ) / (2 * (m₀ : ℝ)) = (τ * (P.H : ℝ) / (m₀ : ℝ)) / 2 := by ring
      linarith only [hfl, hτH_ge2, hdiv2]
    rw [le_div_iff₀ hHpos]
    linarith [show τ / (2 * (m₀ : ℝ)) * (P.H : ℝ) = τ * (P.H : ℝ) / (2 * (m₀ : ℝ)) by ring]
  have hmL_le_τ : ((m₀ * L_seg : ℕ) : ℝ) / (P.H : ℝ) ≤ τ := by
    have hfl : (L_seg : ℝ) ≤ τ * (P.H : ℝ) / (m₀ : ℝ) := Nat.floor_le (by positivity)
    have hmul : (m₀ : ℝ) * (L_seg : ℝ) ≤ τ * (P.H : ℝ) := by
      have := (le_div_iff₀ hm₀_posR).mp hfl; linarith
    rw [div_le_iff₀ hHpos]
    push_cast; linarith
  have hb_tree_gt : 1 - marg < ((b : ℝ) - B_Y W₀ - 4 * (P.ν : ℝ)) / D := by
    have hν_le : (P.ν : ℝ) ≤ (e : ℝ) / 10 := by
      have := Rat.cast_le (K := ℝ).mpr P.hν_le; simpa using this
    rw [lt_div_iff₀ hD]
    dsimp only [A] at hb_lo
    have hring : (1 - marg) * D = D - D * marg := by ring
    linarith only [hb_lo, hν_le, he_marg, hring, he_posR]
  have hb_early : τ + (1 - τ) * t < ((b : ℝ) - B_Y W₀ - 4 * (P.ν : ℝ)) / D := by
    have hm1 : marg ≤ 1 - (τ + (1 - τ) * t) := min_le_left _ _
    linarith
  have hb_slow : 1 - η * ((L_seg : ℝ) / (P.H : ℝ)) < ((b : ℝ) - B_Y W₀ - 4 * (P.ν : ℝ)) / D := by
    have hm2 : marg ≤ η * τ / (2 * (m₀ : ℝ)) := min_le_right _ _
    have hmul : η * (τ / (2 * (m₀ : ℝ))) ≤ η * ((L_seg : ℝ) / (P.H : ℝ)) :=
      mul_le_mul_of_nonneg_left hL_ge_half hη0.le
    have hrew : η * (τ / (2 * (m₀ : ℝ))) = η * τ / (2 * (m₀ : ℝ)) := by ring
    linarith
  exact realTreeOK_earlyCap_refute (kappa_pos W₀) ht.le P.H_pos hL_pos
    (by omega : m₀ < P.J) hmL_le_τ hτ1 hη0 hη0 hη1 ha_lt_c hc_nn hc_bound hS₀_lt
    (fun j hjτ => by dsimp only [S_cap]; simp only [hjτ, ↓reduceIte, le_rfl])
    hb_early hb_slow hTree

/-- **`DY` (2) Exact Characterization**:
    For every common-copy channel with `t < 1`,
    `normCritExp W₀ ε hε0 hε1 = 1 ↔ 1 - 1 / kappa W₀ ≤ alphaPack W₀`. -/
theorem commonCopyDMC_normCritExp_eq_one_iff (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    (ht : normSpParam W₀ ε hε0 hε1 < 1) :
    normCritExp W₀ ε hε0 hε1 = 1 ↔ 1 - 1 / kappa W₀ ≤ alphaPack W₀ := by
  constructor
  · intro heq
    by_contra hlt
    push Not at hlt
    exact (commonCopyDMC_normCritExp_lt_one_of_lt W₀ hε0 hε1 hr hκ hfull hlt ht).ne heq
  · intro hge
    exact commonCopyDMC_normCritExp_eq_one_of_ge W₀ hε0 hε1 hr hκ hfull hge ht.le

/-- **`DY` (2) Exact Characterization on `universalF`**:
    For every realizable triple `(κ, a, t)` with `t < 1`,
    `universalF κ a t = 1 ↔ 1 - 1 / κ ≤ a`. -/
theorem universalF_eq_one_iff {κ a t : ℝ} (hreal : IsRealizableCommonCopyTriple κ a t) (ht : t < 1) :
    universalF κ a t = 1 ↔ 1 - 1 / κ ≤ a := by
  obtain ⟨m, k, hm, W₀, ε, hε0, hε1, hr, hκ, hfull, rfl, rfl, rfl⟩ := hreal
  have : NeZero m := hm
  rw [universalF_eq_normCritExp W₀ hε0 hε1 hr hκ hfull ht.le]
  exact commonCopyDMC_normCritExp_eq_one_iff W₀ hε0 hε1 hr hκ hfull ht

end UpperEndpointExclusion

/-! ### 6. General Strict Gain Over Static Mixing (`DY` §4 & `DX` §1–4) -/

section StrictGainDX

/-- Mutual `RealTreeOK` feasibility of the `DX` §1 restart strategy (`restartMode ∧ runMode`). -/
private theorem realTreeOK_restart_mutual
    {κ a_plus t b_target S : ℝ} {H J : ℕ}
    (hκ : 1 < κ) (hH : 0 < H) (ha0 : 0 ≤ a_plus) (_hS0 : 0 ≤ S) :
    ∀ rem : ℕ, rem ≤ H →
      (∀ (l : ℕ) (B : List (ℝ × ℝ × ℝ)),
        (∀ b ∈ B, 0 ≤ b.1 ∧ 1 / κ < b.2.2 ∧ b.2.2 ≤ 1 ∧
          (l < J → b_target ≤ b.2.1 + ((rem : ℝ) / (H : ℝ)) * b.2.2 - ((J - 1 - l : ℕ) : ℝ) / (H : ℝ))) →
        (B.map fun b => b.1).sum ≤ S →
        (B.map fun b => b.1 * (1 - (1 / κ) / b.2.2)).sum ≤ a_plus →
        RealTreeOK κ a_plus t b_target H J (fun _ => S) rem l (B.map fun b => (b.1, b.2.1))) ∧
      (∀ (l : ℕ) (items : List (ℝ × ℝ × ℝ)),
        (∀ it ∈ items, 0 ≤ it.1 ∧
          (it.2.2 = 0 ∨
            (1 / κ < it.2.2 ∧ it.2.2 ≤ 1 ∧
              (l < J → b_target ≤ it.2.1 + ((rem : ℝ) / (H : ℝ)) * it.2.2 - ((J - 1 - l : ℕ) : ℝ) / (H : ℝ))))) →
        (items.map fun it => it.1).sum ≤ S →
        (items.map fun it => if it.2.2 = 0 then it.1 else 0).sum ≤ a_plus →
        (items.map fun it => κ * it.2.2 * it.1).sum ≤ S →
        (items.map fun it => if it.2.2 = 0 then 0 else (κ * it.2.2 * it.1) * (1 - (1 / κ) / it.2.2)).sum ≤ a_plus →
        RealTreeOK κ a_plus t b_target H J (fun _ => S) rem l (items.map fun it => (it.1, it.2.1))) := by
  classical
  have hκ_pos : 0 < κ := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hkq : κ * (1 / κ) = 1 := mul_one_div_cancel hκ_pos.ne'
  have hq_pos : 0 < 1 / κ := div_pos one_pos hκ_pos
  -- Active-filter helper: keeps items whose `(w, x)` is active, preserving `map` projection.
  have hact_filter : ∀ (j : ℕ) (L : List (ℝ × ℝ × ℝ)),
      (L.filter fun it => decide (isActiveParcel H t b_target j (it.1, it.2.1))).map (fun it => (it.1, it.2.1)) =
        activeParcels H t b_target j (L.map fun it => (it.1, it.2.1)) := by
    intro j L
    induction L with
    | nil => simp [activeParcels_nil]
    | cons it rest ih =>
      simp only [List.filter_cons, List.map_cons]
      by_cases ha : isActiveParcel H t b_target j (it.1, it.2.1)
      · rw [activeParcels_cons_pos ha]
        simp only [decide_eq_true ha, ↓reduceIte, List.map_cons, ih]
      · rw [activeParcels_cons_neg ha]
        simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, ih]
  have hfilter_sum_le : ∀ {α : Type} (L : List α) (p : α → Bool) (f : α → ℝ),
      (∀ a ∈ L, 0 ≤ f a) → ((L.filter p).map f).sum ≤ (L.map f).sum := by
    intro α L p f hnn
    induction L with
    | nil => simp
    | cons a rest ih =>
      have ha0 := hnn a List.mem_cons_self
      have hrest := ih fun x hx => hnn x (List.mem_cons_of_mem a hx)
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p a
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; linarith
  have hListDom_dropZeros : ∀ (L : List (ℝ × ℝ × ℝ)) (f : ℝ × ℝ × ℝ → ℝ × ℝ),
      (∀ it ∈ L, 0 ≤ (f it).1) →
      (∀ it ∈ L, it.2.2 = 0 → (f it).1 = 0) →
      ListDom (L.map f) ((L.filter fun it => decide (it.2.2 ≠ 0)).map f) := by
    intro L f hnn hzero
    induction L with
    | nil => exact .nil
    | cons it rest ih =>
      have hrest := ih (fun x hx => hnn x (List.mem_cons_of_mem it hx))
        (fun x hx => hzero x (List.mem_cons_of_mem it hx))
      simp only [List.filter_cons, List.map_cons]
      by_cases hz : it.2.2 = 0
      · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hf0 : f it = (0, (f it).2) := Prod.ext (hzero it List.mem_cons_self hz) rfl
        rw [hf0]
        exact .zero hrest
      · simp only [hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons]
        exact .cons (hnn it List.mem_cons_self) le_rfl le_rfl hrest
  intro rem
  induction rem with
  | zero =>
    intro _
    constructor
    · -- `restartMode` at `rem = 0`
      intro l B hB hB_S _
      have hB_nn : ∀ p ∈ B.map (fun b => (b.1, b.2.1)), 0 ≤ p.1 := by
        intro p hp; rw [List.mem_map] at hp; obtain ⟨b, hb, rfl⟩ := hp; exact (hB b hb).1
      have hmass_S : parcelMass (activeParcels H t b_target H (B.map fun b => (b.1, b.2.1))) ≤ S :=
        (parcelMass_activeParcels_le H t b_target H hB_nn).trans
          (by rw [parcelMass, List.map_map]; exact hB_S)
      refine ⟨hmass_S, fun hl => ?_⟩
      have hall_inact : ∀ L : List (ℝ × ℝ × ℝ),
          (∀ b ∈ L, 0 ≤ b.1 ∧ 1 / κ < b.2.2 ∧ b.2.2 ≤ 1 ∧
            (l < J → b_target ≤ b.2.1 + ((0 : ℕ) : ℝ) / (H : ℝ) * b.2.2 - ((J - 1 - l : ℕ) : ℝ) / (H : ℝ))) →
          activeParcels H t b_target H (L.map fun b => (b.1, b.2.1)) = [] := by
        intro L hL
        induction L with
        | nil => simp [activeParcels_nil]
        | cons b rest ih' =>
          have hnot : ¬ isActiveParcel H t b_target H (b.1, b.2.1) := by
            unfold isActiveParcel
            rw [div_self hHpos.ne', sub_self, zero_mul, add_zero, not_lt]
            have hprog := (hL b List.mem_cons_self).2.2.2 hl
            have hsub0 : (0 : ℝ) ≤ ((J - 1 - l : ℕ) : ℝ) / (H : ℝ) := by positivity
            simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at hprog
            linarith
          rw [List.map_cons, activeParcels_cons_neg hnot]
          exact ih' fun x hx => hL x (List.mem_cons_of_mem b hx)
      rw [hall_inact B hB, parcelMass_nil]
      exact ha0
    · -- `runMode` at `rem = 0`
      intro l items hIt hIt_S hIt_stat _ _
      have hIt_nn : ∀ p ∈ items.map (fun it => (it.1, it.2.1)), 0 ≤ p.1 := by
        intro p hp; rw [List.mem_map] at hp; obtain ⟨it, hit, rfl⟩ := hp; exact (hIt it hit).1
      have hmass_S : parcelMass (activeParcels H t b_target H (items.map fun it => (it.1, it.2.1))) ≤ S :=
        (parcelMass_activeParcels_le H t b_target H hIt_nn).trans
          (by rw [parcelMass, List.map_map]; exact hIt_S)
      refine ⟨hmass_S, fun hl => ?_⟩
      have hact_le_stat : ∀ L : List (ℝ × ℝ × ℝ),
          (∀ it ∈ L, 0 ≤ it.1 ∧
            (it.2.2 = 0 ∨
              (1 / κ < it.2.2 ∧ it.2.2 ≤ 1 ∧
                (l < J → b_target ≤ it.2.1 + ((0 : ℕ) : ℝ) / (H : ℝ) * it.2.2 - ((J - 1 - l : ℕ) : ℝ) / (H : ℝ))))) →
          parcelMass (activeParcels H t b_target H (L.map fun it => (it.1, it.2.1))) ≤
            (L.map fun it => if it.2.2 = 0 then it.1 else 0).sum := by
        intro L hL
        induction L with
        | nil => simp [activeParcels_nil, parcelMass_nil]
        | cons it rest ih' =>
          have hrest := ih' fun x hx => hL x (List.mem_cons_of_mem it hx)
          rcases (hL it List.mem_cons_self).2 with hz | ⟨_, _, hprog⟩
          · simp only [List.map_cons, List.sum_cons, hz, ↓reduceIte]
            by_cases ha : isActiveParcel H t b_target H (it.1, it.2.1)
            · rw [activeParcels_cons_pos ha, parcelMass_cons]; linarith
            · rw [activeParcels_cons_neg ha]; linarith [(hL it List.mem_cons_self).1]
          · have hnot : ¬ isActiveParcel H t b_target H (it.1, it.2.1) := by
              unfold isActiveParcel
              rw [div_self hHpos.ne', sub_self, zero_mul, add_zero, not_lt]
              have hp := hprog hl
              have hsub0 : (0 : ℝ) ≤ ((J - 1 - l : ℕ) : ℝ) / (H : ℝ) := by positivity
              simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at hp
              linarith
            rw [List.map_cons, activeParcels_cons_neg hnot, List.map_cons, List.sum_cons]
            have h0 : 0 ≤ if it.2.2 = 0 then it.1 else 0 := by split_ifs <;> [exact (hL it List.mem_cons_self).1; exact le_rfl]
            linarith
      exact (hact_le_stat items hIt).trans hIt_stat
  | succ rem ih =>
    intro hrem
    obtain ⟨ih_restart, ih_run⟩ := ih (Nat.le_of_succ_le hrem)
    let j : ℕ := H - (rem + 1)
    constructor
    · -- `restartMode` at `rem + 1`
      intro l B hB hB_S hB_stat
      have hB_nn : ∀ p ∈ B.map (fun b => (b.1, b.2.1)), 0 ≤ p.1 := by
        intro p hp; rw [List.mem_map] at hp; obtain ⟨b, hb, rfl⟩ := hp; exact (hB b hb).1
      have hmass_S : parcelMass (activeParcels H t b_target j (B.map fun b => (b.1, b.2.1))) ≤ S :=
        (parcelMass_activeParcels_le H t b_target j hB_nn).trans
          (by rw [parcelMass, List.map_map]; exact hB_S)
      refine ⟨hmass_S, fun hl => ?_⟩
      let actB := B.filter fun b => decide (isActiveParcel H t b_target j (b.1, b.2.1))
      have hactB_mem : ∀ b ∈ actB, b ∈ B := fun b hb => List.mem_of_mem_filter hb
      have hactB_map : actB.map (fun b => (b.1, b.2.1)) =
          activeParcels H t b_target j (B.map fun b => (b.1, b.2.1)) := hact_filter j B
      let splits : List (List (ℝ × ℝ)) := actB.map fun b =>
        [(b.1 * (1 - (1 / κ) / b.2.2), 0), (b.1 * ((1 / κ) / b.2.2), b.2.2)]
      have hval : List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts)
          (activeParcels H t b_target j (B.map fun b => (b.1, b.2.1))) splits := by
        rw [← hactB_map]
        dsimp only [splits]
        have hval_aux : ∀ L : List (ℝ × ℝ × ℝ), (∀ b ∈ L, b ∈ B) →
            List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) (L.map fun b => (b.1, b.2.1))
              (L.map fun b => [(b.1 * (1 - (1 / κ) / b.2.2), 0), (b.1 * ((1 / κ) / b.2.2), b.2.2)]) := by
          intro L hL_mem
          induction L with
          | nil => exact .nil
          | cons b rest ih' =>
            have hb := hB b (hL_mem b List.mem_cons_self)
            obtain ⟨hs0, hqu, hu1, _⟩ := hb
            have hu_pos : 0 < b.2.2 := lt_trans hq_pos hqu
            have hφ_nn : 0 ≤ 1 - (1 / κ) / b.2.2 := sub_nonneg.mpr ((div_le_one hu_pos).mpr hqu.le)
            have hrg := RateChecks.Endpoint.restart_group (s := b.1) hu_pos hkq
            refine .cons ⟨?_, ?_⟩ (ih' fun x hx => hL_mem x (List.mem_cons_of_mem b hx))
            · intro wp hwp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hwp
              rcases hwp with rfl | rfl
              · exact ⟨mul_nonneg hs0 hφ_nn, le_rfl, zero_le_one⟩
              · exact ⟨mul_nonneg hs0 (div_nonneg hq_pos.le hu_pos.le), hu_pos.le, hu1⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have hrew : b.1 * (1 - (1 / κ) / b.2.2) + b.1 * ((1 / κ) / b.2.2) =
                  b.1 * (1 / κ) / b.2.2 + b.1 * (1 - (1 / κ) / b.2.2) := by ring
              rw [hrew, hrg.2]
        exact hval_aux actB hactB_mem
      refine ⟨splits, hval, ?_, ?_⟩
      · -- Ordinary child enters `runMode` at `(rem, l)`
        let ordItems : List (ℝ × ℝ × ℝ) := actB.flatMap fun b =>
          [(b.1 * (1 - (1 / κ) / b.2.2), b.2.1, 0),
           (b.1 * ((1 / κ) / b.2.2), b.2.1 + b.2.2 / (H : ℝ), b.2.2)]
        have hord_eq : ordStepParcels H (activeParcels H t b_target j (B.map fun b => (b.1, b.2.1))) splits =
            ordItems.map fun it => (it.1, it.2.1) := by
          rw [← hactB_map]
          dsimp only [ordItems, splits, ordStepParcels]
          clear hval hactB_map hactB_mem hB_S hB_stat hB_nn hmass_S
          induction actB with
          | nil => simp
          | cons b rest ih' =>
            simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.map_append,
              List.map_nil, zero_div, add_zero]
            rw [ih']
        rw [hord_eq]
        refine ih_run l ordItems ?_ ?_ ?_ ?_ ?_
        · intro it hit
          dsimp only [ordItems] at hit
          rw [List.mem_flatMap] at hit
          obtain ⟨b, hb, hit'⟩ := hit
          obtain ⟨hs0, hqu, hu1, hprog⟩ := hB b (hactB_mem b hb)
          have hu_pos : 0 < b.2.2 := lt_trans hq_pos hqu
          have hφ_nn : 0 ≤ 1 - (1 / κ) / b.2.2 := sub_nonneg.mpr ((div_le_one hu_pos).mpr hqu.le)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hit'
          rcases hit' with rfl | rfl
          · exact ⟨mul_nonneg hs0 hφ_nn, Or.inl rfl⟩
          · refine ⟨mul_nonneg hs0 (div_nonneg hq_pos.le hu_pos.le), Or.inr ⟨hqu, hu1, fun hl' => ?_⟩⟩
            have hp := hprog hl'
            have hrew : b.2.1 + b.2.2 / (H : ℝ) + ((rem : ℝ) / (H : ℝ)) * b.2.2 =
                b.2.1 + (((rem + 1 : ℕ) : ℝ) / (H : ℝ)) * b.2.2 := by push_cast; ring
            linarith
        · have hsum_eq : (ordItems.map fun it => it.1).sum = (actB.map fun b => b.1).sum := by
            dsimp only [ordItems]; rw [list_sum_flatMap]
            congr 1; refine List.map_congr_left fun b _ => ?_
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
          rw [hsum_eq]
          exact (hfilter_sum_le B _ (fun b => b.1) (fun b hb => (hB b hb).1)).trans hB_S
        · have hsum_eq : (ordItems.map fun it => if it.2.2 = 0 then it.1 else 0).sum =
              (actB.map fun b => b.1 * (1 - (1 / κ) / b.2.2)).sum := by
            dsimp only [ordItems]; rw [list_sum_flatMap]
            congr 1; refine List.map_congr_left fun b hb => ?_
            have hu_pos : 0 < b.2.2 := lt_trans hq_pos (hB b (hactB_mem b hb)).2.1
            simp [hu_pos.ne']
          rw [hsum_eq]
          refine (hfilter_sum_le B _ (fun b => b.1 * (1 - (1 / κ) / b.2.2)) fun b hb => ?_).trans hB_stat
          have hu_pos : 0 < b.2.2 := lt_trans hq_pos (hB b hb).2.1
          exact mul_nonneg (hB b hb).1 (sub_nonneg.mpr ((div_le_one hu_pos).mpr (hB b hb).2.1.le))
        · have hsum_eq : (ordItems.map fun it => κ * it.2.2 * it.1).sum = (actB.map fun b => b.1).sum := by
            dsimp only [ordItems]; rw [list_sum_flatMap]
            congr 1; refine List.map_congr_left fun b hb => ?_
            have hu_pos : 0 < b.2.2 := lt_trans hq_pos (hB b (hactB_mem b hb)).2.1
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_zero, zero_mul, zero_add, add_zero]
            have hrg := (RateChecks.Endpoint.restart_group (s := b.1) hu_pos hkq).1
            have hrew : κ * b.2.2 * (b.1 * ((1 / κ) / b.2.2)) = κ * b.2.2 * (b.1 * (1 / κ) / b.2.2) := by ring
            rw [hrew, hrg]
          rw [hsum_eq]
          exact (hfilter_sum_le B _ (fun b => b.1) (fun b hb => (hB b hb).1)).trans hB_S
        · have hsum_eq : (ordItems.map fun it => if it.2.2 = 0 then 0 else (κ * it.2.2 * it.1) * (1 - (1 / κ) / it.2.2)).sum =
              (actB.map fun b => b.1 * (1 - (1 / κ) / b.2.2)).sum := by
            dsimp only [ordItems]; rw [list_sum_flatMap]
            congr 1; refine List.map_congr_left fun b hb => ?_
            have hu_pos : 0 < b.2.2 := lt_trans hq_pos (hB b (hactB_mem b hb)).2.1
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte,
              hu_pos.ne', zero_add, add_zero]
            have hrg := (RateChecks.Endpoint.restart_group (s := b.1) hu_pos hkq).1
            have hrew : κ * b.2.2 * (b.1 * ((1 / κ) / b.2.2)) = κ * b.2.2 * (b.1 * (1 / κ) / b.2.2) := by ring
            rw [hrew, hrg]
          rw [hsum_eq]
          refine (hfilter_sum_le B _ (fun b => b.1 * (1 - (1 / κ) / b.2.2)) fun b hb => ?_).trans hB_stat
          have hu_pos : 0 < b.2.2 := lt_trans hq_pos (hB b hb).2.1
          exact mul_nonneg (hB b hb).1 (sub_nonneg.mpr ((div_le_one hu_pos).mpr (hB b hb).2.1.le))
      · -- Jump child re-enters `restartMode` at `(rem, l + 1)` via `ListDom.zero`
        have hdom_jump : ListDom (jumpStepParcels κ (activeParcels H t b_target j (B.map fun b => (b.1, b.2.1))) splits)
            (actB.map fun b => (b.1, b.2.1)) := by
          rw [← hactB_map]
          dsimp only [splits, jumpStepParcels]
          have hdom_aux : ∀ L : List (ℝ × ℝ × ℝ), (∀ b ∈ L, b ∈ B) →
              ListDom (((L.map fun b => (b.1, b.2.1)).zip
                (L.map fun b => [(b.1 * (1 - (1 / κ) / b.2.2), 0), (b.1 * ((1 / κ) / b.2.2), b.2.2)])).flatMap
                  fun p => p.2.map fun wp => (κ * wp.2 * wp.1, p.1.2))
                (L.map fun b => (b.1, b.2.1)) := by
            intro L hL_mem
            induction L with
            | nil => exact .nil
            | cons b rest ih' =>
              have hb := hB b (hL_mem b List.mem_cons_self)
              have hu_pos : 0 < b.2.2 := lt_trans hq_pos hb.2.1
              have hrg := (RateChecks.Endpoint.restart_group (s := b.1) hu_pos hkq).1
              have hmass : κ * b.2.2 * (b.1 * ((1 / κ) / b.2.2)) = b.1 := by
                have hrew : κ * b.2.2 * (b.1 * ((1 / κ) / b.2.2)) = κ * b.2.2 * (b.1 * (1 / κ) / b.2.2) := by ring
                rw [hrew, hrg]
              simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.map_nil,
                mul_zero, zero_mul, List.cons_append, List.nil_append, hmass]
              exact .zero (.cons hb.1 le_rfl le_rfl (ih' fun x hx => hL_mem x (List.mem_cons_of_mem b hx)))
          exact hdom_aux actB hactB_mem
        refine RealTreeOK_mono (t₁ := t) (b₁ := b_target) hκ_pos.le le_rfl (fun _ _ => le_rfl)
          (fun _ _ _ _ hx ha => by unfold isActiveParcel at *; linarith)
          (Nat.le_of_succ_le hrem) hdom_jump ?_
        refine ih_restart (l + 1) actB ?_ ?_ ?_
        · intro b hb
          obtain ⟨hs0, hqu, hu1, hprog⟩ := hB b (hactB_mem b hb)
          refine ⟨hs0, hqu, hu1, fun hl1 => ?_⟩
          have hp := hprog (Nat.lt_of_succ_lt hl1)
          have hsub : J - 1 - l = (J - 1 - (l + 1)) + 1 := by omega
          rw [hsub] at hp
          have hrew : ((rem : ℝ) / (H : ℝ)) * b.2.2 - ((J - 1 - (l + 1) : ℕ) : ℝ) / (H : ℝ) -
              ((((rem + 1 : ℕ) : ℝ) / (H : ℝ)) * b.2.2 - (((J - 1 - (l + 1) + 1 : ℕ) : ℝ) / (H : ℝ))) =
              (1 - b.2.2) / (H : ℝ) := by push_cast; ring
          have hnn : 0 ≤ (1 - b.2.2) / (H : ℝ) := div_nonneg (sub_nonneg.mpr hu1) hHpos.le
          linarith
        · exact (hfilter_sum_le B _ (fun b => b.1) (fun b hb => (hB b hb).1)).trans hB_S
        · refine (hfilter_sum_le B _ (fun b => b.1 * (1 - (1 / κ) / b.2.2)) fun b hb => ?_).trans hB_stat
          have hu_pos : 0 < b.2.2 := lt_trans hq_pos (hB b hb).2.1
          exact mul_nonneg (hB b hb).1 (sub_nonneg.mpr ((div_le_one hu_pos).mpr (hB b hb).2.1.le))
    · -- `runMode` at `rem + 1`
      intro l items hIt hIt_S hIt_stat hIt_jS hIt_jStat
      have hIt_nn : ∀ p ∈ items.map (fun it => (it.1, it.2.1)), 0 ≤ p.1 := by
        intro p hp; rw [List.mem_map] at hp; obtain ⟨it, hit, rfl⟩ := hp; exact (hIt it hit).1
      have hmass_S : parcelMass (activeParcels H t b_target j (items.map fun it => (it.1, it.2.1))) ≤ S :=
        (parcelMass_activeParcels_le H t b_target j hIt_nn).trans
          (by rw [parcelMass, List.map_map]; exact hIt_S)
      refine ⟨hmass_S, fun hl => ?_⟩
      let actIt := items.filter fun it => decide (isActiveParcel H t b_target j (it.1, it.2.1))
      have hactIt_mem : ∀ it ∈ actIt, it ∈ items := fun it hit => List.mem_of_mem_filter hit
      have hactIt_map : actIt.map (fun it => (it.1, it.2.1)) =
          activeParcels H t b_target j (items.map fun it => (it.1, it.2.1)) := hact_filter j items
      let splits : List (List (ℝ × ℝ)) := actIt.map fun it => [(it.1, it.2.2)]
      have hval : List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts)
          (activeParcels H t b_target j (items.map fun it => (it.1, it.2.1))) splits := by
        rw [← hactIt_map]
        dsimp only [splits]
        have hval_aux : ∀ L : List (ℝ × ℝ × ℝ), (∀ it ∈ L, it ∈ items) →
            List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts) (L.map fun it => (it.1, it.2.1))
              (L.map fun it => [(it.1, it.2.2)]) := by
          intro L hL_mem
          induction L with
          | nil => exact .nil
          | cons it rest ih' =>
            obtain ⟨hw0, hu⟩ := hIt it (hL_mem it List.mem_cons_self)
            have hu01 : 0 ≤ it.2.2 ∧ it.2.2 ≤ 1 := by
              rcases hu with hz | ⟨hqu, hu1, _⟩
              · rw [hz]; exact ⟨le_rfl, zero_le_one⟩
              · exact ⟨(lt_trans hq_pos hqu).le, hu1⟩
            refine .cons ⟨?_, by simp⟩ (ih' fun x hx => hL_mem x (List.mem_cons_of_mem it hx))
            intro wp hwp
            simp only [List.mem_singleton] at hwp
            rw [hwp]; exact ⟨hw0, hu01.1, hu01.2⟩
        exact hval_aux actIt hactIt_mem
      refine ⟨splits, hval, ?_, ?_⟩
      · -- Ordinary child stays in `runMode` at `(rem, l)`
        let nextIt : List (ℝ × ℝ × ℝ) := actIt.map fun it => (it.1, it.2.1 + it.2.2 / (H : ℝ), it.2.2)
        have hord_eq : ordStepParcels H (activeParcels H t b_target j (items.map fun it => (it.1, it.2.1))) splits =
            nextIt.map fun it => (it.1, it.2.1) := by
          rw [← hactIt_map]
          dsimp only [nextIt, splits, ordStepParcels]
          clear hval hactIt_map hactIt_mem hIt_S hIt_stat hIt_jS hIt_jStat hIt_nn hmass_S
          induction actIt with
          | nil => simp
          | cons it rest ih' =>
            simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.map_nil,
              List.cons_append, List.nil_append]
            rw [ih']
        rw [hord_eq]
        refine ih_run l nextIt ?_ ?_ ?_ ?_ ?_
        · intro it hit
          dsimp only [nextIt] at hit
          rw [List.mem_map] at hit
          obtain ⟨it₀, hit₀, rfl⟩ := hit
          obtain ⟨hw0, hu⟩ := hIt it₀ (hactIt_mem it₀ hit₀)
          refine ⟨hw0, ?_⟩
          rcases hu with hz | ⟨hqu, hu1, hprog⟩
          · exact Or.inl hz
          · refine Or.inr ⟨hqu, hu1, fun hl' => ?_⟩
            have hp := hprog hl'
            have hrew : it₀.2.1 + it₀.2.2 / (H : ℝ) + ((rem : ℝ) / (H : ℝ)) * it₀.2.2 =
                it₀.2.1 + (((rem + 1 : ℕ) : ℝ) / (H : ℝ)) * it₀.2.2 := by push_cast; ring
            linarith
        · have heq : (nextIt.map fun it => it.1).sum = (actIt.map fun it => it.1).sum := by
            dsimp only [nextIt]; rw [List.map_map]; rfl
          rw [heq]
          exact (hfilter_sum_le items _ (fun it => it.1) (fun it hit => (hIt it hit).1)).trans hIt_S
        · have heq : (nextIt.map fun it => if it.2.2 = 0 then it.1 else 0).sum =
              (actIt.map fun it => if it.2.2 = 0 then it.1 else 0).sum := by
            dsimp only [nextIt]; rw [List.map_map]; rfl
          rw [heq]
          refine (hfilter_sum_le items _ (fun it => if it.2.2 = 0 then it.1 else 0) fun it hit => ?_).trans hIt_stat
          split_ifs <;> [exact (hIt it hit).1; exact le_rfl]
        · have heq : (nextIt.map fun it => κ * it.2.2 * it.1).sum =
              (actIt.map fun it => κ * it.2.2 * it.1).sum := by
            dsimp only [nextIt]; rw [List.map_map]; rfl
          rw [heq]
          refine (hfilter_sum_le items _ (fun it => κ * it.2.2 * it.1) fun it hit => ?_).trans hIt_jS
          obtain ⟨hw0, hu⟩ := hIt it hit
          have hu0 : 0 ≤ it.2.2 := by rcases hu with hz | ⟨hqu, _, _⟩; rw [hz]; exact (lt_trans hq_pos hqu).le
          exact mul_nonneg (mul_nonneg hκ_pos.le hu0) hw0
        · have heq : (nextIt.map fun it => if it.2.2 = 0 then 0 else (κ * it.2.2 * it.1) * (1 - (1 / κ) / it.2.2)).sum =
              (actIt.map fun it => if it.2.2 = 0 then 0 else (κ * it.2.2 * it.1) * (1 - (1 / κ) / it.2.2)).sum := by
            dsimp only [nextIt]; rw [List.map_map]; rfl
          rw [heq]
          refine (hfilter_sum_le items _
            (fun it => if it.2.2 = 0 then 0 else (κ * it.2.2 * it.1) * (1 - (1 / κ) / it.2.2)) fun it hit => ?_).trans hIt_jStat
          split_ifs with hz
          · exact le_rfl
          · obtain ⟨hw0, hu⟩ := hIt it hit
            rcases hu with hz' | ⟨hqu, _, _⟩
            · exact (hz hz').elim
            · have hu_pos : 0 < it.2.2 := lt_trans hq_pos hqu
              exact mul_nonneg (mul_nonneg (mul_nonneg hκ_pos.le hu_pos.le) hw0)
                (sub_nonneg.mpr ((div_le_one hu_pos).mpr hqu.le))
      · -- Jump child drops stationary (`u = 0`) via `ListDom.zero` and enters `restartMode` at `(rem, l + 1)`
        let jumpB : List (ℝ × ℝ × ℝ) :=
          (actIt.filter fun it => decide (it.2.2 ≠ 0)).map fun it => (κ * it.2.2 * it.1, it.2.1, it.2.2)
        have hjump_eq : jumpStepParcels κ (activeParcels H t b_target j (items.map fun it => (it.1, it.2.1))) splits =
            actIt.map fun it => (κ * it.2.2 * it.1, it.2.1) := by
          rw [← hactIt_map]
          dsimp only [splits, jumpStepParcels]
          clear hval hactIt_map hactIt_mem hIt_S hIt_stat hIt_jS hIt_jStat hIt_nn hmass_S
          induction actIt with
          | nil => simp
          | cons it rest ih' =>
            simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.map_nil,
              List.cons_append, List.nil_append]
            rw [ih']
        rw [hjump_eq]
        have hdom_j : ListDom (actIt.map fun it => (κ * it.2.2 * it.1, it.2.1))
            (jumpB.map fun b => (b.1, b.2.1)) := by
          have hrhs : jumpB.map (fun b => (b.1, b.2.1)) =
              (actIt.filter fun it => decide (it.2.2 ≠ 0)).map (fun it => (κ * it.2.2 * it.1, it.2.1)) := by
            dsimp only [jumpB]; rw [List.map_map]; rfl
          rw [hrhs]
          refine hListDom_dropZeros actIt (fun it => (κ * it.2.2 * it.1, it.2.1)) ?_ ?_
          · intro it hit
            obtain ⟨hw0, hu⟩ := hIt it (hactIt_mem it hit)
            have hu0 : 0 ≤ it.2.2 := by rcases hu with hz | ⟨hqu, _, _⟩; rw [hz]; exact (lt_trans hq_pos hqu).le
            exact mul_nonneg (mul_nonneg hκ_pos.le hu0) hw0
          · intro it _ hz; simp [hz]
        refine RealTreeOK_mono (t₁ := t) (b₁ := b_target) hκ_pos.le le_rfl (fun _ _ => le_rfl)
          (fun _ _ _ _ hx ha => by unfold isActiveParcel at *; linarith)
          (Nat.le_of_succ_le hrem) hdom_j ?_
        refine ih_restart (l + 1) jumpB ?_ ?_ ?_
        · intro b hb
          dsimp only [jumpB] at hb
          rw [List.mem_map] at hb
          obtain ⟨it, hit_f, rfl⟩ := hb
          rw [List.mem_filter, decide_eq_true_eq] at hit_f
          obtain ⟨hit_act, hne0⟩ := hit_f
          obtain ⟨hw0, hu⟩ := hIt it (hactIt_mem it hit_act)
          rcases hu with hz | ⟨hqu, hu1, hprog⟩
          · exact (hne0 hz).elim
          · have hu_pos : 0 < it.2.2 := lt_trans hq_pos hqu
            refine ⟨mul_nonneg (mul_nonneg hκ_pos.le hu_pos.le) hw0, hqu, hu1, fun hl1 => ?_⟩
            have hp := hprog (Nat.lt_of_succ_lt hl1)
            have hsub : J - 1 - l = (J - 1 - (l + 1)) + 1 := by omega
            rw [hsub] at hp
            have hrew : ((rem : ℝ) / (H : ℝ)) * it.2.2 - ((J - 1 - (l + 1) : ℕ) : ℝ) / (H : ℝ) -
                ((((rem + 1 : ℕ) : ℝ) / (H : ℝ)) * it.2.2 - (((J - 1 - (l + 1) + 1 : ℕ) : ℝ) / (H : ℝ))) =
                (1 - it.2.2) / (H : ℝ) := by push_cast; ring
            have hnn : 0 ≤ (1 - it.2.2) / (H : ℝ) := div_nonneg (sub_nonneg.mpr hu1) hHpos.le
            linarith
        · have h1 : (jumpB.map fun b => b.1).sum =
              ((actIt.filter fun it => decide (it.2.2 ≠ 0)).map fun it => κ * it.2.2 * it.1).sum := by
            dsimp only [jumpB]; rw [List.map_map]; rfl
          rw [h1]
          have hnn_all : ∀ it ∈ items, 0 ≤ κ * it.2.2 * it.1 := fun it hit => by
            obtain ⟨hw0, hu⟩ := hIt it hit
            have hu0 : 0 ≤ it.2.2 := by rcases hu with hz | ⟨hqu, _, _⟩; rw [hz]; exact (lt_trans hq_pos hqu).le
            exact mul_nonneg (mul_nonneg hκ_pos.le hu0) hw0
          exact (hfilter_sum_le actIt _ _ fun it hit => hnn_all it (hactIt_mem it hit)).trans
            ((hfilter_sum_le items _ _ hnn_all).trans hIt_jS)
        · have h1 : (jumpB.map fun b => b.1 * (1 - (1 / κ) / b.2.2)).sum =
              ((actIt.filter fun it => decide (it.2.2 ≠ 0)).map fun it =>
                if it.2.2 = 0 then 0 else (κ * it.2.2 * it.1) * (1 - (1 / κ) / it.2.2)).sum := by
            dsimp only [jumpB]; rw [List.map_map]
            congr 1; refine List.map_congr_left fun it hit => ?_
            rw [List.mem_filter, decide_eq_true_eq] at hit
            simp [hit.2]
          rw [h1]
          have hnn_all : ∀ it ∈ items, 0 ≤ if it.2.2 = 0 then 0 else (κ * it.2.2 * it.1) * (1 - (1 / κ) / it.2.2) := by
            intro it hit
            split_ifs with hz
            · exact le_rfl
            · obtain ⟨hw0, hu⟩ := hIt it hit
              rcases hu with hz' | ⟨hqu, _, _⟩
              · exact (hz hz').elim
              · have hu_pos : 0 < it.2.2 := lt_trans hq_pos hqu
                exact mul_nonneg (mul_nonneg (mul_nonneg hκ_pos.le hu_pos.le) hw0)
                  (sub_nonneg.mpr ((div_le_one hu_pos).mpr hqu.le))
          exact (hfilter_sum_le actIt _ _ fun it hit => hnn_all it (hactIt_mem it hit)).trans
            ((hfilter_sum_le items _ _ hnn_all).trans hIt_jStat)

/-- **`DX` §1 Restart Feasibility** (`restartMode` projection of `realTreeOK_restart_mutual`). -/
private lemma realTreeOK_restart_feasible
    {κ a_plus t b_target S : ℝ} {H J rem l : ℕ}
    (hκ : 1 < κ) (hH : 0 < H) (ha0 : 0 ≤ a_plus) (hS0 : 0 ≤ S) (hrem : rem ≤ H)
    (B : List (ℝ × ℝ × ℝ))
    (hB : ∀ b ∈ B, 0 ≤ b.1 ∧ 1 / κ < b.2.2 ∧ b.2.2 ≤ 1 ∧
      (l < J → b_target ≤ b.2.1 + ((rem : ℝ) / (H : ℝ)) * b.2.2 - ((J - 1 - l : ℕ) : ℝ) / (H : ℝ)))
    (hB_S : (B.map fun b => b.1).sum ≤ S)
    (hB_stat : (B.map fun b => b.1 * (1 - (1 / κ) / b.2.2)).sum ≤ a_plus) :
    RealTreeOK κ a_plus t b_target H J (fun _ => S) rem l (B.map fun b => (b.1, b.2.1)) :=
  (realTreeOK_restart_mutual hκ hH ha0 hS0 rem hrem).1 l B hB hB_S hB_stat

/-- Explicit polynomial `z(s) = (K / 6) * ∫_s^1 (d v (1 - v))^2 dv`. -/
private noncomputable def gainZ (K d s : ℝ) : ℝ :=
  (K * d ^ 2 / 6) * (1 / 30 - s ^ 3 / 3 + s ^ 4 / 2 - s ^ 5 / 5)

/-- Explicit polynomial `w(s) = (1 + s + s^2) * z(s)`. -/
private noncomputable def gainW (K d s : ℝ) : ℝ :=
  (1 + s + s ^ 2) * gainZ K d s

/-- Explicit derivative `w'(s)`. -/
private noncomputable def gainW' (K d s : ℝ) : ℝ :=
  (1 + 2 * s) * gainZ K d s - (1 + s + s ^ 2) * (K * (d * s * (1 - s)) ^ 2 / 6)

private lemma hasDerivAt_gainZ (K d s : ℝ) :
    HasDerivAt (gainZ K d) (-(K * (d * s * (1 - s)) ^ 2 / 6)) s := by
  have hpoly : HasDerivAt (fun x : ℝ => 1 / 30 - x ^ 3 / 3 + x ^ 4 / 2 - x ^ 5 / 5)
      (-(s ^ 2) + 2 * s ^ 3 - s ^ 4) s := by
    have h1 : HasDerivAt (fun _ : ℝ => (1 / 30 : ℝ)) 0 s := hasDerivAt_const s _
    have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (3 * s ^ 2 / 3) s :=
      ((hasDerivAt_pow 3 s).div_const 3)
    have h3 : HasDerivAt (fun x : ℝ => x ^ 4 / 2) (4 * s ^ 3 / 2) s :=
      ((hasDerivAt_pow 4 s).div_const 2)
    have h4 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (5 * s ^ 4 / 5) s :=
      ((hasDerivAt_pow 5 s).div_const 5)
    convert (((h1.sub h2).add h3).sub h4) using 1
    ring
  unfold gainZ
  convert hpoly.const_mul (K * d ^ 2 / 6) using 1
  ring

private lemma hasDerivAt_gainW (K d s : ℝ) :
    HasDerivAt (gainW K d) (gainW' K d s) s := by
  have hq : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2) (1 + 2 * s) s := by
    have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const s _
    have h2 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s ^ 1) s := hasDerivAt_pow 2 s
    convert ((h1.add h2).add h3) using 1
    ring
  unfold gainW gainW'
  convert hq.mul (hasDerivAt_gainZ K d s) using 1
  ring

private lemma gainZ_bounds {K d s : ℝ} (hK : 0 ≤ K) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ gainZ K d s ∧ gainZ K d s ≤ K * (d / 4) ^ 2 / 6 := by
  unfold gainZ
  have hfac : 1 / 30 - s ^ 3 / 3 + s ^ 4 / 2 - s ^ 5 / 5 =
      (1 - s) ^ 3 * (1 + 3 * s + 6 * s ^ 2) / 30 := by ring
  have hnn : 0 ≤ 1 / 30 - s ^ 3 / 3 + s ^ 4 / 2 - s ^ 5 / 5 := by
    rw [hfac]
    have h1 : 0 ≤ (1 - s) ^ 3 := pow_nonneg (sub_nonneg.mpr hs1) 3
    have h2 : 0 ≤ 1 + 3 * s + 6 * s ^ 2 := by nlinarith
    positivity
  have hle30 : 1 / 30 - s ^ 3 / 3 + s ^ 4 / 2 - s ^ 5 / 5 ≤ 1 / 30 := by
    have hsub : s ^ 3 / 3 - s ^ 4 / 2 + s ^ 5 / 5 =
        s ^ 3 * (6 * (s - 5 / 4) ^ 2 + 5 / 8) / 30 := by ring
    have h3 : 0 ≤ s ^ 3 * (6 * (s - 5 / 4) ^ 2 + 5 / 8) / 30 := by
      have : 0 ≤ s ^ 3 := pow_nonneg hs0 3
      have : 0 ≤ 6 * (s - 5 / 4) ^ 2 + 5 / 8 := by positivity
      positivity
    linarith
  constructor
  · exact mul_nonneg (by positivity) hnn
  · calc (K * d ^ 2 / 6) * (1 / 30 - s ^ 3 / 3 + s ^ 4 / 2 - s ^ 5 / 5)
        ≤ (K * d ^ 2 / 6) * (1 / 30) := mul_le_mul_of_nonneg_left hle30 (by positivity)
      _ ≤ K * (d / 4) ^ 2 / 6 := by
          have : K * (d / 4) ^ 2 / 6 - (K * d ^ 2 / 6) * (1 / 30) = (7 / 1440) * (K * d ^ 2) := by ring
          have hnn2 : 0 ≤ (7 / 1440 : ℝ) * (K * d ^ 2) := by positivity
          linarith

private lemma gainW_bounds {K d s : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ gainW K d s ∧ gainW K d s ≤ K * (d / 4) ^ 2 / 2 ∧
    |gainW' K d s| ≤ K * (d / 4) ^ 2 / 2 ∧
    gainW K d s - K * (d * s * (1 - s)) ^ 2 / 2 ≤ gainW' K d s := by
  obtain ⟨hz0, hz_le⟩ := gainZ_bounds (d := d) hK hs0 hs1
  have hr_le : d * s * (1 - s) ≤ d / 4 := by
    have h1 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    nlinarith
  have hr_nn : 0 ≤ d * s * (1 - s) := mul_nonneg (mul_nonneg hd hs0) (sub_nonneg.mpr hs1)
  have hr_sq : (d * s * (1 - s)) ^ 2 ≤ (d / 4) ^ 2 := by nlinarith
  have h1s_nn : 0 ≤ 1 + s + s ^ 2 := by nlinarith
  have h1s_le3 : 1 + s + s ^ 2 ≤ 3 := (RateChecks.Endpoint.forward_curve hs0 hs1).1
  have h12s_nn : 0 ≤ 1 + 2 * s := by linarith
  have h12s_le3 : 1 + 2 * s ≤ 3 := by linarith
  refine ⟨mul_nonneg h1s_nn hz0, ?_, ?_, ?_⟩
  · unfold gainW
    have h1 : (1 + s + s ^ 2) * gainZ K d s ≤ 3 * (K * (d / 4) ^ 2 / 6) :=
      mul_le_mul h1s_le3 hz_le hz0 (by norm_num)
    linarith
  · rw [abs_le]
    unfold gainW'
    have hterm1_nn : 0 ≤ (1 + 2 * s) * gainZ K d s := mul_nonneg h12s_nn hz0
    have hterm1_le : (1 + 2 * s) * gainZ K d s ≤ K * (d / 4) ^ 2 / 2 := by
      have h1 : (1 + 2 * s) * gainZ K d s ≤ 3 * (K * (d / 4) ^ 2 / 6) :=
        mul_le_mul h12s_le3 hz_le hz0 (by norm_num)
      linarith
    have hterm2_nn : 0 ≤ (1 + s + s ^ 2) * (K * (d * s * (1 - s)) ^ 2 / 6) := by positivity
    have hterm2_le : (1 + s + s ^ 2) * (K * (d * s * (1 - s)) ^ 2 / 6) ≤ K * (d / 4) ^ 2 / 2 := by
      have h1 : K * (d * s * (1 - s)) ^ 2 / 6 ≤ K * (d / 4) ^ 2 / 6 := by
        have := mul_le_mul_of_nonneg_left hr_sq hK; linarith
      have h2 : (1 + s + s ^ 2) * (K * (d * s * (1 - s)) ^ 2 / 6) ≤ 3 * (K * (d / 4) ^ 2 / 6) :=
        mul_le_mul h1s_le3 h1 (by positivity) (by norm_num)
      linarith
    constructor <;> linarith
  · exact RateChecks.Endpoint.polynomial_budget hs0 hs1 hz0 hK rfl (by unfold gainW'; ring)

/-- Implicit `C¹` midpoint curve `m(s)` solving `(F(m(s) + r(s)) + F(m(s) - r(s))) / 2 = F(b₀) + w(s)`. -/
private lemma exists_mFn_curve
    {κ a d K Δ : ℝ}
    (hκ : 2 < κ) (ha0 : 0 < a) (ha_lt : a < 1 - 1 / κ)
    (hd0 : 0 < d) (hK0 : 0 < K) (hΔ0 : 0 < Δ)
    (hd_le : d ≤ a * (1 / κ) / 2)
    (hlo_gt_q : 1 / κ < (1 / κ) / (1 - a) - 2 * (d / 4))
    (hphi_lb : a / 2 ≤ 1 - (1 / κ) / ((1 / κ) / (1 - a) - 2 * (d / 4)))
    (hKR_a : K * (d / 4) ^ 2 / a ≤ d / 12)
    (hgain : (a + Δ / (1 / κ)) * Δ < K * d ^ 2 / 180) :
    let q : ℝ := 1 / κ
    let b₀ : ℝ := q / (1 - a)
    let R : ℝ := d / 4
    let rFn : ℝ → ℝ := fun s => d * s * (1 - s)
    let r'Fn : ℝ → ℝ := fun s => d * (1 - 2 * s)
    ∃ mFn m'Fn : ℝ → ℝ,
      mFn 1 = b₀ ∧ b₀ + Δ < mFn 0 ∧
      ContinuousOn mFn (Set.Icc 0 1) ∧ ContinuousOn m'Fn (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt mFn (m'Fn s) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        mFn s ∈ Set.Icc (b₀ - R) (b₀ + 2 * R) ∧
        (RateChecks.Endpoint.workCost q (mFn s + rFn s) +
          RateChecks.Endpoint.workCost q (mFn s - rFn s)) / 2 =
          RateChecks.Endpoint.workCost q b₀ + gainW K d s ∧
        |m'Fn s| ≤ d / 3 ∧
        ((m'Fn s + r'Fn s) * (1 - q / (mFn s + rFn s)) +
          (m'Fn s - r'Fn s) * (1 - q / (mFn s - rFn s))) / 2 = gainW' K d s) := by
  let q : ℝ := 1 / κ
  let g : ℝ := 1 - a
  let b₀ : ℝ := q / g
  let R : ℝ := d / 4
  have hκ_pos : 0 < κ := by linarith
  have hq_pos : 0 < q := div_pos one_pos hκ_pos
  have hg_pos : 0 < g := by dsimp only [g]; linarith
  have hlo_gt_q' : q < b₀ - 2 * R := hlo_gt_q
  have hKR_a' : K * R ^ 2 / a ≤ d / 12 := hKR_a
  have ha_eq : a = 1 - q / b₀ := by
    dsimp only [b₀, g]
    have hg' : 1 - a ≠ 0 := hg_pos.ne'
    field_simp [hq_pos.ne', hg']
    ring
  have hb₀_gt_q : q < b₀ := by
    dsimp only [b₀, g]
    rw [lt_div_iff₀ hg_pos]
    nlinarith
  have hb₀_pos : 0 < b₀ := lt_trans hq_pos hb₀_gt_q
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hKR_lt_aR : K * R ^ 2 / 2 < a * R := by
    have h1 : K * R ^ 2 ≤ d / 12 * a := (div_le_iff₀ ha0).mp hKR_a'
    have had : 0 < a * d := mul_pos ha0 hd0
    dsimp only [R] at h1 ⊢
    linarith only [h1, had]
  -- Auxiliary function `F(u) = workCost q u` and `φ(u) = 1 - q / u`.
  let F : ℝ → ℝ := RateChecks.Endpoint.workCost q
  let φ : ℝ → ℝ := fun u => 1 - q / u
  have hF_deriv : ∀ {u : ℝ}, 0 < u → HasDerivAt F (φ u) u := by
    intro u hu
    unfold F RateChecks.Endpoint.workCost φ
    have hlog := (Real.hasDerivAt_log hu.ne').const_mul q
    convert (hasDerivAt_id' u).sub hlog using 1
    rw [div_eq_mul_inv]
  have hφ_ge : ∀ {u : ℝ}, b₀ - 2 * R ≤ u → a / 2 ≤ φ u := by
    intro u hu
    have hlo_pos : 0 < b₀ - 2 * R := lt_trans hq_pos hlo_gt_q'
    have hu_pos : 0 < u := lt_of_lt_of_le hlo_pos hu
    have hdiv : q / u ≤ q / (b₀ - 2 * R) := div_le_div_of_nonneg_left hq_pos.le hlo_pos hu
    dsimp only [φ, b₀, g, R, q] at *
    linarith
  have hφ_diff : ∀ {u₁ u₂ : ℝ}, b₀ - 2 * R ≤ u₁ → b₀ - 2 * R ≤ u₂ → |u₁ - u₂| ≤ 2 * R →
      |φ u₁ - φ u₂| ≤ a / 4 := by
    intro u₁ u₂ h1 h2 hdiff
    have hu1 : q < u₁ := lt_of_lt_of_le hlo_gt_q' h1
    have hu2 : q < u₂ := lt_of_lt_of_le hlo_gt_q' h2
    have hu1_pos : 0 < u₁ := lt_trans hq_pos hu1
    have hu2_pos : 0 < u₂ := lt_trans hq_pos hu2
    have heq : φ u₁ - φ u₂ = q * (u₁ - u₂) / (u₁ * u₂) := by
      dsimp only [φ]; field_simp [hu1_pos.ne', hu2_pos.ne']; ring
    rw [heq, abs_div, abs_mul, abs_of_pos hq_pos, abs_of_pos (mul_pos hu1_pos hu2_pos)]
    have hden : q * q ≤ u₁ * u₂ := by nlinarith
    have hnum : q * |u₁ - u₂| ≤ q * (2 * R) := mul_le_mul_of_nonneg_left hdiff hq_pos.le
    calc q * |u₁ - u₂| / (u₁ * u₂)
        ≤ q * (2 * R) / (q * q) := div_le_div₀ (by positivity) hnum (mul_pos hq_pos hq_pos) hden
      _ = 2 * R / q := by field_simp [hq_pos.ne']
      _ ≤ a / 4 := by
          rw [div_le_iff₀ hq_pos]
          dsimp only [R, q] at hd_le ⊢
          linarith
  let rFn : ℝ → ℝ := fun s => d * s * (1 - s)
  let r'Fn : ℝ → ℝ := fun s => d * (1 - 2 * s)
  have hr_deriv : ∀ s : ℝ, HasDerivAt rFn (r'Fn s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => d * x) d s := by
      convert (hasDerivAt_id' s).const_mul d using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s) using 1; ring
    unfold rFn r'Fn
    convert h1.mul h2 using 1
    ring
  have hr_bounds : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ rFn s ∧ rFn s ≤ R ∧ |r'Fn s| ≤ d := by
    intro s ⟨hs0, hs1⟩
    refine ⟨mul_nonneg (mul_nonneg hd0.le hs0) (sub_nonneg.mpr hs1), ?_, ?_⟩
    · have h1 : s * (1 - s) ≤ 1 / 4 := by nlinarith only [sq_nonneg (s - 1 / 2)]
      dsimp only [rFn, R]; nlinarith only [hd0, h1]
    · rw [abs_le]; dsimp only [r'Fn]; constructor <;> nlinarith only [hd0, hs0, hs1]
  -- Two-point average `G(r, m) = (F(m + r) + F(m - r)) / 2`.
  let G : ℝ → ℝ → ℝ := fun rVal m => (F (m + rVal) + F (m - rVal)) / 2
  let Gm : ℝ → ℝ → ℝ := fun rVal m => (φ (m + rVal) + φ (m - rVal)) / 2
  let Gr : ℝ → ℝ → ℝ := fun rVal m => (φ (m + rVal) - φ (m - rVal)) / 2
  have hG_deriv_m : ∀ {rVal m : ℝ}, 0 ≤ rVal → rVal ≤ R → m ∈ Set.Icc (b₀ - R) (b₀ + 2 * R) →
      HasDerivAt (G rVal) (Gm rVal m) m := by
    intro rVal m hr0 hrR ⟨hm1, hm2⟩
    have hp : 0 < m + rVal := lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (by linarith only [hm1, hr0, hR_pos]))
    have hn : 0 < m - rVal := lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (by linarith only [hm1, hrR]))
    have h1 : HasDerivAt (fun x => F (x + rVal)) (φ (m + rVal)) m := by
      have hc := (hF_deriv (by linarith only [hp])).comp m ((hasDerivAt_id' m).add_const rVal)
      convert hc using 1
      · ext x; simp [add_comm]
      · rw [add_comm]; ring
    have h2 : HasDerivAt (fun x => F (x - rVal)) (φ (m - rVal)) m := by
      have hc := (hF_deriv (by linarith only [hn])).comp m ((hasDerivAt_id' m).sub_const rVal)
      convert hc using 1
      · ext x; simp [sub_eq_neg_add, add_comm]
      · rw [sub_eq_neg_add, add_comm]; ring
    unfold G Gm
    exact (h1.add h2).div_const 2
  have hGm_ge : ∀ {rVal m : ℝ}, 0 ≤ rVal → rVal ≤ R → m ∈ Set.Icc (b₀ - R) (b₀ + 2 * R) →
      a / 2 ≤ Gm rVal m := by
    intro rVal m hr0 hrR ⟨hm1, _⟩
    have h1 := hφ_ge (u := m + rVal) (by linarith only [hm1, hr0, hR_pos])
    have h2 := hφ_ge (u := m - rVal) (by linarith only [hm1, hrR])
    dsimp only [Gm]; linarith only [h1, h2]
  have hGr_abs : ∀ {rVal m : ℝ}, 0 ≤ rVal → rVal ≤ R → m ∈ Set.Icc (b₀ - R) (b₀ + 2 * R) →
      |Gr rVal m| ≤ a / 8 := by
    intro rVal m hr0 hrR ⟨hm1, _⟩
    have hdiff : |(m + rVal) - (m - rVal)| ≤ 2 * R := by
      rw [show (m + rVal) - (m - rVal) = 2 * rVal by ring, abs_of_nonneg (by linarith only [hr0])]
      linarith only [hrR]
    have h1 := hφ_diff (u₁ := m + rVal) (u₂ := m - rVal) (by linarith only [hm1, hr0, hR_pos]) (by linarith only [hm1, hrR]) hdiff
    dsimp only [Gr]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1]
  -- Existence and uniqueness of `m(s) ∈ [b₀ - R, b₀ + 2 R]` solving `G (rFn s) m = F b₀ + gainW K d s`.
  have hG_strictMono : ∀ {rVal : ℝ}, 0 ≤ rVal → rVal ≤ R →
      StrictMonoOn (G rVal) (Set.Icc (b₀ - R) (b₀ + 2 * R)) := by
    intro rVal hr0 hrR m₁ hm₁ m₂ hm₂ hlt
    have hcont : ContinuousOn (G rVal) (Set.Icc m₁ m₂) := fun x hx =>
      (hG_deriv_m hr0 hrR ⟨hm₁.1.trans hx.1, hx.2.trans hm₂.2⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (G rVal) (Gm rVal) hlt hcont
      (fun x hx => hG_deriv_m hr0 hrR ⟨hm₁.1.trans hx.1.le, hx.2.le.trans hm₂.2⟩)
    have hpos_d : 0 < Gm rVal ξ := lt_of_lt_of_le (by positivity)
      (hGm_ge hr0 hrR ⟨hm₁.1.trans hξ.1.le, hξ.2.le.trans hm₂.2⟩)
    have hdiff : 0 < m₂ - m₁ := sub_pos.mpr hlt
    have hval : (G rVal m₂ - G rVal m₁) / (m₂ - m₁) > 0 := by linarith only [hpos_d, hslope]
    have hnum : 0 < G rVal m₂ - G rVal m₁ := (div_pos_iff_of_pos_right hdiff).mp hval
    linarith only [hnum]
  have hex_m : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ m ∈ Set.Icc (b₀ - R) (b₀ + 2 * R), G (rFn s) m = F b₀ + gainW K d s := by
    intro s hs
    obtain ⟨hr0, hrR, _⟩ := hr_bounds hs
    obtain ⟨hw0, hw_le, _, _⟩ := gainW_bounds hK0.le hd0.le hs.1 hs.2
    have hw_le' : gainW K d s ≤ K * R ^ 2 / 2 := hw_le
    have hcont : ContinuousOn (G (rFn s)) (Set.Icc (b₀ - R) (b₀ + 2 * R)) := fun m hm =>
      (hG_deriv_m hr0 hrR hm).continuousAt.continuousWithinAt
    have hlo : G (rFn s) (b₀ - R) ≤ F b₀ + gainW K d s := by
      -- Both `b₀ - R + rFn s ≤ b₀` and `b₀ - R - rFn s ≤ b₀`, and `F` is increasing on `[b₀ - 2R, b₀]`.
      have hF_le : ∀ {u : ℝ}, b₀ - 2 * R ≤ u → u ≤ b₀ → F u ≤ F b₀ := by
        intro u hu1 hu2
        rcases eq_or_lt_of_le hu2 with rfl | hlt
        · exact le_rfl
        · have hc : ContinuousOn F (Set.Icc u b₀) := fun x hx =>
            (hF_deriv (lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (hu1.trans hx.1)))).continuousAt.continuousWithinAt
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F φ hlt hc
            (fun x hx => hF_deriv (lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (hu1.trans hx.1.le))))
          have hφp : 0 < φ ξ := lt_of_lt_of_le (by positivity) (hφ_ge (hu1.trans hξ.1.le))
          have hdiff : 0 < b₀ - u := sub_pos.mpr hlt
          have hnum : 0 < F b₀ - F u := (div_pos_iff_of_pos_right hdiff).mp (by linarith only [hφp, hslope])
          linarith only [hnum]
      have h1 := hF_le (u := b₀ - R + rFn s) (by linarith only [hr0, hR_pos]) (by linarith only [hrR])
      have h2 := hF_le (u := b₀ - R - rFn s) (by linarith only [hrR]) (by linarith only [hr0, hR_pos])
      dsimp only [G]; linarith only [h1, h2, hw0]
    have hhi : F b₀ + gainW K d s ≤ G (rFn s) (b₀ + 2 * R) := by
      have hp : 0 < b₀ + 2 * R + rFn s := lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (by linarith only [hr0, hR_pos]))
      have hn : 0 < b₀ + 2 * R - rFn s := lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (by linarith only [hrR, hR_pos]))
      have hc1 := RateChecks.Endpoint.cost_tangent hq_pos.le hb₀_pos hp ha_eq
      have hc2 := RateChecks.Endpoint.cost_tangent hq_pos.le hb₀_pos hn ha_eq
      have haR_pos : 0 < a * R := mul_pos ha0 hR_pos
      dsimp only [G, F]; linarith only [hc1, hc2, hw_le', hKR_lt_aR, haR_pos]
    exact intermediate_value_Icc (by linarith only [hR_pos] : b₀ - R ≤ b₀ + 2 * R) hcont ⟨hlo, hhi⟩
  -- Define `mFn(s)` for all `s`, choosing the unique root on `[0, 1]`.
  let mFn : ℝ → ℝ := fun s =>
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then Classical.choose (hex_m s hs) else b₀
  have hm_spec : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      mFn s ∈ Set.Icc (b₀ - R) (b₀ + 2 * R) ∧ G (rFn s) (mFn s) = F b₀ + gainW K d s := by
    intro s hs
    dsimp only [mFn]
    simp only [hs, ↓reduceDIte]
    exact Classical.choose_spec (hex_m s hs)
  have hm_uniq : ∀ {s m : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      m ∈ Set.Icc (b₀ - R) (b₀ + 2 * R) → G (rFn s) m = F b₀ + gainW K d s → m = mFn s := by
    intro s m hs hm hGeq
    obtain ⟨hm0, hG0⟩ := hm_spec hs
    obtain ⟨hr0, hrR, _⟩ := hr_bounds hs
    have hsm := hG_strictMono hr0 hrR
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hsm hm hm0 hlt).ne (hGeq.trans hG0.symm)
    · exact (hsm hm0 hm hgt).ne (hG0.trans hGeq.symm)
  have hm_one : mFn 1 = b₀ := by
    symm
    refine hm_uniq ⟨zero_le_one, le_rfl⟩ ⟨by linarith, by linarith⟩ ?_
    have hr1 : rFn 1 = 0 := by dsimp only [rFn]; ring
    have hw1 : gainW K d 1 = 0 := by unfold gainW gainZ; ring
    rw [hr1, hw1]
    simp only [G, add_zero, sub_zero]
    ring
  have hm_zero_gt : b₀ + Δ < mFn 0 := by
    obtain ⟨hm0, hG0⟩ := hm_spec ⟨le_rfl, zero_le_one⟩
    have hr0 : rFn 0 = 0 := by dsimp only [rFn]; ring
    have hw0 : gainW K d 0 = K * d ^ 2 / 180 := by unfold gainW gainZ; ring
    rw [hr0, hw0] at hG0
    have hFeq : RateChecks.Endpoint.workCost q (mFn 0) =
        RateChecks.Endpoint.workCost q b₀ + K * d ^ 2 / 180 := by
      dsimp only [G, F] at hG0
      simp only [add_zero, sub_zero] at hG0
      linarith only [hG0]
    have hm0_gt_q : q < mFn 0 := lt_of_lt_of_le hlo_gt_q' (by linarith only [hm0.1, hR_pos])
    exact RateChecks.Endpoint.strict_improvement hq_pos hb₀_gt_q hΔ0 ha_eq hm0_gt_q hFeq hgain
  -- Explicit derivative `m'(s)`.
  let m'Fn : ℝ → ℝ := fun s =>
    (gainW' K d s - r'Fn s * Gr (rFn s) (mFn s)) / Gm (rFn s) (mFn s)
  have hm'_abs : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → |m'Fn s| ≤ d / 3 := by
    intro s hs
    obtain ⟨hm_mem, _⟩ := hm_spec hs
    obtain ⟨hr0, hrR, hr'd⟩ := hr_bounds hs
    obtain ⟨_, _, hw'le, _⟩ := gainW_bounds hK0.le hd0.le hs.1 hs.2
    have hw'le' : |gainW' K d s| ≤ K * R ^ 2 / 2 := hw'le
    have hGm_lb := hGm_ge hr0 hrR hm_mem
    have hGm_pos : 0 < Gm (rFn s) (mFn s) := lt_of_lt_of_le (by positivity) hGm_lb
    have hGr_ub := hGr_abs hr0 hrR hm_mem
    dsimp only [m'Fn]
    rw [abs_div, abs_of_pos hGm_pos, div_le_iff₀ hGm_pos]
    have htri : |gainW' K d s - r'Fn s * Gr (rFn s) (mFn s)| ≤
        |gainW' K d s| + |r'Fn s| * |Gr (rFn s) (mFn s)| := by
      calc |gainW' K d s - r'Fn s * Gr (rFn s) (mFn s)|
          ≤ |gainW' K d s| + |r'Fn s * Gr (rFn s) (mFn s)| := abs_sub _ _
        _ = |gainW' K d s| + |r'Fn s| * |Gr (rFn s) (mFn s)| := by rw [abs_mul]
    have hprod : |r'Fn s| * |Gr (rFn s) (mFn s)| ≤ d * (a / 8) :=
      mul_le_mul hr'd hGr_ub (abs_nonneg _) hd0.le
    have hnum_le : |gainW' K d s - r'Fn s * Gr (rFn s) (mFn s)| ≤ K * R ^ 2 / 2 + d * (a / 8) := by
      linarith only [htri, hw'le', hprod]
    have hKR_mul : K * R ^ 2 ≤ d / 12 * a := (div_le_iff₀ ha0).mp hKR_a'
    have h1 : K * R ^ 2 / 2 + d * (a / 8) ≤ (d / 3) * (a / 2) := by linarith only [hKR_mul]
    have h2 : (d / 3) * (a / 2) ≤ (d / 3) * Gm (rFn s) (mFn s) :=
      mul_le_mul_of_nonneg_left hGm_lb (by positivity)
    linarith only [hnum_le, h1, h2]
  -- Auxiliary chain-rule derivative of `s ↦ G (rFn s) m₀` at fixed `m₀ ∈ [b₀ - R, b₀ + 2 R]`.
  have hG_deriv_s : ∀ {s : ℝ} {m₀ : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → m₀ ∈ Set.Icc (b₀ - R) (b₀ + 2 * R) →
      HasDerivAt (fun x => G (rFn x) m₀) (r'Fn s * Gr (rFn s) m₀) s := by
    intro s m₀ hs hm₀
    obtain ⟨hr0, hrR, _⟩ := hr_bounds hs
    have hp : 0 < m₀ + rFn s := lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (by linarith only [hm₀.1, hr0, hR_pos]))
    have hn : 0 < m₀ - rFn s := lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (by linarith only [hm₀.1, hrR]))
    have h1 : HasDerivAt (fun x => F (m₀ + rFn x)) (φ (m₀ + rFn s) * r'Fn s) s := by
      convert (hF_deriv hp).comp s ((hasDerivAt_const s m₀).add (hr_deriv s)) using 1
      · ext x; rfl
      · ring
    have h2 : HasDerivAt (fun x => F (m₀ - rFn x)) (φ (m₀ - rFn s) * (-r'Fn s)) s := by
      convert (hF_deriv hn).comp s ((hasDerivAt_const s m₀).sub (hr_deriv s)) using 1
      · ext x; rfl
      · ring
    unfold G Gr
    convert (h1.add h2).div_const 2 using 1
    ring
  -- Lipschitz continuity of `mFn` on `[0, 1]`.
  have hm_lip : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 →
      |mFn s₂ - mFn s₁| ≤ (d / 3) * |s₂ - s₁| := by
    intro s₁ s₂ hs₁ hs₂
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · have := this hs₂ hs₁ (le_of_not_ge hle)
      rwa [abs_sub_comm (mFn s₁), abs_sub_comm s₁] at this
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    obtain ⟨hm₁, hG₁⟩ := hm_spec hs₁
    obtain ⟨hm₂, hG₂⟩ := hm_spec hs₂
    obtain ⟨hr₂0, hr₂R, _⟩ := hr_bounds hs₂
    -- MVT on `w` over `[s₁, s₂]`
    have hw_c : ContinuousOn (gainW K d) (Set.Icc s₁ s₂) := fun x _ =>
      (hasDerivAt_gainW K d x).continuousAt.continuousWithinAt
    obtain ⟨ξw, hξw, hdw⟩ := exists_hasDerivAt_eq_slope (gainW K d) (gainW' K d) hlt hw_c
      (fun x _ => hasDerivAt_gainW K d x)
    have hdw_abs : |gainW K d s₂ - gainW K d s₁| ≤ (K * R ^ 2 / 2) * (s₂ - s₁) := by
      have hξ_mem : ξw ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₁.1.trans hξw.1.le, hξw.2.le.trans hs₂.2⟩
      have hwb := (gainW_bounds hK0.le hd0.le hξ_mem.1 hξ_mem.2).2.2.1
      have heq : gainW K d s₂ - gainW K d s₁ = gainW' K d ξw * (s₂ - s₁) := by
        rw [hdw, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right hwb (sub_pos.mpr hlt).le
    -- MVT on `x ↦ G (rFn x) (mFn s₁)` over `[s₁, s₂]`
    have hGs_c : ContinuousOn (fun x => G (rFn x) (mFn s₁)) (Set.Icc s₁ s₂) := fun x hx =>
      (hG_deriv_s ⟨hs₁.1.trans hx.1, hx.2.trans hs₂.2⟩ hm₁).continuousAt.continuousWithinAt
    obtain ⟨ξr, hξr, hdr⟩ := exists_hasDerivAt_eq_slope (fun x => G (rFn x) (mFn s₁))
      (fun x => r'Fn x * Gr (rFn x) (mFn s₁)) hlt hGs_c
      (fun x hx => hG_deriv_s ⟨hs₁.1.trans hx.1.le, hx.2.le.trans hs₂.2⟩ hm₁)
    have hdr_abs : |G (rFn s₂) (mFn s₁) - G (rFn s₁) (mFn s₁)| ≤ (d * (a / 8)) * (s₂ - s₁) := by
      have hξ_mem : ξr ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₁.1.trans hξr.1.le, hξr.2.le.trans hs₂.2⟩
      obtain ⟨hξr0, hξrR, hξr'd⟩ := hr_bounds hξ_mem
      have hGr_b := hGr_abs hξr0 hξrR hm₁
      have heq : G (rFn s₂) (mFn s₁) - G (rFn s₁) (mFn s₁) =
          (r'Fn ξr * Gr (rFn ξr) (mFn s₁)) * (s₂ - s₁) := by
        rw [hdr, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      rw [heq, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hξr'd hGr_b (abs_nonneg _) hd0.le) (sub_pos.mpr hlt).le
    -- MVT on `m ↦ G (rFn s₂) m` between `mFn s₁` and `mFn s₂`
    have hGm_lb : (a / 2) * |mFn s₂ - mFn s₁| ≤ |G (rFn s₂) (mFn s₂) - G (rFn s₂) (mFn s₁)| := by
      rcases lt_trichotomy (mFn s₁) (mFn s₂) with hmlt | hmeq | hmgt
      · have hmc : ContinuousOn (G (rFn s₂)) (Set.Icc (mFn s₁) (mFn s₂)) := fun x hx =>
          (hG_deriv_m hr₂0 hr₂R ⟨hm₁.1.trans hx.1, hx.2.trans hm₂.2⟩).continuousAt.continuousWithinAt
        obtain ⟨ξm, hξm, hdm⟩ := exists_hasDerivAt_eq_slope (G (rFn s₂)) (Gm (rFn s₂)) hmlt hmc
          (fun x hx => hG_deriv_m hr₂0 hr₂R ⟨hm₁.1.trans hx.1.le, hx.2.le.trans hm₂.2⟩)
        have hgm := hGm_ge hr₂0 hr₂R ⟨hm₁.1.trans hξm.1.le, hξm.2.le.trans hm₂.2⟩
        have heq : G (rFn s₂) (mFn s₂) - G (rFn s₂) (mFn s₁) = Gm (rFn s₂) ξm * (mFn s₂ - mFn s₁) := by
          rw [hdm, div_mul_cancel₀ _ (sub_pos.mpr hmlt).ne']
        rw [heq, abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) hgm)]
        exact mul_le_mul_of_nonneg_right hgm (abs_nonneg _)
      · rw [hmeq, sub_self, abs_zero, mul_zero]; exact abs_nonneg _
      · have hmc : ContinuousOn (G (rFn s₂)) (Set.Icc (mFn s₂) (mFn s₁)) := fun x hx =>
          (hG_deriv_m hr₂0 hr₂R ⟨hm₂.1.trans hx.1, hx.2.trans hm₁.2⟩).continuousAt.continuousWithinAt
        obtain ⟨ξm, hξm, hdm⟩ := exists_hasDerivAt_eq_slope (G (rFn s₂)) (Gm (rFn s₂)) hmgt hmc
          (fun x hx => hG_deriv_m hr₂0 hr₂R ⟨hm₂.1.trans hx.1.le, hx.2.le.trans hm₁.2⟩)
        have hgm := hGm_ge hr₂0 hr₂R ⟨hm₂.1.trans hξm.1.le, hξm.2.le.trans hm₁.2⟩
        have heq : G (rFn s₂) (mFn s₁) - G (rFn s₂) (mFn s₂) = Gm (rFn s₂) ξm * (mFn s₁ - mFn s₂) := by
          rw [hdm, div_mul_cancel₀ _ (sub_pos.mpr hmgt).ne']
        rw [abs_sub_comm (G (rFn s₂) (mFn s₂)), heq, abs_mul,
          abs_of_pos (lt_of_lt_of_le (by positivity) hgm), abs_sub_comm (mFn s₁)]
        exact mul_le_mul_of_nonneg_right hgm (abs_nonneg _)
    have hdiff_id : G (rFn s₂) (mFn s₂) - G (rFn s₂) (mFn s₁) =
        (gainW K d s₂ - gainW K d s₁) - (G (rFn s₂) (mFn s₁) - G (rFn s₁) (mFn s₁)) := by
      rw [hG₂, hG₁]; ring
    have htri : |G (rFn s₂) (mFn s₂) - G (rFn s₂) (mFn s₁)| ≤
        |gainW K d s₂ - gainW K d s₁| + |G (rFn s₂) (mFn s₁) - G (rFn s₁) (mFn s₁)| := by
      rw [hdiff_id]; exact abs_sub _ _
    have hKR_mul : K * R ^ 2 ≤ d / 12 * a := (div_le_iff₀ ha0).mp hKR_a'
    rw [abs_of_pos (sub_pos.mpr hlt)]
    have hcomb : (a / 2) * |mFn s₂ - mFn s₁| ≤ (a / 2) * ((d / 3) * (s₂ - s₁)) := by
      have h0 : K * R ^ 2 / 2 + d * (a / 8) ≤ (a / 2) * (d / 3) := by linarith only [hKR_mul]
      have h1 : (K * R ^ 2 / 2 + d * (a / 8)) * (s₂ - s₁) ≤ (a / 2) * ((d / 3) * (s₂ - s₁)) := by
        have := mul_le_mul_of_nonneg_right h0 (sub_pos.mpr hlt).le
        linarith only [this]
      linarith only [hGm_lb, htri, hdw_abs, hdr_abs, h1]
    exact le_of_mul_le_mul_left hcomb (by positivity)
  have hm_cont : ContinuousOn mFn (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε / (d / 3 + 1), by positivity, fun s' hs' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hm_lip hs hs'
    have h2 : (d / 3) * |s' - s| < (d / 3 + 1) * (ε / (d / 3 + 1)) := by
      have hlt' : (d / 3) * |s' - s| ≤ (d / 3 + 1) * |s' - s| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have hlt'' : (d / 3 + 1) * |s' - s| < (d / 3 + 1) * (ε / (d / 3 + 1)) :=
        mul_lt_mul_of_pos_left hdist (by positivity)
      linarith
    have hden : d / 3 + 1 ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hden] at h2
    linarith
  -- Differentiability `HasDerivAt mFn (m'Fn s) s` for every interior `s ∈ Ioo 0 1`.
  have hm_deriv_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt mFn (m'Fn s) s := by
    intro s₀ hs₀
    have hs₀_cc : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀.1.le, hs₀.2.le⟩
    obtain ⟨hm₀, hG₀⟩ := hm_spec hs₀_cc
    obtain ⟨hr₀0, hr₀R, _⟩ := hr_bounds hs₀_cc
    have hGm₀_pos : 0 < Gm (rFn s₀) (mFn s₀) := lt_of_lt_of_le (by positivity) (hGm_ge hr₀0 hr₀R hm₀)
    -- Show `HasDerivAt` via slope limit `s → s₀` (`hasDerivAt_iff_tendsto_slope`).
    rw [hasDerivAt_iff_tendsto_slope]
    have hnum_tend : Tendsto (fun s : ℝ =>
        ((gainW K d s - gainW K d s₀) - (G (rFn s) (mFn s₀) - G (rFn s₀) (mFn s₀))) / (s - s₀))
        (𝓝[≠] s₀) (𝓝 (gainW' K d s₀ - r'Fn s₀ * Gr (rFn s₀) (mFn s₀))) := by
      have hw_t := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_gainW K d s₀))
      have hGs_t := (hasDerivAt_iff_tendsto_slope.mp (hG_deriv_s hs₀_cc hm₀))
      refine (hw_t.sub hGs_t).congr fun s => ?_
      simp [slope_def_field]; ring
    -- For `s ∈ Ioo 0 1` with `s ≠ s₀`, pick `ξ(s)` between `mFn s₀` and `mFn s` via MVT.
    have hex_xi : ∀ s : ℝ, ∃ ξ : ℝ,
        (s ∈ Set.Ioo (0 : ℝ) 1 →
          ξ ∈ Set.Icc (b₀ - R) (b₀ + 2 * R) ∧
          |ξ - mFn s₀| ≤ |mFn s - mFn s₀| ∧
          G (rFn s) (mFn s) - G (rFn s) (mFn s₀) = Gm (rFn s) ξ * (mFn s - mFn s₀)) := by
      intro s
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
      · have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
        obtain ⟨hm_s, _⟩ := hm_spec hs_cc
        obtain ⟨hrs0, hrsR, _⟩ := hr_bounds hs_cc
        rcases lt_trichotomy (mFn s₀) (mFn s) with hlt | heq | hgt
        · have hmc : ContinuousOn (G (rFn s)) (Set.Icc (mFn s₀) (mFn s)) := fun x hx =>
            (hG_deriv_m hrs0 hrsR ⟨hm₀.1.trans hx.1, hx.2.trans hm_s.2⟩).continuousAt.continuousWithinAt
          obtain ⟨ξ, hξ, hdm⟩ := exists_hasDerivAt_eq_slope (G (rFn s)) (Gm (rFn s)) hlt hmc
            (fun x hx => hG_deriv_m hrs0 hrsR ⟨hm₀.1.trans hx.1.le, hx.2.le.trans hm_s.2⟩)
          refine ⟨ξ, fun _ => ⟨⟨hm₀.1.trans hξ.1.le, hξ.2.le.trans hm_s.2⟩, ?_, ?_⟩⟩
          · rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hξ.2]
          · rw [hdm, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
        · refine ⟨mFn s₀, fun _ => ⟨hm₀, by rw [heq], by rw [heq, sub_self, sub_self, mul_zero]⟩⟩
        · have hmc : ContinuousOn (G (rFn s)) (Set.Icc (mFn s) (mFn s₀)) := fun x hx =>
            (hG_deriv_m hrs0 hrsR ⟨hm_s.1.trans hx.1, hx.2.trans hm₀.2⟩).continuousAt.continuousWithinAt
          obtain ⟨ξ, hξ, hdm⟩ := exists_hasDerivAt_eq_slope (G (rFn s)) (Gm (rFn s)) hgt hmc
            (fun x hx => hG_deriv_m hrs0 hrsR ⟨hm_s.1.trans hx.1.le, hx.2.le.trans hm₀.2⟩)
          refine ⟨ξ, fun _ => ⟨⟨hm_s.1.trans hξ.1.le, hξ.2.le.trans hm₀.2⟩, ?_, ?_⟩⟩
          · rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hgt)]; linarith [hξ.1]
          · have h1 : G (rFn s) (mFn s₀) - G (rFn s) (mFn s) = Gm (rFn s) ξ * (mFn s₀ - mFn s) := by
              rw [hdm, div_mul_cancel₀ _ (sub_pos.mpr hgt).ne']
            linarith
      · exact ⟨mFn s₀, fun h => (hs h).elim⟩
    choose xi hxi using hex_xi
    have hxi_tend : Tendsto xi (𝓝[≠] s₀) (𝓝 (mFn s₀)) := by
      have hm_tend : Tendsto mFn (𝓝[≠] s₀) (𝓝 (mFn s₀)) :=
        ((hm_cont s₀ hs₀_cc).continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)).tendsto.mono_left nhdsWithin_le_nhds
      rw [Metric.tendsto_nhds] at hm_tend ⊢
      intro ε hε
      have hev_ioo : ∀ᶠ s in 𝓝[≠] s₀, s ∈ Set.Ioo (0 : ℝ) 1 :=
        nhdsWithin_le_nhds (Ioo_mem_nhds hs₀.1 hs₀.2)
      filter_upwards [hev_ioo, hm_tend ε hε] with s hs_ioo hlt
      rw [Real.dist_eq] at hlt ⊢
      exact lt_of_le_of_lt (hxi s hs_ioo).2.1 hlt
    have hr_tend : Tendsto rFn (𝓝[≠] s₀) (𝓝 (rFn s₀)) :=
      ((hr_deriv s₀).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hGm_tend : Tendsto (fun s => Gm (rFn s) (xi s)) (𝓝[≠] s₀) (𝓝 (Gm (rFn s₀) (mFn s₀))) := by
      have hp0 : mFn s₀ + rFn s₀ ≠ 0 := (lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (by linarith only [hm₀.1, hr₀0, hR_pos]))).ne'
      have hn0 : mFn s₀ - rFn s₀ ≠ 0 := (lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (by linarith only [hm₀.1, hr₀R]))).ne'
      have h1 : Tendsto (fun s => φ (xi s + rFn s)) (𝓝[≠] s₀) (𝓝 (φ (mFn s₀ + rFn s₀))) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div (hxi_tend.add hr_tend) hp0)
      have h2 : Tendsto (fun s => φ (xi s - rFn s)) (𝓝[≠] s₀) (𝓝 (φ (mFn s₀ - rFn s₀))) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div (hxi_tend.sub hr_tend) hn0)
      exact (h1.add h2).div_const 2
    have hquot : Tendsto (fun s =>
        (((gainW K d s - gainW K d s₀) - (G (rFn s) (mFn s₀) - G (rFn s₀) (mFn s₀))) / (s - s₀)) /
          Gm (rFn s) (xi s))
        (𝓝[≠] s₀) (𝓝 (m'Fn s₀)) :=
      hnum_tend.div hGm_tend hGm₀_pos.ne'
    refine hquot.congr' ?_
    have hev_ioo : ∀ᶠ s in 𝓝[≠] s₀, s ∈ Set.Ioo (0 : ℝ) 1 :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hs₀.1 hs₀.2)
    filter_upwards [hev_ioo, self_mem_nhdsWithin] with s hs_ioo hne
    have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_ioo.1.le, hs_ioo.2.le⟩
    obtain ⟨hxi_mem, _, hxi_mvt⟩ := hxi s hs_ioo
    obtain ⟨hrs0, hrsR, _⟩ := hr_bounds hs_cc
    have hGm_s_pos : 0 < Gm (rFn s) (xi s) := lt_of_lt_of_le (by positivity) (hGm_ge hrs0 hrsR hxi_mem)
    have hGeq : G (rFn s) (mFn s) - G (rFn s) (mFn s₀) =
        (gainW K d s - gainW K d s₀) - (G (rFn s) (mFn s₀) - G (rFn s₀) (mFn s₀)) := by
      rw [(hm_spec hs_cc).2, hG₀]; ring
    simp only [slope_def_field]
    have hne' : s - s₀ ≠ 0 := sub_ne_zero.mpr hne
    rw [← hGeq, hxi_mvt]
    field_simp [hGm_s_pos.ne', hne']
  -- Continuity of `m'Fn` on `[0, 1]`.
  have hm'_cont : ContinuousOn m'Fn (Set.Icc 0 1) := by
    have hr_c : ContinuousOn rFn (Set.Icc 0 1) := fun s _ => (hr_deriv s).continuousAt.continuousWithinAt
    have hr'_c : ContinuousOn r'Fn (Set.Icc 0 1) :=
      (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
    have hw'_c : ContinuousOn (gainW' K d) (Set.Icc 0 1) := by
      have hzc : Continuous (gainZ K d) := by
        unfold gainZ
        exact continuous_const.mul
          (((continuous_const.sub ((continuous_id.pow 3).div_const 3)).add
            ((continuous_id.pow 4).div_const 2)).sub ((continuous_id.pow 5).div_const 5))
      have h1 : Continuous (fun s : ℝ => (1 + 2 * s) * gainZ K d s) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).mul hzc)
      have h2 : Continuous (fun s : ℝ => (1 + s + s ^ 2) * (K * (d * s * (1 - s)) ^ 2 / 6)) :=
        ((continuous_const.add continuous_id).add (continuous_id.pow 2)).mul
          ((continuous_const.mul (((continuous_const.mul continuous_id).mul
            (continuous_const.sub continuous_id)).pow 2)).div_const 6)
      exact (h1.sub h2).continuousOn
    have hφp_c : ContinuousOn (fun s => φ (mFn s + rFn s)) (Set.Icc 0 1) :=
      continuousOn_const.sub (continuousOn_const.div (hm_cont.add hr_c) fun s hs => by
        obtain ⟨hm, _⟩ := hm_spec hs; obtain ⟨hr0, _, _⟩ := hr_bounds hs
        exact (lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (by linarith only [hm.1, hr0, hR_pos]))).ne')
    have hφn_c : ContinuousOn (fun s => φ (mFn s - rFn s)) (Set.Icc 0 1) :=
      continuousOn_const.sub (continuousOn_const.div (hm_cont.sub hr_c) fun s hs => by
        obtain ⟨hm, _⟩ := hm_spec hs; obtain ⟨_, hrR, _⟩ := hr_bounds hs
        exact (lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (by linarith only [hm.1, hrR]))).ne')
    have hGm_c : ContinuousOn (fun s => Gm (rFn s) (mFn s)) (Set.Icc 0 1) :=
      (hφp_c.add hφn_c).div_const 2
    have hGr_c : ContinuousOn (fun s => Gr (rFn s) (mFn s)) (Set.Icc 0 1) :=
      (hφp_c.sub hφn_c).div_const 2
    exact (hw'_c.sub (hr'_c.mul hGr_c)).div hGm_c fun s hs => by
      obtain ⟨hm, _⟩ := hm_spec hs; obtain ⟨hr0, hrR, _⟩ := hr_bounds hs
      exact (lt_of_lt_of_le (by positivity) (hGm_ge hr0 hrR hm)).ne'
  refine ⟨mFn, m'Fn, hm_one, hm_zero_gt, hm_cont, hm'_cont, hm_deriv_Ioo, fun s hs => ?_⟩
  obtain ⟨hm_mem, hG_eq⟩ := hm_spec hs
  obtain ⟨hr0, hrR, _⟩ := hr_bounds hs
  have hGm_pos : 0 < Gm (rFn s) (mFn s) := lt_of_lt_of_le (by positivity) (hGm_ge hr0 hrR hm_mem)
  refine ⟨hm_mem, hG_eq, hm'_abs hs, ?_⟩
  have h1 : ((m'Fn s + r'Fn s) * φ (mFn s + rFn s) +
      (m'Fn s - r'Fn s) * φ (mFn s - rFn s)) / 2 =
      m'Fn s * Gm (rFn s) (mFn s) + r'Fn s * Gr (rFn s) (mFn s) := by
    dsimp only [Gm, Gr]; ring
  rw [h1]
  dsimp only [m'Fn]
  rw [div_mul_cancel₀ _ hGm_pos.ne']; ring

/-- Parameterized `C¹` two-curve family (`DX` §2–3 & `DY` §4) constructed via 1D IVT + 1D MVT. -/
private theorem exists_twoCurve_family
    {κ a d K Δ : ℝ}
    (hκ : 2 < κ) (ha0 : 0 < a) (ha_lt : a < 1 - 1 / κ)
    (hd0 : 0 < d) (hK0 : 0 < K) (hΔ0 : 0 < Δ)
    (hd_le : d ≤ a * (1 / κ) / 2)
    (hlo_gt_q : 1 / κ < (1 / κ) / (1 - a) - 2 * (d / 4))
    (hhi_lt1 : (1 / κ) / (1 - a) + 3 * (d / 4) < 1)
    (hphi_lb : a / 2 ≤ 1 - (1 / κ) / ((1 / κ) / (1 - a) - 2 * (d / 4)))
    (hK_curv : K * ((1 / κ) / (1 - a) + 3 * (d / 4)) ^ 2 ≤ 1 / κ)
    (hKR_a : K * (d / 4) ^ 2 / a ≤ d / 12)
    (hp_lo : 0 < (1 / κ) / (1 - a) - 2 * (d / 4) - 4 * d / (3 * a))
    (hp_hi : (1 / κ) / (1 - a) + 3 * (d / 4) + 4 * d / (3 * a) < 1)
    (hgain : (a + Δ / (1 / κ)) * Δ < K * d ^ 2 / 180) :
    let q : ℝ := 1 / κ
    let b₀ : ℝ := q / (1 - a)
    let tStar : ℝ := 1 - Real.exp (-a)
    ∃ (uPlus uMinus pPlus pMinus : ℝ → ℝ) (bInit : ℝ),
      b₀ + Δ < bInit ∧
      uPlus 0 = bInit ∧ uMinus 0 = bInit ∧
      uPlus tStar = b₀ ∧ uMinus tStar = b₀ ∧
      ContinuousOn pPlus (Set.Icc 0 tStar) ∧ ContinuousOn pMinus (Set.Icc 0 tStar) ∧
      ContinuousOn (fun t => bInit - (1 - t) * uPlus t) (Set.Icc 0 tStar) ∧
      ContinuousOn (fun t => bInit - (1 - t) * uMinus t) (Set.Icc 0 tStar) ∧
      (∀ t ∈ Set.Ioo 0 tStar,
        HasDerivAt (fun τ => bInit - (1 - τ) * uPlus τ) (pPlus t) t ∧
        HasDerivAt (fun τ => bInit - (1 - τ) * uMinus τ) (pMinus t) t) ∧
      (∀ t ∈ Set.Icc 0 tStar,
        q < uPlus t ∧ uPlus t ≤ 1 ∧ q < uMinus t ∧ uMinus t ≤ 1 ∧
        0 ≤ pPlus t ∧ pPlus t ≤ 1 ∧ 0 ≤ pMinus t ∧ pMinus t ≤ 1 ∧
        κ * (1 - a) * (pPlus t * (1 - q / uPlus t)) / 2 +
          κ * (1 - a) * (pMinus t * (1 - q / uMinus t)) / 2 ≤ a) := by
  let q : ℝ := 1 / κ
  let g : ℝ := 1 - a
  let b₀ : ℝ := q / g
  let R : ℝ := d / 4
  let tStar : ℝ := 1 - Real.exp (-a)
  let rFn : ℝ → ℝ := fun s => d * s * (1 - s)
  let r'Fn : ℝ → ℝ := fun s => d * (1 - 2 * s)
  let φ : ℝ → ℝ := fun u => 1 - q / u
  have hκ_pos : 0 < κ := by linarith
  have hq_pos : 0 < q := div_pos one_pos hκ_pos
  have hg_pos : 0 < g := by dsimp only [g]; linarith
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hlo_gt_q' : q < b₀ - 2 * R := hlo_gt_q
  have hhi_lt1' : b₀ + 3 * R < 1 := hhi_lt1
  have hK_curv' : K * (b₀ + 3 * R) ^ 2 ≤ q := hK_curv
  have hp_lo' : 0 < b₀ - 2 * R - 4 * d / (3 * a) := hp_lo
  have hp_hi' : b₀ + 3 * R + 4 * d / (3 * a) < 1 := hp_hi
  have ha_eq : a = 1 - q / b₀ := by
    dsimp only [b₀, g]
    have hg' : 1 - a ≠ 0 := hg_pos.ne'
    field_simp [hq_pos.ne', hg']; ring
  have hb₀_pos : 0 < b₀ := div_pos hq_pos hg_pos
  have hr_deriv : ∀ s : ℝ, HasDerivAt rFn (r'Fn s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => d * x) d s := by
      convert (hasDerivAt_id' s).const_mul d using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s) using 1; ring
    unfold rFn r'Fn
    convert h1.mul h2 using 1; ring
  have hr_bounds : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ rFn s ∧ rFn s ≤ R ∧ |r'Fn s| ≤ d := by
    intro s ⟨hs0, hs1⟩
    refine ⟨mul_nonneg (mul_nonneg hd0.le hs0) (sub_nonneg.mpr hs1), ?_, ?_⟩
    · have h1 : s * (1 - s) ≤ 1 / 4 := by nlinarith only [sq_nonneg (s - 1 / 2)]
      dsimp only [rFn, R]; nlinarith only [hd0, h1]
    · rw [abs_le]; dsimp only [r'Fn]; constructor <;> nlinarith only [hd0, hs0, hs1]
  obtain ⟨mFn, m'Fn, hm_one, hm_zero_gt, hm_cont, hm'_cont, hm_deriv_Ioo, hm_props⟩ :=
    exists_mFn_curve hκ ha0 ha_lt hd0 hK0 hΔ0 hd_le hlo_gt_q hphi_lb hKR_a hgain
  -- Change of variables `sOf(t) = -Real.log (1 - t) / a` on `[0, tStar]`.
  let sOf : ℝ → ℝ := fun t => -Real.log (1 - t) / a
  have htStar_lt1 : tStar < 1 := by dsimp only [tStar]; linarith [Real.exp_pos (-a)]
  have htStar_pos : 0 < tStar := by
    dsimp only [tStar]
    have h1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hsOf_mem : ∀ {t : ℝ}, t ∈ Set.Icc 0 tStar → sOf t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ⟨ht0, ht1⟩
    have h1mt_pos : 0 < 1 - t := by linarith only [ht1, htStar_lt1]
    have h1mt_le1 : 1 - t ≤ 1 := by linarith only [ht0]
    have h1mt_ge : Real.exp (-a) ≤ 1 - t := by dsimp only [tStar] at ht1; linarith only [ht1]
    constructor
    · exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos h1mt_pos.le h1mt_le1)) ha0.le
    · rw [div_le_one ha0]
      have hlog := Real.log_le_log (Real.exp_pos (-a)) h1mt_ge
      rw [Real.log_exp] at hlog
      linarith only [hlog]
  have hsOf_ioo : ∀ {t : ℝ}, t ∈ Set.Ioo 0 tStar → sOf t ∈ Set.Ioo (0 : ℝ) 1 := by
    intro t ⟨ht0, ht1⟩
    have h1mt_pos : 0 < 1 - t := by linarith only [ht1, htStar_lt1]
    have h1mt_lt1 : 1 - t < 1 := by linarith only [ht0]
    have h1mt_gt : Real.exp (-a) < 1 - t := by dsimp only [tStar] at ht1; linarith only [ht1]
    constructor
    · exact div_pos (neg_pos.mpr (Real.log_neg h1mt_pos h1mt_lt1)) ha0
    · rw [div_lt_one ha0]
      have hlog := Real.log_lt_log (Real.exp_pos (-a)) h1mt_gt
      rw [Real.log_exp] at hlog
      linarith only [hlog]
  have hsOf_deriv : ∀ {t : ℝ}, t < 1 → HasDerivAt sOf (1 / (a * (1 - t))) t := by
    intro t ht1
    have h1mt : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
    have h1 : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; ring
    have h2 : HasDerivAt (fun τ : ℝ => Real.log (1 - τ)) (-1 / (1 - t)) t := h1.log h1mt
    unfold sOf
    convert h2.neg.div_const a using 1
    field_simp [ha0.ne', h1mt]
  have hsOf_cont : ContinuousOn sOf (Set.Icc 0 tStar) := fun t ht =>
    (hsOf_deriv (lt_of_le_of_lt ht.2 htStar_lt1)).continuousAt.continuousWithinAt
  -- Define `uPlus, uMinus, pPlus, pMinus, bInit`.
  let uPlus : ℝ → ℝ := fun t => mFn (sOf t) + rFn (sOf t)
  let uMinus : ℝ → ℝ := fun t => mFn (sOf t) - rFn (sOf t)
  let pPlus : ℝ → ℝ := fun t => uPlus t - (m'Fn (sOf t) + r'Fn (sOf t)) / a
  let pMinus : ℝ → ℝ := fun t => uMinus t - (m'Fn (sOf t) - r'Fn (sOf t)) / a
  let bInit : ℝ := mFn 0
  have hsOf0 : sOf 0 = 0 := by simp [sOf]
  have hsOfStar : sOf tStar = 1 := by
    dsimp only [sOf, tStar]
    rw [sub_sub_cancel, Real.log_exp, neg_neg, div_self ha0.ne']
  have hr0_eq : rFn 0 = 0 := by dsimp only [rFn]; ring
  have hr1_eq : rFn 1 = 0 := by dsimp only [rFn]; ring
  have hr_cont : ContinuousOn rFn (Set.Icc 0 1) := fun s _ => (hr_deriv s).continuousAt.continuousWithinAt
  have hr'_cont : ContinuousOn r'Fn (Set.Icc 0 1) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
  have huP_cont : ContinuousOn uPlus (Set.Icc 0 tStar) :=
    (hm_cont.comp hsOf_cont fun _ ht => hsOf_mem ht).add (hr_cont.comp hsOf_cont fun _ ht => hsOf_mem ht)
  have huM_cont : ContinuousOn uMinus (Set.Icc 0 tStar) :=
    (hm_cont.comp hsOf_cont fun _ ht => hsOf_mem ht).sub (hr_cont.comp hsOf_cont fun _ ht => hsOf_mem ht)
  have hpP_cont : ContinuousOn pPlus (Set.Icc 0 tStar) :=
    huP_cont.sub (((hm'_cont.comp hsOf_cont fun _ ht => hsOf_mem ht).add
      (hr'_cont.comp hsOf_cont fun _ ht => hsOf_mem ht)).div_const a)
  have hpM_cont : ContinuousOn pMinus (Set.Icc 0 tStar) :=
    huM_cont.sub (((hm'_cont.comp hsOf_cont fun _ ht => hsOf_mem ht).sub
      (hr'_cont.comp hsOf_cont fun _ ht => hsOf_mem ht)).div_const a)
  refine ⟨uPlus, uMinus, pPlus, pMinus, bInit, hm_zero_gt, ?_, ?_, ?_, ?_, hpP_cont, hpM_cont, ?_, ?_, ?_, ?_⟩
  · simp [uPlus, hsOf0, hr0_eq, bInit]
  · simp [uMinus, hsOf0, hr0_eq, bInit]
  · change mFn (sOf tStar) + rFn (sOf tStar) = b₀
    rw [hsOfStar, hm_one, hr1_eq, add_zero]
  · change mFn (sOf tStar) - rFn (sOf tStar) = b₀
    rw [hsOfStar, hm_one, hr1_eq, sub_zero]
  · exact continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).mul huP_cont)
  · exact continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).mul huM_cont)
  · intro t ht
    have hs_ioo := hsOf_ioo ht
    have h1mt : 1 - t ≠ 0 := (sub_pos.mpr (lt_trans ht.2 htStar_lt1)).ne'
    have hmd := (hm_deriv_Ioo (sOf t) hs_ioo).comp t (hsOf_deriv (lt_trans ht.2 htStar_lt1))
    have hrd := (hr_deriv (sOf t)).comp t (hsOf_deriv (lt_trans ht.2 htStar_lt1))
    have h1mt_d : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; ring
    constructor
    · have hprod := h1mt_d.mul (hmd.add hrd)
      convert (hasDerivAt_const t bInit).sub hprod using 1
      · ext τ; rfl
      · dsimp only [pPlus, uPlus, Pi.add_apply, Function.comp_apply]
        field_simp [ha0.ne', h1mt]; ring
    · have hprod := h1mt_d.mul (hmd.sub hrd)
      convert (hasDerivAt_const t bInit).sub hprod using 1
      · ext τ; rfl
      · dsimp only [pMinus, uMinus, Pi.sub_apply, Function.comp_apply]
        field_simp [ha0.ne', h1mt]; ring
  · intro t ht
    have hs := hsOf_mem ht
    obtain ⟨hm_mem, hG_eq, hm'_b, hcomb⟩ := hm_props (sOf t) hs
    have hm_lo : b₀ - R ≤ mFn (sOf t) := hm_mem.1
    have hm_hi : mFn (sOf t) ≤ b₀ + 2 * R := hm_mem.2
    obtain ⟨hr0, hrR, hr'd⟩ := hr_bounds hs
    obtain ⟨_, _, _, hw'_ge⟩ := gainW_bounds hK0.le hd0.le hs.1 hs.2
    have huP_lo : b₀ - 2 * R ≤ uPlus t := by dsimp only [uPlus]; linarith only [hm_lo, hr0, hR_pos]
    have huM_lo : b₀ - 2 * R ≤ uMinus t := by dsimp only [uMinus]; linarith only [hm_lo, hrR]
    have huP_hi : uPlus t ≤ b₀ + 3 * R := by dsimp only [uPlus]; linarith only [hm_hi, hrR]
    have huM_hi : uMinus t ≤ b₀ + 3 * R := by dsimp only [uMinus]; linarith only [hm_hi, hr0, hR_pos]
    have huP_gtq : q < uPlus t := lt_of_lt_of_le hlo_gt_q' huP_lo
    have huM_gtq : q < uMinus t := lt_of_lt_of_le hlo_gt_q' huM_lo
    have huP_le1 : uPlus t ≤ 1 := huP_hi.trans hhi_lt1'.le
    have huM_le1 : uMinus t ≤ 1 := huM_hi.trans hhi_lt1'.le
    have hdiv_le : |m'Fn (sOf t) + r'Fn (sOf t)| / a ≤ 4 * d / (3 * a) := by
      have h1 : |m'Fn (sOf t) + r'Fn (sOf t)| ≤ 4 * d / 3 := by
        have := abs_add_le (m'Fn (sOf t)) (r'Fn (sOf t)); linarith only [this, hm'_b, hr'd]
      rw [div_le_iff₀ ha0]
      have hrew : 4 * d / (3 * a) * a = 4 * d / 3 := by field_simp [ha0.ne']
      linarith only [h1, hrew]
    have hdiv_le' : |m'Fn (sOf t) - r'Fn (sOf t)| / a ≤ 4 * d / (3 * a) := by
      have h1 : |m'Fn (sOf t) - r'Fn (sOf t)| ≤ 4 * d / 3 := by
        have := abs_sub (m'Fn (sOf t)) (r'Fn (sOf t)); linarith only [this, hm'_b, hr'd]
      rw [div_le_iff₀ ha0]
      have hrew : 4 * d / (3 * a) * a = 4 * d / 3 := by field_simp [ha0.ne']
      linarith only [h1, hrew]
    have hpP_bounds : 0 ≤ pPlus t ∧ pPlus t ≤ 1 := by
      have habs : |(m'Fn (sOf t) + r'Fn (sOf t)) / a| ≤ 4 * d / (3 * a) := by
        rw [abs_div, abs_of_pos ha0]; exact hdiv_le
      have habs' := abs_le.mp habs
      dsimp only [pPlus]; constructor <;> linarith only [habs'.1, habs'.2, huP_lo, huP_hi, hp_lo', hp_hi']
    have hpM_bounds : 0 ≤ pMinus t ∧ pMinus t ≤ 1 := by
      have habs : |(m'Fn (sOf t) - r'Fn (sOf t)) / a| ≤ 4 * d / (3 * a) := by
        rw [abs_div, abs_of_pos ha0]; exact hdiv_le'
      have habs' := abs_le.mp habs
      dsimp only [pMinus]; constructor <;> linarith only [habs'.1, habs'.2, huM_lo, huM_hi, hp_lo', hp_hi']
    -- Jump room inequality via `RateChecks.Endpoint.{split_gain, jump_test, jump_room}`!
    have hm_pos : 0 < mFn (sOf t) := lt_trans hq_pos (lt_of_lt_of_le hlo_gt_q' (by linarith only [hm_lo, hR_pos]))
    have hcurv_m : (K / q) * (mFn (sOf t)) ^ 2 ≤ 1 := by
      have hm_le : mFn (sOf t) ≤ b₀ + 3 * R := by linarith only [hm_hi, hR_pos]
      have hsq : (mFn (sOf t)) ^ 2 ≤ (b₀ + 3 * R) ^ 2 := by nlinarith only [hm_pos, hm_le]
      rw [div_mul_eq_mul_div, div_le_one hq_pos]
      have h1 := mul_le_mul_of_nonneg_left hsq hK0.le
      exact h1.trans hK_curv'
    have hsplit_g : a * (mFn (sOf t) - b₀) ≤ gainW' K d (sOf t) :=
      RateChecks.Endpoint.split_gain hq_pos.le hb₀_pos hm_pos hcurv_m
        (lt_trans hq_pos huP_gtq) (lt_trans hq_pos huM_gtq) ha_eq hG_eq
        (by
          have hrew : q * (K / q) * (rFn (sOf t)) ^ 2 / 2 = K * (rFn (sOf t)) ^ 2 / 2 := by
            field_simp [hq_pos.ne']
          rw [hrew]; exact hw'_ge)
    have havg_id : (pPlus t * φ (uPlus t) + pMinus t * φ (uMinus t)) / 2 =
        mFn (sOf t) - q - gainW' K d (sOf t) / a := by
      have huP_phi : uPlus t * φ (uPlus t) = uPlus t - q := by
        dsimp only [φ]; field_simp [(lt_trans hq_pos huP_gtq).ne']
      have huM_phi : uMinus t * φ (uMinus t) = uMinus t - q := by
        dsimp only [φ]; field_simp [(lt_trans hq_pos huM_gtq).ne']
      have h2 : (pPlus t * φ (uPlus t) + pMinus t * φ (uMinus t)) / 2 =
          (uPlus t * φ (uPlus t) + uMinus t * φ (uMinus t)) / 2 -
            (((m'Fn (sOf t) + r'Fn (sOf t)) * φ (uPlus t) +
              (m'Fn (sOf t) - r'Fn (sOf t)) * φ (uMinus t)) / 2) / a := by
        dsimp only [pPlus, pMinus]; ring
      rw [h2, huP_phi, huM_phi, hcomb]
      dsimp only [uPlus, uMinus]; ring
    have hjt : (pPlus t * φ (uPlus t) + pMinus t * φ (uMinus t)) / 2 ≤ b₀ - q :=
      RateChecks.Endpoint.jump_test ha0 hsplit_g havg_id
    have hkg_eq : κ * g * (b₀ - q) = a := by
      dsimp only [b₀, g, q]
      have hg' : 1 - a ≠ 0 := hg_pos.ne'
      field_simp [hκ_pos.ne', hg']; ring
    have hroom := RateChecks.Endpoint.jump_room hκ_pos.le hg_pos.le hjt hkg_eq
    exact ⟨huP_gtq, huP_le1, huM_gtq, huM_le1, hpP_bounds.1, hpP_bounds.2, hpM_bounds.1, hpM_bounds.2, hroom⟩

/-- Root parcel merge: if `[(a, 0), (g/2, 0), (g/2, 0)]` with `a + g/2 + g/2 = 1` is `RealTreeOK`
    at the root `rem = H, l = 0`, then so is `[(1, 0)]`. -/
private lemma realTreeOK_root_merge3
    {κ a_plus t b_target S a g : ℝ} {H J : ℕ}
    (hH : 0 < H) (ha_nn : 0 ≤ a_plus) (hS : 1 ≤ S) (hsum : a + g / 2 + g / 2 = 1)
    (hroot : RealTreeOK κ a_plus t b_target H J (fun _ => S) H 0 [(a, 0), (g / 2, 0), (g / 2, 0)]) :
    RealTreeOK κ a_plus t b_target H J (fun _ => S) H 0 [(1, 0)] := by
  cases H with
  | zero => omega
  | succ H' =>
    have hmass_1 : parcelMass (activeParcels (H' + 1) t b_target 0 [(1, 0)]) ≤ S :=
      (parcelMass_activeParcels_le (H' + 1) t b_target 0 (by simp)).trans (by simp [parcelMass]; linarith)
    unfold RealTreeOK
    rw [Nat.sub_self]
    refine ⟨hmass_1, fun hl => ?_⟩
    by_cases hact1 : isActiveParcel (H' + 1) t b_target 0 (1, 0)
    · have hact_a : isActiveParcel (H' + 1) t b_target 0 (a, 0) := hact1
      have hact_g : isActiveParcel (H' + 1) t b_target 0 (g / 2, 0) := hact1
      obtain ⟨splits3, hval3, hord3, hjump3⟩ := hroot.2 hl
      rw [Nat.sub_self, activeParcels_cons_pos hact_a, activeParcels_cons_pos hact_g,
        activeParcels_cons_pos hact_g, activeParcels_nil] at hval3 hord3 hjump3
      cases hval3 with
      | @cons _ p1 _ sp1 hv1 hval2 =>
        cases hval2 with
        | @cons _ p2 _ sp2 hv2 hval1 =>
          cases hval1 with
          | @cons _ p3 _ sp3 hv3 hval0 =>
            cases hval0
            rw [activeParcels_cons_pos hact1, activeParcels_nil]
            refine ⟨[p1 ++ p2 ++ p3], .cons ⟨?_, ?_⟩ .nil, ?_, ?_⟩
            · intro wp hwp
              simp only [List.mem_append] at hwp
              rcases hwp with (h1 | h2) | h3
              · exact hv1.1 wp h1
              · exact hv2.1 wp h2
              · exact hv3.1 wp h3
            · simp only [List.map_append, List.sum_append, hv1.2, hv2.2, hv3.2, hsum]
            · simpa [ordStepParcels, List.map_append, List.append_assoc] using hord3
            · simpa [jumpStepParcels, List.map_append, List.append_assoc] using hjump3
    · rw [activeParcels_cons_neg hact1, activeParcels_nil]
      refine ⟨[], .nil, ?_, ?_⟩
      · simp only [ordStepParcels, List.zip_nil_left, List.flatMap_nil]
        exact RealTreeOK_nil ha_nn (fun _ _ => by linarith only [hS]) H' 0 (Nat.le_succ H')
      · simp only [jumpStepParcels, List.zip_nil_left, List.flatMap_nil]
        exact RealTreeOK_nil ha_nn (fun _ _ => by linarith only [hS]) H' 1 (Nat.le_succ H')

/-- Uniform Riemann single-step and straddling bounds for `PhiP, PhiM` on `[0, tStar]`. -/
private lemma twoCurve_riem_bounds
    {tStar ε_riem : ℝ} {PhiP PhiM pPlus pMinus : ℝ → ℝ}
    (hpP_cont : ContinuousOn pPlus (Set.Icc 0 tStar))
    (hpM_cont : ContinuousOn pMinus (Set.Icc 0 tStar))
    (hPhiP_cont : ContinuousOn PhiP (Set.Icc 0 tStar))
    (hPhiM_cont : ContinuousOn PhiM (Set.Icc 0 tStar))
    (hPhi_deriv : ∀ τ ∈ Set.Ioo 0 tStar,
      HasDerivAt PhiP (pPlus τ) τ ∧ HasDerivAt PhiM (pMinus τ) τ)
    (hp_le1 : ∀ τ ∈ Set.Icc 0 tStar, pPlus τ ≤ 1 ∧ pMinus τ ≤ 1)
    (hε : 0 < ε_riem) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : ℕ), 0 < H → 1 / (H : ℝ) < δ →
      (∀ j : ℕ, ((j + 1 : ℕ) : ℝ) / (H : ℝ) ≤ tStar →
        PhiP (((j + 1 : ℕ) : ℝ) / (H : ℝ)) - PhiP ((j : ℝ) / (H : ℝ)) - ε_riem / (H : ℝ) ≤
          pPlus ((j : ℝ) / (H : ℝ)) / (H : ℝ) ∧
        PhiM (((j + 1 : ℕ) : ℝ) / (H : ℝ)) - PhiM ((j : ℝ) / (H : ℝ)) - ε_riem / (H : ℝ) ≤
          pMinus ((j : ℝ) / (H : ℝ)) / (H : ℝ)) ∧
      (∀ {t0 : ℝ}, 0 ≤ t0 → t0 ≤ tStar → tStar - t0 ≤ 1 / (H : ℝ) →
        PhiP tStar - PhiP t0 ≤ 1 / (H : ℝ) ∧ PhiM tStar - PhiM t0 ≤ 1 / (H : ℝ)) := by
  obtain ⟨δP, hδP_pos, hδP⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hpP_cont) ε_riem hε
  obtain ⟨δM, hδM_pos, hδM⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hpM_cont) ε_riem hε
  refine ⟨min δP δM, lt_min hδP_pos hδM_pos, fun H hH hHδ => ?_⟩
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  constructor
  · intro j hj1
    let t0 : ℝ := (j : ℝ) / (H : ℝ)
    let t1 : ℝ := ((j + 1 : ℕ) : ℝ) / (H : ℝ)
    have ht0_nn : 0 ≤ t0 := div_nonneg (Nat.cast_nonneg j) hHpos.le
    have ht01 : t0 < t1 := by
      dsimp only [t0, t1]; rw [div_lt_div_iff_of_pos_right hHpos]; push_cast; linarith
    have hdiff : t1 - t0 = 1 / (H : ℝ) := by dsimp only [t0, t1]; push_cast; ring
    have hsub_cc : Set.Icc t0 t1 ⊆ Set.Icc 0 tStar := fun x hx => ⟨ht0_nn.trans hx.1, hx.2.trans hj1⟩
    have hsub_oo : Set.Ioo t0 t1 ⊆ Set.Ioo 0 tStar := fun x hx => ⟨lt_of_le_of_lt ht0_nn hx.1, lt_of_lt_of_le hx.2 hj1⟩
    constructor
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope PhiP pPlus ht01
        (hPhiP_cont.mono hsub_cc) (fun x hx => (hPhi_deriv x (hsub_oo hx)).1)
      have hdist : dist t0 ξ < δP := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.1)]
        have : -(t0 - ξ) < 1 / (H : ℝ) := by linarith [hξ.2, hdiff]
        exact lt_trans this (lt_of_lt_of_le hHδ (min_le_left _ _))
      have hclose := hδP t0 (hsub_cc ⟨le_rfl, ht01.le⟩) ξ (hsub_cc ⟨hξ.1.le, hξ.2.le⟩) hdist
      rw [Real.dist_eq] at hclose
      have hp_ge : pPlus ξ - ε_riem ≤ pPlus t0 := by linarith [(abs_le.mp hclose.le).1]
      have hPhi_eq : PhiP t1 - PhiP t0 = pPlus ξ / (H : ℝ) := by
        rw [hslope, hdiff]; field_simp [hHpos.ne']
      have hdiv := div_le_div_of_nonneg_right hp_ge hHpos.le
      rw [sub_div] at hdiv; linarith
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope PhiM pMinus ht01
        (hPhiM_cont.mono hsub_cc) (fun x hx => (hPhi_deriv x (hsub_oo hx)).2)
      have hdist : dist t0 ξ < δM := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.1)]
        have : -(t0 - ξ) < 1 / (H : ℝ) := by linarith [hξ.2, hdiff]
        exact lt_trans this (lt_of_lt_of_le hHδ (min_le_right _ _))
      have hclose := hδM t0 (hsub_cc ⟨le_rfl, ht01.le⟩) ξ (hsub_cc ⟨hξ.1.le, hξ.2.le⟩) hdist
      rw [Real.dist_eq] at hclose
      have hp_ge : pMinus ξ - ε_riem ≤ pMinus t0 := by linarith [(abs_le.mp hclose.le).1]
      have hPhi_eq : PhiM t1 - PhiM t0 = pMinus ξ / (H : ℝ) := by
        rw [hslope, hdiff]; field_simp [hHpos.ne']
      have hdiv := div_le_div_of_nonneg_right hp_ge hHpos.le
      rw [sub_div] at hdiv; linarith
  · intro t0 ht0_nn ht0_le hdiff
    rcases eq_or_lt_of_le ht0_le with rfl | hlt
    · simp
    have hsub_cc : Set.Icc t0 tStar ⊆ Set.Icc 0 tStar := fun x hx => ⟨ht0_nn.trans hx.1, hx.2⟩
    have hsub_oo : Set.Ioo t0 tStar ⊆ Set.Ioo 0 tStar := fun x hx => ⟨lt_of_le_of_lt ht0_nn hx.1, hx.2⟩
    constructor
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope PhiP pPlus hlt
        (hPhiP_cont.mono hsub_cc) (fun x hx => (hPhi_deriv x (hsub_oo hx)).1)
      have hp1 : pPlus ξ ≤ 1 := (hp_le1 ξ (hsub_cc ⟨hξ.1.le, hξ.2.le⟩)).1
      have heq : PhiP tStar - PhiP t0 = pPlus ξ * (tStar - t0) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      rw [heq]; nlinarith
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope PhiM pMinus hlt
        (hPhiM_cont.mono hsub_cc) (fun x hx => (hPhi_deriv x (hsub_oo hx)).2)
      have hp1 : pMinus ξ ≤ 1 := (hp_le1 ξ (hsub_cc ⟨hξ.1.le, hξ.2.le⟩)).2
      have heq : PhiM tStar - PhiM t0 = pMinus ξ * (tStar - t0) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      rw [heq]; nlinarith

/-- **Uniform Riemann Discretization of the Two-Curve Family onto `RealTreeOK` (`DX` §4 & `DY` §4)**:
    For any `ε_riem > 0`, there is `δ > 0` such that for EVERY `H` with `1 / H ≤ δ`, `J ≥ 1`,
    `S ≥ κ`, `a_plus ≥ a`, `t ≥ 0`, the target `bInit - ε_riem - (J + 3) / H` is `RealTreeOK`-feasible. -/
private theorem realTreeOK_of_twoCurve_family
    {κ a a_plus t S bInit : ℝ} {uPlus uMinus pPlus pMinus : ℝ → ℝ}
    (hκ : 2 < κ) (ha0 : 0 < a) (ha_lt : a < 1 - 1 / κ)
    (ha_plus : a ≤ a_plus) (hS : κ ≤ S)
    (huP0 : uPlus 0 = bInit) (huM0 : uMinus 0 = bInit)
    (huP_end : uPlus (1 - Real.exp (-a)) = (1 / κ) / (1 - a))
    (huM_end : uMinus (1 - Real.exp (-a)) = (1 / κ) / (1 - a))
    (hpP_cont : ContinuousOn pPlus (Set.Icc 0 (1 - Real.exp (-a))))
    (hpM_cont : ContinuousOn pMinus (Set.Icc 0 (1 - Real.exp (-a))))
    (hPhiP_cont : ContinuousOn (fun τ => bInit - (1 - τ) * uPlus τ) (Set.Icc 0 (1 - Real.exp (-a))))
    (hPhiM_cont : ContinuousOn (fun τ => bInit - (1 - τ) * uMinus τ) (Set.Icc 0 (1 - Real.exp (-a))))
    (hPhi_deriv : ∀ τ ∈ Set.Ioo 0 (1 - Real.exp (-a)),
      HasDerivAt (fun x => bInit - (1 - x) * uPlus x) (pPlus τ) τ ∧
      HasDerivAt (fun x => bInit - (1 - x) * uMinus x) (pMinus τ) τ)
    (hcurve : ∀ τ ∈ Set.Icc 0 (1 - Real.exp (-a)),
      1 / κ < uPlus τ ∧ uPlus τ ≤ 1 ∧ 1 / κ < uMinus τ ∧ uMinus τ ≤ 1 ∧
      0 ≤ pPlus τ ∧ pPlus τ ≤ 1 ∧ 0 ≤ pMinus τ ∧ pMinus τ ≤ 1 ∧
      κ * (1 - a) * (pPlus τ * (1 - (1 / κ) / uPlus τ)) / 2 +
        κ * (1 - a) * (pMinus τ * (1 - (1 / κ) / uMinus τ)) / 2 ≤ a)
    {ε_riem : ℝ} (hε : 0 < ε_riem) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H J : ℕ), 0 < H → 1 ≤ J → 1 / (H : ℝ) < δ →
      RealTreeOK κ a_plus t (bInit - ε_riem - ((J + 3 : ℕ) : ℝ) / (H : ℝ)) H J (fun _ => S) H 0 [(1, 0)] := by
  let q : ℝ := 1 / κ
  let g : ℝ := 1 - a
  let b₀ : ℝ := q / g
  let tStar : ℝ := 1 - Real.exp (-a)
  have hκ_pos : 0 < κ := by linarith
  have hκ_gt1 : 1 < κ := by linarith
  have hq_pos : 0 < q := div_pos one_pos hκ_pos
  have hg_pos : 0 < g := by dsimp only [g]; linarith
  have hb₀_gt_q : q < b₀ := by dsimp only [b₀, g]; rw [lt_div_iff₀ hg_pos]; nlinarith
  have hb₀_lt1 : b₀ < 1 := by dsimp only [b₀, g]; rw [div_lt_one hg_pos]; linarith
  have htStar_pos : 0 < tStar := by
    dsimp only [tStar]; linarith [Real.exp_lt_one_iff.mpr (show -a < 0 by linarith)]
  have htStar_lt1 : tStar < 1 := by dsimp only [tStar]; linarith [Real.exp_pos (-a)]
  let PhiP : ℝ → ℝ := fun τ => bInit - (1 - τ) * uPlus τ
  let PhiM : ℝ → ℝ := fun τ => bInit - (1 - τ) * uMinus τ
  obtain ⟨δ, hδ_pos, hriem_all⟩ := twoCurve_riem_bounds hpP_cont hpM_cont hPhiP_cont hPhiM_cont
    hPhi_deriv (fun τ hτ => ⟨(hcurve τ hτ).2.2.2.2.2.1, (hcurve τ hτ).2.2.2.2.2.2.2.1⟩) hε
  refine ⟨δ, hδ_pos, fun H J hH hJ hHδ => ?_⟩
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  let b_target : ℝ := bInit - ε_riem - ((J + 3 : ℕ) : ℝ) / (H : ℝ)
  have hPhiP0 : PhiP 0 = 0 := by dsimp only [PhiP]; rw [huP0]; ring
  have hPhiM0 : PhiM 0 = 0 := by dsimp only [PhiM]; rw [huM0]; ring
  obtain ⟨hstep_riem, hstraddle⟩ := hriem_all H hH hHδ
  -- Induction on `rem ≤ H` for the pre-jump 3-parcel state `[(a, 0), (g / 2, xP), (g / 2, xM)]`.
  have hpre : ∀ rem : ℕ, rem ≤ H →
      ∀ (xP xM : ℝ),
        (if ((H - rem : ℕ) : ℝ) / (H : ℝ) ≤ tStar then
          PhiP (((H - rem : ℕ) : ℝ) / (H : ℝ)) - (((H - rem : ℕ) : ℝ) / (H : ℝ)) * ε_riem ≤ xP ∧
          PhiM (((H - rem : ℕ) : ℝ) / (H : ℝ)) - (((H - rem : ℕ) : ℝ) / (H : ℝ)) * ε_riem ≤ xM
        else
          bInit - (1 - ((H - rem : ℕ) : ℝ) / (H : ℝ)) * b₀ - ε_riem - 2 / (H : ℝ) ≤ xP ∧
          bInit - (1 - ((H - rem : ℕ) : ℝ) / (H : ℝ)) * b₀ - ε_riem - 2 / (H : ℝ) ≤ xM) →
        RealTreeOK κ a_plus t b_target H J (fun _ => S) rem 0 [(a, 0), (g / 2, xP), (g / 2, xM)] := by
    intro rem
    induction rem with
    | zero =>
      intro _ xP xM hinv
      have hHdiv : (H : ℝ) / (H : ℝ) = 1 := div_self hHpos.ne'
      have hnot_le : ¬ ((1 : ℝ) ≤ tStar) := by linarith only [htStar_lt1]
      simp only [Nat.sub_zero, hHdiv, hnot_le, ↓reduceIte, sub_self, zero_mul, sub_zero] at hinv
      have hnn_L : ∀ p ∈ [(a, (0 : ℝ)), (g / 2, xP), (g / 2, xM)], 0 ≤ p.1 := by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> [exact ha0.le; linarith; linarith]
      have hS_le : parcelMass (activeParcels H t b_target H [(a, 0), (g / 2, xP), (g / 2, xM)]) ≤ S :=
        (parcelMass_activeParcels_le H t b_target H hnn_L).trans (by
          simp only [parcelMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [g]; linarith)
      refine ⟨hS_le, fun _ => ?_⟩
      have hnotP : ¬ isActiveParcel H t b_target H (g / 2, xP) := by
        unfold isActiveParcel
        rw [hHdiv, sub_self, zero_mul, add_zero, not_lt]
        have hJ3 : (2 : ℝ) / (H : ℝ) ≤ ((J + 3 : ℕ) : ℝ) / (H : ℝ) :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hHpos.le
        dsimp only [b_target]; linarith [hinv.1]
      have hnotM : ¬ isActiveParcel H t b_target H (g / 2, xM) := by
        unfold isActiveParcel
        rw [hHdiv, sub_self, zero_mul, add_zero, not_lt]
        have hJ3 : (2 : ℝ) / (H : ℝ) ≤ ((J + 3 : ℕ) : ℝ) / (H : ℝ) :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hHpos.le
        dsimp only [b_target]; linarith [hinv.2]
      by_cases ha_act : isActiveParcel H t b_target H (a, 0)
      · rw [activeParcels_cons_pos ha_act, activeParcels_cons_neg hnotP, activeParcels_cons_neg hnotM,
          activeParcels_nil, parcelMass_cons, parcelMass_nil, add_zero]
        exact ha_plus
      · rw [activeParcels_cons_neg ha_act, activeParcels_cons_neg hnotP, activeParcels_cons_neg hnotM,
          activeParcels_nil, parcelMass_nil]
        linarith
    | succ rem ih =>
      intro hrem xP xM hinv
      let j : ℕ := H - (rem + 1)
      have hj_def : H - (rem + 1) = j := rfl
      rw [hj_def] at hinv
      have hj1 : H - rem = j + 1 := by dsimp only [j]; omega
      have hj_le : j ≤ H := Nat.sub_le H (rem + 1)
      have hnn_L : ∀ p ∈ [(a, (0 : ℝ)), (g / 2, xP), (g / 2, xM)], 0 ≤ p.1 := by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> [exact ha0.le; linarith; linarith]
      have hS_le : parcelMass (activeParcels H t b_target j [(a, 0), (g / 2, xP), (g / 2, xM)]) ≤ S :=
        (parcelMass_activeParcels_le H t b_target j hnn_L).trans (by
          simp only [parcelMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [g]; linarith)
      -- Choose rates `(pP, pM)` and target rates `(uP, uM)` depending on whether `j / H ≤ tStar`.
      let pP : ℝ := if (j : ℝ) / (H : ℝ) ≤ tStar then pPlus ((j : ℝ) / (H : ℝ)) else b₀
      let pM : ℝ := if (j : ℝ) / (H : ℝ) ≤ tStar then pMinus ((j : ℝ) / (H : ℝ)) else b₀
      let uP : ℝ := if (j : ℝ) / (H : ℝ) ≤ tStar then uPlus ((j : ℝ) / (H : ℝ)) else b₀
      let uM : ℝ := if (j : ℝ) / (H : ℝ) ≤ tStar then uMinus ((j : ℝ) / (H : ℝ)) else b₀
      have hpu_props : 0 ≤ pP ∧ pP ≤ 1 ∧ 0 ≤ pM ∧ pM ≤ 1 ∧
          q < uP ∧ uP ≤ 1 ∧ q < uM ∧ uM ≤ 1 ∧
          (κ * pP * (g / 2)) * (1 - q / uP) + (κ * pM * (g / 2)) * (1 - q / uM) ≤ a := by
        by_cases hjτ : (j : ℝ) / (H : ℝ) ≤ tStar
        · have hj_mem : (j : ℝ) / (H : ℝ) ∈ Set.Icc 0 tStar := ⟨div_nonneg (Nat.cast_nonneg j) hHpos.le, hjτ⟩
          obtain ⟨huPq, huP1, huMq, huM1, hpP0, hpP1, hpM0, hpM1, hroom⟩ := hcurve _ hj_mem
          dsimp only [pP, pM, uP, uM]
          simp only [hjτ, ↓reduceIte]
          refine ⟨hpP0, hpP1, hpM0, hpM1, huPq, huP1, huMq, huM1, ?_⟩
          have hrew : (κ * pPlus ((j : ℝ) / (H : ℝ)) * (g / 2)) * (1 - q / uPlus ((j : ℝ) / (H : ℝ))) +
              (κ * pMinus ((j : ℝ) / (H : ℝ)) * (g / 2)) * (1 - q / uMinus ((j : ℝ) / (H : ℝ))) =
              κ * (1 - a) * (pPlus ((j : ℝ) / (H : ℝ)) * (1 - q / uPlus ((j : ℝ) / (H : ℝ)))) / 2 +
              κ * (1 - a) * (pMinus ((j : ℝ) / (H : ℝ)) * (1 - q / uMinus ((j : ℝ) / (H : ℝ)))) / 2 := by
            dsimp only [g]; ring
          linarith
        · dsimp only [pP, pM, uP, uM]
          simp only [hjτ, ↓reduceIte]
          refine ⟨(lt_trans hq_pos hb₀_gt_q).le, hb₀_lt1.le, (lt_trans hq_pos hb₀_gt_q).le, hb₀_lt1.le,
            hb₀_gt_q, hb₀_lt1.le, hb₀_gt_q, hb₀_lt1.le, ?_⟩
          have heq : (κ * b₀ * (g / 2)) * (1 - q / b₀) + (κ * b₀ * (g / 2)) * (1 - q / b₀) = a := by
            dsimp only [b₀, g, q]
            have hg' : 1 - a ≠ 0 := hg_pos.ne'
            field_simp [hκ_pos.ne', hg']; ring
          exact le_of_eq heq
      obtain ⟨hpP0, hpP1, hpM0, hpM1, huPq, huP1, huMq, huM1, hroom⟩ := hpu_props
      -- Build the full 3-parcel step and pass to `activeParcels` via `ListDom` (`RealTreeOK_mono`).
      -- Wait: `activeParcels H t b_target j L` is a sublist of `L`, so apply `RealTreeOK_mono`?
      -- Even simpler: give each active parcel its corresponding 1-element split directly!
      let fullSplits : List (List (ℝ × ℝ)) := [[(a, 0)], [(g / 2, pP)], [(g / 2, pM)]]
      have hfull_val : List.Forall₂ (fun p parts => ValidParcelSplit p.1 parts)
          [(a, 0), (g / 2, xP), (g / 2, xM)] fullSplits :=
        .cons ⟨fun wp hwp => by simp only [List.mem_singleton] at hwp; rw [hwp]; exact ⟨ha0.le, le_rfl, zero_le_one⟩, by simp⟩
          (.cons ⟨fun wp hwp => by simp only [List.mem_singleton] at hwp; rw [hwp]; exact ⟨by linarith, hpP0, hpP1⟩, by simp⟩
            (.cons ⟨fun wp hwp => by simp only [List.mem_singleton] at hwp; rw [hwp]; exact ⟨by linarith, hpM0, hpM1⟩, by simp⟩ .nil))
      have hdom_act : ListDom (activeParcels H t b_target j [(a, 0), (g / 2, xP), (g / 2, xM)])
          [(a, 0), (g / 2, xP), (g / 2, xM)] := by
        clear hinv hS_le
        have haux : ∀ L : List (ℝ × ℝ), (∀ p ∈ L, 0 ≤ p.1) → ListDom (activeParcels H t b_target j L) L := by
          intro L hnn
          induction L with
          | nil => rw [activeParcels_nil]; exact .nil
          | cons p rest ihL =>
            have hp0 := hnn p List.mem_cons_self
            have hrest := ihL fun q hq => hnn q (List.mem_cons_of_mem p hq)
            by_cases ha : isActiveParcel H t b_target j p
            · rw [activeParcels_cons_pos ha]; exact .cons hp0 le_rfl le_rfl hrest
            · rw [activeParcels_cons_neg ha]; exact .drop hp0 hrest
        exact haux _ hnn_L
      obtain ⟨splits, hval, hdom_ord, hdom_jump⟩ := ListDom.scale_splits hκ_pos.le hdom_act hfull_val
      refine ⟨hS_le, fun _ => ⟨splits, hval, ?_, ?_⟩⟩
      · -- Ordinary child via `hdom_ord` + `ih`
        have hord_full : ordStepParcels H [(a, 0), (g / 2, xP), (g / 2, xM)] fullSplits =
            [(a, 0), (g / 2, xP + pP / (H : ℝ)), (g / 2, xM + pM / (H : ℝ))] := by
          simp [ordStepParcels, fullSplits]
        rw [hord_full] at hdom_ord
        refine RealTreeOK_mono (t₁ := t) (b₁ := b_target) hκ_pos.le le_rfl (fun _ _ => le_rfl)
          (fun _ _ _ _ hx ha => by unfold isActiveParcel at *; linarith only [hx, ha])
          (Nat.le_of_succ_le hrem) hdom_ord ?_
        refine ih (Nat.le_of_succ_le hrem) (xP + pP / (H : ℝ)) (xM + pM / (H : ℝ)) ?_
        rw [hj1]
        by_cases hj1τ : ((j + 1 : ℕ) : ℝ) / (H : ℝ) ≤ tStar
        · have hjτ : (j : ℝ) / (H : ℝ) ≤ tStar := le_trans (div_le_div_of_nonneg_right (by push_cast; linarith) hHpos.le) hj1τ
          simp only [hj1τ, ↓reduceIte]
          simp only [hjτ, ↓reduceIte] at hinv
          obtain ⟨hrP, hrM⟩ := hstep_riem j hj1τ
          dsimp only [pP, pM]; simp only [hjτ, ↓reduceIte]
          have hrew : ((j + 1 : ℕ) : ℝ) / (H : ℝ) * ε_riem = (j : ℝ) / (H : ℝ) * ε_riem + ε_riem / (H : ℝ) := by
            push_cast; ring
          constructor <;> linarith [hinv.1, hinv.2]
        · simp only [hj1τ, ↓reduceIte]
          by_cases hjτ : (j : ℝ) / (H : ℝ) ≤ tStar
          · -- Straddling step: `j / H ≤ tStar < (j + 1) / H`
            simp only [hjτ, ↓reduceIte] at hinv
            push Not at hj1τ
            have hdiff : tStar - (j : ℝ) / (H : ℝ) ≤ 1 / (H : ℝ) := by
              have hrew : ((j + 1 : ℕ) : ℝ) / (H : ℝ) = (j : ℝ) / (H : ℝ) + 1 / (H : ℝ) := by push_cast; ring
              linarith
            obtain ⟨hsP, hsM⟩ := hstraddle (div_nonneg (Nat.cast_nonneg j) hHpos.le) hjτ hdiff
            have hj_le1 : (j : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hHpos).mpr (Nat.cast_le.mpr hj_le)
            have hjε : (j : ℝ) / (H : ℝ) * ε_riem ≤ ε_riem := by nlinarith
            have hPhiP_star : PhiP tStar = bInit - (1 - tStar) * b₀ := by
              dsimp only [PhiP]; rw [huP_end]
            have hPhiM_star : PhiM tStar = bInit - (1 - tStar) * b₀ := by
              dsimp only [PhiM]; rw [huM_end]
            have h1mt : (1 - tStar) * b₀ ≤ (1 - ((j + 1 : ℕ) : ℝ) / (H : ℝ)) * b₀ + 1 / (H : ℝ) := by
              have h1 : 1 - tStar ≤ 1 - ((j + 1 : ℕ) : ℝ) / (H : ℝ) + 1 / (H : ℝ) := by
                have hrew : ((j + 1 : ℕ) : ℝ) / (H : ℝ) = (j : ℝ) / (H : ℝ) + 1 / (H : ℝ) := by push_cast; ring
                linarith
              have h2 : (1 - tStar) * b₀ ≤ (1 - ((j + 1 : ℕ) : ℝ) / (H : ℝ) + 1 / (H : ℝ)) * b₀ :=
                mul_le_mul_of_nonneg_right h1 (lt_trans hq_pos hb₀_gt_q).le
              have h3 : (1 / (H : ℝ)) * b₀ ≤ 1 / (H : ℝ) := by
                have := mul_le_mul_of_nonneg_left hb₀_lt1.le (div_nonneg zero_le_one hHpos.le)
                linarith
              linarith
            have hpP_div : 0 ≤ pP / (H : ℝ) := div_nonneg hpP0 hHpos.le
            have hpM_div : 0 ≤ pM / (H : ℝ) := div_nonneg hpM0 hHpos.le
            have h2H : (2 : ℝ) / (H : ℝ) = 1 / (H : ℝ) + 1 / (H : ℝ) := by ring
            constructor
            · linarith only [hinv.1, hsP, hjε, hPhiP_star, h1mt, hpP_div, h2H]
            · linarith only [hinv.2, hsM, hjε, hPhiM_star, h1mt, hpM_div, h2H]
          · -- Already past `tStar`: constant `pP = pM = b₀`
            simp only [hjτ, ↓reduceIte] at hinv
            dsimp only [pP, pM]; simp only [hjτ, ↓reduceIte]
            have hrew : (1 - ((j + 1 : ℕ) : ℝ) / (H : ℝ)) * b₀ =
                (1 - (j : ℝ) / (H : ℝ)) * b₀ - b₀ / (H : ℝ) := by push_cast; ring
            constructor <;> linarith only [hinv.1, hinv.2, hrew]
      · -- Jump child enters `restartMode` at `(rem, 1)` via `hdom_jump` + `ListDom.zero`
        have hjump_full : jumpStepParcels κ [(a, 0), (g / 2, xP), (g / 2, xM)] fullSplits =
            [(0, 0), (κ * pP * (g / 2), xP), (κ * pM * (g / 2), xM)] := by
          simp [jumpStepParcels, fullSplits]
        rw [hjump_full] at hdom_jump
        let B : List (ℝ × ℝ × ℝ) := [(κ * pP * (g / 2), xP, uP), (κ * pM * (g / 2), xM, uM)]
        have hdom_drop : ListDom [(0, (0 : ℝ)), (κ * pP * (g / 2), xP), (κ * pM * (g / 2), xM)]
            (B.map fun b => (b.1, b.2.1)) := by
          dsimp only [B]
          exact .zero (.cons (by positivity) le_rfl le_rfl (.cons (by positivity) le_rfl le_rfl .nil))
        refine RealTreeOK_mono (t₁ := t) (b₁ := b_target) hκ_pos.le le_rfl (fun _ _ => le_rfl)
          (fun _ _ _ _ hx ha => by unfold isActiveParcel at *; linarith only [hx, ha])
          (Nat.le_of_succ_le hrem) hdom_jump ?_
        refine RealTreeOK_mono (t₁ := t) (b₁ := b_target) hκ_pos.le le_rfl (fun _ _ => le_rfl)
          (fun _ _ _ _ hx ha => by unfold isActiveParcel at *; linarith only [hx, ha])
          (Nat.le_of_succ_le hrem) hdom_drop ?_
        refine realTreeOK_restart_feasible hκ_gt1 hH (by linarith only [ha0, ha_plus]) (by linarith only [hκ_pos, hS]) (Nat.le_of_succ_le hrem) B ?_ ?_ ?_
        · intro b hb
          simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hb
          have hrem_eq : (rem : ℝ) / (H : ℝ) = 1 - (j : ℝ) / (H : ℝ) - 1 / (H : ℝ) := by
            have : (j : ℝ) + (rem : ℝ) + 1 = (H : ℝ) := by
              have : j + rem + 1 = H := by dsimp only [j]; omega
              exact_mod_cast this
            field_simp [hHpos.ne']; linarith
          have hj_le1 : (j : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hHpos).mpr (Nat.cast_le.mpr hj_le)
          have hJ_sub : ((J - 1 - 1 : ℕ) : ℝ) / (H : ℝ) ≤ ((J : ℝ) - 1) / (H : ℝ) := by
            apply div_le_div_of_nonneg_right _ hHpos.le
            have h1 : J - 1 - 1 ≤ J - 1 := Nat.sub_le _ 1
            have h1R : ((J - 1 - 1 : ℕ) : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
            have h2 : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by simpa using Nat.cast_sub hJ
            linarith only [h1R, h2]
          have hJ3_a : 1 / (H : ℝ) + ((J : ℝ) - 1) / (H : ℝ) ≤ ((J + 3 : ℕ) : ℝ) / (H : ℝ) := by
            rw [← add_div]; apply div_le_div_of_nonneg_right _ hHpos.le; push_cast; linarith only []
          have hJ3_b : 2 / (H : ℝ) + 1 / (H : ℝ) + ((J : ℝ) - 1) / (H : ℝ) ≤ ((J + 3 : ℕ) : ℝ) / (H : ℝ) := by
            rw [← add_div, ← add_div]; apply div_le_div_of_nonneg_right _ hHpos.le; push_cast; linarith only []
          have hu1_b₀ : (1 / (H : ℝ)) * b₀ ≤ 1 / (H : ℝ) := by
            have := mul_le_mul_of_nonneg_left hb₀_lt1.le (div_nonneg zero_le_one hHpos.le); linarith only [this]
          have hexp_b₀ : (1 - (j : ℝ) / (H : ℝ) - 1 / (H : ℝ)) * b₀ =
              (1 - (j : ℝ) / (H : ℝ)) * b₀ - (1 / (H : ℝ)) * b₀ := by ring
          rcases hb with rfl | rfl
          · refine ⟨by positivity, huPq, huP1, fun _ => ?_⟩
            by_cases hjτ : (j : ℝ) / (H : ℝ) ≤ tStar
            · simp only [hjτ, ↓reduceIte] at hinv
              have huP_eq : uP = uPlus ((j : ℝ) / (H : ℝ)) := by dsimp only [uP]; simp only [hjτ, ↓reduceIte]
              rw [huP_eq, hrem_eq]
              have hinv1 : bInit - (1 - (j : ℝ) / (H : ℝ)) * uPlus ((j : ℝ) / (H : ℝ)) -
                  (j : ℝ) / (H : ℝ) * ε_riem ≤ xP := hinv.1
              have hjε : (j : ℝ) / (H : ℝ) * ε_riem ≤ ε_riem := by nlinarith only [hj_le1, hε]
              have hu1_div : (1 / (H : ℝ)) * uPlus ((j : ℝ) / (H : ℝ)) ≤ 1 / (H : ℝ) := by
                have := mul_le_mul_of_nonneg_left (huP_eq ▸ huP1) (div_nonneg zero_le_one hHpos.le); linarith only [this]
              have hexp : (1 - (j : ℝ) / (H : ℝ) - 1 / (H : ℝ)) * uPlus ((j : ℝ) / (H : ℝ)) =
                  (1 - (j : ℝ) / (H : ℝ)) * uPlus ((j : ℝ) / (H : ℝ)) - (1 / (H : ℝ)) * uPlus ((j : ℝ) / (H : ℝ)) := by ring
              dsimp only [b_target]; linarith only [hinv1, hjε, hu1_div, hJ3_a, hJ_sub, hexp]
            · simp only [hjτ, ↓reduceIte] at hinv
              have huP_eq : uP = b₀ := by dsimp only [uP]; simp only [hjτ, ↓reduceIte]
              rw [huP_eq, hrem_eq]
              dsimp only [b_target]; linarith only [hinv.1, hu1_b₀, hJ3_b, hJ_sub, hexp_b₀]
          · refine ⟨by positivity, huMq, huM1, fun _ => ?_⟩
            by_cases hjτ : (j : ℝ) / (H : ℝ) ≤ tStar
            · simp only [hjτ, ↓reduceIte] at hinv
              have huM_eq : uM = uMinus ((j : ℝ) / (H : ℝ)) := by dsimp only [uM]; simp only [hjτ, ↓reduceIte]
              rw [huM_eq, hrem_eq]
              have hinv2 : bInit - (1 - (j : ℝ) / (H : ℝ)) * uMinus ((j : ℝ) / (H : ℝ)) -
                  (j : ℝ) / (H : ℝ) * ε_riem ≤ xM := hinv.2
              have hjε : (j : ℝ) / (H : ℝ) * ε_riem ≤ ε_riem := by nlinarith only [hj_le1, hε]
              have hu1_div : (1 / (H : ℝ)) * uMinus ((j : ℝ) / (H : ℝ)) ≤ 1 / (H : ℝ) := by
                have := mul_le_mul_of_nonneg_left (huM_eq ▸ huM1) (div_nonneg zero_le_one hHpos.le); linarith only [this]
              have hexp : (1 - (j : ℝ) / (H : ℝ) - 1 / (H : ℝ)) * uMinus ((j : ℝ) / (H : ℝ)) =
                  (1 - (j : ℝ) / (H : ℝ)) * uMinus ((j : ℝ) / (H : ℝ)) - (1 / (H : ℝ)) * uMinus ((j : ℝ) / (H : ℝ)) := by ring
              dsimp only [b_target]; linarith only [hinv2, hjε, hu1_div, hJ3_a, hJ_sub, hexp]
            · simp only [hjτ, ↓reduceIte] at hinv
              have huM_eq : uM = b₀ := by dsimp only [uM]; simp only [hjτ, ↓reduceIte]
              rw [huM_eq, hrem_eq]
              dsimp only [b_target]; linarith only [hinv.2, hu1_b₀, hJ3_b, hJ_sub, hexp_b₀]
        · simp only [B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hκg : 0 < κ * (g / 2) := mul_pos hκ_pos (by linarith only [hg_pos])
          have h1 : κ * pP * (g / 2) ≤ κ * (g / 2) := by nlinarith only [hκg, hpP1]
          have h2 : κ * pM * (g / 2) ≤ κ * (g / 2) := by nlinarith only [hκg, hpM1]
          have h3 : κ * g ≤ κ := by dsimp only [g]; nlinarith only [hκ_pos, ha0]
          linarith only [h1, h2, h3, hS]
        · simp only [B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact hroom.trans ha_plus
  -- Root step: split `[(1, 0)]` into `[(a, 0), (g / 2, pPlus 0), (g / 2, pMinus 0)]`?
  -- Even cleaner: at root `[(1, 0)]` (depth `0`, `rem = H`), split `1` into `(a, 0), (g/2, pPlus 0), (g/2, pMinus 0)`
  -- OR simply observe `hpre H le_rfl 0 0` works from `[(a, 0), (g / 2, 0), (g / 2, 0)]`, and at `rem = H`
  -- any split of `[(a, 0), (g / 2, 0), (g / 2, 0)]` is ALSO a valid split of `[(1, 0)]` (concatenating the parts)!
  have hroot_3 := hpre H le_rfl 0 0 (by
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, htStar_pos.le, ↓reduceIte, hPhiP0, hPhiM0, zero_mul, sub_zero, le_rfl, and_self])
  exact realTreeOK_root_merge3 hH (by linarith) (by linarith) (by dsimp only [g]; ring) hroot_3

/-- **Parameterized Strict Gain Lift (`DY` §4 & `DX` §3–4)**:
    Any parameter tuple `(d, K, Δ)` satisfying the two-curve hypotheses gives the strict lower bound
    `b₀ + Δ < normCritExp W₀ ε hε0 hε1`. -/
private theorem commonCopyDMC_strict_gain_of_params
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    {d K Δ : ℝ}
    (ha_lt : alphaPack W₀ < 1 - 1 / kappa W₀)
    (hd0 : 0 < d) (hK0 : 0 < K) (hΔ0 : 0 < Δ)
    (hd_le : d ≤ alphaPack W₀ * (1 / kappa W₀) / 2)
    (hlo_gt_q : 1 / kappa W₀ < (1 / kappa W₀) / (1 - alphaPack W₀) - 2 * (d / 4))
    (hhi_lt1 : (1 / kappa W₀) / (1 - alphaPack W₀) + 3 * (d / 4) < 1)
    (hphi_lb : alphaPack W₀ / 2 ≤ 1 - (1 / kappa W₀) / ((1 / kappa W₀) / (1 - alphaPack W₀) - 2 * (d / 4)))
    (hK_curv : K * ((1 / kappa W₀) / (1 - alphaPack W₀) + 3 * (d / 4)) ^ 2 ≤ 1 / kappa W₀)
    (hKR_a : K * (d / 4) ^ 2 / alphaPack W₀ ≤ d / 12)
    (hp_lo : 0 < (1 / kappa W₀) / (1 - alphaPack W₀) - 2 * (d / 4) - 4 * d / (3 * alphaPack W₀))
    (hp_hi : (1 / kappa W₀) / (1 - alphaPack W₀) + 3 * (d / 4) + 4 * d / (3 * alphaPack W₀) < 1)
    (hgain : (alphaPack W₀ + Δ / (1 / kappa W₀)) * Δ < K * d ^ 2 / 180) :
    (1 / kappa W₀) / (1 - alphaPack W₀) + Δ < normCritExp W₀ ε hε0 hε1 := by
  have hκ_gt2 : 2 < kappa W₀ := by
    have : (2 : ℝ) ≤ (disjointSupportCount W₀ : ℝ) := by exact_mod_cast hr
    linarith
  have ha_pos : 0 < alphaPack W₀ := alphaPack_pos W₀ hr
  have hq_pos : 0 < 1 / kappa W₀ := div_pos one_pos (kappa_pos W₀)
  let q : ℝ := 1 / kappa W₀
  let b₀ : ℝ := q / (1 - alphaPack W₀)
  have hD : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  -- If `t ≥ 1`, `normCritExp = t ≥ 1 > b₀ + Δ` immediately!
  by_cases ht1 : normSpParam W₀ ε hε0 hε1 ≤ 1
  · obtain ⟨uP, uM, pP, pM, bInit, hb_gt, huP0, huM0, huPe, huMe, hpPc, hpMc, hPhiPc, hPhiMc, hPhid, hcurv⟩ :=
      exists_twoCurve_family hκ_gt2 ha_pos ha_lt hd0 hK0 hΔ0 hd_le hlo_gt_q hhi_lt1
        hphi_lb hK_curv hKR_a hp_lo hp_hi hgain
    let gap : ℝ := bInit - (b₀ + Δ)
    have hgap : 0 < gap := sub_pos.mpr hb_gt
    let ε_riem : ℝ := gap / 4
    have hεr : 0 < ε_riem := by positivity
    -- Choose small `e` so that `15 * e / D + 4 * e < gap / 4`, and `H` large enough that `1 / H < δ` and `(J + 3) / H < gap / 4`.
    have he_bd_pos : 0 < min (1 / 100 : ℝ) (gap / (4 * (15 / (-Real.log ε) + 5))) :=
      lt_min (by norm_num) (div_pos hgap (by positivity))
    obtain ⟨e, he_posR, he_lt_min⟩ := exists_rat_btwn he_bd_pos
    have he_pos : 0 < e := Rat.cast_pos.mp he_posR
    have he_small : e < 1 / 100 := by
      have h1 : (e : ℝ) < 1 / 100 := lt_of_lt_of_le he_lt_min (min_le_left _ _)
      have h2 : (e : ℝ) < ((1 / 100 : ℚ) : ℝ) := by push_cast; exact h1
      exact Rat.cast_lt.mp h2
    let S_min : ℕ := max 3 (Nat.ceil (kappa W₀))
    -- Pick `δ` FIRST from `realTreeOK_of_twoCurve_family`, independently of `P`.
    obtain ⟨δ, hδ_pos, htree_of_H⟩ := realTreeOK_of_twoCurve_family
      (a_plus := alphaPack W₀) (t := normSpParam W₀ ε hε0 hε1) (S := kappa W₀)
      hκ_gt2 ha_pos ha_lt le_rfl le_rfl huP0 huM0 huPe huMe hpPc hpMc hPhiPc hPhiMc hPhid hcurv hεr
    let H_min : ℕ := Nat.ceil (1 / δ) + 1
    obtain ⟨P, _, hS_ge, hJ_ge, hH_ge, ha_plus_lt1⟩ := exists_DQParams_commonCopy_custom W₀ hε0 hε1 hr hκ hfull
      e he_pos he_small 1 S_min 1 H_min 1 (by linarith)
    have hH_δ : 1 / (P.H : ℝ) < δ := by
      have h1 : 1 / δ < (P.H : ℝ) := by
        have hceil := Nat.le_ceil (1 / δ)
        have hle : (Nat.ceil (1 / δ) + 1 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hH_ge
        linarith
      rw [div_lt_iff₀ (Nat.cast_pos.mpr P.H_pos)]
      have h2 := (div_lt_iff₀ hδ_pos).mp h1
      linarith
    have htree_base := htree_of_H P.H P.J P.H_pos P.hJ_pos hH_δ
    have ha_le_ap : alphaPack W₀ ≤ (P.a_plus : ℝ) := by
      have := P.ha_plus_ge; rwa [commonCopyDMC_alphaPack W₀ hε0 hε1] at this
    have hκ_le_S : kappa W₀ ≤ (P.S_int : ℝ) := by
      have h1 : Nat.ceil (kappa W₀) ≤ P.S_int := le_trans (le_max_right 3 _) hS_ge
      exact (Nat.le_ceil (kappa W₀)).trans (Nat.cast_le.mpr h1)
    have htree_P : RealTreeOK (kappa W₀) (P.a_plus : ℝ) (normSpParam W₀ ε hε0 hε1)
        (bInit - ε_riem - ((P.J + 3 : ℕ) : ℝ) / (P.H : ℝ)) P.H P.J (fun _ => (P.S_int : ℝ)) P.H 0 [(1, 0)] :=
      RealTreeOK_mono (kappa_pos W₀).le ha_le_ap (fun _ _ => hκ_le_S)
        (fun _ _ _ _ hx ha => by unfold isActiveParcel at *; linarith)
        le_rfl (ListDom.refl (by simp)) htree_base
    have hJ3H_le : ((P.J + 3 : ℕ) : ℝ) / (P.H : ℝ) ≤ 4 * (e : ℝ) := by
      have hdq2a : (P.C_int : ℝ) * ((P.J : ℝ) + 1) * (P.h : ℝ) ≤ (e : ℝ) := by
        have := Rat.cast_le (K := ℝ).mpr P.hDQ2_a; simpa [DQParams.h] using this
      have hC1 : (1 : ℝ) ≤ (P.C_int : ℝ) := by
        have := P.hC_int; have := (commonCopyDMC W₀ ε hε0 hε1).L_nonneg
        have := R0_nonneg (commonCopyDMC W₀ ε hε0 hε1)
        have : (0 : ℝ) ≤ (Fintype.card (X ⊕ X) : ℝ) + (Fintype.card (Option Y) : ℝ) := by positivity
        linarith
      have hh_eq : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
      rw [hh_eq] at hdq2a
      have hJ1 : (1 : ℝ) ≤ (P.J : ℝ) := by exact_mod_cast P.hJ_pos
      have h1 : ((P.J + 3 : ℕ) : ℝ) ≤ 4 * ((P.C_int : ℝ) * ((P.J : ℝ) + 1)) := by
        push_cast; nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg zero_le_one (Nat.cast_pos.mpr P.H_pos).le)
      have hrew1 : ((P.J + 3 : ℕ) : ℝ) * (1 / (P.H : ℝ)) = ((P.J + 3 : ℕ) : ℝ) / (P.H : ℝ) := by ring
      linarith
    have he_gap : 15 * (e : ℝ) / (-Real.log ε) + 4 * (e : ℝ) < gap / 4 := by
      have h1 : (e : ℝ) < gap / (4 * (15 / (-Real.log ε) + 5)) := lt_of_lt_of_le he_lt_min (min_le_right _ _)
      have hden : 0 < 4 * (15 / (-Real.log ε) + 5) := by positivity
      have h2 := (lt_div_iff₀ hden).mp h1
      have hrew : 15 * (e : ℝ) / (-Real.log ε) + 4 * (e : ℝ) = (e : ℝ) * (15 / (-Real.log ε) + 4) := by ring
      nlinarith
    have hb_target_nn : 0 ≤ bInit - ε_riem - ((P.J + 3 : ℕ) : ℝ) / (P.H : ℝ) := by
      have hb₀_nn : 0 ≤ b₀ := div_nonneg hq_pos.le (by linarith)
      have h15e : 0 ≤ 15 * (e : ℝ) / (-Real.log ε) := by positivity
      dsimp only [ε_riem, gap] at *
      linarith only [hb₀_nn, hΔ0, hgap, hJ3H_le, he_gap, h15e]
    have hb_target_le1 : bInit - ε_riem - ((P.J + 3 : ℕ) : ℝ) / (P.H : ℝ) ≤ 1 := by
      by_contra hgt1
      push Not at hgt1
      exact RealTreeOK_not_gt_one P.H_pos P.hJ_pos ht1 ha_plus_lt1 hgt1 htree_P
    have hT_ge := le_realTreeVal_of_ok hb_target_nn hb_target_le1 htree_P
    have happrox := (commonCopyDMC_normCritExp_approx_realTreeVal W₀ hε0 hε1 hr hκ hfull ht1 P).1
    dsimp only [ε_riem, gap, b₀, q] at *
    linarith
  · push Not at ht1
    have hEq := commonCopyDMC_criticalExp_eq_sp_of_ge_one W₀ hε0 hε1 hr hκ hfull ht1.le
    have hnorm : normCritExp W₀ ε hε0 hε1 = normSpParam W₀ ε hε0 hε1 := by
      unfold normCritExp normSpParam; rw [hEq]
    rw [hnorm]
    have hΔ_lt : b₀ + Δ < 1 := by
      -- Since `(a + Δ / q) * Δ < K * d^2 / 180` and `K * R^2 / a ≤ d / 12`, `Δ < d / 4 = R`, so `b₀ + Δ < b₀ + 3 R < 1`.
      have hKR : K * (d / 4) ^ 2 ≤ d / 12 * alphaPack W₀ := (div_le_iff₀ ha_pos).mp hKR_a
      have h1 : alphaPack W₀ * Δ < K * d ^ 2 / 180 := by
        have hpos : 0 < (Δ / q) * Δ := by positivity
        have hexp : (alphaPack W₀ + Δ / q) * Δ = alphaPack W₀ * Δ + (Δ / q) * Δ := by ring
        dsimp only [q] at hpos hexp
        linarith only [hgain, hpos, hexp]
      have h2 : K * d ^ 2 / 180 ≤ alphaPack W₀ * (d / 4) := by
        have had : 0 < alphaPack W₀ * d := mul_pos ha_pos hd0
        linarith only [hKR, had]
      have hΔ_lt_R : Δ < d / 4 := lt_of_mul_lt_mul_left (by linarith only [h1, h2]) ha_pos.le
      dsimp only [b₀, q] at hhi_lt1 ⊢
      linarith only [hΔ_lt_R, hhi_lt1, hd0]
    linarith only [hΔ_lt, ht1]

/-- **`DY` (3) General Strict Gain Over Static Mixing**:
    For every common-copy channel with `2 ≤ r < κ`, full active base outputs, and `a < 1 - q`,
    setting `b₀ = q / (1 - a)`, `d = a * q * (1 - b₀) / 2`, `R = d / 4`, `K = q / (b₀ + 3 * R)^2`,
    we have `b₀ + K * d^2 / (200 * a) < normCritExp W₀ ε hε0 hε1`. -/
theorem commonCopyDMC_strict_gain_DY {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    (ha_lt : alphaPack W₀ < 1 - 1 / kappa W₀) :
    let q : ℝ := 1 / kappa W₀
    let a : ℝ := alphaPack W₀
    let b₀ : ℝ := q / (1 - a)
    let d : ℝ := a * q * (1 - b₀) / 2
    let R : ℝ := d / 4
    let K : ℝ := q / (b₀ + 3 * R) ^ 2
    b₀ + K * d ^ 2 / (200 * a) < normCritExp W₀ ε hε0 hε1 := by
  have hκ_gt2 : 2 < kappa W₀ := by
    have : (2 : ℝ) ≤ (disjointSupportCount W₀ : ℝ) := by exact_mod_cast hr
    linarith
  have ha0 : 0 < alphaPack W₀ := alphaPack_pos W₀ hr
  let q : ℝ := 1 / kappa W₀
  let a : ℝ := alphaPack W₀
  let b₀ : ℝ := q / (1 - a)
  let d : ℝ := a * q * (1 - b₀) / 2
  let R : ℝ := d / 4
  let K : ℝ := q / (b₀ + 3 * R) ^ 2
  let Δ : ℝ := K * d ^ 2 / (200 * a)
  have hq0 : 0 < q := div_pos one_pos (kappa_pos W₀)
  have hq_lt_half : q < 1 / 2 := by
    dsimp only [q]; rw [div_lt_div_iff₀ (kappa_pos W₀) (by norm_num : (0 : ℝ) < 2)]; linarith
  have ha_lt1 : a < 1 := by linarith
  have h1ma_pos : 0 < 1 - a := by linarith
  have hb₀_gt_q : q < b₀ := by dsimp only [b₀]; rw [lt_div_iff₀ h1ma_pos]; nlinarith
  have hb₀_lt1 : b₀ < 1 := by dsimp only [b₀]; rw [div_lt_one h1ma_pos]; linarith
  have hd0 : 0 < d := by dsimp only [d]; positivity
  have hR0 : 0 < R := by dsimp only [R]; positivity
  have hK0 : 0 < K := by dsimp only [K]; positivity
  have hΔ0 : 0 < Δ := by dsimp only [Δ]; positivity
  have hd_le : d ≤ a * q / 2 := by
    have hb₀0 : 0 < b₀ := lt_trans hq0 hb₀_gt_q
    have haq0 : 0 < a * q := mul_pos ha0 hq0
    dsimp only [d]; nlinarith only [haq0, hb₀0]
  have hcurv_loc : q / (1 - a / 2) ≤ b₀ - 2 * R := by
    have h1 := RateChecks.Endpoint.local_curvature ha0 ha_lt1 hq0
    dsimp only [b₀, R]; linarith
  have hlo_gt_q : q < b₀ - 2 * R := by
    have h1 : q < q / (1 - a / 2) := by
      rw [lt_div_iff₀ (by linarith : 0 < 1 - a / 2)]; nlinarith
    linarith
  have hhi_lt1 : b₀ + 3 * R < 1 := by
    have h1 : 3 * R = (3 * a * q / 8) * (1 - b₀) := by dsimp only [R, d]; ring
    have h2 : 3 * a * q / 8 < 1 := by nlinarith
    nlinarith
  have hphi_lb : a / 2 ≤ 1 - q / (b₀ - 2 * R) := by
    have hden1 : 0 < q / (1 - a / 2) := div_pos hq0 (by linarith)
    have h1 : q / (b₀ - 2 * R) ≤ q / (q / (1 - a / 2)) :=
      div_le_div_of_nonneg_left hq0.le hden1 hcurv_loc
    have h2 : q / (q / (1 - a / 2)) = 1 - a / 2 := by field_simp [hq0.ne']
    linarith
  have hK_curv : K * (b₀ + 3 * R) ^ 2 ≤ q := by
    dsimp only [K]
    rw [div_mul_cancel₀ _ (pow_pos (by linarith) 2).ne']
  have hK_le_invq : K ≤ 1 / q := by
    dsimp only [K]
    have hsq : q ^ 2 ≤ (b₀ + 3 * R) ^ 2 := by nlinarith
    calc q / (b₀ + 3 * R) ^ 2
        ≤ q / q ^ 2 := div_le_div_of_nonneg_left hq0.le (sq_pos_of_pos hq0) hsq
      _ = 1 / q := by field_simp [hq0.ne']
  have hKR_a : K * R ^ 2 / a ≤ d / 12 := by
    have h1 : K * R ^ 2 ≤ (1 / q) * (d / 4) ^ 2 := mul_le_mul_of_nonneg_right hK_le_invq (sq_nonneg _)
    have h2 : (1 / q) * (d / 4) ^ 2 = d * (d / (16 * q)) := by ring
    have h3 : d / (16 * q) ≤ a / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 32)]
      linarith
    have h4 : K * R ^ 2 ≤ d * (a / 32) := by nlinarith
    rw [div_le_iff₀ ha0]; nlinarith
  have h4d_eq : 4 * d / (3 * a) = 2 * q * (1 - b₀) / 3 := by
    dsimp only [d]
    rw [show 4 * (a * q * (1 - b₀) / 2) / (3 * a) = (a / a) * (2 * q * (1 - b₀) / 3) by ring,
      div_self ha0.ne', one_mul]
  have hp_lo : 0 < b₀ - 2 * R - 4 * d / (3 * a) := by
    rw [h4d_eq]
    have h1 : 2 * R ≤ a * q / 4 := by dsimp only [R]; linarith
    have h2 : a * q / 4 ≤ q / 4 := by nlinarith only [ha_lt1, hq0]
    have h3 : 2 * q * (1 - b₀) / 3 ≤ 2 * q / 3 := by nlinarith only [hb₀_gt_q, hq0]
    linarith only [h1, h2, h3, hb₀_gt_q, hq0]
  have hp_hi : b₀ + 3 * R + 4 * d / (3 * a) < 1 := by
    rw [h4d_eq]
    have h1 : 3 * R + 2 * q * (1 - b₀) / 3 = (3 * a * q / 8 + 2 * q / 3) * (1 - b₀) := by
      dsimp only [R, d]; ring
    have h2 : 3 * a * q / 8 + 2 * q / 3 < 1 := by nlinarith only [ha_lt1, hq_lt_half, ha0, hq0]
    nlinarith only [h1, h2, hb₀_lt1]
  have hΔ_le : Δ ≤ a * q / 800 := by
    dsimp only [Δ]
    have h1 : K * d ^ 2 ≤ (1 / q) * (a * q / 2) ^ 2 :=
      mul_le_mul hK_le_invq (by nlinarith only [hd0, hd_le, ha0, hq0]) (sq_nonneg d) (div_nonneg zero_le_one hq0.le)
    have h2 : (1 / q) * (a * q / 2) ^ 2 = a ^ 2 * q / 4 := by field_simp [hq0.ne']; ring
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 800)]
    linarith only [h1, h2]
  have hgain : (a + Δ / q) * Δ < K * d ^ 2 / 180 := by
    have hcg := RateChecks.Endpoint.copy_gain ha0 hq0 hΔ0 hΔ_le
    have hrew : (200 : ℝ) / 180 * a * Δ = K * d ^ 2 / 180 := by
      dsimp only [Δ]
      rw [show (200 : ℝ) / 180 * a * (K * d ^ 2 / (200 * a)) = (a / a) * (K * d ^ 2 / 180) by ring,
        div_self ha0.ne', one_mul]
    linarith only [hcg, hrew]
  exact commonCopyDMC_strict_gain_of_params W₀ hε0 hε1 hr hκ hfull ha_lt
    hd0 hK0 hΔ0 hd_le hlo_gt_q hhi_lt1 hphi_lb hK_curv hKR_a hp_lo hp_hi hgain

/-- **`DX` (1) Sharp Strict Gain for the Double-`K_k` Parameter Slice (`κ = k ≥ 4`, `α = 2 / k`)**:
    `1 / (k - 2) + 1 / (2000 * k^2) < normCritExp W₀ ε hε0 hε1`.
    At `k = 4`, this yields the flagship bound `1 / 2 + 1 / 32000 < β_4`! -/
theorem commonCopyDMC_strict_gain_DX {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : 2 ≤ disjointSupportCount W₀) (hκ : (disjointSupportCount W₀ : ℝ) < kappa W₀)
    (hfull : ∀ y : Y, y ∈ activeOptimalOutputs W₀)
    {k : ℝ} (hk4 : 4 ≤ k)
    (hκ_eq : kappa W₀ = k) (hα_eq : alphaPack W₀ = 2 / k) :
    1 / (k - 2) + 1 / (2000 * k ^ 2) < normCritExp W₀ ε hε0 hε1 := by
  have hk0 : 0 < k := by linarith
  have hk2 : 0 < k - 2 := by linarith
  let q : ℝ := 1 / k
  let a : ℝ := 2 / k
  let d : ℝ := 1 / k ^ 2
  let R : ℝ := d / 4
  let K : ℝ := k / 5
  let Δ : ℝ := 1 / (2000 * k ^ 2)
  have hq0 : 0 < q := by positivity
  have ha0 : 0 < a := by positivity
  have hd0 : 0 < d := by positivity
  have hK0 : 0 < K := by positivity
  have hΔ0 : 0 < Δ := by positivity
  have hb₀_eq : q / (1 - a) = 1 / (k - 2) := by
    dsimp only [q, a]; field_simp [hk0.ne', hk2.ne']
  have ha_lt : a < 1 - q := by
    dsimp only [a, q]; rw [lt_sub_iff_add_lt, ← add_div, div_lt_one hk0]; linarith
  have hd_le : d ≤ a * q / 2 := by
    dsimp only [d, a, q]; field_simp [hk0.ne']; exact le_rfl
  have hlo_gt_q : q < q / (1 - a) - 2 * R := by
    rw [hb₀_eq]; dsimp only [q, R, d]
    rw [lt_sub_iff_add_lt]
    have h1 : 1 / k + 2 * (1 / k ^ 2 / 4) = (2 * k + 1) / (2 * k ^ 2) := by field_simp [hk0.ne']; ring
    rw [h1, div_lt_div_iff₀ (by positivity) hk2]
    nlinarith
  have hhi_lt1 : q / (1 - a) + 3 * R < 1 := by
    rw [hb₀_eq]; dsimp only [R, d]
    have h1 : 1 / (k - 2) + 3 * (1 / k ^ 2 / 4) = (4 * k ^ 2 + 3 * k - 6) / (4 * k ^ 2 * (k - 2)) := by
      field_simp [hk0.ne', hk2.ne']; ring
    rw [h1, div_lt_one (by positivity)]
    nlinarith
  have hphi_lb : a / 2 ≤ 1 - q / (q / (1 - a) - 2 * R) := by
    have hcurv := RateChecks.Endpoint.local_curvature ha0 (by dsimp only [a]; rw [div_lt_one hk0]; linarith) hq0
    have h1 : q / (1 - a / 2) ≤ q / (1 - a) - 2 * R := by
      have h2R : 2 * R = a * q / 4 := by dsimp only [R, d, a, q]; field_simp [hk0.ne']
      linarith
    have hden : 0 < q / (1 - a / 2) := div_pos hq0 (by dsimp only [a]; rw [sub_pos, div_div, div_lt_one (by positivity)]; linarith)
    have h2 : q / (q / (1 - a) - 2 * R) ≤ q / (q / (1 - a / 2)) :=
      div_le_div_of_nonneg_left hq0.le hden h1
    have h3 : q / (q / (1 - a / 2)) = 1 - a / 2 := by field_simp [hq0.ne']
    linarith
  have hK_curv : K * (q / (1 - a) + 3 * R) ^ 2 ≤ q := by
    rw [hb₀_eq]; dsimp only [K, q, R, d]
    have hle : 1 / (k - 2) + 3 * (1 / k ^ 2 / 4) ≤ (2 + 3 / 16) / k := by
      have h1 : 1 / (k - 2) ≤ 2 / k := by rw [div_le_div_iff₀ hk2 hk0]; linarith
      have h2 : 3 * (1 / k ^ 2 / 4) ≤ (3 / 16) / k := by
        rw [show 3 * (1 / k ^ 2 / 4) = 3 / (4 * k ^ 2) by ring, div_le_div_iff₀ (by positivity) hk0]
        nlinarith
      rw [add_div]; linarith
    have hnn : 0 ≤ 1 / (k - 2) + 3 * (1 / k ^ 2 / 4) := by positivity
    have hsq : (1 / (k - 2) + 3 * (1 / k ^ 2 / 4)) ^ 2 ≤ ((2 + 3 / 16 : ℝ) / k) ^ 2 := by nlinarith
    calc k / 5 * (1 / (k - 2) + 3 * (1 / k ^ 2 / 4)) ^ 2
        ≤ k / 5 * ((2 + 3 / 16 : ℝ) / k) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (35 / 16 : ℝ) ^ 2 / (5 * k) := by field_simp [hk0.ne']; ring
      _ ≤ 1 / k := by rw [div_le_div_iff₀ (by positivity) hk0]; nlinarith
  have hKR_a : K * R ^ 2 / a ≤ d / 12 := by
    dsimp only [K, R, d, a]
    have hrew : (k / 5) * ((1 / k ^ 2) / 4) ^ 2 / (2 / k) = (1 / k ^ 2) / 160 := by
      field_simp [hk0.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  have h4d_eq : 4 * d / (3 * a) = 2 / (3 * k) := by
    dsimp only [d, a]; field_simp [hk0.ne']; ring
  have hp_lo : 0 < q / (1 - a) - 2 * R - 4 * d / (3 * a) := by
    rw [hb₀_eq, h4d_eq]; dsimp only [R, d]
    have h1 : 1 / k ≤ 1 / (k - 2) := div_le_div_of_nonneg_left zero_le_one hk2 (by linarith)
    have h2 : 2 * (1 / k ^ 2 / 4) ≤ 1 / (8 * k) := by
      rw [show 2 * (1 / k ^ 2 / 4) = 1 / (2 * k ^ 2) by ring, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : 1 / k - 1 / (8 * k) - 2 / (3 * k) = 5 / (24 * k) := by field_simp [hk0.ne']; ring
    have h4 : 0 < 5 / (24 * k) := by positivity
    linarith
  have hp_hi : q / (1 - a) + 3 * R + 4 * d / (3 * a) < 1 := by
    rw [hb₀_eq, h4d_eq]; dsimp only [R, d]
    have h1 : 1 / (k - 2) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have h2 : 3 * (1 / k ^ 2 / 4) ≤ 3 / 64 := by
      rw [show 3 * (1 / k ^ 2 / 4) = 3 / (4 * k ^ 2) by ring, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 : 2 / (3 * k) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hgain : (a + Δ / q) * Δ < K * d ^ 2 / 180 := by
    have hgs := RateChecks.Endpoint.gain_scale hk0
    have hrew : K * d ^ 2 / 180 = (1 / k ^ 2) ^ 2 / (900 * (1 / k)) := by
      dsimp only [K, d]; field_simp [hk0.ne']; ring
    rw [hrew]; exact hgs
  have hmain := commonCopyDMC_strict_gain_of_params W₀ hε0 hε1 hr hκ hfull
    (by rw [hα_eq, hκ_eq]; exact ha_lt)
    hd0 hK0 hΔ0
    (by rw [hα_eq, hκ_eq]; exact hd_le)
    (by rw [hα_eq, hκ_eq]; exact hlo_gt_q)
    (by rw [hα_eq, hκ_eq]; exact hhi_lt1)
    (by rw [hα_eq, hκ_eq]; exact hphi_lb)
    (by rw [hα_eq, hκ_eq]; exact hK_curv)
    (by rw [hα_eq]; exact hKR_a)
    (by rw [hα_eq, hκ_eq]; exact hp_lo)
    (by rw [hα_eq, hκ_eq]; exact hp_hi)
    (by rw [hα_eq, hκ_eq]; exact hgain)
  rw [hκ_eq, hα_eq] at hmain
  dsimp only [q, a] at hb₀_eq
  rw [hb₀_eq] at hmain
  exact hmain

end StrictGainDX

/-! ### 7. Explicit 16×13 Asymmetric Channel (`DZ`) and Uniform Double-`K_4` (`DW`) -/

section ExplicitAsymmetricDZ

/-- Integer numerators over `47` for the two disjoint `K_4` copies (`DZ` §1).
    Copy `c ∈ {0, 1}` uses vertices `4c + v` (`v ∈ {0..3}`) and edges `6c + e` (`e ∈ {0..5}`)
    ordered as the three perfect matchings `12, 34 | 13, 24 | 14, 23`. -/
def k4Num47 (i : Fin 8) (y : Fin 12) : ℕ :=
  if i.val / 4 = y.val / 6 then
    match i.val % 4, y.val % 6 with
    | 0, 0 => 4  | 0, 2 => 16 | 0, 4 => 27
    | 1, 0 => 6  | 1, 3 => 9  | 1, 5 => 32
    | 2, 1 => 27 | 2, 2 => 16 | 2, 5 => 4
    | 3, 1 => 32 | 3, 3 => 9  | 3, 4 => 6
    | _, _ => 0
  else 0

/-- Edge-incidence predicate for `K_4 ⊔ K_4` on `Fin 8 × Fin 12`. -/
def k4Inc (i : Fin 8) (y : Fin 12) : Bool :=
  decide (0 < k4Num47 i y)

private lemma k4Num47_row_sum : ∀ i : Fin 8, (∑ y : Fin 12, k4Num47 i y) = 47 := by
  decide

private lemma k4Inc_row_count :
    ∀ i : Fin 8, (∑ y : Fin 12, if k4Inc i y then (1 : ℕ) else 0) = 3 := by
  decide

private lemma k4Inc_col_count :
    ∀ y : Fin 12, (∑ i : Fin 8, if k4Inc i y then (1 : ℕ) else 0) = 2 := by
  decide

private lemma k4Inc_same_copy_share :
    ∀ i j : Fin 8, i.val / 4 = j.val / 4 → ∃ y : Fin 12, k4Inc i y = true ∧ k4Inc j y = true := by
  decide

private lemma k4Inc_zero_four_disjoint :
    ∀ y : Fin 12, ¬ (k4Inc 0 y = true ∧ k4Inc 4 y = true) := by
  decide

private lemma sum_fin8 {α : Type*} [AddCommMonoid α] (f : Fin 8 → α) :
    ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_eight]

private lemma sum_fin12 {α : Type*} [AddCommMonoid α] (f : Fin 12 → α) :
    ∑ y : Fin 12, f y =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  abel

/-- Base 8×12 asymmetric channel of `DZ` §1 (numerators `(4,16,27), (6,9,32), (27,16,4), (32,9,6)` over `47`). -/
noncomputable def asymmetric47Base : DMC (Fin 8) (Fin 12) where
  prob i y := (k4Num47 i y : ℝ) / 47
  nonneg _ _ := by positivity
  row_sum i := by
    rw [← Finset.sum_div]
    have hnat : (∑ y : Fin 12, (k4Num47 i y : ℝ)) = 47 := by
      exact_mod_cast k4Num47_row_sum i
    rw [hnat, div_self (by norm_num : (47 : ℝ) ≠ 0)]

/-- Base 8×12 uniform double-`K_4` channel of `DW`. -/
noncomputable def doubleK4Base : DMC (Fin 8) (Fin 12) where
  prob i y := if k4Inc i y then (1 : ℝ) / 3 else 0
  nonneg _ _ := by split_ifs <;> norm_num
  row_sum i := by
    have hrew : (∑ y : Fin 12, if k4Inc i y then (1 : ℝ) / 3 else 0) =
        (∑ y : Fin 12, if k4Inc i y then (1 : ℝ) else 0) / 3 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    have hcnt : (∑ y : Fin 12, if k4Inc i y then (1 : ℝ) else 0) = 3 := by
      have h := k4Inc_row_count i
      have hcast : ((∑ y : Fin 12, if k4Inc i y then (1 : ℕ) else 0 : ℕ) : ℝ) = 3 := by
        exact_mod_cast h
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcast
    rw [hrew, hcnt, div_self (by norm_num : (3 : ℝ) ≠ 0)]

/-- Explicit 16×13 asymmetric common-copy channel of `DZ` (`ε ∈ (0, 1)`). -/
noncomputable def asymmetric47DMC (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    DMC (Fin 8 ⊕ Fin 8) (Option (Fin 12)) :=
  commonCopyDMC asymmetric47Base ε hε0 hε1

/-- Explicit 16×13 uniform double-`K_4` common-copy channel of `DW` (`ε ∈ (0, 1)`). -/
noncomputable def doubleK4DMC (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    DMC (Fin 8 ⊕ Fin 8) (Option (Fin 12)) :=
  commonCopyDMC doubleK4Base ε hε0 hε1

private lemma asymmetric47Base_supp_iff (i : Fin 8) (y : Fin 12) :
    0 < asymmetric47Base.prob i y ↔ k4Inc i y = true := by
  simp only [asymmetric47Base, k4Inc, decide_eq_true_eq]
  constructor
  · intro h
    have hpos : (0 : ℝ) < (k4Num47 i y : ℝ) := by
      have := (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 47)).mp h
      exact this
    exact_mod_cast hpos
  · intro h
    have hpos : (0 : ℝ) < (k4Num47 i y : ℝ) := by exact_mod_cast h
    exact div_pos hpos (by norm_num)

private lemma doubleK4Base_supp_iff (i : Fin 8) (y : Fin 12) :
    0 < doubleK4Base.prob i y ↔ k4Inc i y = true := by
  simp only [doubleK4Base]
  by_cases h : k4Inc i y = true
  · simp [h]
  · simp [h]

/-! #### 7.1 Shared Support Invariants for `K_4 ⊔ K_4` Base Channels -/

private lemma k4Base_invKappaQ (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) :
    invKappaQ W₀ = 1 / 4 := by
  refine invKappaQ_eq_of_saddle W₀ (1 / 4) (fun _ => 1 / 8) (fun _ => 1 / 12)
    (fun _ => by norm_num) (by simp)
    (fun _ => by norm_num) (by simp) ?_ ?_
  · intro y
    have hmat : ∀ i : Fin 8, suppMatQ W₀ i y = if k4Inc i y then 1 else 0 := by
      intro i; unfold suppMatQ; simp only [hsupp i y]
    simp_rw [hmat]
    have hrew : (∑ i : Fin 8, (1 / 8 : ℚ) * (if k4Inc i y then (1 : ℚ) else 0)) =
        (1 / 8 : ℚ) * (∑ i : Fin 8, if k4Inc i y then (1 : ℚ) else 0) := by
      rw [Finset.mul_sum]
    have hcnt : (∑ i : Fin 8, if k4Inc i y then (1 : ℚ) else 0) = 2 := by
      have h := k4Inc_col_count y
      have hcast : ((∑ i : Fin 8, if k4Inc i y then (1 : ℕ) else 0 : ℕ) : ℚ) = 2 := by
        exact_mod_cast h
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcast
    rw [hrew, hcnt]; norm_num
  · intro i
    have hmat : ∀ y : Fin 12, suppMatQ W₀ i y = if k4Inc i y then 1 else 0 := by
      intro y; unfold suppMatQ; simp only [hsupp i y]
    simp_rw [hmat]
    have hrew : (∑ y : Fin 12, (if k4Inc i y then (1 : ℚ) else 0) * (1 / 12 : ℚ)) =
        (∑ y : Fin 12, if k4Inc i y then (1 : ℚ) else 0) * (1 / 12 : ℚ) := by
      rw [Finset.sum_mul]
    have hcnt : (∑ y : Fin 12, if k4Inc i y then (1 : ℚ) else 0) = 3 := by
      have h := k4Inc_row_count i
      have hcast : ((∑ y : Fin 12, if k4Inc i y then (1 : ℕ) else 0 : ℕ) : ℚ) = 3 := by
        exact_mod_cast h
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcast
    rw [hrew, hcnt]; norm_num

private lemma k4Base_kappa (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) :
    kappa W₀ = 4 := by
  have h1 := one_div_kappa_eq_invKappaQ W₀
  rw [k4Base_invKappaQ W₀ hsupp] at h1
  have hκ_pos : 0 < kappa W₀ := kappa_pos W₀
  push_cast at h1
  field_simp [hκ_pos.ne'] at h1
  linarith

private lemma k4Base_R0 (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) :
    R0 W₀ = Real.log 4 := by
  unfold R0; rw [k4Base_kappa W₀ hsupp]

private lemma k4Base_uniform_rowSuppMass (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) (i : Fin 8) :
    rowSuppMass W₀ (Simplex.uniform : Simplex (Fin 12)) i = 1 / 4 := by
  rw [rowSuppMass_eq_sum_ite]
  have hrew : (∑ y : Fin 12, if 0 < W₀.prob i y then (Simplex.uniform : Simplex (Fin 12)) y else 0) =
      (∑ y : Fin 12, if k4Inc i y then (1 : ℝ) else 0) / 12 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hsupp i y, Simplex.uniform, Fintype.card_fin]
    split_ifs <;> norm_num
  have hcnt : (∑ y : Fin 12, if k4Inc i y then (1 : ℝ) else 0) = 3 := by
    have h := k4Inc_row_count i
    have hcast : ((∑ y : Fin 12, if k4Inc i y then (1 : ℕ) else 0 : ℕ) : ℝ) = 3 := by
      exact_mod_cast h
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcast
  rw [hrew, hcnt]; norm_num

private lemma k4Base_uniform_colLoad (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) (y : Fin 12) :
    colLoad W₀ (Simplex.uniform : Simplex (Fin 8)) y = 1 / 4 := by
  rw [colLoad_eq_sum_mul_suppMat]
  have hrew : (∑ i : Fin 8, (Simplex.uniform : Simplex (Fin 8)) i * (suppMatQ W₀ i y : ℝ)) =
      (∑ i : Fin 8, if k4Inc i y then (1 : ℝ) else 0) / 8 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [suppMatQ, hsupp i y, Simplex.uniform, Fintype.card_fin]
    split_ifs <;> norm_num
  have hcnt : (∑ i : Fin 8, if k4Inc i y then (1 : ℝ) else 0) = 2 := by
    have h := k4Inc_col_count y
    have hcast : ((∑ i : Fin 8, if k4Inc i y then (1 : ℕ) else 0 : ℕ) : ℝ) = 2 := by
      exact_mod_cast h
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcast
  rw [hrew, hcnt]; norm_num

private lemma k4Base_uniform_mem_optOutputDists (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) :
    (Simplex.uniform : Simplex (Fin 12)) ∈ optOutputDists W₀ := by
  intro i
  rw [k4Base_kappa W₀ hsupp, k4Base_uniform_rowSuppMass W₀ hsupp i]

private lemma k4Base_uniform_mem_optInputDists (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) :
    (Simplex.uniform : Simplex (Fin 8)) ∈ optInputDists W₀ := by
  intro y
  rw [k4Base_kappa W₀ hsupp, k4Base_uniform_colLoad W₀ hsupp y]

private lemma k4Base_full_activeOptimalOutputs (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) :
    ∀ y : Fin 12, y ∈ activeOptimalOutputs W₀ := by
  intro y
  rw [mem_activeOptimalOutputs_iff]
  refine ⟨Simplex.uniform, k4Base_uniform_mem_optOutputDists W₀ hsupp, ?_⟩
  simp only [Simplex.uniform, Fintype.card_fin]; norm_num

private lemma k4Base_disjointSupportCount (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) :
    disjointSupportCount W₀ = 2 := by
  apply le_antisymm
  · obtain ⟨S, hcard, hdisj⟩ := exists_disjointSupport_family W₀
    rw [← hcard]
    let f : Fin 8 → Fin 2 := fun i => ⟨i.val / 4, by omega⟩
    have hinj : Set.InjOn f (S : Set (Fin 8)) := by
      intro i hi j hj hfeq
      by_contra hne
      have hdiv : i.val / 4 = j.val / 4 := congrArg Fin.val hfeq
      obtain ⟨y, hyi, hyj⟩ := k4Inc_same_copy_share i j hdiv
      have hmem_i : y ∈ W₀.supp i := by
        simp only [DMC.supp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hsupp i y).mpr hyi
      have hmem_j : y ∈ W₀.supp j := by
        simp only [DMC.supp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hsupp j y).mpr hyj
      exact Finset.disjoint_left.mp (hdisj i hi j hj hne) hmem_i hmem_j
    have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa using hle
  · have hdisj : ∀ x ∈ ({(0 : Fin 8), 4} : Finset (Fin 8)),
        ∀ x' ∈ ({(0 : Fin 8), 4} : Finset (Fin 8)), x ≠ x' → Disjoint (W₀.supp x) (W₀.supp x') := by
      intro x hx x' hx' hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      rw [Finset.disjoint_left]
      intro y hy hy'
      simp only [DMC.supp, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
      rw [hsupp] at hy hy'
      rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
      · exact (hne rfl).elim
      · exact k4Inc_zero_four_disjoint y ⟨hy, hy'⟩
      · exact k4Inc_zero_four_disjoint y ⟨hy', hy⟩
      · exact (hne rfl).elim
    have hcard : ({(0 : Fin 8), 4} : Finset (Fin 8)).card = 2 := by decide
    simpa [hcard] using card_le_disjointSupportCount W₀ {(0 : Fin 8), 4} hdisj

private lemma k4Base_zeroErrStep (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) (b : ℕ) :
    zeroErrStep W₀ b = RateChecks.Boundary.cliqueStep 4 b := by
  unfold RateChecks.Boundary.cliqueStep
  apply le_antisymm
  · obtain ⟨n, hcol, hsum⟩ := zeroErrStep_attained W₀ b
    rw [← hsum, sum_fin8]
    have hcol' : ∀ y : Fin 12, (∑ i : Fin 8, if k4Inc i y then n i else 0) ≤ b := by
      intro y
      have hy := hcol y
      refine le_trans (le_of_eq ?_) hy
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hsupp i y]
    have hcol_pair : ∀ (y : Fin 12) (a c : Fin 8),
        (∀ i : Fin 8, k4Inc i y = decide (i = a ∨ i = c)) → a ≠ c → n a + n c ≤ b := by
      intro y a c hinc hne
      have hy := hcol' y
      have hsum_eq : (∑ i : Fin 8, if k4Inc i y then n i else 0) = n a + n c := by
        have hrew : (∑ i : Fin 8, if k4Inc i y then n i else 0) =
            ∑ i ∈ ({a, c} : Finset (Fin 8)), n i := by
          rw [← Finset.sum_filter]
          congr 1; ext i; simp [hinc i]
        rw [hrew, Finset.sum_pair hne]
      linarith
    have h01 : n 0 + n 1 ≤ b := hcol_pair 0 0 1 (by decide) (by decide)
    have h23 : n 2 + n 3 ≤ b := hcol_pair 1 2 3 (by decide) (by decide)
    have h02 : n 0 + n 2 ≤ b := hcol_pair 2 0 2 (by decide) (by decide)
    have h13 : n 1 + n 3 ≤ b := hcol_pair 3 1 3 (by decide) (by decide)
    have h03 : n 0 + n 3 ≤ b := hcol_pair 4 0 3 (by decide) (by decide)
    have h12 : n 1 + n 2 ≤ b := hcol_pair 5 1 2 (by decide) (by decide)
    have h45 : n 4 + n 5 ≤ b := hcol_pair 6 4 5 (by decide) (by decide)
    have h67 : n 6 + n 7 ≤ b := hcol_pair 7 6 7 (by decide) (by decide)
    have h46 : n 4 + n 6 ≤ b := hcol_pair 8 4 6 (by decide) (by decide)
    have h57 : n 5 + n 7 ≤ b := hcol_pair 9 5 7 (by decide) (by decide)
    have h47 : n 4 + n 7 ≤ b := hcol_pair 10 4 7 (by decide) (by decide)
    have h56 : n 5 + n 6 ≤ b := hcol_pair 11 5 6 (by decide) (by decide)
    have hblk0 : n 0 + n 1 + n 2 + n 3 ≤ 4 * (b / 2) + b % 2 := by omega
    have hblk1 : n 4 + n 5 + n 6 + n 7 ≤ 4 * (b / 2) + b % 2 := by omega
    omega
  · let n₀ : Fin 8 → ℕ := fun i => if i = 0 ∨ i = 4 then b / 2 + b % 2 else b / 2
    have hcol : ∀ y : Fin 12, (∑ i : Fin 8, if 0 < W₀.prob i y then n₀ i else 0) ≤ b := by
      intro y
      have hrew : (∑ i : Fin 8, if 0 < W₀.prob i y then n₀ i else 0) =
          ∑ i : Fin 8, if k4Inc i y then n₀ i else 0 :=
        Finset.sum_congr rfl fun i _ => by simp only [hsupp i y]
      rw [hrew]
      have hcnt : ∀ (a c : Fin 8), (∀ i : Fin 8, k4Inc i y = decide (i = a ∨ i = c)) → a ≠ c →
          (∑ i : Fin 8, if k4Inc i y then n₀ i else 0) = n₀ a + n₀ c := by
        intro a c hinc hne
        have h1 : (∑ i : Fin 8, if k4Inc i y then n₀ i else 0) = ∑ i ∈ ({a, c} : Finset (Fin 8)), n₀ i := by
          rw [← Finset.sum_filter]; congr 1; ext i; simp [hinc i]
        rw [h1, Finset.sum_pair hne]
      fin_cases y
      · rw [hcnt 0 1 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
      · rw [hcnt 2 3 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
      · rw [hcnt 0 2 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
      · rw [hcnt 1 3 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
      · rw [hcnt 0 3 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
      · rw [hcnt 1 2 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
      · rw [hcnt 4 5 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
      · rw [hcnt 6 7 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
      · rw [hcnt 4 6 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
      · rw [hcnt 5 7 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
      · rw [hcnt 4 7 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
      · rw [hcnt 5 6 (by decide) (by decide)]; dsimp only [n₀]; simp; omega
    have hsum : ∑ i : Fin 8, n₀ i = 2 * (4 * (b / 2) + b % 2) := by
      rw [sum_fin8]; dsimp only [n₀]; simp only [Fin.isValue, true_or, or_true, ↓reduceIte, Fin.reduceEq, or_self]; omega
    rw [← hsum]
    exact sum_le_zeroErrStep W₀ b n₀ hcol

private lemma k4Base_zeroErrMaxMsg (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) (j : ℕ) :
    zeroErrMaxMsg W₀ j = RateChecks.Boundary.cliqueCount 4 j := by
  induction j with
  | zero =>
    rw [zeroErrMaxMsg_eq_iter]; rfl
  | succ j ih =>
    rw [zeroErrMaxMsg_eq_iter, Function.iterate_succ_apply', ← zeroErrMaxMsg_eq_iter, ih,
      k4Base_zeroErrStep W₀ hsupp]
    rfl

private lemma k4Base_alphaPack (W₀ : DMC (Fin 8) (Fin 12))
    (hsupp : ∀ i y, 0 < W₀.prob i y ↔ k4Inc i y = true) :
    alphaPack W₀ = 1 / 2 := by
  have ht1 : Tendsto (fun j : ℕ => (zeroErrMaxMsg W₀ (j + 1) : ℝ) / (kappa W₀) ^ (j + 1))
      atTop (𝓝 (alphaPack W₀)) :=
    (tendsto_alphaPack W₀).comp (tendsto_add_atTop_nat 1)
  have hconst : ∀ j : ℕ, (zeroErrMaxMsg W₀ (j + 1) : ℝ) / (kappa W₀) ^ (j + 1) = 1 / 2 := by
    intro j
    rw [k4Base_zeroErrMaxMsg W₀ hsupp, k4Base_kappa W₀ hsupp]
    have h := RateChecks.Boundary.normalized_count 4 j le_rfl
    push_cast at h
    linarith
  have ht2 : Tendsto (fun j : ℕ => (zeroErrMaxMsg W₀ (j + 1) : ℝ) / (kappa W₀) ^ (j + 1))
      atTop (𝓝 (1 / 2)) := by
    simp [hconst]
  exact tendsto_nhds_unique ht1 ht2

/-! #### 7.2 Exact Base Endpoint Costs (`B_Y doubleK4Base = 0`, `B_Y asymmetric47Base = ln(47/36)`) -/

private lemma k4Inc_sum_tri {i : Fin 8} (a b c : Fin 12) (f : Fin 12 → ℝ)
    (hinc : ∀ y : Fin 12, k4Inc i y = decide (y = a ∨ y = b ∨ y = c))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ y : Fin 12, if k4Inc i y then f y else 0) = f a + f b + f c := by
  have h1 : (∑ y : Fin 12, if k4Inc i y then f y else 0) = ∑ y ∈ ({a, b, c} : Finset (Fin 12)), f y := by
    rw [← Finset.sum_filter]; congr 1; ext y; simp [hinc y]
  rw [h1, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

private lemma doubleK4Base_tilted_kl_uniform (i : Fin 8) :
    klDivFun (tiltedKernel doubleK4Base (Simplex.uniform : Simplex (Fin 12)) i) (doubleK4Base.prob i) = 0 := by
  unfold klDivFun
  refine Finset.sum_eq_zero fun y _ => ?_
  unfold tiltedKernel
  rw [k4Base_uniform_rowSuppMass doubleK4Base doubleK4Base_supp_iff i]
  simp only [doubleK4Base, Simplex.uniform, Fintype.card_fin]
  by_cases h : k4Inc i y = true
  · simp [h]; left; norm_num
  · simp [h]

theorem doubleK4Base_B_Y : B_Y doubleK4Base = 0 := by
  obtain ⟨U₀, Q₀, hU₀, hQ₀, hminQ, hmaxU⟩ := B_Y_saddle doubleK4Base
  apply le_antisymm
  · have hQunif := k4Base_uniform_mem_optOutputDists doubleK4Base doubleK4Base_supp_iff
    have hle := hminQ Simplex.uniform hQunif
    have hzero : divCost doubleK4Base U₀ Simplex.uniform = 0 := by
      unfold divCost
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [doubleK4Base_tilted_kl_uniform i, mul_zero]
    linarith
  · exact (divCost_nonneg doubleK4Base U₀ hQ₀).trans (hmaxU U₀ hU₀)

private lemma asymmetric47Base_tilted_kl_uniform (i : Fin 8) :
    klDivFun (tiltedKernel asymmetric47Base (Simplex.uniform : Simplex (Fin 12)) i)
      (asymmetric47Base.prob i) = Real.log (47 / 36) := by
  unfold klDivFun
  have hterm : ∀ y : Fin 12,
      tiltedKernel asymmetric47Base (Simplex.uniform : Simplex (Fin 12)) i y *
        Real.log (tiltedKernel asymmetric47Base (Simplex.uniform : Simplex (Fin 12)) i y /
          asymmetric47Base.prob i y) =
      if k4Inc i y then (1 / 3 : ℝ) * Real.log (47 / (3 * (k4Num47 i y : ℝ))) else 0 := by
    intro y
    unfold tiltedKernel
    rw [k4Base_uniform_rowSuppMass asymmetric47Base asymmetric47Base_supp_iff i]
    by_cases h : k4Inc i y = true
    · have hpos_prob : 0 < asymmetric47Base.prob i y := (asymmetric47Base_supp_iff i y).mpr h
      have hnum_pos : (0 : ℝ) < (k4Num47 i y : ℝ) := by
        have : 0 < k4Num47 i y := by simpa [k4Inc] using h
        exact_mod_cast this
      simp only [hpos_prob, h, ↓reduceIte]
      simp only [Simplex.uniform, Fintype.card_fin, Nat.cast_ofNat, asymmetric47Base]
      have h1 : (1 : ℝ) / (12 : ℝ) / (1 / 4 : ℝ) = 1 / 3 := by norm_num
      rw [h1]
      congr 2
      field_simp [hnum_pos.ne']
    · have hnot : ¬ (0 < asymmetric47Base.prob i y) := by
        rw [asymmetric47Base_supp_iff]; exact h
      simp [h, hnot]
  simp_rw [hterm]
  clear hterm
  have htri_kl : ∀ (i : Fin 8) (a b c : Fin 12) (va vb vc : ℕ),
      (∀ y : Fin 12, k4Inc i y = decide (y = a ∨ y = b ∨ y = c)) →
      a ≠ b → a ≠ c → b ≠ c →
      k4Num47 i a = va → k4Num47 i b = vb → k4Num47 i c = vc →
      (∑ y : Fin 12, if k4Inc i y then (1 / 3 : ℝ) * Real.log (47 / (3 * (k4Num47 i y : ℝ))) else 0) =
        (Real.log (47 / (3 * (va : ℝ))) + Real.log (47 / (3 * (vb : ℝ))) + Real.log (47 / (3 * (vc : ℝ)))) / 3 := by
    intro i a b c va vb vc hinc hab hac hbc ha hb hc
    rw [k4Inc_sum_tri a b c _ hinc hab hac hbc, ha, hb, hc]; ring
  have hr := RateChecks.Endpoint.numerator_rows
  fin_cases i
  · rw [htri_kl _ 0 2 4 4 16 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact RateChecks.Endpoint.divergence_from_product (x := (4 : ℕ)) (y := (16 : ℕ)) (z := (27 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast hr.2.2.2.2.1)
  · rw [htri_kl _ 0 3 5 6 9 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact RateChecks.Endpoint.divergence_from_product (x := (6 : ℕ)) (y := (9 : ℕ)) (z := (32 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast hr.2.2.2.2.2.1)
  · rw [htri_kl _ 1 2 5 27 16 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact RateChecks.Endpoint.divergence_from_product (x := (27 : ℕ)) (y := (16 : ℕ)) (z := (4 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast hr.2.2.2.2.2.2.1)
  · rw [htri_kl _ 1 3 4 32 9 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact RateChecks.Endpoint.divergence_from_product (x := (32 : ℕ)) (y := (9 : ℕ)) (z := (6 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast hr.2.2.2.2.2.2.2)
  · rw [htri_kl _ 6 8 10 4 16 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact RateChecks.Endpoint.divergence_from_product (x := (4 : ℕ)) (y := (16 : ℕ)) (z := (27 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast hr.2.2.2.2.1)
  · rw [htri_kl _ 6 9 11 6 9 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact RateChecks.Endpoint.divergence_from_product (x := (6 : ℕ)) (y := (9 : ℕ)) (z := (32 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast hr.2.2.2.2.2.1)
  · rw [htri_kl _ 7 8 11 27 16 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact RateChecks.Endpoint.divergence_from_product (x := (27 : ℕ)) (y := (16 : ℕ)) (z := (4 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast hr.2.2.2.2.2.2.1)
  · rw [htri_kl _ 7 9 10 32 9 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact RateChecks.Endpoint.divergence_from_product (x := (32 : ℕ)) (y := (9 : ℕ)) (z := (6 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast hr.2.2.2.2.2.2.2)

private lemma mul_log_div_47_ge {v a : ℝ} (hv : 0 ≤ v) (ha : 0 < a) :
    v * Real.log (47 / (3 * a)) + (v - 1 / 3) ≤ v * Real.log (v / (a / 47)) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · norm_num
  · have hlog1 : Real.log ((1 / 3 : ℝ) / v) ≤ (1 / 3) / v - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hmul : v * Real.log ((1 / 3 : ℝ) / v) ≤ 1 / 3 - v := by
      have h1 := mul_le_mul_of_nonneg_left hlog1 hv_pos.le
      have h2 : v * ((1 / 3 : ℝ) / v - 1) = 1 / 3 - v := by field_simp [hv_pos.ne']
      linarith
    have hprod : (v / (a / 47)) * ((1 / 3 : ℝ) / v) = 47 / (3 * a) := by
      field_simp [hv_pos.ne', ha.ne']
    have hsplit : Real.log (v / (a / 47)) + Real.log ((1 / 3 : ℝ) / v) = Real.log (47 / (3 * a)) := by
      rw [← Real.log_mul (by positivity) (by positivity), hprod]
    have hmul2 : v * Real.log (v / (a / 47)) + v * Real.log ((1 / 3 : ℝ) / v) =
        v * Real.log (47 / (3 * a)) := by
      rw [← mul_add, hsplit]
    linarith

private lemma log_col4_avg {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hprod : a * b * c * d = (12 : ℝ) ^ 4) :
    (Real.log (47 / (3 * a)) + Real.log (47 / (3 * b)) +
      Real.log (47 / (3 * c)) + Real.log (47 / (3 * d))) / 4 = Real.log (47 / 36) := by
  have h : (47 / (3 * a)) * (47 / (3 * b)) * (47 / (3 * c)) * (47 / (3 * d)) = ((47 : ℝ) / 36) ^ 4 := by
    field_simp [ha.ne', hb.ne', hc.ne', hd.ne']
    linarith only [hprod]
  rw [← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity), h, Real.log_pow]
  norm_num

private lemma k4_block_avg_kl_ge {q0 q1 q2 q3 q4 q5 : ℝ}
    (hq0 : 0 ≤ q0) (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4)
    (h0 : q0 + q2 + q4 = 1 / 4) (h1 : q0 + q3 + q5 = 1 / 4)
    (h2 : q1 + q2 + q5 = 1 / 4) (h3 : q1 + q3 + q4 = 1 / 4) :
    Real.log (47 / 36) ≤
      (1 / 4) * ((4 * q0 * Real.log (4 * q0 / (4 / 47)) + 4 * q2 * Real.log (4 * q2 / (16 / 47)) +
          4 * q4 * Real.log (4 * q4 / (27 / 47))) +
        (4 * q0 * Real.log (4 * q0 / (6 / 47)) + 4 * q3 * Real.log (4 * q3 / (9 / 47)) +
          4 * q5 * Real.log (4 * q5 / (32 / 47))) +
        (4 * q1 * Real.log (4 * q1 / (27 / 47)) + 4 * q2 * Real.log (4 * q2 / (16 / 47)) +
          4 * q5 * Real.log (4 * q5 / (4 / 47))) +
        (4 * q1 * Real.log (4 * q1 / (32 / 47)) + 4 * q3 * Real.log (4 * q3 / (9 / 47)) +
          4 * q4 * Real.log (4 * q4 / (6 / 47)))) := by
  have hopp := RateChecks.Endpoint.opposite_edges (4 * q0) (4 * q2) (4 * q4) (4 * q1) (4 * q3) (4 * q5)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨heq01, heq23, heq45⟩ := hopp
  let v0 : ℝ := 4 * q0
  let v1 : ℝ := 4 * q2
  let v2 : ℝ := 4 * q4
  have hv0 : 0 ≤ v0 := by dsimp only [v0]; linarith
  have hv1 : 0 ≤ v1 := by dsimp only [v1]; linarith
  have hv2 : 0 ≤ v2 := by dsimp only [v2]; linarith
  have hvsum : v0 + v1 + v2 = 1 := by dsimp only [v0, v1, v2]; linarith
  rw [← heq01, ← heq23, ← heq45]
  have hc0 := log_col4_avg (a := 4) (b := 6) (c := 27) (d := 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast RateChecks.Endpoint.numerator_columns.1)
  have hc1 := log_col4_avg (a := 16) (b := 9) (c := 16) (d := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast RateChecks.Endpoint.numerator_columns.2.1)
  have hc2 := log_col4_avg (a := 27) (b := 32) (c := 4) (d := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast RateChecks.Endpoint.numerator_columns.2.2)
  have h0_4 := mul_log_div_47_ge hv0 (a := 4) (by norm_num)
  have h0_6 := mul_log_div_47_ge hv0 (a := 6) (by norm_num)
  have h0_27 := mul_log_div_47_ge hv0 (a := 27) (by norm_num)
  have h0_32 := mul_log_div_47_ge hv0 (a := 32) (by norm_num)
  have h1_16 := mul_log_div_47_ge hv1 (a := 16) (by norm_num)
  have h1_9 := mul_log_div_47_ge hv1 (a := 9) (by norm_num)
  have h2_27 := mul_log_div_47_ge hv2 (a := 27) (by norm_num)
  have h2_32 := mul_log_div_47_ge hv2 (a := 32) (by norm_num)
  have h2_4 := mul_log_div_47_ge hv2 (a := 4) (by norm_num)
  have h2_6 := mul_log_div_47_ge hv2 (a := 6) (by norm_num)
  have hmul0 : v0 * ((Real.log (47 / (3 * 4)) + Real.log (47 / (3 * 6)) +
      Real.log (47 / (3 * 27)) + Real.log (47 / (3 * 32))) / 4) = v0 * Real.log (47 / 36) := by
    rw [hc0]
  have hmul1 : v1 * ((Real.log (47 / (3 * 16)) + Real.log (47 / (3 * 9)) +
      Real.log (47 / (3 * 16)) + Real.log (47 / (3 * 9))) / 4) = v1 * Real.log (47 / 36) := by
    rw [hc1]
  have hmul2 : v2 * ((Real.log (47 / (3 * 27)) + Real.log (47 / (3 * 32)) +
      Real.log (47 / (3 * 4)) + Real.log (47 / (3 * 6))) / 4) = v2 * Real.log (47 / 36) := by
    rw [hc2]
  have hcomb : (v0 + v1 + v2) * Real.log (47 / 36) = Real.log (47 / 36) := by
    rw [hvsum, one_mul]
  dsimp only [v0, v1, v2] at *
  linarith only [h0_4, h0_6, h0_27, h0_32, h1_16, h1_9, h2_27, h2_32, h2_4, h2_6,
    hmul0, hmul1, hmul2, hcomb, hvsum]

theorem asymmetric47Base_B_Y : B_Y asymmetric47Base = Real.log (47 / 36) := by
  obtain ⟨U₀, Q₀, _, hQ₀, hminQ, hmaxU⟩ := B_Y_saddle asymmetric47Base
  apply le_antisymm
  · have hQunif := k4Base_uniform_mem_optOutputDists asymmetric47Base asymmetric47Base_supp_iff
    have hle := hminQ Simplex.uniform hQunif
    have heq : divCost asymmetric47Base U₀ Simplex.uniform = Real.log (47 / 36) := by
      unfold divCost
      simp_rw [asymmetric47Base_tilted_kl_uniform, ← Finset.sum_mul, U₀.sum_eq_one, one_mul]
    linarith
  · have hUunif := k4Base_uniform_mem_optInputDists asymmetric47Base asymmetric47Base_supp_iff
    have hle := hmaxU Simplex.uniform hUunif
    -- Show `rowSuppMass asymmetric47Base Q₀ i = 1 / 4` for all `i : Fin 8`.
    have hrow_ge : ∀ i : Fin 8, (1 / 4 : ℝ) ≤ rowSuppMass asymmetric47Base Q₀ i := by
      intro i
      have hi := hQ₀ i
      rwa [k4Base_kappa asymmetric47Base asymmetric47Base_supp_iff] at hi
    have hrow_sum_eq : ∑ i : Fin 8, (1 / 8 : ℝ) * rowSuppMass asymmetric47Base Q₀ i = 1 / 4 := by
      have hbal := sum_mul_rowSuppMass_eq_sum_colLoad_mul asymmetric47Base
        (Simplex.uniform : Simplex (Fin 8)) Q₀
      have hlhs : ∑ i : Fin 8, (Simplex.uniform : Simplex (Fin 8)) i * rowSuppMass asymmetric47Base Q₀ i =
          ∑ i : Fin 8, (1 / 8 : ℝ) * rowSuppMass asymmetric47Base Q₀ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Simplex.uniform]
      have hrhs : ∑ y : Fin 12, colLoad asymmetric47Base (Simplex.uniform : Simplex (Fin 8)) y * Q₀ y = 1 / 4 := by
        simp_rw [k4Base_uniform_colLoad asymmetric47Base asymmetric47Base_supp_iff, ← Finset.mul_sum,
          Q₀.sum_eq_one, mul_one]
      linarith
    have hrow_eq : ∀ i : Fin 8, rowSuppMass asymmetric47Base Q₀ i = 1 / 4 := by
      intro i
      by_contra hne
      have hgt : (1 / 4 : ℝ) < rowSuppMass asymmetric47Base Q₀ i := lt_of_le_of_ne (hrow_ge i) (Ne.symm hne)
      have hstrict : (1 / 4 : ℝ) < ∑ x : Fin 8, (1 / 8 : ℝ) * rowSuppMass asymmetric47Base Q₀ x := by
        have hconst : (1 / 4 : ℝ) = ∑ _x : Fin 8, (1 / 8 : ℝ) * (1 / 4 : ℝ) := by simp
        rw [hconst]
        exact Finset.sum_lt_sum (fun x _ => by linarith [hrow_ge x]) ⟨i, Finset.mem_univ i, by linarith⟩
      linarith
    -- Write out the 8 row support sums explicitly.
    have hrow_exp : ∀ i : Fin 8,
        (∑ y : Fin 12, if k4Inc i y then Q₀ y else 0) = 1 / 4 := by
      intro i
      have h := hrow_eq i
      rw [rowSuppMass_eq_sum_ite] at h
      simpa only [asymmetric47Base_supp_iff] using h
    have hrow_tri : ∀ (i : Fin 8) (a b c : Fin 12) (f : Fin 12 → ℝ),
        (∀ y : Fin 12, k4Inc i y = decide (y = a ∨ y = b ∨ y = c)) →
        a ≠ b → a ≠ c → b ≠ c →
        (∑ y : Fin 12, if k4Inc i y then f y else 0) = f a + f b + f c := by
      intro i a b c f hinc hab hac hbc
      have h1 : (∑ y : Fin 12, if k4Inc i y then f y else 0) = ∑ y ∈ ({a, b, c} : Finset (Fin 12)), f y := by
        rw [← Finset.sum_filter]; congr 1; ext y; simp [hinc y]
      rw [h1, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
    have h0 : Q₀ 0 + Q₀ 2 + Q₀ 4 = 1 / 4 := by
      rw [← hrow_tri 0 0 2 4 (fun y => Q₀ y) (by decide) (by decide) (by decide) (by decide)]; exact hrow_exp 0
    have h1 : Q₀ 0 + Q₀ 3 + Q₀ 5 = 1 / 4 := by
      rw [← hrow_tri 1 0 3 5 (fun y => Q₀ y) (by decide) (by decide) (by decide) (by decide)]; exact hrow_exp 1
    have h2 : Q₀ 1 + Q₀ 2 + Q₀ 5 = 1 / 4 := by
      rw [← hrow_tri 2 1 2 5 (fun y => Q₀ y) (by decide) (by decide) (by decide) (by decide)]; exact hrow_exp 2
    have h3 : Q₀ 1 + Q₀ 3 + Q₀ 4 = 1 / 4 := by
      rw [← hrow_tri 3 1 3 4 (fun y => Q₀ y) (by decide) (by decide) (by decide) (by decide)]; exact hrow_exp 3
    have h4 : Q₀ 6 + Q₀ 8 + Q₀ 10 = 1 / 4 := by
      rw [← hrow_tri 4 6 8 10 (fun y => Q₀ y) (by decide) (by decide) (by decide) (by decide)]; exact hrow_exp 4
    have h5 : Q₀ 6 + Q₀ 9 + Q₀ 11 = 1 / 4 := by
      rw [← hrow_tri 5 6 9 11 (fun y => Q₀ y) (by decide) (by decide) (by decide) (by decide)]; exact hrow_exp 5
    have h6 : Q₀ 7 + Q₀ 8 + Q₀ 11 = 1 / 4 := by
      rw [← hrow_tri 6 7 8 11 (fun y => Q₀ y) (by decide) (by decide) (by decide) (by decide)]; exact hrow_exp 6
    have h7 : Q₀ 7 + Q₀ 9 + Q₀ 10 = 1 / 4 := by
      rw [← hrow_tri 7 7 9 10 (fun y => Q₀ y) (by decide) (by decide) (by decide) (by decide)]; exact hrow_exp 7
    -- Express `klDivFun` of each row `i` using `tiltedKernel = 4 * Q₀ y` on `k4Inc i y`.
    have hkl_row : ∀ i : Fin 8,
        klDivFun (tiltedKernel asymmetric47Base Q₀ i) (asymmetric47Base.prob i) =
          ∑ y : Fin 12, if k4Inc i y then 4 * Q₀ y * Real.log (4 * Q₀ y / ((k4Num47 i y : ℝ) / 47)) else 0 := by
      intro i
      unfold klDivFun
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold tiltedKernel
      rw [hrow_eq i]
      by_cases h : k4Inc i y = true
      · have hp : 0 < asymmetric47Base.prob i y := (asymmetric47Base_supp_iff i y).mpr h
        simp only [hp, h, ↓reduceIte]
        simp only [asymmetric47Base]
        rw [show Q₀ y / (1 / 4 : ℝ) = 4 * Q₀ y by ring]
      · have hnp : ¬ (0 < asymmetric47Base.prob i y) := by rw [asymmetric47Base_supp_iff]; exact h
        simp [h, hnp]
    have hdiv_ge : Real.log (47 / 36) ≤ divCost asymmetric47Base Simplex.uniform Q₀ := by
      unfold divCost
      simp_rw [hkl_row]
      rw [sum_fin8]
      simp only [Simplex.uniform, Fintype.card_fin, Nat.cast_ofNat]
      have hb0 := k4_block_avg_kl_ge (Q₀.nonneg 0) (Q₀.nonneg 2) (Q₀.nonneg 4) h0 h1 h2 h3
      have hb1 := k4_block_avg_kl_ge (Q₀.nonneg 6) (Q₀.nonneg 8) (Q₀.nonneg 10) h4 h5 h6 h7
      have he0 : (∑ y : Fin 12, if k4Inc 0 y then 4 * Q₀ y * Real.log (4 * Q₀ y / ((k4Num47 0 y : ℝ) / 47)) else 0) =
          4 * Q₀ 0 * Real.log (4 * Q₀ 0 / (4 / 47)) + 4 * Q₀ 2 * Real.log (4 * Q₀ 2 / (16 / 47)) +
            4 * Q₀ 4 * Real.log (4 * Q₀ 4 / (27 / 47)) := by
        rw [hrow_tri 0 0 2 4 _ (by decide) (by decide) (by decide) (by decide),
          show k4Num47 0 0 = 4 by decide, show k4Num47 0 2 = 16 by decide, show k4Num47 0 4 = 27 by decide]; norm_num
      have he1 : (∑ y : Fin 12, if k4Inc 1 y then 4 * Q₀ y * Real.log (4 * Q₀ y / ((k4Num47 1 y : ℝ) / 47)) else 0) =
          4 * Q₀ 0 * Real.log (4 * Q₀ 0 / (6 / 47)) + 4 * Q₀ 3 * Real.log (4 * Q₀ 3 / (9 / 47)) +
            4 * Q₀ 5 * Real.log (4 * Q₀ 5 / (32 / 47)) := by
        rw [hrow_tri 1 0 3 5 _ (by decide) (by decide) (by decide) (by decide),
          show k4Num47 1 0 = 6 by decide, show k4Num47 1 3 = 9 by decide, show k4Num47 1 5 = 32 by decide]; norm_num
      have he2 : (∑ y : Fin 12, if k4Inc 2 y then 4 * Q₀ y * Real.log (4 * Q₀ y / ((k4Num47 2 y : ℝ) / 47)) else 0) =
          4 * Q₀ 1 * Real.log (4 * Q₀ 1 / (27 / 47)) + 4 * Q₀ 2 * Real.log (4 * Q₀ 2 / (16 / 47)) +
            4 * Q₀ 5 * Real.log (4 * Q₀ 5 / (4 / 47)) := by
        rw [hrow_tri 2 1 2 5 _ (by decide) (by decide) (by decide) (by decide),
          show k4Num47 2 1 = 27 by decide, show k4Num47 2 2 = 16 by decide, show k4Num47 2 5 = 4 by decide]; norm_num
      have he3 : (∑ y : Fin 12, if k4Inc 3 y then 4 * Q₀ y * Real.log (4 * Q₀ y / ((k4Num47 3 y : ℝ) / 47)) else 0) =
          4 * Q₀ 1 * Real.log (4 * Q₀ 1 / (32 / 47)) + 4 * Q₀ 3 * Real.log (4 * Q₀ 3 / (9 / 47)) +
            4 * Q₀ 4 * Real.log (4 * Q₀ 4 / (6 / 47)) := by
        rw [hrow_tri 3 1 3 4 _ (by decide) (by decide) (by decide) (by decide),
          show k4Num47 3 1 = 32 by decide, show k4Num47 3 3 = 9 by decide, show k4Num47 3 4 = 6 by decide]; norm_num
      have he4 : (∑ y : Fin 12, if k4Inc 4 y then 4 * Q₀ y * Real.log (4 * Q₀ y / ((k4Num47 4 y : ℝ) / 47)) else 0) =
          4 * Q₀ 6 * Real.log (4 * Q₀ 6 / (4 / 47)) + 4 * Q₀ 8 * Real.log (4 * Q₀ 8 / (16 / 47)) +
            4 * Q₀ 10 * Real.log (4 * Q₀ 10 / (27 / 47)) := by
        rw [hrow_tri 4 6 8 10 _ (by decide) (by decide) (by decide) (by decide),
          show k4Num47 4 6 = 4 by decide, show k4Num47 4 8 = 16 by decide, show k4Num47 4 10 = 27 by decide]; norm_num
      have he5 : (∑ y : Fin 12, if k4Inc 5 y then 4 * Q₀ y * Real.log (4 * Q₀ y / ((k4Num47 5 y : ℝ) / 47)) else 0) =
          4 * Q₀ 6 * Real.log (4 * Q₀ 6 / (6 / 47)) + 4 * Q₀ 9 * Real.log (4 * Q₀ 9 / (9 / 47)) +
            4 * Q₀ 11 * Real.log (4 * Q₀ 11 / (32 / 47)) := by
        rw [hrow_tri 5 6 9 11 _ (by decide) (by decide) (by decide) (by decide),
          show k4Num47 5 6 = 6 by decide, show k4Num47 5 9 = 9 by decide, show k4Num47 5 11 = 32 by decide]; norm_num
      have he6 : (∑ y : Fin 12, if k4Inc 6 y then 4 * Q₀ y * Real.log (4 * Q₀ y / ((k4Num47 6 y : ℝ) / 47)) else 0) =
          4 * Q₀ 7 * Real.log (4 * Q₀ 7 / (27 / 47)) + 4 * Q₀ 8 * Real.log (4 * Q₀ 8 / (16 / 47)) +
            4 * Q₀ 11 * Real.log (4 * Q₀ 11 / (4 / 47)) := by
        rw [hrow_tri 6 7 8 11 _ (by decide) (by decide) (by decide) (by decide),
          show k4Num47 6 7 = 27 by decide, show k4Num47 6 8 = 16 by decide, show k4Num47 6 11 = 4 by decide]; norm_num
      have he7 : (∑ y : Fin 12, if k4Inc 7 y then 4 * Q₀ y * Real.log (4 * Q₀ y / ((k4Num47 7 y : ℝ) / 47)) else 0) =
          4 * Q₀ 7 * Real.log (4 * Q₀ 7 / (32 / 47)) + 4 * Q₀ 9 * Real.log (4 * Q₀ 9 / (9 / 47)) +
            4 * Q₀ 10 * Real.log (4 * Q₀ 10 / (6 / 47)) := by
        rw [hrow_tri 7 7 9 10 _ (by decide) (by decide) (by decide) (by decide),
          show k4Num47 7 7 = 32 by decide, show k4Num47 7 9 = 9 by decide, show k4Num47 7 10 = 6 by decide]; norm_num
      rw [he0, he1, he2, he3, he4, he5, he6, he7]
      linarith only [hb0, hb1]
    exact hdiv_ge.trans hle

/-! #### 7.3 Unified `DZ` §3 Sphere-Packing Equality for Constant-KL Base Channels -/

/-- Elementary tangent inequality `1 + p * (w - 1) ≤ w ^ p` for `1 ≤ p` and `0 ≤ w`. -/
private lemma rpow_tangent_one {p w : ℝ} (hp : 1 ≤ p) (hw : 0 ≤ w) :
    1 + p * (w - 1) ≤ w ^ p := by
  have hp_pos : 0 < p := by linarith
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · rw [Real.zero_rpow hp_pos.ne']; linarith
  · have h1 : 1 + (p - 1) * Real.log w ≤ Real.exp ((p - 1) * Real.log w) :=
      by linarith [Real.add_one_le_exp ((p - 1) * Real.log w)]
    have h2 : 1 - Real.log w ≤ Real.exp (-Real.log w) :=
      by linarith [Real.add_one_le_exp (-Real.log w)]
    have he1 : Real.exp ((p - 1) * Real.log w) = w ^ (p - 1) := by
      rw [Real.rpow_def_of_pos hw_pos, mul_comm]
    have he2 : Real.exp (-Real.log w) = w⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hw_pos]
    rw [he1] at h1
    rw [he2] at h2
    have hmul2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp)
    have hcomb : p ≤ w ^ (p - 1) + (p - 1) * w⁻¹ := by linarith
    have hmulw := mul_le_mul_of_nonneg_left hcomb hw_pos.le
    have hw_rpow : w * w ^ (p - 1) = w ^ p := by
      conv_lhs => arg 1; rw [← Real.rpow_one w]
      rw [← Real.rpow_add hw_pos]; ring_nf
    have hrew : w * (w ^ (p - 1) + (p - 1) * w⁻¹) = w ^ p + (p - 1) := by
      rw [mul_add, hw_rpow, mul_left_comm, mul_inv_cancel₀ hw_pos.ne', mul_one]
    linarith

/-- Scaled tangent inequality `z₀ ^ (1 + ρ) + (1 + ρ) * z₀ ^ ρ * (z - z₀) ≤ z ^ (1 + ρ)`. -/
private lemma rpow_tangent_pos {ρ z₀ z : ℝ} (hρ : 0 ≤ ρ) (hz₀ : 0 < z₀) (hz : 0 ≤ z) :
    z₀ ^ (1 + ρ) + (1 + ρ) * z₀ ^ ρ * (z - z₀) ≤ z ^ (1 + ρ) := by
  have h1 := rpow_tangent_one (p := 1 + ρ) (w := z / z₀) (by linarith) (div_nonneg hz hz₀.le)
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hz₀ (1 + ρ)).le
  have hrhs : z₀ ^ (1 + ρ) * (z / z₀) ^ (1 + ρ) = z ^ (1 + ρ) := by
    rw [← Real.mul_rpow hz₀.le (div_nonneg hz hz₀.le), mul_div_cancel₀ _ hz₀.ne']
  have hlhs : z₀ ^ (1 + ρ) * (1 + (1 + ρ) * (z / z₀ - 1)) =
      z₀ ^ (1 + ρ) + (1 + ρ) * z₀ ^ ρ * (z - z₀) := by
    have hz_split : z₀ ^ (1 + ρ) = z₀ * z₀ ^ ρ := by
      rw [Real.rpow_add hz₀, Real.rpow_one]
    rw [hz_split]
    field_simp [hz₀.ne']
  linarith

/-- **Unified `DZ` §3 Sphere-Packing Equality**:
    If `W₀` has a strictly positive optimal reference `Q₀` with equal row support mass `1 / κ`
    and constant row KL divergence `D(V_{Q₀,x} ‖ W₀_x) = B_Y W₀` for every base row `x`,
    then for every `ε ∈ (0, 1)`, `E_sp(commonCopyDMC W₀ ε, R₀) = B_Y W₀ + (-ln ε) / κ`
    (equivalently `normSpParam W₀ ε = 1 / κ`). -/
theorem commonCopyDMC_spherePackingReal_of_const_kl
    {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W₀ : DMC X Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (Q₀ : Simplex Y) (hQ₀_pos : ∀ y : Y, 0 < Q₀ y)
    (hQ₀_row : ∀ x : X, rowSuppMass W₀ Q₀ x = 1 / kappa W₀)
    (hQ₀_kl : ∀ x : X, klDivFun (tiltedKernel W₀ Q₀ x) (W₀.prob x) = B_Y W₀) :
    spherePackingReal (commonCopyDMC W₀ ε hε0 hε1) (R0 (commonCopyDMC W₀ ε hε0 hε1)) =
      B_Y W₀ + (-Real.log ε) / kappa W₀ := by
  let W := commonCopyDMC W₀ ε hε0 hε1
  let D : ℝ := -Real.log ε
  let κ : ℝ := kappa W₀
  let Cb : ℝ := B_Y W₀
  have hD_pos : 0 < D := neg_pos.mpr (Real.log_neg hε0 hε1)
  have hκ_pos : 0 < κ := kappa_pos W₀
  have hQ₀_mem : Q₀ ∈ optOutputDists W₀ := fun x => le_of_eq (hQ₀_row x).symm
  have hCb_nn : 0 ≤ Cb := by
    obtain ⟨U₀, Q₁, hU₀, hQ₁, _, hmaxU⟩ := B_Y_saddle W₀
    exact (divCost_nonneg W₀ U₀ hQ₁).trans (hmaxU U₀ hU₀)
  -- Lower bound already comes from Section 2 (`1 / κ ≤ normSpParam`).
  have hlb : Cb + D / κ ≤ spherePackingReal W (R0 W) := by
    have ht := one_div_kappa_le_normSpParam W₀ hε0 hε1
    have hsp := spherePackingReal_eq_B_Y_add_mul_normSpParam W₀ hε0 hε1
    have hmul := mul_le_mul_of_nonneg_left ht hD_pos.le
    dsimp only [W, Cb, D, κ] at hsp hmul ⊢
    linarith [show D * (1 / κ) = D / κ by ring]
  -- Upper bound: show `gallagerG W ρ - ρ * R0 W ≤ Cb + D / κ` for every `ρ ≥ 0`.
  have hub : spherePackingReal W (R0 W) ≤ Cb + D / κ := by
    have hsp_le : spherePackingExp W (R0 W) ≤ ENNReal.ofReal (Cb + D / κ) := by
      refine iSup₂_le fun ρ hρ => ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_lt_of_le hρ with rfl | hρ_pos
      · -- `ρ = 0`: `gallagerG W 0 = 0 ≤ Cb + D / κ`.
        have hZ1 : gallagerZ W 0 = 1 := by
          have hall1 : ∀ π : Simplex (X ⊕ X), gallagerObj W 0 π = 1 := by
            intro π
            unfold gallagerObj
            simp only [add_zero, div_one, Real.rpow_one]
            rw [Finset.sum_comm]
            have h1 : ∀ a : X ⊕ X, ∑ y : Option Y, π a * W.prob a y = π a := fun a => by
              rw [← Finset.mul_sum, W.row_sum a, mul_one]
            simp_rw [h1, π.sum_eq_one]
          apply le_antisymm
          · exact (gallagerZ_le W 0 Simplex.uniform).trans (le_of_eq (hall1 _))
          · exact le_gallagerZ W 0 fun π => le_of_eq (hall1 π).symm
        unfold gallagerG
        rw [hZ1, Real.log_one, neg_zero, zero_mul, sub_zero]
        have : 0 ≤ D / κ := div_nonneg hD_pos.le hκ_pos.le
        linarith
      · -- `ρ > 0`: Hölder + row-wise exponential Jensen + 1D convexity tangent + `sphere_cap`.
        let p : ℝ := 1 + ρ
        have hp_gt1 : 1 < p := by dsimp only [p]; linarith
        have hp_pos : 0 < p := by linarith
        have h1me_pos : 0 < 1 - ε := sub_pos.mpr hε1
        let c : ℝ := 1 - ε ^ (1 / p)
        have hε_rpow_pos : 0 < ε ^ (1 / p) := Real.rpow_pos_of_pos hε0 _
        have hε_rpow_lt1 : ε ^ (1 / p) < 1 := Real.rpow_lt_one hε0.le hε1 (by positivity)
        have hc_pos : 0 < c := sub_pos.mpr hε_rpow_lt1
        have hc_lt_1me : c < 1 - ε := by
          have h1 : ε < ε ^ (1 / p) := by
            conv_lhs => rw [← Real.rpow_one ε]
            exact Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 (by rw [div_lt_one hp_pos]; exact hp_gt1)
          dsimp only [c]; linarith
        have hρc_le_D : ρ * c ≤ D := by
          have hε_exp : ε ^ (1 / p) = Real.exp (-D / p) := by
            rw [Real.rpow_def_of_pos hε0]
            congr 1; dsimp only [D]; ring
          have h1 := Real.add_one_le_exp (-D / p)
          have hneg : -D / p = -(D / p) := neg_div p D
          have hc_le : c ≤ D / p := by dsimp only [c]; rw [hε_exp]; linarith only [h1, hneg]
          have h2 : ρ * c ≤ ρ * (D / p) := mul_le_mul_of_nonneg_left hc_le hρ_pos.le
          have h3 : ρ * (D / p) ≤ D := by
            rw [mul_div_assoc', div_le_iff₀ hp_pos]
            have : ρ ≤ p := by dsimp only [p]; linarith
            nlinarith only [this, hD_pos]
          linarith
        let tρ : ℝ := (c / (1 - ε)) ^ (1 / ρ)
        have htρ_pos : 0 < tρ := Real.rpow_pos_of_pos (div_pos hc_pos h1me_pos) _
        have htρ_le1 : tρ ≤ 1 :=
          Real.rpow_le_one (div_nonneg hc_pos.le h1me_pos.le) ((div_le_one h1me_pos).mpr hc_lt_1me.le) (by positivity)
        have htρ_pow : tρ ^ ρ = c / (1 - ε) := by
          dsimp only [tρ]
          rw [← Real.rpow_mul (div_nonneg hc_pos.le h1me_pos.le), one_div_mul_cancel hρ_pos.ne', Real.rpow_one]
        let A : ℝ := 1 / (1 + c * tρ / κ)
        let B : ℝ := (tρ / κ) / (1 + c * tρ / κ)
        have hden_pos : 0 < 1 + c * tρ / κ := by positivity
        have hA_pos : 0 < A := div_pos one_pos hden_pos
        have hB_pos : 0 < B := div_pos (div_pos htρ_pos hκ_pos) hden_pos
        have hAB_sum : A + c * B = 1 := by
          dsimp only [A, B]; field_simp [hden_pos.ne', hκ_pos.ne']
        have hstat : c * A ^ ρ = (1 - ε) * κ ^ ρ * B ^ ρ := by
          have hB_eq : B = (tρ / κ) * A := by dsimp only [A, B]; ring
          rw [hB_eq, Real.mul_rpow (div_nonneg htρ_pos.le hκ_pos.le) hA_pos.le,
            Real.div_rpow htρ_pos.le hκ_pos.le, htρ_pow]
          have hκρ_ne : κ ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hκ_pos ρ).ne'
          field_simp [h1me_pos.ne', hκρ_ne]
        -- Row-wise Jensen inequality: for every `x : X`,
        -- `κ ^ (-ρ / p) * exp (-Cb / p) ≤ ∑ y, Q₀ y ^ (ρ / p) * W₀.prob x y ^ (1 / p)`.
        have hrow_jensen : ∀ x : X,
            κ ^ (-ρ / p) * Real.exp (-Cb / p) ≤
              ∑ y : Y, (Q₀ y) ^ (ρ / p) * (W₀.prob x y) ^ (1 / p) := by
          intro x
          let Sx : Finset Y := Finset.univ.filter (fun y : Y => 0 < W₀.prob x y)
          let V : Y → ℝ := tiltedKernel W₀ Q₀ x
          have hV_eq : ∀ y ∈ Sx, V y = κ * Q₀ y := by
            intro y hy
            have hp_xy : 0 < W₀.prob x y := (Finset.mem_filter.mp hy).2
            dsimp only [V]; unfold tiltedKernel
            simp only [hp_xy, ↓reduceIte]
            rw [hQ₀_row x]
            dsimp only [κ]; field_simp [hκ_pos.ne']
          have hV_nn : ∀ y ∈ Sx, 0 ≤ V y := fun y hy => by
            rw [hV_eq y hy]; exact mul_nonneg hκ_pos.le (Q₀.nonneg y)
          have hV_sum : ∑ y ∈ Sx, V y = 1 := by
            have h1 := (tiltedSimplex W₀ hQ₀_mem x).sum_eq_one
            rw [Finset.sum_subset (Finset.subset_univ Sx)]
            · exact h1
            · intro y _ hy
              have hnot : ¬ (0 < W₀.prob x y) := by simpa [Sx] using hy
              simp [V, tiltedKernel, hnot]
          have hj := convexOn_exp.map_sum_le hV_nn hV_sum
            (p := fun y => -(1 / p) * Real.log (V y / W₀.prob x y)) (fun _ _ => Set.mem_univ _)
          simp only [smul_eq_mul] at hj
          have hkl_sum : ∑ y ∈ Sx, V y * (-(1 / p) * Real.log (V y / W₀.prob x y)) = -Cb / p := by
            have h1 : ∑ y ∈ Sx, V y * (-(1 / p) * Real.log (V y / W₀.prob x y)) =
                -(1 / p) * ∑ y ∈ Sx, V y * Real.log (V y / W₀.prob x y) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
            have h2 : ∑ y ∈ Sx, V y * Real.log (V y / W₀.prob x y) = klDivFun V (W₀.prob x) := by
              unfold klDivFun
              refine Finset.sum_subset (Finset.subset_univ Sx) fun y _ hy => ?_
              have hnot : ¬ (0 < W₀.prob x y) := by simpa [Sx] using hy
              simp [V, tiltedKernel, hnot]
            rw [h1, h2, hQ₀_kl x]
            dsimp only [Cb]; ring
          rw [hkl_sum] at hj
          have hterm_eq : ∀ y ∈ Sx,
              κ ^ (-ρ / p) * (V y * Real.exp (-(1 / p) * Real.log (V y / W₀.prob x y))) =
                (Q₀ y) ^ (ρ / p) * (W₀.prob x y) ^ (1 / p) := by
            intro y hy
            have hp_xy : 0 < W₀.prob x y := (Finset.mem_filter.mp hy).2
            have hVy_pos : 0 < V y := by rw [hV_eq y hy]; exact mul_pos hκ_pos (hQ₀_pos y)
            have hexp_eq : Real.exp (-(1 / p) * Real.log (V y / W₀.prob x y)) =
                (W₀.prob x y / V y) ^ (1 / p) := by
              rw [Real.rpow_def_of_pos (div_pos hp_xy hVy_pos),
                Real.log_div hp_xy.ne' hVy_pos.ne', Real.log_div hVy_pos.ne' hp_xy.ne']
              congr 1; ring
            rw [hexp_eq, Real.div_rpow hp_xy.le hVy_pos.le]
            have hVy_pow : V y * ((W₀.prob x y) ^ (1 / p) / (V y) ^ (1 / p)) =
                (V y) ^ (ρ / p) * (W₀.prob x y) ^ (1 / p) := by
              have h1m : 1 - 1 / p = ρ / p := by dsimp only [p]; field_simp [hp_pos.ne']; ring
              have hdiv : V y / (V y) ^ (1 / p) = (V y) ^ (ρ / p) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (V y)]
                rw [← Real.rpow_sub hVy_pos, h1m]
              rw [← mul_div_assoc, mul_comm (V y), mul_div_assoc, hdiv, mul_comm]
            rw [hVy_pow, hV_eq y hy, Real.mul_rpow hκ_pos.le (hQ₀_pos y).le, ← mul_assoc, ← mul_assoc,
              ← Real.rpow_add hκ_pos]
            have hzero : -ρ / p + ρ / p = 0 := by ring
            rw [hzero, Real.rpow_zero, one_mul]
          calc κ ^ (-ρ / p) * Real.exp (-Cb / p)
              ≤ κ ^ (-ρ / p) * ∑ y ∈ Sx, V y * Real.exp (-(1 / p) * Real.log (V y / W₀.prob x y)) :=
                mul_le_mul_of_nonneg_left hj (Real.rpow_pos_of_pos hκ_pos _).le
            _ = ∑ y ∈ Sx, (Q₀ y) ^ (ρ / p) * (W₀.prob x y) ^ (1 / p) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm_eq
            _ ≤ ∑ y : Y, (Q₀ y) ^ (ρ / p) * (W₀.prob x y) ^ (1 / p) :=
                Finset.sum_le_univ_sum_of_nonneg fun y =>
                  mul_nonneg (Real.rpow_nonneg (Q₀.nonneg y) _) (Real.rpow_nonneg (W₀.nonneg x y) _)
        -- Lower bound `gallagerObj W ρ π` uniformly over all `π : Simplex (X ⊕ X)`.
        have hobj_lb : ∀ π : Simplex (X ⊕ X),
            Real.exp (-Cb) * κ ^ (-ρ) * A ^ ρ ≤ gallagerObj W ρ π := by
          intro π
          let u : ℝ := copyFrac π
          have hu0 : 0 ≤ u := copyFrac_nonneg π
          have hu1 : u ≤ 1 := copyFrac_le_one π
          have h1mcu_nn : 0 ≤ 1 - c * u := by nlinarith only [hc_pos, hc_lt_1me, hε0, hu0, hu1]
          let wX : X → ℝ := fun x => π (Sum.inl x) + π (Sum.inr x) * ε ^ (1 / p)
          have hwX_nn : ∀ x : X, 0 ≤ wX x := fun x =>
            add_nonneg (π.nonneg _) (mul_nonneg (π.nonneg _) hε_rpow_pos.le)
          have hwX_sum : ∑ x : X, wX x = 1 - c * u := by
            have hsum_split : (∑ x : X, π (Sum.inl x)) + (∑ x : X, π (Sum.inr x)) = 1 := by
              have h := π.sum_eq_one; rwa [Fintype.sum_sum_type] at h
            have hsum_w : ∑ x : X, wX x = (∑ x : X, π (Sum.inl x)) + (∑ x : X, π (Sum.inr x)) * ε ^ (1 / p) := by
              dsimp only [wX]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            have hu_def : u = ∑ x : X, π (Sum.inr x) := rfl
            have hleft : ∑ x : X, π (Sum.inl x) = 1 - u := by linarith only [hsum_split, hu_def]
            rw [hsum_w, hleft, ← hu_def]; dsimp only [c]; ring
          let s : Y → ℝ := fun y => ∑ x : X, wX x * (W₀.prob x y) ^ (1 / p)
          have hs_nn : ∀ y : Y, 0 ≤ s y := fun y =>
            Finset.sum_nonneg fun x _ => mul_nonneg (hwX_nn x) (Real.rpow_nonneg (W₀.nonneg x y) _)
          -- Split `gallagerObj W ρ π = (∑ y : Y, s y ^ p) + (1 - ε) * u ^ p`.
          have hsplit_obj : gallagerObj W ρ π = (∑ y : Y, (s y) ^ p) + (1 - ε) * u ^ p := by
            unfold gallagerObj
            rw [Fintype.sum_option, add_comm]
            congr 1
            · refine Finset.sum_congr rfl fun y _ => ?_
              congr 1
              rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [W, commonCopyDMC, wX]
              rw [Real.mul_rpow hε0.le (W₀.nonneg x y)]
              ring
            · have hnone : (∑ a : X ⊕ X, π a * (W.prob a none) ^ (1 / p)) = u * (1 - ε) ^ (1 / p) := by
                rw [Fintype.sum_sum_type]
                have hleft : ∑ x : X, π (Sum.inl x) * (W.prob (Sum.inl x) none) ^ (1 / p) = 0 := by
                  refine Finset.sum_eq_zero fun x _ => ?_
                  simp only [W, commonCopyDMC, Real.zero_rpow (one_div_pos.mpr hp_pos).ne', mul_zero]
                rw [hleft, zero_add]
                dsimp only [W, commonCopyDMC, u, copyFrac]
                rw [← Finset.sum_mul]
              rw [hnone, Real.mul_rpow hu0 (Real.rpow_nonneg h1me_pos.le _),
                ← Real.rpow_mul h1me_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one, mul_comm]
          -- Hölder on `∑ y : Y, (s y) ^ p` via `convexOn_rpow`.
          have hholder : (∑ y : Y, (Q₀ y) ^ (ρ / p) * s y) ^ p ≤ ∑ y : Y, (s y) ^ p := by
            have hj := (convexOn_rpow hp_gt1.le).map_sum_le
              (t := Finset.univ) (w := fun y => Q₀ y) (p := fun y => s y / (Q₀ y) ^ (1 / p))
              (fun y _ => Q₀.nonneg y) Q₀.sum_eq_one
              (fun y _ => div_nonneg (hs_nn y) (Real.rpow_pos_of_pos (hQ₀_pos y) _).le)
            have hlhs : ∑ y : Y, Q₀ y * (s y / (Q₀ y) ^ (1 / p)) = ∑ y : Y, (Q₀ y) ^ (ρ / p) * s y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              have h1m : 1 - 1 / p = ρ / p := by dsimp only [p]; field_simp [hp_pos.ne']; ring
              have hq_div : Q₀ y / (Q₀ y) ^ (1 / p) = (Q₀ y) ^ (ρ / p) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (Q₀ y)]
                rw [← Real.rpow_sub (hQ₀_pos y), h1m]
              rw [← mul_div_assoc, mul_comm (Q₀ y), mul_div_assoc, hq_div, mul_comm]
            have hrhs : ∑ y : Y, Q₀ y * (s y / (Q₀ y) ^ (1 / p)) ^ p = ∑ y : Y, (s y) ^ p := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Real.div_rpow (hs_nn y) (Real.rpow_pos_of_pos (hQ₀_pos y) _).le,
                ← Real.rpow_mul (hQ₀_pos y).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
                mul_div_cancel₀ _ (hQ₀_pos y).ne']
            simpa only [smul_eq_mul, hlhs, hrhs] using hj
          -- Combine Hölder with `hrow_jensen`.
          have hsum_qs_lb : (1 - c * u) * (κ ^ (-ρ / p) * Real.exp (-Cb / p)) ≤
              ∑ y : Y, (Q₀ y) ^ (ρ / p) * s y := by
            have hswap : ∑ y : Y, (Q₀ y) ^ (ρ / p) * s y =
                ∑ x : X, wX x * ∑ y : Y, (Q₀ y) ^ (ρ / p) * (W₀.prob x y) ^ (1 / p) := by
              dsimp only [s]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
            rw [hswap]
            calc (1 - c * u) * (κ ^ (-ρ / p) * Real.exp (-Cb / p))
                = ∑ x : X, wX x * (κ ^ (-ρ / p) * Real.exp (-Cb / p)) := by
                    rw [← Finset.sum_mul, hwX_sum]
              _ ≤ ∑ x : X, wX x * ∑ y : Y, (Q₀ y) ^ (ρ / p) * (W₀.prob x y) ^ (1 / p) :=
                    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow_jensen x) (hwX_nn x)
          have hmain_y : Real.exp (-Cb) * κ ^ (-ρ) * (1 - c * u) ^ p ≤ ∑ y : Y, (s y) ^ p := by
            have hpow := Real.rpow_le_rpow (mul_nonneg h1mcu_nn (by positivity)) hsum_qs_lb hp_pos.le
            have hrew : ((1 - c * u) * (κ ^ (-ρ / p) * Real.exp (-Cb / p))) ^ p =
                Real.exp (-Cb) * κ ^ (-ρ) * (1 - c * u) ^ p := by
              rw [Real.mul_rpow h1mcu_nn (by positivity),
                Real.mul_rpow (Real.rpow_nonneg hκ_pos.le _) (Real.exp_pos _).le,
                ← Real.rpow_mul hκ_pos.le, div_mul_cancel₀ _ hp_pos.ne',
                ← Real.exp_mul, div_mul_cancel₀ _ hp_pos.ne']
              ring
            rw [hrew] at hpow
            exact hpow.trans hholder
          -- Factor out `exp (-Cb) * κ ^ (-ρ)` from `(1 - ε) * u ^ p` using `exp (-Cb) ≤ 1`.
          have hexp_le1 : Real.exp (-Cb) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hnone_lb : Real.exp (-Cb) * κ ^ (-ρ) * ((1 - ε) * κ ^ ρ * u ^ p) ≤ (1 - ε) * u ^ p := by
            have hrew : Real.exp (-Cb) * κ ^ (-ρ) * ((1 - ε) * κ ^ ρ * u ^ p) =
                Real.exp (-Cb) * ((1 - ε) * u ^ p) := by
              have hinv : κ ^ (-ρ) * κ ^ ρ = 1 := by
                rw [← Real.rpow_add hκ_pos, neg_add_cancel, Real.rpow_zero]
              calc Real.exp (-Cb) * κ ^ (-ρ) * ((1 - ε) * κ ^ ρ * u ^ p)
                  = Real.exp (-Cb) * (κ ^ (-ρ) * κ ^ ρ) * ((1 - ε) * u ^ p) := by ring
                _ = Real.exp (-Cb) * ((1 - ε) * u ^ p) := by rw [hinv, mul_one]
            rw [hrew]
            exact mul_le_of_le_one_left (mul_nonneg h1me_pos.le (Real.rpow_nonneg hu0 p)) hexp_le1
          -- Apply 1D convexity tangent + `RateChecks.Scale.stationary_value`.
          have htan1 := rpow_tangent_pos hρ_pos.le hA_pos h1mcu_nn
          have htan2 := rpow_tangent_pos hρ_pos.le hB_pos hu0
          have htan2_scaled := mul_le_mul_of_nonneg_left htan2 (mul_nonneg h1me_pos.le (Real.rpow_nonneg hκ_pos.le ρ))
          have hA_pow : A ^ (1 + ρ) = A * A ^ ρ := by rw [Real.rpow_add hA_pos, Real.rpow_one]
          have hB_pow : B ^ (1 + ρ) = B * B ^ ρ := by rw [Real.rpow_add hB_pos, Real.rpow_one]
          have hsv := RateChecks.Scale.stationary_value (u := u) hstat
          have hAB_val : A ^ (1 + ρ) + (1 - ε) * κ ^ ρ * B ^ (1 + ρ) = A ^ ρ := by
            rw [hA_pow, hB_pow]
            calc A * A ^ ρ + (1 - ε) * κ ^ ρ * (B * B ^ ρ)
                = A * A ^ ρ + B * ((1 - ε) * κ ^ ρ * B ^ ρ) := by ring
              _ = A * A ^ ρ + B * (c * A ^ ρ) := by rw [← hstat]
              _ = (A + c * B) * A ^ ρ := by ring
              _ = A ^ ρ := by rw [hAB_sum, one_mul]
          have h1d : A ^ ρ ≤ (1 - c * u) ^ p + (1 - ε) * κ ^ ρ * u ^ p := by
            dsimp only [p]
            have hlin : A ^ ρ =
                (A ^ (1 + ρ) + (1 - ε) * κ ^ ρ * B ^ (1 + ρ)) +
                  (1 + ρ) * (A ^ ρ * (1 - c * u - A) + (1 - ε) * κ ^ ρ * B ^ ρ * (u - B)) := by
              have hterm_u : A ^ ρ * (1 - c * u - A) + (1 - ε) * κ ^ ρ * B ^ ρ * (u - B) =
                  ((1 - c * u) * A ^ ρ + (1 - ε) * κ ^ ρ * u * B ^ ρ) -
                    (A * A ^ ρ + B * ((1 - ε) * κ ^ ρ * B ^ ρ)) := by ring
              rw [hAB_val, hterm_u, hsv, ← hstat]
              have hAB_eq2 : A * A ^ ρ + B * (c * A ^ ρ) = A ^ ρ := by
                calc A * A ^ ρ + B * (c * A ^ ρ) = (A + c * B) * A ^ ρ := by ring
                  _ = A ^ ρ := by rw [hAB_sum, one_mul]
              rw [hAB_eq2, sub_self, mul_zero, add_zero]
            linarith only [htan1, htan2_scaled, hlin]
          rw [hsplit_obj]
          have hfac : Real.exp (-Cb) * κ ^ (-ρ) * A ^ ρ ≤
              Real.exp (-Cb) * κ ^ (-ρ) * ((1 - c * u) ^ p + (1 - ε) * κ ^ ρ * u ^ p) :=
            mul_le_mul_of_nonneg_left h1d (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hκ_pos _).le)
          linarith only [hmain_y, hnone_lb, hfac]
        -- Take `sInf` over `π`, apply `-Real.log`, and bound via `RateChecks.Scale.sphere_cap`.
        have hZ_lb : Real.exp (-Cb) * κ ^ (-ρ) * A ^ ρ ≤ gallagerZ W ρ :=
          le_gallagerZ W ρ hobj_lb
        have hZ_pos : 0 < Real.exp (-Cb) * κ ^ (-ρ) * A ^ ρ := by positivity
        have hlog := Real.log_le_log hZ_pos hZ_lb
        have hlog_lhs : Real.log (Real.exp (-Cb) * κ ^ (-ρ) * A ^ ρ) =
            -Cb - ρ * Real.log κ - ρ * Real.log (1 + c * tρ / κ) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hκ_pos _).ne',
            Real.log_exp, Real.log_rpow hκ_pos, Real.log_rpow hA_pos]
          dsimp only [A]
          rw [Real.log_div one_ne_zero hden_pos.ne', Real.log_one]
          ring
        have hcap := RateChecks.Scale.sphere_cap hρ_pos.le hκ_pos htρ_pos.le htρ_le1 hc_pos.le hρc_le_D
        have hR0_eq : R0 W = Real.log κ := by
          dsimp only [W, κ]; rw [commonCopyDMC_R0 W₀ hε0 hε1]; rfl
        unfold gallagerG
        rw [hR0_eq]
        linarith only [hlog, hlog_lhs, hcap]
    have hnn : 0 ≤ Cb + D / κ := add_nonneg hCb_nn (div_nonneg hD_pos.le hκ_pos.le)
    unfold spherePackingReal
    rw [← ENNReal.toReal_ofReal hnn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hsp_le
  exact le_antisymm hub hlb

/-! #### 7.4 Flagship `DW` & `DZ` Theorems -/

/-- Exact dimensionless critical exponent `β_4` of the double-`K_4` family (`DW` & `DZ`). -/
noncomputable def beta4 : ℝ :=
  universalF 4 (1 / 2) (1 / 4)

/-- Exact sphere-packing exponent of `doubleK4DMC ε` at `R₀ = ln 4` (`DW`). -/
theorem doubleK4DMC_spherePackingReal (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    spherePackingReal (doubleK4DMC ε hε0 hε1) (Real.log 4) = (-Real.log ε) / 4 := by
  have hR0 : R0 (doubleK4DMC ε hε0 hε1) = Real.log 4 := by
    unfold doubleK4DMC; rw [commonCopyDMC_R0, k4Base_R0 doubleK4Base doubleK4Base_supp_iff]
  rw [← hR0]
  have h := commonCopyDMC_spherePackingReal_of_const_kl doubleK4Base hε0 hε1
    Simplex.uniform
    (fun y => by simp [Simplex.uniform])
    (fun x => by rw [k4Base_uniform_rowSuppMass doubleK4Base doubleK4Base_supp_iff,
      k4Base_kappa doubleK4Base doubleK4Base_supp_iff])
    (fun x => by rw [doubleK4Base_tilted_kl_uniform, doubleK4Base_B_Y])
  rw [doubleK4Base_B_Y, k4Base_kappa doubleK4Base doubleK4Base_supp_iff, zero_add] at h
  exact h

/-- Exact normalized sphere-packing parameter `t = 1 / 4` for `doubleK4DMC ε`. -/
theorem doubleK4DMC_normSpParam (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    normSpParam doubleK4Base ε hε0 hε1 = 1 / 4 := by
  have hD : -Real.log ε ≠ 0 := (neg_pos.mpr (Real.log_neg hε0 hε1)).ne'
  have hR0 : R0 (commonCopyDMC doubleK4Base ε hε0 hε1) = Real.log 4 := by
    rw [commonCopyDMC_R0, k4Base_R0 doubleK4Base doubleK4Base_supp_iff]
  unfold normSpParam
  rw [hR0, doubleK4Base_B_Y, sub_zero]
  change spherePackingReal (doubleK4DMC ε hε0 hε1) (Real.log 4) / (-Real.log ε) = 1 / 4
  rw [doubleK4DMC_spherePackingReal ε hε0 hε1, div_right_comm, div_self hD]

/-- Exact sphere-packing exponent of `asymmetric47DMC ε` at `R₀ = ln 4` (`DZ` (1)). -/
theorem asymmetric47DMC_spherePackingReal (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    spherePackingReal (asymmetric47DMC ε hε0 hε1) (Real.log 4) =
      Real.log (47 / 36) + (-Real.log ε) / 4 := by
  have hR0 : R0 (asymmetric47DMC ε hε0 hε1) = Real.log 4 := by
    unfold asymmetric47DMC; rw [commonCopyDMC_R0, k4Base_R0 asymmetric47Base asymmetric47Base_supp_iff]
  rw [← hR0]
  have h := commonCopyDMC_spherePackingReal_of_const_kl asymmetric47Base hε0 hε1
    Simplex.uniform
    (fun y => by simp [Simplex.uniform])
    (fun x => by rw [k4Base_uniform_rowSuppMass asymmetric47Base asymmetric47Base_supp_iff,
      k4Base_kappa asymmetric47Base asymmetric47Base_supp_iff])
    (fun x => by rw [asymmetric47Base_tilted_kl_uniform, asymmetric47Base_B_Y])
  rw [asymmetric47Base_B_Y, k4Base_kappa asymmetric47Base asymmetric47Base_supp_iff] at h
  exact h

/-- Exact normalized sphere-packing parameter `t = 1 / 4` for `asymmetric47DMC ε`. -/
theorem asymmetric47DMC_normSpParam (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    normSpParam asymmetric47Base ε hε0 hε1 = 1 / 4 := by
  have hD : -Real.log ε ≠ 0 := (neg_pos.mpr (Real.log_neg hε0 hε1)).ne'
  have hR0 : R0 (commonCopyDMC asymmetric47Base ε hε0 hε1) = Real.log 4 := by
    rw [commonCopyDMC_R0, k4Base_R0 asymmetric47Base asymmetric47Base_supp_iff]
  unfold normSpParam
  rw [hR0, asymmetric47Base_B_Y]
  change (spherePackingReal (asymmetric47DMC ε hε0 hε1) (Real.log 4) - Real.log (47 / 36)) / (-Real.log ε) = 1 / 4
  rw [asymmetric47DMC_spherePackingReal ε hε0 hε1, add_sub_cancel_left, div_right_comm, div_self hD]

/-- Exact critical exponent of `doubleK4DMC ε` equals `(-Real.log ε) * beta4` (`DW`). -/
theorem doubleK4DMC_criticalExp (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    criticalExp (doubleK4DMC ε hε0 hε1) = (-Real.log ε) * beta4 := by
  have hκ_eq := k4Base_kappa doubleK4Base doubleK4Base_supp_iff
  have hr_eq := k4Base_disjointSupportCount doubleK4Base doubleK4Base_supp_iff
  have hα_eq := k4Base_alphaPack doubleK4Base doubleK4Base_supp_iff
  have hfull := k4Base_full_activeOptimalOutputs doubleK4Base doubleK4Base_supp_iff
  have ht := doubleK4DMC_normSpParam ε hε0 hε1
  have h := commonCopyDMC_criticalExp_eq_universalF doubleK4Base hε0 hε1
    (by omega) (by rw [hr_eq, hκ_eq]; norm_num) hfull (by rw [ht]; norm_num)
  rw [doubleK4Base_B_Y, zero_add, hκ_eq, hα_eq, ht] at h
  exact h

/-- Exact critical exponent of `asymmetric47DMC ε` equals `ln(47/36) + (-Real.log ε) * beta4` (`DZ` (1)). -/
theorem asymmetric47DMC_criticalExp (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    criticalExp (asymmetric47DMC ε hε0 hε1) = Real.log (47 / 36) + (-Real.log ε) * beta4 := by
  have hκ_eq := k4Base_kappa asymmetric47Base asymmetric47Base_supp_iff
  have hr_eq := k4Base_disjointSupportCount asymmetric47Base asymmetric47Base_supp_iff
  have hα_eq := k4Base_alphaPack asymmetric47Base asymmetric47Base_supp_iff
  have hfull := k4Base_full_activeOptimalOutputs asymmetric47Base asymmetric47Base_supp_iff
  have ht := asymmetric47DMC_normSpParam ε hε0 hε1
  have h := commonCopyDMC_criticalExp_eq_universalF asymmetric47Base hε0 hε1
    (by omega) (by rw [hr_eq, hκ_eq]; norm_num) hfull (by rw [ht]; norm_num)
  rw [asymmetric47Base_B_Y, hκ_eq, hα_eq, ht] at h
  exact h

/-- Sharp strict bounds on `beta4`: `1 / 2 + 1 / 32000 < beta4 < 1` (`DX` & `DY`). -/
theorem beta4_bounds : 1 / 2 + 1 / 32000 < beta4 ∧ beta4 < 1 := by
  have hε0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hε1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hκ_eq := k4Base_kappa doubleK4Base doubleK4Base_supp_iff
  have hr_eq := k4Base_disjointSupportCount doubleK4Base doubleK4Base_supp_iff
  have hα_eq := k4Base_alphaPack doubleK4Base doubleK4Base_supp_iff
  have hfull := k4Base_full_activeOptimalOutputs doubleK4Base doubleK4Base_supp_iff
  have ht := doubleK4DMC_normSpParam (1 / 2) hε0 hε1
  have hβ_eq : beta4 = normCritExp doubleK4Base (1 / 2) hε0 hε1 := by
    have h := universalF_eq_normCritExp doubleK4Base hε0 hε1
      (by omega) (by rw [hr_eq, hκ_eq]; norm_num) hfull (by rw [ht]; norm_num)
    rw [hκ_eq, hα_eq, ht] at h
    exact h
  rw [hβ_eq]
  constructor
  · have hdx := commonCopyDMC_strict_gain_DX doubleK4Base hε0 hε1
      (by omega) (by rw [hr_eq, hκ_eq]; norm_num) hfull
      (k := 4) le_rfl hκ_eq (by rw [hα_eq]; norm_num)
    linarith
  · exact commonCopyDMC_normCritExp_lt_one_of_lt doubleK4Base hε0 hε1
      (by omega) (by rw [hr_eq, hκ_eq]; norm_num) hfull
      (by rw [hα_eq, hκ_eq]; norm_num) (by rw [ht]; norm_num)

/-- Strict four-way exponent separation for `asymmetric47DMC ε` (`DZ` & `RateChecks.Endpoint.strict_example`):
    `ln(47/36) + D/4 < ln(47/36) + D/2 < criticalExp (asymmetric47DMC ε) < ln(47/36) + D`. -/
theorem asymmetric47DMC_strict_ordering (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let D : ℝ := -Real.log ε
    Real.log (47 / 36) + D / 4 < Real.log (47 / 36) + D / 2 ∧
    Real.log (47 / 36) + D / 2 < criticalExp (asymmetric47DMC ε hε0 hε1) ∧
    criticalExp (asymmetric47DMC ε hε0 hε1) < Real.log (47 / 36) + D := by
  dsimp only
  rw [asymmetric47DMC_criticalExp ε hε0 hε1]
  exact RateChecks.Endpoint.strict_example (neg_pos.mpr (Real.log_neg hε0 hε1))
    beta4_bounds.1 beta4_bounds.2

/-- Exact message count at `R = ln 4`: `exactMsgCount n (Real.log 4) = 4 ^ n`. -/
theorem exactMsgCount_log_four (n : ℕ) : exactMsgCount n (Real.log 4) = 4 ^ n := by
  unfold exactMsgCount
  have hexp : Real.exp ((n : ℝ) * Real.log 4) = ((4 ^ n : ℕ) : ℝ) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
    push_cast; rfl
  rw [hexp, Nat.ceil_natCast]

/-- Support & cost invariants of `asymmetric47DMC ε` (`DZ` §2). -/
theorem asymmetric47DMC_invariants (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    kappa (asymmetric47DMC ε hε0 hε1) = 4 ∧
    R0 (asymmetric47DMC ε hε0 hε1) = Real.log 4 ∧
    disjointSupportCount (asymmetric47DMC ε hε0 hε1) = 2 ∧
    alphaPack (asymmetric47DMC ε hε0 hε1) = 1 / 2 := by
  unfold asymmetric47DMC
  exact ⟨by rw [commonCopyDMC_kappa, k4Base_kappa asymmetric47Base asymmetric47Base_supp_iff],
    by rw [commonCopyDMC_R0, k4Base_R0 asymmetric47Base asymmetric47Base_supp_iff],
    by rw [commonCopyDMC_disjointSupportCount, k4Base_disjointSupportCount asymmetric47Base asymmetric47Base_supp_iff],
    by rw [commonCopyDMC_alphaPack, k4Base_alphaPack asymmetric47Base asymmetric47Base_supp_iff]⟩

/-- **Flagship `DZ` Exact Limit Theorem**:
    For every `ε ∈ (0, 1)`, at the exact message count `M_n = 4 ^ n = exactMsgCount n (Real.log 4)`,
    both `expMaxReal` and `expAvReal` of `asymmetric47DMC ε` converge to
    `Real.log (47 / 36) + (-Real.log ε) * beta4`. -/
theorem asymmetric47DMC_exact_limits (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ => expMaxReal (asymmetric47DMC ε hε0 hε1) n (4 ^ n))
      atTop (𝓝 (Real.log (47 / 36) + (-Real.log ε) * beta4)) ∧
    Tendsto (fun n : ℕ => expAvReal (asymmetric47DMC ε hε0 hε1) n (4 ^ n))
      atTop (𝓝 (Real.log (47 / 36) + (-Real.log ε) * beta4)) := by
  obtain ⟨hκ, hR0, hr, _⟩ := asymmetric47DMC_invariants ε hε0 hε1
  have hlim := critical_exact_limit_DP (asymmetric47DMC ε hε0 hε1)
    (by omega) (by rw [hr, hκ]; norm_num)
  rw [asymmetric47DMC_criticalExp ε hε0 hε1] at hlim
  have hM : ∀ n : ℕ, exactMsgCount n (R0 (asymmetric47DMC ε hε0 hε1)) = 4 ^ n := fun n => by
    rw [hR0, exactMsgCount_log_four n]
  exact ⟨by simpa [hM] using hlim.1, by simpa [hM] using hlim.2.1⟩

/-- **Flagship `DW` Exact Limit Theorem**:
    For every `ε ∈ (0, 1)`, at the exact message count `M_n = 4 ^ n = exactMsgCount n (Real.log 4)`,
    both `expMaxReal` and `expAvReal` of `doubleK4DMC ε` converge to `(-Real.log ε) * beta4`. -/
theorem doubleK4DMC_exact_limits (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ => expMaxReal (doubleK4DMC ε hε0 hε1) n (4 ^ n))
      atTop (𝓝 ((-Real.log ε) * beta4)) ∧
    Tendsto (fun n : ℕ => expAvReal (doubleK4DMC ε hε0 hε1) n (4 ^ n))
      atTop (𝓝 ((-Real.log ε) * beta4)) := by
  have hκ : kappa (doubleK4DMC ε hε0 hε1) = 4 := by
    unfold doubleK4DMC; rw [commonCopyDMC_kappa, k4Base_kappa doubleK4Base doubleK4Base_supp_iff]
  have hR0 : R0 (doubleK4DMC ε hε0 hε1) = Real.log 4 := by
    unfold doubleK4DMC; rw [commonCopyDMC_R0, k4Base_R0 doubleK4Base doubleK4Base_supp_iff]
  have hr : disjointSupportCount (doubleK4DMC ε hε0 hε1) = 2 := by
    unfold doubleK4DMC; rw [commonCopyDMC_disjointSupportCount,
      k4Base_disjointSupportCount doubleK4Base doubleK4Base_supp_iff]
  have hlim := critical_exact_limit_DP (doubleK4DMC ε hε0 hε1)
    (by omega) (by rw [hr, hκ]; norm_num)
  rw [doubleK4DMC_criticalExp ε hε0 hε1] at hlim
  have hM : ∀ n : ℕ, exactMsgCount n (R0 (doubleK4DMC ε hε0 hε1)) = 4 ^ n := fun n => by
    rw [hR0, exactMsgCount_log_four n]
  exact ⟨by simpa [hM] using hlim.1, by simpa [hM] using hlim.2.1⟩

end ExplicitAsymmetricDZ

end FeedbackDMC.TrackD
