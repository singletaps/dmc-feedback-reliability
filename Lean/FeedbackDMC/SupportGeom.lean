module

public import FeedbackDMC.FeedbackCode
public import FeedbackDMC.RatLP
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Support Geometry, Support Minimax Game, Gallager Functions, and Sphere-Packing Exponent

Shared geometric and information-theoretic infrastructure consumed by Track C, Track D, and `Main`:

1. **Disjoint support count `r(W)`** (`disjointSupportCount`):
   maximum cardinality of a pairwise-disjoint row-support family, equivalence with
   `PairwiseIntersecting`, existence of disjoint pairs, and invariance under `trimZeroCols`.
2. **Support minimax game** (`colLoad`, `rowSuppMass`, `suppMatQ`, `invKappaQ`, `kappaQ`,
   `kappa`, `R0`, `optInputDists`, `optOutputDists`, `activeOptimalOutputs`, `supportOptInputs`,
   `coreBalancedInputs`):
   rational minimax duality via `RatLP`, bounds `1 ≤ r(W) ≤ κ(W) ≤ min(|X|, |activeOutputs W|)`,
   complementary slackness, rational interior optimal output `Q^int` supported on `Y_*`,
   rational strict-slack optimal input `U⁰` on `Y \ Y_*`, and `κ = 1, R0 = 0` for strictly
   positive channels.
3. **Channel composition & data processing** (`DMC.comp`, `DMC.smoothKernel`, `DMC.smooth_eq_comp`).
4. **Gallager functions** (`gallagerObj`, `gallagerZ`, `gallagerG`):
   attainment on the simplex, monotonicity in `ρ`, sharp two-sided bounds in terms of `κ`, `R0`,
   `w_*`, and `|activeOutputs W|`, asymptotic slope `G_W(ρ)/ρ → R0`, data processing under output
   post-processing and channel smoothing, and smoothing convergence `G_{W^A}(ρ) → G_W(ρ)`.
5. **Sphere-packing exponent** (`spherePackingExp : ENNReal`, `spherePackingReal : ℝ`):
   `E_sp(W, R) = ⊤` for `R < R0`, finiteness for `R ≥ R0`, data processing and smoothing
   inequalities, antitonicity, continuity on `(R0, ∞)`, and right-continuity at `R0`.
-/

@[expose] public section

namespace FeedbackDMC

open Finset BigOperators Filter Topology

/-! ### 1. Basic Channel & Simplex Helpers and Disjoint Support Count `r(W)` -/

/-- Any finite DMC with a nonempty input alphabet has a nonempty output alphabet. -/
lemma nonempty_Y_of_dmc {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : Nonempty Y := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, _⟩ := W.supp_nonempty x
  exact ⟨y⟩

/-- Cast a rational probability vector into a real `Simplex`. -/
noncomputable def Simplex.ofRat {α : Type*} [Fintype α]
    (p : α → ℚ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) : Simplex α where
  val a := (p a : ℝ)
  nonneg a := Rat.cast_nonneg.mpr (hp0 a)
  sum_eq_one := by
    have h : ((∑ a, p a : ℚ) : ℝ) = 1 := by exact_mod_cast hp1
    simpa [Rat.cast_sum] using h

@[simp]
lemma Simplex.ofRat_apply {α : Type*} [Fintype α]
    (p : α → ℚ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (a : α) :
    Simplex.ofRat p hp0 hp1 a = (p a : ℝ) := rfl

/-- Maximum number `r(W)` of input rows with pairwise disjoint positive supports. -/
noncomputable def disjointSupportCount {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (fun S : Finset X =>
    ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (W.supp x) (W.supp x'))).sup Finset.card

lemma card_le_disjointSupportCount {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (S : Finset X)
    (hdisj : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (W.supp x) (W.supp x')) :
    S.card ≤ disjointSupportCount W := by
  classical
  unfold disjointSupportCount
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.subset_univ S, hdisj⟩

lemma exists_disjointSupport_family {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) :
    ∃ S : Finset X, S.card = disjointSupportCount W ∧
      ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (W.supp x) (W.supp x') := by
  classical
  let F : Finset (Finset X) := Finset.univ.powerset.filter (fun S : Finset X =>
    ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (W.supp x) (W.supp x'))
  have hne : F.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, fun x hx => (Finset.notMem_empty x hx).elim⟩
  obtain ⟨S, hSmem, hScard⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  refine ⟨S, ?_, (Finset.mem_filter.mp hSmem).2⟩
  simpa [disjointSupportCount, F] using hScard.symm

lemma one_le_disjointSupportCount {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 1 ≤ disjointSupportCount W := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h := card_le_disjointSupportCount W {x₀} (by
    intro x hx x' hx' hne
    rw [Finset.mem_singleton] at hx hx'
    exact (hne (hx.trans hx'.symm)).elim)
  simpa using h

lemma disjointSupportCount_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 0 < disjointSupportCount W :=
  lt_of_lt_of_le Nat.zero_lt_one (one_le_disjointSupportCount W)

lemma disjointSupportCount_le_card_X {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) : disjointSupportCount W ≤ Fintype.card X := by
  obtain ⟨S, hScard, _⟩ := exists_disjointSupport_family W
  rw [← hScard]
  exact Finset.card_le_univ S

lemma disjoint_supp_iff_not_common {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (x₁ x₂ : X) :
    Disjoint (W.supp x₁) (W.supp x₂) ↔ ¬ ∃ y : Y, 0 < W.prob x₁ y ∧ 0 < W.prob x₂ y := by
  rw [Finset.disjoint_left]
  constructor
  · rintro h ⟨y, h1, h2⟩
    exact h ((W.mem_supp_iff x₁ y).mpr h1) ((W.mem_supp_iff x₂ y).mpr h2)
  · intro h y hy1 hy2
    exact h ⟨y, (W.mem_supp_iff x₁ y).mp hy1, (W.mem_supp_iff x₂ y).mp hy2⟩

lemma ne_of_disjoint_supp {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {x₁ x₂ : X} (h : Disjoint (W.supp x₁) (W.supp x₂)) : x₁ ≠ x₂ := by
  intro heq
  subst heq
  obtain ⟨y, hy⟩ := W.supp_nonempty x₁
  exact Finset.disjoint_left.mp h hy hy

lemma two_le_disjointSupportCount_iff {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) :
    2 ≤ disjointSupportCount W ↔ ∃ x₁ x₂ : X, Disjoint (W.supp x₁) (W.supp x₂) := by
  classical
  constructor
  · intro h
    obtain ⟨S, hScard, hSdisj⟩ := exists_disjointSupport_family W
    have hgt : 1 < S.card := by omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hgt
    exact ⟨x₁, x₂, hSdisj x₁ hx₁ x₂ hx₂ hne⟩
  · rintro ⟨x₁, x₂, hdisj⟩
    have hne : x₁ ≠ x₂ := ne_of_disjoint_supp W hdisj
    have h := card_le_disjointSupportCount W {x₁, x₂} (by
      intro a ha b hb hab
      rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hab rfl).elim)
    simpa [Finset.card_pair hne] using h

lemma disjointSupportCount_eq_one_iff_pairwiseIntersecting {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] (W : DMC X Y) :
    disjointSupportCount W = 1 ↔ W.PairwiseIntersecting := by
  have h1 : 1 ≤ disjointSupportCount W := one_le_disjointSupportCount W
  have heq : disjointSupportCount W = 1 ↔ ¬ (2 ≤ disjointSupportCount W) := by omega
  rw [heq, two_le_disjointSupportCount_iff]
  unfold DMC.PairwiseIntersecting
  constructor
  · intro h x₁ x₂
    by_contra hno
    exact h ⟨x₁, x₂, (disjoint_supp_iff_not_common W x₁ x₂).mpr hno⟩
  · rintro h ⟨x₁, x₂, hdisj⟩
    exact (disjoint_supp_iff_not_common W x₁ x₂).mp hdisj (h x₁ x₂)

lemma disjointSupportCount_trimZeroCols {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) :
    disjointSupportCount W.trimZeroCols = disjointSupportCount W := by
  classical
  have hdisj_iff : ∀ x₁ x₂ : X,
      Disjoint (W.trimZeroCols.supp x₁) (W.trimZeroCols.supp x₂) ↔
      Disjoint (W.supp x₁) (W.supp x₂) := by
    intro x₁ x₂
    rw [disjoint_supp_iff_not_common, disjoint_supp_iff_not_common]
    constructor
    · rintro h ⟨y, h1, h2⟩
      have hy : y ∈ W.activeOutputs := (W.mem_activeOutputs_iff y).mpr ⟨x₁, h1⟩
      exact h ⟨⟨y, hy⟩, h1, h2⟩
    · rintro h ⟨⟨y, _⟩, h1, h2⟩
      exact h ⟨y, h1, h2⟩
  unfold disjointSupportCount
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  constructor <;> intro h x hx x' hx' hne
  · exact (hdisj_iff x x').mp (h x hx x' hx' hne)
  · exact (hdisj_iff x x').mpr (h x hx x' hx' hne)

/-! ### 2. Support Minimax Game (`colLoad`, `invKappaQ`, `kappa`, `R0`, `Π`, `𝒬`, `Y_*`, `Π_*`) -/

/-- Column load `λ_y(U) = ∑_{x : W(y|x) > 0} U(x)`. -/
noncomputable def colLoad {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (U : X → ℝ) (y : Y) : ℝ := by
  classical
  exact ∑ x : X, if 0 < W.prob x y then U x else 0

/-- Row support mass `Q(S_x) = ∑_{y ∈ S_x} Q(y)`. -/
noncomputable def rowSuppMass {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (Q : Y → ℝ) (x : X) : ℝ :=
  ∑ y ∈ W.supp x, Q y

/-- Rational 0/1 support incidence matrix `M(x, y) = 1_{W(y|x) > 0}`. -/
noncomputable def suppMatQ {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (x : X) (y : Y) : ℚ := by
  classical
  exact if 0 < W.prob x y then 1 else 0

lemma suppMatQ_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (x : X) (y : Y) : 0 ≤ suppMatQ W x y := by
  classical
  unfold suppMatQ
  split_ifs <;> norm_num

lemma suppMatQ_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (x : X) (y : Y) : suppMatQ W x y ≤ 1 := by
  classical
  unfold suppMatQ
  split_ifs <;> norm_num

lemma colLoad_eq_sum_supp {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (U : X → ℝ) (y : Y) :
    letI := Classical.decPred (fun x : X => y ∈ W.supp x)
    colLoad W U y = ∑ x : X, if y ∈ W.supp x then U x else 0 := by
  classical
  unfold colLoad
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [W.mem_supp_iff x y]

lemma colLoad_eq_sum_mul_suppMat {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (U : X → ℝ) (y : Y) :
    colLoad W U y = ∑ x : X, U x * (suppMatQ W x y : ℝ) := by
  classical
  unfold colLoad suppMatQ
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma rowSuppMass_eq_sum_ite {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (Q : Y → ℝ) (x : X) :
    letI := Classical.decPred (fun y : Y => 0 < W.prob x y)
    rowSuppMass W Q x = ∑ y : Y, if 0 < W.prob x y then Q y else 0 := by
  classical
  unfold rowSuppMass DMC.supp
  rw [Finset.sum_filter]

lemma rowSuppMass_eq_sum_mul_suppMat {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (Q : Y → ℝ) (x : X) :
    rowSuppMass W Q x = ∑ y : Y, (suppMatQ W x y : ℝ) * Q y := by
  classical
  rw [rowSuppMass_eq_sum_ite]
  unfold suppMatQ
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

lemma sum_mul_rowSuppMass_eq_sum_colLoad_mul {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (U : X → ℝ) (Q : Y → ℝ) :
    ∑ x : X, U x * rowSuppMass W Q x = ∑ y : Y, colLoad W U y * Q y := by
  simp_rw [rowSuppMass_eq_sum_mul_suppMat, colLoad_eq_sum_mul_suppMat, Finset.mul_sum,
    Finset.sum_mul, ← mul_assoc]
  exact Finset.sum_comm

lemma colLoad_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {U : X → ℝ} (hU : ∀ x, 0 ≤ U x) (y : Y) : 0 ≤ colLoad W U y := by
  classical
  unfold colLoad
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hU x; exact le_rfl]

lemma colLoad_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) (y : Y) : colLoad W U y ≤ 1 := by
  classical
  unfold colLoad
  calc (∑ x : X, if 0 < W.prob x y then U x else 0)
      ≤ ∑ x : X, U x := Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact U.nonneg x]
    _ = 1 := U.sum_eq_one

lemma colLoad_eq_zero_of_not_active {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (U : X → ℝ) {y : Y} (hy : y ∉ W.activeOutputs) : colLoad W U y = 0 := by
  classical
  rw [W.mem_activeOutputs_iff] at hy
  push Not at hy
  unfold colLoad
  refine Finset.sum_eq_zero fun x _ => ?_
  have hnot : ¬ (0 < W.prob x y) := not_lt.mpr (hy x)
  simp [hnot]

lemma rowSuppMass_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {Q : Y → ℝ} (hQ : ∀ y, 0 ≤ Q y) (x : X) : 0 ≤ rowSuppMass W Q x :=
  Finset.sum_nonneg fun y _ => hQ y

lemma rowSuppMass_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (Q : Simplex Y) (x : X) : rowSuppMass W Q x ≤ 1 := by
  unfold rowSuppMass
  calc ∑ y ∈ W.supp x, Q y
      ≤ ∑ y : Y, Q y := Finset.sum_le_univ_sum_of_nonneg Q.nonneg
    _ = 1 := Q.sum_eq_one

/-- Unique rational minimax value `1 / κ(W)` of the 0/1 support incidence game. -/
noncomputable def invKappaQ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : ℚ :=
  have : Nonempty Y := nonempty_Y_of_dmc W
  Classical.choose (RatLP.exists_rat_minimax_fintype (suppMatQ W))

lemma exists_rat_saddle {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ (p : X → ℚ) (q : Y → ℚ),
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ y, ∑ x, p x * suppMatQ W x y ≤ invKappaQ W) ∧
      (∀ x, invKappaQ W ≤ ∑ y, suppMatQ W x y * q y) := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  exact Classical.choose_spec (RatLP.exists_rat_minimax_fintype (suppMatQ W))

lemma invKappaQ_eq_of_saddle {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (v : ℚ) (p : X → ℚ) (q : Y → ℚ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1)
    (hpM : ∀ y, ∑ x, p x * suppMatQ W x y ≤ v)
    (hqM : ∀ x, v ≤ ∑ y, suppMatQ W x y * q y) :
    invKappaQ W = v := by
  obtain ⟨p₀, q₀, hp₀0, hp₀1, hq₀0, hq₀1, hp₀M, hq₀M⟩ := exists_rat_saddle W
  exact RatLP.minimax_value_unique (suppMatQ W) (invKappaQ W) v p₀ p q₀ q
    hp₀0 hp₀1 hq₀0 hq₀1 hp₀M hq₀M hp0 hp1 hq0 hq1 hpM hqM

lemma inv_activeOutputs_card_le_invKappaQ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    (1 : ℚ) / (W.activeOutputs.card : ℚ) ≤ invKappaQ W := by
  classical
  obtain ⟨p, _, hp0, hp1, _, _, hpM, _⟩ := exists_rat_saddle W
  have hcard_pos : (0 : ℚ) < (W.activeOutputs.card : ℚ) :=
    Nat.cast_pos.mpr W.activeOutputs_nonempty.card_pos
  rw [div_le_iff₀ hcard_pos]
  have hrow_ge : ∀ x : X, (1 : ℚ) ≤ ∑ y : Y, suppMatQ W x y := by
    intro x
    obtain ⟨y₀, hy₀⟩ := W.supp_nonempty x
    have hpos : 0 < W.prob x y₀ := (W.mem_supp_iff x y₀).mp hy₀
    have h1 : suppMatQ W x y₀ = 1 := by simp [suppMatQ, hpos]
    calc (1 : ℚ) = suppMatQ W x y₀ := h1.symm
      _ ≤ ∑ y : Y, suppMatQ W x y :=
        Finset.single_le_sum (fun y _ => suppMatQ_nonneg W x y) (Finset.mem_univ y₀)
  have hcol_zero : ∀ y : Y, y ∉ W.activeOutputs → ∑ x : X, p x * suppMatQ W x y = 0 := by
    intro y hy
    rw [W.mem_activeOutputs_iff] at hy
    push Not at hy
    refine Finset.sum_eq_zero fun x _ => ?_
    have hnot : ¬ (0 < W.prob x y) := not_lt.mpr (hy x)
    simp [suppMatQ, hnot]
  calc (1 : ℚ) = ∑ x : X, p x := hp1.symm
    _ ≤ ∑ x : X, p x * (∑ y : Y, suppMatQ W x y) := by
        apply Finset.sum_le_sum; intro x _
        simpa using mul_le_mul_of_nonneg_left (hrow_ge x) (hp0 x)
    _ = ∑ y : Y, ∑ x : X, p x * suppMatQ W x y := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ y ∈ W.activeOutputs, ∑ x : X, p x * suppMatQ W x y := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => hcol_zero y hy)
    _ ≤ ∑ _y ∈ W.activeOutputs, invKappaQ W := Finset.sum_le_sum (fun y _ => hpM y)
    _ = invKappaQ W * (W.activeOutputs.card : ℚ) := by simp [mul_comm]

lemma invKappaQ_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 0 < invKappaQ W := by
  have hcard_pos : (0 : ℚ) < (W.activeOutputs.card : ℚ) :=
    Nat.cast_pos.mpr W.activeOutputs_nonempty.card_pos
  exact lt_of_lt_of_le (div_pos one_pos hcard_pos) (inv_activeOutputs_card_le_invKappaQ W)

lemma invKappaQ_le_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : invKappaQ W ≤ 1 := by
  obtain ⟨_, q, _, _, hq0, hq1, _, hqM⟩ := exists_rat_saddle W
  obtain ⟨x₀⟩ := ‹Nonempty X›
  calc invKappaQ W
      ≤ ∑ y : Y, suppMatQ W x₀ y * q y := hqM x₀
    _ ≤ ∑ y : Y, 1 * q y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (suppMatQ_le_one W x₀ y) (hq0 y)
    _ = 1 := by simpa using hq1

lemma inv_card_X_le_invKappaQ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    (1 : ℚ) / (Fintype.card X : ℚ) ≤ invKappaQ W := by
  classical
  obtain ⟨p, _, hp0, hp1, _, _, hpM, _⟩ := exists_rat_saddle W
  let pick : X → Y := fun x => Classical.choose (W.supp_nonempty x)
  have hpick : ∀ x, 0 < W.prob x (pick x) := fun x =>
    (W.mem_supp_iff x (pick x)).mp (Classical.choose_spec (W.supp_nonempty x))
  let q : Y → ℚ := fun y =>
    ((Finset.univ.filter (fun x : X => pick x = y)).card : ℚ) / (Fintype.card X : ℚ)
  have hXpos : (0 : ℚ) < (Fintype.card X : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq0 : ∀ y, 0 ≤ q y := fun y => div_nonneg (Nat.cast_nonneg _) hXpos.le
  have hq1 : ∑ y : Y, q y = 1 := by
    dsimp only [q]
    rw [← Finset.sum_div]
    have hcard_sum : ∑ y : Y, (Finset.univ.filter (fun x : X => pick x = y)).card =
        Fintype.card X := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset X))
        (t := (Finset.univ : Finset Y)) (f := pick) (fun x _ => Finset.mem_univ (pick x))
      simpa using h.symm
    have hcast : (∑ y : Y, ((Finset.univ.filter (fun x : X => pick x = y)).card : ℚ)) =
        (Fintype.card X : ℚ) := by exact_mod_cast hcard_sum
    rw [hcast, div_self hXpos.ne']
  have hqM : ∀ x : X, (1 : ℚ) / (Fintype.card X : ℚ) ≤ ∑ y : Y, suppMatQ W x y * q y := by
    intro x
    have h1 : suppMatQ W x (pick x) = 1 := by simp [suppMatQ, hpick x]
    have hge1 : 1 ≤ (Finset.univ.filter (fun x' : X => pick x' = pick x)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
    have hq_ge : (1 : ℚ) / (Fintype.card X : ℚ) ≤ q (pick x) := by
      dsimp only [q]
      apply div_le_div_of_nonneg_right _ hXpos.le
      exact_mod_cast hge1
    calc (1 : ℚ) / (Fintype.card X : ℚ)
        ≤ q (pick x) := hq_ge
      _ = suppMatQ W x (pick x) * q (pick x) := by rw [h1, one_mul]
      _ ≤ ∑ y : Y, suppMatQ W x y * q y :=
        Finset.single_le_sum (fun y _ => mul_nonneg (suppMatQ_nonneg W x y) (hq0 y))
          (Finset.mem_univ (pick x))
  exact RatLP.minimax_weak_duality (suppMatQ W) p q (invKappaQ W) ((1 : ℚ) / (Fintype.card X : ℚ))
    hp0 hp1 hq0 hq1 hpM hqM

/-- Rational packing number `κ(W) = (invKappaQ W)⁻¹ ∈ ℚ`. -/
noncomputable def kappaQ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : ℚ :=
  (invKappaQ W)⁻¹

/-- Real packing number `κ(W) = (kappaQ W : ℝ)`. -/
noncomputable def kappa {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : ℝ :=
  (kappaQ W : ℝ)

/-- Critical rate `R₀(W) = ln κ(W)`. -/
noncomputable def R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : ℝ :=
  Real.log (kappa W)

lemma one_le_kappaQ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 1 ≤ kappaQ W := by
  unfold kappaQ
  exact one_le_inv₀ (invKappaQ_pos W) |>.mpr (invKappaQ_le_one W)

lemma kappaQ_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 0 < kappaQ W :=
  lt_of_lt_of_le one_pos (one_le_kappaQ W)

lemma one_le_kappa {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 1 ≤ kappa W := by
  unfold kappa
  exact_mod_cast one_le_kappaQ W

lemma kappa_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 0 < kappa W :=
  lt_of_lt_of_le one_pos (one_le_kappa W)

lemma one_div_kappa_eq_invKappaQ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 1 / kappa W = (invKappaQ W : ℝ) := by
  unfold kappa kappaQ
  rw [one_div, Rat.cast_inv, inv_inv]

lemma inv_kappa_eq_invKappaQ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : (kappa W)⁻¹ = (invKappaQ W : ℝ) := by
  rw [← one_div, one_div_kappa_eq_invKappaQ]

lemma kappa_le_card {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : kappa W ≤ (W.activeOutputs.card : ℝ) := by
  have h := inv_activeOutputs_card_le_invKappaQ W
  have hcard_pos : (0 : ℚ) < (W.activeOutputs.card : ℚ) :=
    Nat.cast_pos.mpr W.activeOutputs_nonempty.card_pos
  have hq : kappaQ W ≤ (W.activeOutputs.card : ℚ) := by
    unfold kappaQ
    rw [inv_le_comm₀ (invKappaQ_pos W) hcard_pos]
    simpa [one_div] using h
  unfold kappa
  exact_mod_cast hq

lemma kappa_le_card_Y {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : kappa W ≤ (Fintype.card Y : ℝ) := by
  refine (kappa_le_card W).trans ?_
  exact_mod_cast Finset.card_le_univ W.activeOutputs

lemma kappa_le_card_X {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : kappa W ≤ (Fintype.card X : ℝ) := by
  have h := inv_card_X_le_invKappaQ W
  have hXpos : (0 : ℚ) < (Fintype.card X : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq : kappaQ W ≤ (Fintype.card X : ℚ) := by
    unfold kappaQ
    rw [inv_le_comm₀ (invKappaQ_pos W) hXpos]
    simpa [one_div] using h
  unfold kappa
  exact_mod_cast hq

lemma disjointSupportCount_le_kappa {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : (disjointSupportCount W : ℝ) ≤ kappa W := by
  classical
  obtain ⟨S, hScard, hSdisj⟩ := exists_disjointSupport_family W
  obtain ⟨_, q, _, _, hq0, hq1, _, hqM⟩ := exists_rat_saddle W
  have hSposN : 0 < S.card := by rw [hScard]; exact disjointSupportCount_pos W
  have hSpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hSposN
  let p : X → ℚ := fun x => if x ∈ S then 1 / (S.card : ℚ) else 0
  have hp0 : ∀ x, 0 ≤ p x := fun x => by
    dsimp only [p]; split_ifs <;> [exact div_nonneg zero_le_one hSpos.le; exact le_rfl]
  have hp1 : ∑ x : X, p x = 1 := by
    dsimp only [p]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel hSpos.ne']
  have hpM : ∀ y : Y, ∑ x : X, p x * suppMatQ W x y ≤ 1 / (S.card : ℚ) := by
    intro y
    by_cases hex : ∃ x₀ ∈ S, 0 < W.prob x₀ y
    · obtain ⟨x₀, hx₀S, hx₀pos⟩ := hex
      have huniq : ∀ x : X, x ≠ x₀ → p x * suppMatQ W x y = 0 := by
        intro x hne
        by_cases hxS : x ∈ S
        · have hdisj := hSdisj x hxS x₀ hx₀S hne
          have hnot : ¬ (0 < W.prob x y) := by
            intro hpos
            exact Finset.disjoint_left.mp hdisj ((W.mem_supp_iff x y).mpr hpos)
              ((W.mem_supp_iff x₀ y).mpr hx₀pos)
          simp [suppMatQ, hnot]
        · simp [p, hxS]
      rw [Finset.sum_eq_single x₀ (fun x _ hne => huniq x hne)
        (fun h => (h (Finset.mem_univ x₀)).elim)]
      simp [p, hx₀S, suppMatQ, hx₀pos]
    · push Not at hex
      have hzero : ∑ x : X, p x * suppMatQ W x y = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxS : x ∈ S
        · have hnot : ¬ (0 < W.prob x y) := not_lt.mpr (hex x hxS)
          simp [suppMatQ, hnot]
        · simp [p, hxS]
      rw [hzero]
      exact div_nonneg zero_le_one hSpos.le
  have hle : invKappaQ W ≤ 1 / (S.card : ℚ) :=
    RatLP.minimax_weak_duality (suppMatQ W) p q (1 / (S.card : ℚ)) (invKappaQ W)
      hp0 hp1 hq0 hq1 hpM hqM
  have hq : (S.card : ℚ) ≤ kappaQ W := by
    unfold kappaQ
    rw [le_inv_comm₀ hSpos (invKappaQ_pos W)]
    simpa [one_div] using hle
  rw [← hScard]
  unfold kappa
  exact_mod_cast hq

lemma R0_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 0 ≤ R0 W :=
  Real.log_nonneg (one_le_kappa W)

lemma two_le_kappa_of_two_le_disjoint {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) : 2 ≤ kappa W := by
  have h1 : (2 : ℝ) ≤ (disjointSupportCount W : ℝ) := by exact_mod_cast hr
  exact h1.trans (disjointSupportCount_le_kappa W)

lemma R0_pos_of_two_le_disjoint {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) : 0 < R0 W := by
  unfold R0
  exact Real.log_pos (lt_of_lt_of_le (by norm_num) (two_le_kappa_of_two_le_disjoint W hr))

/-- Optimal input distributions `Π = { U ∈ Δ(X) | ∀ y, λ_y(U) ≤ 1 / κ(W) }`. -/
def optInputDists {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : Set (Simplex X) :=
  { U | ∀ y : Y, colLoad W U y ≤ 1 / kappa W }

/-- Optimal output distributions `𝒬 = { Q ∈ Δ(Y) | ∀ x, 1 / κ(W) ≤ Q(S_x) }`. -/
def optOutputDists {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : Set (Simplex Y) :=
  { Q | ∀ x : X, 1 / kappa W ≤ rowSuppMass W Q x }

lemma exists_rat_optInput {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ (p : X → ℚ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1),
      (∀ y, ∑ x, p x * suppMatQ W x y ≤ invKappaQ W) ∧
      Simplex.ofRat p hp0 hp1 ∈ optInputDists W := by
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hpM, hqM⟩ := exists_rat_saddle W
  have hbridge := RatLP.rat_minimax_real_bridge (suppMatQ W) (invKappaQ W) p q
    hp0 hp1 hq0 hq1 hpM hqM
  refine ⟨p, hp0, hp1, hpM, fun y => ?_⟩
  rw [colLoad_eq_sum_mul_suppMat, one_div_kappa_eq_invKappaQ]
  exact hbridge.2.2.2.2.1 y

lemma exists_rat_optOutput {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ (q : Y → ℚ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1),
      (∀ x, invKappaQ W ≤ ∑ y, suppMatQ W x y * q y) ∧
      Simplex.ofRat q hq0 hq1 ∈ optOutputDists W := by
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hpM, hqM⟩ := exists_rat_saddle W
  have hbridge := RatLP.rat_minimax_real_bridge (suppMatQ W) (invKappaQ W) p q
    hp0 hp1 hq0 hq1 hpM hqM
  refine ⟨q, hq0, hq1, hqM, fun x => ?_⟩
  rw [rowSuppMass_eq_sum_mul_suppMat, one_div_kappa_eq_invKappaQ]
  exact hbridge.2.2.2.2.2.1 x

lemma optInputDists_nonempty {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : (optInputDists W).Nonempty := by
  obtain ⟨p, hp0, hp1, _, hmem⟩ := exists_rat_optInput W
  exact ⟨Simplex.ofRat p hp0 hp1, hmem⟩

lemma optOutputDists_nonempty {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : (optOutputDists W).Nonempty := by
  obtain ⟨q, hq0, hq1, _, hmem⟩ := exists_rat_optOutput W
  exact ⟨Simplex.ofRat q hq0 hq1, hmem⟩

/-- Primal minimax lower bound: every `U ∈ Δ(X)` loads some column by at least `1 / κ(W)`. -/
lemma optInputDists_minimax_lb {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) :
    ∃ y : Y, 1 / kappa W ≤ colLoad W U y := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hpM, hqM⟩ := exists_rat_saddle W
  have hbridge := RatLP.rat_minimax_real_bridge (suppMatQ W) (invKappaQ W) p q
    hp0 hp1 hq0 hq1 hpM hqM
  by_contra hlt
  push Not at hlt
  let v' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Y => colLoad W U y)
  have hv'_lt : v' < 1 / kappa W := by
    dsimp only [v']
    rw [Finset.sup'_lt_iff]
    intro y _
    exact hlt y
  have hle_v' : ∀ y : Y, ∑ x : X, U x * (suppMatQ W x y : ℝ) ≤ v' := by
    intro y
    rw [← colLoad_eq_sum_mul_suppMat]
    exact Finset.le_sup' (fun y' : Y => colLoad W U y') (Finset.mem_univ y)
  have hge := hbridge.2.2.2.2.2.2.1 U v' U.nonneg U.sum_eq_one hle_v'
  rw [← one_div_kappa_eq_invKappaQ] at hge
  linarith

/-- Dual minimax upper bound: every `Q ∈ Δ(Y)` gives some row mass at most `1 / κ(W)`. -/
lemma optOutputDists_minimax_ub {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (Q : Simplex Y) :
    ∃ x : X, rowSuppMass W Q x ≤ 1 / kappa W := by
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hpM, hqM⟩ := exists_rat_saddle W
  have hbridge := RatLP.rat_minimax_real_bridge (suppMatQ W) (invKappaQ W) p q
    hp0 hp1 hq0 hq1 hpM hqM
  by_contra hgt
  push Not at hgt
  let v' : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : X => rowSuppMass W Q x)
  have hv'_gt : 1 / kappa W < v' := by
    dsimp only [v']
    rw [Finset.lt_inf'_iff]
    intro x _
    exact hgt x
  have hge_v' : ∀ x : X, v' ≤ ∑ y : Y, (suppMatQ W x y : ℝ) * Q y := by
    intro x
    rw [← rowSuppMass_eq_sum_mul_suppMat]
    exact Finset.inf'_le (fun x' : X => rowSuppMass W Q x') (Finset.mem_univ x)
  have hle := hbridge.2.2.2.2.2.2.2 Q v' Q.nonneg Q.sum_eq_one hge_v'
  rw [← one_div_kappa_eq_invKappaQ] at hle
  linarith

/-- Complementary slackness between any `U ∈ Π` and `Q ∈ 𝒬`. -/
lemma complementary_slackness_supportGame {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {U : Simplex X} (hU : U ∈ optInputDists W)
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) :
    (∑ x : X, U x * rowSuppMass W Q x = 1 / kappa W) ∧
    (∀ x : X, 0 < U x → rowSuppMass W Q x = 1 / kappa W) ∧
    (∀ y : Y, 0 < Q y → colLoad W U y = 1 / kappa W) := by
  have hlo : 1 / kappa W ≤ ∑ x : X, U x * rowSuppMass W Q x := by
    calc 1 / kappa W = ∑ x : X, U x * (1 / kappa W) := by rw [← Finset.sum_mul, U.sum_eq_one, one_mul]
      _ ≤ ∑ x : X, U x * rowSuppMass W Q x :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hQ x) (U.nonneg x)
  have hhi : ∑ y : Y, colLoad W U y * Q y ≤ 1 / kappa W := by
    calc ∑ y : Y, colLoad W U y * Q y
        ≤ ∑ y : Y, (1 / kappa W) * Q y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hU y) (Q.nonneg y)
      _ = 1 / kappa W := by rw [← Finset.mul_sum, Q.sum_eq_one, mul_one]
  have hbilin := sum_mul_rowSuppMass_eq_sum_colLoad_mul W U Q
  have heq : ∑ x : X, U x * rowSuppMass W Q x = 1 / kappa W := by linarith
  refine ⟨heq, ?_, ?_⟩
  · intro x hx
    have hsum0 : ∑ x' : X, U x' * (rowSuppMass W Q x' - 1 / kappa W) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, U.sum_eq_one, one_mul]
      linarith
    have hnn : ∀ x' ∈ (Finset.univ : Finset X), 0 ≤ U x' * (rowSuppMass W Q x' - 1 / kappa W) :=
      fun x' _ => mul_nonneg (U.nonneg x') (sub_nonneg.mpr (hQ x'))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 x (Finset.mem_univ x)
    rcases mul_eq_zero.mp hterm with hUx | hdiff
    · linarith
    · linarith
  · intro y hy
    have hsum0 : ∑ y' : Y, (1 / kappa W - colLoad W U y') * Q y' = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Q.sum_eq_one, mul_one]
      linarith
    have hnn : ∀ y' ∈ (Finset.univ : Finset Y), 0 ≤ (1 / kappa W - colLoad W U y') * Q y' :=
      fun y' _ => mul_nonneg (sub_nonneg.mpr (hU y')) (Q.nonneg y')
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 y (Finset.mem_univ y)
    rcases mul_eq_zero.mp hterm with hdiff | hQy
    · linarith
    · linarith

/-- Active optimal outputs `Y_* = { y | ∃ Q ∈ 𝒬, Q(y) > 0 }`. -/
noncomputable def activeOptimalOutputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : Finset Y := by
  classical
  exact Finset.univ.filter (fun y : Y => ∃ Q ∈ optOutputDists W, 0 < Q y)

lemma mem_activeOptimalOutputs_iff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (y : Y) :
    y ∈ activeOptimalOutputs W ↔ ∃ Q ∈ optOutputDists W, 0 < Q y := by
  classical
  simp [activeOptimalOutputs]

lemma activeOptimalOutputs_nonempty {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : (activeOptimalOutputs W).Nonempty := by
  obtain ⟨Q, hQ⟩ := optOutputDists_nonempty W
  have hex : ∃ y : Y, 0 < Q y := by
    by_contra h
    push Not at h
    have hz : ∑ y : Y, Q y = 0 := Finset.sum_eq_zero fun y _ => le_antisymm (h y) (Q.nonneg y)
    linarith [Q.sum_eq_one]
  obtain ⟨y, hy⟩ := hex
  exact ⟨y, (mem_activeOptimalOutputs_iff W y).mpr ⟨Q, hQ, hy⟩⟩

lemma activeOptimalOutputs_subset_activeOutputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : activeOptimalOutputs W ⊆ W.activeOutputs := by
  intro y hy
  obtain ⟨Q, hQ, hQy⟩ := (mem_activeOptimalOutputs_iff W y).mp hy
  obtain ⟨U, hU⟩ := optInputDists_nonempty W
  have hcol : colLoad W U y = 1 / kappa W :=
    (complementary_slackness_supportGame W hU hQ).2.2 y hQy
  by_contra hnot
  have h0 : colLoad W U y = 0 := colLoad_eq_zero_of_not_active W U hnot
  have hpos : 0 < 1 / kappa W := div_pos one_pos (kappa_pos W)
  linarith

lemma optOutput_eq_zero_of_not_mem_activeOptimalOutputs {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] (W : DMC X Y)
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) {y : Y} (hy : y ∉ activeOptimalOutputs W) :
    Q y = 0 := by
  rw [mem_activeOptimalOutputs_iff] at hy
  push Not at hy
  exact le_antisymm (hy Q hQ) (Q.nonneg y)

/-- Existence of a rational interior optimal output `Q^int ∈ 𝒬` whose positive support is
    exactly `Y_* = activeOptimalOutputs W`. -/
theorem exists_rat_interior_optOutput {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ (q : Y → ℚ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1),
      (∀ x, invKappaQ W ≤ ∑ y, suppMatQ W x y * q y) ∧
      Simplex.ofRat q hq0 hq1 ∈ optOutputDists W ∧
      (∀ y : Y, 0 < q y ↔ y ∈ activeOptimalOutputs W) := by
  classical
  have hex_one : ∀ y₀ : { y : Y // y ∈ activeOptimalOutputs W },
      ∃ q : Y → ℚ, (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
        (∀ x, invKappaQ W ≤ ∑ y, suppMatQ W x y * q y) ∧ 0 < q y₀.1 := by
    rintro ⟨y₀, hy₀⟩
    obtain ⟨Q, hQ, hQy₀⟩ := (mem_activeOptimalOutputs_iff W y₀).mp hy₀
    obtain ⟨ε, hε0, hεQ⟩ := exists_rat_btwn hQy₀
    have hε_pos : 0 < ε := by exact_mod_cast hε0
    let A : X ⊕ (Unit ⊕ Unit ⊕ Unit) → Y → ℚ
      | Sum.inl x => fun y => -suppMatQ W x y
      | Sum.inr (Sum.inl ()) => fun _ => 1
      | Sum.inr (Sum.inr (Sum.inl ())) => fun _ => -1
      | Sum.inr (Sum.inr (Sum.inr ())) => fun y => if y = y₀ then -1 else 0
    let b : X ⊕ (Unit ⊕ Unit ⊕ Unit) → ℚ
      | Sum.inl x => -invKappaQ W
      | Sum.inr (Sum.inl ()) => 1
      | Sum.inr (Sum.inr (Sum.inl ())) => -1
      | Sum.inr (Sum.inr (Sum.inr ())) => -ε
    have hR : ∃ qR : Y → ℝ, (∀ y, 0 ≤ qR y) ∧
        ∀ i, ∑ y, (A i y : ℝ) * qR y ≤ (b i : ℝ) := by
      refine ⟨Q, Q.nonneg, ?_⟩
      rintro (x | ⟨⟩ | ⟨⟩ | ⟨⟩)
      · dsimp only [A, b]
        simp only [Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
        have hx := hQ x
        rw [rowSuppMass_eq_sum_mul_suppMat, one_div_kappa_eq_invKappaQ] at hx
        linarith
      · simpa [A, b] using Q.sum_eq_one.le
      · simp only [A, b, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, Finset.sum_neg_distrib,
          Q.sum_eq_one, le_refl]
      · dsimp only [A, b]
        have hsum : (∑ y : Y, ((if y = y₀ then (-1 : ℚ) else 0 : ℚ) : ℝ) * Q y) = -Q y₀ := by
          rw [Finset.sum_eq_single y₀]
          · simp
          · intro y _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ y₀)).elim
        rw [hsum, Rat.cast_neg]
        linarith
    obtain ⟨q, hq0, hqA⟩ := (RatLP.rat_iff_real_feasible_fintype A b).mpr hR
    refine ⟨q, hq0, ?_, ?_, ?_⟩
    · have h1 := hqA (Sum.inr (Sum.inl ()))
      have h2 := hqA (Sum.inr (Sum.inr (Sum.inl ())))
      simp only [A, b, one_mul, neg_mul, Finset.sum_neg_distrib] at h1 h2
      linarith
    · intro x
      have hx := hqA (Sum.inl x)
      simp only [A, b, neg_mul, Finset.sum_neg_distrib] at hx
      linarith
    · have h0 := hqA (Sum.inr (Sum.inr (Sum.inr ())))
      have hsum : (∑ y : Y, (if y = y₀ then (-1 : ℚ) else 0) * q y) = -q y₀ := by
        rw [Finset.sum_eq_single y₀]
        · simp
        · intro y _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ y₀)).elim
      change (∑ y : Y, (if y = y₀ then (-1 : ℚ) else 0) * q y) ≤ -ε at h0
      rw [hsum] at h0
      linarith
  choose qfam hqfam0 hqfam1 hqfamM hqfamPos using hex_one
  let N : ℚ := (activeOptimalOutputs W).card
  have hNpos : 0 < N := Nat.cast_pos.mpr (activeOptimalOutputs_nonempty W).card_pos
  let qInt : Y → ℚ := fun y => (∑ u : { y : Y // y ∈ activeOptimalOutputs W }, qfam u y) / N
  have hqInt0 : ∀ y, 0 ≤ qInt y := fun y =>
    div_nonneg (Finset.sum_nonneg fun u _ => hqfam0 u y) hNpos.le
  have hqInt1 : ∑ y : Y, qInt y = 1 := by
    dsimp only [qInt]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [hqfam1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    exact div_self hNpos.ne'
  have hqIntM : ∀ x : X, invKappaQ W ≤ ∑ y : Y, suppMatQ W x y * qInt y := by
    intro x
    have hrewrite : (∑ y : Y, suppMatQ W x y * qInt y) =
        (∑ u : { y : Y // y ∈ activeOptimalOutputs W }, ∑ y : Y, suppMatQ W x y * qfam u y) / N := by
      dsimp only [qInt]
      calc ∑ y : Y, suppMatQ W x y * ((∑ u, qfam u y) / N)
          = ∑ y : Y, (∑ u, suppMatQ W x y * qfam u y) / N := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← mul_div_assoc, Finset.mul_sum]
        _ = (∑ y : Y, ∑ u, suppMatQ W x y * qfam u y) / N := (Finset.sum_div _ _ _).symm
        _ = (∑ u, ∑ y : Y, suppMatQ W x y * qfam u y) / N := by rw [Finset.sum_comm]
    rw [hrewrite, le_div_iff₀ hNpos]
    calc invKappaQ W * N
        = ∑ _u : { y : Y // y ∈ activeOptimalOutputs W }, invKappaQ W := by
          simp [N, mul_comm]
      _ ≤ ∑ u : { y : Y // y ∈ activeOptimalOutputs W }, ∑ y : Y, suppMatQ W x y * qfam u y :=
          Finset.sum_le_sum fun u _ => hqfamM u x
  have hmem : Simplex.ofRat qInt hqInt0 hqInt1 ∈ optOutputDists W := by
    intro x
    rw [rowSuppMass_eq_sum_mul_suppMat, one_div_kappa_eq_invKappaQ]
    have h : (invKappaQ W : ℝ) ≤ ((∑ y, suppMatQ W x y * qInt y : ℚ) : ℝ) :=
      Rat.cast_le.mpr (hqIntM x)
    simpa [Rat.cast_sum, Rat.cast_mul] using h
  refine ⟨qInt, hqInt0, hqInt1, hqIntM, hmem, ?_⟩
  intro y
  constructor
  · intro hpos
    rw [mem_activeOptimalOutputs_iff]
    exact ⟨Simplex.ofRat qInt hqInt0 hqInt1, hmem, Rat.cast_pos.mpr hpos⟩
  · intro hy
    dsimp only [qInt]
    apply div_pos _ hNpos
    exact lt_of_lt_of_le (hqfamPos ⟨y, hy⟩)
      (Finset.single_le_sum (fun u _ => hqfam0 u y)
        (Finset.mem_univ (⟨y, hy⟩ : { y' : Y // y' ∈ activeOptimalOutputs W })))

/-- Existence of a rational optimal input `U⁰ ∈ Π` with strict slack `δ₀ ∈ (0, 1]` on every
    non-core column `y ∉ activeOptimalOutputs W` (supporting Track D's `DQParams.U0`). -/
theorem exists_rat_slack_optInput {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ (p : X → ℚ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (δ : ℚ),
      0 < δ ∧ δ ≤ 1 ∧
      (∀ y, ∑ x, p x * suppMatQ W x y ≤ invKappaQ W) ∧
      Simplex.ofRat p hp0 hp1 ∈ optInputDists W ∧
      (∀ y : Y, y ∉ activeOptimalOutputs W →
        kappaQ W * (∑ x, p x * suppMatQ W x y) ≤ 1 - δ) := by
  classical
  let Z : Finset Y := Finset.univ \ activeOptimalOutputs W
  by_cases hZ : Z.Nonempty
  · have hex_one : ∀ y₀ : { y : Y // y ∈ Z },
        ∃ p : X → ℚ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
          (∀ y, ∑ x, p x * suppMatQ W x y ≤ invKappaQ W) ∧
          ∑ x, p x * suppMatQ W x y₀.1 < invKappaQ W := by
      rintro ⟨y₀, hy₀⟩
      have hy₀_not : y₀ ∉ activeOptimalOutputs W := (Finset.mem_sdiff.mp hy₀).2
      let A : (Unit ⊕ Unit) ⊕ Y → X → ℚ
        | Sum.inl (Sum.inl ()) => fun _ => 1
        | Sum.inl (Sum.inr ()) => fun _ => -1
        | Sum.inr y => fun x => -suppMatQ W x y
      let b : (Unit ⊕ Unit) ⊕ Y → ℚ
        | Sum.inl (Sum.inl ()) => 1
        | Sum.inl (Sum.inr ()) => -1
        | Sum.inr _ => -invKappaQ W
      let c : X → ℚ := fun x => suppMatQ W x y₀
      have hP : ∃ p : X → ℚ, (∀ x, 0 ≤ p x) ∧ ∀ i, b i ≤ ∑ x, A i x * p x := by
        obtain ⟨p₀, hp₀0, hp₀1, hp₀M, _⟩ := exists_rat_optInput W
        refine ⟨p₀, hp₀0, ?_⟩
        rintro ((⟨⟩ | ⟨⟩) | y)
        · simpa [A, b] using hp₀1.ge
        · simp only [A, b, neg_mul, one_mul, Finset.sum_neg_distrib, hp₀1, le_refl]
        · simp only [A, b, neg_mul, Finset.sum_neg_distrib]
          have hcomm : (∑ x : X, suppMatQ W x y * p₀ x) = ∑ x : X, p₀ x * suppMatQ W x y :=
            Finset.sum_congr rfl fun x _ => mul_comm _ _
          rw [hcomm]
          linarith [hp₀M y]
      have hD : ∃ w : (Unit ⊕ Unit) ⊕ Y → ℚ, (∀ i, 0 ≤ w i) ∧ ∀ x, ∑ i, w i * A i x ≤ c x := by
        refine ⟨fun _ => 0, fun _ => le_rfl, fun x => ?_⟩
        simpa [c] using suppMatQ_nonneg W x y₀
      obtain ⟨p, w, hp0, hAp, hw0, hwA, heq⟩ := RatLP.lp_strong_duality_fintype A b c hP hD
      have hp1 : ∑ x : X, p x = 1 := by
        have h1 := hAp (Sum.inl (Sum.inl ()))
        have h2 := hAp (Sum.inl (Sum.inr ()))
        simp only [A, b, one_mul, neg_mul, Finset.sum_neg_distrib] at h1 h2
        linarith
      have hpM : ∀ y : Y, ∑ x : X, p x * suppMatQ W x y ≤ invKappaQ W := by
        intro y
        have hy := hAp (Sum.inr y)
        simp only [A, b, neg_mul, Finset.sum_neg_distrib] at hy
        have hcomm : (∑ x : X, suppMatQ W x y * p x) = ∑ x : X, p x * suppMatQ W x y :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [hcomm] at hy
        linarith
      refine ⟨p, hp0, hp1, hpM, ?_⟩
      by_contra hge
      push Not at hge
      let α : ℚ := w (Sum.inl (Sum.inl ())) - w (Sum.inl (Sum.inr ()))
      let u : Y → ℚ := fun y => w (Sum.inr y)
      have hu0 : ∀ y, 0 ≤ u y := fun y => hw0 (Sum.inr y)
      have hSpos : 0 < 1 + ∑ y : Y, u y := by
        have hnn : 0 ≤ ∑ y : Y, u y := Finset.sum_nonneg fun y _ => hu0 y
        linarith
      have hdual_x : ∀ x : X, α ≤ suppMatQ W x y₀ + ∑ y : Y, u y * suppMatQ W x y := by
        intro x
        have hx := hwA x
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hx
        simp only [A, c, Fintype.sum_unique, mul_one, mul_neg, Finset.sum_neg_distrib] at hx
        change w (Sum.inl (Sum.inl ())) + -w (Sum.inl (Sum.inr ())) +
          -(∑ y : Y, u y * suppMatQ W x y) ≤ suppMatQ W x y₀ at hx
        dsimp only [α]
        linarith
      have hobj : ∑ x : X, p x * suppMatQ W x y₀ = α - invKappaQ W * ∑ y : Y, u y := by
        have hcomm : (∑ x : X, p x * suppMatQ W x y₀) = ∑ x : X, c x * p x :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [hcomm, heq, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [b, Fintype.sum_unique, mul_one, mul_neg, Finset.sum_neg_distrib,
          ← Finset.sum_mul]
        dsimp only [α, u]
        ring
      have hα_ge : invKappaQ W * (1 + ∑ y : Y, u y) ≤ α := by linarith
      let q : Y → ℚ := fun y => ((if y = y₀ then (1 : ℚ) else 0) + u y) / (1 + ∑ y' : Y, u y')
      have hq0 : ∀ y, 0 ≤ q y := fun y => by
        dsimp only [q]
        refine div_nonneg (add_nonneg ?_ (hu0 y)) hSpos.le
        split_ifs <;> norm_num
      have hq1 : ∑ y : Y, q y = 1 := by
        dsimp only [q]
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact div_self hSpos.ne'
      have hqM : ∀ x : X, invKappaQ W ≤ ∑ y : Y, suppMatQ W x y * q y := by
        intro x
        have hsum : (∑ y : Y, suppMatQ W x y * q y) =
            (suppMatQ W x y₀ + ∑ y : Y, u y * suppMatQ W x y) / (1 + ∑ y' : Y, u y') := by
          dsimp only [q]
          simp_rw [← mul_div_assoc]
          rw [← Finset.sum_div]
          congr 1
          have h1 : (∑ y : Y, suppMatQ W x y * ((if y = y₀ then (1 : ℚ) else 0) + u y)) =
              (∑ y : Y, suppMatQ W x y * (if y = y₀ then (1 : ℚ) else 0)) +
              (∑ y : Y, suppMatQ W x y * u y) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
          rw [h1]
          congr 1
          · rw [Finset.sum_eq_single y₀]
            · simp
            · intro y _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ y₀)).elim
          · refine Finset.sum_congr rfl fun y _ => mul_comm _ _
        rw [hsum, le_div_iff₀ hSpos]
        exact hα_ge.trans (hdual_x x)
      have hQmem : Simplex.ofRat q hq0 hq1 ∈ optOutputDists W := by
        intro x
        rw [rowSuppMass_eq_sum_mul_suppMat, one_div_kappa_eq_invKappaQ]
        have h : (invKappaQ W : ℝ) ≤ ((∑ y, suppMatQ W x y * q y : ℚ) : ℝ) :=
          Rat.cast_le.mpr (hqM x)
        simpa [Rat.cast_sum, Rat.cast_mul] using h
      have hqy₀_pos : 0 < q y₀ := by
        dsimp only [q]
        simp only [↓reduceIte]
        exact div_pos (by linarith [hu0 y₀]) hSpos
      exact hy₀_not ((mem_activeOptimalOutputs_iff W y₀).mpr
        ⟨Simplex.ofRat q hq0 hq1, hQmem, Rat.cast_pos.mpr hqy₀_pos⟩)
    choose pfam hpfam0 hpfam1 hpfamM hpfamLt using hex_one
    let N : ℚ := (Z.card : ℚ)
    have hNpos : 0 < N := Nat.cast_pos.mpr hZ.card_pos
    let p0 : X → ℚ := fun x => (∑ u : { y : Y // y ∈ Z }, pfam u x) / N
    have hp0 : ∀ x, 0 ≤ p0 x := fun x =>
      div_nonneg (Finset.sum_nonneg fun u _ => hpfam0 u x) hNpos.le
    have hp1 : ∑ x : X, p0 x = 1 := by
      dsimp only [p0]
      rw [← Finset.sum_div, Finset.sum_comm]
      simp_rw [hpfam1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
      exact div_self hNpos.ne'
    have hrewrite_p0 : ∀ y : Y, (∑ x : X, p0 x * suppMatQ W x y) =
        (∑ u : { y : Y // y ∈ Z }, ∑ x : X, pfam u x * suppMatQ W x y) / N := by
      intro y
      dsimp only [p0]
      calc ∑ x : X, ((∑ u, pfam u x) / N) * suppMatQ W x y
          = ∑ x : X, (∑ u, pfam u x * suppMatQ W x y) / N := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [div_mul_eq_mul_div, Finset.sum_mul]
        _ = (∑ x : X, ∑ u, pfam u x * suppMatQ W x y) / N := (Finset.sum_div _ _ _).symm
        _ = (∑ u, ∑ x : X, pfam u x * suppMatQ W x y) / N := by rw [Finset.sum_comm]
    have hpM : ∀ y : Y, ∑ x : X, p0 x * suppMatQ W x y ≤ invKappaQ W := by
      intro y
      rw [hrewrite_p0 y, div_le_iff₀ hNpos]
      calc ∑ u : { y : Y // y ∈ Z }, ∑ x : X, pfam u x * suppMatQ W x y
          ≤ ∑ _u : { y : Y // y ∈ Z }, invKappaQ W := Finset.sum_le_sum fun u _ => hpfamM u y
        _ = invKappaQ W * N := by simp [N, mul_comm]
    have hlt_Z : ∀ y ∈ Z, ∑ x : X, p0 x * suppMatQ W x y < invKappaQ W := by
      intro y hy
      rw [hrewrite_p0 y, div_lt_iff₀ hNpos]
      have hstrict : ∑ u : { y : Y // y ∈ Z }, ∑ x : X, pfam u x * suppMatQ W x y <
          ∑ _u : { y : Y // y ∈ Z }, invKappaQ W := by
        apply Finset.sum_lt_sum (fun u _ => hpfamM u y)
        exact ⟨⟨y, hy⟩, Finset.mem_univ _, hpfamLt ⟨y, hy⟩⟩
      simpa [N, mul_comm] using hstrict
    let slack : Y → ℚ := fun y => 1 - kappaQ W * (∑ x : X, p0 x * suppMatQ W x y)
    let δ : ℚ := Z.inf' hZ slack
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [Finset.lt_inf'_iff]
      intro y hy
      dsimp only [slack]
      have hmul : kappaQ W * (∑ x : X, p0 x * suppMatQ W x y) < kappaQ W * invKappaQ W :=
        mul_lt_mul_of_pos_left (hlt_Z y hy) (kappaQ_pos W)
      have hinv : kappaQ W * invKappaQ W = 1 := inv_mul_cancel₀ (invKappaQ_pos W).ne'
      linarith
    have hδ_le : δ ≤ 1 := by
      obtain ⟨y₀, hy₀⟩ := hZ
      refine (Finset.inf'_le slack hy₀).trans ?_
      dsimp only [slack]
      have hnn : 0 ≤ kappaQ W * (∑ x : X, p0 x * suppMatQ W x y₀) :=
        mul_nonneg (kappaQ_pos W).le
          (Finset.sum_nonneg fun x _ => mul_nonneg (hp0 x) (suppMatQ_nonneg W x y₀))
      linarith
    have hmem : Simplex.ofRat p0 hp0 hp1 ∈ optInputDists W := by
      intro y
      rw [colLoad_eq_sum_mul_suppMat, one_div_kappa_eq_invKappaQ]
      have h : ((∑ x, p0 x * suppMatQ W x y : ℚ) : ℝ) ≤ (invKappaQ W : ℝ) :=
        Rat.cast_le.mpr (hpM y)
      simpa [Rat.cast_sum, Rat.cast_mul] using h
    refine ⟨p0, hp0, hp1, δ, hδ_pos, hδ_le, hpM, hmem, ?_⟩
    intro y hy
    have hyZ : y ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
    have hle : δ ≤ slack y := Finset.inf'_le slack hyZ
    dsimp only [slack] at hle
    linarith
  · obtain ⟨p, hp0, hp1, hpM, hmem⟩ := exists_rat_optInput W
    refine ⟨p, hp0, hp1, 1, one_pos, le_rfl, hpM, hmem, ?_⟩
    intro y hy
    exfalso
    exact hZ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩

/-- Support-optimal input distributions:
    `{ U ∈ Δ(X) | ∀ x, U(x) > 0 → ∀ Q ∈ 𝒬, Q(S_x) = 1 / κ(W) }`. -/
def supportOptInputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : Set (Simplex X) :=
  { U | ∀ x : X, 0 < U x → ∀ Q ∈ optOutputDists W, rowSuppMass W Q x = 1 / kappa W }

/-- Core-balanced input distributions (Track D's `Π_*`):
    `{ U ∈ Δ(X) | ∀ y ∈ Y_*, λ_y(U) = 1 / κ(W) }`. -/
def coreBalancedInputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : Set (Simplex X) :=
  { U | ∀ y ∈ activeOptimalOutputs W, colLoad W U y = 1 / kappa W }

lemma mem_supportOptInputs_iff_sum {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) :
    U ∈ supportOptInputs W ↔
      ∀ Q ∈ optOutputDists W, ∑ x : X, U x * rowSuppMass W Q x = 1 / kappa W := by
  constructor
  · intro hU Q hQ
    have hterm : ∀ x : X, U x * rowSuppMass W Q x = U x * (1 / kappa W) := by
      intro x
      rcases eq_or_lt_of_le (U.nonneg x) with hx | hx
      · simp [← hx]
      · rw [hU x hx Q hQ]
    simp_rw [hterm, ← Finset.sum_mul, U.sum_eq_one, one_mul]
  · intro hsum x hx Q hQ
    have h0 : ∑ x' : X, U x' * (rowSuppMass W Q x' - 1 / kappa W) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, U.sum_eq_one, one_mul]
      linarith [hsum Q hQ]
    have hnn : ∀ x' ∈ (Finset.univ : Finset X), 0 ≤ U x' * (rowSuppMass W Q x' - 1 / kappa W) :=
      fun x' _ => mul_nonneg (U.nonneg x') (sub_nonneg.mpr (hQ x'))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 x (Finset.mem_univ x)
    rcases mul_eq_zero.mp hterm with hUx | hdiff
    · linarith
    · linarith

lemma optInputDists_subset_coreBalancedInputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : optInputDists W ⊆ coreBalancedInputs W := by
  intro U hU y hy
  obtain ⟨Q, hQ, hQy⟩ := (mem_activeOptimalOutputs_iff W y).mp hy
  exact (complementary_slackness_supportGame W hU hQ).2.2 y hQy

lemma coreBalancedInputs_subset_supportOptInputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : coreBalancedInputs W ⊆ supportOptInputs W := by
  intro U hU
  rw [mem_supportOptInputs_iff_sum]
  intro Q hQ
  rw [sum_mul_rowSuppMass_eq_sum_colLoad_mul]
  have hterm : ∀ y : Y, colLoad W U y * Q y = (1 / kappa W) * Q y := by
    intro y
    by_cases hy : y ∈ activeOptimalOutputs W
    · rw [hU y hy]
    · have h0 := optOutput_eq_zero_of_not_mem_activeOptimalOutputs W hQ hy
      simp [h0]
  simp_rw [hterm, ← Finset.mul_sum, Q.sum_eq_one, mul_one]

lemma optInputDists_subset_supportOptInputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : optInputDists W ⊆ supportOptInputs W :=
  (optInputDists_subset_coreBalancedInputs W).trans (coreBalancedInputs_subset_supportOptInputs W)

lemma coreBalancedInputs_nonempty {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : (coreBalancedInputs W).Nonempty :=
  (optInputDists_nonempty W).mono (optInputDists_subset_coreBalancedInputs W)

/-- For strictly positive channels, `κ(W) = 1` and `R₀(W) = 0`. -/
theorem kappa_pos_eq_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) :
    kappa W = 1 ∧ R0 W = 0 := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨p, _, hp0, hp1, _, _, hpM, _⟩ := exists_rat_saddle W
  have h1 : 1 ≤ invKappaQ W := by
    have hcol : ∑ x : X, p x * suppMatQ W x y₀ = 1 := by
      have hmat : ∀ x : X, suppMatQ W x y₀ = 1 := fun x => by simp [suppMatQ, hpos x y₀]
      simp_rw [hmat, mul_one]
      exact hp1
    linarith [hpM y₀]
  have hinv : invKappaQ W = 1 := le_antisymm (invKappaQ_le_one W) h1
  have hκ : kappa W = 1 := by simp [kappa, kappaQ, hinv]
  exact ⟨hκ, by simp [R0, hκ]⟩

lemma R0_pos_eq_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) : R0 W = 0 :=
  (kappa_pos_eq_one W hpos).2

lemma invKappaQ_trimZeroCols {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : invKappaQ W.trimZeroCols = invKappaQ W := by
  classical
  obtain ⟨p, hp0, hp1, hpM, _⟩ := exists_rat_optInput W
  obtain ⟨q, hq0, hq1, hqM, hqMem, hqSupp⟩ := exists_rat_interior_optOutput W
  let q' : { y : Y // y ∈ W.activeOutputs } → ℚ := fun y => q y.1
  have hq'0 : ∀ y, 0 ≤ q' y := fun y => hq0 y.1
  have hq'1 : ∑ y : { y : Y // y ∈ W.activeOutputs }, q' y = 1 := by
    dsimp only [q']
    rw [Finset.sum_coe_sort W.activeOutputs q, ← hq1]
    apply Finset.sum_subset (Finset.subset_univ W.activeOutputs)
    intro y _ hy
    have hnot : y ∉ activeOptimalOutputs W := fun h => hy (activeOptimalOutputs_subset_activeOutputs W h)
    have hnotpos : ¬ (0 < q y) := mt (hqSupp y).mp hnot
    exact le_antisymm (not_lt.mp hnotpos) (hq0 y)
  have hp'M : ∀ y : { y : Y // y ∈ W.activeOutputs },
      ∑ x : X, p x * suppMatQ W.trimZeroCols x y ≤ invKappaQ W := by
    intro y
    have heq : ∀ x : X, suppMatQ W.trimZeroCols x y = suppMatQ W x y.1 := fun _ => rfl
    simp_rw [heq]
    exact hpM y.1
  have hq'M : ∀ x : X,
      invKappaQ W ≤ ∑ y : { y : Y // y ∈ W.activeOutputs }, suppMatQ W.trimZeroCols x y * q' y := by
    intro x
    have hsum : (∑ y : { y : Y // y ∈ W.activeOutputs }, suppMatQ W.trimZeroCols x y * q' y) =
        ∑ y : Y, suppMatQ W x y * q y := by
      dsimp only [q']
      have heq : ∀ y : { y : Y // y ∈ W.activeOutputs },
          suppMatQ W.trimZeroCols x y * q y.1 = suppMatQ W x y.1 * q y.1 := fun _ => rfl
      simp_rw [heq]
      rw [Finset.sum_coe_sort W.activeOutputs (fun y => suppMatQ W x y * q y)]
      apply Finset.sum_subset (Finset.subset_univ W.activeOutputs)
      intro y _ hy
      rw [W.mem_activeOutputs_iff] at hy
      push Not at hy
      have hnot : ¬ (0 < W.prob x y) := not_lt.mpr (hy x)
      simp [suppMatQ, hnot]
    rw [hsum]
    exact hqM x
  exact invKappaQ_eq_of_saddle W.trimZeroCols (invKappaQ W) p q' hp0 hp1 hq'0 hq'1 hp'M hq'M

lemma kappa_trimZeroCols {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : kappa W.trimZeroCols = kappa W := by
  simp [kappa, kappaQ, invKappaQ_trimZeroCols]

lemma R0_trimZeroCols {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : R0 W.trimZeroCols = R0 W := by
  simp [R0, kappa_trimZeroCols]

/-! ### 3. Channel Composition and Smoothing as Post-Processing -/

namespace DMC

/-- Serial composition (output post-processing) of `W : DMC X Y` with a stochastic matrix
    `T : DMC Y Z`: `(W.comp T).prob x z = ∑ y, W.prob x y * T.prob y z`. -/
noncomputable def comp {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : DMC X Y) (T : DMC Y Z) : DMC X Z where
  prob x z := ∑ y : Y, W.prob x y * T.prob y z
  nonneg x z := Finset.sum_nonneg fun y _ => mul_nonneg (W.nonneg x y) (T.nonneg y z)
  row_sum x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, T.row_sum, mul_one]
    exact W.row_sum x

/-- Uniform-replacement smoothing kernel `T_A(y' | y) = (1 - e^{-A}) 1_{y' = y} + e^{-A} / |Y|`. -/
noncomputable def smoothKernel (Y : Type*) [Fintype Y] [Nonempty Y]
    (A : ℝ) (hA : 0 ≤ A) : DMC Y Y where
  prob y y' :=
    letI := Classical.decEq Y
    (1 - Real.exp (-A)) * (if y = y' then 1 else 0) + Real.exp (-A) / (Fintype.card Y : ℝ)
  nonneg y y' := by
    classical
    have h1 : 0 ≤ 1 - Real.exp (-A) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h2 : (0 : ℝ) ≤ if y = y' then 1 else 0 := by split_ifs <;> norm_num
    positivity
  row_sum y := by
    classical
    have hcard : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
    ring

private lemma dmc_ext {X Y : Type*} [Fintype X] [Fintype Y] {W₁ W₂ : DMC X Y}
    (h : ∀ x y, W₁.prob x y = W₂.prob x y) : W₁ = W₂ := by
  cases W₁; cases W₂; simp only [DMC.mk.injEq]; funext x y; exact h x y

lemma smooth_eq_comp {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) :
    W.smooth A hA = W.comp (DMC.smoothKernel Y A hA) := by
  classical
  apply dmc_ext
  intro x y'
  dsimp only [DMC.smooth, DMC.comp, DMC.smoothKernel]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single y']
    · simp [mul_comm]
    · intro y _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ y')).elim
  · rw [← Finset.sum_mul, W.row_sum x, one_mul]

/-- Output replacement kernel `T_α(y' | y) = (1 - α) 1_{y' = y} + α / |Y|` for `α ∈ [0, 1]`. -/
noncomputable def mixUnifKernel (Y : Type*) [Fintype Y] [Nonempty Y]
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : DMC Y Y where
  prob y y' :=
    letI := Classical.decEq Y
    (1 - α) * (if y = y' then 1 else 0) + α / (Fintype.card Y : ℝ)
  nonneg y y' := by
    classical
    have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have h2 : (0 : ℝ) ≤ if y = y' then 1 else 0 := by split_ifs <;> norm_num
    positivity
  row_sum y := by
    classical
    have hcard : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
    ring

lemma smooth_le_comp {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {A₁ A₂ : ℝ} (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (hle : A₁ ≤ A₂) :
    ∃ T : DMC Y Y, W.smooth A₁ h1 = (W.smooth A₂ h2).comp T := by
  classical
  rcases eq_or_lt_of_le h2 with rfl | h2pos
  · have hA1 : A₁ = 0 := le_antisymm hle h1
    subst hA1
    refine ⟨DMC.mixUnifKernel Y 0 le_rfl zero_le_one, ?_⟩
    apply dmc_ext
    intro x y'
    dsimp only [DMC.comp, DMC.mixUnifKernel]
    simp only [sub_zero, one_mul, zero_div, add_zero]
    rw [Finset.sum_eq_single y']
    · simp
    · intro y _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ y')).elim
  · obtain ⟨hα0, hα1, hcomp⟩ := W.smooth_compose h1 h2pos hle
    let α := (Real.exp (-A₁) - Real.exp (-A₂)) / (1 - Real.exp (-A₂))
    refine ⟨DMC.mixUnifKernel Y α hα0 hα1, ?_⟩
    apply dmc_ext
    intro x y'
    rw [← hcomp x y']
    dsimp only [DMC.comp, DMC.mixUnifKernel, α]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single y']
      · simp [mul_comm]
      · intro y _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ y')).elim
    · rw [← Finset.sum_mul, (W.smooth A₂ h2pos.le).row_sum x, one_mul]

end DMC

/-! ### 4. Gallager Functions `Z_W(ρ)` and `G_W(ρ)` -/

/-- Unnormalized Gallager objective at fixed input distribution `π` and parameter `ρ`. -/
noncomputable def gallagerObj {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) (π : Simplex X) : ℝ :=
  ∑ y : Y, (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ)

/-- Minimum Gallager sum `Z_W(ρ) = inf_{π ∈ Δ(X)} gallagerObj W ρ π`. -/
noncomputable def gallagerZ {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) : ℝ :=
  sInf (Set.range (fun π : Simplex X =>
    ∑ y : Y, (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ)))

/-- Gallager function `G_W(ρ) = -ln Z_W(ρ)`. -/
noncomputable def gallagerG {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) : ℝ :=
  -Real.log (gallagerZ W ρ)

lemma gallagerObj_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) (π : Simplex X) : 0 ≤ gallagerObj W ρ π := by
  unfold gallagerObj
  refine Finset.sum_nonneg fun y _ => Real.rpow_nonneg ?_ (1 + ρ)
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)

lemma gallagerZ_bddBelow {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) : BddBelow (Set.range (gallagerObj W ρ)) :=
  ⟨0, by rintro _ ⟨π, rfl⟩; exact gallagerObj_nonneg W ρ π⟩

lemma gallagerZ_le {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) (π : Simplex X) :
    gallagerZ W ρ ≤ gallagerObj W ρ π :=
  csInf_le (gallagerZ_bddBelow W ρ) ⟨π, rfl⟩

lemma le_gallagerZ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (ρ : ℝ) {c : ℝ} (hc : ∀ π : Simplex X, c ≤ gallagerObj W ρ π) :
    c ≤ gallagerZ W ρ := by
  have : Nonempty (Simplex X) := ⟨Simplex.uniform⟩
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨π, rfl⟩; exact hc π)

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

/-- Attainment of `gallagerZ W ρ` by a minimizer `π ∈ Δ(X)` for `0 ≤ ρ`. -/
theorem gallagerZ_attained {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ π : Simplex X, gallagerObj W ρ π = gallagerZ W ρ := by
  let S : Set (X → ℝ) := { u | (∀ x, 0 ≤ u x) ∧ ∑ x : X, u x = 1 }
  have hS_eq : S = (Set.univ.pi fun _ : X => Set.Icc (0 : ℝ) 1) ∩ { u | ∑ x : X, u x = 1 } := by
    ext u
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, true_implies]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨fun x => ⟨h0 x, ?_⟩, h1⟩
      have := Finset.single_le_sum (fun x' _ => h0 x') (Finset.mem_univ x)
      linarith
    · rintro ⟨hI, h1⟩
      exact ⟨fun x => (hI x).1, h1⟩
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    exact isClosed_eq (continuous_sum_finset Finset.univ (fun (x : X) (u : X → ℝ) => u x)
      fun x _ => continuous_apply x) continuous_const
  have hS_nonempty : S.Nonempty := ⟨Simplex.uniform, Simplex.uniform.nonneg, Simplex.uniform.sum_eq_one⟩
  let f : (X → ℝ) → ℝ := fun u =>
    ∑ y : Y, (∑ x : X, u x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ)
  have hf_cont : Continuous f := by
    refine continuous_sum_finset Finset.univ _ fun y _ => ?_
    have hinner : Continuous (fun u : X → ℝ => ∑ x : X, u x * (W.prob x y) ^ (1 / (1 + ρ))) :=
      continuous_sum_finset Finset.univ _ fun x _ => (continuous_apply x).mul continuous_const
    exact hinner.rpow_const fun _ => Or.inr (by linarith)
  obtain ⟨u, huS, humin⟩ := hS_compact.exists_isMinOn hS_nonempty hf_cont.continuousOn
  let π : Simplex X := ⟨u, huS.1, huS.2⟩
  refine ⟨π, le_antisymm ?_ (gallagerZ_le W ρ π)⟩
  apply le_gallagerZ W ρ
  intro π'
  exact humin ⟨π'.nonneg, π'.sum_eq_one⟩

lemma gallagerObj_zero {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) : gallagerObj W 0 π = 1 := by
  unfold gallagerObj
  simp only [add_zero, div_one, Real.rpow_one]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, W.row_sum, mul_one]
  exact π.sum_eq_one

lemma gallagerZ_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : gallagerZ W 0 = 1 := by
  apply le_antisymm
  · exact (gallagerZ_le W 0 Simplex.uniform).trans (le_of_eq (gallagerObj_zero W _))
  · exact le_gallagerZ W 0 fun π => le_of_eq (gallagerObj_zero W π).symm

lemma gallagerG_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : gallagerG W 0 = 0 := by
  simp [gallagerG, gallagerZ_zero]

/-- Sharp two-sided bounds on `Z_W(ρ)` for all `ρ ≥ 0`:
    `w_* * κ^{-(1+ρ)} ≤ Z_W(ρ) ≤ |activeOutputs W| * κ^{-(1+ρ)}`. -/
theorem gallagerZ_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    W.minPos * (kappa W) ^ (-(1 + ρ)) ≤ gallagerZ W ρ ∧
    gallagerZ W ρ ≤ (W.activeOutputs.card : ℝ) * (kappa W) ^ (-(1 + ρ)) := by
  have hp_pos : 0 < 1 + ρ := by linarith
  have hα_pos : 0 < 1 / (1 + ρ) := div_pos one_pos hp_pos
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hinv_rpow : (1 / kappa W) ^ (1 + ρ) = (kappa W) ^ (-(1 + ρ)) := by
    rw [one_div, Real.inv_rpow hκ_pos.le, Real.rpow_neg hκ_pos.le]
  constructor
  · apply le_gallagerZ W ρ
    intro π
    obtain ⟨y₀, hy₀⟩ := optInputDists_minimax_lb W π
    have hinner_ge : colLoad W π y₀ * W.minPos ^ (1 / (1 + ρ)) ≤
        ∑ x : X, π x * (W.prob x y₀) ^ (1 / (1 + ρ)) := by
      classical
      unfold colLoad
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hpos
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow W.minPos_pos.le (W.minPos_le hpos) hα_pos.le) (π.nonneg x)
      · rw [zero_mul]
        exact mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x y₀) _)
    have hstep1 : (1 / kappa W) * W.minPos ^ (1 / (1 + ρ)) ≤
        ∑ x : X, π x * (W.prob x y₀) ^ (1 / (1 + ρ)) :=
      le_trans (mul_le_mul_of_nonneg_right hy₀ (Real.rpow_nonneg W.minPos_pos.le _)) hinner_ge
    have hpow : ((1 / kappa W) * W.minPos ^ (1 / (1 + ρ))) ^ (1 + ρ) ≤
        (∑ x : X, π x * (W.prob x y₀) ^ (1 / (1 + ρ))) ^ (1 + ρ) :=
      Real.rpow_le_rpow (mul_nonneg (div_nonneg zero_le_one hκ_pos.le)
        (Real.rpow_nonneg W.minPos_pos.le _)) hstep1 hp_pos.le
    have hsimp : ((1 / kappa W) * W.minPos ^ (1 / (1 + ρ))) ^ (1 + ρ) =
        W.minPos * (kappa W) ^ (-(1 + ρ)) := by
      rw [Real.mul_rpow (div_nonneg zero_le_one hκ_pos.le) (Real.rpow_nonneg W.minPos_pos.le _),
        hinv_rpow, ← Real.rpow_mul W.minPos_pos.le, one_div_mul_cancel hp_pos.ne',
        Real.rpow_one, mul_comm]
    rw [hsimp] at hpow
    exact hpow.trans (Finset.single_le_sum (fun y _ => Real.rpow_nonneg
      (Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)) _)
      (Finset.mem_univ y₀))
  · obtain ⟨π, hπ⟩ := optInputDists_nonempty W
    refine (gallagerZ_le W ρ π).trans ?_
    unfold gallagerObj
    have hzero_inactive : ∀ y : Y, y ∉ W.activeOutputs →
        (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) = 0 := by
      intro y hy
      rw [W.mem_activeOutputs_iff] at hy
      push Not at hy
      have hsum0 : ∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have h0 : W.prob x y = 0 := le_antisymm (hy x) (W.nonneg x y)
        rw [h0, Real.zero_rpow hα_pos.ne', mul_zero]
      rw [hsum0, Real.zero_rpow hp_pos.ne']
    rw [← Finset.sum_subset (Finset.subset_univ W.activeOutputs) (fun y _ hy => hzero_inactive y hy)]
    calc ∑ y ∈ W.activeOutputs, (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ)
        ≤ ∑ _y ∈ W.activeOutputs, (1 / kappa W) ^ (1 + ρ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hinner_le : ∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ)) ≤ colLoad W π y := by
            classical
            unfold colLoad
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs with hpos
            · have hle1 : (W.prob x y) ^ (1 / (1 + ρ)) ≤ 1 :=
                Real.rpow_le_one (W.nonneg x y) (W.prob_le_one x y) hα_pos.le
              simpa using mul_le_mul_of_nonneg_left hle1 (π.nonneg x)
            · have h0 : W.prob x y = 0 := le_antisymm (not_lt.mp hpos) (W.nonneg x y)
              rw [h0, Real.zero_rpow hα_pos.ne', mul_zero]
          have hnn : 0 ≤ ∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ)) :=
            Finset.sum_nonneg fun x _ =>
              mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)
          exact Real.rpow_le_rpow hnn (hinner_le.trans (hπ y)) hp_pos.le
      _ = (W.activeOutputs.card : ℝ) * (kappa W) ^ (-(1 + ρ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hinv_rpow]

lemma gallagerZ_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < gallagerZ W ρ := by
  have h := (gallagerZ_bounds W hρ).1
  have hpos : 0 < W.minPos * (kappa W) ^ (-(1 + ρ)) :=
    mul_pos W.minPos_pos (Real.rpow_pos_of_pos (kappa_pos W) _)
  exact lt_of_lt_of_le hpos h

/-- `Z_W(ρ)` is antitone on `[0, ∞)`. -/
theorem gallagerZ_antitone {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) :
    gallagerZ W ρ₂ ≤ gallagerZ W ρ₁ := by
  have hp1 : 0 < 1 + ρ₁ := by linarith
  have hp2 : 0 < 1 + ρ₂ := by linarith
  let q₁ : ℝ := 1 / (1 + ρ₁)
  let q₂ : ℝ := 1 / (1 + ρ₂)
  let r : ℝ := (1 + ρ₂) / (1 + ρ₁)
  have hr : 1 ≤ r := (one_le_div hp1).mpr (by linarith)
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ r) := convexOn_rpow hr
  have hobj : ∀ π : Simplex X, gallagerObj W ρ₂ π ≤ gallagerObj W ρ₁ π := by
    intro π
    unfold gallagerObj
    refine Finset.sum_le_sum fun y _ => ?_
    have hjensen := hconv.map_sum_le (t := Finset.univ) (w := fun x => π x)
      (p := fun x => (W.prob x y) ^ q₂)
      (fun x _ => π.nonneg x) π.sum_eq_one
      (fun x _ => Set.mem_Ici.mpr (Real.rpow_nonneg (W.nonneg x y) _))
    simp only [smul_eq_mul] at hjensen
    have hrpow_eq : ∀ x : X, ((W.prob x y) ^ q₂) ^ r = (W.prob x y) ^ q₁ := by
      intro x
      rw [← Real.rpow_mul (W.nonneg x y)]
      congr 1
      dsimp only [q₁, q₂, r]
      field_simp [hp1.ne', hp2.ne']
    simp_rw [hrpow_eq] at hjensen
    have hnn : 0 ≤ ∑ x : X, π x * (W.prob x y) ^ q₂ :=
      Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)
    have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hnn r) hjensen hp1.le
    rw [← Real.rpow_mul hnn] at hraise
    have hexp : r * (1 + ρ₁) = 1 + ρ₂ := div_mul_cancel₀ (1 + ρ₂) hp1.ne'
    rw [hexp] at hraise
    exact hraise
  apply le_gallagerZ W ρ₁
  intro π
  exact (gallagerZ_le W ρ₂ π).trans (hobj π)

lemma gallagerZ_le_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) : gallagerZ W ρ ≤ 1 := by
  calc gallagerZ W ρ ≤ gallagerZ W 0 := gallagerZ_antitone W le_rfl hρ
    _ = 1 := gallagerZ_zero W

/-- `G_W(ρ)` is monotone on `[0, ∞)`. -/
theorem gallagerG_mono {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) :
    gallagerG W ρ₁ ≤ gallagerG W ρ₂ := by
  unfold gallagerG
  have hlog := Real.log_le_log (gallagerZ_pos W (h1.trans hle)) (gallagerZ_antitone W h1 hle)
  linarith

lemma gallagerG_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ gallagerG W ρ := by
  rw [← gallagerG_zero W]
  exact gallagerG_mono W le_rfl hρ

/-- Sharp two-sided bounds on `G_W(ρ)` for all `ρ ≥ 0`:
    `(1 + ρ) R₀ - ln |activeOutputs W| ≤ G_W(ρ) ≤ (1 + ρ) R₀ + L`. -/
theorem gallagerG_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (1 + ρ) * R0 W - Real.log (W.activeOutputs.card : ℝ) ≤ gallagerG W ρ ∧
    gallagerG W ρ ≤ (1 + ρ) * R0 W + W.L := by
  obtain ⟨hlo, hhi⟩ := gallagerZ_bounds W hρ
  have hZpos : 0 < gallagerZ W ρ := gallagerZ_pos W hρ
  have hκpos : 0 < kappa W := kappa_pos W
  have hcard_pos : (0 : ℝ) < (W.activeOutputs.card : ℝ) :=
    Nat.cast_pos.mpr W.activeOutputs_nonempty.card_pos
  have hrpow_pos : 0 < (kappa W) ^ (-(1 + ρ)) := Real.rpow_pos_of_pos hκpos _
  constructor
  · have hlog := Real.log_le_log hZpos hhi
    rw [Real.log_mul hcard_pos.ne' hrpow_pos.ne', Real.log_rpow hκpos] at hlog
    unfold gallagerG R0
    linarith
  · have hlog := Real.log_le_log (mul_pos W.minPos_pos hrpow_pos) hlo
    rw [Real.log_mul W.minPos_pos.ne' hrpow_pos.ne', Real.log_rpow hκpos] at hlog
    unfold gallagerG R0 DMC.L
    linarith

lemma gallagerG_le_L_of_isStrictlyPositive {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gallagerG W ρ ≤ W.L := by
  have h := (gallagerG_bounds W hρ).2
  rw [R0_pos_eq_zero W hpos, mul_zero, zero_add] at h
  exact h

/-- Asymptotic slope: `G_W(ρ) / ρ → R₀(W)` as `ρ → ∞`. -/
theorem gallagerG_div_tendsto_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    Tendsto (fun ρ : ℝ => gallagerG W ρ / ρ) atTop (nhds (R0 W)) := by
  let c₁ : ℝ := R0 W - Real.log (W.activeOutputs.card : ℝ)
  let c₂ : ℝ := R0 W + W.L
  have hlo : Tendsto (fun ρ : ℝ => R0 W + c₁ / ρ) atTop (nhds (R0 W)) := by
    have h0 : Tendsto (fun ρ : ℝ => c₁ / ρ) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using tendsto_const_nhds.add h0
  have hhi : Tendsto (fun ρ : ℝ => R0 W + c₂ / ρ) atTop (nhds (R0 W)) := by
    have h0 : Tendsto (fun ρ : ℝ => c₂ / ρ) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    have hb := (gallagerG_bounds W hρ.le).1
    rw [le_div_iff₀ hρ]
    have hmul : (R0 W + c₁ / ρ) * ρ = (1 + ρ) * R0 W - Real.log (W.activeOutputs.card : ℝ) := by
      dsimp only [c₁]
      field_simp [hρ.ne']
      ring
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    have hb := (gallagerG_bounds W hρ.le).2
    rw [div_le_iff₀ hρ]
    have hmul : (R0 W + c₂ / ρ) * ρ = (1 + ρ) * R0 W + W.L := by
      dsimp only [c₂]
      field_simp [hρ.ne']
      ring
    linarith

/-! #### Data Processing for `gallagerZ` and `gallagerG` -/

section DataProcessing

private lemma gallager_phi_smul {X : Type*} [Fintype X] (π : Simplex X)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {c : ℝ} (hc : 0 ≤ c) {v : X → ℝ} (hv : ∀ x, 0 ≤ v x) :
    (∑ x : X, π x * (c * v x) ^ (1 / (1 + ρ))) ^ (1 + ρ) =
      c * (∑ x : X, π x * (v x) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  have hp : 0 < 1 + ρ := by linarith
  have hα : 0 < 1 / (1 + ρ) := div_pos one_pos hp
  have hterm : ∀ x : X, π x * (c * v x) ^ (1 / (1 + ρ)) =
      c ^ (1 / (1 + ρ)) * (π x * (v x) ^ (1 / (1 + ρ))) := by
    intro x
    rw [Real.mul_rpow hc (hv x)]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_nn : 0 ≤ ∑ x : X, π x * (v x) ^ (1 / (1 + ρ)) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (Real.rpow_nonneg (hv x) _)
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) hsum_nn, ← Real.rpow_mul hc,
    one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma gallager_phi_add {X : Type*} [Fintype X] (π : Simplex X)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {v w : X → ℝ} (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) :
    (∑ x : X, π x * (v x) ^ (1 / (1 + ρ))) ^ (1 + ρ) +
      (∑ x : X, π x * (w x) ^ (1 / (1 + ρ))) ^ (1 + ρ) ≤
    (∑ x : X, π x * (v x + w x) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  have hp : 0 < 1 + ρ := by linarith
  have hα0 : 0 < 1 / (1 + ρ) := div_pos one_pos hp
  have hα1 : 1 / (1 + ρ) ≤ 1 := div_le_one_of_le₀ (by linarith) hp.le
  let α : ℝ := 1 / (1 + ρ)
  let p : ℝ := 1 + ρ
  let Sv : ℝ := ∑ x : X, π x * (v x) ^ α
  let Sw : ℝ := ∑ x : X, π x * (w x) ^ α
  let Svw : ℝ := ∑ x : X, π x * (v x + w x) ^ α
  have hSv_nn : 0 ≤ Sv := Finset.sum_nonneg fun x _ =>
    mul_nonneg (π.nonneg x) (Real.rpow_nonneg (hv x) _)
  have hSw_nn : 0 ≤ Sw := Finset.sum_nonneg fun x _ =>
    mul_nonneg (π.nonneg x) (Real.rpow_nonneg (hw x) _)
  let A : ℝ := Sv ^ p
  let B : ℝ := Sw ^ p
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hSv_nn p
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hSw_nn p
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · change A + B ≤ Svw ^ p
    rw [← hA0, zero_add]
    refine Real.rpow_le_rpow hSw_nn ?_ hp.le
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hw x) (by linarith [hv x]) hα0.le) (π.nonneg x)
  · rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
    · change A + B ≤ Svw ^ p
      rw [← hB0, add_zero]
      refine Real.rpow_le_rpow hSv_nn ?_ hp.le
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hv x) (by linarith [hw x]) hα0.le) (π.nonneg x)
    · have hAB_pos : 0 < A + B := add_pos hApos hBpos
      let t₁ : ℝ := A / (A + B)
      let t₂ : ℝ := B / (A + B)
      have ht₁ : 0 ≤ t₁ := div_nonneg hApos.le hAB_pos.le
      have ht₂ : 0 ≤ t₂ := div_nonneg hBpos.le hAB_pos.le
      have ht12 : t₁ + t₂ = 1 := by
        dsimp only [t₁, t₂]
        rw [← add_div, div_self hAB_pos.ne']
      have hconc := Real.concaveOn_rpow hα0.le hα1
      have hpoint : ∀ x : X,
          t₁ * (v x / A) ^ α + t₂ * (w x / B) ^ α ≤ ((v x + w x) / (A + B)) ^ α := by
        intro x
        have hc := hconc.2 (Set.mem_Ici.mpr (div_nonneg (hv x) hApos.le))
          (Set.mem_Ici.mpr (div_nonneg (hw x) hBpos.le)) ht₁ ht₂ ht12
        have hcomb : t₁ * (v x / A) + t₂ * (w x / B) = (v x + w x) / (A + B) := by
          dsimp only [t₁, t₂]
          field_simp [hApos.ne', hBpos.ne', hAB_pos.ne']
        simp only [smul_eq_mul, hcomb] at hc
        exact hc
      have hsum_le : t₁ * (∑ x : X, π x * (v x / A) ^ α) +
          t₂ * (∑ x : X, π x * (w x / B) ^ α) ≤
          ∑ x : X, π x * ((v x + w x) / (A + B)) ^ α := by
        have h1 : t₁ * (∑ x : X, π x * (v x / A) ^ α) +
            t₂ * (∑ x : X, π x * (w x / B) ^ α) =
            ∑ x : X, π x * (t₁ * (v x / A) ^ α + t₂ * (w x / B) ^ α) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [h1]
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (π.nonneg x)
      have hAα : A ^ α = Sv := by
        dsimp only [A, α, p]
        rw [← Real.rpow_mul hSv_nn, mul_one_div_cancel hp.ne', Real.rpow_one]
      have hBα : B ^ α = Sw := by
        dsimp only [B, α, p]
        rw [← Real.rpow_mul hSw_nn, mul_one_div_cancel hp.ne', Real.rpow_one]
      have hSv_pos : 0 < Sv := by
        rw [← hAα]; exact Real.rpow_pos_of_pos hApos α
      have hSw_pos : 0 < Sw := by
        rw [← hBα]; exact Real.rpow_pos_of_pos hBpos α
      have hdivA : ∑ x : X, π x * (v x / A) ^ α = 1 := by
        have h : ∀ x : X, π x * (v x / A) ^ α = (π x * (v x) ^ α) / A ^ α := by
          intro x
          rw [Real.div_rpow (hv x) hApos.le, mul_div_assoc]
        simp_rw [h, ← Finset.sum_div, hAα]
        exact div_self hSv_pos.ne'
      have hdivB : ∑ x : X, π x * (w x / B) ^ α = 1 := by
        have h : ∀ x : X, π x * (w x / B) ^ α = (π x * (w x) ^ α) / B ^ α := by
          intro x
          rw [Real.div_rpow (hw x) hBpos.le, mul_div_assoc]
        simp_rw [h, ← Finset.sum_div, hBα]
        exact div_self hSw_pos.ne'
      have hdivAB : ∑ x : X, π x * ((v x + w x) / (A + B)) ^ α = Svw / (A + B) ^ α := by
        have h : ∀ x : X, π x * ((v x + w x) / (A + B)) ^ α =
            (π x * (v x + w x) ^ α) / (A + B) ^ α := by
          intro x
          rw [Real.div_rpow (add_nonneg (hv x) (hw x)) hAB_pos.le, mul_div_assoc]
        simp_rw [h, ← Finset.sum_div]
        rfl
      rw [hdivA, hdivB, mul_one, mul_one, ht12, hdivAB] at hsum_le
      have hABα_pos : 0 < (A + B) ^ α := Real.rpow_pos_of_pos hAB_pos α
      have hle_Svw : (A + B) ^ α ≤ Svw := (one_le_div hABα_pos).mp hsum_le
      have hraise := Real.rpow_le_rpow hABα_pos.le hle_Svw hp.le
      rw [← Real.rpow_mul hAB_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hraise
      exact hraise

private lemma gallager_phi_sum {X ι : Type*} [Fintype X] (π : Simplex X)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, ∀ x, 0 ≤ f i x) :
    ∑ i ∈ s, (∑ x : X, π x * (f i x) ^ (1 / (1 + ρ))) ^ (1 + ρ) ≤
      (∑ x : X, π x * (∑ i ∈ s, f i x) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (π.nonneg x) (Real.rpow_nonneg (by simp) _)) _
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hft : ∀ i ∈ t, ∀ x, 0 ≤ f i x := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa : ∀ x, 0 ≤ f a x := hf a (Finset.mem_insert_self a t)
    have hst : ∀ x, 0 ≤ ∑ i ∈ t, f i x := fun x => Finset.sum_nonneg fun i hi => hft i hi x
    have h1 := add_le_add (le_refl ((∑ x : X, π x * (f a x) ^ (1 / (1 + ρ))) ^ (1 + ρ))) (ih hft)
    have h2 := gallager_phi_add π hρ hfa hst
    simp_rw [Finset.sum_insert ha]
    exact h1.trans h2

end DataProcessing

/-- Data processing for `gallagerZ`: output post-processing cannot decrease `Z_W(ρ)`. -/
theorem gallagerZ_data_processing {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]
    (W : DMC X Y) (T : DMC Y Z) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gallagerZ W ρ ≤ gallagerZ (W.comp T) ρ := by
  apply le_gallagerZ (W.comp T) ρ
  intro π
  refine (gallagerZ_le W ρ π).trans ?_
  unfold gallagerObj
  have hstep : ∀ z : Z,
      ∑ y : Y, T.prob y z * (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) ≤
      (∑ x : X, π x * ((W.comp T).prob x z) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
    intro z
    have hrewrite : ∀ y : Y,
        T.prob y z * (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) =
        (∑ x : X, π x * (T.prob y z * W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) :=
      fun y => (gallager_phi_smul π hρ (T.nonneg y z) (fun x => W.nonneg x y)).symm
    simp_rw [hrewrite]
    have hsum := gallager_phi_sum π hρ Finset.univ (fun y x => T.prob y z * W.prob x y)
      (fun y _ x => mul_nonneg (T.nonneg y z) (W.nonneg x y))
    have hcomm : ∀ x : X, (∑ y : Y, T.prob y z * W.prob x y) = (W.comp T).prob x z := by
      intro x
      dsimp only [DMC.comp]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    simp_rw [hcomm] at hsum
    exact hsum
  calc ∑ y : Y, (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ)
      = ∑ y : Y, (∑ z : Z, T.prob y z) *
          (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
        simp_rw [T.row_sum, one_mul]
    _ = ∑ z : Z, ∑ y : Y, T.prob y z *
          (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ ≤ ∑ z : Z, (∑ x : X, π x * ((W.comp T).prob x z) ^ (1 / (1 + ρ))) ^ (1 + ρ) :=
        Finset.sum_le_sum fun z _ => hstep z

/-- Data processing for `gallagerG`: output post-processing cannot increase `G_W(ρ)`. -/
theorem gallagerG_data_processing {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]
    (W : DMC X Y) (T : DMC Y Z) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gallagerG (W.comp T) ρ ≤ gallagerG W ρ := by
  unfold gallagerG
  have hlog := Real.log_le_log (gallagerZ_pos W hρ) (gallagerZ_data_processing W T hρ)
  linarith

theorem gallagerG_smooth_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gallagerG (W.smooth A hA) ρ ≤ gallagerG W ρ := by
  rw [W.smooth_eq_comp A hA]
  exact gallagerG_data_processing W (DMC.smoothKernel Y A hA) hρ

theorem gallagerG_smooth_mono {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {A₁ A₂ ρ : ℝ} (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (hle : A₁ ≤ A₂) (hρ : 0 ≤ ρ) :
    gallagerG (W.smooth A₁ h1) ρ ≤ gallagerG (W.smooth A₂ h2) ρ := by
  obtain ⟨T, hT⟩ := W.smooth_le_comp h1 h2 hle
  rw [hT]
  exact gallagerG_data_processing (W.smooth A₂ h2) T hρ

/-! #### Smoothing Convergence `G_{W^A}(ρ) → G_W(ρ)` as `A → ∞` -/

private lemma rpow_add_le_add_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp [Real.zero_rpow hα0.ne']
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · simp [Real.zero_rpow hα0.ne']
    · have hab : 0 < a + b := add_pos hapos hbpos
      have h1 : a / (a + b) ≤ (a / (a + b)) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hapos hab)
          ((div_le_one hab).mpr (by linarith)) hα1
      have h2 : b / (a + b) ≤ (b / (a + b)) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hbpos hab)
          ((div_le_one hab).mpr (by linarith)) hα1
      rw [Real.div_rpow ha hab.le] at h1
      rw [Real.div_rpow hb hab.le] at h2
      have hsum : 1 ≤ (a ^ α + b ^ α) / (a + b) ^ α := by
        have h12 : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
        rw [add_div]
        linarith
      exact (one_le_div (Real.rpow_pos_of_pos hab α)).mp hsum

private lemma rpow_add_sub_le_lipschitz {u ε ρ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ) :
    (u + ε) ^ (1 + ρ) - u ^ (1 + ρ) ≤ (1 + ρ) * (2 : ℝ) ^ ρ * ε := by
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · simp
  · have hlt : u < u + ε := by linarith
    have hcont : ContinuousOn (fun t : ℝ => t ^ (1 + ρ)) (Set.Icc u (u + ε)) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ 1 + ρ)).continuousOn
    have hderiv : ∀ c ∈ Set.Ioo u (u + ε),
        HasDerivAt (fun t : ℝ => t ^ (1 + ρ)) ((1 + ρ) * c ^ ρ) c := by
      intro c hc
      have hc_pos : 0 < c := lt_of_le_of_lt hu0 hc.1
      have hd := Real.hasDerivAt_rpow_const (x := c) (p := 1 + ρ) (Or.inl hc_pos.ne')
      simpa [add_sub_cancel_left] using hd
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 + ρ))
      (fun c => (1 + ρ) * c ^ ρ) hlt hcont hderiv
    have hEq : (u + ε) ^ (1 + ρ) - u ^ (1 + ρ) = (1 + ρ) * c ^ ρ * ε := by
      have hden : u + ε - u = ε := by ring
      rw [hden, eq_div_iff hεpos.ne'] at hslope
      linarith
    rw [hEq]
    have hc0 : 0 ≤ c := le_trans hu0 hc.1.le
    have hc2 : c ≤ 2 := by linarith [hc.2]
    have hcr : c ^ ρ ≤ (2 : ℝ) ^ ρ := Real.rpow_le_rpow hc0 hc2 hρ
    have h1 : (1 + ρ) * c ^ ρ ≤ (1 + ρ) * (2 : ℝ) ^ ρ :=
      mul_le_mul_of_nonneg_left hcr (by linarith)
    exact mul_le_mul_of_nonneg_right h1 hεpos.le

/-- Explicit quantitative upper bound for `Z_{W^A}(ρ)` relative to `Z_W(ρ)`. -/
theorem gallagerZ_smooth_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) :
    gallagerZ (W.smooth A hA) ρ ≤
      gallagerZ W ρ + (Fintype.card Y : ℝ) * ((1 + ρ) * (2 : ℝ) ^ ρ) *
        (Real.exp (-A) / (Fintype.card Y : ℝ)) ^ (1 / (1 + ρ)) := by
  have hp : 0 < 1 + ρ := by linarith
  have hα0 : 0 < 1 / (1 + ρ) := div_pos one_pos hp
  have hα1 : 1 / (1 + ρ) ≤ 1 := div_le_one_of_le₀ (by linarith) hp.le
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYge1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos (α := Y)
  let δ : ℝ := Real.exp (-A) / (Fintype.card Y : ℝ)
  have hδ0 : 0 ≤ δ := div_nonneg (Real.exp_pos _).le hYpos.le
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    have hexp : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (div_le_one hYpos).mpr (hexp.trans hYge1)
  have hδα0 : 0 ≤ δ ^ (1 / (1 + ρ)) := Real.rpow_nonneg hδ0 _
  have hδα1 : δ ^ (1 / (1 + ρ)) ≤ 1 := Real.rpow_le_one hδ0 hδ1 hα0.le
  let err : ℝ := (Fintype.card Y : ℝ) * ((1 + ρ) * (2 : ℝ) ^ ρ) * δ ^ (1 / (1 + ρ))
  suffices h : gallagerZ (W.smooth A hA) ρ - err ≤ gallagerZ W ρ by linarith
  apply le_gallagerZ W ρ
  intro π
  suffices hobj : gallagerObj (W.smooth A hA) ρ π ≤ gallagerObj W ρ π + err by
    linarith [gallagerZ_le (W.smooth A hA) ρ π]
  unfold gallagerObj
  have hterm : ∀ y : Y,
      (∑ x : X, π x * ((W.smooth A hA).prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) ≤
      (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) +
        ((1 + ρ) * (2 : ℝ) ^ ρ) * δ ^ (1 / (1 + ρ)) := by
    intro y
    let u : ℝ := ∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))
    have hu0 : 0 ≤ u := Finset.sum_nonneg fun x _ =>
      mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x y) _)
    have hu1 : u ≤ 1 := by
      calc u ≤ ∑ x : X, π x * 1 := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_one (W.nonneg x y) (W.prob_le_one x y) hα0.le) (π.nonneg x)
        _ = 1 := by simp [π.sum_eq_one]
    have hinner_le : ∑ x : X, π x * ((W.smooth A hA).prob x y) ^ (1 / (1 + ρ)) ≤
        u + δ ^ (1 / (1 + ρ)) := by
      have hpt : ∀ x : X, ((W.smooth A hA).prob x y) ^ (1 / (1 + ρ)) ≤
          (W.prob x y) ^ (1 / (1 + ρ)) + δ ^ (1 / (1 + ρ)) := by
        intro x
        have hsm_le : (W.smooth A hA).prob x y ≤ W.prob x y + δ := by
          dsimp only [DMC.smooth, δ]
          have h1 : (1 - Real.exp (-A)) * W.prob x y ≤ W.prob x y := by
            have := mul_nonneg (Real.exp_pos (-A)).le (W.nonneg x y)
            linarith
          linarith
        exact (Real.rpow_le_rpow ((W.smooth A hA).nonneg x y) hsm_le hα0.le).trans
          (rpow_add_le_add_rpow (W.nonneg x y) hδ0 hα0 hα1)
      calc ∑ x : X, π x * ((W.smooth A hA).prob x y) ^ (1 / (1 + ρ))
          ≤ ∑ x : X, π x * ((W.prob x y) ^ (1 / (1 + ρ)) + δ ^ (1 / (1 + ρ))) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (π.nonneg x)
        _ = u + δ ^ (1 / (1 + ρ)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, π.sum_eq_one, one_mul]
            rfl
    have hnn_sm : 0 ≤ ∑ x : X, π x * ((W.smooth A hA).prob x y) ^ (1 / (1 + ρ)) :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (π.nonneg x) (Real.rpow_nonneg ((W.smooth A hA).nonneg x y) _)
    have hpow := Real.rpow_le_rpow hnn_sm hinner_le hp.le
    have hlip := rpow_add_sub_le_lipschitz hu0 hu1 hδα0 hδα1 hρ
    linarith
  calc ∑ y : Y, (∑ x : X, π x * ((W.smooth A hA).prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ)
      ≤ ∑ y : Y, ((∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) +
          ((1 + ρ) * (2 : ℝ) ^ ρ) * δ ^ (1 / (1 + ρ))) := Finset.sum_le_sum fun y _ => hterm y
    _ = (∑ y : Y, (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ)) + err := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [err]
        ring

/-- Smoothing convergence of `G_{W^A}(ρ)` to `G_W(ρ)` as `A → ∞` for fixed `ρ ≥ 0`. -/
theorem gallagerG_smooth_tendsto {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun A : ℝ => if hA : 0 ≤ A then gallagerG (W.smooth A hA) ρ else 0)
      atTop (nhds (gallagerG W ρ)) := by
  have hp : 0 < 1 + ρ := by linarith
  have hα : 0 < 1 / (1 + ρ) := div_pos one_pos hp
  have hZ_tendsto : Tendsto (fun A : ℝ => if hA : 0 ≤ A then gallagerZ (W.smooth A hA) ρ else 0)
      atTop (nhds (gallagerZ W ρ)) := by
    let C : ℝ := (Fintype.card Y : ℝ) * ((1 + ρ) * (2 : ℝ) ^ ρ)
    have herr_tendsto : Tendsto (fun A : ℝ =>
        gallagerZ W ρ + C * (Real.exp (-A) / (Fintype.card Y : ℝ)) ^ (1 / (1 + ρ)))
        atTop (nhds (gallagerZ W ρ)) := by
      have hexp : Tendsto (fun A : ℝ => Real.exp (-A)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hdiv : Tendsto (fun A : ℝ => Real.exp (-A) / (Fintype.card Y : ℝ)) atTop (nhds 0) := by
        simpa using hexp.div_const (Fintype.card Y : ℝ)
      have hrpow : Tendsto (fun A : ℝ => (Real.exp (-A) / (Fintype.card Y : ℝ)) ^ (1 / (1 + ρ)))
          atTop (nhds 0) := by
        have hcont := (Real.continuous_rpow_const hα.le).continuousAt.tendsto (x := (0 : ℝ))
        rw [Real.zero_rpow hα.ne'] at hcont
        exact hcont.comp hdiv
      have hmul : Tendsto (fun A : ℝ => C * (Real.exp (-A) / (Fintype.card Y : ℝ)) ^ (1 / (1 + ρ)))
          atTop (nhds 0) := by
        simpa using hrpow.const_mul C
      simpa using tendsto_const_nhds.add hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tendsto ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
      simp only [hA, ↓reduceDIte]
      rw [W.smooth_eq_comp A hA]
      exact gallagerZ_data_processing W (DMC.smoothKernel Y A hA) hρ
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
      simp only [hA, ↓reduceDIte]
      exact gallagerZ_smooth_le W hA hρ
  have hcont_g : ContinuousAt (fun z : ℝ => -Real.log z) (gallagerZ W ρ) :=
    (Real.continuousAt_log (gallagerZ_pos W hρ).ne').neg
  have hcomp := hcont_g.tendsto.comp hZ_tendsto
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
  simp [gallagerG, hA]

/-- Smoothing convergence using `max A 0` (convenient variant without dependent `dite`). -/
theorem gallagerG_smooth_tendsto_max {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun A : ℝ => gallagerG (W.smooth (max A 0) (le_max_right A 0)) ρ)
      atTop (nhds (gallagerG W ρ)) := by
  refine (gallagerG_smooth_tendsto W hρ).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
  simp only [hA, ↓reduceDIte]
  have hW : W.smooth A hA = W.smooth (max A 0) (le_max_right A 0) := by
    apply DMC.dmc_ext
    intro x y
    simp [DMC.smooth, max_eq_left hA]
  rw [hW]

/-! ### 5. Sphere-Packing Exponent `E_sp(W, R)` -/

/-- Sphere-packing exponent in `ENNReal`: `E_sp(W, R) = sup_{ρ ≥ 0} (G_W(ρ) - ρ R)`. -/
noncomputable def spherePackingExp {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) : ENNReal :=
  ⨆ (ρ : ℝ) (_ : 0 ≤ ρ), ENNReal.ofReal (gallagerG W ρ - ρ * R)

/-- Real-valued sphere-packing exponent `(spherePackingExp W R).toReal`. -/
noncomputable def spherePackingReal {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) : ℝ :=
  (spherePackingExp W R).toReal

lemma le_spherePackingExp {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ENNReal.ofReal (gallagerG W ρ - ρ * R) ≤ spherePackingExp W R :=
  le_iSup₂_of_le ρ hρ le_rfl

/-- Below the critical rate (`R < R₀`), `E_sp(W, R) = ⊤`. -/
theorem spherePackingExp_eq_top_of_lt_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : R < R0 W) :
    spherePackingExp W R = ⊤ := by
  by_contra hne
  let B : ℝ := (spherePackingExp W R).toReal + 1
  have hgap : 0 < R0 W - R := sub_pos.mpr hR
  let ρ : ℝ := max 0 ((B - R0 W + Real.log (W.activeOutputs.card : ℝ)) / (R0 W - R))
  have hρ0 : 0 ≤ ρ := le_max_left _ _
  have hρ_ge : (B - R0 W + Real.log (W.activeOutputs.card : ℝ)) / (R0 W - R) ≤ ρ := le_max_right _ _
  have hmul : B - R0 W + Real.log (W.activeOutputs.card : ℝ) ≤ ρ * (R0 W - R) :=
    (div_le_iff₀ hgap).mp hρ_ge
  have hb := (gallagerG_bounds W hρ0).1
  have hB_le : B ≤ gallagerG W ρ - ρ * R := by linarith
  have hle : ENNReal.ofReal B ≤ spherePackingExp W R :=
    (ENNReal.ofReal_le_ofReal hB_le).trans (le_spherePackingExp W R hρ0)
  rw [← ENNReal.ofReal_toReal hne] at hle
  have hB_pos : 0 ≤ B := by linarith [ENNReal.toReal_nonneg (a := spherePackingExp W R)]
  have hleR := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  linarith

/-- At or above the critical rate (`R₀ ≤ R`), `E_sp(W, R) ≤ R₀ + L < ⊤`. -/
lemma spherePackingExp_le_ofReal_of_ge_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : R0 W ≤ R) :
    spherePackingExp W R ≤ ENNReal.ofReal (R0 W + W.L) := by
  refine iSup₂_le fun ρ hρ => ENNReal.ofReal_le_ofReal ?_
  have hb := (gallagerG_bounds W hρ).2
  have hmul : 0 ≤ ρ * (R - R0 W) := mul_nonneg hρ (sub_nonneg.mpr hR)
  linarith

theorem spherePackingExp_ne_top_of_ge_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : R0 W ≤ R) :
    spherePackingExp W R ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (spherePackingExp_le_ofReal_of_ge_R0 W hR)

theorem spherePackingExp_ne_top_of_gt_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : R0 W < R) :
    spherePackingExp W R ≠ ⊤ :=
  spherePackingExp_ne_top_of_ge_R0 W hR.le

theorem spherePackingExp_eq_ofReal_of_ge_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : R0 W ≤ R) :
    spherePackingExp W R = ENNReal.ofReal (spherePackingReal W R) :=
  (ENNReal.ofReal_toReal (spherePackingExp_ne_top_of_ge_R0 W hR)).symm

theorem spherePackingExp_eq_ofReal_of_gt_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : R0 W < R) :
    spherePackingExp W R = ENNReal.ofReal (spherePackingReal W R) :=
  spherePackingExp_eq_ofReal_of_ge_R0 W hR.le

lemma spherePackingReal_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) : 0 ≤ spherePackingReal W R :=
  ENNReal.toReal_nonneg

lemma spherePackingReal_le_of_ge_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R : ℝ} (hR : R0 W ≤ R) :
    spherePackingReal W R ≤ R0 W + W.L := by
  have h := spherePackingExp_le_ofReal_of_ge_R0 W hR
  rw [spherePackingExp_eq_ofReal_of_ge_R0 W hR] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (R0_nonneg W) W.L_nonneg)).mp h

lemma le_spherePackingReal {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {R ρ : ℝ} (hR : R0 W ≤ R) (hρ : 0 ≤ ρ) :
    gallagerG W ρ - ρ * R ≤ spherePackingReal W R := by
  by_cases hneg : gallagerG W ρ - ρ * R ≤ 0
  · exact hneg.trans (spherePackingReal_nonneg W R)
  · have hle := le_spherePackingExp W R hρ
    rw [spherePackingExp_eq_ofReal_of_ge_R0 W hR] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (spherePackingReal_nonneg W R)).mp hle

/-- Data processing for `spherePackingExp`. -/
theorem spherePackingExp_data_processing {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]
    (W : DMC X Y) (T : DMC Y Z) (R : ℝ) :
    spherePackingExp (W.comp T) R ≤ spherePackingExp W R := by
  refine iSup₂_le fun ρ hρ => ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans (le_spherePackingExp W R hρ)
  linarith [gallagerG_data_processing W T hρ]

theorem spherePackingExp_smooth_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) (R : ℝ) :
    spherePackingExp (W.smooth A hA) R ≤ spherePackingExp W R := by
  rw [W.smooth_eq_comp A hA]
  exact spherePackingExp_data_processing W (DMC.smoothKernel Y A hA) R

theorem spherePackingExp_smooth_mono {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {A₁ A₂ : ℝ} (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (hle : A₁ ≤ A₂) (R : ℝ) :
    spherePackingExp (W.smooth A₁ h1) R ≤ spherePackingExp (W.smooth A₂ h2) R := by
  obtain ⟨T, hT⟩ := W.smooth_le_comp h1 h2 hle
  rw [hT]
  exact spherePackingExp_data_processing (W.smooth A₂ h2) T R

/-- `spherePackingExp W` is antitone on all of `ℝ`. -/
theorem spherePackingExp_antitone {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) : Antitone (spherePackingExp W) := by
  intro R₁ R₂ hle
  refine iSup₂_le fun ρ hρ => ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans (le_spherePackingExp W R₁ hρ)
  have hmul : ρ * R₁ ≤ ρ * R₂ := mul_le_mul_of_nonneg_left hle hρ
  linarith

/-- `spherePackingReal W` is antitone on `[R₀(W), ∞)`. -/
theorem spherePackingReal_antitone {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : AntitoneOn (spherePackingReal W) (Set.Ici (R0 W)) := by
  intro R₁ hR₁ R₂ _ hle
  exact ENNReal.toReal_mono (spherePackingExp_ne_top_of_ge_R0 W hR₁)
    (spherePackingExp_antitone W hle)

/-- `spherePackingReal W` is locally Lipschitz, hence continuous on `(R₀(W), ∞)`. -/
theorem spherePackingReal_continuousOn_Ioi {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : ContinuousOn (spherePackingReal W) (Set.Ioi (R0 W)) := by
  intro R₀ hR₀
  have hR₀_gt : R0 W < R₀ := hR₀
  let R₁ : ℝ := (R0 W + R₀) / 2
  have hR₁_gt : R0 W < R₁ := by dsimp only [R₁]; linarith
  have hR₁_lt : R₁ < R₀ := by dsimp only [R₁]; linarith
  have hgap : 0 < R₁ - R0 W := sub_pos.mpr hR₁_gt
  let M : ℝ := (R0 W + W.L) / (R₁ - R0 W)
  have hM0 : 0 ≤ M := div_nonneg (add_nonneg (R0_nonneg W) W.L_nonneg) hgap.le
  have hclip : ∀ R : ℝ, R₁ ≤ R →
      spherePackingExp W R =
        ⨆ (ρ : ℝ) (_ : ρ ∈ Set.Icc (0 : ℝ) M), ENNReal.ofReal (gallagerG W ρ - ρ * R) := by
    intro R hR
    apply le_antisymm
    · refine iSup₂_le fun ρ hρ => ?_
      by_cases hleM : ρ ≤ M
      · exact le_iSup₂_of_le ρ ⟨hρ, hleM⟩ le_rfl
      · push Not at hleM
        have hb := (gallagerG_bounds W hρ).2
        have hmul1 : ρ * (R₁ - R0 W) > M * (R₁ - R0 W) :=
          mul_lt_mul_of_pos_right hleM hgap
        have hMmul : M * (R₁ - R0 W) = R0 W + W.L := div_mul_cancel₀ _ hgap.ne'
        have hmul2 : ρ * R₁ ≤ ρ * R := mul_le_mul_of_nonneg_left hR hρ
        have hneg : gallagerG W ρ - ρ * R ≤ 0 := by linarith
        rw [ENNReal.ofReal_of_nonpos hneg]
        exact zero_le
    · exact iSup₂_le fun ρ hρ => le_spherePackingExp W R hρ.1
  have hlip : ∀ R R' : ℝ, R₁ ≤ R → R₁ ≤ R' →
      |spherePackingReal W R - spherePackingReal W R'| ≤ M * |R - R'| := by
    have hside : ∀ R R' : ℝ, R₁ ≤ R → R₁ ≤ R' →
        spherePackingReal W R ≤ spherePackingReal W R' + M * |R - R'| := by
      intro R R' hR hR'
      have hgeR : R0 W ≤ R := le_trans hR₁_gt.le hR
      have hgeR' : R0 W ≤ R' := le_trans hR₁_gt.le hR'
      have hleE : spherePackingExp W R ≤
          spherePackingExp W R' + ENNReal.ofReal (M * |R - R'|) := by
        rw [hclip R hR]
        refine iSup₂_le fun ρ hρ => ?_
        have hdiff : gallagerG W ρ - ρ * R ≤ (gallagerG W ρ - ρ * R') + M * |R - R'| := by
          have h1 : R' - R ≤ |R - R'| := by
            have := neg_le_abs (R - R')
            linarith
          have h2 : ρ * (R' - R) ≤ ρ * |R - R'| := mul_le_mul_of_nonneg_left h1 hρ.1
          have h3 : ρ * |R - R'| ≤ M * |R - R'| := mul_le_mul_of_nonneg_right hρ.2 (abs_nonneg _)
          linarith
        calc ENNReal.ofReal (gallagerG W ρ - ρ * R)
            ≤ ENNReal.ofReal ((gallagerG W ρ - ρ * R') + M * |R - R'|) :=
              ENNReal.ofReal_le_ofReal hdiff
          _ ≤ ENNReal.ofReal (gallagerG W ρ - ρ * R') + ENNReal.ofReal (M * |R - R'|) :=
              ENNReal.ofReal_add_le
          _ ≤ spherePackingExp W R' + ENNReal.ofReal (M * |R - R'|) :=
              add_le_add (le_spherePackingExp W R' hρ.1) le_rfl
      rw [spherePackingExp_eq_ofReal_of_ge_R0 W hgeR,
        spherePackingExp_eq_ofReal_of_ge_R0 W hgeR',
        ← ENNReal.ofReal_add (spherePackingReal_nonneg W R') (mul_nonneg hM0 (abs_nonneg _))] at hleE
      exact (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (spherePackingReal_nonneg W R') (mul_nonneg hM0 (abs_nonneg _)))).mp hleE
    intro R R' hR hR'
    rw [abs_le]
    have h1 := hside R R' hR hR'
    have h2 := hside R' R hR' hR
    rw [abs_sub_comm] at h2
    constructor <;> linarith
  have hcontAt : ContinuousAt (spherePackingReal W) R₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let δ : ℝ := min (R₀ - R₁) (ε / (M + 1))
    have hδ : 0 < δ := lt_min (sub_pos.mpr hR₁_lt) (div_pos hε (by linarith))
    refine ⟨δ, hδ, fun R hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hR_ge : R₁ ≤ R := by
      have h1 : |R - R₀| < R₀ - R₁ := lt_of_lt_of_le hdist (min_le_left _ _)
      linarith [(abs_lt.mp h1).1]
    have hbd := hlip R R₀ hR_ge hR₁_lt.le
    have hdist2 : |R - R₀| < ε / (M + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hmul : M * |R - R₀| ≤ (M + 1) * |R - R₀| := by
      have := abs_nonneg (R - R₀)
      nlinarith
    have hmul2 : (M + 1) * |R - R₀| < ε := by
      have hM1 : 0 < M + 1 := by linarith
      exact (lt_div_iff₀' hM1).mp hdist2
    linarith
  exact hcontAt.continuousWithinAt

theorem spherePackingExp_continuousOn_Ioi {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : ContinuousOn (spherePackingExp W) (Set.Ioi (R0 W)) := by
  have h := ENNReal.continuous_ofReal.comp_continuousOn (spherePackingReal_continuousOn_Ioi W)
  refine h.congr fun R hR => ?_
  exact spherePackingExp_eq_ofReal_of_gt_R0 W hR

/-- Right-continuity of `spherePackingExp W` at `R₀(W)`. -/
theorem spherePackingExp_tendsto_right_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    Tendsto (fun R : ℝ => spherePackingExp W R)
      (nhdsWithin (R0 W) (Set.Ioi (R0 W))) (nhds (spherePackingExp W (R0 W))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    rw [spherePackingExp, lt_iSup_iff] at ha
    obtain ⟨ρ, hρ_lt⟩ := ha
    rw [lt_iSup_iff] at hρ_lt
    obtain ⟨hρ, ha_lt⟩ := hρ_lt
    let g : ℝ → ENNReal := fun R => ENNReal.ofReal (gallagerG W ρ - ρ * R)
    have hg_cont : Continuous g :=
      ENNReal.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_id))
    have hnhds : { R : ℝ | a < g R } ∈ nhds (R0 W) :=
      (isOpen_lt continuous_const hg_cont).mem_nhds ha_lt
    have hwithin : { R : ℝ | a < g R } ∈ nhdsWithin (R0 W) (Set.Ioi (R0 W)) :=
      nhdsWithin_le_nhds hnhds
    filter_upwards [hwithin] with R hR
    exact lt_of_lt_of_le hR (le_spherePackingExp W R hρ)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with R hR
    exact lt_of_le_of_lt (spherePackingExp_antitone W (le_of_lt hR)) hb

/-- Right-continuity of `spherePackingReal W` at `R₀(W)`. -/
theorem spherePackingReal_tendsto_right_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    Tendsto (fun R : ℝ => spherePackingReal W R)
      (nhdsWithin (R0 W) (Set.Ioi (R0 W))) (nhds (spherePackingReal W (R0 W))) :=
  (ENNReal.continuousAt_toReal (spherePackingExp_ne_top_of_ge_R0 W le_rfl)).tendsto.comp
    (spherePackingExp_tendsto_right_R0 W)

/-- Trimming all-zero output columns preserves `gallagerObj`, `gallagerZ`, `gallagerG`, and
    `spherePackingExp` for all `ρ ≥ 0` and `R : ℝ`. -/
lemma gallagerObj_trimZeroCols {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) (π : Simplex X) :
    gallagerObj W.trimZeroCols ρ π = gallagerObj W ρ π := by
  have hp : 0 < 1 + ρ := by linarith
  have hα : 0 < 1 / (1 + ρ) := div_pos one_pos hp
  unfold gallagerObj DMC.trimZeroCols
  dsimp only
  rw [Finset.sum_coe_sort W.activeOutputs
    (fun y => (∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ))) ^ (1 + ρ))]
  apply Finset.sum_subset (Finset.subset_univ W.activeOutputs)
  intro y _ hy
  rw [W.mem_activeOutputs_iff] at hy
  push Not at hy
  have hsum0 : ∑ x : X, π x * (W.prob x y) ^ (1 / (1 + ρ)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : W.prob x y = 0 := le_antisymm (hy x) (W.nonneg x y)
    rw [h0, Real.zero_rpow hα.ne', mul_zero]
  rw [hsum0, Real.zero_rpow hp.ne']

lemma gallagerZ_trimZeroCols {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gallagerZ W.trimZeroCols ρ = gallagerZ W ρ := by
  unfold gallagerZ
  congr 1
  ext s
  simp only [Set.mem_range]
  constructor <;> rintro ⟨π, rfl⟩
  · exact ⟨π, (gallagerObj_trimZeroCols W hρ π).symm⟩
  · exact ⟨π, gallagerObj_trimZeroCols W hρ π⟩

lemma gallagerG_trimZeroCols {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    gallagerG W.trimZeroCols ρ = gallagerG W ρ := by
  simp [gallagerG, gallagerZ_trimZeroCols W hρ]

lemma spherePackingExp_trimZeroCols {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) :
    spherePackingExp W.trimZeroCols R = spherePackingExp W R := by
  unfold spherePackingExp
  refine iSup_congr fun ρ => iSup_congr fun hρ => ?_
  rw [gallagerG_trimZeroCols W hρ]

lemma spherePackingReal_trimZeroCols {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) :
    spherePackingReal W.trimZeroCols R = spherePackingReal W R := by
  simp [spherePackingReal, spherePackingExp_trimZeroCols]

end FeedbackDMC
