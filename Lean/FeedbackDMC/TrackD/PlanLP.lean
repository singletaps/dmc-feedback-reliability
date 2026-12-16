module

public import FeedbackDMC.TrackD.PackingDJ

/-!
# Finite Rational Linear Program `DQ` for Critical-Point Allocation (`DQ` §1–4 & `DV` §1)

Formalizes the exact finite rational linear feasibility program `DQ` with zero quantifier weakening:
1. Rational probability simplex `SimplexQ`, extra columns `ZCols W = univ \ activeOptimalOutputs W`,
   and the exact `DQ` §2 parameter bundle `DQParams W e` (including Catch #2's nonempty finite
   rational grid strictly positive on `Y_*` and homogeneous linear rational cost approximations).
2. Finite planning tree `DQNode P` (paths of length `≤ H` with branching stopping at `J` jumps),
   `DQInternalNode P`, `DQHorizonLeaf P`, and explicit finite LP index types `DQVarIdx P`,
   `DQIneqIdx P`, `DQEqIdx P`.
3. Exact finite rational LP matrices (`dqIneqMat`, `dqIneqRhs`, `dqEqMat`, `dqEqRhs`), feasibility
   predicates `DQFeasible_rat` and `DQFeasible_real`, and the exact `ℚ ↔ ℝ` bridge
   `DQFeasible_rat_iff_real` via `FeedbackDMC.RatLP.rat_iff_real_feasible_mixed` (Catch #1).
4. Structured solution representation `DQSolution P K b` over any linearly ordered field `K`,
   proved equivalent to `DQFeasible_rat` (for `K = ℚ`) and `DQFeasible_real` (for `K = ℝ`).
5. Exact target grid `targetGrid P`, trivial feasibility at `b = 0` (`DQFeasible_rat_zero`,
   Catch #3), and `P_e P := sSup { (b : ℝ) | b ∈ targetGrid P ∧ DQFeasible_rat P b }` (coinciding
   with the finite rational maximum `P_eQ P`).
6. Upper bound `P_e_le_max_B_Bstar` (`DQ` (6)): `P_e P ≤ max B_- (B_* + 4 * ν)`.
7. Non-vacuity `exists_DQParams` (Catch #2): explicit construction of a valid `DQParams W e` for
   every DMC with `2 ≤ disjointSupportCount W < kappa W`, every rational `0 < e < 1/100`, and
   any constant-multiple converse parameter `(S₀, hDM)`.
-/

@[expose] public section

namespace FeedbackDMC.TrackD

open Finset BigOperators

/-! ### 1. Rational Simplices, Non-Core Columns `Z`, and `DQ` Parameters -/

/-- Rational probability simplex on a finite type `α`. -/
structure SimplexQ (α : Type*) [Fintype α] where
  val : α → ℚ
  nonneg : ∀ a, 0 ≤ val a
  sum_eq_one : ∑ a, val a = 1

namespace SimplexQ

variable {α : Type*} [Fintype α]

instance : CoeFun (SimplexQ α) (fun _ => α → ℚ) := ⟨SimplexQ.val⟩

@[ext]
lemma ext {p q : SimplexQ α} (h : ∀ a, p a = q a) : p = q := by
  cases p; cases q; simp only [mk.injEq]; funext a; exact h a

/-- Real `Simplex` obtained by casting each rational coordinate to `ℝ`. -/
noncomputable def toSimplex (p : SimplexQ α) : Simplex α :=
  Simplex.ofRat p.val p.nonneg p.sum_eq_one

@[simp]
lemma toSimplex_apply (p : SimplexQ α) (a : α) : p.toSimplex a = (p a : ℝ) := rfl

end SimplexQ

/-- Non-core output columns `Z = Y \ Y_*`. -/
noncomputable def ZCols {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : Finset Y := by
  classical
  exact Finset.univ \ activeOptimalOutputs W

lemma mem_ZCols_iff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (y : Y) :
    y ∈ ZCols W ↔ y ∉ activeOptimalOutputs W := by
  classical
  simp [ZCols]

/-- Complete rational/integer discretization parameter bundle satisfying `DQ` §2. -/
structure DQParams {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (e : ℚ) where
  he_pos : 0 < e
  he_small : e < 1 / 100
  C_int : ℕ
  hC_int : (10 : ℝ) + (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) + W.L + R0 W < (C_int : ℝ)
  B_minus : ℚ
  hB_nonneg : 0 ≤ B_minus
  hB_le : (B_minus : ℝ) ≤ spherePackingReal W (R0 W)
  hB_approx : spherePackingReal W (R0 W) ≤ (B_minus : ℝ) + (e : ℝ)
  S_int : ℕ
  hS_ge : 3 ≤ S_int
  /-- Constant-multiple converse (`DM`) threshold for tolerance `e`. -/
  hS_DM : ∃ N₀ : ℕ, ∀ j ≥ N₀, ∀ M : ℕ,
    ((S_int - 1 : ℕ) : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
    Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M
  /-- Rational `U⁰ ∈ Π` with strict slack `δ₀ ∈ (0, 1]` on all `Z` columns (`δ₀ = 1` if `Z = ∅`). -/
  U0 : SimplexQ X
  δ0 : ℚ
  hδ0_pos : 0 < δ0
  hδ0_le : δ0 ≤ 1
  hU0_Pi : U0.toSimplex ∈ optInputDists W
  hU0_slack : ∀ y ∈ ZCols W, kappaQ W * (∑ x : X, U0 x * suppMatQ W x y) ≤ 1 - δ0
  /-- Zero-error packing bounds `0 < a₀ ≤ α ≤ a₊ ≤ α + u` and reserve/slack parameters `ω, u`. -/
  a0 : ℚ
  ha0_pos : 0 < a0
  ha0_le : (a0 : ℝ) ≤ alphaPack W
  ω : ℚ
  hω_pos : 0 < ω
  hω_lt : ω < (e / (10 * (C_int : ℚ)) * δ0) * a0 / (100 * kappaQ W)
  u : ℚ
  hu_pos : 0 < u
  hu_lt1 : u < ω * a0 / 100
  hu_lt2 : (u : ℝ) < (1 - alphaPack W) / 10
  a_plus : ℚ
  ha_plus_ge : alphaPack W ≤ (a_plus : ℝ)
  ha_plus_le : (a_plus : ℝ) ≤ alphaPack W + (u : ℝ)
  /-- Jump cap `J`, segment count `H`, and cost quantum `ν` satisfying `DQ` (2). -/
  J : ℕ
  hJ_pos : 1 ≤ J
  hJ_decay : 2 * (S_int : ℚ) * (1 - (e / (10 * (C_int : ℚ)) * δ0)) ^ J ≤ a0 / 4
  H : ℕ
  hH_gt : J < H
  ν : ℚ
  hν_pos : 0 < ν
  hν_le : ν ≤ e / 10
  hDQ2_a : (C_int : ℚ) * ((J + 1 : ℕ) : ℚ) * (1 / (H : ℚ)) ≤ e
  hDQ2_b : (kappaQ W) ^ J * (S_int : ℚ) *
    (10 * (C_int : ℚ) * ν + ((C_int : ℚ) ^ 2) * (1 / (H : ℚ))) ≤ u * e ^ 2
  /-- Nonempty finite rational grid `𝒩 ⊂ 𝒬` strictly positive on `Y_*` with homogeneous linear
      rational cost approximations `d̂_Q(U) = ∑_x dHatCoeff q x * U x` (Catch #2). -/
  gridSize : ℕ
  hGrid_pos : 0 < gridSize
  gridQ : Fin gridSize → SimplexQ Y
  hGrid_QSet : ∀ q : Fin gridSize, (gridQ q).toSimplex ∈ optOutputDists W
  hGrid_pos_YStar : ∀ q : Fin gridSize, ∀ y ∈ activeOptimalOutputs W, 0 < gridQ q y
  hGrid_net : ∀ Q ∈ optOutputDists W, ∃ q : Fin gridSize,
    ∀ U ∈ coreBalancedInputs W, |divCost W U Q - divCost W U (gridQ q).toSimplex| ≤ (ν : ℝ)
  dHatCoeff : Fin gridSize → X → ℚ
  hdHat_approx : ∀ q : Fin gridSize, ∀ U ∈ coreBalancedInputs W,
    |(∑ x : X, (dHatCoeff q x : ℝ) * U x) - divCost W U (gridQ q).toSimplex| ≤ (ν : ℝ)

namespace DQParams

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] {W : DMC X Y} {e : ℚ}

/-- Mixing fraction `θ = e / (10 C)`. -/
def θ (P : DQParams W e) : ℚ := e / (10 * (P.C_int : ℚ))

/-- Effective slack `ℓ = θ * δ₀`. -/
def ell (P : DQParams W e) : ℚ := P.θ * P.δ0

/-- Per-jump contraction factor `λ = 1 - ℓ`. -/
def lam (P : DQParams W e) : ℚ := 1 - P.ell

/-- Segment length fraction `h = 1 / H`. -/
def h (P : DQParams W e) : ℚ := 1 / (P.H : ℚ)

lemma H_pos (P : DQParams W e) : 0 < P.H := lt_of_lt_of_le P.hJ_pos (le_of_lt P.hH_gt)

lemma h_pos (P : DQParams W e) : 0 < P.h :=
  div_pos one_pos (Nat.cast_pos.mpr P.H_pos)

lemma C_int_pos (P : DQParams W e) : 0 < P.C_int := by
  have h1 : (0 : ℝ) < (P.C_int : ℝ) := by
    have hL : 0 ≤ W.L := W.L_nonneg
    have hR : 0 ≤ R0 W := R0_nonneg W
    linarith [P.hC_int, Nat.cast_nonneg (α := ℝ) (Fintype.card X),
      Nat.cast_nonneg (α := ℝ) (Fintype.card Y)]
  exact Nat.cast_pos.mp h1

lemma a_plus_pos (P : DQParams W e) : 0 < P.a_plus := by
  have ha0R : (0 : ℝ) < (P.a0 : ℝ) := Rat.cast_pos.mpr P.ha0_pos
  have hapR : (0 : ℝ) < (P.a_plus : ℝ) := lt_of_lt_of_le ha0R (P.ha0_le.trans P.ha_plus_ge)
  exact_mod_cast hapR

lemma a_plus_lt_one (P : DQParams W e) : (P.a_plus : ℝ) < 1 := by
  have huR : (0 : ℝ) < (P.u : ℝ) := Rat.cast_pos.mpr P.hu_pos
  linarith [P.hu_lt2, P.ha_plus_le]

/-- Grid viewed as a nonempty `Finset (SimplexQ Y)`. -/
noncomputable def gridFinset (P : DQParams W e) : Finset (SimplexQ Y) := by
  classical
  exact Finset.univ.image P.gridQ

lemma gridFinset_nonempty (P : DQParams W e) : P.gridFinset.Nonempty := by
  classical
  exact ⟨P.gridQ ⟨0, P.hGrid_pos⟩, Finset.mem_image_of_mem P.gridQ (Finset.mem_univ _)⟩

/-- Maximum cost-level index `⌊C / ν⌋`. -/
def maxLevelIdx (P : DQParams W e) : ℕ := Nat.floor ((P.C_int : ℚ) / P.ν)

/-- Discrete per-segment cost level index `0, ..., ⌊C / ν⌋`. -/
abbrev LevelIdx (P : DQParams W e) := Fin (P.maxLevelIdx + 1)

/-- Rational value `v(k) = k * ν ∈ ℒ` of a cost level index. -/
def levelVal (P : DQParams W e) (v : P.LevelIdx) : ℚ := (v.1 : ℚ) * P.ν

/-- Reachable cumulative cost bin index at depth `j`: multiples of `h * ν` up to `j * maxLevelIdx`. -/
abbrev CostIdx (P : DQParams W e) (j : ℕ) := Fin (j * P.maxLevelIdx + 1)

/-- Rational cumulative cost `c(k) = k * h * ν` of a bin index at depth `j`. -/
def costVal (P : DQParams W e) {j : ℕ} (c : P.CostIdx j) : ℚ := (c.1 : ℚ) * P.h * P.ν

/-- `DQ` (3) exit test: batch `(j, c)` exits to the remainder code iff `c + (1 - j h) B_- ≥ b`. -/
def isExited (P : DQParams W e) (b : ℚ) (j : ℕ) (c : P.CostIdx j) : Bool :=
  decide (b ≤ P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus)

/-- Active-mass retention multiplier (`0` if exited by `DQ` (3), `1` if active). -/
def activeCoeff (P : DQParams W e) (b : ℚ) (j : ℕ) (c : P.CostIdx j) : ℚ :=
  if P.isExited b j c then 0 else 1

/-- Finite rational target grid `[0, C] ∩ e ℤ`. -/
def targetGrid (P : DQParams W e) : Finset ℚ :=
  (Finset.range (Nat.floor ((P.C_int : ℚ) / e) + 1)).image (fun k : ℕ => (k : ℚ) * e)

lemma zero_mem_targetGrid (P : DQParams W e) : (0 : ℚ) ∈ P.targetGrid := by
  unfold targetGrid
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩

end DQParams

/-! ### 2. Finite Planning Tree `DQNode` -/

/-- One planning-tree step: adversary grid choice `q` together with ordinary (`none`) or
    jump along `y ∈ Z` (`some y`). -/
abbrev DQEdge (gridSize : ℕ) (Z : Type*) := Fin gridSize × Option Z

/-- Total number of jump steps along a path `p`. -/
def pathJumps {gridSize : ℕ} {Z : Type*} {j : ℕ} (p : Fin j → DQEdge gridSize Z) : ℕ :=
  (Finset.univ.filter (fun s : Fin j => (p s).2.isSome)).card

/-- Validity predicate for a planning-tree path: length `≤ H` and every strict prefix has `< J` jumps. -/
def IsValidDQPath {gridSize : ℕ} {Z : Type*} (H J : ℕ) {j : ℕ}
    (p : Fin j → DQEdge gridSize Z) : Prop :=
  j ≤ H ∧ ∀ k : ℕ, k < j →
    (Finset.univ.filter (fun s : Fin j => s.1 < k ∧ (p s).2.isSome)).card < J

instance instDecidableIsValidDQPath {gridSize : ℕ} {Z : Type*} (H J : ℕ) {j : ℕ}
    (p : Fin j → DQEdge gridSize Z) : Decidable (IsValidDQPath H J p) := by
  unfold IsValidDQPath
  infer_instance

/-- Concrete node in the finite `DQ` planning tree. -/
def DQNode {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] {W : DMC X Y} {e : ℚ}
    (P : DQParams W e) :=
  { sp : (j : Fin (P.H + 1)) × (Fin j.1 → DQEdge P.gridSize { y : Y // y ∈ ZCols W }) //
    IsValidDQPath P.H P.J sp.2 }

namespace DQNode

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] {W : DMC X Y} {e : ℚ}

noncomputable instance instFintype (P : DQParams W e) : Fintype (DQNode P) := by
  classical
  unfold DQNode
  infer_instance

noncomputable instance instDecidableEq (P : DQParams W e) : DecidableEq (DQNode P) := by
  classical
  unfold DQNode
  infer_instance

/-- Depth `j ∈ {0, ..., H}` of a planning-tree node. -/
def depth {P : DQParams W e} (π : DQNode P) : ℕ := π.1.1.1

lemma depth_le_H {P : DQParams W e} (π : DQNode P) : π.depth ≤ P.H :=
  Nat.lt_succ_iff.mp π.1.1.2

/-- Jump count `l ∈ {0, ..., J}` of a planning-tree node. -/
def jumps {P : DQParams W e} (π : DQNode P) : ℕ := pathJumps π.1.2

lemma jumps_le_J {P : DQParams W e} (π : DQNode P) : π.jumps ≤ P.J := by
  rcases π with ⟨⟨⟨j, hj⟩, p⟩, hvalid⟩
  dsimp only [jumps, pathJumps]
  cases j with
  | zero => simp
  | succ k =>
    have hk : (Finset.univ.filter (fun s : Fin (k + 1) => s.1 < k ∧ (p s).2.isSome)).card < P.J :=
      hvalid.2 k (Nat.lt_succ_self k)
    have hsub : Finset.univ.filter (fun s : Fin (k + 1) => (p s).2.isSome) ⊆
        insert (Fin.last k) (Finset.univ.filter (fun s : Fin (k + 1) => s.1 < k ∧ (p s).2.isSome)) := by
      intro s hs
      have hsome : (p s).2.isSome := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_insert]
      by_cases hlast : s = Fin.last k
      · exact Or.inl hlast
      · right
        have hlt : s.1 < k := by
          have := s.2
          have hne : s.1 ≠ k := fun h => hlast (Fin.ext h)
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt, hsome⟩
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega

/-- Root node `(j = 0, l = 0)`. -/
def root (P : DQParams W e) : DQNode P :=
  ⟨⟨⟨0, Nat.succ_pos P.H⟩, Fin.elim0⟩, ⟨Nat.zero_le P.H, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩⟩

@[simp]
lemma root_depth (P : DQParams W e) : (DQNode.root P).depth = 0 := rfl

@[simp]
lemma root_jumps (P : DQParams W e) : (DQNode.root P).jumps = 0 := by
  dsimp only [DQNode.root, DQNode.jumps, pathJumps]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _; exact Fin.elim0 s

end DQNode

/-- Internal planning-tree nodes (`depth < H` and `jumps < J`), where allocations `f` are chosen. -/
def DQInternalNode {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] {W : DMC X Y} {e : ℚ}
    (P : DQParams W e) :=
  { π : DQNode P // π.depth < P.H ∧ π.jumps < P.J }

/-- Horizon leaf nodes (`depth = H` and `jumps < J`), where the terminal cap `∑ s_c ≤ a_+` applies. -/
def DQHorizonLeaf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] {W : DMC X Y} {e : ℚ}
    (P : DQParams W e) :=
  { π : DQNode P // π.depth = P.H ∧ π.jumps < P.J }

noncomputable instance instFintypeDQInternalNode {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) : Fintype (DQInternalNode P) := by
  classical
  unfold DQInternalNode
  infer_instance

noncomputable instance instDecidableEqDQInternalNode {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) : DecidableEq (DQInternalNode P) := by
  classical
  unfold DQInternalNode
  infer_instance

noncomputable instance instFintypeDQHorizonLeaf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) : Fintype (DQHorizonLeaf P) := by
  classical
  unfold DQHorizonLeaf
  infer_instance

lemma isValidDQPath_snoc {gridSize : ℕ} {Z : Type*} {H J j : ℕ}
    {p : Fin j → DQEdge gridSize Z} (hvalid : IsValidDQPath H J p)
    (hj : j < H) (hl : pathJumps p < J) (edge : DQEdge gridSize Z) :
    IsValidDQPath H J (snocSeq p edge) := by
  refine ⟨Nat.succ_le_of_lt hj, fun k hk => ?_⟩
  by_cases hkj : k = j
  · rw [hkj]
    have hcard :
        (Finset.univ.filter (fun s : Fin (j + 1) => s.1 < j ∧ (snocSeq p edge s).2.isSome)).card =
        pathJumps p := by
      unfold pathJumps
      refine Finset.card_bij (fun s hs => ⟨s.1, (Finset.mem_filter.mp hs).2.1⟩) ?_ ?_ ?_
      · intro s hs
        have ⟨hlt, hsome⟩ := (Finset.mem_filter.mp hs).2
        have hcast : s = Fin.castSucc ⟨s.1, hlt⟩ := Fin.ext rfl
        rw [hcast, snocSeq_castSucc] at hsome
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome⟩
      · intro s₁ _ s₂ _ heq
        exact Fin.ext (by simpa using congr_arg Fin.val heq)
      · intro i hi
        have hsome : (p i).2.isSome := (Finset.mem_filter.mp hi).2
        refine ⟨i.castSucc, ?_, Fin.ext rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, i.2, by rwa [snocSeq_castSucc]⟩
    rw [hcard]
    exact hl
  · have hlt_j : k < j := by omega
    have hcard :
        (Finset.univ.filter (fun s : Fin (j + 1) => s.1 < k ∧ (snocSeq p edge s).2.isSome)).card =
        (Finset.univ.filter (fun i : Fin j => i.1 < k ∧ (p i).2.isSome)).card := by
      refine Finset.card_bij (fun s hs => ⟨s.1, lt_trans (Finset.mem_filter.mp hs).2.1 hlt_j⟩) ?_ ?_ ?_
      · intro s hs
        have ⟨hsk, hsome⟩ := (Finset.mem_filter.mp hs).2
        have hcast : s = Fin.castSucc ⟨s.1, lt_trans hsk hlt_j⟩ := Fin.ext rfl
        rw [hcast, snocSeq_castSucc] at hsome
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, hsome⟩
      · intro s₁ _ s₂ _ heq
        exact Fin.ext (by simpa using congr_arg Fin.val heq)
      · intro i hi
        have ⟨hik, hsome⟩ := (Finset.mem_filter.mp hi).2
        refine ⟨i.castSucc, ?_, Fin.ext rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hik, by rwa [snocSeq_castSucc]⟩
    rw [hcard]
    exact hvalid.2 k hlt_j

private lemma pathJumps_snoc_none {gridSize : ℕ} {Z : Type*} {j : ℕ}
    (p : Fin j → DQEdge gridSize Z) (q : Fin gridSize) :
    pathJumps (snocSeq p (q, none)) = pathJumps p := by
  unfold pathJumps
  refine Finset.card_bij (fun s hs =>
    have hne : s ≠ Fin.last j := by
      intro hlast
      have hsome := (Finset.mem_filter.mp hs).2
      rw [hlast, snocSeq_last] at hsome
      simp at hsome
    ⟨s.1, by have := s.2; have : s.1 ≠ j := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_
  · intro s hs
    have hsome := (Finset.mem_filter.mp hs).2
    have hne : s ≠ Fin.last j := by
      intro hlast; rw [hlast, snocSeq_last] at hsome; simp at hsome
    have hlt : s.1 < j := by have := s.2; have : s.1 ≠ j := fun h => hne (Fin.ext h); omega
    have hcast : s = Fin.castSucc ⟨s.1, hlt⟩ := Fin.ext rfl
    rw [hcast, snocSeq_castSucc] at hsome
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome⟩
  · intro s₁ _ s₂ _ heq
    exact Fin.ext (by simpa using congr_arg Fin.val heq)
  · intro i hi
    have hsome := (Finset.mem_filter.mp hi).2
    refine ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [snocSeq_castSucc]⟩, Fin.ext rfl⟩

private lemma pathJumps_snoc_some {gridSize : ℕ} {Z : Type*} {j : ℕ}
    (p : Fin j → DQEdge gridSize Z) (q : Fin gridSize) (y : Z) :
    pathJumps (snocSeq p (q, some y)) = pathJumps p + 1 := by
  unfold pathJumps
  let S := Finset.univ.filter (fun s : Fin (j + 1) => (snocSeq p (q, some y) s).2.isSome)
  have hlast_mem : Fin.last j ∈ S := by
    simp [S, snocSeq_last]
  have hcard_erase : (S.erase (Fin.last j)).card =
      (Finset.univ.filter (fun i : Fin j => (p i).2.isSome)).card := by
    refine Finset.card_bij (fun s hs =>
      have hne : s ≠ Fin.last j := Finset.ne_of_mem_erase hs
      ⟨s.1, by have := s.2; have : s.1 ≠ j := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_
    · intro s hs
      have hne : s ≠ Fin.last j := Finset.ne_of_mem_erase hs
      have hsome := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).2
      have hlt : s.1 < j := by have := s.2; have : s.1 ≠ j := fun h => hne (Fin.ext h); omega
      have hcast : s = Fin.castSucc ⟨s.1, hlt⟩ := Fin.ext rfl
      rw [hcast, snocSeq_castSucc] at hsome
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome⟩
    · intro s₁ _ s₂ _ heq
      exact Fin.ext (by simpa using congr_arg Fin.val heq)
    · intro i hi
      have hsome := (Finset.mem_filter.mp hi).2
      refine ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [snocSeq_castSucc]⟩⟩, Fin.ext rfl⟩
  have hadd := Finset.card_erase_add_one hlast_mem
  change S.card = (Finset.univ.filter (fun i : Fin j => (p i).2.isSome)).card + 1
  omega

/-- Ordinary child `(j + 1, l)` of an internal node `π` under grid choice `q`. -/
def DQInternalNode.extendOrd {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} {P : DQParams W e}
    (π : DQInternalNode P) (q : Fin P.gridSize) : DQNode P :=
  ⟨⟨⟨π.1.depth + 1, Nat.succ_lt_succ π.2.1⟩, snocSeq π.1.1.2 (q, none)⟩,
    isValidDQPath_snoc π.1.2 π.2.1 π.2.2 (q, none)⟩

/-- Jump-`y` child `(j + 1, l + 1)` of an internal node `π` under grid choice `q` and `y ∈ Z`. -/
def DQInternalNode.extendJump {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} {P : DQParams W e}
    (π : DQInternalNode P) (q : Fin P.gridSize) (y : { y : Y // y ∈ ZCols W }) : DQNode P :=
  ⟨⟨⟨π.1.depth + 1, Nat.succ_lt_succ π.2.1⟩, snocSeq π.1.1.2 (q, some y)⟩,
    isValidDQPath_snoc π.1.2 π.2.1 π.2.2 (q, some y)⟩

@[simp]
lemma DQInternalNode.extendOrd_depth {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} {P : DQParams W e}
    (π : DQInternalNode P) (q : Fin P.gridSize) :
    (π.extendOrd q).depth = π.1.depth + 1 := rfl

@[simp]
lemma DQInternalNode.extendOrd_jumps {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} {P : DQParams W e}
    (π : DQInternalNode P) (q : Fin P.gridSize) :
    (π.extendOrd q).jumps = π.1.jumps :=
  pathJumps_snoc_none π.1.1.2 q

@[simp]
lemma DQInternalNode.extendJump_depth {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} {P : DQParams W e}
    (π : DQInternalNode P) (q : Fin P.gridSize) (y : { y : Y // y ∈ ZCols W }) :
    (π.extendJump q y).depth = π.1.depth + 1 := rfl

@[simp]
lemma DQInternalNode.extendJump_jumps {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} {P : DQParams W e}
    (π : DQInternalNode P) (q : Fin P.gridSize) (y : { y : Y // y ∈ ZCols W }) :
    (π.extendJump q y).jumps = π.1.jumps + 1 :=
  pathJumps_snoc_some π.1.1.2 q y

/-! ### 3. Finite Rational LP Indexing, Matrices, `DQFeasible_rat`, `DQFeasible_real`, and `ℚ ↔ ℝ` Bridge -/

/-- Variable index set of the finite `DQ` linear program. -/
inductive DQVarIdx {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) where
  | mass (π : DQNode P) (c : P.CostIdx π.depth)
  | alloc (π : DQInternalNode P) (q : Fin P.gridSize) (c : P.CostIdx π.1.depth)
      (v : P.LevelIdx) (x : X)

/-- Inequality constraint index set of the finite `DQ` linear program (`A x ≤ b`). -/
inductive DQIneqIdx {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) where
  | massCap (π : DQNode P)
  | termCap (π : DQHorizonLeaf P)
  | costUpper (π : DQInternalNode P) (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) (v : P.LevelIdx)
  | costLower (π : DQInternalNode P) (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) (v : P.LevelIdx)

/-- Equality constraint index set of the finite `DQ` linear program (`C x = d`). -/
inductive DQEqIdx {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) where
  | rootMass (c : P.CostIdx 0)
  | massConserv (π : DQInternalNode P) (q : Fin P.gridSize) (c : P.CostIdx π.1.depth)
  | colBalance (π : DQInternalNode P) (q : Fin P.gridSize) (c : P.CostIdx π.1.depth)
      (v : P.LevelIdx) (y : { y : Y // y ∈ activeOptimalOutputs W })
  | ordTrans (π : DQInternalNode P) (q : Fin P.gridSize) (c' : P.CostIdx (π.1.depth + 1))
  | jumpTrans (π : DQInternalNode P) (q : Fin P.gridSize) (y : { y : Y // y ∈ ZCols W })
      (c' : P.CostIdx (π.1.depth + 1))

def dqVarEquiv {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    DQVarIdx P ≃
      ((π : DQNode P) × P.CostIdx π.depth) ⊕
      ((π : DQInternalNode P) × Fin P.gridSize × P.CostIdx π.1.depth × P.LevelIdx × X) where
  toFun
    | .mass π c => Sum.inl ⟨π, c⟩
    | .alloc π q c v x => Sum.inr ⟨π, q, c, v, x⟩
  invFun
    | Sum.inl ⟨π, c⟩ => .mass π c
    | Sum.inr ⟨π, q, c, v, x⟩ => .alloc π q c v x
  left_inv
    | .mass _ _ => rfl
    | .alloc _ _ _ _ _ => rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨_, _, _, _, _⟩ => rfl

def dqIneqEquiv {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    DQIneqIdx P ≃
      (DQNode P ⊕ DQHorizonLeaf P) ⊕
      (((π : DQInternalNode P) × Fin P.gridSize × P.CostIdx π.1.depth × P.LevelIdx) ⊕
       ((π : DQInternalNode P) × Fin P.gridSize × P.CostIdx π.1.depth × P.LevelIdx)) where
  toFun
    | .massCap π => Sum.inl (Sum.inl π)
    | .termCap π => Sum.inl (Sum.inr π)
    | .costUpper π q c v => Sum.inr (Sum.inl ⟨π, q, c, v⟩)
    | .costLower π q c v => Sum.inr (Sum.inr ⟨π, q, c, v⟩)
  invFun
    | Sum.inl (Sum.inl π) => .massCap π
    | Sum.inl (Sum.inr π) => .termCap π
    | Sum.inr (Sum.inl ⟨π, q, c, v⟩) => .costUpper π q c v
    | Sum.inr (Sum.inr ⟨π, q, c, v⟩) => .costLower π q c v
  left_inv
    | .massCap _ => rfl
    | .termCap _ => rfl
    | .costUpper _ _ _ _ => rfl
    | .costLower _ _ _ _ => rfl
  right_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr _) => rfl
    | Sum.inr (Sum.inl ⟨_, _, _, _⟩) => rfl
    | Sum.inr (Sum.inr ⟨_, _, _, _⟩) => rfl

def dqEqEquiv {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    DQEqIdx P ≃
      (P.CostIdx 0 ⊕ ((π : DQInternalNode P) × Fin P.gridSize × P.CostIdx π.1.depth)) ⊕
      (((π : DQInternalNode P) × Fin P.gridSize × P.CostIdx π.1.depth × P.LevelIdx ×
          { y : Y // y ∈ activeOptimalOutputs W }) ⊕
       (((π : DQInternalNode P) × Fin P.gridSize × P.CostIdx (π.1.depth + 1)) ⊕
        ((π : DQInternalNode P) × Fin P.gridSize × { y : Y // y ∈ ZCols W } ×
          P.CostIdx (π.1.depth + 1)))) where
  toFun
    | .rootMass c => Sum.inl (Sum.inl c)
    | .massConserv π q c => Sum.inl (Sum.inr ⟨π, q, c⟩)
    | .colBalance π q c v y => Sum.inr (Sum.inl ⟨π, q, c, v, y⟩)
    | .ordTrans π q c' => Sum.inr (Sum.inr (Sum.inl ⟨π, q, c'⟩))
    | .jumpTrans π q y c' => Sum.inr (Sum.inr (Sum.inr ⟨π, q, y, c'⟩))
  invFun
    | Sum.inl (Sum.inl c) => .rootMass c
    | Sum.inl (Sum.inr ⟨π, q, c⟩) => .massConserv π q c
    | Sum.inr (Sum.inl ⟨π, q, c, v, y⟩) => .colBalance π q c v y
    | Sum.inr (Sum.inr (Sum.inl ⟨π, q, c'⟩)) => .ordTrans π q c'
    | Sum.inr (Sum.inr (Sum.inr ⟨π, q, y, c'⟩)) => .jumpTrans π q y c'
  left_inv
    | .rootMass _ => rfl
    | .massConserv _ _ _ => rfl
    | .colBalance _ _ _ _ _ => rfl
    | .ordTrans _ _ _ => rfl
    | .jumpTrans _ _ _ _ => rfl
  right_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr ⟨_, _, _⟩) => rfl
    | Sum.inr (Sum.inl ⟨_, _, _, _, _⟩) => rfl
    | Sum.inr (Sum.inr (Sum.inl ⟨_, _, _⟩)) => rfl
    | Sum.inr (Sum.inr (Sum.inr ⟨_, _, _, _⟩)) => rfl

noncomputable instance instFintypeDQVarIdx {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) : Fintype (DQVarIdx P) := by
  classical
  exact Fintype.ofEquiv _ (dqVarEquiv P).symm

noncomputable instance instFintypeDQIneqIdx {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) : Fintype (DQIneqIdx P) := by
  classical
  exact Fintype.ofEquiv _ (dqIneqEquiv P).symm

noncomputable instance instFintypeDQEqIdx {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) : Fintype (DQEqIdx P) := by
  classical
  exact Fintype.ofEquiv _ (dqEqEquiv P).symm

private lemma sum_dqVarIdx {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) {M : Type*} [AddCommMonoid M]
    (f : DQVarIdx P → M) :
    ∑ j : DQVarIdx P, f j =
      (∑ π : DQNode P, ∑ c : P.CostIdx π.depth, f (.mass π c)) +
      (∑ π : DQInternalNode P, ∑ q : Fin P.gridSize, ∑ c : P.CostIdx π.1.depth,
        ∑ v : P.LevelIdx, ∑ x : X, f (.alloc π q c v x)) := by
  rw [← Equiv.sum_comp (dqVarEquiv P).symm, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_sigma]
    rfl
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Fintype.sum_prod_type]
    rfl

/-- Rational inequality matrix `A` for the `DQ` linear program at target `b : ℚ`. -/
noncomputable def dqIneqMat {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ) :
    DQIneqIdx P → DQVarIdx P → ℚ
  | .massCap π₀, .mass π c =>
      if π = π₀ then P.activeCoeff b π.depth c else 0
  | .massCap _, .alloc _ _ _ _ _ => 0
  | .termCap π₀, .mass π c =>
      if π = π₀.1 then P.activeCoeff b π.depth c else 0
  | .termCap _, .alloc _ _ _ _ _ => 0
  | .costUpper _ _ _ _, .mass _ _ => 0
  | .costUpper π₀ q₀ c₀ v₀, .alloc π q c v x =>
      if π = π₀ ∧ q = q₀ ∧ c.1 = c₀.1 ∧ v = v₀ then
        P.dHatCoeff q₀ x - P.levelVal v₀ - 2 * P.ν
      else 0
  | .costLower _ _ _ _, .mass _ _ => 0
  | .costLower π₀ q₀ c₀ v₀, .alloc π q c v x =>
      if π = π₀ ∧ q = q₀ ∧ c.1 = c₀.1 ∧ v = v₀ then
        -P.dHatCoeff q₀ x + P.levelVal v₀ - 2 * P.ν
      else 0

/-- Rational inequality right-hand side `b_ineq` for the `DQ` linear program. -/
def dqIneqRhs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (_b : ℚ) :
    DQIneqIdx P → ℚ
  | .massCap _ => (P.S_int : ℚ)
  | .termCap _ => P.a_plus
  | .costUpper _ _ _ _ => 0
  | .costLower _ _ _ _ => 0

/-- Rational equality matrix `C` for the `DQ` linear program at target `b : ℚ`. -/
noncomputable def dqEqMat {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ) :
    DQEqIdx P → DQVarIdx P → ℚ
  | .rootMass c₀, .mass π c =>
      if π = DQNode.root P ∧ c.1 = c₀.1 then 1 else 0
  | .rootMass _, .alloc _ _ _ _ _ => 0
  | .massConserv π₀ _ c₀, .mass π c =>
      if π = π₀.1 ∧ c.1 = c₀.1 then -P.activeCoeff b π.depth c else 0
  | .massConserv π₀ q₀ c₀, .alloc π q c _ _ =>
      if π = π₀ ∧ q = q₀ ∧ c.1 = c₀.1 then 1 else 0
  | .colBalance _ _ _ _ _, .mass _ _ => 0
  | .colBalance π₀ q₀ c₀ v₀ y₀, .alloc π q c v x =>
      if π = π₀ ∧ q = q₀ ∧ c.1 = c₀.1 ∧ v = v₀ then
        kappaQ W * suppMatQ W x y₀.1 - 1
      else 0
  | .ordTrans π₀ q₀ c', .mass π c =>
      if π = π₀.extendOrd q₀ ∧ c.1 = c'.1 then 1 else 0
  | .ordTrans π₀ q₀ c', .alloc π q c v _ =>
      if π = π₀ ∧ q = q₀ ∧ c.1 + v.1 = c'.1 then -1 else 0
  | .jumpTrans π₀ q₀ y₀ c', .mass π c =>
      if π = π₀.extendJump q₀ y₀ ∧ c.1 = c'.1 then 1 else 0
  | .jumpTrans π₀ q₀ y₀ c', .alloc π q c _ x =>
      if π = π₀ ∧ q = q₀ ∧ c.1 = c'.1 then -(kappaQ W * suppMatQ W x y₀.1) else 0

/-- Rational equality right-hand side `d_eq` for the `DQ` linear program. -/
def dqEqRhs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (_b : ℚ) :
    DQEqIdx P → ℚ
  | .rootMass c₀ => if c₀.1 = 0 then 1 else 0
  | .massConserv _ _ _ => 0
  | .colBalance _ _ _ _ _ => 0
  | .ordTrans _ _ _ => 0
  | .jumpTrans _ _ _ _ => 0

/-- Rational feasibility of the finite `DQ` linear program at target `b : ℚ`. -/
def DQFeasible_rat {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ) : Prop :=
  ∃ x : DQVarIdx P → ℚ, (∀ j, 0 ≤ x j) ∧
    (∀ i, ∑ j, dqIneqMat P b i j * x j ≤ dqIneqRhs P b i) ∧
    (∀ k, ∑ j, dqEqMat P b k j * x j = dqEqRhs P b k)

/-- Real feasibility of the exact same finite `DQ` linear program at target `b : ℚ`. -/
def DQFeasible_real {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ) : Prop :=
  ∃ x : DQVarIdx P → ℝ, (∀ j, 0 ≤ x j) ∧
    (∀ i, ∑ j, (dqIneqMat P b i j : ℝ) * x j ≤ (dqIneqRhs P b i : ℝ)) ∧
    (∀ k, ∑ j, (dqEqMat P b k j : ℝ) * x j = (dqEqRhs P b k : ℝ))

/-- **Catch #1 (`ℚ ↔ ℝ` LP feasibility bridge)**:
    The finite `DQ` planning LP is feasible over `ℚ` iff it is feasible over `ℝ`. -/
theorem DQFeasible_rat_iff_real {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ) :
    DQFeasible_rat P b ↔ DQFeasible_real P b :=
  RatLP.rat_iff_real_feasible_mixed (dqIneqMat P b) (dqIneqRhs P b) (dqEqMat P b) (dqEqRhs P b)

/-! ### 4. Structured Solution `DQSolution` and Equivalence with Matrix Form -/

/-- Human-readable structured solution to the `DQ` planning LP over any linearly ordered field `K`. -/
structure DQSolution {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e)
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (b : ℚ) where
  mass : (π : DQNode P) → P.CostIdx π.depth → K
  alloc : (π : DQInternalNode P) → Fin P.gridSize → P.CostIdx π.1.depth → P.LevelIdx → X → K
  mass_nonneg : ∀ π c, 0 ≤ mass π c
  alloc_nonneg : ∀ π q c v x, 0 ≤ alloc π q c v x
  root_mass : ∀ c : P.CostIdx 0, mass (DQNode.root P) c = if c.1 = 0 then 1 else 0
  mass_cap : ∀ π : DQNode P,
    ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : K) * mass π c ≤ (P.S_int : K)
  term_cap : ∀ π : DQHorizonLeaf P,
    ∑ c : P.CostIdx π.1.depth, (P.activeCoeff b π.1.depth c : K) * mass π.1 c ≤ (P.a_plus : K)
  mass_conserv : ∀ (π : DQInternalNode P) (q : Fin P.gridSize) (c : P.CostIdx π.1.depth),
    ∑ v : P.LevelIdx, ∑ x : X, alloc π q c v x =
      (P.activeCoeff b π.1.depth c : K) * mass π.1 c
  col_balance : ∀ (π : DQInternalNode P) (q : Fin P.gridSize) (c : P.CostIdx π.1.depth)
      (v : P.LevelIdx) (y : { y : Y // y ∈ activeOptimalOutputs W }),
    (kappaQ W : K) * (∑ x : X, (suppMatQ W x y.1 : K) * alloc π q c v x) =
      ∑ x : X, alloc π q c v x
  cost_band : ∀ (π : DQInternalNode P) (q : Fin P.gridSize) (c : P.CostIdx π.1.depth)
      (v : P.LevelIdx),
    let p : K := ∑ x : X, alloc π q c v x
    let dHat : K := ∑ x : X, (P.dHatCoeff q x : K) * alloc π q c v x
    |dHat - (P.levelVal v : K) * p| ≤ (2 * P.ν : K) * p
  ord_trans : ∀ (π : DQInternalNode P) (q : Fin P.gridSize) (c' : P.CostIdx (π.1.depth + 1)),
    mass (π.extendOrd q) c' =
      ∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
        if c.1 + v.1 = c'.1 then ∑ x : X, alloc π q c v x else 0
  jump_trans : ∀ (π : DQInternalNode P) (q : Fin P.gridSize) (y : { y : Y // y ∈ ZCols W })
      (c' : P.CostIdx (π.1.depth + 1)),
    mass (π.extendJump q y) c' =
      ∑ c : P.CostIdx π.1.depth,
        if c.1 = c'.1 then
          (kappaQ W : K) * ∑ v : P.LevelIdx, ∑ x : X, (suppMatQ W x y.1 : K) * alloc π q c v x
        else 0

private lemma dqFeasible_field_iff_solution {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ)
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∃ x : DQVarIdx P → K, (∀ j, 0 ≤ x j) ∧
      (∀ i, ∑ j, (dqIneqMat P b i j : K) * x j ≤ (dqIneqRhs P b i : K)) ∧
      (∀ k, ∑ j, (dqEqMat P b k j : K) * x j = (dqEqRhs P b k : K))) ↔
    Nonempty (DQSolution P K b) := by
  have heval_massCap : ∀ (x : DQVarIdx P → K) (π₀ : DQNode P),
      ∑ j, (dqIneqMat P b (.massCap π₀) j : K) * x j =
        ∑ c : P.CostIdx π₀.depth, (P.activeCoeff b π₀.depth c : K) * x (.mass π₀ c) := by
    intro x π₀
    rw [sum_dqVarIdx]
    have h2 : (∑ π : DQInternalNode P, ∑ q : Fin P.gridSize, ∑ c : P.CostIdx π.1.depth,
        ∑ v : P.LevelIdx, ∑ a : X, (dqIneqMat P b (.massCap π₀) (.alloc π q c v a) : K) *
          x (.alloc π q c v a)) = 0 := by
      simp [dqIneqMat]
    rw [h2, add_zero, Finset.sum_eq_single π₀]
    · refine Finset.sum_congr rfl fun c _ => by simp [dqIneqMat]
    · intro π _ hne
      refine Finset.sum_eq_zero fun c _ => by simp [dqIneqMat, hne]
    · intro h; exact (h (Finset.mem_univ π₀)).elim
  have heval_termCap : ∀ (x : DQVarIdx P → K) (π₀ : DQHorizonLeaf P),
      ∑ j, (dqIneqMat P b (.termCap π₀) j : K) * x j =
        ∑ c : P.CostIdx π₀.1.depth, (P.activeCoeff b π₀.1.depth c : K) * x (.mass π₀.1 c) := by
    intro x π₀
    rw [sum_dqVarIdx]
    have h2 : (∑ π : DQInternalNode P, ∑ q : Fin P.gridSize, ∑ c : P.CostIdx π.1.depth,
        ∑ v : P.LevelIdx, ∑ a : X, (dqIneqMat P b (.termCap π₀) (.alloc π q c v a) : K) *
          x (.alloc π q c v a)) = 0 := by
      simp [dqIneqMat]
    rw [h2, add_zero, Finset.sum_eq_single π₀.1]
    · refine Finset.sum_congr rfl fun c _ => by simp [dqIneqMat]
    · intro π _ hne
      refine Finset.sum_eq_zero fun c _ => by simp [dqIneqMat, hne]
    · intro h; exact (h (Finset.mem_univ π₀.1)).elim
  have heval_costUpper : ∀ (x : DQVarIdx P → K) (π₀ : DQInternalNode P) (q₀ : Fin P.gridSize)
      (c₀ : P.CostIdx π₀.1.depth) (v₀ : P.LevelIdx),
      ∑ j, (dqIneqMat P b (.costUpper π₀ q₀ c₀ v₀) j : K) * x j =
        (∑ a : X, (P.dHatCoeff q₀ a : K) * x (.alloc π₀ q₀ c₀ v₀ a)) -
        (P.levelVal v₀ : K) * (∑ a : X, x (.alloc π₀ q₀ c₀ v₀ a)) -
        (2 * P.ν : K) * (∑ a : X, x (.alloc π₀ q₀ c₀ v₀ a)) := by
    intro x π₀ q₀ c₀ v₀
    rw [sum_dqVarIdx]
    have h1 : (∑ π : DQNode P, ∑ c : P.CostIdx π.depth,
        (dqIneqMat P b (.costUpper π₀ q₀ c₀ v₀) (.mass π c) : K) * x (.mass π c)) = 0 := by
      simp [dqIneqMat]
    rw [h1, zero_add, Finset.sum_eq_single π₀]
    · rw [Finset.sum_eq_single q₀]
      · rw [Finset.sum_eq_single c₀]
        · rw [Finset.sum_eq_single v₀]
          · simp only [dqIneqMat, and_self, ↓reduceIte, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
            simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          · intro v _ hne; refine Finset.sum_eq_zero fun a _ => by simp [dqIneqMat, hne]
          · intro h; exact (h (Finset.mem_univ v₀)).elim
        · intro c _ hne
          have hne' : c.1 ≠ c₀.1 := fun h => hne (Fin.ext h)
          refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => by simp [dqIneqMat, hne']
        · intro h; exact (h (Finset.mem_univ c₀)).elim
      · intro q _ hne
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun v _ =>
          Finset.sum_eq_zero fun a _ => by simp [dqIneqMat, hne]
      · intro h; exact (h (Finset.mem_univ q₀)).elim
    · intro π _ hne
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => by simp [dqIneqMat, hne]
    · intro h; exact (h (Finset.mem_univ π₀)).elim
  have heval_costLower : ∀ (x : DQVarIdx P → K) (π₀ : DQInternalNode P) (q₀ : Fin P.gridSize)
      (c₀ : P.CostIdx π₀.1.depth) (v₀ : P.LevelIdx),
      ∑ j, (dqIneqMat P b (.costLower π₀ q₀ c₀ v₀) j : K) * x j =
        -(∑ a : X, (P.dHatCoeff q₀ a : K) * x (.alloc π₀ q₀ c₀ v₀ a)) +
        (P.levelVal v₀ : K) * (∑ a : X, x (.alloc π₀ q₀ c₀ v₀ a)) -
        (2 * P.ν : K) * (∑ a : X, x (.alloc π₀ q₀ c₀ v₀ a)) := by
    intro x π₀ q₀ c₀ v₀
    rw [sum_dqVarIdx]
    have h1 : (∑ π : DQNode P, ∑ c : P.CostIdx π.depth,
        (dqIneqMat P b (.costLower π₀ q₀ c₀ v₀) (.mass π c) : K) * x (.mass π c)) = 0 := by
      simp [dqIneqMat]
    rw [h1, zero_add, Finset.sum_eq_single π₀]
    · rw [Finset.sum_eq_single q₀]
      · rw [Finset.sum_eq_single c₀]
        · rw [Finset.sum_eq_single v₀]
          · simp only [dqIneqMat, and_self, ↓reduceIte, Rat.cast_sub, Rat.cast_add, Rat.cast_neg,
              Rat.cast_mul, Rat.cast_ofNat]
            simp_rw [sub_mul, add_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              Finset.sum_neg_distrib, ← Finset.mul_sum]
          · intro v _ hne; refine Finset.sum_eq_zero fun a _ => by simp [dqIneqMat, hne]
          · intro h; exact (h (Finset.mem_univ v₀)).elim
        · intro c _ hne
          have hne' : c.1 ≠ c₀.1 := fun h => hne (Fin.ext h)
          refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => by simp [dqIneqMat, hne']
        · intro h; exact (h (Finset.mem_univ c₀)).elim
      · intro q _ hne
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun v _ =>
          Finset.sum_eq_zero fun a _ => by simp [dqIneqMat, hne]
      · intro h; exact (h (Finset.mem_univ q₀)).elim
    · intro π _ hne
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => by simp [dqIneqMat, hne]
    · intro h; exact (h (Finset.mem_univ π₀)).elim
  have heval_root : ∀ (x : DQVarIdx P → K) (c₀ : P.CostIdx 0),
      ∑ j, (dqEqMat P b (.rootMass c₀) j : K) * x j = x (.mass (DQNode.root P) c₀) := by
    intro x c₀
    rw [sum_dqVarIdx]
    have h2 : (∑ π : DQInternalNode P, ∑ q : Fin P.gridSize, ∑ c : P.CostIdx π.1.depth,
        ∑ v : P.LevelIdx, ∑ a : X, (dqEqMat P b (.rootMass c₀) (.alloc π q c v a) : K) *
          x (.alloc π q c v a)) = 0 := by simp [dqEqMat]
    rw [h2, add_zero, Finset.sum_eq_single (DQNode.root P)]
    · change ∑ c : P.CostIdx 0,
        (dqEqMat P b (.rootMass c₀) (.mass (DQNode.root P) c) : K) * x (.mass (DQNode.root P) c) =
        x (.mass (DQNode.root P) c₀)
      rw [Finset.sum_eq_single c₀]
      · simp [dqEqMat]
      · intro c _ hne
        have hne' : c.1 ≠ c₀.1 := fun h => hne (Fin.ext h)
        simp [dqEqMat, hne']
      · intro h; exact (h (Finset.mem_univ c₀)).elim
    · intro π _ hne; refine Finset.sum_eq_zero fun c _ => by simp [dqEqMat, hne]
    · intro h; exact (h (Finset.mem_univ (DQNode.root P))).elim
  have heval_conserv : ∀ (x : DQVarIdx P → K) (π₀ : DQInternalNode P) (q₀ : Fin P.gridSize)
      (c₀ : P.CostIdx π₀.1.depth),
      ∑ j, (dqEqMat P b (.massConserv π₀ q₀ c₀) j : K) * x j =
        -(P.activeCoeff b π₀.1.depth c₀ : K) * x (.mass π₀.1 c₀) +
        ∑ v : P.LevelIdx, ∑ a : X, x (.alloc π₀ q₀ c₀ v a) := by
    intro x π₀ q₀ c₀
    rw [sum_dqVarIdx]
    congr 1
    · rw [Finset.sum_eq_single π₀.1]
      · rw [Finset.sum_eq_single c₀]
        · simp [dqEqMat]
        · intro c _ hne
          have hne' : c.1 ≠ c₀.1 := fun h => hne (Fin.ext h)
          simp [dqEqMat, hne']
        · intro h; exact (h (Finset.mem_univ c₀)).elim
      · intro π _ hne; refine Finset.sum_eq_zero fun c _ => by simp [dqEqMat, hne]
      · intro h; exact (h (Finset.mem_univ π₀.1)).elim
    · rw [Finset.sum_eq_single π₀]
      · rw [Finset.sum_eq_single q₀]
        · rw [Finset.sum_eq_single c₀]
          · refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => by simp [dqEqMat]
          · intro c _ hne
            have hne' : c.1 ≠ c₀.1 := fun h => hne (Fin.ext h)
            refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => by simp [dqEqMat, hne']
          · intro h; exact (h (Finset.mem_univ c₀)).elim
        · intro q _ hne
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun v _ =>
            Finset.sum_eq_zero fun a _ => by simp [dqEqMat, hne]
        · intro h; exact (h (Finset.mem_univ q₀)).elim
      · intro π _ hne
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => by simp [dqEqMat, hne]
      · intro h; exact (h (Finset.mem_univ π₀)).elim
  have heval_colBal : ∀ (x : DQVarIdx P → K) (π₀ : DQInternalNode P) (q₀ : Fin P.gridSize)
      (c₀ : P.CostIdx π₀.1.depth) (v₀ : P.LevelIdx) (y₀ : { y : Y // y ∈ activeOptimalOutputs W }),
      ∑ j, (dqEqMat P b (.colBalance π₀ q₀ c₀ v₀ y₀) j : K) * x j =
        (kappaQ W : K) * (∑ a : X, (suppMatQ W a y₀.1 : K) * x (.alloc π₀ q₀ c₀ v₀ a)) -
        ∑ a : X, x (.alloc π₀ q₀ c₀ v₀ a) := by
    intro x π₀ q₀ c₀ v₀ y₀
    rw [sum_dqVarIdx]
    have h1 : (∑ π : DQNode P, ∑ c : P.CostIdx π.depth,
        (dqEqMat P b (.colBalance π₀ q₀ c₀ v₀ y₀) (.mass π c) : K) * x (.mass π c)) = 0 := by
      simp [dqEqMat]
    rw [h1, zero_add, Finset.sum_eq_single π₀]
    · rw [Finset.sum_eq_single q₀]
      · rw [Finset.sum_eq_single c₀]
        · rw [Finset.sum_eq_single v₀]
          · simp only [dqEqMat, and_self, ↓reduceIte, Rat.cast_sub, Rat.cast_mul, Rat.cast_one]
            simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          · intro v _ hne; refine Finset.sum_eq_zero fun a _ => by simp [dqEqMat, hne]
          · intro h; exact (h (Finset.mem_univ v₀)).elim
        · intro c _ hne
          have hne' : c.1 ≠ c₀.1 := fun h => hne (Fin.ext h)
          refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => by simp [dqEqMat, hne']
        · intro h; exact (h (Finset.mem_univ c₀)).elim
      · intro q _ hne
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun v _ =>
          Finset.sum_eq_zero fun a _ => by simp [dqEqMat, hne]
      · intro h; exact (h (Finset.mem_univ q₀)).elim
    · intro π _ hne
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => by simp [dqEqMat, hne]
    · intro h; exact (h (Finset.mem_univ π₀)).elim
  have heval_ord : ∀ (x : DQVarIdx P → K) (π₀ : DQInternalNode P) (q₀ : Fin P.gridSize)
      (c' : P.CostIdx (π₀.1.depth + 1)),
      ∑ j, (dqEqMat P b (.ordTrans π₀ q₀ c') j : K) * x j =
        x (.mass (π₀.extendOrd q₀) c') -
        ∑ c : P.CostIdx π₀.1.depth, ∑ v : P.LevelIdx,
          if c.1 + v.1 = c'.1 then ∑ a : X, x (.alloc π₀ q₀ c v a) else 0 := by
    intro x π₀ q₀ c'
    rw [sum_dqVarIdx, sub_eq_add_neg]
    congr 1
    · rw [Finset.sum_eq_single (π₀.extendOrd q₀)]
      · change ∑ c : P.CostIdx (π₀.1.depth + 1),
          (dqEqMat P b (.ordTrans π₀ q₀ c') (.mass (π₀.extendOrd q₀) c) : K) *
            x (.mass (π₀.extendOrd q₀) c) =
          x (.mass (π₀.extendOrd q₀) c')
        rw [Finset.sum_eq_single c']
        · simp [dqEqMat]
        · intro c _ hne
          have hne' : c.1 ≠ c'.1 := fun h => hne (Fin.ext h)
          simp [dqEqMat, hne']
        · intro h; exact (h (Finset.mem_univ c')).elim
      · intro π _ hne; refine Finset.sum_eq_zero fun c _ => by simp [dqEqMat, hne]
      · intro h; exact (h (Finset.mem_univ (π₀.extendOrd q₀))).elim
    · rw [Finset.sum_eq_single π₀]
      · rw [Finset.sum_eq_single q₀]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hcv : c.1 + v.1 = c'.1
          · simp only [dqEqMat, hcv, and_self, ↓reduceIte, Rat.cast_neg, Rat.cast_one, neg_mul,
              one_mul, Finset.sum_neg_distrib]
          · simp [dqEqMat, hcv]
        · intro q _ hne
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun v _ =>
            Finset.sum_eq_zero fun a _ => by simp [dqEqMat, hne]
        · intro h; exact (h (Finset.mem_univ q₀)).elim
      · intro π _ hne
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => by simp [dqEqMat, hne]
      · intro h; exact (h (Finset.mem_univ π₀)).elim
  have heval_jump : ∀ (x : DQVarIdx P → K) (π₀ : DQInternalNode P) (q₀ : Fin P.gridSize)
      (y₀ : { y : Y // y ∈ ZCols W }) (c' : P.CostIdx (π₀.1.depth + 1)),
      ∑ j, (dqEqMat P b (.jumpTrans π₀ q₀ y₀ c') j : K) * x j =
        x (.mass (π₀.extendJump q₀ y₀) c') -
        ∑ c : P.CostIdx π₀.1.depth,
          if c.1 = c'.1 then
            (kappaQ W : K) * ∑ v : P.LevelIdx, ∑ a : X, (suppMatQ W a y₀.1 : K) * x (.alloc π₀ q₀ c v a)
          else 0 := by
    intro x π₀ q₀ y₀ c'
    rw [sum_dqVarIdx, sub_eq_add_neg]
    congr 1
    · rw [Finset.sum_eq_single (π₀.extendJump q₀ y₀)]
      · change ∑ c : P.CostIdx (π₀.1.depth + 1),
          (dqEqMat P b (.jumpTrans π₀ q₀ y₀ c') (.mass (π₀.extendJump q₀ y₀) c) : K) *
            x (.mass (π₀.extendJump q₀ y₀) c) =
          x (.mass (π₀.extendJump q₀ y₀) c')
        rw [Finset.sum_eq_single c']
        · simp [dqEqMat]
        · intro c _ hne
          have hne' : c.1 ≠ c'.1 := fun h => hne (Fin.ext h)
          simp [dqEqMat, hne']
        · intro h; exact (h (Finset.mem_univ c')).elim
      · intro π _ hne; refine Finset.sum_eq_zero fun c _ => by simp [dqEqMat, hne]
      · intro h; exact (h (Finset.mem_univ (π₀.extendJump q₀ y₀))).elim
    · rw [Finset.sum_eq_single π₀]
      · rw [Finset.sum_eq_single q₀]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : c.1 = c'.1
          · simp only [dqEqMat, hc, and_self, ↓reduceIte, Rat.cast_neg, Rat.cast_mul, neg_mul,
              Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
          · simp [dqEqMat, hc]
        · intro q _ hne
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun v _ =>
            Finset.sum_eq_zero fun a _ => by simp [dqEqMat, hne]
        · intro h; exact (h (Finset.mem_univ q₀)).elim
      · intro π _ hne
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ => by simp [dqEqMat, hne]
      · intro h; exact (h (Finset.mem_univ π₀)).elim
  constructor
  · rintro ⟨x, hx0, hineq, heq⟩
    refine ⟨{
      mass := fun π c => x (.mass π c)
      alloc := fun π q c v a => x (.alloc π q c v a)
      mass_nonneg := fun π c => hx0 (.mass π c)
      alloc_nonneg := fun π q c v a => hx0 (.alloc π q c v a)
      root_mass := fun c => by
        have h := heq (.rootMass c)
        rw [heval_root] at h
        simpa [dqEqRhs, apply_ite Rat.cast] using h
      mass_cap := fun π => by
        have h := hineq (.massCap π)
        rw [heval_massCap] at h
        simpa [dqIneqRhs] using h
      term_cap := fun π => by
        have h := hineq (.termCap π)
        rw [heval_termCap] at h
        simpa [dqIneqRhs] using h
      mass_conserv := fun π q c => by
        have h := heq (.massConserv π q c)
        rw [heval_conserv] at h
        simp only [dqEqRhs, Rat.cast_zero] at h
        linarith
      col_balance := fun π q c v y => by
        have h := heq (.colBalance π q c v y)
        rw [heval_colBal] at h
        simp only [dqEqRhs, Rat.cast_zero] at h
        linarith
      cost_band := fun π q c v => by
        dsimp only
        have hu := hineq (.costUpper π q c v)
        have hl := hineq (.costLower π q c v)
        rw [heval_costUpper] at hu
        rw [heval_costLower] at hl
        simp only [dqIneqRhs, Rat.cast_zero] at hu hl
        rw [abs_le]
        constructor <;> linarith
      ord_trans := fun π q c' => by
        have h := heq (.ordTrans π q c')
        rw [heval_ord] at h
        simp only [dqEqRhs, Rat.cast_zero] at h
        linarith
      jump_trans := fun π q y c' => by
        have h := heq (.jumpTrans π q y c')
        rw [heval_jump] at h
        simp only [dqEqRhs, Rat.cast_zero] at h
        linarith }⟩
  · rintro ⟨sol⟩
    let x : DQVarIdx P → K
      | .mass π c => sol.mass π c
      | .alloc π q c v a => sol.alloc π q c v a
    refine ⟨x, ?_, ?_, ?_⟩
    · rintro (⟨π, c⟩ | ⟨π, q, c, v, a⟩)
      · exact sol.mass_nonneg π c
      · exact sol.alloc_nonneg π q c v a
    · rintro (⟨π⟩ | ⟨π⟩ | ⟨π, q, c, v⟩ | ⟨π, q, c, v⟩)
      · rw [heval_massCap]; simpa [dqIneqRhs, x] using sol.mass_cap π
      · rw [heval_termCap]; simpa [dqIneqRhs, x] using sol.term_cap π
      · rw [heval_costUpper]
        have h := (abs_le.mp (sol.cost_band π q c v)).2
        simp only [dqIneqRhs, Rat.cast_zero]
        dsimp only [x]
        linarith
      · rw [heval_costLower]
        have h := (abs_le.mp (sol.cost_band π q c v)).1
        simp only [dqIneqRhs, Rat.cast_zero]
        dsimp only [x]
        linarith
    · rintro (⟨c⟩ | ⟨π, q, c⟩ | ⟨π, q, c, v, y⟩ | ⟨π, q, c'⟩ | ⟨π, q, y, c'⟩)
      · rw [heval_root]; simpa [dqEqRhs, apply_ite Rat.cast, x] using sol.root_mass c
      · rw [heval_conserv]
        have h := sol.mass_conserv π q c
        simp only [dqEqRhs, Rat.cast_zero]
        dsimp only [x]
        linarith
      · rw [heval_colBal]
        have h := sol.col_balance π q c v y
        simp only [dqEqRhs, Rat.cast_zero]
        dsimp only [x]
        linarith
      · rw [heval_ord]
        have h := sol.ord_trans π q c'
        simp only [dqEqRhs, Rat.cast_zero]
        dsimp only [x]
        linarith
      · rw [heval_jump]
        have h := sol.jump_trans π q y c'
        simp only [dqEqRhs, Rat.cast_zero]
        dsimp only [x]
        linarith

theorem DQFeasible_rat_iff_solution {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ) :
    DQFeasible_rat P b ↔ Nonempty (DQSolution P ℚ b) := by
  have h := dqFeasible_field_iff_solution P b ℚ
  simpa [DQFeasible_rat, Rat.cast_id] using h

theorem DQFeasible_real_iff_solution {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ) :
    DQFeasible_real P b ↔ Nonempty (DQSolution P ℝ b) :=
  dqFeasible_field_iff_solution P b ℝ

theorem DQSolution_rat_iff_real {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ) :
    Nonempty (DQSolution P ℚ b) ↔ Nonempty (DQSolution P ℝ b) := by
  rw [← DQFeasible_rat_iff_solution, ← DQFeasible_real_iff_solution]
  exact DQFeasible_rat_iff_real P b

/-! ### 5. Trivial Feasibility at `b = 0`, Value `P_e`, and `DQ` (6) Upper Bound -/

/-- **Catch #3**: `b = 0` is trivially feasible via immediate root exit at `j = 0`. -/
theorem DQFeasible_rat_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    DQFeasible_rat P 0 := by
  rw [DQFeasible_rat_iff_solution]
  have hroot_exit : ∀ c : P.CostIdx 0, P.activeCoeff 0 0 c = 0 := by
    intro c
    have hc0 : c.1 = 0 := by have := c.2; omega
    simp [DQParams.activeCoeff, DQParams.isExited, DQParams.costVal, hc0, P.hB_nonneg]
  refine ⟨{
    mass := fun π c => if π = DQNode.root P ∧ c.1 = 0 then 1 else 0
    alloc := fun _ _ _ _ _ => 0
    mass_nonneg := fun _ _ => by split_ifs <;> norm_num
    alloc_nonneg := fun _ _ _ _ _ => le_rfl
    root_mass := fun c => by simp
    mass_cap := fun π => by
      simp only [Rat.cast_id]
      have hz : ∑ c : P.CostIdx π.depth,
          P.activeCoeff 0 π.depth c * (if π = DQNode.root P ∧ c.1 = 0 then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hπ : π = DQNode.root P
        · subst hπ
          simp [hroot_exit c]
        · simp [hπ]
      rw [hz]
      exact Nat.cast_nonneg _
    term_cap := fun π => by
      simp only [Rat.cast_id]
      have hne : π.1 ≠ DQNode.root P := by
        intro heq
        have hd : π.1.depth = 0 := by rw [heq]; rfl
        have hH : 0 < P.H := P.H_pos
        have := π.2.1
        omega
      have hz : ∑ c : P.CostIdx π.1.depth,
          P.activeCoeff 0 π.1.depth c * (if π.1 = DQNode.root P ∧ c.1 = 0 then (1 : ℚ) else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [hne]
      rw [hz]
      exact P.a_plus_pos.le
    mass_conserv := fun π _ c => by
      simp only [Finset.sum_const_zero]
      by_cases hπ : π.1 = DQNode.root P
      · cases π with | mk node hnode =>
        dsimp only at hπ
        subst hπ
        simp [hroot_exit c]
      · simp [hπ]
    col_balance := fun _ _ _ _ _ => by simp
    cost_band := fun _ _ _ _ => by simp
    ord_trans := fun π q c' => by
      have hne : π.extendOrd q ≠ DQNode.root P := by
        intro heq
        have hd : (π.extendOrd q).depth = 0 := by rw [heq]; rfl
        simp at hd
      simp [hne]
    jump_trans := fun π q y c' => by
      have hne : π.extendJump q y ≠ DQNode.root P := by
        intro heq
        have hd : (π.extendJump q y).depth = 0 := by rw [heq]; rfl
        simp at hd
      simp [hne] }⟩

/-- Exact rational optimal value `P_eQ : ℚ` over the finite target grid. -/
noncomputable def P_eQ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) : ℚ := by
  classical
  exact (P.targetGrid.filter (fun b => DQFeasible_rat P b)).max'
    ⟨0, Finset.mem_filter.mpr ⟨P.zero_mem_targetGrid, DQFeasible_rat_zero P⟩⟩

/-- Optimal finite-LP value `P_e : ℝ := sSup { (b : ℝ) | b ∈ targetGrid P ∧ DQFeasible_rat P b }` (`DQ` (5)). -/
noncomputable def P_e {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) : ℝ :=
  sSup { r : ℝ | ∃ b : ℚ, b ∈ P.targetGrid ∧ DQFeasible_rat P b ∧ (b : ℝ) = r }

lemma P_eQ_mem_targetGrid {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    P_eQ P ∈ P.targetGrid := by
  classical
  have hmem := Finset.max'_mem (P.targetGrid.filter (fun b => DQFeasible_rat P b))
    ⟨0, Finset.mem_filter.mpr ⟨P.zero_mem_targetGrid, DQFeasible_rat_zero P⟩⟩
  exact (Finset.mem_filter.mp hmem).1

lemma DQFeasible_rat_P_eQ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    DQFeasible_rat P (P_eQ P) := by
  classical
  have hmem := Finset.max'_mem (P.targetGrid.filter (fun b => DQFeasible_rat P b))
    ⟨0, Finset.mem_filter.mpr ⟨P.zero_mem_targetGrid, DQFeasible_rat_zero P⟩⟩
  exact (Finset.mem_filter.mp hmem).2

lemma le_P_eQ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) {b : ℚ}
    (hb : b ∈ P.targetGrid) (hfeas : DQFeasible_rat P b) :
    b ≤ P_eQ P := by
  classical
  exact Finset.le_max' (P.targetGrid.filter (fun b' => DQFeasible_rat P b')) b
    (Finset.mem_filter.mpr ⟨hb, hfeas⟩)

lemma P_e_eq_cast_P_eQ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    P_e P = (P_eQ P : ℝ) := by
  unfold P_e
  apply le_antisymm
  · refine csSup_le ⟨0, ⟨0, P.zero_mem_targetGrid, DQFeasible_rat_zero P, by simp⟩⟩ ?_
    rintro _ ⟨b, hb, hfeas, rfl⟩
    exact Rat.cast_le.mpr (le_P_eQ P hb hfeas)
  · refine le_csSup ?_ ⟨P_eQ P, P_eQ_mem_targetGrid P, DQFeasible_rat_P_eQ P, rfl⟩
    refine ⟨(P_eQ P : ℝ), ?_⟩
    rintro _ ⟨b, hb, hfeas, rfl⟩
    exact Rat.cast_le.mpr (le_P_eQ P hb hfeas)

lemma P_e_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    0 ≤ P_e P := by
  rw [P_e_eq_cast_P_eQ]
  exact_mod_cast le_P_eQ P P.zero_mem_targetGrid (DQFeasible_rat_zero P)

lemma le_P_e {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {e : ℚ} (P : DQParams W e) {b : ℚ}
    (hb : b ∈ P.targetGrid) (hfeas : DQFeasible_rat P b) :
    (b : ℝ) ≤ P_e P := by
  rw [P_e_eq_cast_P_eQ]
  exact Rat.cast_le.mpr (le_P_eQ P hb hfeas)

/-- **DQ (6) upper bound**: `P_e P ≤ max B_- (B_* + 4 * ν)`. -/
theorem P_e_le_max_B_Bstar {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {e : ℚ} (P : DQParams W e) :
    P_e P ≤ max (P.B_minus : ℝ) (B_star W + 4 * (P.ν : ℝ)) := by
  rw [P_e_eq_cast_P_eQ]
  let b : ℚ := P_eQ P
  obtain ⟨sol⟩ := (DQFeasible_rat_iff_solution P b).mp (DQFeasible_rat_P_eQ P)
  by_contra hgt
  push Not at hgt
  have hB_lt : (P.B_minus : ℝ) < (b : ℝ) := lt_of_le_of_lt (le_max_left _ _) hgt
  have hBstar_lt : B_star W + 4 * (P.ν : ℝ) < (b : ℝ) := lt_of_le_of_lt (le_max_right _ _) hgt
  obtain ⟨Qstar, hQstar_mem, hQstar_le⟩ := exists_optOutput_le_B_star W
  obtain ⟨qstar, hqstar_net⟩ := P.hGrid_net Qstar hQstar_mem
  have hdHat_ub : ∀ U ∈ coreBalancedInputs W,
      ∑ x : X, (P.dHatCoeff qstar x : ℝ) * U x ≤ B_star W + 2 * (P.ν : ℝ) := by
    intro U hU
    have h1 := (abs_le.mp (P.hdHat_approx qstar U hU)).2
    have h2 := (abs_le.mp (hqstar_net U hU)).1
    have h3 := hQstar_le U hU
    linarith
  -- Follow the all-ordinary branch at grid element `qstar` from depth `0` to `P.H`.
  let ordPath : (j : ℕ) → j ≤ P.H → { π : DQNode P // π.depth = j ∧ π.jumps = 0 } :=
    fun j => Nat.recOn j
      (fun _ => ⟨DQNode.root P, rfl, DQNode.root_jumps P⟩)
      (fun k ih hk =>
        let prev := ih (Nat.le_of_succ_le hk)
        let prevInt : DQInternalNode P := ⟨prev.1, by rw [prev.2.1]; exact hk, by rw [prev.2.2]; exact P.hJ_pos⟩
        ⟨prevInt.extendOrd qstar,
          by change prev.1.depth + 1 = k + 1; rw [prev.2.1],
          by rw [DQInternalNode.extendOrd_jumps]; exact prev.2.2⟩)
  have hno_exit : ∀ (j : ℕ) (hj : j ≤ P.H) (c : P.CostIdx j),
      (P.costVal c : ℝ) ≤ ((j : ℝ) * (P.h : ℝ)) * (B_star W + 4 * (P.ν : ℝ)) →
      P.activeCoeff b j c = 1 := by
    intro j hj c hc_le
    have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
    have hjh_nn : 0 ≤ (j : ℝ) * (P.h : ℝ) := mul_nonneg (Nat.cast_nonneg j) (Rat.cast_nonneg.mpr P.h_pos.le)
    have hjh_le1 : (j : ℝ) * (P.h : ℝ) ≤ 1 := by
      have hjR : (j : ℝ) ≤ (P.H : ℝ) := Nat.cast_le.mpr hj
      have hhR : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
      rw [hhR, mul_one_div, div_le_one hHpos]
      exact hjR
    have h1m_nn : 0 ≤ 1 - (j : ℝ) * (P.h : ℝ) := sub_nonneg.mpr hjh_le1
    have hlt_b : (P.costVal c : ℝ) + (1 - (j : ℝ) * (P.h : ℝ)) * (P.B_minus : ℝ) < (b : ℝ) := by
      have hM : max (P.B_minus : ℝ) (B_star W + 4 * (P.ν : ℝ)) < (b : ℝ) := hgt
      have h1 : (j : ℝ) * (P.h : ℝ) * (B_star W + 4 * (P.ν : ℝ)) ≤
          (j : ℝ) * (P.h : ℝ) * max (P.B_minus : ℝ) (B_star W + 4 * (P.ν : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hjh_nn
      have h2 : (1 - (j : ℝ) * (P.h : ℝ)) * (P.B_minus : ℝ) ≤
          (1 - (j : ℝ) * (P.h : ℝ)) * max (P.B_minus : ℝ) (B_star W + 4 * (P.ν : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) h1m_nn
      linarith
    have hlt_bQ : P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus < b := by
      have hcast : ((P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus : ℚ) : ℝ) < (b : ℝ) := by
        simpa using hlt_b
      exact Rat.cast_lt.mp hcast
    have hnot : ¬ (b ≤ P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus) := not_le_of_gt hlt_bQ
    simp [DQParams.activeCoeff, DQParams.isExited, hnot]
  have hinv : ∀ (j : ℕ) (hj : j ≤ P.H),
      let π := (ordPath j hj).1
      (∑ c : P.CostIdx π.depth, sol.mass π c = 1) ∧
      (∀ c : P.CostIdx π.depth, 0 < sol.mass π c →
        (P.costVal c : ℝ) ≤ ((π.depth : ℝ) * (P.h : ℝ)) * (B_star W + 4 * (P.ν : ℝ))) := by
    intro j
    induction j with
    | zero =>
      intro _
      dsimp only [ordPath]
      constructor
      · have h0 : (Finset.univ : Finset (P.CostIdx (DQNode.root P).depth)) =
            {⟨0, Nat.succ_pos _⟩} := by
          ext c
          have hc0 : c.1 = 0 := by
            have hlt := c.2
            change c.1 < 0 * P.maxLevelIdx + 1 at hlt
            omega
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext hc0
        change ∑ c : P.CostIdx (DQNode.root P).depth, sol.mass (DQNode.root P) c = 1
        rw [h0, Finset.sum_singleton]
        simpa using sol.root_mass ⟨0, Nat.succ_pos _⟩
      · intro c _
        have hc0 : c.1 = 0 := by
          have hlt := c.2
          change c.1 < 0 * P.maxLevelIdx + 1 at hlt
          omega
        change (P.costVal c : ℝ) ≤ ((0 : ℕ) : ℝ) * (P.h : ℝ) * (B_star W + 4 * (P.ν : ℝ))
        simp [DQParams.costVal, hc0]
    | succ k ih =>
      intro hk
      obtain ⟨hsum_k, hcost_k⟩ := ih (Nat.le_of_succ_le hk)
      let prev := ordPath k (Nat.le_of_succ_le hk)
      let prevInt : DQInternalNode P := ⟨prev.1, by rw [prev.2.1]; exact hk, by rw [prev.2.2]; exact P.hJ_pos⟩
      have hactive_eq : ∀ c : P.CostIdx prev.1.depth,
          P.activeCoeff b prev.1.depth c * sol.mass prev.1 c = sol.mass prev.1 c := by
        intro c
        rcases eq_or_lt_of_le (sol.mass_nonneg prev.1 c) with h0 | hpos
        · rw [← h0, mul_zero]
        · have hc_le := hcost_k c hpos
          have hact : P.activeCoeff b prev.1.depth c = 1 :=
            hno_exit prev.1.depth prev.1.depth_le_H c hc_le
          rw [hact, one_mul]
      have hlevel_ub : ∀ (c : P.CostIdx prev.1.depth) (v : P.LevelIdx),
          0 < ∑ x : X, sol.alloc prevInt qstar c v x →
          (P.levelVal v : ℝ) ≤ B_star W + 4 * (P.ν : ℝ) := by
        intro c v hp_pos
        let pQ : ℚ := ∑ x : X, sol.alloc prevInt qstar c v x
        let U : Simplex X :=
          { val := fun x => (sol.alloc prevInt qstar c v x : ℝ) / (pQ : ℝ)
            nonneg := fun x => div_nonneg (Rat.cast_nonneg.mpr (sol.alloc_nonneg prevInt qstar c v x))
              (Rat.cast_pos.mpr hp_pos).le
            sum_eq_one := by
              rw [← Finset.sum_div]
              have hcast : (∑ x : X, (sol.alloc prevInt qstar c v x : ℝ)) = (pQ : ℝ) := by
                dsimp only [pQ]; push_cast; rfl
              rw [hcast, div_self (Rat.cast_pos.mpr hp_pos).ne'] }
        have hU_core : U ∈ coreBalancedInputs W := by
          intro y hy
          have hbal := sol.col_balance prevInt qstar c v ⟨y, hy⟩
          have hbalR : kappa W * (∑ x : X, (suppMatQ W x y : ℝ) * (sol.alloc prevInt qstar c v x : ℝ)) =
              (pQ : ℝ) := by
            have hcast : ((kappaQ W * (∑ x : X, suppMatQ W x y * sol.alloc prevInt qstar c v x) : ℚ) : ℝ) =
                ((∑ x : X, sol.alloc prevInt qstar c v x : ℚ) : ℝ) := congr_arg Rat.cast hbal
            simpa [kappa, pQ, Rat.cast_sum, Rat.cast_mul] using hcast
          rw [colLoad_eq_sum_mul_suppMat]
          have hcol_rew : ∑ x : X, U x * (suppMatQ W x y : ℝ) =
              (∑ x : X, (suppMatQ W x y : ℝ) * (sol.alloc prevInt qstar c v x : ℝ)) / (pQ : ℝ) := by
            dsimp only [U]
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hcol_rew]
          have hκ_pos : 0 < kappa W := kappa_pos W
          have hpR_pos : (0 : ℝ) < (pQ : ℝ) := Rat.cast_pos.mpr hp_pos
          field_simp [hκ_pos.ne', hpR_pos.ne']
          linarith
        have hband := (abs_le.mp (sol.cost_band prevInt qstar c v)).1
        have hbandR : -((2 * P.ν : ℝ) * (pQ : ℝ)) ≤
            (∑ x : X, (P.dHatCoeff qstar x : ℝ) * (sol.alloc prevInt qstar c v x : ℝ)) -
            (P.levelVal v : ℝ) * (pQ : ℝ) := by
          have hcast : ((-(2 * P.ν * pQ) : ℚ) : ℝ) ≤
              (((∑ x : X, P.dHatCoeff qstar x * sol.alloc prevInt qstar c v x) - P.levelVal v * pQ : ℚ) : ℝ) :=
            Rat.cast_le.mpr hband
          simpa [Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_sum] using hcast
        have hdiv_band : (P.levelVal v : ℝ) - 2 * (P.ν : ℝ) ≤
            ∑ x : X, (P.dHatCoeff qstar x : ℝ) * U x := by
          have hpR_pos : (0 : ℝ) < (pQ : ℝ) := Rat.cast_pos.mpr hp_pos
          have hrew : ∑ x : X, (P.dHatCoeff qstar x : ℝ) * U x =
              (∑ x : X, (P.dHatCoeff qstar x : ℝ) * (sol.alloc prevInt qstar c v x : ℝ)) / (pQ : ℝ) := by
            dsimp only [U]
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hrew, le_div_iff₀ hpR_pos]
          linarith
        linarith [hdHat_ub U hU_core]
      dsimp only [ordPath]
      change (∑ c' : P.CostIdx (prev.1.depth + 1), sol.mass (prevInt.extendOrd qstar) c' = 1) ∧
        (∀ c' : P.CostIdx (prev.1.depth + 1), 0 < sol.mass (prevInt.extendOrd qstar) c' →
          (P.costVal c' : ℝ) ≤ (((prevInt.extendOrd qstar).depth : ℝ) * (P.h : ℝ)) * (B_star W + 4 * (P.ν : ℝ)))
      constructor
      · have hsum_ord : (∑ c' : P.CostIdx (prev.1.depth + 1), sol.mass (prevInt.extendOrd qstar) c') =
            ∑ c' : P.CostIdx (prev.1.depth + 1),
              ∑ c : P.CostIdx prev.1.depth, ∑ v : P.LevelIdx,
                if c.1 + v.1 = c'.1 then ∑ x : X, sol.alloc prevInt qstar c v x else 0 :=
          Finset.sum_congr rfl fun c' _ => sol.ord_trans prevInt qstar c'
        rw [hsum_ord, Finset.sum_comm]
        have hswap : (∑ c : P.CostIdx prev.1.depth, ∑ c' : P.CostIdx (prev.1.depth + 1),
            ∑ v : P.LevelIdx, if c.1 + v.1 = c'.1 then ∑ x : X, sol.alloc prevInt qstar c v x else 0) =
            ∑ c : P.CostIdx prev.1.depth, ∑ v : P.LevelIdx, ∑ x : X, sol.alloc prevInt qstar c v x := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hlt : c.1 + v.1 < (prev.1.depth + 1) * P.maxLevelIdx + 1 := by
            have hc := c.2
            have hv := v.2
            have : (prev.1.depth + 1) * P.maxLevelIdx = prev.1.depth * P.maxLevelIdx + P.maxLevelIdx :=
              Nat.add_one_mul _ _
            omega
          let cTarget : P.CostIdx (prev.1.depth + 1) := ⟨c.1 + v.1, hlt⟩
          rw [Finset.sum_eq_single cTarget]
          · simp [cTarget]
          · intro c' _ hne
            have hne' : c.1 + v.1 ≠ c'.1 := fun h => hne (Fin.ext h.symm)
            simp [hne']
          · intro h; exact (h (Finset.mem_univ cTarget)).elim
        rw [hswap]
        have hcons_all : ∀ c : P.CostIdx prev.1.depth,
            ∑ v : P.LevelIdx, ∑ x : X, sol.alloc prevInt qstar c v x = sol.mass prev.1 c := by
          intro c
          have hc := sol.mass_conserv prevInt qstar c
          simp only [Rat.cast_id] at hc
          exact hc.trans (hactive_eq c)
        simp_rw [hcons_all]
        exact hsum_k
      · intro c' hc'_pos
        rw [sol.ord_trans prevInt qstar c'] at hc'_pos
        have hex_cv : ∃ c : P.CostIdx prev.1.depth, ∃ v : P.LevelIdx,
            c.1 + v.1 = c'.1 ∧ 0 < ∑ x : X, sol.alloc prevInt qstar c v x := by
          by_contra hno
          push Not at hno
          have h0 : (∑ c : P.CostIdx prev.1.depth, ∑ v : P.LevelIdx,
              if c.1 + v.1 = c'.1 then ∑ x : X, sol.alloc prevInt qstar c v x else 0) = 0 := by
            refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun v _ => ?_
            split_ifs with hcv
            · exact le_antisymm (hno c v hcv) (Finset.sum_nonneg fun x _ => sol.alloc_nonneg prevInt qstar c v x)
            · rfl
          linarith
        obtain ⟨c, v, hcv, hp_pos⟩ := hex_cv
        have hmass_pos : 0 < sol.mass prev.1 c := by
          have hcons := sol.mass_conserv prevInt qstar c
          simp only [Rat.cast_id] at hcons
          change ∑ v : P.LevelIdx, ∑ x : X, sol.alloc prevInt qstar c v x =
            P.activeCoeff b prev.1.depth c * sol.mass prev.1 c at hcons
          rw [hactive_eq c] at hcons
          have hle : ∑ x : X, sol.alloc prevInt qstar c v x ≤
              ∑ v' : P.LevelIdx, ∑ x : X, sol.alloc prevInt qstar c v' x :=
            Finset.single_le_sum (fun v' _ => Finset.sum_nonneg fun x _ => sol.alloc_nonneg prevInt qstar c v' x)
              (Finset.mem_univ v)
          linarith
        have hc_le := hcost_k c hmass_pos
        have hv_le := hlevel_ub c v hp_pos
        have hcost_add : (P.costVal c' : ℝ) = (P.costVal c : ℝ) + (P.h : ℝ) * (P.levelVal v : ℝ) := by
          have hcvR : (c'.1 : ℝ) = (c.1 : ℝ) + (v.1 : ℝ) := by exact_mod_cast hcv.symm
          simp only [DQParams.costVal, DQParams.levelVal, Rat.cast_mul, Rat.cast_natCast]
          rw [hcvR]
          ring
        have hh_nn : (0 : ℝ) ≤ (P.h : ℝ) := Rat.cast_nonneg.mpr P.h_pos.le
        have hmul_v := mul_le_mul_of_nonneg_left hv_le hh_nn
        have hd_eq : (((prevInt.extendOrd qstar).depth : ℕ) : ℝ) = (prev.1.depth : ℝ) + 1 := by
          change ((prev.1.depth + 1 : ℕ) : ℝ) = (prev.1.depth : ℝ) + 1
          push_cast; rfl
        rw [hcost_add, hd_eq]
        linarith
  -- At horizon `j = P.H`, total active mass is `1`, contradicting terminal cap `≤ P.a_plus < 1`.
  obtain ⟨hsum_H, hcost_H⟩ := hinv P.H le_rfl
  let leaf : DQHorizonLeaf P := ⟨(ordPath P.H le_rfl).1, (ordPath P.H le_rfl).2.1,
    by rw [(ordPath P.H le_rfl).2.2]; exact P.hJ_pos⟩
  have hterm := sol.term_cap leaf
  simp only [Rat.cast_id] at hterm
  have hact_H : ∀ c : P.CostIdx leaf.1.depth,
      P.activeCoeff b leaf.1.depth c * sol.mass leaf.1 c = sol.mass leaf.1 c := by
    intro c
    rcases eq_or_lt_of_le (sol.mass_nonneg leaf.1 c) with h0 | hpos
    · rw [← h0, mul_zero]
    · have h1 := hno_exit leaf.1.depth leaf.1.depth_le_H c (hcost_H c hpos)
      rw [h1, one_mul]
  simp_rw [hact_H] at hterm
  rw [hsum_H] at hterm
  have h1_le_ap : (1 : ℝ) ≤ (P.a_plus : ℝ) := by exact_mod_cast hterm
  linarith [P.a_plus_lt_one]

/-! ### 6. Existence of Valid `DQParams W e` (`exists_DQParams`, Catch #2) -/

private lemma exists_rat_grid_optOutput {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ν : ℚ} (hν : 0 < ν) :
    ∃ (N : ℕ) (_ : 0 < N) (gridQ : Fin N → SimplexQ Y),
      (∀ q : Fin N, (gridQ q).toSimplex ∈ optOutputDists W) ∧
      (∀ q : Fin N, ∀ y ∈ activeOptimalOutputs W, 0 < gridQ q y) ∧
      (∀ Q ∈ optOutputDists W, ∃ q : Fin N,
        ∀ U ∈ coreBalancedInputs W, |divCost W U Q - divCost W U (gridQ q).toSimplex| ≤ (ν : ℝ)) := by
  classical
  have hνR : (0 : ℝ) < (ν : ℝ) := Rat.cast_pos.mpr hν
  obtain ⟨δ, hδ_pos, hδ_eq⟩ := divCost_uniform_equicontinuous W hνR
  obtain ⟨qInt, hqInt0, hqInt1, _, hqInt_mem, hqInt_supp⟩ := exists_rat_interior_optOutput W
  let QInt : Simplex Y := Simplex.ofRat qInt hqInt0 hqInt1
  -- For every `Q ∈ 𝒬`, find a rational `q ∈ 𝒬` strictly positive on `Y_*` within `ℓ_∞`-distance `< δ`.
  let QSetVec : Set (Y → ℝ) :=
    { q | (∀ y, 0 ≤ q y) ∧ (∑ y : Y, q y = 1) ∧ ∀ x : X, 1 / kappa W ≤ rowSuppMass W q x }
  have hex_near : ∀ Q ∈ QSetVec, ∃ q : SimplexQ Y,
      q.toSimplex ∈ optOutputDists W ∧
      (∀ y ∈ activeOptimalOutputs W, 0 < q y) ∧
      (∀ y : Y, |Q y - (q y : ℝ)| < δ) := by
    intro Q hQ
    let Qs : Simplex Y := ⟨Q, hQ.1, hQ.2.1⟩
    have hQs_mem : Qs ∈ optOutputDists W := hQ.2.2
    let t : ℝ := min (1 / 2) (δ / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let Q' : Simplex Y :=
      { val := fun y => (1 - t) * Qs y + t * QInt y
        nonneg := fun y => add_nonneg (mul_nonneg (by linarith) (Qs.nonneg y))
          (mul_nonneg ht_pos.le (QInt.nonneg y))
        sum_eq_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Qs.sum_eq_one, QInt.sum_eq_one]
          ring }
    have hQ'_mem : Q' ∈ optOutputDists W := by
      intro x
      have hrew : rowSuppMass W Q' x = (1 - t) * rowSuppMass W Qs x + t * rowSuppMass W QInt x := by
        unfold rowSuppMass
        dsimp only [Q']
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left (hQs_mem x) (by linarith : 0 ≤ 1 - t)
      have h2 := mul_le_mul_of_nonneg_left (hqInt_mem x) ht_pos.le
      linarith
    have hQ'_near : ∀ y : Y, |Qs y - Q' y| ≤ δ / 4 := by
      intro y
      have hdiff : Qs y - Q' y = t * (Qs y - QInt y) := by dsimp only [Q']; ring
      rw [hdiff, abs_mul, abs_of_pos ht_pos]
      have habs1 : |Qs y - QInt y| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [Qs.nonneg y, QInt.le_one y], by linarith [Qs.le_one y, QInt.nonneg y]⟩
      calc t * |Qs y - QInt y| ≤ t * 1 := mul_le_mul_of_nonneg_left habs1 ht_pos.le
        _ = t := mul_one t
        _ ≤ δ / 4 := min_le_right _ _
    obtain ⟨η, hη_posR, hη_lt⟩ := exists_rat_btwn (div_pos hδ_pos (by norm_num : (0 : ℝ) < 4))
    have hη_pos : 0 < η := Rat.cast_pos.mp hη_posR
    -- Construct rational box `[lo y, hi y]` around `Q' y` with `0 < lo y` on `Y_*`.
    have hbox_ex : ∀ y : Y, ∃ p : ℚ × ℚ,
        (y ∈ activeOptimalOutputs W → 0 < p.1) ∧
        (p.1 : ℝ) ≤ Q' y ∧ Q' y ≤ (p.2 : ℝ) ∧
        (p.2 : ℝ) - (p.1 : ℝ) < δ / 2 := by
      intro y
      by_cases hy : y ∈ activeOptimalOutputs W
      · have hQ'y_pos : 0 < Q' y := by
          have hqInt_pos : 0 < QInt y := Rat.cast_pos.mpr ((hqInt_supp y).mpr hy)
          have h1 : 0 ≤ (1 - t) * Qs y := mul_nonneg (by linarith) (Qs.nonneg y)
          dsimp only [Q']
          linarith [mul_pos ht_pos hqInt_pos]
        have hlo_lt : max (0 : ℝ) (Q' y - (η : ℝ)) < Q' y :=
          max_lt hQ'y_pos (by linarith)
        obtain ⟨lo, hlo1, hlo2⟩ := exists_rat_btwn hlo_lt
        obtain ⟨hi, hhi1, hhi2⟩ := exists_rat_btwn (by linarith : Q' y < Q' y + (η : ℝ))
        refine ⟨(lo, hi), ?_, hlo2.le, hhi1.le, ?_⟩
        · intro _
          exact Rat.cast_pos.mp (lt_of_le_of_lt (le_max_left _ _) hlo1)
        · have hlo_gt : Q' y - (η : ℝ) < (lo : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlo1
          linarith
      · have hQ'y0 : Q' y = 0 := optOutput_eq_zero_of_not_mem_activeOptimalOutputs W hQ'_mem hy
        refine ⟨(0, 0), fun h => (hy h).elim, ?_, ?_, ?_⟩
        · simp [hQ'y0]
        · simp [hQ'y0]
        · simp; linarith
    choose box hbox_pos hbox_lo hbox_hi hbox_width using hbox_ex
    let A : (X ⊕ (Y ⊕ Y)) ⊕ (Unit ⊕ Unit) → Y → ℚ
      | Sum.inl (Sum.inl x) => fun y => -suppMatQ W x y
      | Sum.inl (Sum.inr (Sum.inl y₀)) => fun y => if y = y₀ then -1 else 0
      | Sum.inl (Sum.inr (Sum.inr y₀)) => fun y => if y = y₀ then 1 else 0
      | Sum.inr (Sum.inl ()) => fun _ => 1
      | Sum.inr (Sum.inr ()) => fun _ => -1
    let bVec : (X ⊕ (Y ⊕ Y)) ⊕ (Unit ⊕ Unit) → ℚ
      | Sum.inl (Sum.inl _) => -invKappaQ W
      | Sum.inl (Sum.inr (Sum.inl y₀)) => -(box y₀).1
      | Sum.inl (Sum.inr (Sum.inr y₀)) => (box y₀).2
      | Sum.inr (Sum.inl ()) => 1
      | Sum.inr (Sum.inr ()) => -1
    have hReal : ∃ qR : Y → ℝ, (∀ y, 0 ≤ qR y) ∧
        ∀ i, ∑ y, (A i y : ℝ) * qR y ≤ (bVec i : ℝ) := by
      refine ⟨Q', Q'.nonneg, ?_⟩
      rintro ((x | y₀ | y₀) | (⟨⟩ | ⟨⟩))
      · simp only [A, bVec, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
        have hx := hQ'_mem x
        rw [rowSuppMass_eq_sum_mul_suppMat, one_div_kappa_eq_invKappaQ] at hx
        linarith
      · dsimp only [A, bVec]
        have hsum : (∑ y : Y, ((if y = y₀ then (-1 : ℚ) else 0 : ℚ) : ℝ) * Q' y) = -Q' y₀ := by
          rw [Finset.sum_eq_single y₀]
          · simp
          · intro y _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ y₀)).elim
        rw [hsum, Rat.cast_neg]
        linarith [hbox_lo y₀]
      · dsimp only [A, bVec]
        have hsum : (∑ y : Y, ((if y = y₀ then (1 : ℚ) else 0 : ℚ) : ℝ) * Q' y) = Q' y₀ := by
          rw [Finset.sum_eq_single y₀]
          · simp
          · intro y _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ y₀)).elim
        rw [hsum]
        exact hbox_hi y₀
      · simpa [A, bVec] using Q'.sum_eq_one.le
      · simp only [A, bVec, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, Finset.sum_neg_distrib,
          Q'.sum_eq_one, le_refl]
    obtain ⟨q, hq0, hqA⟩ := (RatLP.rat_iff_real_feasible_fintype A bVec).mpr hReal
    have hq1 : ∑ y : Y, q y = 1 := by
      have h1 := hqA (Sum.inr (Sum.inl ()))
      have h2 := hqA (Sum.inr (Sum.inr ()))
      simp only [A, bVec, one_mul, neg_mul, Finset.sum_neg_distrib] at h1 h2
      linarith
    let qS : SimplexQ Y := ⟨q, hq0, hq1⟩
    have hq_mem : qS.toSimplex ∈ optOutputDists W := by
      intro x
      have hx := hqA (Sum.inl (Sum.inl x))
      simp only [A, bVec, neg_mul, Finset.sum_neg_distrib] at hx
      rw [rowSuppMass_eq_sum_mul_suppMat, one_div_kappa_eq_invKappaQ]
      have hcast : (invKappaQ W : ℝ) ≤ ((∑ y : Y, suppMatQ W x y * q y : ℚ) : ℝ) :=
        Rat.cast_le.mpr (by linarith)
      simpa [qS, Rat.cast_sum, Rat.cast_mul] using hcast
    have hq_lo : ∀ y₀ : Y, (box y₀).1 ≤ q y₀ := by
      intro y₀
      have hy := hqA (Sum.inl (Sum.inr (Sum.inl y₀)))
      change (∑ y : Y, (if y = y₀ then (-1 : ℚ) else 0) * q y) ≤ -(box y₀).1 at hy
      have hsum : (∑ y : Y, (if y = y₀ then (-1 : ℚ) else 0) * q y) = -q y₀ := by
        rw [Finset.sum_eq_single y₀]
        · simp
        · intro y _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ y₀)).elim
      rw [hsum] at hy
      linarith
    have hq_hi : ∀ y₀ : Y, q y₀ ≤ (box y₀).2 := by
      intro y₀
      have hy := hqA (Sum.inl (Sum.inr (Sum.inr y₀)))
      change (∑ y : Y, (if y = y₀ then (1 : ℚ) else 0) * q y) ≤ (box y₀).2 at hy
      have hsum : (∑ y : Y, (if y = y₀ then (1 : ℚ) else 0) * q y) = q y₀ := by
        rw [Finset.sum_eq_single y₀]
        · simp
        · intro y _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ y₀)).elim
      rw [hsum] at hy
      exact hy
    refine ⟨qS, hq_mem, fun y hy => lt_of_lt_of_le (hbox_pos y hy) (hq_lo y), fun y => ?_⟩
    have hnear' : |Q' y - (q y : ℝ)| < δ / 2 := by
      have h1 : ((box y).1 : ℝ) ≤ (q y : ℝ) := Rat.cast_le.mpr (hq_lo y)
      have h2 : (q y : ℝ) ≤ ((box y).2 : ℝ) := Rat.cast_le.mpr (hq_hi y)
      rw [abs_lt]
      constructor <;> linarith [hbox_lo y, hbox_hi y, hbox_width y]
    have htri : |Q y - (q y : ℝ)| ≤ |Qs y - Q' y| + |Q' y - (q y : ℝ)| := by
      have hrew : Q y - (q y : ℝ) = (Qs y - Q' y) + (Q' y - (q y : ℝ)) := by dsimp only [Qs]; ring
      rw [hrew]
      exact abs_add_le _ _
    linarith [hQ'_near y]
  -- Open cover of compact `QSetVec` by `δ`-sup-norm balls centered at the rational points `q_Q`.
  let Uopen : { Q : Y → ℝ // Q ∈ QSetVec } → Set (Y → ℝ) := fun Q =>
    { Q' | ∀ y : Y, |Q' y - ((Classical.choose (hex_near Q.1 Q.2) y : ℚ) : ℝ)| < δ }
  have hU_open : ∀ Q : { Q : Y → ℝ // Q ∈ QSetVec }, IsOpen (Uopen Q) := by
    intro Q
    have hEq : Uopen Q = ⋂ y : Y, { Q' : Y → ℝ |
        |Q' y - ((Classical.choose (hex_near Q.1 Q.2) y : ℚ) : ℝ)| < δ } := by
      ext Q'; simp [Uopen]
    rw [hEq]
    refine isOpen_iInter_of_finite fun y => ?_
    exact isOpen_lt ((continuous_apply y).sub continuous_const).abs continuous_const
  have hcover : QSetVec ⊆ ⋃ Q : { Q : Y → ℝ // Q ∈ QSetVec }, Uopen Q := by
    intro Q hQ
    rw [Set.mem_iUnion]
    exact ⟨⟨Q, hQ⟩, (Classical.choose_spec (hex_near Q hQ)).2.2⟩
  have hQSet_comp : IsCompact QSetVec := by
    have hEq : QSetVec =
        { q : Y → ℝ | (∀ y, 0 ≤ q y) ∧ ∑ y : Y, q y = 1 } ∩
        ⋂ x : X, { q : Y → ℝ | 1 / kappa W ≤ rowSuppMass W q x } := by
      ext q; simp [QSetVec, and_assoc]
    rw [hEq]
    refine isCompact_simplexSet.inter_right (isClosed_iInter fun x => ?_)
    have hcont : Continuous (fun q : Y → ℝ => rowSuppMass W q x) := by
      unfold rowSuppMass
      have hsum_cont : ∀ s : Finset Y, Continuous (fun q : Y → ℝ => ∑ y ∈ s, q y) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert y t hy ih =>
          have hfun : (fun q : Y → ℝ => ∑ y' ∈ insert y t, q y') = fun q => q y + ∑ y' ∈ t, q y' := by
            funext q; exact Finset.sum_insert hy
          rw [hfun]
          exact (continuous_apply y).add ih
      exact hsum_cont (W.supp x)
    exact isClosed_le continuous_const hcont
  obtain ⟨tFin, htCover⟩ := hQSet_comp.elim_finite_subcover Uopen hU_open hcover
  have htFin_ne : tFin.Nonempty := by
    obtain ⟨Q₀, hQ₀⟩ := optOutputDists_nonempty W
    have hmem : Q₀.val ∈ ⋃ Q ∈ tFin, Uopen Q := htCover ⟨Q₀.nonneg, Q₀.sum_eq_one, hQ₀⟩
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨Q, hQt, _⟩ := hmem
    exact ⟨Q, hQt⟩
  let eqGrid : Fin tFin.card ≃ tFin := (Fintype.equivFinOfCardEq (by simp)).symm
  let gridQ : Fin tFin.card → SimplexQ Y := fun i =>
    Classical.choose (hex_near (eqGrid i).1.1 (eqGrid i).1.2)
  refine ⟨tFin.card, htFin_ne.card_pos, gridQ, ?_, ?_, ?_⟩
  · intro i
    exact (Classical.choose_spec (hex_near (eqGrid i).1.1 (eqGrid i).1.2)).1
  · intro i y hy
    exact (Classical.choose_spec (hex_near (eqGrid i).1.1 (eqGrid i).1.2)).2.1 y hy
  · intro Q hQ
    have hmem : Q.val ∈ ⋃ Q' ∈ tFin, Uopen Q' := htCover ⟨Q.nonneg, Q.sum_eq_one, hQ⟩
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨Q', hQ't, hQ'ball⟩ := hmem
    let i : Fin tFin.card := eqGrid.symm ⟨Q', hQ't⟩
    have hgrid_eq : gridQ i = Classical.choose (hex_near Q'.1 Q'.2) := by
      dsimp only [gridQ, i]
      rw [Equiv.apply_symm_apply]
    refine ⟨i, fun U hU => ?_⟩
    have hdist : ∀ y : Y, |Q y - (gridQ i).toSimplex y| < δ := by
      intro y
      rw [hgrid_eq]
      exact hQ'ball y
    have hgi_mem : (gridQ i).toSimplex ∈ optOutputDists W :=
      (Classical.choose_spec (hex_near (eqGrid i).1.1 (eqGrid i).1.2)).1
    exact hδ_eq hQ hgi_mem hdist hU

/-- **Catch #2 (`exists_DQParams`)**:
    For every DMC `W` with `2 ≤ disjointSupportCount W < kappa W`, every rational `0 < e < 1/100`,
    and any constant-multiple converse threshold `(S₀, hDM)`, there exists a valid `DQParams W e`. -/
theorem exists_DQParams {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W)
    (hκ : (disjointSupportCount W : ℝ) < kappa W)
    (e : ℚ) (he_pos : 0 < e) (he_small : e < 1 / 100)
    (S₀ : ℕ) (hDM : ∃ N₀ : ℕ, ∀ j ≥ N₀, ∀ M : ℕ,
      (S₀ : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M) :
    Nonempty (DQParams W e) := by
  classical
  have heR : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr he_pos
  have hα_pos : 0 < alphaPack W := alphaPack_pos W hr
  have hα_lt1 : alphaPack W < 1 := alphaPack_lt_one W hκ
  -- 1. `C_int`
  let C_int : ℕ := Nat.floor ((10 : ℝ) + (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) + W.L + R0 W) + 1
  have hC_int : (10 : ℝ) + (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) + W.L + R0 W < (C_int : ℝ) := by
    simpa [C_int] using Nat.lt_floor_add_one
      ((10 : ℝ) + (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) + W.L + R0 W)
  have hC_ge10 : (10 : ℚ) < (C_int : ℚ) := by
    have hR : (10 : ℝ) < (C_int : ℝ) := by
      linarith [hC_int, W.L_nonneg, R0_nonneg W,
        Nat.cast_nonneg (α := ℝ) (Fintype.card X), Nat.cast_nonneg (α := ℝ) (Fintype.card Y)]
    exact_mod_cast hR
  have hC_posQ : (0 : ℚ) < (C_int : ℚ) := by linarith
  -- 2. `B_minus`
  have hB_ex : ∃ B_minus : ℚ, 0 ≤ B_minus ∧
      (B_minus : ℝ) ≤ spherePackingReal W (R0 W) ∧
      spherePackingReal W (R0 W) ≤ (B_minus : ℝ) + (e : ℝ) := by
    by_cases hB0 : spherePackingReal W (R0 W) ≤ (e : ℝ)
    · exact ⟨0, le_rfl, by simpa using spherePackingReal_nonneg W (R0 W), by simpa using hB0⟩
    · push Not at hB0
      have hlt : spherePackingReal W (R0 W) - (e : ℝ) < spherePackingReal W (R0 W) := by linarith
      obtain ⟨B_minus, hBm1, hBm2⟩ := exists_rat_btwn hlt
      have hBm_nn : 0 ≤ B_minus := by
        have hR : (0 : ℝ) ≤ (B_minus : ℝ) := by linarith
        exact_mod_cast hR
      exact ⟨B_minus, hBm_nn, hBm2.le, by linarith⟩
  obtain ⟨B_minus, hB_nonneg, hB_le, hB_approx⟩ := hB_ex
  -- 3. `S_int`
  let S_int : ℕ := max 3 (S₀ + 1)
  have hS_ge : 3 ≤ S_int := le_max_left _ _
  have hS_posQ : (0 : ℚ) < (S_int : ℚ) := Nat.cast_pos.mpr (by omega)
  have hS_DM : ∃ N₀ : ℕ, ∀ j ≥ N₀, ∀ M : ℕ,
      ((S_int - 1 : ℕ) : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M := by
    obtain ⟨N₀, hN₀⟩ := hDM
    refine ⟨N₀, fun j hj M hM => hN₀ j hj M ?_⟩
    have hle : S₀ ≤ S_int - 1 := by
      have : S₀ + 1 ≤ S_int := le_max_right _ _
      omega
    have hleR : (S₀ : ℝ) ≤ ((S_int - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
    exact (mul_le_mul_of_nonneg_right hleR (pow_nonneg (kappa_pos W).le j)).trans hM
  -- 4. `U0, δ0` from `SupportGeom.exists_rat_slack_optInput`
  obtain ⟨p0, hp0, hp1, δ0, hδ0_pos, hδ0_le, _, hU0_Pi, hU0_slack'⟩ := exists_rat_slack_optInput W
  let U0 : SimplexQ X := ⟨p0, hp0, hp1⟩
  have hU0_slack : ∀ y ∈ ZCols W, kappaQ W * (∑ x : X, U0 x * suppMatQ W x y) ≤ 1 - δ0 :=
    fun y hy => hU0_slack' y ((mem_ZCols_iff W y).mp hy)
  -- 5. `a0, ω, u, a_plus`
  obtain ⟨a0, ha0_posR, ha0_lt⟩ := exists_rat_btwn hα_pos
  have ha0_pos : 0 < a0 := Rat.cast_pos.mp ha0_posR
  let θq : ℚ := e / (10 * (C_int : ℚ))
  let ellq : ℚ := θq * δ0
  have hθ_pos : 0 < θq := div_pos he_pos (by linarith)
  have hθ_lt1 : θq < 1 := by
    dsimp only [θq]
    rw [div_lt_one (by linarith : (0 : ℚ) < 10 * (C_int : ℚ))]
    linarith
  have hell_pos : 0 < ellq := mul_pos hθ_pos hδ0_pos
  have hell_lt1 : ellq < 1 := by
    have h1 : θq * δ0 ≤ θq * 1 := mul_le_mul_of_nonneg_left hδ0_le hθ_pos.le
    linarith
  let ω : ℚ := ellq * a0 / (200 * kappaQ W)
  have hκq_pos : 0 < kappaQ W := kappaQ_pos W
  have hω_pos : 0 < ω := div_pos (mul_pos hell_pos ha0_pos) (by positivity)
  have hω_lt : ω < ellq * a0 / (100 * kappaQ W) := by
    dsimp only [ω]
    have hnum : 0 < ellq * a0 := mul_pos hell_pos ha0_pos
    exact div_lt_div_of_pos_left hnum (by positivity) (by linarith)
  have hu_bound_pos : 0 < min (((ω * a0 / 100 : ℚ) : ℝ)) ((1 - alphaPack W) / 10) :=
    lt_min (Rat.cast_pos.mpr (by positivity)) (by linarith)
  obtain ⟨u, hu_posR, hu_lt_min⟩ := exists_rat_btwn hu_bound_pos
  have hu_pos : 0 < u := Rat.cast_pos.mp hu_posR
  have hu_lt1 : u < ω * a0 / 100 := Rat.cast_lt.mp (lt_of_lt_of_le hu_lt_min (min_le_left _ _))
  have hu_lt2 : (u : ℝ) < (1 - alphaPack W) / 10 := lt_of_lt_of_le hu_lt_min (min_le_right _ _)
  obtain ⟨a_plus, ha_plus_gt, ha_plus_lt⟩ := exists_rat_btwn (by linarith : alphaPack W < alphaPack W + (u : ℝ))
  -- 6. `J, ν, H`
  let lamq : ℚ := 1 - ellq
  have hlam_pos : 0 < lamq := sub_pos.mpr hell_lt1
  have hlam_lt1 : lamq < 1 := sub_lt_self 1 hell_pos
  obtain ⟨J₀, hJ₀⟩ := exists_pow_lt_of_lt_one (x := a0 / (8 * (S_int : ℚ))) (y := lamq)
    (div_pos ha0_pos (by positivity)) hlam_lt1
  let J : ℕ := J₀ + 1
  have hJ_pos : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le J₀)
  have hJ_decay : 2 * (S_int : ℚ) * lamq ^ J ≤ a0 / 4 := by
    have hpow_le : lamq ^ J ≤ lamq ^ J₀ := by
      rw [show J = J₀ + 1 from rfl, pow_succ]
      have h1 := mul_le_mul_of_nonneg_left hlam_lt1.le (pow_nonneg hlam_pos.le J₀)
      linarith
    have hlt : lamq ^ J < a0 / (8 * (S_int : ℚ)) := lt_of_le_of_lt hpow_le hJ₀
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℚ) < 8 * (S_int : ℚ))).mp hlt
    linarith
  let ν : ℚ := min (e / 10) (u * e ^ 2 / (20 * (kappaQ W) ^ J * (S_int : ℚ) * (C_int : ℚ)))
  have hν_pos : 0 < ν := lt_min (by positivity) (by positivity)
  have hν_le : ν ≤ e / 10 := min_le_left _ _
  have hν_half : (kappaQ W) ^ J * (S_int : ℚ) * (10 * (C_int : ℚ) * ν) ≤ u * e ^ 2 / 2 := by
    have hle2 : ν ≤ u * e ^ 2 / (20 * (kappaQ W) ^ J * (S_int : ℚ) * (C_int : ℚ)) := min_le_right _ _
    have hden_pos : (0 : ℚ) < 20 * (kappaQ W) ^ J * (S_int : ℚ) * (C_int : ℚ) := by positivity
    have hmul := (le_div_iff₀ hden_pos).mp hle2
    linarith
  let hReq1 : ℚ := (C_int : ℚ) * ((J + 1 : ℕ) : ℚ) / e
  let hReq2 : ℚ := (kappaQ W) ^ J * (S_int : ℚ) * ((C_int : ℚ) ^ 2) / (u * e ^ 2 / 2)
  let H : ℕ := max (J + 1) (max (Nat.ceil hReq1) (Nat.ceil hReq2))
  have hH_gt : J < H := lt_of_lt_of_le (Nat.lt_succ_self J) (le_max_left _ _)
  have hH_posQ : (0 : ℚ) < (H : ℚ) := Nat.cast_pos.mpr (by omega)
  have hDQ2_a : (C_int : ℚ) * ((J + 1 : ℕ) : ℚ) * (1 / (H : ℚ)) ≤ e := by
    have hH1 : hReq1 ≤ (H : ℚ) := (Nat.le_ceil hReq1).trans
      (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    dsimp only [hReq1] at hH1
    have hmul := (div_le_iff₀ he_pos).mp hH1
    rw [mul_one_div, div_le_iff₀ hH_posQ]
    linarith
  have hDQ2_b : (kappaQ W) ^ J * (S_int : ℚ) *
      (10 * (C_int : ℚ) * ν + ((C_int : ℚ) ^ 2) * (1 / (H : ℚ))) ≤ u * e ^ 2 := by
    have hH2 : hReq2 ≤ (H : ℚ) := (Nat.le_ceil hReq2).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    dsimp only [hReq2] at hH2
    have hden2 : (0 : ℚ) < u * e ^ 2 / 2 := by positivity
    have hmul := (div_le_iff₀ hden2).mp hH2
    have hsec : (kappaQ W) ^ J * (S_int : ℚ) * (((C_int : ℚ) ^ 2) * (1 / (H : ℚ))) ≤ u * e ^ 2 / 2 := by
      have hrew : (kappaQ W) ^ J * (S_int : ℚ) * (((C_int : ℚ) ^ 2) * (1 / (H : ℚ))) =
          ((kappaQ W) ^ J * (S_int : ℚ) * ((C_int : ℚ) ^ 2)) / (H : ℚ) := by ring
      rw [hrew, div_le_iff₀ hH_posQ]
      linarith
    linarith
  -- 7. Finite rational grid `𝒩 ⊂ 𝒬` strictly positive on `Y_*` and rational linear `dHatCoeff`
  obtain ⟨gridSize, hGrid_pos, gridQ, hGrid_QSet, hGrid_pos_YStar, hGrid_net⟩ :=
    exists_rat_grid_optOutput W hν_pos
  have hdHat_ex : ∀ (q : Fin gridSize) (x : X), ∃ c : ℚ,
      |(c : ℝ) - klDivFun (tiltedKernel W (gridQ q).toSimplex x) (W.prob x)| ≤ (ν : ℝ) := by
    intro q x
    let target : ℝ := klDivFun (tiltedKernel W (gridQ q).toSimplex x) (W.prob x)
    have hνR : (0 : ℝ) < (ν : ℝ) := Rat.cast_pos.mpr hν_pos
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (by linarith : target - (ν : ℝ) < target + (ν : ℝ))
    refine ⟨c, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose dHatCoeff hdHat_coord using hdHat_ex
  have hdHat_approx : ∀ q : Fin gridSize, ∀ U ∈ coreBalancedInputs W,
      |(∑ x : X, (dHatCoeff q x : ℝ) * U x) - divCost W U (gridQ q).toSimplex| ≤ (ν : ℝ) := by
    intro q U _
    unfold divCost
    have hsub : (∑ x : X, (dHatCoeff q x : ℝ) * U x) -
        (∑ x : X, U x * klDivFun (tiltedKernel W (gridQ q).toSimplex x) (W.prob x)) =
        ∑ x : X, U x * ((dHatCoeff q x : ℝ) - klDivFun (tiltedKernel W (gridQ q).toSimplex x) (W.prob x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsub]
    calc |∑ x : X, U x * ((dHatCoeff q x : ℝ) - klDivFun (tiltedKernel W (gridQ q).toSimplex x) (W.prob x))|
        ≤ ∑ x : X, |U x * ((dHatCoeff q x : ℝ) - klDivFun (tiltedKernel W (gridQ q).toSimplex x) (W.prob x))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : X, U x * (ν : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (U.nonneg x)]
          exact mul_le_mul_of_nonneg_left (hdHat_coord q x) (U.nonneg x)
      _ = (ν : ℝ) := by rw [← Finset.sum_mul, U.sum_eq_one, one_mul]
  exact ⟨{
    he_pos := he_pos
    he_small := he_small
    C_int := C_int
    hC_int := hC_int
    B_minus := B_minus
    hB_nonneg := hB_nonneg
    hB_le := hB_le
    hB_approx := hB_approx
    S_int := S_int
    hS_ge := hS_ge
    hS_DM := hS_DM
    U0 := U0
    δ0 := δ0
    hδ0_pos := hδ0_pos
    hδ0_le := hδ0_le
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
    gridSize := gridSize
    hGrid_pos := hGrid_pos
    gridQ := gridQ
    hGrid_QSet := hGrid_QSet
    hGrid_pos_YStar := hGrid_pos_YStar
    hGrid_net := hGrid_net
    dHatCoeff := dHatCoeff
    hdHat_approx := hdHat_approx }⟩

end FeedbackDMC.TrackD
