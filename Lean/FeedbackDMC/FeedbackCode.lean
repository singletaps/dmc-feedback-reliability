module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push

/-!
# Operational Model of Finite DMCs with Causal Noiseless Feedback

Shared operational primitives used across all four formalization tracks:
- Probability simplices (`Simplex`) and general finite DMCs (`DMC`)
- Channel smoothing `DMC.smooth` and active-column trimming `DMC.trimZeroCols`
- Causal deterministic feedback encoders/codes (`FeedbackEncoder`, `FeedbackCode`)
  and `ℓ`-delayed feedback encoders (`DelayedFeedbackEncoder`)
- Path probabilities, causal suffix marginalization (`causal_suffix_sum_one`),
  ML decoding optimality (`ml_decoding_le`, `exists_ml_decoder`), finite attainment
  of `optAvgErr` / `optMaxErr`, deletion monotonicity, Markov expurgation,
  trimZeroCols invariance, and randomized coding equivalence (`avgErr_rand_ge_det`)
- Normalized real and `ENNReal` exponents (`expAvReal`, `expMaxReal`, `errorExponent`,
  `expAv`, `expMax`) and exact message count `exactMsgCount n R = ⌈exp(n R)⌉`
- Code-tree DP operators (`g_unnorm`, `g_n`, `T_unnorm`, `T_n`, `U_n`, `totalMass`)
  and exact DP bridge `U_n_eq_rate_sub_expAvReal` for strictly positive DMCs.
-/

@[expose] public section

namespace FeedbackDMC

open Finset BigOperators

/-! ### 1. Probability Simplices -/

/-- Probability simplex on a finite type `α`. -/
structure Simplex (α : Type*) [Fintype α] where
  val : α → ℝ
  nonneg : ∀ a, 0 ≤ val a
  sum_eq_one : ∑ a, val a = 1

namespace Simplex

variable {α : Type*} [Fintype α]

instance : CoeFun (Simplex α) (fun _ => α → ℝ) := ⟨Simplex.val⟩

@[ext]
lemma ext {p q : Simplex α} (h : ∀ a, p a = q a) : p = q := by
  cases p; cases q; simp only [mk.injEq]; funext a; exact h a

lemma le_one (p : Simplex α) (a : α) : p a ≤ 1 := by
  have h := Finset.single_le_sum (fun x _ => p.nonneg x) (Finset.mem_univ a)
  linarith [p.sum_eq_one]

/-- Pure point-mass distribution at `a`. -/
noncomputable def pure [DecidableEq α] (a : α) : Simplex α where
  val x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Uniform distribution on a finite nonempty type. -/
noncomputable def uniform [Nonempty α] : Simplex α where
  val _ := (1 : ℝ) / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, hpos]

end Simplex

/-! ### 2. Finite Discrete Memoryless Channels -/

/-- Finite discrete memoryless channel `W(y | x)`.
    Zero transitions and all-zero output columns are both permitted. -/
structure DMC (X Y : Type*) [Fintype X] [Fintype Y] where
  prob : X → Y → ℝ
  nonneg : ∀ x y, 0 ≤ prob x y
  row_sum : ∀ x, ∑ y, prob x y = 1

namespace DMC

variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma prob_le_one (W : DMC X Y) (x : X) (y : Y) : W.prob x y ≤ 1 := by
  have h := Finset.single_le_sum (fun y' _ => W.nonneg x y') (Finset.mem_univ y)
  linarith [W.row_sum x]

/-- Positive support of row `x`: `S_x = {y | W(y | x) > 0}`. -/
noncomputable def supp (W : DMC X Y) (x : X) : Finset Y := by
  classical
  exact Finset.univ.filter (fun y => 0 < W.prob x y)

lemma mem_supp_iff (W : DMC X Y) (x : X) (y : Y) : y ∈ W.supp x ↔ 0 < W.prob x y := by
  classical
  simp [supp]

lemma supp_nonempty (W : DMC X Y) (x : X) : (W.supp x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ y : Y, W.prob x y = 0 := by
    intro y
    have hy : y ∉ W.supp x := by rw [h]; exact Finset.notMem_empty y
    rw [mem_supp_iff, not_lt] at hy
    exact le_antisymm hy (W.nonneg x y)
  have hsum : ∑ y : Y, W.prob x y = 0 := Finset.sum_eq_zero (fun y _ => hzero y)
  linarith [W.row_sum x]

/-- Set of output symbols with strictly positive probability under at least one input. -/
noncomputable def activeOutputs (W : DMC X Y) : Finset Y := by
  classical
  exact Finset.univ.filter (fun y => ∃ x : X, 0 < W.prob x y)

lemma mem_activeOutputs_iff (W : DMC X Y) (y : Y) :
    y ∈ W.activeOutputs ↔ ∃ x : X, 0 < W.prob x y := by
  classical
  simp [activeOutputs]

lemma activeOutputs_nonempty [Nonempty X] (W : DMC X Y) : W.activeOutputs.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy⟩ := W.supp_nonempty x
  exact ⟨y, (W.mem_activeOutputs_iff y).mpr ⟨x, (W.mem_supp_iff x y).mp hy⟩⟩

/-- Predicate: every entry of `W` is strictly positive. -/
def IsStrictlyPositive (W : DMC X Y) : Prop := ∀ x y, 0 < W.prob x y

/-- Predicate: every pair of rows shares at least one common positive output (`r(W) = 1`). -/
def PairwiseIntersecting (W : DMC X Y) : Prop :=
  ∀ x x' : X, ∃ y : Y, 0 < W.prob x y ∧ 0 < W.prob x' y

/-- Predicate: no all-zero output columns. -/
def NoZeroCols (W : DMC X Y) : Prop := ∀ y : Y, ∃ x : X, 0 < W.prob x y

lemma isStrictlyPositive_implies_pairwiseIntersecting [Nonempty Y] (W : DMC X Y)
    (hpos : W.IsStrictlyPositive) : W.PairwiseIntersecting := by
  intro x x'
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨y, hpos x y, hpos x' y⟩

lemma posEntries_nonempty [Nonempty X] (W : DMC X Y) :
    letI := Classical.decPred (fun p : X × Y => 0 < W.prob p.1 p.2)
    (Finset.univ.filter (fun p : X × Y => 0 < W.prob p.1 p.2)).Nonempty := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy⟩ := W.supp_nonempty x
  exact ⟨(x, y), by simp [(W.mem_supp_iff x y).mp hy]⟩

/-- Minimum strictly positive entry `w_* = min {W(y|x) : W(y|x) > 0}`. -/
noncomputable def minPos [Nonempty X] (W : DMC X Y) : ℝ := by
  classical
  exact (Finset.univ.filter (fun p : X × Y => 0 < W.prob p.1 p.2)).inf'
    W.posEntries_nonempty (fun p => W.prob p.1 p.2)

lemma minPos_pos [Nonempty X] (W : DMC X Y) : 0 < W.minPos := by
  classical
  unfold minPos
  rw [Finset.lt_inf'_iff]
  intro p hp
  exact (Finset.mem_filter.mp hp).2

lemma minPos_le [Nonempty X] (W : DMC X Y) {x : X} {y : Y} (h : 0 < W.prob x y) :
    W.minPos ≤ W.prob x y := by
  classical
  unfold minPos
  have hmem : (x, y) ∈ Finset.univ.filter (fun p : X × Y => 0 < W.prob p.1 p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  exact Finset.inf'_le (fun p : X × Y => W.prob p.1 p.2) hmem

lemma minPos_le_one [Nonempty X] (W : DMC X Y) : W.minPos ≤ 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy⟩ := W.supp_nonempty x
  exact (W.minPos_le ((W.mem_supp_iff x y).mp hy)).trans (W.prob_le_one x y)

/-- Log floor `L = -ln w_* ≥ 0`. -/
noncomputable def L [Nonempty X] (W : DMC X Y) : ℝ := -Real.log W.minPos

lemma L_nonneg [Nonempty X] (W : DMC X Y) : 0 ≤ W.L := by
  unfold L
  have hlog : Real.log W.minPos ≤ 0 := Real.log_nonpos W.minPos_pos.le W.minPos_le_one
  linarith

lemma neg_L_le_log [Nonempty X] (W : DMC X Y) {x : X} {y : Y} (h : 0 < W.prob x y) :
    -W.L ≤ Real.log (W.prob x y) := by
  unfold L
  rw [neg_neg]
  exact Real.log_le_log W.minPos_pos (W.minPos_le h)

lemma log_prob_le_zero (W : DMC X Y) (x : X) (y : Y) : Real.log (W.prob x y) ≤ 0 :=
  Real.log_nonpos (W.nonneg x y) (W.prob_le_one x y)

lemma exp_neg_L_eq_minPos [Nonempty X] (W : DMC X Y) : Real.exp (-W.L) = W.minPos := by
  unfold L
  rw [neg_neg]
  exact Real.exp_log W.minPos_pos

lemma exp_neg_L_le [Nonempty X] (W : DMC X Y) {x : X} {y : Y} (h : 0 < W.prob x y) :
    Real.exp (-W.L) ≤ W.prob x y := by
  rw [W.exp_neg_L_eq_minPos]
  exact W.minPos_le h

/-- Output-uniformly smoothed channel `W^A = (1 - e^{-A}) W + e^{-A} Unif` for `A ≥ 0`. -/
noncomputable def smooth [Nonempty Y] (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) : DMC X Y where
  prob x y := (1 - Real.exp (-A)) * W.prob x y + Real.exp (-A) / (Fintype.card Y : ℝ)
  nonneg x y := by
    have h1 : 0 ≤ 1 - Real.exp (-A) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h2 : 0 ≤ W.prob x y := W.nonneg x y
    positivity
  row_sum x := by
    have hcard : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, W.row_sum x, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
    ring

lemma smooth_isStrictlyPositive [Nonempty Y] (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) :
    (W.smooth A hA).IsStrictlyPositive := by
  intro x y
  dsimp [smooth]
  have h1 : 0 ≤ 1 - Real.exp (-A) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h2 : 0 ≤ W.prob x y := W.nonneg x y
  have h3 : 0 < Real.exp (-A) / (Fintype.card Y : ℝ) := by positivity
  linarith [mul_nonneg h1 h2]

/-- Two-stage uniform replacement composes to a single uniform smoothing. -/
lemma smooth_compose [Nonempty Y] (W : DMC X Y) {A₁ A₂ : ℝ} (h1 : 0 ≤ A₁) (h2 : 0 < A₂)
    (hle : A₁ ≤ A₂) :
    let α := (Real.exp (-A₁) - Real.exp (-A₂)) / (1 - Real.exp (-A₂))
    0 ≤ α ∧ α ≤ 1 ∧
    ∀ x y, (1 - α) * (W.smooth A₂ h2.le).prob x y + α / (Fintype.card Y : ℝ) =
      (W.smooth A₁ h1).prob x y := by
  dsimp only
  have he2 : Real.exp (-A₂) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-A₂) := sub_pos.mpr he2
  have he12 : Real.exp (-A₂) ≤ Real.exp (-A₁) := Real.exp_le_exp.mpr (by linarith)
  have he1_le : Real.exp (-A₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨div_nonneg (sub_nonneg.mpr he12) hden.le, ?_, ?_⟩
  · rw [div_le_one hden]; linarith
  · intro x y
    dsimp [smooth]
    have hcard : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hden.ne', hcard]
    ring

/-- Restrict `W` to its active (non-zero) output columns. -/
noncomputable def trimZeroCols (W : DMC X Y) : DMC X { y : Y // y ∈ W.activeOutputs } where
  prob x y := W.prob x y.1
  nonneg x y := W.nonneg x y.1
  row_sum x := by
    classical
    rw [Finset.sum_coe_sort W.activeOutputs (fun y => W.prob x y)]
    rw [← W.row_sum x]
    apply Finset.sum_subset (Finset.subset_univ W.activeOutputs)
    intro y _ hy
    rw [mem_activeOutputs_iff] at hy
    push Not at hy
    exact le_antisymm (hy x) (W.nonneg x y)

lemma trimZeroCols_noZeroCols (W : DMC X Y) : W.trimZeroCols.NoZeroCols := by
  intro y
  exact (W.mem_activeOutputs_iff y.1).mp y.2

end DMC

/-! ### 3. Causal Feedback Encoders, Delayed Encoders, and Codes -/

/-- Strictly causal deterministic blocklength-`n` feedback encoder for `M` messages. -/
structure FeedbackEncoder (X Y : Type*) (n M : ℕ) where
  encode : (t : Fin n) → Fin M → (Fin t.1 → Y) → X

/-- Terminal unique decoder. -/
abbrev FeedbackDecoder (Y : Type*) (n M : ℕ) := (Fin n → Y) → Fin M

/-- Deterministic blocklength-`n` feedback code for `M` messages. -/
structure FeedbackCode (X Y : Type*) (n M : ℕ) where
  enc : FeedbackEncoder X Y n M
  dec : FeedbackDecoder Y n M

/-- Strictly causal deterministic feedback encoder with delay `ℓ ≥ 1`.
    At 0-indexed step `t`, the encoder sees outputs `0, ..., t - ℓ` (count `t + 1 - ℓ`).
    Note `ℓ = 1` is standard zero-delay strictly causal feedback. -/
structure DelayedFeedbackEncoder (X Y : Type*) (n M ℓ : ℕ) where
  encode : (t : Fin n) → Fin M → (Fin (t.1 + 1 - ℓ) → Y) → X

structure DelayedFeedbackCode (X Y : Type*) (n M ℓ : ℕ) where
  enc : DelayedFeedbackEncoder X Y n M ℓ
  dec : FeedbackDecoder Y n M

/-- Embed a delayed feedback encoder (`1 ≤ ℓ`) into a standard strictly causal encoder. -/
def DelayedFeedbackEncoder.toFeedbackEncoder {X Y : Type*} {n M ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (e : DelayedFeedbackEncoder X Y n M ℓ) : FeedbackEncoder X Y n M where
  encode t m pref := e.encode t m (fun s => pref ⟨s.1, by omega⟩)

def DelayedFeedbackCode.toFeedbackCode {X Y : Type*} {n M ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c : DelayedFeedbackCode X Y n M ℓ) : FeedbackCode X Y n M where
  enc := c.enc.toFeedbackEncoder hℓ
  dec := c.dec

/-- Prefix of a sequence `y : Fin n → Y` up to index `t : Fin n`. -/
def prefixOf {Y : Type*} {n : ℕ} (y : Fin n → Y) (t : Fin n) : Fin t.1 → Y :=
  fun i => y ⟨i.1, lt_trans i.2 t.2⟩

/-- Prefix probability `W_m(y^t)` along a deterministic causal feedback encoder. -/
noncomputable def prefixProb {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) (t : ℕ) (ht : t ≤ n) (y : Fin t → Y) : ℝ :=
  ∏ s : Fin t, W.prob
    (enc.encode ⟨s.1, lt_of_lt_of_le s.2 ht⟩ m (fun u => y ⟨u.1, lt_trans u.2 s.2⟩))
    (y s)

/-- Full-length path probability `P_enc(y^n | m)`. -/
noncomputable def pathProb {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) (y : Fin n → Y) : ℝ :=
  ∏ t : Fin n, W.prob (enc.encode t m (prefixOf y t)) (y t)

lemma prefixProb_n_eq_pathProb {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) (y : Fin n → Y) :
    prefixProb W enc m n le_rfl y = pathProb W enc m y := rfl

lemma prefixProb_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) (t : ℕ) (ht : t ≤ n) (y : Fin t → Y) :
    0 ≤ prefixProb W enc m t ht y :=
  Finset.prod_nonneg (fun _ _ => W.nonneg _ _)

lemma pathProb_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) (y : Fin n → Y) :
    0 ≤ pathProb W enc m y :=
  Finset.prod_nonneg (fun _ _ => W.nonneg _ _)

lemma pathProb_pos_of_pos {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) (y : Fin n → Y) :
    0 < pathProb W enc m y :=
  Finset.prod_pos (fun _ _ => hpos _ _)

/-- Non-dependent `snoc` on `Fin k → Y`. -/
def snocSeq {Y : Type*} {k : ℕ} (y : Fin k → Y) (a : Y) : Fin (k + 1) → Y :=
  Fin.snoc (α := fun _ => Y) y a

lemma snocSeq_castSucc {Y : Type*} {k : ℕ} (y : Fin k → Y) (a : Y) (i : Fin k) :
    snocSeq y a i.castSucc = y i := by
  simp [snocSeq]

lemma snocSeq_last {Y : Type*} {k : ℕ} (y : Fin k → Y) (a : Y) :
    snocSeq y a (Fin.last k) = a := by
  simp [snocSeq]

/-- **Causal suffix marginalization**: For any strictly causal policy and any time-varying
    transition kernels `V s (· | x)` summing to `1`, summing the product over all future
    outputs `y : Fin k → Y` equals `1`. -/
lemma causal_kernel_sum_one {X Y : Type*} [Fintype Y] :
    ∀ (k : ℕ) (V : (s : Fin k) → X → Y → ℝ)
      (_ : ∀ s x, ∑ y : Y, V s x y = 1)
      (pol : (s : Fin k) → (Fin s.1 → Y) → X),
    ∑ y : Fin k → Y,
      ∏ s : Fin k, V s (pol s (fun u => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s) = 1
  | 0, _, _, _ => by
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro y _ hy; exact absurd (funext (fun i => Fin.elim0 i)) hy
    · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, V, hsum, pol => by
    let e : (Fin (k + 1) → Y) ≃ (Fin k → Y) × Y :=
      { toFun := fun y => (fun i => y i.castSucc, y (Fin.last k))
        invFun := fun p => snocSeq p.1 p.2
        left_inv := fun y => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · exact snocSeq_last _ _
          · intro j; exact snocSeq_castSucc _ _ j
        right_inv := fun ⟨y, a⟩ => by
          ext i
          · exact snocSeq_castSucc y a i
          · exact snocSeq_last y a }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    dsimp only [e, Equiv.coe_fn_symm_mk]
    have hstep : ∀ y : Fin k → Y,
        (∑ a : Y, ∏ s : Fin (k + 1),
            V s (pol s (fun u => snocSeq y a ⟨u.1, lt_trans u.2 s.2⟩)) (snocSeq y a s)) =
        ∏ s : Fin k, V s.castSucc
            (pol s.castSucc (fun u => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s) := by
      intro y
      have hterm : ∀ a : Y,
          (∏ s : Fin (k + 1),
            V s (pol s (fun u => snocSeq y a ⟨u.1, lt_trans u.2 s.2⟩)) (snocSeq y a s)) =
          (∏ s : Fin k, V s.castSucc
            (pol s.castSucc (fun u => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s)) *
            V (Fin.last k) (pol (Fin.last k) y) a := by
        intro a
        rw [Fin.prod_univ_castSucc]
        congr 1
        · apply Finset.prod_congr rfl
          intro s _
          have h1 : snocSeq y a s.castSucc = y s := snocSeq_castSucc y a s
          have h2 : (fun u : Fin s.castSucc.1 => snocSeq y a ⟨u.1, lt_trans u.2 s.castSucc.2⟩) =
              (fun u : Fin s.1 => y ⟨u.1, lt_trans u.2 s.2⟩) := by
            funext u
            exact snocSeq_castSucc y a ⟨u.1, lt_trans u.2 s.2⟩
          rw [h1, h2]
          rfl
        · have h3 : (fun u : Fin (Fin.last k).1 => snocSeq y a ⟨u.1, lt_trans u.2 (Fin.last k).2⟩) = y := by
            funext u
            exact snocSeq_castSucc y a u
          rw [h3, snocSeq_last]
      simp_rw [hterm, ← Finset.mul_sum, hsum, mul_one]
    simp_rw [hstep]
    exact causal_kernel_sum_one k (fun s => V s.castSucc) (fun s => hsum s.castSucc)
      (fun s => pol s.castSucc)

lemma pathProb_sum_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M) (m : Fin M) :
    ∑ y : Fin n → Y, pathProb W enc m y = 1 :=
  causal_kernel_sum_one n (fun _ => W.prob) (fun _ => W.row_sum) (fun t => enc.encode t m)

/-- Causal suffix marginalization from any prefix `y₀ : Fin t → Y`. -/
lemma causal_suffix_sum_one {X Y : Type*} [Fintype Y] {n : ℕ}
    (V : (s : Fin n) → X → Y → ℝ) (hsum : ∀ s x, ∑ y : Y, V s x y = 1)
    (pol : (s : Fin n) → (Fin s.1 → Y) → X)
    (t : ℕ) (ht : t ≤ n) (y₀ : Fin t → Y) :
    (∑ suf : Fin (n - t) → Y,
      ∏ s : Fin (n - t),
        V ⟨t + s.1, by omega⟩
          (pol ⟨t + s.1, by omega⟩ (fun u : Fin (t + s.1) =>
            if h : u.1 < t then y₀ ⟨u.1, h⟩ else suf ⟨u.1 - t, by omega⟩))
          (suf s)) = 1 := by
  let V' : (s : Fin (n - t)) → X → Y → ℝ := fun s => V ⟨t + s.1, by omega⟩
  let pol' : (s : Fin (n - t)) → (Fin s.1 → Y) → X := fun s pref =>
    pol ⟨t + s.1, by omega⟩ (fun u : Fin (t + s.1) =>
      if h : u.1 < t then y₀ ⟨u.1, h⟩ else pref ⟨u.1 - t, by omega⟩)
  exact causal_kernel_sum_one (n - t) V' (fun s => hsum ⟨t + s.1, by omega⟩) pol'

/-! ### 4. Error Probabilities, ML Decoding, Attainment, and Expurgation -/

/-- Conditional error probability `P(dec(Y^n) ≠ m | M = m)`. -/
noncomputable def condErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) (m : Fin M) : ℝ :=
  ∑ y : Fin n → Y, if C.dec y = m then 0 else pathProb W C.enc m y

/-- Uniform-prior average error probability `P_av(C)`. -/
noncomputable def avgErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) : ℝ :=
  (∑ m : Fin M, condErr W C m) / (M : ℝ)

/-- Maximum conditional error probability `P_max(C)` (`0` when `M = 0`). -/
noncomputable def maxErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) : ℝ :=
  if h : 0 < M then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (condErr W C)
  else 0

lemma condErr_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) (m : Fin M) :
    0 ≤ condErr W C m :=
  Finset.sum_nonneg (fun y _ => by split_ifs <;> [exact le_refl 0; exact pathProb_nonneg W C.enc m y])

lemma condErr_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) (m : Fin M) :
    condErr W C m ≤ 1 := by
  calc condErr W C m
      ≤ ∑ y : Fin n → Y, pathProb W C.enc m y :=
        Finset.sum_le_sum (fun y _ => by split_ifs <;> [exact pathProb_nonneg W C.enc m y; exact le_refl _])
    _ = 1 := pathProb_sum_one W C.enc m

lemma avgErr_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) :
    0 ≤ avgErr W C :=
  div_nonneg (Finset.sum_nonneg (fun m _ => condErr_nonneg W C m)) (Nat.cast_nonneg M)

lemma avgErr_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) :
    avgErr W C ≤ 1 := by
  by_cases hM : M = 0
  · subst hM; simp [avgErr]
  · have hpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    rw [avgErr, div_le_one hpos]
    calc ∑ m : Fin M, condErr W C m
        ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum (fun m _ => condErr_le_one W C m)
      _ = (M : ℝ) := by simp

lemma condErr_le_maxErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) (m : Fin M) :
    condErr W C m ≤ maxErr W C := by
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 m)
  simp only [maxErr, hM, ↓reduceDIte]
  exact Finset.le_sup' (condErr W C) (Finset.mem_univ m)

lemma avgErr_le_maxErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) :
    avgErr W C ≤ maxErr W C := by
  by_cases hM : M = 0
  · subst hM; simp [avgErr, maxErr]
  · have hpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    rw [avgErr, div_le_iff₀ hpos]
    calc ∑ m : Fin M, condErr W C m
        ≤ ∑ _m : Fin M, maxErr W C := Finset.sum_le_sum (fun m _ => condErr_le_maxErr W C m)
      _ = maxErr W C * (M : ℝ) := by simp [mul_comm]

lemma maxErr_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) :
    0 ≤ maxErr W C :=
  (avgErr_nonneg W C).trans (avgErr_le_maxErr W C)

lemma maxErr_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) :
    maxErr W C ≤ 1 := by
  unfold maxErr
  split_ifs with hM
  · exact Finset.sup'_le _ _ (fun m _ => condErr_le_one W C m)
  · norm_num

/-- Unnormalized ML tail risk at output sequence `y`: `∑_m W_m(y) - max_m W_m(y)`. -/
noncomputable def mlTail {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M) (y : Fin n → Y) : ℝ :=
  if h : 0 < M then
    (∑ m : Fin M, pathProb W enc m y) -
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun m => pathProb W enc m y)
  else 0

lemma mlTail_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M) (y : Fin n → Y) :
    0 ≤ mlTail W enc y := by
  unfold mlTail
  split_ifs with hM
  · rw [sub_nonneg]
    exact Finset.sup'_le _ _ (fun m _ =>
      Finset.single_le_sum (fun i _ => pathProb_nonneg W enc i y) (Finset.mem_univ m))
  · exact le_refl 0

lemma sum_condErr_eq_sum_sub {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) :
    ∑ m : Fin M, condErr W C m =
      ∑ y : Fin n → Y, ((∑ m : Fin M, pathProb W C.enc m y) - pathProb W C.enc (C.dec y) y) := by
  classical
  unfold condErr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have h1 : (∑ m : Fin M, if C.dec y = m then 0 else pathProb W C.enc m y) +
      pathProb W C.enc (C.dec y) y = ∑ m : Fin M, pathProb W C.enc m y := by
    rw [← Finset.sum_erase_add (f := fun m : Fin M => if C.dec y = m then 0 else pathProb W C.enc m y)
      Finset.univ (Finset.mem_univ (C.dec y))]
    simp only [↓reduceIte, add_zero]
    rw [← Finset.sum_erase_add (f := fun m : Fin M => pathProb W C.enc m y)
      Finset.univ (Finset.mem_univ (C.dec y))]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hne : C.dec y ≠ m := Ne.symm (Finset.ne_of_mem_erase hm)
    simp [hne]
  linarith

/-- ML decoding achieves the exact minimum average error for any fixed encoder. -/
lemma ml_decoding_le {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) :
    (∑ y : Fin n → Y, mlTail W C.enc y) / (M : ℝ) ≤ avgErr W C := by
  by_cases hM : 0 < M
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [avgErr, sum_condErr_eq_sum_sub, div_le_div_iff_of_pos_right hMpos]
    apply Finset.sum_le_sum
    intro y _
    simp only [mlTail, hM, ↓reduceDIte]
    have hle : pathProb W C.enc (C.dec y) y ≤
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) (fun m => pathProb W C.enc m y) :=
      Finset.le_sup' (fun m => pathProb W C.enc m y) (Finset.mem_univ (C.dec y))
    linarith
  · have hM0 : M = 0 := Nat.eq_zero_of_not_pos hM
    subst hM0; simp [avgErr, mlTail]

/-- Existence of a deterministic ML decoder achieving `(∑ y, mlTail W enc y) / M`. -/
lemma exists_ml_decoder {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (hM : 0 < M) (enc : FeedbackEncoder X Y n M) :
    ∃ dec : FeedbackDecoder Y n M,
      avgErr W ⟨enc, dec⟩ = (∑ y : Fin n → Y, mlTail W enc y) / (M : ℝ) := by
  classical
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩
  have hex : ∀ y : Fin n → Y, ∃ m : Fin M,
      pathProb W enc m y = Finset.univ.sup' hne (fun i => pathProb W enc i y) := by
    intro y
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' hne (fun i => pathProb W enc i y)
    exact ⟨m, hm.symm⟩
  choose dec hdec using hex
  refine ⟨dec, ?_⟩
  rw [avgErr, sum_condErr_eq_sum_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp only [mlTail, hM, ↓reduceDIte, hdec y]

/-- `FeedbackEncoder` and `FeedbackCode` are finite whenever `X, Y` are finite. -/
noncomputable instance instFintypeFeedbackEncoder {X Y : Type*} [Fintype X] [Fintype Y] {n M : ℕ} :
    Fintype (FeedbackEncoder X Y n M) := by
  classical
  exact Fintype.ofEquiv ((t : Fin n) → Fin M → (Fin t.1 → Y) → X)
    { toFun := FeedbackEncoder.mk
      invFun := FeedbackEncoder.encode
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable instance instFintypeFeedbackCode {X Y : Type*} [Fintype X] [Fintype Y] {n M : ℕ} :
    Fintype (FeedbackCode X Y n M) := by
  classical
  exact Fintype.ofEquiv (FeedbackEncoder X Y n M × FeedbackDecoder Y n M)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun c => (c.enc, c.dec)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance instNonemptyFeedbackEncoder {X Y : Type*} [Nonempty X] {n M : ℕ} :
    Nonempty (FeedbackEncoder X Y n M) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨⟨fun _ _ _ => x₀⟩⟩

lemma feedbackCode_nonempty {X Y : Type*} [Nonempty X] {n M : ℕ} (hM : 0 < M) :
    Nonempty (FeedbackCode X Y n M) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨⟨⟨fun _ _ _ => x₀⟩, fun _ => ⟨0, hM⟩⟩⟩

/-- Optimal deterministic average error probability `P_av^*(n, M)`. -/
noncomputable def optAvgErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) : ℝ :=
  sInf (Set.range (avgErr W (n := n) (M := M)))

/-- Optimal deterministic maximum error probability `P_max^*(n, M)`. -/
noncomputable def optMaxErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) : ℝ :=
  sInf (Set.range (maxErr W (n := n) (M := M)))

lemma optAvgErr_le {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) :
    optAvgErr W n M ≤ avgErr W C := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨C', rfl⟩; exact avgErr_nonneg W C'⟩
  · exact ⟨C, rfl⟩

lemma optMaxErr_le {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M) :
    optMaxErr W n M ≤ maxErr W C := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨C', rfl⟩; exact maxErr_nonneg W C'⟩
  · exact ⟨C, rfl⟩

lemma optAvgErr_attained {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) :
    ∃ C : FeedbackCode X Y n M, avgErr W C = optAvgErr W n M := by
  classical
  have : Nonempty (FeedbackCode X Y n M) := feedbackCode_nonempty hM
  obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (avgErr W (n := n) (M := M))
  refine ⟨C, le_antisymm ?_ (optAvgErr_le W C)⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨C', rfl⟩
  rw [← hC]
  exact Finset.inf'_le (avgErr W (n := n) (M := M)) (Finset.mem_univ C')

lemma optMaxErr_attained {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) :
    ∃ C : FeedbackCode X Y n M, maxErr W C = optMaxErr W n M := by
  classical
  have : Nonempty (FeedbackCode X Y n M) := feedbackCode_nonempty hM
  obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (maxErr W (n := n) (M := M))
  refine ⟨C, le_antisymm ?_ (optMaxErr_le W C)⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨C', rfl⟩
  rw [← hC]
  exact Finset.inf'_le (maxErr W (n := n) (M := M)) (Finset.mem_univ C')

lemma optAvgErr_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) : 0 ≤ optAvgErr W n M := by
  obtain ⟨C, hC⟩ := optAvgErr_attained W n M hM
  rw [← hC]; exact avgErr_nonneg W C

lemma optAvgErr_le_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) : optAvgErr W n M ≤ 1 := by
  obtain ⟨C, hC⟩ := optAvgErr_attained W n M hM
  rw [← hC]; exact avgErr_le_one W C

lemma optMaxErr_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) : 0 ≤ optMaxErr W n M := by
  obtain ⟨C, hC⟩ := optMaxErr_attained W n M hM
  rw [← hC]; exact maxErr_nonneg W C

lemma optMaxErr_le_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) : optMaxErr W n M ≤ 1 := by
  obtain ⟨C, hC⟩ := optMaxErr_attained W n M hM
  rw [← hC]; exact maxErr_le_one W C

lemma optAvgErr_le_optMaxErr {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) : optAvgErr W n M ≤ optMaxErr W n M := by
  obtain ⟨C, hC⟩ := optMaxErr_attained W n M hM
  rw [← hC]
  exact (optAvgErr_le W C).trans (avgErr_le_maxErr W C)

/-- Optimal average error equals `(1/M) * min_{enc} ∑_y mlTail W enc y`. -/
lemma optAvgErr_eq_min_mlTail {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) :
    optAvgErr W n M =
      (sInf (Set.range (fun enc : FeedbackEncoder X Y n M => ∑ y : Fin n → Y, mlTail W enc y))) /
        (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbdd : BddBelow (Set.range (fun enc : FeedbackEncoder X Y n M => ∑ y : Fin n → Y, mlTail W enc y)) :=
    ⟨0, by rintro _ ⟨enc, rfl⟩; exact Finset.sum_nonneg (fun y _ => mlTail_nonneg W enc y)⟩
  apply le_antisymm
  · rw [le_div_iff₀ hMpos]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨enc, rfl⟩
    obtain ⟨dec, hdec⟩ := exists_ml_decoder W hM enc
    have h1 := optAvgErr_le W ⟨enc, dec⟩
    rw [hdec, le_div_iff₀ hMpos] at h1
    exact h1
  · obtain ⟨C, hC⟩ := optAvgErr_attained W n M hM
    rw [← hC]
    refine le_trans ?_ (ml_decoding_le W C)
    apply div_le_div_of_nonneg_right _ hMpos.le
    exact csInf_le hbdd ⟨C.enc, rfl⟩

/-- Restrict a code on `M₂` messages to an injective subset of `M₁` messages (`M₁ ≤ M₂`). -/
noncomputable def FeedbackCode.restrict {X Y : Type*} {n M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (f : Fin M₁ ↪ Fin M₂) (C : FeedbackCode X Y n M₂) :
    FeedbackCode X Y n M₁ where
  enc := ⟨fun t m pref => C.enc.encode t (f m) pref⟩
  dec := fun y =>
    letI := Classical.dec
    if h : ∃ m : Fin M₁, f m = C.dec y then Classical.choose h else ⟨0, hM₁⟩

lemma condErr_restrict_le {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (f : Fin M₁ ↪ Fin M₂)
    (C : FeedbackCode X Y n M₂) (m : Fin M₁) :
    condErr W (C.restrict hM₁ f) m ≤ condErr W C (f m) := by
  classical
  unfold condErr
  apply Finset.sum_le_sum
  intro y _
  have hpath : pathProb W (C.restrict hM₁ f).enc m y = pathProb W C.enc (f m) y := rfl
  rw [hpath]
  by_cases h2 : C.dec y = f m
  · have h1 : (C.restrict hM₁ f).dec y = m := by
      dsimp [FeedbackCode.restrict]
      have hex : ∃ m' : Fin M₁, f m' = C.dec y := ⟨m, h2.symm⟩
      simp only [hex, ↓reduceDIte]
      exact f.injective ((Classical.choose_spec hex).trans h2)
    simp [h1, h2]
  · split_ifs
    · exact pathProb_nonneg W C.enc (f m) y
    · exact le_refl _

/-- Deletion monotonicity for maximum error probability. -/
lemma optMaxErr_mono_M {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hle : M₁ ≤ M₂) :
    optMaxErr W n M₁ ≤ optMaxErr W n M₂ := by
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ hle
  obtain ⟨C, hC⟩ := optMaxErr_attained W n M₂ hM₂
  rw [← hC]
  let f : Fin M₁ ↪ Fin M₂ := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  refine (optMaxErr_le W (C.restrict hM₁ f)).trans ?_
  simp only [maxErr, hM₁, ↓reduceDIte]
  exact Finset.sup'_le _ _ (fun m _ =>
    (condErr_restrict_le W hM₁ f C m).trans (condErr_le_maxErr W C (f m)))

/-- Deletion monotonicity for average error probability. -/
lemma optAvgErr_mono_M {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hle : M₁ ≤ M₂) :
    optAvgErr W n M₁ ≤ optAvgErr W n M₂ := by
  classical
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ hle
  obtain ⟨C, hC⟩ := optAvgErr_attained W n M₂ hM₂
  rw [← hC]
  let subSets := (Finset.univ : Finset (Fin M₂)).powersetCard M₁
  have hne : subSets.Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simpa using hle
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image subSets (fun S => ∑ m ∈ S, condErr W C m) hne
  have hScard : S.card = M₁ := (Finset.mem_powersetCard.mp hSmem).2
  have havg : (∑ m ∈ S, condErr W C m) / (M₁ : ℝ) ≤ avgErr W C := by
    have hM1pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
    have hM2pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr hM₂
    rw [avgErr, div_le_div_iff₀ hM1pos hM2pos]
    have hsum_all : ∑ T ∈ subSets, ∑ m ∈ T, condErr W C m =
        ((M₂ - 1).choose (M₁ - 1) : ℝ) * ∑ m : Fin M₂, condErr W C m := by
      have h1 : ∑ T ∈ subSets, ∑ m ∈ T, condErr W C m =
          ∑ m : Fin M₂, ∑ T ∈ subSets.filter (fun T => m ∈ T), condErr W C m := by
        have hfilt : ∀ T ∈ subSets,
            ∑ m ∈ T, condErr W C m = ∑ m : Fin M₂, if m ∈ T then condErr W C m else 0 := by
          intro T _
          rw [← Finset.sum_filter]
          congr 1; ext m; simp
        rw [Finset.sum_congr rfl hfilt, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_filter]
      rw [h1]
      have hcnt : ∀ m : Fin M₂, (subSets.filter (fun T => m ∈ T)).card = (M₂ - 1).choose (M₁ - 1) := by
        intro m
        have hbij : (subSets.filter (fun T => m ∈ T)).card =
            ((Finset.univ.erase m : Finset (Fin M₂)).powersetCard (M₁ - 1)).card := by
          apply Finset.card_bij (fun T _ => T.erase m)
          · intro T hT
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.erase_subset_erase m hT.1.1, ?_⟩
            rw [Finset.card_erase_of_mem hT.2, hT.1.2]
          · intro T₁ hT₁ T₂ hT₂ heq
            have hm1 : m ∈ T₁ := (Finset.mem_filter.mp hT₁).2
            have hm2 : m ∈ T₂ := (Finset.mem_filter.mp hT₂).2
            rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, heq]
          · intro U hU
            rw [Finset.mem_powersetCard] at hU
            have hmU : m ∉ U := fun hm => (Finset.notMem_erase m _) (hU.1 hm)
            refine ⟨insert m U, ?_, Finset.erase_insert hmU⟩
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self m U⟩
            rw [Finset.card_insert_of_notMem hmU, hU.2]
            omega
        rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ m),
          Finset.card_univ, Fintype.card_fin]
      simp_rw [Finset.sum_const, hcnt, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard_sub : (subSets.card : ℝ) = (M₂.choose M₁ : ℝ) := by
      dsimp [subSets]
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hlb : (M₂.choose M₁ : ℝ) * ∑ m ∈ S, condErr W C m ≤
        ((M₂ - 1).choose (M₁ - 1) : ℝ) * ∑ m : Fin M₂, condErr W C m := by
      rw [← hsum_all, ← hcard_sub, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun T hT => hSmin T hT)
    have hchoose : M₁ * M₂.choose M₁ = M₂ * (M₂ - 1).choose (M₁ - 1) := by
      cases M₁ with
      | zero => omega
      | succ k =>
        cases M₂ with
        | zero => omega
        | succ m =>
          have h := Nat.add_one_mul_choose_eq m k
          simpa [Nat.succ_sub_one, mul_comm] using h.symm
    have hchoose_pos : (0 : ℝ) < ((M₂ - 1).choose (M₁ - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hchR : (M₁ : ℝ) * (M₂.choose M₁ : ℝ) = (M₂ : ℝ) * ((M₂ - 1).choose (M₁ - 1) : ℝ) := by
      exact_mod_cast hchoose
    have hmul : ((M₂ - 1).choose (M₁ - 1) : ℝ) * ((∑ m ∈ S, condErr W C m) * (M₂ : ℝ)) ≤
        ((M₂ - 1).choose (M₁ - 1) : ℝ) * ((∑ m : Fin M₂, condErr W C m) * (M₁ : ℝ)) := by
      have hl : ((M₂ - 1).choose (M₁ - 1) : ℝ) * ((∑ m ∈ S, condErr W C m) * (M₂ : ℝ)) =
          (M₁ : ℝ) * ((M₂.choose M₁ : ℝ) * ∑ m ∈ S, condErr W C m) := by
        calc ((M₂ - 1).choose (M₁ - 1) : ℝ) * ((∑ m ∈ S, condErr W C m) * (M₂ : ℝ))
            = ((M₂ : ℝ) * ((M₂ - 1).choose (M₁ - 1) : ℝ)) * ∑ m ∈ S, condErr W C m := by ring
          _ = ((M₁ : ℝ) * (M₂.choose M₁ : ℝ)) * ∑ m ∈ S, condErr W C m := by rw [← hchR]
          _ = (M₁ : ℝ) * ((M₂.choose M₁ : ℝ) * ∑ m ∈ S, condErr W C m) := by ring
      rw [hl]
      calc (M₁ : ℝ) * ((M₂.choose M₁ : ℝ) * ∑ m ∈ S, condErr W C m)
          ≤ (M₁ : ℝ) * (((M₂ - 1).choose (M₁ - 1) : ℝ) * ∑ m : Fin M₂, condErr W C m) :=
            mul_le_mul_of_nonneg_left hlb hM1pos.le
        _ = ((M₂ - 1).choose (M₁ - 1) : ℝ) * ((∑ m : Fin M₂, condErr W C m) * (M₁ : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hchoose_pos
  let e : Fin M₁ ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let f : Fin M₁ ↪ Fin M₂ := ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  refine (optAvgErr_le W (C.restrict hM₁ f)).trans (le_trans ?_ havg)
  unfold avgErr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M₁)
  calc ∑ i : Fin M₁, condErr W (C.restrict hM₁ f) i
      ≤ ∑ i : Fin M₁, condErr W C (f i) := Finset.sum_le_sum (fun i _ => condErr_restrict_le W hM₁ f C i)
    _ = ∑ m ∈ S, condErr W C m := by
        rw [← Finset.sum_coe_sort S (fun m => condErr W C m)]
        exact Equiv.sum_comp e (fun m : S => condErr W C m.1)

/-- **Markov expurgation**: `P_max^*(n, M) ≤ 2 * P_av^*(n, 2*M)` for every `M ≥ 1`. -/
lemma optMaxErr_le_two_optAvgErr_double {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) :
    optMaxErr W n M ≤ 2 * optAvgErr W n (2 * M) := by
  classical
  have h2M : 0 < 2 * M := by omega
  obtain ⟨C, hC⟩ := optAvgErr_attained W n (2 * M) h2M
  rw [← hC]
  let good : Finset (Fin (2 * M)) := Finset.univ.filter (fun m => condErr W C m ≤ 2 * avgErr W C)
  have hcard : M ≤ good.card := by
    by_contra hlt
    push Not at hlt
    let bad : Finset (Fin (2 * M)) := Finset.univ.filter (fun m => ¬ (condErr W C m ≤ 2 * avgErr W C))
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; exact h2 h1
    have hunion : good ∪ bad = Finset.univ := by
      ext m; simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    have hsum_card : good.card + bad.card = 2 * M := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hbad_gt : M < bad.card := by omega
    have hsum_ge : ∑ m ∈ bad, condErr W C m > (bad.card : ℝ) * (2 * avgErr W C) := by
      have hbad_ne : bad.Nonempty := Finset.card_pos.mp (by omega)
      have hlt_all : ∀ m ∈ bad, 2 * avgErr W C < condErr W C m := by
        intro m hm
        have := (Finset.mem_filter.mp hm).2
        linarith
      calc (bad.card : ℝ) * (2 * avgErr W C)
          = ∑ _m ∈ bad, (2 * avgErr W C) := by simp
        _ < ∑ m ∈ bad, condErr W C m := Finset.sum_lt_sum_of_nonempty hbad_ne hlt_all
    have htot_ge : ∑ m ∈ bad, condErr W C m ≤ ∑ m : Fin (2 * M), condErr W C m :=
      Finset.sum_le_univ_sum_of_nonneg (fun m => condErr_nonneg W C m)
    have htot_eq : ∑ m : Fin (2 * M), condErr W C m = ((2 * M : ℕ) : ℝ) * avgErr W C := by
      have hpos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := Nat.cast_pos.mpr h2M
      rw [avgErr, mul_div_cancel₀ _ hpos.ne']
    have havg_nn : 0 ≤ avgErr W C := avgErr_nonneg W C
    have hbad_ge : ((2 * M : ℕ) : ℝ) * avgErr W C ≤ (bad.card : ℝ) * (2 * avgErr W C) := by
      have h1 : (M : ℝ) ≤ (bad.card : ℝ) := Nat.cast_le.mpr (le_of_lt hbad_gt)
      push_cast
      nlinarith
    linarith
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin M ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let f : Fin M ↪ Fin (2 * M) := ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  refine (optMaxErr_le W (C.restrict hM f)).trans ?_
  simp only [maxErr, hM, ↓reduceDIte]
  apply Finset.sup'_le
  intro i _
  have hmem : f i ∈ good := hSsub (e i).2
  exact (condErr_restrict_le W hM f C i).trans (Finset.mem_filter.mp hmem).2

/-- Randomized coding cannot beat the deterministic optimum `optAvgErr`. -/
lemma avgErr_rand_ge_det {X Y Ω : Type*} [Fintype X] [Fintype Y] [Fintype Ω]
    (W : DMC X Y) {n M : ℕ} (μ : Simplex Ω) (codes : Ω → FeedbackCode X Y n M) :
    optAvgErr W n M ≤ ∑ ω : Ω, μ ω * avgErr W (codes ω) := by
  calc optAvgErr W n M
      = (∑ ω : Ω, μ ω) * optAvgErr W n M := by rw [μ.sum_eq_one, one_mul]
    _ = ∑ ω : Ω, μ ω * optAvgErr W n M := Finset.sum_mul _ _ _
    _ ≤ ∑ ω : Ω, μ ω * avgErr W (codes ω) :=
        Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (optAvgErr_le W (codes ω)) (μ.nonneg ω))

/-- For pairwise-intersecting channels (`r = 1`) and `M ≥ 2`, `optAvgErr ≥ w_*^n / M > 0`. -/
lemma optAvgErr_ge_minPos_pow_of_pairwiseIntersecting {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] (W : DMC X Y) (hpi : W.PairwiseIntersecting) (n M : ℕ) (hM : 2 ≤ M) :
    W.minPos ^ n / (M : ℝ) ≤ optAvgErr W n M := by
  classical
  have hMpos : 0 < M := by omega
  obtain ⟨C, hC⟩ := optAvgErr_attained W n M hMpos
  rw [← hC]
  let m0 : Fin M := ⟨0, by omega⟩
  let m1 : Fin M := ⟨1, by omega⟩
  have hm01 : m0 ≠ m1 := by intro h; exact absurd (congr_arg Fin.val h) (by norm_num)
  have hex_path : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ y : Fin k → Y,
        W.minPos ^ k ≤ prefixProb W C.enc m0 k hk y ∧
        W.minPos ^ k ≤ prefixProb W C.enc m1 k hk y := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨Fin.elim0, by simp [prefixProb], by simp [prefixProb]⟩
    | succ k ih =>
      obtain ⟨yprev, h0, h1⟩ := ih (Nat.le_of_succ_le hk)
      let t : Fin n := ⟨k, hk⟩
      let x0 := C.enc.encode t m0 yprev
      let x1 := C.enc.encode t m1 yprev
      obtain ⟨ynew, hy0, hy1⟩ := hpi x0 x1
      refine ⟨snocSeq yprev ynew, ?_, ?_⟩
      · have hstep : prefixProb W C.enc m0 (k + 1) hk (snocSeq yprev ynew) =
            prefixProb W C.enc m0 k (Nat.le_of_succ_le hk) yprev * W.prob x0 ynew := by
          unfold prefixProb
          rw [Fin.prod_univ_castSucc]
          congr 1
          · apply Finset.prod_congr rfl
            intro s _
            have h1' : snocSeq yprev ynew s.castSucc = yprev s := snocSeq_castSucc yprev ynew s
            have h2' : (fun u : Fin s.castSucc.1 => snocSeq yprev ynew ⟨u.1, lt_trans u.2 s.castSucc.2⟩) =
                (fun u : Fin s.1 => yprev ⟨u.1, lt_trans u.2 s.2⟩) := by
              funext u; exact snocSeq_castSucc yprev ynew ⟨u.1, lt_trans u.2 s.2⟩
            rw [h1', h2']; rfl
          · have h3' : (fun u : Fin (Fin.last k).1 => snocSeq yprev ynew ⟨u.1, lt_trans u.2 (Fin.last k).2⟩) = yprev := by
              funext u; exact snocSeq_castSucc yprev ynew u
            rw [h3', snocSeq_last]; rfl
        rw [hstep, pow_succ]
        exact mul_le_mul h0 (W.minPos_le hy0) W.minPos_pos.le (prefixProb_nonneg _ _ _ _ _ _)
      · have hstep : prefixProb W C.enc m1 (k + 1) hk (snocSeq yprev ynew) =
            prefixProb W C.enc m1 k (Nat.le_of_succ_le hk) yprev * W.prob x1 ynew := by
          unfold prefixProb
          rw [Fin.prod_univ_castSucc]
          congr 1
          · apply Finset.prod_congr rfl
            intro s _
            have h1' : snocSeq yprev ynew s.castSucc = yprev s := snocSeq_castSucc yprev ynew s
            have h2' : (fun u : Fin s.castSucc.1 => snocSeq yprev ynew ⟨u.1, lt_trans u.2 s.castSucc.2⟩) =
                (fun u : Fin s.1 => yprev ⟨u.1, lt_trans u.2 s.2⟩) := by
              funext u; exact snocSeq_castSucc yprev ynew ⟨u.1, lt_trans u.2 s.2⟩
            rw [h1', h2']; rfl
          · have h3' : (fun u : Fin (Fin.last k).1 => snocSeq yprev ynew ⟨u.1, lt_trans u.2 (Fin.last k).2⟩) = yprev := by
              funext u; exact snocSeq_castSucc yprev ynew u
            rw [h3', snocSeq_last]; rfl
        rw [hstep, pow_succ]
        exact mul_le_mul h1 (W.minPos_le hy1) W.minPos_pos.le (prefixProb_nonneg _ _ _ _ _ _)
  obtain ⟨yseq, hy0, hy1⟩ := hex_path n le_rfl
  rw [prefixProb_n_eq_pathProb] at hy0 hy1
  rw [avgErr, sum_condErr_eq_sum_sub]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  have hterm_nn : ∀ y : Fin n → Y,
      0 ≤ (∑ m : Fin M, pathProb W C.enc m y) - pathProb W C.enc (C.dec y) y := by
    intro y
    rw [sub_nonneg]
    exact Finset.single_le_sum (fun m _ => pathProb_nonneg W C.enc m y) (Finset.mem_univ (C.dec y))
  let m_other : Fin M := if C.dec yseq = m0 then m1 else m0
  have hne : m_other ≠ C.dec yseq := by
    dsimp [m_other]; split_ifs with h
    · rw [h]; exact hm01.symm
    · exact Ne.symm h
  have hother : W.minPos ^ n ≤ pathProb W C.enc m_other yseq := by
    dsimp [m_other]; split_ifs <;> assumption
  have hpair : pathProb W C.enc m_other yseq + pathProb W C.enc (C.dec yseq) yseq ≤
      ∑ m : Fin M, pathProb W C.enc m yseq := by
    calc pathProb W C.enc m_other yseq + pathProb W C.enc (C.dec yseq) yseq
        = ∑ m ∈ ({m_other, C.dec yseq} : Finset (Fin M)), pathProb W C.enc m yseq := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ m : Fin M, pathProb W C.enc m yseq :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun m _ _ => pathProb_nonneg W C.enc m yseq)
  have hsingle : W.minPos ^ n ≤
      (∑ m : Fin M, pathProb W C.enc m yseq) - pathProb W C.enc (C.dec yseq) yseq := by
    linarith
  exact hsingle.trans (Finset.single_le_sum (fun y _ => hterm_nn y) (Finset.mem_univ yseq))

lemma optAvgErr_pos_of_pairwiseIntersecting {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) (n M : ℕ) (hM : 2 ≤ M) :
    0 < optAvgErr W n M := by
  have hpos : 0 < W.minPos ^ n / (M : ℝ) := by
    have hm : 0 < W.minPos := W.minPos_pos
    have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  exact lt_of_lt_of_le hpos (optAvgErr_ge_minPos_pow_of_pairwiseIntersecting W hpi n M hM)

lemma optAvgErr_pos_of_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (n M : ℕ) (hM : 2 ≤ M) :
    0 < optAvgErr W n M :=
  optAvgErr_pos_of_pairwiseIntersecting W (W.isStrictlyPositive_implies_pairwiseIntersecting hpos) n M hM

/-- Helper: active-output sequences sum equals trimmed-channel sequences sum. -/
private lemma condErr_trim_eq {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ}
    (C : FeedbackCode X Y n M)
    (C' : FeedbackCode X { y : Y // y ∈ W.activeOutputs } n M)
    (henc : ∀ t m pref, C'.enc.encode t m pref = C.enc.encode t m (fun i => (pref i).1))
    (hdec : ∀ y, C'.dec y = C.dec (fun t => (y t).1))
    (m : Fin M) :
    condErr W.trimZeroCols C' m = condErr W C m := by
  classical
  unfold condErr
  let activeSeqs : Finset (Fin n → Y) := Finset.univ.filter (fun y => ∀ t : Fin n, y t ∈ W.activeOutputs)
  have hzero : ∀ y : Fin n → Y, y ∉ activeSeqs →
      (if C.dec y = m then 0 else pathProb W C.enc m y) = 0 := by
    intro y hy
    simp only [activeSeqs, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hy
    obtain ⟨t, ht⟩ := hy
    have hp : pathProb W C.enc m y = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      rw [DMC.mem_activeOutputs_iff] at ht
      push Not at ht
      exact le_antisymm (ht _) (W.nonneg _ _)
    simp [hp]
  rw [← Finset.sum_subset (Finset.subset_univ activeSeqs) (fun y _ hy => hzero y hy)]
  apply Finset.sum_nbij (fun y : Fin n → { y : Y // y ∈ W.activeOutputs } => fun t => (y t).1)
  · intro y _
    simp [activeSeqs]
  · intro y₁ _ y₂ _ h
    funext t
    exact Subtype.ext (congr_fun h t)
  · intro y hy
    have hy' : ∀ t : Fin n, y t ∈ W.activeOutputs := (Finset.mem_filter.mp hy).2
    refine ⟨fun t => ⟨y t, hy' t⟩, Finset.mem_univ _, rfl⟩
  · intro y _
    rw [hdec y]
    have hpath : pathProb W.trimZeroCols C'.enc m y = pathProb W C.enc m (fun t => (y t).1) := by
      unfold pathProb DMC.trimZeroCols
      apply Finset.prod_congr rfl
      intro t _
      dsimp only
      rw [henc t m (prefixOf y t)]
      rfl
    rw [hpath]

/-- Trimming all-zero output columns preserves `optAvgErr` and `optMaxErr`. -/
lemma optAvgErr_trimZeroCols {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) :
    optAvgErr W.trimZeroCols n M = optAvgErr W n M := by
  classical
  obtain ⟨y₀, hy₀⟩ := W.activeOutputs_nonempty
  apply le_antisymm
  · obtain ⟨C, hC⟩ := optAvgErr_attained W n M hM
    rw [← hC]
    let C' : FeedbackCode X { y : Y // y ∈ W.activeOutputs } n M :=
      { enc := ⟨fun t m pref => C.enc.encode t m (fun i => (pref i).1)⟩
        dec := fun y => C.dec (fun t => (y t).1) }
    refine (optAvgErr_le W.trimZeroCols C').trans (le_of_eq ?_)
    unfold avgErr
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    exact condErr_trim_eq W C C' (fun _ _ _ => rfl) (fun _ => rfl) m
  · have : Nonempty { y : Y // y ∈ W.activeOutputs } := ⟨⟨y₀, hy₀⟩⟩
    obtain ⟨C', hC'⟩ := optAvgErr_attained W.trimZeroCols n M hM
    rw [← hC']
    let proj : Y → { y : Y // y ∈ W.activeOutputs } :=
      fun y => if h : y ∈ W.activeOutputs then ⟨y, h⟩ else ⟨y₀, hy₀⟩
    let C : FeedbackCode X Y n M :=
      { enc := ⟨fun t m pref => C'.enc.encode t m (fun i => proj (pref i))⟩
        dec := fun y => C'.dec (fun t => proj (y t)) }
    refine (optAvgErr_le W C).trans (le_of_eq ?_)
    unfold avgErr
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    symm
    refine condErr_trim_eq W C C' ?_ ?_ m
    · intro t m pref
      dsimp [C, proj]
      congr 1; funext i; simp [(pref i).2]
    · intro y
      dsimp [C, proj]
      congr 1; funext t; simp [(y t).2]

lemma optMaxErr_trimZeroCols {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) :
    optMaxErr W.trimZeroCols n M = optMaxErr W n M := by
  classical
  obtain ⟨y₀, hy₀⟩ := W.activeOutputs_nonempty
  apply le_antisymm
  · obtain ⟨C, hC⟩ := optMaxErr_attained W n M hM
    rw [← hC]
    let C' : FeedbackCode X { y : Y // y ∈ W.activeOutputs } n M :=
      { enc := ⟨fun t m pref => C.enc.encode t m (fun i => (pref i).1)⟩
        dec := fun y => C.dec (fun t => (y t).1) }
    refine (optMaxErr_le W.trimZeroCols C').trans (le_of_eq ?_)
    simp only [maxErr, hM, ↓reduceDIte]
    congr 1; funext m
    exact condErr_trim_eq W C C' (fun _ _ _ => rfl) (fun _ => rfl) m
  · have : Nonempty { y : Y // y ∈ W.activeOutputs } := ⟨⟨y₀, hy₀⟩⟩
    obtain ⟨C', hC'⟩ := optMaxErr_attained W.trimZeroCols n M hM
    rw [← hC']
    let proj : Y → { y : Y // y ∈ W.activeOutputs } :=
      fun y => if h : y ∈ W.activeOutputs then ⟨y, h⟩ else ⟨y₀, hy₀⟩
    let C : FeedbackCode X Y n M :=
      { enc := ⟨fun t m pref => C'.enc.encode t m (fun i => proj (pref i))⟩
        dec := fun y => C'.dec (fun t => proj (y t)) }
    refine (optMaxErr_le W C).trans (le_of_eq ?_)
    simp only [maxErr, hM, ↓reduceDIte]
    congr 1; funext m
    symm
    refine condErr_trim_eq W C C' ?_ ?_ m
    · intro t m pref
      dsimp [C, proj]
      congr 1; funext i; simp [(pref i).2]
    · intro y
      dsimp [C, proj]
      congr 1; funext t; simp [(y t).2]

/-! ### 5. Normalized Exponents (Real & `ENNReal`) and Exact Message Counts -/

/-- Exact integer message count `M_n = ⌈exp(n R)⌉` (always `≥ 1`). -/
noncomputable def exactMsgCount (n : ℕ) (R : ℝ) : ℕ :=
  Nat.ceil (Real.exp ((n : ℝ) * R))

lemma exactMsgCount_pos (n : ℕ) (R : ℝ) : 0 < exactMsgCount n R :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

/-- Real-valued average-error exponent `-(1/n) * ln P_av^*(n, M)`. -/
noncomputable def expAvReal {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) : ℝ :=
  -(1 / (n : ℝ)) * Real.log (optAvgErr W n M)

/-- Real-valued max-error exponent `-(1/n) * ln P_max^*(n, M)`. -/
noncomputable def expMaxReal {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) : ℝ :=
  -(1 / (n : ℝ)) * Real.log (optMaxErr W n M)

/-- Extended nonnegative error exponent mapping `p ≤ 0` cleanly to `⊤` (`+∞`). -/
noncomputable def errorExponent (n : ℕ) (p : ℝ) : ENNReal :=
  if p ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log p / (n : ℝ))

noncomputable def expAv {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) : ENNReal :=
  errorExponent n (optAvgErr W n M)

noncomputable def expMax {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) : ENNReal :=
  errorExponent n (optMaxErr W n M)

lemma expAv_eq_ofReal {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (hpos : 0 < optAvgErr W n M) :
    expAv W n M = ENNReal.ofReal (expAvReal W n M) := by
  unfold expAv errorExponent expAvReal
  have hnot : ¬ (optAvgErr W n M ≤ 0) := not_le_of_gt hpos
  simp only [hnot, ↓reduceIte]
  congr 1; ring

lemma expMax_eq_ofReal {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (hpos : 0 < optMaxErr W n M) :
    expMax W n M = ENNReal.ofReal (expMaxReal W n M) := by
  unfold expMax errorExponent expMaxReal
  have hnot : ¬ (optMaxErr W n M ≤ 0) := not_le_of_gt hpos
  simp only [hnot, ↓reduceIte]
  congr 1; ring

lemma expMaxReal_le_expAvReal {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (hM : 0 < M) (hpos : 0 < optAvgErr W n M) :
    expMaxReal W n M ≤ expAvReal W n M := by
  unfold expMaxReal expAvReal
  have hle : optAvgErr W n M ≤ optMaxErr W n M := optAvgErr_le_optMaxErr W n M hM
  have hlog : Real.log (optAvgErr W n M) ≤ Real.log (optMaxErr W n M) :=
    Real.log_le_log hpos hle
  have hn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
  nlinarith

lemma expMax_le_expAv {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (hM : 0 < M) :
    expMax W n M ≤ expAv W n M := by
  unfold expMax expAv errorExponent
  have hle := optAvgErr_le_optMaxErr W n M hM
  by_cases h1 : optMaxErr W n M ≤ 0
  · have h2 : optAvgErr W n M ≤ 0 := hle.trans h1
    simp [h1, h2]
  · by_cases h2 : optAvgErr W n M ≤ 0
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      have h2pos : 0 < optAvgErr W n M := lt_of_not_ge h2
      apply ENNReal.ofReal_le_ofReal
      have hlog := Real.log_le_log h2pos hle
      exact div_le_div_of_nonneg_right (neg_le_neg hlog) (Nat.cast_nonneg n)

/-! ### 6. Code-Tree DP Operators (`g_unnorm`, `g_n`, `T_unnorm`, `T_n`, `U_n`) -/

/-- Unnormalized ML-error terminal functional `∑_i e^{n X_i} - max_i e^{n X_i}`. -/
noncomputable def g_unnorm (n M : ℕ) (X : Fin M → ℝ) : ℝ :=
  if h : 0 < M then
    (∑ i : Fin M, Real.exp ((n : ℝ) * X i)) -
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i => Real.exp ((n : ℝ) * X i))
  else 0

lemma g_unnorm_pos (n M : ℕ) (hM : 2 ≤ M) (X : Fin M → ℝ) : 0 < g_unnorm n M X := by
  have hMpos : 0 < M := by omega
  simp only [g_unnorm, hMpos, ↓reduceDIte]
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hMpos⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i => Real.exp ((n : ℝ) * X i))
  rw [hi₀]
  let j₀ : Fin M := if i₀ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne_ij : j₀ ≠ i₀ := by
    dsimp [j₀]; split_ifs with h
    · rw [h]; intro h'; exact absurd (congr_arg Fin.val h') (by norm_num)
    · exact Ne.symm h
  have hsub : Real.exp ((n : ℝ) * X j₀) + Real.exp ((n : ℝ) * X i₀) ≤
      ∑ i : Fin M, Real.exp ((n : ℝ) * X i) := by
    calc Real.exp ((n : ℝ) * X j₀) + Real.exp ((n : ℝ) * X i₀)
        = ∑ i ∈ ({j₀, i₀} : Finset (Fin M)), Real.exp ((n : ℝ) * X i) := by
          rw [Finset.sum_pair hne_ij]
      _ ≤ ∑ i : Fin M, Real.exp ((n : ℝ) * X i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => (Real.exp_pos _).le)
  linarith [Real.exp_pos ((n : ℝ) * X j₀)]

/-- Normalized log-risk terminal function `g_n(X) = n⁻¹ ln(∑_i e^{n X_i} - max_i e^{n X_i})`. -/
noncomputable def g_n (n M : ℕ) (X : Fin M → ℝ) : ℝ :=
  (1 / (n : ℝ)) * Real.log (g_unnorm n M X)

/-- Unnormalized single-step DP operator `T_unnorm F X = min_a ∑_y F(X + ℓ(a,y)/n)`. -/
noncomputable def T_unnorm {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (F : (Fin M → ℝ) → ℝ) (v : Fin M → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a : Fin M → X =>
    ∑ y : Y, F (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)))

/-- Normalized single-step real-tree DP operator `T_n`. -/
noncomputable def T_n {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) (U : (Fin M → ℝ) → ℝ) (v : Fin M → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a : Fin M → X =>
    (1 / (n : ℝ)) * Real.log (∑ y : Y,
      Real.exp ((n : ℝ) * U (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)))))

/-- Root normalized log-risk `U_n(W, M) = (T_n^[n] g_n)(0)`. -/
noncomputable def U_n {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) : ℝ :=
  (T_n W n M)^[n] (g_n n M) (fun _ => 0)

/-- Total normalized log-mass `totalMass n X = n⁻¹ ln ∑_i e^{n X_i}`. -/
noncomputable def totalMass (n M : ℕ) (X : Fin M → ℝ) : ℝ :=
  (1 / (n : ℝ)) * Real.log (∑ i : Fin M, Real.exp ((n : ℝ) * X i))

lemma T_unnorm_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (n M : ℕ) {F : (Fin M → ℝ) → ℝ} (hF : ∀ v, 0 < F v) (v : Fin M → ℝ) :
    0 < T_unnorm W n M F v := by
  unfold T_unnorm
  rw [Finset.lt_inf'_iff]
  intro a _
  exact Finset.sum_pos (fun y _ => hF _) Finset.univ_nonempty

lemma T_unnorm_iter_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (n M : ℕ) (hM : 2 ≤ M) :
    ∀ k v, 0 < (T_unnorm W n M)^[k] (g_unnorm n M) v
  | 0, v => g_unnorm_pos n M hM v
  | k + 1, v => by
    rw [Function.iterate_succ_apply']
    exact T_unnorm_pos W n M (T_unnorm_iter_pos W n M hM k) v

/-- `T_n` is conjugate to `T_unnorm` via `x ↦ n⁻¹ * log x` on positive functions. -/
lemma T_n_eq_log_T_unnorm {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {n M : ℕ} (hn : 0 < n) {F : (Fin M → ℝ) → ℝ} (hF : ∀ v, 0 < F v)
    (v : Fin M → ℝ) :
    T_n W n M (fun u => (1 / (n : ℝ)) * Real.log (F u)) v =
      (1 / (n : ℝ)) * Real.log (T_unnorm W n M F v) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : ∀ a : Fin M → X,
      (1 / (n : ℝ)) * Real.log (∑ y : Y,
        Real.exp ((n : ℝ) * ((1 / (n : ℝ)) * Real.log (F (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)))))) =
      (1 / (n : ℝ)) * Real.log (∑ y : Y, F (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ))) := by
    intro a
    congr 1; congr 1
    apply Finset.sum_congr rfl
    intro y _
    have hmul : (n : ℝ) * ((1 / (n : ℝ)) * Real.log (F (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)))) =
        Real.log (F (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ))) := by
      field_simp [hnR.ne']
    rw [hmul, Real.exp_log (hF _)]
  unfold T_n T_unnorm
  simp_rw [h1]
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun a : Fin M → X => ∑ y : Y, F (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ))) := by
    rw [Finset.lt_inf'_iff]
    intro a _
    exact Finset.sum_pos (fun y _ => hF _) Finset.univ_nonempty
  apply le_antisymm
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a : Fin M → X => ∑ y : Y, F (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)))
    rw [ha₀]
    exact Finset.inf'_le (fun a : Fin M → X => (1 / (n : ℝ)) * Real.log
      (∑ y : Y, F (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)))) (Finset.mem_univ a₀)
  · rw [Finset.le_inf'_iff]
    intro a _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log hmin_pos (Finset.inf'_le (fun a' => ∑ y : Y, F _) (Finset.mem_univ a))

lemma T_n_iter_eq_log_T_unnorm {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {n M : ℕ} (hn : 0 < n) (hM : 2 ≤ M) :
    ∀ k v, (T_n W n M)^[k] (g_n n M) v =
      (1 / (n : ℝ)) * Real.log ((T_unnorm W n M)^[k] (g_unnorm n M) v)
  | 0, v => rfl
  | k + 1, v => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (T_n W n M)^[k] (g_n n M) =
        fun u => (1 / (n : ℝ)) * Real.log ((T_unnorm W n M)^[k] (g_unnorm n M) u) :=
      funext (T_n_iter_eq_log_T_unnorm W hn hM k)
    rw [hfun]
    exact T_n_eq_log_T_unnorm W hn (T_unnorm_iter_pos W n M hM k) v

/-- Non-dependent `cons` on `Fin k → Y`. -/
def consSeq {Y : Type*} {k : ℕ} (y0 : Y) (yt : Fin k → Y) : Fin (k + 1) → Y :=
  Fin.cons (α := fun _ => Y) y0 yt

/-- Exact backward DP identity for the unnormalized operator on strictly positive channels. -/
lemma T_unnorm_iter_eq_min_sum {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {n M : ℕ} (hn : 0 < n) (hM : 0 < M) :
    ∀ (k : ℕ) (v : Fin M → ℝ),
      (T_unnorm W n M)^[k] (g_unnorm n M) v =
        Finset.univ.inf' Finset.univ_nonempty
          (fun enc : FeedbackEncoder X Y k M =>
            ∑ y : Fin k → Y,
              g_unnorm n M (fun i => v i + Real.log (pathProb W enc i y) / (n : ℝ)))
  | 0, v => by
    have hval : ∀ enc : FeedbackEncoder X Y 0 M,
        (∑ y : Fin 0 → Y, g_unnorm n M (fun i => v i + Real.log (pathProb W enc i y) / (n : ℝ))) =
          g_unnorm n M v := by
      intro enc
      have huniq : ∀ y : Fin 0 → Y, y = Fin.elim0 := fun y => funext (fun i => Fin.elim0 i)
      rw [Finset.sum_eq_single Fin.elim0]
      · simp [pathProb]
      · intro y _ hy; exact absurd (huniq y) hy
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hval]
    simp
  | k + 1, v => by
    rw [Function.iterate_succ_apply']
    let mkEnc : (Fin M → X) × (Y → FeedbackEncoder X Y k M) → FeedbackEncoder X Y (k + 1) M :=
      fun p => ⟨fun t =>
        Fin.cases (motive := fun t : Fin (k + 1) => Fin M → (Fin t.1 → Y) → X)
          (fun i _ => p.1 i)
          (fun t' i pref => (p.2 (pref ⟨0, Nat.succ_pos t'.1⟩)).encode t' i (fun s => pref s.succ))
          t⟩
    let splitEncFun : FeedbackEncoder X Y (k + 1) M → (Fin M → X) × (Y → FeedbackEncoder X Y k M) :=
      fun enc =>
        (fun i => enc.encode 0 i Fin.elim0,
         fun y0 => ⟨fun t i pref => enc.encode t.succ i (consSeq y0 pref)⟩)
    let splitY : (Fin (k + 1) → Y) ≃ Y × (Fin k → Y) :=
      { toFun := fun y => (y 0, fun t => y t.succ)
        invFun := fun p => consSeq p.1 p.2
        left_inv := fun y => by
          funext t; refine Fin.cases ?_ ?_ t <;> simp [consSeq]
        right_inv := fun ⟨y0, yt⟩ => by
          ext <;> simp [consSeq] }
    have hmk_left : ∀ enc : FeedbackEncoder X Y (k + 1) M, mkEnc (splitEncFun enc) = enc := by
      intro enc
      cases enc with | mk f =>
      simp only [mkEnc, splitEncFun, FeedbackEncoder.mk.injEq]
      funext t
      refine Fin.cases ?_ ?_ t
      · funext i pref
        simp only [Fin.cases_zero]; congr 1; funext s; exact Fin.elim0 s
      · intro t'
        funext i pref
        simp only [Fin.cases_succ]
        congr 1
        funext s
        refine Fin.cases ?_ ?_ s
        · simp [consSeq]
        · intro s'; simp [consSeq]
    have hpath_split : ∀ (a : Fin M → X) (cont : Y → FeedbackEncoder X Y k M)
        (y0 : Y) (yt : Fin k → Y) (i : Fin M),
        Real.log (pathProb W (mkEnc (a, cont)) i (consSeq y0 yt)) =
          Real.log (W.prob (a i) y0) + Real.log (pathProb W (cont y0) i yt) := by
      intro a cont y0 yt i
      have hprod : pathProb W (mkEnc (a, cont)) i (consSeq y0 yt) =
          W.prob (a i) y0 * pathProb W (cont y0) i yt := by
        unfold pathProb
        rw [Fin.prod_univ_succ]
        rfl
      rw [hprod, Real.log_mul (hpos _ _).ne' (pathProb_pos_of_pos W hpos _ _ _).ne']
    have hsum_split : ∀ (a : Fin M → X) (cont : Y → FeedbackEncoder X Y k M),
        (∑ y : Fin (k + 1) → Y,
          g_unnorm n M (fun i => v i + Real.log (pathProb W (mkEnc (a, cont)) i y) / (n : ℝ))) =
        ∑ y0 : Y, ∑ yt : Fin k → Y,
          g_unnorm n M (fun i => (v i + Real.log (W.prob (a i) y0) / (n : ℝ)) +
            Real.log (pathProb W (cont y0) i yt) / (n : ℝ)) := by
      intro a cont
      rw [← Equiv.sum_comp splitY.symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y0 _
      apply Finset.sum_congr rfl
      intro yt _
      congr 1; funext i
      dsimp [splitY]
      rw [hpath_split a cont y0 yt i, add_div, add_assoc]
    change Finset.univ.inf' Finset.univ_nonempty (fun a : Fin M → X => ∑ y0 : Y,
      (T_unnorm W n M)^[k] (g_unnorm n M)
        (fun i => v i + Real.log (W.prob (a i) y0) / (n : ℝ))) = _
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro enc _
      let p := splitEncFun enc
      have henc : enc = mkEnc p := (hmk_left enc).symm
      rw [henc, hsum_split p.1 p.2]
      refine (Finset.inf'_le (fun a : Fin M → X => ∑ y0 : Y,
        (T_unnorm W n M)^[k] (g_unnorm n M)
          (fun i => v i + Real.log (W.prob (a i) y0) / (n : ℝ))) (Finset.mem_univ p.1)).trans ?_
      apply Finset.sum_le_sum
      intro y0 _
      rw [T_unnorm_iter_eq_min_sum W hpos hn hM k (fun i => v i + Real.log (W.prob (p.1 i) y0) / (n : ℝ))]
      exact Finset.inf'_le (fun c : FeedbackEncoder X Y k M => ∑ yt : Fin k → Y,
        g_unnorm n M (fun i => (v i + Real.log (W.prob (p.1 i) y0) / (n : ℝ)) +
          Real.log (pathProb W c i yt) / (n : ℝ))) (Finset.mem_univ (p.2 y0))
    · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun a : Fin M → X => ∑ y0 : Y,
          (T_unnorm W n M)^[k] (g_unnorm n M) (fun i => v i + Real.log (W.prob (a i) y0) / (n : ℝ)))
      rw [ha₀]
      have hchoose : ∀ y0 : Y, ∃ c : FeedbackEncoder X Y k M,
          (∑ yt : Fin k → Y, g_unnorm n M (fun i => (v i + Real.log (W.prob (a₀ i) y0) / (n : ℝ)) +
            Real.log (pathProb W c i yt) / (n : ℝ))) =
          (T_unnorm W n M)^[k] (g_unnorm n M) (fun i => v i + Real.log (W.prob (a₀ i) y0) / (n : ℝ)) := by
        intro y0
        rw [T_unnorm_iter_eq_min_sum W hpos hn hM k]
        obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun c : FeedbackEncoder X Y k M => ∑ yt : Fin k → Y,
            g_unnorm n M (fun i => (v i + Real.log (W.prob (a₀ i) y0) / (n : ℝ)) +
              Real.log (pathProb W c i yt) / (n : ℝ)))
        exact ⟨c, hc.symm⟩
      choose cont hcont using hchoose
      have hEq : (∑ y0 : Y, (T_unnorm W n M)^[k] (g_unnorm n M)
            (fun i => v i + Real.log (W.prob (a₀ i) y0) / (n : ℝ))) =
          ∑ y : Fin (k + 1) → Y,
            g_unnorm n M (fun i => v i + Real.log (pathProb W (mkEnc (a₀, cont)) i y) / (n : ℝ)) := by
        rw [hsum_split a₀ cont]
        apply Finset.sum_congr rfl
        intro y0 _
        exact (hcont y0).symm
      rw [hEq]
      exact Finset.inf'_le (fun enc : FeedbackEncoder X Y (k + 1) M => ∑ y : Fin (k + 1) → Y,
        g_unnorm n M (fun i => v i + Real.log (pathProb W enc i y) / (n : ℝ)))
        (Finset.mem_univ (mkEnc (a₀, cont)))

/-- **Exact operational DP bridge**: For strictly positive `W`, `n > 0`, `M ≥ 2`,
    `U_n W n M = Real.log M / n - expAvReal W n M`. -/
theorem U_n_eq_rate_sub_expAvReal {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {n M : ℕ} (hn : 0 < n) (hM : 2 ≤ M) :
    U_n W n M = Real.log (M : ℝ) / (n : ℝ) - expAvReal W n M := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMpos : 0 < M := by omega
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  unfold U_n
  rw [T_n_iter_eq_log_T_unnorm W hn hM n (fun _ => 0)]
  rw [T_unnorm_iter_eq_min_sum W hpos hn hMpos n (fun _ => 0)]
  have hsim : ∀ enc : FeedbackEncoder X Y n M,
      (∑ y : Fin n → Y, g_unnorm n M (fun i => 0 + Real.log (pathProb W enc i y) / (n : ℝ))) =
      ∑ y : Fin n → Y, mlTail W enc y := by
    intro enc
    apply Finset.sum_congr rfl
    intro y _
    simp only [g_unnorm, mlTail, hMpos, ↓reduceDIte, zero_add]
    have hexp : ∀ i : Fin M,
        Real.exp ((n : ℝ) * (Real.log (pathProb W enc i y) / (n : ℝ))) = pathProb W enc i y := by
      intro i
      rw [mul_div_cancel₀ _ hnR.ne', Real.exp_log (pathProb_pos_of_pos W hpos enc i y)]
    simp_rw [hexp]
  simp_rw [hsim]
  have hinf_eq : Finset.univ.inf' Finset.univ_nonempty
      (fun enc : FeedbackEncoder X Y n M => ∑ y : Fin n → Y, mlTail W enc y) =
      sInf (Set.range (fun enc : FeedbackEncoder X Y n M => ∑ y : Fin n → Y, mlTail W enc y)) := by
    apply le_antisymm
    · apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨enc, rfl⟩
      exact Finset.inf'_le (fun e => ∑ y, mlTail W e y) (Finset.mem_univ enc)
    · obtain ⟨enc, _, henc⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun e : FeedbackEncoder X Y n M => ∑ y : Fin n → Y, mlTail W e y)
      rw [henc]
      exact csInf_le ⟨0, by rintro _ ⟨e, rfl⟩; exact Finset.sum_nonneg (fun y _ => mlTail_nonneg W e y)⟩
        ⟨enc, rfl⟩
  rw [hinf_eq]
  have hopt := optAvgErr_eq_min_mlTail W n M hMpos
  have hopt_pos : 0 < optAvgErr W n M := optAvgErr_pos_of_pos W hpos n M hM
  have hsInf_eq : sInf (Set.range (fun enc : FeedbackEncoder X Y n M => ∑ y : Fin n → Y, mlTail W enc y)) =
      (M : ℝ) * optAvgErr W n M := by
    rw [hopt, mul_div_cancel₀ _ hMR.ne']
  rw [hsInf_eq, Real.log_mul hMR.ne' hopt_pos.ne']
  unfold expAvReal
  ring

/-- `T_n` is monotone in `U`. -/
lemma T_n_mono {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {n M : ℕ} (hn : 0 < n) {U₁ U₂ : (Fin M → ℝ) → ℝ}
    (h : ∀ v, U₁ v ≤ U₂ v) (v : Fin M → ℝ) :
    T_n W n M U₁ v ≤ T_n W n M U₂ v := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold T_n
  rw [Finset.le_inf'_iff]
  intro a _
  refine (Finset.inf'_le _ (Finset.mem_univ a)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.log_le_log (Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty)
  exact Finset.sum_le_sum (fun y _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h _) hnR.le))

/-- Exact translation equivariance of `T_n`. -/
lemma T_n_add_const {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {n M : ℕ} (hn : 0 < n) (U : (Fin M → ℝ) → ℝ) (c : ℝ) (v : Fin M → ℝ) :
    T_n W n M (fun u => U u + c) v = T_n W n M U v + c := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ a : Fin M → X,
      (1 / (n : ℝ)) * Real.log (∑ y : Y,
        Real.exp ((n : ℝ) * (U (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)) + c))) =
      (1 / (n : ℝ)) * Real.log (∑ y : Y,
        Real.exp ((n : ℝ) * U (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)))) + c := by
    intro a
    have hfac : (∑ y : Y, Real.exp ((n : ℝ) * (U (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)) + c))) =
        Real.exp ((n : ℝ) * c) * ∑ y : Y,
          Real.exp ((n : ℝ) * U (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_add, Real.exp_add, mul_comm]
    rw [hfac, Real.log_mul (Real.exp_pos _).ne'
      (Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_exp]
    field_simp [hnR.ne']
    ring
  unfold T_n
  simp_rw [hterm]
  apply le_antisymm
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a : Fin M → X => (1 / (n : ℝ)) * Real.log (∑ y : Y,
        Real.exp ((n : ℝ) * U (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)))))
    rw [ha₀]
    exact Finset.inf'_le (fun a : Fin M → X => (1 / (n : ℝ)) * Real.log (∑ y : Y,
      Real.exp ((n : ℝ) * U (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)))) + c)
      (Finset.mem_univ a₀)
  · rw [Finset.le_inf'_iff]
    intro a _
    linarith [Finset.inf'_le (fun a' : Fin M → X => (1 / (n : ℝ)) * Real.log (∑ y : Y,
      Real.exp ((n : ℝ) * U (fun i => v i + Real.log (W.prob (a' i) y) / (n : ℝ))))) (Finset.mem_univ a)]

/-- `totalMass` is an exact fixed point of `T_n` on strictly positive channels! -/
lemma T_n_totalMass {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (v : Fin M → ℝ) :
    T_n W n M (totalMass n M) v = totalMass n M v := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hconst : ∀ a : Fin M → X,
      (1 / (n : ℝ)) * Real.log (∑ y : Y,
        Real.exp ((n : ℝ) * totalMass n M (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)))) =
      totalMass n M v := by
    intro a
    unfold totalMass
    have hinner : ∀ y : Y,
        Real.exp ((n : ℝ) * ((1 / (n : ℝ)) * Real.log
          (∑ i : Fin M, Real.exp ((n : ℝ) * (v i + Real.log (W.prob (a i) y) / (n : ℝ)))))) =
        ∑ i : Fin M, Real.exp ((n : ℝ) * v i) * W.prob (a i) y := by
      intro y
      let S := ∑ i : Fin M, Real.exp ((n : ℝ) * (v i + Real.log (W.prob (a i) y) / (n : ℝ)))
      have hsum_pos : 0 < S := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
      have hmul : (n : ℝ) * ((1 / (n : ℝ)) * Real.log S) = Real.log S := by field_simp [hnR.ne']
      change Real.exp ((n : ℝ) * ((1 / (n : ℝ)) * Real.log S)) = _
      rw [hmul, Real.exp_log hsum_pos]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_add, mul_div_cancel₀ _ hnR.ne', Real.exp_add, Real.exp_log (hpos (a i) y)]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hrow : ∀ i : Fin M, (∑ y : Y, Real.exp ((n : ℝ) * v i) * W.prob (a i) y) =
        Real.exp ((n : ℝ) * v i) := by
      intro i
      rw [← Finset.mul_sum, W.row_sum (a i), mul_one]
    simp_rw [hrow]
  unfold T_n
  simp_rw [hconst]
  simp

/-- **Exact fixed-point bound for `T_n` iterates**:
    `(T_n W n M)^[k] (g_n n M) v ≤ totalMass n M v` for all `k` and `v`. -/
lemma T_n_iter_le_totalMass {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {n M : ℕ} (hn : 0 < n) (hM : 2 ≤ M) :
    ∀ k v, (T_n W n M)^[k] (g_n n M) v ≤ totalMass n M v
  | 0, v => by
    have hMpos : 0 < M := by omega
    have hgp : 0 < g_unnorm n M v := g_unnorm_pos n M hM v
    unfold g_n totalMass
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log hgp
    simp only [g_unnorm, hMpos, ↓reduceDIte]
    have hsup_nn : 0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hMpos⟩⟩)
        (fun i => Real.exp ((n : ℝ) * v i)) :=
      le_trans (Real.exp_pos _).le (Finset.le_sup' (fun i => Real.exp ((n : ℝ) * v i))
        (Finset.mem_univ ⟨0, hMpos⟩))
    linarith
  | k + 1, v => by
    rw [Function.iterate_succ_apply']
    calc T_n W n M ((T_n W n M)^[k] (g_n n M)) v
        ≤ T_n W n M (totalMass n M) v :=
          T_n_mono W hn (T_n_iter_le_totalMass W hpos hn hM k) v
      _ = totalMass n M v := T_n_totalMass W hpos hn (by omega) v

lemma totalMass_le_log_div {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {v : Fin M → ℝ}
    (hv : ∀ i, v i ≤ 0) : totalMass n M v ≤ Real.log (M : ℝ) / (n : ℝ) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold totalMass
  rw [one_div, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hnR.le
  apply Real.log_le_log (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty)
  calc ∑ i : Fin M, Real.exp ((n : ℝ) * v i)
      ≤ ∑ _i : Fin M, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hnR.le (hv i)))
    _ = (M : ℝ) := by simp

end FeedbackDMC
