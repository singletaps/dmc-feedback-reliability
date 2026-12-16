module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# Dual certificate for a weighted column variance
Rows and columns are indexed by the same finite set of labels.
The diagonal in each row exceeds every other entry by at least one.
-/

@[expose] public section
noncomputable section

namespace RateChecks

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def moment (p : I → ℝ) := ∑ i, p i ^ 2

def H (p : I → ℝ) (i j : I) := (if i = j then (1:ℝ) else 0) - p i - p j + moment p

def bad (p : I → ℝ) (i j : I) := if i = j then 0 else max (moment p - p i - p j) 0

def adj (p : I → ℝ) (i j : I) :=
  if i = j then (∑ k, p k * bad p i k) / p i else -bad p i j

def flow (p : I → ℝ) (i j : I) := H p i j + adj p i j

def loss (p : I → ℝ) := ∑ i, ∑ j, p j * bad p i j ^ 2

def column (p : I → ℝ) (M : I → I → ℝ) (j : I) :=
  ∑ i, p i * (M i j - ∑ k, p k * M k j)^2

def Gap (M : I → I → ℝ) := ∀ i j, i ≠ j → M i j + 1 ≤ M i i

variable {p : I → ℝ} {M : I → I → ℝ}

lemma symmH (p : I → ℝ) (i j : I) : H p i j = H p j i := by
  unfold H
  simp only [eq_comm (a := i) (b := j)]
  ring

lemma symmF (p : I → ℝ) (i j : I) : flow p i j = flow p j i := by
  by_cases h : i = j
  · rw [h]
  simp only [flow, symmH p i j, adj, bad, h, Ne.symm h, ite_false]
  rw [sub_right_comm (moment p) (p i)]

lemma rowH (h : ∑ i, p i = 1) (i : I) : ∑ j, p j * H p i j = 0 := by
  simp only [H, mul_add, mul_sub, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, h, one_mul, ← sq]
  unfold moment
  ring

lemma rowF (h : ∑ i, p i = 1) (i : I) (hi : p i ≠ 0) :
    ∑ j, p j * flow p i j = 0 := by
  simp only [flow, mul_add, sum_add_distrib, rowH h, zero_add]
  have he (j : I) : p j * adj p i j =
      (if i = j then ∑ k, p k * bad p i k else 0) - p j * bad p i j := by
    by_cases hj : i = j
    · subst j
      simp [adj, bad, mul_div_cancel₀ _ hi]
    · simp [adj, hj]
  simp_rw [he]
  simp

lemma flow_sign {i j : I} (hne : i ≠ j) : flow p i j ≤ 0 := by
  simp only [flow, H, adj, bad, hne, ite_false]
  linarith only [le_max_left (moment p - p i - p j) (0:ℝ)]

omit [DecidableEq I] in
lemma vanish {f : I → I → ℝ} (hf : ∀ i j, f i j = f j i)
    (hr : ∀ i, p i ≠ 0 → ∑ j, p j * f i j = 0) (u v : I → ℝ) :
    ∑ i, ∑ j, p i * p j * f i j * (u i + v j) = 0 := by
  simp_rw [mul_add, sum_add_distrib]
  have row (w : I → ℝ) : ∑ i, ∑ j, p i * p j * f i j * w i = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : p i = 0
    · simp [hi]
    · simp_rw [mul_assoc (p i) (p _) (f _ _), ← sum_mul, ← mul_sum, hr i hi]
      simp
  rw [row u, zero_add, sum_comm]
  convert row v using 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hf j i, mul_comm (p j) (p i)]

lemma dual (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) (hg : Gap M) :
    (∑ i, ∑ j, p i * p j * (H p i j ^ 2 - adj p i j ^ 2)) ≤
      ∑ j, p j * column p M j := by
  let u (i : I) := M i i - 1 + p i - moment p
  let v (j : I) := p j - ∑ k, p k * M k j
  have hz := vanish (p := p) (symmF p) (rowF h) u v
  unfold column
  simp_rw [mul_sum]
  rw [sum_comm (f := fun j i => p j * (p i * (M i j - ∑ k, p k * M k j)^2))]
  apply le_trans (le_of_eq (show _ = _ + 2 * (∑ i, ∑ j,
    p i * p j * flow p i j * (u i + v j)) by rw [hz, mul_zero, add_zero]))
  simp_rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let y := M i j - ∑ k, p k * M k j
  have hsign : 0 ≤ flow p i j * (y - H p i j - (u i + v j)) := by
    unfold y u v
    by_cases he : i = j
    · subst j
      rw [show H p i i = 1 - p i - p i + moment p by simp [H]]
      ring_nf
      exact le_rfl
    · apply mul_nonneg_of_nonpos_of_nonpos (flow_sign he)
      simp only [H, he, ite_false]
      linarith [hg i j he]
  have he : 0 ≤ (y-flow p i j)^2 + 2*(flow p i j * (y-H p i j-(u i+v j))) :=
    add_nonneg (sq_nonneg _) (by positivity)
  have ha := mul_nonneg (mul_nonneg (hp i) (hp j)) he
  change _ ≤ p j * (p i * y ^ 2)
  unfold flow at ha ⊢
  linarith only [ha]

theorem centered_energy (h : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i * p j * H p i j ^ 2) =
      moment p - 2 * (∑ i, p i ^ 3) + (moment p)^2 := by
  have hz := vanish (p := p) (symmH p) (fun i _ => rowH h i)
    (fun i => -p i) (fun j => moment p - p j)
  have he (i j : I) : p i * p j * H p i j ^ 2 =
      (if i = j then p i ^ 2 * (1 - 2 * p i + moment p) else 0) +
        p i * p j * H p i j * (-p i + (moment p - p j)) := by
    by_cases h' : i = j
    · subst j; simp [H]; ring
    · simp [H, h']; ring
  simp_rw [he, sum_add_distrib]
  rw [hz, add_zero]
  simp only [sum_ite_eq, mem_univ, ite_true]
  have hf (i : I) : p i ^ 2 * (1 - 2 * p i + moment p) =
      p i ^ 2 - 2 * p i ^ 3 + p i ^ 2 * moment p := by ring
  simp_rw [hf, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  unfold moment
  ring

end RateChecks
