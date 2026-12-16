module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# Support-dependent steps for finite channels

These lemmas count surviving messages, check the two induction steps
for singular channels, and bound the effect of deleting labels on
the average number of changes per surviving label.
-/

@[expose] public section
namespace RateChecks

open Finset

variable {I Y : Type} [Fintype I] [Fintype Y]

/-- Count compatible labels on one branch of a singular channel. -/
lemma singular_mass (accept : I → Bool) (w : ℝ) :
    (∑ i, if accept i then w else 0) =
      ((univ.filter fun i => accept i).card : ℝ) * w := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Expected survivor count when each label survives with probability at least r. -/
theorem surviving_count (accept : I → Y → Bool) (Q : Y → ℝ) (r : ℝ)
    (h : ∀ i, r ≤ ∑ y, if accept i y then Q y else 0) :
    Fintype.card I * r ≤ ∑ y, Q y * ((univ.filter fun i => accept i y).card : ℝ) := by
  have hu := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_const, nsmul_eq_mul, card_univ, sum_comm] at hu
  refine hu.trans_eq (sum_congr rfl fun y _ => ?_)
  rw [singular_mass (fun i => accept i y), mul_comm]

/-- At a bounded stopping time the mass above the cutoff cannot vanish. -/
theorem retained_mass (Q X : I → ℝ) (c : ℝ) (hc : 0 ≤ c) (hp : ∀ i, 0 ≤ Q i)
    (hs : ∑ i, Q i = 1) (hm : 1 ≤ ∑ i, Q i * X i) :
    1-c ≤ ∑ i, if c < X i then Q i * X i else 0 := by
  have hx (i : I) : Q i * X i ≤
      Q i * c + (if c < X i then Q i * X i else 0) := by
    split
    · exact le_add_of_nonneg_left (mul_nonneg (hp i) hc)
    next h =>
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (hp i)
  have hu := sum_le_sum (s := univ) fun i _ => hx i
  rw [sum_add_distrib, ← sum_mul, hs, one_mul] at hu
  linarith only [hm, hu]

theorem small_population {z a p K L u v : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : 0 ≤ p)
    (hu : u ≤ K*p) (hv : v ≤ L*p) (h : (1-z)*L ≤ (a-z)*K) :
    z*u + (1-z)*v ≤ K*(a*p) := by
  linarith only [mul_le_mul_of_nonneg_left hu hz,
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hz'), mul_le_mul_of_nonneg_right h hp]

theorem large_population (W Z V : Y → ℝ) {p a b : ℝ}
    (hw : ∀ i, 0 ≤ W i) (hp : 0 ≤ p)
    (hv : ∀ i, V i ≤ p*Z i) (hz : ∑ i, W i*Z i ≤ a*b) :
    ∑ i, W i * V i ≤ (p*a)*b := by
  have h := sum_le_sum (s := univ) fun i _ =>
    show W i * V i ≤ p * (W i * Z i) by
      rw [mul_left_comm p]
      exact mul_le_mul_of_nonneg_left (hv i) (hw i)
  rw [← mul_sum] at h
  rw [mul_assoc p]
  exact h.trans (mul_le_mul_of_nonneg_left hz hp)

/-- Deleting a fraction 1-t increases a mean by at most 1-t if
the means of the two groups are within one of each other. -/
theorem deletion_cost {t a b : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (h : a-b ≤ 1) :
    a ≤ t*a + (1-t)*b - Real.log t := by
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht'),
    Real.log_le_sub_one_of_pos ht]

end RateChecks
