module

public import RateChecks.Pool

/-!
# Moment and accumulated cost estimates for delayed feedback
-/

@[expose] public section
namespace RateChecks

open Finset

/-- Dominate each likelihood factor by a linear polynomial plus an excess cost. -/
theorem delay_log_moment {a v q : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hq : Real.log a ≤ q) :
    v * Real.log (a/v) ≤ Real.log (1+a) + max (v-1) 0*q := by
  have ho : 0 < 1+a := by positivity
  rcases le_total v 1 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul,add_zero]
    have h₁ := Real.log_le_sub_one_of_pos (show 0 < (a/v)/(1+a) by positivity)
    have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr ho)
    rw [Real.log_div (by positivity) ho.ne'] at h₁
    rw [Real.log_inv] at h₂
    have hu := add_le_add (mul_le_mul_of_nonneg_left h₁ hv.le)
      (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h))
    have hi : v*((a/v)/(1+a)-1)+(1-v)*((1+a)⁻¹-1) = -v/(1+a) := by
      field_simp
      ring
    rw [hi] at hu
    linarith only [hu, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) ho.le]
  · rw [max_eq_left (sub_nonneg.mpr h), Real.log_div ha.ne' hv.ne']
    have hm := Real.log_le_log ha (show a ≤ 1+a by linarith)
    linarith only [hm,mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h),
      mul_nonneg hv.le (Real.log_nonneg h)]

/-- Changing weights on the exceptional inputs costs the oscillation of
one weight times the sum of the coordinate deviations. -/
theorem sparse_shift {I : Type} [Fintype I] (p w c : I → ℝ)
    {r b T : ℝ} (hr : 0 ≤ r)
    (hp : ∑ i, p i = ∑ i, w i)
    (hw : ∀ i, |p i - w i| ≤ r)
    (hc : ∑ i, |c i-b| ≤ T) :
    ∑ i, p i*c i - ∑ i, w i*c i ≤ r*T := by
  have hi : ∑ i, (p i-w i)*(c i-b) ≤ ∑ i, r*|c i-b| := by
    refine sum_le_sum (fun i _ => ?_)
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, hp, sub_self, sub_zero,
    ← mul_sum] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hc hr)

/-- Complete the square in the real block bound, before taking expectations. -/
theorem delay_remainder (s e : ℝ) {D : ℝ} (hd : 0 < D) :
    s*e-D*e^2/2 ≤ s^2/(2*D) := by
  rw [le_div_iff₀ (by positivity : 0 < 2*D)]
  linarith only [sq_nonneg (s-D*e)]

/-- A rank r i lower bounds the active count whenever label i still pays
a positive cost. Costs are in units of the entire time horizon. -/
theorem harmonic_charge {I J : Type} [Fintype I] [Fintype J]
    (cost : J → I → ℝ) (size : J → ℝ) (r : I → ℝ) (T : ℝ)
    (hr : ∀ i, 0 < r i) (hp : ∀ t i, 0 ≤ cost t i)
    (hs : ∀ t i, 0 < cost t i → r i ≤ size t)
    (ht : ∀ i, ∑ t, cost t i ≤ T) :
    ∑ t, (∑ i, cost t i)/size t ≤ T * ∑ i, (r i)⁻¹ := by
  simp_rw [Finset.sum_div]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ t, cost t i/r i := by
      apply sum_le_sum
      intro t _
      rcases (hp t i).eq_or_lt with h | h
      · rw [← h,zero_div,zero_div]
      · exact div_le_div_of_nonneg_left h.le (hr i) (hs t i h)
    _ = (∑ t, cost t i)/r i := (sum_div _ _ _).symm
    _ ≤ T*(r i)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (ht i) (hr i).le

end RateChecks
