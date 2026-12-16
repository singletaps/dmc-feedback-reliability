module

public import RateChecks.Operational

/-!
# Price schedules and the residual gap in the example
-/

@[expose] public section
namespace RateChecks

open Finset
noncomputable section

variable {L s S t r q a U A D : ℝ}

theorem activation_cost (hL : 0 < L) (ht : 0 < t)
    (h : 0 < L - (2*L/t)*max (s+t-S) 0) :
    s+t/2 < S := by
  have he := mul_lt_mul_of_pos_right
    (show (2*L/t)*max (s+t-S) 0 < L by linarith only [h]) ht
  rw [mul_right_comm,div_mul_cancel₀ _ ht.ne'] at he
  have hh := mul_le_mul_of_nonneg_left (le_max_left (s+t-S) 0) hL.le
  apply lt_of_mul_lt_mul_left _ hL.le
  linarith only [he,hh]

/-- The price is bounded below by its values at the left and right
of a distinguished mass s, with the corresponding interval lengths. -/
theorem integral_two_parts {I : Type} [DecidableEq I]
    (parts left : Finset I) (w f : I → ℝ) (hs : left ⊆ parts)
    (hw : ∀ i ∈ parts, 0 ≤ w i) (h₁ : ∑ i ∈ parts, w i = 1)
    (hl : ∑ i ∈ left, w i = s) (hx : ∀ i ∈ left, q ≤ f i)
    (hy : ∀ i ∈ parts \ left, r ≤ f i) :
    s*q+(1-s)*r ≤ ∑ i ∈ parts, w i*f i := by
  have ht : ∑ i ∈ parts \ left, w i = 1-s := by
    rw [sum_sdiff_eq_sub hs,h₁,hl]
  have le₁ : s*q ≤ ∑ i ∈ left, w i*f i := by
    rw [← hl,sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (hw i (hs hi))
  have le₂ : (1-s)*r ≤ ∑ i ∈ parts \ left, w i*f i := by
    rw [← ht,sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy i hi)
      (hw i (mem_sdiff.mp hi).1)
  have he := add_le_add le₂ le₁
  rw [sum_sdiff hs,add_comm] at he
  exact he

theorem intersection_bounds (hx : 219/500 < a) (hy : a < 11/25)
    (hs : |D - 4*a*(1-a)| ≤ 1/1000000) :
    984/1000 < D ∧ D < 986/1000 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hy.le)
  have h₂ : 0 ≤ 1-11/25-a := by linarith only [hy]
  have h₃ := mul_nonneg (sub_nonneg.mpr hy.le) h₂
  rcases abs_le.mp hs with ⟨hl,hu⟩
  constructor <;> linarith only [hl,hu,hx,hy,h₁,h₃]

theorem one_polar_two_ordinary (s : ℝ) :
    1+(36/25-1)*(1-s)-s^2-36/25/2*(1-1/127)*(1-s)^2 < 9/10 := by
  linarith only [sq_nonneg (s-29/100),sq_nonneg (s-28/100),
    sq_nonneg (s-30/100),sq_nonneg s]

theorem step_price_cost :
    max (polarPrice (17/5) (39/100)) (simplexPrice (17/5) (39/100)) +
      1/1000000 < 969/1000 := by
  norm_num [polarPrice, simplexPrice, max_def]

theorem step_small_initial (hq : 1 ≤ q) (hh : q ≤ 3)
    (hd : D ≤ 36/25*(1-1/q)+1/1000000) :
    D-(q-1)/20 < 874/1000 := by
  have hp : 0 < q := by linarith
  have h : q*(1/q) = 1 := mul_div_cancel₀ _ hp.ne'
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [mul_le_mul_of_nonneg_left hd hp.le,h,hh,sq_nonneg (q-3)]

/-- Uniform over all schedules whose averaged price has the two stated bounds. -/
theorem step_envelope_upper (hq : 1 ≤ q) (ha : q ≤ a)
    (hf : 39/100*q+(1-39/100)*r ≤ a)
    (hg : D ≤ 36/25*(1-1/q)+1/1000000)
    (hz : D ≤ 986/1000)
    (hm : r ≤ 17/5 → D ≤ 969/1000) :
    D-(a-1)/20 ≤ 874/1000 := by
  rcases le_total q 3 with h | h
  · linarith only [step_small_initial hq h hg,ha]
  rcases le_total r (17/5) with h₁ | h₁
  · linarith only [hm h₁,h,ha]
  · linarith only [h,h₁,hf,hz]

theorem original_curve_floor
    (hu : min D A - (63/20-1)/20 ≤ U)
    (hd : 984/1000 ≤ D) (ha : 36/25*(1-20/63)-1/1000000 ≤ A) :
    875/1000 ≤ U := by
  rcases le_total D A with h | h
  · rw [min_eq_left h] at hu
    linarith only [hd,hu]
  · rw [min_eq_right h] at hu
    linarith only [ha,hu]

end
end RateChecks
