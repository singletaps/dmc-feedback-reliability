module

public import RateChecks.Delay

/-!
# Geometry of the family with two polar rows and a regular simplex

All costs in this file are in units of epsilon squared over two.
The weak-signal Taylor estimate is a separate hypothesis.
-/

@[expose] public section
namespace RateChecks

variable {x y z u t p q v a s : ℝ}

theorem gram_polar (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : s ≤ 4) : p*(1-p)*s ≤ 4*p*(1-p) := by
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hp (sub_nonneg.mpr hp'))]

theorem polar_threshold (hx : 5/12 ≤ x) (hh : x ≤ 1/2) :
    35/36 ≤ 4*x*(1-x) := by
  nlinarith only [hx, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hh)]

/-- Uniform over the triangle of sorted three-label weights. -/
theorem triangle_threshold (hx : x ≤ 5/12) (hy : y ≤ x) (hz : z ≤ y)
    (he : x+y+z = 1) :
    35/36 ≤ 1-(x-y)^2+(36/25-1)*z-36/25*z^2 := by
  have hn : 0 ≤ x-y := sub_nonneg.mpr hy
  rcases le_total z (7/24) with h | h
  · have ht : 0 ≤ z-1/6 := by linarith
    have hi : x-y ≤ z-1/6 := by linarith
    have hk := mul_self_le_mul_self hn hi
    nlinarith only [ht, h, hk, mul_nonneg ht (sub_nonneg.mpr h)]
  · have ht : z ≤ 1/3 := by linarith
    have hi : x-y ≤ 1-3*z := by linarith
    have hk := mul_self_le_mul_self hn hi
    nlinarith only [ht, h, hk, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht)]

theorem polar_support (h : s ≤ 4*t*(1-t)+1/1000000) :
    s ≤ 19/20 + 26/25*(t-37/100) := by
  nlinarith only [h,sq_nonneg (t-37/100)]

/-- z is the projection onto the chosen polar direction, u is the
mass in the two polar rows, and q is the squared norm of the mean. -/
theorem marked_polar_bound (hu : -z ≤ u) (hn : z^2 ≤ q)
    (ht : t ≤ 36/25-(36/25-1)*u) :
    63/100*(37/100*(1-2*z+q)+2/3*(t-q)) ≤ 84/89 := by
  linarith only [hu,hn,ht,sq_nonneg (z+67/89)]

theorem marked_simplex_bound (hz : -(36/25)/127 ≤ z) (hn : 0 ≤ q)
    (ht : t ≤ 36/25) :
    63/100*(37/100*(36/25-2*z+q)+2/3*(t-q)) ≤ 7506891/7937500 := by
  linarith

theorem marked_uniform_margin
    (h : s ≤ 84/89 ∨ s ≤ 7506891/7937500)
    (hp : 0 ≤ p) (hp' : p ≤ 36/25) (ha : 1/3-1/300 ≤ a)
    (hu : u ≤ s+63/100*(1/3-a)*p+1/1000000) :
    u < 19/20 := by
  have he := mul_le_mul_of_nonneg_right
    (show 1/3-a ≤ 1/300 by linarith only [ha]) hp
  rcases h with h | h <;> linarith only [he,h,hp',hu]

/-- A retained portion of total mass w on labels of equal size
decreases to zero at fixed marking budget. -/
theorem small_tail_share {L k T w e : ℝ}
    (hL : 0 ≤ L) (hm : 0 < w)
    (hs : L*k*T ≤ e*w) (hp : p ≤ k*T/w) : L*p ≤ e := by
  apply le_trans (mul_le_mul_of_nonneg_left hp hL)
  rw [← mul_div_assoc,← mul_assoc]
  exact (div_le_iff₀ hm).mpr hs

/-- Comparing second derivatives suffices for the extremal pair test. -/
theorem curvature_gap (ha : a ≤ 1/1000000000)
    (h : 4-52*a ≤ x) (hh : y ≤ 3+52*a) :
    y < x := by
  linarith

end RateChecks
