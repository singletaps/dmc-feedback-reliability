module

public import RateChecks.Layered

/-!
# Scalar logarithmic duality for the message-by-message penalty

The tangent inequality of a concave function of information content
implies an exact exponential bound for arbitrary updated mass.
-/

@[expose] public section
namespace RateChecks.SecondOrder

open Real Finset

variable {u v b t x y s d : ℝ}

theorem tangent_remainder (hv : 0 ≤ v)
    (h : y ≤ x-t*log (v/u)) :
    t*(v*log (v/u)-v+u) ≤ u*x+(x-t)*(v-u)-v*y := by
  linarith only [mul_le_mul_of_nonneg_left h hv]

theorem fenchel_coordinate (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) (b : ℝ) :
    v*b-t*(v*log (v/u)-v+u) ≤ u*t*(exp (b/t)-1) := by
  have hp : 0 < v/u := div_pos hv hu
  have h₁ := add_one_le_exp (b/t-log (v/u))
  rw [exp_sub,exp_log hp] at h₁
  have h₂ := (le_div_iff₀ hp).mp h₁
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_pos hu ht).le
  have he : u*t*((b/t-log (v/u)+1)*(v/u)) = v*b-t*v*log (v/u)+t*v := by
    field_simp
  rw [he] at h₃
  linarith only [h₃]

theorem exact_coordinate (hu : 0 < u) (hv : 0 ≤ v) (ht : 0 < t)
    (h : 0 < v → y ≤ x-t*log (v/u)) :
    v*b-(u*x+(x-t)*(v-u)-v*y) ≤ u*t*(exp (b/t)-1) := by
  rcases eq_or_lt_of_le hv with e | e
  · rw [← e]
    linarith only [mul_pos (mul_pos hu ht) (exp_pos (b/t))]
  · linarith only [fenchel_coordinate hu e ht b,tangent_remainder hv (h e)]

theorem tilt_cancels {ι : Type} [Fintype ι] (p v D f : ι → ℝ)
    (h : ∀ i, v i*(f i-d)-D i ≤ p i*t*(exp ((f i-d)/t)-1))
    (hn : ∑ i, p i*exp ((f i-d)/t) = ∑ i, p i) :
    ∑ i, (v i*f i-D i) ≤ (∑ i, v i)*d := by
  have h₁ := sum_le_sum (s := univ) fun i _ => h i
  have hi : ∀ i, p i*t*(exp ((f i-d)/t)-1) =
      (p i*exp ((f i-d)/t)-p i)*t := by
    intro i
    ring
  have hj : ∀ i, v i*(f i-d)-D i = (v i*f i-D i)-v i*d := by
    intro i
    ring
  simp_rw [hi,hj] at h₁
  rw [sum_sub_distrib,← sum_mul,← sum_mul,sum_sub_distrib,sum_sub_distrib,hn,
    sub_self,zero_mul] at h₁
  rw [sum_sub_distrib]
  exact sub_nonpos.mp h₁

theorem moment_loss (hx : 0 ≤ x) (h : s ≤ y-x) :
    (y-x)^2 ≤ y^2-x^2-2*x*s := by
  linarith only [mul_le_mul_of_nonneg_left h hx]

end RateChecks.SecondOrder
