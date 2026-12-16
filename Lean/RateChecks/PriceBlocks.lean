module

public import RateChecks.BoundaryLimit
public import RateChecks.ClockBudget

/-!
# Adaptive reference blocks at the critical message count

The slope comparison is deterministic. The auxiliary channel inequalities
and the stopped prefix probabilities are hypotheses.
-/

@[expose] public section
namespace RateChecks.Boundary

open Real

variable {Y X x f g t u a b p q r F T v w h s K d y z C M L n B c j : ℝ}

theorem slope_bounds (ht : 0 ≤ t) (hu : t ≤ 1/8)
    (hx : 1-2*t ≤ x) (hy : x ≤ 1+t) :
    1-8*t ≤ 1/x^2 ∧ 1/x^2 ≤ 1+8*t := by
  have hp : 0 < x := by linarith
  have h₁ : (1-2*t)^2 ≤ x^2 := by
    have : 0 ≤ 1-2*t := by linarith
    gcongr
  have h₂ : x^2 ≤ (1+t)^2 := by gcongr
  have h₃ : t^2 ≤ t/8 := by nlinarith
  have h₄ : 0 ≤ t^3 := by positivity
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1-8*t by linarith),ht,
      sq_nonneg t,h₄]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+8*t by positivity),ht,
      h₃,h₄]

theorem price_gain (ha : 0 ≤ a) (hp : 0 ≤ t) (hh : 8*C*t ≤ d/2)
    (hy : |y| ≤ C) (hf : F ≤ a*y+8*t*a*|y|)
    (hs : a*(y+d) ≤ T) :
    F+d*a/2 ≤ T := by
  linarith only [hf,hs,mul_le_mul_of_nonneg_left hh ha,
    mul_le_mul_of_nonneg_left hy (show 0 ≤ t*a by positivity)]

theorem full_price (hfee : c ≤ d*a*h/2)
    (hcost : f-g+d*a*h/2 ≤ X-Y) :
    f-g ≤ X-Y-c := by
  linarith

theorem last_price (hfee : 2*c ≤ f)
    (hcost : f-g ≤ X-Y) (hold : g-M ≤ Y-B) :
    f/2-M ≤ X-(B+c) := by
  linarith

theorem slope_threshold (hs : t*T ≤ f) (ht : 6*M ≤ t*T) :
    t*T/3 ≤ f/2-M := by
  linarith

theorem prior_budget (hs : p ≤ u*exp (-T)) (hu : 0 ≤ u)
    (hf : f-M ≤ T-c) : p ≤ (u*exp (-c))*exp (M-f) := by
  rw [mul_assoc,← exp_add]
  exact hs.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith)) hu)

theorem retained_atoms (hv : p ≤ q*exp (-t))
    (hr : q ≤ 6*n*r) (hrr : 0 < r) :
    p/r ≤ 6*n*exp (-t) := by
  rw [div_le_iff₀ hrr]
  linarith only [hv,mul_le_mul_of_nonneg_right hr (exp_pos (-t)).le]

theorem prefix_loss (ht : Y ≤ 2*d*n+C) (hc : C ≤ d*n) (hj : j ≤ n)
    (hd : 0 ≤ d) (hm : X ≤ Y+j*(B+2*d)+d*n) :
    X ≤ j*B+6*d*n := by
  linarith only [ht,hc,hm,mul_le_mul_of_nonneg_left hj hd]

theorem excess_prior (ht : 0 < s) (hp : 8*exp M ≤ s) :
    exp M/s ≤ 1/8 := by
  rw [div_le_iff₀ ht]
  linarith

theorem correct_charge (hs : 1/2 ≤ s) (hc : c ≤ 1/8) :
    3/8 ≤ s-c := by linarith

end RateChecks.Boundary
