module

public import RateChecks.MultiStage

/-!
# First singleton and the shared second-order coefficient

These are the deterministic comparisons needed when a first pool leaves
only one message. The one-step probabilities and the stopping estimate
for the remaining suffix are supplied separately.
-/

@[expose] public section
namespace RateChecks.SecondOrder

variable {C D u v x y z b h a B m r k t G L Q w : ℝ}

theorem two_options (hy : 0 ≤ y) (hz : y ≤ z) (D : ℝ) :
    y*D ≤ max 0 (z*D) := by
  rcases le_total D 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hy h).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonneg_right hz h).trans (le_max_right _ _)

theorem sharp_trial (ht : 0 < h) (hc : 0 ≤ C)
    (hg : 4*G*C ≤ 2*y-w) :
    -y*(2*C*b/h)*b+h*G*(2*C*b/h)^2 ≤ -w*(C*b^2/h) := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hg (mul_nonneg hc (sq_nonneg b))]

theorem pay_first (hh : 0 < h) (hc : 0 ≤ C) (hw : 0 ≤ w) (hz : w ≤ z)
    (hg : 4*G*C ≤ 2*y-w)
    (he : L ≤ x+w*D-y*(2*C*b/h)*b+h*G*(2*C*b/h)^2) :
    L ≤ max x (x+z*D-z*C*b^2/h) := by
  have h₁ := sharp_trial (b := b) hh hc hg
  have h₂ := two_options hw hz (D-C*b^2/h)
  have h₃ : max x (x+z*D-z*C*b^2/h) = x+max 0 (z*(D-C*b^2/h)) := by
    rw [add_max,add_zero]
    congr 1
    ring
  rw [h₃]
  linarith only [he,h₁,h₂]

theorem other_first (hx : 0 ≤ x) (hd : x ≤ v*b) (hb : 0 ≤ b)
    (h₁ : k+a ≤ z*v) (h₂ : k+a ≤ w*v) :
    k*b-w*x+a*b ≤ z*(v*b-x) := by
  rcases le_total w z with h | h
  · linarith only [mul_le_mul_of_nonneg_right h₂ hb,
      mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h)]
  · linarith only [mul_le_mul_of_nonneg_right h₁ hb,
      mul_le_mul_of_nonneg_right h hx]

theorem mean_pay (h₁ : v ≤ m*(2*C*r)) (h₂ : Q ≤ B-m*D)
    (hu : 0 ≤ m) (hw : 0 < 1-x) (hk : k*(1-x) ≤ m)
    (ht : 2*C*r+2*G*b/(1-x) ≤ D) (hb : 0 ≤ G*b) :
    Q ≤ B-v-2*G*k*b := by
  have h₃ : k ≤ m/(1-x) := (le_div_iff₀ hw).mpr hk
  have h₄ := mul_le_mul_of_nonneg_left h₃ hb
  simp only [div_eq_mul_inv] at ht h₄
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ht hu,h₄]

theorem derivative_test (hb : 0 < B) (h : (a*b-C)/B ≤ m) (hd : m < D) :
    a*b-B*D-C < 0 := by
  linarith only [(div_le_iff₀ hb).mp h,mul_lt_mul_of_pos_left hd hb]

theorem slope_crossing (ha : a < 0) (hd : 0 < D)
    (h₁ : a*x+b = D*x+C) (h₂ : a*y+b = D*y+C) :
    x = y := by
  have h : (D-a)*(x-y) = 0 := by linarith only [h₁,h₂]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by linarith))

theorem coefficient (hc : 0 < C) (hz : 0 < z) (hy : 0 < y) (hd : 0 < D) :
    let t := z*D^2/(4*C)
    let g := y/(4*t)
    m^2/(4*g) = t*(m/y)*m ∧ t*(m/y)*m = m^2*z*D^2/(4*y*C) := by
  dsimp only
  constructor <;> field_simp

end RateChecks.SecondOrder
