module

public import RateChecks.Regroup

/-!
# The implicit root and the moment comparison

Weighted square completion, the correction at the active exponent, and
the comparison with a remainder that vanishes at the two equality laws.
-/

@[expose] public section
namespace RateChecks.Horizon

open Finset Real

variable {ι : Type} [Fintype ι]
variable {x d a l z t y η h k r T F G X D L B R : ℝ}

theorem exponent_correction (ha : 0 < a)
    (h₁ : d+a*z^2 ≤ F) (h₂ : x-G*z ≤ y)
    (h₃ : G^2/(4*a) ≤ T) :
    d+x ≤ F+y+T := by
  linarith only [h₁,h₂,h₃,quadratic_loss ha G z]

theorem implicit_step (f g p : ι → ℝ) (hn : ∑ i, p i*exp (g i) = 1)
    (hp : ∀ i, p i = exp (f i)) (q : ι → ℝ)
    (hq : ∀ i, f i+g i ≤ q i) :
    1 ≤ ∑ i, exp (q i) := by
  rw [← hn]
  apply sum_le_sum
  intro i _
  rw [hp,← exp_add]
  exact exp_le_exp.mpr (hq i)

theorem root_entry (hk : 0 < k) (ht : k ≤ T) (hx : 0 ≤ x)
    (ha : 0 < a) (hl : -G*z ≤ F+k*d)
    (hr : X+T*x+G^2/(4*a) ≤ R) :
    -d+x ≤ (F+a*z^2+R-X)/k := by
  rw [le_div_iff₀ hk]
  linarith only [hl,hr,mul_le_mul_of_nonneg_right ht hx,quadratic_loss ha G z]

theorem terminal_root (hl : 0 ≤ L) (hk : 0 < k)
    (ht : k ≤ T) (hx : x ≤ X) (hr : X+h+T*L ≤ R) :
    (x+h-R)/k ≤ -L := by
  rw [div_le_iff₀ hk]
  linarith only [hx,hr,mul_le_mul_of_nonneg_right ht hl]

theorem square_moment (h : 0 < 1-η-2*a+l) (x y : ℝ) :
    η*y^2+(l-(l-a)^2/(1-η-2*a+l))*x^2 ≤
      y^2+l*(x-y)^2+2*a*y*(x-y) := by
  rw [sub_mul,div_mul_eq_mul_div,← add_sub_assoc,sub_le_iff_le_add,
    add_comm _ (_ / _),← sub_le_iff_le_add,le_div_iff₀ h]
  linarith only [sq_nonneg ((1-η-2*a+l)*y-(l-a)*x)]

theorem reserve_average (p f u : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i*(f i-y) = 0)
    (hl : ∀ i, 0 < 1-η-2*a+u i) :
    ∑ i, p i*(η*y^2+(u i-(u i-a)^2/(1-η-2*a+u i))*(f i)^2) ≤
    ∑ i, p i*(y^2+u i*(f i-y)^2) := by
  have h₁ : ∀ i, p i*(η*y^2+(u i-(u i-a)^2/(1-η-2*a+u i))*(f i)^2) ≤
      p i*(y^2+u i*(f i-y)^2)+2*a*y*(p i*(f i-y)) := by
    intro i
    linarith only [mul_le_mul_of_nonneg_left (square_moment (hl i) (f i) y) (hp i)]
  have h₂ := sum_le_sum (s := univ) fun i _ => h₁ i
  rw [sum_add_distrib,← mul_sum,hm,mul_zero,add_zero] at h₂
  exact h₂

theorem slope_calibration (ht : 0 < t) (h : x = -d/(2*t)-2*k) :
    d+(2*x+4*k)*t = 0 := by
  rw [h]
  field_simp
  ring

theorem remainder_control (hd : 0 ≤ D)
    (hf : F ≤ -(1/1000)*D)
    (hr : |X-F| ≤ 1/10000000*D) :
    X ≤ -(1/2000)*D := by
  linarith only [hd,hf,(abs_le.mp hr).2]

theorem equality_law (hd : 0 ≤ D) (hf : F ≤ -(1/1000)*D)
    (hr : |X-F| ≤ 1/10000000*D) (hx : 0 ≤ X) :
    D = 0 := by
  linarith only [hd,hx,remainder_control hd hf hr]

end RateChecks.Horizon
