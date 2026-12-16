module

public import RateChecks.Horizon

/-!
# Regrouping competing messages over short segments

The scalar estimates below implement the profile, segment and entry steps
in BR. Derivative bounds, and the actual channel moment, are hypotheses.
-/

@[expose] public section
namespace RateChecks.Horizon

open Real Finset

variable {B H V Q R T L x y z a b d s k w p g m M c h t X Y Z : ℝ}

theorem quadratic_loss (ha : 0 < a) (b x : ℝ) :
    -(b^2/(4*a)) ≤ a*x^2-b*x := by
  rw [neg_le,le_div_iff₀ (by positivity : 0 < 4*a)]
  linarith only [sq_nonneg (2*a*x-b)]

theorem control_affine (hz : 0 ≤ z) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hc : M*z ≤ 1) (hs : M ≤ m*s)
    (ht : T ≤ B-g-m*b*(s*z)-c*z^2+M*(g+b)*z) :
    T ≤ B-c*z^2 := by
  linarith only [ht,mul_le_mul_of_nonneg_left hc hg,
    mul_le_mul_of_nonneg_right hs (mul_nonneg hb hz)]

theorem bin_count (h₁ : x-L+k*b ≤ T) (h₂ : T ≤ y+k*d+1+k*c)
    (hy : y ≤ x+1) (hk : 0 < k) :
    b-d ≤ (L+2)/k+c := by
  rw [← sub_le_iff_le_add,le_div_iff₀ hk]
  linarith

theorem minimize_again (ha : 0 < a) (hb : x+a*z^2 ≤ y)
    (hp : X-b*z ≤ Y-y+x) :
    X-b^2/(4*a) ≤ Y := by
  linarith only [quadratic_loss ha b z,hb,hp]

theorem select_new_leader (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : x ≤ X) (hy : y ≤ Y) (hd : b-L ≤ d) (hk : 0 ≤ k) (hk' : k ≤ V)
    (hl : 0 ≤ L) :
    p*x+(1-p)*y+k*b-V*L ≤ p*X+(1-p)*Y+k*d := by
  linarith only [mul_le_mul_of_nonneg_left hx hp,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left hd hk,mul_le_mul_of_nonneg_right hk' hl]

theorem last_competitor (hx : x ≤ y) (hy : y-x ≤ L) (hw : 0 ≤ w)
    (hi : Y ≤ w*x+(1-w)*y) (hp : x-h*B-T ≤ X) :
    Y-h*B-T-L ≤ X := by
  linarith only [hy,hi,hp,mul_nonneg hw (sub_nonneg.mpr hx)]

theorem profile_entry (hb : 0 ≤ b) (hd : X-x ≤ V*b+L) (hl : 0 ≤ L)
    (hp : 0 ≤ p) (hw : p ≤ 1) (ha : 0 < a)
    (hk : (1-w)*V-s*(w-p) ≤ k) :
    X-L-((V+s)*b)^2/(4*a) ≤ p*X+(1-p)*x+k*b+a*(w-p)^2 := by
  linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hw),
    mul_nonneg hp hl,mul_le_mul_of_nonneg_right hk hb,
    quadratic_loss ha ((V+s)*b) (w-p)]

theorem segment_sum {ι : Type} [Fintype ι] (u f : ι → ℝ)
    (hv : X ≤ x+(h+T)*c) (hd : d+c ≤ B) (ht : 0 ≤ t)
    (hs : exp (x-t*d) ≤ ∑ i, exp (u i))
    (hf : ∀ i, u i+(h-t+T)*c-L ≤ f i) :
    exp (X-t*B-L) ≤ ∑ i, exp (f i) := by
  calc
    _ ≤ exp ((x-t*d)+((h-t+T)*c-L)) :=
      exp_le_exp.mpr (by linarith only [hv,mul_le_mul_of_nonneg_left hd ht])
    _ = exp (x-t*d)*exp ((h-t+T)*c-L) := exp_add _ _
    _ ≤ (∑ i, exp (u i))*exp ((h-t+T)*c-L) :=
      mul_le_mul_of_nonneg_right hs (exp_pos _).le
    _ ≤ ∑ i, exp (f i) := by
      rw [sum_mul]
      exact sum_le_sum fun i _ => by rw [← exp_add]; exact exp_le_exp.mpr (by
        linarith only [hf i])

theorem late_charge (ht : 1/2 ≤ t) (hh : H ≤ B-2*V*R)
    (hv : 0 ≤ V) (hr : 0 ≤ R) :
    t*H+(1-t)*B+V*R ≤ B := by
  have h₀ : 0 ≤ t := by linarith
  linarith only [mul_le_mul_of_nonneg_left hh h₀,
    mul_le_mul_of_nonneg_right ht (mul_nonneg hv hr)]

theorem rate_merge (h₁ : H ≤ B-2*V*R) (h₂ : 0 ≤ c)
    (hv : 0 ≤ V) (hr : 0 ≤ R)
    (hx : X ≤ max (max H B+c*R^2) (max H ((H+B)/2)+V*R)-(Q-1)*R) :
    X ≤ B-(Q-1)*R+c*R^2 := by
  have h₀ := mul_nonneg hv hr
  have h₃ : H ≤ B := by linarith
  have h₄ : H ≤ (H+B)/2 := by linarith
  have h₅ : (H+B)/2+V*R ≤ B+c*R^2 := by
    linarith only [h₁,mul_nonneg h₂ (sq_nonneg R)]
  rw [max_eq_right h₃,max_eq_right h₄,max_eq_left h₅] at hx
  linarith

end RateChecks.Horizon
