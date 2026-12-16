module

public import RateChecks.EntropyTilt
public import RateChecks.RightExpansion

/-!
# Third-order error budget

The cubic corrections use the second and third moments separately.
Here V is a raw second moment, and M bounds the variable pointwise.
-/

@[expose] public section
namespace RateChecks.SecondOrder

open Finset

variable {r t a b d h k m u v x w y z A C D G J K L N P Q V M : ℝ}

theorem epigraph_pay (h₃ : 0 ≤ t) (h₄ : 0 ≤ K) (h₅ : r ≤ a)
    (h₆ : b+G ≤ a*L) (h₇ : L*t^2 ≤ v) :
    G*t^2-K*t^3+r*(v-L*t^2) ≤ a*v-b*t^2 := by
  linarith only [mul_le_mul_of_nonneg_right h₅ (sub_nonneg.mpr h₇),
    mul_le_mul_of_nonneg_right h₆ (sq_nonneg t),mul_nonneg h₄ (pow_nonneg h₃ 3)]

theorem trial_contact (ht : h*t = 2*u*b) (hu : 0 < u)
    (hg : 4*u*G = y) :
    4*u*(-y*t*b+h*(G*t^2-K*t^3)) = -4*u*y*t*b+y*h*t^2-4*u*h*K*t^3 ∧
      -y*t*b+h*G*t^2 = -y*t*b/2 := by
  constructor
  · linarith only [congrArg (fun j => j*h*t^2) hg]
  · apply mul_left_cancel₀ hu.ne'
    linarith only [congrArg (fun j => j*h*t^2) hg,congrArg (fun j => j*y*t) ht]

theorem third_remainder (hx : x ≤ M) (hw : w ≤ M) :
    x^3 ≤ w^3+3*w^2*(x-w)+3*M*(x-w)^2 := by
  linarith only [mul_nonneg (show 0 ≤ 3*M-x-2*w by linarith) (sq_nonneg (x-w))]

theorem third_moment {ι : Type} [Fintype ι] (p f : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i, p i = 1) (hf : ∀ i, f i ≤ M) (hw : ∑ i, p i*f i = w) :
    ∑ i, p i*(f i)^3 ≤ w^3+3*M*((∑ i, p i*(f i)^2)-w^2) := by
  have hm : w ≤ M := by
    have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hf i) (hp i)
    rwa [hw,← sum_mul,hn,one_mul] at h
  have hi : ∀ i, p i*(f i)^3 ≤ 3*M*(p i*(f i)^2)+
      (3*w^2-6*M*w)*(p i*f i)+p i*(3*M*w^2-2*w^3) := by
    intro i
    linarith only [mul_le_mul_of_nonneg_left (third_remainder (hf i) hm) (hp i)]
  have h := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,hw,hn] at h
  linarith only [h]

theorem cover_variance (ht : 6*N*M ≤ t) (hn : 0 ≤ N) (hw : 0 ≤ w)
    (hv : w^2 ≤ v) (hu : u ≤ w^3+3*M*(v-w^2)) :
    t*w^2-2*N*w*v ≤ t*v-2*N*u := by
  linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left hu hn,mul_nonneg hn (mul_nonneg hw (sub_nonneg.mpr hv))]

theorem residual_identity (hy : 0 < y) (ha : A = t*k*m) (hk : k = m/y) :
    m*(2*t*k*r-J*r^2)+m/y*(2*(t-P*r)*u-3*N*v)-
      (2*A*r-3*L*r^2+(2*t*k-2*J*r)*u-P*v) =
      (3*L-m*J)*r^2+(2*J-2*m*P/y)*r*u+(P-3*m*N/y)*v := by
  rw [ha,hk]
  field_simp
  ring

theorem residual_positive (hc : 0 ≤ C) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hv : u^2 ≤ v) (hp : 2*C ≤ P) (hj : 0 ≤ J) (hl : 2*C ≤ L) :
    0 ≤ L*r^2+J*r*u+P*v-C*(r+u)^2 := by
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg r),
    mul_nonneg (mul_nonneg hj hr) hu,
    mul_le_mul_of_nonneg_right hp ((sq_nonneg u).trans hv),
    mul_le_mul_of_nonneg_left hv hc,mul_nonneg hc (sq_nonneg (r-u))]

theorem cubic_root (ha : 0 ≤ A) (hl : 0 ≤ L) (hc : 0 ≤ C) (hr : 0 ≤ r) :
    A*r^2-(A*C+L)*r^3 ≤ A*r^2/(1+C*r)-L*r^3/(1+C*r)^2 := by
  have hd : 1 ≤ 1+C*r := le_add_of_nonneg_right (mul_nonneg hc hr)
  have h₁ : A*r^2-A*C*r^3 ≤ A*r^2/(1+C*r) := by
    rw [le_div_iff₀ (by linarith)]
    linarith only [mul_nonneg (mul_nonneg ha (sq_nonneg C)) (pow_nonneg hr 4)]
  have h₂ : L*r^3/(1+C*r)^2 ≤ L*r^3 := by
    exact div_le_self (by positivity) (one_le_pow₀ hd)
  linarith only [h₁,h₂]

theorem envelope_gap (hl : x-C*r^3 ≤ u) (hu : v ≤ x+C*r^3) :
    v-u ≤ 2*C*r^3 := by
  linarith

end RateChecks.SecondOrder
