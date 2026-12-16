module

public import RateChecks.FirstSingleton

/-!
# Affine coefficients and layer charges

The quantities t and u denote the price scale and the reciprocal horizon.
Local stationarity and analytic estimates are supplied as hypotheses.
-/

@[expose] public section
namespace RateChecks.SecondOrder
noncomputable section

open Finset

def profile (q V b k t u s P : ℝ) :=
  q*(s-b)-t*((q-1)/(V-1))*u*(2*k*b*(s-b)+P)

theorem mid_affine (q v V b k t u s P : ℝ) :
    profile q V b k t u s P+profile v V b k t u s P =
    2*profile ((q+v)/2) V b k t u s P := by
  unfold profile
  ring

variable {a b c h x y r s z t u k q D p d A B E U Q V : ℝ}

theorem coordinate_gap (hf : a+b = 2*c)
    (h₁ : x ≤ z+a+t) (h₂ : y ≤ z+b+t)
    (h₃ : z+c ≤ d+t+V*u) (hg : 2*d+D ≤ x+y) :
    D-4*t ≤ 2*V*u := by
  linarith

theorem threshold_gradient (q l P u t b r k : ℝ) :
    -q-t*l*u*(2*k*(r-b)-2*k*b-P) =
      -(q-t*l*u*(2*k*b+P))-2*t*k*l*(r-b)*u := by
  ring

theorem mean_identity {ι : Type} [Fintype ι] (w f g : ι → ℝ)
    (hw : ∑ i, w i*(-f i-2*t*k*g i) = 2*A*r-Q) :
    ∑ i, w i*f i = Q-2*A*r-2*t*k*∑ i, w i*g i := by
  have hi : ∀ i, w i*(-f i-2*t*k*g i) =
      -(w i*f i)-2*t*k*(w i*g i) := by
    intro i
    ring
  simp_rw [hi] at hw
  rw [sum_sub_distrib,sum_neg_distrib,← mul_sum] at hw
  linarith

theorem effective_range (hl : 0 ≤ a) (hu : a ≤ 1)
    (hv : 0 ≤ V-1-2*t*k*r) :
    1 ≤ 1+a*(V-1)-2*t*k*a*r ∧
    1+a*(V-1)-2*t*k*a*r-2*t*s ≤ V-2*t*k*r-2*t*s := by
  constructor
  · linarith only [mul_nonneg hl hv]
  · linarith only [mul_le_mul_of_nonneg_right hu hv]

theorem charge_positive (ha : 0 ≤ A) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ A*r^2+t*(2*k*r*s+s^2) := by
  positivity

theorem spread_square {ι : Type} [Fintype ι] (w f : ι → ℝ)
    (hp : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    (∑ i, w i*f i)^2 ≤ ∑ i, w i*(f i)^2 := by
  let m := ∑ i, w i*f i
  have h : 0 ≤ ∑ i, (w i*(f i)^2-2*m*(w i*f i)+w i*m^2) := by
    apply sum_nonneg
    intro i _
    linarith only [mul_nonneg (hp i) (sq_nonneg (f i-m))]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hn] at h
  dsimp [m] at h
  linarith

theorem pure_recovery (hd : 0 ≤ d) (hu : d ≤ k*x)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (ht : 0 ≤ t) (hp : z ≤ 1-p)
    (hk : c*k^2 ≤ t*z) (hs : x^2 ≤ s) :
    c*d^2 ≤ t*(1-p)*s := by
  have h₁ : d^2 ≤ (k*x)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (hd.trans hu) hd)]
  calc
    _ ≤ c*(k*x)^2 := mul_le_mul_of_nonneg_left h₁ hc
    _ = c*k^2*x^2 := by ring
    _ ≤ t*z*x^2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    _ ≤ t*(1-p)*x^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp ht) (sq_nonneg _)
    _ ≤ t*(1-p)*s := mul_le_mul_of_nonneg_left hs (mul_nonneg ht (hz.trans hp))

theorem coefficient_room (ht : 0 < t) (hD : 0 < D) (hc : 0 < c)
    (h : t < z*D^2/(4*c)) :
    c*(2*t/D)^2 < t*z := by
  rw [lt_div_iff₀ (by positivity : 0 < 4*c)] at h
  field_simp
  linarith only [h]

theorem anchor_charge (hr : 0 < r)
    (he : B-(Q-1)*r+t*k*d/(1+u)*r^2 ≤ E) :
    t*k*d/(1+u) ≤ (E-B+(Q-1)*r)/r^2 := by
  rw [le_div_iff₀ (by positivity : 0 < r^2)]
  linarith only [he]

end
end RateChecks.SecondOrder
