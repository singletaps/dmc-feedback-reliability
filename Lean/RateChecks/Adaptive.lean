module

public import RateChecks.Joint

/-!
# Critical price and adaptive entropy splitting

The endpoint checks use normalized second-order formulas with explicit errors.
The local variational estimates assume the entropy representation of the paper.
-/

@[expose] public section
namespace RateChecks
noncomputable section

def boundaryOrdinary (p q : ℝ) : ℝ :=
  let r := (36:ℝ)/25
  let b := 1-1/q
  r*(1-p)*(p+b+2*p/127+(p-b)/127^2)-r*b

def boundarySpecial (p q z : ℝ) : ℝ :=
  let r := (36:ℝ)/25
  let b := 1-1/q
  (1-p)*(p*(1+z)^2+b*(r-(r-1)*z-z^2))-r*b

def boundaryOpt (p q : ℝ) : ℝ :=
  let b := 1-1/q
  (2*p-b*(36/25-1))/(2*(b-p))

theorem boundary_endpoints :
    let l := (71:ℝ)/25
    let h := (57:ℝ)/20
    let e := (2:ℝ)/1000000
    e < boundaryOrdinary (9/25) h ∧ boundaryOrdinary (363/1000) l < -e ∧
    e < boundaryOrdinary (362/1000) l ∧
    e < boundarySpecial (362/1000) l (77/100) ∧ e < boundarySpecial (1/2) l (77/100) ∧
    boundaryOrdinary (361/1000) h < -e ∧
    boundarySpecial (361/1000) h (boundaryOpt (361/1000) h) < -e ∧
    3/4 < boundaryOpt (9/25) h ∧ boundaryOpt (363/1000) l < 4/5 ∧
    e < boundarySpecial (1/2) h (74/100) ∧ e < boundarySpecial (1/2) h 1 ∧
    e < (1-363/1000)*(1-1/l-363/1000)*(1/100)^2 := by
  norm_num [boundaryOrdinary,boundarySpecial,boundaryOpt]

variable {q p D T t u a b c x y z δ γ : ℝ}

theorem boundary_pair_slack (hp : p ≤ 363/1000) :
    4*p*(1-p)+1/1000000 < 36/25*(1-25/71)-1/1000000 := by
  linarith only [hp,sq_nonneg (p-363/1000)]

theorem adaptive_variation (h : (D-T*(1+t))*(u-t) ≤ 0) :
    u*D-T*(u+u^2/2) ≤ t*D-T*(t+t^2/2)-T/2*(u-t)^2 := by
  linarith only [h]

theorem adaptive_root (q t δ : ℝ) :
    t/2*(q-δ)+(1-t)*q+t/2*(q+δ) = q := by
  ring

theorem adaptive_tail (q p t δ : ℝ) :
    (t/2-p)*(q-δ)+(1-t)*q+t/2*(q+δ) = (1-p)*q+p*δ := by
  ring

theorem adaptive_center (x y z t : ℝ) :
    let m := t/2*x+(1-t)*y+t/2*z
    t/2*(x-m)+(1-t)*(y-m)+t/2*(z-m) = 0 := by
  dsimp only
  ring

theorem adaptive_variance (ht : 0 ≤ t) (hu : t ≤ 1) :
    t/4*(x-z)^2 ≤ t/2*(x-a)^2+(1-t)*(y-a)^2+t/2*(z-a)^2 := by
  linarith only [mul_nonneg ht (sq_nonneg (x+z-2*a)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (y-a))]

theorem adaptive_heavy_gain (ht : 0 ≤ t) (hd : 0 ≤ δ) (ha : 0 ≤ a)
    (hp : γ*t ≤ p) (hb : b*δ ≤ a*γ/2) :
    a/2*p*δ ≤ a*p*δ-b*t*δ^2 := by
  linarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg ha hd),
    mul_le_mul_of_nonneg_right hb (mul_nonneg ht hd)]

theorem adaptive_light_gain (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hp : p ≤ γ*t) (hb : b*δ ≤ a/3) (hg : c*γ ≤ a/3) :
    a/3*t ≤ a*t-b*δ*t-c*p := by
  linarith only [mul_le_mul_of_nonneg_left hp hc,
    mul_le_mul_of_nonneg_right hb ht,mul_le_mul_of_nonneg_right hg ht]

end
end RateChecks
