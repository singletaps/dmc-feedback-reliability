module

public import RateChecks.BandCurve

/-!
# Relative error at vanishing split mass and the old test at the tangent

The Taylor estimates on the channel are inputs to the scalar inequalities.
-/

@[expose] public section
namespace RateChecks.AllRates
noncomputable section

variable {u v x y a p t z r b s d : ℝ}

theorem contrast_center (u : ℝ) :
    0 < max u (1-u) := by
  have h₁ := le_max_left u (1-u)
  have h₂ := le_max_right u (1-u)
  linarith only [h₁,h₂]

theorem contrast_variance
    (hp : 0 ≤ p) (ht : p ≤ t/2) :
    (97/100)^2*(t/2-p) ≤
      (t/2-p)*(97/100*((1-u)/max u (1-u)))^2+
      t/2*(97/100*(u/max u (1-u)))^2 := by
  have h := contrast_center u
  rcases le_total u (1-u) with hl | hl
  · rw [max_eq_right hl] at h ⊢
    rw [div_self h.ne']
    linarith only [mul_nonneg (hp.trans ht) (sq_nonneg (97/100*(u/(1-u))))]
  · rw [max_eq_left hl] at h ⊢
    rw [div_self h.ne']
    linarith only [hp,mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (97/100*((1-u)/u)))]

theorem gain_expand (p t a : ℝ) :
    p*(18/17*a-p)-t*a/323+a*(97/100)^2*(t/2-p)*18/(127*19) =
    p*(18/17*a-p-a*(97/100)^2*18/(127*19))+
      t*a*((97/100)^2*18/(254*19)-1/323) := by
  ring

theorem gain_lower (hp : 0 ≤ p) (hu : p ≤ 1/10)
    (ht : 0 ≤ t) (ha : 1/5 ≤ a) :
    t/12500 ≤ p*(18/17*a-p)-t*a/323+a*(97/100)^2*(t/2-p)*18/(127*19) := by
  rw [gain_expand]
  have h : 0 ≤ 18/17*a-p-a*(97/100)^2*18/(127*19) := by linarith only [hu,ha]
  linarith only [mul_nonneg hp h,mul_nonneg ht (sub_nonneg.mpr ha),ht]

theorem cauchy_residual (hs : s ≤ 1/1000000000) :
    4*16^3*s/(1-16*s) < 1/50000 := by
  apply (div_lt_iff₀ (by linarith only [hs] : 0 < 1-16*s)).mpr
  linarith only [hs]

theorem gain_after_error (hr : 1 ≤ r) (ht : 0 ≤ t)
    (hm : t/12500 ≤ x) (hy : r*x-t/50000 ≤ y) : 3*t/50000 ≤ y := by
  have hx : 0 ≤ x := by linarith only [ht,hm]
  linarith only [hy,hm,mul_nonneg (sub_nonneg.mpr hr) hx]

theorem uniform_price_slack (hl : 293/250 ≤ r) (hr : r ≤ 59/50) :
    3*r/4+2/1000000 < 2/3+2*r/9 ∧ 2/3+2*r/9+2/1000000 < 4*r/5 := by
  constructor <;> linarith

theorem triangle_costs (hl : 293/250 ≤ r) (hr : r ≤ 59/50) :
    let B := 2/3+2*r/9
    B+2/1000000 < 15/16 ∧
    B+2/1000000 < 1+(r-1)/4-r*(1/4)^2 ∧
    B+2/1000000 < 1-(1/16)^2+(r-1)*5/16-r*(5/16)^2 ∧
    8/9+2/1000000 < B ∧ (2*r/3)*(1+1/127)+2/1000000 < B := by
  dsimp only
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem derivative_sign (hz : 0 < z) (hu : z < 1/2) (hd : 1/2 < d)
    (hx : 7/10 < -x) (hy : -y < 1/2) : 2*x*d-z*y < 0 := by
  linarith only [hz,hu,hd,hx,mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hd.le),
    mul_nonneg hz.le (sub_nonneg.mpr hy.le)]

def raised (r : ℝ) : ℝ := 2/9+2/(3*r)+2/1000000

def ceilingA (r : ℝ) : ℝ :=
  let p : ℝ := 113/500
  let k := raised r
  (1-p)*(p+k*r+(2*p-k*(r-1))^2/(4*(k-p)))-(2/3+2*r/9)

def ceilingD (r : ℝ) : ℝ :=
  let p : ℝ := 113/500
  (1-p)*r*(raised r+p*(1+2/127))-(2/3+2*r/9)

theorem ceiling_endpoints :
    ceilingA (293/250) < -1/5000 ∧ ceilingD (293/250) < -1/5000 ∧
    ceilingD (59/50) < -1/5000 := by
  norm_num [ceilingA,ceilingD,raised]

theorem obstruction (hm : x < -1/5000) (hn : y < -1/5000)
    (ha : a ≤ max (x+s) (y+s)+1/1000000) (hb : s-1/1000000 ≤ b) : a < b := by
  rcases le_total (x+s) (y+s) with h | h
  · rw [max_eq_right h] at ha
    linarith
  · rw [max_eq_left h] at ha
    linarith

end
end RateChecks.AllRates
