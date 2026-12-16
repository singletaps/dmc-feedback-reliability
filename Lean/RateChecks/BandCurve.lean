module

public import RateChecks.Adaptive

/-!
# Adaptive price certificates over a full interval of signal strengths

The statements check the normalized quadratic main terms in BA.
The variables p and r range over real intervals.
-/

@[expose] public section
namespace RateChecks
noncomputable section
namespace AllRates

def cut : ℝ := 7/9-2/1000000

def low (r : ℝ) : ℝ := cut-2/(3*r)

def offset (p : ℝ) : ℝ := (324-342*p)/323

theorem offset_eq (p : ℝ) :
    offset p = (1/2-p)/(1-1/18)+(1/2)/(1+1/18) := by
  unfold offset
  norm_num
  ring

def w (p : ℝ) : ℝ := 1-p-cut*offset p

def ordinary (r a p : ℝ) : ℝ :=
  r*(p*(1-p)*(128/127)^2+(1-p-a*offset p)*(1-1/127^2)-(1-a))

def polar (r a p z : ℝ) : ℝ :=
  p*(1-p)*(1+z)^2+(1-p-a*offset p)*(1-z)*(r+z)-r*(1-a)

variable {r p a z t : ℝ}

theorem low_range (hl : 293/250 ≤ r) (hr : r ≤ 59/50) :
    1/5 < low r ∧ low r + 4/1000000 < 113/500 := by
  have hp : 0 < r := by linarith
  unfold low cut
  constructor <;> field_simp <;> linarith

theorem coefficient_bounds (hp : 1/10 ≤ p) (hu : p ≤ 1/2) :
    0 ≤ w p ∧ w p ≤ 1-cut ∧ 0 ≤ offset p ∧ offset p ≤ 1 := by
  unfold w offset cut
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem worst_mix (hp : 1/10 ≤ p) (ht : t ≤ 1) :
    1+t*(1/18)^2/(1-(1/18)^2)-p/(1-1/18) ≤ offset p ∧ offset p ≤ 1 := by
  unfold offset
  norm_num
  constructor <;> linarith

theorem raise_price {b v : ℝ} (hv : 0 ≤ v) (hr : v ≤ r)
    (ha : low r ≤ a) (ha' : 0 ≤ a)
    (hb : b ≤ offset p) (ho : offset p ≤ 1) :
    (1-p-low r*offset p)*v-r*(1-low r) ≤ (1-p-a*b)*v-r*(1-a) := by
  have h : 0 ≤ r-offset p*v := sub_nonneg.mpr
    ((mul_le_of_le_one_left hv ho).trans hr)
  linarith only [mul_nonneg (sub_nonneg.mpr ha) h,
    mul_nonneg (mul_nonneg ha' (sub_nonneg.mpr hb)) hv]

theorem ordinary_normal (hr : 0 < r) :
    ordinary r (low r) p =
      r*(p*(1-p)*(128/127)^2+w p*(1-1/127^2)-(1-cut))+
      (2/3)*(offset p*(1-1/127^2)-1) := by
  unfold ordinary low w
  field_simp
  ring

theorem polar_normal (hr : 0 < r) :
    polar r (low r) p z = p*(1-p)*(1+z)^2 +
      r*(w p*(1-z)-(1-cut))+(1-z)*(z*w p+2/3*offset p*(1+z/r))-2/3 := by
  unfold polar low w
  field_simp
  ring

theorem polar_worst (hl : 293/250 ≤ r) (hr : r ≤ 59/50)
    (hp : 1/10 ≤ p) (hu : p ≤ 1/2) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    polar (59/50) (low (59/50)) p z ≤ polar r (low r) p z := by
  have h : 0 < r := by linarith
  rw [polar_normal (by norm_num : (0:ℝ) < 59/50),polar_normal h]
  obtain ⟨h₁,h₂,h₃,_⟩ := coefficient_bounds hp hu
  have h₄ : w p*(1-z) ≤ 1-cut := (mul_le_of_le_one_right h₁
    (by linarith only [hz])).trans h₂
  have h₅ := div_le_div_of_nonneg_left hz h hr
  have h₆ : 0 ≤ (1-z)*(2/3)*offset p := by
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hz') (by norm_num)) h₃
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h₄),
    mul_nonneg h₆ (sub_nonneg.mpr h₅)]

theorem ordinary_interval (hl : 293/250 ≤ r)
    (hp : 1/10 ≤ p) (hu : p ≤ 227/1000) :
    1/2000 < ordinary r (low r) p := by
  have h : 0 < r := by linarith
  rw [ordinary_normal h]
  have hpq := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu)
  have hf : 0 ≤ p*(1-p)*(128/127)^2+w p*(1-1/127^2)-(1-cut) := by
    unfold w offset cut
    linarith only [hp,hu,hpq]
  have ht := mul_nonneg (sub_nonneg.mpr hl) hf
  unfold w offset cut at ht ⊢
  linarith only [hp,hu,hpq,ht]

theorem polar_first (hl : 293/250 ≤ r) (hr : r ≤ 59/50)
    (hp : 227/1000 ≤ p) (hu : p ≤ 13/50) :
    1/2000 < polar r (low r) p (7/25) := by
  apply lt_of_lt_of_le _ (polar_worst hl hr (by linarith) (by linarith)
    (by norm_num) (by norm_num))
  unfold polar low cut offset
  norm_num
  linarith only [hp,hu,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu)]

theorem polar_second (hl : 293/250 ≤ r) (hr : r ≤ 59/50)
    (hp : 13/50 ≤ p) (hu : p ≤ 33/100) :
    1/2000 < polar r (low r) p (2/5) := by
  apply lt_of_lt_of_le _ (polar_worst hl hr (by linarith) (by linarith)
    (by norm_num) (by norm_num))
  unfold polar low cut offset
  norm_num
  linarith only [hp,hu,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu)]

theorem polar_last (hl : 293/250 ≤ r) (hr : r ≤ 59/50)
    (hp : 33/100 ≤ p) (hu : p ≤ 1/2) :
    1/2000 < polar r (low r) p (7/10) := by
  apply lt_of_lt_of_le _ (polar_worst hl hr (by linarith) hu (by norm_num) (by norm_num))
  unfold polar low cut offset
  norm_num
  linarith only [hp,hu,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu)]

theorem all_four (hl : 293/250 ≤ r) (hr : r ≤ 59/50)
    (hp : 1/10 ≤ p) (hu : p ≤ 1/2) :
    1/2000 < ordinary r (low r) p ∨ 1/2000 < polar r (low r) p (7/25) ∨
    1/2000 < polar r (low r) p (2/5) ∨ 1/2000 < polar r (low r) p (7/10) := by
  rcases le_total p (227/1000) with x | x
  · exact Or.inl (ordinary_interval hl hp x)
  rcases le_total p (13/50) with y | y
  · exact Or.inr (Or.inl (polar_first hl hr x y))
  rcases le_total p (33/100) with k | k
  · exact Or.inr (Or.inr (Or.inl (polar_second hl hr y k)))
  · exact Or.inr (Or.inr (Or.inr (polar_last hl hr k hu)))

theorem original_two (hp : 1/10 ≤ p) (hu : p ≤ 1/2) :
    1/3000 < ordinary (36/25) (10/29) p ∨ 1/3000 < polar (36/25) (10/29) p (19/25) := by
  rcases le_total p (371/1000) with x | x
  · left
    unfold ordinary offset
    linarith only [hp,x,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr x)]
  · right
    unfold polar offset
    linarith only [x,hu,mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr hu)]

end AllRates
end
end RateChecks
