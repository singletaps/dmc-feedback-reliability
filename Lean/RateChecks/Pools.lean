module

public import RateChecks.PolarBound

/-!
# Concavity obstruction and finite-mixture estimates

The entropy variational representation and the moment estimates are the
analytic inputs. This file verifies the principal scalar comparisons in
BC, BD, BG and BH.
-/

@[expose] public section
namespace RateChecks.Leader
noncomputable section

variable {x y p a b e f h s t u v m q r d : ℝ}

theorem stationary_means (hs : 0 < s) (hh : h ≤ s/1000)
    (ha : a*h-e ≥ 0) (hb : s*a-e ≤ 319/100*s) : a ≤ 16/5 := by
  by_contra! hn
  have hl : 0 < s-h := by linarith only [hh,hs]
  linarith only [ha,hb,hh,hs,mul_pos (sub_pos.mpr hn) hl]

theorem two_sizes (hb : 0 < b) (ht : a ≤ b/1000)
    (hn : h ≤ b/1000)
    (h₁ : (1-21/50)*(39/10)*(b-a) ≤ f)
    (h₂ : (1-3/5)/(1-21/50)*f ≤ e)
    (h₃ : e ≤ 16/5*(a+h)+(1-3/5)*(97/25)*b) : False := by
  norm_num at h₂
  linarith only [hb,ht,hn,h₁,h₂,h₃]

theorem grid_difference (i j δ : ℝ) :
    i^2+j^2-(i+δ)^2-(j-δ)^2 = 2*δ*(j-i-δ) := by
  ring

theorem grid_separation (hd : 0 ≤ d) (hgap : 2*d ≤ y-x)
    (hw : 0 ≤ t) (hh : t*(x^2+y^2-(x+d)^2-(y-d)^2)-4*t*d^2/10 ≤ e) :
    t*d^2 ≤ e := by
  rw [grid_difference] at hh
  linarith only [hh,mul_nonneg (mul_nonneg hw hd) (sub_nonneg.mpr hgap),
    mul_nonneg hw (sq_nonneg d)]

theorem chord_inverse (hq : 0 < q) (hx : q ≤ x) (hv : x ≤ v) :
    1/x ≤ 1/v+(v-x)/(q*v) := by
  have h₁ := hq.trans_le hx
  have h₂ := h₁.trans_le hv
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hv)]

theorem effective_price (hq : 0 < q) (hv : 0 < v) (hd : 0 ≤ d)
    (hm : 1 < m*v) (hb : m*(v-q) ≤ d) (hh : d < 1)
    (hs : s ≤ (1-m)/v+(d-m*(v-q))/(q*v)) :
    s+min (m^2) (m/q) ≤ 1/v+d*(1+d)/v^2 := by
  have hp : 0 < m := pos_of_mul_pos_left (by linarith : 0 < m*v) hv.le
  apply le_trans (add_le_add_left hs _)
  rcases le_total 1 (m*q) with h | h
  · have h₁ : v ≤ q*(1+d) := by
      by_cases h₂ : v ≤ q
      · linarith only [h₂,mul_nonneg hq.le hd]
      linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (le_of_not_ge h₂)),
        mul_le_mul_of_nonneg_left hb hq.le]
    apply le_trans (add_le_add_right (min_le_right _ _) _)
    field_simp
    linarith only [mul_nonneg hd (sub_nonneg.mpr h₁)]
  · have h₁ : m*v ≤ 1+d := by linarith only [hb,h]
    apply le_trans (add_le_add_right (min_le_left _ _) _)
    field_simp
    linarith only [mul_nonneg (mul_nonneg hv.le (sub_nonneg.mpr h))
      (sub_nonneg.mpr (hh.le.trans hm.le)),
      mul_nonneg (mul_nonneg hq.le hd) (sub_nonneg.mpr h₁)]

theorem endpoint_numbers :
    let v := (31:ℝ)/10
    let d := v-257/100
    let r := (169:ℝ)/100
    let b := 1-1/v
    1/v+d*(1+d)/v^2 = 39109/96100 ∧
    1+2/1000000 < r*(1-39109/96100) ∧
    1+2/1000000 < r*(b-b/127^2) ∧
    1+2/1000000 < r/2*(1/2+b+1/127+(1/2-b)/127^2) ∧
    r*(1-20/47)+2/1000000 < 4*(20/47)*(27/47) := by
  norm_num

theorem endpoint_interval (hp : 0 ≤ p) (hu : p ≤ 1/2) :
    1+2/1000000 < (1-p)*(169/100)*(p+21/31+2*p/127+(p-21/31)/127^2) := by
  linarith only [hp,hu,mul_nonneg hp (sub_nonneg.mpr hu)]

theorem slope_interval (hr : 0 < r) (hb : b-157/100*r ≤ e)
    (ha : e ≤ b-182/125*r) : 182/125 ≤ (b-e)/r ∧ (b-e)/r ≤ 157/100 := by
  exact ⟨(le_div_iff₀ hr).mpr (by linarith),(div_le_iff₀ hr).mpr (by linarith)⟩

end
end RateChecks.Leader
