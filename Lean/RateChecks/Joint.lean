module

public import RateChecks.PriceIntegral

/-!
# A common cut for the coupled entropy weights

These statements also check the four lower envelopes and the nine rational
windows in the second strict comparison. They assume the channel estimates.
-/

@[expose] public section
namespace RateChecks
noncomputable section

variable {s x y p q D a : ℝ}

theorem tail_identity (hs : p = s*(1-x)+(1-s)*y) :
    s*x - max (s-p) 0 = min (s*x) ((1-s)*y) := by
  rcases le_total (s-p) 0 with h | h
  · rw [max_eq_right h,min_eq_left (by linarith only [hs,h]),sub_zero]
  · rw [max_eq_left h,min_eq_right (by linarith only [hs,h])]
    linarith only [hs]

theorem prefix_tail_identity (hs : p = s-x+y) :
    x - max (s-p) 0 = min x y := by
  rcases le_total (s-p) 0 with h | h
  · rw [max_eq_right h,min_eq_left (by linarith only [hs,h]),sub_zero]
  · rw [max_eq_left h,min_eq_right (by linarith only [hs,h])]
    linarith only [hs]

def jointOrdinary (p : ℝ) : ℝ :=
  (1-p)*(36/25)*(p+3/4+2*p/127+(p-3/4)/127^2)

def jointPolar (p : ℝ) : ℝ :=
  (1-p)*(49/16*p+3/4*(3/16+(36/25)/4))

def jointUniform (p : ℝ) : ℝ :=
  36/25*(p*(1-p)+(3/8-p)*(1-2/5)+5/8*(1-1/4))

theorem four_joint_intervals (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (h₁ : p ≤ 3/8 → jointUniform p-1/1000000 ≤ D)
    (h₂ : 3/8 ≤ p → jointOrdinary p-1/1000000 ≤ D)
    (h₃ : 3/8 ≤ p → jointPolar p-1/1000000 ≤ D)
    (h₄ : 4*p*(1-p)-1/1000000 ≤ D) :
    984/1000 ≤ D := by
  unfold jointUniform at h₁
  unfold jointOrdinary at h₂
  unfold jointPolar at h₃
  rcases le_total p (3/8) with h | h
  · linarith only [h₁ h,hp,h,mul_nonneg hp (sub_nonneg.mpr h)]
  rcases le_total p (209/500) with k | k
  · linarith only [h₂ h,h,k,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  rcases le_total p (11/25) with j | j
  · linarith only [h₃ h,k,j,mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr j)]
  · linarith only [h₄,j,hu,mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr hu)]

theorem joint_rate (hd : 984/1000 ≤ D) :
    6897/8000 ≤ D-(3/8*(5/2)+5/8*4-1)/20 := by
  linarith only [hd]

/-- An upper bound for every schedule. The two monotone moment tests
at trial prices l and h are quantified over real, not discretized, prices. -/
theorem all_step_windows (f : ℝ → ℝ) (hq : 1 ≤ q) (ha : q ≤ a)
    (h₉ : D ≤ 986/1000)
    (ht : ∀ t, 0 < t → t < 1/2 → t*q+(1-t)*f t ≤ a)
    (hg : ∀ l, q ≤ l → D ≤ 36/25*(1-1/l)+1/1000000)
    (hm : ∀ t h : ℝ, 0 < t → t < 1/2 → 1 < h → t < 1-1/h →
        (1-1/h)*(36/25-1) < 2*t → f t ≤ h →
        D ≤ max (polarPrice h t) (simplexPrice h t)+1/1000000) :
    D-(a-1)/20 ≤ 858/1000 := by
  have box (l t h : ℝ) {u v : ℝ} (hu : u ≤ D) (hv : D ≤ v)
      (hc : 0 < t ∧ t < 1/2 ∧ 1 < h ∧ t < 1-1/h ∧ (1-1/h)*(36/25-1) < 2*t ∧
        36/25*(1-1/l)+1/1000000 < u ∧
        max (polarPrice h t) (simplexPrice h t)+1/1000000 < u ∧
        v-(t*l+(1-t)*h-1)/20 ≤ 858/1000) :
      D-(a-1)/20 ≤ 858/1000 := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hc
    have hl : l ≤ q := le_of_not_ge fun hn => (hg l hn).not_gt (h₆.trans_le hu)
    have hh : h ≤ f t := le_of_not_ge fun hn =>
      (hm t h h₁ h₂ h₃ h₄ h₅ hn).not_gt (h₇.trans_le hu)
    have hf := add_le_add (mul_le_mul_of_nonneg_left hl h₁.le)
      (mul_le_mul_of_nonneg_left hh (by linarith only [h₂] : 0 ≤ 1-t))
    linarith only [hf,ht t h₁ h₂,hv,h₈]
  rcases le_total D (952/1000) with h0 | h0
  · rcases le_total q (59/20) with h | h
    · have hp : 0 < q := by linarith only [hq]
      have he : q*(1/q) = 1 := mul_div_cancel₀ _ hp.ne'
      have hb : 36/25*(1-1/q)+1/1000000-(q-1)/20 ≤ 858/1000 := by
        apply le_of_mul_le_mul_left _ hp
        linarith only [he,h,sq_nonneg (q-59/20)]
      linarith only [hg q le_rfl,ha,hb]
    · linarith only [ha,h,h0]
  have h9 := h₉
  rcases le_total D (956/1000) with h1 | h1
  · exact box (295/100) (379/1000) (312/100) h0 h1
      (by norm_num [polarPrice, simplexPrice, max_def])
  rcases le_total D (960/1000) with h2 | h2
  · exact box (297/100) (383/1000) (319/100) h1 h2
      (by norm_num [polarPrice, simplexPrice, max_def])
  rcases le_total D (964/1000) with h3 | h3
  · exact box (299/100) (387/1000) (327/100) h2 h3
      (by norm_num [polarPrice, simplexPrice, max_def])
  rcases le_total D (968/1000) with h4 | h4
  · exact box (302/100) (392/1000) (336/100) h3 h4
      (by norm_num [polarPrice, simplexPrice, max_def])
  rcases le_total D (972/1000) with h5 | h5
  · exact box (305/100) (397/1000) (346/100) h4 h5
      (by norm_num [polarPrice, simplexPrice, max_def])
  rcases le_total D (976/1000) with h6 | h6
  · exact box (307/100) (402/1000) (357/100) h5 h6
      (by norm_num [polarPrice, simplexPrice, max_def])
  rcases le_total D (980/1000) with h7 | h7
  · exact box (310/100) (407/1000) (369/100) h6 h7
      (by norm_num [polarPrice, simplexPrice, max_def])
  rcases le_total D (984/1000) with h8 | h8
  · exact box (313/100) (412/1000) (383/100) h7 h8
      (by norm_num [polarPrice, simplexPrice, max_def])
  exact box (315/100) (418/1000) (399/100) h8 h9
      (by norm_num [polarPrice, simplexPrice, max_def])

theorem joint_strict_gain (hs : s ≤ 858/1000) (hx : 6897/8000 ≤ x) :
    33/8000 ≤ x-s := by
  linarith only [hs,hx]

end
end RateChecks
