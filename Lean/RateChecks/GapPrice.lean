module

public import RateChecks.GapGeometry

/-!
# An interval of prices and its full complement

The two inputs about the true exponent and the marked game are explicit
inequalities. There is no discretization of the price variable.
-/

@[expose] public section
namespace RateChecks

variable {a ρ f g B U L : ℝ}

theorem gap_weak_error (ha : a ≤ 1/1000000000)
    (h : f ≤ 288/3*a) : f ≤ 1/1000000 := by
  linarith

theorem gap_true_floor
    (hb : 35/36-1/1000000 ≤ B) (hg : 36/25*(1-1/3)-1/1000000 ≤ g) :
    16/25-1/1000000 ≤ min B g - 2*(4/25) := by
  rcases le_total B g with h | h
  · rw [min_eq_left h]
    linarith only [hb]
  · rw [min_eq_right h]
    linarith only [hg]

theorem gap_near_price (h : (1+ρ)*a = 1) (hr : 0 ≤ ρ)
    (ha : |a-1/3| ≤ 1/300) (hf : f ≤ 19/20) :
    f-ρ*(4/25) ≤ 6411/10100 := by
  have hu : a ≤ 101/300 := by linarith only [(abs_le.mp ha).2]
  linarith only [h,hf,mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+ρ by linarith)]

theorem gap_far_price (h : (1+ρ)*a = 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hd : 1/300 ≤ |a-1/3|)
    (hf : f ≤ 36/25*(1-a)+1/1000000) :
    f-ρ*(4/25) ≤ 16/25-15/1000000 := by
  have hs := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/300) hd
  rw [abs_mul_abs_self] at hs
  apply le_of_mul_le_mul_left _ ha
  linarith only [hs,ha',h,mul_le_mul_of_nonneg_left hf ha.le]

theorem gap_all_prices (h : (1+ρ)*a = 1) (hr : 0 ≤ ρ)
    (hb : f ≤ 36/25*(1-a)+1/1000000)
    (hl : |a-1/3| ≤ 1/300 → f ≤ 19/20) :
    f-ρ*(4/25) ≤ 16/25-15/1000000 := by
  have ha : 0 < a := by
    by_contra! h₁
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1+ρ) h₁]
  have ha' : a ≤ 1 := by linarith only [h,mul_nonneg hr ha.le]
  rcases le_total |a-1/3| (1/300) with hx | hx
  · linarith only [gap_near_price h hr hx (hl hx)]
  · exact gap_far_price h ha ha' hx hb

/-- Inputs are scaled by the common positive weak-signal normalization.
L is bounded via the least-upper-bound property, U via the test price 2. -/
theorem gap_certificate (cost : ℝ → ℝ) (power : ℝ → ℝ)
    (hb : 35/36-1/1000000 ≤ B)
    (hg : 36/25*(1-1/3)-1/1000000 ≤ g)
    (hu : min B g - 2*(4/25) ≤ U)
    (hl : ∀ b, (∀ r : ℝ, 0 ≤ r → cost r-r*(4/25) ≤ b) → L ≤ b)
    (hp : ∀ r : ℝ, 0 ≤ r → (1+r)*power r = 1)
    (hc : ∀ r : ℝ, 0 ≤ r → cost r ≤ 36/25*(1-power r)+1/1000000)
    (hm : ∀ r : ℝ, 0 ≤ r → |power r-1/3| ≤ 1/300 → cost r ≤ 19/20) :
    14/1000000 ≤ U-L := by
  have h0 := gap_true_floor hb hg
  have h1 := hl (16/25-15/1000000)
    (fun r hr => gap_all_prices (hp r hr) hr (hc r hr) (hm r hr))
  linarith only [h0,h1,hu]

end RateChecks
