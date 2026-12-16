module

public import RateChecks.Doubling

/-!
# Explicit budget assembly for CJ

The bounds for the separate analytic terms are hypotheses. The error after
a whole time mesh and both normalizations is independent of message counts.
-/

@[expose] public section
namespace RateChecks.Scale

open Real

variable {P C t d R E F x y a b c h j r m n L w v : ℝ}

theorem endpoint_cost (h : x ≤ y+10/P)
    (ha : y ≤ a+4/n) (hb : a ≤ F+2000*C^2/t) :
    x-F ≤ 10/P+4/n+2000*C^2/t := by
  linarith only [h,ha,hb]

theorem mesh_total (f : ℕ → ℝ) (D : ℕ) (hd : 0 < D)
    (h₀ : f 0 ≤ c) (hs : ∀ i, f (i+1) ≤ f i+b/D) :
    f D ≤ c+b := by
  have h := iterate_cost f h₀ hs D
  rwa [mul_div_cancel₀ _ (by positivity : (D : ℝ) ≠ 0)] at h

theorem window_cost (hc : 1 ≤ C) (hp : 1 ≤ P) (hn : P ≤ n)
    (ha : x-y ≤ 10/P+4/n+2000*C^2/√P)
    (hb : y-x ≤ 10/P+4/n+2000*C^2/√P)
    (hr : R ≤ a) (hs : R ≤ b) (hu : a ≤ R+2/n) (hv : b ≤ R+2/n) :
    |(a-x)-(b-y)| ≤ 10000*C^2/√P := by
  have h₁ : 1 ≤ C^2 := one_le_pow₀ hc
  have h₂ : √P ≤ P := by
    nlinarith only [Real.sq_sqrt (by linarith : 0 ≤ P),hp,sq_nonneg (√P-1)]
  have h₃ : 0 < √P := by positivity
  have h₄ : 10/P ≤ 10*C^2/√P := by
    rw [div_le_div_iff₀ (by linarith) h₃]
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ P)]
  have h₅ : 4/n ≤ 4*C^2/√P := by
    rw [div_le_div_iff₀ (by linarith) h₃]
    linarith only [h₂,hn,mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ n)]
  have h₆ : 0 ≤ C^2/√P := by positivity
  simp only [div_eq_mul_inv] at *
  rw [abs_le]
  constructor <;> linarith

theorem rate_corrected (hd : y ≤ x) (he : x ≤ y+d)
    (hs : |a-b| ≤ L) :
    |(a-x)-(b-y)| ≤ L+d := by
  rw [abs_le] at hs ⊢
  constructor <;> linarith

theorem sharp_margin (hm : 0 < m) (hp : 0 < P)
    (hu : j*h ≤ t*m) :
    j*h/(P*m) ≤ t/P := by
  field_simp
  linarith only [hu]

theorem dyadic_majorant (hp : 0 < P) (ht : 0 < t)
    (h : t ≤ 2*√P) :
    10000*C^2/√P ≤ 20000*C^2/t := by
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg C)
  rw [div_le_div_iff₀ (by positivity) ht]
  linarith only [h₁]

theorem downstream_budget (ht : 0 < t) (hr : r ≤ 199/200)
    (he : |x-y| ≤ (20000*C^2/t)/(1-r)) :
    |x-y| ≤ 4000000*C^2/t := by
  apply he.trans
  have hp : 0 < 1-r := by linarith
  rw [div_le_iff₀ hp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg C)]

end RateChecks.Scale
