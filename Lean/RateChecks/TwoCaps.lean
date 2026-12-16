module

public import RateChecks.Many

/-!
# Two cap levels and a common potential

These are the coordinate, separation and cost inequalities used when
the higher ranks are separated from the tail. The scalar estimates
for the analytic parts of the score functions are assumptions.
-/

@[expose] public section
namespace RateChecks

variable {p b u ν T v h A B D D₀ K U J : ℝ}

/-- Restore the leading mass b by moving part of the runner-up mass. -/
theorem transfer_caps {s t z : ℝ}
    (hp : 0 ≤ p) (hb : p ≤ b) (hn : 0 ≤ ν) (hn' : ν ≤ 1)
    (he : ν * (1-b-p) = u-p) (ht : 0 ≤ t) (ht' : t ≤ 1-b)
    (hs : 0 ≤ s) (hs' : s ≤ b) (hz : 0 ≤ z) (hz' : 2*z ≤ 1-b)
    (hc : (1-ν)*b + ν*(1-b)/2 ≤ u) :
    (1-ν)*p + ν*b + (1-ν)*(b-p) = b ∧
    0 ≤ (1-ν)*b + ν*t - (1-ν)*(b-p) ∧
    (1-ν)*b + ν*t - (1-ν)*(b-p) ≤ u ∧
    0 ≤ (1-ν)*s + ν*z ∧ (1-ν)*s + ν*z ≤ u ∧
    0 ≤ (1-ν)*(b-p) := by
  have hh := sub_nonneg.mpr hn'
  refine ⟨by ring,?_,?_,?_,?_,mul_nonneg hh (sub_nonneg.mpr hb)⟩
  · linarith only [mul_nonneg hh hp,mul_nonneg hn ht]
  · linarith only [he,mul_le_mul_of_nonneg_left ht' hn]
  · exact add_nonneg (mul_nonneg hh hs) (mul_nonneg hn hz)
  · linarith only [hc,mul_le_mul_of_nonneg_left hs' hh,mul_le_mul_of_nonneg_left hz' hn]

theorem cap_separation (hn : 0 ≤ ν) (hn' : ν ≤ 1)
    (hT : 0 ≤ T) (hh : 0 ≤ h) (hK : ν*K = 40*T)
    (hu : (1-ν)*U + ν*B - 2*T ≤ J)
    (hcost : v*(b-p) ≤ ν*(A-D)) (hd : D₀ ≤ D) :
    min (U-h*D₀+K) (B-h*A) + T ≤ J-h*(D₀+v*(b-p))+K-16*T := by
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (U-h*D₀+K) (B-h*A))
    (sub_nonneg.mpr hn')
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (U-h*D₀+K) (B-h*A)) hn
  linarith only [h₁,h₂,hu,hK,hT,mul_le_mul_of_nonneg_left hcost hh,
    mul_nonneg hh (mul_nonneg hn (sub_nonneg.mpr hd))]

/-- When the tail is bounded and the runner-up has the largest
challenger mass, its cap must be reached or exceeded. -/
theorem runner_up_mass {r s tail k : ℝ} (hk : 0 ≤ k) (hr : r ≤ b)
    (ht : tail < 1-(k+1)*b) (hs : 1 ≤ r + k*s + tail) :
    b ≤ s := by
  by_contra! hl
  linarith only [hs,ht,hr,mul_le_mul_of_nonneg_left hl.le hk]

/-- Only an adjacent pair can carry positive coefficients. -/
theorem adjacent_costs (C : ℝ → ℝ) {x y t A₀ A₁ A₂ : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : A₀ ≤ C x) (hy : A₁ ≤ C y) (h₁ : A₁ ≤ C b) (h₂ : A₂ ≤ C b)
    (hc : (1-t)*C x + t*C y ≤ C ((1-t)*x + t*y)) :
    (1-t)*A₀ + t*A₁ ≤ C ((1-t)*x + t*y) ∧ (1-t)*A₁ + t*A₂ ≤ C b := by
  constructor
  · exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left hy ht)).trans hc
  · linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h₂ ht]

end RateChecks
