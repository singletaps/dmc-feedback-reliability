module

public import RateChecks.Layered

/-!
# The common second-order right expansion

The two functions may be different at every positive rate. The hypotheses
are the one-sided bounds with arbitrarily close constants.
-/

@[expose] public section
namespace RateChecks.SecondOrder
noncomputable section

open Filter Set Topology

def adjusted (B Q : ℝ) (E : ℝ → ℝ) (R : ℝ) : ℝ :=
  (E R-B+(Q-1)*R)/R^2

variable {B Q C : ℝ} {E U : ℝ → ℝ}

theorem lower_adjusted {c r : ℝ} (hr : 0 < r)
    (he : B-(Q-1)*r+c*r^2 ≤ E r) :
    c ≤ adjusted B Q E r := by
  rw [adjusted,le_div_iff₀ (by positivity : 0 < r^2)]
  linarith

theorem upper_adjusted {c r : ℝ} (hr : 0 < r)
    (he : U r ≤ B-(Q-1)*r+c*r^2) :
    adjusted B Q U r ≤ c := by
  rw [adjusted,div_le_iff₀ (by positivity : 0 < r^2)]
  linarith

theorem common_expansion
    (hle : ∀ r, 0 < r → E r ≤ U r)
    (hl : ∀ c < C, ∀ᶠ r in 𝓝[>] (0 : ℝ), B-(Q-1)*r+c*r^2 ≤ E r)
    (hu : ∀ c > C, ∀ᶠ r in 𝓝[>] (0 : ℝ), U r ≤ B-(Q-1)*r+c*r^2) :
    Tendsto (adjusted B Q E) (𝓝[>] 0) (𝓝 C) ∧
    Tendsto (adjusted B Q U) (𝓝[>] 0) (𝓝 C) ∧
    Tendsto (fun r => (U r-E r)/r^2) (𝓝[>] 0) (𝓝 0) := by
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have squeeze (f : ℝ → ℝ) (h₁ : ∀ r, 0 < r → E r ≤ f r)
      (h₂ : ∀ r, 0 < r → f r ≤ U r) :
      Tendsto (adjusted B Q f) (𝓝[>] 0) (𝓝 C) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      obtain ⟨d,hd,hC⟩ := exists_between hc
      filter_upwards [pos,hl d hC] with r hr hr'
      exact lt_of_lt_of_le hd (lower_adjusted hr (hr'.trans (h₁ r hr)))
    · intro c hc
      obtain ⟨d,hC,hd⟩ := exists_between hc
      filter_upwards [pos,hu d hC] with r hr hr'
      exact lt_of_le_of_lt (upper_adjusted hr ((h₂ r hr).trans hr')) hd
  have t₁ := squeeze E (fun _ _ => le_rfl) hle
  have t₂ := squeeze U hle (fun _ _ => le_rfl)
  refine ⟨t₁,t₂,?_⟩
  have diff : (fun r => (U r-E r)/r^2) =
      (fun r => adjusted B Q U r-adjusted B Q E r) := by
    funext r
    unfold adjusted
    ring
  rw [diff]
  simpa only [sub_self] using t₂.sub t₁

theorem strict_factor {z y : ℝ} (hy : 0 < y) (hz : y < z) (hc : 0 < C) :
    C < C*z/y := by
  rw [lt_div_iff₀ hy]
  exact mul_lt_mul_of_pos_left hz hc

end
end RateChecks.SecondOrder
