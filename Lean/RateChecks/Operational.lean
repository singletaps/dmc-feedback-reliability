module

public import RateChecks.SwitchCert

/-!
# From the two price tests to a strict operational improvement

All inequalities are for normalized costs. The channel inequalities
and the coding theorem are hypotheses and not axioms.
-/

@[expose] public section
namespace RateChecks
noncomputable section

def ordinaryMix (x : ℝ) : ℝ :=
  (1-x)*(36/25)*(x+5/7+2*x/127+(x-5/7)/127^2)

def polarMix (x : ℝ) : ℝ :=
  (1-x)*((49/16)*x+5/7*(3/4-9/16+(36/25)/4))

variable {x q f : ℝ}

theorem lower_first (hl : 16/49 ≤ x) (hr : x ≤ 199/500) :
    969/1000+1/1000000 ≤ ordinaryMix x := by
  unfold ordinaryMix
  linarith only [hl,hr,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

theorem lower_middle (hl : 199/500 ≤ x) (hr : x ≤ 5/12) :
    969/1000+1/1000000 ≤ polarMix x := by
  unfold polarMix
  linarith only [hl,hr,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

theorem lower_last (hl : 5/12 ≤ x) (hr : x ≤ 1/2) :
    969/1000+1/1000000 ≤ 4*x*(1-x) := by
  linarith only [polar_threshold hl hr]

theorem mixed_one_leader (hl : 16/49 ≤ x) (hr : x ≤ 1/2)
    (h₁ : ordinaryMix x-1/1000000 ≤ f)
    (h₂ : polarMix x-1/1000000 ≤ f)
    (h₃ : 4*x*(1-x)-1/1000000 ≤ f) :
    969/1000 ≤ f := by
  rcases le_total x (199/500) with h | h
  · linarith only [lower_first hl h,h₁]
  rcases le_total x (5/12) with t | t
  · linarith only [lower_middle h t,h₂]
  · linarith only [lower_last t hr,h₃]

theorem price_left (hl : 1 ≤ q) (hr : q ≤ 29/10)
    (hf : f ≤ 36/25*(1-1/q)+1/1000000) :
    f-(q-1)/20 ≤ 17/20 := by
  have hq : 0 < q := by linarith
  have hh : 36/25*(1-1/q)+1/1000000-(q-1)/20 ≤ 17/20 := by
    apply le_of_mul_le_mul_left _ hq
    have he : q*(1/q) = 1 := mul_div_cancel₀ _ hq.ne'
    linarith only [he,hr,sq_nonneg (q-29/10)]
  linarith only [hf,hh]

theorem price_right (hl : 41/10 ≤ q) (hf : f ≤ 1+1/1000000) :
    f-(q-1)/20 ≤ 17/20 := by
  linarith

def MidEnvelope (q : ℝ) : ℝ :=
  max (4*switchMass q*(1-switchMass q)) (max (polarPrice q (switchMass q))
    (simplexPrice q (switchMass q)))

theorem price_middle (hl : 29/10 ≤ q) (hr : q ≤ 41/10)
    (hf : f ≤ MidEnvelope q + 1/1000000) :
    f-(q-1)/20 ≤ 17/20 := by
  have hm : MidEnvelope q ≤ switchUpper q :=
    max_le (pair_price_bound hl) (max_le (polar_price_bound hl hr) (simplex_price_bound hl))
  unfold switchUpper at hm
  linarith only [hm,hf]

/-- Evaluate the old envelope at all prices and compare to the new code. -/
theorem operational_separation (cost mix : ℝ → ℝ) {old actual : ℝ}
    (hS : ∀ b, (∀ t : ℝ, 1 ≤ t → cost t-(t-1)/20 ≤ b) → old ≤ b)
    (hG : ∀ t : ℝ, 1 ≤ t → cost t ≤ 36/25*(1-1/t)+1/1000000)
    (hP : ∀ t : ℝ, 1 ≤ t → cost t ≤ 1+1/1000000)
    (hM : ∀ t : ℝ, 29/10 ≤ t → t ≤ 41/10 → cost t ≤ MidEnvelope t+1/1000000)
    (h₁ : ∀ t, 16/49 ≤ t → t ≤ 1/2 → ordinaryMix t-1/1000000 ≤ mix t)
    (h₂ : ∀ t, 16/49 ≤ t → t ≤ 1/2 → polarMix t-1/1000000 ≤ mix t)
    (h₃ : ∀ t, 16/49 ≤ t → t ≤ 1/2 → 4*t*(1-t)-1/1000000 ≤ mix t)
    (hcode : (∀ t, 16/49 ≤ t → t ≤ 1/2 → 969/1000 ≤ mix t) →
      969/1000-((49/16+17/25*(7/2-49/16))-1)/20 ≤ actual) :
    old ≤ 850/1000 ∧ 851/1000 ≤ actual ∧ 1/1000 ≤ actual-old := by
  have hlow := hcode (fun t hl hr => mixed_one_leader hl hr
    (h₁ t hl hr) (h₂ t hl hr) (h₃ t hl hr))
  have hu : old ≤ 17/20 := by
    apply hS
    intro t ht
    rcases le_total t (29/10) with h | h
    · exact price_left ht h (hG t ht)
    rcases le_total t (41/10) with k | k
    · exact price_middle h k (hM t h k)
    · exact price_right k (hP t ht)
  exact ⟨by linarith only [hu],by linarith only [hlow],by linarith only [hu,hlow]⟩

end
end RateChecks
