module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Adjacent transitions for the three-message converse and the two deductions

These are scalar certificates. The channel-dependent curve bounds and
the probabilistic arguments are separate hypotheses or paper proofs.
-/

@[expose] public section
namespace RateChecks

variable {a b p q v t z : ℝ}

/-- The same line bounds the costs of the remaining two hypotheses.
The first hypothesis crossed its threshold with overshoot at most k. -/
theorem dynamic_pair (u y w h k e : ℝ) (hp : 0 ≤ p) (hq : 0 < q)
    (hs : p + 2*q = 1) (hy : y ≤ w)
    (hf : p*u + q*y + q*w ≤ e)
    (hlo : -(1-p)*v*h-k ≤ u) (hhi : u ≤ -(1-p)*v*h) :
    u + (1-p)*v*h ≤ 0 ∧ y - p*v*h ≤ (e+p*k)/(1-p) := by
  have hpos : 0 < 1-p := by linarith
  refine ⟨by linarith, (le_div_iff₀ hpos).mpr ?_⟩
  have he : (1-p)*y = 2*q*y := by rw [show 1-p = 2*q by linarith]
  linarith only [hf, he, mul_le_mul_of_nonneg_left hy hq.le,
    mul_le_mul_of_nonneg_left hlo hp]

/-- Chord comparison for the right contact, including the reflected part. -/
theorem reflected_chord (C : ℝ → ℝ) (hqb : q < b) (hb : b ≤ 1/2)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hcost : C q ≤ C b)
    (hleft : ∀ u, 0 ≤ u → u ≤ 1 →
      (1-u)*C q + u*C b ≤ C ((1-u)*q + u*b))
    (hright : ∀ u, b ≤ u → u ≤ 1-b → C b ≤ C u) :
    (1-z)*C q + z*C b ≤ C ((1-z)*q + z*(1-b)) := by
  let x := (1-z)*q + z*(1-b)
  have hx : q ≤ x := by
    unfold x
    nlinarith [mul_nonneg hz (show 0 ≤ 1-b-q by linarith)]
  have hx' : x ≤ 1-b := by
    unfold x
    nlinarith [mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ 1-b-q by linarith)]
  rcases le_total b x with h | h
  · refine le_trans ?_ (hright x h hx')
    linarith only [mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr hcost)]
  let u := (x-q)/(b-q)
  have hpos := sub_pos.mpr hqb
  have hu : z ≤ u := by
    apply (le_div_iff₀ hpos).mpr
    unfold x
    linarith only [mul_nonneg hz (show 0 ≤ 1-2*b by linarith)]
  have hu' : u ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  have he : (1-u)*q + u*b = x := by
    have ht : u*(b-q) = x-q := div_mul_cancel₀ _ hpos.ne'
    linarith
  have hh := hleft u (hz.trans hu) hu'
  rw [he] at hh
  refine le_trans ?_ hh
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hcost)]

/-- Central, intermediate and pair potentials cannot all be active together. -/
theorem separated_support {d T d₁ U V R : ℝ} (hT : 0 < T)
    (h₁ : (q-p)*d₁ = 10*T) (hpq : p < q) (hq : 0 < q) (hq' : q < 1)
    (hp : 0 < p) (hU : (q-p)*d-9*T ≤ V-U) (hR : R-V ≤ q*d-2*d₁) :
    U + T ≤ V ∨ R + T ≤ V := by
  rcases le_total d₁ d with h | h
  · left
    linarith only [hU, h₁, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hpq.le)]
  · right
    have hd : 0 < d₁ := pos_of_mul_pos_right (by linarith : 0 < (q-p)*d₁)
      (sub_nonneg.mpr hpq.le)
    linarith only [hT, hR, h₁, mul_le_mul_of_nonneg_left h hq.le,
      mul_nonneg hp.le hd.le, mul_nonneg (sub_nonneg.mpr hq'.le) hd.le]

/-- In a mixture of adjacent branches isolate the tail or the runner-up. -/
theorem mixed_assignment (C : ℝ → ℝ) {g₀ g₁ g₂ r : ℝ}
    (h₀ : 0 ≤ g₀) (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) (hs : g₀ + g₁ + g₂ = 1)
    (hadj : g₀ = 0 ∨ g₂ = 0) (hqr : q ≤ r) (ht : t ≤ C q)
    (hbulk : ∀ u, q ≤ u → u ≤ r → C q ≤ C u)
    (hpair : ∀ u, 0 ≤ u → u ≤ 1 →
      (1-u)*C q + u*C a ≤ C ((1-u)*q + u*(1-a))) :
    (g₀+g₁)*t + g₂*C a ≤ max (C (g₀*r + g₁*q)) (C (g₀*p + g₁*q + g₂*(1-a))) := by
  rcases hadj with h | h
  · apply le_max_of_le_right
    have he : g₁ = 1-g₂ := by linarith
    have hl := hpair g₂ h₂ (by linarith)
    rw [← he] at hl
    rw [h, zero_mul, zero_add, zero_add]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left ht h₁) _).trans hl
  · apply le_max_of_le_left
    have he : g₀ + g₁ = 1 := by linarith
    rw [he, h, zero_mul, add_zero, one_mul]
    apply ht.trans
    apply hbulk
    · linarith only [congrArg (· * q) he, mul_nonneg h₀ (sub_nonneg.mpr hqr)]
    · linarith only [congrArg (· * r) he, mul_nonneg h₁ (sub_nonneg.mpr hqr)]

end RateChecks
