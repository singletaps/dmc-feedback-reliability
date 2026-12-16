module

public import RateChecks.Cutoff

/-!
# Pointwise truncation in the auxiliary deterministic game

Only the finite and scalar implications are formalized here.
-/

@[expose] public section
namespace RateChecks

/-- The block responses are allowed to depend on the virtual action. -/
theorem virtual_average {n : ℕ} (s t : Fin n → ℝ) (p H : ℝ)
    (hs : ∀ i, s i + p*t i ≤ H) :
    ∑ i, s i + p*(∑ i, t i) ≤ n*H := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)

/-- Necessity of both endpoint tests, expressed at an arbitrary gradient. -/
theorem cap_ceiling {a b g e : ℝ} (ha : a ≤ b+e) (hb : a ≤ g+e) :
    a ≤ min b g + e := by
  rcases le_total b g with h | h
  · simpa [min_eq_left h] using ha
  · simpa [min_eq_right h] using hb

/-- The affine majorant for the capped four-message game.
The two input bounds are needed only before the line reaches D. -/
theorem capped_support {D t f r : ℝ} (ht : 0 ≤ t)
    (hd : 201/200-1/10000 ≤ D)
    (hf : t ≤ 251/1000 → f ≤ 4*t+1/10000)
    (hr : t ≤ 251/1000 → r ≤ 189/200+t/10+1/10000) :
    min D (max f r) ≤ D-1/5000+(t-1/4)/5 := by
  rcases le_total t (251/1000) with h | h
  · apply le_trans (min_le_right _ _)
    apply max_le <;> linarith only [hf h,hr h,h,ht,hd]
  · exact (min_le_left _ _).trans (by linarith only [h])

/-- The true normalized intercept exceeds this four-point grid. -/
theorem cap_grid {D f : ℝ} (hd : 201/200-1/10000 ≤ D) (hf : f ≤ 1+1/10000) :
    f < D-1/5000 := by
  linarith

/-- A strict loss in a neighborhood, and a loss outside that neighborhood,
give a uniform loss even if the rate supremum is not attained. -/
theorem rate_loss {X : Type} (obj : X → ℝ) (near : X → Prop) {B a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x, near x → obj x ≤ B-a) (g : ∀ x, ¬near x → obj x ≤ B-b) :
    ∃ e > 0, ∀ x, obj x ≤ B-e := by
  refine ⟨min a b, lt_min ha hb, fun x => ?_⟩
  by_cases hx : near x
  · exact (h x hx).trans (sub_le_sub_left (min_le_left _ _) _)
  · exact (g x hx).trans (sub_le_sub_left (min_le_right _ _) _)

end RateChecks
