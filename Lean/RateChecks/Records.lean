module

public import RateChecks.Cutoff

/-!
# Geometric budget for recording new labels

An unpaired label is entered only after its individual time exceeds
a fixed fraction of total time by a prescribed margin.
-/

@[expose] public section
namespace RateChecks

open Finset

variable {b δ α u U s t h C : ℝ}

/-- A strict threshold crossing overshoots by at most one step. -/
theorem first_record (hu : u - α*U ≤ δ) (ha : 0 ≤ α) (hh : 0 ≤ h) :
    u+h - α*(U+h) ≤ δ+h := by
  linarith only [hu, mul_nonneg ha hh]

/-- Keep the difference of a fresh label and the simulated reference score. -/
theorem fresh_record_score (hs : s = t+C*(u-α*U)) (d : ℝ) :
    s-h*(d+C*α-C) = (t-h*d)+C*((u+h)-α*(U+h)) := by
  rw [hs]
  ring

/-- Once a label is paired, an extra charge can only reduce its upper discrepancy. -/
theorem preserve_match (hs : s ≤ t+δ) (hc : 0 ≤ C)
    (hh : 0 ≤ h) (ha : 0 ≤ α) (d : ℝ) :
    s-h*(d+C*α) ≤ t-h*d+δ := by
  linarith only [hs,mul_nonneg hh (mul_nonneg hc ha)]

/-- Geometric growth of cumulative times. The input S 0 is measured
before the first record. No division by a possibly zero b is needed. -/
theorem growth_budget (hb : 0 < b) (S : ℕ → ℝ) (h0 : S 0 = 0)
    (n : ℕ) (h : ∀ i < n, S i + δ < b*S (i+1)) (hn : 0 < n) :
    δ * ∑ i ∈ range n, b^i < b^n*S n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp : δ * ∑ i ∈ range n, b^i ≤ b^n*S n := by
      by_cases hz : n = 0
      · simp [hz,h0]
      · exact (ih (fun i hi => h i (by omega)) (by omega)).le
    have step := mul_lt_mul_of_pos_left (h n (by omega)) (pow_pos hb n)
    rw [sum_range_succ, pow_succ]
    linarith only [hp,step]

/-- If b=1-alpha and the threshold is b^(K+1) divided by the geometric sum,
the first K+1 distinct records already require more than one unit of time. -/
theorem record_budget (K : ℕ) (times total : ℕ → ℝ)
    (ha : 0 ≤ α) (hb : 0 < b) (he : b = 1-α)
    (hd : δ * ∑ i ∈ range (K+1), b^i = b^(K+1))
    (ht : ∀ j ≤ K, ∑ i ∈ range (j+1), times i ≤ total j)
    (hs : ∀ j ≤ K, δ < times j - α*total j) :
    1 < total K := by
  let S (n : ℕ) := ∑ i ∈ range n, times i
  have step (j : ℕ) (hj : j < K+1) : S j + δ < b*S (j+1) := by
    have h₁ : S (j+1) = S j + times j := sum_range_succ times j
    have h₂ : S (j+1) ≤ total j := ht j (by omega)
    rw [he]
    linarith only [h₁, hs j (by omega), mul_le_mul_of_nonneg_left h₂ ha]
  have hg := growth_budget hb S (by simp [S]) (K+1) step (by omega)
  rw [hd] at hg
  apply lt_of_lt_of_le _ (ht K le_rfl)
  apply lt_of_mul_lt_mul_left _ (pow_pos hb (K+1)).le
  simpa [S] using hg

/-- If the number of uses of an identifier is unrestricted, the number
of distinct identifiers in the union is still at most the sum of sizes. -/
theorem exception_budget {I : Type} [DecidableEq I] (J : Finset I)
    (r K d : ℕ) (U : ℕ → Finset I) (hj : J.card ≤ K+d)
    (hu : ∀ i < r, (U i).card ≤ K+1) :
    (J ∪ (range r).biUnion U).card ≤ K+d+r*(K+1) := by
  have hs : ((range r).biUnion U).card ≤ r*(K+1) := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := range r) (fun i hi => hu i (mem_range.mp hi))
  exact (card_union_le _ _).trans (Nat.add_le_add hj hs)

end RateChecks
