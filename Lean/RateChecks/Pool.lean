module

public import RateChecks.Marked
public import Mathlib.Algebra.BigOperators.Field

/-!
# Common labels, finite records, and the budget tail
-/

@[expose] public section
namespace RateChecks

open Finset

/-- One unused representative for a new match leaves at least two passive labels. -/
theorem passive_representatives {N K M j : ℕ}
    (h : 2+N*(K+2) ≤ M) (hj : j < N) :
    j*(K+2)+K+1+1+2 ≤ M := by
  have hp := Nat.mul_le_mul_right (K+2) hj
  change (j+1)*(K+2) ≤ N*(K+2) at hp
  rw [Nat.add_mul,one_mul] at hp
  omega

/-- At least two matched or passive coordinates always suffice for the
upper discrepancy. Predicate form of the second order statistic. -/
theorem second_record_bound {I J : Type} {x : I → ℝ} {z : J → ℝ}
    (matched : I → Prop) (f : I → J) {s ε : ℝ}
    (hgood : ∀ i, matched i → x i ≤ z (f i)+ε)
    (hfree : ∀ i, ¬matched i → x i ≤ s+ε)
    (hinj : ∀ i j, matched i → matched j → f i = f j → i = j)
    (hs : ∃ a b, a ≠ b ∧ s ≤ z a ∧ s ≤ z b)
    (i j : I) (hij : i ≠ j) :
    ∃ a b, a ≠ b ∧ min (x i) (x j) ≤ min (z a) (z b) + ε := by
  obtain ⟨a,b,hab,ha,hb⟩ := hs
  have small (h : min (x i) (x j) ≤ s+ε) :
      ∃ u v, u ≠ v ∧ min (x i) (x j) ≤ min (z u) (z v)+ε :=
    ⟨a,b,hab,h.trans (add_le_add_left (le_min ha hb) _)⟩
  by_cases hi : matched i
  · by_cases hj : matched j
    · refine ⟨f i,f j,fun h => hij (hinj i j hi hj h),?_⟩
      rcases le_total (z (f i)) (z (f j)) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (hgood i hi)
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (hgood j hj)
    · exact small ((min_le_right _ _).trans (hfree j hj))
  · exact small ((min_le_left _ _).trans (hfree i hi))

theorem slot_upper (b : ℝ) (K : ℕ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (K+1:ℝ)*b^(K+1) ≤ ∑ i ∈ range (K+1), b^i := by
  have h (i : ℕ) (hi : i ∈ range (K+1)) : b^(K+1) ≤ b^i :=
    pow_le_pow_of_le_one hb hb' (mem_range.mp hi).le
  simpa [nsmul_eq_mul] using sum_le_sum h

/-- If two cost estimates for all but a finite group agree, then their
weighted averages over that group and its complement combine exactly. -/
theorem common_tail {I : Type} [DecidableEq I] (w c : I → ℝ)
    {T S : Finset I} (h : S ⊆ T) (b : ℝ) (hb : ∀ i ∈ T \ S, c i = b) :
    ∑ i ∈ T, w i*c i = (∑ i ∈ S, w i*c i) + (∑ i ∈ T \ S, w i)*b := by
  rw [sum_mul,add_comm]
  have he : ∑ i ∈ T \ S, w i*b = ∑ i ∈ T \ S, w i*c i :=
    sum_congr rfl fun i hi => by rw [hb i hi]
  rw [he,sum_sdiff h]

/-- Replacing a common denominator by the sum of the cell masses in the
continuous allocation step when a large input can absorb all marked mass. -/
theorem absorb_marked {I : Type} [DecidableEq I] [Fintype I]
    (p : I → ℝ) (x : I) (s : ℝ)
    (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hx : s ≤ p x) (ht : s < 1) :
    ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      ∀ i, p i = (if i = x then s else 0)+(1-s)*q i := by
  let q (i : I) := (p i - if i = x then s else 0)/(1-s)
  have hd : 0 < 1-s := by linarith
  refine ⟨q,?_,?_,?_⟩
  · intro i
    refine div_nonneg (sub_nonneg.mpr ?_) hd.le
    split
    next h => exact h.symm ▸ hx
    · exact hn i
  · unfold q
    rw [← sum_div, sum_sub_distrib, hs]
    simpa using div_self (ne_of_gt hd)
  · intro i
    unfold q
    rw [mul_div_cancel₀ _ (ne_of_gt hd)]
    ring

end RateChecks
