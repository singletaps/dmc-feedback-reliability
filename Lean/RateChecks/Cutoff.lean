module

public import RateChecks.Comparison

/-!
# Comparison with deletion, stopping, and allocation of the excess mass

The analytic estimates for continuing the game are hypotheses.
The dimension budget is shared by the two stopping and terminal problems.
-/

@[expose] public section
namespace RateChecks

variable {T A D C L m e : ℝ}

/-- A maximizing mixture has no pure direction with larger cost. -/
theorem tail_direction (hT : 0 < T) (h : T*(D-C) ≤ 0) : D ≤ C := by
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hT)

/-- Two cumulative sums rounded down by at most m control a single cell. -/
theorem round_tail {x y u v : ℝ} (hx : 0 ≤ x-u) (hx' : x-u ≤ m)
    (hy : 0 ≤ y-v) (hy' : y-v ≤ m) :
    |(y-x)-(v-u)| ≤ m := by
  rw [abs_le]
  constructor <;> linarith

open Finset in
theorem tail_cost {I : Type} {S : Finset I} {p q f : I → ℝ}
    (hm : 0 ≤ m) (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ L)
    (hp : ∀ i ∈ S, |p i-q i| ≤ m) :
    ∑ i ∈ S, p i*f i - ∑ i ∈ S, q i*f i ≤ S.card*m*L := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ S, m*L := by
      apply sum_le_sum
      intro i hi
      rw [← sub_mul]
      exact mul_le_mul (abs_le.mp (hp i hi)).2 (hf i hi).2 (hf i hi).1 hm
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The threshold on cardinalities survives a deletion before the induction step. -/
theorem deletion_budget {k n r j b : ℕ} (hn : k+(n+1)*j ≤ b) (hr : r ≤ j) :
    k+n*j ≤ b-r := by
  rw [Nat.add_mul, one_mul] at hn
  omega

/-- Compare named states with numeric dimension and a common stopping cost.
The continuation hypothesis includes selecting the small-game action first. -/
theorem compare_dimensions {X : Type} (dim : X → ℕ) (F : ℕ → X → ℝ)
    (φ : X → ℝ) (k j : ℕ) (he : 0 ≤ e)
    (h0 : ∀ x, k ≤ dim x → F 0 x ≤ φ x)
    (hs : ∀ n x, k+(n+1)*j ≤ dim x →
      F (n+1) x ≤ φ x ∨
      ∃ y, dim x ≤ dim y+j ∧ F (n+1) x - φ x ≤ F n y - φ y + e)
    (n : ℕ) (x : X) (hx : k+n*j ≤ dim x) :
    F n x ≤ φ x+n*e := by
  induction n generalizing x with
  | zero => simpa using h0 x (by simpa using hx)
  | succ n ih =>
    rcases hs n x hx with h | ⟨y,hy,h⟩
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    · rw [Nat.add_mul, one_mul] at hx
      have ht := ih y (by omega)
      rw [Nat.cast_succ]
      linarith only [ht,h]

/-- The geometric remainder pays for each stage of dimension growth. -/
theorem cutoff_series (p q : ℝ) (u : ℕ → ℝ)
    (h : ∀ i : ℕ, u (i+1) - u i ≤ (p+i*q)/(2:ℝ)^i) (n : ℕ) :
    u n - u 0 ≤ 2*p+2*q - (2*p+(2*n+2)*q)/(2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := add_le_add ih (h n)
    rw [pow_succ, Nat.cast_succ]
    convert hs using 1 <;> ring

end RateChecks
