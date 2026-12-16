module

public import RateChecks.Switch
public import Mathlib.Algebra.BigOperators.Field

/-!
# Pressure geometry and the switch to a pair

The results here are algebraic. The chord bound is the only channel
input to the first result. The last result applies to any number of labels.
-/

@[expose] public section
namespace RateChecks

open Finset

theorem pressure_bound {a b p q : ℝ} (ha : 0 ≤ a) (ha' : a < 1/3)
    (hqb : q < b) (hb : b < 1/2) (hq : 1/3 < q)
    (h : p + 2*q = 1) (hc : a+(b-a)*((q-a)/(1-b-a)) ≤ p) :
    q^2 < p*(1-q) ∧ q < 2/5 ∧ q < 2*p := by
  have hden : 0 < 1-b-a := by linarith
  have hpos : 0 < 1-b := by linarith
  have hx : b*q/(1-b) ≤ a+(b-a)*((q-a)/(1-b-a)) := by
    have hid : (a+(b-a)*((q-a)/(1-b-a))) - b*q/(1-b) =
        a*(1-2*b)*(1-b-q)/((1-b)*(1-b-a)) := by
      field_simp
      ring
    apply sub_nonneg.mp
    rw [hid]
    have hu : 0 ≤ 1-2*b := by linarith
    have hv : 0 ≤ 1-b-q := by linarith
    positivity
  have hs := (div_le_iff₀ hpos).mp (hx.trans hc)
  have hp : 0 < p := by linarith
  have ht : q^2 < p*(1-q) := by
    linarith only [hs, mul_lt_mul_of_pos_right hqb (show 0 < q+p by linarith)]
  have hr : q < 2/5 := by
    by_contra! hn
    have hv := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 13/5-q by linarith)
    rw [show p = 1-2*q by linarith] at ht
    linarith only [hv, ht]
  exact ⟨ht,hr,by linarith⟩

theorem contact_obstruction {A h g : ℝ} (hA : 0 < A)
    (hl : (3/20)*A*(1/6-h)^2 ≤ g) (hu : g ≤ (3/80)*h*A)
    (hh : h ≤ 1/25) : False := by
  have hw : (3/20)*(1/6-h)^2 ≤ (3/80)*h := by
    apply le_of_mul_le_mul_right _ hA
    linarith only [hl, hu]
  linarith only [hw, hh, sq_nonneg (h-1/25)]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Linear cost of one exceptional label in the first phase. -/
lemma tilted_average {p q : ℝ} (i : I) (z : I → ℝ) :
    ∑ k, (if k = i then p else q) * z k =
      p*z i + q*∑ k ∈ univ.erase i, z k := by
  rw [← add_sum_erase univ _ (mem_univ i), ite_eq_left rfl, mul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [ite_eq_right (mem_erase.mp hk).1]

/-- At the first crossing a second label has a small cumulative cost. -/
theorem many_to_pair {p q v h e K : ℝ} (z : I → ℝ) (i j : I)
    (hp : 0 ≤ p) (hp' : p < 1) (hq : 0 ≤ q)
    (hs : p + ((Fintype.card I:ℝ)-1)*q = 1)
    (hm : ∀ k, k ≠ i → z j ≤ z k)
    (ht : ∑ k, (if k = i then p else q)*z k ≤ e)
    (hl : -(1-p)*v*h-K ≤ z i) (hu : z i ≤ -(1-p)*v*h) :
    z i + (1-p)*v*h ≤ 0 ∧ z j - p*v*h ≤ (e+p*K)/(1-p) := by
  rw [tilted_average] at ht
  have hc : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hsum := sum_le_sum (s := univ.erase i) (f := fun _ => z j) (g := z)
    fun k hk => hm k (mem_erase.mp hk).1
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
    Nat.cast_sub hc, Nat.cast_one] at hsum
  have he := congrArg (· * z j) hs
  have hpos : 0 < 1-p := by linarith
  refine ⟨by linarith only [hu], (le_div_iff₀ hpos).mpr ?_⟩
  linarith only [he, ht, mul_le_mul_of_nonneg_left hsum hq,
    mul_le_mul_of_nonneg_left hl hp]

end RateChecks
