module

public import RateChecks.Main
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# A uniform obstruction to fixed label cutoffs

Even allowing arbitrary choices of the minimum cutoff, a finite family
of translated unit-gap instances defeats the uniform variance test.
Label zero can be any label attaining the minimum cutoff.
-/

@[expose] public section
noncomputable section
namespace RateChecks

open Finset

variable {k : ℕ} {c : ℝ}

def shifted (b : Fin k → ℝ) (i j : Fin k) : ℝ :=
  b i + if i = j then 1 else 0

theorem shifted_gap (b : Fin k → ℝ) : Gap (shifted b) := by
  intro i j h
  simp [shifted, h]

def FailsAt (k : ℕ) [NeZero k] (c : ℝ) : Prop :=
  ∃ p b : Fin k → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    ((∀ i, p i ≤ c) ∨ p 0 = c) ∧ Gap (shifted b) ∧
    ∀ j, column p (shifted b) j + 1/1000000000 ≤ target k

private lemma center_test [NeZero k] (p b v : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hc : (∀ i, p i ≤ c) ∨ p 0 = c)
    (h : ∀ j, (∑ i, p i * (shifted b i j - v j)^2) + 1/1000000000 ≤ target k) :
    FailsAt k c := by
  refine ⟨p,b,hp,hs,hc,shifted_gap b,fun j => ?_⟩
  let m := ∑ i, p i * shifted b i j
  have hid (i : Fin k) :
      p i * (shifted b i j - v j)^2 =
      p i * (shifted b i j - m)^2 + p i * shifted b i j * (2*(m-v j)) +
        p i * (v j ^ 2 - m ^ 2) := by ring
  have ht := h j
  simp_rw [hid, sum_add_distrib] at ht
  rw [← sum_mul, ← sum_mul, hs] at ht
  change (∑ i, p i * (shifted b i j - m)^2) + 1/1000000000 ≤ _
  change (∑ i, p i * (shifted b i j - m)^2) + m * _ + 1 * _ + _ ≤ _ at ht
  linarith only [ht, sq_nonneg (m-v j)]

theorem no_fixed_cutoff_three (hc : 0 ≤ c) : FailsAt 3 c := by
  by_cases hl : c < 1/3-1/1000
  · refine center_test ![c,1-c,0] ![0,0,0] ![1/3,2/3,0] ?_ ?_ (Or.inr rfl) ?_
    · intro i; fin_cases i <;> norm_num <;> linarith
    · simp [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [shifted, Fin.sum_univ_succ, target] <;> linarith
  by_cases hu : c ≤ 1/3+1/1000
  · refine center_test ![c,17/24-c,7/24] ![-107/4032,-193/4536,0]
      ![311/1008,353/1008,269/1008] ?_ ?_ (Or.inr rfl) ?_
    · intro i; fin_cases i <;> norm_num <;> linarith
    · norm_num [Fin.sum_univ_succ]; ring
    · intro j
      fin_cases j <;> norm_num [shifted, Fin.sum_univ_succ, target] <;> linarith
  · refine center_test ![1003/3000,1997/6000,1997/6000] ![-3/4012,0,0]
      ![4009/12000,3991/12000,3991/12000] ?_ ?_ (Or.inl ?_) ?_
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · intro i; fin_cases i <;> norm_num <;> linarith
    · intro j; fin_cases j <;> norm_num [shifted, Fin.sum_univ_succ, target]

theorem no_fixed_cutoff_four (hc : 0 ≤ c) : FailsAt 4 c := by
  by_cases hl : c < 1/4-1/1000
  · refine center_test ![c,1-c,0,0] ![0,0,0,0] ![1/4,3/4,0,0] ?_ ?_ (Or.inr rfl) ?_
    · intro i; fin_cases i <;> norm_num <;> linarith
    · simp [Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [shifted, Fin.sum_univ_succ, target] <;> linarith
  by_cases hu : c ≤ 1/4+1/1000
  · refine center_test ![c,7/12-c,5/24,5/24] ![-17/320,-133/1280,0,0]
      ![97/480,137/480,77/480,77/480] ?_ ?_ (Or.inr rfl) ?_
    · intro i; fin_cases i <;> norm_num <;> linarith
    · norm_num [Fin.sum_univ_succ]; ring
    · intro j
      fin_cases j <;> norm_num [shifted, Fin.sum_univ_succ, target] <;> linarith
  · refine center_test ![251/1000,749/3000,749/3000,749/3000] ![-1/753,0,0,0]
      ![94/375,187/750,187/750,187/750] ?_ ?_ (Or.inl ?_) ?_
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · intro i; fin_cases i <;> norm_num <;> linarith
    · intro j; fin_cases j <;> norm_num [shifted, Fin.sum_univ_succ, target]

end RateChecks
