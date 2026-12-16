module

public import RateChecks.Reference
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Small populations when a reference level is given

Labels are arranged in order of decreasing mass. The certificate
changes at the two breakpoints for the least mass in dimension four.
-/

@[expose] public section
namespace RateChecks

open Finset

set_option maxHeartbeats 1600000

private lemma ref_three {p : Fin 3 → ℝ} {M : Fin 3 → Fin 3 → ℝ}
    (hg : Gap M) (hb : ∀ i, 1 ≤ M i i) (hs : ∀ i, ∑ j, M i j ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (ho : Antitone p) (ht : p 0 ≤ 4/9)
    (hl : 0 ≤ p 2) (hu : p 2 ≤ 1/3) :
    ∃ j, 2/9 ≤ column p M j := by
  have hsum := h
  simp [Fin.sum_univ_succ] at hsum
  have g0 : 0 ≤ p 0 - p 1 := sub_nonneg.mpr (ho (by decide))
  have g1 : 0 ≤ p 1 - p 2 := sub_nonneg.mpr (ho (by decide))
  have g2 := sub_nonneg.mpr hl
  have g3 := sub_nonneg.mpr hu
  have g4 := sub_nonneg.mpr ht
  refine reference_variance (w := ![11,9,0]) (c := ![1,1,1])
    hg hb hs hp h ?_ ⟨0, by norm_num⟩ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num at hij <;> norm_num [Fin.sum_univ_succ] <;> linarith
  · norm_num [Fin.sum_univ_succ]
    have h0 : p 0 = 1 - p 1 - p 2 := by linarith
    rw [h0] at g0 g4 ⊢
    linarith only [mul_nonneg g0 g1,
      mul_nonneg g0 g4,
      mul_nonneg g1 g2,
      g1,
      g3]

private lemma ref_low {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hg : Gap M) (hb : ∀ i, 1 ≤ M i i) (hs : ∀ i, ∑ j, M i j ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (ho : Antitone p) (ht : p 0 ≤ 3/8)
    (hl : 0 ≤ p 3) (hu : p 3 ≤ 1/12) :
    ∃ j, 3/16 ≤ column p M j := by
  have hsum := h
  simp [Fin.sum_univ_succ] at hsum
  have g0 : 0 ≤ p 0 - p 1 := sub_nonneg.mpr (ho (by decide))
  have g1 : 0 ≤ p 1 - p 2 := sub_nonneg.mpr (ho (by decide))
  have g2 : 0 ≤ p 2 - p 3 := sub_nonneg.mpr (ho (by decide))
  have g3 := sub_nonneg.mpr hl
  have g4 := sub_nonneg.mpr hu
  have g5 := sub_nonneg.mpr ht
  refine reference_variance (w := ![5,5,5,2]) (c := ![1,1,1,1])
    hg hb hs hp h ?_ ⟨0, by norm_num⟩ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num at hij <;> norm_num [Fin.sum_univ_succ] <;> linarith
  · norm_num [Fin.sum_univ_succ]
    have h0 : p 0 = 1 - p 1 - p 2 - p 3 := by linarith
    rw [h0] at g0 g5 ⊢
    linarith only [mul_nonneg g0 g1,
      mul_nonneg g0 g2,
      mul_nonneg g0 g5,
      g0,
      mul_nonneg g1 g2,
      mul_nonneg g1 g4,
      mul_nonneg g1 g5,
      mul_nonneg g3 g4,
      g4,
      g5]

private lemma ref_mid {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hg : Gap M) (hb : ∀ i, 1 ≤ M i i) (hs : ∀ i, ∑ j, M i j ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (ho : Antitone p) (ht : p 0 ≤ 3/8)
    (hl : 1/12 ≤ p 3) (hu : p 3 ≤ 1/8) :
    ∃ j, 3/16 ≤ column p M j := by
  have hsum := h
  simp [Fin.sum_univ_succ] at hsum
  have g0 : 0 ≤ p 0 - p 1 := sub_nonneg.mpr (ho (by decide))
  have g1 : 0 ≤ p 1 - p 2 := sub_nonneg.mpr (ho (by decide))
  have g2 : 0 ≤ p 2 - p 3 := sub_nonneg.mpr (ho (by decide))
  have g3 := sub_nonneg.mpr hl
  have g4 := sub_nonneg.mpr hu
  have g5 := sub_nonneg.mpr ht
  refine reference_variance (w := ![23,14,14,10]) (c := ![9/10,19/20,1,7/5])
    hg hb hs hp h ?_ ⟨0, by norm_num⟩ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num at hij <;> norm_num [Fin.sum_univ_succ] <;> linarith
  · norm_num [Fin.sum_univ_succ]
    have h0 : p 0 = 1 - p 1 - p 2 - p 3 := by linarith
    rw [h0] at g0 g5 ⊢
    linarith only [mul_nonneg g0 g1,
      mul_nonneg g0 g2,
      mul_nonneg g0 g5,
      g0,
      mul_nonneg g1 g2,
      mul_nonneg g1 g3,
      mul_nonneg g1 g5,
      g2,
      mul_nonneg g3 g4,
      g4]

private lemma ref_high {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hg : Gap M) (hb : ∀ i, 1 ≤ M i i) (hs : ∀ i, ∑ j, M i j ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (ho : Antitone p) (ht : p 0 ≤ 3/8)
    (hl : 1/8 ≤ p 3) (hu : p 3 ≤ 1/4) :
    ∃ j, 3/16 ≤ column p M j := by
  have hsum := h
  simp [Fin.sum_univ_succ] at hsum
  have g0 : 0 ≤ p 0 - p 1 := sub_nonneg.mpr (ho (by decide))
  have g1 : 0 ≤ p 1 - p 2 := sub_nonneg.mpr (ho (by decide))
  have g2 : 0 ≤ p 2 - p 3 := sub_nonneg.mpr (ho (by decide))
  have g3 := sub_nonneg.mpr hl
  have g4 := sub_nonneg.mpr hu
  have g5 := sub_nonneg.mpr ht
  refine reference_variance (w := ![7,3,3,3]) (c := ![1,1,1,1])
    hg hb hs hp h ?_ ⟨0, by norm_num⟩ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num at hij <;> norm_num [Fin.sum_univ_succ] <;> linarith
  · norm_num [Fin.sum_univ_succ]
    have h0 : p 0 = 1 - p 1 - p 2 - p 3 := by linarith
    rw [h0] at g0 g5 ⊢
    linarith only [mul_nonneg g0 g2,
      mul_nonneg g0 g5,
      g0,
      mul_nonneg g1 g2,
      mul_nonneg g1 g3,
      mul_nonneg g1 g5,
      g2,
      mul_nonneg g3 g4]

theorem reference_three {p : Fin 3 → ℝ} {M : Fin 3 → Fin 3 → ℝ}
    (hg : Gap M) (hb : ∀ i, 1 ≤ M i i) (hs : ∀ i, ∑ j, M i j ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (ho : Antitone p) (ht : p 0 ≤ 4/9) :
    ∃ j, 2/9 ≤ column p M j := by
  have hu : p 2 ≤ 1/3 := by
    simp [Fin.sum_univ_succ] at h
    linarith [show p 2 ≤ p 0 from ho (by decide), show p 2 ≤ p 1 from ho (by decide)]
  exact ref_three hg hb hs hp h ho ht (hp 2) hu

theorem reference_four {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hg : Gap M) (hb : ∀ i, 1 ≤ M i i) (hs : ∀ i, ∑ j, M i j ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (ho : Antitone p) (ht : p 0 ≤ 3/8) :
    ∃ j, 3/16 ≤ column p M j := by
  rcases le_total (p 3) (1/12) with hl | hl
  · exact ref_low hg hb hs hp h ho ht (hp 3) hl
  rcases le_total (p 3) (1/8) with hu | hu
  · exact ref_mid hg hb hs hp h ho ht hl hu
  have hmax : p 3 ≤ 1/4 := by
    simp [Fin.sum_univ_succ] at h
    linarith [show p 3 ≤ p 0 from ho (by decide), show p 3 ≤ p 1 from ho (by decide),
      show p 3 ≤ p 2 from ho (by decide)]
  exact ref_high hg hb hs hp h ho ht hu hmax

end RateChecks
