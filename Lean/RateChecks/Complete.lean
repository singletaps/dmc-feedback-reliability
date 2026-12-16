module

public import RateChecks.ReferenceSmall
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Reference-level variance theorem on an arbitrary finite label set -/

@[expose] public section
namespace RateChecks

open Finset

variable {I : Type} [Fintype I] {p : I → ℝ} {M : I → I → ℝ}

private lemma ordered_case {k : ℕ} [NeZero k]
    (hk : Fintype.card I = k)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) (hg : Gap M)
    (hb : ∀ i, 1 ≤ M i i) (hs : ∀ i, ∑ j, M i j ≤ 1)
    (hu : ∀ i, p i ≤ 2*target k)
    (solve : ∀ {q : Fin k → ℝ} {N : Fin k → Fin k → ℝ}, Gap N →
      (∀ i, 1 ≤ N i i) → (∀ i, ∑ j, N i j ≤ 1) →
      (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 → Antitone q → q 0 ≤ 2*target k →
        ∃ j, target k ≤ column q N j) :
    ∃ j, target k ≤ column p M j := by
  let f := (Fintype.equivFinOfCardEq hk).symm
  let e := (Tuple.sortDesc (p ∘ f)).trans f
  have ho : Antitone (p ∘ e) := Tuple.antitone_sortDesc (p ∘ f)
  have hrow (i) : ∑ j, M (e i) (e j) ≤ 1 :=
    (e.sum_comp (M (e i))).le.trans (hs (e i))
  have hgap : Gap (fun i j => M (e i) (e j)) :=
    fun i j hij => hg _ _ (e.injective.ne hij)
  have hsum : ∑ i, (p ∘ e) i = 1 := (e.sum_comp p).trans h
  obtain ⟨j,hj⟩ := solve hgap (fun i => hb (e i)) hrow
    (fun i => hp (e i)) hsum ho (hu (e 0))
  refine ⟨e j,hj.trans_eq ?_⟩
  unfold column
  simp only
  rw [e.sum_comp (fun i => p i * M i (e j))]
  exact e.sum_comp (fun i => p i * (M i (e j) - ∑ a, p a * M a (e j))^2)

theorem variance_with_reference (hK : 2 ≤ Fintype.card I)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) (hg : Gap M)
    (hb : ∀ i, 1 ≤ M i i) (hs : ∀ i, ∑ j, M i j ≤ 1)
    (hw : (∀ i, p i ≤ 2 * target (Fintype.card I)) ∨
      ∃ i, p i = 2 * target (Fintype.card I)) :
    ∃ j, target (Fintype.card I) ≤ column p M j := by
  classical
  by_cases h5 : 5 ≤ Fintype.card I
  · exact variance_lower h5 hp h hg hw
  by_cases hu : ∀ i, p i ≤ 2 * target (Fintype.card I)
  · have hcases : Fintype.card I = 2 ∨ Fintype.card I = 3 ∨ Fintype.card I = 4 := by
      omega
    rcases hcases with hk | hk | hk
    · rw [hk] at hu ⊢
      apply ordered_case hk hp h hg hb hs hu
      intro q N hgap _ _ hq hsum ho ht
      norm_num [target, Fin.sum_univ_succ] at ht hsum
      rw [show target 2 = 1/4 by norm_num [target]]
      have hle : q 1 ≤ q 0 := ho (by decide)
      exact two_columns (v := 1/4) hq hgap (show (0 : Fin 2) ≠ 1 by decide)
        (by norm_num) (by linarith) (by linarith)
    · rw [hk] at hu ⊢
      apply ordered_case hk hp h hg hb hs hu
      intro q N hgap hb' hs' hq hsum ho ht
      norm_num [target] at ht ⊢
      exact reference_three hgap hb' hs' hq hsum ho ht
    · rw [hk] at hu ⊢
      apply ordered_case hk hp h hg hb hs hu
      intro q N hgap hb' hs' hq hsum ho ht
      norm_num [target] at ht ⊢
      exact reference_four hgap hb' hs' hq hsum ho ht
  obtain ⟨i,hi⟩ := hw.resolve_left hu
  push Not at hu
  obtain ⟨j,hj⟩ := hu
  have hne : i ≠ j := fun he => hj.ne (hi.symm.trans (congrArg p he))
  have hpos : 0 ≤ target (Fintype.card I) := by
    have hKr : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hK
    exact div_nonneg (by linarith) (sq_nonneg _)
  exact two_columns hp hg hne hpos hi.ge hj.le

end RateChecks
