module

public import RateChecks.Triple

/-!
# A subset in the useful interval

A single weight between 1/5 and p can be removed before using the
third-to-half lemma. If all the weights are small, use a maximal subset.
-/

@[expose] public section
namespace RateChecks

open Finset

variable {I : Type} [DecidableEq I] {w : I → ℝ} {S : Finset I} {p a : ℝ}

lemma tiny_band {y : ℝ} (ha : 0 < a) (hu : 3*a ≤ 4*y) (hy : y ≤ 1/5)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ y) (hs : ∑ i ∈ S, w i = 1) :
    ∃ U ⊆ S, a ≤ ∑ i ∈ U, w i ∧ ∑ i ∈ U, w i ≤ 2*y := by
  classical
  let T := S.powerset.filter fun U => ∑ i ∈ U, w i < a
  have ht : ∅ ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa using ha⟩
  obtain ⟨U,hU,hmax⟩ := exists_max_image T (fun U => U.card) ⟨_,ht⟩
  obtain ⟨he,hlt⟩ := mem_filter.mp hU
  have hsub := mem_powerset.mp he
  have hrest := sum_sdiff_eq_sub (f := w) hsub
  have hcard : 2 ≤ (S \ U).card := by
    have hsum := sum_le_card_nsmul (S \ U) w (1/5) fun i hi =>
      (hw i (mem_sdiff.mp hi).1).2.trans hy
    rw [nsmul_eq_mul] at hsum
    have : (2:ℝ) ≤ (S \ U).card := by linarith
    exact_mod_cast this
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (S \ U).card by omega)
  have hj' : 0 < ((S \ U).erase i).card := by
    rw [card_erase_of_mem hi]; omega
  obtain ⟨j,hj⟩ := card_pos.mp hj'
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  by_contra! h
  have large (k) (hk : k ∈ S \ U) : 2*y < w k + ∑ i ∈ U, w i := by
    obtain ⟨hkS,hku⟩ := mem_sdiff.mp hk
    have h₁ := insert_subset hkS hsub
    have h₂ : a ≤ ∑ i ∈ insert k U, w i := by
      by_contra! hsmall
      have heq := hmax (insert k U) (mem_filter.mpr ⟨mem_powerset.mpr h₁,hsmall⟩)
      rw [card_insert_of_notMem hku] at heq
      omega
    simpa [sum_insert hku] using h _ h₁ h₂
  have hiS := (mem_sdiff.mp hi).1
  have hjS := (mem_sdiff.mp hj).1
  have hpair := h {j,i} (insert_subset hjS (singleton_subset_iff.mpr hiS))
  rw [sum_pair hne] at hpair
  have hh := hpair (by linarith [large i hi, large j hj])
  linarith [(hw i hiS).2, (hw j hjS).2]

theorem band_assignment (hp : 1/5 ≤ p) (hq : p ≤ 1/3)
    (ha : 0 < a) (hu : 3*a ≤ 1-p)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1)
    (hc : (∀ i ∈ S, w i ≤ p) ∨
      ∃ j ∈ S, w j = p ∧ ∀ i ∈ S, i ≠ j → w i ≤ (1-p)/2) :
    ∃ U ⊆ S, a ≤ ∑ i ∈ U, w i ∧ ∑ i ∈ U, w i ≤ 2/5 := by
  have aux (j) (hj : j ∈ S) (hl : 1/5 ≤ w j) (hh : w j ≤ p)
      (ht : ∀ i ∈ S, i ≠ j → w i ≤ (1-w j)/2) :
      ∃ U ⊆ S, a ≤ ∑ i ∈ U, w i ∧ ∑ i ∈ U, w i ≤ 2/5 := by
    have he := sum_erase_eq_sub (f := w) hj
    rw [hs] at he
    obtain ⟨U,hU,h₁,h₂⟩ := third_half (S := S.erase j) (p := w)
      (fun i hi => ⟨hw i (mem_erase.mp hi).2,by
        rw [he]; exact ht i (mem_erase.mp hi).2 (mem_erase.mp hi).1⟩) (by linarith)
    exact ⟨U,hU.trans (erase_subset j S),by linarith,by linarith⟩
  rcases hc with hc | ⟨j,hj,hv,ht⟩
  · by_cases hbig : ∃ j ∈ S, 1/5 ≤ w j
    · obtain ⟨j,hj,hl⟩ := hbig
      exact aux j hj hl (hc j hj) fun i hi _ => by linarith [hc i hi,hc j hj]
    push Not at hbig
    rw [show (2:ℝ)/5 = 2*(1/5) by norm_num]
    exact tiny_band (y := 1/5) ha (by linarith) le_rfl (fun i hi => ⟨hw i hi,(hbig i hi).le⟩) hs
  · exact aux j hj (by linarith) hv.le (by rw [hv]; exact ht)

end RateChecks
