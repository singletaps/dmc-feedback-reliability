module

public import RateChecks.Band

/-! # A weight band valid at arbitrary order -/

@[expose] public section
namespace RateChecks

open Finset

variable {I : Type} [DecidableEq I] {w : I → ℝ} {S : Finset I}
variable {m : ℕ} {p a y : ℝ}

lemma residual_band (hm : 4 ≤ (m:ℝ)) (hy : 0 < y) (ha : 0 < a)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 2*y)
    (hl : ((m:ℝ)-1)*a ≤ ∑ i ∈ S, w i) (hu : ∑ i ∈ S, w i ≤ (m:ℝ)*y) :
    ∃ U ⊆ S, a ≤ ∑ i ∈ U, w i ∧ ∑ i ∈ U, w i ≤ 2*y := by
  let r := ∑ i ∈ S, w i
  have hr : 0 < r := lt_of_lt_of_le (mul_pos (by linarith) ha) hl
  by_cases h : r ≤ 4*y
  · by_cases hbig : ∃ i ∈ S, r/2 < w i
    · obtain ⟨i,hi,hb⟩ := hbig
      refine ⟨{i},singleton_subset_iff.mpr hi,?_⟩
      rw [sum_singleton]
      refine ⟨?_,(hw i hi).2⟩
      unfold r at hb
      nlinarith
    push Not at hbig
    obtain ⟨U,hU,h₁,h₂⟩ := third_half (p := w) (S := S)
      (fun i hi => ⟨(hw i hi).1,hbig i hi⟩) hr
    unfold r at h
    exact ⟨U,hU,by nlinarith,by linarith⟩
  have hc : 0 < 2*y/r := by positivity
  have hc' : 2*y/r ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith)
  have hw' (i) (hi : i ∈ S) : 0 ≤ w i/r ∧ w i/r ≤ 2*y/r :=
    ⟨div_nonneg (hw i hi).1 hr.le, div_le_div_of_nonneg_right (hw i hi).2 hr.le⟩
  have hsum : ∑ i ∈ S, w i/r = 1 := by
    rw [← sum_div]
    exact div_self hr.ne'
  obtain ⟨j,hj,_,_,hlt,⟨U,hU,hlo,hhi⟩,_⟩ := two_intervals hc hc' hw' hsum
  rw [← mul_div_assoc, div_lt_iff₀ hr] at hlt
  have hjm : (j:ℝ) < (m:ℝ) := by
    apply lt_of_mul_lt_mul_right _ hy.le
    unfold r at hlt
    linarith only [hlt,hu]
  have hjm' : j < m := by exact_mod_cast hjm
  have hcast : (j:ℝ)+1 ≤ m := by exact_mod_cast hjm'
  have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  rw [← sum_div] at hlo hhi
  have hr' : (j:ℝ)*a ≤ r := by
    unfold r
    linarith only [hl,mul_le_mul_of_nonneg_right hcast ha.le]
  have ht := (div_le_div_iff₀ hj' hr).mp hlo
  refine ⟨U,hU,?_,(div_le_div_iff_of_pos_right hr).mp hhi⟩
  exact le_of_mul_le_mul_left (by linarith only [hr',ht]) hj'


theorem many_band_assignment (hm : 4 ≤ (m:ℝ))
    (hy : ((m:ℝ)+1)*y = 1) (hy' : 0 < y)
    (hp : y ≤ p) (ha : 0 < a) (ha' : ((m:ℝ)-1)*a ≤ 1-p)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 2*y) (hs : ∑ i ∈ S, w i = 1)
    (hc : (∀ i ∈ S, w i ≤ p) ∨ ∃ j ∈ S, w j = p) :
    ∃ U ⊆ S, a ≤ ∑ i ∈ U, w i ∧ ∑ i ∈ U, w i ≤ 2*y := by
  by_cases h : ∃ j ∈ S, y ≤ w j ∧ w j ≤ p
  · obtain ⟨j,hj,hl,hu⟩ := h
    have hsub := erase_subset j S
    have he := sum_erase_eq_sub (f := w) hj
    rw [hs] at he
    obtain ⟨U,hU,h₁,h₂⟩ := residual_band hm hy' ha (S := S.erase j) (w := w)
      (fun i hi => hw i (hsub hi)) (by linarith) (by linarith)
    exact ⟨U,hU.trans hsub,h₁,h₂⟩
  have ht (i) (hi : i ∈ S) : w i ≤ y := by
    rcases hc with hc | ⟨j,hj,hv⟩
    · exact le_of_not_ge fun hg => h ⟨i,hi,hg,hc i hi⟩
    · exact False.elim (h ⟨j,hj,hp.trans hv.ge,hv.le⟩)
  have hy5 : y ≤ 1/5 := by linarith only [hy,mul_le_mul_of_nonneg_right hm hy'.le]
  have hb : 3*a ≤ 4*y := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)-1 by linarith)
    linarith only [hy,hp,ha',mul_le_mul_of_nonneg_right hm hy'.le]
  exact tiny_band ha hb hy5 (fun i hi => ⟨(hw i hi).1,ht i hi⟩) hs

end RateChecks
