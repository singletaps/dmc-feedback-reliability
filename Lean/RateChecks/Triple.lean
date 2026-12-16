module

public import RateChecks.Partition

/-!
# Three input assignments

For 4/9 ≤ a ≤ 1/2, a distribution with at most one exceptional atom
of weight up to 1-a can be packed into three bins of capacities
a, 1-a and 1/3. No label is split.
-/

@[expose] public section
namespace RateChecks

open Finset

variable {I : Type} [DecidableEq I] {p : I → ℝ} {S : Finset I} {a : ℝ}

lemma third_half (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ (∑ j ∈ S, p j)/2)
    (hs : 0 < ∑ j ∈ S, p j) :
    ∃ U ⊆ S, (∑ j ∈ S, p j)/3 ≤ ∑ i ∈ U, p i ∧
      ∑ i ∈ U, p i ≤ (∑ j ∈ S, p j)/2 := by
  let r := ∑ j ∈ S, p j
  have hr : 0 < r := hs
  have hq (i) (hi : i ∈ S) : 0 ≤ p i / r ∧ p i / r ≤ 1/2 :=
    ⟨div_nonneg (hp i hi).1 hr.le, (div_le_iff₀ hr).mpr (by unfold r; linarith [(hp i hi).2])⟩
  have ht : ∑ i ∈ S, p i / r = 1 := by
    rw [← sum_div]
    exact div_self hr.ne'
  obtain ⟨m,hm2,_,_,hm,⟨U,hu,hl,hb⟩,_⟩ :=
    two_intervals (by norm_num : (0:ℝ) < 1/2) le_rfl hq ht
  have h3' : (m:ℝ) < 4 := by linarith
  have h4 : m < 4 := by exact_mod_cast h3'
  have h3 : (m:ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
  have h2 : 2 ≤ (m:ℝ) := by exact_mod_cast hm2
  rw [← sum_div] at hl hb
  have hx : (1:ℝ)/3 ≤ 1/m := one_div_le_one_div_of_le (by linarith) h3
  refine ⟨U,hu,?_,?_⟩
  · change r/3 ≤ _
    linarith only [(le_div_iff₀ hr).mp (hx.trans hl)]
  · change _ ≤ r/2
    linarith only [(div_le_iff₀ hr).mp hb]

private lemma pack_two (ha : 4/9 ≤ a) (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ a)
    (hs : 0 < ∑ j ∈ S, p j) (ht : ∑ j ∈ S, p j ≤ 2/3) :
    ∃ V ⊆ S, ∑ i ∈ S \ V, p i ≤ a ∧ ∑ i ∈ V, p i ≤ 1/3 := by
  by_cases h : ∃ i ∈ S, (∑ j ∈ S, p j)/2 < p i
  · obtain ⟨i,hi,hb⟩ := h
    have he : {i} ⊆ S := singleton_subset_iff.mpr hi
    refine ⟨S \ {i},sdiff_subset,?_,?_⟩
    · rw [Finset.sdiff_sdiff_eq_self he, sum_singleton]
      exact (hp i hi).2
    · rw [sum_sdiff_eq_sub he, sum_singleton]
      linarith
  push Not at h
  obtain ⟨U,hu,hl,hb⟩ := third_half (fun i hi => ⟨(hp i hi).1, h i hi⟩) hs
  exact ⟨U,hu,by rw [sum_sdiff_eq_sub hu]; linarith,by linarith⟩

theorem ternary_assignment (ha : 4/9 ≤ a) (hu : a ≤ 1/2)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1-a) (hs : ∑ i ∈ S, p i = 1)
    (he : ∀ i ∈ S, a < p i → ∀ j ∈ S, j ≠ i → p j ≤ a) :
    ∃ U ⊆ S, ∃ V ⊆ S \ U, ∑ i ∈ (S \ U) \ V, p i ≤ a ∧
      ∑ i ∈ U, p i ≤ 1-a ∧ ∑ i ∈ V, p i ≤ 1/3 := by
  have hq : ∃ U ⊆ S, 1/3 ≤ ∑ i ∈ U, p i ∧ ∑ i ∈ U, p i ≤ 1-a ∧
      ∀ i ∈ S \ U, p i ≤ a := by
    by_cases h : ∃ i ∈ S, a < p i
    · obtain ⟨i,hi,hb⟩ := h
      refine ⟨{i},singleton_subset_iff.mpr hi,?_,?_,?_⟩
      · rw [sum_singleton]; linarith
      · rw [sum_singleton]; exact (hp i hi).2
      · intro j hj
        obtain ⟨hj',hne⟩ := mem_sdiff.mp hj
        exact he i hi hb j hj' (by simpa using hne)
    push Not at h
    obtain ⟨U,hU,hl,hb⟩ := third_half (p := p) (S := S)
      (fun i hi => ⟨(hp i hi).1,by linarith [h i hi]⟩) (by linarith)
    exact ⟨U,hU,by linarith,by linarith,fun i hi => h i (mem_sdiff.mp hi).1⟩
  obtain ⟨U,hU,hl,hb,hc⟩ := hq
  have ht := sum_sdiff_eq_sub (f := p) hU
  obtain ⟨V,hV,h₁,h₂⟩ := pack_two ha (p := p) (S := S \ U)
    (fun i hi => ⟨(hp i (mem_sdiff.mp hi).1).1,hc i hi⟩) (by linarith) (by linarith)
  exact ⟨U,hU,V,hV,h₁,hb,h₂⟩

end RateChecks
