module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# Capped probability masses and binary partitions

The lower bound on the Chernoff cost follows by checking just one
singleton and one pair after merging small masses. The final assignments
are subsets of the original labels.
-/

@[expose] public section
namespace RateChecks

open Finset

variable {I : Type} [DecidableEq I] {a : ℝ} {p : I → ℝ} {S : Finset I}

private lemma lift_subset {i j : I} (hj : j ∈ S)
    (p : I → ℝ) {U : Finset I} (hu : U ⊆ S.erase j) :
    ∃ V ⊆ S, ∑ k ∈ V, p k = ∑ k ∈ U, (p k + if k = i then p j else 0) := by
  have hsub := hu.trans (erase_subset j S)
  rw [sum_add_distrib, sum_ite_eq']
  by_cases hi : i ∈ U
  · have hn : j ∉ U := fun h => notMem_erase j S (hu h)
    refine ⟨insert j U, insert_subset hj hsub, ?_⟩
    rw [sum_insert hn, ite_eq_left hi, add_comm]
  · exact ⟨U, hsub, by simp [hi]⟩

theorem two_intervals (ha : 0 < a) (ha1 : a ≤ 1/2)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ a) (hs : ∑ i ∈ S, p i = 1) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ S.card ∧ 1 ≤ (m:ℝ)*a ∧ (m:ℝ)*a < 2 ∧
      (∃ U ⊆ S, 1/(m:ℝ) ≤ ∑ i ∈ U, p i ∧ ∑ i ∈ U, p i ≤ a) ∧
      (∃ V ⊆ S, a < ∑ i ∈ V, p i ∧ ∑ i ∈ V, p i ≤ 2/(m:ℝ)) := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    by_cases h : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ p i+p j ≤ a
    · obtain ⟨i,hi,j,hj,hij,hle⟩ := h
      let q := fun k => p k + if k = i then p j else 0
      have hq (k) (hk : k ∈ S.erase j) : 0 ≤ q k ∧ q k ≤ a := by
        unfold q
        split
        next hki =>
          subst k
          exact ⟨add_nonneg (hp i hi).1 (hp j hj).1, hle⟩
        next => simpa using hp k (mem_erase.mp hk).2
      have ht : ∑ k ∈ S.erase j, q k = 1 := by
        unfold q
        rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_erase.mpr ⟨hij,hi⟩),
          sum_erase_eq_sub hj, hs, sub_add_cancel]
      obtain ⟨m,hm,hmS,hm1,hm2,⟨U,hu,hu₁,hu₂⟩,⟨V,hv,hv₁,hv₂⟩⟩ :=
        ih _ (erase_ssubset hj) hq ht
      obtain ⟨A,hA,eA⟩ := lift_subset (i := i) hj p hu
      obtain ⟨B,hB,eB⟩ := lift_subset (i := i) hj p hv
      change ∑ k ∈ A, p k = ∑ k ∈ U, q k at eA
      change ∑ k ∈ B, p k = ∑ k ∈ V, q k at eB
      rw [← eA] at hu₁ hu₂
      rw [← eB] at hv₁ hv₂
      exact ⟨m,hm,hmS.trans (card_le_card (erase_subset _ _)),hm1,hm2,
        ⟨A,hA,hu₁,hu₂⟩,⟨B,hB,hv₁,hv₂⟩⟩
    have lower := sum_le_card_nsmul S p a (fun i hi => (hp i hi).2)
    rw [hs, nsmul_eq_mul] at lower
    have hsize : 2 ≤ (S.card:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    have hnat : 2 ≤ S.card := by exact_mod_cast hsize
    have hpos : 0 < (S.card:ℝ) := by linarith
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx,hmax⟩ := exists_max_image S p hne
    have hu := sum_le_card_nsmul S p (p x) hmax
    rw [hs, nsmul_eq_mul] at hu
    obtain ⟨i,hi,hmin⟩ := exists_min_image S p hne
    have hcard := card_erase_of_mem hi
    have hne' : (S.erase i).Nonempty := card_pos.mp (by omega)
    obtain ⟨j,hj,hmin'⟩ := exists_min_image (S.erase i) p hne'
    obtain ⟨hji,hjs⟩ := mem_erase.mp hj
    have hlt : a < p i+p j :=
      lt_of_not_ge fun hh => h ⟨i,hi,j,hjs,Ne.symm hji,hh⟩
    have hz := sum_le_sum (s := S.erase i) (f := fun _ => p j) (g := p) hmin'
    rw [sum_const, nsmul_eq_mul, hcard, Nat.cast_sub (by omega), Nat.cast_one,
      sum_erase_eq_sub hi, hs] at hz
    have hle : (p i+p j) * (S.card:ℝ) ≤ 2 := by
      linarith only [hz, mul_nonneg (sub_nonneg.mpr hsize) (sub_nonneg.mpr (hmin j hjs))]
    refine ⟨S.card,hnat,le_rfl,lower,?_,⟨{x},singleton_subset_iff.mpr hx,?_⟩,
      ⟨{i,j},insert_subset hi (singleton_subset_iff.mpr hjs),?_⟩⟩
    · linarith only [hle, mul_lt_mul_of_pos_right hlt hpos]
    · rw [sum_singleton]
      exact ⟨(div_le_iff₀ hpos).mpr (by linarith only [hu]), (hp x hx).2⟩
    · rw [sum_pair (Ne.symm hji)]
      exact ⟨hlt,(le_div_iff₀ hpos).mpr hle⟩

theorem binary_assignment (ha : 0 < a) (ha1 : a ≤ 1/2)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ a) (hs : ∑ i ∈ S, p i = 1)
    (c : ℝ → ℝ) (hl : MonotoneOn c (Set.Icc 0 a)) (hr : AntitoneOn c (Set.Icc a 1)) :
    ∃ (m : ℕ) (U : Finset I), U ⊆ S ∧ 2 ≤ m ∧ m ≤ S.card ∧
      1 ≤ (m:ℝ)*a ∧ (m:ℝ)*a < 2 ∧
      max (c (1/m)) (c (2/m)) ≤ c (∑ i ∈ U, p i) := by
  obtain ⟨m,hm,hmS,h1,h2,⟨U,hu,hu₁,hu₂⟩,⟨V,hv,hv₁,hv₂⟩⟩ :=
    two_intervals ha ha1 hp hs
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have ht : 2/(m:ℝ) ≤ 1 := (div_le_iff₀ hm0).mpr (by linarith)
  have hz : 0 ≤ 1/(m:ℝ) := by positivity
  rcases le_total (c (1/m)) (c (2/m)) with hx | hx
  · exact ⟨m,V,hv,hm,hmS,h1,h2,(max_eq_right hx).le.trans
      (hr ⟨hv₁.le,hv₂.trans ht⟩ ⟨hv₁.le.trans hv₂,ht⟩ hv₂)⟩
  · exact ⟨m,U,hu,hm,hmS,h1,h2,(max_eq_left hx).le.trans
      (hl ⟨hz,hu₁.trans hu₂⟩ ⟨hz.trans hu₁,hu₂⟩ hu₁)⟩

end RateChecks
