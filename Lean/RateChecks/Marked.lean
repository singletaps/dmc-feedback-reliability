module

public import RateChecks.Records

/-!
# Marked actions and finite extensions

The scalar estimates for power means and logarithms are supplied
separately by the channel argument.
-/

@[expose] public section
namespace RateChecks

open Finset

variable {I : Type} {p : I → ℝ} {S : Finset I}
variable {α b L m A B D r : ℝ}

/-- A mass above the threshold can only occur on strictly fewer than K labels. -/
theorem heavy_slots (K : ℕ) (ha : 0 < α) (hk : 1 ≤ K*α)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hs : ∑ i ∈ S, p i = 1) :
    (S.filter fun i => α < p i).card + 1 ≤ K := by
  classical
  let H := S.filter (fun i => α < p i)
  have hu : ∑ i ∈ H, p i ≤ 1 := by
    rw [← hs]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i hi _ => hp i hi)
  have hl : (H.card : ℝ)*α < 1 := by
    by_cases h : H.Nonempty
    · have hc := sum_lt_sum_of_nonempty h
        (f := fun _ => α) (g := p) (fun i hi => (mem_filter.mp hi).2)
      rw [sum_const, nsmul_eq_mul] at hc
      exact hc.trans_le hu
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  have hc : (H.card : ℝ) < K :=
    lt_of_mul_lt_mul_right (hl.trans_le hk) ha.le
  have hc' : H.card < K := by exact_mod_cast hc
  exact hc'

/-- The first whole-label crossing of a mass threshold overshoots by at most b. -/
theorem marked_crossing [DecidableEq I] (hr : 0 < r) (hp : ∀ i ∈ S, p i ≤ b)
    (hs : r ≤ ∑ i ∈ S, p i) :
    ∃ T ⊆ S, r ≤ ∑ i ∈ T, p i ∧ ∑ i ∈ T, p i ≤ r+b := by
  classical
  let U := S.powerset.filter fun T => r ≤ ∑ i ∈ T, p i
  have hu : S ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image U (fun T => T.card) ⟨_,hu⟩
  obtain ⟨he,ht'⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp he
  have ht0 : T.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at ht'
    linarith
  obtain ⟨i,hi⟩ := ht0
  refine ⟨T,sub,ht',?_⟩
  have hsmall : ∑ j ∈ T.erase i, p j < r := by
    by_contra! hl
    have hh : T.erase i ∈ U :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i T).trans sub),hl⟩
    exact (Nat.not_le.mpr (card_erase_lt_of_mem hi)) (hmin _ hh)
  rw [sum_erase_eq_sub hi] at hsmall
  linarith only [hsmall,hp i (sub hi)]

theorem total_boundary_loss {d : ℕ} (hS : S.card ≤ d) (hL : 0 ≤ L)
    (hw : ∀ i ∈ S, p i ≤ m) :
    ∑ i ∈ S, L*max (p i-α) 0 ≤ (d:ℝ)*L*max (m-α) 0 := by
  have ht : (S.card : ℝ) ≤ d := by exact_mod_cast hS
  calc
    _ ≤ ∑ _i ∈ S, L*max (m-α) 0 := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ hL
      exact max_le_max (sub_le_sub_right (hw i hi) _) le_rfl
    _ = S.card*(L*max (m-α) 0) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc (d:ℝ)]
      exact mul_le_mul_of_nonneg_right ht (by positivity)

/-- Not using the optional discount and using it on the largest unmarked
weight give exactly the hinge loss. -/
theorem discount_identity (hc : 0 ≤ L) :
    min A (A + L*α - L*m) = A-L*max (m-α) 0 := by
  rcases le_total m α with h | h
  · rw [max_eq_right (by linarith : m-α ≤ 0),min_eq_left]
    · ring
    · linarith only [mul_le_mul_of_nonneg_left h hc]
  · rw [max_eq_left (by linarith : 0 ≤ m-α),min_eq_right]
    · ring
    · linarith only [mul_le_mul_of_nonneg_left h hc]

/-- Upper bound after replacing some old inputs by new rows. -/
theorem extension_grid (h : r ≤ m) (hd : A ≤ B) (hu : (1-r)*B+r*A ≤ D) :
    (1-m)*B+m*A ≤ D := by
  linarith only [hu,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hd)]

theorem all_inputs_interval {d z β : ℝ} (hd : 1 < d)
    (hz : d*z ≤ 1+(d-1)*β) (hs : (d-1)^2*β < 1) :
    (d-1)*z < 1 := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ d by linarith)
  linarith only [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hd.le),hs]

end RateChecks
