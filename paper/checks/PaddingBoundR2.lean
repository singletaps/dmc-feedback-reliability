import FeedbackDMC.TrackB.CoupledProcess

/-!
An independent client for the early-stop estimate in Section 14 of Paper 1.
The tail here is the sum of conditional likelihoods after deleting one
maximizer. There is no division by the number of messages.
-/

set_option autoImplicit false

open FeedbackDMC FeedbackDMC.TrackB
namespace Paper1R2

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- Any positive unnormalized maximum-likelihood tail contains a positive
path and therefore has mass at least the nth power of the smallest
positive transition probability. This needs no support assumption. -/
theorem positive_tail_floor (W : DMC X Y) {n M : ℕ}
    (enc : FeedbackEncoder X Y n M) (y : Fin n → Y)
    (hpos : 0 < mlTail W enc y) :
    W.minPos ^ n ≤ mlTail W enc y := by
  classical
  let w : Fin M → ℝ := fun i => pathProb W enc i y
  change 0 < tailMass w at hpos
  change W.minPos ^ n ≤ tailMass w
  have hM : 0 < M := by
    by_contra h
    simp [tailMass, h] at hpos
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ w hne
  have htail := tailMass_eq_sum_erase_sup hM w
    (m0 := i) (fun k => hi k (Finset.mem_univ k))
  rw [htail] at hpos ⊢
  have hnn : ∀ k, 0 ≤ w k := fun k => pathProb_nonneg W enc k y
  have hmember : ∃ k ∈ Finset.univ.erase i, 0 < w k := by
    by_contra! hz
    exact (ne_of_gt hpos) (Finset.sum_eq_zero
      (fun k hk => le_antisymm (hz k hk) (hnn k)))
  obtain ⟨k, hk, hpositive⟩ := hmember
  have hfloor : W.minPos ^ n ≤ w k :=
    prefixProb_pos_ge_minPos_pow W enc k n le_rfl y hpositive
  exact hfloor.trans (Finset.single_le_sum (fun l _ => hnn l) hk)

/-- The absolute log bound applies also after an early stop and padding. -/
theorem positive_tail_log (W : DMC X Y) {n M : ℕ} (hn : 0 < n)
    (enc : FeedbackEncoder X Y n M) (y : Fin n → Y)
    (hpos : 0 < mlTail W enc y) :
    -W.L ≤ Real.log (mlTail W enc y) / (n : ℝ) := by
  have hlog := Real.log_le_log (pow_pos W.minPos_pos n)
    (positive_tail_floor W enc y hpos)
  rw [Real.log_pow] at hlog
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd := div_le_div_of_nonneg_right hlog hnR.le
  rw [mul_div_cancel_left₀ _ hnR.ne'] at hd
  simpa only [DMC.L, neg_neg] using hd

/-- The R1 coupling has positive final tail on every trajectory, including
both the early and the normal branch. Thus no optimality of the real
encoder and no probability-one qualification are needed. -/
theorem coupled_tail_log [DecidableEq X] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    -ctx.W.L ≤
      Real.log (mlTail ctx.W ctx.enc (realOutSeq ctx ω)) / (ctx.n : ℝ) :=
  positive_tail_log ctx.W ctx.hLN.hn ctx.enc (realOutSeq ctx ω)
    (finalState_mlTail_pos ctx ω)

#print axioms Paper1R2.positive_tail_floor
#print axioms Paper1R2.positive_tail_log
#print axioms Paper1R2.coupled_tail_log

end Paper1R2

