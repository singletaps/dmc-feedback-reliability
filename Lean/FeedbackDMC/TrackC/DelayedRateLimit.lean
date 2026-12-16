module

public import FeedbackDMC.TrackC.DelayStability
public import FeedbackDMC.TrackA.MainFormulaCT

/-!
# Zero-error rate sequences with delayed feedback

G19 DI §4, as collected in G20. For disjoint rows and sublinear delay, this closes
the rate-limit endpoint by optimizing over message counts below a moving cap.
At the threshold the count is free to vary. No exact-count endpoint claim is used.
-/

@[expose] public section
namespace FeedbackDMC.TrackC
open Filter Topology

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

lemma delayed_one_message (W : DMC X Y) (n ℓ : ℕ) : optDelayedMaxErr W n 1 ℓ = 0 := by
  obtain ⟨C,hC⟩ := optDelayedMaxErr_attained W n 1 ℓ (by decide)
  refine le_antisymm ?_ (optDelayedMaxErr_nonneg W n 1 ℓ (by decide))
  rw [← hC, delayedMaxErr, dite_eq_left (by decide : 0 < 1)]
  refine Finset.sup'_le _ _ fun m _ => ?_
  have h : ∀ y, C.dec y = m := fun _ => Subsingleton.elim _ _
  simp [delayedCondErr, h]

/-- For every rate up to and including R₀, a diverging sequence of counts of that
rate attains zero error with sublinear delay. Both optima vanish at every length. -/
theorem delayed_zero_error_rate_limit (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W)
    {R : ℝ} (hR : 0 ≤ R) (hle : R ≤ R0 W)
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n)
    (hsub : Tendsto (fun n : ℕ => (ℓ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ M : ℕ → ℕ, (∀ n, 1 ≤ M n) ∧ Tendsto M atTop atTop ∧
      Tendsto (fun n => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R) ∧
      ∀ n, optDelayedMaxErr W n (M n) (ℓ n) = 0 ∧ optDelayedAvgErr W n (M n) (ℓ n) = 0 := by
  classical
  let cap := fun n => TrackA.canonicalMsgCount n R
  let good := fun n => (Finset.range (cap n + 1)).filter
    (fun m => 0 < m ∧ optDelayedMaxErr W n m (ℓ n) = 0)
  have mem (n m : ℕ) : m ∈ good n ↔
      m ≤ cap n ∧ 0 < m ∧ optDelayedMaxErr W n m (ℓ n) = 0 := by
    simp [good]
  have ne (n : ℕ) : (good n).Nonempty := by
    have hc : n + 2 ≤ cap n := TrackA.canonicalMsgCount_ge n R
    exact ⟨1, (mem n 1).mpr ⟨by omega, by decide, delayed_one_message W n (ℓ n)⟩⟩
  let M := fun n => (good n).max' (ne n)
  have spec (n : ℕ) : M n ≤ cap n ∧ 0 < M n ∧ optDelayedMaxErr W n (M n) (ℓ n) = 0 :=
    (mem n _).mp (Finset.max'_mem _ _)
  have below (n m : ℕ) (hc : m ≤ cap n) (hm : 0 < m)
      (hz : optDelayedMaxErr W n m (ℓ n) = 0) : m ≤ M n :=
    Finset.le_max' _ _ ((mem n m).mpr ⟨hc,hm,hz⟩)
  have hp : 0 < R0 W := R0_pos_of_two_le_disjoint W hr
  refine ⟨M, fun n => (spec n).2.1, ?_, ?_, ?_⟩
  · -- Even at rate zero, each fixed number of messages is eventually possible.
    rw [tendsto_atTop]
    intro b
    have hq : 0 < R0 W / 2 := by linarith
    filter_upwards [(TrackA.tendsto_canonicalMsgCount_atTop R).eventually
        (eventually_ge_atTop (b + 1)),
      (TrackA.tendsto_exactMsgCount_atTop hq).eventually (eventually_ge_atTop (b + 1)),
      delayed_zero_error_of_lt_R0 W hr hq.le (by linarith) ℓ hℓ hsub] with n hc hb hz
    have hm : 0 < b + 1 := Nat.succ_pos b
    refine (Nat.le_succ b).trans (below n (b + 1) hc hm ?_)
    exact le_antisymm ((optDelayedMaxErr_mono_M W hm hb).trans hz.le)
      (optDelayedMaxErr_nonneg W n _ _ hm)
  · refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      by_cases hneg : a < 0
      · exact Eventually.of_forall fun n => hneg.trans_le (div_nonneg
          (Real.log_nonneg (Nat.one_le_cast.mpr (spec n).2.1)) (Nat.cast_nonneg n))
      obtain ⟨s,has,hs⟩ := exists_between ha
      have hs0 : 0 ≤ s := (le_of_not_gt hneg).trans has.le
      filter_upwards [delayed_zero_error_of_lt_R0 W hr hs0 (hs.trans_le hle) ℓ hℓ hsub,
        (TrackA.tendsto_log_exactMsgCount_div hs0).eventually (lt_mem_nhds has)] with n hz hn
      have hc : exactMsgCount n s ≤ cap n := by
        refine le_trans ?_ (TrackA.canonicalMsgCount_mono_R (n := n) hs.le)
        unfold TrackA.canonicalMsgCount
        omega
      have hm := below n _ hc (exactMsgCount_pos n s) hz
      exact hn.trans_le (div_le_div_of_nonneg_right (Real.log_le_log
        (Nat.cast_pos.mpr (exactMsgCount_pos n s)) (Nat.cast_le.mpr hm)) (Nat.cast_nonneg n))
    · intro a ha
      filter_upwards [(TrackA.tendsto_log_canonicalMsgCount_div hR).eventually
        (gt_mem_nhds ha)] with n hn
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Real.log_le_log
        (Nat.cast_pos.mpr (spec n).2.1) (Nat.cast_le.mpr (spec n).1)) (Nat.cast_nonneg n)) hn
  · intro n
    obtain ⟨_,hm,hz⟩ := spec n
    exact ⟨hz,le_antisymm ((optDelayedAvgErr_le_optDelayedMaxErr W n _ _ hm).trans hz.le)
      (optDelayedAvgErr_nonneg W n _ _ hm)⟩

end FeedbackDMC.TrackC
