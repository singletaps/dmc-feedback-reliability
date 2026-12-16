module

public import FeedbackDMC.TrackC.ListCoding
public import FeedbackDMC.TrackC.ConverseR

/-!
# Track C: Super-Critical Reliability Limit (`r(W) ≥ 2`, `R > R₀(W)`)

Combines list-plus-suffix achievability (`ListCoding`) and the general positive-rate
sphere-packing converse (`ConverseR`) to establish the exact ordinary limit
`expAv, expMax → spherePackingExp W R` (and `expAvReal, expMaxReal → spherePackingReal W R`)
whenever `2 ≤ disjointSupportCount W` and `R0 W < R`, both for arbitrary rate-convergent
message sequences `M` and for exact message counts `exactMsgCount n R = ⌈exp(n R)⌉`.
-/

@[expose] public section

namespace FeedbackDMC.TrackC

open Filter Topology

/-- For every nonnegative rate `R ≥ 0`, `log (exactMsgCount n R) / n → R` as `n → ∞`. -/
theorem tendsto_log_exactMsgCount_div {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => Real.log (exactMsgCount n R : ℝ) / (n : ℝ)) atTop (nhds R) := by
  have hhi : Tendsto (fun n : ℕ => R + Real.log 2 / (n : ℝ)) atTop (nhds R) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : Real.exp ((n : ℝ) * R) ≤ (exactMsgCount n R : ℝ) := Nat.le_ceil _
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    rw [le_div_iff₀ hnR]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) :=
      Real.one_le_exp (mul_nonneg hnR.le hR)
    have h1 : (exactMsgCount n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
      dsimp only [exactMsgCount]
      linarith [Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le]
    have hMpos : (0 : ℝ) < (exactMsgCount n R : ℝ) := Nat.cast_pos.mpr (exactMsgCount_pos n R)
    have h2 := Real.log_le_log hMpos h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
    rw [div_le_iff₀ hnR, add_mul, div_mul_cancel₀ _ hnR.ne']
    linarith

/-- **Super-critical exact ordinary limit (`r(W) ≥ 2`, `R > R₀(W)`)**:
    For any message sequence `M` with `∀ n, 1 ≤ M n` and `log (M n) / n → R`, all four
    error exponents (`expAv`, `expMax` in `ENNReal`; `expAvReal`, `expMaxReal` in `ℝ`)
    converge to the sphere-packing exponent at `R`. -/
theorem superCritical_tendsto {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : R0 W < R)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (nhds R)) :
    Tendsto (fun n => expAv W n (M n)) atTop (nhds (spherePackingExp W R)) ∧
    Tendsto (fun n => expMax W n (M n)) atTop (nhds (spherePackingExp W R)) ∧
    Tendsto (fun n => expAvReal W n (M n)) atTop (nhds (spherePackingReal W R)) ∧
    Tendsto (fun n => expMaxReal W n (M n)) atTop (nhds (spherePackingReal W R)) := by
  have hM_lb : ∀ R' < R, ∀ᶠ n in atTop, R' ≤ Real.log (M n : ℝ) / (n : ℝ) := fun R' hR' =>
    (hM_rate.eventually (lt_mem_nhds hR')).mono fun _ h => h.le
  have hlim_E : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop ≤
      ENNReal.ofReal R := by
    have htendE : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ)))
        atTop (nhds (ENNReal.ofReal R)) := (ENNReal.continuous_ofReal.tendsto R).comp hM_rate
    rw [htendE.limsup_eq]
  have hev_pos_av : ∀ᶠ n in atTop, 0 < optAvgErr W n (M n) :=
    (converse_R_of_rate_lb W hR (by norm_num : (0 : ℝ) < 1) M (Eventually.of_forall hM) hM_lb).mono
      fun _ h => h.1
  have hev_pos_max : ∀ᶠ n in atTop, 0 < optMaxErr W n (M n) := by
    filter_upwards [hev_pos_av] with n hpos
    exact lt_of_lt_of_le hpos (optAvgErr_le_optMaxErr W n (M n) (hM n))
  have hev_le_real : ∀ᶠ n in atTop, expMaxReal W n (M n) ≤ expAvReal W n (M n) := by
    filter_upwards [hev_pos_av] with n hpos
    exact expMaxReal_le_expAvReal W (hM n) hpos
  have hev_lower : ∀ t < spherePackingReal W R, ∀ᶠ n in atTop, t < expMaxReal W n (M n) := by
    intro t ht
    let t' : ℝ := (t + spherePackingReal W R) / 2
    have ht'1 : t < t' := by dsimp only [t']; linarith
    have ht'2 : t' < spherePackingReal W R := by dsimp only [t']; linarith
    filter_upwards [eventually_expMaxReal_ge_of_pos W hr hR.le M hM hlim_E hev_pos_max ht'2] with n hn
    linarith
  have hev_upper : ∀ t > spherePackingReal W R, ∀ᶠ n in atTop, expAvReal W n (M n) < t := by
    intro t ht
    let ε : ℝ := (t - spherePackingReal W R) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    filter_upwards [eventually_expAvReal_le_spherePacking W hR hε M (Eventually.of_forall hM) hM_lb]
      with n hn
    dsimp only [ε] at hn
    linarith
  have htend_avReal : Tendsto (fun n => expAvReal W n (M n)) atTop (nhds (spherePackingReal W R)) := by
    rw [tendsto_order]
    refine ⟨fun t ht => ?_, fun t ht => hev_upper t ht⟩
    filter_upwards [hev_lower t ht, hev_le_real] with n hlt hle
    exact lt_of_lt_of_le hlt hle
  have htend_maxReal : Tendsto (fun n => expMaxReal W n (M n)) atTop (nhds (spherePackingReal W R)) := by
    rw [tendsto_order]
    refine ⟨fun t ht => hev_lower t ht, fun t ht => ?_⟩
    filter_upwards [hev_upper t ht, hev_le_real] with n hlt hle
    exact lt_of_le_of_lt hle hlt
  have htend_av : Tendsto (fun n => expAv W n (M n)) atTop (nhds (spherePackingExp W R)) := by
    rw [spherePackingExp_eq_ofReal_of_gt_R0 W hR]
    have hcomp := (ENNReal.continuous_ofReal.tendsto (spherePackingReal W R)).comp htend_avReal
    refine hcomp.congr' ?_
    filter_upwards [hev_pos_av] with n hpos
    exact (expAv_eq_ofReal W hpos).symm
  have htend_max : Tendsto (fun n => expMax W n (M n)) atTop (nhds (spherePackingExp W R)) := by
    rw [spherePackingExp_eq_ofReal_of_gt_R0 W hR]
    have hcomp := (ENNReal.continuous_ofReal.tendsto (spherePackingReal W R)).comp htend_maxReal
    refine hcomp.congr' ?_
    filter_upwards [hev_pos_max] with n hpos
    exact (expMax_eq_ofReal W hpos).symm
  exact ⟨htend_av, htend_max, htend_avReal, htend_maxReal⟩

/-- Specialization of `superCritical_tendsto` to exact message counts `exactMsgCount n R = ⌈exp(n R)⌉`. -/
theorem superCritical_exactMsgCount_tendsto {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : R0 W < R) :
    Tendsto (fun n => expAv W n (exactMsgCount n R)) atTop (nhds (spherePackingExp W R)) ∧
    Tendsto (fun n => expMax W n (exactMsgCount n R)) atTop (nhds (spherePackingExp W R)) ∧
    Tendsto (fun n => expAvReal W n (exactMsgCount n R)) atTop (nhds (spherePackingReal W R)) ∧
    Tendsto (fun n => expMaxReal W n (exactMsgCount n R)) atTop (nhds (spherePackingReal W R)) :=
  superCritical_tendsto W hr hR (fun n => exactMsgCount n R) (fun n => exactMsgCount_pos n R)
    (tendsto_log_exactMsgCount_div ((R0_nonneg W).trans hR.le))

end FeedbackDMC.TrackC
