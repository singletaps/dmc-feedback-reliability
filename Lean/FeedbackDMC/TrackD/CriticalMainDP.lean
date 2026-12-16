module

public import FeedbackDMC.TrackC.ZeroError
public import FeedbackDMC.TrackD.MultiConverseDM
public import FeedbackDMC.TrackD.ExtractDR
public import FeedbackDMC.TrackD.RestoreCodeDU
public import RateChecks.EndpointLimit
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Theorem `DP`: Exact Critical Message-Count Limit Formula (`精确临界消息数的极限公式.md`)

Assembles the bilateral finite rational LP bounds from `ExtractDR` (converse `DR`) and
`RestoreCodeDU` (achievability `DU`), the unconditional parameter existence from
`MultiConverseDM` (`exists_DQParams_unconditional`), and `RateChecks.Endpoint.endpoint_limits`
to establish Theorem `DP` for every finite DMC `W` with `2 ≤ disjointSupportCount W < kappa W`
at the exact critical message count `M_n = exactMsgCount n (R0 W) = ⌈κ^n⌉`:

1. `criticalExp W` — canonical proof-irrelevant definition via `Filter.limsup` of `expAvReal`.
2. `critical_sandwich_eventually_DP`, `critical_sandwich_sharp_DP`, `critical_sandwich_DP` —
   bilateral `10 * e` (and sharp `4 * e` / `10 * e`) bounds for every valid `P : DQParams W e`.
3. `critical_exact_limit_DP` — existence and equality of the ordinary limits of `expMaxReal`,
   `expAvReal` (to `criticalExp W`) and `expMax`, `expAv` (to `ENNReal.ofReal (criticalExp W)`).
4. `criticalExp_approx_any_DQParams_sharp`, `criticalExp_approx_any_DQParams`,
   `criticalExp_tendsto_P_e` — uniform approximation `|P_e P - criticalExp W| ≤ 10 * e` for every
   valid grid `P : DQParams W e` and convergence `P_e (P j) → criticalExp W` along any `e j → 0`.
5. `criticalExp_bounds` — `0 ≤ criticalExp W`, `spherePackingReal W (R0 W) ≤ criticalExp W`,
   and `criticalExp W ≤ max (spherePackingReal W (R0 W)) (B_star W)`.
6. `critical_full_classification_DP` — complete bundled critical-point classification at `R = R₀(W)`
   combining exact `⌈κ^n⌉`, superconstant `M_n / κ^n → ∞`, and rate-limit zero-error sequences.
-/

@[expose] public section

namespace FeedbackDMC.TrackD

open Filter Topology

section CoreDefinitions

/-- Canonical critical error exponent `E_W(R₀)` at the exact message count
    `M_n = exactMsgCount n (R0 W) = ⌈κ^n⌉`. Defined unconditionally via `Filter.limsup`
    so downstream consumers (`FeedbackDMC/Main.lean`) require no extra proof hypotheses. -/
noncomputable def criticalExp {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : ℝ :=
  Filter.limsup (fun n => expAvReal W n (exactMsgCount n (R0 W))) Filter.atTop

end CoreDefinitions

section MainTheorems

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-! ### 1. Elementary Ordering, Nonnegativity, and Uniform LP Upper Bounds -/

/-- For every `n : ℕ` (including `n = 0`), `expMaxReal ≤ expAvReal` at `M_n = ⌈κ^n⌉`. -/
lemma expMaxReal_exactMsgCount_le_expAvReal (W : DMC X Y)
    (hκ : (disjointSupportCount W : ℝ) < kappa W) (n : ℕ) :
    expMaxReal W n (exactMsgCount n (R0 W)) ≤ expAvReal W n (exactMsgCount n (R0 W)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [expMaxReal, expAvReal]
  · exact expMaxReal_le_expAvReal W (exactMsgCount_pos n (R0 W))
      (optAvgErr_exactMsgCount_pos W hκ hn)

/-- For every `n : ℕ`, `0 ≤ expMaxReal W n (exactMsgCount n (R0 W))`. -/
lemma expMaxReal_exactMsgCount_nonneg (W : DMC X Y)
    (hκ : (disjointSupportCount W : ℝ) < kappa W) (n : ℕ) :
    0 ≤ expMaxReal W n (exactMsgCount n (R0 W)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [expMaxReal]
  · unfold expMaxReal
    have hpos : 0 < optMaxErr W n (exactMsgCount n (R0 W)) :=
      lt_of_lt_of_le (optAvgErr_exactMsgCount_pos W hκ hn)
        (optAvgErr_le_optMaxErr W n (exactMsgCount n (R0 W)) (exactMsgCount_pos n (R0 W)))
    have hle1 : optMaxErr W n (exactMsgCount n (R0 W)) ≤ 1 :=
      optMaxErr_le_one W n (exactMsgCount n (R0 W)) (exactMsgCount_pos n (R0 W))
    have hlog : Real.log (optMaxErr W n (exactMsgCount n (R0 W))) ≤ 0 :=
      Real.log_nonpos hpos.le hle1
    have hinv : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    nlinarith

/-- For every `n : ℕ`, `0 ≤ expAvReal W n (exactMsgCount n (R0 W))`. -/
lemma expAvReal_exactMsgCount_nonneg (W : DMC X Y)
    (hκ : (disjointSupportCount W : ℝ) < kappa W) (n : ℕ) :
    0 ≤ expAvReal W n (exactMsgCount n (R0 W)) :=
  (expMaxReal_exactMsgCount_nonneg W hκ n).trans
    (expMaxReal_exactMsgCount_le_expAvReal W hκ n)

/-- Uniform upper bound on `P_e P` in terms of `max (spherePackingReal W (R0 W)) (B_star W)`. -/
lemma P_e_le_max_spherePacking_B_star_add (W : DMC X Y) {e : ℚ} (P : DQParams W e) :
    P_e P ≤ max (spherePackingReal W (R0 W)) (B_star W) + 4 * (P.ν : ℝ) := by
  have h1 := P_e_le_max_B_Bstar W P
  have hν_pos : (0 : ℝ) < (P.ν : ℝ) := Rat.cast_pos.mpr P.hν_pos
  have hleft : (P.B_minus : ℝ) ≤ max (spherePackingReal W (R0 W)) (B_star W) + 4 * (P.ν : ℝ) := by
    linarith [P.hB_le, le_max_left (spherePackingReal W (R0 W)) (B_star W)]
  have hright : B_star W + 4 * (P.ν : ℝ) ≤
      max (spherePackingReal W (R0 W)) (B_star W) + 4 * (P.ν : ℝ) := by
    linarith [le_max_right (spherePackingReal W (R0 W)) (B_star W)]
  exact h1.trans (max_le hleft hright)

/-- Uniform bound `P_e P - 10 * e ≤ max (spherePackingReal W (R0 W)) (B_star W)` for every
    valid `P : DQParams W e` (used as the uniform cap `C` in `endpoint_limits`). -/
lemma P_e_sub_ten_e_le_max (W : DMC X Y) {e : ℚ} (P : DQParams W e) :
    P_e P - 10 * (e : ℝ) ≤ max (spherePackingReal W (R0 W)) (B_star W) := by
  have h1 := P_e_le_max_spherePacking_B_star_add W P
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  have hν_le : (P.ν : ℝ) ≤ (e : ℝ) / 10 := by
    exact_mod_cast P.hν_le
  linarith

/-! ### 2. Bilateral Sandwich Bounds (`DP` (1)) -/

/-- **Pointwise eventually sandwich (`DP` (1))**: for every `e : ℚ` and every valid
    `P : DQParams W e`, eventually `P_e P - 10 * e ≤ expMaxReal ≤ expAvReal ≤ P_e P + 10 * e`. -/
theorem critical_sandwich_eventually_DP (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    ∀ᶠ n in Filter.atTop,
      P_e P - 10 * (e : ℝ) ≤ expMaxReal W n (exactMsgCount n (R0 W)) ∧
      expMaxReal W n (exactMsgCount n (R0 W)) ≤ expAvReal W n (exactMsgCount n (R0 W)) ∧
      expAvReal W n (exactMsgCount n (R0 W)) ≤ P_e P + 10 * (e : ℝ) := by
  have hDU := (restore_DU_achievability W hr hκ P).2
  have hDR := (extract_DR_converse W hr hκ P).2
  filter_upwards [hDU, hDR] with n hlow hhi
  exact ⟨hlow, expMaxReal_exactMsgCount_le_expAvReal W hκ n, hhi⟩

/-- **Sharp bilateral `liminf`/`limsup` sandwich**:
    `P_e P - 4 * e ≤ liminf expMaxReal ≤ limsup expAvReal ≤ P_e P + 10 * e`. -/
theorem critical_sandwich_sharp_DP (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    P_e P - 4 * (e : ℝ) ≤
      Filter.liminf (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop ∧
    Filter.liminf (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop ≤
      Filter.limsup (fun n => expAvReal W n (exactMsgCount n (R0 W))) Filter.atTop ∧
    Filter.limsup (fun n => expAvReal W n (exactMsgCount n (R0 W))) Filter.atTop ≤
      P_e P + 10 * (e : ℝ) := by
  have hlow := restore_DU_liminf_ge W hr hκ P
  have hhi := extract_DR_limsup_le W hr hκ P
  have hDR := (extract_DR_converse W hr hκ P).2
  have hbd_le_av : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n => expAvReal W n (exactMsgCount n (R0 W))) :=
    ⟨P_e P + 10 * (e : ℝ), Filter.eventually_map.mpr hDR⟩
  have hbd_le_max : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n => expMaxReal W n (exactMsgCount n (R0 W))) :=
    ⟨P_e P + 10 * (e : ℝ), Filter.eventually_map.mpr
      (hDR.mono fun n hn => (expMaxReal_exactMsgCount_le_expAvReal W hκ n).trans hn)⟩
  have hbd_ge_max : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n => expMaxReal W n (exactMsgCount n (R0 W))) :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall (expMaxReal_exactMsgCount_nonneg W hκ))⟩
  have hcob_le_max : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n => expMaxReal W n (exactMsgCount n (R0 W))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Eventually.of_forall (expMaxReal_exactMsgCount_nonneg W hκ))
  have hmid : Filter.liminf (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop ≤
      Filter.limsup (fun n => expAvReal W n (exactMsgCount n (R0 W))) Filter.atTop := by
    calc Filter.liminf (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop
        ≤ Filter.limsup (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop :=
          Filter.liminf_le_limsup hbd_le_max hbd_ge_max
      _ ≤ Filter.limsup (fun n => expAvReal W n (exactMsgCount n (R0 W))) Filter.atTop :=
          Filter.limsup_le_limsup
            (Eventually.of_forall (expMaxReal_exactMsgCount_le_expAvReal W hκ))
            hcob_le_max hbd_le_av
  exact ⟨hlow, hmid, hhi⟩

/-- **Theorem `DP` (1) Bilateral Sandwich**: for every `e : ℚ` and every valid
    `P : DQParams W e`:
    `P_e P - 10 * e ≤ liminf expMaxReal ≤ limsup expAvReal ≤ P_e P + 10 * e`. -/
theorem critical_sandwich_DP (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    P_e P - 10 * (e : ℝ) ≤
      Filter.liminf (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop ∧
    Filter.liminf (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop ≤
      Filter.limsup (fun n => expAvReal W n (exactMsgCount n (R0 W))) Filter.atTop ∧
    Filter.limsup (fun n => expAvReal W n (exactMsgCount n (R0 W))) Filter.atTop ≤
      P_e P + 10 * (e : ℝ) := by
  obtain ⟨hlow, hmid, hhi⟩ := critical_sandwich_sharp_DP W hr hκ P
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  exact ⟨by linarith, hmid, hhi⟩

/-! ### 3. Existence and Equality of Ordinary Limits (`DP` (2)) -/

/-- **Theorem `DP` (2) Exact Common Limit**:
    For every DMC `W` with `2 ≤ disjointSupportCount W < kappa W`, the max-error and
    average-error exponents at `M_n = exactMsgCount n (R0 W) = ⌈κ^n⌉` both converge
    to `criticalExp W` (in `ℝ`) and to `ENNReal.ofReal (criticalExp W)` (in `ENNReal`). -/
theorem critical_exact_limit_DP (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W) :
    Tendsto (fun n => expMaxReal W n (exactMsgCount n (R0 W))) atTop (𝓝 (criticalExp W)) ∧
    Tendsto (fun n => expAvReal W n (exactMsgCount n (R0 W))) atTop (𝓝 (criticalExp W)) ∧
    Tendsto (fun n => expMax W n (exactMsgCount n (R0 W))) atTop
      (𝓝 (ENNReal.ofReal (criticalExp W))) ∧
    Tendsto (fun n => expAv W n (exactMsgCount n (R0 W))) atTop
      (𝓝 (ENNReal.ofReal (criticalExp W))) := by
  -- Construct a concrete sequence of rational accuracies `e_seq j = 1 / (j + 101) → 0`.
  let e_seq : ℕ → ℚ := fun j => 1 / ((j + 101 : ℕ) : ℚ)
  have he_pos : ∀ j : ℕ, 0 < e_seq j := fun j => by
    dsimp only [e_seq]; positivity
  have he_small : ∀ j : ℕ, e_seq j < 1 / 100 := fun j => by
    dsimp only [e_seq]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 100)]
    have hj : (100 : ℚ) < ((j + 101 : ℕ) : ℚ) := by exact_mod_cast (by omega : 100 < j + 101)
    linarith
  let P_seq : ∀ j : ℕ, DQParams W (e_seq j) := fun j =>
    Classical.choice (exists_DQParams_unconditional W hr hκ (e_seq j) (he_pos j) (he_small j))
  let f : ℕ → ℝ := fun n => expMaxReal W n (exactMsgCount n (R0 W))
  let F : ℕ → ℝ := fun n => expAvReal W n (exactMsgCount n (R0 W))
  let Pval : ℕ → ℝ := fun j => P_e (P_seq j)
  let err : ℕ → ℝ := fun j => 10 * (e_seq j : ℝ)
  have hc : ∀ j : ℕ, Pval j - err j ≤ max (spherePackingReal W (R0 W)) (B_star W) :=
    fun j => P_e_sub_ten_e_le_max W (P_seq j)
  have he_tend : Tendsto err atTop (𝓝 0) := by
    have hden : Tendsto (fun j : ℕ => (j : ℝ) + 101) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun j : ℕ => (10 : ℝ) / ((j : ℝ) + 101)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    refine hdiv.congr fun j => ?_
    dsimp only [err, e_seq]
    push_cast
    ring
  have ho : ∀ n : ℕ, f n ≤ F n := expMaxReal_exactMsgCount_le_expAvReal W hκ
  have hl : ∀ j : ℕ, ∀ t > (0 : ℝ), ∀ᶠ n in atTop, Pval j - err j - t ≤ f n := by
    intro j t ht
    filter_upwards [(restore_DU_achievability W hr hκ (P_seq j)).2] with n hn
    dsimp only [Pval, err, f] at *
    linarith
  have hu : ∀ j : ℕ, ∀ t > (0 : ℝ), ∀ᶠ n in atTop, F n ≤ Pval j + err j + t := by
    intro j t ht
    filter_upwards [(extract_DR_converse W hr hκ (P_seq j)).2] with n hn
    dsimp only [Pval, err, F] at *
    linarith
  obtain ⟨V, hfV, hFV, _, _⟩ := RateChecks.Endpoint.endpoint_limits f F Pval err hc he_tend ho hl hu
  have hV_eq : criticalExp W = V := hFV.limsup_eq
  rw [← hV_eq] at hfV hFV
  have hev_pos_av : ∀ᶠ n in atTop, 0 < optAvgErr W n (exactMsgCount n (R0 W)) :=
    optAvgErr_exactMsgCount_pos_eventually W hκ
  have hev_pos_max : ∀ᶠ n in atTop, 0 < optMaxErr W n (exactMsgCount n (R0 W)) := by
    filter_upwards [hev_pos_av] with n hpos
    exact lt_of_lt_of_le hpos
      (optAvgErr_le_optMaxErr W n (exactMsgCount n (R0 W)) (exactMsgCount_pos n (R0 W)))
  have htend_maxE : Tendsto (fun n => expMax W n (exactMsgCount n (R0 W))) atTop
      (𝓝 (ENNReal.ofReal (criticalExp W))) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto (criticalExp W)).comp hfV
    refine hcomp.congr' ?_
    filter_upwards [hev_pos_max] with n hpos
    exact (expMax_eq_ofReal W hpos).symm
  have htend_avE : Tendsto (fun n => expAv W n (exactMsgCount n (R0 W))) atTop
      (𝓝 (ENNReal.ofReal (criticalExp W))) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto (criticalExp W)).comp hFV
    refine hcomp.congr' ?_
    filter_upwards [hev_pos_av] with n hpos
    exact (expAv_eq_ofReal W hpos).symm
  exact ⟨hfV, hFV, htend_maxE, htend_avE⟩

/-- `liminf` of `expMaxReal` at `M_n = ⌈κ^n⌉` equals `criticalExp W`. -/
theorem criticalExp_eq_liminf_expMaxReal (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W) :
    Filter.liminf (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop =
      criticalExp W :=
  (critical_exact_limit_DP W hr hκ).1.liminf_eq

/-! ### 4. Universal Approximation, Convergence of `P_e`, and Structural Bounds -/

/-- **Sharp asymmetric LP approximation for ANY valid `DQParams W e`**:
    `P_e P - 4 * e ≤ criticalExp W ∧ criticalExp W ≤ P_e P + 10 * e`. -/
theorem criticalExp_approx_any_DQParams_sharp (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    P_e P - 4 * (e : ℝ) ≤ criticalExp W ∧ criticalExp W ≤ P_e P + 10 * (e : ℝ) := by
  have hlow := restore_DU_liminf_ge W hr hκ P
  rw [criticalExp_eq_liminf_expMaxReal W hr hκ] at hlow
  have hhi : criticalExp W ≤ P_e P + 10 * (e : ℝ) := extract_DR_limsup_le W hr hκ P
  exact ⟨hlow, hhi⟩

/-- **Symmetric `10 * e` LP approximation for ANY valid `DQParams W e`**:
    `|P_e P - criticalExp W| ≤ 10 * e`. -/
theorem criticalExp_approx_any_DQParams (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    |P_e P - criticalExp W| ≤ 10 * (e : ℝ) := by
  obtain ⟨hlow, hhi⟩ := criticalExp_approx_any_DQParams_sharp W hr hκ P
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Convergence `P_e (P j) → criticalExp W` along ANY vanishing accuracy sequence `e j → 0`**
    and ANY family of valid grids `P : ∀ j, DQParams W (e j)`. -/
theorem criticalExp_tendsto_P_e (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    (e : ℕ → ℚ) (he : Tendsto (fun j => (e j : ℝ)) atTop (𝓝 0))
    (P : ∀ j, DQParams W (e j)) :
    Tendsto (fun j => P_e (P j)) atTop (𝓝 (criticalExp W)) := by
  have herr : Tendsto (fun j => 10 * (e j : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul he
  have hlo : Tendsto (fun j => criticalExp W - 10 * (e j : ℝ)) atTop (𝓝 (criticalExp W)) := by
    simpa using tendsto_const_nhds.sub herr
  have hhi : Tendsto (fun j => criticalExp W + 10 * (e j : ℝ)) atTop (𝓝 (criticalExp W)) := by
    simpa using tendsto_const_nhds.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro j
    have h := (abs_le.mp (criticalExp_approx_any_DQParams W hr hκ (P j))).1
    linarith
  · intro j
    have h := (abs_le.mp (criticalExp_approx_any_DQParams W hr hκ (P j))).2
    linarith

/-- **Structural bounds on `criticalExp W`**:
    `0 ≤ criticalExp W`, `spherePackingReal W (R0 W) ≤ criticalExp W`, and
    `criticalExp W ≤ max (spherePackingReal W (R0 W)) (B_star W)`. -/
theorem criticalExp_bounds (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W) :
    0 ≤ criticalExp W ∧
    spherePackingReal W (R0 W) ≤ criticalExp W ∧
    criticalExp W ≤ max (spherePackingReal W (R0 W)) (B_star W) := by
  have htend_max := (critical_exact_limit_DP W hr hκ).1
  have hsp_le : spherePackingReal W (R0 W) ≤ criticalExp W := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε)
    let M : ℕ := max N 101
    let e : ℚ := 1 / (M : ℚ)
    have hM_ge101 : 101 ≤ M := le_max_right N 101
    have hM_posQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
    have he_pos : 0 < e := by dsimp only [e]; positivity
    have he_small : e < 1 / 100 := by
      dsimp only [e]
      rw [div_lt_div_iff₀ hM_posQ (by norm_num : (0 : ℚ) < 100)]
      have h100 : (100 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 100 < M)
      linarith
    have h6e : 6 * (e : ℝ) < ε := by
      have hMN : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left N 101
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hgt : 6 / ε < (M : ℝ) := lt_of_lt_of_le hN hMN
      have hmul : 6 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
      have heR : (e : ℝ) = 1 / (M : ℝ) := by dsimp only [e]; push_cast; rfl
      rw [heR]
      calc 6 * (1 / (M : ℝ)) = 6 / (M : ℝ) := by ring
        _ < ε := (div_lt_iff₀ hM_pos).mpr (by linarith)
    obtain ⟨P⟩ := exists_DQParams_unconditional W hr hκ e he_pos he_small
    have heR_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr he_pos
    have hlow_ev := restore_DU_low_target W hr hκ P (b := P.B_minus)
      (by linarith) heR_pos
    have hlow_lim : (P.B_minus : ℝ) - 4 * (e : ℝ) - (e : ℝ) ≤ criticalExp W :=
      ge_of_tendsto htend_max hlow_ev
    linarith [P.hB_approx]
  have hle_max : criticalExp W ≤ max (spherePackingReal W (R0 W)) (B_star W) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (11 / ε)
    let M : ℕ := max N 101
    let e : ℚ := 1 / (M : ℚ)
    have hM_ge101 : 101 ≤ M := le_max_right N 101
    have hM_posQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
    have he_pos : 0 < e := by dsimp only [e]; positivity
    have he_small : e < 1 / 100 := by
      dsimp only [e]
      rw [div_lt_div_iff₀ hM_posQ (by norm_num : (0 : ℚ) < 100)]
      have h100 : (100 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 100 < M)
      linarith
    have h11e : 11 * (e : ℝ) < ε := by
      have hMN : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left N 101
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hgt : 11 / ε < (M : ℝ) := lt_of_lt_of_le hN hMN
      have hmul : 11 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
      have heR : (e : ℝ) = 1 / (M : ℝ) := by dsimp only [e]; push_cast; rfl
      rw [heR]
      calc 11 * (1 / (M : ℝ)) = 11 / (M : ℝ) := by ring
        _ < ε := (div_lt_iff₀ hM_pos).mpr (by linarith)
    obtain ⟨P⟩ := exists_DQParams_unconditional W hr hκ e he_pos he_small
    have happrox := (criticalExp_approx_any_DQParams_sharp W hr hκ P).2
    have hPe_ub := P_e_le_max_spherePacking_B_star_add W P
    have hν_le : (P.ν : ℝ) ≤ (e : ℝ) / 10 := by exact_mod_cast P.hν_le
    have heR_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr he_pos
    linarith
  have hnonneg : 0 ≤ criticalExp W := (spherePackingReal_nonneg W (R0 W)).trans hsp_le
  exact ⟨hnonneg, hsp_le, hle_max⟩

/-! ### 5. Bundled Full Critical-Point Classification at `R = R₀(W)` -/

/-- **Bundled Full Critical-Point Classification (`critical_full_classification_DP`)**:
    For every finite DMC `W` with `2 ≤ disjointSupportCount W < kappa W`, at `R = R₀(W)`:
    1. **Exact `M_n = exactMsgCount n (R0 W) = ⌈κ^n⌉`**: both `expAv` and `expMax` converge to
       `ENNReal.ofReal (criticalExp W)`, valid `DQParams W e` exist for all rational
       `0 < e < 1 / 100`, every valid `DQParams W e` satisfies `|P_e P - criticalExp W| ≤ 10 * e`,
       and `spherePackingReal W (R0 W) ≤ criticalExp W ≤ max (spherePackingReal W (R0 W)) (B_star W)`.
    2. **Superconstant `M_n / κ^n → ∞` with `log (M n) / n → R0 W`**: both `expAv` and `expMax`
       converge to `spherePackingExp W (R0 W)` (via `DM_superconstant_tendsto`).
    3. **Rate-limit zero-error achievability**: there exists `M : ℕ → ℕ` with `∀ n, 1 ≤ M n`,
       `log (M n) / n → R0 W`, and `optMaxErr W n (M n) = 0` for all sufficiently large `n`
       (via `TrackC.exists_zero_error_seq_at_R0`). -/
theorem critical_full_classification_DP (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W) :
    (Tendsto (fun n => expAv W n (exactMsgCount n (R0 W))) atTop
        (𝓝 (ENNReal.ofReal (criticalExp W))) ∧
      Tendsto (fun n => expMax W n (exactMsgCount n (R0 W))) atTop
        (𝓝 (ENNReal.ofReal (criticalExp W))) ∧
      (∀ (e : ℚ), 0 < e → e < 1 / 100 → Nonempty (DQParams W e)) ∧
      (∀ (e : ℚ) (P : DQParams W e), |P_e P - criticalExp W| ≤ 10 * (e : ℝ)) ∧
      (spherePackingReal W (R0 W) ≤ criticalExp W ∧
        criticalExp W ≤ max (spherePackingReal W (R0 W)) (B_star W))) ∧
    (∀ (M : ℕ → ℕ),
      Tendsto (fun n : ℕ => (M n : ℝ) / (kappa W) ^ n) atTop atTop →
      Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 (R0 W)) →
      Tendsto (fun n => expAv W n (M n)) atTop (𝓝 (spherePackingExp W (R0 W))) ∧
      Tendsto (fun n => expMax W n (M n)) atTop (𝓝 (spherePackingExp W (R0 W)))) ∧
    (∃ M : ℕ → ℕ, (∀ n, 1 ≤ M n) ∧
      Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 (R0 W)) ∧
      (∀ᶠ n in atTop, optMaxErr W n (M n) = 0)) := by
  obtain ⟨_, _, htend_maxE, htend_avE⟩ := critical_exact_limit_DP W hr hκ
  obtain ⟨_, hsp_le, hle_max⟩ := criticalExp_bounds W hr hκ
  refine ⟨⟨htend_avE, htend_maxE,
    fun e he_pos he_small => exists_DQParams_unconditional W hr hκ e he_pos he_small,
    fun _ P => criticalExp_approx_any_DQParams W hr hκ P,
    ⟨hsp_le, hle_max⟩⟩, ?_, TrackC.exists_zero_error_seq_at_R0 W hr⟩
  intro M hsuper hlog
  obtain ⟨hav, hmax, _, _⟩ := DM_superconstant_tendsto W hr M hsuper hlog
  exact ⟨hav, hmax⟩

end MainTheorems

end FeedbackDMC.TrackD
