module

public import FeedbackDMC.TrackA.RecordGame
public import RateChecks.BlockDual

/-!
# Achievability from the Finite-Dimensional Record Game (CV)

Formalizes the full achievability comparison **CV** (`从有限维博弈构造真实反馈码.md`)
relating the real feedback code-tree DP operator `U_n W n (M n)` to the finite-dimensional
Record Game value `V_KD W K n hK R hR`:

- Explicit CT/CV parameters `C_const`, `mu_param`, `beta_param`, `J_param`, `K0_param`
- Reachable state boxes `BoxReal`, `BoxGame` and uniform value bounds via `T_n_iter_le_totalMass`
- Elementary analytic helpers (`abs_ell_sub_pi_le_half`, `cumulative_round`, `GroupMode` barrier calculus)
- Assignment functional `CVAssign`, `cvObj`, `cvMaxObj`, and comparison potential `Phi_CV`
- Terminal bound (`cv_terminal`, incorporating the `1 / β ≤ n` singleton-entropy condition),
  initial bound (`cv_initial`), singleton count bound (`cv_card_I_le`), and span bound (`cv_span_le`)
- Optimality structure (`cv_opt_group_pos`, KKT variational inequality, `cv_slope_spread`,
  and heavy-atom promotion `cv_heavy_atom_lt`)
- Bregman duality (`groupD_bregman_scalar`), one-step drift (`cv_one_step_phi_bound`),
  input realization via cumulative-mass rounding (`cv_realize_inputs`), and `n`-step induction
- Main finite-`n` comparison (`U_n_le_V_KD_of_large_n`), asymptotic theorem (`achievability_CV`),
  and `record_formula`-ready corollaries.
-/

@[expose] public section

namespace FeedbackDMC.TrackA

open Finset BigOperators Filter Topology

/-! ### 1. Explicit CT/CV Constants and Reachable State Boxes -/

/-- Explicit channel-rate constant `C = 2 + L + R + |X| + |Y|` (CT §1). -/
noncomputable def C_const {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) : ℝ :=
  2 + W.L + R + (Fintype.card X : ℝ) + (Fintype.card Y : ℝ)

/-- Quadratic regularization scale `μ = η^4 / 64` (CT §1). -/
noncomputable def mu_param (η : ℝ) : ℝ := η ^ 4 / 64

/-- Singleton charge `β = μ * η^2 / 16 = η^6 / 1024` (CT §1). -/
noncomputable def beta_param (η : ℝ) : ℝ := (mu_param η) * η ^ 2 / 16

/-- Maximum number of groups `J = ⌈(1 + L) / μ⌉` (CT §1). -/
noncomputable def J_param {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (η : ℝ) : ℕ :=
  Nat.ceil ((1 + W.L) / mu_param η)

/-- Sufficient capacity threshold `K_0 = 1 + J + ⌈4 C / β⌉` (CT §1). -/
noncomputable def K0_param {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (R η : ℝ) : ℕ :=
  1 + J_param W η + Nat.ceil (4 * C_const W R / beta_param η)

lemma C_const_ge_four {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 ≤ R) : 4 ≤ C_const W R := by
  unfold C_const
  have hL : 0 ≤ W.L := W.L_nonneg
  have hX : (1 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hY : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  linarith

lemma C_const_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 ≤ R) : 0 < C_const W R :=
  lt_of_lt_of_le (by norm_num) (C_const_ge_four W hR)

lemma mu_param_pos {η : ℝ} (hη0 : 0 < η) : 0 < mu_param η := by
  unfold mu_param; positivity

lemma mu_param_le_one {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) : mu_param η ≤ 1 := by
  unfold mu_param
  have h1 : η ^ 4 ≤ (1 / 16 : ℝ) ^ 4 := pow_le_pow_left₀ hη0.le hη1 4
  linarith

lemma mu_param_le_eta {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) : mu_param η ≤ η := by
  unfold mu_param
  have h1 : η ^ 3 ≤ (1 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ hη0.le hη1 3
  have h2 : η ^ 4 = η * η ^ 3 := by ring
  nlinarith

lemma beta_param_pos {η : ℝ} (hη0 : 0 < η) : 0 < beta_param η := by
  unfold beta_param mu_param; positivity

lemma beta_param_eq (η : ℝ) : beta_param η = η ^ 6 / 1024 := by
  unfold beta_param mu_param; ring

lemma J_param_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {η : ℝ} (hη0 : 0 < η) : 1 ≤ J_param W η := by
  unfold J_param
  have hL : 0 ≤ W.L := W.L_nonneg
  have hmu : 0 < mu_param η := mu_param_pos hη0
  exact Nat.ceil_pos.mpr (div_pos (by linarith) hmu)

lemma K0_param_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (R η : ℝ) : 1 ≤ K0_param W R η := by
  unfold K0_param; omega

/-- Reachable box for real log-likelihood scores after `t` steps of blocklength `n`. -/
def BoxReal {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M t : ℕ) (v : Fin M → ℝ) : Prop :=
  ∀ i : Fin M, -((t : ℝ) / (n : ℝ)) * W.L ≤ v i ∧ v i ≤ 0

/-- Reachable box for Record Game states after `t` steps of blocklength `n`. -/
def BoxGame {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (K n : ℕ) (R : ℝ) (t : ℕ) (st : GameState K) : Prop :=
  ∀ j : Fin st.recs.length,
    -((t : ℝ) / (n : ℝ)) * W.L ≤ (st.recs[j]).score ∧
    (st.recs[j]).score ≤ 0 ∧
    (st.recs[j]).rate ≤ R

lemma boxReal_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M : ℕ) : BoxReal W n M 0 (fun _ => 0) := by
  intro i; simp

lemma boxReal_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {n M t : ℕ} (ht : t ≤ n) {v : Fin M → ℝ} (hv : BoxReal W n M t v) (i : Fin M) :
    -W.L ≤ v i ∧ v i ≤ 0 := by
  refine ⟨?_, (hv i).2⟩
  have hfrac : (t : ℝ) / (n : ℝ) ≤ 1 := by
    by_cases hn : n = 0
    · subst hn; simp
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      exact Nat.cast_le.mpr ht
  nlinarith [(hv i).1, W.L_nonneg]

lemma boxReal_step {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {n M t : ℕ} (hn : 0 < n)
    {v : Fin M → ℝ} (hv : BoxReal W n M t v) (a : Fin M → X) (y : Y) :
    BoxReal W n M (t + 1) (fun i => v i + Real.log (W.prob (a i) y) / (n : ℝ)) := by
  intro i
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_lo : -W.L ≤ Real.log (W.prob (a i) y) := W.neg_L_le_log (hpos (a i) y)
  have hlog_hi : Real.log (W.prob (a i) y) ≤ 0 := W.log_prob_le_zero (a i) y
  have hlo : -W.L / (n : ℝ) ≤ Real.log (W.prob (a i) y) / (n : ℝ) :=
    div_le_div_of_nonneg_right hlog_lo hnR.le
  have hhi : Real.log (W.prob (a i) y) / (n : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hlog_hi hnR.le
  constructor
  · have hEq : -(((t + 1 : ℕ) : ℝ) / (n : ℝ)) * W.L =
        -((t : ℝ) / (n : ℝ)) * W.L + -W.L / (n : ℝ) := by
      push_cast; field_simp [hnR.ne']; ring
    linarith [(hv i).1, hlo, hEq]
  · linarith [(hv i).2, hhi]

lemma boxGame_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (K n : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    BoxGame W K n R 0 (initState K hK R hR) := by
  intro j
  have hj : j = ⟨0, by simp [initState]⟩ := Fin.ext (by have := j.2; simp [initState] at this; omega)
  subst hj
  simp [initState, Record.score, Record.rate]

lemma boxGame_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K n t : ℕ} {R : ℝ} (ht : t ≤ n) {st : GameState K} (hst : BoxGame W K n R t st)
    (j : Fin st.recs.length) :
    -W.L ≤ (st.recs[j]).score ∧ (st.recs[j]).score ≤ 0 ∧ (st.recs[j]).rate ≤ R := by
  refine ⟨?_, (hst j).2.1, (hst j).2.2⟩
  have hfrac : (t : ℝ) / (n : ℝ) ≤ 1 := by
    by_cases hn : n = 0
    · subst hn; simp
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      exact Nat.cast_le.mpr ht
  nlinarith [(hst j).1, W.L_nonneg]

lemma boxGame_reorg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K n t : ℕ} {R : ℝ} (hR : 0 ≤ R) {st : GameState K}
    (hst : BoxGame W K n R t st) (reorg : ReorgMove K st) :
    BoxGame W K n R t reorg.next := by
  intro j
  have hv := reorg.valid j
  have hp := hst (reorg.parent j)
  cases h1 : reorg.next.recs[j] with
  | cloud x' s' =>
    cases h0 : st.recs[reorg.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv hp ⊢
      rcases hv with ⟨rfl, rfl⟩
      exact hp
    | atom _ => simp [h1, h0] at hv
  | atom x' =>
    cases h0 : st.recs[reorg.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv hp ⊢
      subst hv
      exact ⟨hp.1, hp.2.1, by simpa [Record.rate] using hR⟩
    | atom x =>
      simp only [h1, h0] at hv hp ⊢
      subst hv
      exact ⟨hp.1, hp.2.1, by simpa [Record.rate] using hR⟩

lemma boxGame_update {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K n t : ℕ} (hn : 0 < n)
    {R : ℝ} (hR : 0 ≤ R) {st : GameState K} (hst : BoxGame W K n R t st)
    {assign : MinAssign X st} (upd : UpdateMove W K (1 / (n : ℝ)) st assign) :
    BoxGame W K n R (t + 1) upd.next := by
  intro j
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hEq : -(((t + 1 : ℕ) : ℝ) / (n : ℝ)) * W.L =
      -((t : ℝ) / (n : ℝ)) * W.L - (1 / (n : ℝ)) * W.L := by
    push_cast; field_simp [hnR.ne']; ring
  have hv := upd.valid j
  have hp := hst (upd.parent j)
  cases h1 : upd.next.recs[j] with
  | cloud x' s' =>
    cases h0 : st.recs[upd.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv hp ⊢
      rcases hv with ⟨hb0, _, _, hx', hs'⟩
      have hF := F_gain_bounds W hpos (assign.cloudDist (upd.parent j)) upd.Q hb0
      dsimp [Record.score, Record.rate] at hp ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [hEq, hx']; nlinarith [hp.1, hF.1]
      · rw [hx']; nlinarith [hp.2.1, hF.2]
      · rw [hs']; nlinarith [hp.2.2]
    | atom _ => simp [h1, h0] at hv
  | atom x' =>
    cases h0 : st.recs[upd.parent j] with
    | cloud _ _ => simp [h1, h0] at hv
    | atom x =>
      simp only [h1, h0] at hv hp ⊢
      have hlog_lo : -W.L ≤ ∑ y : Y, upd.Q y * Real.log (W.prob (assign.atomInput (upd.parent j)) y) := by
        calc -W.L = ∑ y : Y, upd.Q y * (-W.L) := by rw [← Finset.sum_mul, upd.Q.sum_eq_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum (fun y _ =>
              mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos _ y)) (upd.Q.nonneg y))
      have hlog_hi : ∑ y : Y, upd.Q y * Real.log (W.prob (assign.atomInput (upd.parent j)) y) ≤ 0 :=
        Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (upd.Q.nonneg y) (W.log_prob_le_zero _ y))
      dsimp [Record.score, Record.rate] at hp ⊢
      refine ⟨?_, ?_, hR⟩
      · rw [hEq, hv]; nlinarith [hp.1, hlog_lo]
      · rw [hv]; nlinarith [hp.2.1, hlog_hi]

/-- Uniform real-tree upper bound on `BoxReal` via `T_n_iter_le_totalMass` (Red-Team Finding #4). -/
lemma real_iter_le_rate_of_box {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {n M t k : ℕ} (hn : 0 < n) (hM : 2 ≤ M)
    {v : Fin M → ℝ} (hv : BoxReal W n M t v) :
    (T_n W n M)^[k] (g_n n M) v ≤ Real.log (M : ℝ) / (n : ℝ) :=
  (T_n_iter_le_totalMass W hpos hn hM k v).trans
    (totalMass_le_log_div hn (by omega) (fun i => (hv i).2))

/-- Uniform game lower bound `-W.L ≤ V_k(st)` on `BoxGame` when `t + k = n`. -/
lemma gameVal_ge_neg_L_of_box {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {K n t k : ℕ} (hn : 0 < n) (htk : t + k = n)
    {R : ℝ} {st : GameState K} (hst : BoxGame W K n R t st) :
    -W.L ≤ gameVal W K (List.replicate k (1 / (n : ℝ))) st := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnn : ∀ r ∈ List.replicate k ((1 : ℝ) / (n : ℝ)), 0 ≤ r := by
    intro r hr; rw [(List.mem_replicate.mp hr).2]; positivity
  have hbd := (gameVal_bounds W hpos K (List.replicate k (1 / (n : ℝ))) hnn st).1
  have hmin : -((t : ℝ) / (n : ℝ)) * W.L ≤ st.minScore := by
    rw [GameState.le_minScore_iff]
    intro j; exact (hst j).1
  have hsum : (List.replicate k ((1 : ℝ) / (n : ℝ))).sum = (k : ℝ) / (n : ℝ) := by
    rw [List.sum_replicate, nsmul_eq_mul, mul_one_div]
  rw [hsum] at hbd
  have hcomb : -((t : ℝ) / (n : ℝ)) * W.L - (k : ℝ) / (n : ℝ) * W.L = -W.L := by
    have htkR : (t : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast htk
    have hdiv : ((t : ℝ) + (k : ℝ)) / (n : ℝ) = 1 := by rw [htkR, div_self hnR.ne']
    calc -((t : ℝ) / (n : ℝ)) * W.L - (k : ℝ) / (n : ℝ) * W.L
        = -(((t : ℝ) + (k : ℝ)) / (n : ℝ)) * W.L := by ring
      _ = -W.L := by rw [hdiv]; ring
  linarith

/-! ### 2. Elementary Analytic Helpers and Cumulative-Mass Rounding -/

lemma exp_le_one_add_two {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    Real.exp η ≤ 1 + 2 * η := by
  have h1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hpos : 0 < 1 - η := by linarith
  have h2 : Real.exp η = (Real.exp (-η))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [h2]
  have h3 : (Real.exp (-η))⁻¹ ≤ (1 - η)⁻¹ := inv_anti₀ hpos h1
  have h4 : (1 - η)⁻¹ ≤ 1 + 2 * η := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  exact h3.trans h4

/-- Elementary bound `0 ≤ -(u * log u) ≤ 2 * √u` on `(0, 1]` (zero asymptotics imports). -/
lemma neg_mul_log_le_two_sqrt {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ -(u * Real.log u) ∧ -(u * Real.log u) ≤ 2 * Real.sqrt u := by
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  constructor
  · nlinarith
  · have h1 : Real.log (1 / Real.sqrt u) ≤ 1 / Real.sqrt u - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq)
    have hlog_sq : Real.log u = 2 * Real.log (Real.sqrt u) := by
      have hmul : u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu0.le).symm
      conv_lhs => rw [hmul]
      rw [Real.log_mul hsq.ne' hsq.ne']; ring
    have hinv : Real.log (1 / Real.sqrt u) = -Real.log (Real.sqrt u) := by
      rw [one_div, Real.log_inv]
    have hbound : -Real.log u ≤ 2 / Real.sqrt u := by
      rw [hinv] at h1
      have h2 : 2 * (1 / Real.sqrt u) = 2 / Real.sqrt u := by ring
      linarith [hlog_sq]
    have hmul := mul_le_mul_of_nonneg_left hbound hu0.le
    have hrhs : u * (2 / Real.sqrt u) = 2 * Real.sqrt u := by
      have hsq2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
      field_simp [hsq.ne']
      linarith
    linarith

/-- Continuity of the zero-extended entropy kernel `u ↦ if u ≤ 0 then 0 else u * log u` on `ℝ`. -/
lemma continuous_mul_log_zero :
    Continuous (fun u : ℝ => if u ≤ 0 then (0 : ℝ) else u * Real.log u) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rcases lt_trichotomy u₀ 0 with hu | rfl | hu
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hu] with u hu'
    simp [hu'.le]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let δ : ℝ := min 1 ((ε / 3) ^ 2)
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    refine ⟨δ, hδ, ?_⟩
    intro u hu
    simp only [le_refl, ↓reduceIte, dist_zero_right] at hu ⊢
    by_cases hle : u ≤ 0
    · simp [hle, hε]
    · push Not at hle
      have hu_lt : u < δ := by rwa [Real.norm_eq_abs, abs_of_pos hle] at hu
      have hu1 : u ≤ 1 := (hu_lt.trans_le (min_le_left _ _)).le
      have hu2 : u < (ε / 3) ^ 2 := hu_lt.trans_le (min_le_right _ _)
      have hbd := neg_mul_log_le_two_sqrt hle hu1
      have hsqrt : Real.sqrt u < ε / 3 := by
        rw [Real.sqrt_lt' (by linarith)]
        exact hu2
      have hnot : ¬ (u ≤ 0) := not_le_of_gt hle
      simp only [hnot, ↓reduceIte, Real.norm_eq_abs]
      have habs : |u * Real.log u| = -(u * Real.log u) := abs_of_nonpos (by linarith [hbd.1])
      rw [habs]
      linarith [hbd.2]
  · have hc : ContinuousAt (fun u : ℝ => u * Real.log u) u₀ :=
      continuousAt_id.mul (Real.continuousAt_log hu.ne')
    refine hc.congr ?_
    filter_upwards [Ioi_mem_nhds hu] with u hu'
    have hnot : ¬ (u ≤ 0) := not_le_of_gt hu'
    simp [hnot]

/-- Uniform `π`-Lipschitz bound for `ell` valid down to `q ≥ 1 / 2` (CV §6). -/
lemma abs_ell_sub_pi_le_half {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π₁ π₂ : Simplex X)
    {q : ℝ} (hq : 1 / 2 ≤ q) (y : Y) :
    |ell W π₁ q y - ell W π₂ q y| ≤ W.L * Real.exp (2 * W.L) * ∑ a : X, |π₁ a - π₂ a| := by
  have hqp : 0 < q := by linarith
  let S₁ := ∑ a : X, π₁ a * (W.prob a y) ^ (1 / q)
  let S₂ := ∑ a : X, π₂ a * (W.prob a y) ^ (1 / q)
  have hS_lo : ∀ (π : Simplex X), Real.exp (-(2 * W.L)) ≤ ∑ a : X, π a * (W.prob a y) ^ (1 / q) := by
    intro π
    calc Real.exp (-(2 * W.L))
        = ∑ a : X, π a * Real.exp (-(2 * W.L)) := by rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
      _ ≤ ∑ a : X, π a * (W.prob a y) ^ (1 / q) := by
          apply Finset.sum_le_sum; intro a _
          apply mul_le_mul_of_nonneg_left _ (π.nonneg a)
          rw [Real.rpow_def_of_pos (hpos a y)]
          apply Real.exp_le_exp.mpr
          have hlog_lo : -W.L ≤ Real.log (W.prob a y) := W.neg_L_le_log (hpos a y)
          have hlog_hi : Real.log (W.prob a y) ≤ 0 := W.log_prob_le_zero a y
          have hinv_le : 1 / q ≤ 2 := (div_le_iff₀ hqp).mpr (by linarith)
          have h1 : Real.log (W.prob a y) * 2 ≤ Real.log (W.prob a y) * (1 / q) :=
            mul_le_mul_of_nonpos_left hinv_le hlog_hi
          linarith
  have hS1_lo : Real.exp (-(2 * W.L)) ≤ S₁ := hS_lo π₁
  have hS2_lo : Real.exp (-(2 * W.L)) ≤ S₂ := hS_lo π₂
  have hlog_lip : |Real.log S₁ - Real.log S₂| ≤ Real.exp (2 * W.L) * |S₁ - S₂| := by
    have hone : ∀ {u v : ℝ}, Real.exp (-(2 * W.L)) ≤ u → Real.exp (-(2 * W.L)) ≤ v →
        Real.log u - Real.log v ≤ Real.exp (2 * W.L) * |u - v| := by
      intro u v hu hv
      have hup : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
      have hvp : 0 < v := lt_of_lt_of_le (Real.exp_pos _) hv
      have h1 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hup hvp)
      rw [Real.log_div hup.ne' hvp.ne'] at h1
      have h2 : u / v - 1 = (u - v) / v := by field_simp [hvp.ne']
      rw [h2] at h1
      have h3 : (u - v) / v ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hvp.le
      have h4 : |u - v| / v ≤ |u - v| / Real.exp (-(2 * W.L)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (Real.exp_pos _) hv
      have h5 : |u - v| / Real.exp (-(2 * W.L)) = Real.exp (2 * W.L) * |u - v| := by
        rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
      linarith
    rw [abs_le]
    constructor
    · have h := hone hS2_lo hS1_lo
      rw [abs_sub_comm] at h; linarith
    · exact hone hS1_lo hS2_lo
  have hS_diff : S₁ - S₂ = ∑ a : X, (π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1) := by
    have h1 : ∀ a : X, (π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1) =
        π₁ a * (W.prob a y) ^ (1 / q) - π₂ a * (W.prob a y) ^ (1 / q) - (π₁ a - π₂ a) := fun a => by ring
    simp_rw [h1, Finset.sum_sub_distrib, π₁.sum_eq_one, π₂.sum_eq_one, sub_self, sub_zero]
    rfl
  have hterm_bd : ∀ a : X, |(W.prob a y) ^ (1 / q) - 1| ≤ W.L / q := by
    intro a
    rw [Real.rpow_def_of_pos (hpos a y)]
    have hle1 : Real.exp (Real.log (W.prob a y) * (1 / q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (W.log_prob_le_zero a y) (by positivity))
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    have hexp := Real.add_one_le_exp (Real.log (W.prob a y) * (1 / q))
    have hlog_lo : -(W.L / q) ≤ Real.log (W.prob a y) * (1 / q) := by
      rw [← neg_div, mul_one_div]
      exact div_le_div_of_nonneg_right (W.neg_L_le_log (hpos a y)) hqp.le
    linarith
  have hS_abs : |S₁ - S₂| ≤ (W.L / q) * ∑ a : X, |π₁ a - π₂ a| := by
    rw [hS_diff]
    calc |∑ a : X, (π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1)|
        ≤ ∑ a : X, |(π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : X, |π₁ a - π₂ a| * (W.L / q) := by
          apply Finset.sum_le_sum; intro a _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hterm_bd a) (abs_nonneg _)
      _ = (W.L / q) * ∑ a : X, |π₁ a - π₂ a| := by rw [← Finset.sum_mul, mul_comm]
  unfold ell
  change |q * Real.log S₁ - q * Real.log S₂| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos hqp]
  have h1 := mul_le_mul_of_nonneg_left hlog_lip hqp.le
  have h2 := mul_le_mul_of_nonneg_left hS_abs (mul_nonneg hqp.le (Real.exp_pos (2 * W.L)).le)
  have hEq : q * Real.exp (2 * W.L) * ((W.L / q) * ∑ a : X, |π₁ a - π₂ a|) =
      W.L * Real.exp (2 * W.L) * ∑ a : X, |π₁ a - π₂ a| := by field_simp [hqp.ne']
  linarith

/-- Quadratic upper bound for `psi η (t + δ) - psi η t` when `δ ≥ 0`. -/
lemma psi_add_le {η t δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ : 0 ≤ δ) :
    psi η (t + δ) - psi η t ≤ q_deriv η t * δ + (1 / η ^ 4) * δ ^ 2 := by
  let M : ℝ := q_deriv η t + (1 / η ^ 4) * δ
  let g : ℝ → ℝ := fun u => psi η u - M * u
  have hg_d : ∀ u, HasDerivAt g (q_deriv η u - M) u :=
    fun u => (psi_hasDerivAt hη0 hη1 u).fun_sub (by simpa using (hasDerivAt_id u).const_mul M)
  have hg_anti : AntitoneOn g (Set.Icc t (t + δ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t (t + δ))
    · exact (continuous_iff_continuousAt.mpr (fun u => (hg_d u).continuousAt)).continuousOn
    · exact fun u _ => (hg_d u).differentiableAt.differentiableWithinAt
    · intro u hu
      have hus : u ∈ Set.Icc t (t + δ) := interior_subset hu
      rw [(hg_d u).deriv]
      have hlip := q_deriv_lipschitz hη0 hη1 u t
      have habs : |u - t| = u - t := abs_of_nonneg (by linarith [hus.1])
      rw [habs] at hlip
      have hq_diff : q_deriv η u - q_deriv η t ≤ (1 / η) ^ 2 / η ^ 2 * (u - t) :=
        (le_abs_self _).trans hlip
      have hconst : (1 / η) ^ 2 / η ^ 2 = 1 / η ^ 4 := by field_simp [hη0.ne']
      rw [hconst] at hq_diff
      have hle_d : (1 / η ^ 4) * (u - t) ≤ (1 / η ^ 4) * δ :=
        mul_le_mul_of_nonneg_left (by linarith [hus.2]) (by positivity)
      dsimp [M]; linarith
  have hle := hg_anti (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp [g, M] at hle
  linarith

/-- Virtual rank-barrier dominance over the average-group formula when `0 ≤ r < η^2` (CV §5). -/
lemma avg_le_psi_of_small_rate {η s r : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hr : r < η ^ 2) :
    (1 / η) * s - 3 * η ≤ psi η (s - r) := by
  have h1 := psi_ge_linear hη0 hη1 (s - r)
  have h2 : (1 / η) * η ^ 2 = η := by field_simp [hη0.ne']
  have h3 : (1 / η) * r < η := by
    have hmul := mul_lt_mul_of_pos_left hr (one_div_pos.mpr hη0)
    linarith
  linarith

/-- Replacing ALL indices with `q k = ExtPrice.finite 1` by pure rows without increasing `multiLogSumExp`. -/
lemma multiLogSumExp_pure_all_ones {X Y ι : Type*}
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype ι] [DecidableEq ι]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (lam : Simplex ι)
    (q : ι → ExtPrice) (pis : ι → Simplex X) :
    ∃ (pis' : ι → Simplex X) (a_pure : ι → X),
      multiLogSumExp W lam q pis' ≤ multiLogSumExp W lam q pis ∧
      (∀ j, q j ≠ ExtPrice.finite 1 → pis' j = pis j) ∧
      (∀ j, q j = ExtPrice.finite 1 → pis' j = Simplex.pure (a_pure j)) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have haux : ∀ (S : Finset ι), (∀ j ∈ S, q j = ExtPrice.finite 1) →
      ∃ (pis' : ι → Simplex X) (a_pure : ι → X),
        multiLogSumExp W lam q pis' ≤ multiLogSumExp W lam q pis ∧
        (∀ j, j ∉ S → pis' j = pis j) ∧
        (∀ j, j ∈ S → pis' j = Simplex.pure (a_pure j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨pis, fun _ => x₀, le_rfl, fun _ _ => rfl, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | @insert j₀ S hj₀ ih =>
      intro hS
      obtain ⟨pis₁, a₁, hle₁, hout₁, hin₁⟩ := ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
      obtain ⟨a₀, hle₀⟩ := multiLogSumExp_pure_at_one W hpos lam q pis₁ (hS j₀ (Finset.mem_insert_self j₀ S))
      refine ⟨Function.update pis₁ j₀ (Simplex.pure a₀), Function.update a₁ j₀ a₀,
        hle₀.trans hle₁, ?_, ?_⟩
      · intro j hj
        have hne : j ≠ j₀ := fun h => hj (h ▸ Finset.mem_insert_self j₀ S)
        have hnotS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
        rw [Function.update_of_ne hne]
        exact hout₁ j hnotS
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · simp
        · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hjS)
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          exact hin₁ j hjS
  let S₁ : Finset ι := Finset.univ.filter (fun j => q j = ExtPrice.finite 1)
  obtain ⟨pis', a_pure, hle, hout, hin⟩ := haux S₁ (fun j hj => (Finset.mem_filter.mp hj).2)
  refine ⟨pis', a_pure, hle, ?_, ?_⟩
  · intro j hj
    exact hout j (by simp [S₁, hj])
  · intro j hj
    exact hin j (by simp [S₁, hj])

/-- **1D Cumulative-Mass Rounding Lemma (`cumulative_round`)**:
    Given weights `0 ≤ w i ≤ δ` on a finset `S` with total mass `W_tot = ∑_{i ∈ S} w i`,
    and any target simplex `π : Simplex X`, there is a deterministic assignment `f : α → X`
    whose bin mass differs from `W_tot * π x` by at most `δ` for EVERY `x : X`. -/
lemma cumulative_round {α X : Type*} [DecidableEq α] [Fintype X] [Nonempty X] [DecidableEq X]
    (S : Finset α) (w : α → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw_nn : ∀ i ∈ S, 0 ≤ w i) (hw_le : ∀ i ∈ S, w i ≤ δ) (π : Simplex X) :
    ∃ f : α → X, ∀ x : X,
      |(∑ i ∈ S.filter (fun i => f i = x), w i) - (∑ i ∈ S, w i) * π x| ≤ δ := by
  classical
  let L : List α := S.toList
  let m : ℕ := L.length
  let Kx : ℕ := Fintype.card X
  have hKx : 0 < Kx := Fintype.card_pos
  let eX : Fin Kx ≃ X := (Fintype.equivFin X).symm
  let W_tot : ℝ := ∑ i ∈ S, w i
  have hW_nn : 0 ≤ W_tot := Finset.sum_nonneg hw_nn
  -- Prefix sums of `w` along `L` (indexed `0 .. m`).
  let C : ℕ → ℝ := fun r => ∑ j ∈ Finset.range r, if h : j < m then w (L[j]'h) else 0
  have hC_zero : C 0 = 0 := by simp [C]
  have hC_step : ∀ (r : ℕ) (hr : r < m), C (r + 1) = C r + w (L[r]'hr) := by
    intro r hr
    dsimp [C]
    rw [Finset.sum_range_succ]
    simp only [hr, ↓reduceDIte]
  have hC_mono : Monotone C := by
    apply monotone_nat_of_le_succ
    intro r
    dsimp [C]
    rw [Finset.sum_range_succ]
    split_ifs with hr
    · have hmem : L[r]'hr ∈ S := Finset.mem_toList.mp (List.getElem_mem hr)
      linarith [hw_nn _ hmem]
    · linarith
  have hnodup : L.Nodup := Finset.nodup_toList S
  have hC_m : C m = W_tot := by
    dsimp [C, W_tot]
    have h1 : (∑ j ∈ Finset.range m, if h : j < m then w (L[j]'h) else 0) =
        ∑ j : Fin m, w (L[j]) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then w (L[j]'h) else 0) m]
      apply Finset.sum_congr rfl; intro j _; simp [j.2]
    rw [h1]
    apply Finset.sum_nbij (fun j : Fin m => L[j])
    · intro j _; exact Finset.mem_toList.mp (List.getElem_mem j.2)
    · intro j₁ _ j₂ _ heq
      have h1' : L.idxOf L[j₁] = j₁.1 := List.Nodup.idxOf_getElem hnodup j₁.1 j₁.2
      have h2' : L.idxOf L[j₂] = j₂.1 := List.Nodup.idxOf_getElem hnodup j₂.1 j₂.2
      exact Fin.ext (by rw [← h1', ← h2']; exact congr_arg (fun a => L.idxOf a) heq)
    · intro a ha
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr ha)
      exact ⟨j, Finset.mem_univ j, hj⟩
    · intro _ _; rfl
  -- Cumulative target masses `T b = W_tot * ∑ c < b, π (eX c)` for `b ≤ Kx`.
  let T : ℕ → ℝ := fun b => W_tot * ∑ c ∈ Finset.range b, if h : c < Kx then π (eX ⟨c, h⟩) else 0
  have hT_zero : T 0 = 0 := by simp [T]
  have hT_Kx : T Kx = W_tot := by
    dsimp [T]
    have h1 : (∑ c ∈ Finset.range Kx, if h : c < Kx then π (eX ⟨c, h⟩) else 0) =
        ∑ c : Fin Kx, π (eX c) := by
      rw [← Fin.sum_univ_eq_sum_range (fun c => if h : c < Kx then π (eX ⟨c, h⟩) else 0) Kx]
      apply Finset.sum_congr rfl; intro c _; simp [c.2]
    rw [h1, Equiv.sum_comp eX (fun x => π x), π.sum_eq_one, mul_one]
  have hT_step : ∀ (b : ℕ) (hb : b < Kx), T (b + 1) - T b = W_tot * π (eX ⟨b, hb⟩) := by
    intro b hb
    dsimp [T]
    rw [Finset.sum_range_succ]
    simp only [hb, ↓reduceDIte]
    ring
  have hT_mono : Monotone T := by
    apply monotone_nat_of_le_succ
    intro b
    dsimp [T]
    rw [Finset.sum_range_succ]
    have hterm : 0 ≤ if h : b < Kx then π (eX ⟨b, h⟩) else 0 := by
      split_ifs with hb
      · exact π.nonneg _
      · exact le_rfl
    nlinarith
  -- Cutpoints `cut b`: smallest `r ≤ m` with `T b ≤ C r`, forced to `m` at `b = Kx`.
  have hex_r : ∀ b, b ≤ Kx → ∃ r : ℕ, r ≤ m ∧ T b ≤ C r := fun b hb =>
    ⟨m, le_rfl, by rw [hC_m, ← hT_Kx]; exact hT_mono hb⟩
  let cut : ℕ → ℕ := fun b =>
    if hb : b < Kx then
      Nat.find (hex_r b hb.le)
    else m
  have hcut_zero : cut 0 = 0 := by
    dsimp [cut]
    simp only [hKx, ↓reduceDIte]
    exact Nat.le_zero.mp (Nat.find_min' _ ⟨Nat.zero_le m, by rw [hT_zero, hC_zero]⟩)
  have hcut_Kx : cut Kx = m := by simp [cut]
  have hcut_le_m : ∀ b, cut b ≤ m := by
    intro b; dsimp [cut]; split_ifs with hb
    · exact (Nat.find_spec (hex_r b hb.le)).1
    · exact le_rfl
  have hcut_mono : Monotone cut := by
    intro b₁ b₂ h12
    dsimp [cut]
    split_ifs with h1 h2
    · exact Nat.find_min' (hex_r b₁ h1.le)
        ⟨(Nat.find_spec (hex_r b₂ h2.le)).1,
         (hT_mono h12).trans (Nat.find_spec (hex_r b₂ h2.le)).2⟩
    · exact (Nat.find_spec (hex_r b₁ h1.le)).1
    · omega
    · exact le_rfl
  have hcut_err : ∀ b, b ≤ Kx → 0 ≤ C (cut b) - T b ∧ C (cut b) - T b ≤ δ := by
    intro b hb
    rcases eq_or_lt_of_le hb with rfl | hlt
    · rw [hcut_Kx, hC_m, hT_Kx, sub_self]; exact ⟨le_rfl, hδ⟩
    · have hcut_eq : cut b = Nat.find (hex_r b hb) := by simp [cut, hlt]
      have hspec := Nat.find_spec (hex_r b hb)
      rw [hcut_eq]
      refine ⟨sub_nonneg.mpr hspec.2, ?_⟩
      cases hr : Nat.find (hex_r b hb) with
      | zero =>
        rw [hC_zero]
        have hTnn : 0 ≤ T b := by rw [← hT_zero]; exact hT_mono (Nat.zero_le b)
        linarith
      | succ r' =>
        have hr_lt : r' < m := by have := hspec.1; omega
        have hnot : ¬ (r' ≤ m ∧ T b ≤ C r') := Nat.find_min (hex_r b hb) (by omega)
        have hlt_prev : C r' < T b := by
          by_contra hge; push Not at hge; exact hnot ⟨hr_lt.le, hge⟩
        rw [hC_step r' hr_lt]
        have hmem : L[r']'hr_lt ∈ S := Finset.mem_toList.mp (List.getElem_mem hr_lt)
        linarith [hw_le _ hmem]
  -- For each index `j < m`, find the unique bin `b < Kx` with `cut b ≤ j < cut (b + 1)`.
  have hex_bin : ∀ j, j < m → ∃ b : ℕ, b < Kx ∧ j < cut (b + 1) := by
    intro j hj
    refine ⟨Kx - 1, Nat.sub_lt hKx zero_lt_one, ?_⟩
    have hsucc : Kx - 1 + 1 = Kx := Nat.sub_add_cancel hKx
    rw [hsucc, hcut_Kx]; exact hj
  let binOfIdx : (j : ℕ) → j < m → Fin Kx := fun j hj =>
    ⟨Nat.find (hex_bin j hj), (Nat.find_spec (hex_bin j hj)).1⟩
  have hbin_iff : ∀ (j : ℕ) (hj : j < m) (b : Fin Kx),
      binOfIdx j hj = b ↔ cut b.1 ≤ j ∧ j < cut (b.1 + 1) := by
    intro j hj b
    constructor
    · intro h
      have hb_eq : Nat.find (hex_bin j hj) = b.1 := congr_arg Fin.val h
      refine ⟨?_, ?_⟩
      · cases hb0 : b.1 with
        | zero => rw [hcut_zero]; exact Nat.zero_le j
        | succ b' =>
          have hnot : ¬ (b' < Kx ∧ j < cut (b' + 1)) :=
            Nat.find_min (hex_bin j hj) (by omega)
          have hb'lt : b' < Kx := by omega
          by_contra hlt_c
          push Not at hlt_c
          exact hnot ⟨hb'lt, hlt_c⟩
      · have hs := (Nat.find_spec (hex_bin j hj)).2
        rwa [hb_eq] at hs
    · rintro ⟨hlo, hhi⟩
      apply Fin.ext
      dsimp [binOfIdx]
      apply le_antisymm
      · exact Nat.find_min' (hex_bin j hj) ⟨b.2, hhi⟩
      · by_contra hlt
        push Not at hlt
        have hspec := (Nat.find_spec (hex_bin j hj)).2
        have hle_c : cut (Nat.find (hex_bin j hj) + 1) ≤ cut b.1 :=
          hcut_mono (Nat.succ_le_of_lt hlt)
        omega
  -- Define `f : α → X` on `S` via position in `L`, default `eX ⟨0, hKx⟩` outside `S`.
  let f : α → X := fun a =>
    if ha : a ∈ S then
      let idx := L.idxOf a
      if hidx : idx < m then eX (binOfIdx idx hidx) else eX ⟨0, hKx⟩
    else eX ⟨0, hKx⟩
  have hf_get : ∀ (j : Fin m), f (L[j]) = eX (binOfIdx j.1 j.2) := by
    intro j
    have hmem : L[j] ∈ S := Finset.mem_toList.mp (List.getElem_mem j.2)
    have hidx : L.idxOf (L[j]) = j.1 := List.Nodup.idxOf_getElem hnodup j.1 j.2
    change (if ha : L[j] ∈ S then
        if hidx' : L.idxOf L[j] < m then eX (binOfIdx (L.idxOf L[j]) hidx') else eX ⟨0, hKx⟩
      else eX ⟨0, hKx⟩) = eX (binOfIdx j.1 j.2)
    simp only [hmem, ↓reduceDIte]
    split_ifs with hlt'
    · congr 1
      have hdep : ∀ (k : ℕ) (hk : k < m), k = j.1 → binOfIdx k hk = binOfIdx j.1 j.2 := by
        rintro _ _ rfl; rfl
      exact hdep _ hlt' hidx
    · omega
  refine ⟨f, ?_⟩
  intro x
  let b : Fin Kx := eX.symm x
  have hbx : eX b = x := eX.apply_symm_apply x
  -- Rewrite the filtered sum over `S` as `C (cut (b + 1)) - C (cut b)`.
  have hsum_eq : ∑ i ∈ S.filter (fun i => f i = x), w i = C (cut (b.1 + 1)) - C (cut b.1) := by
    have hbij : ∑ i ∈ S.filter (fun i => f i = x), w i =
        ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => cut b.1 ≤ j.1 ∧ j.1 < cut (b.1 + 1)),
          w (L[j]) := by
      symm
      apply Finset.sum_nbij (fun j : Fin m => L[j])
      · intro j hj
        have hbounds := (Finset.mem_filter.mp hj).2
        have hmem : L[j] ∈ S := Finset.mem_toList.mp (List.getElem_mem j.2)
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        rw [hf_get j, (hbin_iff j.1 j.2 b).mpr hbounds, hbx]
      · intro j₁ _ j₂ _ heq
        have h1 : L.idxOf L[j₁] = j₁.1 := List.Nodup.idxOf_getElem hnodup j₁.1 j₁.2
        have h2 : L.idxOf L[j₂] = j₂.1 := List.Nodup.idxOf_getElem hnodup j₂.1 j₂.2
        exact Fin.ext (by rw [← h1, ← h2]; exact congr_arg (fun a => L.idxOf a) heq)
      · intro a ha
        have haS : a ∈ S := (Finset.mem_filter.mp ha).1
        have hfa : f a = x := (Finset.mem_filter.mp ha).2
        have haL : a ∈ L := Finset.mem_toList.mpr haS
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp haL
        have hget : L[j] = a := hj
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hget⟩
        have hfj : f (L[j]) = x := by rw [hget]; exact hfa
        rw [hf_get j, ← hbx] at hfj
        exact (hbin_iff j.1 j.2 b).mp (eX.injective hfj)
      · intro _ _; rfl
    rw [hbij]
    have hico : (∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => cut b.1 ≤ j.1 ∧ j.1 < cut (b.1 + 1)),
          w (L[j])) =
        ∑ r ∈ Finset.Ico (cut b.1) (cut (b.1 + 1)), if h : r < m then w (L[r]'h) else 0 := by
      apply Finset.sum_nbij (fun j : Fin m => j.1)
      · intro j hj
        have hb' := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Ico.mpr hb'
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro r hr
        have hrb := Finset.mem_Ico.mp hr
        have hrm : r < m := lt_of_lt_of_le hrb.2 (hcut_le_m (b.1 + 1))
        exact ⟨⟨r, hrm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb⟩, rfl⟩
      · intro j _; simp [j.2]
    rw [hico]
    have hle_cut : cut b.1 ≤ cut (b.1 + 1) := hcut_mono (Nat.le_succ b.1)
    rw [Finset.sum_Ico_eq_sub _ hle_cut]
  rw [hsum_eq]
  have hstep_T : W_tot * π x = T (b.1 + 1) - T b.1 := by
    have h := hT_step b.1 b.2
    have hbx' : eX ⟨b.1, b.2⟩ = x := hbx
    rw [hbx'] at h
    exact h.symm
  change |(C (cut (b.1 + 1)) - C (cut b.1)) - W_tot * π x| ≤ δ
  rw [hstep_T]
  have he1 := hcut_err b.1 b.2.le
  have he2 := hcut_err (b.1 + 1) (Nat.succ_le_of_lt b.2)
  have hre : (C (cut (b.1 + 1)) - C (cut b.1)) - (T (b.1 + 1) - T b.1) =
      (C (cut (b.1 + 1)) - T (b.1 + 1)) - (C (cut b.1) - T b.1) := by ring
  rw [hre, abs_le]
  constructor <;> linarith

/-! ### 3. Unified Group Barrier Calculus (`GroupMode`), `CVAssign`, and `Phi_CV` -/

/-- Unified group mode covering both rank groups (`psi(s - r) - y`) and average groups (`P s - 3η - y`),
    shared by `cvCoordD` (§1–§4) and the virtual upper bound `D_plus` (§5). -/
inductive GroupMode where
  | rank (y r : ℝ) : GroupMode
  | avg (y : ℝ) : GroupMode

noncomputable def groupF (η : ℝ) : GroupMode → ℝ → ℝ
  | .rank y r, s => psi η (s - r) - y
  | .avg y, s => (1 / η) * s - 3 * η - y

noncomputable def groupFDeriv (η : ℝ) : GroupMode → ℝ → ℝ
  | .rank _ r, s => q_deriv η (s - r)
  | .avg _, _ => 1 / η

/-- Zero-extended coordinate function `D_m(u) = u * f_m(-ln u / n)` for `u > 0`, `0` for `u ≤ 0`. -/
noncomputable def groupD (η : ℝ) (n : ℕ) (m : GroupMode) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else u * groupF η m (-Real.log u / (n : ℝ))

/-- Derivative `D_m'(u) = f_m(s) - f_m'(s) / n` at `u > 0` (`s = -ln u / n`). -/
noncomputable def groupD_deriv (η : ℝ) (n : ℕ) (m : GroupMode) (u : ℝ) : ℝ :=
  let s := -Real.log u / (n : ℝ)
  groupF η m s - groupFDeriv η m s / (n : ℝ)

lemma groupF_hasDerivAt {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (m : GroupMode) (s : ℝ) :
    HasDerivAt (groupF η m) (groupFDeriv η m s) s := by
  cases m with
  | rank y r =>
    have h1 : HasDerivAt (fun t => t - r) 1 s := (hasDerivAt_id s).sub_const r
    have h2 := HasDerivAt.comp s (psi_hasDerivAt hη0 hη1 (s - r)) h1
    have h3 := h2.sub_const y
    convert h3 using 1
    · funext x; rfl
    · unfold groupFDeriv; ring
  | avg y =>
    have h1 : HasDerivAt (fun t => (1 / η) * t) (1 / η) s := by
      simpa using (hasDerivAt_id s).const_mul (1 / η)
    have h2 := (h1.sub_const (3 * η)).sub_const y
    convert h2 using 1
    · funext x; rfl
    · rfl

lemma groupFDeriv_bounds {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (m : GroupMode) (s : ℝ) :
    1 ≤ groupFDeriv η m s ∧ groupFDeriv η m s ≤ 1 / η := by
  cases m with
  | rank _ r => exact q_deriv_bounds hη0 hη1 (s - r)
  | avg _ =>
    have hP : 1 < 1 / η := (one_lt_div hη0).mpr hη1
    exact ⟨hP.le, le_rfl⟩

lemma groupFDeriv_mono {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (m : GroupMode) :
    Monotone (groupFDeriv η m) := by
  intro s₁ s₂ h12
  cases m with
  | rank _ r => exact q_deriv_mono hη0 hη1 (by linarith)
  | avg _ => exact le_rfl

lemma groupFDeriv_lipschitz {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (m : GroupMode) (s₁ s₂ : ℝ) :
    |groupFDeriv η m s₁ - groupFDeriv η m s₂| ≤ (1 / η ^ 4) * |s₁ - s₂| := by
  cases m with
  | rank _ r =>
    have h := q_deriv_lipschitz hη0 hη1 (s₁ - r) (s₂ - r)
    have hconst : (1 / η) ^ 2 / η ^ 2 = 1 / η ^ 4 := by field_simp [hη0.ne']
    have hsub : (s₁ - r) - (s₂ - r) = s₁ - s₂ := by ring
    rw [hconst, hsub] at h
    exact h
  | avg _ =>
    simp only [groupFDeriv, sub_self, abs_zero]
    positivity

lemma groupF_lipschitz {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (m : GroupMode) (s₁ s₂ : ℝ) :
    |groupF η m s₁ - groupF η m s₂| ≤ (1 / η) * |s₁ - s₂| := by
  cases m with
  | rank y r =>
    have h := psi_lipschitz hη0 hη1 (s₁ - r) (s₂ - r)
    have hsub1 : (psi η (s₁ - r) - y) - (psi η (s₂ - r) - y) = psi η (s₁ - r) - psi η (s₂ - r) := by ring
    have hsub2 : (s₁ - r) - (s₂ - r) = s₁ - s₂ := by ring
    rw [hsub2] at h
    rw [groupF, groupF, hsub1]
    exact h
  | avg y =>
    have hsub : ((1 / η) * s₁ - 3 * η - y) - ((1 / η) * s₂ - 3 * η - y) = (1 / η) * (s₁ - s₂) := by ring
    rw [groupF, groupF, hsub, abs_mul, abs_of_pos (one_div_pos.mpr hη0)]

lemma groupF_sub_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (m : GroupMode) {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂) :
    groupFDeriv η m s₁ * (s₂ - s₁) ≤ groupF η m s₂ - groupF η m s₁ := by
  let g : ℝ → ℝ := fun s => groupF η m s - groupFDeriv η m s₁ * s
  have hg_d : ∀ s, HasDerivAt g (groupFDeriv η m s - groupFDeriv η m s₁) s :=
    fun s => (groupF_hasDerivAt hη0 hη1 m s).fun_sub (by simpa using (hasDerivAt_id s).const_mul _)
  have hg_mono : MonotoneOn g (Set.Icc s₁ s₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
    · exact (continuous_iff_continuousAt.mpr (fun s => (hg_d s).continuousAt)).continuousOn
    · exact fun s _ => (hg_d s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg_d s).deriv]
      exact sub_nonneg.mpr (groupFDeriv_mono hη0 hη1 m (interior_subset hs).1)
  have hle := hg_mono (Set.left_mem_Icc.mpr h12) (Set.right_mem_Icc.mpr h12) h12
  dsimp [g] at hle
  linarith

lemma groupD_hasDerivAt {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n : ℕ} (hn : 0 < n)
    (m : GroupMode) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (groupD η n m) (groupD_deriv η n m u) u := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let f_pos : ℝ → ℝ := fun t => t * groupF η m (-Real.log t / (n : ℝ))
  have hs_d : HasDerivAt (fun t => -Real.log t / (n : ℝ)) (-u⁻¹ / (n : ℝ)) u :=
    ((Real.hasDerivAt_log hu.ne').neg).div_const (n : ℝ)
  have hcomp := HasDerivAt.comp u (groupF_hasDerivAt hη0 hη1 m (-Real.log u / (n : ℝ))) hs_d
  have hprod : HasDerivAt f_pos
      (1 * groupF η m (-Real.log u / (n : ℝ)) +
        u * (groupFDeriv η m (-Real.log u / (n : ℝ)) * (-u⁻¹ / (n : ℝ)))) u := by
    have h := (hasDerivAt_id u).mul hcomp
    convert h using 1
    · funext t; rfl
    · rfl
  have hval : 1 * groupF η m (-Real.log u / (n : ℝ)) +
      u * (groupFDeriv η m (-Real.log u / (n : ℝ)) * (-u⁻¹ / (n : ℝ))) = groupD_deriv η n m u := by
    unfold groupD_deriv; dsimp only
    field_simp [hu.ne', hnR.ne']
    ring
  rw [hval] at hprod
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with t ht
  unfold groupD
  have hnot : ¬ (t ≤ 0) := not_le_of_gt ht
  simp [hnot, f_pos]

lemma groupD_continuous {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n : ℕ} (hn : 0 < n) (m : GroupMode) :
    Continuous (groupD η n m) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [continuous_iff_continuousAt]
  intro u₀
  rcases lt_trichotomy u₀ 0 with hu | rfl | hu
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hu] with u hu'
    simp [groupD, hu'.le]
  · -- Near `u = 0⁺`, `groupF η m (-log u / n)` is affine in `log u`, so `groupD` agrees with
    -- `-(1 / (η * n)) * (if u ≤ 0 then 0 else u * log u) + c * max u 0`.
    cases m with
    | avg y =>
      let g : ℝ → ℝ := fun u =>
        -(1 / (η * (n : ℝ))) * (if u ≤ 0 then 0 else u * Real.log u) +
        (-3 * η - y) * (if u ≤ 0 then 0 else u)
      have hg_cont : Continuous g := by
        have h1 : Continuous (fun u : ℝ => if u ≤ 0 then (0 : ℝ) else u) := by
          have heq : (fun u : ℝ => if u ≤ 0 then (0 : ℝ) else u) = fun u => max u 0 := by
            funext u; split_ifs with h
            · exact (max_eq_right h).symm
            · push Not at h; exact (max_eq_left h.le).symm
          rw [heq]; exact continuous_id.max continuous_const
        exact (continuous_const.mul continuous_mul_log_zero).add (continuous_const.mul h1)
      have heq : groupD η n (.avg y) = g := by
        funext u; unfold groupD groupF; dsimp [g]
        split_ifs with h
        · ring
        · field_simp [hη0.ne', hnR.ne']; ring
      rw [heq]
      exact hg_cont.continuousAt
    | rank y r =>
      set t₁ : ℝ := η ^ 2 * (1 - 1 / (1 / η))
      set c₀ : ℝ := η ^ 2 * Real.log (1 / η) - (1 / η) * (r + t₁) - y
      let g : ℝ → ℝ := fun u =>
        -(1 / (η * (n : ℝ))) * (if u ≤ 0 then 0 else u * Real.log u) +
        c₀ * (if u ≤ 0 then 0 else u)
      have hg_cont : Continuous g := by
        have h1 : Continuous (fun u : ℝ => if u ≤ 0 then (0 : ℝ) else u) := by
          have heq : (fun u : ℝ => if u ≤ 0 then (0 : ℝ) else u) = fun u => max u 0 := by
            funext u; split_ifs with h
            · exact (max_eq_right h).symm
            · push Not at h; exact (max_eq_left h.le).symm
          rw [heq]; exact continuous_id.max continuous_const
        exact (continuous_const.mul continuous_mul_log_zero).add (continuous_const.mul h1)
      let δ : ℝ := Real.exp (-(n : ℝ) * (max 0 (r + t₁) + 1))
      have hδ : 0 < δ := Real.exp_pos _
      refine hg_cont.continuousAt.congr ?_
      filter_upwards [Iio_mem_nhds hδ] with u hu
      by_cases hle : u ≤ 0
      · simp [groupD, g, hle]
      · push Not at hle
        have hnot : ¬ (u ≤ 0) := not_le_of_gt hle
        have hlog_lt : Real.log u < -(n : ℝ) * (max 0 (r + t₁) + 1) := by
          have h1 := Real.log_lt_log hle hu
          rwa [Real.log_exp] at h1
        have hs_gt : max 0 (r + t₁) + 1 < -Real.log u / (n : ℝ) := by
          rw [lt_div_iff₀ hnR]; linarith
        have ht1_pos : 0 < t₁ := by
          dsimp [t₁]; rw [one_div_one_div]; exact mul_pos (sq_pos_of_pos hη0) (sub_pos.mpr hη1)
        have harg_gt : t₁ < -Real.log u / (n : ℝ) - r := by
          have hmax : r + t₁ ≤ max 0 (r + t₁) := le_max_right _ _
          linarith
        have harg_pos : 0 < -Real.log u / (n : ℝ) - r := lt_trans ht1_pos harg_gt
        have hpsi : psi η (-Real.log u / (n : ℝ) - r) =
            η ^ 2 * Real.log (1 / η) + (1 / η) * (-Real.log u / (n : ℝ) - r - t₁) := by
          unfold psi
          have h1 : ¬ (-Real.log u / (n : ℝ) - r ≤ 0) := not_le_of_gt harg_pos
          have h2 : ¬ (-Real.log u / (n : ℝ) - r ≤ t₁) := not_le_of_gt harg_gt
          simp only [h1, ↓reduceIte]
          change (if -Real.log u / (n : ℝ) - r ≤ t₁ then _ else _) = _
          simp only [h2, ↓reduceIte]
          rfl
        dsimp [g]; unfold groupD groupF
        simp only [hnot, ↓reduceIte, hpsi, c₀]
        field_simp [hη0.ne', hnR.ne']
        ring
  · exact (groupD_hasDerivAt hη0 hη1 hn m hu).continuousAt

/-- **Core 5-line curvature bound for `groupD'` (avoids all piecewise second derivatives!)**:
    for `0 < u₁ ≤ u₂`, `D'(u₁) - D'(u₂) ≥ ((f'(s₂) - 1/(η^4 n)) / n) * ln(u₂ / u₁)`. -/
lemma groupD_deriv_sub_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n : ℕ} (hn : 0 < n)
    (m : GroupMode) {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (h12 : u₁ ≤ u₂) :
    (groupFDeriv η m (-Real.log u₂ / (n : ℝ)) - 1 / (η ^ 4 * (n : ℝ))) / (n : ℝ) *
        Real.log (u₂ / u₁) ≤
      groupD_deriv η n m u₁ - groupD_deriv η n m u₂ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu₂ : 0 < u₂ := lt_of_lt_of_le hu₁ h12
  let s₁ := -Real.log u₁ / (n : ℝ)
  let s₂ := -Real.log u₂ / (n : ℝ)
  have hs_le : s₂ ≤ s₁ := by
    dsimp [s₁, s₂]
    apply div_le_div_of_nonneg_right _ hnR.le
    exact neg_le_neg (Real.log_le_log hu₁ h12)
  have hs_diff : s₁ - s₂ = Real.log (u₂ / u₁) / (n : ℝ) := by
    dsimp [s₁, s₂]
    rw [Real.log_div hu₂.ne' hu₁.ne']
    ring
  have hf_ge := groupF_sub_ge hη0 hη1 m hs_le
  have hlip := groupFDeriv_lipschitz hη0 hη1 m s₁ s₂
  have habs : |s₁ - s₂| = s₁ - s₂ := abs_of_nonneg (sub_nonneg.mpr hs_le)
  rw [habs] at hlip
  have hfd_le : groupFDeriv η m s₁ - groupFDeriv η m s₂ ≤ (1 / η ^ 4) * (s₁ - s₂) :=
    (le_abs_self _).trans hlip
  have hdiv : (groupFDeriv η m s₁ - groupFDeriv η m s₂) / (n : ℝ) ≤
      (1 / (η ^ 4 * (n : ℝ))) * (s₁ - s₂) := by
    have h1 := div_le_div_of_nonneg_right hfd_le hnR.le
    have h2 : (1 / η ^ 4) * (s₁ - s₂) / (n : ℝ) = (1 / (η ^ 4 * (n : ℝ))) * (s₁ - s₂) := by
      field_simp [hη0.ne', hnR.ne']
    linarith
  unfold groupD_deriv
  change _ ≤ (groupF η m s₁ - groupFDeriv η m s₁ / (n : ℝ)) -
      (groupF η m s₂ - groupFDeriv η m s₂ / (n : ℝ))
  have hre : (groupFDeriv η m s₂ - 1 / (η ^ 4 * (n : ℝ))) / (n : ℝ) * Real.log (u₂ / u₁) =
      groupFDeriv η m s₂ * (s₁ - s₂) - 1 / (η ^ 4 * (n : ℝ)) * (s₁ - s₂) := by
    rw [hs_diff]; ring
  have hdiv' : groupFDeriv η m s₁ / (n : ℝ) - groupFDeriv η m s₂ / (n : ℝ) ≤
      1 / (η ^ 4 * (n : ℝ)) * (s₁ - s₂) := by
    have : (groupFDeriv η m s₁ - groupFDeriv η m s₂) / (n : ℝ) =
        groupFDeriv η m s₁ / (n : ℝ) - groupFDeriv η m s₂ / (n : ℝ) := by ring
    linarith
  rw [hre]
  linarith

/-- Global `1 / (2n)` curvature bound on `groupD'` whenever `2 / η^4 ≤ n`. -/
lemma groupD_deriv_sub_ge_half {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n : ℕ} (hn : 0 < n)
    (hn_big : 2 / η ^ 4 ≤ (n : ℝ)) (m : GroupMode) {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (h12 : u₁ ≤ u₂) :
    (1 / (2 * (n : ℝ))) * Real.log (u₂ / u₁) ≤ groupD_deriv η n m u₁ - groupD_deriv η n m u₂ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu₂ : 0 < u₂ := lt_of_lt_of_le hu₁ h12
  have hlog_nn : 0 ≤ Real.log (u₂ / u₁) := Real.log_nonneg ((one_le_div hu₁).mpr h12)
  have hcoef : 1 / (2 * (n : ℝ)) ≤
      (groupFDeriv η m (-Real.log u₂ / (n : ℝ)) - 1 / (η ^ 4 * (n : ℝ))) / (n : ℝ) := by
    have h1 : 1 ≤ groupFDeriv η m (-Real.log u₂ / (n : ℝ)) := (groupFDeriv_bounds hη0 hη1 m _).1
    have h2 : 1 / (η ^ 4 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h3 : 2 ≤ (n : ℝ) * η ^ 4 := (div_le_iff₀ (by positivity)).mp hn_big
      linarith
    have hnum : (1 : ℝ) / 2 ≤ groupFDeriv η m (-Real.log u₂ / (n : ℝ)) - 1 / (η ^ 4 * (n : ℝ)) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hnR.le
    have heq : (1 : ℝ) / 2 / (n : ℝ) = 1 / (2 * (n : ℝ)) := by ring
    linarith
  exact (mul_le_mul_of_nonneg_right hcoef hlog_nn).trans (groupD_deriv_sub_ge hη0 hη1 hn m hu₁ h12)

/-- Tangent upper bound for `groupD` on `[0, ∞)` (includes `z = 0` via continuity!). -/
lemma groupD_tangent_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n : ℕ} (hn : 0 < n)
    (hn_big : 2 / η ^ 4 ≤ (n : ℝ)) (m : GroupMode) {u₀ z : ℝ} (hu₀ : 0 < u₀) (hz : 0 ≤ z) :
    groupD η n m z ≤ groupD η n m u₀ + groupD_deriv η n m u₀ * (z - u₀) := by
  let g : ℝ → ℝ := fun t => groupD η n m u₀ + groupD_deriv η n m u₀ * (t - u₀) - groupD η n m t
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).sub
      (groupD_continuous hη0 hη1 hn m)
  have hg_d : ∀ t > 0, HasDerivAt g (groupD_deriv η n m u₀ - groupD_deriv η n m t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => groupD η n m u₀ + groupD_deriv η n m u₀ * (s - u₀))
        (groupD_deriv η n m u₀) t := by
      simpa using (((hasDerivAt_id t).sub_const u₀).const_mul (groupD_deriv η n m u₀)).const_add
        (groupD η n m u₀)
    exact h1.fun_sub (groupD_hasDerivAt hη0 hη1 hn m ht)
  have hg_u0 : g u₀ = 0 := by dsimp [g]; ring
  rcases le_total u₀ z with huz | hzu
  · have hmono : MonotoneOn g (Set.Icc u₀ z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc u₀ z) hg_cont.continuousOn
      · intro t ht
        exact (hg_d t (lt_of_lt_of_le hu₀ (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts : t ∈ Set.Icc u₀ z := interior_subset ht
        have htp : 0 < t := lt_of_lt_of_le hu₀ hts.1
        rw [(hg_d t htp).deriv]
        have hcurv := groupD_deriv_sub_ge_half hη0 hη1 hn hn_big m hu₀ hts.1
        have hlog : 0 ≤ Real.log (t / u₀) := Real.log_nonneg ((one_le_div hu₀).mpr hts.1)
        have hpos : 0 ≤ (1 / (2 * (n : ℝ))) * Real.log (t / u₀) := by positivity
        linarith
    have hle := hmono (Set.left_mem_Icc.mpr huz) (Set.right_mem_Icc.mpr huz) huz
    dsimp [g] at hle; linarith
  · have hanti : AntitoneOn g (Set.Icc z u₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc z u₀) hg_cont.continuousOn
      · intro t ht
        have hts : t ∈ Set.Ioo z u₀ := by rwa [interior_Icc] at ht
        have htp : 0 < t := lt_of_le_of_lt hz hts.1
        exact (hg_d t htp).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts : t ∈ Set.Ioo z u₀ := by rwa [interior_Icc] at ht
        have htp : 0 < t := lt_of_le_of_lt hz hts.1
        rw [(hg_d t htp).deriv]
        have hcurv := groupD_deriv_sub_ge_half hη0 hη1 hn hn_big m htp hts.2.le
        have hlog : 0 ≤ Real.log (u₀ / t) := Real.log_nonneg ((one_le_div htp).mpr hts.2.le)
        have hpos : 0 ≤ (1 / (2 * (n : ℝ))) * Real.log (u₀ / t) := by positivity
        linarith
    have hle := hanti (Set.left_mem_Icc.mpr hzu) (Set.right_mem_Icc.mpr hzu) hzu
    dsimp [g] at hle; linarith

/-- **Local Bregman lower bound for `groupD` (CV §5, zero piecewise integrals!)**:
    if `0 < p, 0 < z` and `q_lo ≤ f'(-log(max z p) / n) - 1/(η^4 n)`, then
    `(q_lo / n) * (z * log(z / p) - z + p) ≤ D(p) + D'(p) * (z - p) - D(z)`. -/
lemma groupD_bregman_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n : ℕ} (hn : 0 < n)
    (m : GroupMode) {p z q_lo : ℝ} (hp : 0 < p) (hz : 0 < z)
    (hq : q_lo ≤ groupFDeriv η m (-Real.log (max z p) / (n : ℝ)) - 1 / (η ^ 4 * (n : ℝ))) :
    (q_lo / (n : ℝ)) * (z * Real.log (z / p) - z + p) ≤
      groupD η n m p + groupD_deriv η n m p * (z - p) - groupD η n m z := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let ϕ : ℝ → ℝ := fun t =>
    (groupD η n m p + groupD_deriv η n m p * (t - p) - groupD η n m t) -
      (q_lo / (n : ℝ)) * (t * Real.log (t / p) - t + p)
  have hϕ_d : ∀ t > 0, HasDerivAt ϕ
      ((groupD_deriv η n m p - groupD_deriv η n m t) - (q_lo / (n : ℝ)) * Real.log (t / p)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => groupD η n m p + groupD_deriv η n m p * (s - p))
        (groupD_deriv η n m p) t := by
      simpa using (((hasDerivAt_id t).sub_const p).const_mul (groupD_deriv η n m p)).const_add
        (groupD η n m p)
    have h2 : HasDerivAt (fun s => s * Real.log (s / p) - s + p) (Real.log (t / p)) t := by
      have hdiv : HasDerivAt (fun s => s / p) (1 / p) t := by
        simpa using (hasDerivAt_id t).div_const p
      have hlog : HasDerivAt (fun s => Real.log (s / p)) ((1 / p) / (t / p)) t :=
        hdiv.log (div_pos ht hp).ne'
      have hmul : HasDerivAt (fun s => s * Real.log (s / p))
          (1 * Real.log (t / p) + t * ((1 / p) / (t / p))) t :=
        (hasDerivAt_id t).mul hlog
      have hsub := (hmul.fun_sub (hasDerivAt_id t)).add_const p
      convert hsub using 1
      · funext s; rfl
      · field_simp [ht.ne', hp.ne']; ring
    exact (h1.fun_sub (groupD_hasDerivAt hη0 hη1 hn m ht)).fun_sub (h2.const_mul (q_lo / (n : ℝ)))
  have hϕp : ϕ p = 0 := by dsimp [ϕ]; rw [div_self hp.ne', Real.log_one]; ring
  rcases le_total p z with hpz | hzp
  · have hmax : max z p = z := max_eq_left hpz
    rw [hmax] at hq
    have hmono : MonotoneOn ϕ (Set.Icc p z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc p z)
      · intro t ht; exact (hϕ_d t (lt_of_lt_of_le hp ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hϕ_d t (lt_of_lt_of_le hp (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts : t ∈ Set.Icc p z := interior_subset ht
        have htp : 0 < t := lt_of_lt_of_le hp hts.1
        rw [(hϕ_d t htp).deriv]
        have hcurv := groupD_deriv_sub_ge hη0 hη1 hn m hp hts.1
        have hst : -Real.log z / (n : ℝ) ≤ -Real.log t / (n : ℝ) :=
          div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log htp hts.2)) hnR.le
        have hfd : groupFDeriv η m (-Real.log z / (n : ℝ)) ≤
            groupFDeriv η m (-Real.log t / (n : ℝ)) := groupFDeriv_mono hη0 hη1 m hst
        have hcoef : q_lo / (n : ℝ) ≤
            (groupFDeriv η m (-Real.log t / (n : ℝ)) - 1 / (η ^ 4 * (n : ℝ))) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hnR.le
        have hlog_nn : 0 ≤ Real.log (t / p) := Real.log_nonneg ((one_le_div hp).mpr hts.1)
        linarith [mul_le_mul_of_nonneg_right hcoef hlog_nn]
    have hle := hmono (Set.left_mem_Icc.mpr hpz) (Set.right_mem_Icc.mpr hpz) hpz
    dsimp [ϕ] at hle; linarith
  · have hmax : max z p = p := max_eq_right hzp
    rw [hmax] at hq
    have hanti : AntitoneOn ϕ (Set.Icc z p) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc z p)
      · intro t ht; exact (hϕ_d t (lt_of_lt_of_le hz ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hϕ_d t (lt_of_lt_of_le hz (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts : t ∈ Set.Icc z p := interior_subset ht
        have htp : 0 < t := lt_of_lt_of_le hz hts.1
        rw [(hϕ_d t htp).deriv]
        have hcurv := groupD_deriv_sub_ge hη0 hη1 hn m htp hts.2
        have hcoef : q_lo / (n : ℝ) ≤
            (groupFDeriv η m (-Real.log p / (n : ℝ)) - 1 / (η ^ 4 * (n : ℝ))) / (n : ℝ) :=
          div_le_div_of_nonneg_right hq hnR.le
        have hlog_nn : 0 ≤ Real.log (p / t) := Real.log_nonneg ((one_le_div htp).mpr hts.2)
        have hlog_neg : Real.log (t / p) = -Real.log (p / t) := by
          rw [← Real.log_inv, inv_div]
        rw [hlog_neg]
        linarith [mul_le_mul_of_nonneg_right hcoef hlog_nn]
    have hle := hanti (Set.left_mem_Icc.mpr hzp) (Set.right_mem_Icc.mpr hzp) hzp
    dsimp [ϕ] at hle; linarith

/-- **CV Assignment (`CVAssign`)**: partitions `Fin M` into singletons (paired with records in `st`,
    existing atoms used at most once) and up to `J` groups (each paired with a cloud in `st`). -/
structure CVAssign (M J : ℕ) {K : ℕ} (st : GameState K) where
  assign : Fin M → Fin st.recs.length ⊕ Fin J
  groupCloud : Fin J → Fin st.recs.length
  groupCloud_isCloud : ∀ g : Fin J, (st.recs[groupCloud g]).isCloud = true
  atom_inj : ∀ i₁ i₂ : Fin M, ∀ j : Fin st.recs.length,
    assign i₁ = Sum.inl j → assign i₂ = Sum.inl j →
    (st.recs[j]).isCloud = false → i₁ = i₂

namespace CVAssign

variable {M J K : ℕ} {st : GameState K}

@[ext]
lemma ext {a b : CVAssign M J st} (h1 : a.assign = b.assign) (h2 : a.groupCloud = b.groupCloud) :
    a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨h1, h2⟩

noncomputable instance instFintype : Fintype (CVAssign M J st) := by
  classical
  let emb : CVAssign M J st → (Fin M → Fin st.recs.length ⊕ Fin J) × (Fin J → Fin st.recs.length) :=
    fun a => (a.assign, a.groupCloud)
  have hinj : Function.Injective emb := by
    intro a b h
    exact CVAssign.ext (congr_arg Prod.fst h) (congr_arg Prod.snd h)
  exact Fintype.ofInjective emb hinj

instance instNonempty : Nonempty (CVAssign M J st) := by
  obtain ⟨c₀, hc₀⟩ := st.exists_cloud_idx
  refine ⟨⟨fun _ => Sum.inl c₀, fun _ => c₀, fun _ => hc₀, ?_⟩⟩
  intro _ _ j hj _ hnot
  cases hj
  change (st.recs[c₀]).isCloud = false at hnot
  rw [hc₀] at hnot
  exact Bool.noConfusion hnot

/-- Singleton message index set `I(𝒜)`. -/
def singSet (𝒜 : CVAssign M J st) : Finset (Fin M) :=
  Finset.univ.filter (fun i : Fin M => (𝒜.assign i).isLeft)

/-- Group message index set `G_g(𝒜)` for group label `g : Fin J`. -/
def groupSet (𝒜 : CVAssign M J st) (g : Fin J) : Finset (Fin M) :=
  Finset.univ.filter (fun i : Fin M => 𝒜.assign i = Sum.inr g)

lemma mem_singSet_iff (𝒜 : CVAssign M J st) (i : Fin M) :
    i ∈ singSet 𝒜 ↔ ∃ j : Fin st.recs.length, 𝒜.assign i = Sum.inl j := by
  simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases 𝒜.assign i with
  | inl j => simp
  | inr g => simp

lemma mem_groupSet_iff (𝒜 : CVAssign M J st) (g : Fin J) (i : Fin M) :
    i ∈ groupSet 𝒜 g ↔ 𝒜.assign i = Sum.inr g := by
  simp [groupSet]

lemma disjoint_singSet_groupSet (𝒜 : CVAssign M J st) (g : Fin J) :
    Disjoint (singSet 𝒜) (groupSet 𝒜 g) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_singSet_iff] at h1
  rw [mem_groupSet_iff] at h2
  rcases h1 with ⟨j, hj⟩
  rw [hj] at h2; cases h2

lemma disjoint_groupSet (𝒜 : CVAssign M J st) {g₁ g₂ : Fin J} (hne : g₁ ≠ g₂) :
    Disjoint (groupSet 𝒜 g₁) (groupSet 𝒜 g₂) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_groupSet_iff] at h1 h2
  rw [h1] at h2
  exact hne (Sum.inr.inj h2)

/-- Decomposition of any sum over `Fin M` into singletons plus groups. -/
lemma sum_univ_eq_sing_add_groups (𝒜 : CVAssign M J st) (f : Fin M → ℝ) :
    ∑ i : Fin M, f i = (∑ i ∈ singSet 𝒜, f i) + ∑ g : Fin J, ∑ i ∈ groupSet 𝒜 g, f i := by
  classical
  have hpart : (Finset.univ : Finset (Fin M)) =
      singSet 𝒜 ∪ Finset.univ.biUnion (fun g : Fin J => groupSet 𝒜 g) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
    cases h : 𝒜.assign i with
    | inl j => exact Or.inl ((mem_singSet_iff 𝒜 i).mpr ⟨j, h⟩)
    | inr g => exact Or.inr ⟨g, (mem_groupSet_iff 𝒜 g i).mpr h⟩
  have hdisj1 : Disjoint (singSet 𝒜) (Finset.univ.biUnion (fun g : Fin J => groupSet 𝒜 g)) := by
    rw [Finset.disjoint_biUnion_right]
    intro g _; exact disjoint_singSet_groupSet 𝒜 g
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj1, Finset.sum_biUnion (fun g₁ _ g₂ _ hne => disjoint_groupSet 𝒜 hne)]

/-- `GroupMode` associated to group `g : Fin J` in `𝒜`. -/
noncomputable def groupMode (η : ℝ) (𝒜 : CVAssign M J st) (g : Fin J) : GroupMode :=
  let rc := st.recs[𝒜.groupCloud g]
  if η ^ 2 ≤ rc.rate then .rank rc.score rc.rate else .avg rc.score

/-- Maximum intra-group `X`-span `ω(X, 𝒜)` (0 if no message belongs to any group). -/
noncomputable def cvSpan (X : Fin M → ℝ) (𝒜 : CVAssign M J st) : ℝ :=
  let pairs : Finset (Fin M × Fin M) :=
    Finset.univ.filter (fun p => ∃ g : Fin J, 𝒜.assign p.1 = Sum.inr g ∧ 𝒜.assign p.2 = Sum.inr g)
  if h : pairs.Nonempty then
    pairs.sup' h (fun p => X p.1 - X p.2)
  else 0

lemma cvSpan_nonneg (X : Fin M → ℝ) (𝒜 : CVAssign M J st) : 0 ≤ cvSpan X 𝒜 := by
  unfold cvSpan
  dsimp only
  split_ifs with h
  · obtain ⟨⟨i, j⟩, hij⟩ := h
    have hpair := (Finset.mem_filter.mp hij).2
    obtain ⟨g, hi, _⟩ := hpair
    have hdiag : (i, i) ∈ Finset.univ.filter
        (fun p : Fin M × Fin M => ∃ g : Fin J, 𝒜.assign p.1 = Sum.inr g ∧ 𝒜.assign p.2 = Sum.inr g) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hi, hi⟩
    have hle := Finset.le_sup' (f := fun p : Fin M × Fin M => X p.1 - X p.2) hdiag
    simpa using hle
  · exact le_rfl

lemma sub_le_cvSpan (X : Fin M → ℝ) (𝒜 : CVAssign M J st) {g : Fin J} {i j : Fin M}
    (hi : 𝒜.assign i = Sum.inr g) (hj : 𝒜.assign j = Sum.inr g) :
    X i - X j ≤ cvSpan X 𝒜 := by
  have hmem : (i, j) ∈ Finset.univ.filter
      (fun p : Fin M × Fin M => ∃ g : Fin J, 𝒜.assign p.1 = Sum.inr g ∧ 𝒜.assign p.2 = Sum.inr g) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hi, hj⟩
  have hne : (Finset.univ.filter
      (fun p : Fin M × Fin M => ∃ g : Fin J, 𝒜.assign p.1 = Sum.inr g ∧ 𝒜.assign p.2 = Sum.inr g)).Nonempty :=
    ⟨(i, j), hmem⟩
  unfold cvSpan
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun p : Fin M × Fin M => X p.1 - X p.2) hmem

lemma abs_sub_le_cvSpan (X : Fin M → ℝ) (𝒜 : CVAssign M J st) {g : Fin J} {i j : Fin M}
    (hi : 𝒜.assign i = Sum.inr g) (hj : 𝒜.assign j = Sum.inr g) :
    |X i - X j| ≤ cvSpan X 𝒜 := by
  rw [abs_le]
  exact ⟨by linarith [sub_le_cvSpan X 𝒜 hj hi], sub_le_cvSpan X 𝒜 hi hj⟩

lemma cvSpan_le_iff (X : Fin M → ℝ) (𝒜 : CVAssign M J st) {d : ℝ} (hd : 0 ≤ d) :
    cvSpan X 𝒜 ≤ d ↔
      ∀ (g : Fin J) (i j : Fin M), 𝒜.assign i = Sum.inr g → 𝒜.assign j = Sum.inr g → X i - X j ≤ d := by
  constructor
  · intro h g i j hi hj
    exact (sub_le_cvSpan X 𝒜 hi hj).trans h
  · intro h
    unfold cvSpan
    dsimp only
    split_ifs with hne
    · rw [Finset.sup'_le_iff]
      intro p hp
      obtain ⟨g, h1, h2⟩ := (Finset.mem_filter.mp hp).2
      exact h g p.1 p.2 h1 h2
    · exact hd

end CVAssign

/-- Per-coordinate function `f_i(s)` of CV §1. -/
noncomputable def cvF (η : ℝ) {M J K : ℕ} {st : GameState K} (𝒜 : CVAssign M J st)
    (i : Fin M) (s : ℝ) : ℝ :=
  match 𝒜.assign i with
  | .inl j => -(st.recs[j]).score - 6 * η
  | .inr g => groupF η (𝒜.groupMode η g) s

/-- Zero-extended per-coordinate energy `D_i(u) = u * f_i(-ln u / n)` (0 at `u ≤ 0`). -/
noncomputable def cvCoordD (η : ℝ) (n : ℕ) {M J K : ℕ} {st : GameState K} (𝒜 : CVAssign M J st)
    (i : Fin M) (u : ℝ) : ℝ :=
  match 𝒜.assign i with
  | .inl j => (if u ≤ 0 then 0 else u) * (-(st.recs[j]).score - 6 * η)
  | .inr g => groupD η n (𝒜.groupMode η g) u

/-- Derivative of `cvCoordD` (valid for all `u` if singleton, and all `u > 0` if in a group). -/
noncomputable def cvCoordD_deriv (η : ℝ) (n : ℕ) {M J K : ℕ} {st : GameState K} (𝒜 : CVAssign M J st)
    (i : Fin M) (u : ℝ) : ℝ :=
  match 𝒜.assign i with
  | .inl j => -(st.recs[j]).score - 6 * η
  | .inr g => groupD_deriv η n (𝒜.groupMode η g) u

/-- Raw inner objective `B_𝒜(p)` on `Fin M → ℝ` (used for continuity/compactness). -/
noncomputable def cvObjFun (η : ℝ) (n : ℕ) {M J K : ℕ} (X : Fin M → ℝ) {st : GameState K}
    (𝒜 : CVAssign M J st) (p : Fin M → ℝ) : ℝ :=
  (∑ i : Fin M, (p i * X i + cvCoordD η n 𝒜 i (p i))) -
  mu_param η * (∑ g : Fin J, (∑ i ∈ 𝒜.groupSet g, p i) ^ 2) -
  mu_param η * (∑ i : Fin M, (p i) ^ 2)

/-- Inner objective `B_𝒜(p)` evaluated on a `Simplex (Fin M)`. -/
noncomputable def cvObj (η : ℝ) (n : ℕ) {M J K : ℕ} (X : Fin M → ℝ) {st : GameState K}
    (𝒜 : CVAssign M J st) (p : Simplex (Fin M)) : ℝ :=
  cvObjFun η n X 𝒜 p.val

/-- Inner maximum `max_p B_𝒜(p)`. -/
noncomputable def cvMaxObj (η : ℝ) (n : ℕ) {M J K : ℕ} (X : Fin M → ℝ) {st : GameState K}
    (𝒜 : CVAssign M J st) : ℝ :=
  sSup (Set.range (cvObj η n X 𝒜))

/-- CV comparison potential `Φ(X, st) = min_𝒜 (η ω + β |I| + max_p B_𝒜(p))` (CV §1 Eq. (1)). -/
noncomputable def Phi_CV (η : ℝ) (n : ℕ) {M J K : ℕ} (X : Fin M → ℝ) (st : GameState K) : ℝ :=
  sInf (Set.range (fun 𝒜 : CVAssign M J st =>
    η * 𝒜.cvSpan X + beta_param η * ((𝒜.singSet).card : ℝ) + cvMaxObj η n X 𝒜))

lemma cvCoordD_continuous {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n M J K : ℕ} (hn : 0 < n)
    {st : GameState K} (𝒜 : CVAssign M J st) (i : Fin M) :
    Continuous (cvCoordD η n 𝒜 i) := by
  unfold cvCoordD
  cases 𝒜.assign i with
  | inl j =>
    have h1 : Continuous (fun u : ℝ => if u ≤ 0 then (0 : ℝ) else u) := by
      have heq : (fun u : ℝ => if u ≤ 0 then (0 : ℝ) else u) = fun u => max u 0 := by
        funext u; split_ifs with h
        · exact (max_eq_right h).symm
        · push Not at h; exact (max_eq_left h.le).symm
      rw [heq]; exact continuous_id.max continuous_const
    exact h1.mul continuous_const
  | inr g => exact groupD_continuous hη0 hη1 hn _

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma cvObjFun_continuous {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n M J K : ℕ} (hn : 0 < n)
    (X : Fin M → ℝ) {st : GameState K} (𝒜 : CVAssign M J st) :
    Continuous (cvObjFun η n X 𝒜) := by
  unfold cvObjFun
  refine ((continuous_sum_finset Finset.univ (fun i (p : Fin M → ℝ) => p i * X i + cvCoordD η n 𝒜 i (p i))
    fun i _ => ((continuous_apply i).mul continuous_const).add
      ((cvCoordD_continuous hη0 hη1 hn 𝒜 i).comp (continuous_apply i))).sub
    (continuous_const.mul (continuous_sum_finset Finset.univ
      (fun g (p : Fin M → ℝ) => (∑ i ∈ 𝒜.groupSet g, p i) ^ 2) fun g _ =>
      (continuous_sum_finset (𝒜.groupSet g) (fun i (p : Fin M → ℝ) => p i)
        (fun i _ => continuous_apply i)).pow 2))).sub
    (continuous_const.mul (continuous_sum_finset Finset.univ
      (fun i (p : Fin M → ℝ) => (p i) ^ 2) fun i _ => (continuous_apply i).pow 2))

/-- Compactness of the probability simplex in `Fin M → ℝ`. -/
lemma isCompact_simplexSet (M : ℕ) :
    IsCompact { p : Fin M → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i : Fin M, p i = 1 } := by
  let S : Set (Fin M → ℝ) := { p | (∀ i, 0 ≤ p i) ∧ ∑ i : Fin M, p i = 1 }
  let box : Set (Fin M → ℝ) := Set.univ.pi (fun _ : Fin M => Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : S ⊆ box := by
    intro p hp i _
    refine ⟨hp.1 i, ?_⟩
    have hle := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
    linarith [hp.2]
  have hclosed : IsClosed S := by
    have h1 : IsClosed { p : Fin M → ℝ | ∀ i, 0 ≤ p i } := by
      have heq : { p : Fin M → ℝ | ∀ i, 0 ≤ p i } = ⋂ i : Fin M, { p | 0 ≤ p i } := by
        ext p; simp
      rw [heq]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have h2 : IsClosed { p : Fin M → ℝ | ∑ i : Fin M, p i = 1 } :=
      isClosed_eq (continuous_sum_finset Finset.univ (fun i (p : Fin M → ℝ) => p i)
        (fun i _ => continuous_apply i)) continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

/-- Attainment of `cvMaxObj` by an explicit `p : Simplex (Fin M)` (zero convexity needed!). -/
lemma cvMaxObj_attained {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n M J K : ℕ} (hn : 0 < n) (hM : 0 < M)
    (X : Fin M → ℝ) {st : GameState K} (𝒜 : CVAssign M J st) :
    ∃ p : Simplex (Fin M), cvObj η n X 𝒜 p = cvMaxObj η n X 𝒜 ∧
      ∀ q : Simplex (Fin M), cvObj η n X 𝒜 q ≤ cvObj η n X 𝒜 p := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Simplex (Fin M)) := ⟨Simplex.uniform⟩
  let S : Set (Fin M → ℝ) := { p | (∀ i, 0 ≤ p i) ∧ ∑ i : Fin M, p i = 1 }
  have hne : S.Nonempty := ⟨(Simplex.uniform : Simplex (Fin M)).val, Simplex.uniform.nonneg,
    Simplex.uniform.sum_eq_one⟩
  obtain ⟨p0, hp0, hmax⟩ := (isCompact_simplexSet M).exists_isMaxOn hne
    (cvObjFun_continuous hη0 hη1 hn X 𝒜).continuousOn
  let p : Simplex (Fin M) := ⟨p0, hp0.1, hp0.2⟩
  have hle : ∀ q : Simplex (Fin M), cvObj η n X 𝒜 q ≤ cvObj η n X 𝒜 p :=
    fun q => hmax ⟨q.nonneg, q.sum_eq_one⟩
  refine ⟨p, le_antisymm ?_ ?_, hle⟩
  · apply le_csSup
    · refine ⟨cvObj η n X 𝒜 p, ?_⟩
      rintro _ ⟨q, rfl⟩; exact hle q
    · exact ⟨p, rfl⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨q, rfl⟩; exact hle q

lemma cvObj_le_cvMaxObj {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n M J K : ℕ} (hn : 0 < n) (hM : 0 < M)
    (X : Fin M → ℝ) {st : GameState K} (𝒜 : CVAssign M J st) (p : Simplex (Fin M)) :
    cvObj η n X 𝒜 p ≤ cvMaxObj η n X 𝒜 := by
  obtain ⟨pOpt, hpOpt, hle⟩ := cvMaxObj_attained hη0 hη1 hn hM X 𝒜
  rw [← hpOpt]; exact hle p

/-- Attainment of `Phi_CV` by an optimal pair `(𝒜, p)`. -/
lemma Phi_CV_attained {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n M J K : ℕ} (hn : 0 < n) (hM : 0 < M)
    (X : Fin M → ℝ) (st : GameState K) :
    ∃ (𝒜 : CVAssign M J st) (p : Simplex (Fin M)),
      η * 𝒜.cvSpan X + beta_param η * ((𝒜.singSet).card : ℝ) + cvObj η n X 𝒜 p =
        Phi_CV η n (J := J) X st ∧
      cvObj η n X 𝒜 p = cvMaxObj η n X 𝒜 ∧
      (∀ q : Simplex (Fin M), cvObj η n X 𝒜 q ≤ cvObj η n X 𝒜 p) ∧
      (∀ 𝒜' : CVAssign M J st,
        Phi_CV η n (J := J) X st ≤
          η * 𝒜'.cvSpan X + beta_param η * ((𝒜'.singSet).card : ℝ) + cvMaxObj η n X 𝒜') := by
  let val : CVAssign M J st → ℝ := fun 𝒜 =>
    η * 𝒜.cvSpan X + beta_param η * ((𝒜.singSet).card : ℝ) + cvMaxObj η n X 𝒜
  obtain ⟨𝒜, _, hmin⟩ := Finset.exists_min_image Finset.univ val Finset.univ_nonempty
  obtain ⟨p, hp, hpmax⟩ := cvMaxObj_attained hη0 hη1 hn hM X 𝒜
  have hPhi_eq : val 𝒜 = Phi_CV η n (J := J) X st := by
    apply le_antisymm
    · apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨𝒜', rfl⟩
      exact hmin 𝒜' (Finset.mem_univ 𝒜')
    · apply csInf_le
      · refine ⟨val 𝒜, ?_⟩
        rintro _ ⟨𝒜', rfl⟩
        exact hmin 𝒜' (Finset.mem_univ 𝒜')
      · exact ⟨𝒜, rfl⟩
  refine ⟨𝒜, p, ?_, hp, hpmax, ?_⟩
  · rw [← hPhi_eq]; dsimp [val]; rw [hp]
  · intro 𝒜'
    rw [← hPhi_eq]
    exact hmin 𝒜' (Finset.mem_univ 𝒜')

lemma Phi_CV_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n M J K : ℕ} (hn : 0 < n) (hM : 0 < M)
    (X : Fin M → ℝ) (st : GameState K) (𝒜 : CVAssign M J st) :
    Phi_CV η n (J := J) X st ≤
      η * 𝒜.cvSpan X + beta_param η * ((𝒜.singSet).card : ℝ) + cvMaxObj η n X 𝒜 := by
  obtain ⟨_, _, _, _, _, hle⟩ := Phi_CV_attained hη0 hη1 hn hM (J := J) X st
  exact hle 𝒜

/-! ### 4. Terminal, Initial, Singleton-Count, and Span Bounds (CV §1–§3) -/

/-- **CV §1 Terminal Bound (`cv_terminal`)** with Red-Team Fix #1 (`1 / β ≤ n`):
    for all `n ≥ 1 / β`, `g_n n M X - terminalVal st ≤ Phi_CV η n X st + 6 * η + 2 * μ`. -/
theorem cv_terminal {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) {n M J K : ℕ}
    (hn : 0 < n) (hn_beta : 1 / beta_param η ≤ (n : ℝ)) (hM : 2 ≤ M)
    (X : Fin M → ℝ) (st : GameState K) :
    g_n n M X - terminalVal st ≤ Phi_CV η n (J := J) X st + 6 * η + 2 * mu_param η := by
  classical
  have hη_lt1 : η < 1 := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMpos : 0 < M := by omega
  have hβpos : 0 < beta_param η := beta_param_pos hη0
  have hinv_le_beta : (1 : ℝ) / (n : ℝ) ≤ beta_param η := by
    rw [div_le_iff₀ hnR]
    have h1 := (div_le_iff₀ hβpos).mp hn_beta
    linarith
  obtain ⟨𝒜, pOpt, hPhi_eq, hpOpt_eq, _, _⟩ := Phi_CV_attained hη0 hη_lt1 hn hMpos (J := J) X st
  rw [← hPhi_eq, hpOpt_eq]
  -- Choose `i_star : Fin M` so every singleton `i ≠ i_star` has paired record score `≤ terminalVal st`.
  let atomIdx : Finset (Fin st.recs.length) :=
    Finset.univ.filter (fun j : Fin st.recs.length => (st.recs[j]).isCloud = false)
  have hex_star : ∃ i_star : Fin M, ∀ (i : Fin M) (j : Fin st.recs.length),
      i ≠ i_star → 𝒜.assign i = Sum.inl j → (st.recs[j]).score ≤ terminalVal st := by
    by_cases hat : atomIdx.Nonempty
    · obtain ⟨j_max, hj_mem, hj_max⟩ := Finset.exists_max_image atomIdx
        (fun j => (st.recs[j]).score) hat
      have hj_atom : (st.recs[j_max]).isCloud = false := (Finset.mem_filter.mp hj_mem).2
      have hother_le : ∀ j : Fin st.recs.length, j ≠ j_max → (st.recs[j]).score ≤ terminalVal st := by
        intro j hjne
        cases hgj : st.recs[j] with
        | cloud x s =>
          have hs := st.rate_nonneg_of_get j hgj
          have ht := le_terminalVal_of_cloud st j hgj
          dsimp [Record.score]; linarith
        | atom x₁ =>
          cases hgm : st.recs[j_max] with
          | cloud _ _ => simp [hgm, Record.isCloud] at hj_atom
          | atom x₂ =>
            have hmemj : j ∈ atomIdx := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
              change (st.recs[j]).isCloud = false; rw [hgj]; rfl
            have hle_max : x₁ ≤ x₂ := by
              have h := hj_max j hmemj
              simpa [hgj, hgm, Record.score] using h
            have hpair := le_terminalVal_of_atoms st hjne hgj hgm
            rw [min_eq_left hle_max] at hpair
            exact hpair
      by_cases hused : ∃ i₀ : Fin M, 𝒜.assign i₀ = Sum.inl j_max
      · obtain ⟨i₀, hi₀⟩ := hused
        refine ⟨i₀, ?_⟩
        intro i j hne hi
        have hjne : j ≠ j_max := by
          intro heq; subst heq
          exact hne (𝒜.atom_inj i i₀ j hi hi₀ hj_atom)
        exact hother_le j hjne
      · push Not at hused
        refine ⟨⟨0, hMpos⟩, ?_⟩
        intro i j _ hi
        have hjne : j ≠ j_max := by
          intro heq; subst heq; exact hused i hi
        exact hother_le j hjne
    · rw [Finset.not_nonempty_iff_eq_empty] at hat
      refine ⟨⟨0, hMpos⟩, ?_⟩
      intro i j _ _
      cases hgj : st.recs[j] with
      | cloud x s =>
        have hs := st.rate_nonneg_of_get j hgj
        have ht := le_terminalVal_of_cloud st j hgj
        dsimp [Record.score]; linarith
      | atom x =>
        have hmem : j ∈ atomIdx := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          change (st.recs[j]).isCloud = false; rw [hgj]; rfl
        rw [hat] at hmem
        exact absurd hmem (Finset.notMem_empty j)
  obtain ⟨i_star, hi_star⟩ := hex_star
  -- Build Gibbs test distribution `p` on `S = univ.erase i_star`.
  let S : Finset (Fin M) := Finset.univ.erase i_star
  have hS_ne : S.Nonempty := by
    let j₀ : Fin M := if i_star = ⟨0, hMpos⟩ then ⟨1, by omega⟩ else ⟨0, hMpos⟩
    refine ⟨j₀, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j₀⟩⟩
    dsimp [j₀]; split_ifs with h
    · rw [h]; intro h'; exact absurd (congr_arg Fin.val h') (by norm_num)
    · exact Ne.symm h
  let Z : ℝ := ∑ i ∈ S, Real.exp ((n : ℝ) * X i)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) hS_ne
  let p : Simplex (Fin M) :=
    { val := fun i => if i = i_star then 0 else Real.exp ((n : ℝ) * X i) / Z
      nonneg := fun i => by split_ifs <;> positivity
      sum_eq_one := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_star)]
        simp only [↓reduceIte, zero_add]
        have h1 : (∑ i ∈ S, if i = i_star then (0 : ℝ) else Real.exp ((n : ℝ) * X i) / Z) =
            ∑ i ∈ S, Real.exp ((n : ℝ) * X i) / Z := by
          apply Finset.sum_congr rfl; intro i hi
          simp [Finset.ne_of_mem_erase hi]
        change (∑ i ∈ S, if i = i_star then (0 : ℝ) else Real.exp ((n : ℝ) * X i) / Z) = 1
        rw [h1, ← Finset.sum_div, div_self hZ_pos.ne'] }
  have hp_star : p i_star = 0 := by simp [p]
  have hp_S_pos : ∀ i ∈ S, 0 < p i := by
    intro i hi
    have hne : i ≠ i_star := Finset.ne_of_mem_erase hi
    dsimp [p]; simp only [hne, ↓reduceIte]
    exact div_pos (Real.exp_pos _) hZ_pos
  have hp_S_sum : ∑ i ∈ S, p i = 1 := by
    have h := p.sum_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_star), hp_star, zero_add] at h
    exact h
  -- Upper bound `g_n n M X ≤ (1 / n) * log Z = ∑_{i ∈ S} p_i (X_i + s_i)`.
  have hg_le_Z : g_unnorm n M X ≤ Z := by
    simp only [g_unnorm, hMpos, ↓reduceDIte]
    have hmax_ge : Real.exp ((n : ℝ) * X i_star) ≤
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hMpos⟩⟩)
          (fun i => Real.exp ((n : ℝ) * X i)) :=
      Finset.le_sup' (fun i => Real.exp ((n : ℝ) * X i)) (Finset.mem_univ i_star)
    have hsplit : ∑ i : Fin M, Real.exp ((n : ℝ) * X i) =
        Real.exp ((n : ℝ) * X i_star) + Z := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_star)]
    linarith
  have hgn_le : g_n n M X ≤ ∑ i ∈ S, p i * (X i + (-Real.log (p i) / (n : ℝ))) := by
    have h1 : g_n n M X ≤ (1 / (n : ℝ)) * Real.log Z := by
      unfold g_n
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (g_unnorm_pos n M hM X) hg_le_Z) (by positivity)
    have hterm : ∀ i ∈ S, p i * (X i + (-Real.log (p i) / (n : ℝ))) = p i * ((1 / (n : ℝ)) * Real.log Z) := by
      intro i hi
      have hne : i ≠ i_star := Finset.ne_of_mem_erase hi
      have hpi_eq : p i = Real.exp ((n : ℝ) * X i) / Z := by dsimp [p]; simp [hne]
      rw [hpi_eq, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      congr 1
      field_simp [hnR.ne']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hp_S_sum, one_mul]
    exact h1
  -- Term-by-term comparison on `S`.
  have hterm_le : ∀ i ∈ S,
      p i * (X i + (-Real.log (p i) / (n : ℝ))) ≤
        (p i * X i + cvCoordD η n 𝒜 i (p i)) +
        p i * (terminalVal st + 6 * η) +
        if i ∈ 𝒜.singSet then (1 : ℝ) / (n : ℝ) else 0 := by
    intro i hi
    have hpi : 0 < p i := hp_S_pos i hi
    have hpi_le : p i ≤ 1 := p.le_one i
    have hnot : ¬ (p i ≤ 0) := not_le_of_gt hpi
    have hs_nn : 0 ≤ -Real.log (p i) / (n : ℝ) :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpi.le hpi_le)) hnR.le
    cases ha : 𝒜.assign i with
    | inl j =>
      have hi_sing : i ∈ 𝒜.singSet := (𝒜.mem_singSet_iff i).mpr ⟨j, ha⟩
      have hj_le : (st.recs[j]).score ≤ terminalVal st :=
        hi_star i j (Finset.ne_of_mem_erase hi) ha
      have hD_eq : cvCoordD η n 𝒜 i (p i) = p i * (-(st.recs[j]).score - 6 * η) := by
        unfold cvCoordD; rw [ha]; simp [hnot]
      have hps_le : p i * (-Real.log (p i) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
        have hlog : -Real.log (p i) ≤ 1 / p i := by
          have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpi)
          rw [one_div, Real.log_inv] at h1
          rw [one_div]; linarith
        have hmul : p i * (-Real.log (p i)) ≤ 1 := by
          have h2 := mul_le_mul_of_nonneg_left hlog hpi.le
          rw [mul_one_div_cancel hpi.ne'] at h2
          exact h2
        calc p i * (-Real.log (p i) / (n : ℝ))
            = (p i * (-Real.log (p i))) / (n : ℝ) := by ring
          _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hmul hnR.le
      simp only [hi_sing, ↓reduceIte, hD_eq]
      nlinarith
    | inr g =>
      have hi_nsing : i ∉ 𝒜.singSet := by
        rw [𝒜.mem_singSet_iff]; push Not; intro j h; rw [ha] at h; cases h
      simp only [hi_nsing, ↓reduceIte, add_zero]
      have hD_eq : cvCoordD η n 𝒜 i (p i) =
          p i * groupF η (𝒜.groupMode η g) (-Real.log (p i) / (n : ℝ)) := by
        unfold cvCoordD groupD; rw [ha]; simp [hnot]
      rw [hD_eq]
      have hcloud : (st.recs[𝒜.groupCloud g]).isCloud = true := 𝒜.groupCloud_isCloud g
      cases hrc : st.recs[𝒜.groupCloud g] with
      | atom _ => rw [hrc] at hcloud; simp [Record.isCloud] at hcloud
      | cloud yg rg =>
        have hrg_nn : 0 ≤ rg := st.rate_nonneg_of_get (𝒜.groupCloud g) hrc
        have hterm_c : yg + rg ≤ terminalVal st := le_terminalVal_of_cloud st (𝒜.groupCloud g) hrc
        have hf_ge : -Real.log (p i) / (n : ℝ) - (terminalVal st + 6 * η) ≤
            groupF η (𝒜.groupMode η g) (-Real.log (p i) / (n : ℝ)) := by
          unfold CVAssign.groupMode
          simp only [hrc, Record.score, Record.rate]
          split_ifs with hr
          · unfold groupF
            have hpsi := psi_ge_id hη0 hη_lt1 (-Real.log (p i) / (n : ℝ) - rg)
            linarith
          · unfold groupF
            have hP : 1 ≤ 1 / η := (one_le_div hη0).mpr hη_lt1.le
            have hPs : -Real.log (p i) / (n : ℝ) ≤ (1 / η) * (-Real.log (p i) / (n : ℝ)) := by
              nlinarith
            linarith
        nlinarith
  have hsum_S := Finset.sum_le_sum hterm_le
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hp_S_sum, one_mul] at hsum_S
  -- Extend the energy sum from `S` to `Finset.univ` since `p i_star = 0`.
  have hD_zero : p i_star * X i_star + cvCoordD η n 𝒜 i_star (p i_star) = 0 := by
    rw [hp_star, zero_mul, zero_add]
    unfold cvCoordD groupD
    cases 𝒜.assign i_star <;> simp
  have henergy_eq : ∑ i ∈ S, (p i * X i + cvCoordD η n 𝒜 i (p i)) =
      ∑ i : Fin M, (p i * X i + cvCoordD η n 𝒜 i (p i)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_star), hD_zero, zero_add]
  rw [Finset.sum_add_distrib] at henergy_eq
  have hsing_sum_le : (∑ i ∈ S, if i ∈ 𝒜.singSet then (1 : ℝ) / (n : ℝ) else 0) ≤
      beta_param η * ((𝒜.singSet).card : ℝ) := by
    calc (∑ i ∈ S, if i ∈ 𝒜.singSet then (1 : ℝ) / (n : ℝ) else 0)
        ≤ ∑ i : Fin M, if i ∈ 𝒜.singSet then (1 : ℝ) / (n : ℝ) else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i_star Finset.univ)
          intro i _ _; split_ifs <;> positivity
      _ = ((𝒜.singSet).card : ℝ) * ((1 : ℝ) / (n : ℝ)) := by
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun i : Fin M => i ∈ 𝒜.singSet) = 𝒜.singSet := by
            ext i; simp
          rw [hf, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((𝒜.singSet).card : ℝ) * beta_param η :=
          mul_le_mul_of_nonneg_left hinv_le_beta (Nat.cast_nonneg _)
      _ = beta_param η * ((𝒜.singSet).card : ℝ) := mul_comm _ _
  -- Regularization sums are each `≤ 1`.
  have hreg1 : ∑ g : Fin J, (∑ i ∈ 𝒜.groupSet g, p i) ^ 2 ≤ 1 := by
    have hsq : ∀ g : Fin J, (∑ i ∈ 𝒜.groupSet g, p i) ^ 2 ≤ ∑ i ∈ 𝒜.groupSet g, p i := by
      intro g
      have hnn : 0 ≤ ∑ i ∈ 𝒜.groupSet g, p i := Finset.sum_nonneg (fun i _ => p.nonneg i)
      have hle : ∑ i ∈ 𝒜.groupSet g, p i ≤ 1 := by
        rw [← p.sum_eq_one]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => p.nonneg i)
      nlinarith
    calc ∑ g : Fin J, (∑ i ∈ 𝒜.groupSet g, p i) ^ 2
        ≤ ∑ g : Fin J, ∑ i ∈ 𝒜.groupSet g, p i := Finset.sum_le_sum (fun g _ => hsq g)
      _ ≤ (∑ i ∈ 𝒜.singSet, p i) + ∑ g : Fin J, ∑ i ∈ 𝒜.groupSet g, p i := by
          linarith [Finset.sum_nonneg (s := 𝒜.singSet) (fun i _ => p.nonneg i)]
      _ = ∑ i : Fin M, p i := (𝒜.sum_univ_eq_sing_add_groups p.val).symm
      _ = 1 := p.sum_eq_one
  have hreg2 : ∑ i : Fin M, (p i) ^ 2 ≤ 1 := by
    calc ∑ i : Fin M, (p i) ^ 2
        ≤ ∑ i : Fin M, p i := Finset.sum_le_sum (fun i _ => by nlinarith [p.nonneg i, p.le_one i])
      _ = 1 := p.sum_eq_one
  have hobj_ge : (∑ i : Fin M, (p i * X i + cvCoordD η n 𝒜 i (p i))) - 2 * mu_param η ≤
      cvObj η n X 𝒜 p := by
    unfold cvObj cvObjFun
    have hmu : 0 ≤ mu_param η := (mu_param_pos hη0).le
    nlinarith
  have hobj_le : cvObj η n X 𝒜 p ≤ cvMaxObj η n X 𝒜 :=
    cvObj_le_cvMaxObj hη0 hη_lt1 hn hMpos X 𝒜 p
  have hspan_nn : 0 ≤ η * 𝒜.cvSpan X := mul_nonneg hη0.le (𝒜.cvSpan_nonneg X)
  linarith

/-- **CV §1 Initial Bound (`cv_initial`)**:
    when `|log M / n - R| ≤ η^2` and `2 / η^4 ≤ n`, `Phi_CV η n 0 (initState K hK R hR) ≤ η`. -/
theorem cv_initial {η R : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) (hR : 0 ≤ R)
    {n M J K : ℕ} (hn : 0 < n) (hn_curv : 2 / η ^ 4 ≤ (n : ℝ)) (hM : 2 ≤ M)
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (hRn : |Real.log (M : ℝ) / (n : ℝ) - R| ≤ η ^ 2) :
    Phi_CV η n (J := J) (fun _ : Fin M => (0 : ℝ)) (initState K hK R hR) ≤ η := by
  have hη_lt1 : η < 1 := by linarith
  have hMpos : 0 < M := by omega
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let st0 := initState K hK R hR
  let c0 : Fin st0.recs.length := ⟨0, by simp [st0, initState]⟩
  have hc0 : (st0.recs[c0]).isCloud = true := rfl
  let g0 : Fin J := ⟨0, hJ⟩
  let 𝒜0 : CVAssign M J st0 :=
    { assign := fun _ => Sum.inr g0
      groupCloud := fun _ => c0
      groupCloud_isCloud := fun _ => hc0
      atom_inj := fun _ _ _ h _ _ => by cases h }
  have hspan0 : 𝒜0.cvSpan (fun _ => 0) = 0 := by
    apply le_antisymm
    · rw [CVAssign.cvSpan_le_iff _ _ le_rfl]; intro _ _ _ _ _; norm_num
    · exact 𝒜0.cvSpan_nonneg _
  have hsing0 : 𝒜0.singSet = ∅ := by
    ext i; simp [CVAssign.singSet, 𝒜0]
  refine (Phi_CV_le hη0 hη_lt1 hn hMpos (fun _ => 0) st0 𝒜0).trans ?_
  rw [hspan0, hsing0, Finset.card_empty, Nat.cast_zero, mul_zero, mul_zero, zero_add, zero_add]
  obtain ⟨pOpt, hpOpt, _⟩ := cvMaxObj_attained hη0 hη_lt1 hn hMpos (fun _ => 0) 𝒜0
  rw [← hpOpt]
  let m0 : GroupMode := 𝒜0.groupMode η g0
  have hobj_le : cvObj η n (fun _ => 0) 𝒜0 pOpt ≤ ∑ i : Fin M, groupD η n m0 (pOpt i) := by
    unfold cvObj cvObjFun
    have hreg1 : 0 ≤ mu_param η * ∑ g : Fin J, (∑ i ∈ 𝒜0.groupSet g, pOpt i) ^ 2 :=
      mul_nonneg (mu_param_pos hη0).le (Finset.sum_nonneg (fun g _ => sq_nonneg _))
    have hreg2 : 0 ≤ mu_param η * ∑ i : Fin M, (pOpt i) ^ 2 :=
      mul_nonneg (mu_param_pos hη0).le (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    have hsum_eq : ∑ i : Fin M, (pOpt i * 0 + cvCoordD η n 𝒜0 i (pOpt i)) =
        ∑ i : Fin M, groupD η n m0 (pOpt i) := by
      apply Finset.sum_congr rfl; intro i _; simp [cvCoordD, 𝒜0, m0]
    linarith
  -- Tangent upper bound at uniform point `u0 = 1 / M`.
  let u0 : ℝ := 1 / (M : ℝ)
  have hu0 : 0 < u0 := one_div_pos.mpr hMR
  have htan : ∑ i : Fin M, groupD η n m0 (pOpt i) ≤ groupF η m0 (Real.log (M : ℝ) / (n : ℝ)) := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ =>
      groupD_tangent_le hη0 hη_lt1 hn hn_curv m0 hu0 (pOpt.nonneg i))
    have hsum_rhs : ∑ i : Fin M, (groupD η n m0 u0 + groupD_deriv η n m0 u0 * (pOpt i - u0)) =
        (M : ℝ) * groupD η n m0 u0 := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, pOpt.sum_eq_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [u0]
      rw [mul_one_div_cancel hMR.ne', sub_self, mul_zero, add_zero]
    rw [hsum_rhs] at h1
    have hval : (M : ℝ) * groupD η n m0 u0 = groupF η m0 (Real.log (M : ℝ) / (n : ℝ)) := by
      unfold groupD
      have hnot : ¬ (u0 ≤ 0) := not_le_of_gt hu0
      simp only [hnot, ↓reduceIte]
      have hlog : -Real.log u0 / (n : ℝ) = Real.log (M : ℝ) / (n : ℝ) := by
        dsimp [u0]; rw [one_div, Real.log_inv, neg_neg]
      rw [hlog, ← mul_assoc]
      dsimp [u0]; rw [mul_one_div_cancel hMR.ne', one_mul]
    linarith
  have hf_le : groupF η m0 (Real.log (M : ℝ) / (n : ℝ)) ≤ η := by
    dsimp [m0]; unfold CVAssign.groupMode
    have hrc : st0.recs[𝒜0.groupCloud g0] = Record.cloud 0 R := rfl
    simp only [hrc, Record.score, Record.rate]
    split_ifs with hRge
    · dsimp only [groupF]
      rw [sub_zero]
      have hlip := psi_lipschitz hη0 hη_lt1 (Real.log (M : ℝ) / (n : ℝ) - R) 0
      have hpsi0 : psi η 0 = 0 := by unfold psi; simp
      rw [hpsi0, sub_zero, sub_zero] at hlip
      have h1 : psi η (Real.log (M : ℝ) / (n : ℝ) - R) ≤
          (1 / η) * |Real.log (M : ℝ) / (n : ℝ) - R| := (le_abs_self _).trans hlip
      have h2 : (1 / η) * |Real.log (M : ℝ) / (n : ℝ) - R| ≤ (1 / η) * η ^ 2 :=
        mul_le_mul_of_nonneg_left hRn (by positivity)
      have h3 : (1 / η) * η ^ 2 = η := by field_simp [hη0.ne']
      linarith
    · push Not at hRge
      dsimp only [groupF]
      have hRn_le : Real.log (M : ℝ) / (n : ℝ) ≤ R + η ^ 2 := by linarith [(abs_le.mp hRn).2]
      have hmul : (1 / η) * (Real.log (M : ℝ) / (n : ℝ)) ≤ (1 / η) * (2 * η ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hEq : (1 / η) * (2 * η ^ 2) = 2 * η := by field_simp [hη0.ne']
      linarith
  exact hobj_le.trans (htan.trans hf_le)

/-- **CV §2 Singleton Count Bound (`cv_card_I_le`)**:
    on reachable boxes, if `Phi_CV < 2 * C`, any optimal assignment has `|I| ≤ 4 C / β`. -/
theorem cv_card_I_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {η R : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) (hR : 0 ≤ R)
    {n M J K t : ℕ} (hn : 0 < n) (hM : 2 ≤ M) (ht : t ≤ n)
    {v : Fin M → ℝ} (hv : BoxReal W n M t v) {st : GameState K} (hst : BoxGame W K n R t st)
    (hPhi_lt : Phi_CV η n (J := J) v st < 2 * C_const W R)
    {𝒜 : CVAssign M J st}
    (h𝒜 : η * 𝒜.cvSpan v + beta_param η * ((𝒜.singSet).card : ℝ) + cvMaxObj η n v 𝒜 =
      Phi_CV η n (J := J) v st) :
    ((𝒜.singSet).card : ℝ) ≤ 4 * C_const W R / beta_param η := by
  classical
  have hη_lt1 : η < 1 := by linarith
  have hMpos : 0 < M := by omega
  have hβpos : 0 < beta_param η := beta_param_pos hη0
  let i0 : Fin M := ⟨0, hMpos⟩
  let p0 : Simplex (Fin M) := Simplex.pure i0
  have hp0_val : p0 i0 = 1 := by simp [p0, Simplex.pure]
  have hobj_ge : -W.L - R - 6 * η - 2 * mu_param η ≤ cvObj η n v 𝒜 p0 := by
    unfold cvObj cvObjFun
    have henergy : ∑ i : Fin M, (p0 i * v i + cvCoordD η n 𝒜 i (p0 i)) =
        v i0 + cvCoordD η n 𝒜 i0 1 := by
      rw [Finset.sum_eq_single i0]
      · simp [hp0_val]
      · intro i _ hne
        have hp0 : p0 i = 0 := by simp [p0, Simplex.pure, hne]
        rw [hp0, zero_mul, zero_add]
        unfold cvCoordD groupD
        cases 𝒜.assign i <;> simp
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hD_ge : -R - 6 * η ≤ cvCoordD η n 𝒜 i0 1 := by
      unfold cvCoordD groupD
      have hnot : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [hnot, ↓reduceIte, one_mul, Real.log_one, neg_zero, zero_div]
      cases ha : 𝒜.assign i0 with
      | inl j =>
        have hsc := (boxGame_bounds ht hst j).2.1
        linarith
      | inr g =>
        dsimp only
        unfold CVAssign.groupMode
        dsimp only
        have hbd := boxGame_bounds ht hst (𝒜.groupCloud g)
        have hr_nn := st.rate_nonneg_idx (𝒜.groupCloud g)
        split_ifs with hr
        · dsimp only [groupF]; unfold psi
          have hle0 : 0 - (st.recs[𝒜.groupCloud g]).rate ≤ 0 := by linarith
          simp only [hle0, ↓reduceIte]
          linarith [hbd.2.1, hbd.2.2]
        · dsimp only [groupF]
          linarith [hbd.2.1]
    have hreg1 : ∑ g : Fin J, (∑ i ∈ 𝒜.groupSet g, p0 i) ^ 2 ≤ 1 := by
      have hsq : ∀ g : Fin J, (∑ i ∈ 𝒜.groupSet g, p0 i) ^ 2 ≤ ∑ i ∈ 𝒜.groupSet g, p0 i := by
        intro g
        have hnn : 0 ≤ ∑ i ∈ 𝒜.groupSet g, p0 i := Finset.sum_nonneg (fun i _ => p0.nonneg i)
        have hle : ∑ i ∈ 𝒜.groupSet g, p0 i ≤ 1 := by
          rw [← p0.sum_eq_one]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => p0.nonneg i)
        nlinarith
      calc ∑ g : Fin J, (∑ i ∈ 𝒜.groupSet g, p0 i) ^ 2
          ≤ ∑ g : Fin J, ∑ i ∈ 𝒜.groupSet g, p0 i := Finset.sum_le_sum (fun g _ => hsq g)
        _ ≤ (∑ i ∈ 𝒜.singSet, p0 i) + ∑ g : Fin J, ∑ i ∈ 𝒜.groupSet g, p0 i := by
            linarith [Finset.sum_nonneg (s := 𝒜.singSet) (fun i _ => p0.nonneg i)]
        _ = ∑ i : Fin M, p0 i := (𝒜.sum_univ_eq_sing_add_groups p0.val).symm
        _ = 1 := p0.sum_eq_one
    have hreg2 : ∑ i : Fin M, (p0 i) ^ 2 ≤ 1 := by
      calc ∑ i : Fin M, (p0 i) ^ 2
          ≤ ∑ i : Fin M, p0 i := Finset.sum_le_sum (fun i _ => by nlinarith [p0.nonneg i, p0.le_one i])
        _ = 1 := p0.sum_eq_one
    have hv_lo : -W.L ≤ v i0 := (boxReal_bounds ht hv i0).1
    have hmu_nn : 0 ≤ mu_param η := (mu_param_pos hη0).le
    rw [henergy]
    nlinarith
  have hmax_ge : -(2 * C_const W R) ≤ cvMaxObj η n v 𝒜 := by
    have h1 := cvObj_le_cvMaxObj hη0 hη_lt1 hn hMpos v 𝒜 p0
    have hmu_le : mu_param η ≤ 1 := mu_param_le_one hη0 hη1
    have hC_ge : 2 + W.L + R + 1 + 1 ≤ C_const W R := by
      unfold C_const
      have hX : (1 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      have hY : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      linarith
    linarith [W.L_nonneg, hR]
  have hspan_nn : 0 ≤ η * 𝒜.cvSpan v := mul_nonneg hη0.le (𝒜.cvSpan_nonneg v)
  have hcharge : beta_param η * ((𝒜.singSet).card : ℝ) ≤ 4 * C_const W R :=
    RateChecks.Records.charge_per_record hmax_ge (by linarith)
  exact (le_div_iff₀ hβpos).mpr (by linarith)

/-- **CV §3 Span Bound (`cv_span_le`)**:
    any optimal assignment at `J = J_param W η` satisfies `𝒜.cvSpan v ≤ η^3 / 4`. -/
theorem cv_span_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {n M K t : ℕ} (hn : 0 < n) (hn_curv : 2 / η ^ 4 ≤ (n : ℝ))
    (hn_logJ : (1 / η) * Real.log (J_param W η : ℝ) / (n : ℝ) ≤ mu_param η)
    (hM : 2 ≤ M) (ht : t ≤ n)
    {v : Fin M → ℝ} (hv : BoxReal W n M t v) {st : GameState K}
    {𝒜 : CVAssign M (J_param W η) st}
    (h𝒜 : η * 𝒜.cvSpan v + beta_param η * ((𝒜.singSet).card : ℝ) + cvMaxObj η n v 𝒜 =
      Phi_CV η n (J := J_param W η) v st) :
    𝒜.cvSpan v ≤ η ^ 3 / 4 := by
  classical
  have hη_lt1 : η < 1 := by linarith
  have hMpos : 0 < M := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let μ := mu_param η
  have hμ : 0 < μ := mu_param_pos hη0
  have hμ_le1 : μ ≤ 1 := mu_param_le_one hη0 hη1
  let J := J_param W η
  have hJ_pos : 1 ≤ J := J_param_pos W hη0
  have hJR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Every `v i ∈ [-W.L, 0]` falls into bin `floor((v i + W.L) / μ) < J`.
  have hbin_lt : ∀ i : Fin M, Nat.floor ((v i + W.L) / μ) < J := by
    intro i
    have hbd := boxReal_bounds ht hv i
    have hfl_le : (Nat.floor ((v i + W.L) / μ) : ℝ) ≤ (v i + W.L) / μ :=
      Nat.floor_le (div_nonneg (by linarith [hbd.1]) hμ.le)
    have hnum_le : (v i + W.L) / μ ≤ W.L / μ :=
      div_le_div_of_nonneg_right (by linarith [hbd.2]) hμ.le
    have hJ_ge : (1 + W.L) / μ ≤ (J : ℝ) := Nat.le_ceil _
    have hstrict : (Nat.floor ((v i + W.L) / μ) : ℝ) < (J : ℝ) := by
      have h1 : (1 : ℝ) ≤ 1 / μ := (one_le_div hμ).mpr hμ_le1
      have h2 : W.L / μ + 1 / μ = (1 + W.L) / μ := by ring
      linarith
    exact Nat.cast_lt.mp hstrict
  let bin : Fin M → Fin J := fun i => ⟨Nat.floor ((v i + W.L) / μ), hbin_lt i⟩
  let newAssign : Fin M → Fin st.recs.length ⊕ Fin J := fun i =>
    match 𝒜.assign i with
    | .inl j => Sum.inl j
    | .inr _ => Sum.inr (bin i)
  let B : Fin J → Finset (Fin M) := fun b =>
    Finset.univ.filter (fun i : Fin M => newAssign i = Sum.inr b)
  -- For each bin `b`, pick old group `gStar b : Fin J` maximizing `|(B b) ∩ (𝒜.groupSet g)|`.
  have hg_ex : ∀ b : Fin J, ∃ g0 : Fin J, ∀ g : Fin J,
      (B b ∩ 𝒜.groupSet g).card ≤ (B b ∩ 𝒜.groupSet g0).card := by
    intro b
    have : Nonempty (Fin J) := ⟨⟨0, hJ_pos⟩⟩
    obtain ⟨g0, _, hg0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin J))
      (fun g => (B b ∩ 𝒜.groupSet g).card) Finset.univ_nonempty
    exact ⟨g0, fun g => hg0 g (Finset.mem_univ g)⟩
  choose gStar hgStar using hg_ex
  let 𝒜' : CVAssign M J st :=
    { assign := newAssign
      groupCloud := fun b => 𝒜.groupCloud (gStar b)
      groupCloud_isCloud := fun b => 𝒜.groupCloud_isCloud (gStar b)
      atom_inj := fun i₁ i₂ j h1 h2 hat => by
        have h1' : 𝒜.assign i₁ = Sum.inl j := by
          dsimp [newAssign] at h1; cases h : 𝒜.assign i₁ with
          | inl j' => rw [h] at h1; exact h1
          | inr _ => rw [h] at h1; cases h1
        have h2' : 𝒜.assign i₂ = Sum.inl j := by
          dsimp [newAssign] at h2; cases h : 𝒜.assign i₂ with
          | inl j' => rw [h] at h2; exact h2
          | inr _ => rw [h] at h2; cases h2
        exact 𝒜.atom_inj i₁ i₂ j h1' h2' hat }
  have hsing_eq : 𝒜'.singSet = 𝒜.singSet := by
    ext i
    simp only [CVAssign.mem_singSet_iff, 𝒜', newAssign]
    cases 𝒜.assign i <;> simp
  have hspan_le : 𝒜'.cvSpan v ≤ μ := by
    rw [CVAssign.cvSpan_le_iff _ _ hμ.le]
    intro b i₁ i₂ h1 h2
    have hb1 : bin i₁ = b := by
      dsimp [𝒜', newAssign] at h1
      cases h : 𝒜.assign i₁ with
      | inl _ => rw [h] at h1; cases h1
      | inr _ => rw [h] at h1; exact Sum.inr.inj h1
    have hb2 : bin i₂ = b := by
      dsimp [𝒜', newAssign] at h2
      cases h : 𝒜.assign i₂ with
      | inl _ => rw [h] at h2; cases h2
      | inr _ => rw [h] at h2; exact Sum.inr.inj h2
    have hfl1 : Nat.floor ((v i₁ + W.L) / μ) = b.1 := congr_arg Fin.val hb1
    have hfl2 : Nat.floor ((v i₂ + W.L) / μ) = b.1 := congr_arg Fin.val hb2
    have hbd1 := boxReal_bounds ht hv i₁
    have hbd2 := boxReal_bounds ht hv i₂
    have hlo2 : (b.1 : ℝ) ≤ (v i₂ + W.L) / μ := by
      rw [← hfl2]; exact Nat.floor_le (div_nonneg (by linarith [hbd2.1]) hμ.le)
    have hhi1 : (v i₁ + W.L) / μ < (b.1 : ℝ) + 1 := by
      rw [← hfl1]; exact Nat.lt_floor_add_one _
    have hdiff : (v i₁ - v i₂) / μ < 1 := by
      have : (v i₁ - v i₂) / μ = (v i₁ + W.L) / μ - (v i₂ + W.L) / μ := by ring
      linarith
    exact ((div_lt_one hμ).mp hdiff).le
  -- Size lower bound for `S_b = B b ∩ 𝒜.groupSet (gStar b)`: `|B b| ≤ J * |S_b|`.
  have hS_card : ∀ b : Fin J, (B b).card ≤ J * (B b ∩ 𝒜.groupSet (gStar b)).card := by
    intro b
    have hcover : B b = Finset.univ.biUnion (fun g : Fin J => B b ∩ 𝒜.groupSet g) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, CVAssign.mem_groupSet_iff]
      constructor
      · intro hi
        have hna : newAssign i = Sum.inr b := (Finset.mem_filter.mp hi).2
        cases h : 𝒜.assign i with
        | inl _ => dsimp [newAssign] at hna; rw [h] at hna; cases hna
        | inr g => exact ⟨g, hi, rfl⟩
      · rintro ⟨_, hi, _⟩; exact hi
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin J)) (fun g => B b ∩ 𝒜.groupSet g) := by
      intro g₁ _ g₂ _ hne
      exact (𝒜.disjoint_groupSet hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard_sum : (B b).card = ∑ g : Fin J, (B b ∩ 𝒜.groupSet g).card := by
      conv_lhs => rw [hcover]
      exact Finset.card_biUnion (fun g₁ _ g₂ _ hne => hdisj (Set.mem_univ g₁) (Set.mem_univ g₂) hne)
    rw [hcard_sum]
    calc ∑ g : Fin J, (B b ∩ 𝒜.groupSet g).card
        ≤ ∑ _g : Fin J, (B b ∩ 𝒜.groupSet (gStar b)).card :=
          Finset.sum_le_sum (fun g _ => hgStar b g)
      _ = J * (B b ∩ 𝒜.groupSet (gStar b)).card := by simp
  -- Compare `cvMaxObj 𝒜'` against `cvMaxObj 𝒜`.
  obtain ⟨qOpt, hqOpt, _⟩ := cvMaxObj_attained hη0 hη_lt1 hn hMpos v 𝒜'
  let uBin : Fin J → ℝ := fun b => ∑ i ∈ B b, qOpt i
  have huBin_nn : ∀ b, 0 ≤ uBin b := fun b => Finset.sum_nonneg (fun i _ => qOpt.nonneg i)
  let pVal : Fin M → ℝ := fun i =>
    match 𝒜'.assign i with
    | .inl _ => qOpt i
    | .inr b =>
      if i ∈ B b ∩ 𝒜.groupSet (gStar b) then
        uBin b / ((B b ∩ 𝒜.groupSet (gStar b)).card : ℝ)
      else 0
  have hpVal_bin_sum : ∀ b : Fin J, ∑ i ∈ B b, pVal i = uBin b := by
    intro b
    by_cases hB : (B b).Nonempty
    · have hSpos : 0 < (B b ∩ 𝒜.groupSet (gStar b)).card := by
        have h1 := hS_card b
        have h2 : 0 < (B b).card := Finset.card_pos.mpr hB
        by_contra h0; push Not at h0
        have h0' : (B b ∩ 𝒜.groupSet (gStar b)).card = 0 := Nat.eq_zero_of_le_zero h0
        rw [h0', mul_zero] at h1; omega
      have hSposR : (0 : ℝ) < ((B b ∩ 𝒜.groupSet (gStar b)).card : ℝ) := Nat.cast_pos.mpr hSpos
      have hterm : ∀ i ∈ B b, pVal i =
          if i ∈ B b ∩ 𝒜.groupSet (gStar b) then
            uBin b / ((B b ∩ 𝒜.groupSet (gStar b)).card : ℝ) else 0 := by
        intro i hi
        have ha : 𝒜'.assign i = Sum.inr b := (Finset.mem_filter.mp hi).2
        dsimp [pVal]; rw [ha]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hf : (B b).filter (fun i => i ∈ B b ∩ 𝒜.groupSet (gStar b)) = B b ∩ 𝒜.groupSet (gStar b) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hSposR.ne']
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      simp [uBin, hB]
  let p : Simplex (Fin M) :=
    { val := pVal
      nonneg := fun i => by
        dsimp [pVal]
        cases 𝒜'.assign i with
        | inl _ => exact qOpt.nonneg i
        | inr b =>
          dsimp only
          split_ifs
          · exact div_nonneg (huBin_nn b) (Nat.cast_nonneg _)
          · exact le_rfl
      sum_eq_one := by
        rw [𝒜'.sum_univ_eq_sing_add_groups pVal]
        have hsing_sum : ∑ i ∈ 𝒜'.singSet, pVal i = ∑ i ∈ 𝒜'.singSet, qOpt i := by
          apply Finset.sum_congr rfl; intro i hi
          obtain ⟨j, hj⟩ := (𝒜'.mem_singSet_iff i).mp hi
          dsimp [pVal]; rw [hj]
        have hgrp_eq : ∀ b : Fin J, 𝒜'.groupSet b = B b := fun _ => rfl
        simp_rw [hsing_sum, hgrp_eq, hpVal_bin_sum]
        have hq_decomp := 𝒜'.sum_univ_eq_sing_add_groups qOpt.val
        simp_rw [hgrp_eq] at hq_decomp
        dsimp [uBin]
        rw [← hq_decomp, qOpt.sum_eq_one] }
  -- Per-bin energy comparison between `(𝒜', qOpt)` and `(𝒜, p)`.
  have hbin_diff : ∀ b : Fin J,
      (∑ i ∈ B b, (qOpt i * v i + cvCoordD η n 𝒜' i (qOpt i))) -
      (∑ i ∈ B b, (p i * v i + cvCoordD η n 𝒜 i (p i))) ≤
        uBin b * (μ + (1 / η) * Real.log (J : ℝ) / (n : ℝ)) := by
    intro b
    rcases eq_or_lt_of_le (huBin_nn b) with hu0 | hu_pos
    · have hq0 : ∀ i ∈ B b, qOpt i = 0 := by
        intro i hi
        by_contra hne
        have hp : 0 < qOpt i := lt_of_le_of_ne (qOpt.nonneg i) (Ne.symm hne)
        have hge := Finset.single_le_sum (fun j _ => qOpt.nonneg j) hi
        dsimp [uBin] at hu0; linarith
      have hp0 : ∀ i ∈ B b, p i = 0 := by
        intro i hi
        have ha : 𝒜'.assign i = Sum.inr b := (Finset.mem_filter.mp hi).2
        change pVal i = 0; dsimp [pVal]; rw [ha]; dsimp only; rw [← hu0]; simp
      have hL : ∑ i ∈ B b, (qOpt i * v i + cvCoordD η n 𝒜' i (qOpt i)) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        rw [hq0 i hi, zero_mul, zero_add]; unfold cvCoordD groupD; cases 𝒜'.assign i <;> simp
      have hR : ∑ i ∈ B b, (p i * v i + cvCoordD η n 𝒜 i (p i)) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        rw [hp0 i hi, zero_mul, zero_add]; unfold cvCoordD groupD; cases 𝒜.assign i <;> simp
      rw [hL, hR, ← hu0]; norm_num
    · have hB_ne : (B b).Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        dsimp [uBin] at hu_pos; rw [h, Finset.sum_empty] at hu_pos; linarith
      set Sb := B b ∩ 𝒜.groupSet (gStar b)
      have hB_pos : 0 < (B b).card := Finset.card_pos.mpr hB_ne
      have hS_pos : 0 < Sb.card := by
        have h1 := hS_card b
        by_contra h0; push Not at h0
        have h0' : Sb.card = 0 := Nat.eq_zero_of_le_zero h0
        rw [h0', mul_zero] at h1; omega
      have hBR : (0 : ℝ) < ((B b).card : ℝ) := Nat.cast_pos.mpr hB_pos
      have hSR : (0 : ℝ) < (Sb.card : ℝ) := Nat.cast_pos.mpr hS_pos
      -- `v`-part: all elements of `B b` have `v` within `μ` of each other.
      obtain ⟨i_min, hi_min, hmin_v⟩ := Finset.exists_min_image (B b) v hB_ne
      have hv_diff : (∑ i ∈ B b, qOpt i * v i) - (∑ i ∈ B b, p i * v i) ≤ uBin b * μ := by
        have hq_hi : ∑ i ∈ B b, qOpt i * v i ≤ uBin b * (v i_min + μ) := by
          calc ∑ i ∈ B b, qOpt i * v i
              ≤ ∑ i ∈ B b, qOpt i * (v i_min + μ) := by
                apply Finset.sum_le_sum; intro i hi
                have ha1 : 𝒜'.assign i = Sum.inr b := (Finset.mem_filter.mp hi).2
                have ha2 : 𝒜'.assign i_min = Sum.inr b := (Finset.mem_filter.mp hi_min).2
                have hsp : v i - v i_min ≤ μ := (𝒜'.sub_le_cvSpan v ha1 ha2).trans hspan_le
                exact mul_le_mul_of_nonneg_left (by linarith) (qOpt.nonneg i)
            _ = uBin b * (v i_min + μ) := by rw [← Finset.sum_mul]
        have hp_lo : uBin b * v i_min ≤ ∑ i ∈ B b, p i * v i := by
          calc uBin b * v i_min
              = (∑ i ∈ B b, p i) * v i_min := by rw [show ∑ i ∈ B b, p i = uBin b from hpVal_bin_sum b]
            _ = ∑ i ∈ B b, p i * v i_min := Finset.sum_mul _ _ _
            _ ≤ ∑ i ∈ B b, p i * v i := Finset.sum_le_sum (fun i hi =>
                mul_le_mul_of_nonneg_left (hmin_v i hi) (p.nonneg i))
        linarith
      -- `D`-part: shared mode `mb := 𝒜'.groupMode η b = 𝒜.groupMode η (gStar b)`.
      let mb : GroupMode := 𝒜'.groupMode η b
      have hmb_eq : 𝒜.groupMode η (gStar b) = mb := rfl
      have hDq_le : ∑ i ∈ B b, cvCoordD η n 𝒜' i (qOpt i) ≤
          uBin b * groupF η mb (-Real.log (uBin b / ((B b).card : ℝ)) / (n : ℝ)) := by
        let u0 : ℝ := uBin b / ((B b).card : ℝ)
        have hu0 : 0 < u0 := div_pos hu_pos hBR
        have h1 : ∑ i ∈ B b, cvCoordD η n 𝒜' i (qOpt i) = ∑ i ∈ B b, groupD η n mb (qOpt i) := by
          apply Finset.sum_congr rfl; intro i hi
          have ha : 𝒜'.assign i = Sum.inr b := (Finset.mem_filter.mp hi).2
          unfold cvCoordD; rw [ha]
        rw [h1]
        have h2 := Finset.sum_le_sum (s := B b) (fun i _ =>
          groupD_tangent_le hη0 hη_lt1 hn hn_curv mb hu0 (qOpt.nonneg i))
        have hsum_rhs : ∑ i ∈ B b, (groupD η n mb u0 + groupD_deriv η n mb u0 * (qOpt i - u0)) =
            ((B b).card : ℝ) * groupD η n mb u0 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul]
          change ((B b).card : ℝ) * groupD η n mb u0 +
            groupD_deriv η n mb u0 * (uBin b - ((B b).card : ℝ) * u0) = _
          dsimp [u0]; rw [mul_div_cancel₀ _ hBR.ne', sub_self, mul_zero, add_zero]
        rw [hsum_rhs] at h2
        have hval : ((B b).card : ℝ) * groupD η n mb u0 =
            uBin b * groupF η mb (-Real.log u0 / (n : ℝ)) := by
          unfold groupD
          have hnot : ¬ (u0 ≤ 0) := not_le_of_gt hu0
          simp only [hnot, ↓reduceIte, ← mul_assoc]
          dsimp [u0]; rw [mul_div_cancel₀ _ hBR.ne']
        linarith
      have hDp_eq : ∑ i ∈ B b, cvCoordD η n 𝒜 i (p i) =
          uBin b * groupF η mb (-Real.log (uBin b / (Sb.card : ℝ)) / (n : ℝ)) := by
        have hterm : ∀ i ∈ B b, cvCoordD η n 𝒜 i (p i) =
            if i ∈ Sb then groupD η n mb (uBin b / (Sb.card : ℝ)) else 0 := by
          intro i hi
          have ha' : 𝒜'.assign i = Sum.inr b := (Finset.mem_filter.mp hi).2
          split_ifs with hiS
          · have ha : 𝒜.assign i = Sum.inr (gStar b) :=
              (𝒜.mem_groupSet_iff (gStar b) i).mp (Finset.mem_inter.mp hiS).2
            have hp_eq : p i = uBin b / (Sb.card : ℝ) := by
              change pVal i = _; dsimp [pVal]; rw [ha']; dsimp only; simp [Sb, hiS]
            rw [hp_eq]; unfold cvCoordD; rw [ha]; dsimp only; rw [hmb_eq]
          · have hp_eq : p i = 0 := by
              change pVal i = _; dsimp [pVal]; rw [ha']; dsimp only; simp [Sb, hiS]
            rw [hp_eq]; unfold cvCoordD groupD; cases 𝒜.assign i <;> simp
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        have hf : (B b).filter (fun i => i ∈ Sb) = Sb := by
          ext i; simp only [Finset.mem_filter, Sb, Finset.mem_inter]; tauto
        rw [hf, Finset.sum_const, nsmul_eq_mul]
        unfold groupD
        have huS : 0 < uBin b / (Sb.card : ℝ) := div_pos hu_pos hSR
        have hnot : ¬ (uBin b / (Sb.card : ℝ) ≤ 0) := not_le_of_gt huS
        simp only [hnot, ↓reduceIte, ← mul_assoc, mul_div_cancel₀ _ hSR.ne']
      -- Compare `groupF` at `s₁ = -log(uBin b / |B b|) / n` vs `s₂ = -log(uBin b / |Sb|) / n`.
      have hf_diff : groupF η mb (-Real.log (uBin b / ((B b).card : ℝ)) / (n : ℝ)) -
          groupF η mb (-Real.log (uBin b / (Sb.card : ℝ)) / (n : ℝ)) ≤
            (1 / η) * Real.log (J : ℝ) / (n : ℝ) := by
        have hlip := groupF_lipschitz hη0 hη_lt1 mb
          (-Real.log (uBin b / ((B b).card : ℝ)) / (n : ℝ))
          (-Real.log (uBin b / (Sb.card : ℝ)) / (n : ℝ))
        have h1 := (le_abs_self _).trans hlip
        have hs_eq : (-Real.log (uBin b / ((B b).card : ℝ)) / (n : ℝ)) -
            (-Real.log (uBin b / (Sb.card : ℝ)) / (n : ℝ)) =
            Real.log (((B b).card : ℝ) / (Sb.card : ℝ)) / (n : ℝ) := by
          rw [Real.log_div hu_pos.ne' hBR.ne', Real.log_div hu_pos.ne' hSR.ne',
            Real.log_div hBR.ne' hSR.ne']
          ring
        have hle_ratio : 1 ≤ ((B b).card : ℝ) / (Sb.card : ℝ) := by
          rw [one_le_div hSR]
          exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
        have hratio_le : ((B b).card : ℝ) / (Sb.card : ℝ) ≤ (J : ℝ) := by
          rw [div_le_iff₀ hSR]
          have h := hS_card b
          have h' : ((B b).card : ℝ) ≤ ((J * Sb.card : ℕ) : ℝ) := Nat.cast_le.mpr h
          push_cast at h'; linarith
        have hlog_nn : 0 ≤ Real.log (((B b).card : ℝ) / (Sb.card : ℝ)) := Real.log_nonneg hle_ratio
        have hlog_le : Real.log (((B b).card : ℝ) / (Sb.card : ℝ)) ≤ Real.log (J : ℝ) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one hle_ratio) hratio_le
        rw [hs_eq, abs_of_nonneg (div_nonneg hlog_nn hnR.le)] at h1
        have h2 : (1 / η) * (Real.log (((B b).card : ℝ) / (Sb.card : ℝ)) / (n : ℝ)) ≤
            (1 / η) * (Real.log (J : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hnR.le) (by positivity)
        have h3 : (1 / η) * (Real.log (J : ℝ) / (n : ℝ)) = (1 / η) * Real.log (J : ℝ) / (n : ℝ) := by ring
        linarith
      have hD_diff : (∑ i ∈ B b, cvCoordD η n 𝒜' i (qOpt i)) - (∑ i ∈ B b, cvCoordD η n 𝒜 i (p i)) ≤
          uBin b * ((1 / η) * Real.log (J : ℝ) / (n : ℝ)) := by
        rw [hDp_eq]
        nlinarith [mul_le_mul_of_nonneg_left hf_diff hu_pos.le]
      simp_rw [Finset.sum_add_distrib]
      linarith
  -- Aggregate over singletons and all bins `b : Fin J`.
  have hobj_diff : cvObj η n v 𝒜' qOpt - cvObj η n v 𝒜 p ≤
      3 * μ + (1 / η) * Real.log (J : ℝ) / (n : ℝ) := by
    have hsing_eq_sum : ∑ i ∈ 𝒜'.singSet, (qOpt i * v i + cvCoordD η n 𝒜' i (qOpt i)) =
        ∑ i ∈ 𝒜'.singSet, (p i * v i + cvCoordD η n 𝒜 i (p i)) := by
      apply Finset.sum_congr rfl; intro i hi
      obtain ⟨j, hj⟩ := (𝒜'.mem_singSet_iff i).mp hi
      have hp_eq : p i = qOpt i := by change pVal i = _; dsimp [pVal]; rw [hj]
      have ha_eq : 𝒜.assign i = Sum.inl j := by
        dsimp [𝒜', newAssign] at hj
        cases h : 𝒜.assign i with
        | inl j' => rw [h] at hj; exact hj
        | inr _ => rw [h] at hj; cases hj
      rw [hp_eq]; unfold cvCoordD; rw [hj, ha_eq]
    have hsum_uBin : ∑ b : Fin J, uBin b ≤ 1 := by
      have h := 𝒜'.sum_univ_eq_sing_add_groups qOpt.val
      rw [qOpt.sum_eq_one] at h
      have hnn : 0 ≤ ∑ i ∈ 𝒜'.singSet, qOpt i := Finset.sum_nonneg (fun i _ => qOpt.nonneg i)
      change ∑ b : Fin J, ∑ i ∈ 𝒜'.groupSet b, qOpt i ≤ 1
      linarith
    have henergy_diff :
        (∑ i : Fin M, (qOpt i * v i + cvCoordD η n 𝒜' i (qOpt i))) -
        (∑ i : Fin M, (p i * v i + cvCoordD η n 𝒜 i (p i))) ≤
          μ + (1 / η) * Real.log (J : ℝ) / (n : ℝ) := by
      rw [𝒜'.sum_univ_eq_sing_add_groups (fun i => qOpt i * v i + cvCoordD η n 𝒜' i (qOpt i)),
          𝒜'.sum_univ_eq_sing_add_groups (fun i => p i * v i + cvCoordD η n 𝒜 i (p i)),
          hsing_eq_sum]
      have hsub : (∑ b : Fin J, ∑ i ∈ B b, (qOpt i * v i + cvCoordD η n 𝒜' i (qOpt i))) -
          (∑ b : Fin J, ∑ i ∈ B b, (p i * v i + cvCoordD η n 𝒜 i (p i))) =
          ∑ b : Fin J, ((∑ i ∈ B b, (qOpt i * v i + cvCoordD η n 𝒜' i (qOpt i))) -
            (∑ i ∈ B b, (p i * v i + cvCoordD η n 𝒜 i (p i)))) :=
        (Finset.sum_sub_distrib _ _).symm
      have hgrp_eq : ∀ b : Fin J, 𝒜'.groupSet b = B b := fun _ => rfl
      simp_rw [hgrp_eq]
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J))) (fun b _ => hbin_diff b)
      rw [← Finset.sum_mul] at h1
      have hcoef_nn : 0 ≤ μ + (1 / η) * Real.log (J : ℝ) / (n : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hJ_pos)
        positivity
      have h2 := mul_le_mul_of_nonneg_right hsum_uBin hcoef_nn
      linarith
    have hreg_p1 : ∑ g : Fin J, (∑ i ∈ 𝒜.groupSet g, p i) ^ 2 ≤ 1 := by
      have hsq : ∀ g : Fin J, (∑ i ∈ 𝒜.groupSet g, p i) ^ 2 ≤ ∑ i ∈ 𝒜.groupSet g, p i := by
        intro g
        have hnn : 0 ≤ ∑ i ∈ 𝒜.groupSet g, p i := Finset.sum_nonneg (fun i _ => p.nonneg i)
        have hle : ∑ i ∈ 𝒜.groupSet g, p i ≤ 1 := by
          rw [← p.sum_eq_one]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => p.nonneg i)
        nlinarith
      calc ∑ g : Fin J, (∑ i ∈ 𝒜.groupSet g, p i) ^ 2
          ≤ ∑ g : Fin J, ∑ i ∈ 𝒜.groupSet g, p i := Finset.sum_le_sum (fun g _ => hsq g)
        _ ≤ (∑ i ∈ 𝒜.singSet, p i) + ∑ g : Fin J, ∑ i ∈ 𝒜.groupSet g, p i := by
            linarith [Finset.sum_nonneg (s := 𝒜.singSet) (fun i _ => p.nonneg i)]
        _ = ∑ i : Fin M, p i := (𝒜.sum_univ_eq_sing_add_groups p.val).symm
        _ = 1 := p.sum_eq_one
    have hreg_p2 : ∑ i : Fin M, (p i) ^ 2 ≤ 1 := by
      calc ∑ i : Fin M, (p i) ^ 2
          ≤ ∑ i : Fin M, p i := Finset.sum_le_sum (fun i _ => by nlinarith [p.nonneg i, p.le_one i])
        _ = 1 := p.sum_eq_one
    have hreg_q1 : 0 ≤ ∑ g : Fin J, (∑ i ∈ 𝒜'.groupSet g, qOpt i) ^ 2 :=
      Finset.sum_nonneg (fun g _ => sq_nonneg _)
    have hreg_q2 : 0 ≤ ∑ i : Fin M, (qOpt i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    unfold cvObj cvObjFun
    change _ - μ * _ - μ * _ - (_ - μ * _ - μ * _) ≤ _
    nlinarith
  have hmax_diff : cvMaxObj η n v 𝒜' - cvMaxObj η n v 𝒜 ≤ 4 * μ := by
    have h1 := cvObj_le_cvMaxObj hη0 hη_lt1 hn hMpos v 𝒜 p
    rw [← hqOpt]
    linarith [hobj_diff, hn_logJ]
  have hopt : η * 𝒜.cvSpan v + beta_param η * ((𝒜.singSet).card : ℝ) + cvMaxObj η n v 𝒜 ≤
      η * 𝒜'.cvSpan v + beta_param η * ((𝒜'.singSet).card : ℝ) + cvMaxObj η n v 𝒜' := by
    rw [h𝒜]; exact Phi_CV_le hη0 hη_lt1 hn hMpos v st 𝒜'
  rw [hsing_eq] at hopt
  have hregroup_hyp : η * (𝒜.cvSpan v - μ) ≤ 4 * μ := by
    nlinarith [mul_le_mul_of_nonneg_left hspan_le hη0.le]
  exact RateChecks.Records.regroup hη0 hη1 rfl hregroup_hyp

/-! ### 5. Optimal Probability Structure, KKT, Slope Spread, and Heavy-Atom Bound (CV §4) -/

/-- At an optimal probability vector `pOpt`, every non-singleton (group) coordinate is strictly positive. -/
theorem cv_opt_group_pos {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) {n M J K : ℕ}
    (hn : 0 < n) (hn_curv : 2 / η ^ 4 ≤ (n : ℝ))
    (X : Fin M → ℝ) {st : GameState K} (𝒜 : CVAssign M J st)
    {pOpt : Simplex (Fin M)} (hpOpt : ∀ q : Simplex (Fin M), cvObj η n X 𝒜 q ≤ cvObj η n X 𝒜 pOpt)
    {i₀ : Fin M} {g : Fin J} (hi₀ : 𝒜.assign i₀ = Sum.inr g) :
    0 < pOpt i₀ := by
  classical
  have hη_lt1 : η < 1 := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_contra hle
  push Not at hle
  have hp0 : pOpt i₀ = 0 := le_antisymm hle (pOpt.nonneg i₀)
  obtain ⟨i₁, hi₁_pos⟩ := simplex_exists_pos pOpt
  have hne01 : i₀ ≠ i₁ := by intro h; subst h; linarith
  have hi₁_le1 : pOpt i₁ ≤ 1 := pOpt.le_one i₁
  let uMid : ℝ := pOpt i₁ / 2
  have huMid : 0 < uMid := by dsimp [uMid]; linarith
  have huMid_lt1 : uMid < 1 := by dsimp [uMid]; linarith
  -- Explicit linear lower-bound slope for the `i₁` term on `ε ∈ (0, uMid]`.
  let slope1 : ℝ :=
    match 𝒜.assign i₁ with
    | .inl j => X i₁ + (-(st.recs[j]).score - 6 * η)
    | .inr g₁ => X i₁ + groupD_deriv η n (𝒜.groupMode η g₁) uMid
  have hi1_lower : ∀ ε : ℝ, 0 < ε → ε ≤ uMid →
      -slope1 * ε ≤
        ((pOpt i₁ - ε) * X i₁ + cvCoordD η n 𝒜 i₁ (pOpt i₁ - ε)) -
        (pOpt i₁ * X i₁ + cvCoordD η n 𝒜 i₁ (pOpt i₁)) := by
    intro ε hε hε_le
    have hu_ge : uMid ≤ pOpt i₁ - ε := by dsimp [uMid] at hε_le ⊢; linarith
    have hu_pos : 0 < pOpt i₁ - ε := lt_of_lt_of_le huMid hu_ge
    dsimp only [slope1]; unfold cvCoordD
    cases ha1 : 𝒜.assign i₁ with
    | inl j =>
      dsimp only
      have hnot1 : ¬ (pOpt i₁ - ε ≤ 0) := not_le_of_gt hu_pos
      have hnot2 : ¬ (pOpt i₁ ≤ 0) := not_le_of_gt hi₁_pos
      simp only [hnot1, hnot2, ↓reduceIte]
      have hsc : (st.recs[j]).score = (st.recs[j.1]).score := rfl
      rw [hsc]
      linarith
    | inr g₁ =>
      dsimp only
      have htan := groupD_tangent_le hη0 hη_lt1 hn hn_curv (𝒜.groupMode η g₁) hu_pos hi₁_pos.le
      have hcurv := groupD_deriv_sub_ge_half hη0 hη_lt1 hn hn_curv (𝒜.groupMode η g₁) huMid hu_ge
      have hlog_nn : 0 ≤ Real.log ((pOpt i₁ - ε) / uMid) :=
        Real.log_nonneg ((one_le_div huMid).mpr hu_ge)
      have hderiv_le : groupD_deriv η n (𝒜.groupMode η g₁) (pOpt i₁ - ε) ≤
          groupD_deriv η n (𝒜.groupMode η g₁) uMid := by
        have hpos : 0 ≤ (1 / (2 * (n : ℝ))) * Real.log ((pOpt i₁ - ε) / uMid) := by positivity
        linarith
      have hstep : pOpt i₁ - (pOpt i₁ - ε) = ε := by ring
      rw [hstep] at htan
      nlinarith
  -- Choose a small positive `ε ≤ uMid` so `-log ε / n` overwhelms all linear costs.
  let m0 : GroupMode := 𝒜.groupMode η g
  let Kconst : ℝ := -(X i₀ + groupF η m0 0) + |slope1| + 4 * mu_param η * ((J : ℝ) + 1)
  let ε : ℝ := min uMid (Real.exp (-(n : ℝ) * (max 0 Kconst + 1)))
  have hε_pos : 0 < ε := lt_min huMid (Real.exp_pos _)
  have hε_le_mid : ε ≤ uMid := min_le_left _ _
  have hε_le_exp : ε ≤ Real.exp (-(n : ℝ) * (max 0 Kconst + 1)) := min_le_right _ _
  have hε_lt1 : ε < 1 := lt_of_le_of_lt hε_le_mid huMid_lt1
  have hε_lt_i1 : ε < pOpt i₁ := lt_of_le_of_lt hε_le_mid (by dsimp [uMid]; linarith)
  let pEps : Simplex (Fin M) :=
    { val := fun i => if i = i₀ then ε else if i = i₁ then pOpt i₁ - ε else pOpt i
      nonneg := fun i => by
        split_ifs with h1 h2
        · exact hε_pos.le
        · linarith
        · exact pOpt.nonneg i
      sum_eq_one := by
        have h1 : ∀ i : Fin M,
            (if i = i₀ then ε else if i = i₁ then pOpt i₁ - ε else pOpt i) =
            pOpt i + (if i = i₀ then ε else 0) + (if i = i₁ then -ε else 0) := by
          intro i
          by_cases hi0 : i = i₀
          · subst hi0; simp [hp0, hne01]
          · by_cases hi1 : i = i₁
            · subst hi1; simp [hi0]; ring
            · simp [hi0, hi1]
        simp_rw [h1, Finset.sum_add_distrib, pOpt.sum_eq_one]
        simp [Finset.sum_ite_eq'] }
  -- Bound energy gain at `i₀`.
  have hi0_gain : ε * (X i₀ + groupF η m0 0 + (-Real.log ε / (n : ℝ))) ≤
      pEps i₀ * X i₀ + cvCoordD η n 𝒜 i₀ (pEps i₀) := by
    have hpE0 : pEps i₀ = ε := by simp [pEps]
    rw [hpE0]
    unfold cvCoordD groupD
    rw [hi₀]
    have hnot : ¬ (ε ≤ 0) := not_le_of_gt hε_pos
    simp only [hnot, ↓reduceIte]
    have hs_nn : 0 ≤ -Real.log ε / (n : ℝ) :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hε_pos.le hε_lt1.le)) hnR.le
    have hf_ge := groupF_sub_ge hη0 hη_lt1 m0 hs_nn
    have hfd1 : 1 ≤ groupFDeriv η m0 0 := (groupFDeriv_bounds hη0 hη_lt1 m0 0).1
    have hlin : -Real.log ε / (n : ℝ) ≤ groupFDeriv η m0 0 * (-Real.log ε / (n : ℝ) - 0) := by
      rw [sub_zero]; nlinarith
    have hge : groupF η m0 0 + (-Real.log ε / (n : ℝ)) ≤ groupF η m0 (-Real.log ε / (n : ℝ)) := by
      linarith
    nlinarith
  have hi0_old : pOpt i₀ * X i₀ + cvCoordD η n 𝒜 i₀ (pOpt i₀) = 0 := by
    rw [hp0, zero_mul, zero_add]; unfold cvCoordD groupD; rw [hi₀]; simp
  -- Bound total energy change.
  have henergy_diff :
      ε * (X i₀ + groupF η m0 0 + (-Real.log ε / (n : ℝ)) - slope1) ≤
      (∑ i : Fin M, (pEps i * X i + cvCoordD η n 𝒜 i (pEps i))) -
      (∑ i : Fin M, (pOpt i * X i + cvCoordD η n 𝒜 i (pOpt i))) := by
    rw [← Finset.sum_sub_distrib]
    have hother : ∀ i : Fin M, i ≠ i₀ → i ≠ i₁ →
        (pEps i * X i + cvCoordD η n 𝒜 i (pEps i)) - (pOpt i * X i + cvCoordD η n 𝒜 i (pOpt i)) = 0 := by
      intro i h1 h2
      have heq : pEps i = pOpt i := by simp [pEps, h1, h2]
      rw [heq, sub_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi1_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase _ _ hi1_mem]
    have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
        ((pEps x * X x + cvCoordD η n 𝒜 x (pEps x)) - (pOpt x * X x + cvCoordD η n 𝒜 x (pOpt x))) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      exact hother x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    rw [hrest, add_zero, hi0_old, sub_zero]
    have hpE1 : pEps i₁ = pOpt i₁ - ε := by simp [pEps, hne01.symm]
    rw [hpE1]
    have h1 := hi1_lower ε hε_pos hε_le_mid
    linarith
  -- Bound quadratic regularization changes by `4 * μ * (J + 1) * ε`.
  have hreg1_diff :
      (∑ g' : Fin J, (∑ i ∈ 𝒜.groupSet g', pEps i) ^ 2) -
      (∑ g' : Fin J, (∑ i ∈ 𝒜.groupSet g', pOpt i) ^ 2) ≤ 4 * (J : ℝ) * ε := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ g' : Fin J,
        (∑ i ∈ 𝒜.groupSet g', pEps i) ^ 2 - (∑ i ∈ 𝒜.groupSet g', pOpt i) ^ 2 ≤ 4 * ε := by
      intro g'
      set a := ∑ i ∈ 𝒜.groupSet g', pEps i
      set b := ∑ i ∈ 𝒜.groupSet g', pOpt i
      have ha_le : a ≤ 1 := by
        rw [← pEps.sum_eq_one]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => pEps.nonneg i)
      have hb_le : b ≤ 1 := by
        rw [← pOpt.sum_eq_one]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => pOpt.nonneg i)
      have ha_nn : 0 ≤ a := Finset.sum_nonneg (fun i _ => pEps.nonneg i)
      have hb_nn : 0 ≤ b := Finset.sum_nonneg (fun i _ => pOpt.nonneg i)
      have hab : a - b ≤ 2 * ε := by
        have hdiff_i : ∀ i : Fin M, pEps i - pOpt i ≤ if i = i₀ then ε else 0 := by
          intro i; dsimp [pEps]
          split_ifs with h1 h2
          · subst h1; linarith
          · subst h2; linarith
          · linarith
        calc a - b = ∑ i ∈ 𝒜.groupSet g', (pEps i - pOpt i) := (Finset.sum_sub_distrib _ _).symm
          _ ≤ ∑ i ∈ 𝒜.groupSet g', (if i = i₀ then ε else 0) :=
              Finset.sum_le_sum (fun i _ => hdiff_i i)
          _ ≤ ∑ i : Fin M, (if i = i₀ then ε else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by split_ifs <;> linarith)
          _ = ε := by simp
          _ ≤ 2 * ε := by linarith
      have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
      rw [hfac]
      nlinarith
    calc ∑ g' : Fin J, ((∑ i ∈ 𝒜.groupSet g', pEps i) ^ 2 - (∑ i ∈ 𝒜.groupSet g', pOpt i) ^ 2)
        ≤ ∑ _g' : Fin J, (4 * ε) := Finset.sum_le_sum (fun g' _ => hterm g')
      _ = 4 * (J : ℝ) * ε := by simp; ring
  have hreg2_diff :
      (∑ i : Fin M, (pEps i) ^ 2) - (∑ i : Fin M, (pOpt i) ^ 2) ≤ 4 * ε := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi1_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase _ _ hi1_mem]
    have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁, ((pEps x) ^ 2 - (pOpt x) ^ 2) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have h1 : x ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have h2 : x ≠ i₁ := Finset.ne_of_mem_erase hx
      have heq : pEps x = pOpt x := by simp [pEps, h1, h2]
      rw [heq, sub_self]
    rw [hrest, add_zero]
    have hpE0 : pEps i₀ = ε := by simp [pEps]
    have hpE1 : pEps i₁ = pOpt i₁ - ε := by simp [pEps, hne01.symm]
    rw [hpE0, hpE1, hp0]
    nlinarith
  have hlog_big : max 0 Kconst + 1 ≤ -Real.log ε / (n : ℝ) := by
    have h1 := Real.log_le_log hε_pos hε_le_exp
    rw [Real.log_exp] at h1
    rw [le_div_iff₀ hnR]
    linarith
  have hstrict : 0 < cvObj η n X 𝒜 pEps - cvObj η n X 𝒜 pOpt := by
    unfold cvObj cvObjFun
    have hmu : 0 < mu_param η := mu_param_pos hη0
    have h1 : Kconst < -Real.log ε / (n : ℝ) := by linarith [le_max_right (0 : ℝ) Kconst]
    have h2 : 0 < X i₀ + groupF η m0 0 + (-Real.log ε / (n : ℝ)) - slope1 -
        4 * mu_param η * ((J : ℝ) + 1) := by
      dsimp [Kconst] at h1
      linarith [le_abs_self slope1]
    have hpos_eps : 0 < ε * (X i₀ + groupF η m0 0 + (-Real.log ε / (n : ℝ)) - slope1 -
        4 * mu_param η * ((J : ℝ) + 1)) := mul_pos hε_pos h2
    have hreg_tot : mu_param η * ((∑ g' : Fin J, (∑ i ∈ 𝒜.groupSet g', pEps i) ^ 2) -
        (∑ g' : Fin J, (∑ i ∈ 𝒜.groupSet g', pOpt i) ^ 2)) +
        mu_param η * ((∑ i : Fin M, (pEps i) ^ 2) - (∑ i : Fin M, (pOpt i) ^ 2)) ≤
        4 * mu_param η * ((J : ℝ) + 1) * ε := by
      nlinarith
    linarith
  linarith [hpOpt pEps]

/-- Coordinate gradient of `cvObj η n X 𝒜` at `p` (well-defined whenever all group coords are `> 0`). -/
noncomputable def cvGrad (η : ℝ) (n : ℕ) {M J K : ℕ} (X : Fin M → ℝ) {st : GameState K}
    (𝒜 : CVAssign M J st) (p : Simplex (Fin M)) (i : Fin M) : ℝ :=
  X i + cvCoordD_deriv η n 𝒜 i (p i) -
    (match 𝒜.assign i with
     | .inl _ => 0
     | .inr g => 2 * mu_param η * ∑ j ∈ 𝒜.groupSet g, p j) -
    2 * mu_param η * p i

/-- Helper: right-derivative at a maximum on `[0, 1]` is `≤ 0`. -/
private lemma deriv_within_Ici_nonpos_of_max_Icc {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt f d (Set.Ici 0) 0) (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ f 0) :
    d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have htend : Tendsto (fun t => (f t - f 0) / t) (𝓝[>] 0) (𝓝 d) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp (hd.mono Set.Ioi_subset_Ici_self))
    have hdiff : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
    rw [hdiff] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htp : 0 < t := Set.mem_Ioi.mp ht
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (f t - f 0) / t :=
    htend.eventually (lt_mem_nhds hpos)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
  have hft : f t ≤ f 0 := hmax t ⟨h3.le, h2.le⟩
  have hnonpos : (f t - f 0) / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h3.le
  linarith

/-- Helper: left-derivative at a maximum on `[0, 1]` at right endpoint `1` is `≥ 0`. -/
private lemma deriv_nonneg_of_max_Icc_right {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 1) (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ f 1) :
    0 ≤ d := by
  let g : ℝ → ℝ := fun t => f (1 - t)
  have hg_d : HasDerivWithinAt g (-d) (Set.Ici 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have h2 := HasDerivAt.comp 0 (by simpa using hd) h1
    have h3 : HasDerivAt g (-d) 0 := by
      convert h2 using 1
      · funext t; rfl
      · ring
    exact h3.hasDerivWithinAt
  have hg_max : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ g 0 := by
    intro t ht; dsimp [g]; rw [sub_zero]
    exact hmax (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  linarith [deriv_within_Ici_nonpos_of_max_Icc hg_d hg_max]

/-- **CV §4 First-Order Variational Inequality (KKT)**:
    at an optimal `pOpt`, `∑ i, (v i - pOpt i) * cvGrad η n X 𝒜 pOpt i ≤ 0` for all `v : Simplex (Fin M)`. -/
theorem cv_opt_kkt {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) {n M J K : ℕ}
    (hn : 0 < n) (hn_curv : 2 / η ^ 4 ≤ (n : ℝ))
    (X : Fin M → ℝ) {st : GameState K} (𝒜 : CVAssign M J st)
    {pOpt : Simplex (Fin M)} (hpOpt : ∀ q : Simplex (Fin M), cvObj η n X 𝒜 q ≤ cvObj η n X 𝒜 pOpt)
    (v : Simplex (Fin M)) :
    ∑ i : Fin M, (v i - pOpt i) * cvGrad η n X 𝒜 pOpt i ≤ 0 := by
  have hη_lt1 : η < 1 := by linarith
  let seg : ℝ → Fin M → ℝ := fun t i => (1 - t) * pOpt i + t * v i
  have hseg_deriv : ∀ i : Fin M, HasDerivAt (fun t => seg t i) (v i - pOpt i) 0 := by
    intro i
    have h1 : HasDerivAt (fun t => (1 - t) * pOpt i) (-1 * pOpt i) 0 :=
      ((hasDerivAt_id 0).const_sub 1).mul_const (pOpt i)
    have h2 : HasDerivAt (fun t => t * v i) (1 * v i) 0 :=
      (hasDerivAt_id 0).mul_const (v i)
    have h3 := h1.fun_add h2
    convert h3 using 1; ring
  have hseg_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ seg t i := fun t ht i =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (pOpt.nonneg i)) (mul_nonneg ht.1 (v.nonneg i))
  -- Derivative of each energy term on `Ici 0` at `0`.
  have hcoord_d : ∀ i : Fin M,
      HasDerivWithinAt (fun t => seg t i * X i + cvCoordD η n 𝒜 i (seg t i))
        ((v i - pOpt i) * (X i + cvCoordD_deriv η n 𝒜 i (pOpt i))) (Set.Ici 0) 0 := by
    intro i
    have hlin : HasDerivWithinAt (fun t => seg t i * X i) ((v i - pOpt i) * X i) (Set.Ici 0) 0 :=
      ((hseg_deriv i).mul_const (X i)).hasDerivWithinAt
    have hD : HasDerivWithinAt (fun t => cvCoordD η n 𝒜 i (seg t i))
        ((v i - pOpt i) * cvCoordD_deriv η n 𝒜 i (pOpt i)) (Set.Ici 0) 0 := by
      cases ha : 𝒜.assign i with
      | inl j =>
        have hlinD : HasDerivWithinAt (fun t => seg t i * (-(st.recs[j]).score - 6 * η))
            ((v i - pOpt i) * (-(st.recs[j]).score - 6 * η)) (Set.Ici 0) 0 :=
          ((hseg_deriv i).mul_const _).hasDerivWithinAt
        have hval_deriv : cvCoordD_deriv η n 𝒜 i (pOpt i) = -(st.recs[j]).score - 6 * η := by
          unfold cvCoordD_deriv; rw [ha]
        rw [hval_deriv]
        refine hlinD.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))] with t ht
          have hnn : 0 ≤ seg t i := hseg_nn t ⟨ht.1, ht.2.le⟩ i
          unfold cvCoordD; rw [ha]; dsimp only
          rcases eq_or_lt_of_le hnn with h0 | hp
          · rw [← h0]; simp
          · have hnot : ¬ (seg t i ≤ 0) := not_le_of_gt hp; simp [hnot]
        · have hnn : 0 ≤ seg 0 i := by simp [seg, pOpt.nonneg i]
          unfold cvCoordD; rw [ha]; dsimp only
          rcases eq_or_lt_of_le hnn with h0 | hp
          · rw [← h0]; simp
          · have hnot : ¬ (seg 0 i ≤ 0) := not_le_of_gt hp; simp [hnot]
      | inr g =>
        have hp_pos : 0 < pOpt i := cv_opt_group_pos hη0 hη1 hn hn_curv X 𝒜 hpOpt ha
        have hseg0 : seg 0 i = pOpt i := by simp [seg]
        have hd_g := groupD_hasDerivAt hη0 hη_lt1 hn (𝒜.groupMode η g) (hseg0 ▸ hp_pos)
        have hcomp := HasDerivAt.comp 0 hd_g (hseg_deriv i)
        have hEq_fun : (fun t => cvCoordD η n 𝒜 i (seg t i)) =
            groupD η n (𝒜.groupMode η g) ∘ (fun t => seg t i) := by
          funext t; unfold cvCoordD; rw [ha]; rfl
        have hEq_d : (v i - pOpt i) * cvCoordD_deriv η n 𝒜 i (pOpt i) =
            groupD_deriv η n (𝒜.groupMode η g) (seg 0 i) * (v i - pOpt i) := by
          rw [hseg0]; unfold cvCoordD_deriv; rw [ha]; dsimp only; ring
        rw [hEq_fun, hEq_d]
        exact hcomp.hasDerivWithinAt
    have hsum := hlin.fun_add hD
    convert hsum using 1; ring
  -- Derivative of the two quadratic regularization terms.
  have hreg1_d : HasDerivWithinAt (fun t => ∑ g : Fin J, (∑ i ∈ 𝒜.groupSet g, seg t i) ^ 2)
      (∑ g : Fin J, 2 * (∑ i ∈ 𝒜.groupSet g, pOpt i) * (∑ i ∈ 𝒜.groupSet g, (v i - pOpt i)))
      (Set.Ici 0) 0 := by
    have hterm : ∀ g : Fin J, HasDerivAt (fun t => (∑ i ∈ 𝒜.groupSet g, seg t i) ^ 2)
        (2 * (∑ i ∈ 𝒜.groupSet g, pOpt i) * (∑ i ∈ 𝒜.groupSet g, (v i - pOpt i))) 0 := by
      intro g
      have hs : HasDerivAt (fun t => ∑ i ∈ 𝒜.groupSet g, seg t i)
          (∑ i ∈ 𝒜.groupSet g, (v i - pOpt i)) 0 :=
        HasDerivAt.fun_sum (fun i _ => hseg_deriv i)
      have hsq := hs.pow 2
      have h0 : ∑ i ∈ 𝒜.groupSet g, seg 0 i = ∑ i ∈ 𝒜.groupSet g, pOpt i := by
        apply Finset.sum_congr rfl; intro i _; simp [seg]
      rw [h0] at hsq
      convert hsq using 1; norm_num
    exact (HasDerivAt.fun_sum (fun g _ => hterm g)).hasDerivWithinAt
  have hreg2_d : HasDerivWithinAt (fun t => ∑ i : Fin M, (seg t i) ^ 2)
      (∑ i : Fin M, 2 * pOpt i * (v i - pOpt i)) (Set.Ici 0) 0 := by
    have hterm : ∀ i : Fin M, HasDerivAt (fun t => (seg t i) ^ 2) (2 * pOpt i * (v i - pOpt i)) 0 := by
      intro i
      have hsq := (hseg_deriv i).pow 2
      have h0 : seg 0 i = pOpt i := by simp [seg]
      rw [h0] at hsq
      convert hsq using 1; norm_num
    exact (HasDerivAt.fun_sum (fun i _ => hterm i)).hasDerivWithinAt
  -- Combine all derivatives and simplify to `∑ i, (v i - pOpt i) * cvGrad η n X 𝒜 pOpt i`.
  have htot_d : HasDerivWithinAt (fun t => cvObjFun η n X 𝒜 (seg t))
      (∑ i : Fin M, (v i - pOpt i) * cvGrad η n X 𝒜 pOpt i) (Set.Ici 0) 0 := by
    have h1 := HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin M))) (fun i _ => hcoord_d i)
    have h2 := (h1.fun_sub (hreg1_d.const_mul (mu_param η))).fun_sub (hreg2_d.const_mul (mu_param η))
    convert h2 using 1
    · funext t; rfl
    · have hgrp_rewrite :
          mu_param η * (∑ g : Fin J, 2 * (∑ j ∈ 𝒜.groupSet g, pOpt j) * ∑ i ∈ 𝒜.groupSet g, (v i - pOpt i)) =
          ∑ i : Fin M, (v i - pOpt i) *
            (match 𝒜.assign i with | .inl _ => 0 | .inr g => 2 * mu_param η * ∑ j ∈ 𝒜.groupSet g, pOpt j) := by
        rw [𝒜.sum_univ_eq_sing_add_groups]
        have hsing0 : ∑ i ∈ 𝒜.singSet, (v i - pOpt i) *
            (match 𝒜.assign i with | .inl _ => 0 | .inr g => 2 * mu_param η * ∑ j ∈ 𝒜.groupSet g, pOpt j) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          obtain ⟨j, hj⟩ := (𝒜.mem_singSet_iff i).mp hi
          rw [hj]; simp
        rw [hsing0, zero_add, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro g _
        have hinner : ∑ i ∈ 𝒜.groupSet g, (v i - pOpt i) *
            (match 𝒜.assign i with | .inl _ => 0 | .inr g' => 2 * mu_param η * ∑ j ∈ 𝒜.groupSet g', pOpt j) =
            (∑ i ∈ 𝒜.groupSet g, (v i - pOpt i)) * (2 * mu_param η * ∑ j ∈ 𝒜.groupSet g, pOpt j) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i hi
          have ha : 𝒜.assign i = Sum.inr g := (𝒜.mem_groupSet_iff g i).mp hi
          rw [ha]
        rw [hinner]; ring
      unfold cvGrad
      have hL1 : ∑ i : Fin M, (v i - pOpt i) *
          (X i + cvCoordD_deriv η n 𝒜 i (pOpt i) -
            (match 𝒜.assign i with | .inl _ => 0 | .inr g => 2 * mu_param η * ∑ j ∈ 𝒜.groupSet g, pOpt j) -
            2 * mu_param η * pOpt i) =
          (∑ i : Fin M, (v i - pOpt i) * (X i + cvCoordD_deriv η n 𝒜 i (pOpt i))) -
          (∑ i : Fin M, (v i - pOpt i) *
            (match 𝒜.assign i with | .inl _ => 0 | .inr g => 2 * mu_param η * ∑ j ∈ 𝒜.groupSet g, pOpt j)) -
          (∑ i : Fin M, (v i - pOpt i) * (2 * mu_param η * pOpt i)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hL2 : ∑ i : Fin M, (v i - pOpt i) * (2 * mu_param η * pOpt i) =
          mu_param η * ∑ i : Fin M, 2 * pOpt i * (v i - pOpt i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hL1, ← hgrp_rewrite, hL2]
  have hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, cvObjFun η n X 𝒜 (seg t) ≤ cvObjFun η n X 𝒜 (seg 0) := by
    intro t ht
    let qt : Simplex (Fin M) :=
      { val := seg t
        nonneg := hseg_nn t ht
        sum_eq_one := by
          dsimp [seg]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, pOpt.sum_eq_one, v.sum_eq_one]
          ring }
    have h0 : seg 0 = pOpt.val := by funext i; simp [seg]
    rw [h0]
    exact hpOpt qt
  exact deriv_within_Ici_nonpos_of_max_Icc htot_d hmax

/-- Equal gradients on any two strictly positive coordinates at an optimal `pOpt`. -/
lemma cv_opt_grad_eq {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) {n M J K : ℕ}
    (hn : 0 < n) (hn_curv : 2 / η ^ 4 ≤ (n : ℝ))
    (X : Fin M → ℝ) {st : GameState K} (𝒜 : CVAssign M J st)
    {pOpt : Simplex (Fin M)} (hpOpt : ∀ q : Simplex (Fin M), cvObj η n X 𝒜 q ≤ cvObj η n X 𝒜 pOpt)
    {i j : Fin M} (hi : 0 < pOpt i) (hj : 0 < pOpt j) :
    cvGrad η n X 𝒜 pOpt i = cvGrad η n X 𝒜 pOpt j := by
  classical
  by_cases heq : i = j
  · subst heq; rfl
  have hone : ∀ {a b : Fin M}, a ≠ b → 0 < pOpt b →
      cvGrad η n X 𝒜 pOpt a ≤ cvGrad η n X 𝒜 pOpt b := by
    intro a b hab hb
    let ε := pOpt b
    let v : Simplex (Fin M) :=
      { val := fun k => if k = a then pOpt a + ε else if k = b then 0 else pOpt k
        nonneg := fun k => by
          split_ifs with h1 h2
          · linarith [pOpt.nonneg a]
          · exact le_rfl
          · exact pOpt.nonneg k
        sum_eq_one := by
          have h1 : ∀ k : Fin M,
              (if k = a then pOpt a + ε else if k = b then 0 else pOpt k) =
              pOpt k + (if k = a then ε else 0) + (if k = b then -ε else 0) := by
            intro k
            by_cases hka : k = a
            · subst hka; simp [hab]
            · by_cases hkb : k = b
              · subst hkb; simp [hka, ε]
              · simp [hka, hkb]
          simp_rw [h1, Finset.sum_add_distrib, pOpt.sum_eq_one]
          simp [Finset.sum_ite_eq'] }
    have hkkt := cv_opt_kkt hη0 hη1 hn hn_curv X 𝒜 hpOpt v
    have hdiff : ∀ k : Fin M, (v k - pOpt k) * cvGrad η n X 𝒜 pOpt k =
        (if k = a then ε * cvGrad η n X 𝒜 pOpt a else 0) +
        (if k = b then -ε * cvGrad η n X 𝒜 pOpt b else 0) := by
      intro k
      by_cases hka : k = a
      · subst hka; simp [v, hab]
      · by_cases hkb : k = b
        · subst hkb; simp [v, hka, ε]
        · simp [v, hka, hkb]
    simp_rw [hdiff, Finset.sum_add_distrib] at hkkt
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hkkt
    nlinarith
  exact le_antisymm (hone heq hj) (hone (Ne.symm heq) hi)

/-- **CV §4 Slope Spread & Rank-Group Mass Bound (`cv_slope_spread`)**:
    within any nonempty rank group `g` (`η^2 ≤ r_g`) at an optimal `(𝒜, pOpt)`,
    all slopes lie in `[q_g, e^η * q_g]`, and if `1 < q_g` then every `pOpt i ≤ e^{-n η^2}`. -/
theorem cv_slope_spread {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) {n M J K : ℕ}
    (hn : 0 < n) (hn_slope : 4 / η ^ 4 ≤ (n : ℝ))
    (X : Fin M → ℝ) {st : GameState K} (𝒜 : CVAssign M J st)
    (hspan : 𝒜.cvSpan X ≤ η ^ 3 / 4)
    {pOpt : Simplex (Fin M)} (hpOpt : ∀ q : Simplex (Fin M), cvObj η n X 𝒜 q ≤ cvObj η n X 𝒜 pOpt)
    {g : Fin J} (hne : (𝒜.groupSet g).Nonempty)
    (hrank : η ^ 2 ≤ (st.recs[𝒜.groupCloud g]).rate) :
    let r_g := (st.recs[𝒜.groupCloud g]).rate
    let q_g := (𝒜.groupSet g).inf' hne (fun i => q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g))
    1 ≤ q_g ∧ q_g ≤ 1 / η ∧
    (∀ i ∈ 𝒜.groupSet g,
      q_g ≤ q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g) ∧
      q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g) ≤ Real.exp η * q_g) ∧
    (1 < q_g → ∀ i ∈ 𝒜.groupSet g, pOpt i ≤ Real.exp (-(n : ℝ) * η ^ 2)) := by
  have hη_lt1 : η < 1 := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_curv : 2 / η ^ 4 ≤ (n : ℝ) :=
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hn_slope
  dsimp only
  set r_g := (st.recs[𝒜.groupCloud g]).rate
  set q_g := (𝒜.groupSet g).inf' hne (fun i => q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g))
  obtain ⟨i_min, hi_min, hq_eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun i => q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g))
  change q_g = q_deriv η (-Real.log (pOpt i_min) / (n : ℝ) - r_g) at hq_eq
  have hq_bd := q_deriv_bounds hη0 hη_lt1 (-Real.log (pOpt i_min) / (n : ℝ) - r_g)
  have hmode : 𝒜.groupMode η g = GroupMode.rank (st.recs[𝒜.groupCloud g]).score r_g := by
    unfold CVAssign.groupMode; dsimp only
    have hrank' : η ^ 2 ≤ (st.recs[𝒜.groupCloud g]).rate := hrank
    simp only [hrank', ↓reduceIte]; rfl
  have hpsi_diff : ∀ i ∈ 𝒜.groupSet g, ∀ j ∈ 𝒜.groupSet g,
      |psi η (-Real.log (pOpt i) / (n : ℝ) - r_g) - psi η (-Real.log (pOpt j) / (n : ℝ) - r_g)| ≤
        η * η ^ 2 := by
    intro i hi j hj
    have hai : 𝒜.assign i = Sum.inr g := (𝒜.mem_groupSet_iff g i).mp hi
    have haj : 𝒜.assign j = Sum.inr g := (𝒜.mem_groupSet_iff g j).mp hj
    have hpi := cv_opt_group_pos hη0 hη1 hn hn_curv X 𝒜 hpOpt hai
    have hpj := cv_opt_group_pos hη0 hη1 hn hn_curv X 𝒜 hpOpt haj
    have hgrad := cv_opt_grad_eq hη0 hη1 hn hn_curv X 𝒜 hpOpt hpi hpj
    unfold cvGrad cvCoordD_deriv at hgrad
    rw [hai, haj] at hgrad
    dsimp only at hgrad
    rw [hmode] at hgrad
    unfold groupD_deriv groupF groupFDeriv at hgrad
    dsimp only at hgrad
    set si := -Real.log (pOpt i) / (n : ℝ) - r_g
    set sj := -Real.log (pOpt j) / (n : ℝ) - r_g
    have heq_psi : psi η si - psi η sj =
        (X j - X i) + (q_deriv η si - q_deriv η sj) / (n : ℝ) + 2 * mu_param η * (pOpt i - pOpt j) := by
      have hdiv : (q_deriv η si - q_deriv η sj) / (n : ℝ) =
          q_deriv η si / (n : ℝ) - q_deriv η sj / (n : ℝ) := by ring
      linarith
    have hx_bd : |X j - X i| ≤ 𝒜.cvSpan X := 𝒜.abs_sub_le_cvSpan X haj hai
    have hqi := q_deriv_bounds hη0 hη_lt1 si
    have hqj := q_deriv_bounds hη0 hη_lt1 sj
    have hq_diff : |q_deriv η si - q_deriv η sj| / (n : ℝ) ≤ (1 / η) / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hnR.le
      rw [abs_le]; constructor <;> linarith
    have ht_le : (1 / η) / (n : ℝ) ≤ η ^ 3 / 4 := by
      have h1 : 4 ≤ (n : ℝ) * η ^ 4 := (div_le_iff₀ (by positivity)).mp hn_slope
      rw [div_le_div_iff₀ hnR (by norm_num)]
      have h2 : (1 / η) * 4 = 4 / η := by ring
      have h3 : η ^ 3 * (n : ℝ) = ((n : ℝ) * η ^ 4) / η := by field_simp [hη0.ne']
      rw [h2, h3]
      exact div_le_div_of_nonneg_right h1 hη0.le
    have hp_diff : |pOpt i - pOpt j| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [pOpt.nonneg i, pOpt.le_one i, pOpt.nonneg j, pOpt.le_one j]
    have hmu_nn : 0 ≤ mu_param η := (mu_param_pos hη0).le
    have hcomb : |psi η si - psi η sj| ≤
        𝒜.cvSpan X + (1 / η) / (n : ℝ) + 2 * mu_param η := by
      rw [heq_psi]
      calc |(X j - X i) + (q_deriv η si - q_deriv η sj) / (n : ℝ) + 2 * mu_param η * (pOpt i - pOpt j)|
          ≤ |(X j - X i) + (q_deriv η si - q_deriv η sj) / (n : ℝ)| + |2 * mu_param η * (pOpt i - pOpt j)| :=
            abs_add_le _ _
        _ ≤ |X j - X i| + |(q_deriv η si - q_deriv η sj) / (n : ℝ)| + |2 * mu_param η * (pOpt i - pOpt j)| := by
            linarith [abs_add_le (X j - X i) ((q_deriv η si - q_deriv η sj) / (n : ℝ))]
        _ ≤ 𝒜.cvSpan X + (1 / η) / (n : ℝ) + 2 * mu_param η := by
            have habs_mu : |2 * mu_param η * (pOpt i - pOpt j)| ≤ 2 * mu_param η := by
              rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * mu_param η by linarith)]
              nlinarith
            rw [abs_div, abs_of_pos hnR]
            linarith
    exact RateChecks.Records.slope_spread hη0 hη1 hspan rfl ht_le hcomb
  refine ⟨hq_eq ▸ hq_bd.1, hq_eq ▸ hq_bd.2, ?_, ?_⟩
  · intro i hi
    have hlo : q_g ≤ q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g) :=
      Finset.inf'_le (fun k => q_deriv η (-Real.log (pOpt k) / (n : ℝ) - r_g)) hi
    refine ⟨hlo, ?_⟩
    have hlog_bd := abs_log_q_deriv_sub_le_psi hη0 hη_lt1
      (-Real.log (pOpt i) / (n : ℝ) - r_g) (-Real.log (pOpt i_min) / (n : ℝ) - r_g)
    have hpsi := hpsi_diff i hi i_min hi_min
    have hlog_le : Real.log (q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g)) - Real.log q_g ≤ η := by
      rw [hq_eq]
      have h1 : Real.log (q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g)) -
          Real.log (q_deriv η (-Real.log (pOpt i_min) / (n : ℝ) - r_g)) ≤
          |psi η (-Real.log (pOpt i) / (n : ℝ) - r_g) - psi η (-Real.log (pOpt i_min) / (n : ℝ) - r_g)| / η ^ 2 :=
        (le_abs_self _).trans hlog_bd
      have h2 : |psi η (-Real.log (pOpt i) / (n : ℝ) - r_g) - psi η (-Real.log (pOpt i_min) / (n : ℝ) - r_g)| / η ^ 2 ≤
          (η * η ^ 2) / η ^ 2 := div_le_div_of_nonneg_right hpsi (sq_nonneg η)
      have h3 : (η * η ^ 2) / η ^ 2 = η := by field_simp [hη0.ne']
      linarith
    have hqg_pos : 0 < q_g := lt_of_lt_of_le zero_lt_one (hq_eq ▸ hq_bd.1)
    have hqi_pos : 0 < q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g) := lt_of_lt_of_le hqg_pos hlo
    have hexp := Real.exp_le_exp.mpr (show Real.log (q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g)) ≤
        η + Real.log q_g by linarith)
    rw [Real.exp_log hqi_pos, Real.exp_add, Real.exp_log hqg_pos] at hexp
    exact hexp
  · intro hqg_gt i hi
    have hlo : q_g ≤ q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g) :=
      Finset.inf'_le (fun k => q_deriv η (-Real.log (pOpt k) / (n : ℝ) - r_g)) hi
    have hgt1 : 1 < q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g) := lt_of_lt_of_le hqg_gt hlo
    have harg_pos : 0 < -Real.log (pOpt i) / (n : ℝ) - r_g := by
      by_contra hle
      push Not at hle
      have hq1 : q_deriv η (-Real.log (pOpt i) / (n : ℝ) - r_g) = 1 := by unfold q_deriv; simp [hle]
      linarith
    have hai : 𝒜.assign i = Sum.inr g := (𝒜.mem_groupSet_iff g i).mp hi
    have hpi_pos : 0 < pOpt i := cv_opt_group_pos hη0 hη1 hn hn_curv X 𝒜 hpOpt hai
    have hs_gt : η ^ 2 < -Real.log (pOpt i) / (n : ℝ) := by linarith
    have hlog_le : Real.log (pOpt i) ≤ -(n : ℝ) * η ^ 2 := by
      have h1 : (n : ℝ) * η ^ 2 < -Real.log (pOpt i) := by
        have := (lt_div_iff₀ hnR).mp hs_gt; linarith
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hpi_pos] at hexp

/-- **CV §4 Heavy-Atom Promotion Bound (`cv_heavy_atom_lt`)**:
    at an optimal pair `(𝒜, pOpt)`, every message `i₀` in an average group satisfies `pOpt i₀ < η`. -/
theorem cv_heavy_atom_lt {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) {n M J K : ℕ}
    (hn : 0 < n) (hn_curv : 2 / η ^ 4 ≤ (n : ℝ)) (hM : 2 ≤ M)
    (X : Fin M → ℝ) {st : GameState K} {𝒜 : CVAssign M J st} {pOpt : Simplex (Fin M)}
    (h𝒜 : η * 𝒜.cvSpan X + beta_param η * ((𝒜.singSet).card : ℝ) + cvObj η n X 𝒜 pOpt =
      Phi_CV η n (J := J) X st)
    (hpOpt : ∀ q : Simplex (Fin M), cvObj η n X 𝒜 q ≤ cvObj η n X 𝒜 pOpt)
    {g : Fin J} {i₀ : Fin M} (hi₀ : 𝒜.assign i₀ = Sum.inr g)
    (havg : (st.recs[𝒜.groupCloud g]).rate < η ^ 2) :
    pOpt i₀ < η := by
  classical
  have hη_lt1 : η < 1 := by linarith
  have hMpos : 0 < M := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_contra hge
  push Not at hge
  -- Promote `i₀` to a singleton extracted from `𝒜.groupCloud g`.
  let 𝒜' : CVAssign M J st :=
    { assign := Function.update 𝒜.assign i₀ (Sum.inl (𝒜.groupCloud g))
      groupCloud := 𝒜.groupCloud
      groupCloud_isCloud := 𝒜.groupCloud_isCloud
      atom_inj := fun i₁ i₂ j h1 h2 hat => by
        by_cases hi1 : i₁ = i₀
        · subst hi1; rw [Function.update_self] at h1
          cases h1
          have hcl := 𝒜.groupCloud_isCloud g
          rw [hcl] at hat; exact Bool.noConfusion hat
        · by_cases hi2 : i₂ = i₀
          · subst hi2; rw [Function.update_self] at h2
            cases h2
            have hcl := 𝒜.groupCloud_isCloud g
            rw [hcl] at hat; exact Bool.noConfusion hat
          · rw [Function.update_of_ne hi1] at h1
            rw [Function.update_of_ne hi2] at h2
            exact 𝒜.atom_inj i₁ i₂ j h1 h2 hat }
  have hspan_le : 𝒜'.cvSpan X ≤ 𝒜.cvSpan X := by
    rw [CVAssign.cvSpan_le_iff _ _ (𝒜.cvSpan_nonneg X)]
    intro g' i₁ i₂ h1 h2
    have hne1 : i₁ ≠ i₀ := by intro h; subst h; simp [𝒜'] at h1
    have hne2 : i₂ ≠ i₀ := by intro h; subst h; simp [𝒜'] at h2
    have h1' : 𝒜.assign i₁ = Sum.inr g' := by simpa [𝒜', hne1] using h1
    have h2' : 𝒜.assign i₂ = Sum.inr g' := by simpa [𝒜', hne2] using h2
    exact 𝒜.sub_le_cvSpan X h1' h2'
  have hsing_card : (𝒜'.singSet).card = (𝒜.singSet).card + 1 := by
    have hnot : i₀ ∉ 𝒜.singSet := by
      rw [𝒜.mem_singSet_iff]; push Not; intro j h; rw [hi₀] at h; cases h
    have heq : 𝒜'.singSet = insert i₀ 𝒜.singSet := by
      ext i
      simp only [Finset.mem_insert, CVAssign.mem_singSet_iff, 𝒜']
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    rw [heq, Finset.card_insert_of_notMem hnot]
  obtain ⟨v, hv_eq, _⟩ := cvMaxObj_attained hη0 hη_lt1 hn hMpos X 𝒜'
  -- Step 1: strong concavity of `cvObj η n X 𝒜` at `pOpt` gives `cvObj 𝒜 v ≤ cvObj 𝒜 pOpt - μ (v i₀ - pOpt i₀)^2`.
  have hstrong : cvObj η n X 𝒜 v ≤ cvObj η n X 𝒜 pOpt - mu_param η * (v i₀ - pOpt i₀) ^ 2 := by
    have hcoord_conc : ∀ i : Fin M,
        (v i * X i + cvCoordD η n 𝒜 i (v i)) - (pOpt i * X i + cvCoordD η n 𝒜 i (pOpt i)) ≤
          (v i - pOpt i) * (X i + cvCoordD_deriv η n 𝒜 i (pOpt i)) := by
      intro i
      cases ha : 𝒜.assign i with
      | inl j =>
        unfold cvCoordD cvCoordD_deriv; rw [ha]; dsimp only
        have h1 : (if v i ≤ 0 then (0 : ℝ) else v i) = v i := by
          rcases eq_or_lt_of_le (v.nonneg i) with h0 | hp
          · rw [← h0]; simp
          · simp [not_le_of_gt hp]
        have h2 : (if pOpt i ≤ 0 then (0 : ℝ) else pOpt i) = pOpt i := by
          rcases eq_or_lt_of_le (pOpt.nonneg i) with h0 | hp
          · rw [← h0]; simp
          · simp [not_le_of_gt hp]
        rw [h1, h2]; linarith
      | inr g' =>
        have hp_pos : 0 < pOpt i := cv_opt_group_pos hη0 hη1 hn hn_curv X 𝒜 hpOpt ha
        have htan := groupD_tangent_le hη0 hη_lt1 hn hn_curv (𝒜.groupMode η g') hp_pos (v.nonneg i)
        unfold cvCoordD cvCoordD_deriv; rw [ha]; dsimp only
        linarith
    have hsum_coord := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ => hcoord_conc i)
    rw [Finset.sum_sub_distrib] at hsum_coord
    have hreg1_id : ∀ g' : Fin J,
        -((∑ i ∈ 𝒜.groupSet g', v i) ^ 2) - (-((∑ i ∈ 𝒜.groupSet g', pOpt i) ^ 2)) ≤
          -2 * (∑ j ∈ 𝒜.groupSet g', pOpt j) * ∑ i ∈ 𝒜.groupSet g', (v i - pOpt i) := by
      intro g'
      set lv := ∑ i ∈ 𝒜.groupSet g', v i
      set lp := ∑ i ∈ 𝒜.groupSet g', pOpt i
      have hd : ∑ i ∈ 𝒜.groupSet g', (v i - pOpt i) = lv - lp := Finset.sum_sub_distrib _ _
      rw [hd]
      nlinarith [sq_nonneg (lv - lp)]
    have hreg2_id : ∀ i : Fin M,
        -((v i) ^ 2) - (-((pOpt i) ^ 2)) = -2 * pOpt i * (v i - pOpt i) - (v i - pOpt i) ^ 2 := by
      intro i; ring
    have hmu_nn : 0 ≤ mu_param η := (mu_param_pos hη0).le
    have hreg1_sum :
        (-mu_param η * ∑ g' : Fin J, (∑ i ∈ 𝒜.groupSet g', v i) ^ 2) -
        (-mu_param η * ∑ g' : Fin J, (∑ i ∈ 𝒜.groupSet g', pOpt i) ^ 2) ≤
          -∑ i : Fin M, (v i - pOpt i) *
            (match 𝒜.assign i with | .inl _ => 0 | .inr g' => 2 * mu_param η * ∑ j ∈ 𝒜.groupSet g', pOpt j) := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J))) (fun g' _ => hreg1_id g')
      have hmul := mul_le_mul_of_nonneg_left h1 hmu_nn
      have hrewrite :
          ∑ i : Fin M, (v i - pOpt i) *
            (match 𝒜.assign i with | .inl _ => 0 | .inr g' => 2 * mu_param η * ∑ j ∈ 𝒜.groupSet g', pOpt j) =
          mu_param η * ∑ g' : Fin J, 2 * (∑ j ∈ 𝒜.groupSet g', pOpt j) * ∑ i ∈ 𝒜.groupSet g', (v i - pOpt i) := by
        rw [𝒜.sum_univ_eq_sing_add_groups]
        have hsing0 : ∑ i ∈ 𝒜.singSet, (v i - pOpt i) *
            (match 𝒜.assign i with | .inl _ => 0 | .inr g' => 2 * mu_param η * ∑ j ∈ 𝒜.groupSet g', pOpt j) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          obtain ⟨j, hj⟩ := (𝒜.mem_singSet_iff i).mp hi; rw [hj]; simp
        rw [hsing0, zero_add, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro g' _
        have hinner : ∑ i ∈ 𝒜.groupSet g', (v i - pOpt i) *
            (match 𝒜.assign i with | .inl _ => 0 | .inr g'' => 2 * mu_param η * ∑ j ∈ 𝒜.groupSet g'', pOpt j) =
            (∑ i ∈ 𝒜.groupSet g', (v i - pOpt i)) * (2 * mu_param η * ∑ j ∈ 𝒜.groupSet g', pOpt j) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i hi
          rw [(𝒜.mem_groupSet_iff g' i).mp hi]
        rw [hinner]; ring
      rw [hrewrite]
      have hneg_L : ∑ g' : Fin J, (-((∑ i ∈ 𝒜.groupSet g', v i) ^ 2) - (-((∑ i ∈ 𝒜.groupSet g', pOpt i) ^ 2))) =
          -(∑ g' : Fin J, (∑ i ∈ 𝒜.groupSet g', v i) ^ 2) + ∑ g' : Fin J, (∑ i ∈ 𝒜.groupSet g', pOpt i) ^ 2 := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
      have hneg_R : ∑ g' : Fin J, (-2 * (∑ j ∈ 𝒜.groupSet g', pOpt j) * ∑ i ∈ 𝒜.groupSet g', (v i - pOpt i)) =
          -(∑ g' : Fin J, 2 * (∑ j ∈ 𝒜.groupSet g', pOpt j) * ∑ i ∈ 𝒜.groupSet g', (v i - pOpt i)) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro g' _; ring
      rw [hneg_L, hneg_R] at hmul
      linarith
    have hreg2_sum :
        (-mu_param η * ∑ i : Fin M, (v i) ^ 2) - (-mu_param η * ∑ i : Fin M, (pOpt i) ^ 2) ≤
          (-∑ i : Fin M, (v i - pOpt i) * (2 * mu_param η * pOpt i)) - mu_param η * (v i₀ - pOpt i₀) ^ 2 := by
      have h1 : (∑ i : Fin M, (v i) ^ 2) - (∑ i : Fin M, (pOpt i) ^ 2) =
          ∑ i : Fin M, (2 * pOpt i * (v i - pOpt i) + (v i - pOpt i) ^ 2) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
      have hsq_ge : (v i₀ - pOpt i₀) ^ 2 ≤ ∑ i : Fin M, (v i - pOpt i) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin M => (v i - pOpt i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
      rw [Finset.sum_add_distrib] at h1
      have hmul2 : ∑ i : Fin M, (v i - pOpt i) * (2 * mu_param η * pOpt i) =
          mu_param η * ∑ i : Fin M, 2 * pOpt i * (v i - pOpt i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hmul2]
      nlinarith
    have hkkt := cv_opt_kkt hη0 hη1 hn hn_curv X 𝒜 hpOpt v
    unfold cvGrad at hkkt
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hkkt
    unfold cvObj cvObjFun
    linarith
  -- Step 2: `cvObj 𝒜' v - cvObj 𝒜 v ≤ -η * v i₀`.
  have hmove : cvObj η n X 𝒜' v - cvObj η n X 𝒜 v ≤ -η * v i₀ := by
    have hD_diff : (∑ i : Fin M, (v i * X i + cvCoordD η n 𝒜' i (v i))) -
        (∑ i : Fin M, (v i * X i + cvCoordD η n 𝒜 i (v i))) ≤ -3 * η * v i₀ := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀,
          ((v i * X i + cvCoordD η n 𝒜' i (v i)) - (v i * X i + cvCoordD η n 𝒜 i (v i))) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have ha_eq : 𝒜'.assign i = 𝒜.assign i := Function.update_of_ne hne _ _
        have hD_eq : cvCoordD η n 𝒜' i (v i) = cvCoordD η n 𝒜 i (v i) := by
          unfold cvCoordD; rw [ha_eq]
          cases 𝒜.assign i with
          | inl _ => rfl
          | inr _ => rfl
        rw [hD_eq, sub_self]
      rw [hrest, add_zero]
      have ha' : 𝒜'.assign i₀ = Sum.inl (𝒜.groupCloud g) := Function.update_self i₀ _ _
      have hmode : 𝒜.groupMode η g = GroupMode.avg (st.recs[𝒜.groupCloud g]).score := by
        unfold CVAssign.groupMode; dsimp only
        have havg' : ¬ (η ^ 2 ≤ (st.recs[𝒜.groupCloud g]).rate) := not_le_of_gt havg
        simp only [havg', ↓reduceIte]
      unfold cvCoordD groupD; rw [ha', hi₀]; dsimp only; rw [hmode]
      rcases eq_or_lt_of_le (v.nonneg i₀) with hv0 | hvp
      · rw [← hv0]; simp
      · have hnot : ¬ (v i₀ ≤ 0) := not_le_of_gt hvp
        simp only [hnot, ↓reduceIte]
        dsimp only [groupF]
        have hs_nn : 0 ≤ -Real.log (v i₀) / (n : ℝ) :=
          div_nonneg (neg_nonneg.mpr (Real.log_nonpos hvp.le (v.le_one i₀))) hnR.le
        have hP : 0 ≤ 1 / η := by positivity
        nlinarith [mul_nonneg hP hs_nn]
    have hreg_diff :
        (-mu_param η * ∑ g' : Fin J, (∑ i ∈ 𝒜'.groupSet g', v i) ^ 2) -
        (-mu_param η * ∑ g' : Fin J, (∑ i ∈ 𝒜.groupSet g', v i) ^ 2) ≤ 2 * mu_param η * v i₀ := by
      have hother_g : ∀ g' : Fin J, g' ≠ g → 𝒜'.groupSet g' = 𝒜.groupSet g' := by
        intro g' hne
        ext i; simp only [CVAssign.mem_groupSet_iff, 𝒜']
        by_cases hi : i = i₀
        · subst hi; simp [hi₀, hne.symm]
        · simp [hi]
      have hsame_g : 𝒜'.groupSet g = (𝒜.groupSet g).erase i₀ := by
        ext i; simp only [Finset.mem_erase, CVAssign.mem_groupSet_iff, 𝒜']
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      have hsum_eq : (∑ g' : Fin J, (∑ i ∈ 𝒜.groupSet g', v i) ^ 2) -
          (∑ g' : Fin J, (∑ i ∈ 𝒜'.groupSet g', v i) ^ 2) =
          (∑ i ∈ 𝒜.groupSet g, v i) ^ 2 - (∑ i ∈ 𝒜'.groupSet g, v i) ^ 2 := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
        have hrest : ∑ g' ∈ Finset.univ.erase g,
            ((∑ i ∈ 𝒜.groupSet g', v i) ^ 2 - (∑ i ∈ 𝒜'.groupSet g', v i) ^ 2) = 0 := by
          apply Finset.sum_eq_zero; intro g' hg'
          rw [hother_g g' (Finset.ne_of_mem_erase hg'), sub_self]
        rw [hrest, add_zero]
      have hi0_mem : i₀ ∈ 𝒜.groupSet g := (𝒜.mem_groupSet_iff g i₀).mpr hi₀
      have hlg_sub : ∑ i ∈ 𝒜'.groupSet g, v i = (∑ i ∈ 𝒜.groupSet g, v i) - v i₀ := by
        rw [hsame_g]
        have h := Finset.add_sum_erase (𝒜.groupSet g) v.val hi0_mem
        linarith
      have hlg_le1 : ∑ i ∈ 𝒜.groupSet g, v i ≤ 1 := by
        rw [← v.sum_eq_one]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => v.nonneg i)
      have hmu_nn : 0 ≤ mu_param η := (mu_param_pos hη0).le
      have hsq_bd : (∑ i ∈ 𝒜.groupSet g, v i) ^ 2 - (∑ i ∈ 𝒜'.groupSet g, v i) ^ 2 ≤ 2 * v i₀ := by
        rw [hlg_sub]
        nlinarith [v.nonneg i₀, sq_nonneg (v i₀)]
      nlinarith
    have hmu_le : mu_param η ≤ η := mu_param_le_eta hη0 hη1
    unfold cvObj cvObjFun
    nlinarith [v.nonneg i₀]
  -- Step 3: apply `RateChecks.Records.heavy_charge` for strict contradiction!
  have hneg := RateChecks.Records.heavy_charge (mu_param_pos hη0) hη0 hge (v.nonneg i₀)
    (le_refl (beta_param η)) (mu_param_le_one hη0 hη1)
  have hopt_le : Phi_CV η n (J := J) X st ≤
      η * 𝒜'.cvSpan X + beta_param η * ((𝒜'.singSet).card : ℝ) + cvMaxObj η n X 𝒜' :=
    Phi_CV_le hη0 hη_lt1 hn hMpos X st 𝒜'
  rw [← h𝒜, ← hv_eq, hsing_card, Nat.cast_add, Nat.cast_one] at hopt_le
  nlinarith [mul_le_mul_of_nonneg_left hspan_le hη0.le]

/-! ### 6. Bregman Duality Scalar Bounds (CV §5, Red-Team Finding #5) -/

/-- Exact Bregman-Fenchel scalar bound for average groups (`q_hat = 1 / η`). -/
lemma groupD_bregman_scalar_avg {η : ℝ} (hη0 : 0 < η) {n : ℕ} (hn : 0 < n)
    (y : ℝ) {p v d : ℝ} (hp : 0 < p) (hv : 0 ≤ v) :
    (1 / (n : ℝ)) * v * d -
      (groupD η n (.avg y) p + groupD_deriv η n (.avg y) p * (v - p) - groupD η n (.avg y) v) ≤
      (1 / (n : ℝ)) * (1 / η) * p * (Real.exp (d / (1 / η)) - 1) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hP : 0 < 1 / η := one_div_pos.mpr hη0
  have hbreg_eq : groupD η n (.avg y) p + groupD_deriv η n (.avg y) p * (v - p) - groupD η n (.avg y) v =
      (1 / η) / (n : ℝ) * (v * Real.log (v / p) - v + p) := by
    unfold groupD groupD_deriv groupF groupFDeriv
    have hnotp : ¬ (p ≤ 0) := not_le_of_gt hp
    simp only [hnotp, ↓reduceIte]
    rcases eq_or_lt_of_le hv with rfl | hvp
    · simp only [le_refl, ↓reduceIte, zero_mul, zero_div, Real.log_zero, sub_zero, zero_add]
      field_simp [hη0.ne', hnR.ne']
      ring
    · have hnotv : ¬ (v ≤ 0) := not_le_of_gt hvp
      simp only [hnotv, ↓reduceIte]
      rw [Real.log_div hvp.ne' hp.ne']
      field_simp [hη0.ne', hnR.ne']
      ring
  have hcf := RateChecks.Scale.coordinate_fenchel (x := (1 / (n : ℝ)) * d)
    hp hv hnR hP (le_of_eq hbreg_eq.symm)
  have hL : v * ((1 / (n : ℝ)) * d) = (1 / (n : ℝ)) * v * d := by ring
  have hR1 : p * ((1 / η) / (n : ℝ)) = (1 / (n : ℝ)) * (1 / η) * p := by ring
  have hR2 : (n : ℝ) * ((1 / (n : ℝ)) * d) / (1 / η) = d / (1 / η) := by
    field_simp [hnR.ne', hη0.ne']
  rw [hL, hR1, hR2] at hcf
  exact hcf

/-- Local Bregman-Fenchel scalar bound for rank groups valid on ALL `v ∈ [0, 1]` including `v = 0`
    (CV §5 Eq. (4) & Red-Team Finding #5). -/
lemma groupD_bregman_scalar_rank {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n : ℕ} (hn : 0 < n)
    (hn_curv : 2 / η ^ 4 ≤ (n : ℝ)) (y r : ℝ) {p q_hat L_bd d : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq_hat : 0 < q_hat) (hd : |d| ≤ L_bd)
    (hlocal : ∀ u : ℝ, p ≤ u → u ≤ 1 → Real.log (u / p) ≤ 2 * L_bd →
      q_hat ≤ q_deriv η (-Real.log u / (n : ℝ) - r) - 1 / (η ^ 4 * (n : ℝ)))
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 / (n : ℝ)) * v * d -
      (groupD η n (.rank y r) p + groupD_deriv η n (.rank y r) p * (v - p) -
        groupD η n (.rank y r) v) ≤
      (1 / (n : ℝ)) * q_hat * p * (Real.exp (d / q_hat) - 1) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let m := GroupMode.rank y r
  let h := (1 : ℝ) / (n : ℝ)
  let φ : ℝ → ℝ := fun z =>
    h * z * d - (groupD η n m p + groupD_deriv η n m p * (z - p) - groupD η n m z)
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    exact ((continuous_const.mul continuous_id).mul continuous_const).sub
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).sub
        (groupD_continuous hη0 hη1 hn m))
  have hφ_d : ∀ z > 0, HasDerivAt φ (h * d - groupD_deriv η n m p + groupD_deriv η n m z) z := by
    intro z hz
    have h1 : HasDerivAt (fun t => h * t * d) (h * d) z := by
      have := ((hasDerivAt_id z).const_mul h).mul_const d
      convert this using 1
      · funext t; rfl
      · ring
    have h2 : HasDerivAt (fun t => groupD η n m p + groupD_deriv η n m p * (t - p))
        (groupD_deriv η n m p) z := by
      simpa using (((hasDerivAt_id z).sub_const p).const_mul (groupD_deriv η n m p)).const_add
        (groupD η n m p)
    have h3 := h1.fun_sub (h2.fun_sub (groupD_hasDerivAt hη0 hη1 hn m hz))
    convert h3 using 1; ring
  -- Attain maximum of `φ` on `[0, 1]` at `zStar`.
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hφ_cont.continuousOn
  -- Show `0 < zStar` because `φ'(z) → +∞` as `z → 0⁺`.
  have hzStar_pos : 0 < zStar := by
    rcases eq_or_lt_of_le hzStar_mem.1 with h0 | hpos
    · exfalso
      let C0 : ℝ := |h * d - groupD_deriv η n m p| + |y| + |r| + (1 / η) / (n : ℝ) + 1
      let δ : ℝ := min (1 : ℝ) (Real.exp (-(n : ℝ) * C0))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.exp_pos _)
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hφ_d_pos : ∀ z ∈ Set.Ioo (0 : ℝ) δ, 0 < h * d - groupD_deriv η n m p + groupD_deriv η n m z := by
        intro z hz
        have hz_lt : z < Real.exp (-(n : ℝ) * C0) := lt_of_lt_of_le hz.2 (min_le_right _ _)
        have hlog : Real.log z < -(n : ℝ) * C0 := by
          have := Real.log_lt_log hz.1 hz_lt; rwa [Real.log_exp] at this
        have hs_gt : C0 < -Real.log z / (n : ℝ) := by rw [lt_div_iff₀ hnR]; linarith
        have hpsi_ge : -Real.log z / (n : ℝ) - r ≤ psi η (-Real.log z / (n : ℝ) - r) :=
          psi_ge_id hη0 hη1 _
        have hq_le : q_deriv η (-Real.log z / (n : ℝ) - r) ≤ 1 / η :=
          (q_deriv_bounds hη0 hη1 _).2
        have hqd_le : q_deriv η (-Real.log z / (n : ℝ) - r) / (n : ℝ) ≤ (1 / η) / (n : ℝ) :=
          div_le_div_of_nonneg_right hq_le hnR.le
        have hDz : groupD_deriv η n m z =
            psi η (-Real.log z / (n : ℝ) - r) - y - q_deriv η (-Real.log z / (n : ℝ) - r) / (n : ℝ) := rfl
        rw [hDz]
        have habs1 : -(h * d - groupD_deriv η n m p) ≤ |h * d - groupD_deriv η n m p| := neg_le_abs _
        have habs2 : y ≤ |y| := le_abs_self y
        have habs3 : r ≤ |r| := le_abs_self r
        dsimp [C0] at hs_gt
        linarith
      -- By MVT on `[0, δ]`, `φ(0) < φ(δ)`.
      have hstrict : StrictMonoOn φ (Set.Icc 0 δ) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc 0 δ) hφ_cont.continuousOn
        intro z hz
        rw [interior_Icc] at hz
        rw [(hφ_d z hz.1).deriv]
        exact hφ_d_pos z hz
      have hlt : φ 0 < φ δ := hstrict (Set.left_mem_Icc.mpr hδ_pos.le) (Set.right_mem_Icc.mpr hδ_pos.le) hδ_pos
      have hmax_δ : φ δ ≤ φ zStar := hzStar_max ⟨hδ_pos.le, hδ_le1⟩
      rw [← h0] at hmax_δ
      linarith
    · exact hpos
  -- Bound `Real.log (max zStar p / p) ≤ 2 * L_bd`.
  have hlog_max_le : Real.log (max zStar p / p) ≤ 2 * L_bd := by
    rcases le_total zStar p with hzp | hpz
    · rw [max_eq_right hzp, div_self hp0.ne', Real.log_one]
      linarith [abs_nonneg d]
    · rw [max_eq_left hpz]
      have hderiv_ge : 0 ≤ h * d - groupD_deriv η n m p + groupD_deriv η n m zStar := by
        rcases eq_or_lt_of_le hzStar_mem.2 with hz1 | hzlt1
        · subst hz1
          exact deriv_nonneg_of_max_Icc_right (hφ_d 1 zero_lt_one) hzStar_max
        · have hloc : IsLocalMax φ zStar :=
            hzStar_max.isLocalMax (Icc_mem_nhds hzStar_pos hzlt1)
          have hz0 := hloc.hasDerivAt_eq_zero (hφ_d zStar hzStar_pos)
          linarith
      have hcurv := groupD_deriv_sub_ge_half hη0 hη1 hn hn_curv m hp0 hpz
      have hhd : h * d ≤ L_bd / (n : ℝ) := by
        dsimp [h]; rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right ((le_abs_self d).trans hd) hnR.le
      have h1 : (1 / (2 * (n : ℝ))) * Real.log (zStar / p) ≤ L_bd / (n : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      have hL : 2 * (n : ℝ) * (1 / (2 * (n : ℝ)) * Real.log (zStar / p)) = Real.log (zStar / p) := by
        field_simp [hnR.ne']
      have hR : 2 * (n : ℝ) * (L_bd / (n : ℝ)) = 2 * L_bd := by field_simp [hnR.ne']
      linarith
  have hmax_ge : p ≤ max zStar p := le_max_right _ _
  have hmax_le1 : max zStar p ≤ 1 := max_le hzStar_mem.2 hp1
  have hq_loc : q_hat ≤ groupFDeriv η m (-Real.log (max zStar p) / (n : ℝ)) - 1 / (η ^ 4 * (n : ℝ)) :=
    hlocal (max zStar p) hmax_ge hmax_le1 hlog_max_le
  have hbreg := groupD_bregman_ge hη0 hη1 hn m hp0 hzStar_pos hq_loc
  have hcf := RateChecks.Scale.coordinate_fenchel (x := h * d) hp0 hzStar_pos.le hnR hq_hat hbreg
  have hφ_star : φ zStar ≤ (1 / (n : ℝ)) * q_hat * p * (Real.exp (d / q_hat) - 1) := by
    have hL : zStar * (h * d) = h * zStar * d := by ring
    have hR1 : p * (q_hat / (n : ℝ)) = (1 / (n : ℝ)) * q_hat * p := by ring
    have hR2 : (n : ℝ) * (h * d) / q_hat = d / q_hat := by dsimp [h]; field_simp [hnR.ne', hq_hat.ne']
    rw [hL, hR1, hR2] at hcf
    exact hcf
  exact (hzStar_max ⟨hv0, hv1⟩).trans hφ_star

/-! ### 7. One-Step Drift, Input Realization, and Operator Comparison (CV §5–§6) -/

/-- Explicit finite-`n` threshold predicate for CV §1–§6. -/
def CVLargeN {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (R η : ℝ) (n : ℕ) : Prop :=
  0 < n ∧
  1 / beta_param η ≤ (n : ℝ) ∧
  (1 / η) * Real.log (J_param W η : ℝ) / (n : ℝ) ≤ mu_param η ∧
  W.L / (n : ℝ) ≤ η ^ 2 ∧
  (2 * W.L + 1) / (η ^ 4 * (n : ℝ)) ≤ η ∧
  (J_param W η : ℝ) * W.L * Real.exp (2 * W.L) * (Fintype.card X : ℝ) *
      Real.exp (-(n : ℝ) * η ^ 2) +
    ((W.L ^ 2 + 2 * W.L) / η ^ 4 +
      (K0_param W R η : ℝ) * W.L ^ 2 / (4 * mu_param η)) / (n : ℝ) ≤
    (C_const W R) ^ 2 * η

lemma CVLargeN.four_div_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {R η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) {n : ℕ}
    (hn : CVLargeN W R η n) : 4 / η ^ 4 ≤ (n : ℝ) := by
  have h1 : 4 / η ^ 4 ≤ 1 / beta_param η := by
    rw [beta_param_eq]
    have hη2 : η ^ 2 ≤ 1 := by nlinarith
    have h4 : 4 * η ^ 2 ≤ 1024 := by linarith
    have hEq1 : 4 / η ^ 4 = (4 * η ^ 2) / η ^ 6 := by field_simp [hη0.ne']
    have hEq2 : 1 / (η ^ 6 / 1024) = 1024 / η ^ 6 := by field_simp [hη0.ne']
    rw [hEq1, hEq2]
    exact div_le_div_of_nonneg_right h4 (by positivity)
  exact h1.trans hn.2.1

lemma CVLargeN.two_div_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {R η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) {n : ℕ}
    (hn : CVLargeN W R η n) : 2 / η ^ 4 ≤ (n : ℝ) :=
  (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans (hn.four_div_le hη0 hη1)

section CVStep

open Classical

/-- Bundled one-step optimal assignment, reorganization, and auxiliary data when `Phi_CV < 2 * C`. -/
private structure CVStepData {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R η : ℝ) (K n M : ℕ) (v : Fin M → ℝ) (st : GameState K) where
  𝒜 : CVAssign M (J_param W η) st
  pOpt : Simplex (Fin M)
  hPhi_eq : η * 𝒜.cvSpan v + beta_param η * ((𝒜.singSet).card : ℝ) + cvObj η n v 𝒜 pOpt =
    Phi_CV η n (J := J_param W η) v st
  hpOpt_eq : cvObj η n v 𝒜 pOpt = cvMaxObj η n v 𝒜
  hpOpt_max : ∀ q : Simplex (Fin M), cvObj η n v 𝒜 q ≤ cvObj η n v 𝒜 pOpt
  hspan_le : 𝒜.cvSpan v ≤ η ^ 3 / 4
  singList : List (Fin M)
  hsing_eq : singList = (𝒜.singSet).toList
  hsing_nodup : singList.Nodup
  htot_le_K0 : singList.length + J_param W η ≤ K0_param W R η
  singRec : (k : ℕ) → k < singList.length → Fin st.recs.length
  hsingRec_spec : ∀ (k : ℕ) (hk : k < singList.length),
    𝒜.assign (singList[k]'hk) = Sum.inl (singRec k hk)
  reorg : ReorgMove K st
  hreorg_len : reorg.next.recs.length = singList.length + J_param W η
  hreorg_get_sing : ∀ (idx : Fin reorg.next.recs.length) (hlt : idx.1 < singList.length),
    reorg.next.recs[idx] = Record.atom (st.recs[singRec idx.1 hlt]).score
  hreorg_get_grp : ∀ (g : Fin (J_param W η)),
    reorg.next.recs[(⟨singList.length + g.1, hreorg_len.symm ▸ Nat.add_lt_add_left g.2 _⟩ :
      Fin reorg.next.recs.length)] = st.recs[𝒜.groupCloud g]

namespace CVStepData

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {W : DMC X Y} {R η : ℝ} {K n M : ℕ} {v : Fin M → ℝ} {st : GameState K}

private def singIdx (S : CVStepData W R η K n M v st) (k : ℕ) (hk : k < S.singList.length) :
    Fin S.reorg.next.recs.length :=
  ⟨k, S.hreorg_len.symm ▸ Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)⟩

private def grpIdx (S : CVStepData W R η K n M v st) (g : Fin (J_param W η)) :
    Fin S.reorg.next.recs.length :=
  ⟨S.singList.length + g.1, S.hreorg_len.symm ▸ Nat.add_lt_add_left g.2 _⟩

private def toGrp (S : CVStepData W R η K n M v st) (idx : Fin S.reorg.next.recs.length)
    (hge : ¬ (idx.1 < S.singList.length)) : Fin (J_param W η) :=
  ⟨idx.1 - S.singList.length, by
    have hlt : idx.1 < S.singList.length + J_param W η := S.hreorg_len ▸ idx.2
    omega⟩

private lemma toGrp_grpIdx (S : CVStepData W R η K n M v st) (g : Fin (J_param W η))
    (hge : ¬ ((S.grpIdx g).1 < S.singList.length)) :
    S.toGrp (S.grpIdx g) hge = g :=
  Fin.ext (Nat.add_sub_cancel_left S.singList.length g.1)

private lemma reorg_get_grp (S : CVStepData W R η K n M v st) (g : Fin (J_param W η)) :
    S.reorg.next.recs[S.grpIdx g] = st.recs[S.𝒜.groupCloud g] :=
  S.hreorg_get_grp g

private lemma mem_singSet_of_get (S : CVStepData W R η K n M v st) {k : ℕ}
    (hk : k < S.singList.length) : S.singList[k]'hk ∈ S.𝒜.singSet := by
  have hmem : S.singList[k]'hk ∈ (S.𝒜.singSet).toList := S.hsing_eq ▸ List.getElem_mem hk
  exact Finset.mem_toList.mp hmem

private lemma idxOf_lt_length (S : CVStepData W R η K n M v st) {i : Fin M}
    (hi : i ∈ S.𝒜.singSet) : S.singList.idxOf i < S.singList.length := by
  have hmem : i ∈ S.singList := by rw [S.hsing_eq]; exact Finset.mem_toList.mpr hi
  exact List.idxOf_lt_length_of_mem hmem

private lemma sum_singList (S : CVStepData W R η K n M v st) (f : Fin M → ℝ) :
    ∑ a : Fin S.singList.length, f (S.singList[a]) = ∑ i ∈ S.𝒜.singSet, f i := by
  apply Finset.sum_nbij (fun a : Fin S.singList.length => S.singList[a])
  · intro a _; exact S.mem_singSet_of_get a.2
  · intro a₁ _ a₂ _ heq
    have h1' := List.Nodup.idxOf_getElem S.hsing_nodup a₁.1 a₁.2
    have h2' := List.Nodup.idxOf_getElem S.hsing_nodup a₂.1 a₂.2
    exact Fin.ext (by rw [← h1', ← h2']; exact congr_arg (fun x => S.singList.idxOf x) heq)
  · intro i hi
    have hmem : i ∈ S.singList := by rw [S.hsing_eq]; exact Finset.mem_toList.mpr hi
    obtain ⟨a, ha⟩ := List.mem_iff_get.mp hmem
    exact ⟨a, Finset.mem_univ a, ha⟩
  · intro _ _; rfl

private lemma sum_reorg_split (S : CVStepData W R η K n M v st)
    (f : Fin S.reorg.next.recs.length → ℝ) :
    ∑ idx : Fin S.reorg.next.recs.length, f idx =
      (∑ a : Fin S.singList.length, f (S.singIdx a.1 a.2)) +
      (∑ g : Fin (J_param W η), f (S.grpIdx g)) := by
  let eIdx : Fin S.reorg.next.recs.length ≃ Fin S.singList.length ⊕ Fin (J_param W η) :=
    (finCongr S.hreorg_len).trans finSumFinEquiv.symm
  rw [← Equiv.sum_comp eIdx.symm, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun a _ => congrArg f (Fin.ext (by simp [eIdx, singIdx])))
    (Finset.sum_congr rfl fun g _ => congrArg f (Fin.ext (by simp [eIdx, grpIdx])))

private noncomputable def lamG (S : CVStepData W R η K n M v st) (g : Fin (J_param W η)) : ℝ :=
  ∑ i ∈ S.𝒜.groupSet g, S.pOpt i

private lemma lamG_nonneg (S : CVStepData W R η K n M v st) (g : Fin (J_param W η)) :
    0 ≤ S.lamG g :=
  Finset.sum_nonneg (fun i _ => S.pOpt.nonneg i)

private lemma lamG_pos (S : CVStepData W R η K n M v st) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hn : 0 < n) (hn_curv : 2 / η ^ 4 ≤ (n : ℝ)) {g : Fin (J_param W η)}
    (hne : (S.𝒜.groupSet g).Nonempty) : 0 < S.lamG g := by
  obtain ⟨i, hi⟩ := hne
  have hpi := cv_opt_group_pos hη0 hη1 hn hn_curv v S.𝒜 S.hpOpt_max ((S.𝒜.mem_groupSet_iff g i).mp hi)
  exact lt_of_lt_of_le hpi (Finset.single_le_sum (fun j _ => S.pOpt.nonneg j) hi)

private def isRankG (S : CVStepData W R η K n M v st) (g : Fin (J_param W η)) : Prop :=
  η ^ 2 ≤ (st.recs[S.𝒜.groupCloud g]).rate ∧ (S.𝒜.groupSet g).Nonempty

private noncomputable def qG (S : CVStepData W R η K n M v st) (g : Fin (J_param W η)) : ℝ :=
  if hr : S.isRankG g then
    (S.𝒜.groupSet g).inf' hr.2 (fun i =>
      q_deriv η (-Real.log (S.pOpt i) / (n : ℝ) - (st.recs[S.𝒜.groupCloud g]).rate))
  else 1

private noncomputable def qHatG (S : CVStepData W R η K n M v st) (g : Fin (J_param W η)) : ℝ :=
  if S.isRankG g then S.qG g - η else 1 / η

private lemma qG_ge_one (S : CVStepData W R η K n M v st) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hn : 0 < n) (hn_slope : 4 / η ^ 4 ≤ (n : ℝ)) (g : Fin (J_param W η)) : 1 ≤ S.qG g := by
  unfold qG; split_ifs with hr
  · exact (cv_slope_spread hη0 hη1 hn hn_slope v S.𝒜 S.hspan_le S.hpOpt_max hr.2 hr.1).1
  · exact le_rfl

private lemma qHatG_ge_half (S : CVStepData W R η K n M v st) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hn : 0 < n) (hn_slope : 4 / η ^ 4 ≤ (n : ℝ)) (g : Fin (J_param W η)) :
    1 / 2 ≤ S.qHatG g := by
  unfold qHatG; split_ifs with hr
  · linarith [S.qG_ge_one hη0 hη1 hn hn_slope g]
  · have : 16 ≤ 1 / η := (le_div_iff₀ hη0).mpr (by linarith)
    linarith

private lemma qHatG_pos (S : CVStepData W R η K n M v st) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hn : 0 < n) (hn_slope : 4 / η ^ 4 ≤ (n : ℝ)) (g : Fin (J_param W η)) :
    0 < S.qHatG g :=
  lt_of_lt_of_le (by norm_num) (S.qHatG_ge_half hη0 hη1 hn hn_slope g)

private noncomputable def lam (S : CVStepData W R η K n M v st) :
    Simplex (Fin S.reorg.next.recs.length) where
  val idx :=
    if hlt : idx.1 < S.singList.length then S.pOpt (S.singList[idx.1]'hlt)
    else S.lamG (S.toGrp idx hlt)
  nonneg idx := by
    split_ifs with hlt
    · exact S.pOpt.nonneg _
    · exact S.lamG_nonneg _
  sum_eq_one := by
    rw [S.sum_reorg_split]
    have hL : ∑ a : Fin S.singList.length,
        (if hlt : (S.singIdx a.1 a.2).1 < S.singList.length then
          S.pOpt (S.singList[(S.singIdx a.1 a.2).1]'hlt)
        else S.lamG (S.toGrp (S.singIdx a.1 a.2) hlt)) = ∑ i ∈ S.𝒜.singSet, S.pOpt i := by
      rw [← S.sum_singList S.pOpt.val]
      apply Finset.sum_congr rfl; intro a _
      have hlt : (S.singIdx a.1 a.2).1 < S.singList.length := a.2
      simp only [hlt, ↓reduceDIte]; rfl
    have hR' : ∑ g : Fin (J_param W η),
        (if hlt : (S.grpIdx g).1 < S.singList.length then
          S.pOpt (S.singList[(S.grpIdx g).1]'hlt)
        else S.lamG (S.toGrp (S.grpIdx g) hlt)) = ∑ g : Fin (J_param W η), S.lamG g := by
      apply Finset.sum_congr rfl; intro g _
      have hnot : ¬ ((S.grpIdx g).1 < S.singList.length) := by dsimp [grpIdx]; omega
      simp only [hnot, ↓reduceDIte, S.toGrp_grpIdx]
    rw [hL, hR']
    unfold lamG
    rw [← S.𝒜.sum_univ_eq_sing_add_groups S.pOpt.val, S.pOpt.sum_eq_one]

private lemma lam_singIdx (S : CVStepData W R η K n M v st) (k : ℕ) (hk : k < S.singList.length) :
    S.lam (S.singIdx k hk) = S.pOpt (S.singList[k]'hk) := by
  change (if hlt : k < S.singList.length then _ else _) = _
  simp only [hk, ↓reduceDIte]; rfl

private lemma lam_grpIdx (S : CVStepData W R η K n M v st) (g : Fin (J_param W η)) :
    S.lam (S.grpIdx g) = S.lamG g := by
  have hnot : ¬ ((S.grpIdx g).1 < S.singList.length) := by dsimp [grpIdx]; omega
  change (if hlt : (S.grpIdx g).1 < S.singList.length then _ else _) = _
  simp only [hnot, ↓reduceDIte, S.toGrp_grpIdx]

private noncomputable def qExt (S : CVStepData W R η K n M v st)
    (idx : Fin S.reorg.next.recs.length) : ExtPrice :=
  if hlt : idx.1 < S.singList.length then ExtPrice.finite 1
  else
    let g := S.toGrp idx hlt
    if S.isRankG g then ExtPrice.finite (S.qG g) else ExtPrice.infty

private lemma qExt_singIdx (S : CVStepData W R η K n M v st) (k : ℕ)
    (hk : k < S.singList.length) : S.qExt (S.singIdx k hk) = ExtPrice.finite 1 := by
  unfold qExt; dsimp [singIdx]; simp only [hk, ↓reduceDIte]

private lemma qExt_grpIdx (S : CVStepData W R η K n M v st) (g : Fin (J_param W η)) :
    S.qExt (S.grpIdx g) = if S.isRankG g then ExtPrice.finite (S.qG g) else ExtPrice.infty := by
  have hnot : ¬ ((S.grpIdx g).1 < S.singList.length) := by dsimp [grpIdx]; omega
  unfold qExt; simp only [hnot, ↓reduceDIte, S.toGrp_grpIdx]

private lemma qExt_valid (S : CVStepData W R η K n M v st) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hn : 0 < n) (hn_slope : 4 / η ^ 4 ≤ (n : ℝ)) :
    ∀ idx, (S.qExt idx).Valid := by
  intro idx; unfold qExt
  by_cases h1 : idx.1 < S.singList.length
  · simp only [h1, ↓reduceDIte]; exact le_rfl
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : S.isRankG (S.toGrp idx h1)
    · simp only [h2, ↓reduceIte]; exact S.qG_ge_one hη0 hη1 hn hn_slope _
    · simp only [h2, ↓reduceIte]; trivial

private noncomputable def AG (S : CVStepData W R η K n M v st) (l : Fin M → ℝ)
    (g : Fin (J_param W η)) : ℝ :=
  if (S.𝒜.groupSet g).Nonempty then
    S.qHatG g * Real.log (∑ i ∈ S.𝒜.groupSet g, (S.pOpt i / S.lamG g) * Real.exp (l i / S.qHatG g))
  else 0

private lemma AG_bounds (S : CVStepData W R η K n M v st) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hn : 0 < n) (hn_slope : 4 / η ^ 4 ≤ (n : ℝ)) (hn_curv : 2 / η ^ 4 ≤ (n : ℝ))
    {l : Fin M → ℝ} (hl : ∀ i, -W.L ≤ l i ∧ l i ≤ 0) (g : Fin (J_param W η)) :
    -W.L ≤ S.AG l g ∧ S.AG l g ≤ 0 := by
  by_cases hne_g : (S.𝒜.groupSet g).Nonempty
  · have hlam_pos : 0 < S.lamG g := S.lamG_pos hη0 hη1 hn hn_curv hne_g
    have hqhat_pos : 0 < S.qHatG g := S.qHatG_pos hη0 hη1 hn hn_slope g
    have hsum_w1 : ∑ i ∈ S.𝒜.groupSet g, S.pOpt i / S.lamG g = 1 := by
      rw [← Finset.sum_div]; exact div_self hlam_pos.ne'
    have hsum_exp_pos :
        0 < ∑ i ∈ S.𝒜.groupSet g, (S.pOpt i / S.lamG g) * Real.exp (l i / S.qHatG g) := by
      obtain ⟨i0, hi0⟩ := hne_g
      have hpi0 := cv_opt_group_pos hη0 hη1 hn hn_curv v S.𝒜 S.hpOpt_max ((S.𝒜.mem_groupSet_iff g i0).mp hi0)
      exact lt_of_lt_of_le (mul_pos (div_pos hpi0 hlam_pos) (Real.exp_pos _))
        (Finset.single_le_sum (fun i _ => mul_nonneg (div_nonneg (S.pOpt.nonneg i) hlam_pos.le)
          (Real.exp_pos _).le) hi0)
    unfold AG; simp only [hne_g, ↓reduceIte]
    constructor
    · have hlo : Real.exp (-W.L / S.qHatG g) ≤
          ∑ i ∈ S.𝒜.groupSet g, (S.pOpt i / S.lamG g) * Real.exp (l i / S.qHatG g) := by
        calc Real.exp (-W.L / S.qHatG g)
            = ∑ i ∈ S.𝒜.groupSet g, (S.pOpt i / S.lamG g) * Real.exp (-W.L / S.qHatG g) := by
              rw [← Finset.sum_mul, hsum_w1, one_mul]
          _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hl i).1 hqhat_pos.le))
              (div_nonneg (S.pOpt.nonneg i) hlam_pos.le))
      have hlog := Real.log_le_log (Real.exp_pos _) hlo
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hqhat_pos.le
      rwa [mul_div_cancel₀ _ hqhat_pos.ne'] at hmul
    · have hhi : ∑ i ∈ S.𝒜.groupSet g, (S.pOpt i / S.lamG g) * Real.exp (l i / S.qHatG g) ≤ 1 := by
        calc ∑ i ∈ S.𝒜.groupSet g, (S.pOpt i / S.lamG g) * Real.exp (l i / S.qHatG g)
            ≤ ∑ i ∈ S.𝒜.groupSet g, (S.pOpt i / S.lamG g) * 1 := Finset.sum_le_sum (fun i _ =>
                mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
                  (div_nonpos_of_nonpos_of_nonneg (hl i).2 hqhat_pos.le))
                  (div_nonneg (S.pOpt.nonneg i) hlam_pos.le))
          _ = 1 := by simp [hsum_w1]
      exact mul_nonpos_of_nonneg_of_nonpos hqhat_pos.le (Real.log_nonpos hsum_exp_pos.le hhi)
  · unfold AG; simp only [hne_g, ↓reduceIte]; exact ⟨by linarith [W.L_nonneg], le_rfl⟩

private noncomputable def ATot (S : CVStepData W R η K n M v st) (l : Fin M → ℝ) : ℝ :=
  (∑ i ∈ S.𝒜.singSet, S.pOpt i * l i) + ∑ g : Fin (J_param W η), S.lamG g * S.AG l g

private noncomputable def pisOfAssign (S : CVStepData W R η K n M v st)
    (assign : MinAssign X S.reorg.next) (idx : Fin S.reorg.next.recs.length) : Simplex X :=
  if idx.1 < S.singList.length then Simplex.pure (assign.atomInput idx)
  else assign.cloudDist idx

private noncomputable def BTot (S : CVStepData W R η K n M v st)
    (assign : MinAssign X S.reorg.next) (Q : Simplex Y) : ℝ :=
  ∑ y : Y, Q y * (∑ idx : Fin S.reorg.next.recs.length,
    S.lam idx * ellExt W (S.pisOfAssign assign idx) (S.qExt idx) y)

private noncomputable def C2 (W : DMC X Y) (R η : ℝ) : ℝ :=
  (W.L ^ 2 + 2 * W.L) / η ^ 4 + (K0_param W R η : ℝ) * W.L ^ 2 / (4 * mu_param η)

private noncomputable def errExp (W : DMC X Y) (η : ℝ) (n : ℕ) : ℝ :=
  (J_param W η : ℝ) * W.L * Real.exp (2 * W.L) * (Fintype.card X : ℝ) *
    Real.exp (-(n : ℝ) * η ^ 2)

end CVStepData

/-- Construct `CVStepData` whenever `Phi_CV < 2 * C`. -/
private lemma exists_CVStepData {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R η : ℝ} (hR : 0 ≤ R) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K n M t : ℕ} (hK : K0_param W R η ≤ K) (hn_big : CVLargeN W R η n)
    (hM : 2 ≤ M) (ht_le : t ≤ n)
    {v : Fin M → ℝ} (hv : BoxReal W n M t v) {st : GameState K} (hst : BoxGame W K n R t st)
    (hPhi_lt : Phi_CV η n (J := J_param W η) v st < 2 * C_const W R) :
    Nonempty (CVStepData W R η K n M v st) := by
  have hη_lt1 : η < 1 := by linarith
  have hn : 0 < n := hn_big.1
  have hMpos : 0 < M := by omega
  let J : ℕ := J_param W η
  have hJ_pos : 1 ≤ J := J_param_pos W hη0
  have hn_curv : 2 / η ^ 4 ≤ (n : ℝ) := hn_big.two_div_le hη0 hη1
  obtain ⟨𝒜, pOpt, hPhi_eq, hpOpt_eq, hpOpt_max, _⟩ :=
    Phi_CV_attained hη0 hη_lt1 hn hMpos (J := J) v st
  have hcard_I_real : ((𝒜.singSet).card : ℝ) ≤ 4 * C_const W R / beta_param η :=
    cv_card_I_le W hη0 hη1 hR hn hM ht_le hv hst hPhi_lt (by rwa [← hpOpt_eq])
  have hcard_I_nat : (𝒜.singSet).card ≤ Nat.ceil (4 * C_const W R / beta_param η) := by
    exact_mod_cast (hcard_I_real.trans (Nat.le_ceil _))
  have hspan_le : 𝒜.cvSpan v ≤ η ^ 3 / 4 :=
    cv_span_le W hη0 hη1 hn hn_curv hn_big.2.2.1 hM ht_le hv (by rwa [← hpOpt_eq])
  let singList : List (Fin M) := (𝒜.singSet).toList
  have hsing_nodup : singList.Nodup := Finset.nodup_toList 𝒜.singSet
  have hsing_len : singList.length = (𝒜.singSet).card := Finset.length_toList 𝒜.singSet
  have htot_le_K0 : singList.length + J ≤ K0_param W R η := by
    dsimp only [J] at *; unfold K0_param; omega
  have htot_le_K : singList.length + J ≤ K := htot_le_K0.trans hK
  have htot_pos : 1 ≤ singList.length + J := by omega
  have hsing_ex : ∀ i ∈ 𝒜.singSet, ∃ j : Fin st.recs.length, 𝒜.assign i = Sum.inl j :=
    fun i hi => (𝒜.mem_singSet_iff i).mp hi
  let singRec : (k : ℕ) → k < singList.length → Fin st.recs.length := fun k hk =>
    Classical.choose (hsing_ex (singList[k]'hk) (Finset.mem_toList.mp (List.getElem_mem hk)))
  have hsingRec_spec : ∀ (k : ℕ) (hk : k < singList.length),
      𝒜.assign (singList[k]'hk) = Sum.inl (singRec k hk) := fun k hk =>
    Classical.choose_spec (hsing_ex (singList[k]'hk) (Finset.mem_toList.mp (List.getElem_mem hk)))
  let reorgFn : Fin (singList.length + J) → Record := fun idx =>
    if hlt : idx.1 < singList.length then
      Record.atom (st.recs[singRec idx.1 hlt]).score
    else
      st.recs[𝒜.groupCloud ⟨idx.1 - singList.length, by omega⟩]
  let reorgRecs : List Record := List.ofFn reorgFn
  let reorgParent : Fin (singList.length + J) → Fin st.recs.length := fun idx =>
    if hlt : idx.1 < singList.length then
      singRec idx.1 hlt
    else
      𝒜.groupCloud ⟨idx.1 - singList.length, by omega⟩
  let reorgSt : GameState K :=
    { recs := reorgRecs
      len_pos := by simpa [reorgRecs] using htot_pos
      len_le := by simpa [reorgRecs] using htot_le_K
      has_cloud := by
        let idx0 : Fin (singList.length + J) := ⟨singList.length, by omega⟩
        have hnot : ¬ (idx0.1 < singList.length) := Nat.lt_irrefl _
        refine ⟨st.recs[𝒜.groupCloud ⟨0, hJ_pos⟩], ?_, 𝒜.groupCloud_isCloud ⟨0, hJ_pos⟩⟩
        rw [List.mem_ofFn]
        refine ⟨idx0, ?_⟩
        dsimp only [reorgFn]
        simp only [hnot, ↓reduceDIte, idx0, Nat.sub_self]
      rate_nonneg := by
        intro x r hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨idx, hidx⟩ := hmem
        dsimp only [reorgFn] at hidx
        by_cases hlt : idx.1 < singList.length
        · simp only [hlt, ↓reduceDIte] at hidx
          cases hidx
        · simp only [hlt, ↓reduceDIte] at hidx
          exact st.rate_nonneg_of_get _ hidx }
  have hreorg_len : reorgSt.recs.length = singList.length + J := List.length_ofFn
  have hreorg_get_fn : ∀ (idx : Fin reorgSt.recs.length),
      reorgSt.recs[idx] = reorgFn (idx.cast hreorg_len) := fun _ => List.getElem_ofFn _
  let reorg : ReorgMove K st :=
    { next := reorgSt
      parent := fun idx => reorgParent (idx.cast hreorg_len)
      valid := fun idx => by
        let idx0 : Fin (singList.length + J) := idx.cast hreorg_len
        change match reorgSt.recs[idx], st.recs[reorgParent idx0] with
          | .cloud x' s', .cloud x s => x' = x ∧ s' = s
          | .atom x', .cloud x _ => x' = x
          | .atom x', .atom x => x' = x
          | .cloud _ _, .atom _ => False
        rw [hreorg_get_fn idx]
        change match reorgFn idx0, st.recs[reorgParent idx0] with
          | .cloud x' s', .cloud x s => x' = x ∧ s' = s
          | .atom x', .cloud x _ => x' = x
          | .atom x', .atom x => x' = x
          | .cloud _ _, .atom _ => False
        dsimp only [reorgFn, reorgParent]
        by_cases hlt : idx0.1 < singList.length
        · simp only [hlt, ↓reduceDIte]
          cases st.recs[singRec idx0.1 hlt] <;> rfl
        · simp only [hlt, ↓reduceDIte]
          have hcl := 𝒜.groupCloud_isCloud ⟨idx0.1 - singList.length, by omega⟩
          cases hrc : st.recs[𝒜.groupCloud ⟨idx0.1 - singList.length, by omega⟩] with
          | cloud x s => exact ⟨rfl, rfl⟩
          | atom _ => simp [hrc, Record.isCloud] at hcl
      atom_inj := fun idx₁ idx₂ hat heq => by
        let i₁ : Fin (singList.length + J) := idx₁.cast hreorg_len
        let i₂ : Fin (singList.length + J) := idx₂.cast hreorg_len
        change (st.recs[reorgParent i₁]).isCloud = false at hat
        change reorgParent i₁ = reorgParent i₂ at heq
        have hi1_lt : i₁.1 < singList.length := by
          by_contra hge
          have hp1 : reorgParent i₁ = 𝒜.groupCloud ⟨i₁.1 - singList.length, by omega⟩ := by
            dsimp only [reorgParent]; simp only [hge, ↓reduceDIte]
          have hat1 := (congrArg (fun j : Fin st.recs.length => (st.recs[j]).isCloud) hp1).symm.trans hat
          rw [𝒜.groupCloud_isCloud ⟨i₁.1 - singList.length, by omega⟩] at hat1
          exact Bool.noConfusion hat1
        have hi2_lt : i₂.1 < singList.length := by
          by_contra hge
          have hp2 : reorgParent i₂ = 𝒜.groupCloud ⟨i₂.1 - singList.length, by omega⟩ := by
            dsimp only [reorgParent]; simp only [hge, ↓reduceDIte]
          have hat2 := (congrArg (fun j : Fin st.recs.length => (st.recs[j]).isCloud) (heq.trans hp2)).symm.trans hat
          rw [𝒜.groupCloud_isCloud ⟨i₂.1 - singList.length, by omega⟩] at hat2
          exact Bool.noConfusion hat2
        have hp1 : reorgParent i₁ = singRec i₁.1 hi1_lt := by
          dsimp only [reorgParent]; simp only [hi1_lt, ↓reduceDIte]
        have hp2 : reorgParent i₂ = singRec i₂.1 hi2_lt := by
          dsimp only [reorgParent]; simp only [hi2_lt, ↓reduceDIte]
        have heq' : singRec i₁.1 hi1_lt = singRec i₂.1 hi2_lt := by
          rw [← hp1, ← hp2]; exact heq
        have hat' : (st.recs[singRec i₁.1 hi1_lt]).isCloud = false :=
          (congrArg (fun j : Fin st.recs.length => (st.recs[j]).isCloud) hp1).symm.trans hat
        have hmsg_eq : singList[i₁.1]'hi1_lt = singList[i₂.1]'hi2_lt := by
          apply 𝒜.atom_inj _ _ (singRec i₁.1 hi1_lt) (hsingRec_spec i₁.1 hi1_lt)
          · rw [heq']; exact hsingRec_spec i₂.1 hi2_lt
          · exact hat'
        have hidx1 : singList.idxOf (singList[i₁.1]'hi1_lt) = i₁.1 :=
          List.Nodup.idxOf_getElem hsing_nodup i₁.1 hi1_lt
        have hidx2 : singList.idxOf (singList[i₂.1]'hi2_lt) = i₂.1 :=
          List.Nodup.idxOf_getElem hsing_nodup i₂.1 hi2_lt
        exact Fin.ext (by change i₁.1 = i₂.1; rw [← hidx1, ← hidx2, hmsg_eq]) }
  have hreorg_get_sing : ∀ (idx : Fin reorg.next.recs.length) (hlt : idx.1 < singList.length),
      reorg.next.recs[idx] = Record.atom (st.recs[singRec idx.1 hlt]).score := by
    intro idx hlt
    change reorgSt.recs[idx] = _
    rw [hreorg_get_fn idx]
    dsimp only [reorgFn, Fin.cast]
    simp only [hlt, ↓reduceDIte]
  have hreorg_get_grp : ∀ (g : Fin J),
      reorg.next.recs[(⟨singList.length + g.1, hreorg_len.symm ▸ Nat.add_lt_add_left g.2 _⟩ :
        Fin reorg.next.recs.length)] = st.recs[𝒜.groupCloud g] := by
    intro g
    let idx : Fin reorgSt.recs.length :=
      ⟨singList.length + g.1, hreorg_len.symm ▸ Nat.add_lt_add_left g.2 _⟩
    change reorgSt.recs[idx] = _
    rw [hreorg_get_fn idx]
    have hnot : ¬ ((idx.cast hreorg_len).1 < singList.length) := by dsimp [idx]; omega
    dsimp only [reorgFn]
    simp only [hnot, ↓reduceDIte]
    have hg_eq : (⟨(idx.cast hreorg_len).1 - singList.length, by omega⟩ : Fin J) = g :=
      Fin.ext (Nat.add_sub_cancel_left singList.length g.1)
    exact congrArg (fun j : Fin J => st.recs[𝒜.groupCloud j]) hg_eq
  exact ⟨{
    𝒜 := 𝒜
    pOpt := pOpt
    hPhi_eq := hPhi_eq
    hpOpt_eq := hpOpt_eq
    hpOpt_max := hpOpt_max
    hspan_le := hspan_le
    singList := singList
    hsing_eq := rfl
    hsing_nodup := hsing_nodup
    htot_le_K0 := htot_le_K0
    singRec := singRec
    hsingRec_spec := hsingRec_spec
    reorg := reorg
    hreorg_len := hreorg_len
    hreorg_get_sing := hreorg_get_sing
    hreorg_get_grp := hreorg_get_grp
  }⟩

/-- Bundled `UpdateMove`, next-step assignment `𝒜Next`, optimal spends `bGrp`, and per-block `B` terms. -/
private structure CVUpdateData {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R η : ℝ) (K n M : ℕ) (v : Fin M → ℝ) (st : GameState K)
    (S : CVStepData W R η K n M v st) (assign : MinAssign X S.reorg.next) (Q : Simplex Y) where
  bGrp : Fin (J_param W η) → ℝ
  hb0 : ∀ g, 0 ≤ bGrp g
  hbL : ∀ g, bGrp g ≤ W.L
  hbrank : ∀ g, S.isRankG g → S.qG g * bGrp g ≤ W.L ∧
    F_gain W (assign.cloudDist (S.grpIdx g)) Q (bGrp g) - S.qG g * bGrp g =
      f_price W (assign.cloudDist (S.grpIdx g)) Q (S.qG g)
  hbavg : ∀ g, ¬ S.isRankG g → bGrp g = 0
  upd : UpdateMove W K (1 / (n : ℝ)) S.reorg.next assign
  hupd_Q : upd.Q = Q
  hupd_len : upd.next.recs.length = S.reorg.next.recs.length
  𝒜Next : CVAssign M (J_param W η) upd.next
  hNext_sing : 𝒜Next.singSet = S.𝒜.singSet
  hNext_grp : ∀ g, 𝒜Next.groupSet g = S.𝒜.groupSet g
  hNext_assign_sing : ∀ {i : Fin M} (hi : i ∈ S.𝒜.singSet),
    𝒜Next.assign i = Sum.inl ((S.singIdx (S.singList.idxOf i) (S.idxOf_lt_length hi)).cast hupd_len.symm)
  hNext_assign_grp : ∀ {i : Fin M} {g : Fin (J_param W η)}, S.𝒜.assign i = Sum.inr g →
    𝒜Next.assign i = Sum.inr g
  hupd_get_sing : ∀ (k : ℕ) (hk : k < S.singList.length),
    upd.next.recs[(S.singIdx k hk).cast hupd_len.symm] =
      Record.atom ((st.recs[S.singRec k hk]).score +
        (1 / (n : ℝ)) * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput (S.singIdx k hk)) y))
  hupd_get_grp : ∀ (g : Fin (J_param W η)),
    upd.next.recs[𝒜Next.groupCloud g] =
      Record.cloud ((st.recs[S.𝒜.groupCloud g]).score +
          (1 / (n : ℝ)) * F_gain W (assign.cloudDist (S.grpIdx g)) Q (bGrp g))
        ((st.recs[S.𝒜.groupCloud g]).rate - (1 / (n : ℝ)) * bGrp g)
  BSing : (k : ℕ) → k < S.singList.length → ℝ
  hBSing_def : ∀ (k : ℕ) (hk : k < S.singList.length),
    BSing k hk = ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput (S.singIdx k hk)) y)
  BGrp : Fin (J_param W η) → ℝ
  hBGrp_def : ∀ g, BGrp g =
    if S.isRankG g then f_price W (assign.cloudDist (S.grpIdx g)) Q (S.qG g)
    else f_inf W (assign.cloudDist (S.grpIdx g)) Q
  hBTot_eq : S.BTot assign Q =
    (∑ a : Fin S.singList.length, S.pOpt (S.singList[a]) * BSing a.1 a.2) +
    (∑ g : Fin (J_param W η), S.lamG g * BGrp g)
  hBSing_bd : ∀ (k : ℕ) (hk : k < S.singList.length), -W.L ≤ BSing k hk ∧ BSing k hk ≤ 0
  hBGrp_bd : ∀ g, -W.L ≤ BGrp g ∧ BGrp g ≤ 0

namespace CVUpdateData

private noncomputable def yNew {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R η : ℝ} {K n M : ℕ} {v : Fin M → ℝ} {st : GameState K}
    {S : CVStepData W R η K n M v st} {assign : MinAssign X S.reorg.next} {Q : Simplex Y}
    (U : CVUpdateData W R η K n M v st S assign Q)
    (g : Fin (J_param W η)) : ℝ :=
  (st.recs[S.𝒜.groupCloud g]).score +
    (1 / (n : ℝ)) * F_gain W (assign.cloudDist (S.grpIdx g)) Q (U.bGrp g)

private noncomputable def rNew {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R η : ℝ} {K n M : ℕ} {v : Fin M → ℝ} {st : GameState K}
    {S : CVStepData W R η K n M v st} {assign : MinAssign X S.reorg.next} {Q : Simplex Y}
    (U : CVUpdateData W R η K n M v st S assign Q)
    (g : Fin (J_param W η)) : ℝ :=
  (st.recs[S.𝒜.groupCloud g]).rate - (1 / (n : ℝ)) * U.bGrp g

private noncomputable def plusMode {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R η : ℝ} {K n M : ℕ} {v : Fin M → ℝ} {st : GameState K}
    {S : CVStepData W R η K n M v st} {assign : MinAssign X S.reorg.next} {Q : Simplex Y}
    (U : CVUpdateData W R η K n M v st S assign Q)
    (g : Fin (J_param W η)) : GroupMode :=
  if η ^ 2 ≤ (st.recs[S.𝒜.groupCloud g]).rate then GroupMode.rank (U.yNew g) (U.rNew g)
  else GroupMode.avg (U.yNew g)

private noncomputable def dBreg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R η : ℝ} {K n M : ℕ} {v : Fin M → ℝ} {st : GameState K}
    {S : CVStepData W R η K n M v st} {assign : MinAssign X S.reorg.next} {Q : Simplex Y}
    (U : CVUpdateData W R η K n M v st S assign Q)
    (vOpt : Simplex (Fin M)) (i : Fin M) : ℝ :=
  match S.𝒜.assign i with
  | .inl _ => 0
  | .inr g =>
    groupD η n (U.plusMode g) (S.pOpt i) +
      groupD_deriv η n (U.plusMode g) (S.pOpt i) * (vOpt i - S.pOpt i) -
      groupD η n (U.plusMode g) (vOpt i)

private noncomputable def BCoord {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R η : ℝ} {K n M : ℕ} {v : Fin M → ℝ} {st : GameState K}
    {S : CVStepData W R η K n M v st} {assign : MinAssign X S.reorg.next} {Q : Simplex Y}
    (U : CVUpdateData W R η K n M v st S assign Q) (i : Fin M) : ℝ :=
  if hi : i ∈ S.𝒜.singSet then U.BSing (S.singList.idxOf i) (S.idxOf_lt_length hi)
  else
    match S.𝒜.assign i with
    | .inl _ => 0
    | .inr g => U.BGrp g

end CVUpdateData

/-- Construct `CVUpdateData` for any `assign` and `Q`. -/
private lemma exists_CVUpdateData {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K n M : ℕ} (hn_big : CVLargeN W R η n)
    {v : Fin M → ℝ} {st : GameState K} (S : CVStepData W R η K n M v st)
    (assign : MinAssign X S.reorg.next) (Q : Simplex Y) :
    Nonempty (CVUpdateData W R η K n M v st S assign Q) := by
  have hn : 0 < n := hn_big.1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let h : ℝ := 1 / (n : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr hnR
  let J : ℕ := J_param W η
  have hJ_pos : 1 ≤ J := J_param_pos W hη0
  have hn_slope : 4 / η ^ 4 ≤ (n : ℝ) := hn_big.four_div_le hη0 hη1
  have hb_ex : ∀ g : Fin J, ∃ b : ℝ,
      0 ≤ b ∧ b ≤ W.L ∧ h * b ≤ (st.recs[S.𝒜.groupCloud g]).rate ∧
      (S.isRankG g → S.qG g * b ≤ W.L ∧
        F_gain W (assign.cloudDist (S.grpIdx g)) Q b - S.qG g * b =
          f_price W (assign.cloudDist (S.grpIdx g)) Q (S.qG g)) ∧
      (¬ S.isRankG g → b = 0) := by
    intro g
    by_cases hr : S.isRankG g
    · obtain ⟨b, hb0, hbdiv, hbL, hdual⟩ :=
        F_gain_exact_dual_exists W hpos (assign.cloudDist (S.grpIdx g)) Q
          (S.qG_ge_one hη0 hη1 hn hn_slope g)
      have hqpos : 0 < S.qG g := lt_of_lt_of_le zero_lt_one (S.qG_ge_one hη0 hη1 hn hn_slope g)
      have hqb : S.qG g * b ≤ W.L := by
        have := (le_div_iff₀ hqpos).mp hbdiv; linarith
      have hhb : h * b ≤ (st.recs[S.𝒜.groupCloud g]).rate := by
        have h1 : h * b ≤ h * W.L := mul_le_mul_of_nonneg_left hbL hh_pos.le
        have h2 : h * W.L = W.L / (n : ℝ) := by dsimp [h]; ring
        linarith [hn_big.2.2.2.1, hr.1]
      exact ⟨b, hb0, hbL, hhb, fun _ => ⟨hqb, hdual⟩, fun hnot => absurd hr hnot⟩
    · refine ⟨0, le_rfl, W.L_nonneg, ?_, fun h => absurd h hr, fun _ => rfl⟩
      rw [mul_zero]; exact st.rate_nonneg_idx _
  choose bGrp hb0 hbL hhb hbrank hbavg using hb_ex
  let spendFn : Fin S.reorg.next.recs.length → ℝ := fun idx =>
    if hlt : idx.1 < S.singList.length then 0 else bGrp (S.toGrp idx hlt)
  have hsp_grp : ∀ g : Fin J, spendFn (S.grpIdx g) = bGrp g := by
    intro g
    have hnot : ¬ ((S.grpIdx g).1 < S.singList.length) := by dsimp [CVStepData.grpIdx]; omega
    dsimp [spendFn]; simp only [hnot, ↓reduceDIte, S.toGrp_grpIdx]
  let updRecs : List Record :=
    List.ofFn (fun idx : Fin S.reorg.next.recs.length =>
      match S.reorg.next.recs[idx] with
      | .cloud x r =>
          Record.cloud (x + h * F_gain W (assign.cloudDist idx) Q (spendFn idx))
            (r - h * spendFn idx)
      | .atom x =>
          Record.atom (x + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput idx) y)))
  let updSt : GameState K :=
    { recs := updRecs
      len_pos := by simpa [updRecs] using S.reorg.next.len_pos
      len_le := by simpa [updRecs] using S.reorg.next.len_le
      has_cloud := by
        let idx0 := S.grpIdx ⟨0, hJ_pos⟩
        have hcl := S.𝒜.groupCloud_isCloud ⟨0, hJ_pos⟩
        cases hrc : st.recs[S.𝒜.groupCloud ⟨0, hJ_pos⟩] with
        | atom _ => simp [hrc, Record.isCloud] at hcl
        | cloud x r =>
          refine ⟨Record.cloud (x + h * F_gain W (assign.cloudDist idx0) Q (spendFn idx0))
            (r - h * spendFn idx0), ?_, rfl⟩
          rw [List.mem_ofFn]
          refine ⟨idx0, ?_⟩
          have hrg0 : S.reorg.next.recs[idx0] = Record.cloud x r := by
            dsimp only [idx0]; rw [S.reorg_get_grp ⟨0, hJ_pos⟩, hrc]
          rw [hrg0]
      rate_nonneg := by
        intro x' r' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨idx, hidx⟩ := hmem
        by_cases hlt : idx.1 < S.singList.length
        · rw [S.hreorg_get_sing idx hlt] at hidx; exact Record.noConfusion hidx
        · let g := S.toGrp idx hlt
          have hidx_eq : idx = S.grpIdx g := Fin.ext (by dsimp [CVStepData.grpIdx, CVStepData.toGrp, g]; omega)
          have hrec : S.reorg.next.recs[idx] = st.recs[S.𝒜.groupCloud g] := by
            rw [← S.reorg_get_grp g]; exact congrArg (fun j => S.reorg.next.recs[j]) hidx_eq
          have hsp0 : spendFn idx = bGrp g := by rw [hidx_eq, hsp_grp g]
          rw [hrec] at hidx
          have hcl := S.𝒜.groupCloud_isCloud g
          cases hrc : st.recs[S.𝒜.groupCloud g] with
          | atom _ => simp [hrc, Record.isCloud] at hcl
          | cloud x r =>
            rw [hrc] at hidx
            simp only [Record.cloud.injEq] at hidx
            rcases hidx with ⟨_, rfl⟩
            rw [hsp0]
            have h1 := hhb g; rw [hrc] at h1; dsimp [Record.rate] at h1
            linarith }
  have hupd_len : updSt.recs.length = S.reorg.next.recs.length := List.length_ofFn
  let upd : UpdateMove W K h S.reorg.next assign :=
    { Q := Q
      next := updSt
      parent := fun idx => idx.cast hupd_len
      spend := fun idx => spendFn (idx.cast hupd_len)
      valid := fun idx => by
        let idx0 : Fin S.reorg.next.recs.length := idx.cast hupd_len
        have hget : updSt.recs[idx] =
            match S.reorg.next.recs[idx0] with
            | .cloud x r =>
                Record.cloud (x + h * F_gain W (assign.cloudDist idx0) Q (spendFn idx0))
                  (r - h * spendFn idx0)
            | .atom x =>
                Record.atom (x + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput idx0) y)) :=
          List.getElem_ofFn _
        change match updSt.recs[idx], S.reorg.next.recs[idx0] with
          | .cloud x' s', .cloud x s =>
              0 ≤ spendFn idx0 ∧ spendFn idx0 ≤ W.L ∧ h * spendFn idx0 ≤ s ∧
              x' = x + h * F_gain W (assign.cloudDist idx0) Q (spendFn idx0) ∧
              s' = s - h * spendFn idx0
          | .atom x', .atom x =>
              x' = x + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput idx0) y)
          | _, _ => False
        rw [hget]
        by_cases hlt : idx0.1 < S.singList.length
        · rw [S.hreorg_get_sing idx0 hlt]
        · let g := S.toGrp idx0 hlt
          have hidx_eq : idx0 = S.grpIdx g := Fin.ext (by dsimp [CVStepData.grpIdx, CVStepData.toGrp, g]; omega)
          have hrec : S.reorg.next.recs[idx0] = st.recs[S.𝒜.groupCloud g] := by
            rw [← S.reorg_get_grp g]; exact congrArg (fun j => S.reorg.next.recs[j]) hidx_eq
          have hsp0 : spendFn idx0 = bGrp g := by rw [hidx_eq, hsp_grp g]
          rw [hrec]
          have hcl := S.𝒜.groupCloud_isCloud g
          cases hrc : st.recs[S.𝒜.groupCloud g] with
          | atom _ => simp [hrc, Record.isCloud] at hcl
          | cloud x r =>
            rw [hsp0]
            have h1 := hhb g; rw [hrc] at h1; dsimp [Record.rate] at h1
            exact ⟨hb0 g, hbL g, h1, rfl, rfl⟩
      atom_inj := fun _ _ _ heq => Fin.ext (by simpa using congr_arg Fin.val heq) }
  let singIdxU : (k : ℕ) → k < S.singList.length → Fin upd.next.recs.length :=
    fun k hk => (S.singIdx k hk).cast hupd_len.symm
  let grpIdxU : Fin J → Fin upd.next.recs.length :=
    fun g => (S.grpIdx g).cast hupd_len.symm
  have hupd_get_sing : ∀ (k : ℕ) (hk : k < S.singList.length),
      upd.next.recs[singIdxU k hk] =
        Record.atom ((st.recs[S.singRec k hk]).score +
          h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput (S.singIdx k hk)) y)) := by
    intro k hk
    have hget : upd.next.recs[singIdxU k hk] =
        match S.reorg.next.recs[S.singIdx k hk] with
        | .cloud x r =>
            Record.cloud (x + h * F_gain W (assign.cloudDist (S.singIdx k hk)) Q (spendFn (S.singIdx k hk)))
              (r - h * spendFn (S.singIdx k hk))
        | .atom x =>
            Record.atom (x + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput (S.singIdx k hk)) y)) :=
      List.getElem_ofFn _
    rw [hget, S.hreorg_get_sing (S.singIdx k hk) hk]; rfl
  have hupd_get_grp : ∀ (g : Fin J),
      upd.next.recs[grpIdxU g] =
        Record.cloud ((st.recs[S.𝒜.groupCloud g]).score +
            h * F_gain W (assign.cloudDist (S.grpIdx g)) Q (bGrp g))
          ((st.recs[S.𝒜.groupCloud g]).rate - h * bGrp g) := by
    intro g
    have hget : upd.next.recs[grpIdxU g] =
        match S.reorg.next.recs[S.grpIdx g] with
        | .cloud x r =>
            Record.cloud (x + h * F_gain W (assign.cloudDist (S.grpIdx g)) Q (spendFn (S.grpIdx g)))
              (r - h * spendFn (S.grpIdx g))
        | .atom x =>
            Record.atom (x + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput (S.grpIdx g)) y)) :=
      List.getElem_ofFn _
    rw [hget, S.reorg_get_grp g, hsp_grp g]
    have hcl := S.𝒜.groupCloud_isCloud g
    cases hrc : st.recs[S.𝒜.groupCloud g] with
    | atom _ => simp [hrc, Record.isCloud] at hcl
    | cloud x r => rfl
  let 𝒜Next : CVAssign M J upd.next :=
    { assign := fun i =>
        match S.𝒜.assign i with
        | .inl _ =>
          if hi : i ∈ S.𝒜.singSet then
            Sum.inl (singIdxU (S.singList.idxOf i) (S.idxOf_lt_length hi))
          else Sum.inr ⟨0, hJ_pos⟩
        | .inr g => Sum.inr g
      groupCloud := grpIdxU
      groupCloud_isCloud := fun g => by rw [hupd_get_grp g]; rfl
      atom_inj := fun i₁ i₂ j h1 h2 _ => by
        cases ha1 : S.𝒜.assign i₁ with
        | inr g => rw [ha1] at h1; cases h1
        | inl j₁ =>
          cases ha2 : S.𝒜.assign i₂ with
          | inr g => rw [ha2] at h2; cases h2
          | inl j₂ =>
            have hi1 : i₁ ∈ S.𝒜.singSet := (S.𝒜.mem_singSet_iff i₁).mpr ⟨j₁, ha1⟩
            have hi2 : i₂ ∈ S.𝒜.singSet := (S.𝒜.mem_singSet_iff i₂).mpr ⟨j₂, ha2⟩
            rw [ha1] at h1; rw [ha2] at h2
            simp only [hi1, hi2, ↓reduceDIte] at h1 h2
            have hk1 := S.idxOf_lt_length hi1
            have hk2 := S.idxOf_lt_length hi2
            have heq_k : S.singList.idxOf i₁ = S.singList.idxOf i₂ := by
              have h1' := congr_arg Fin.val (Sum.inl.inj h1)
              have h2' := congr_arg Fin.val (Sum.inl.inj h2)
              dsimp [singIdxU, CVStepData.singIdx] at h1' h2'
              omega
            have hg1 : S.singList[S.singList.idxOf i₁]'hk1 = i₁ := List.getElem_idxOf hk1
            have hg2 : S.singList[S.singList.idxOf i₂]'hk2 = i₂ := List.getElem_idxOf hk2
            rw [← hg1, ← hg2]
            have hfin : (⟨S.singList.idxOf i₁, hk1⟩ : Fin S.singList.length) = ⟨S.singList.idxOf i₂, hk2⟩ :=
              Fin.ext heq_k
            exact congrArg (fun a : Fin S.singList.length => S.singList[a]) hfin }
  have hNext_assign_sing : ∀ {i : Fin M} (hi : i ∈ S.𝒜.singSet),
      𝒜Next.assign i = Sum.inl (singIdxU (S.singList.idxOf i) (S.idxOf_lt_length hi)) := by
    intro i hi
    obtain ⟨j, hj⟩ := (S.𝒜.mem_singSet_iff i).mp hi
    dsimp [𝒜Next]; rw [hj]; simp only [hi, ↓reduceDIte]
  have hNext_assign_grp : ∀ {i : Fin M} {g : Fin J}, S.𝒜.assign i = Sum.inr g →
      𝒜Next.assign i = Sum.inr g := by
    intro i g hg; dsimp [𝒜Next]; rw [hg]
  have hNext_sing : 𝒜Next.singSet = S.𝒜.singSet := by
    ext i; rw [𝒜Next.mem_singSet_iff, S.𝒜.mem_singSet_iff]
    cases ha : S.𝒜.assign i with
    | inl j =>
      have hi : i ∈ S.𝒜.singSet := (S.𝒜.mem_singSet_iff i).mpr ⟨j, ha⟩
      rw [hNext_assign_sing hi]
      exact ⟨fun _ => ⟨j, rfl⟩, fun _ => ⟨_, rfl⟩⟩
    | inr g =>
      rw [hNext_assign_grp ha]
      constructor <;> (rintro ⟨j, hj⟩; cases hj)
  have hNext_grp : ∀ g : Fin J, 𝒜Next.groupSet g = S.𝒜.groupSet g := by
    intro g; ext i; rw [𝒜Next.mem_groupSet_iff, S.𝒜.mem_groupSet_iff]
    cases ha : S.𝒜.assign i with
    | inl j =>
      have hi : i ∈ S.𝒜.singSet := (S.𝒜.mem_singSet_iff i).mpr ⟨j, ha⟩
      rw [hNext_assign_sing hi]
      constructor <;> (intro h; cases h)
    | inr g' =>
      rw [hNext_assign_grp ha]; simp only [Sum.inr.injEq]
  let BSing : (k : ℕ) → k < S.singList.length → ℝ := fun k hk =>
    ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput (S.singIdx k hk)) y)
  let BGrp : Fin J → ℝ := fun g =>
    if S.isRankG g then f_price W (assign.cloudDist (S.grpIdx g)) Q (S.qG g)
    else f_inf W (assign.cloudDist (S.grpIdx g)) Q
  have hBTot_eq : S.BTot assign Q =
      (∑ a : Fin S.singList.length, S.pOpt (S.singList[a]) * BSing a.1 a.2) +
      (∑ g : Fin J, S.lamG g * BGrp g) := by
    unfold CVStepData.BTot
    have hswap : ∑ y : Y, Q y * (∑ idx : Fin S.reorg.next.recs.length,
          S.lam idx * ellExt W (S.pisOfAssign assign idx) (S.qExt idx) y) =
        ∑ idx : Fin S.reorg.next.recs.length, S.lam idx *
          (∑ y : Y, Q y * ellExt W (S.pisOfAssign assign idx) (S.qExt idx) y) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro idx _
      apply Finset.sum_congr rfl; intro y _; ring
    rw [hswap, S.sum_reorg_split]
    congr 1
    · apply Finset.sum_congr rfl; intro a _
      rw [S.lam_singIdx a.1 a.2, S.qExt_singIdx a.1 a.2]
      congr 1
      dsimp [BSing]
      apply Finset.sum_congr rfl; intro y _
      have hpi : S.pisOfAssign assign (S.singIdx a.1 a.2) =
          Simplex.pure (assign.atomInput (S.singIdx a.1 a.2)) := by
        unfold CVStepData.pisOfAssign; dsimp [CVStepData.singIdx]; simp only [a.2, ↓reduceIte]
      rw [hpi]; dsimp [ellExt]; rw [ell_pure W _ one_ne_zero (hpos _ y)]
    · apply Finset.sum_congr rfl; intro g _
      rw [S.lam_grpIdx g, S.qExt_grpIdx g]
      congr 1
      have hnot : ¬ ((S.grpIdx g).1 < S.singList.length) := by dsimp [CVStepData.grpIdx]; omega
      have hpi : S.pisOfAssign assign (S.grpIdx g) = assign.cloudDist (S.grpIdx g) := by
        unfold CVStepData.pisOfAssign; simp only [hnot, ↓reduceIte]
      rw [hpi]
      dsimp [BGrp]; split_ifs with hr <;> rfl
  have hBSing_bd : ∀ (k : ℕ) (hk : k < S.singList.length), -W.L ≤ BSing k hk ∧ BSing k hk ≤ 0 := by
    intro k hk; dsimp [BSing]
    constructor
    · calc -W.L = ∑ y : Y, Q y * (-W.L) := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos _ y)) (Q.nonneg y))
    · exact Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y) (W.log_prob_le_zero _ y))
  have hBGrp_bd : ∀ g : Fin J, -W.L ≤ BGrp g ∧ BGrp g ≤ 0 := by
    intro g; dsimp [BGrp]; split_ifs with hr
    · exact f_price_bounds W hpos _ Q (lt_of_lt_of_le zero_lt_one (S.qG_ge_one hη0 hη1 hn hn_slope g))
    · unfold f_inf
      constructor
      · calc -W.L = ∑ y : Y, Q y * (-W.L) := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ell_inf_bounds W hpos _ y).1 (Q.nonneg y))
      · exact Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y) (ell_inf_bounds W hpos _ y).2)
  exact ⟨{
    bGrp := bGrp
    hb0 := hb0
    hbL := hbL
    hbrank := hbrank
    hbavg := hbavg
    upd := upd
    hupd_Q := rfl
    hupd_len := hupd_len
    𝒜Next := 𝒜Next
    hNext_sing := hNext_sing
    hNext_grp := hNext_grp
    hNext_assign_sing := hNext_assign_sing
    hNext_assign_grp := hNext_assign_grp
    hupd_get_sing := hupd_get_sing
    hupd_get_grp := hupd_get_grp
    BSing := BSing
    hBSing_def := fun _ _ => rfl
    BGrp := BGrp
    hBGrp_def := fun _ => rfl
    hBTot_eq := hBTot_eq
    hBSing_bd := hBSing_bd
    hBGrp_bd := hBGrp_bd
  }⟩

/-- Virtual group dominance: `cvCoordD η n U.𝒜Next i u ≤ groupD η n (U.plusMode g) u`. -/
private lemma cv_step_dom_grp {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R η : ℝ} (hη0 : 0 < η) (hη_lt1 : η < 1) {K n M : ℕ}
    {v : Fin M → ℝ} {st : GameState K} {S : CVStepData W R η K n M v st}
    {assign : MinAssign X S.reorg.next} {Q : Simplex Y}
    (U : CVUpdateData W R η K n M v st S assign Q)
    (g : Fin (J_param W η)) (i : Fin M) (hi : S.𝒜.assign i = Sum.inr g) (u : ℝ) (hu : 0 ≤ u) :
    cvCoordD η n U.𝒜Next i u ≤ groupD η n (U.plusMode g) u := by
  have hi_next : U.𝒜Next.assign i = Sum.inr g := U.hNext_assign_grp hi
  unfold cvCoordD; rw [hi_next]; dsimp only
  unfold groupD
  rcases eq_or_lt_of_le hu with rfl | hup
  · simp
  · have hnot : ¬ (u ≤ 0) := not_le_of_gt hup
    simp only [hnot, ↓reduceIte]
    apply mul_le_mul_of_nonneg_left _ hup.le
    unfold CVAssign.groupMode CVUpdateData.plusMode
    rw [U.hupd_get_grp g]
    dsimp only [Record.score, Record.rate]
    change groupF η (if η ^ 2 ≤ U.rNew g then GroupMode.rank (U.yNew g) (U.rNew g) else GroupMode.avg (U.yNew g)) _ ≤
      groupF η (if η ^ 2 ≤ (st.recs[S.𝒜.groupCloud g]).rate then GroupMode.rank (U.yNew g) (U.rNew g) else GroupMode.avg (U.yNew g)) _
    by_cases h1 : η ^ 2 ≤ U.rNew g
    · by_cases h2 : η ^ 2 ≤ (st.recs[S.𝒜.groupCloud g]).rate
      · simp only [h1, h2, ↓reduceIte]; exact le_rfl
      · have hb0' : U.bGrp g = 0 := U.hbavg g (fun hr => h2 hr.1)
        have hr_eq : U.rNew g = (st.recs[S.𝒜.groupCloud g]).rate := by
          unfold CVUpdateData.rNew; rw [hb0', mul_zero, sub_zero]
        rw [hr_eq] at h1; exact absurd h1 h2
    · by_cases h2 : η ^ 2 ≤ (st.recs[S.𝒜.groupCloud g]).rate
      · simp only [h1, h2, ↓reduceIte]; dsimp only [groupF]
        have hlt : U.rNew g < η ^ 2 := lt_of_not_ge h1
        linarith [avg_le_psi_of_small_rate hη0 hη_lt1 hlt (s := -Real.log u / (n : ℝ))]
      · simp only [h1, h2, ↓reduceIte]; exact le_rfl

/-- Per-coordinate step bound for **CV §5 Eq. (3)**. -/
private lemma cv_step_coord_eq3 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K n M : ℕ} (hn_big : CVLargeN W R η n)
    {v : Fin M → ℝ} {st : GameState K} {S : CVStepData W R η K n M v st}
    {assign : MinAssign X S.reorg.next} {Q : Simplex Y}
    (U : CVUpdateData W R η K n M v st S assign Q)
    (l : Fin M → ℝ) (vOpt : Simplex (Fin M)) (i : Fin M) :
    (vOpt i * (v i + (1 / (n : ℝ)) * l i) + cvCoordD η n U.𝒜Next i (vOpt i)) -
    (S.pOpt i * v i + cvCoordD η n S.𝒜 i (S.pOpt i)) ≤
      (vOpt i - S.pOpt i) * (v i + cvCoordD_deriv η n S.𝒜 i (S.pOpt i)) +
      (1 / (n : ℝ)) * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i +
      vOpt i * (2 * W.L * η * (1 / (n : ℝ)) + (W.L ^ 2 / η ^ 4) * (1 / (n : ℝ)) ^ 2) +
      |vOpt i - S.pOpt i| * ((W.L / η ^ 4) * (1 / (n : ℝ)) ^ 2) := by
  have hη_lt1 : η < 1 := by linarith
  have hn : 0 < n := hn_big.1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let h : ℝ := 1 / (n : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr hnR
  have hn_slope : 4 / η ^ 4 ≤ (n : ℝ) := hn_big.four_div_le hη0 hη1
  have hn_curv : 2 / η ^ 4 ≤ (n : ℝ) := hn_big.two_div_le hη0 hη1
  cases ha : S.𝒜.assign i with
  | inl j =>
    have hi_sing : i ∈ S.𝒜.singSet := (S.𝒜.mem_singSet_iff i).mpr ⟨j, ha⟩
    let k := S.singList.idxOf i
    have hk : k < S.singList.length := S.idxOf_lt_length hi_sing
    have hget_i : S.singList[k]'hk = i := List.getElem_idxOf hk
    have hrec_eq : S.singRec k hk = j := by
      have hs := S.hsingRec_spec k hk; rw [hget_i, ha] at hs; exact Sum.inl.inj hs.symm
    have hsc_eq : (st.recs[S.singRec k hk]).score = (st.recs[j]).score :=
      congrArg (fun idx => (st.recs[idx]).score) hrec_eq
    have ha_next : U.𝒜Next.assign i = Sum.inl ((S.singIdx k hk).cast U.hupd_len.symm) :=
      U.hNext_assign_sing hi_sing
    have hB_i : U.BCoord i = U.BSing k hk := by
      unfold CVUpdateData.BCoord; simp only [hi_sing, ↓reduceDIte]; rfl
    have hd_i : U.dBreg vOpt i = 0 := by unfold CVUpdateData.dBreg; rw [ha]
    have hDn : cvCoordD η n U.𝒜Next i (vOpt i) =
        vOpt i * (-((st.recs[j]).score + h * U.BSing k hk) - 6 * η) := by
      unfold cvCoordD; rw [ha_next]; dsimp only
      rw [U.hupd_get_sing k hk, U.hBSing_def k hk]
      change (if vOpt i ≤ 0 then 0 else vOpt i) *
          (-((st.recs[S.singRec k hk]).score + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput (S.singIdx k hk)) y)) - 6 * η) = _
      rw [hsc_eq]
      rcases eq_or_lt_of_le (vOpt.nonneg i) with h0 | hp
      · rw [← h0]; simp
      · simp [not_le_of_gt hp]
    have hDo : cvCoordD η n S.𝒜 i (S.pOpt i) = S.pOpt i * (-(st.recs[j]).score - 6 * η) := by
      unfold cvCoordD; rw [ha]; dsimp only
      rcases eq_or_lt_of_le (S.pOpt.nonneg i) with h0 | hp
      · rw [← h0]; simp
      · simp [not_le_of_gt hp]
    have hD' : cvCoordD_deriv η n S.𝒜 i (S.pOpt i) = -(st.recs[j]).score - 6 * η := by
      unfold cvCoordD_deriv; rw [ha]
    rw [hDn, hDo, hD', hB_i, hd_i]
    have hpos_err : 0 ≤ vOpt i * (2 * W.L * η * h + (W.L ^ 2 / η ^ 4) * h ^ 2) +
        |vOpt i - S.pOpt i| * ((W.L / η ^ 4) * h ^ 2) := by
      have hvnn := vOpt.nonneg i; have hL := W.L_nonneg; positivity
    change (vOpt i * (v i + h * l i) + _) - _ ≤ _ + h * vOpt i * (l i - U.BSing k hk) - 0 + _ + _
    linarith
  | inr g =>
    have hi_nsing : i ∉ S.𝒜.singSet := by
      rw [S.𝒜.mem_singSet_iff]; push Not; intro j hj; rw [ha] at hj; cases hj
    have hB_i : U.BCoord i = U.BGrp g := by unfold CVUpdateData.BCoord; simp only [hi_nsing, ↓reduceDIte, ha]
    have hpi_pos : 0 < S.pOpt i := cv_opt_group_pos hη0 hη1 hn hn_curv v S.𝒜 S.hpOpt_max ha
    have hnot_p : ¬ (S.pOpt i ≤ 0) := not_le_of_gt hpi_pos
    have hdom := cv_step_dom_grp hη0 hη_lt1 U g i ha (vOpt i) (vOpt.nonneg i)
    have hd_i : U.dBreg vOpt i = groupD η n (U.plusMode g) (S.pOpt i) +
        groupD_deriv η n (U.plusMode g) (S.pOpt i) * (vOpt i - S.pOpt i) -
        groupD η n (U.plusMode g) (vOpt i) := by unfold CVUpdateData.dBreg; rw [ha]
    have hDo : cvCoordD η n S.𝒜 i (S.pOpt i) = groupD η n (S.𝒜.groupMode η g) (S.pOpt i) := by
      unfold cvCoordD; rw [ha]
    have hD' : cvCoordD_deriv η n S.𝒜 i (S.pOpt i) = groupD_deriv η n (S.𝒜.groupMode η g) (S.pOpt i) := by
      unfold cvCoordD_deriv; rw [ha]
    let s_i : ℝ := -Real.log (S.pOpt i) / (n : ℝ)
    have hsplit : groupD η n (U.plusMode g) (vOpt i) - groupD η n (S.𝒜.groupMode η g) (S.pOpt i) =
        (vOpt i - S.pOpt i) * groupD_deriv η n (S.𝒜.groupMode η g) (S.pOpt i) +
        vOpt i * (groupF η (U.plusMode g) s_i - groupF η (S.𝒜.groupMode η g) s_i) -
        (vOpt i - S.pOpt i) * (groupFDeriv η (U.plusMode g) s_i - groupFDeriv η (S.𝒜.groupMode η g) s_i) * h -
        U.dBreg vOpt i := by
      rw [hd_i]
      have hDp : groupD η n (S.𝒜.groupMode η g) (S.pOpt i) =
          S.pOpt i * groupF η (S.𝒜.groupMode η g) s_i := by
        unfold groupD; simp only [hnot_p, ↓reduceIte]; rfl
      have hDp_plus : groupD η n (U.plusMode g) (S.pOpt i) =
          S.pOpt i * groupF η (U.plusMode g) s_i := by
        unfold groupD; simp only [hnot_p, ↓reduceIte]; rfl
      have hD'p : groupD_deriv η n (S.𝒜.groupMode η g) (S.pOpt i) =
          groupF η (S.𝒜.groupMode η g) s_i - groupFDeriv η (S.𝒜.groupMode η g) s_i * h := by
        unfold groupD_deriv; dsimp [s_i, h]; ring
      have hD'p_plus : groupD_deriv η n (U.plusMode g) (S.pOpt i) =
          groupF η (U.plusMode g) s_i - groupFDeriv η (U.plusMode g) s_i * h := by
        unfold groupD_deriv; dsimp [s_i, h]; ring
      rw [hDp, hDp_plus, hD'p, hD'p_plus]; ring
    have hf_step : groupF η (U.plusMode g) s_i - groupF η (S.𝒜.groupMode η g) s_i ≤
        -h * U.BGrp g + 2 * W.L * η * h + (W.L ^ 2 / η ^ 4) * h ^ 2 := by
      by_cases hrg : η ^ 2 ≤ (st.recs[S.𝒜.groupCloud g]).rate
      · have hne_g : (S.𝒜.groupSet g).Nonempty := ⟨i, (S.𝒜.mem_groupSet_iff g i).mpr ha⟩
        have hrank_g : S.isRankG g := ⟨hrg, hne_g⟩
        have hmode_o : S.𝒜.groupMode η g = GroupMode.rank (st.recs[S.𝒜.groupCloud g]).score (st.recs[S.𝒜.groupCloud g]).rate := by
          unfold CVAssign.groupMode; dsimp only; simp only [hrg, ↓reduceIte]
        have hmode_p : U.plusMode g = GroupMode.rank (U.yNew g) (U.rNew g) := by
          unfold CVUpdateData.plusMode; simp only [hrg, ↓reduceIte]
        rw [hmode_o, hmode_p]; dsimp only [groupF]
        unfold CVUpdateData.yNew CVUpdateData.rNew
        have hB_eq : U.BGrp g = f_price W (assign.cloudDist (S.grpIdx g)) Q (S.qG g) := by
          rw [U.hBGrp_def g]; simp only [hrank_g, ↓reduceIte]
        obtain ⟨hqb, hdual⟩ := U.hbrank g hrank_g
        have hF_eq : F_gain W (assign.cloudDist (S.grpIdx g)) Q (U.bGrp g) = U.BGrp g + S.qG g * U.bGrp g := by
          linarith
        have harg_eq : s_i - ((st.recs[S.𝒜.groupCloud g]).rate - (1 / (n : ℝ)) * U.bGrp g) =
            (s_i - (st.recs[S.𝒜.groupCloud g]).rate) + h * U.bGrp g := by dsimp [h]; ring
        rw [harg_eq, hF_eq]
        have hpsi_bd := psi_add_le hη0 hη_lt1 (mul_nonneg hh_pos.le (U.hb0 g))
          (t := s_i - (st.recs[S.𝒜.groupCloud g]).rate)
        have hsp := cv_slope_spread hη0 hη1 hn hn_slope v S.𝒜 S.hspan_le S.hpOpt_max hne_g hrg
        have hqi_le : q_deriv η (s_i - (st.recs[S.𝒜.groupCloud g]).rate) ≤ (1 + 2 * η) * S.qG g := by
          have h1 := (hsp.2.2.1 i ((S.𝒜.mem_groupSet_iff g i).mpr ha)).2
          have hq_eq : S.qG g = (S.𝒜.groupSet g).inf' hne_g (fun j =>
              q_deriv η (-Real.log (S.pOpt j) / (n : ℝ) - (st.recs[S.𝒜.groupCloud g]).rate)) := by
            unfold CVStepData.qG; simp only [hrank_g, ↓reduceDIte]
          rw [← hq_eq] at h1
          have hexp := exp_le_one_add_two hη0.le (by linarith)
          have hq_nn : 0 ≤ S.qG g := le_trans zero_le_one (S.qG_ge_one hη0 hη1 hn hn_slope g)
          exact h1.trans (mul_le_mul_of_nonneg_right hexp hq_nn)
        have hrc := RateChecks.Records.rate_change (U.hb0 g) hqb hqi_le (by linarith : 0 ≤ 2 * η)
        have hrc_h := mul_le_mul_of_nonneg_left hrc hh_pos.le
        have hhb_sq : (1 / η ^ 4) * (h * U.bGrp g) ^ 2 ≤ (W.L ^ 2 / η ^ 4) * h ^ 2 := by
          have hb_sq : (U.bGrp g) ^ 2 ≤ W.L ^ 2 := by
            rw [sq, sq]; exact mul_le_mul (U.hbL g) (U.hbL g) (U.hb0 g) W.L_nonneg
          have hEq1 : (1 / η ^ 4) * (h * U.bGrp g) ^ 2 = ((U.bGrp g) ^ 2) * (h ^ 2 / η ^ 4) := by ring
          have hEq2 : (W.L ^ 2 / η ^ 4) * h ^ 2 = (W.L ^ 2) * (h ^ 2 / η ^ 4) := by ring
          rw [hEq1, hEq2]
          exact mul_le_mul_of_nonneg_right hb_sq (by positivity)
        change psi η (s_i - (st.recs[S.𝒜.groupCloud g]).rate + h * U.bGrp g) -
              ((st.recs[S.𝒜.groupCloud g]).score + h * (U.BGrp g + S.qG g * U.bGrp g)) -
            (psi η (s_i - (st.recs[S.𝒜.groupCloud g]).rate) - (st.recs[S.𝒜.groupCloud g]).score) ≤ _
        linarith [hpsi_bd, hrc_h, hhb_sq]
      · have hnot_r : ¬ S.isRankG g := fun hr => hrg hr.1
        have hmode_o : S.𝒜.groupMode η g = GroupMode.avg (st.recs[S.𝒜.groupCloud g]).score := by
          unfold CVAssign.groupMode; dsimp only; simp only [hrg, ↓reduceIte]
        have hmode_p : U.plusMode g = GroupMode.avg (U.yNew g) := by
          unfold CVUpdateData.plusMode; simp only [hrg, ↓reduceIte]
        rw [hmode_o, hmode_p]; dsimp only [groupF]; unfold CVUpdateData.yNew
        have hb_z : U.bGrp g = 0 := U.hbavg g hnot_r
        have hB_eq : U.BGrp g = f_inf W (assign.cloudDist (S.grpIdx g)) Q := by
          rw [U.hBGrp_def g]; simp only [hnot_r, ↓reduceIte]
        rw [hb_z, F_gain_zero W hpos, ← hB_eq]
        have hnn : 0 ≤ 2 * W.L * η * h + (W.L ^ 2 / η ^ 4) * h ^ 2 := by
          have hL := W.L_nonneg; positivity
        change 1 / η * s_i - 3 * η - ((st.recs[S.𝒜.groupCloud g]).score + h * U.BGrp g) -
            (1 / η * s_i - 3 * η - (st.recs[S.𝒜.groupCloud g]).score) ≤ _
        linarith
    have hfd_step : |groupFDeriv η (U.plusMode g) s_i - groupFDeriv η (S.𝒜.groupMode η g) s_i| ≤
        (W.L / η ^ 4) * h := by
      by_cases hrg : η ^ 2 ≤ (st.recs[S.𝒜.groupCloud g]).rate
      · have hmode_o : S.𝒜.groupMode η g = GroupMode.rank (st.recs[S.𝒜.groupCloud g]).score (st.recs[S.𝒜.groupCloud g]).rate := by
          unfold CVAssign.groupMode; dsimp only; simp only [hrg, ↓reduceIte]
        have hmode_p : U.plusMode g = GroupMode.rank (U.yNew g) (U.rNew g) := by
          unfold CVUpdateData.plusMode; simp only [hrg, ↓reduceIte]
        rw [hmode_o, hmode_p]; dsimp only [groupFDeriv]; unfold CVUpdateData.rNew
        have hlip := q_deriv_lipschitz hη0 hη_lt1
          (s_i - ((st.recs[S.𝒜.groupCloud g]).rate - (1 / (n : ℝ)) * U.bGrp g))
          (s_i - (st.recs[S.𝒜.groupCloud g]).rate)
        have hsub : (s_i - ((st.recs[S.𝒜.groupCloud g]).rate - (1 / (n : ℝ)) * U.bGrp g)) -
            (s_i - (st.recs[S.𝒜.groupCloud g]).rate) = h * U.bGrp g := by dsimp [h]; ring
        have hconst : (1 / η) ^ 2 / η ^ 2 = 1 / η ^ 4 := by field_simp [hη0.ne']
        rw [hsub, hconst, abs_of_nonneg (mul_nonneg hh_pos.le (U.hb0 g))] at hlip
        have hmul : (1 / η ^ 4) * (h * U.bGrp g) ≤ (W.L / η ^ 4) * h := by
          have h1 : (1 / η ^ 4) * (h * U.bGrp g) = (U.bGrp g) * (h / η ^ 4) := by ring
          have h2 : (W.L / η ^ 4) * h = W.L * (h / η ^ 4) := by ring
          rw [h1, h2]; exact mul_le_mul_of_nonneg_right (U.hbL g) (by positivity)
        exact hlip.trans hmul
      · have hmode_o : S.𝒜.groupMode η g = GroupMode.avg (st.recs[S.𝒜.groupCloud g]).score := by
          unfold CVAssign.groupMode; dsimp only; simp only [hrg, ↓reduceIte]
        have hmode_p : U.plusMode g = GroupMode.avg (U.yNew g) := by
          unfold CVUpdateData.plusMode; simp only [hrg, ↓reduceIte]
        rw [hmode_o, hmode_p]; simp only [groupFDeriv, sub_self, abs_zero]
        have hL := W.L_nonneg; positivity
    have hderiv_err :
        -(vOpt i - S.pOpt i) * (groupFDeriv η (U.plusMode g) s_i - groupFDeriv η (S.𝒜.groupMode η g) s_i) * h ≤
          |vOpt i - S.pOpt i| * ((W.L / η ^ 4) * h ^ 2) := by
      have h1 : -(vOpt i - S.pOpt i) * (groupFDeriv η (U.plusMode g) s_i - groupFDeriv η (S.𝒜.groupMode η g) s_i) ≤
          |vOpt i - S.pOpt i| * |groupFDeriv η (U.plusMode g) s_i - groupFDeriv η (S.𝒜.groupMode η g) s_i| := by
        calc -(vOpt i - S.pOpt i) * (groupFDeriv η (U.plusMode g) s_i - groupFDeriv η (S.𝒜.groupMode η g) s_i)
            ≤ |-(vOpt i - S.pOpt i) * (groupFDeriv η (U.plusMode g) s_i - groupFDeriv η (S.𝒜.groupMode η g) s_i)| :=
              le_abs_self _
          _ = |vOpt i - S.pOpt i| * |groupFDeriv η (U.plusMode g) s_i - groupFDeriv η (S.𝒜.groupMode η g) s_i| := by
              rw [abs_mul, abs_neg]
      have h2 := mul_le_mul_of_nonneg_left hfd_step (abs_nonneg (vOpt i - S.pOpt i))
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hh_pos.le
      have hEq : |vOpt i - S.pOpt i| * ((W.L / η ^ 4) * h) * h =
          |vOpt i - S.pOpt i| * ((W.L / η ^ 4) * h ^ 2) := by ring
      linarith
    have hv_mul_f := mul_le_mul_of_nonneg_left hf_step (vOpt.nonneg i)
    rw [hDo, hD', hB_i]
    change (vOpt i * (v i + h * l i) + _) - _ ≤ _ + h * vOpt i * (l i - U.BGrp g) - U.dBreg vOpt i + _ + _
    linarith

/-- Per-group Bregman bound **CV §5 Eq. (4)**. -/
private lemma cv_step_group_eq4 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K n M : ℕ} (hn_big : CVLargeN W R η n)
    {v : Fin M → ℝ} {st : GameState K} {S : CVStepData W R η K n M v st}
    {assign : MinAssign X S.reorg.next} {Q : Simplex Y}
    (U : CVUpdateData W R η K n M v st S assign Q)
    {l : Fin M → ℝ} (hl : ∀ i, -W.L ≤ l i ∧ l i ≤ 0) (vOpt : Simplex (Fin M))
    (g : Fin (J_param W η)) :
    ∑ i ∈ S.𝒜.groupSet g, ((1 / (n : ℝ)) * vOpt i * l i - U.dBreg vOpt i) ≤
      (1 / (n : ℝ)) * (∑ i ∈ S.𝒜.groupSet g, vOpt i) * S.AG l g := by
  have hη_lt1 : η < 1 := by linarith
  have hn : 0 < n := hn_big.1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let h : ℝ := 1 / (n : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr hnR
  have hn_slope : 4 / η ^ 4 ≤ (n : ℝ) := hn_big.four_div_le hη0 hη1
  have hn_curv : 2 / η ^ 4 ≤ (n : ℝ) := hn_big.two_div_le hη0 hη1
  by_cases hne_g : (S.𝒜.groupSet g).Nonempty
  · have hlam_pos : 0 < S.lamG g := S.lamG_pos hη0 hη1 hn hn_curv hne_g
    have hqhat_pos : 0 < S.qHatG g := S.qHatG_pos hη0 hη1 hn hn_slope g
    have hAG_eq : S.AG l g = S.qHatG g * Real.log
        (∑ i ∈ S.𝒜.groupSet g, (S.pOpt i / S.lamG g) * Real.exp (l i / S.qHatG g)) := by
      unfold CVStepData.AG; simp only [hne_g, ↓reduceIte]
    have hsum_exp_pos : 0 < ∑ i ∈ S.𝒜.groupSet g, (S.pOpt i / S.lamG g) * Real.exp (l i / S.qHatG g) := by
      obtain ⟨i0, hi0⟩ := hne_g
      have hpi0 := cv_opt_group_pos hη0 hη1 hn hn_curv v S.𝒜 S.hpOpt_max ((S.𝒜.mem_groupSet_iff g i0).mp hi0)
      exact lt_of_lt_of_le (mul_pos (div_pos hpi0 hlam_pos) (Real.exp_pos _))
        (Finset.single_le_sum (fun i _ => mul_nonneg (div_nonneg (S.pOpt.nonneg i) hlam_pos.le)
          (Real.exp_pos _).le) hi0)
    have hAG_bd := S.AG_bounds hη0 hη1 hn hn_slope hn_curv hl g
    have hper_i : ∀ i ∈ S.𝒜.groupSet g,
        h * vOpt i * (l i - S.AG l g) - U.dBreg vOpt i ≤
          h * S.qHatG g * S.pOpt i * (Real.exp ((l i - S.AG l g) / S.qHatG g) - 1) := by
      intro i hi
      have hai : S.𝒜.assign i = Sum.inr g := (S.𝒜.mem_groupSet_iff g i).mp hi
      have hpi_pos : 0 < S.pOpt i := cv_opt_group_pos hη0 hη1 hn hn_curv v S.𝒜 S.hpOpt_max hai
      have hd_i : U.dBreg vOpt i = groupD η n (U.plusMode g) (S.pOpt i) +
          groupD_deriv η n (U.plusMode g) (S.pOpt i) * (vOpt i - S.pOpt i) -
          groupD η n (U.plusMode g) (vOpt i) := by unfold CVUpdateData.dBreg; rw [hai]
      rw [hd_i]
      by_cases hrg : η ^ 2 ≤ (st.recs[S.𝒜.groupCloud g]).rate
      · have hrank_g : S.isRankG g := ⟨hrg, hne_g⟩
        have hmode_p : U.plusMode g = GroupMode.rank (U.yNew g) (U.rNew g) := by
          unfold CVUpdateData.plusMode; simp only [hrg, ↓reduceIte]
        have hqhat_eq : S.qHatG g = S.qG g - η := by unfold CVStepData.qHatG; simp only [hrank_g, ↓reduceIte]
        rw [hmode_p]
        have hd_abs : |l i - S.AG l g| ≤ W.L := by
          rw [abs_le]; constructor <;> linarith [(hl i).1, (hl i).2, hAG_bd.1, hAG_bd.2]
        refine groupD_bregman_scalar_rank hη0 hη_lt1 hn hn_curv (U.yNew g) (U.rNew g)
          hpi_pos (S.pOpt.le_one i) hqhat_pos hd_abs ?_ (vOpt.nonneg i) (vOpt.le_one i)
        intro u hpu hu1 hlog_u
        have hu_pos : 0 < u := lt_of_lt_of_le hpi_pos hpu
        have hr_le : U.rNew g ≤ (st.recs[S.𝒜.groupCloud g]).rate := by
          unfold CVUpdateData.rNew; linarith [mul_nonneg hh_pos.le (U.hb0 g)]
        have harg_ge : (-Real.log (S.pOpt i) / (n : ℝ) - (st.recs[S.𝒜.groupCloud g]).rate) -
            2 * W.L / (n : ℝ) ≤ -Real.log u / (n : ℝ) - U.rNew g := by
          have hdiv : Real.log (u / S.pOpt i) / (n : ℝ) ≤ 2 * W.L / (n : ℝ) :=
            div_le_div_of_nonneg_right hlog_u hnR.le
          rw [Real.log_div hu_pos.ne' hpi_pos.ne'] at hdiv
          have hEq : (Real.log u - Real.log (S.pOpt i)) / (n : ℝ) =
              (-Real.log (S.pOpt i) / (n : ℝ)) - (-Real.log u / (n : ℝ)) := by ring
          linarith
        have hq_mono := q_deriv_mono hη0 hη_lt1 harg_ge
        have hq_lip := q_deriv_lipschitz hη0 hη_lt1
          (-Real.log (S.pOpt i) / (n : ℝ) - (st.recs[S.𝒜.groupCloud g]).rate)
          ((-Real.log (S.pOpt i) / (n : ℝ) - (st.recs[S.𝒜.groupCloud g]).rate) - 2 * W.L / (n : ℝ))
        have hsub : (-Real.log (S.pOpt i) / (n : ℝ) - (st.recs[S.𝒜.groupCloud g]).rate) -
            ((-Real.log (S.pOpt i) / (n : ℝ) - (st.recs[S.𝒜.groupCloud g]).rate) - 2 * W.L / (n : ℝ)) =
            2 * W.L / (n : ℝ) := by ring
        have hconst : (1 / η) ^ 2 / η ^ 2 = 1 / η ^ 4 := by field_simp [hη0.ne']
        rw [hsub, hconst, abs_of_nonneg (div_nonneg (by linarith [W.L_nonneg]) hnR.le)] at hq_lip
        have hq_diff : q_deriv η (-Real.log (S.pOpt i) / (n : ℝ) - (st.recs[S.𝒜.groupCloud g]).rate) -
            q_deriv η (-Real.log u / (n : ℝ) - U.rNew g) ≤ (2 * W.L) / (η ^ 4 * (n : ℝ)) := by
          have h1 := (le_abs_self _).trans hq_lip
          have h2 : 1 / η ^ 4 * (2 * W.L / (n : ℝ)) = (2 * W.L) / (η ^ 4 * (n : ℝ)) := by ring
          linarith
        have hqg_le : S.qG g ≤ q_deriv η (-Real.log (S.pOpt i) / (n : ℝ) - (st.recs[S.𝒜.groupCloud g]).rate) := by
          unfold CVStepData.qG; simp only [hrank_g, ↓reduceDIte]
          exact Finset.inf'_le (fun j => q_deriv η (-Real.log (S.pOpt j) / (n : ℝ) - (st.recs[S.𝒜.groupCloud g]).rate)) hi
        have hcomb : (2 * W.L) / (η ^ 4 * (n : ℝ)) + 1 / (η ^ 4 * (n : ℝ)) =
            (2 * W.L + 1) / (η ^ 4 * (n : ℝ)) := by ring
        rw [hqhat_eq]
        linarith [hn_big.2.2.2.2.1]
      · have hnot_r : ¬ S.isRankG g := fun hr => hrg hr.1
        have hmode_p : U.plusMode g = GroupMode.avg (U.yNew g) := by
          unfold CVUpdateData.plusMode; simp only [hrg, ↓reduceIte]
        have hqhat_eq : S.qHatG g = 1 / η := by unfold CVStepData.qHatG; simp only [hnot_r, ↓reduceIte]
        rw [hmode_p, hqhat_eq]
        exact groupD_bregman_scalar_avg hη0 hn (U.yNew g) hpi_pos (vOpt.nonneg i)
    have hsum_i := Finset.sum_le_sum hper_i
    have hRHS_zero : ∑ i ∈ S.𝒜.groupSet g,
        h * S.qHatG g * S.pOpt i * (Real.exp ((l i - S.AG l g) / S.qHatG g) - 1) = 0 := by
      have hexp_A : Real.exp (S.AG l g / S.qHatG g) =
          ∑ i ∈ S.𝒜.groupSet g, (S.pOpt i / S.lamG g) * Real.exp (l i / S.qHatG g) := by
        rw [hAG_eq, mul_div_cancel_left₀ _ hqhat_pos.ne', Real.exp_log hsum_exp_pos]
      have hsum_exp_eq : ∑ i ∈ S.𝒜.groupSet g, S.pOpt i * Real.exp ((l i - S.AG l g) / S.qHatG g) = S.lamG g := by
        have hterm : ∀ i ∈ S.𝒜.groupSet g,
            S.pOpt i * Real.exp ((l i - S.AG l g) / S.qHatG g) =
              (S.lamG g / Real.exp (S.AG l g / S.qHatG g)) * ((S.pOpt i / S.lamG g) * Real.exp (l i / S.qHatG g)) := by
          intro i _
          rw [sub_div, Real.exp_sub]
          field_simp [hlam_pos.ne', (Real.exp_pos _).ne']
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hexp_A,
          div_mul_cancel₀ _ (Real.exp_pos _).ne']
      have hfac : ∀ i ∈ S.𝒜.groupSet g,
          h * S.qHatG g * S.pOpt i * (Real.exp ((l i - S.AG l g) / S.qHatG g) - 1) =
          (h * S.qHatG g) * (S.pOpt i * Real.exp ((l i - S.AG l g) / S.qHatG g) - S.pOpt i) := by
        intro i _; ring
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_exp_eq]
      change (h * S.qHatG g) * (S.lamG g - S.lamG g) = 0; ring
    rw [hRHS_zero] at hsum_i
    have hL_eq : ∑ i ∈ S.𝒜.groupSet g, (h * vOpt i * (l i - S.AG l g) - U.dBreg vOpt i) =
        (∑ i ∈ S.𝒜.groupSet g, (h * vOpt i * l i - U.dBreg vOpt i)) -
        h * (∑ i ∈ S.𝒜.groupSet g, vOpt i) * S.AG l g := by
      have hterm : ∀ i ∈ S.𝒜.groupSet g,
          h * vOpt i * (l i - S.AG l g) - U.dBreg vOpt i =
            (h * vOpt i * l i - U.dBreg vOpt i) - vOpt i * (h * S.AG l g) := by intro i _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    change ∑ i ∈ S.𝒜.groupSet g, (h * vOpt i * l i - U.dBreg vOpt i) ≤ h * (∑ i ∈ S.𝒜.groupSet g, vOpt i) * S.AG l g
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne_g
    simp [hne_g]

/-- Global **CV §5 Eq. (3)**: sums `cv_step_coord_eq3`, expands quadratics, and applies KKT. -/
private lemma cv_step_eq3 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K n M : ℕ} (hn_big : CVLargeN W R η n)
    {v : Fin M → ℝ} {st : GameState K} {S : CVStepData W R η K n M v st}
    {assign : MinAssign X S.reorg.next} {Q : Simplex Y}
    (U : CVUpdateData W R η K n M v st S assign Q)
    (l : Fin M → ℝ) (vOpt : Simplex (Fin M)) :
    cvObj η n (fun i => v i + (1 / (n : ℝ)) * l i) U.𝒜Next vOpt - cvObj η n v S.𝒜 S.pOpt ≤
      (∑ i : Fin M, ((1 / (n : ℝ)) * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i)) -
      mu_param η * (∑ g : Fin (J_param W η), ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) ^ 2) -
      mu_param η * (∑ i : Fin M, (vOpt i - S.pOpt i) ^ 2) +
      2 * W.L * η * (1 / (n : ℝ)) + ((W.L ^ 2 + 2 * W.L) / η ^ 4) * (1 / (n : ℝ)) ^ 2 := by
  have hn : 0 < n := hn_big.1
  let h : ℝ := 1 / (n : ℝ)
  let J : ℕ := J_param W η
  let μ : ℝ := mu_param η
  have hn_curv : 2 / η ^ 4 ≤ (n : ℝ) := hn_big.two_div_le hη0 hη1
  have hsum_c :
      (∑ i : Fin M, (vOpt i * (v i + h * l i) + cvCoordD η n U.𝒜Next i (vOpt i))) -
      (∑ i : Fin M, (S.pOpt i * v i + cvCoordD η n S.𝒜 i (S.pOpt i))) ≤
        (∑ i : Fin M, (vOpt i - S.pOpt i) * (v i + cvCoordD_deriv η n S.𝒜 i (S.pOpt i))) +
        (∑ i : Fin M, (h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i)) +
        (∑ i : Fin M, vOpt i * (2 * W.L * η * h + (W.L ^ 2 / η ^ 4) * h ^ 2)) +
        (∑ i : Fin M, |vOpt i - S.pOpt i| * ((W.L / η ^ 4) * h ^ 2)) := by
    have hc := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M)))
      (fun i _ => cv_step_coord_eq3 W hpos hη0 hη1 hn_big U l vOpt i)
    have hL : ∑ i : Fin M, ((vOpt i * (v i + h * l i) + cvCoordD η n U.𝒜Next i (vOpt i)) -
        (S.pOpt i * v i + cvCoordD η n S.𝒜 i (S.pOpt i))) =
        (∑ i : Fin M, (vOpt i * (v i + h * l i) + cvCoordD η n U.𝒜Next i (vOpt i))) -
        (∑ i : Fin M, (S.pOpt i * v i + cvCoordD η n S.𝒜 i (S.pOpt i))) := Finset.sum_sub_distrib _ _
    have hR : ∑ i : Fin M, ((vOpt i - S.pOpt i) * (v i + cvCoordD_deriv η n S.𝒜 i (S.pOpt i)) +
          h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i +
          vOpt i * (2 * W.L * η * h + (W.L ^ 2 / η ^ 4) * h ^ 2) +
          |vOpt i - S.pOpt i| * ((W.L / η ^ 4) * h ^ 2)) =
        (∑ i : Fin M, (vOpt i - S.pOpt i) * (v i + cvCoordD_deriv η n S.𝒜 i (S.pOpt i))) +
        (∑ i : Fin M, (h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i)) +
        (∑ i : Fin M, vOpt i * (2 * W.L * η * h + (W.L ^ 2 / η ^ 4) * h ^ 2)) +
        (∑ i : Fin M, |vOpt i - S.pOpt i| * ((W.L / η ^ 4) * h ^ 2)) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    exact hL ▸ hR ▸ hc
  have hsum_v : ∑ i : Fin M, vOpt i * (2 * W.L * η * h + (W.L ^ 2 / η ^ 4) * h ^ 2) =
      2 * W.L * η * h + (W.L ^ 2 / η ^ 4) * h ^ 2 := by
    rw [← Finset.sum_mul, vOpt.sum_eq_one, one_mul]
  have hsum_abs : ∑ i : Fin M, |vOpt i - S.pOpt i| * ((W.L / η ^ 4) * h ^ 2) ≤
      2 * ((W.L / η ^ 4) * h ^ 2) := by
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by have := W.L_nonneg; positivity)
    calc ∑ i : Fin M, |vOpt i - S.pOpt i|
        ≤ ∑ i : Fin M, (vOpt i + S.pOpt i) := Finset.sum_le_sum (fun i _ => by
            rw [abs_le]; constructor <;> linarith [vOpt.nonneg i, S.pOpt.nonneg i])
      _ = 2 := by rw [Finset.sum_add_distrib, vOpt.sum_eq_one, S.pOpt.sum_eq_one]; norm_num
  have hreg1_eq : (∑ g : Fin J, (∑ i ∈ U.𝒜Next.groupSet g, vOpt i) ^ 2) -
      (∑ g : Fin J, (∑ i ∈ S.𝒜.groupSet g, S.pOpt i) ^ 2) =
      (∑ g : Fin J, 2 * S.lamG g * ∑ i ∈ S.𝒜.groupSet g, (vOpt i - S.pOpt i)) +
      (∑ g : Fin J, ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) ^ 2) := by
    simp_rw [U.hNext_grp]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro g _
    rw [Finset.sum_sub_distrib]; unfold CVStepData.lamG; ring
  have hreg2_eq : (∑ i : Fin M, (vOpt i) ^ 2) - (∑ i : Fin M, (S.pOpt i) ^ 2) =
      (∑ i : Fin M, 2 * S.pOpt i * (vOpt i - S.pOpt i)) + ∑ i : Fin M, (vOpt i - S.pOpt i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have hkkt := cv_opt_kkt hη0 hη1 hn hn_curv v S.𝒜 S.hpOpt_max vOpt
  have hkkt_expand : ∑ i : Fin M, (vOpt i - S.pOpt i) * cvGrad η n v S.𝒜 S.pOpt i =
      (∑ i : Fin M, (vOpt i - S.pOpt i) * (v i + cvCoordD_deriv η n S.𝒜 i (S.pOpt i))) -
      μ * (∑ g : Fin J, 2 * S.lamG g * ∑ i ∈ S.𝒜.groupSet g, (vOpt i - S.pOpt i)) -
      μ * (∑ i : Fin M, 2 * S.pOpt i * (vOpt i - S.pOpt i)) := by
    have hgrp_rw : μ * (∑ g : Fin J, 2 * S.lamG g * ∑ i ∈ S.𝒜.groupSet g, (vOpt i - S.pOpt i)) =
        ∑ i : Fin M, (vOpt i - S.pOpt i) *
          (match S.𝒜.assign i with | .inl _ => 0 | .inr g => 2 * μ * S.lamG g) := by
      rw [S.𝒜.sum_univ_eq_sing_add_groups]
      have hs0 : ∑ i ∈ S.𝒜.singSet, (vOpt i - S.pOpt i) *
          (match S.𝒜.assign i with | .inl _ => 0 | .inr g => 2 * μ * S.lamG g) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        obtain ⟨j, hj⟩ := (S.𝒜.mem_singSet_iff i).mp hi; rw [hj]; simp
      rw [hs0, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro g _
      have hin : ∑ i ∈ S.𝒜.groupSet g, (vOpt i - S.pOpt i) *
          (match S.𝒜.assign i with | .inl _ => 0 | .inr g' => 2 * μ * S.lamG g') =
          (∑ i ∈ S.𝒜.groupSet g, (vOpt i - S.pOpt i)) * (2 * μ * S.lamG g) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i hi
        rw [(S.𝒜.mem_groupSet_iff g i).mp hi]
      rw [hin]; ring
    have hlin2 : μ * (∑ i : Fin M, 2 * S.pOpt i * (vOpt i - S.pOpt i)) =
        ∑ i : Fin M, (vOpt i - S.pOpt i) * (2 * μ * S.pOpt i) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hgrp_rw, hlin2]
    unfold cvGrad CVStepData.lamG
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    dsimp only [μ]
    congr 2
    apply Finset.sum_congr rfl; intro i _
    cases S.𝒜.assign i <;> rfl
  have hquad_err : (W.L ^ 2 / η ^ 4) * h ^ 2 + 2 * ((W.L / η ^ 4) * h ^ 2) =
      ((W.L ^ 2 + 2 * W.L) / η ^ 4) * h ^ 2 := by ring
  unfold cvObj cvObjFun
  change ((∑ i : Fin M, (vOpt i * (v i + h * l i) + cvCoordD η n U.𝒜Next i (vOpt i))) -
      μ * (∑ g : Fin J, (∑ i ∈ U.𝒜Next.groupSet g, vOpt i) ^ 2) - μ * (∑ i : Fin M, (vOpt i) ^ 2)) -
    ((∑ i : Fin M, (S.pOpt i * v i + cvCoordD η n S.𝒜 i (S.pOpt i))) -
      μ * (∑ g : Fin J, (∑ i ∈ S.𝒜.groupSet g, S.pOpt i) ^ 2) - μ * (∑ i : Fin M, (S.pOpt i) ^ 2)) ≤
    (∑ i : Fin M, (h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i)) -
    μ * (∑ g : Fin J, ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) ^ 2) -
    μ * (∑ i : Fin M, (vOpt i - S.pOpt i) ^ 2) +
    2 * W.L * η * h + ((W.L ^ 2 + 2 * W.L) / η ^ 4) * h ^ 2
  have hmu_reg1 := congrArg (fun x => μ * x) hreg1_eq
  have hmu_reg2 := congrArg (fun x => μ * x) hreg2_eq
  rw [mul_sub, mul_add] at hmu_reg1 hmu_reg2
  linarith

/-- Quadratic payment combination of Eq. (3) and Eq. (4) for **CV §5 Eq. (5)**. -/
private lemma cv_step_main_sum {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K n M : ℕ} (hn_big : CVLargeN W R η n)
    {v : Fin M → ℝ} {st : GameState K} {S : CVStepData W R η K n M v st}
    {assign : MinAssign X S.reorg.next} {Q : Simplex Y}
    (U : CVUpdateData W R η K n M v st S assign Q)
    {l : Fin M → ℝ} (hl : ∀ i, -W.L ≤ l i ∧ l i ≤ 0) (vOpt : Simplex (Fin M)) :
    (∑ i : Fin M, ((1 / (n : ℝ)) * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i)) -
    mu_param η * (∑ g : Fin (J_param W η), ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) ^ 2) -
    mu_param η * (∑ i : Fin M, (vOpt i - S.pOpt i) ^ 2) ≤
      (1 / (n : ℝ)) * (S.ATot l - S.BTot assign Q) +
        (K0_param W R η : ℝ) * (((1 / (n : ℝ)) * W.L) ^ 2 / (4 * mu_param η)) := by
  have hn : 0 < n := hn_big.1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let h : ℝ := 1 / (n : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr hnR
  let J : ℕ := J_param W η
  let μ : ℝ := mu_param η
  have hμ : 0 < μ := mu_param_pos hη0
  have hn_slope : 4 / η ^ 4 ≤ (n : ℝ) := hn_big.four_div_le hη0 hη1
  have hn_curv : 2 / η ^ 4 ≤ (n : ℝ) := hn_big.two_div_le hη0 hη1
  change (∑ i : Fin M, (h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i)) -
    μ * (∑ g : Fin J, ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) ^ 2) -
    μ * (∑ i : Fin M, (vOpt i - S.pOpt i) ^ 2) ≤
      h * (S.ATot l - S.BTot assign Q) + (K0_param W R η : ℝ) * ((h * W.L) ^ 2 / (4 * μ))
  rw [S.𝒜.sum_univ_eq_sing_add_groups (fun i => h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i)]
  have hsing_part : ∑ i ∈ S.𝒜.singSet, (h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i) =
      ∑ a : Fin S.singList.length, h * vOpt (S.singList[a]) * (l (S.singList[a]) - U.BSing a.1 a.2) := by
    rw [← S.sum_singList (fun i => h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i)]
    apply Finset.sum_congr rfl; intro a _
    have hmem : S.singList[a] ∈ S.𝒜.singSet := S.mem_singSet_of_get a.2
    have hidx : S.singList.idxOf (S.singList[a]) = a.1 := List.Nodup.idxOf_getElem S.hsing_nodup a.1 a.2
    have hd0 : U.dBreg vOpt (S.singList[a]) = 0 := by
      unfold CVUpdateData.dBreg; obtain ⟨j, hj⟩ := (S.𝒜.mem_singSet_iff _).mp hmem; rw [hj]
    have hB : U.BCoord (S.singList[a]) = U.BSing a.1 a.2 := by
      unfold CVUpdateData.BCoord; simp only [hmem, ↓reduceDIte]
      have hdep : ∀ (k : ℕ) (hk : k < S.singList.length), k = a.1 → U.BSing k hk = U.BSing a.1 a.2 := by
        rintro _ _ rfl; rfl
      exact hdep _ _ hidx
    rw [hd0, sub_zero, hB]
  have hgrp_part : ∑ g : Fin J, ∑ i ∈ S.𝒜.groupSet g, (h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i) ≤
      ∑ g : Fin J, h * (∑ i ∈ S.𝒜.groupSet g, vOpt i) * (S.AG l g - U.BGrp g) := by
    apply Finset.sum_le_sum; intro g _
    have hsplit_g : ∑ i ∈ S.𝒜.groupSet g, (h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i) =
        (∑ i ∈ S.𝒜.groupSet g, (h * vOpt i * l i - U.dBreg vOpt i)) -
        h * (∑ i ∈ S.𝒜.groupSet g, vOpt i) * U.BGrp g := by
      have ht : ∀ i ∈ S.𝒜.groupSet g,
          h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i =
            (h * vOpt i * l i - U.dBreg vOpt i) - vOpt i * (h * U.BGrp g) := by
        intro i hi
        have hai : S.𝒜.assign i = Sum.inr g := (S.𝒜.mem_groupSet_iff g i).mp hi
        have hns : i ∉ S.𝒜.singSet := by
          rw [S.𝒜.mem_singSet_iff]; push Not; intro j hj; rw [hai] at hj; cases hj
        have hBi : U.BCoord i = U.BGrp g := by unfold CVUpdateData.BCoord; simp only [hns, ↓reduceDIte, hai]
        rw [hBi]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [hsplit_g]
    linarith [cv_step_group_eq4 W hη0 hη1 hn_big U hl vOpt g]
  have hsing_A_eq : ∑ i ∈ S.𝒜.singSet, S.pOpt i * l i =
      ∑ a : Fin S.singList.length, S.pOpt (S.singList[a]) * l (S.singList[a]) :=
    (S.sum_singList (fun i => S.pOpt i * l i)).symm
  have hsing_sq_ge : ∑ a : Fin S.singList.length, (vOpt (S.singList[a]) - S.pOpt (S.singList[a])) ^ 2 ≤
      ∑ i : Fin M, (vOpt i - S.pOpt i) ^ 2 := by
    rw [S.sum_singList (fun i => (vOpt i - S.pOpt i) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  have hsing_pay :
      (∑ a : Fin S.singList.length, h * (vOpt (S.singList[a]) - S.pOpt (S.singList[a])) *
          (l (S.singList[a]) - U.BSing a.1 a.2)) -
      μ * ∑ a : Fin S.singList.length, (vOpt (S.singList[a]) - S.pOpt (S.singList[a])) ^ 2 ≤
        (S.singList.length : ℝ) * ((h * W.L) ^ 2 / (4 * μ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ a : Fin S.singList.length,
          (h * (vOpt (S.singList[a]) - S.pOpt (S.singList[a])) * (l (S.singList[a]) - U.BSing a.1 a.2) -
            μ * (vOpt (S.singList[a]) - S.pOpt (S.singList[a])) ^ 2)
        ≤ ∑ _a : Fin S.singList.length, ((h * W.L) ^ 2 / (4 * μ)) := by
          apply Finset.sum_le_sum; intro a _
          have habs : |l (S.singList[a]) - U.BSing a.1 a.2| ≤ W.L := by
            rw [abs_le]; constructor <;>
              linarith [(hl (S.singList[a])).1, (hl (S.singList[a])).2,
                (U.hBSing_bd a.1 a.2).1, (U.hBSing_bd a.1 a.2).2]
          have hgp := RateChecks.Records.group_payment (v := vOpt (S.singList[a]) - S.pOpt (S.singList[a]))
            hμ habs hh_pos.le
          linarith
      _ = (S.singList.length : ℝ) * ((h * W.L) ^ 2 / (4 * μ)) := by simp
  have hgrp_pay :
      (∑ g : Fin J, h * ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) * (S.AG l g - U.BGrp g)) -
      μ * ∑ g : Fin J, ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) ^ 2 ≤
        (J : ℝ) * ((h * W.L) ^ 2 / (4 * μ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ g : Fin J,
          (h * ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) * (S.AG l g - U.BGrp g) -
            μ * ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) ^ 2)
        ≤ ∑ _g : Fin J, ((h * W.L) ^ 2 / (4 * μ)) := by
          apply Finset.sum_le_sum; intro g _
          have hAG_bd := S.AG_bounds hη0 hη1 hn hn_slope hn_curv hl g
          have habs : |S.AG l g - U.BGrp g| ≤ W.L := by
            rw [abs_le]; constructor <;> linarith [hAG_bd.1, hAG_bd.2, (U.hBGrp_bd g).1, (U.hBGrp_bd g).2]
          have hgp := RateChecks.Records.group_payment (v := (∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g)
            hμ habs hh_pos.le
          linarith
      _ = (J : ℝ) * ((h * W.L) ^ 2 / (4 * μ)) := by simp
  have hAB_split :
      h * (S.ATot l - S.BTot assign Q) =
      (∑ a : Fin S.singList.length, h * S.pOpt (S.singList[a]) * (l (S.singList[a]) - U.BSing a.1 a.2)) +
      (∑ g : Fin J, h * S.lamG g * (S.AG l g - U.BGrp g)) := by
    unfold CVStepData.ATot; rw [U.hBTot_eq, hsing_A_eq]
    rw [mul_sub, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ a : Fin S.singList.length, h * (S.pOpt (S.singList[a]) * l (S.singList[a]))) -
        (∑ a : Fin S.singList.length, h * (S.pOpt (S.singList[a]) * U.BSing a.1 a.2)) =
        ∑ a : Fin S.singList.length, h * S.pOpt (S.singList[a]) * (l (S.singList[a]) - U.BSing a.1 a.2) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
    have h2 : (∑ g : Fin J, h * (S.lamG g * S.AG l g)) - (∑ g : Fin J, h * (S.lamG g * U.BGrp g)) =
        ∑ g : Fin J, h * S.lamG g * (S.AG l g - U.BGrp g) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro g _; ring
    linarith
  have hsing_re : ∑ a : Fin S.singList.length, h * vOpt (S.singList[a]) * (l (S.singList[a]) - U.BSing a.1 a.2) =
      (∑ a : Fin S.singList.length, h * S.pOpt (S.singList[a]) * (l (S.singList[a]) - U.BSing a.1 a.2)) +
      (∑ a : Fin S.singList.length, h * (vOpt (S.singList[a]) - S.pOpt (S.singList[a])) * (l (S.singList[a]) - U.BSing a.1 a.2)) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _; ring
  have hgrp_re : ∑ g : Fin J, h * (∑ i ∈ S.𝒜.groupSet g, vOpt i) * (S.AG l g - U.BGrp g) =
      (∑ g : Fin J, h * S.lamG g * (S.AG l g - U.BGrp g)) +
      (∑ g : Fin J, h * ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) * (S.AG l g - U.BGrp g)) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro g _; ring
  have hK0_cast : (S.singList.length : ℝ) + (J : ℝ) ≤ (K0_param W R η : ℝ) := by
    exact_mod_cast S.htot_le_K0
  have hpay_tot : ((S.singList.length : ℝ) + (J : ℝ)) * ((h * W.L) ^ 2 / (4 * μ)) ≤
      (K0_param W R η : ℝ) * ((h * W.L) ^ 2 / (4 * μ)) :=
    mul_le_mul_of_nonneg_right hK0_cast (by positivity)
  have hsq_mu := mul_le_mul_of_nonneg_left hsing_sq_ge hμ.le
  rw [hsing_part]
  linarith [hsing_pay, hgrp_pay, hpay_tot, hsing_re, hgrp_re, hAB_split, hgrp_part, hsq_mu]

/-- **CV §5 Eq. (5)**: for every `assign` and `Q`, constructs the optimal-spend `UpdateMove`
    matching `Q` and uniformly bounding the one-step potential drift for all `l ∈ [-W.L, 0]^M`. -/
private theorem cv_step_eq5 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K n M : ℕ} (hn_big : CVLargeN W R η n) (hM : 2 ≤ M)
    {v : Fin M → ℝ} {st : GameState K} (S : CVStepData W R η K n M v st)
    (assign : MinAssign X S.reorg.next) (Q : Simplex Y) :
    ∃ upd : UpdateMove W K (1 / (n : ℝ)) S.reorg.next assign,
      upd.Q = Q ∧
      ∀ (l : Fin M → ℝ), (∀ i, -W.L ≤ l i ∧ l i ≤ 0) →
        Phi_CV η n (J := J_param W η) (fun i => v i + (1 / (n : ℝ)) * l i) upd.next -
          Phi_CV η n (J := J_param W η) v st ≤
          (1 / (n : ℝ)) * (S.ATot l - S.BTot assign Q) + 3 * η * W.L * (1 / (n : ℝ)) +
            CVStepData.C2 W R η * (1 / (n : ℝ)) ^ 2 := by
  have hη_lt1 : η < 1 := by linarith
  have hn : 0 < n := hn_big.1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMpos : 0 < M := by omega
  let h : ℝ := 1 / (n : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr hnR
  let J : ℕ := J_param W η
  let μ : ℝ := mu_param η
  obtain ⟨U⟩ := exists_CVUpdateData W hpos hη0 hη1 hn_big S assign Q
  refine ⟨U.upd, U.hupd_Q, ?_⟩
  intro l hl
  let v' : Fin M → ℝ := fun i => v i + h * l i
  have hspan_next : U.𝒜Next.cvSpan v' ≤ S.𝒜.cvSpan v + h * W.L := by
    rw [CVAssign.cvSpan_le_iff _ _ (add_nonneg (S.𝒜.cvSpan_nonneg v) (mul_nonneg hh_pos.le W.L_nonneg))]
    intro g i₁ i₂ h1 h2
    have h1' : S.𝒜.assign i₁ = Sum.inr g := (S.𝒜.mem_groupSet_iff g i₁).mp (U.hNext_grp g ▸ (U.𝒜Next.mem_groupSet_iff g i₁).mpr h1)
    have h2' : S.𝒜.assign i₂ = Sum.inr g := (S.𝒜.mem_groupSet_iff g i₂).mp (U.hNext_grp g ▸ (U.𝒜Next.mem_groupSet_iff g i₂).mpr h2)
    have hsp := S.𝒜.sub_le_cvSpan v h1' h2'
    have hld : l i₁ - l i₂ ≤ W.L := by linarith [(hl i₁).2, (hl i₂).1]
    have hld_h := mul_le_mul_of_nonneg_left hld hh_pos.le
    dsimp [v']; linarith
  obtain ⟨vOpt, hvOpt_eq, _⟩ := cvMaxObj_attained hη0 hη_lt1 hn hMpos v' U.𝒜Next
  have hEq3 : cvObj η n v' U.𝒜Next vOpt - cvObj η n v S.𝒜 S.pOpt ≤
      (∑ i : Fin M, (h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i)) -
      μ * (∑ g : Fin J, ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) ^ 2) -
      μ * (∑ i : Fin M, (vOpt i - S.pOpt i) ^ 2) +
      2 * W.L * η * h + ((W.L ^ 2 + 2 * W.L) / η ^ 4) * h ^ 2 :=
    cv_step_eq3 W hpos hη0 hη1 hn_big U l vOpt
  have hmain_sum :
      (∑ i : Fin M, (h * vOpt i * (l i - U.BCoord i) - U.dBreg vOpt i)) -
      μ * (∑ g : Fin J, ((∑ i ∈ S.𝒜.groupSet g, vOpt i) - S.lamG g) ^ 2) -
      μ * (∑ i : Fin M, (vOpt i - S.pOpt i) ^ 2) ≤
        h * (S.ATot l - S.BTot assign Q) + (K0_param W R η : ℝ) * ((h * W.L) ^ 2 / (4 * μ)) :=
    cv_step_main_sum W hη0 hη1 hn_big U hl vOpt
  have hPhi_next_le : Phi_CV η n (J := J) v' U.upd.next ≤
      η * U.𝒜Next.cvSpan v' + beta_param η * ((U.𝒜Next.singSet).card : ℝ) + cvObj η n v' U.𝒜Next vOpt := by
    rw [hvOpt_eq]; exact Phi_CV_le hη0 hη_lt1 hn hMpos v' U.upd.next U.𝒜Next
  rw [U.hNext_sing] at hPhi_next_le
  have hC2_eq : ((W.L ^ 2 + 2 * W.L) / η ^ 4) * h ^ 2 +
      (K0_param W R η : ℝ) * ((h * W.L) ^ 2 / (4 * μ)) = CVStepData.C2 W R η * h ^ 2 := by
    unfold CVStepData.C2; dsimp [μ]; ring
  have hPhi_eq := S.hPhi_eq
  change Phi_CV η n (J := J) v' U.upd.next - Phi_CV η n (J := J) v st ≤
    h * (S.ATot l - S.BTot assign Q) + 3 * η * W.L * h + CVStepData.C2 W R η * h ^ 2
  linarith [mul_le_mul_of_nonneg_left hspan_next hη0.le]

/-- **CV §6 Input Realization**: builds ONE deterministic action `aReal : Fin M → X` realizing
    the optimal multi-price channel action up to `4 * C^2 * η + errExp`. -/
private theorem cv_step_realize_inputs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hR : 0 ≤ R) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K n M : ℕ} (hn_big : CVLargeN W R η n) (hM : 2 ≤ M)
    {v : Fin M → ℝ} {st : GameState K} (S : CVStepData W R η K n M v st) :
    ∃ aReal : Fin M → X,
      Real.log (∑ y : Y, Real.exp (S.ATot (fun i => Real.log (W.prob (aReal i) y)))) ≤
        H_star W S.lam S.qExt + 4 * (C_const W R) ^ 2 * η + CVStepData.errExp W η n := by
  have hn : 0 < n := hn_big.1
  let C : ℝ := C_const W R
  have hC4 : 4 ≤ C := C_const_ge_four W hR
  let J : ℕ := J_param W η
  have hn_slope : 4 / η ^ 4 ≤ (n : ℝ) := hn_big.four_div_le hη0 hη1
  have hn_curv : 2 / η ^ 4 ≤ (n : ℝ) := hn_big.two_div_le hη0 hη1
  let Hstar := H_star W S.lam S.qExt
  have hex_pis : ∃ pis0 : Fin S.reorg.next.recs.length → Simplex X,
      multiLogSumExp W S.lam S.qExt pis0 < Hstar + η := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have : Nonempty (Fin S.reorg.next.recs.length → Simplex X) := ⟨fun _ => Simplex.pure x₀⟩
    have hlt : Hstar < Hstar + η := by linarith
    obtain ⟨val, ⟨pis0, rfl⟩, hval⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
    exact ⟨pis0, hval⟩
  obtain ⟨pis0, hpis0⟩ := hex_pis
  obtain ⟨pisStar, aPure, hpisStar_le, _, hpisStar_pure⟩ :=
    multiLogSumExp_pure_all_ones W hpos S.lam S.qExt pis0
  -- Rank-group rounding for `isRankG g ∧ 1 < qG g` (Finding #6).
  have hrank_round_ex : ∀ g : Fin J, ∃ f : Fin M → X,
      (S.isRankG g ∧ 1 < S.qG g) →
        ∀ x : X, |(∑ i ∈ (S.𝒜.groupSet g).filter (fun i => f i = x), S.pOpt i) -
            S.lamG g * pisStar (S.grpIdx g) x| ≤ Real.exp (-(n : ℝ) * η ^ 2) := by
    intro g
    by_cases hrg : S.isRankG g ∧ 1 < S.qG g
    · have hsp := cv_slope_spread hη0 hη1 hn hn_slope v S.𝒜 S.hspan_le S.hpOpt_max hrg.1.2 hrg.1.1
      have hq_eq : S.qG g = (S.𝒜.groupSet g).inf' hrg.1.2 (fun i =>
          q_deriv η (-Real.log (S.pOpt i) / (n : ℝ) - (st.recs[S.𝒜.groupCloud g]).rate)) := by
        unfold CVStepData.qG; simp only [hrg.1, ↓reduceDIte]
      have hsmall : ∀ i ∈ S.𝒜.groupSet g, S.pOpt i ≤ Real.exp (-(n : ℝ) * η ^ 2) :=
        hsp.2.2.2 (hq_eq ▸ hrg.2)
      obtain ⟨f, hf⟩ := cumulative_round (S.𝒜.groupSet g) S.pOpt.val (Real.exp_pos _).le
        (fun i _ => S.pOpt.nonneg i) hsmall (pisStar (S.grpIdx g))
      exact ⟨f, fun _ => hf⟩
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      exact ⟨fun _ => x₀, fun h => absurd h hrg⟩
  choose fRank hfRank using hrank_round_ex
  -- Joint rounding of ALL average groups at once.
  let avgGroups : Finset (Fin J) := Finset.univ.filter (fun g : Fin J => (st.recs[S.𝒜.groupCloud g]).rate < η ^ 2)
  let SAvg : Finset (Fin M) := avgGroups.biUnion (fun g => S.𝒜.groupSet g)
  let lamAvg : ℝ := ∑ i ∈ SAvg, S.pOpt i
  have hlamAvg_eq : lamAvg = ∑ g ∈ avgGroups, S.lamG g := by
    dsimp [lamAvg, SAvg]; unfold CVStepData.lamG
    exact Finset.sum_biUnion (fun g₁ _ g₂ _ hne => S.𝒜.disjoint_groupSet hne)
  have havg_round_ex : ∃ fAvg : Fin M → X,
      ∀ x : X, |(∑ i ∈ SAvg.filter (fun i => fAvg i = x), S.pOpt i) -
          ∑ g ∈ avgGroups, S.lamG g * pisStar (S.grpIdx g) x| ≤ η := by
    by_cases hpos_avg : 0 < lamAvg
    · let piPool : Simplex X :=
        { val := fun x => (∑ g ∈ avgGroups, S.lamG g * pisStar (S.grpIdx g) x) / lamAvg
          nonneg := fun x => div_nonneg
            (Finset.sum_nonneg (fun g _ => mul_nonneg (S.lamG_nonneg g) ((pisStar _).nonneg x))) hpos_avg.le
          sum_eq_one := by
            rw [← Finset.sum_div, Finset.sum_comm]
            have h1 : ∑ g ∈ avgGroups, ∑ x : X, S.lamG g * pisStar (S.grpIdx g) x = lamAvg := by
              rw [hlamAvg_eq]
              apply Finset.sum_congr rfl; intro g _
              rw [← Finset.mul_sum, (pisStar (S.grpIdx g)).sum_eq_one, mul_one]
            rw [h1, div_self hpos_avg.ne'] }
      have hsmall_avg : ∀ i ∈ SAvg, S.pOpt i ≤ η := by
        intro i hi
        obtain ⟨g, hg, hig⟩ := Finset.mem_biUnion.mp hi
        have havg_g : (st.recs[S.𝒜.groupCloud g]).rate < η ^ 2 := (Finset.mem_filter.mp hg).2
        have hai : S.𝒜.assign i = Sum.inr g := (S.𝒜.mem_groupSet_iff g i).mp hig
        exact (cv_heavy_atom_lt hη0 hη1 hn hn_curv hM v S.hPhi_eq S.hpOpt_max hai havg_g).le
      obtain ⟨fAvg, hfAvg⟩ := cumulative_round SAvg S.pOpt.val hη0.le
        (fun i _ => S.pOpt.nonneg i) hsmall_avg piPool
      refine ⟨fAvg, ?_⟩
      intro x
      have h := hfAvg x
      have heq : (∑ i ∈ SAvg, S.pOpt i) * piPool x = ∑ g ∈ avgGroups, S.lamG g * pisStar (S.grpIdx g) x := by
        change lamAvg * ((∑ g ∈ avgGroups, S.lamG g * pisStar (S.grpIdx g) x) / lamAvg) = _
        exact mul_div_cancel₀ _ hpos_avg.ne'
      rwa [heq] at h
    · push Not at hpos_avg
      have hlam0 : lamAvg = 0 := le_antisymm hpos_avg (Finset.sum_nonneg (fun i _ => S.pOpt.nonneg i))
      have hp0_avg : ∀ i ∈ SAvg, S.pOpt i = 0 := by
        intro i hi; by_contra hne
        have hp : 0 < S.pOpt i := lt_of_le_of_ne (S.pOpt.nonneg i) (Ne.symm hne)
        have hge := Finset.single_le_sum (fun j _ => S.pOpt.nonneg j) hi
        dsimp [lamAvg] at hlam0; linarith
      have hlamG0 : ∀ g ∈ avgGroups, S.lamG g = 0 := by
        intro g hg; apply Finset.sum_eq_zero; intro i hi
        exact hp0_avg i (Finset.mem_biUnion.mpr ⟨g, hg, hi⟩)
      obtain ⟨x₀⟩ := ‹Nonempty X›
      refine ⟨fun _ => x₀, ?_⟩
      intro x
      have h1 : ∑ i ∈ SAvg.filter (fun i => x₀ = x), S.pOpt i = 0 :=
        Finset.sum_eq_zero (fun i hi => hp0_avg i (Finset.mem_filter.mp hi).1)
      have h2 : ∑ g ∈ avgGroups, S.lamG g * pisStar (S.grpIdx g) x = 0 :=
        Finset.sum_eq_zero (fun g hg => by rw [hlamG0 g hg, zero_mul])
      rw [h1, h2, sub_self, abs_zero]; exact hη0.le
  obtain ⟨fAvg, hfAvg⟩ := havg_round_ex
  let aReal : Fin M → X := fun i =>
    if hi : i ∈ S.𝒜.singSet then
      aPure (S.singIdx (S.singList.idxOf i) (S.idxOf_lt_length hi))
    else
      match S.𝒜.assign i with
      | .inl _ => fAvg i
      | .inr g =>
        if S.isRankG g then
          if S.qG g = 1 then aPure (S.grpIdx g) else fRank g i
        else fAvg i
  refine ⟨aReal, ?_⟩
  let errExp := CVStepData.errExp W η n
  have hAy_le : ∀ y : Y,
      S.ATot (fun i => Real.log (W.prob (aReal i) y)) ≤
        (∑ idx : Fin S.reorg.next.recs.length, S.lam idx * ellExt W (pisStar idx) (S.qExt idx) y) +
        (2 * W.L + (Fintype.card X : ℝ) * W.L + W.L ^ 2 / 2) * η + errExp := by
    intro y
    let ly : Fin M → ℝ := fun i => Real.log (W.prob (aReal i) y)
    rw [S.sum_reorg_split]
    -- Part A: Singletons match identically.
    have hsing_match : ∑ i ∈ S.𝒜.singSet, S.pOpt i * ly i =
        ∑ a : Fin S.singList.length, S.lam (S.singIdx a.1 a.2) *
          ellExt W (pisStar (S.singIdx a.1 a.2)) (S.qExt (S.singIdx a.1 a.2)) y := by
      rw [← S.sum_singList (fun i => S.pOpt i * ly i)]
      apply Finset.sum_congr rfl; intro a _
      have hmem : S.singList[a.1]'a.2 ∈ S.𝒜.singSet := S.mem_singSet_of_get a.2
      have hidx : S.singList.idxOf (S.singList[a.1]'a.2) = a.1 := List.Nodup.idxOf_getElem S.hsing_nodup a.1 a.2
      have hq1 := S.qExt_singIdx a.1 a.2
      have hpi1 : pisStar (S.singIdx a.1 a.2) = Simplex.pure (aPure (S.singIdx a.1 a.2)) :=
        hpisStar_pure _ hq1
      have ha_eq : aReal (S.singList[a.1]'a.2) = aPure (S.singIdx a.1 a.2) := by
        dsimp only [aReal]
        simp only [hmem, ↓reduceDIte]
        exact congrArg aPure (Fin.ext (by dsimp [CVStepData.singIdx]; exact hidx))
      rw [S.lam_singIdx a.1 a.2, hpi1, hq1]
      dsimp [ellExt, ly]
      rw [ell_pure W _ one_ne_zero (hpos _ y)]
      change S.pOpt (S.singList[a.1]'a.2) * Real.log (W.prob (aReal (S.singList[a.1]'a.2)) y) = _
      rw [ha_eq]
    let rankGroups : Finset (Fin J) := Finset.univ.filter (fun g : Fin J => η ^ 2 ≤ (st.recs[S.𝒜.groupCloud g]).rate)
    have hgrp_disj : Disjoint rankGroups avgGroups := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
    have hgrp_union : rankGroups ∪ avgGroups = Finset.univ := by
      ext g; simp only [rankGroups, avgGroups, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact le_or_gt _ _
    -- Part B: Rank groups.
    have hrank_part :
        ∑ g ∈ rankGroups, S.lamG g * S.AG ly g ≤
          (∑ g ∈ rankGroups, S.lam (S.grpIdx g) * ellExt W (pisStar (S.grpIdx g)) (S.qExt (S.grpIdx g)) y) +
          (∑ g ∈ rankGroups, S.lamG g * (2 * W.L * η)) + errExp := by
      have hper_g : ∀ g ∈ rankGroups,
          S.lamG g * S.AG ly g ≤
            S.lam (S.grpIdx g) * ellExt W (pisStar (S.grpIdx g)) (S.qExt (S.grpIdx g)) y +
            S.lamG g * (2 * W.L * η) +
            W.L * Real.exp (2 * W.L) * (Fintype.card X : ℝ) * Real.exp (-(n : ℝ) * η ^ 2) := by
        intro g hg
        rw [S.lam_grpIdx g, S.qExt_grpIdx g]
        have hrg : η ^ 2 ≤ (st.recs[S.𝒜.groupCloud g]).rate := (Finset.mem_filter.mp hg).2
        by_cases hne_g : (S.𝒜.groupSet g).Nonempty
        · have hrank_g : S.isRankG g := ⟨hrg, hne_g⟩
          have hlam_pos : 0 < S.lamG g := S.lamG_pos hη0 hη1 hn hn_curv hne_g
          have hqhat_pos : 0 < S.qHatG g := S.qHatG_pos hη0 hη1 hn hn_slope g
          have hqhat_eq : S.qHatG g = S.qG g - η := by unfold CVStepData.qHatG; simp only [hrank_g, ↓reduceIte]
          simp only [hrank_g, ↓reduceIte, ellExt]
          by_cases hq1 : S.qG g = 1
          · have hqExt1 : S.qExt (S.grpIdx g) = ExtPrice.finite 1 := by
              rw [S.qExt_grpIdx g]; simp only [hrank_g, hq1, ↓reduceIte]
            have hpi1 : pisStar (S.grpIdx g) = Simplex.pure (aPure (S.grpIdx g)) :=
              hpisStar_pure (S.grpIdx g) hqExt1
            have hAG_eq : S.AG ly g = Real.log (W.prob (aPure (S.grpIdx g)) y) := by
              unfold CVStepData.AG; simp only [hne_g, ↓reduceIte]
              have hterm : ∀ i ∈ S.𝒜.groupSet g,
                  (S.pOpt i / S.lamG g) * Real.exp (ly i / S.qHatG g) =
                  (S.pOpt i / S.lamG g) * Real.exp (Real.log (W.prob (aPure (S.grpIdx g)) y) / S.qHatG g) := by
                intro i hi
                have hai : S.𝒜.assign i = Sum.inr g := (S.𝒜.mem_groupSet_iff g i).mp hi
                have hns : i ∉ S.𝒜.singSet := by
                  rw [S.𝒜.mem_singSet_iff]; push Not; intro j hj; rw [hai] at hj; cases hj
                have ha_i : aReal i = aPure (S.grpIdx g) := by
                  dsimp [aReal]; simp only [hns, ↓reduceDIte, hai, hrank_g, hq1, ↓reduceIte]
                dsimp [ly]; rw [ha_i]
              rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
              change S.qHatG g * Real.log ((S.lamG g / S.lamG g) * _) = _
              rw [div_self hlam_pos.ne', one_mul, Real.log_exp, mul_div_cancel₀ _ hqhat_pos.ne']
            rw [hAG_eq, hpi1, hq1, ell_pure W _ one_ne_zero (hpos _ y)]
            have hnn1 : 0 ≤ S.lamG g * (2 * W.L * η) := mul_nonneg (S.lamG_nonneg g) (by have := W.L_nonneg; positivity)
            have hnn2 : 0 ≤ W.L * Real.exp (2 * W.L) * (Fintype.card X : ℝ) * Real.exp (-(n : ℝ) * η ^ 2) := by
              have := W.L_nonneg; positivity
            linarith
          · have hq_gt1 : 1 < S.qG g := lt_of_le_of_ne (S.qG_ge_one hη0 hη1 hn hn_slope g) (Ne.symm hq1)
            let piHat : Simplex X :=
              { val := fun x => (∑ i ∈ (S.𝒜.groupSet g).filter (fun i => fRank g i = x), S.pOpt i) / S.lamG g
                nonneg := fun x => div_nonneg (Finset.sum_nonneg (fun i _ => S.pOpt.nonneg i)) hlam_pos.le
                sum_eq_one := by
                  rw [← Finset.sum_div]
                  have hpart : ∑ x : X, ∑ i ∈ (S.𝒜.groupSet g).filter (fun i => fRank g i = x), S.pOpt i = S.lamG g := by
                    rw [Finset.sum_fiberwise_of_maps_to (g := fRank g) (fun _ _ => Finset.mem_univ _)]; rfl
                  rw [hpart, div_self hlam_pos.ne'] }
            have hAG_eq : S.AG ly g = ell W piHat (S.qHatG g) y := by
              unfold CVStepData.AG; simp only [hne_g, ↓reduceIte]
              unfold ell; congr 1; congr 1
              rw [← Finset.sum_fiberwise_of_maps_to (g := fRank g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
              apply Finset.sum_congr rfl; intro x _
              have hterm : ∀ i ∈ (S.𝒜.groupSet g).filter (fun i => fRank g i = x),
                  (S.pOpt i / S.lamG g) * Real.exp (ly i / S.qHatG g) =
                    (S.pOpt i / S.lamG g) * (W.prob x y) ^ (1 / S.qHatG g) := by
                intro i hi
                have hig : i ∈ S.𝒜.groupSet g := (Finset.mem_filter.mp hi).1
                have hfx : fRank g i = x := (Finset.mem_filter.mp hi).2
                have hai : S.𝒜.assign i = Sum.inr g := (S.𝒜.mem_groupSet_iff g i).mp hig
                have hns : i ∉ S.𝒜.singSet := by
                  rw [S.𝒜.mem_singSet_iff]; push Not; intro j hj; rw [hai] at hj; cases hj
                have ha_i : aReal i = x := by
                  dsimp [aReal]; simp only [hns, ↓reduceDIte, hai, hrank_g, hq1, ↓reduceIte, hfx]
                dsimp [ly]; rw [ha_i, Real.rpow_def_of_pos (hpos x y), mul_one_div]
              rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
            rw [hAG_eq]
            have hpi_diff := abs_ell_sub_pi_le_half W hpos piHat (pisStar (S.grpIdx g))
              (S.qHatG_ge_half hη0 hη1 hn hn_slope g) y
            have hl1_scaled : S.lamG g * ∑ x : X, |piHat x - pisStar (S.grpIdx g) x| ≤
                (Fintype.card X : ℝ) * Real.exp (-(n : ℝ) * η ^ 2) := by
              rw [Finset.mul_sum]
              calc ∑ x : X, S.lamG g * |piHat x - pisStar (S.grpIdx g) x|
                  = ∑ x : X, |(∑ i ∈ (S.𝒜.groupSet g).filter (fun i => fRank g i = x), S.pOpt i) -
                      S.lamG g * pisStar (S.grpIdx g) x| := by
                    apply Finset.sum_congr rfl; intro x _
                    have h1 : S.lamG g * |piHat x - pisStar (S.grpIdx g) x| =
                        |S.lamG g * (piHat x - pisStar (S.grpIdx g) x)| := by
                      rw [abs_mul, abs_of_pos hlam_pos]
                    rw [h1, mul_sub]
                    dsimp [piHat]; rw [mul_div_cancel₀ _ hlam_pos.ne']
                _ ≤ ∑ _x : X, Real.exp (-(n : ℝ) * η ^ 2) :=
                    Finset.sum_le_sum (fun x _ => hfRank g ⟨hrank_g, hq_gt1⟩ x)
                _ = (Fintype.card X : ℝ) * Real.exp (-(n : ℝ) * η ^ 2) := by simp
            have herr1 : S.lamG g * (ell W piHat (S.qHatG g) y - ell W (pisStar (S.grpIdx g)) (S.qHatG g) y) ≤
                W.L * Real.exp (2 * W.L) * (Fintype.card X : ℝ) * Real.exp (-(n : ℝ) * η ^ 2) := by
              have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hpi_diff) hlam_pos.le
              have h2 := mul_le_mul_of_nonneg_left hl1_scaled (mul_nonneg W.L_nonneg (Real.exp_pos (2 * W.L)).le)
              linarith
            have herr2 : ell W (pisStar (S.grpIdx g)) (S.qHatG g) y - ell W (pisStar (S.grpIdx g)) (S.qG g) y ≤
                2 * W.L * η := by
              have hq_pos : 0 < S.qG g := lt_of_lt_of_le zero_lt_one (S.qG_ge_one hη0 hη1 hn hn_slope g)
              have hlog_lip := abs_ell_sub_ell_le_log_ratio W hpos (pisStar (S.grpIdx g)) y hqhat_pos hq_pos
              have h1 := (le_abs_self _).trans hlog_lip
              have hratio_le : S.qG g / S.qHatG g ≤ 1 + 2 * η := by
                rw [div_le_iff₀ hqhat_pos, hqhat_eq]
                nlinarith [S.qG_ge_one hη0 hη1 hn hn_slope g]
              have hlog_inv : |Real.log (S.qHatG g / S.qG g)| = Real.log (S.qG g / S.qHatG g) := by
                have hge1 : 1 ≤ S.qG g / S.qHatG g := (one_le_div hqhat_pos).mpr (by rw [hqhat_eq]; linarith)
                have hneg : Real.log (S.qHatG g / S.qG g) = -Real.log (S.qG g / S.qHatG g) := by
                  rw [← Real.log_inv, inv_div]
                rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg hge1)]
              have hlog_le : Real.log (S.qG g / S.qHatG g) ≤ 2 * η := by
                have h2 := Real.log_le_sub_one_of_pos (div_pos hq_pos hqhat_pos)
                linarith
              rw [hlog_inv] at h1
              have h3 := mul_le_mul_of_nonneg_left hlog_le W.L_nonneg
              linarith
            have herr2_mul := mul_le_mul_of_nonneg_left herr2 hlam_pos.le
            linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hne_g
          have hl0 : S.lamG g = 0 := by unfold CVStepData.lamG; simp [hne_g]
          rw [hl0, zero_mul, zero_mul, zero_mul, zero_add, zero_add]
          have := W.L_nonneg; positivity
      have hsum := Finset.sum_le_sum hper_g
      simp only [Finset.sum_add_distrib] at hsum
      have hcard_r : (rankGroups.card : ℝ) ≤ (J : ℝ) := by
        have h1 : rankGroups.card ≤ (Finset.univ : Finset (Fin J)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        simpa using (Nat.cast_le (α := ℝ)).mpr h1
      have htail : ∑ _g ∈ rankGroups,
          (W.L * Real.exp (2 * W.L) * (Fintype.card X : ℝ) * Real.exp (-(n : ℝ) * η ^ 2)) ≤ errExp := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hnn : 0 ≤ W.L * Real.exp (2 * W.L) * (Fintype.card X : ℝ) * Real.exp (-(n : ℝ) * η ^ 2) := by
          have := W.L_nonneg; positivity
        have h1 := mul_le_mul_of_nonneg_right hcard_r hnn
        dsimp [errExp, CVStepData.errExp, J] at h1 ⊢; linarith
      linarith
    -- Part C: Average groups jointly rounded.
    have havg_part :
        ∑ g ∈ avgGroups, S.lamG g * S.AG ly g ≤
          (∑ g ∈ avgGroups, S.lam (S.grpIdx g) * ellExt W (pisStar (S.grpIdx g)) (S.qExt (S.grpIdx g)) y) +
          ((Fintype.card X : ℝ) * W.L + W.L ^ 2 / 2) * η := by
      have hper_avg : ∀ g ∈ avgGroups,
          S.lamG g * S.AG ly g ≤
            (∑ i ∈ S.𝒜.groupSet g, S.pOpt i * Real.log (W.prob (fAvg i) y)) + S.lamG g * (W.L ^ 2 * η / 2) := by
        intro g hg
        have havg_g : (st.recs[S.𝒜.groupCloud g]).rate < η ^ 2 := (Finset.mem_filter.mp hg).2
        have hnot_r : ¬ S.isRankG g := fun hr => not_le_of_gt havg_g hr.1
        have hqhat_eq : S.qHatG g = 1 / η := by unfold CVStepData.qHatG; simp only [hnot_r, ↓reduceIte]
        by_cases hne_g : (S.𝒜.groupSet g).Nonempty
        · have hlam_pos : 0 < S.lamG g := S.lamG_pos hη0 hη1 hn hn_curv hne_g
          let piHat : Simplex X :=
            { val := fun x => (∑ i ∈ (S.𝒜.groupSet g).filter (fun i => fAvg i = x), S.pOpt i) / S.lamG g
              nonneg := fun x => div_nonneg (Finset.sum_nonneg (fun i _ => S.pOpt.nonneg i)) hlam_pos.le
              sum_eq_one := by
                rw [← Finset.sum_div]
                have hpart : ∑ x : X, ∑ i ∈ (S.𝒜.groupSet g).filter (fun i => fAvg i = x), S.pOpt i = S.lamG g := by
                  rw [Finset.sum_fiberwise_of_maps_to (g := fAvg) (fun _ _ => Finset.mem_univ _)]; rfl
                rw [hpart, div_self hlam_pos.ne'] }
          have hAG_eq : S.AG ly g = ell W piHat (1 / η) y := by
            unfold CVStepData.AG; simp only [hne_g, ↓reduceIte, hqhat_eq]
            unfold ell; congr 1; congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (g := fAvg) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            apply Finset.sum_congr rfl; intro x _
            have hterm : ∀ i ∈ (S.𝒜.groupSet g).filter (fun i => fAvg i = x),
                (S.pOpt i / S.lamG g) * Real.exp (ly i / (1 / η)) =
                  (S.pOpt i / S.lamG g) * (W.prob x y) ^ (1 / (1 / η)) := by
              intro i hi
              have hig : i ∈ S.𝒜.groupSet g := (Finset.mem_filter.mp hi).1
              have hfx : fAvg i = x := (Finset.mem_filter.mp hi).2
              have hai : S.𝒜.assign i = Sum.inr g := (S.𝒜.mem_groupSet_iff g i).mp hig
              have hns : i ∉ S.𝒜.singSet := by
                rw [S.𝒜.mem_singSet_iff]; push Not; intro j hj; rw [hai] at hj; cases hj
              have ha_i : aReal i = x := by
                dsimp [aReal]; simp only [hns, ↓reduceDIte, hai, hnot_r, ↓reduceIte, hfx]
              dsimp [ly]; rw [ha_i, Real.rpow_def_of_pos (hpos x y), mul_one_div]
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
          have hvar := ell_sub_ell_inf_le W hpos piHat (one_div_pos.mpr hη0) y
          have hvar_eq : W.L ^ 2 / (2 * (1 / η)) = W.L ^ 2 * η / 2 := by field_simp [hη0.ne']
          rw [hvar_eq] at hvar
          have hlin_eq : S.lamG g * ell_inf W piHat y = ∑ i ∈ S.𝒜.groupSet g, S.pOpt i * Real.log (W.prob (fAvg i) y) := by
            unfold ell_inf; rw [Finset.mul_sum]
            rw [← Finset.sum_fiberwise_of_maps_to (g := fAvg) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            apply Finset.sum_congr rfl; intro x _
            dsimp [piHat]
            rw [← mul_assoc, mul_div_cancel₀ _ hlam_pos.ne', Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i hi
            rw [(Finset.mem_filter.mp hi).2]
          rw [hAG_eq]
          have hmul := mul_le_mul_of_nonneg_left hvar hlam_pos.le
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hne_g
          have hl0 : S.lamG g = 0 := by unfold CVStepData.lamG; simp [hne_g]
          rw [hl0, hne_g]; simp
      have hsum_avg := Finset.sum_le_sum hper_avg
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_avg
      have hbi_eq : ∑ g ∈ avgGroups, ∑ i ∈ S.𝒜.groupSet g, S.pOpt i * Real.log (W.prob (fAvg i) y) =
          ∑ x : X, (∑ i ∈ SAvg.filter (fun i => fAvg i = x), S.pOpt i) * Real.log (W.prob x y) := by
        rw [← Finset.sum_biUnion (fun g₁ _ g₂ _ hne => S.𝒜.disjoint_groupSet hne)]
        change ∑ i ∈ SAvg, S.pOpt i * Real.log (W.prob (fAvg i) y) = _
        rw [← Finset.sum_fiberwise_of_maps_to (g := fAvg) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      have htarget_eq : ∑ g ∈ avgGroups, S.lam (S.grpIdx g) * ellExt W (pisStar (S.grpIdx g)) (S.qExt (S.grpIdx g)) y =
          ∑ x : X, (∑ g ∈ avgGroups, S.lamG g * pisStar (S.grpIdx g) x) * Real.log (W.prob x y) := by
        have h1 : ∀ g ∈ avgGroups,
            S.lam (S.grpIdx g) * ellExt W (pisStar (S.grpIdx g)) (S.qExt (S.grpIdx g)) y =
              ∑ x : X, (S.lamG g * pisStar (S.grpIdx g) x) * Real.log (W.prob x y) := by
          intro g hg
          have havg_g : (st.recs[S.𝒜.groupCloud g]).rate < η ^ 2 := (Finset.mem_filter.mp hg).2
          have hnot_r : ¬ S.isRankG g := fun hr => not_le_of_gt havg_g hr.1
          rw [S.lam_grpIdx g, S.qExt_grpIdx g]; simp only [hnot_r, ↓reduceIte, ellExt]
          unfold ell_inf; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_mul]
      have hround_diff :
          (∑ x : X, (∑ i ∈ SAvg.filter (fun i => fAvg i = x), S.pOpt i) * Real.log (W.prob x y)) -
          (∑ x : X, (∑ g ∈ avgGroups, S.lamG g * pisStar (S.grpIdx g) x) * Real.log (W.prob x y)) ≤
            (Fintype.card X : ℝ) * W.L * η := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ x : X, ((∑ i ∈ SAvg.filter (fun i => fAvg i = x), S.pOpt i) * Real.log (W.prob x y) -
              (∑ g ∈ avgGroups, S.lamG g * pisStar (S.grpIdx g) x) * Real.log (W.prob x y))
            = ∑ x : X, ((∑ i ∈ SAvg.filter (fun i => fAvg i = x), S.pOpt i) -
                (∑ g ∈ avgGroups, S.lamG g * pisStar (S.grpIdx g) x)) * Real.log (W.prob x y) := by
              apply Finset.sum_congr rfl; intro x _; ring
          _ ≤ ∑ _x : X, (η * W.L) := by
              apply Finset.sum_le_sum; intro x _
              have habs_w : |Real.log (W.prob x y)| ≤ W.L := by
                rw [abs_le]; constructor <;> linarith [W.neg_L_le_log (hpos x y), W.log_prob_le_zero x y, W.L_nonneg]
              calc _ ≤ |((∑ i ∈ SAvg.filter (fun i => fAvg i = x), S.pOpt i) -
                    (∑ g ∈ avgGroups, S.lamG g * pisStar (S.grpIdx g) x)) * Real.log (W.prob x y)| := le_abs_self _
                _ = |(∑ i ∈ SAvg.filter (fun i => fAvg i = x), S.pOpt i) -
                    (∑ g ∈ avgGroups, S.lamG g * pisStar (S.grpIdx g) x)| * |Real.log (W.prob x y)| := abs_mul _ _
                _ ≤ η * W.L := mul_le_mul (hfAvg x) habs_w (abs_nonneg _) hη0.le
          _ = (Fintype.card X : ℝ) * W.L * η := by simp; ring
      have hlamAvg_le1 : ∑ g ∈ avgGroups, S.lamG g ≤ 1 := by
        rw [← hlamAvg_eq]
        dsimp [lamAvg]
        rw [← S.pOpt.sum_eq_one]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => S.pOpt.nonneg i)
      have hvar_tot : (∑ g ∈ avgGroups, S.lamG g) * (W.L ^ 2 * η / 2) ≤ W.L ^ 2 * η / 2 := by
        have hnn : 0 ≤ W.L ^ 2 * η / 2 := by positivity
        nlinarith
      rw [hbi_eq] at hsum_avg
      rw [htarget_eq]
      linarith
    have hlamRank_le1 : ∑ g ∈ rankGroups, S.lamG g ≤ 1 := by
      have h1 : ∑ g ∈ rankGroups, S.lamG g ≤ ∑ g : Fin J, S.lamG g :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun g _ _ => S.lamG_nonneg g)
      have h2 := S.𝒜.sum_univ_eq_sing_add_groups S.pOpt.val
      rw [S.pOpt.sum_eq_one] at h2
      have h3 : 0 ≤ ∑ i ∈ S.𝒜.singSet, S.pOpt i := Finset.sum_nonneg (fun i _ => S.pOpt.nonneg i)
      unfold CVStepData.lamG at h1 ⊢; linarith
    have hrank_lin : ∑ g ∈ rankGroups, S.lamG g * (2 * W.L * η) ≤ 2 * W.L * η := by
      rw [← Finset.sum_mul]
      have hnn : 0 ≤ 2 * W.L * η := by have := W.L_nonneg; positivity
      nlinarith
    unfold CVStepData.ATot
    rw [hsing_match]
    have hsplit_L : ∑ g : Fin J, S.lamG g * S.AG ly g =
        (∑ g ∈ rankGroups, S.lamG g * S.AG ly g) + (∑ g ∈ avgGroups, S.lamG g * S.AG ly g) := by
      rw [← Finset.sum_union hgrp_disj, hgrp_union]
    have hsplit_R : ∑ g : Fin J, S.lam (S.grpIdx g) * ellExt W (pisStar (S.grpIdx g)) (S.qExt (S.grpIdx g)) y =
        (∑ g ∈ rankGroups, S.lam (S.grpIdx g) * ellExt W (pisStar (S.grpIdx g)) (S.qExt (S.grpIdx g)) y) +
        (∑ g ∈ avgGroups, S.lam (S.grpIdx g) * ellExt W (pisStar (S.grpIdx g)) (S.qExt (S.grpIdx g)) y) := by
      rw [← Finset.sum_union hgrp_disj, hgrp_union]
    rw [hsplit_L, hsplit_R]
    linarith
  let shift : ℝ := (2 * W.L + (Fintype.card X : ℝ) * W.L + W.L ^ 2 / 2) * η + errExp
  have hsum_exp : ∑ y : Y, Real.exp (S.ATot (fun i => Real.log (W.prob (aReal i) y))) ≤
      Real.exp shift * ∑ y : Y, Real.exp (∑ idx : Fin S.reorg.next.recs.length,
        S.lam idx * ellExt W (pisStar idx) (S.qExt idx) y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro y _
    rw [← Real.exp_add, add_comm]
    exact Real.exp_le_exp.mpr (by dsimp [shift]; linarith [hAy_le y])
  have hpos1 : 0 < ∑ y : Y, Real.exp (S.ATot (fun i => Real.log (W.prob (aReal i) y))) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hpos2 : 0 < ∑ y : Y, Real.exp (∑ idx : Fin S.reorg.next.recs.length,
      S.lam idx * ellExt W (pisStar idx) (S.qExt idx) y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog := Real.log_le_log hpos1 hsum_exp
  rw [Real.log_mul (Real.exp_pos _).ne' hpos2.ne', Real.log_exp] at hlog
  change Real.log _ ≤ shift + multiLogSumExp W S.lam S.qExt pisStar at hlog
  have hC_ge_L : W.L ≤ C := by
    dsimp [C]; unfold C_const
    have hX : (0 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
    have hY : (0 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.cast_nonneg _
    linarith
  have hC_ge_X : (Fintype.card X : ℝ) ≤ C := by
    dsimp [C]; unfold C_const
    have hY : (0 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.cast_nonneg _
    linarith [W.L_nonneg]
  have hcoef : 2 * W.L + (Fintype.card X : ℝ) * W.L + W.L ^ 2 / 2 + 1 ≤ 4 * C ^ 2 := by
    have h1 : (Fintype.card X : ℝ) * W.L ≤ C ^ 2 := by nlinarith [W.L_nonneg, hC_ge_L, hC_ge_X]
    have h2 : W.L ^ 2 ≤ C ^ 2 := by nlinarith [W.L_nonneg, hC_ge_L]
    nlinarith [W.L_nonneg, hC4, hC_ge_L]
  have hmul_η := mul_le_mul_of_nonneg_right hcoef hη0.le
  dsimp [shift, errExp, Hstar, C] at hlog hmul_η hpis0 ⊢
  linarith [hpisStar_le, hpis0]

end CVStep

/-- **CV §5–§6 One-Step Operator Propagation (`cv_one_step_operator`)**:
    propagates `U - V ≤ c + Phi_CV` across one step `(T_n, stepVal)` with step drift
    `≤ (1/n) * (8 * C^2 * η)`, uniformly over all reachable box states `(v, st)`. -/
theorem cv_one_step_operator {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hR : 0 ≤ R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K n M t k : ℕ} (hK : K0_param W R η ≤ K) (hn_big : CVLargeN W R η n)
    (hM : 2 ≤ M) (htk : t + (k + 1) = n)
    (hRn_hi : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1)
    {c : ℝ} (hc_nn : 0 ≤ c)
    (hIH : ∀ (v' : Fin M → ℝ) (st' : GameState K),
      BoxReal W n M (t + 1) v' → BoxGame W K n R (t + 1) st' →
      (T_n W n M)^[k] (g_n n M) v' - gameVal W K (List.replicate k (1 / (n : ℝ))) st' ≤
        c + Phi_CV η n (J := J_param W η) v' st')
    {v : Fin M → ℝ} (hv : BoxReal W n M t v) {st : GameState K} (hst : BoxGame W K n R t st) :
    (T_n W n M)^[k + 1] (g_n n M) v - gameVal W K (List.replicate (k + 1) (1 / (n : ℝ))) st ≤
      c + (1 / (n : ℝ)) * (8 * (C_const W R) ^ 2 * η) + Phi_CV η n (J := J_param W η) v st := by
  classical
  have hn : 0 < n := hn_big.1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht_le : t ≤ n := by omega
  let h : ℝ := 1 / (n : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr hnR
  let C : ℝ := C_const W R
  have hC4 : 4 ≤ C := C_const_ge_four W hR
  let J : ℕ := J_param W η
  -- Case 1: `2 * C ≤ Phi_CV` closes immediately via `T_n_iter_le_totalMass` and `gameVal_bounds`.
  by_cases hPhi_ge : 2 * C ≤ Phi_CV η n (J := J) v st
  · have hU_le : (T_n W n M)^[k + 1] (g_n n M) v ≤ Real.log (M : ℝ) / (n : ℝ) :=
      real_iter_le_rate_of_box W hpos hn hM hv
    have hV_ge : -W.L ≤ gameVal W K (List.replicate (k + 1) (1 / (n : ℝ))) st :=
      gameVal_ge_neg_L_of_box W hpos hn htk hst
    have hC_ge : R + 1 + W.L ≤ 2 * C := by
      have hX : (1 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      have hY : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      dsimp [C]; unfold C_const; linarith [W.L_nonneg, hR]
    have hdrift_nn : 0 ≤ (1 / (n : ℝ)) * (8 * C ^ 2 * η) := by positivity
    linarith
  -- Case 2: `Phi_CV < 2 * C`.
  push Not at hPhi_ge
  have hn_slope : 4 / η ^ 4 ≤ (n : ℝ) := hn_big.four_div_le hη0 hη1
  obtain ⟨S⟩ := exists_CVStepData W hR hη0 hη1 hK hn_big hM ht_le hv hst hPhi_ge
  obtain ⟨aReal, hlogA_le⟩ := cv_step_realize_inputs W hpos hR hη0 hη1 hn_big hM S
  rw [Function.iterate_succ_apply']
  have hrep : List.replicate (k + 1) (1 / (n : ℝ)) = (1 / (n : ℝ)) :: List.replicate k (1 / (n : ℝ)) := rfl
  rw [hrep]
  change T_n W n M ((T_n W n M)^[k] (g_n n M)) v -
      stepVal W K h (gameVal W K (List.replicate k (1 / (n : ℝ)))) st ≤
    c + h * (8 * C ^ 2 * η) + Phi_CV η n (J := J) v st
  have hhs_nn : ∀ r ∈ List.replicate k ((1 : ℝ) / (n : ℝ)), 0 ≤ r := by
    intro r hr; rw [(List.mem_replicate.mp hr).2]; positivity
  have hbdd := gameVal_step_bdd W hpos K hh_pos.le hhs_nn st
  have hstep_ge : (⨅ assign : MinAssign X S.reorg.next,
        ⨆ upd : UpdateMove W K h S.reorg.next assign,
          h * entropy upd.Q + gameVal W K (List.replicate k (1 / (n : ℝ))) upd.next) ≤
      stepVal W K h (gameVal W K (List.replicate k (1 / (n : ℝ)))) st :=
    le_ciSup hbdd.2.2 S.reorg
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_trans ?_ hstep_ge
  apply le_ciInf
  intro assign
  obtain ⟨Q, hQ_gibbs⟩ := multiLogSumExp_gibbs_attained W S.lam S.qExt (S.pisOfAssign assign)
  have hHB_ge : H_star W S.lam S.qExt ≤ entropy Q + S.BTot assign Q := by
    have h1 : H_star W S.lam S.qExt ≤ multiLogSumExp W S.lam S.qExt (S.pisOfAssign assign) :=
      H_star_le_multiLogSumExp W hpos S.lam (S.qExt_valid hη0 hη1 hn hn_slope) (S.pisOfAssign assign)
    change entropy Q + S.BTot assign Q = multiLogSumExp W S.lam S.qExt (S.pisOfAssign assign) at hQ_gibbs
    linarith
  obtain ⟨upd, hupd_Q, hupd_eq5⟩ := cv_step_eq5 W hpos hη0 hη1 hn_big hM S assign Q
  have hupd_le : h * entropy Q + gameVal W K (List.replicate k (1 / (n : ℝ))) upd.next ≤
      ⨆ u : UpdateMove W K h S.reorg.next assign,
        h * entropy u.Q + gameVal W K (List.replicate k (1 / (n : ℝ))) u.next := by
    rw [← hupd_Q]; exact le_ciSup (hbdd.1 S.reorg assign) upd
  refine le_trans ?_ hupd_le
  rw [sub_le_iff_le_add']
  have hTn_le : T_n W n M ((T_n W n M)^[k] (g_n n M)) v ≤
      h * Real.log (∑ y : Y, Real.exp ((n : ℝ) *
        (T_n W n M)^[k] (g_n n M) (fun i => v i + Real.log (W.prob (aReal i) y) / (n : ℝ)))) :=
    Finset.inf'_le _ (Finset.mem_univ aReal)
  have hbox_reorg : BoxGame W K n R t S.reorg.next := boxGame_reorg hR hst S.reorg
  have hbox_upd : BoxGame W K n R (t + 1) upd.next := boxGame_update hpos hn hR hbox_reorg upd
  let baseConst : ℝ := gameVal W K (List.replicate k (1 / (n : ℝ))) upd.next + c +
    Phi_CV η n (J := J) v st - h * S.BTot assign Q + 3 * η * W.L * h + CVStepData.C2 W R η * h ^ 2
  have hper_y : ∀ y : Y,
      (T_n W n M)^[k] (g_n n M) (fun i => v i + Real.log (W.prob (aReal i) y) / (n : ℝ)) ≤
        baseConst + h * S.ATot (fun i => Real.log (W.prob (aReal i) y)) := by
    intro y
    have hbox_v' : BoxReal W n M (t + 1) (fun i => v i + Real.log (W.prob (aReal i) y) / (n : ℝ)) :=
      boxReal_step hpos hn hv aReal y
    have hih := hIH _ upd.next hbox_v' hbox_upd
    have hl_bd : ∀ i, -W.L ≤ Real.log (W.prob (aReal i) y) ∧ Real.log (W.prob (aReal i) y) ≤ 0 :=
      fun i => ⟨W.neg_L_le_log (hpos _ y), W.log_prob_le_zero _ y⟩
    have heq5 := hupd_eq5 (fun i => Real.log (W.prob (aReal i) y)) hl_bd
    have hv'_eq : (fun i => v i + (1 / (n : ℝ)) * Real.log (W.prob (aReal i) y)) =
        (fun i => v i + Real.log (W.prob (aReal i) y) / (n : ℝ)) := by
      funext i; ring
    rw [hv'_eq] at heq5
    dsimp [baseConst, h]; linarith
  have hsum_y_le : ∑ y : Y, Real.exp ((n : ℝ) *
        (T_n W n M)^[k] (g_n n M) (fun i => v i + Real.log (W.prob (aReal i) y) / (n : ℝ))) ≤
      Real.exp ((n : ℝ) * baseConst) *
        ∑ y : Y, Real.exp (S.ATot (fun i => Real.log (W.prob (aReal i) y))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro y _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left (hper_y y) hnR.le
    have h2 : (n : ℝ) * (baseConst + h * S.ATot (fun i => Real.log (W.prob (aReal i) y))) =
        (n : ℝ) * baseConst + S.ATot (fun i => Real.log (W.prob (aReal i) y)) := by
      dsimp [h]; field_simp [hnR.ne']
    linarith
  have hpos_L : 0 < ∑ y : Y, Real.exp ((n : ℝ) *
      (T_n W n M)^[k] (g_n n M) (fun i => v i + Real.log (W.prob (aReal i) y) / (n : ℝ))) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hpos_A : 0 < ∑ y : Y, Real.exp (S.ATot (fun i => Real.log (W.prob (aReal i) y))) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog_y := Real.log_le_log hpos_L hsum_y_le
  rw [Real.log_mul (Real.exp_pos _).ne' hpos_A.ne', Real.log_exp] at hlog_y
  have hmul_h := mul_le_mul_of_nonneg_left hlog_y hh_pos.le
  have hhn : h * ((n : ℝ) * baseConst) = baseConst := by dsimp [h]; field_simp [hnR.ne']
  rw [mul_add, hhn] at hmul_h
  have hlogA_mul := mul_le_mul_of_nonneg_left hlogA_le hh_pos.le
  have hHB_mul := mul_le_mul_of_nonneg_left hHB_ge hh_pos.le
  have h3L_le : 3 * η * W.L ≤ 3 * C ^ 2 * η := by
    have hL_le : W.L ≤ C := by
      dsimp [C]; unfold C_const
      have hX : (0 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
      have hY : (0 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.cast_nonneg _
      linarith
    have hL_sq : W.L ≤ C ^ 2 := by nlinarith [W.L_nonneg, hC4]
    nlinarith [hη0]
  have htail_le : CVStepData.errExp W η n + CVStepData.C2 W R η * h ≤ C ^ 2 * η := by
    have h1 := hn_big.2.2.2.2.2
    have hEq : CVStepData.C2 W R η * h = ((W.L ^ 2 + 2 * W.L) / η ^ 4 +
        (K0_param W R η : ℝ) * W.L ^ 2 / (4 * mu_param η)) / (n : ℝ) := by
      unfold CVStepData.C2; dsimp [h]; ring
    rw [hEq]
    exact h1
  have hdrift_final : 3 * η * W.L * h + CVStepData.C2 W R η * h ^ 2 +
      h * (4 * C ^ 2 * η + CVStepData.errExp W η n) ≤ h * (8 * C ^ 2 * η) := by
    have h1 : 3 * η * W.L * h + CVStepData.C2 W R η * h ^ 2 +
        h * (4 * C ^ 2 * η + CVStepData.errExp W η n) =
        h * (3 * η * W.L + 4 * C ^ 2 * η + (CVStepData.errExp W η n + CVStepData.C2 W R η * h)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
  dsimp [baseConst] at hmul_h
  linarith

/-! ### 8. `n`-Step Induction and Main Achievability Theorems (CV) -/

/-- **`n`-Step Backward Induction (`cv_step_induction`)** for `0 ≤ k ≤ n`. -/
lemma cv_step_induction {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hR : 0 ≤ R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K n M : ℕ} (hK : K0_param W R η ≤ K) (hn_big : CVLargeN W R η n) (hM : 2 ≤ M)
    (hRn_hi : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1) :
    ∀ k : ℕ, k ≤ n → ∀ (v : Fin M → ℝ) (st : GameState K),
      BoxReal W n M (n - k) v → BoxGame W K n R (n - k) st →
      (T_n W n M)^[k] (g_n n M) v - gameVal W K (List.replicate k (1 / (n : ℝ))) st ≤
        (6 * η + 2 * mu_param η) + (k : ℝ) * (1 / (n : ℝ)) * (8 * (C_const W R) ^ 2 * η) +
          Phi_CV η n (J := J_param W η) v st
  | 0, _, v, st, _, _ => by
    simp only [Function.iterate_zero_apply, List.replicate_zero, gameVal, Nat.cast_zero, zero_mul,
      add_zero]
    linarith [cv_terminal hη0 hη1 hn_big.1 hn_big.2.1 hM v st (J := J_param W η)]
  | k + 1, hk, v, st, hv, hst => by
    have hstep_eq : n - (k + 1) + 1 = n - k := by omega
    have htk : (n - (k + 1)) + (k + 1) = n := by omega
    have hc_nn : 0 ≤ (6 * η + 2 * mu_param η) + (k : ℝ) * (1 / (n : ℝ)) * (8 * (C_const W R) ^ 2 * η) := by
      have hmu := (mu_param_pos hη0).le
      positivity
    have hIH : ∀ (v' : Fin M → ℝ) (st' : GameState K),
        BoxReal W n M (n - (k + 1) + 1) v' → BoxGame W K n R (n - (k + 1) + 1) st' →
        (T_n W n M)^[k] (g_n n M) v' - gameVal W K (List.replicate k (1 / (n : ℝ))) st' ≤
          ((6 * η + 2 * mu_param η) + (k : ℝ) * (1 / (n : ℝ)) * (8 * (C_const W R) ^ 2 * η)) +
            Phi_CV η n (J := J_param W η) v' st' := by
      intro v' st' hv' hst'
      rw [hstep_eq] at hv' hst'
      exact cv_step_induction W hpos hR hη0 hη1 hK hn_big hM hRn_hi k (by omega) v' st' hv' hst'
    have hop := cv_one_step_operator W hpos hR hη0 hη1 hK hn_big hM htk hRn_hi hc_nn hIH hv hst
    have hcast : (((k + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) * (8 * (C_const W R) ^ 2 * η)) =
        (k : ℝ) * (1 / (n : ℝ)) * (8 * (C_const W R) ^ 2 * η) +
          (1 / (n : ℝ)) * (8 * (C_const W R) ^ 2 * η) := by
      push_cast; ring
    linarith

/-- **Finite-`n` Achievability Comparison (`U_n_le_V_KD_of_large_n`)**:
    for any `K ≥ K0_param W R η`, `M ≥ 2`, `CVLargeN W R η n`, and `|log M / n - R| ≤ η^2`,
    `U_n W n M ≤ V_KD W K n hK1 R hR + 100 * (C_const W R)^2 * η`. -/
theorem U_n_le_V_KD_of_large_n {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hR : 0 ≤ R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K n M : ℕ} (hK : K0_param W R η ≤ K) (hn_big : CVLargeN W R η n) (hM : 2 ≤ M)
    (hRn : |Real.log (M : ℝ) / (n : ℝ) - R| ≤ η ^ 2) :
    U_n W n M ≤ V_KD W K n (le_trans (K0_param_pos W R η) hK) R hR +
      100 * (C_const W R) ^ 2 * η := by
  have hK1 : 1 ≤ K := le_trans (K0_param_pos W R η) hK
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_big.1
  have hRn_hi : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1 := by
    have h1 := (abs_le.mp hRn).2
    have h2 : η ^ 2 ≤ 1 := by nlinarith
    linarith
  have hind := cv_step_induction W hpos hR hη0 hη1 hK hn_big hM hRn_hi n le_rfl
    (fun _ => 0) (initState K hK1 R hR)
    (by rw [Nat.sub_self]; exact boxReal_zero W n M)
    (by rw [Nat.sub_self]; exact boxGame_zero W K n hK1 R hR)
  have hinit := cv_initial hη0 hη1 hR hn_big.1 (hn_big.two_div_le hη0 hη1) hM
    (J_param_pos W hη0) hK1 hRn
  have hnn_cancel : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hnR.ne'
  rw [hnn_cancel, one_mul] at hind
  have hC4 : 4 ≤ C_const W R := C_const_ge_four W hR
  have hmu_le : mu_param η ≤ η := mu_param_le_eta hη0 hη1
  have hbudget : (6 * η + 2 * mu_param η) + 8 * (C_const W R) ^ 2 * η + η ≤
      100 * (C_const W R) ^ 2 * η := by
    have h9 : 9 ≤ (C_const W R) ^ 2 := by nlinarith
    nlinarith
  unfold U_n V_KD
  linarith

/-- `CVLargeN W R η n` holds eventually as `n → ∞`. -/
lemma eventually_CVLargeN {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R η : ℝ} (hR : 0 ≤ R) (hη0 : 0 < η) :
    ∀ᶠ n : ℕ in atTop, CVLargeN W R η n := by
  have hCpos : 0 < C_const W R := C_const_pos W hR
  have hβpos : 0 < beta_param η := beta_param_pos hη0
  have hμpos : 0 < mu_param η := mu_param_pos hη0
  let A_exp : ℝ := (J_param W η : ℝ) * W.L * Real.exp (2 * W.L) * (Fintype.card X : ℝ)
  let C2 : ℝ := (W.L ^ 2 + 2 * W.L) / η ^ 4 +
    (K0_param W R η : ℝ) * W.L ^ 2 / (4 * mu_param η)
  let B_tot : ℝ := A_exp / η ^ 2 + C2
  have hA_nn : 0 ≤ A_exp := by dsimp [A_exp]; have := W.L_nonneg; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp [C2]; have := W.L_nonneg; positivity
  let bound : ℝ :=
    max (max (max (1 / beta_param η) ((1 / η) * Real.log (J_param W η : ℝ) / mu_param η))
      (max (W.L / η ^ 2) ((2 * W.L + 1) / η ^ 5)))
      (B_tot / ((C_const W R) ^ 2 * η))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 bound)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_gt : max 1 bound < (n : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hn_pos : 0 < n := by exact_mod_cast (lt_trans zero_lt_one hn_gt1)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_bd : bound ≤ (n : ℝ) := (le_max_right _ _).trans hn_gt.le
  refine ⟨hn_pos, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hn_bd
  · have h1 : (1 / η) * Real.log (J_param W η : ℝ) / mu_param η ≤ (n : ℝ) :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hn_bd
    rw [div_le_iff₀ hnR]
    have h2 := (div_le_iff₀ hμpos).mp h1
    linarith
  · have h1 : W.L / η ^ 2 ≤ (n : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn_bd
    rw [div_le_iff₀ hnR]
    have h2 := (div_le_iff₀ (sq_pos_of_pos hη0)).mp h1
    linarith
  · have h1 : (2 * W.L + 1) / η ^ 5 ≤ (n : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn_bd
    rw [div_le_iff₀ (by positivity)]
    have h2 := (div_le_iff₀ (pow_pos hη0 5)).mp h1
    have hEq : η * (η ^ 4 * (n : ℝ)) = (n : ℝ) * η ^ 5 := by ring
    linarith
  · have h1 : B_tot / ((C_const W R) ^ 2 * η) ≤ (n : ℝ) := (le_max_right _ _).trans hn_bd
    have h2 : B_tot / (n : ℝ) ≤ (C_const W R) ^ 2 * η := by
      rw [div_le_iff₀ hnR]
      have h3 := (div_le_iff₀ (by positivity)).mp h1
      linarith
    -- Elementary bound `exp(-n η^2) ≤ 1 / (n η^2)` from `1 + x ≤ exp x`.
    have hexp_le : Real.exp (-(n : ℝ) * η ^ 2) ≤ 1 / ((n : ℝ) * η ^ 2) := by
      have h3 : (n : ℝ) * η ^ 2 < Real.exp ((n : ℝ) * η ^ 2) := by
        linarith [Real.add_one_le_exp ((n : ℝ) * η ^ 2)]
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) h3.le
    have hA_bd : A_exp * Real.exp (-(n : ℝ) * η ^ 2) ≤ (A_exp / η ^ 2) / (n : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_left hexp_le hA_nn
      have hEq : A_exp * (1 / ((n : ℝ) * η ^ 2)) = (A_exp / η ^ 2) / (n : ℝ) := by
        field_simp [hnR.ne', hη0.ne']
      linarith
    have hB_eq : (A_exp / η ^ 2) / (n : ℝ) + C2 / (n : ℝ) = B_tot / (n : ℝ) := by
      dsimp [B_tot]; ring
    change A_exp * Real.exp (-(n : ℝ) * η ^ 2) + C2 / (n : ℝ) ≤ (C_const W R) ^ 2 * η
    linarith

/-- **Main Theorem CV (`achievability_CV`)**:
    For any strictly positive finite DMC `W`, rate `R ≥ 0`, precision `0 < η ≤ 1/16`,
    capacity `K ≥ K0_param W R η`, and message sequence `M_n → ∞` with `(ln M_n) / n → R`:
    `∀ᶠ n in atTop, U_n W n (M n) ≤ V_KD W K n hK1 R hR + 100 * (C_const W R)^2 * η`. -/
theorem achievability_CV {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R η : ℝ} (hR : 0 ≤ R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {K : ℕ} (hK : K0_param W R η ≤ K)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    ∀ᶠ n : ℕ in atTop,
      U_n W n (M n) ≤ V_KD W K n (le_trans (K0_param_pos W R η) hK) R hR +
        100 * (C_const W R) ^ 2 * η := by
  have hev_N : ∀ᶠ n : ℕ in atTop, CVLargeN W R η n := eventually_CVLargeN W hR hη0
  have hev_M : ∀ᶠ n : ℕ in atTop, 2 ≤ M n := hM_top.eventually (Filter.eventually_ge_atTop 2)
  have hev_R : ∀ᶠ n : ℕ in atTop, |Real.log (M n : ℝ) / (n : ℝ) - R| ≤ η ^ 2 := by
    have hball : Metric.ball R (η ^ 2) ∈ 𝓝 R := Metric.ball_mem_nhds R (sq_pos_of_pos hη0)
    filter_upwards [hM_rate.eventually hball] with n hn
    change dist (Real.log (M n : ℝ) / (n : ℝ)) R < η ^ 2 at hn
    rw [Real.dist_eq] at hn
    exact hn.le
  filter_upwards [hev_N, hev_M, hev_R] with n hn_big hMn hRn
  exact U_n_le_V_KD_of_large_n W hpos hR hη0 hη1 hK hn_big hMn hRn

/-- **Clean Asymptotic Corollary (`achievability_CV_exists_K`)**:
    for every `t > 0`, there exists `K ≥ 1` such that eventually `U_n W n (M n) ≤ V_KD W K n R + t`. -/
theorem achievability_CV_exists_K {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    ∀ t : ℝ, 0 < t → ∃ (K : ℕ) (hK : 1 ≤ K),
      ∀ᶠ n : ℕ in atTop, U_n W n (M n) ≤ V_KD W K n hK R hR + t := by
  intro t ht
  have hCpos : 0 < C_const W R := C_const_pos W hR
  let η : ℝ := min (1 / 16 : ℝ) (t / (100 * (C_const W R) ^ 2))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos ht (by positivity))
  have hη1 : η ≤ 1 / 16 := min_le_left _ _
  have herr : 100 * (C_const W R) ^ 2 * η ≤ t := by
    have h1 : η ≤ t / (100 * (C_const W R) ^ 2) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 100 * (C_const W R) ^ 2)
    rwa [mul_div_cancel₀ _ (by positivity)] at h2
  refine ⟨K0_param W R η, K0_param_pos W R η, ?_⟩
  filter_upwards [achievability_CV W hpos hR hη0 hη1 le_rfl hM_top hM_rate] with n hn
  linarith

/-- **0-Indexed Corollary directly matching `RateChecks.Records.record_formula`** (`k ↦ k + 1`, `n ↦ n + 1`). -/
theorem achievability_CV_record_formula {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    ∀ t : ℝ, 0 < t → ∃ k : ℕ,
      ∀ᶠ n : ℕ in atTop,
        U_n W (n + 1) (M (n + 1)) ≤ V_KD W (k + 1) (n + 1) (Nat.succ_pos k) R hR + t := by
  intro t ht
  obtain ⟨K, hK, hev⟩ := achievability_CV_exists_K W hpos hR hM_top hM_rate t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  refine ⟨k, ?_⟩
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => hN (n + 1) (by omega)⟩

end FeedbackDMC.TrackA
