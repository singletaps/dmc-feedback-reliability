module

public import FeedbackDMC.TrackA.GridApproxCX
public import FeedbackDMC.SupportGeom
public import RateChecks.RecordLayers

/-!
# Sphere-Packing Layers, Fixed-Message Deterministic Game, and Order Reversal (CY)

Formalizes G18 Theorem CY:
1. **Layers 1 and 2 equal the sphere-packing exponent** (CY §1 Eq. (1)):
   - `V_KD_one_eq_sub_spherePacking` and `V_KD_two_eq_sub_spherePacking`:
     for all `D ≥ 1` and `R ≥ 0`, `V_{1,D}(R) = V_{2,D}(R) = R - E_sp(W, R)`.
   - `E_layer_one_eq_spherePacking` and `E_layer_two_eq_spherePacking`:
     `E^{[1]}(W, R) = E^{[2]}(W, R) = E_sp(W, R)`.
2. **Fixed `m`-message deterministic game** (Theorem P convergence & rate):
   - `msgSecondMax`, `S_msg`, `A_msg`, `B_msg`.
   - Quantitative convergence `A_msg_rate`: `|A_msg W m D + B_msg W m| ≤ L * √(2 ln m / D)`
     and `tendsto_A_msg_neg_B_msg`: `A_msg W m D → -B_msg W m`.
3. **Zero-rate layer identity** (CY §2 Eq. (2)):
   - `v_K_zero_eq_neg_B_msg`: for all `m ≥ 2`, `v_{m+1}(W, 0) = -B_msg W m`.
   - `E_layer_zero_eq_B_msg`: for all `m ≥ 2`, `E^{[m+1]}(W, 0) = B_msg W m`.
4. **Order-of-limits collapse** (CY §4 Eq. (4)):
   - `reverse_order_collapses`: `inf_{D ≥ 1} sup_{K ≥ 1} (V_{K, D}(R) + L / D) = R`.
-/

@[expose] public section

namespace FeedbackDMC.TrackA

open Finset BigOperators Filter Topology

/-! ### 1. Gallager / Sphere-Packing Bridge and CY §1 (`E^{[1]} = E^{[2]} = E_sp`) -/

lemma exp_ell_eq_rpow {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) {q : ℝ} (_hq : 0 < q) (y : Y) :
    Real.exp (ell W π q y) = (∑ a : X, π a * (W.prob a y) ^ (1 / q)) ^ q := by
  have hS : 0 < ∑ a : X, π a * (W.prob a y) ^ (1 / q) :=
    sum_pi_rpow_pos W π (fun a => hpos a y) (1 / q)
  unfold ell
  rw [Real.rpow_def_of_pos hS, mul_comm]

lemma sum_exp_ell_eq_gallagerObj {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) {q : ℝ} (hq : 0 < q) :
    ∑ y : Y, Real.exp (ell W π q y) = gallagerObj W (q - 1) π := by
  unfold gallagerObj
  have hqeq : 1 + (q - 1) = q := by ring
  rw [hqeq]
  apply Finset.sum_congr rfl
  intro y _
  exact exp_ell_eq_rpow W hpos π hq y

lemma neg_gallagerG_le_log_sum_exp_ell {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) {q : ℝ} (hq : 1 ≤ q) :
    -gallagerG W (q - 1) ≤ Real.log (∑ y : Y, Real.exp (ell W π q y)) := by
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [sum_exp_ell_eq_gallagerObj W hpos π hqp]
  unfold gallagerG
  rw [neg_neg]
  exact Real.log_le_log (gallagerZ_pos W (sub_nonneg.mpr hq)) (gallagerZ_le W (q - 1) π)

lemma exists_pi_log_sum_exp_ell_eq_neg_gallagerG {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {q : ℝ} (hq : 1 ≤ q) :
    ∃ π : Simplex X, Real.log (∑ y : Y, Real.exp (ell W π q y)) = -gallagerG W (q - 1) := by
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨π, hπ⟩ := gallagerZ_attained W (sub_nonneg.mpr hq)
  refine ⟨π, ?_⟩
  rw [sum_exp_ell_eq_gallagerObj W hpos π hqp, hπ]
  unfold gallagerG
  ring

lemma spherePackingReal_le_of_forall {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R c : ℝ} (hR : 0 ≤ R)
    (hc : ∀ ρ : ℝ, 0 ≤ ρ → gallagerG W ρ - ρ * R ≤ c) :
    spherePackingReal W R ≤ c := by
  have hc0 : 0 ≤ c := by
    have h0 := hc 0 le_rfl
    rw [gallagerG_zero W, zero_mul, sub_zero] at h0
    exact h0
  have hR0 : R0 W ≤ R := by rw [R0_pos_eq_zero W hpos]; exact hR
  have hExp : spherePackingExp W R ≤ ENNReal.ofReal c := by
    refine iSup₂_le fun ρ hρ => ENNReal.ofReal_le_ofReal (hc ρ hρ)
  rw [spherePackingExp_eq_ofReal_of_ge_R0 W hR0] at hExp
  exact (ENNReal.ofReal_le_ofReal_iff hc0).mp hExp

lemma le_spherePackingReal_of_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) :
    gallagerG W ρ - ρ * R ≤ spherePackingReal W R :=
  le_spherePackingReal W (by rw [R0_pos_eq_zero W hpos]; exact hR) hρ

/-- Direct Fenchel-dual equality at the exact derivative `b = -f_price_deriv W π Q q` (CU §1). -/
lemma F_gain_exact_dual_at {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Y)
    {q : ℝ} (hq : 1 ≤ q) :
    let b := -f_price_deriv W π Q q
    0 ≤ b ∧ b ≤ W.L ∧ F_gain W π Q b - q * b = f_price W π Q q := by
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  dsimp only
  set b := -f_price_deriv W π Q q
  have hbd := f_price_deriv_bounds W hpos π Q hqp
  have hb0 : 0 ≤ b := by dsimp [b]; linarith [hbd.2]
  have hbL : b ≤ W.L := by
    have hdiv : b ≤ W.L / q := by dsimp [b]; linarith [hbd.1, neg_div q W.L]
    exact hdiv.trans (div_le_self W.L_nonneg hq)
  have hz : f_price W π Q q + q * b ≤ 0 := by
    dsimp [b]; linarith [f_price_sub_mul_deriv_nonpos W hpos π Q hqp]
  have hs : ∀ u ≥ 1, f_price W π Q q - b * (u - q) ≤ f_price W π Q u := by
    intro u hu; dsimp [b]
    linarith [f_price_tangent_le W hpos π Q hqp (lt_of_lt_of_le zero_lt_one hu)]
  refine ⟨hb0, hbL, ?_⟩
  exact RateChecks.Records.gain_support W.L_nonneg
    (fun u hu => (f_price_bounds W hpos π Q (lt_of_lt_of_le zero_lt_one hu)).1)
    hb0 hq hz hs

/-- In capacity `K = 2`, at least one cloud leaves at most one atom, so `atomPairs` is empty. -/
private lemma atomPairs_empty_of_two (st : GameState 2) : atomPairs st = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hmem := (Finset.mem_filter.mp hp).2
  obtain ⟨k, hk⟩ := st.exists_cloud_idx
  have hki : k ≠ p.1 := by intro heq; rw [heq, hmem.2.1] at hk; exact Bool.noConfusion hk
  have hkj : k ≠ p.2 := by intro heq; rw [heq, hmem.2.2] at hk; exact Bool.noConfusion hk
  let s : Finset (Fin st.recs.length) := {p.1, p.2, k}
  have hcard3 : s.card = 3 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hkj.symm]
    · simp [hmem.1, hki.symm]
  have hle : s.card ≤ st.recs.length := by
    simpa [Fintype.card_fin] using Finset.card_le_univ s
  have hlen := st.len_le
  omega

private lemma terminalVal_eq_cloudMax_of_two (st : GameState 2) : terminalVal st = cloudMax st := by
  unfold terminalVal secondMax
  rw [atomPairs_empty_of_two st]
  simp

/-- Weighted cloud potential `max_{cloud i} (x_i + q * r_i)` for CY §1 upper bound. -/
private noncomputable def cloudPot (q : ℝ) {K : ℕ} (st : GameState K) : ℝ :=
  (cloudIndices st).sup' (cloudIndices_nonempty st) (fun i => (st.recs[i]).score + q * (st.recs[i]).rate)

private lemma gameVal_two_le_cloudPot {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {q : ℝ} (hq : 1 ≤ q) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) → ∀ (st : GameState 2),
      gameVal W 2 hs st ≤ cloudPot q st - hs.sum * gallagerG W (q - 1)
  | [], _, st => by
    simp only [gameVal, List.sum_nil, zero_mul, sub_zero]
    rw [terminalVal_eq_cloudMax_of_two st]
    unfold cloudMax cloudPot
    rw [Finset.sup'_le_iff]
    intro i hi
    have hci : (st.recs[i]).isCloud = true := (Finset.mem_filter.mp hi).2
    have hle := Finset.le_sup' (f := fun j : Fin st.recs.length => (st.recs[j]).score + q * (st.recs[j]).rate) hi
    cases h : st.recs[i] with
    | cloud x r =>
      have hr := st.rate_nonneg_of_get i h
      rw [h] at hle
      dsimp [Record.upperVal, Record.score, Record.rate] at hle ⊢
      nlinarith
    | atom _ => simp [h, Record.isCloud] at hci
  | h :: hs, hnn, st => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have ih := gameVal_two_le_cloudPot W hpos hq hs hhs
    have hbdd := gameVal_step_bdd W hpos 2 hh hhs st
    obtain ⟨πq, hπq⟩ := exists_pi_log_sum_exp_ell_eq_neg_gallagerG W hpos hq
    obtain ⟨x₀⟩ := ‹Nonempty X›
    unfold gameVal stepVal
    apply ciSup_le
    intro reorg
    let assign : MinAssign X reorg.next := ⟨fun _ => πq, fun _ => x₀⟩
    refine (ciInf_le (hbdd.2.1 reorg) assign).trans ?_
    apply ciSup_le
    intro upd
    have hih := ih upd.next
    have hpot_reorg : cloudPot q reorg.next ≤ cloudPot q st := by
      unfold cloudPot
      rw [Finset.sup'_le_iff]
      intro j hj
      have hcj : (reorg.next.recs[j]).isCloud = true := (Finset.mem_filter.mp hj).2
      have hvr := reorg.valid j
      cases h1 : reorg.next.recs[j] with
      | cloud x' r' =>
        cases h0 : st.recs[reorg.parent j] with
        | cloud x r =>
          simp only [h1, h0] at hvr
          rcases hvr with ⟨rfl, rfl⟩
          have hp_mem : reorg.parent j ∈ cloudIndices st := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change (st.recs[reorg.parent j]).isCloud = true; rw [h0]; rfl
          have hsup := Finset.le_sup' (f := fun i : Fin st.recs.length =>
            (st.recs[i]).score + q * (st.recs[i]).rate) hp_mem
          rw [h0] at hsup
          dsimp [Record.score, Record.rate] at hsup ⊢
          exact hsup
        | atom _ => simp [h1, h0] at hvr
      | atom _ => simp [h1, Record.isCloud] at hcj
    have hpot_upd : h * entropy upd.Q + cloudPot q upd.next ≤
        cloudPot q reorg.next - h * gallagerG W (q - 1) := by
      rw [← le_sub_iff_add_le']
      unfold cloudPot
      rw [Finset.sup'_le_iff]
      intro j hj
      have hcj : (upd.next.recs[j]).isCloud = true := (Finset.mem_filter.mp hj).2
      have hvu := upd.valid j
      cases h1 : upd.next.recs[j] with
      | cloud x' r' =>
        cases h0 : reorg.next.recs[upd.parent j] with
        | cloud x r =>
          simp only [h1, h0, assign] at hvu
          rcases hvu with ⟨hb0, _, _, hx', hr'⟩
          have hp_mem : upd.parent j ∈ cloudIndices reorg.next := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change (reorg.next.recs[upd.parent j]).isCloud = true; rw [h0]; rfl
          have hsup := Finset.le_sup' (f := fun i : Fin reorg.next.recs.length =>
            (reorg.next.recs[i]).score + q * (reorg.next.recs[i]).rate) hp_mem
          rw [h0] at hsup
          have htest := F_gain_test W hpos πq upd.Q hq hb0
          have hgibbs : entropy upd.Q + f_price W πq upd.Q q ≤ -gallagerG W (q - 1) := by
            rw [← hπq]; exact gibbs_variational_le (fun y => ell W πq q y) upd.Q
          have hstep := RateChecks.Records.sphere_step (x := x) (r := r) htest hgibbs hh
          dsimp [Record.score, Record.rate] at hsup ⊢
          rw [hx', hr']
          linarith
        | atom _ => simp [h1, h0] at hvu
      | atom _ => simp [h1, Record.isCloud] at hcj
    simp only [List.sum_cons]
    linarith

/-- CY §1 upper bound: for `D ≥ 1` and `R ≥ 0`, `V_{2, D}(R) ≤ R - E_sp(W, R)`. -/
theorem V_KD_two_le_sub_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {D : ℕ} (hD : 1 ≤ D) (R : ℝ) (hR : 0 ≤ R) :
    V_KD W 2 D (by norm_num) R hR ≤ R - spherePackingReal W R := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsum : (List.replicate D ((1 : ℝ) / (D : ℝ))).sum = 1 := by
    rw [List.sum_replicate, nsmul_eq_mul]; exact mul_one_div_cancel hDpos.ne'
  suffices hsp : spherePackingReal W R ≤ R - V_KD W 2 D (by norm_num) R hR by linarith
  apply spherePackingReal_le_of_forall W hpos hR
  intro ρ hρ
  let q : ℝ := 1 + ρ
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have h := gameVal_two_le_cloudPot W hpos hq (List.replicate D (1 / (D : ℝ)))
    (replicate_nonneg D) (initState 2 (by norm_num) R hR)
  let st0 := initState 2 (by norm_num) R hR
  have hpot0 : cloudPot q st0 = q * R := by
    unfold cloudPot
    have hmem : (⟨0, by simp [st0, initState]⟩ : Fin st0.recs.length) ∈ cloudIndices st0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      have hi : i = ⟨0, by simp [st0, initState]⟩ :=
        Fin.ext (by have := i.2; simp [st0, initState] at this; dsimp; omega)
      subst hi; simp [st0, initState, Record.score, Record.rate]
    · have hle := Finset.le_sup' (f := fun j : Fin st0.recs.length =>
        (st0.recs[j]).score + q * (st0.recs[j]).rate) hmem
      have hval : (st0.recs[(⟨0, by simp [st0, initState]⟩ : Fin st0.recs.length)]).score +
          q * (st0.recs[(⟨0, by simp [st0, initState]⟩ : Fin st0.recs.length)]).rate = q * R := by
        simp [st0, initState, Record.score, Record.rate]
      linarith
  unfold V_KD
  rw [hsum, one_mul, hpot0] at h
  have hqsub : q - 1 = ρ := by dsimp [q]; ring
  rw [hqsub] at h
  dsimp [q] at h
  linarith

/-- Single-step Max response for CY §1 lower bound: for any `π` and `R ≥ 0`, there exist `Q` and
    `b ∈ [0, min W.L R]` with `H(Q) + F_gain(π, Q, b) - b ≥ -E_sp(W, R)`. -/
private lemma exists_sphere_max_response {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (π : Simplex X) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (Q : Simplex Y) (b : ℝ), 0 ≤ b ∧ b ≤ W.L ∧ b ≤ R ∧
      -spherePackingReal W R ≤ entropy Q + F_gain W π Q b - b := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · -- Zero-rate case `R = 0`: take `b = 0` and Boltzmann `Q` for `ell_inf W π`.
    obtain ⟨Q, hQ⟩ := gibbs_variational_attained (ell_inf W π)
    refine ⟨Q, 0, le_rfl, W.L_nonneg, le_rfl, ?_⟩
    rw [F_gain_zero W hpos π Q, sub_zero]
    have hinf_eq : ∑ y : Y, Q y * ell_inf W π y = f_inf W π Q := rfl
    rw [← hinf_eq, hQ]
    -- Show `-spherePackingReal W 0 ≤ log ∑ exp(ell_inf W π y)` by taking `q → ∞`.
    by_contra hlt
    push Not at hlt
    set ε := -spherePackingReal W 0 - Real.log (∑ y : Y, Real.exp (ell_inf W π y))
    have hε : 0 < ε := sub_pos.mpr hlt
    let q : ℝ := max 1 (W.L ^ 2 / ε)
    have hq1 : 1 ≤ q := le_max_left _ _
    have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have hsum_le : ∑ y : Y, Real.exp (ell W π q y) ≤
        Real.exp (W.L ^ 2 / (2 * q)) * ∑ y : Y, Real.exp (ell_inf W π y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro y _
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [ell_sub_ell_inf_le W hpos π hqp y])
    have hpos_inf : 0 < ∑ y : Y, Real.exp (ell_inf W π y) :=
      Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
    have hpos_q : 0 < ∑ y : Y, Real.exp (ell W π q y) :=
      Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
    have hlog := Real.log_le_log hpos_q hsum_le
    rw [Real.log_mul (Real.exp_pos _).ne' hpos_inf.ne', Real.log_exp] at hlog
    have hgal := neg_gallagerG_le_log_sum_exp_ell W hpos π hq1
    have hsp := le_spherePackingReal_of_pos W hpos le_rfl (sub_nonneg.mpr hq1)
    rw [mul_zero, sub_zero] at hsp
    have hq_ge : W.L ^ 2 / ε ≤ q := le_max_right _ _
    have hq_err : W.L ^ 2 / (2 * q) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := (div_le_iff₀ hε).mp hq_ge; linarith
    linarith
  · -- Positive-rate case `R > 0`: minimize `φ(q) = ln ∑ exp(ell W π q y) + (q - 1) * R` on `[1, M]`.
    let S : ℝ → ℝ := fun q => ∑ y : Y, Real.exp (ell W π q y)
    let Λ : ℝ → ℝ := fun q => Real.log (S q)
    let φ : ℝ → ℝ := fun q => Λ q + (q - 1) * R
    have hS_pos : ∀ q, 0 < S q := fun q =>
      Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
    let Qboltz : ℝ → Simplex Y := fun q =>
      { val := fun y => Real.exp (ell W π q y) / S q
        nonneg := fun y => div_nonneg (Real.exp_pos _).le (hS_pos q).le
        sum_eq_one := by rw [← Finset.sum_div, div_self (hS_pos q).ne'] }
    have hφ_deriv : ∀ q > 0, HasDerivAt φ (f_price_deriv W π (Qboltz q) q + R) q := by
      intro q hq
      have hS_d : HasDerivAt S (∑ y : Y, Real.exp (ell W π q y) * ell_deriv W π y q) q := by
        simpa [S] using HasDerivAt.fun_sum (u := Finset.univ)
          (fun y _ => (ell_hasDerivAt W π (fun a => hpos a y) hq).exp)
      have hΛ_d : HasDerivAt Λ (f_price_deriv W π (Qboltz q) q) q := by
        have h := hS_d.log (hS_pos q).ne'
        convert h using 1
        unfold f_price_deriv
        dsimp [Qboltz]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro y _; ring
      have hlin : HasDerivAt (fun u : ℝ => (u - 1) * R) R q := by
        simpa using ((hasDerivAt_id q).sub_const 1).mul_const R
      exact hΛ_d.fun_add hlin
    have hΛ_bd : ∀ q ≥ 1, -W.L ≤ Λ q ∧ Λ q ≤ Real.log (Fintype.card Y : ℝ) := by
      intro q hq
      have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
      constructor
      · obtain ⟨y₀⟩ := ‹Nonempty Y›
        have hlo : Real.exp (-W.L) ≤ S q :=
          (Real.exp_le_exp.mpr (ell_bounds W hpos π hqp y₀).1).trans
            (Finset.single_le_sum (fun y _ => (Real.exp_pos _).le) (Finset.mem_univ y₀))
        have hlog := Real.log_le_log (Real.exp_pos _) hlo
        rwa [Real.log_exp] at hlog
      · apply Real.log_le_log (hS_pos q)
        calc S q ≤ ∑ _y : Y, (1 : ℝ) :=
              Finset.sum_le_sum (fun y _ => Real.exp_le_one_iff.mpr (ell_bounds W hpos π hqp y).2)
          _ = (Fintype.card Y : ℝ) := by simp
    let M : ℝ := 1 + (W.L + Real.log (Fintype.card Y : ℝ) + 1) / R
    have hYlog_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    have hM_gt : 1 < M := by
      dsimp [M]
      have : 0 < (W.L + Real.log (Fintype.card Y : ℝ) + 1) / R :=
        div_pos (by linarith [W.L_nonneg]) hRpos
      linarith
    have hcont : ContinuousOn φ (Set.Icc 1 M) := by
      intro q hq
      exact (hφ_deriv q (lt_of_lt_of_le zero_lt_one hq.1)).continuousAt.continuousWithinAt
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨1, Set.left_mem_Icc.mpr hM_gt.le⟩ hcont
    have hq₀_lt_M : q₀ < M := by
      have h1_le : φ q₀ ≤ φ 1 := hq₀_min (Set.left_mem_Icc.mpr hM_gt.le)
      have hφ1 : φ 1 ≤ Real.log (Fintype.card Y : ℝ) := by
        dsimp [φ]; linarith [(hΛ_bd 1 le_rfl).2]
      have hφM : Real.log (Fintype.card Y : ℝ) + 1 ≤ φ M := by
        dsimp [φ]
        have hMsub : (M - 1) * R = W.L + Real.log (Fintype.card Y : ℝ) + 1 := by
          dsimp [M]; field_simp [hRpos.ne']; ring
        linarith [(hΛ_bd M hM_gt.le).1, hMsub]
      by_contra hge
      push Not at hge
      have hEq : q₀ = M := le_antisymm hq₀_mem.2 hge
      rw [hEq] at h1_le
      linarith
    have hq₀_pos : 0 < q₀ := lt_of_lt_of_le zero_lt_one hq₀_mem.1
    let Q := Qboltz q₀
    let b := -f_price_deriv W π Q q₀
    have hdual := F_gain_exact_dual_at W hpos π Q hq₀_mem.1
    have hcond : b ≤ R ∧ (q₀ = 1 ∨ b = R) := by
      rcases eq_or_lt_of_le hq₀_mem.1 with hq1 | hq1_lt
      · -- Boundary minimum at `q₀ = 1`: right derivative `φ'(1) ≥ 0`, so `b ≤ R`.
        have hd : HasDerivAt φ (f_price_deriv W π Q q₀ + R) q₀ := hφ_deriv q₀ hq₀_pos
        have hslope : Tendsto (fun t : ℝ => (φ (q₀ + t) - φ q₀) / t) (𝓝[>] 0)
            (𝓝 (f_price_deriv W π Q q₀ + R)) := by
          have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd
          have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ hx => ne_of_gt hx)
          simpa [smul_eq_mul, inv_mul_eq_div] using h1.mono_left hmono
        have hnn : 0 ≤ f_price_deriv W π Q q₀ + R := by
          apply ge_of_tendsto hslope
          filter_upwards [Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hq₀_lt_M)))] with t ht
          have ht1 : 0 < t := ht.1
          have ht2 : t < M - q₀ := ht.2
          have hmem : q₀ + t ∈ Set.Icc 1 M := ⟨by linarith [hq₀_mem.1], by linarith⟩
          exact div_nonneg (sub_nonneg.mpr (hq₀_min hmem)) ht1.le
        exact ⟨by dsimp [b]; linarith, Or.inl hq1.symm⟩
      · -- Interior minimum at `q₀ ∈ (1, M)`: `φ'(q₀) = 0`, so `b = R`.
        have hloc : IsLocalMin φ q₀ :=
          hq₀_min.isLocalMin (Icc_mem_nhds hq1_lt hq₀_lt_M)
        have hzero : f_price_deriv W π Q q₀ + R = 0 := hloc.hasDerivAt_eq_zero (hφ_deriv q₀ hq₀_pos)
        exact ⟨by dsimp [b]; linarith, Or.inr (by dsimp [b]; linarith)⟩
    have hgibbs_eq : entropy Q + f_price W π Q q₀ = Λ q₀ := by
      unfold entropy f_price
      have hterm : ∀ y : Y, Q y * Real.log (Q y) = Q y * ell W π q₀ y - Q y * Λ q₀ := by
        intro y
        dsimp [Q, Qboltz, Λ]
        rw [Real.log_div (Real.exp_pos _).ne' (hS_pos q₀).ne', Real.log_exp, mul_sub]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_eq_one, one_mul]
      ring
    have hinter := RateChecks.Records.interior_response (H := entropy Q) (R := R) hdual.2.2 hcond.2
    have hgal := neg_gallagerG_le_log_sum_exp_ell W hpos π hq₀_mem.1
    have hsp := le_spherePackingReal_of_pos W hpos hR (sub_nonneg.mpr hq₀_mem.1)
    refine ⟨Q, b, hdual.1, hdual.2.1, hcond.1, ?_⟩
    dsimp [Λ, S] at hgibbs_eq
    linarith

private lemma spherePacking_le_gameVal_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {R : ℝ} (hR : 0 ≤ R) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) →
      ∀ (x r : ℝ) (hr : 0 ≤ r), hs.sum * R ≤ r →
        let st : GameState 1 :=
          ⟨[Record.cloud x r], by simp, by simp, ⟨_, List.mem_singleton_self _, rfl⟩,
            by intro x0 r0 hm; cases List.mem_singleton.mp hm; exact hr⟩
        x + r - hs.sum * spherePackingReal W R ≤ gameVal W 1 hs st
  | [], _, x, r, hr, _ => by
    simp only [gameVal, List.sum_nil, zero_mul, sub_zero]
    let st : GameState 1 :=
      ⟨[Record.cloud x r], by simp, by simp, ⟨_, List.mem_singleton_self _, rfl⟩,
        by intro x0 r0 hm; cases List.mem_singleton.mp hm; exact hr⟩
    exact le_terminalVal_of_cloud st ⟨0, by simp [st]⟩ rfl
  | h :: hs, hnn, x, r, hr, hbudget => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ u ∈ hs, 0 ≤ u := fun u hu => hnn u (List.mem_cons_of_mem h hu)
    have ih := spherePacking_le_gameVal_one W hpos hR hs hhs
    let st : GameState 1 :=
      ⟨[Record.cloud x r], by simp, by simp, ⟨_, List.mem_singleton_self _, rfl⟩,
        by intro x0 r0 hm; cases List.mem_singleton.mp hm; exact hr⟩
    have hbdd := gameVal_step_bdd W hpos 1 hh hhs st
    unfold gameVal stepVal
    refine le_trans ?_ (le_ciSup hbdd.2.2 (ReorgMove.id st))
    apply le_ciInf
    intro assign
    let π := assign.cloudDist ⟨0, by simp [ReorgMove.id, st]⟩
    obtain ⟨Q, b, hb0, hbL, hbR, hresp⟩ := exists_sphere_max_response W hpos π hR
    have hs_sum_nn : 0 ≤ hs.sum := List.sum_nonneg hhs
    have hrem_budget : hs.sum * R ≤ r - h * b := by
      simp only [List.sum_cons] at hbudget
      nlinarith
    have hr' : 0 ≤ r - h * b := le_trans (mul_nonneg hs_sum_nn hR) hrem_budget
    have hhb_le : h * b ≤ r := by linarith
    let nextSt : GameState 1 :=
      ⟨[Record.cloud (x + h * F_gain W π Q b) (r - h * b)], by simp, by simp,
        ⟨_, List.mem_singleton_self _, rfl⟩,
        by intro x0 r0 hm; cases List.mem_singleton.mp hm; exact hr'⟩
    let upd : UpdateMove W 1 h (ReorgMove.id st).next assign :=
      { Q := Q
        next := nextSt
        parent := fun _ => ⟨0, by simp [ReorgMove.id, st]⟩
        spend := fun _ => b
        valid := fun j => by
          have hj : j = ⟨0, by simp [nextSt]⟩ :=
            Fin.ext (by have hlen : nextSt.recs.length = 1 := rfl; have := j.2; dsimp; omega)
          subst hj
          exact ⟨hb0, hbL, hhb_le, rfl, rfl⟩
        atom_inj := fun j₁ j₂ hat _ => by
          simp [ReorgMove.id, st, Record.isCloud] at hat }
    have hsup := le_ciSup (hbdd.1 (ReorgMove.id st) assign) upd
    have hih := ih (x + h * F_gain W π Q b) (r - h * b) hr' hrem_budget
    have hmul := mul_le_mul_of_nonneg_left hresp hh
    simp only [List.sum_cons]
    linarith

/-- CY §1 lower bound: for `D ≥ 1` and `R ≥ 0`, `R - E_sp(W, R) ≤ V_{1, D}(R)`. -/
theorem sub_spherePacking_le_V_KD_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {D : ℕ} (hD : 1 ≤ D) (R : ℝ) (hR : 0 ≤ R) :
    R - spherePackingReal W R ≤ V_KD W 1 D le_rfl R hR := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsum : (List.replicate D ((1 : ℝ) / (D : ℝ))).sum = 1 := by
    rw [List.sum_replicate, nsmul_eq_mul]; exact mul_one_div_cancel hDpos.ne'
  have h := spherePacking_le_gameVal_one W hpos hR (List.replicate D (1 / (D : ℝ)))
    (replicate_nonneg D) 0 R hR (by rw [hsum, one_mul])
  rw [hsum, one_mul, zero_add] at h
  exact h

/-- **CY §1 Eq. (1)**: for all `D ≥ 1` and `R ≥ 0`, `V_{1,D}(R) = R - E_sp(W, R)`. -/
theorem V_KD_one_eq_sub_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {D : ℕ} (hD : 1 ≤ D) (R : ℝ) (hR : 0 ≤ R) :
    V_KD W 1 D le_rfl R hR = R - spherePackingReal W R :=
  le_antisymm
    ((V_KD_mono_K W hpos le_rfl (by norm_num : 1 ≤ 2) D R hR).trans
      (V_KD_two_le_sub_spherePacking W hpos hD R hR))
    (sub_spherePacking_le_V_KD_one W hpos hD R hR)

/-- **CY §1 Eq. (1)**: for all `D ≥ 1` and `R ≥ 0`, `V_{2,D}(R) = R - E_sp(W, R)`. -/
theorem V_KD_two_eq_sub_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {D : ℕ} (hD : 1 ≤ D) (R : ℝ) (hR : 0 ≤ R) :
    V_KD W 2 D (by norm_num) R hR = R - spherePackingReal W R :=
  le_antisymm
    (V_KD_two_le_sub_spherePacking W hpos hD R hR)
    ((sub_spherePacking_le_V_KD_one W hpos hD R hR).trans
      (V_KD_mono_K W hpos le_rfl (by norm_num : 1 ≤ 2) D R hR))

theorem v_K_one_eq_sub_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    v_K W 1 le_rfl R hR = R - spherePackingReal W R := by
  have h1 := tendsto_V_KD_succ_v_K W hpos 1 le_rfl R hR
  have h2 : Tendsto (fun d : ℕ => V_KD W 1 (d + 1) le_rfl R hR) atTop
      (𝓝 (R - spherePackingReal W R)) := by
    have hconst : (fun d : ℕ => V_KD W 1 (d + 1) le_rfl R hR) =
        fun _ => R - spherePackingReal W R := by
      funext d; exact V_KD_one_eq_sub_spherePacking W hpos (Nat.succ_pos d) R hR
    rw [hconst]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

theorem v_K_two_eq_sub_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    v_K W 2 (by norm_num) R hR = R - spherePackingReal W R := by
  have h1 := tendsto_V_KD_succ_v_K W hpos 2 (by norm_num) R hR
  have h2 : Tendsto (fun d : ℕ => V_KD W 2 (d + 1) (by norm_num) R hR) atTop
      (𝓝 (R - spherePackingReal W R)) := by
    have hconst : (fun d : ℕ => V_KD W 2 (d + 1) (by norm_num) R hR) =
        fun _ => R - spherePackingReal W R := by
      funext d; exact V_KD_two_eq_sub_spherePacking W hpos (Nat.succ_pos d) R hR
    rw [hconst]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

/-- **CY §1 Main Result**: `E^{[1]}(W, R) = E_sp(W, R)`. -/
theorem E_layer_one_eq_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    E_layer W 1 le_rfl R hR = spherePackingReal W R := by
  unfold E_layer
  rw [v_K_one_eq_sub_spherePacking W hpos R hR]
  ring

/-- **CY §1 Main Result**: `E^{[2]}(W, R) = E_sp(W, R)`. -/
theorem E_layer_two_eq_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    E_layer W 2 (by norm_num) R hR = spherePackingReal W R := by
  unfold E_layer
  rw [v_K_two_eq_sub_spherePacking W hpos R hR]
  ring

/-! ### 2. Fixed `m`-Message Deterministic Game (`S_msg`, `A_msg`, `B_msg`) -/

/-- Sort-free second-largest coordinate of `z : Fin m → ℝ` (`0` if `m < 2`). -/
noncomputable def msgSecondMax (m : ℕ) (z : Fin m → ℝ) : ℝ :=
  if h : 2 ≤ m then
    (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).sup'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
      (fun p => min (z p.1) (z p.2))
  else 0

lemma le_msgSecondMax {m : ℕ} (hm : 2 ≤ m) (z : Fin m → ℝ) {i j : Fin m} (hne : i ≠ j) :
    min (z i) (z j) ≤ msgSecondMax m z := by
  unfold msgSecondMax
  simp only [hm, ↓reduceDIte]
  exact Finset.le_sup' (f := fun p : Fin m × Fin m => min (z p.1) (z p.2))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne⟩)

lemma msgSecondMax_le_iff {m : ℕ} (hm : 2 ≤ m) (z : Fin m → ℝ) (M : ℝ) :
    msgSecondMax m z ≤ M ↔ ∀ i j : Fin m, i ≠ j → min (z i) (z j) ≤ M := by
  constructor
  · intro h i j hne
    exact (le_msgSecondMax hm z hne).trans h
  · intro h
    unfold msgSecondMax
    simp only [hm, ↓reduceDIte]
    exact Finset.sup'_le _ _ (fun p hp => h p.1 p.2 (Finset.mem_filter.mp hp).2)

/-- 1-Lipschitzness in `ℓ_∞` for functions `(Fin m → ℝ) → ℝ`. -/
def MsgLip (m : ℕ) (f : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin m → ℝ, ∀ d : ℝ, (∀ i : Fin m, |x i - y i| ≤ d) → |f x - f y| ≤ d

lemma msgSecondMax_lip {m : ℕ} (hm : 2 ≤ m) : MsgLip m (msgSecondMax m) := by
  have hone : ∀ x y : Fin m → ℝ, ∀ d : ℝ, (∀ i, x i ≤ y i + d) →
      msgSecondMax m x ≤ msgSecondMax m y + d := by
    intro x y d hxy
    rw [msgSecondMax_le_iff hm]
    intro i j hne
    have hmin : min (x i) (x j) ≤ min (y i) (y j) + d := by
      rw [← min_add_add_right]
      exact min_le_min (hxy i) (hxy j)
    linarith [le_msgSecondMax hm y hne]
  intro x y d hxy
  rw [abs_le]
  have h1 := hone x y d (fun i => by linarith [(abs_le.mp (hxy i)).2])
  have h2 := hone y x d (fun i => by linarith [(abs_le.mp (hxy i)).1])
  constructor <;> linarith

lemma msgLip_add_const {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : MsgLip m f) (c : ℝ) :
    MsgLip m (fun z => f z + c) := by
  intro x y d hxy
  simpa using hf x y d hxy

lemma msgLip_affine {m : ℕ} (p : Simplex (Fin m)) (x₀ : Fin m → ℝ) (c : ℝ) :
    MsgLip m (fun z => (∑ i : Fin m, p i * (z i - x₀ i)) + c) := by
  intro x y d hxy
  have hdiff : ((∑ i : Fin m, p i * (x i - x₀ i)) + c) -
      ((∑ i : Fin m, p i * (y i - x₀ i)) + c) = ∑ i : Fin m, p i * (x i - y i) := by
    have : ∀ i : Fin m, p i * (x i - x₀ i) - p i * (y i - x₀ i) = p i * (x i - y i) :=
      fun i => by ring
    linarith [Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun i : Fin m => p i * (x i - x₀ i)) (g := fun i : Fin m => p i * (y i - x₀ i)),
      Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => this i)]
  rw [hdiff]
  calc |∑ i : Fin m, p i * (x i - y i)|
      ≤ ∑ i : Fin m, |p i * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, p i * d := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul, abs_of_nonneg (p.nonneg i)]
        exact mul_le_mul_of_nonneg_left (hxy i) (p.nonneg i)
    _ = d := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

/-- Single-step operator of the fixed-`m`-message deterministic game (CY §2 / Theorem P). -/
noncomputable def S_msg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (m : ℕ) (h : ℝ) (V : (Fin m → ℝ) → ℝ) (z : Fin m → ℝ) : ℝ :=
  ⨅ (a : Fin m → X), ⨆ (Q : Simplex Y),
    h * entropy Q + V (fun i => z i + h * ∑ y : Y, Q y * Real.log (W.prob (a i) y))

/-- Multi-step list version of the fixed-`m`-message deterministic game. -/
noncomputable def msgGameVal {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (m : ℕ) : List ℝ → (Fin m → ℝ) → ℝ
  | [], z => msgSecondMax m z
  | h :: hs, z => S_msg W m h (msgGameVal W m hs) z

/-- Uniform `D`-step value `A_{m, D}(W)` of the fixed-`m`-message deterministic game. -/
noncomputable def A_msg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (m D : ℕ) : ℝ :=
  (S_msg W m (1 / (D : ℝ)))^[D] (msgSecondMax m) (fun _ => 0)

/-- Limit exponent `B_m(W) = -lim_{D → ∞} A_{m, D}(W)` of the fixed-`m`-message game. -/
noncomputable def B_msg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (m : ℕ) : ℝ :=
  -limUnder atTop (fun D : ℕ => A_msg W m D)

lemma msgGameVal_replicate {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (m : ℕ) (h : ℝ) :
    ∀ (k : ℕ) (z : Fin m → ℝ),
      msgGameVal W m (List.replicate k h) z = (S_msg W m h)^[k] (msgSecondMax m) z
  | 0, _ => rfl
  | k + 1, z => by
    simp only [List.replicate_succ, msgGameVal, Function.iterate_succ_apply']
    congr 1
    funext w
    exact msgGameVal_replicate W m h k w

lemma S_msg_step_bdd {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {V : (Fin m → ℝ) → ℝ} (hV : MsgLip m V) (z : Fin m → ℝ) :
    (∀ a : Fin m → X, BddAbove (Set.range (fun Q : Simplex Y =>
      h * entropy Q + V (fun i => z i + h * ∑ y : Y, Q y * Real.log (W.prob (a i) y))))) ∧
    BddBelow (Set.range (fun a : Fin m → X =>
      ⨆ Q : Simplex Y,
        h * entropy Q + V (fun i => z i + h * ∑ y : Y, Q y * Real.log (W.prob (a i) y)))) := by
  have hterm : ∀ (a : Fin m → X) (Q : Simplex Y),
      V z - h * W.L ≤ h * entropy Q + V (fun i => z i + h * ∑ y : Y, Q y * Real.log (W.prob (a i) y)) ∧
      h * entropy Q + V (fun i => z i + h * ∑ y : Y, Q y * Real.log (W.prob (a i) y)) ≤
        V z + h * (W.L + Real.log (Fintype.card Y : ℝ)) := by
    intro a Q
    have hdisp : ∀ i : Fin m, |(z i + h * ∑ y : Y, Q y * Real.log (W.prob (a i) y)) - z i| ≤ h * W.L := by
      intro i
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hh]
      apply mul_le_mul_of_nonneg_left _ hh
      rw [abs_le]
      constructor
      · calc -W.L = ∑ y : Y, Q y * (-W.L) := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos _ y)) (Q.nonneg y))
      · exact (Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y) (W.log_prob_le_zero _ y))).trans W.L_nonneg
    have hlip := abs_le.mp (hV _ z (h * W.L) hdisp)
    have he0 := entropy_nonneg Q
    have he1 := entropy_le_log_card Q
    constructor <;> nlinarith
  have : Nonempty (Simplex Y) := ⟨Simplex.uniform⟩
  refine ⟨fun a => ⟨V z + h * (W.L + Real.log (Fintype.card Y : ℝ)),
      by rintro _ ⟨Q, rfl⟩; exact (hterm a Q).2⟩, ?_⟩
  refine ⟨V z - h * W.L, ?_⟩
  rintro _ ⟨a, rfl⟩
  have hbu : BddAbove (Set.range (fun Q : Simplex Y =>
      h * entropy Q + V (fun i => z i + h * ∑ y : Y, Q y * Real.log (W.prob (a i) y)))) :=
    ⟨V z + h * (W.L + Real.log (Fintype.card Y : ℝ)), by rintro _ ⟨Q, rfl⟩; exact (hterm a Q).2⟩
  exact (hterm a Simplex.uniform).1.trans (le_ciSup hbu Simplex.uniform)

lemma S_msg_lip {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {V : (Fin m → ℝ) → ℝ} (hV : MsgLip m V) : MsgLip m (S_msg W m h V) := by
  have hone : ∀ x y : Fin m → ℝ, ∀ d : ℝ, (∀ i, |x i - y i| ≤ d) →
      S_msg W m h V x ≤ S_msg W m h V y + d := by
    intro x y d hxy
    have hbx := S_msg_step_bdd W hpos hh hV x
    have hby := S_msg_step_bdd W hpos hh hV y
    unfold S_msg
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro a
    rw [sub_le_iff_le_add]
    have : Nonempty (Simplex Y) := ⟨Simplex.uniform⟩
    refine (ciInf_le hbx.2 a).trans ?_
    apply ciSup_le
    intro Q
    have hle := le_ciSup (hby.1 a) Q
    have hlip := (abs_le.mp (hV
      (fun i => x i + h * ∑ u : Y, Q u * Real.log (W.prob (a i) u))
      (fun i => y i + h * ∑ u : Y, Q u * Real.log (W.prob (a i) u)) d
      (fun i => by simpa [add_sub_add_right_eq_sub] using hxy i))).2
    linarith
  intro x y d hxy
  rw [abs_le]
  have h1 := hone x y d hxy
  have h2 := hone y x d (fun i => by rw [abs_sub_comm]; exact hxy i)
  constructor <;> linarith

lemma S_msg_iter_lip {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {V : (Fin m → ℝ) → ℝ} (hV : MsgLip m V) : ∀ k : ℕ, MsgLip m ((S_msg W m h)^[k] V)
  | 0 => hV
  | k + 1 => by
    rw [Function.iterate_succ']
    exact S_msg_lip W hpos hh (S_msg_iter_lip W hpos hh hV k)

lemma S_msg_local_mono {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {f g : (Fin m → ℝ) → ℝ} (hf : MsgLip m f) (hg : MsgLip m g) (z : Fin m → ℝ)
    (hfg : ∀ u : Fin m → ℝ, (∀ i, -h * W.L ≤ u i ∧ u i ≤ 0) → f (z + u) ≤ g (z + u)) :
    S_msg W m h f z ≤ S_msg W m h g z := by
  have hbf := S_msg_step_bdd W hpos hh hf z
  have hbg := S_msg_step_bdd W hpos hh hg z
  unfold S_msg
  apply le_ciInf
  intro a
  have : Nonempty (Simplex Y) := ⟨Simplex.uniform⟩
  refine (ciInf_le hbf.2 a).trans ?_
  apply ciSup_le
  intro Q
  have hle := le_ciSup (hbg.1 a) Q
  let u : Fin m → ℝ := fun i => h * ∑ y : Y, Q y * Real.log (W.prob (a i) y)
  have hu : ∀ i, -h * W.L ≤ u i ∧ u i ≤ 0 := by
    intro i; dsimp [u]
    constructor
    · have hlo : -W.L ≤ ∑ y : Y, Q y * Real.log (W.prob (a i) y) := by
        calc -W.L = ∑ y : Y, Q y * (-W.L) := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos _ y)) (Q.nonneg y))
      nlinarith
    · exact mul_nonpos_of_nonneg_of_nonpos hh
        (Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y) (W.log_prob_le_zero _ y)))
  have hpt := hfg u hu
  change h * entropy Q + g (z + u) ≤ _ at hle
  change h * entropy Q + f (z + u) ≤ _
  linarith

lemma S_msg_iter_local_mono {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    ∀ (k : ℕ) {f g : (Fin m → ℝ) → ℝ}, MsgLip m f → MsgLip m g → ∀ (z : Fin m → ℝ),
      (∀ u : Fin m → ℝ, (∀ i, -((k : ℝ) * h) * W.L ≤ u i ∧ u i ≤ 0) → f (z + u) ≤ g (z + u)) →
      (S_msg W m h)^[k] f z ≤ (S_msg W m h)^[k] g z
  | 0, _, _, _, _, z, hfg => by
    simpa using hfg 0 (fun _ => ⟨by simp, le_rfl⟩)
  | k + 1, f, g, hf, hg, z, hfg => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply S_msg_local_mono W hpos hh (S_msg_iter_lip W hpos hh hf k) (S_msg_iter_lip W hpos hh hg k) z
    intro u hu
    apply S_msg_iter_local_mono W hpos hh k hf hg (z + u)
    intro v hv
    rw [add_assoc]
    apply hfg (u + v)
    intro i
    have hki : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hui := hu i; have hvi := hv i
    rw [hki, Pi.add_apply]
    exact ⟨by nlinarith [W.L_nonneg], by linarith⟩

/-- Pure-input multi-weight log-sum-exp value `H_pure(W, p) = min_a ln ∑_y exp(∑_i p_i ln W(y | a_i))`. -/
noncomputable def H_pure {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {m : ℕ} (p : Simplex (Fin m)) : ℝ :=
  ⨅ (a : Fin m → X), Real.log (∑ y : Y, Real.exp (∑ i : Fin m, p i * Real.log (W.prob (a i) y)))

/-- Exact affine-plane evaluation (`PlaneStep`) for `S_msg W m h`. -/
lemma S_msg_plane {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (p : Simplex (Fin m)) (x : Fin m → ℝ) (c : ℝ) :
    S_msg W m h (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) x = h * H_pure W p + c := by
  have hinner : ∀ a : Fin m → X,
      (⨆ Q : Simplex Y, h * entropy Q +
        ((∑ i : Fin m, p i * (x i + h * (∑ y : Y, Q y * Real.log (W.prob (a i) y)) - x i)) + c)) =
      h * Real.log (∑ y : Y, Real.exp (∑ i : Fin m, p i * Real.log (W.prob (a i) y))) + c := by
    intro a
    have hrew : ∀ Q : Simplex Y,
        h * entropy Q +
          ((∑ i : Fin m, p i * (x i + h * (∑ y : Y, Q y * Real.log (W.prob (a i) y)) - x i)) + c) =
        h * (entropy Q + ∑ y : Y, Q y * (∑ i : Fin m, p i * Real.log (W.prob (a i) y))) + c := by
      intro Q
      have hsum_eq : (∑ i : Fin m, p i * (x i + h * (∑ y : Y, Q y * Real.log (W.prob (a i) y)) - x i)) =
          h * ∑ y : Y, Q y * (∑ i : Fin m, p i * Real.log (W.prob (a i) y)) := by
        have h1 : ∀ i : Fin m, p i * (x i + h * (∑ y : Y, Q y * Real.log (W.prob (a i) y)) - x i) =
            h * ∑ y : Y, Q y * (p i * Real.log (W.prob (a i) y)) := by
          intro i
          rw [add_sub_cancel_left, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _; ring
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.mul_sum]
      linarith
    simp_rw [hrew]
    have : Nonempty (Simplex Y) := ⟨Simplex.uniform⟩
    apply le_antisymm
    · apply ciSup_le; intro Q
      have hg := gibbs_variational_le (fun y => ∑ i : Fin m, p i * Real.log (W.prob (a i) y)) Q
      nlinarith
    · obtain ⟨Q₀, hQ₀⟩ := gibbs_variational_attained (fun y => ∑ i : Fin m, p i * Real.log (W.prob (a i) y))
      have hbd : BddAbove (Set.range (fun Q : Simplex Y =>
          h * (entropy Q + ∑ y : Y, Q y * (∑ i : Fin m, p i * Real.log (W.prob (a i) y))) + c)) := by
        refine ⟨h * Real.log (∑ y : Y, Real.exp (∑ i : Fin m, p i * Real.log (W.prob (a i) y))) + c, ?_⟩
        rintro _ ⟨Q, rfl⟩
        have hg := gibbs_variational_le (fun y => ∑ i : Fin m, p i * Real.log (W.prob (a i) y)) Q
        nlinarith
      rw [← hQ₀]
      exact le_ciSup hbd Q₀
  unfold S_msg H_pure
  simp_rw [hinner]
  have hbdd_H : BddBelow (Set.range (fun a : Fin m → X =>
      Real.log (∑ y : Y, Real.exp (∑ i : Fin m, p i * Real.log (W.prob (a i) y))))) := by
    refine ⟨-W.L, ?_⟩
    rintro _ ⟨a, rfl⟩
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hlo : -W.L ≤ ∑ i : Fin m, p i * Real.log (W.prob (a i) y₀) := by
      calc -W.L = ∑ i : Fin m, p i * (-W.L) := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos _ y₀)) (p.nonneg i))
    have h1 := (Real.exp_le_exp.mpr hlo).trans
      (Finset.single_le_sum (f := fun y : Y => Real.exp (∑ i : Fin m, p i * Real.log (W.prob (a i) y)))
        (fun y _ => (Real.exp_pos _).le) (Finset.mem_univ y₀))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hbdd_hc : BddBelow (Set.range (fun a : Fin m → X =>
      h * Real.log (∑ y : Y, Real.exp (∑ i : Fin m, p i * Real.log (W.prob (a i) y))) + c)) := by
    refine ⟨h * (-W.L) + c, ?_⟩
    rintro _ ⟨a, rfl⟩
    have h1 := ciInf_le hbdd_H a
    have h2 : -W.L ≤ ⨅ b : Fin m → X,
        Real.log (∑ y : Y, Real.exp (∑ i : Fin m, p i * Real.log (W.prob (b i) y))) :=
      le_ciInf (fun b => by
        obtain ⟨y₀⟩ := ‹Nonempty Y›
        have hlo : -W.L ≤ ∑ i : Fin m, p i * Real.log (W.prob (b i) y₀) := by
          calc -W.L = ∑ i : Fin m, p i * (-W.L) := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
            _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos _ y₀)) (p.nonneg i))
        have h1' := (Real.exp_le_exp.mpr hlo).trans
          (Finset.single_le_sum (f := fun y : Y => Real.exp (∑ i : Fin m, p i * Real.log (W.prob (b i) y)))
            (fun y _ => (Real.exp_pos _).le) (Finset.mem_univ y₀))
        have h2' := Real.log_le_log (Real.exp_pos _) h1'
        rwa [Real.log_exp] at h2')
    nlinarith
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    rcases eq_or_lt_of_le hh with rfl | hhp
    · simp only [zero_mul, zero_add]
      obtain ⟨a₀⟩ := (inferInstance : Nonempty (Fin m → X))
      have h1 := ciInf_le hbdd_hc a₀
      simp only [zero_mul, zero_add] at h1
      linarith
    · rw [← div_le_iff₀' hhp]
      apply le_ciInf
      intro a
      rw [div_le_iff₀' hhp, sub_le_iff_le_add]
      exact ciInf_le hbdd_hc a
  · apply le_ciInf
    intro a
    have h1 := ciInf_le hbdd_H a
    nlinarith

lemma S_msg_iter_plane {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (p : Simplex (Fin m)) :
    ∀ (k : ℕ) (x : Fin m → ℝ) (c : ℝ),
      (S_msg W m h)^[k] (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) x =
        (k : ℝ) * h * H_pure W p + c
  | 0, _, _ => by simp
  | k + 1, x, c => by
    rw [Function.iterate_succ_apply']
    have hfn : (S_msg W m h)^[k] (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) =
        fun y => (∑ i : Fin m, p i * (y i - x i)) + ((k : ℝ) * h * H_pure W p + c) := by
      funext y
      have hrew : (fun z : Fin m → ℝ => (∑ i : Fin m, p i * (z i - x i)) + c) =
          fun z : Fin m → ℝ => (∑ i : Fin m, p i * (z i - y i)) + ((∑ i : Fin m, p i * (y i - x i)) + c) := by
        funext z
        have h1 : ∀ i : Fin m, p i * (z i - x i) = p i * (z i - y i) + p i * (y i - x i) :=
          fun i => by ring
        simp_rw [h1, Finset.sum_add_distrib]
        ring
      rw [hrew, S_msg_iter_plane W hpos hh p k y]
      ring
    rw [hfn, S_msg_plane W hpos hh p x]
    push_cast; ring

/-- Comparison bound between `D` steps of size `1/D` and `k * D` steps of size `1/(k * D)`
    (mirroring `RateChecks.Comparison.compare_equal_start` on `1`-Lipschitz functions). -/
private lemma A_msg_subdiv_diff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} (hm : 2 ≤ m)
    {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) :
    |A_msg W m D - A_msg W m (k * D)| ≤ W.L * Real.sqrt (2 * Real.log (m : ℝ) / (D : ℝ)) := by
  have hm_pos : 0 < m := by omega
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let h : ℝ := 1 / (D : ℝ)
  let h' : ℝ := 1 / ((k * D : ℕ) : ℝ)
  have hh_nn : 0 ≤ h := by positivity
  have hh'_nn : 0 ≤ h' := by positivity
  have hkh' : (k : ℝ) * h' = h := by
    dsimp [h, h']; push_cast; field_simp [hkpos.ne', hDpos.ne']
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let F : ((Fin m → ℝ) → ℝ) → (Fin m → ℝ) → ℝ := S_msg W m h
  let G : ((Fin m → ℝ) → ℝ) → (Fin m → ℝ) → ℝ := (S_msg W m h')^[k]
  have hA_G : A_msg W m (k * D) = G^[D] (msgSecondMax m) (fun _ => 0) := by
    unfold A_msg; dsimp [G, h']
    rw [← Function.iterate_mul]
  -- Core comparison for any `α > 0`: `|F^[D] g 0 - G^[D] g 0| ≤ α ln m + L^2 / (2 D α)`.
  have hbound_α : ∀ α : ℝ, 0 < α →
      |A_msg W m D - A_msg W m (k * D)| ≤ α * Real.log (m : ℝ) + W.L ^ 2 / (2 * (D : ℝ) * α) := by
    intro α hα
    let φ : (Fin m → ℝ) → ℝ := fun d => α * Real.log ((∑ i : Fin m, Real.exp (d i / α)) / (m : ℝ))
    let e : ℝ := (h * W.L) ^ 2 / (2 * α)
    have hstep_cmp : ∀ {F₁ F₂ : ((Fin m → ℝ) → ℝ) → (Fin m → ℝ) → ℝ},
        (∀ f g z, MsgLip m f → MsgLip m g →
          (∀ u, (∀ i, -h * W.L ≤ u i ∧ u i ≤ 0) → f (z + u) ≤ g (z + u)) → F₁ f z ≤ F₁ g z) →
        (∀ f g z, MsgLip m f → MsgLip m g →
          (∀ u, (∀ i, -h * W.L ≤ u i ∧ u i ≤ 0) → f (z + u) ≤ g (z + u)) → F₂ f z ≤ F₂ g z) →
        (∀ p x c, F₁ (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) x = h * H_pure W p + c) →
        (∀ p x c, F₂ (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) x = h * H_pure W p + c) →
        ∀ {f g : (Fin m → ℝ) → ℝ} {c : ℝ}, MsgLip m f → MsgLip m g →
          (∀ x y, f x - g y ≤ φ (x - y) + c) →
          ∀ x y, F₁ f x - F₂ g y ≤ φ (x - y) + (c + e) := by
      intro F₁ F₂ hM1 hM2 hP1 hP2 f g c hf hg hfg x y
      let d : Fin m → ℝ := x - y
      let Z := ∑ i : Fin m, Real.exp (d i / α)
      have hZ : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
      let p : Simplex (Fin m) :=
        { val := fun i => Real.exp (d i / α) / Z
          nonneg := fun i => div_nonneg (Real.exp_pos _).le hZ.le
          sum_eq_one := by rw [← Finset.sum_div, div_self hZ.ne'] }
      have hrem : ∀ u v : Fin m → ℝ,
          (∀ i, -h * W.L ≤ u i ∧ u i ≤ 0) → (∀ i, -h * W.L ≤ v i ∧ v i ≤ 0) →
          φ (d + u - v) ≤ φ d + (∑ i : Fin m, p i * u i) - (∑ i : Fin m, p i * v i) + e := by
        intro u v hu hv
        have htl := lse_taylor_upper α hα d (u - v) (M := h * W.L) (fun i => by
          rw [Pi.sub_apply, abs_le]
          constructor <;> linarith [(hu i).1, (hu i).2, (hv i).1, (hv i).2])
        dsimp only at htl
        have hphi_eq : ∀ w : Fin m → ℝ,
            φ w = α * Real.log (∑ i : Fin m, Real.exp (w i / α)) - α * Real.log (m : ℝ) := by
          intro w
          have hpos_w : 0 < ∑ i : Fin m, Real.exp (w i / α) :=
            Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
          dsimp [φ]
          rw [Real.log_div hpos_w.ne' (by positivity), mul_sub]
        have hlin : (∑ i : Fin m, p i * (u - v) i) =
            (∑ i : Fin m, p i * u i) - (∑ i : Fin m, p i * v i) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; simp [Pi.sub_apply, mul_sub]
        have hsum_eq : (∑ i : Fin m, Real.exp ((d + u - v) i / α)) =
            ∑ i : Fin m, Real.exp ((d i + (u - v) i) / α) := by
          apply Finset.sum_congr rfl; intro i _; congr 1; simp [Pi.add_apply, Pi.sub_apply]; ring
        rw [hphi_eq (d + u - v), hphi_eq d, hsum_eq]
        simp only [Pi.sub_apply] at htl
        dsimp [e, p, Z] at hlin ⊢
        linarith
      have haux : ∀ v : Fin m → ℝ, (∀ i, -h * W.L ≤ v i ∧ v i ≤ 0) →
          F₁ f x ≤ h * H_pure W p + (g (y + v) - (∑ i : Fin m, p i * v i) + φ d + (c + e)) := by
        intro v hv
        rw [← hP1 p x]
        apply hM1 f _ x hf (msgLip_affine p x _)
        intro u hu
        have h1 : (∑ i : Fin m, p i * ((x + u) i - x i)) = ∑ i : Fin m, p i * u i := by
          apply Finset.sum_congr rfl; intro i _; simp [Pi.add_apply]
        rw [h1]
        have hxy := hfg (x + u) (y + v)
        have hsub : (x + u) - (y + v) = d + u - v := by
          funext i; change (x i + u i) - (y i + v i) = (x i - y i) + u i - v i; ring
        rw [hsub] at hxy
        linarith [hrem u v hu hv]
      have hfinal : h * H_pure W p + (F₁ f x - h * H_pure W p - (φ d + (c + e))) ≤ F₂ g y := by
        rw [← hP2 p y]
        apply hM2 _ g y (msgLip_affine p y _) hg
        intro v hv
        have h1 : (∑ i : Fin m, p i * ((y + v) i - y i)) = ∑ i : Fin m, p i * v i := by
          apply Finset.sum_congr rfl; intro i _; simp [Pi.add_apply]
        rw [h1]
        linarith [haux v hv]
      linarith
    have hbase : ∀ x y : Fin m → ℝ, msgSecondMax m x - msgSecondMax m y ≤ φ (x - y) + α * Real.log (m : ℝ) := by
      intro x y
      have hmax : ∀ i : Fin m, (x - y) i ≤ φ (x - y) + α * Real.log (m : ℝ) := by
        intro i
        have hZ : 0 < ∑ j : Fin m, Real.exp ((x - y) j / α) :=
          Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
        have hle : Real.exp ((x - y) i / α) ≤ ∑ j : Fin m, Real.exp ((x - y) j / α) :=
          Finset.single_le_sum (f := fun j : Fin m => Real.exp ((x - y) j / α))
            (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
        have hlog := Real.log_le_log (Real.exp_pos _) hle
        rw [Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hα.le
        rw [mul_div_cancel₀ _ hα.ne'] at hmul
        change (x - y) i ≤ α * Real.log ((∑ j : Fin m, Real.exp ((x - y) j / α)) / (m : ℝ)) + α * Real.log (m : ℝ)
        rw [Real.log_div hZ.ne' (by positivity), mul_sub]
        linarith
      rw [sub_le_iff_le_add', msgSecondMax_le_iff hm]
      intro i j hne
      have hi := hmax i; have hj := hmax j
      simp only [Pi.sub_apply] at hi hj
      have hmin : min (x i) (x j) ≤ min (y i) (y j) + (φ (x - y) + α * Real.log (m : ℝ)) := by
        rw [← min_add_add_right]
        exact min_le_min (by linarith) (by linarith)
      linarith [le_msgSecondMax hm y hne]
    have hM_F : ∀ f g z, MsgLip m f → MsgLip m g →
        (∀ u, (∀ i, -h * W.L ≤ u i ∧ u i ≤ 0) → f (z + u) ≤ g (z + u)) → F f z ≤ F g z :=
      fun _ _ z hf hg hfg => S_msg_local_mono W hpos hh_nn hf hg z hfg
    have hM_G : ∀ f g z, MsgLip m f → MsgLip m g →
        (∀ u, (∀ i, -h * W.L ≤ u i ∧ u i ≤ 0) → f (z + u) ≤ g (z + u)) → G f z ≤ G g z :=
      fun _ _ z hf hg hfg => S_msg_iter_local_mono W hpos hh'_nn k hf hg z (fun u hu => hfg u (by rwa [hkh'] at hu))
    have hP_F : ∀ p x c, F (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) x = h * H_pure W p + c :=
      fun p x c => S_msg_plane W hpos hh_nn p x c
    have hP_G : ∀ p x c, G (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) x = h * H_pure W p + c := by
      intro p x c; dsimp [G]; rw [S_msg_iter_plane W hpos hh'_nn p k x c, hkh']
    have hLip_F : ∀ r, MsgLip m (F^[r] (msgSecondMax m)) :=
      fun r => S_msg_iter_lip W hpos hh_nn (msgSecondMax_lip hm) r
    have hLip_G : ∀ r, MsgLip m (G^[r] (msgSecondMax m)) := by
      intro r; dsimp [G]; rw [← Function.iterate_mul]
      exact S_msg_iter_lip W hpos hh'_nn (msgSecondMax_lip hm) (k * r)
    have hiter1 : ∀ r x y, F^[r] (msgSecondMax m) x - G^[r] (msgSecondMax m) y ≤
        φ (x - y) + (α * Real.log (m : ℝ) + (r : ℝ) * e) := by
      intro r; induction r with
      | zero => intro x y; simpa using hbase x y
      | succ r ih =>
        intro x y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ]
        have h := hstep_cmp hM_F hM_G hP_F hP_G (hLip_F r) (hLip_G r) ih x y
        linarith
    have hiter2 : ∀ r x y, G^[r] (msgSecondMax m) x - F^[r] (msgSecondMax m) y ≤
        φ (x - y) + (α * Real.log (m : ℝ) + (r : ℝ) * e) := by
      intro r; induction r with
      | zero => intro x y; simpa using hbase x y
      | succ r ih =>
        intro x y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ]
        have h := hstep_cmp hM_G hM_F hP_G hP_F (hLip_G r) (hLip_F r) ih x y
        linarith
    have hφ0 : φ 0 = 0 := by
      dsimp [φ]
      have h1 : (∑ _i : Fin m, Real.exp ((0 : ℝ) / α)) = (m : ℝ) := by simp
      rw [h1, div_self (by positivity), Real.log_one, mul_zero]
    have hDe : (D : ℝ) * e = W.L ^ 2 / (2 * (D : ℝ) * α) := by
      dsimp [e, h]; field_simp [hDpos.ne', hα.ne']
    have h1 := hiter1 D (fun _ => 0) (fun _ => 0)
    have h2 := hiter2 D (fun _ => 0) (fun _ => 0)
    rw [sub_self, hφ0, zero_add, hDe] at h1 h2
    have hA_F : A_msg W m D = F^[D] (msgSecondMax m) (fun _ => 0) := rfl
    rw [hA_F, hA_G, abs_le]
    exact ⟨by linarith, h1⟩
  rcases eq_or_lt_of_le W.L_nonneg with hL0 | hLpos
  · rw [← hL0, zero_mul]
    by_contra hlt
    push Not at hlt
    set δ := |A_msg W m D - A_msg W m (k * D)|
    have hα := hbound_α (δ / (2 * Real.log (m : ℝ))) (by positivity)
    rw [← hL0] at hα
    have hcancel : δ / (2 * Real.log (m : ℝ)) * Real.log (m : ℝ) = δ / 2 := by
      field_simp [hlogm_pos.ne']
    rw [hcancel] at hα
    norm_num at hα
    linarith
  · let α : ℝ := W.L / Real.sqrt (2 * (D : ℝ) * Real.log (m : ℝ))
    have hsq_pos : 0 < Real.sqrt (2 * (D : ℝ) * Real.log (m : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hα : 0 < α := div_pos hLpos hsq_pos
    have h := hbound_α α hα
    have hEq : α * Real.log (m : ℝ) + W.L ^ 2 / (2 * (D : ℝ) * α) =
        W.L * Real.sqrt (2 * Real.log (m : ℝ) / (D : ℝ)) := by
      have hsq : Real.sqrt (2 * Real.log (m : ℝ) / (D : ℝ)) =
          Real.sqrt (2 * (D : ℝ) * Real.log (m : ℝ)) / (D : ℝ) := by
        have hrew : 2 * Real.log (m : ℝ) / (D : ℝ) =
            (2 * (D : ℝ) * Real.log (m : ℝ)) / ((D : ℝ) ^ 2) := by
          field_simp [hDpos.ne']
        rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_sq hDpos.le]
      have hsq2 : (Real.sqrt (2 * (D : ℝ) * Real.log (m : ℝ))) ^ 2 = 2 * (D : ℝ) * Real.log (m : ℝ) :=
        Real.sq_sqrt (by positivity)
      rw [hsq]
      dsimp [α]
      field_simp [hsq_pos.ne', hDpos.ne', hLpos.ne']
      nlinarith [hsq2]
    linarith

/-- **Theorem P convergence**: `A_msg W m D → -B_msg W m` as `D → ∞`. -/
theorem tendsto_A_msg_neg_B_msg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun D : ℕ => A_msg W m D) atTop (𝓝 (-B_msg W m)) := by
  have hcauchy : CauchySeq (fun D : ℕ => A_msg W m D) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
    let C : ℝ := 2 * (W.L + 1) ^ 2 * (2 * Real.log (m : ℝ) + 1) / (ε ^ 2 / 4)
    obtain ⟨N, hN⟩ := exists_nat_gt C
    refine ⟨max 1 N, fun D₁ hD₁ D₂ hD₂ => ?_⟩
    have h1 : 1 ≤ D₁ := (le_max_left 1 N).trans hD₁
    have h2 : 1 ≤ D₂ := (le_max_left 1 N).trans hD₂
    have hsub1 := A_msg_subdiv_diff W hpos hm h1 h2
    have hsub2 := A_msg_subdiv_diff W hpos hm h2 h1
    rw [mul_comm D₁ D₂] at hsub2
    rw [Real.dist_eq]
    have htri : |A_msg W m D₁ - A_msg W m D₂| ≤
        |A_msg W m D₁ - A_msg W m (D₂ * D₁)| + |A_msg W m (D₂ * D₁) - A_msg W m D₂| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (A_msg W m (D₂ * D₁))] at htri
    have hsmall : ∀ D : ℕ, max 1 N ≤ D →
        W.L * Real.sqrt (2 * Real.log (m : ℝ) / (D : ℝ)) < ε / 2 := by
      intro D hD
      have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr ((le_max_left 1 N).trans hD)
      have hDgt : C < (D : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr ((le_max_right 1 N).trans hD))
      have hL1 : 0 < W.L + 1 := by linarith [W.L_nonneg]
      have hsq_lt : (W.L * Real.sqrt (2 * Real.log (m : ℝ) / (D : ℝ))) ^ 2 < (ε / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h1' : W.L ^ 2 * (2 * Real.log (m : ℝ) / (D : ℝ)) ≤
            (W.L + 1) ^ 2 * (2 * Real.log (m : ℝ) + 1) / (D : ℝ) := by
          have hLsq : W.L ^ 2 ≤ (W.L + 1) ^ 2 := by nlinarith [W.L_nonneg]
          rw [← mul_div_assoc (W.L ^ 2)]
          apply div_le_div_of_nonneg_right _ hDpos.le
          nlinarith [sq_nonneg (W.L + 1)]
        have h2' : (W.L + 1) ^ 2 * (2 * Real.log (m : ℝ) + 1) / (D : ℝ) < ε ^ 2 / 4 := by
          rw [div_lt_iff₀ hDpos]
          have hCeq : C * (ε ^ 2 / 4) = 2 * (W.L + 1) ^ 2 * (2 * Real.log (m : ℝ) + 1) := by
            dsimp [C]; field_simp [(by positivity : (ε ^ 2 / 4) ≠ 0)]
          have hmul : C * (ε ^ 2 / 4) < (D : ℝ) * (ε ^ 2 / 4) :=
            mul_lt_mul_of_pos_right hDgt (by positivity)
          have hpos_num : 0 < (W.L + 1) ^ 2 * (2 * Real.log (m : ℝ) + 1) := by positivity
          linarith
        linarith
      have hnn : 0 ≤ W.L * Real.sqrt (2 * Real.log (m : ℝ) / (D : ℝ)) :=
        mul_nonneg W.L_nonneg (Real.sqrt_nonneg _)
      nlinarith
    linarith [hsmall D₁ hD₁, hsmall D₂ hD₂]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : B_msg W m = -L := by
    unfold B_msg
    rw [hL.limUnder_eq]
  rw [hlim, neg_neg]
  exact hL

/-- **Theorem P convergence rate**: `|A_msg W m D + B_msg W m| ≤ L * √(2 ln m / D)`. -/
theorem A_msg_rate {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} (hm : 2 ≤ m) {D : ℕ} (hD : 1 ≤ D) :
    |A_msg W m D + B_msg W m| ≤ W.L * Real.sqrt (2 * Real.log (m : ℝ) / (D : ℝ)) := by
  have ht := tendsto_A_msg_neg_B_msg W hpos hm
  have hsub_t : Tendsto (fun k : ℕ => A_msg W m ((k + 1) * D)) atTop (𝓝 (-B_msg W m)) := by
    refine ht.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun k hk => by nlinarith⟩
  have habs_t : Tendsto (fun k : ℕ => |A_msg W m D - A_msg W m ((k + 1) * D)|) atTop
      (𝓝 |A_msg W m D - (-B_msg W m)|) :=
    (tendsto_const_nhds.sub hsub_t).abs
  have hle := le_of_tendsto habs_t (Eventually.of_forall (fun k =>
    A_msg_subdiv_diff W hpos hm hD (Nat.succ_pos k)))
  simpa [sub_neg_eq_add] using hle

/-! ### 3. Zero-Rate Layer Identity (`v_{m+1}(W, 0) = -B_m(W)`, CY §2 Eq. (2)) -/

/-- Lower-bound induction for CY §2: `m` tracked atoms in `st` simulate `msgGameVal`. -/
private lemma msgGameVal_le_gameVal_of_atoms {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} (hm : 2 ≤ m) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) →
      ∀ (st : GameState (m + 1)) (z : Fin m → ℝ) (idx : Fin m ↪ Fin st.recs.length),
        (∀ k : Fin m, ∃ x : ℝ, st.recs[idx k] = Record.atom x ∧ z k ≤ x) →
        msgGameVal W m hs z ≤ gameVal W (m + 1) hs st
  | [], _, st, z, idx, hat => by
    simp only [msgGameVal, gameVal]
    rw [msgSecondMax_le_iff hm]
    intro i j hne
    obtain ⟨x₁, h1, hz1⟩ := hat i
    obtain ⟨x₂, h2, hz2⟩ := hat j
    exact (min_le_min hz1 hz2).trans
      (le_terminalVal_of_atoms st (fun heq => hne (idx.injective heq)) h1 h2)
  | h :: hs, hnn, st, z, idx, hat => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have ih := msgGameVal_le_gameVal_of_atoms W hpos hm hs hhs
    have hbdd := gameVal_step_bdd W hpos (m + 1) hh hhs st
    have hlip_tail : MsgLip m (msgGameVal W m hs) := by
      -- Prove inductively that `msgGameVal W m hs` is `1`-Lipschitz.
      clear ih hbdd hat idx z st h hh hnn
      induction hs with
      | nil => exact msgSecondMax_lip hm
      | cons h0 t iht =>
        exact S_msg_lip W hpos (hhs h0 List.mem_cons_self)
          (iht (fun r hr => hhs r (List.mem_cons_of_mem h0 hr)))
    have hbdd_m := S_msg_step_bdd W hpos hh hlip_tail z
    unfold msgGameVal gameVal stepVal S_msg
    refine le_trans ?_ (le_ciSup hbdd.2.2 (ReorgMove.id st))
    apply le_ciInf
    intro assign
    let a : Fin m → X := fun k => assign.atomInput (idx k)
    have : Nonempty (Simplex Y) := ⟨Simplex.uniform⟩
    refine (ciInf_le hbdd_m.2 a).trans ?_
    apply ciSup_le
    intro Q
    let upd := UpdateMove.stayZero W h (ReorgMove.id st).next assign Q
    have hle_u := le_ciSup (hbdd.1 (ReorgMove.id st) assign) upd
    have hlen_eq : st.recs.length = upd.next.recs.length := by simp [upd, UpdateMove.stayZero, ReorgMove.id]
    let idx' : Fin m ↪ Fin upd.next.recs.length :=
      ⟨fun k => (idx k).cast hlen_eq, fun k₁ k₂ heq => idx.injective (fin_ext_val heq)⟩
    have hat' : ∀ k : Fin m, ∃ x' : ℝ,
        upd.next.recs[idx' k] = Record.atom x' ∧
        z k + h * ∑ y : Y, Q y * Real.log (W.prob (a k) y) ≤ x' := by
      intro k
      obtain ⟨x, hx, hzx⟩ := hat k
      refine ⟨x + h * ∑ y : Y, Q y * Real.log (W.prob (a k) y), ?_, by linarith⟩
      have hget : upd.next.recs[idx' k] =
          match st.recs[idx k] with
          | .cloud xc sc => Record.cloud (xc + h * F_gain W (assign.cloudDist (idx k)) Q 0) sc
          | .atom xa => Record.atom (xa + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput (idx k)) y)) :=
        List.getElem_ofFn _
      rw [hget, hx]
    have hih := ih upd.next (fun k => z k + h * ∑ y : Y, Q y * Real.log (W.prob (a k) y)) idx' hat'
    have hQeq : upd.Q = Q := rfl
    rw [hQeq] at hle_u
    linarith

/-- CY §2 lower bound: for `m ≥ 2` and `D ≥ 1`, `A_msg W m D ≤ V_{m+1, D}(0)`. -/
theorem A_msg_le_V_KD_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m D : ℕ} (hm : 2 ≤ m) (hD : 1 ≤ D) :
    A_msg W m D ≤ V_KD W (m + 1) D (Nat.succ_pos m) 0 le_rfl := by
  cases D with
  | zero => omega
  | succ d =>
    set h : ℝ := 1 / ((d + 1 : ℕ) : ℝ)
    have hh : 0 ≤ h := by positivity
    have hhs : ∀ r ∈ List.replicate d h, 0 ≤ r := fun r hr => by
      rw [(List.mem_replicate.mp hr).2]; exact hh
    have hA_eq : A_msg W m (d + 1) = msgGameVal W m (h :: List.replicate d h) (fun _ => 0) := by
      unfold A_msg
      rw [← msgGameVal_replicate W m h (d + 1) (fun _ => 0)]
      rfl
    rw [hA_eq]
    unfold V_KD
    change msgGameVal W m (h :: List.replicate d h) (fun _ => 0) ≤
      gameVal W (m + 1) (h :: List.replicate d h) (initState (m + 1) (Nat.succ_pos m) 0 le_rfl)
    -- Step 0 reorganization: keep cloud `(0, 0)` at index 0 and extract `m` atoms at score `0`.
    let st0 := initState (m + 1) (Nat.succ_pos m) 0 le_rfl
    let st1 : GameState (m + 1) :=
      { recs := Record.cloud 0 0 :: List.replicate m (Record.atom 0)
        len_pos := by simp
        len_le := by simp
        has_cloud := ⟨Record.cloud 0 0, List.mem_cons_self, rfl⟩
        rate_nonneg := by
          intro x r hmem
          rcases List.mem_cons.mp hmem with h1 | h2
          · cases h1; exact le_rfl
          · have := (List.mem_replicate.mp h2).2; exact Record.noConfusion this }
    let reorg0 : ReorgMove (m + 1) st0 :=
      { next := st1
        parent := fun _ => ⟨0, by simp [st0, initState]⟩
        valid := fun j => by
          cases hj : j.1 with
          | zero =>
            have h0 : st1.recs[j] = Record.cloud 0 0 := by simp [st1, hj]
            have hp : st0.recs[(⟨0, by simp [st0, initState]⟩ : Fin st0.recs.length)] = Record.cloud 0 0 := rfl
            change match st1.recs[j], st0.recs[(⟨0, by simp [st0, initState]⟩ : Fin st0.recs.length)] with
              | .cloud x' s', .cloud x s => x' = x ∧ s' = s
              | .atom x', .cloud x _ => x' = x
              | .atom x', .atom x => x' = x
              | .cloud _ _, .atom _ => False
            rw [h0, hp]; exact ⟨rfl, rfl⟩
          | succ k =>
            have h1 : st1.recs[j] = Record.atom 0 := by
              have hget : st1.recs[j.1]'j.2 = (List.replicate m (Record.atom 0))[k]'(by
                have := j.2; simp [st1] at this; rw [List.length_replicate]; omega) := by simp [st1, hj]
              change st1.recs[j.1]'j.2 = Record.atom 0
              rw [hget, List.getElem_replicate]
            have hp : st0.recs[(⟨0, by simp [st0, initState]⟩ : Fin st0.recs.length)] = Record.cloud 0 0 := rfl
            change match st1.recs[j], st0.recs[(⟨0, by simp [st0, initState]⟩ : Fin st0.recs.length)] with
              | .cloud x' s', .cloud x s => x' = x ∧ s' = s
              | .atom x', .cloud x _ => x' = x
              | .atom x', .atom x => x' = x
              | .cloud _ _, .atom _ => False
            rw [h1, hp]
        atom_inj := fun _ _ hat _ => by simp [st0, initState, Record.isCloud] at hat }
    have hbdd := gameVal_step_bdd W hpos (m + 1) hh hhs st0
    have hlip_tail : MsgLip m (msgGameVal W m (List.replicate d h)) := by
      rw [show msgGameVal W m (List.replicate d h) = (S_msg W m h)^[d] (msgSecondMax m) from
        funext (msgGameVal_replicate W m h d)]
      exact S_msg_iter_lip W hpos hh (msgSecondMax_lip hm) d
    have hbdd_m := S_msg_step_bdd W hpos hh hlip_tail (fun _ => 0)
    unfold msgGameVal gameVal stepVal S_msg
    refine le_trans ?_ (le_ciSup hbdd.2.2 reorg0)
    apply le_ciInf
    intro assign
    let idx0 : Fin m ↪ Fin st1.recs.length :=
      ⟨fun k => ⟨k.1 + 1, by simp [st1]⟩, fun k₁ k₂ heq => Fin.ext (by
        have := congr_arg Fin.val heq; dsimp at this; omega)⟩
    let a : Fin m → X := fun k => assign.atomInput (idx0 k)
    have : Nonempty (Simplex Y) := ⟨Simplex.uniform⟩
    refine (ciInf_le hbdd_m.2 a).trans ?_
    apply ciSup_le
    intro Q
    let upd := UpdateMove.stayZero W h reorg0.next assign Q
    have hle_u := le_ciSup (hbdd.1 reorg0 assign) upd
    have hlen_eq : st1.recs.length = upd.next.recs.length := by simp [upd, UpdateMove.stayZero, reorg0, st1]
    let idx' : Fin m ↪ Fin upd.next.recs.length :=
      ⟨fun k => (idx0 k).cast hlen_eq, fun k₁ k₂ heq => idx0.injective (fin_ext_val heq)⟩
    have hat' : ∀ k : Fin m, ∃ x' : ℝ,
        upd.next.recs[idx' k] = Record.atom x' ∧
        0 + h * ∑ y : Y, Q y * Real.log (W.prob (a k) y) ≤ x' := by
      intro k
      have hk1 : st1.recs[idx0 k] = Record.atom 0 := by
        change (List.replicate m (Record.atom 0))[k.1]'(by rw [List.length_replicate]; exact k.2) = Record.atom 0
        exact List.getElem_replicate _
      refine ⟨0 + h * ∑ y : Y, Q y * Real.log (W.prob (a k) y), ?_, le_rfl⟩
      have hget : upd.next.recs[idx' k] =
          match st1.recs[idx0 k] with
          | .cloud xc sc => Record.cloud (xc + h * F_gain W (assign.cloudDist (idx0 k)) Q 0) sc
          | .atom xa => Record.atom (xa + h * ∑ y : Y, Q y * Real.log (W.prob (assign.atomInput (idx0 k)) y)) :=
        List.getElem_ofFn _
      rw [hget, hk1]
    have hih := msgGameVal_le_gameVal_of_atoms W hpos hm (List.replicate d h) hhs
      upd.next (fun k => 0 + h * ∑ y : Y, Q y * Real.log (W.prob (a k) y)) idx' hat'
    have hQeq : upd.Q = Q := rfl
    rw [hQeq] at hle_u
    linarith

/-- Soft-min shadow potential `S_α(z) = -α * ln(m⁻¹ * ∑ exp(-z_i / α))` (CY §2). -/
private noncomputable def shadowSoftmin {m : ℕ} (α : ℝ) (z : Fin m → ℝ) : ℝ :=
  -α * Real.log ((∑ i : Fin m, Real.exp (-z i / α)) / (m : ℝ))

private lemma shadowSoftmin_zero {m : ℕ} (hm : 0 < m) {α : ℝ} :
    shadowSoftmin (m := m) α (fun _ => 0) = 0 := by
  unfold shadowSoftmin
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : (∑ _i : Fin m, Real.exp (-(0 : ℝ) / α)) = (m : ℝ) := by simp
  rw [h1, div_self hmpos.ne', Real.log_one, mul_zero]

private lemma shadowSoftmin_le_coord {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 < α)
    (z : Fin m → ℝ) (k : Fin m) :
    shadowSoftmin α z ≤ z k + α * Real.log (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hZ : 0 < ∑ i : Fin m, Real.exp (-z i / α) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨k, Finset.mem_univ k⟩
  have hle : Real.exp (-z k / α) ≤ ∑ i : Fin m, Real.exp (-z i / α) :=
    Finset.single_le_sum (f := fun i : Fin m => Real.exp (-z i / α))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ k)
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hα.le
  rw [mul_div_cancel₀ _ hα.ne'] at hmul
  unfold shadowSoftmin
  rw [Real.log_div hZ.ne' hmpos.ne']
  linarith

/-- Shadow coupling invariant for CY §2 upper bound at zero rate (`r = 0`). -/
private structure ZeroShadowInv (m : ℕ) (α e : ℝ) (st : GameState (m + 1)) (z : Fin m → ℝ) : Prop where
  cloud_ok : ∀ i : Fin st.recs.length, ∀ x r : ℝ,
    st.recs[i] = Record.cloud x r → r = 0 ∧ x ≤ shadowSoftmin α z + e
  atoms_ok : ∃ slot : Fin st.recs.length → Fin m,
    (∀ i j : Fin st.recs.length, (st.recs[i]).isCloud = false → (st.recs[j]).isCloud = false →
      slot i = slot j → i = j) ∧
    (∀ i : Fin st.recs.length, ∀ x : ℝ,
      st.recs[i] = Record.atom x → x ≤ z (slot i) + α * Real.log (m : ℝ) + e)

private lemma ZeroShadowInv.reorg {m : ℕ} (hm : 2 ≤ m) {α e : ℝ} (hα : 0 < α)
    {st : GameState (m + 1)} {z : Fin m → ℝ}
    (inv : ZeroShadowInv m α e st z) (reorg : ReorgMove (m + 1) st) :
    ZeroShadowInv m α e reorg.next z := by
  classical
  obtain ⟨slot, hslot_inj, hslot_bd⟩ := inv.atoms_ok
  refine ⟨?_, ?_⟩
  · intro j x' r' hj
    have hvr := reorg.valid j
    cases hp : st.recs[reorg.parent j] with
    | cloud x r =>
      simp only [hj, hp] at hvr
      rcases hvr with ⟨rfl, rfl⟩
      exact inv.cloud_ok (reorg.parent j) x' r' hp
    | atom _ => simp [hj, hp] at hvr
  · -- Partition atoms of `reorg.next` into preserved (`oldAtoms`) and extracted (`newAtoms`).
    let atoms : Finset (Fin reorg.next.recs.length) :=
      Finset.univ.filter (fun j => (reorg.next.recs[j]).isCloud = false)
    let oldAtoms : Finset (Fin reorg.next.recs.length) :=
      atoms.filter (fun j => (st.recs[reorg.parent j]).isCloud = false)
    let newAtoms : Finset (Fin reorg.next.recs.length) :=
      atoms.filter (fun j => (st.recs[reorg.parent j]).isCloud = true)
    have hatoms_card : atoms.card ≤ m := by
      obtain ⟨c, hc⟩ := reorg.next.exists_cloud_idx
      have hc_not : c ∉ atoms := fun h => by
        have := (Finset.mem_filter.mp h).2; rw [hc] at this; exact Bool.noConfusion this
      have hsub : insert c atoms ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hc_not, Finset.card_univ, Fintype.card_fin] at hle
      have hlen := reorg.next.len_le
      omega
    have hpart_card : oldAtoms.card + newAtoms.card = atoms.card := by
      have hdisj : Disjoint oldAtoms newAtoms := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have h1 := (Finset.mem_filter.mp hj1).2
        have h2 := (Finset.mem_filter.mp hj2).2
        rw [h1] at h2; exact Bool.noConfusion h2
      have hunion : oldAtoms ∪ newAtoms = atoms := by
        ext j; simp only [Finset.mem_union, oldAtoms, newAtoms, Finset.mem_filter]
        cases (st.recs[reorg.parent j]).isCloud <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hold_inj : Set.InjOn (fun j : Fin reorg.next.recs.length => slot (reorg.parent j)) oldAtoms := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have hpar : reorg.parent j₁ = reorg.parent j₂ := hslot_inj _ _ h1 h2 heq
      exact reorg.atom_inj j₁ j₂ h1 hpar
    let usedSlots : Finset (Fin m) := oldAtoms.image (fun j => slot (reorg.parent j))
    have hused_card : usedSlots.card = oldAtoms.card := Finset.card_image_of_injOn hold_inj
    let freeSlots : Finset (Fin m) := Finset.univ \ usedSlots
    have hfree_card : newAtoms.card ≤ freeSlots.card := by
      have h1 : freeSlots.card = m - usedSlots.card := by
        dsimp [freeSlots]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hcard_ty : Fintype.card { j : Fin reorg.next.recs.length // j ∈ newAtoms } ≤
        Fintype.card { k : Fin m // k ∈ freeSlots } := by
      simpa [Fintype.card_coe] using hfree_card
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_ty
    let slot' : Fin reorg.next.recs.length → Fin m := fun j =>
      if hj : j ∈ oldAtoms then slot (reorg.parent j)
      else if hj' : j ∈ newAtoms then (emb ⟨j, hj'⟩).1
      else ⟨0, by omega⟩
    refine ⟨slot', ?_, ?_⟩
    · intro j₁ j₂ hj₁ hj₂ heq
      have ha1 : j₁ ∈ atoms := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩
      have ha2 : j₂ ∈ atoms := Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂⟩
      by_cases ho1 : j₁ ∈ oldAtoms <;> by_cases ho2 : j₂ ∈ oldAtoms
      · simp only [slot', ho1, ho2, ↓reduceDIte] at heq
        exact hold_inj ho1 ho2 heq
      · have hn2 : j₂ ∈ newAtoms := by
          dsimp [oldAtoms] at ho2; dsimp [newAtoms]
          rw [Finset.mem_filter] at ho2 ⊢
          refine ⟨ha2, ?_⟩
          cases hc : (st.recs[reorg.parent j₂]).isCloud
          · exact absurd ⟨ha2, hc⟩ ho2
          · rfl
        simp only [slot', ho1, ho2, hn2, ↓reduceDIte] at heq
        have hmem_u : slot (reorg.parent j₁) ∈ usedSlots :=
          Finset.mem_image.mpr ⟨j₁, ho1, rfl⟩
        have hmem_f : (emb ⟨j₂, hn2⟩).1 ∈ freeSlots := (emb ⟨j₂, hn2⟩).2
        rw [heq] at hmem_u
        exact absurd hmem_u (Finset.mem_sdiff.mp hmem_f).2
      · have hn1 : j₁ ∈ newAtoms := by
          dsimp [oldAtoms] at ho1; dsimp [newAtoms]
          rw [Finset.mem_filter] at ho1 ⊢
          refine ⟨ha1, ?_⟩
          cases hc : (st.recs[reorg.parent j₁]).isCloud
          · exact absurd ⟨ha1, hc⟩ ho1
          · rfl
        simp only [slot', ho1, ho2, hn1, ↓reduceDIte] at heq
        have hmem_u : slot (reorg.parent j₂) ∈ usedSlots :=
          Finset.mem_image.mpr ⟨j₂, ho2, rfl⟩
        have hmem_f : (emb ⟨j₁, hn1⟩).1 ∈ freeSlots := (emb ⟨j₁, hn1⟩).2
        rw [← heq] at hmem_u
        exact absurd hmem_u (Finset.mem_sdiff.mp hmem_f).2
      · have hn1 : j₁ ∈ newAtoms := by
          dsimp [oldAtoms] at ho1; dsimp [newAtoms]
          rw [Finset.mem_filter] at ho1 ⊢
          refine ⟨ha1, ?_⟩
          cases hc : (st.recs[reorg.parent j₁]).isCloud
          · exact absurd ⟨ha1, hc⟩ ho1
          · rfl
        have hn2 : j₂ ∈ newAtoms := by
          dsimp [oldAtoms] at ho2; dsimp [newAtoms]
          rw [Finset.mem_filter] at ho2 ⊢
          refine ⟨ha2, ?_⟩
          cases hc : (st.recs[reorg.parent j₂]).isCloud
          · exact absurd ⟨ha2, hc⟩ ho2
          · rfl
        simp only [slot', ho1, ho2, hn1, hn2, ↓reduceDIte] at heq
        have hsub : emb ⟨j₁, hn1⟩ = emb ⟨j₂, hn2⟩ := Subtype.ext heq
        exact congr_arg Subtype.val (emb.injective hsub)
    · intro j x' hj
      have ha : j ∈ atoms := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hj]; rfl⟩
      have hvr := reorg.valid j
      cases hp : st.recs[reorg.parent j] with
      | atom x =>
        simp only [hj, hp] at hvr; subst hvr
        have ho : j ∈ oldAtoms := Finset.mem_filter.mpr ⟨ha, by rw [hp]; rfl⟩
        simp only [slot', ho, ↓reduceDIte]
        exact hslot_bd (reorg.parent j) x' hp
      | cloud x r =>
        simp only [hj, hp] at hvr; subst hvr
        have hcl := inv.cloud_ok (reorg.parent j) x' r hp
        exact hcl.2.trans (by linarith [shadowSoftmin_le_coord (by omega : 0 < m) hα z (slot' j)])

private lemma gameVal_zero_le_msgGameVal_aux {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W : DMC X Y) (hpos : W.IsStrictlyPositive)
    {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 < h) →
      ∀ (e : ℝ) (st : GameState (m + 1)) (z : Fin m → ℝ),
        ZeroShadowInv m α e st z →
        gameVal W (m + 1) hs st ≤
          msgGameVal W m hs z + α * Real.log (m : ℝ) + e +
            (hs.map (fun h => h ^ 2)).sum * (W.L ^ 2 / (2 * α))
  | [], _, e, st, z, inv => by
    simp only [gameVal, msgGameVal, List.map_nil, List.sum_nil, zero_mul, add_zero]
    rw [terminalVal_le_iff]
    obtain ⟨slot, hslot_inj, hslot_bd⟩ := inv.atoms_ok
    constructor
    · intro i x r hi
      have hcl := inv.cloud_ok i x r hi
      have h0 := shadowSoftmin_le_coord (by omega : 0 < m) hα z ⟨0, by omega⟩
      have h1 := shadowSoftmin_le_coord (by omega : 0 < m) hα z ⟨1, by omega⟩
      have hmin : shadowSoftmin α z ≤ min (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) + α * Real.log (m : ℝ) := by
        rw [← min_add_add_right]; exact le_min h0 h1
      have hsec := le_msgSecondMax hm z (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
      linarith
    · intro i j x₁ x₂ hne hi hj
      have h1 := hslot_bd i x₁ hi
      have h2 := hslot_bd j x₂ hj
      have hne_s : slot i ≠ slot j := fun heq =>
        hne (hslot_inj i j (by rw [hi]; rfl) (by rw [hj]; rfl) heq)
      have hmin : min x₁ x₂ ≤ min (z (slot i)) (z (slot j)) + (α * Real.log (m : ℝ) + e) := by
        rw [← min_add_add_right]
        exact min_le_min (by linarith) (by linarith)
      linarith [le_msgSecondMax hm z hne_s]
  | h :: hs, hpos_list, e, st, z, inv => by
    classical
    have hh : 0 < h := hpos_list h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 < r := fun r hr => hpos_list r (List.mem_cons_of_mem h hr)
    have hhs_nn : ∀ r ∈ hs, 0 ≤ r := fun r hr => (hhs r hr).le
    have ih := gameVal_zero_le_msgGameVal_aux W hpos hm hα hs hhs
    have hbdd := gameVal_step_bdd W hpos (m + 1) hh.le hhs_nn st
    have hlip_tail : MsgLip m (msgGameVal W m hs) := by
      clear ih hbdd inv z st h hh hpos_list hhs
      induction hs with
      | nil => exact msgSecondMax_lip hm
      | cons h0 t iht =>
        exact S_msg_lip W hpos (hhs_nn h0 List.mem_cons_self)
          (iht (fun r hr => hhs_nn r (List.mem_cons_of_mem h0 hr)))
    have hbdd_m := S_msg_step_bdd W hpos hh.le hlip_tail z
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    -- Boltzmann weights `p_k = exp(-z_k / α) / Z`
    let Z := ∑ k : Fin m, Real.exp (-z k / α)
    have hZ : 0 < Z := Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
    let p : Simplex (Fin m) :=
      { val := fun k => Real.exp (-z k / α) / Z
        nonneg := fun k => div_nonneg (Real.exp_pos _).le hZ.le
        sum_eq_one := by rw [← Finset.sum_div, div_self hZ.ne'] }
    unfold gameVal msgGameVal stepVal S_msg
    apply ciSup_le
    intro reorg
    have inv1 : ZeroShadowInv m α e reorg.next z := inv.reorg hm hα reorg
    obtain ⟨slot1, hslot1_inj, hslot1_bd⟩ := inv1.atoms_ok
    suffices hgoal :
        (⨅ assign : MinAssign X reorg.next,
          ⨆ upd : UpdateMove W (m + 1) h reorg.next assign,
            h * entropy upd.Q + gameVal W (m + 1) hs upd.next) ≤
        (⨅ a : Fin m → X,
          ⨆ Q : Simplex Y,
            h * entropy Q + msgGameVal W m hs (fun k => z k + h * ∑ y : Y, Q y * Real.log (W.prob (a k) y))) +
          α * Real.log (m : ℝ) + e + ((h :: hs).map (fun r => r ^ 2)).sum * (W.L ^ 2 / (2 * α)) by
      exact hgoal
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply le_ciInf
    intro a
    rw [sub_le_iff_le_add, sub_le_iff_le_add, sub_le_iff_le_add]
    -- Pushforward of `p` along `a : Fin m → X` to define `π_p : Simplex X`.
    let πp : Simplex X :=
      { val := fun x => ∑ k : Fin m, if a k = x then p k else 0
        nonneg := fun x => Finset.sum_nonneg (fun k _ => by split_ifs <;> [exact p.nonneg k; exact le_rfl])
        sum_eq_one := by
          rw [Finset.sum_comm]
          have h1 : ∀ k : Fin m, (∑ x : X, if a k = x then p k else 0) = p k := fun k => by
            simp
          simp_rw [h1]
          exact p.sum_eq_one }
    let assign : MinAssign X reorg.next :=
      { cloudDist := fun _ => πp
        atomInput := fun j => a (slot1 j) }
    refine (ciInf_le (hbdd.2.1 reorg) assign).trans ?_
    apply ciSup_le
    intro upd
    let Δz : Fin m → ℝ := fun k => h * ∑ y : Y, upd.Q y * Real.log (W.prob (a k) y)
    let z' : Fin m → ℝ := fun k => z k + Δz k
    have hΔz_bd : ∀ k : Fin m, |Δz k| ≤ h * W.L := by
      intro k; dsimp [Δz]
      rw [abs_mul, abs_of_pos hh]
      apply mul_le_mul_of_nonneg_left _ hh.le
      rw [abs_le]
      constructor
      · calc -W.L = ∑ y : Y, upd.Q y * (-W.L) := by rw [← Finset.sum_mul, upd.Q.sum_eq_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos _ y)) (upd.Q.nonneg y))
      · exact (Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (upd.Q.nonneg y) (W.log_prob_le_zero _ y))).trans W.L_nonneg
    have hsoft := softmin_taylor_lower α hα z Δz hΔz_bd
    dsimp only at hsoft
    have hsoft_sm : shadowSoftmin α z + (∑ k : Fin m, p k * Δz k) - (h * W.L) ^ 2 / (2 * α) ≤
        shadowSoftmin α z' := by
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hZ' : 0 < ∑ k : Fin m, Real.exp (-z' k / α) :=
        Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
      unfold shadowSoftmin
      rw [Real.log_div hZ.ne' hmpos.ne', Real.log_div hZ'.ne' hmpos.ne']
      have hneg_eq : (∑ k : Fin m, Real.exp (-z' k / α)) = ∑ k : Fin m, Real.exp (-(z k + Δz k) / α) := by
        apply Finset.sum_congr rfl; intro k _; rfl
      rw [hneg_eq]
      dsimp [p, Z] at hsoft ⊢
      linarith
    have hfinf_eq : h * f_inf W πp upd.Q = ∑ k : Fin m, p k * Δz k := by
      unfold f_inf ell_inf
      dsimp [πp, Δz]
      rw [Finset.mul_sum]
      calc ∑ y : Y, h * (upd.Q y * ∑ x : X, (∑ k : Fin m, if a k = x then p k else 0) * Real.log (W.prob x y))
          = ∑ y : Y, ∑ x : X, ∑ k : Fin m, if a k = x then p k * (h * (upd.Q y * Real.log (W.prob (a k) y))) else 0 := by
            apply Finset.sum_congr rfl; intro y _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _
            split_ifs with hax
            · rw [hax]; ring
            · simp
        _ = ∑ y : Y, ∑ k : Fin m, ∑ x : X, if a k = x then p k * (h * (upd.Q y * Real.log (W.prob (a k) y))) else 0 := by
            apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
        _ = ∑ y : Y, ∑ k : Fin m, p k * (h * (upd.Q y * Real.log (W.prob (a k) y))) := by
            apply Finset.sum_congr rfl; intro y _
            apply Finset.sum_congr rfl; intro k _; simp
        _ = ∑ k : Fin m, p k * (h * ∑ y : Y, upd.Q y * Real.log (W.prob (a k) y)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.mul_sum, Finset.mul_sum]
    have hinv2 : ZeroShadowInv m α (e + h ^ 2 * (W.L ^ 2 / (2 * α))) upd.next z' := by
      refine ⟨?_, ?_⟩
      · intro j x' r' hj
        have hvu := upd.valid j
        cases hp : reorg.next.recs[upd.parent j] with
        | cloud x r =>
          simp only [hj, hp, assign] at hvu
          rcases hvu with ⟨hb0, _, hhb, hx', hr'⟩
          have hcl := inv1.cloud_ok (upd.parent j) x r hp
          have hb_zero : upd.spend j = 0 := by
            have h1 : h * upd.spend j ≤ 0 := by linarith [hcl.1]
            have h2 : 0 ≤ h * upd.spend j := mul_nonneg hh.le hb0
            have h3 : h * upd.spend j = 0 := le_antisymm h1 h2
            exact (mul_eq_zero.mp h3).resolve_left hh.ne'
          rw [hb_zero, mul_zero, sub_zero, hcl.1] at hr'
          rw [hb_zero, F_gain_zero W hpos πp upd.Q, hfinf_eq] at hx'
          have hq_eq : (h * W.L) ^ 2 / (2 * α) = h ^ 2 * (W.L ^ 2 / (2 * α)) := by ring
          exact ⟨hr', by linarith [hcl.2, hsoft_sm, hq_eq]⟩
        | atom _ => simp [hj, hp] at hvu
      · refine ⟨fun j => slot1 (upd.parent j), ?_, ?_⟩
        · intro j₁ j₂ hj₁ hj₂ heq
          have hp1 : (reorg.next.recs[upd.parent j₁]).isCloud = false := by
            have hvu := upd.valid j₁
            cases h1 : upd.next.recs[j₁] <;> cases h0 : reorg.next.recs[upd.parent j₁] <;>
              simp_all [Record.isCloud]
          have hp2 : (reorg.next.recs[upd.parent j₂]).isCloud = false := by
            have hvu := upd.valid j₂
            cases h1 : upd.next.recs[j₂] <;> cases h0 : reorg.next.recs[upd.parent j₂] <;>
              simp_all [Record.isCloud]
          exact upd.atom_inj j₁ j₂ hp1 (hslot1_inj _ _ hp1 hp2 heq)
        · intro j x' hj
          have hvu := upd.valid j
          cases hp : reorg.next.recs[upd.parent j] with
          | cloud _ _ => simp [hj, hp] at hvu
          | atom x =>
            simp only [hj, hp, assign] at hvu
            have hbd := hslot1_bd (upd.parent j) x hp
            have hqnn : 0 ≤ h ^ 2 * (W.L ^ 2 / (2 * α)) := by positivity
            dsimp [z', Δz]
            linarith
    have hih := ih (e + h ^ 2 * (W.L ^ 2 / (2 * α))) upd.next z' hinv2
    have hsup_m := le_ciSup (hbdd_m.1 a) upd.Q
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- CY §2 upper bound: for `m ≥ 2`, `D ≥ 1`, `α > 0`,
    `V_{m+1, D}(0) ≤ A_msg W m D + α * ln m + L^2 / (2 * D * α)`. -/
theorem V_KD_zero_le_A_msg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m D : ℕ} (hm : 2 ≤ m) (hD : 1 ≤ D)
    {α : ℝ} (hα : 0 < α) :
    V_KD W (m + 1) D (Nat.succ_pos m) 0 le_rfl ≤
      A_msg W m D + α * Real.log (m : ℝ) + W.L ^ 2 / (2 * (D : ℝ) * α) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let h : ℝ := 1 / (D : ℝ)
  have hh : 0 < h := one_div_pos.mpr hDpos
  have hinv0 : ZeroShadowInv m α 0 (initState (m + 1) (Nat.succ_pos m) 0 le_rfl) (fun _ => 0) := by
    refine ⟨?_, ?_⟩
    · intro i x r hi
      have h0 : i = ⟨0, by simp [initState]⟩ := Fin.ext (by have := i.2; simp [initState] at this; omega)
      subst h0
      change Record.cloud 0 0 = Record.cloud x r at hi
      cases hi
      rw [shadowSoftmin_zero (by omega : 0 < m), add_zero]
      exact ⟨rfl, le_rfl⟩
    · refine ⟨fun _ => ⟨0, by omega⟩, ?_, ?_⟩
      · intro i _ hi _ _
        have h0 : i = ⟨0, by simp [initState]⟩ := Fin.ext (by have := i.2; simp [initState] at this; omega)
        subst h0; simp [initState, Record.isCloud] at hi
      · intro i _ hi
        have h0 : i = ⟨0, by simp [initState]⟩ := Fin.ext (by have := i.2; simp [initState] at this; omega)
        subst h0; simp [initState] at hi
  have haux := gameVal_zero_le_msgGameVal_aux W hpos hm hα (List.replicate D h)
    (fun r hr => by rw [(List.mem_replicate.mp hr).2]; exact hh) 0 _ _ hinv0
  rw [msgGameVal_replicate W m h D (fun _ => 0)] at haux
  have hmap_sum : ((List.replicate D h).map (fun r => r ^ 2)).sum = 1 / (D : ℝ) := by
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    dsimp [h]; field_simp [hDpos.ne']
  rw [hmap_sum, add_zero] at haux
  have hEq : 1 / (D : ℝ) * (W.L ^ 2 / (2 * α)) = W.L ^ 2 / (2 * (D : ℝ) * α) := by
    field_simp [hDpos.ne', hα.ne']
  unfold V_KD A_msg
  linarith

/-- **CY §2 Eq. (2) Zero-Rate Identity**: for all `m ≥ 2`, `v_{m+1}(W, 0) = -B_msg W m`. -/
theorem v_K_zero_eq_neg_B_msg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} (hm : 2 ≤ m) :
    v_K W (m + 1) (Nat.succ_pos m) 0 le_rfl = -B_msg W m := by
  have hv := tendsto_V_KD_succ_v_K W hpos (m + 1) (Nat.succ_pos m) 0 le_rfl
  have hA : Tendsto (fun d : ℕ => A_msg W m (d + 1)) atTop (𝓝 (-B_msg W m)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_A_msg_neg_B_msg W hpos hm)
  apply le_antisymm
  · have herr : Tendsto (fun d : ℕ =>
        (1 / Real.sqrt ((d : ℝ) + 1)) * Real.log (m : ℝ) +
          W.L ^ 2 / (2 * ((d : ℝ) + 1) * (1 / Real.sqrt ((d : ℝ) + 1)))) atTop (𝓝 0) := by
      have hinv_sqrt : Tendsto (fun d : ℕ => 1 / Real.sqrt ((d : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun d : ℕ => ((d : ℝ) + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h2 : Tendsto (fun d : ℕ => Real.sqrt ((d : ℝ) + 1)) atTop atTop :=
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1).congr (fun d => by
            dsimp only [Function.comp_apply]
            exact (Real.sqrt_eq_rpow _).symm)
        exact tendsto_const_nhds.div_atTop h2
      have hrew : ∀ d : ℕ,
          (1 / Real.sqrt ((d : ℝ) + 1)) * Real.log (m : ℝ) +
            W.L ^ 2 / (2 * ((d : ℝ) + 1) * (1 / Real.sqrt ((d : ℝ) + 1))) =
          (Real.log (m : ℝ) + W.L ^ 2 / 2) * (1 / Real.sqrt ((d : ℝ) + 1)) := by
        intro d
        have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        have hs : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr hd
        have hsq : (Real.sqrt ((d : ℝ) + 1)) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt hd.le
        field_simp [hs.ne', hd.ne']
        nlinarith [hsq]
      simp_rw [hrew]
      simpa using hinv_sqrt.const_mul (Real.log (m : ℝ) + W.L ^ 2 / 2)
    have hhi : Tendsto (fun d : ℕ =>
        A_msg W m (d + 1) + ((1 / Real.sqrt ((d : ℝ) + 1)) * Real.log (m : ℝ) +
          W.L ^ 2 / (2 * ((d : ℝ) + 1) * (1 / Real.sqrt ((d : ℝ) + 1))))) atTop (𝓝 (-B_msg W m)) := by
      simpa using hA.add herr
    refine le_of_tendsto_of_tendsto hv hhi (Eventually.of_forall (fun d => ?_))
    have h1 := V_KD_zero_le_A_msg W hpos hm (Nat.succ_pos d)
      (α := 1 / Real.sqrt ((d : ℝ) + 1)) (by positivity)
    push_cast at h1
    linarith
  · exact le_of_tendsto_of_tendsto hA hv
      (Eventually.of_forall (fun d => A_msg_le_V_KD_zero W hpos hm (Nat.succ_pos d)))

/-- **CY §2 Eq. (2) in Layer-Exponent Form**: for all `m ≥ 2`, `E^{[m+1]}(W, 0) = B_msg W m`. -/
theorem E_layer_zero_eq_B_msg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} (hm : 2 ≤ m) :
    E_layer W (m + 1) (Nat.succ_pos m) 0 le_rfl = B_msg W m := by
  unfold E_layer
  rw [v_K_zero_eq_neg_B_msg W hpos hm]
  ring

/-! ### 4. Order-of-Limits Collapse (CY §4 Eq. (4)) -/

/-- Pigeonhole atom survival: `2 * |X|^k` atoms at score `≥ x` guarantee `gameVal ≥ x` over `k` steps. -/
private lemma gameVal_ge_of_many_atoms {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) →
      ∀ (st : GameState K) (x : ℝ),
        2 * (Fintype.card X) ^ hs.length ≤
          (Finset.univ.filter (fun i : Fin st.recs.length =>
            (st.recs[i]).isCloud = false ∧ x ≤ (st.recs[i]).score)).card →
        x ≤ gameVal W K hs st
  | [], _, st, x, hcard => by
    simp only [List.length_nil, pow_zero, mul_one] at hcard
    have hgt : 1 < (Finset.univ.filter (fun i : Fin st.recs.length =>
        (st.recs[i]).isCloud = false ∧ x ≤ (st.recs[i]).score)).card := by omega
    obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp hgt
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    cases h1 : st.recs[i] with
    | cloud _ _ => simp [h1, Record.isCloud] at hi'
    | atom x₁ =>
      cases h2 : st.recs[j] with
      | cloud _ _ => simp [h2, Record.isCloud] at hj'
      | atom x₂ =>
        rw [h1] at hi'; rw [h2] at hj'
        exact (le_min hi'.2 hj'.2).trans (le_terminalVal_of_atoms st hne h1 h2)
  | h :: hs, hnn, st, x, hcard => by
    classical
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have ih := gameVal_ge_of_many_atoms W hpos K hs hhs
    have hbdd := gameVal_step_bdd W hpos K hh hhs st
    unfold gameVal stepVal
    refine le_trans ?_ (le_ciSup hbdd.2.2 (ReorgMove.id st))
    apply le_ciInf
    intro assign
    let good : Finset (Fin st.recs.length) :=
      Finset.univ.filter (fun i => (st.recs[i]).isCloud = false ∧ x ≤ (st.recs[i]).score)
    -- Pigeonhole over `a : X` for `assign.atomInput` restricted to `good`.
    have hex_a : ∃ a₀ : X, 2 * (Fintype.card X) ^ hs.length ≤
        (good.filter (fun i => assign.atomInput i = a₀)).card := by
      by_contra hall
      push Not at hall
      have hsum_eq : ∑ a : X, (good.filter (fun i => assign.atomInput i = a)).card = good.card :=
        (Finset.card_eq_sum_card_fiberwise (f := assign.atomInput)
          (fun i _ => Finset.mem_univ (assign.atomInput i))).symm
      have hsum_lt : ∑ a : X, (good.filter (fun i => assign.atomInput i = a)).card <
          ∑ _a : X, (2 * (Fintype.card X) ^ hs.length) := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro a _; exact hall a
      rw [hsum_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
      simp only [List.length_cons, pow_succ] at hcard
      have heq : Fintype.card X * (2 * Fintype.card X ^ hs.length) =
          2 * (Fintype.card X ^ hs.length * Fintype.card X) := by ring
      have hgood_ge : 2 * (Fintype.card X ^ hs.length * Fintype.card X) ≤ good.card := hcard
      omega
    obtain ⟨a₀, ha₀⟩ := hex_a
    let Q₀ : Simplex Y := ⟨W.prob a₀, W.nonneg a₀, W.row_sum a₀⟩
    let upd := UpdateMove.stayZero W h (ReorgMove.id st).next assign Q₀
    have hle_u := le_ciSup (hbdd.1 (ReorgMove.id st) assign) upd
    have hlen_eq : st.recs.length = upd.next.recs.length := by
      simp [upd, UpdateMove.stayZero, ReorgMove.id]
    have hkl0 : entropy Q₀ + ∑ y : Y, Q₀ y * Real.log (W.prob a₀ y) = 0 := by
      unfold entropy; dsimp [Q₀]; ring
    let x' : ℝ := x + h * ∑ y : Y, Q₀ y * Real.log (W.prob a₀ y)
    have hcard' : 2 * (Fintype.card X) ^ hs.length ≤
        (Finset.univ.filter (fun j : Fin upd.next.recs.length =>
          (upd.next.recs[j]).isCloud = false ∧ x' ≤ (upd.next.recs[j]).score)).card := by
      let S_src : Finset (Fin st.recs.length) := good.filter (fun i => assign.atomInput i = a₀)
      let f : Fin st.recs.length → Fin upd.next.recs.length := fun i => i.cast hlen_eq
      have hinj : Function.Injective f := fun _ _ heq => fin_ext_val heq
      have hsub : S_src.image f ⊆ Finset.univ.filter (fun j : Fin upd.next.recs.length =>
          (upd.next.recs[j]).isCloud = false ∧ x' ≤ (upd.next.recs[j]).score) := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have hi_good := (Finset.mem_filter.mp hi).1
        have hi_inp : assign.atomInput i = a₀ := (Finset.mem_filter.mp hi).2
        have hi_props := (Finset.mem_filter.mp hi_good).2
        have hget : upd.next.recs[f i] =
            match st.recs[i] with
            | .cloud xc sc => Record.cloud (xc + h * F_gain W (assign.cloudDist i) Q₀ 0) sc
            | .atom xa => Record.atom (xa + h * ∑ y : Y, Q₀ y * Real.log (W.prob (assign.atomInput i) y)) :=
          List.getElem_ofFn _
        cases hst_i : st.recs[i] with
        | cloud _ _ => simp [hst_i, Record.isCloud] at hi_props
        | atom xa =>
          rw [hst_i] at hi_props
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [hget, hst_i]; rfl
          · rw [hget, hst_i, hi_inp]; dsimp [Record.score, x'] at hi_props ⊢; linarith
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective S_src hinj] at h1
      exact ha₀.trans h1
    have hih := ih upd.next x' hcard'
    have hQeq : upd.Q = Q₀ := rfl
    rw [hQeq] at hle_u
    dsimp [x'] at hih
    nlinarith [hkl0]

/-- Helper for CY §4: with `K = 1 + 2 * |X|^D`, Max maintains `x + r = R` via `q = 1` Gibbs
    until `r < h * L`, then extracts `2 * |X|^D` atoms for pigeonhole survival. -/
private lemma reverse_order_lower_aux {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {D : ℕ} (hD : 1 ≤ D) (_R : ℝ) :
    let h : ℝ := 1 / (D : ℝ)
    let K : ℕ := 1 + 2 * (Fintype.card X) ^ D
    ∀ (k : ℕ), k ≤ D →
      ∀ (x r : ℝ) (hr : 0 ≤ r),
        let st : GameState K :=
          ⟨[Record.cloud x r], by simp, by dsimp [K]; omega, ⟨_, List.mem_singleton_self _, rfl⟩,
            by intro x0 r0 hm; cases List.mem_singleton.mp hm; exact hr⟩
        x + r - h * W.L ≤ gameVal W K (List.replicate k h) st := by
  intro h K k hk
  induction k with
  | zero =>
    intro x r hr
    simp only [List.replicate_zero, gameVal]
    let st : GameState K :=
      ⟨[Record.cloud x r], by simp, by dsimp [K]; omega, ⟨_, List.mem_singleton_self _, rfl⟩,
        by intro x0 r0 hm; cases List.mem_singleton.mp hm; exact hr⟩
    have h1 := le_terminalVal_of_cloud st ⟨0, by simp [st]⟩ rfl
    have hh : 0 ≤ h := by positivity
    nlinarith [W.L_nonneg]
  | succ k ih =>
    intro x r hr
    have hh : 0 ≤ h := by positivity
    have hhs : ∀ u ∈ List.replicate k h, 0 ≤ u := fun u hu => by
      rw [(List.mem_replicate.mp hu).2]; exact hh
    let st : GameState K :=
      ⟨[Record.cloud x r], by simp, by dsimp [K]; omega, ⟨_, List.mem_singleton_self _, rfl⟩,
        by intro x0 r0 hm; cases List.mem_singleton.mp hm; exact hr⟩
    have hbdd := gameVal_step_bdd W hpos K hh hhs st
    by_cases hrem : h * W.L ≤ r
    · -- Still have budget `r ≥ h * L`: play `q = 1` Gibbs response (`Λ(1) = 0`), keeping `x' + r' + h H = x + r`!
      rw [List.replicate_succ]
      unfold gameVal stepVal
      refine le_trans ?_ (le_ciSup hbdd.2.2 (ReorgMove.id st))
      apply le_ciInf
      intro assign
      let π := assign.cloudDist ⟨0, by simp [ReorgMove.id, st]⟩
      let Q : Simplex Y :=
        { val := fun y => ∑ a : X, π a * W.prob a y
          nonneg := fun y => Finset.sum_nonneg (fun a _ => mul_nonneg (π.nonneg a) (W.nonneg a y))
          sum_eq_one := by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, W.row_sum, mul_one]; exact π.sum_eq_one }
      have hQ_pos : ∀ y : Y, 0 < Q y := fun y => by
        obtain ⟨a₀, ha₀⟩ := simplex_exists_pos π
        exact lt_of_lt_of_le (mul_pos ha₀ (hpos a₀ y))
          (Finset.single_le_sum (fun a _ => mul_nonneg (π.nonneg a) (W.nonneg a y)) (Finset.mem_univ a₀))
      have hgibbs1 : entropy Q + f_price W π Q 1 = 0 := by
        unfold entropy f_price ell
        have hterm : ∀ y : Y, Q y * (1 * Real.log (∑ a : X, π a * (W.prob a y) ^ (1 / (1 : ℝ)))) =
            Q y * Real.log (Q y) := by
          intro y; simp [Q]
        simp_rw [hterm]
        ring
      have hdual := F_gain_exact_dual_at W hpos π Q le_rfl
      set b := -f_price_deriv W π Q 1
      have hhb : h * b ≤ r := (mul_le_mul_of_nonneg_left hdual.2.1 hh).trans hrem
      have hr' : 0 ≤ r - h * b := sub_nonneg.mpr hhb
      let nextSt : GameState K :=
        ⟨[Record.cloud (x + h * F_gain W π Q b) (r - h * b)], by simp, by dsimp [K]; omega,
          ⟨_, List.mem_singleton_self _, rfl⟩,
          by intro x0 r0 hm; cases List.mem_singleton.mp hm; exact hr'⟩
      let upd : UpdateMove W K h (ReorgMove.id st).next assign :=
        { Q := Q
          next := nextSt
          parent := fun _ => ⟨0, by simp [ReorgMove.id, st]⟩
          spend := fun _ => b
          valid := fun j => by
            have hj : j = ⟨0, by simp [nextSt]⟩ :=
              Fin.ext (by have hlen : nextSt.recs.length = 1 := rfl; have := j.2; dsimp; omega)
            subst hj
            exact ⟨hdual.1, hdual.2.1, hhb, rfl, rfl⟩
          atom_inj := fun _ _ hat _ => by simp [ReorgMove.id, st, Record.isCloud] at hat }
      have hsup := le_ciSup (hbdd.1 (ReorgMove.id st) assign) upd
      have hih := ih (Nat.le_of_succ_le hk) (x + h * F_gain W π Q b) (r - h * b) hr'
      have hgain_eq : F_gain W π Q b - b = f_price W π Q 1 := by linarith [hdual.2.2]
      change h * entropy Q + gameVal W K (List.replicate k h) nextSt ≤ _ at hsup
      dsimp only at hih
      nlinarith [hgibbs1, hgain_eq]
    · -- Budget `r < h * L`: extract `2 * |X|^D` atoms at score `x ≥ x + r - h * L` and use pigeonhole!
      push Not at hrem
      let M : ℕ := 2 * (Fintype.card X) ^ D
      let st1 : GameState K :=
        { recs := Record.cloud x r :: List.replicate M (Record.atom x)
          len_pos := by simp
          len_le := by simp [K, M]
          has_cloud := ⟨Record.cloud x r, List.mem_cons_self, rfl⟩
          rate_nonneg := by
            intro x0 r0 hmem
            rcases List.mem_cons.mp hmem with h1 | h2
            · cases h1; exact hr
            · exact Record.noConfusion (List.mem_replicate.mp h2).2 }
      let reorg1 : ReorgMove K st :=
        { next := st1
          parent := fun _ => ⟨0, by simp [st]⟩
          valid := fun j => by
            cases hj : j.1 with
            | zero =>
              have h0 : st1.recs[j] = Record.cloud x r := by simp [st1, hj]
              have hp : st.recs[(⟨0, by simp [st]⟩ : Fin st.recs.length)] = Record.cloud x r := rfl
              change match st1.recs[j], st.recs[(⟨0, by simp [st]⟩ : Fin st.recs.length)] with
                | .cloud x' s', .cloud x s => x' = x ∧ s' = s
                | .atom x', .cloud x _ => x' = x
                | .atom x', .atom x => x' = x
                | .cloud _ _, .atom _ => False
              rw [h0, hp]; exact ⟨rfl, rfl⟩
            | succ idx =>
              have h1 : st1.recs[j] = Record.atom x := by
                have hget : st1.recs[j.1]'j.2 = (List.replicate M (Record.atom x))[idx]'(by
                  have := j.2; simp [st1] at this; rw [List.length_replicate]; omega) := by simp [st1, hj]
                change st1.recs[j.1]'j.2 = Record.atom x
                rw [hget, List.getElem_replicate]
              have hp : st.recs[(⟨0, by simp [st]⟩ : Fin st.recs.length)] = Record.cloud x r := rfl
              change match st1.recs[j], st.recs[(⟨0, by simp [st]⟩ : Fin st.recs.length)] with
                | .cloud x' s', .cloud x s => x' = x ∧ s' = s
                | .atom x', .cloud x _ => x' = x
                | .atom x', .atom x => x' = x
                | .cloud _ _, .atom _ => False
              rw [h1, hp]
          atom_inj := fun _ _ hat _ => by simp [st, Record.isCloud] at hat }
      -- Apply pigeonhole starting from `st1` (which has `M ≥ 2 * |X|^(k + 1)` atoms at score `x`).
      have hpow_le : 2 * (Fintype.card X) ^ (k + 1) ≤ M := by
        dsimp [M]
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right Fintype.card_pos hk)
      have hcard_st1 : M ≤ (Finset.univ.filter (fun i : Fin st1.recs.length =>
          (st1.recs[i]).isCloud = false ∧ x ≤ (st1.recs[i]).score)).card := by
        let f : Fin M → Fin st1.recs.length := fun i => ⟨i.1 + 1, by simp [st1]⟩
        have hinj : Function.Injective f := fun _ _ heq => Fin.ext (by
          have := congr_arg Fin.val heq; dsimp [f] at this; omega)
        have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun i : Fin st1.recs.length =>
            (st1.recs[i]).isCloud = false ∧ x ≤ (st1.recs[i]).score) := by
          intro j hj
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
          have hget : st1.recs[f i] = Record.atom x := by
            have hg : st1.recs[(f i).1]'(f i).2 =
                (List.replicate M (Record.atom x))[i.1]'(by rw [List.length_replicate]; exact i.2) := by
              simp [st1, f]
            change st1.recs[(f i).1]'(f i).2 = Record.atom x
            rw [hg, List.getElem_replicate]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [hget]; rfl
          · rw [hget]; exact le_rfl
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      -- First step from `st` uses `reorg1`, then follows `gameVal_ge_of_many_atoms` from `st1`.
      have hge_st1 : x ≤ gameVal W K (List.replicate (k + 1) h) st1 :=
        gameVal_ge_of_many_atoms W hpos K (List.replicate (k + 1) h)
          (fun u hu => by rw [(List.mem_replicate.mp hu).2]; exact hh) st1 x
          (by simpa [List.length_replicate] using hpow_le.trans hcard_st1)
      have hreorg_le : gameVal W K (List.replicate (k + 1) h) st1 ≤
          gameVal W K (List.replicate (k + 1) h) st := by
        rw [List.replicate_succ]
        unfold gameVal stepVal
        apply ciSup_le
        intro r2
        exact le_ciSup hbdd.2.2 (reorg1.comp r2)
      linarith

/-- **CY §4 Eq. (4) Order-of-Limits Collapse**:
    exchanging `sup_K` and `inf_D` collapses the reliability exponent to `0` (`inf_D sup_K = R`). -/
theorem reverse_order_collapses {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    (⨅ d : ℕ, ⨆ k : ℕ, V_KD W (k + 1) (d + 1) (Nat.succ_pos k) R hR + W.L / ((d : ℝ) + 1)) = R := by
  have he : Tendsto (fun d : ℕ => W.L / ((d : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => ((d : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  apply RateChecks.Records.reverse_order
    (V := fun k d => V_KD W (k + 1) (d + 1) (Nat.succ_pos k) R hR)
    (e := fun d => W.L / ((d : ℝ) + 1)) he
  · intro d k
    exact (V_KD_bounds_tight W hpos (k + 1) (d + 1) (Nat.succ_pos k) R hR).2
  · intro d
    refine ⟨2 * (Fintype.card X) ^ (d + 1), ?_⟩
    have h := reverse_order_lower_aux W hpos (Nat.succ_pos d) R (d + 1) le_rfl 0 R hR
    have hKeq : 1 + 2 * (Fintype.card X) ^ (d + 1) = 2 * (Fintype.card X) ^ (d + 1) + 1 := by omega
    have hDcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    have hdiv : 1 / ((d + 1 : ℕ) : ℝ) * W.L = W.L / ((d : ℝ) + 1) := by
      rw [hDcast, one_div_mul_eq_div]
    unfold V_KD
    rw [zero_add, hdiv] at h
    have hmono := V_KD_mono_K W hpos (by omega : 1 ≤ 1 + 2 * (Fintype.card X) ^ (d + 1))
      (by omega : 1 + 2 * (Fintype.card X) ^ (d + 1) ≤ 2 * (Fintype.card X) ^ (d + 1) + 1)
      (d + 1) R hR
    exact h.trans hmono

end FeedbackDMC.TrackA
