module

public import FeedbackDMC.TrackD.PlanLP
public import RateChecks.EndpointEnergy

/-!
# Elimination of Lookahead Output-Distribution Knowledge (`DT` §1–5)

Formalizes Lemma `DT` (`消去预知输出分布的优势.md`) for finite asymmetric DMCs at the exact
critical message count, turning any feasible `DQ` planning solution `sol : DQSolution P ℝ b`
(which anticipates the block output distribution `Q ∈ 𝒩`) into a strictly causal online mixture
tracker that chooses its mixing distribution `γ : Simplex (Fin P.gridSize)` BEFORE seeing the
realized block output:

1. **Direct Hahn-Banach separation (`dt_separation`, `DT` (1), Catch #7)**:
   Applies Mathlib's `geometric_hahn_banach_open` directly to the closed-below convex epigraph
   `K = {v | ∃ Q ∈ 𝒬, ∀ q, v q ≤ Φ Q q}` and the open positive orthant `O = ℝ_{>0}^𝒩` (no Sion
   minimax theorem needed), yielding a causal grid mixing distribution `γ : Simplex (Fin P.gridSize)`
   whose `γ`-averaged weighted drift is `≤ 4 ν ∑ w_i z_i` uniformly over ALL `Q ∈ optOutputDists W`.
2. **Online causal tracking state (`DTState`, Catch #7 jump-count invariant)**:
   Explicitly maintains `∀ lbl ∈ active, lbl.node.jumps ≤ l_real` and
   `∀ π, 0 < nodeWeight π → π.depth = j ∧ π.jumps ≤ l_real`, guaranteeing that every tracked node
   before `j = P.H` and `l_real = P.J` is an internal node `DQInternalNode P`.
3. **One-step ordinary and jump updates (`dt_step_ord`, `dt_step_jump`, `DT` (2)–(4))**:
   Reuses `RateChecks.Endpoint.ordinary_energy`, `combine_jump`, `jump_factor`, and
   `withdrawal_step` verbatim to establish the one-step squared-error inequalities and the
   per-parent jump-mass inequality `DT` (4) for `RestoreCodeDU.lean`.
4. **Pathwise cumulative exit-loss & terminal mass theorem (`dt_pathwise_bound`, `DT` (5))**:
   Reuses `RateChecks.Endpoint.energy_trace` and `exit_mass` to prove along every valid causal
   history of ordinary outputs `Q_j ∈ optOutputDists W` and up to `P.J` jump columns `y ∈ ZCols W`:
   - every active batch's real-vs-plan cost deficit and energy are bounded,
   - total mass of all exited batches with overestimate `c - g > e` (even `≥ e`) is `≤ u`,
   - remaining non-exited mass satisfies the horizon cap `≤ a_+`, jump-cap decay `≤ a_0 / 4`,
     and unified scaled terminal bound `duScale * activeWeight ≤ (1 + 2 u) * a_+`.
-/

@[expose] public section

namespace FeedbackDMC.TrackD

open Finset BigOperators

/-! ### 1. `DQParams` Analytic Helpers, `duScale`, and `divCost` Convexity/Linearity -/

section Helpers

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] {W : DMC X Y} {e : ℚ}

lemma DQParams.L_lt_C_int (P : DQParams W e) : W.L < (P.C_int : ℝ) := by
  have hR0 : 0 ≤ R0 W := R0_nonneg W
  have hX : (0 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
  have hY : (0 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.cast_nonneg _
  linarith [P.hC_int]

lemma DQParams.ten_lt_C_int (P : DQParams W e) : (10 : ℝ) < (P.C_int : ℝ) := by
  have hL : 0 ≤ W.L := W.L_nonneg
  have hR0 : 0 ≤ R0 W := R0_nonneg W
  have hX : (0 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
  have hY : (0 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.cast_nonneg _
  linarith [P.hC_int]

lemma DQParams.θ_pos (P : DQParams W e) : 0 < P.θ := by
  unfold DQParams.θ
  have hC : (0 : ℚ) < (P.C_int : ℚ) := Nat.cast_pos.mpr P.C_int_pos
  exact div_pos P.he_pos (by linarith)

lemma DQParams.θ_lt_one (P : DQParams W e) : P.θ < 1 := by
  unfold DQParams.θ
  have hC : (10 : ℚ) < (P.C_int : ℚ) := by exact_mod_cast P.ten_lt_C_int
  have hden : (0 : ℚ) < 10 * (P.C_int : ℚ) := by linarith
  rw [div_lt_one hden]
  linarith [P.he_small]

lemma DQParams.ell_pos (P : DQParams W e) : 0 < P.ell :=
  mul_pos P.θ_pos P.hδ0_pos

lemma DQParams.ell_lt_one (P : DQParams W e) : P.ell < 1 := by
  unfold DQParams.ell
  have h1 : P.θ * P.δ0 ≤ P.θ * 1 := mul_le_mul_of_nonneg_left P.hδ0_le P.θ_pos.le
  linarith [P.θ_lt_one]

lemma DQParams.lam_pos (P : DQParams W e) : 0 < P.lam :=
  sub_pos.mpr P.ell_lt_one

lemma DQParams.lam_lt_one (P : DQParams W e) : P.lam < 1 :=
  sub_lt_self 1 P.ell_pos

lemma DQParams.lam_eq_real (P : DQParams W e) :
    (P.lam : ℝ) = 1 - (P.θ : ℝ) * (P.δ0 : ℝ) := by
  simp [DQParams.lam, DQParams.ell]

lemma DQParams.u_lt_half (P : DQParams W e) : (P.u : ℝ) < 1 / 2 := by
  have hα : 0 ≤ alphaPack W := alphaPack_nonneg W
  linarith [P.hu_lt2]

lemma DQParams.ω_lt_one (P : DQParams W e) : (P.ω : ℝ) < 1 := by
  have hα1 : alphaPack W ≤ 1 := by
    have h0 := alphaPack_le_normZeroErr W 0
    simpa [zeroErrMaxMsg_zero] using h0
  have ha0_le1 : (P.a0 : ℝ) ≤ 1 := P.ha0_le.trans hα1
  have hκ1 : 1 ≤ (kappaQ W : ℝ) := by exact_mod_cast one_le_kappaQ W
  have hθ1 : (P.θ : ℝ) < 1 := by exact_mod_cast P.θ_lt_one
  have hθ0 : (0 : ℝ) < (P.θ : ℝ) := Rat.cast_pos.mpr P.θ_pos
  have hδ0 : (0 : ℝ) < (P.δ0 : ℝ) := Rat.cast_pos.mpr P.hδ0_pos
  have hδ1 : (P.δ0 : ℝ) ≤ 1 := by exact_mod_cast P.hδ0_le
  have ha0_pos : (0 : ℝ) < (P.a0 : ℝ) := Rat.cast_pos.mpr P.ha0_pos
  have hω_ltR : (P.ω : ℝ) < ((P.θ : ℝ) * (P.δ0 : ℝ)) * (P.a0 : ℝ) / (100 * (kappaQ W : ℝ)) := by
    have h := Rat.cast_lt (K := ℝ).mpr P.hω_lt
    simpa [DQParams.θ] using h
  have hnum_le1 : ((P.θ : ℝ) * (P.δ0 : ℝ)) * (P.a0 : ℝ) ≤ 1 := by
    have h1 : (P.θ : ℝ) * (P.δ0 : ℝ) ≤ 1 := by nlinarith
    nlinarith
  have hden_ge100 : (100 : ℝ) ≤ 100 * (kappaQ W : ℝ) := by linarith
  have hdiv_le : ((P.θ : ℝ) * (P.δ0 : ℝ)) * (P.a0 : ℝ) / (100 * (kappaQ W : ℝ)) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  linarith

lemma DQParams.levelVal_nonneg (P : DQParams W e) (v : P.LevelIdx) :
    (0 : ℝ) ≤ (P.levelVal v : ℝ) := by
  have hv : (0 : ℚ) ≤ P.levelVal v := mul_nonneg (Nat.cast_nonneg _) P.hν_pos.le
  exact Rat.cast_nonneg.mpr hv

lemma DQParams.levelVal_le_C_int (P : DQParams W e) (v : P.LevelIdx) :
    (P.levelVal v : ℝ) ≤ (P.C_int : ℝ) := by
  have hvQ : P.levelVal v ≤ (P.C_int : ℚ) := by
    unfold DQParams.levelVal
    have hv_le : v.1 ≤ P.maxLevelIdx := Nat.lt_succ_iff.mp v.2
    have hfl : (P.maxLevelIdx : ℚ) ≤ (P.C_int : ℚ) / P.ν :=
      Nat.floor_le (div_nonneg (Nat.cast_nonneg _) P.hν_pos.le)
    have h1 : (v.1 : ℚ) ≤ (P.C_int : ℚ) / P.ν := (Nat.cast_le.mpr hv_le).trans hfl
    have h2 := mul_le_mul_of_nonneg_right h1 P.hν_pos.le
    rwa [div_mul_cancel₀ _ P.hν_pos.ne'] at h2
  exact_mod_cast hvQ

lemma DQParams.costVal_nonneg (P : DQParams W e) {j : ℕ} (c : P.CostIdx j) :
    (0 : ℝ) ≤ (P.costVal c : ℝ) := by
  have hc : (0 : ℚ) ≤ P.costVal c :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.h_pos.le) P.hν_pos.le
  exact Rat.cast_nonneg.mpr hc

lemma DQParams.costVal_le_mul_C_int (P : DQParams W e) {j : ℕ} (c : P.CostIdx j) :
    (P.costVal c : ℝ) ≤ (j : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) := by
  have hcQ : P.costVal c ≤ (j : ℚ) * P.h * (P.C_int : ℚ) := by
    unfold DQParams.costVal
    have hc_le : c.1 ≤ j * P.maxLevelIdx := Nat.lt_succ_iff.mp c.2
    have hfl : (P.maxLevelIdx : ℚ) ≤ (P.C_int : ℚ) / P.ν :=
      Nat.floor_le (div_nonneg (Nat.cast_nonneg _) P.hν_pos.le)
    have h1 : (c.1 : ℚ) ≤ (j : ℚ) * ((P.C_int : ℚ) / P.ν) := by
      calc (c.1 : ℚ) ≤ ((j * P.maxLevelIdx : ℕ) : ℚ) := Nat.cast_le.mpr hc_le
        _ = (j : ℚ) * (P.maxLevelIdx : ℚ) := Nat.cast_mul _ _
        _ ≤ (j : ℚ) * ((P.C_int : ℚ) / P.ν) := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg _)
    calc (c.1 : ℚ) * P.h * P.ν = (c.1 : ℚ) * P.ν * P.h := by ring
      _ ≤ ((j : ℚ) * ((P.C_int : ℚ) / P.ν)) * P.ν * P.h := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 P.hν_pos.le) P.h_pos.le
      _ = (j : ℚ) * P.h * (P.C_int : ℚ) := by field_simp [P.hν_pos.ne']
  exact_mod_cast hcQ

lemma DQParams.costVal_le_C_int (P : DQParams W e) {j : ℕ} (hj : j ≤ P.H) (c : P.CostIdx j) :
    (P.costVal c : ℝ) ≤ (P.C_int : ℝ) := by
  have h1 := P.costVal_le_mul_C_int c
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hjh : (j : ℝ) * (P.h : ℝ) ≤ 1 := by
    have hh : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
    rw [hh, mul_one_div, div_le_one hHpos]
    exact Nat.cast_le.mpr hj
  have h2 : (j : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) ≤ 1 * (P.C_int : ℝ) :=
    mul_le_mul_of_nonneg_right hjh (Nat.cast_nonneg _)
  linarith

/-- Elementary bound `(1 + u / H)^j ≤ 1 + 2 u` for all `j ≤ H` (`DU` §2). -/
lemma DQParams.one_add_u_div_H_pow_le (P : DQParams W e) {j : ℕ} (hj : j ≤ P.H) :
    (1 + (P.u : ℝ) / (P.H : ℝ)) ^ j ≤ 1 + 2 * (P.u : ℝ) := by
  have hu0 : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
  have hu_half : (P.u : ℝ) < 1 / 2 := P.u_lt_half
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hbase_ge1 : (1 : ℝ) ≤ 1 + (P.u : ℝ) / (P.H : ℝ) := by
    have : 0 ≤ (P.u : ℝ) / (P.H : ℝ) := div_nonneg hu0 hHpos.le
    linarith
  have hpow_mono : (1 + (P.u : ℝ) / (P.H : ℝ)) ^ j ≤ (1 + (P.u : ℝ) / (P.H : ℝ)) ^ P.H :=
    pow_le_pow_right₀ hbase_ge1 hj
  have h1 : 1 + (P.u : ℝ) / (P.H : ℝ) ≤ Real.exp ((P.u : ℝ) / (P.H : ℝ)) := by
    linarith [Real.add_one_le_exp ((P.u : ℝ) / (P.H : ℝ))]
  have h2 : (1 + (P.u : ℝ) / (P.H : ℝ)) ^ P.H ≤ Real.exp (P.u : ℝ) := by
    calc (1 + (P.u : ℝ) / (P.H : ℝ)) ^ P.H
        ≤ (Real.exp ((P.u : ℝ) / (P.H : ℝ))) ^ P.H :=
          pow_le_pow_left₀ (by linarith) h1 P.H
      _ = Real.exp ((P.H : ℝ) * ((P.u : ℝ) / (P.H : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (P.u : ℝ) := by
          congr 1; field_simp [hHpos.ne']
  have h3 : Real.exp (P.u : ℝ) ≤ 1 + 2 * (P.u : ℝ) := by
    have hneg : 1 - (P.u : ℝ) ≤ Real.exp (-(P.u : ℝ)) := by
      linarith [Real.add_one_le_exp (-(P.u : ℝ))]
    have h1mu_pos : 0 < 1 - (P.u : ℝ) := by linarith
    have hexp_pos : 0 < Real.exp (P.u : ℝ) := Real.exp_pos _
    have hmul : (1 - (P.u : ℝ)) * Real.exp (P.u : ℝ) ≤ 1 := by
      calc (1 - (P.u : ℝ)) * Real.exp (P.u : ℝ)
          ≤ Real.exp (-(P.u : ℝ)) * Real.exp (P.u : ℝ) :=
            mul_le_mul_of_nonneg_right hneg hexp_pos.le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpoly : 1 ≤ (1 - (P.u : ℝ)) * (1 + 2 * (P.u : ℝ)) := by nlinarith
    have hmul' : (1 - (P.u : ℝ)) * Real.exp (P.u : ℝ) ≤ (1 - (P.u : ℝ)) * (1 + 2 * (P.u : ℝ)) :=
      hmul.trans hpoly
    exact le_of_mul_le_mul_left hmul' h1mu_pos
  exact hpow_mono.trans (h2.trans h3)

/-- `DU` §2 batch-size scaling factor `A_{j, l} = (1 - ω) (1 + u / H)^j λ^l`. -/
noncomputable def duScale (P : DQParams W e) (j l : ℕ) : ℝ :=
  (1 - (P.ω : ℝ)) * (1 + (P.u : ℝ) / (P.H : ℝ)) ^ j * (P.lam : ℝ) ^ l

lemma duScale_nonneg (P : DQParams W e) (j l : ℕ) : 0 ≤ duScale P j l := by
  unfold duScale
  have h1 : 0 ≤ 1 - (P.ω : ℝ) := sub_nonneg.mpr P.ω_lt_one.le
  have h2 : 0 ≤ 1 + (P.u : ℝ) / (P.H : ℝ) := by
    have hu : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
    have hH : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
    positivity
  have h3 : (0 : ℝ) ≤ (P.lam : ℝ) := Rat.cast_nonneg.mpr P.lam_pos.le
  positivity

lemma duScale_step_ord (P : DQParams W e) (j l : ℕ) :
    duScale P (j + 1) l = duScale P j l * (1 + (P.u : ℝ) / (P.H : ℝ)) := by
  unfold duScale
  rw [pow_succ]
  ring

lemma duScale_step_jump (P : DQParams W e) (j l : ℕ) :
    duScale P (j + 1) (l + 1) =
      duScale P j l * (1 + (P.u : ℝ) / (P.H : ℝ)) * (P.lam : ℝ) := by
  unfold duScale
  rw [pow_succ, pow_succ]
  ring

lemma duScale_le_one_add_two_u_mul_lam (P : DQParams W e) {j : ℕ} (hj : j ≤ P.H) (l : ℕ) :
    duScale P j l ≤ (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) ^ l := by
  unfold duScale
  have h1 : 0 ≤ 1 - (P.ω : ℝ) := sub_nonneg.mpr P.ω_lt_one.le
  have h2 : 0 ≤ (P.lam : ℝ) ^ l := pow_nonneg (Rat.cast_nonneg.mpr P.lam_pos.le) l
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (P.one_add_u_div_H_pow_le hj) h1) h2

lemma duScale_le_two_mul_lam (P : DQParams W e) {j : ℕ} (hj : j ≤ P.H) (l : ℕ) :
    duScale P j l ≤ 2 * (P.lam : ℝ) ^ l := by
  have h1 := duScale_le_one_add_two_u_mul_lam P hj l
  have hω : (0 : ℝ) < (P.ω : ℝ) := Rat.cast_pos.mpr P.hω_pos
  have hu : (P.u : ℝ) < 1 / 2 := P.u_lt_half
  have hu0 : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
  have hlam : 0 ≤ (P.lam : ℝ) ^ l := pow_nonneg (Rat.cast_nonneg.mpr P.lam_pos.le) l
  have hcoef : (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) ≤ 2 := by nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right hcoef hlam)

lemma duScale_le_one_add_two_u (P : DQParams W e) {j : ℕ} (hj : j ≤ P.H) (l : ℕ) :
    duScale P j l ≤ 1 + 2 * (P.u : ℝ) := by
  have h1 := duScale_le_one_add_two_u_mul_lam P hj l
  have hω : (0 : ℝ) < (P.ω : ℝ) := Rat.cast_pos.mpr P.hω_pos
  have hu0 : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
  have hlam0 : (0 : ℝ) ≤ (P.lam : ℝ) := Rat.cast_nonneg.mpr P.lam_pos.le
  have hlam1 : (P.lam : ℝ) ≤ 1 := by exact_mod_cast P.lam_lt_one.le
  have hpow1 : (P.lam : ℝ) ^ l ≤ 1 := pow_le_one₀ hlam0 hlam1
  have hcoef : (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) ≤ 1 + 2 * (P.u : ℝ) := by nlinarith
  have hcoef_nn : 0 ≤ (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr P.ω_lt_one.le) (by linarith)
  calc duScale P j l
      ≤ (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) ^ l := h1
    _ ≤ (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) * 1 := mul_le_mul_of_nonneg_left hpow1 hcoef_nn
    _ ≤ 1 + 2 * (P.u : ℝ) := by linarith

/-- Finite convex mixture of simplices weighted by `γ : Simplex ι`. -/
noncomputable def mixSimplex {ι α : Type*} [Fintype ι] [Fintype α]
    (γ : Simplex ι) (U : ι → Simplex α) : Simplex α where
  val a := ∑ i : ι, γ i * U i a
  nonneg a := Finset.sum_nonneg fun i _ => mul_nonneg (γ.nonneg i) ((U i).nonneg a)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun i => (U i).sum_eq_one, mul_one]
    exact γ.sum_eq_one

@[simp]
lemma mixSimplex_apply {ι α : Type*} [Fintype ι] [Fintype α]
    (γ : Simplex ι) (U : ι → Simplex α) (a : α) :
    mixSimplex γ U a = ∑ i : ι, γ i * U i a := rfl

omit [Nonempty X] in
lemma colLoad_mixSimplex {ι : Type*} [Fintype ι]
    (W : DMC X Y) (γ : Simplex ι) (U : ι → Simplex X) (y : Y) :
    colLoad W (mixSimplex γ U) y = ∑ i : ι, γ i * colLoad W (U i) y := by
  simp_rw [colLoad_eq_sum_mul_suppMat, mixSimplex_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma mixSimplex_mem_coreBalancedInputs {ι : Type*} [Fintype ι]
    (W : DMC X Y) (γ : Simplex ι) (U : ι → Simplex X)
    (hU : ∀ i, U i ∈ coreBalancedInputs W) :
    mixSimplex γ U ∈ coreBalancedInputs W := by
  intro y hy
  rw [colLoad_mixSimplex]
  simp_rw [fun i => hU i y hy, ← Finset.sum_mul, γ.sum_eq_one, one_mul]

omit [Nonempty X] in
lemma divCost_mixSimplex_left {ι : Type*} [Fintype ι]
    (W : DMC X Y) (γ : Simplex ι) (U : ι → Simplex X) (Q : Y → ℝ) :
    divCost W (mixSimplex γ U) Q = ∑ i : ι, γ i * divCost W (U i) Q := by
  unfold divCost
  simp_rw [mixSimplex_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Convex combination of two simplices. -/
noncomputable def convSimplex {α : Type*} [Fintype α]
    (Q₁ Q₂ : Simplex α) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : Simplex α where
  val a := s * Q₁ a + t * Q₂ a
  nonneg a := add_nonneg (mul_nonneg hs (Q₁.nonneg a)) (mul_nonneg ht (Q₂.nonneg a))
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Q₁.sum_eq_one, Q₂.sum_eq_one]
    linarith

@[simp]
lemma convSimplex_apply {α : Type*} [Fintype α]
    (Q₁ Q₂ : Simplex α) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (a : α) :
    convSimplex Q₁ Q₂ hs ht hst a = s * Q₁ a + t * Q₂ a := rfl

lemma convSimplex_mem_optOutputDists (W : DMC X Y)
    {Q₁ Q₂ : Simplex Y} (hQ₁ : Q₁ ∈ optOutputDists W) (hQ₂ : Q₂ ∈ optOutputDists W)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    convSimplex Q₁ Q₂ hs ht hst ∈ optOutputDists W := by
  intro x
  have hrew : rowSuppMass W (convSimplex Q₁ Q₂ hs ht hst) x =
      s * rowSuppMass W Q₁ x + t * rowSuppMass W Q₂ x := by
    unfold rowSuppMass
    simp only [convSimplex_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hrew]
  have h1 := mul_le_mul_of_nonneg_left (hQ₁ x) hs
  have h2 := mul_le_mul_of_nonneg_left (hQ₂ x) ht
  have hst_mul : s * (1 / kappa W) + t * (1 / kappa W) = 1 / kappa W := by
    rw [← add_mul, hst, one_mul]
  linarith

/-- Convexity of `Q ↦ divCost W U Q` on `optOutputDists W` for every `U ∈ coreBalancedInputs W`. -/
lemma divCost_convex_optOutput (W : DMC X Y)
    {U : Simplex X} (hU : U ∈ coreBalancedInputs W)
    {Q₁ Q₂ : Simplex Y} (hQ₁ : Q₁ ∈ optOutputDists W) (hQ₂ : Q₂ ∈ optOutputDists W)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    divCost W U (convSimplex Q₁ Q₂ hs ht hst) ≤
      s * divCost W U Q₁ + t * divCost W U Q₂ := by
  classical
  let Q := convSimplex Q₁ Q₂ hs ht hst
  have hQ : Q ∈ optOutputDists W := convSimplex_mem_optOutputDists W hQ₁ hQ₂ hs ht hst
  have hκ_pos : 0 < kappa W := kappa_pos W
  rw [divCost_eq_closedForm W hU hQ, divCost_eq_closedForm W hU hQ₁, divCost_eq_closedForm W hU hQ₂]
  let c : Y → ℝ := fun y => ∑ x : X, if 0 < W.prob x y then U x * Real.log (W.prob x y) else 0
  have hlin :
      kappa W * ∑ y : Y, Q y * c y =
        s * (kappa W * ∑ y : Y, Q₁ y * c y) + t * (kappa W * ∑ y : Y, Q₂ y * c y) := by
    have hsum : ∑ y : Y, Q y * c y =
        s * (∑ y : Y, Q₁ y * c y) + t * (∑ y : Y, Q₂ y * c y) := by
      simp only [Q, convSimplex_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring
    rw [hsum]; ring
  have hconv_sum :
      ∑ y : Y, Q y * Real.log (kappa W * Q y) ≤
        s * (∑ y : Y, Q₁ y * Real.log (kappa W * Q₁ y)) +
        t * (∑ y : Y, Q₂ y * Real.log (kappa W * Q₂ y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hmul_conv := Real.convexOn_mul_log.2
      (Set.mem_Ici.mpr (mul_nonneg hκ_pos.le (Q₁.nonneg y)))
      (Set.mem_Ici.mpr (mul_nonneg hκ_pos.le (Q₂.nonneg y))) hs ht hst
    simp only [smul_eq_mul] at hmul_conv
    have hmix : s * (kappa W * Q₁ y) + t * (kappa W * Q₂ y) = kappa W * Q y := by
      dsimp only [Q]; simp only [convSimplex_apply]; ring
    rw [hmix] at hmul_conv
    have hdiv := mul_le_mul_of_nonneg_left hmul_conv (inv_nonneg.mpr hκ_pos.le)
    have hL : (kappa W)⁻¹ * (kappa W * Q y * Real.log (kappa W * Q y)) =
        Q y * Real.log (kappa W * Q y) := by field_simp [hκ_pos.ne']
    have hR : (kappa W)⁻¹ *
          (s * (kappa W * Q₁ y * Real.log (kappa W * Q₁ y)) +
           t * (kappa W * Q₂ y * Real.log (kappa W * Q₂ y))) =
        s * (Q₁ y * Real.log (kappa W * Q₁ y)) + t * (Q₂ y * Real.log (kappa W * Q₂ y)) := by
      field_simp [hκ_pos.ne']
    linarith
  change (∑ y : Y, Q y * Real.log (kappa W * Q y)) - kappa W * ∑ y : Y, Q y * c y ≤
      s * ((∑ y : Y, Q₁ y * Real.log (kappa W * Q₁ y)) - kappa W * ∑ y : Y, Q₁ y * c y) +
      t * ((∑ y : Y, Q₂ y * Real.log (kappa W * Q₂ y)) - kappa W * ∑ y : Y, Q₂ y * c y)
  linarith

private lemma list_sum_map_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    exact Fin.sum_univ_succ (fun i : Fin (t.length + 1) => f ((a :: t).get i))

private lemma list_sum_map_finRange {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have h := list_sum_map_eq_fin_sum (List.finRange n) f
  rw [h]
  refine Finset.sum_bij (fun i _ => ⟨i.1, by simpa [List.length_finRange] using i.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => Fin.ext (by simpa using congr_arg Fin.val heq))
    (fun j _ => ⟨⟨j.1, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => ?_)
  exact congrArg f (Fin.ext (by simp [List.get_eq_getElem]))

private lemma list_sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_sum_map_const_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

private lemma list_sum_map_mul_const {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, add_mul]

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; ring

private lemma list_sum_map_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a (List.mem_cons_self ..)) (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

private lemma list_sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private lemma list_sum_map_congr {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private lemma list_sum_map_filter_add_not {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum + ((l.filter fun a => !p a).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp] <;> linarith

private lemma list_sum_map_filter_eq_ite {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp, ih]

private lemma list_mem_sum_le {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ a ∈ l, 0 ≤ f a) {x : α} (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · have hrest : 0 ≤ (t.map f).sum := list_sum_map_nonneg t f fun b hb => hf b (List.mem_cons_of_mem _ hb)
      linarith
    · have ha : 0 ≤ f a := hf a (List.mem_cons_self ..)
      have hsub := ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) ht
      linarith

private lemma list_length_flatMap_le {α β : Type*} (l : List α) (g : α → List β) (k : ℕ)
    (hg : ∀ a ∈ l, (g a).length ≤ k) : (l.flatMap g).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hg a (List.mem_cons_self ..)
    have h2 := ih fun b hb => hg b (List.mem_cons_of_mem _ hb)
    omega

end Helpers

/-! ### 2. Normalized `DQSolution` Allocations (`DT` §1) -/

section NormalizedAlloc

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
  {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}

/-- Active (non-exited) planning mass at node `π` and cost bin `c`. -/
def activeMass (sol : DQSolution P ℝ b) (π : DQNode P) (c : P.CostIdx π.depth) : ℝ :=
  (P.activeCoeff b π.depth c : ℝ) * sol.mass π c

lemma activeCoeff_nonneg (P : DQParams W e) (b : ℚ) (j : ℕ) (c : P.CostIdx j) :
    (0 : ℝ) ≤ (P.activeCoeff b j c : ℝ) := by
  unfold DQParams.activeCoeff
  split_ifs <;> norm_num

lemma activeMass_nonneg (sol : DQSolution P ℝ b) (π : DQNode P) (c : P.CostIdx π.depth) :
    0 ≤ activeMass sol π c :=
  mul_nonneg (activeCoeff_nonneg P b π.depth c) (sol.mass_nonneg π c)

lemma sum_activeMass_le_S (sol : DQSolution P ℝ b) (π : DQNode P) :
    ∑ c : P.CostIdx π.depth, activeMass sol π c ≤ (P.S_int : ℝ) :=
  sol.mass_cap π

lemma sum_activeMass_le_a_plus (sol : DQSolution P ℝ b) (π : DQHorizonLeaf P) :
    ∑ c : P.CostIdx π.1.depth, activeMass sol π.1 c ≤ (P.a_plus : ℝ) :=
  sol.term_cap π

/-- Raw allocation mass assigned to level `v` at `(π, q, c)`. -/
def levelMass (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) (v : P.LevelIdx) : ℝ :=
  ∑ x : X, sol.alloc π q c v x

lemma levelMass_nonneg (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) (v : P.LevelIdx) :
    0 ≤ levelMass sol π q c v :=
  Finset.sum_nonneg fun x _ => sol.alloc_nonneg π q c v x

lemma sum_levelMass_eq_activeMass (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) :
    ∑ v : P.LevelIdx, levelMass sol π q c v = activeMass sol π.1 c :=
  sol.mass_conserv π q c

/-- Normalized level-splitting probabilities `p_{iv}(Q')` (`DT` §1).
    When `activeMass = 0`, defaults to point mass at level `0` (so `gridCost = 0 ≤ 4ν`). -/
noncomputable def splitFrac (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) : Simplex P.LevelIdx :=
  if hm : 0 < activeMass sol π.1 c then
    { val := fun v => levelMass sol π q c v / activeMass sol π.1 c
      nonneg := fun v => div_nonneg (levelMass_nonneg sol π q c v) hm.le
      sum_eq_one := by
        rw [← Finset.sum_div, sum_levelMass_eq_activeMass, div_self hm.ne'] }
  else
    Simplex.pure ⟨0, Nat.succ_pos _⟩

/-- Normalized input distribution `U_{iv}(Q') ∈ Π_*` (`DT` §1).
    When `levelMass = 0`, defaults to `P.U0.toSimplex ∈ Π ⊆ Π_*`. -/
noncomputable def levelInput (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) (v : P.LevelIdx) : Simplex X :=
  if hp : 0 < levelMass sol π q c v then
    { val := fun x => sol.alloc π q c v x / levelMass sol π q c v
      nonneg := fun x => div_nonneg (sol.alloc_nonneg π q c v x) hp.le
      sum_eq_one := by
        rw [← Finset.sum_div]
        exact div_self hp.ne' }
  else
    P.U0.toSimplex

/-- Grid-point input mixture `P_i(Q') = ∑_v p_{iv}(Q') U_{iv}(Q')` (`DT` §1). -/
noncomputable def gridInput (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) : Simplex X :=
  mixSimplex (splitFrac sol π q c) (levelInput sol π q c)

/-- Grid-point expected level `a_i(Q') = ∑_v p_{iv}(Q') v` (`DT` §1). -/
noncomputable def gridCost (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) : ℝ :=
  ∑ v : P.LevelIdx, splitFrac sol π q c v * (P.levelVal v : ℝ)

lemma splitFrac_mul_activeMass (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) (v : P.LevelIdx) :
    splitFrac sol π q c v * activeMass sol π.1 c = levelMass sol π q c v := by
  unfold splitFrac
  split_ifs with hm
  · exact div_mul_cancel₀ _ hm.ne'
  · have hm0 : activeMass sol π.1 c = 0 := le_antisymm (not_lt.mp hm) (activeMass_nonneg sol π.1 c)
    have hsum0 : ∑ v' : P.LevelIdx, levelMass sol π q c v' = 0 :=
      (sum_levelMass_eq_activeMass sol π q c).trans hm0
    have hv0 : levelMass sol π q c v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v' _ => levelMass_nonneg sol π q c v').mp hsum0 v
        (Finset.mem_univ v)
    rw [hm0, mul_zero, hv0]

lemma levelInput_mem_coreBalancedInputs (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) (v : P.LevelIdx) :
    levelInput sol π q c v ∈ coreBalancedInputs W := by
  unfold levelInput
  split_ifs with hp
  · intro y hy
    have hbal := sol.col_balance π q c v ⟨y, hy⟩
    have hκ_pos : 0 < kappa W := kappa_pos W
    rw [colLoad_eq_sum_mul_suppMat]
    change ∑ x : X, (sol.alloc π q c v x / levelMass sol π q c v) * (suppMatQ W x y : ℝ) =
      1 / kappa W
    have hrew : ∑ x : X, (sol.alloc π q c v x / levelMass sol π q c v) * (suppMatQ W x y : ℝ) =
        (∑ x : X, (suppMatQ W x y : ℝ) * sol.alloc π q c v x) / levelMass sol π q c v := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hrew]
    have hbal' : kappa W * (∑ x : X, (suppMatQ W x y : ℝ) * sol.alloc π q c v x) =
        levelMass sol π q c v := by
      simpa [kappa, levelMass] using hbal
    field_simp [hκ_pos.ne', hp.ne']
    linarith
  · exact optInputDists_subset_coreBalancedInputs W P.hU0_Pi

lemma gridInput_mem_coreBalancedInputs (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) :
    gridInput sol π q c ∈ coreBalancedInputs W :=
  mixSimplex_mem_coreBalancedInputs W _ _ (fun v => levelInput_mem_coreBalancedInputs sol π q c v)

lemma gridInput_apply_mul_activeMass (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) (x : X) :
    gridInput sol π q c x * activeMass sol π.1 c = ∑ v : P.LevelIdx, sol.alloc π q c v x := by
  unfold gridInput
  rw [mixSimplex_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_right_comm, splitFrac_mul_activeMass]
  unfold levelInput
  split_ifs with hp
  · exact mul_div_cancel₀ _ hp.ne'
  · have hp0 : levelMass sol π q c v = 0 := le_antisymm (not_lt.mp hp) (levelMass_nonneg sol π q c v)
    have hx0 : sol.alloc π q c v x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => sol.alloc_nonneg π q c v x').mp hp0 x
        (Finset.mem_univ x)
    rw [hp0, zero_mul, hx0]

lemma gridInput_colLoad_mul_activeMass (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) (y : Y) :
    activeMass sol π.1 c * (kappa W * colLoad W (gridInput sol π q c) y) =
      kappa W * ∑ v : P.LevelIdx, ∑ x : X, (suppMatQ W x y : ℝ) * sol.alloc π q c v x := by
  rw [colLoad_eq_sum_mul_suppMat]
  have h1 : activeMass sol π.1 c * (kappa W * ∑ x : X, gridInput sol π q c x * (suppMatQ W x y : ℝ)) =
      kappa W * ∑ x : X, (suppMatQ W x y : ℝ) * (gridInput sol π q c x * activeMass sol π.1 c) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  congr 1
  simp_rw [gridInput_apply_mul_activeMass, Finset.mul_sum]
  exact Finset.sum_comm

lemma gridCost_nonneg (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) :
    0 ≤ gridCost sol π q c :=
  Finset.sum_nonneg fun v _ => mul_nonneg ((splitFrac sol π q c).nonneg v) (P.levelVal_nonneg v)

lemma gridCost_le_C_int (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (c : P.CostIdx π.1.depth) :
    gridCost sol π q c ≤ (P.C_int : ℝ) := by
  calc gridCost sol π q c
      ≤ ∑ v : P.LevelIdx, splitFrac sol π q c v * (P.C_int : ℝ) :=
        Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (P.levelVal_le_C_int v) ((splitFrac sol π q c).nonneg v)
    _ = (P.C_int : ℝ) := by rw [← Finset.sum_mul, (splitFrac sol π q c).sum_eq_one, one_mul]

/-- Local per-`Q` cost accuracy (`DT` §2): for every `Q ∈ 𝒬`, picking the nearest grid point `q ∈ 𝒩`
    gives `a_i(q) - d(P_i(q), Q) ≤ 4 ν` simultaneously for ALL internal nodes `(π, c)`. -/
lemma gridCost_sub_divCost_le_four_nu (sol : DQSolution P ℝ b)
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) :
    ∃ q : Fin P.gridSize, ∀ (π : DQInternalNode P) (c : P.CostIdx π.1.depth),
      gridCost sol π q c - divCost W (gridInput sol π q c) Q ≤ 4 * (P.ν : ℝ) := by
  obtain ⟨q, hq_net⟩ := P.hGrid_net Q hQ
  refine ⟨q, fun π c => ?_⟩
  unfold gridCost gridInput
  rw [divCost_mixSimplex_left, ← Finset.sum_sub_distrib]
  have hterm : ∀ v : P.LevelIdx,
      splitFrac sol π q c v * (P.levelVal v : ℝ) -
        splitFrac sol π q c v * divCost W (levelInput sol π q c v) Q ≤
      splitFrac sol π q c v * (4 * (P.ν : ℝ)) := by
    intro v
    rw [← mul_sub]
    by_cases hm : 0 < activeMass sol π.1 c
    · by_cases hp : 0 < levelMass sol π q c v
      · apply mul_le_mul_of_nonneg_left _ ((splitFrac sol π q c).nonneg v)
        let U := levelInput sol π q c v
        have hU_core : U ∈ coreBalancedInputs W := levelInput_mem_coreBalancedInputs sol π q c v
        have hband := (abs_le.mp (sol.cost_band π q c v)).1
        have hdHat_ge : (P.levelVal v : ℝ) - 2 * (P.ν : ℝ) ≤
            ∑ x : X, (P.dHatCoeff q x : ℝ) * U x := by
          have hrew : ∑ x : X, (P.dHatCoeff q x : ℝ) * U x =
              (∑ x : X, (P.dHatCoeff q x : ℝ) * sol.alloc π q c v x) / levelMass sol π q c v := by
            simp only [U, levelInput, hp, ↓reduceDIte]
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hrew, le_div_iff₀ hp]
          have hband' : -(2 * (P.ν : ℝ) * levelMass sol π q c v) ≤
              (∑ x : X, (P.dHatCoeff q x : ℝ) * sol.alloc π q c v x) -
              (P.levelVal v : ℝ) * levelMass sol π q c v := by
            simpa [levelMass] using hband
          linarith
        have happrox := (abs_le.mp (P.hdHat_approx q U hU_core)).2
        have hnet := (abs_le.mp (hq_net U hU_core)).1
        linarith
      · have hp0 : levelMass sol π q c v = 0 := le_antisymm (not_lt.mp hp) (levelMass_nonneg sol π q c v)
        have hsf0 : splitFrac sol π q c v = 0 := by
          simp [splitFrac, hm, hp0]
        rw [hsf0, zero_mul, zero_mul]
    · have hsf : splitFrac sol π q c v = if v = ⟨0, Nat.succ_pos _⟩ then 1 else 0 := by
        simp [splitFrac, hm, Simplex.pure]
      rw [hsf]
      split_ifs with hv0
      · subst hv0
        have hlv0 : (P.levelVal ⟨0, Nat.succ_pos _⟩ : ℝ) = 0 := by simp [DQParams.levelVal]
        have hd_nn : 0 ≤ divCost W (levelInput sol π q c ⟨0, Nat.succ_pos _⟩) Q :=
          divCost_nonneg W _ hQ
        have hν_nn : (0 : ℝ) ≤ (P.ν : ℝ) := Rat.cast_nonneg.mpr P.hν_pos.le
        rw [hlv0]
        linarith
      · simp
  calc ∑ v : P.LevelIdx,
          (splitFrac sol π q c v * (P.levelVal v : ℝ) -
            splitFrac sol π q c v * divCost W (levelInput sol π q c v) Q)
      ≤ ∑ v : P.LevelIdx, splitFrac sol π q c v * (4 * (P.ν : ℝ)) :=
        Finset.sum_le_sum fun v _ => hterm v
    _ = 4 * (P.ν : ℝ) := by rw [← Finset.sum_mul, (splitFrac sol π q c).sum_eq_one, one_mul]

end NormalizedAlloc

/-! ### 3. Lemma 1 — Direct Hahn-Banach Separation (`dt_separation`, `DT` (1), Catch #7) -/

section Separation

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- **Catch #7 (Direct Hahn-Banach Separation without Sion minimax)**:
    Given finite nonnegative weights `w, z`, grid-indexed core-balanced input mixtures
    `P_grid i q ∈ Π_*`, and grid-indexed cost commitments `a_grid i q` such that for every
    `Q ∈ 𝒬` some grid point `q` achieves nonpositive `δ`-adjusted weighted drift, there exists
    a SINGLE mixing distribution `γ : Simplex (Fin N)` (chosen before seeing `Q`) whose
    `γ`-averaged weighted drift is `≤ δ ∑ w_i z_i` for ALL `Q ∈ optOutputDists W`. -/
theorem dt_separation_general (W : DMC X Y) {ι : Type*} [Fintype ι] {N : ℕ}
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (P_grid : ι → Fin N → Simplex X) (hP_core : ∀ i q, P_grid i q ∈ coreBalancedInputs W)
    (a_grid : ι → Fin N → ℝ) (δ : ℝ)
    (happrox : ∀ Q ∈ optOutputDists W, ∃ q : Fin N,
      ∑ i : ι, w i * z i * (a_grid i q - divCost W (P_grid i q) Q - δ) ≤ 0) :
    ∃ γ : Simplex (Fin N), ∀ Q ∈ optOutputDists W,
      ∑ i : ι, w i * z i *
        ((∑ q : Fin N, γ q * a_grid i q) - divCost W (mixSimplex γ (P_grid i)) Q) ≤
      δ * ∑ i : ι, w i * z i := by
  let Φ : Simplex Y → (Fin N → ℝ) := fun Q q =>
    ∑ i : ι, w i * z i * (a_grid i q - divCost W (P_grid i q) Q - δ)
  let O : Set (Fin N → ℝ) := { v | ∀ q : Fin N, 0 < v q }
  let K : Set (Fin N → ℝ) := { v | ∃ Q ∈ optOutputDists W, ∀ q : Fin N, v q ≤ Φ Q q }
  have hO_conv : Convex ℝ O := by
    intro v₁ hv₁ v₂ hv₂ s t hs ht hst q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      rw [ht1, zero_mul, zero_add, one_mul]
      exact hv₂ q
    · exact add_pos_of_pos_of_nonneg (mul_pos hs_pos (hv₁ q)) (mul_nonneg ht (hv₂ q).le)
  have hO_open : IsOpen O := by
    have hEq : O = ⋂ q : Fin N, { v : Fin N → ℝ | 0 < v q } := by
      ext v; simp [O]
    rw [hEq]
    exact isOpen_iInter_of_finite fun q => isOpen_lt continuous_const (continuous_apply q)
  have hK_conv : Convex ℝ K := by
    rintro v₁ ⟨Q₁, hQ₁, hv₁⟩ v₂ ⟨Q₂, hQ₂, hv₂⟩ s t hs ht hst
    let Q := convSimplex Q₁ Q₂ hs ht hst
    have hQ : Q ∈ optOutputDists W := convSimplex_mem_optOutputDists W hQ₁ hQ₂ hs ht hst
    refine ⟨Q, hQ, fun q => ?_⟩
    have hΦ_conc : s * Φ Q₁ q + t * Φ Q₂ q ≤ Φ Q q := by
      dsimp only [Φ]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hconv := divCost_convex_optOutput W (hP_core i q) hQ₁ hQ₂ hs ht hst
      have hwz : 0 ≤ w i * z i := mul_nonneg (hw i) (hz i)
      have hlin : s * (a_grid i q - divCost W (P_grid i q) Q₁ - δ) +
          t * (a_grid i q - divCost W (P_grid i q) Q₂ - δ) =
          (a_grid i q - δ) - (s * divCost W (P_grid i q) Q₁ + t * divCost W (P_grid i q) Q₂) := by
        have h1 : (s + t) * (a_grid i q - δ) = a_grid i q - δ := by rw [hst, one_mul]
        linarith
      have hineq : s * (a_grid i q - divCost W (P_grid i q) Q₁ - δ) +
          t * (a_grid i q - divCost W (P_grid i q) Q₂ - δ) ≤
          a_grid i q - divCost W (P_grid i q) Q - δ := by
        dsimp only [Q]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hineq hwz
      linarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hv₁ q) hs
    have h2 := mul_le_mul_of_nonneg_left (hv₂ q) ht
    linarith
  have hdisj : Disjoint O K := by
    rw [Set.disjoint_left]
    rintro v hvO ⟨Q, hQ, hvK⟩
    obtain ⟨q, hq⟩ := happrox Q hQ
    have h1 : 0 < v q := hvO q
    have h2 : v q ≤ Φ Q q := hvK q
    linarith
  obtain ⟨f, c, hfO, hfK⟩ := geometric_hahn_banach_open hO_conv hO_open hK_conv hdisj
  let u : Fin N → ℝ := fun q => -f (Pi.single q 1)
  have hf_eq : ∀ v : Fin N → ℝ, f v = -(∑ q : Fin N, u q * v q) := by
    intro v
    have hv_sum : v = ∑ q : Fin N, v q • Pi.single q (1 : ℝ) := by
      ext q; simp [Pi.single_apply]
    conv_lhs => rw [hv_sum]
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    dsimp only [u]
    ring
  obtain ⟨Q_any, hQ_any⟩ := optOutputDists_nonempty W
  have hu_nn : ∀ q : Fin N, 0 ≤ u q := by
    intro q₀
    by_contra hneg
    push Not at hneg
    let s : ℝ := max 0 ((-c - ∑ q : Fin N, u q * Φ Q_any q + 1) / (-u q₀))
    have hs0 : 0 ≤ s := le_max_left _ _
    let v : Fin N → ℝ := fun q => Φ Q_any q - if q = q₀ then s else 0
    have hvK : v ∈ K := ⟨Q_any, hQ_any, fun q => by
      dsimp only [v]; split_ifs <;> linarith⟩
    have hfv := hfK v hvK
    rw [hf_eq v] at hfv
    have hsum_v : ∑ q : Fin N, u q * v q = (∑ q : Fin N, u q * Φ Q_any q) - s * u q₀ := by
      dsimp only [v]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single q₀]
      · simp [mul_comm]
      · intro q _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ q₀)).elim
    rw [hsum_v] at hfv
    have hs_ge : (-c - ∑ q : Fin N, u q * Φ Q_any q + 1) / (-u q₀) ≤ s := le_max_right _ _
    have hmul := (div_le_iff₀ (by linarith : 0 < -u q₀)).mp hs_ge
    have hneg_mul : s * (-u q₀) = -(s * u q₀) := by ring
    linarith
  have hS_pos : 0 < ∑ q : Fin N, u q := by
    by_contra hnot
    push Not at hnot
    have hS0 : ∑ q : Fin N, u q = 0 := le_antisymm hnot (Finset.sum_nonneg fun q _ => hu_nn q)
    have huz : ∀ q : Fin N, u q = 0 := fun q =>
      (Finset.sum_eq_zero_iff_of_nonneg fun q' _ => hu_nn q').mp hS0 q (Finset.mem_univ q)
    have h1 := hfO (fun _ => 1) (fun _ => one_pos)
    have h2 := hfK (Φ Q_any) ⟨Q_any, hQ_any, fun _ => le_rfl⟩
    rw [hf_eq] at h1 h2
    simp [huz] at h1 h2
    linarith
  let S : ℝ := ∑ q : Fin N, u q
  have hc_nonneg : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    let ε : ℝ := (-c) / (2 * S)
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have hfv := hfO (fun _ => ε) (fun _ => hε_pos)
    rw [hf_eq] at hfv
    have hsum_ε : ∑ q : Fin N, u q * ε = -c / 2 := by
      rw [← Finset.sum_mul]
      dsimp only [S, ε]
      field_simp [hS_pos.ne']
    linarith
  let γ : Simplex (Fin N) :=
    { val := fun q => u q / S
      nonneg := fun q => div_nonneg (hu_nn q) hS_pos.le
      sum_eq_one := by rw [← Finset.sum_div, div_self hS_pos.ne'] }
  refine ⟨γ, fun Q hQ => ?_⟩
  have hfv := hfK (Φ Q) ⟨Q, hQ, fun _ => le_rfl⟩
  rw [hf_eq] at hfv
  have hu_le0 : ∑ q : Fin N, u q * Φ Q q ≤ 0 := by linarith
  have hγ_le0 : ∑ q : Fin N, γ q * Φ Q q ≤ 0 := by
    have hrew : ∑ q : Fin N, γ q * Φ Q q = (∑ q : Fin N, u q * Φ Q q) / S := by
      dsimp only [γ]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hrew]
    exact div_nonpos_of_nonpos_of_nonneg hu_le0 hS_pos.le
  have hexpand : ∑ q : Fin N, γ q * Φ Q q =
      (∑ i : ι, w i * z i *
        ((∑ q : Fin N, γ q * a_grid i q) - divCost W (mixSimplex γ (P_grid i)) Q)) -
      δ * ∑ i : ι, w i * z i := by
    dsimp only [Φ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrew_i : ∀ i : ι,
        ∑ q : Fin N, γ q * (w i * z i * (a_grid i q - divCost W (P_grid i q) Q - δ)) =
        w i * z i * ((∑ q : Fin N, γ q * a_grid i q) - divCost W (mixSimplex γ (P_grid i)) Q) -
        δ * (w i * z i) := by
      intro i
      rw [divCost_mixSimplex_left]
      have h1 : ∀ q : Fin N,
          γ q * (w i * z i * (a_grid i q - divCost W (P_grid i q) Q - δ)) =
          w i * z i * (γ q * a_grid i q - γ q * divCost W (P_grid i q) Q - γ q * δ) := by
        intro q; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, γ.sum_eq_one,
        one_mul]
      ring
    simp_rw [hrew_i]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- **Lemma 1 (`dt_separation`, `DT` (1))**:
    At any active tracking configuration of internal `DQSolution` nodes `(π i, c i)` with weights
    `w i ≥ 0` and nonnegative cost gaps `z i ≥ 0`, there exists a causal mixing distribution
    `γ : Simplex (Fin P.gridSize)` (chosen BEFORE seeing `Q`) such that for EVERY
    `Q ∈ optOutputDists W`,
    `∑ i, w i * z i * (a_i(γ) - d(P_i(γ), Q)) ≤ 4 ν ∑ i, w i * z i`. -/
theorem dt_separation {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ} (sol : DQSolution P ℝ b)
    {ι : Type*} [Fintype ι]
    (node : ι → DQInternalNode P) (cost : (i : ι) → P.CostIdx (node i).1.depth)
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) :
    ∃ γ : Simplex (Fin P.gridSize), ∀ Q ∈ optOutputDists W,
      ∑ i : ι, w i * z i *
        ((∑ q : Fin P.gridSize, γ q * gridCost sol (node i) q (cost i)) -
          divCost W (mixSimplex γ (fun q => gridInput sol (node i) q (cost i))) Q) ≤
      4 * (P.ν : ℝ) * ∑ i : ι, w i * z i := by
  refine dt_separation_general W w z hw hz
    (fun i q => gridInput sol (node i) q (cost i))
    (fun i q => gridInput_mem_coreBalancedInputs sol (node i) q (cost i))
    (fun i q => gridCost sol (node i) q (cost i))
    (4 * (P.ν : ℝ)) ?_
  intro Q hQ
  obtain ⟨q, hq⟩ := gridCost_sub_divCost_le_four_nu sol hQ
  refine ⟨q, Finset.sum_nonpos fun i _ => ?_⟩
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw i) (hz i)) (sub_nonpos.mpr (hq (node i) (cost i)))

end Separation

/-! ### 4. Online Causal Tracking State (`DTLabel`, `DTExitedLabel`, `DTState`) -/

section TrackingState

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
  {W : DMC X Y} {e : ℚ}

/-- One active tracked label at segment boundary `j` (`DT` §1). -/
structure DTLabel (P : DQParams W e) (j : ℕ) where
  node : DQNode P
  hdepth : node.depth = j
  cost : P.CostIdx node.depth
  weight : ℝ
  g : ℝ

namespace DTLabel

variable {P : DQParams W e} {j : ℕ}

/-- Rational planning cost `c_i` cast to `ℝ`. -/
def planCost (lbl : DTLabel P j) : ℝ := (P.costVal lbl.cost : ℝ)

/-- Positive cost deficit `z_i = (c_i - g_i)_+`. -/
def posGap (lbl : DTLabel P j) : ℝ := max (lbl.planCost - lbl.g) 0

lemma planCost_nonneg (lbl : DTLabel P j) : 0 ≤ lbl.planCost :=
  P.costVal_nonneg lbl.cost

lemma planCost_le_mul_C_int (lbl : DTLabel P j) :
    lbl.planCost ≤ (j : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) := by
  calc lbl.planCost
      ≤ (lbl.node.depth : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) := P.costVal_le_mul_C_int lbl.cost
    _ = (j : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) := by rw [lbl.hdepth]

lemma planCost_le_C_int (lbl : DTLabel P j) (hj : j ≤ P.H) :
    lbl.planCost ≤ (P.C_int : ℝ) := by
  have h := P.costVal_le_C_int (lbl.hdepth.symm ▸ hj) lbl.cost
  exact h

lemma posGap_nonneg (lbl : DTLabel P j) : 0 ≤ lbl.posGap := le_max_right _ _

lemma posGap_le_C_int (lbl : DTLabel P j) (hj : j ≤ P.H) (hg : 0 ≤ lbl.g) :
    lbl.posGap ≤ (P.C_int : ℝ) := by
  unfold posGap
  exact max_le (by linarith [lbl.planCost_le_C_int hj]) (Nat.cast_nonneg _)

/-- Promote an active label to an internal `DQ` node when `j < H` and `jumps < J`. -/
def toInternal (lbl : DTLabel P j) (hj : j < P.H) (hl : lbl.node.jumps < P.J) : DQInternalNode P :=
  ⟨lbl.node, lbl.hdepth.symm ▸ hj, hl⟩

end DTLabel

/-- Record of a label that exited via `DQ` (3) at some boundary `≤ j` (`DT` §5). -/
structure DTExitedLabel (P : DQParams W e) where
  node : DQNode P
  cost : P.CostIdx node.depth
  weight : ℝ
  g : ℝ

namespace DTExitedLabel

variable {P : DQParams W e}

def planCost (lbl : DTExitedLabel P) : ℝ := (P.costVal lbl.cost : ℝ)

def posGap (lbl : DTExitedLabel P) : ℝ := max (lbl.planCost - lbl.g) 0

lemma posGap_nonneg (lbl : DTExitedLabel P) : 0 ≤ lbl.posGap := le_max_right _ _

end DTExitedLabel

/-- Convert a `DTLabel P j` to a `DTExitedLabel P` upon exiting. -/
def DTLabel.toExited {P : DQParams W e} {j : ℕ} (lbl : DTLabel P j) : DTExitedLabel P where
  node := lbl.node
  cost := lbl.cost
  weight := lbl.weight
  g := lbl.g

/-- Total weight of labels in `labels` located at `(π, c)`. -/
noncomputable def labelWeightAt {P : DQParams W e} {j : ℕ}
    (labels : List (DTLabel P j)) (π : DQNode P) (c : P.CostIdx π.depth) : ℝ := by
  classical
  exact (labels.map fun lbl => if lbl.node = π ∧ lbl.cost.1 = c.1 then lbl.weight else 0).sum

/-- Online causal tracking state at boundary `j ≤ H` after `l_real ≤ J` real jump segments,
    after processing `DQ` (3) exits at boundary `j` (`DT` §§1, 5 & Catch #7). -/
structure DTState (P : DQParams W e) {b : ℚ} (sol : DQSolution P ℝ b) (j l_real : ℕ) where
  active : List (DTLabel P j)
  exited : List (DTExitedLabel P)
  nodeWeight : DQNode P → ℝ
  hj_le : j ≤ P.H
  hl_le : l_real ≤ P.J
  nodeWeight_nonneg : ∀ π, 0 ≤ nodeWeight π
  nodeWeight_sum : ∑ π : DQNode P, nodeWeight π = 1
  nodeWeight_support : ∀ π, 0 < nodeWeight π → π.depth = j ∧ π.jumps ≤ l_real
  active_weight_nonneg : ∀ lbl ∈ active, 0 ≤ lbl.weight
  active_g_nonneg : ∀ lbl ∈ active, 0 ≤ lbl.g
  active_g_le : ∀ lbl ∈ active, lbl.g ≤ (j : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)
  active_jumps_le : ∀ lbl ∈ active, lbl.node.jumps ≤ l_real
  active_not_exited : ∀ lbl ∈ active, P.isExited b lbl.node.depth lbl.cost = false
  mass_match : ∀ (π : DQNode P) (c : P.CostIdx π.depth),
    labelWeightAt active π c = nodeWeight π * activeMass sol π c
  exited_weight_nonneg : ∀ lbl ∈ exited, 0 ≤ lbl.weight
  exited_g_nonneg : ∀ lbl ∈ exited, 0 ≤ lbl.g
  exited_depth_le : ∀ lbl ∈ exited, lbl.node.depth ≤ j
  exited_isExited : ∀ lbl ∈ exited, P.isExited b lbl.node.depth lbl.cost = true
  active_len_le : active.length ≤ (2 * P.gridSize * (P.maxLevelIdx + 1)) ^ j

namespace DTState

variable {P : DQParams W e} {b : ℚ} {sol : DQSolution P ℝ b} {j l_real : ℕ}

/-- Total planning weight of currently active labels `∑ w_i`. -/
def activeWeight (st : DTState P sol j l_real) : ℝ :=
  (st.active.map DTLabel.weight).sum

/-- Current active squared-error energy `F = ∑_{i active} w_i z_i^2`. -/
def activeEnergy (st : DTState P sol j l_real) : ℝ :=
  (st.active.map fun lbl => lbl.weight * (lbl.posGap) ^ 2).sum

/-- Cumulative squared-error energy withdrawn by exited labels `∑ L_r`. -/
def exitedEnergy (st : DTState P sol j l_real) : ℝ :=
  (st.exited.map fun lbl => lbl.weight * (lbl.posGap) ^ 2).sum

/-- Total tracked energy `F_active + ∑ L_r` (`DT` §5). -/
def totalEnergy (st : DTState P sol j l_real) : ℝ :=
  st.activeEnergy + st.exitedEnergy

/-- Total weight of all exited labels with strict overestimate `c - g > e`. -/
noncomputable def badExitWeight (st : DTState P sol j l_real) : ℝ := by
  classical
  exact (st.exited.map fun lbl => if (e : ℝ) < lbl.planCost - lbl.g then lbl.weight else 0).sum

/-- Total weight of all exited labels with non-strict overestimate `c - g ≥ e`. -/
noncomputable def badExitWeightLe (st : DTState P sol j l_real) : ℝ := by
  classical
  exact (st.exited.map fun lbl => if (e : ℝ) ≤ lbl.planCost - lbl.g then lbl.weight else 0).sum

lemma activeWeight_nonneg (st : DTState P sol j l_real) : 0 ≤ st.activeWeight :=
  list_sum_map_nonneg st.active DTLabel.weight st.active_weight_nonneg

lemma activeEnergy_nonneg (st : DTState P sol j l_real) : 0 ≤ st.activeEnergy :=
  list_sum_map_nonneg st.active _ fun lbl hlbl =>
    mul_nonneg (st.active_weight_nonneg lbl hlbl) (sq_nonneg _)

lemma exitedEnergy_nonneg (st : DTState P sol j l_real) : 0 ≤ st.exitedEnergy :=
  list_sum_map_nonneg st.exited _ fun lbl hlbl =>
    mul_nonneg (st.exited_weight_nonneg lbl hlbl) (sq_nonneg _)

lemma badExitWeight_le_badExitWeightLe (st : DTState P sol j l_real) :
    st.badExitWeight ≤ st.badExitWeightLe := by
  classical
  unfold badExitWeight badExitWeightLe
  refine list_sum_map_le_sum_map st.exited _ _ fun lbl hlbl => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.le h2
  · exact st.exited_weight_nonneg lbl hlbl
  · exact le_rfl

lemma activeWeight_eq_sum_nodeWeight (st : DTState P sol j l_real) :
    st.activeWeight = ∑ π : DQNode P, st.nodeWeight π * ∑ c : P.CostIdx π.depth, activeMass sol π c := by
  classical
  have hsum_all : ∑ π : DQNode P, ∑ c : P.CostIdx π.depth, labelWeightAt st.active π c =
      st.activeWeight := by
    unfold labelWeightAt activeWeight
    have hswap : ∀ l : List (DTLabel P j),
        (∑ π : DQNode P, ∑ c : P.CostIdx π.depth,
          (l.map fun lbl => if lbl.node = π ∧ lbl.cost.1 = c.1 then lbl.weight else 0).sum) =
        (l.map DTLabel.weight).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih]
        congr 1
        rw [Finset.sum_eq_single a.node]
        · rw [Finset.sum_eq_single a.cost]
          · simp
          · intro c _ hne
            have hne' : a.cost.1 ≠ c.1 := fun h => hne (Fin.ext h.symm)
            simp [hne']
          · intro h; exact (h (Finset.mem_univ a.cost)).elim
        · intro π _ hne
          exact Finset.sum_eq_zero fun c _ => by simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ a.node)).elim
    exact hswap st.active
  rw [← hsum_all]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => st.mass_match π c

/-- Total active weight never exceeds `S` (`DT` §1). -/
lemma activeWeight_le_S (st : DTState P sol j l_real) :
    st.activeWeight ≤ (P.S_int : ℝ) := by
  rw [st.activeWeight_eq_sum_nodeWeight]
  calc ∑ π : DQNode P, st.nodeWeight π * ∑ c : P.CostIdx π.depth, activeMass sol π c
      ≤ ∑ π : DQNode P, st.nodeWeight π * (P.S_int : ℝ) :=
        Finset.sum_le_sum fun π _ =>
          mul_le_mul_of_nonneg_left (sum_activeMass_le_S sol π) (st.nodeWeight_nonneg π)
    _ = (P.S_int : ℝ) := by rw [← Finset.sum_mul, st.nodeWeight_sum, one_mul]

/-- At horizon `j = P.H` with `l_real < P.J`, total active weight is `≤ a_+` (`DU` §5). -/
lemma activeWeight_le_a_plus (st : DTState P sol j l_real) (hj : j = P.H) (hl : l_real < P.J) :
    st.activeWeight ≤ (P.a_plus : ℝ) := by
  rw [st.activeWeight_eq_sum_nodeWeight]
  calc ∑ π : DQNode P, st.nodeWeight π * ∑ c : P.CostIdx π.depth, activeMass sol π c
      ≤ ∑ π : DQNode P, st.nodeWeight π * (P.a_plus : ℝ) := by
        refine Finset.sum_le_sum fun π _ => ?_
        rcases eq_or_lt_of_le (st.nodeWeight_nonneg π) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · obtain ⟨hd, hjmp⟩ := st.nodeWeight_support π hpos
          let leaf : DQHorizonLeaf P := ⟨π, hd.trans hj, lt_of_le_of_lt hjmp hl⟩
          exact mul_le_mul_of_nonneg_left (sum_activeMass_le_a_plus sol leaf) hpos.le
    _ = (P.a_plus : ℝ) := by rw [← Finset.sum_mul, st.nodeWeight_sum, one_mul]

/-- Upon hitting the jump cap `l_real = P.J`, scaled active weight is `≤ a_0 / 4` (`DU` §5). -/
lemma jumpCap_scaled_activeWeight_le (st : DTState P sol j l_real) (hl : l_real = P.J) :
    2 * (P.lam : ℝ) ^ P.J * st.activeWeight ≤ (P.a0 : ℝ) / 4 := by
  have hlam_nn : 0 ≤ (P.lam : ℝ) ^ P.J := pow_nonneg (Rat.cast_nonneg.mpr P.lam_pos.le) P.J
  have h1 : 2 * (P.lam : ℝ) ^ P.J * st.activeWeight ≤ 2 * (P.S_int : ℝ) * (P.lam : ℝ) ^ P.J := by
    have h := mul_le_mul_of_nonneg_left st.activeWeight_le_S (by positivity : 0 ≤ 2 * (P.lam : ℝ) ^ P.J)
    linarith
  have hdecay : 2 * (P.S_int : ℝ) * (P.lam : ℝ) ^ P.J ≤ (P.a0 : ℝ) / 4 := by
    have h := Rat.cast_le (K := ℝ).mpr P.hJ_decay
    simpa [DQParams.lam, DQParams.ell, DQParams.θ] using h
  have _ := hl
  exact h1.trans hdecay

/-- Initial online tracking state at `(j = 0, l_real = 0)` after `DQ` (3) exit check at the root. -/
noncomputable def init (P : DQParams W e) (sol : DQSolution P ℝ b) : DTState P sol 0 0 :=
  let c0 : P.CostIdx (DQNode.root P).depth := ⟨0, Nat.succ_pos _⟩
  let rootLbl : DTLabel P 0 := ⟨DQNode.root P, rfl, c0, 1, 0⟩
  { active := if P.isExited b (DQNode.root P).depth c0 then [] else [rootLbl]
    exited := if P.isExited b (DQNode.root P).depth c0 then [rootLbl.toExited] else []
    nodeWeight := fun π => by
      classical
      exact if π = DQNode.root P then 1 else 0
    hj_le := Nat.zero_le P.H
    hl_le := Nat.zero_le P.J
    nodeWeight_nonneg := fun π => by classical split_ifs <;> norm_num
    nodeWeight_sum := by
      classical
      rw [Finset.sum_eq_single (DQNode.root P)]
      · simp
      · intro π _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    nodeWeight_support := fun π hpos => by
      classical
      by_cases hπ : π = DQNode.root P
      · subst hπ; simp
      · simp [hπ] at hpos
    active_weight_nonneg := fun lbl hlbl => by
      split_ifs at hlbl
      · simp at hlbl
      · simp only [List.mem_singleton] at hlbl; subst hlbl; norm_num
    active_g_nonneg := fun lbl hlbl => by
      split_ifs at hlbl
      · simp at hlbl
      · simp only [List.mem_singleton] at hlbl; subst hlbl; norm_num
    active_g_le := fun lbl hlbl => by
      split_ifs at hlbl
      · simp at hlbl
      · simp only [List.mem_singleton] at hlbl; subst hlbl; simp [rootLbl]
    active_jumps_le := fun lbl hlbl => by
      split_ifs at hlbl
      · simp at hlbl
      · simp only [List.mem_singleton] at hlbl; subst hlbl; simp [rootLbl]
    active_not_exited := fun lbl hlbl => by
      split_ifs at hlbl with hex
      · simp at hlbl
      · simp only [List.mem_singleton] at hlbl; subst hlbl
        simpa [rootLbl] using hex
    mass_match := fun π c => by
      classical
      unfold labelWeightAt activeMass
      by_cases hπ : π = DQNode.root P
      · subst hπ
        have hc0 : c.1 = 0 := by
          have := c.2
          change c.1 < 0 * P.maxLevelIdx + 1 at this
          omega
        have hc_eq : c = c0 := Fin.ext hc0
        subst hc_eq
        have hroot := sol.root_mass c0
        simp only [c0, ↓reduceIte] at hroot
        by_cases hex : P.isExited b (DQNode.root P).depth c0 = true
        · simp only [hex, ↓reduceIte, List.map_nil, List.sum_nil, DQParams.activeCoeff,
            Rat.cast_zero, zero_mul, mul_zero]
        · have hexF : P.isExited b (DQNode.root P).depth c0 = false := Bool.eq_false_iff.mpr hex
          simp only [hexF, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, rootLbl, and_self, DQParams.activeCoeff,
            Rat.cast_one, one_mul]
          exact hroot.symm
      · split_ifs <;> simp [rootLbl, hπ, eq_comm]
    exited_weight_nonneg := fun lbl hlbl => by
      split_ifs at hlbl
      · simp only [List.mem_singleton] at hlbl; subst hlbl; simp [DTLabel.toExited, rootLbl]
      · simp at hlbl
    exited_g_nonneg := fun lbl hlbl => by
      split_ifs at hlbl
      · simp only [List.mem_singleton] at hlbl; subst hlbl; simp [DTLabel.toExited, rootLbl]
      · simp at hlbl
    exited_depth_le := fun lbl hlbl => by
      split_ifs at hlbl
      · simp only [List.mem_singleton] at hlbl; subst hlbl; simp [DTLabel.toExited, rootLbl]
      · simp at hlbl
    exited_isExited := fun lbl hlbl => by
      split_ifs at hlbl with hex
      · simp only [List.mem_singleton] at hlbl; subst hlbl; simpa [DTLabel.toExited, rootLbl] using hex
      · simp at hlbl
    active_len_le := by
      split_ifs <;> simp }

lemma init_totalEnergy (P : DQParams W e) (sol : DQSolution P ℝ b) :
    (DTState.init P sol).totalEnergy = 0 := by
  unfold DTState.init totalEnergy activeEnergy exitedEnergy
  dsimp only
  split_ifs <;> simp [DTLabel.toExited, DTLabel.posGap, DTLabel.planCost,
    DTExitedLabel.posGap, DTExitedLabel.planCost, DQParams.costVal]

end DTState

end TrackingState

/-! ### 5. Causal Mixing Choice, Mixed Inputs, and Tilted Inputs (`DT` §§2, 4) -/

section CausalMix

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
  {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ} {sol : DQSolution P ℝ b} {j l_real : ℕ}

/-- Causal grid mixing distribution `γ : Simplex (Fin P.gridSize)` selected from `st`
    BEFORE seeing the block output (`DT` §2). -/
noncomputable def dtChooseMix (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J) :
    Simplex (Fin P.gridSize) :=
  Classical.choose <|
    dt_separation sol
      (node := fun i : Fin st.active.length =>
        (st.active.get i).toInternal hj (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl))
      (cost := fun i => (st.active.get i).cost)
      (w := fun i => (st.active.get i).weight)
      (z := fun i => (st.active.get i).posGap)
      (fun i => st.active_weight_nonneg _ (List.get_mem _ i))
      (fun i => (st.active.get i).posGap_nonneg)

/-- Mixed input distribution `P_i = ∑_{q} γ_q P_i(q) ∈ Π_*` for an internal label (`DT` §2). -/
noncomputable def dtMixInput (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (lbl : DTLabel P j) (hj : j < P.H) (hl : lbl.node.jumps < P.J) : Simplex X :=
  mixSimplex γ (fun q => gridInput sol (lbl.toInternal hj hl) q lbl.cost)

/-- Mixed expected cost `a_i = ∑_{q} γ_q a_i(q)` for an internal label (`DT` §2). -/
noncomputable def dtMixCost (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (lbl : DTLabel P j) (hj : j < P.H) (hl : lbl.node.jumps < P.J) : ℝ :=
  ∑ q : Fin P.gridSize, γ q * gridCost sol (lbl.toInternal hj hl) q lbl.cost

/-- Tilted input target `P̄_i = (1 - θ) P_i + θ U^0 ∈ Π_*` used in `DT` §4 and `DU` §§2–3. -/
noncomputable def dtTiltedInput (P : DQParams W e) (sol : DQSolution P ℝ b)
    (γ : Simplex (Fin P.gridSize)) (lbl : DTLabel P j) (hj : j < P.H) (hl : lbl.node.jumps < P.J) :
    Simplex X :=
  convSimplex (dtMixInput sol γ lbl hj hl) P.U0.toSimplex
    (s := 1 - (P.θ : ℝ)) (t := (P.θ : ℝ))
    (sub_nonneg.mpr (by exact_mod_cast P.θ_lt_one.le))
    (Rat.cast_nonneg.mpr P.θ_pos.le)
    (by ring)

lemma dtMixInput_mem_coreBalancedInputs (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (lbl : DTLabel P j) (hj : j < P.H) (hl : lbl.node.jumps < P.J) :
    dtMixInput sol γ lbl hj hl ∈ coreBalancedInputs W :=
  mixSimplex_mem_coreBalancedInputs W γ _ fun q =>
    gridInput_mem_coreBalancedInputs sol (lbl.toInternal hj hl) q lbl.cost

lemma dtTiltedInput_mem_coreBalancedInputs (P : DQParams W e) (sol : DQSolution P ℝ b)
    (γ : Simplex (Fin P.gridSize)) (lbl : DTLabel P j) (hj : j < P.H) (hl : lbl.node.jumps < P.J) :
    dtTiltedInput P sol γ lbl hj hl ∈ coreBalancedInputs W := by
  intro y hy
  have h1 := dtMixInput_mem_coreBalancedInputs sol γ lbl hj hl y hy
  have h2 := optInputDists_subset_coreBalancedInputs W P.hU0_Pi y hy
  rw [colLoad_eq_sum_mul_suppMat]
  simp only [dtTiltedInput, convSimplex_apply, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  rw [← colLoad_eq_sum_mul_suppMat, ← colLoad_eq_sum_mul_suppMat, h1, h2]
  ring

/-- `DU` §3 tilt cost bound: `d(P̄_i, Q) ≥ d(P_i, Q) - θ L` for every `Q ∈ 𝒬`. -/
lemma divCost_dtTiltedInput_ge (P : DQParams W e) (sol : DQSolution P ℝ b)
    (γ : Simplex (Fin P.gridSize)) (lbl : DTLabel P j) (hj : j < P.H) (hl : lbl.node.jumps < P.J)
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) :
    divCost W (dtMixInput sol γ lbl hj hl) Q - (P.θ : ℝ) * W.L ≤
      divCost W (dtTiltedInput P sol γ lbl hj hl) Q := by
  have hlin : divCost W (dtTiltedInput P sol γ lbl hj hl) Q =
      (1 - (P.θ : ℝ)) * divCost W (dtMixInput sol γ lbl hj hl) Q +
      (P.θ : ℝ) * divCost W P.U0.toSimplex Q := by
    unfold divCost dtTiltedInput
    simp only [convSimplex_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hlin]
  have hU0_nn : 0 ≤ divCost W P.U0.toSimplex Q := divCost_nonneg W P.U0.toSimplex hQ
  have hP_le : divCost W (dtMixInput sol γ lbl hj hl) Q ≤ W.L :=
    divCost_le_L W (dtMixInput sol γ lbl hj hl) hQ
  have hθ_nn : (0 : ℝ) ≤ (P.θ : ℝ) := Rat.cast_nonneg.mpr P.θ_pos.le
  nlinarith

/-- Guarantee of `dtChooseMix`: exact `DT` (1) inequality for ALL `Q ∈ optOutputDists W`. -/
theorem dtChooseMix_spec (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J) :
    ∀ Q ∈ optOutputDists W,
      ∑ i : Fin st.active.length,
        (st.active.get i).weight * (st.active.get i).posGap *
          (dtMixCost sol (dtChooseMix st hj hl) (st.active.get i) hj
              (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl) -
            divCost W (dtMixInput sol (dtChooseMix st hj hl) (st.active.get i) hj
              (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)) Q) ≤
      4 * (P.ν : ℝ) * ∑ i : Fin st.active.length, (st.active.get i).weight * (st.active.get i).posGap :=
  Classical.choose_spec <|
    dt_separation sol
      (node := fun i : Fin st.active.length =>
        (st.active.get i).toInternal hj (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl))
      (cost := fun i => (st.active.get i).cost)
      (w := fun i => (st.active.get i).weight)
      (z := fun i => (st.active.get i).posGap)
      (fun i => st.active_weight_nonneg _ (List.get_mem _ i))
      (fun i => (st.active.get i).posGap_nonneg)

end CausalMix

/-! ### 6. Ordinary Step (`dt_step_ord`, `DT` (2)–(3)) and Jump Step (`dt_step_jump`, `DT` (3)–(4)) -/

section Steps

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
  {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}

/-- Per-ordinary-segment squared-error increment `8 C S h ν + C² S h²` (`DT` (2)). -/
def dtStepDelta (P : DQParams W e) : ℝ :=
  8 * (P.C_int : ℝ) * (P.S_int : ℝ) * (P.h : ℝ) * (P.ν : ℝ) +
    (P.C_int : ℝ) ^ 2 * (P.S_int : ℝ) * (P.h : ℝ) ^ 2

lemma dtStepDelta_nonneg (P : DQParams W e) : 0 ≤ dtStepDelta P := by
  unfold dtStepDelta
  have hC : (0 : ℝ) ≤ (P.C_int : ℝ) := Nat.cast_nonneg _
  have hS : (0 : ℝ) ≤ (P.S_int : ℝ) := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ (P.h : ℝ) := Rat.cast_nonneg.mpr P.h_pos.le
  have hν : (0 : ℝ) ≤ (P.ν : ℝ) := Rat.cast_nonneg.mpr P.hν_pos.le
  positivity

lemma ordChildCostLt (P : DQParams W e) {d : ℕ} (c : P.CostIdx d) (v : P.LevelIdx) :
    c.1 + v.1 < (d + 1) * P.maxLevelIdx + 1 := by
  have hc := c.2
  have hv := v.2
  have hm : (d + 1) * P.maxLevelIdx = d * P.maxLevelIdx + P.maxLevelIdx := Nat.add_one_mul d _
  omega

lemma jumpChildCostLt (P : DQParams W e) {d : ℕ} (c : P.CostIdx d) :
    c.1 < (d + 1) * P.maxLevelIdx + 1 := by
  have hc := c.2
  have hm : (d + 1) * P.maxLevelIdx = d * P.maxLevelIdx + P.maxLevelIdx := Nat.add_one_mul d _
  omega

private lemma sum_dqInternalNode_eq {sol : DQSolution P ℝ b} {j l_real : ℕ}
    (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J) :
    ∑ π : DQInternalNode P, st.nodeWeight π.1 = ∑ π : DQNode P, st.nodeWeight π := by
  classical
  let S : Finset (DQNode P) := Finset.univ.filter fun π => π.depth < P.H ∧ π.jumps < P.J
  have hbij : ∑ π : DQInternalNode P, st.nodeWeight π.1 = ∑ π ∈ S, st.nodeWeight π := by
    refine Finset.sum_nbij (fun π : DQInternalNode P => π.1) ?_ ?_ ?_ ?_
    · intro π _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.2⟩
    · intro π₁ _ π₂ _ h; exact Subtype.ext h
    · intro π hπ; exact ⟨⟨π, (Finset.mem_filter.mp hπ).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  apply Finset.sum_subset (Finset.subset_univ S)
  intro π _ hnot
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
  rcases eq_or_lt_of_le (st.nodeWeight_nonneg π) with h0 | hpos
  · exact h0.symm
  · obtain ⟨hd, hjmp⟩ := st.nodeWeight_support π hpos
    exact (hnot ⟨hd.symm ▸ hj, lt_of_le_of_lt hjmp hl⟩).elim

private lemma costVal_add_levelVal (P : DQParams W e) {d : ℕ} (c : P.CostIdx d) (v : P.LevelIdx)
    (c' : P.CostIdx (d + 1)) (hcv : c'.1 = c.1 + v.1) :
    (P.costVal c' : ℝ) = (P.costVal c : ℝ) + (P.h : ℝ) * (P.levelVal v : ℝ) := by
  have hcvR : (c'.1 : ℝ) = (c.1 : ℝ) + (v.1 : ℝ) := by exact_mod_cast hcv
  simp only [DQParams.costVal, DQParams.levelVal, Rat.cast_mul, Rat.cast_natCast]
  rw [hcvR]
  ring

/-- Ordinary-segment pre-exit children of one parent label `lbl` under mixing `γ` and output `Q` (`DT` §3). -/
noncomputable def ordChildrenOf (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (Q : Simplex Y) {j : ℕ} (lbl : DTLabel P j) (hj : j < P.H) (hl : lbl.node.jumps < P.J) :
    List (DTLabel P (j + 1)) :=
  let πInt := lbl.toInternal hj hl
  let gNext := lbl.g + (P.h : ℝ) * divCost W (dtMixInput sol γ lbl hj hl) Q
  (List.finRange P.gridSize).flatMap fun q =>
    (List.finRange (P.maxLevelIdx + 1)).map fun v =>
      { node := πInt.extendOrd q
        hdepth := congrArg Nat.succ lbl.hdepth
        cost := ⟨lbl.cost.1 + v.1, ordChildCostLt P lbl.cost v⟩
        weight := γ q * splitFrac sol πInt q lbl.cost v * lbl.weight
        g := gNext }

lemma ordChildrenOf_length (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (Q : Simplex Y) {j : ℕ} (lbl : DTLabel P j) (hj : j < P.H) (hl : lbl.node.jumps < P.J) :
    (ordChildrenOf sol γ Q lbl hj hl).length = P.gridSize * (P.maxLevelIdx + 1) := by
  unfold ordChildrenOf
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

/-- Every ordinary child of `lbl` shares the exact same updated credit `g' = g + h d(P_i, Q)`
    (`DT` §3 & `DU` §2). -/
lemma ordChildrenOf_g_eq (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (Q : Simplex Y) {j : ℕ} (lbl : DTLabel P j) (hj : j < P.H) (hl : lbl.node.jumps < P.J)
    {ch : DTLabel P (j + 1)} (hch : ch ∈ ordChildrenOf sol γ Q lbl hj hl) :
    ch.g = lbl.g + (P.h : ℝ) * divCost W (dtMixInput sol γ lbl hj hl) Q := by
  unfold ordChildrenOf at hch
  rw [List.mem_flatMap] at hch
  obtain ⟨_, _, hq⟩ := hch
  rw [List.mem_map] at hq
  obtain ⟨_, _, rfl⟩ := hq
  rfl

/-- Exact parent-to-child weight conservation on an ordinary segment (`DU` §2). -/
lemma ordChildrenOf_weight_sum (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (Q : Simplex Y) {j : ℕ} (lbl : DTLabel P j) (hj : j < P.H) (hl : lbl.node.jumps < P.J) :
    ((ordChildrenOf sol γ Q lbl hj hl).map DTLabel.weight).sum = lbl.weight := by
  unfold ordChildrenOf
  rw [list_sum_map_flatMap]
  simp only [List.map_map, Function.comp_def]
  rw [list_sum_map_finRange]
  have hinner : ∀ q : Fin P.gridSize,
      ((List.finRange (P.maxLevelIdx + 1)).map fun v =>
        γ q * splitFrac sol (lbl.toInternal hj hl) q lbl.cost v * lbl.weight).sum =
      γ q * lbl.weight := by
    intro q
    rw [list_sum_map_finRange]
    have hsf := (splitFrac sol (lbl.toInternal hj hl) q lbl.cost).sum_eq_one
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsf, mul_one]
  simp_rw [hinner, ← Finset.sum_mul, γ.sum_eq_one, one_mul]

/-- Updated node mixture weights after an ordinary segment (`DT` §3). -/
noncomputable def ordNodeWeight (nodeWeight : DQNode P → ℝ) (γ : Simplex (Fin P.gridSize)) :
    DQNode P → ℝ := fun π' => by
  classical
  exact ∑ π : DQInternalNode P, ∑ q : Fin P.gridSize,
    if π.extendOrd q = π' then γ q * nodeWeight π.1 else 0

private lemma inner_ord_trans (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (π' : DQNode P) (c' : P.CostIdx π'.depth) (h : π.extendOrd q = π') :
    (∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
      if c.1 + v.1 = c'.1 then levelMass sol π q c v else 0) = sol.mass π' c' := by
  subst h
  exact (sol.ord_trans π q c').symm

private lemma ord_preExit_mass_match {sol : DQSolution P ℝ b} {j l_real : ℕ}
    (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J)
    (γ : Simplex (Fin P.gridSize)) (Q : Simplex Y) :
    let preExit : List (DTLabel P (j + 1)) :=
      (List.finRange st.active.length).flatMap fun i =>
        ordChildrenOf sol γ Q (st.active.get i) hj
          (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)
    ∀ (π' : DQNode P) (c' : P.CostIdx π'.depth),
      labelWeightAt preExit π' c' = ordNodeWeight st.nodeWeight γ π' * sol.mass π' c' := by
  classical
  intro preExit π' c'
  unfold labelWeightAt ordNodeWeight
  rw [Finset.sum_mul]
  dsimp only [preExit]
  rw [list_sum_map_flatMap, list_sum_map_finRange]
  have hchild : ∀ i : Fin st.active.length,
      ((ordChildrenOf sol γ Q (st.active.get i) hj
          (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)).map fun lbl =>
        if lbl.node = π' ∧ lbl.cost.1 = c'.1 then lbl.weight else 0).sum =
      ∑ π : DQInternalNode P, ∑ q : Fin P.gridSize, ∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
        if π.extendOrd q = π' ∧ c.1 + v.1 = c'.1 then
          γ q * splitFrac sol π q c v *
            (if (st.active.get i).node = π.1 ∧ (st.active.get i).cost.1 = c.1 then
              (st.active.get i).weight else 0)
        else 0 := by
    intro i
    let lbl := st.active.get i
    let π₀ : DQInternalNode P := lbl.toInternal hj (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)
    let c₀ : P.CostIdx π₀.1.depth := lbl.cost
    unfold ordChildrenOf
    rw [list_sum_map_flatMap, list_sum_map_finRange]
    symm
    rw [Finset.sum_eq_single π₀]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single c₀]
      · simp only [List.map_map, Function.comp_def, list_sum_map_finRange]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hnode : (st.active.get i).node = π₀.1 := rfl
        have hcost : (st.active.get i).cost.1 = c₀.1 := rfl
        simp only [hnode, hcost, and_self, ↓reduceIte]
        rfl
      · intro c _ hne
        have hne' : (st.active.get i).cost.1 ≠ c.1 := fun h => hne (Fin.ext h.symm)
        refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs with h1 h2
        · exact (hne' h2.2).elim
        · simp
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro π _ hne
      have hne1 : (st.active.get i).node ≠ π.1 := fun h => hne (Subtype.ext h.symm)
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun v _ => ?_
      split_ifs with h1 h2
      · exact (hne1 h2.1).elim
      · simp
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hchild]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hord : π.extendOrd q = π'
  · simp only [hord, ↓reduceIte, true_and]
    rw [Finset.sum_comm]
    have hpull_c : (∑ c : P.CostIdx π.1.depth, ∑ i : Fin st.active.length, ∑ v : P.LevelIdx,
          if c.1 + v.1 = c'.1 then
            γ q * splitFrac sol π q c v *
              (if (st.active.get i).node = π.1 ∧ (st.active.get i).cost.1 = c.1 then
                (st.active.get i).weight else 0)
          else 0) =
        γ q * st.nodeWeight π.1 *
          ∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
            if c.1 + v.1 = c'.1 then levelMass sol π q c v else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hcv : c.1 + v.1 = c'.1
      · simp only [hcv, ↓reduceIte, ← Finset.mul_sum]
        have hmatch := st.mass_match π.1 c
        unfold labelWeightAt at hmatch
        rw [list_sum_map_eq_fin_sum] at hmatch
        rw [hmatch]
        have hsf := splitFrac_mul_activeMass sol π q c v
        calc γ q * splitFrac sol π q c v * (st.nodeWeight π.1 * activeMass sol π.1 c)
            = γ q * st.nodeWeight π.1 * (splitFrac sol π q c v * activeMass sol π.1 c) := by ring
          _ = γ q * st.nodeWeight π.1 * levelMass sol π q c v := by rw [hsf]
      · simp [hcv]
    rw [hpull_c, inner_ord_trans sol π q π' c' hord]
  · simp [hord]

/-- One-step ordinary update with an explicit mixing distribution `γ` (`DT` §3). -/
noncomputable def dt_step_ord_with_mix {sol : DQSolution P ℝ b} {j l_real : ℕ}
    (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J)
    (γ : Simplex (Fin P.gridSize)) (Q : Simplex Y) (hQ : Q ∈ optOutputDists W) :
    DTState P sol (j + 1) l_real :=
  let preExit : List (DTLabel P (j + 1)) :=
    (List.finRange st.active.length).flatMap fun i =>
      ordChildrenOf sol γ Q (st.active.get i) hj
        (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)
  let isEx : DTLabel P (j + 1) → Bool := fun lbl => P.isExited b lbl.node.depth lbl.cost
  { active := preExit.filter fun lbl => !isEx lbl
    exited := st.exited ++ (preExit.filter isEx).map DTLabel.toExited
    nodeWeight := ordNodeWeight st.nodeWeight γ
    hj_le := Nat.succ_le_of_lt hj
    hl_le := le_of_lt hl
    nodeWeight_nonneg := fun π' => by
      classical
      unfold ordNodeWeight
      refine Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun q _ => ?_
      split_ifs
      · exact mul_nonneg (γ.nonneg q) (st.nodeWeight_nonneg π.1)
      · exact le_rfl
    nodeWeight_sum := by
      classical
      unfold ordNodeWeight
      rw [Finset.sum_comm]
      have h1 : (∑ π : DQInternalNode P, ∑ π' : DQNode P, ∑ q : Fin P.gridSize,
            if π.extendOrd q = π' then γ q * st.nodeWeight π.1 else 0) =
          ∑ π : DQInternalNode P, st.nodeWeight π.1 := by
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_comm]
        have hq : ∀ q : Fin P.gridSize,
            (∑ π' : DQNode P, if π.extendOrd q = π' then γ q * st.nodeWeight π.1 else 0) =
            γ q * st.nodeWeight π.1 := fun q => by simp
        simp_rw [hq, ← Finset.sum_mul, γ.sum_eq_one, one_mul]
      rw [h1]
      exact (sum_dqInternalNode_eq st hj hl).trans st.nodeWeight_sum
    nodeWeight_support := fun π' hpos => by
      classical
      unfold ordNodeWeight at hpos
      have hex : ∃ π : DQInternalNode P, ∃ q : Fin P.gridSize,
          π.extendOrd q = π' ∧ 0 < γ q * st.nodeWeight π.1 := by
        by_contra hno
        push Not at hno
        have hle0 : (∑ π : DQInternalNode P, ∑ q : Fin P.gridSize,
            if π.extendOrd q = π' then γ q * st.nodeWeight π.1 else 0) ≤ 0 :=
          Finset.sum_nonpos fun π _ => Finset.sum_nonpos fun q _ => by
            split_ifs with heq
            · exact hno π q heq
            · exact le_rfl
        linarith
      obtain ⟨π, q, hord, hmul⟩ := hex
      have hwpos : 0 < st.nodeWeight π.1 := pos_of_mul_pos_right hmul (γ.nonneg q)
      obtain ⟨hd, hjmp⟩ := st.nodeWeight_support π.1 hwpos
      rw [← hord, DQInternalNode.extendOrd_depth, DQInternalNode.extendOrd_jumps]
      exact ⟨congrArg Nat.succ hd, hjmp⟩
    active_weight_nonneg := fun lbl hlbl => by
      have hmem := (List.mem_filter.mp hlbl).1
      rw [List.mem_flatMap] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      unfold ordChildrenOf at hi
      rw [List.mem_flatMap] at hi
      obtain ⟨q, _, hq⟩ := hi
      rw [List.mem_map] at hq
      obtain ⟨v, _, rfl⟩ := hq
      exact mul_nonneg (mul_nonneg (γ.nonneg q) ((splitFrac sol _ q _).nonneg v))
        (st.active_weight_nonneg _ (List.get_mem _ i))
    active_g_nonneg := fun lbl hlbl => by
      have hmem := (List.mem_filter.mp hlbl).1
      rw [List.mem_flatMap] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      unfold ordChildrenOf at hi
      rw [List.mem_flatMap] at hi
      obtain ⟨q, _, hq⟩ := hi
      rw [List.mem_map] at hq
      obtain ⟨v, _, rfl⟩ := hq
      exact add_nonneg (st.active_g_nonneg _ (List.get_mem _ i))
        (mul_nonneg (Rat.cast_nonneg.mpr P.h_pos.le) (divCost_nonneg W _ hQ))
    active_g_le := fun lbl hlbl => by
      have hmem := (List.mem_filter.mp hlbl).1
      rw [List.mem_flatMap] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      unfold ordChildrenOf at hi
      rw [List.mem_flatMap] at hi
      obtain ⟨q, _, hq⟩ := hi
      rw [List.mem_map] at hq
      obtain ⟨v, _, rfl⟩ := hq
      have hg_old := st.active_g_le _ (List.get_mem _ i)
      have hd_le : divCost W (dtMixInput sol γ (st.active.get i) hj
          (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)) Q ≤ (P.C_int : ℝ) :=
        (divCost_le_L W _ hQ).trans P.L_lt_C_int.le
      have hmul := mul_le_mul_of_nonneg_left hd_le (Rat.cast_nonneg.mpr P.h_pos.le)
      dsimp only
      push_cast
      linarith
    active_jumps_le := fun lbl hlbl => by
      have hmem := (List.mem_filter.mp hlbl).1
      rw [List.mem_flatMap] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      unfold ordChildrenOf at hi
      rw [List.mem_flatMap] at hi
      obtain ⟨q, _, hq⟩ := hi
      rw [List.mem_map] at hq
      obtain ⟨v, _, rfl⟩ := hq
      dsimp only
      rw [DQInternalNode.extendOrd_jumps]
      exact st.active_jumps_le _ (List.get_mem _ i)
    active_not_exited := fun lbl hlbl => by
      have h := (List.mem_filter.mp hlbl).2
      simpa [isEx] using h
    mass_match := fun π' c' => by
      classical
      unfold labelWeightAt activeMass
      rw [list_sum_map_filter_eq_ite]
      have hpre := ord_preExit_mass_match st hj hl γ Q π' c'
      unfold labelWeightAt at hpre
      by_cases hex : P.isExited b π'.depth c' = true
      · have hact0 : P.activeCoeff b π'.depth c' = 0 := by simp [DQParams.activeCoeff, hex]
        rw [hact0, Rat.cast_zero, zero_mul, mul_zero]
        have hzero : ∀ lbl ∈ preExit,
            (if !isEx lbl then if lbl.node = π' ∧ lbl.cost.1 = c'.1 then lbl.weight else 0 else 0) = 0 := by
          intro lbl _
          by_cases hmatch : lbl.node = π' ∧ lbl.cost.1 = c'.1
          · rcases hmatch with ⟨hnode, hcost⟩
            have hEx : isEx lbl = true := by
              dsimp only [isEx]
              rcases lbl with ⟨n, hd, c, w, g⟩
              dsimp only at hnode hcost ⊢
              subst hnode
              have hc : c = c' := Fin.ext hcost
              subst hc
              exact hex
            simp [hEx]
          · simp [hmatch]
        rw [list_sum_map_congr preExit _ (fun _ => 0) hzero]
        simp
      · have hexF : P.isExited b π'.depth c' = false := Bool.eq_false_iff.mpr hex
        have hact1 : P.activeCoeff b π'.depth c' = 1 := by simp [DQParams.activeCoeff, hexF]
        rw [hact1, Rat.cast_one, one_mul, ← hpre]
        refine list_sum_map_congr preExit _ _ fun lbl _ => ?_
        by_cases hmatch : lbl.node = π' ∧ lbl.cost.1 = c'.1
        · rcases hmatch with ⟨hnode, hcost⟩
          have hEx : isEx lbl = false := by
            dsimp only [isEx]
            rcases lbl with ⟨n, hd, c, w, g⟩
            dsimp only at hnode hcost ⊢
            subst hnode
            have hc : c = c' := Fin.ext hcost
            subst hc
            exact hexF
          simp [hEx, hnode, hcost]
        · simp [hmatch]
    exited_weight_nonneg := fun lbl hlbl => by
      rw [List.mem_append] at hlbl
      rcases hlbl with h1 | h2
      · exact st.exited_weight_nonneg lbl h1
      · rw [List.mem_map] at h2
        obtain ⟨a, ha, rfl⟩ := h2
        have hmem := (List.mem_filter.mp ha).1
        rw [List.mem_flatMap] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        unfold ordChildrenOf at hi
        rw [List.mem_flatMap] at hi
        obtain ⟨q, _, hq⟩ := hi
        rw [List.mem_map] at hq
        obtain ⟨v, _, rfl⟩ := hq
        exact mul_nonneg (mul_nonneg (γ.nonneg q) ((splitFrac sol _ q _).nonneg v))
          (st.active_weight_nonneg _ (List.get_mem _ i))
    exited_g_nonneg := fun lbl hlbl => by
      rw [List.mem_append] at hlbl
      rcases hlbl with h1 | h2
      · exact st.exited_g_nonneg lbl h1
      · rw [List.mem_map] at h2
        obtain ⟨a, ha, rfl⟩ := h2
        have hmem := (List.mem_filter.mp ha).1
        rw [List.mem_flatMap] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        unfold ordChildrenOf at hi
        rw [List.mem_flatMap] at hi
        obtain ⟨q, _, hq⟩ := hi
        rw [List.mem_map] at hq
        obtain ⟨v, _, rfl⟩ := hq
        exact add_nonneg (st.active_g_nonneg _ (List.get_mem _ i))
          (mul_nonneg (Rat.cast_nonneg.mpr P.h_pos.le) (divCost_nonneg W _ hQ))
    exited_depth_le := fun lbl hlbl => by
      rw [List.mem_append] at hlbl
      rcases hlbl with h1 | h2
      · exact (st.exited_depth_le lbl h1).trans (Nat.le_succ j)
      · rw [List.mem_map] at h2
        obtain ⟨a, _, rfl⟩ := h2
        exact le_of_eq a.hdepth
    exited_isExited := fun lbl hlbl => by
      rw [List.mem_append] at hlbl
      rcases hlbl with h1 | h2
      · exact st.exited_isExited lbl h1
      · rw [List.mem_map] at h2
        obtain ⟨a, ha, rfl⟩ := h2
        exact (List.mem_filter.mp ha).2
    active_len_le := by
      have hfilt : (preExit.filter fun lbl => !isEx lbl).length ≤ preExit.length :=
        List.length_filter_le _ _
      have hpre_len : preExit.length ≤ st.active.length * (2 * P.gridSize * (P.maxLevelIdx + 1)) := by
        dsimp only [preExit]
        have hlen := list_length_flatMap_le (List.finRange st.active.length)
          (fun i => ordChildrenOf sol γ Q (st.active.get i) hj
            (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl))
          (2 * P.gridSize * (P.maxLevelIdx + 1))
          (fun i _ => by
            rw [ordChildrenOf_length]
            have : P.gridSize * (P.maxLevelIdx + 1) ≤ 2 * P.gridSize * (P.maxLevelIdx + 1) := by
              rw [mul_assoc]
              exact Nat.le_mul_of_pos_left _ (by omega)
            exact this)
        simpa [List.length_finRange] using hlen
      calc (preExit.filter fun lbl => !isEx lbl).length
          ≤ preExit.length := hfilt
        _ ≤ st.active.length * (2 * P.gridSize * (P.maxLevelIdx + 1)) := hpre_len
        _ ≤ (2 * P.gridSize * (P.maxLevelIdx + 1)) ^ j * (2 * P.gridSize * (P.maxLevelIdx + 1)) :=
            Nat.mul_le_mul_right _ st.active_len_le
        _ = (2 * P.gridSize * (P.maxLevelIdx + 1)) ^ (j + 1) := (pow_succ _ j).symm }

/-- Canonical causal ordinary step using `γ = dtChooseMix st hj hl` (`DT` §3). -/
noncomputable def dt_step_ord {sol : DQSolution P ℝ b} {j l_real : ℕ}
    (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J)
    (Q : Simplex Y) (hQ : Q ∈ optOutputDists W) :
    DTState P sol (j + 1) l_real :=
  dt_step_ord_with_mix st hj hl (dtChooseMix st hj hl) Q hQ

/-- **One-step ordinary energy inequality (`DT` (2))**, proved by calling
    `RateChecks.Endpoint.ordinary_energy` verbatim. -/
theorem dt_step_ord_energy {sol : DQSolution P ℝ b} {j l_real : ℕ}
    (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J)
    (Q : Simplex Y) (hQ : Q ∈ optOutputDists W) :
    (dt_step_ord st hj hl Q hQ).totalEnergy ≤ st.totalEnergy + dtStepDelta P := by
  let γ := dtChooseMix st hj hl
  let preExit : List (DTLabel P (j + 1)) :=
    (List.finRange st.active.length).flatMap fun i =>
      ordChildrenOf sol γ Q (st.active.get i) hj
        (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)
  let isEx : DTLabel P (j + 1) → Bool := fun lbl => P.isExited b lbl.node.depth lbl.cost
  -- Partition energy of `preExit` into active children + newly exited children.
  have htot_eq : (dt_step_ord st hj hl Q hQ).totalEnergy =
      (preExit.map fun lbl => lbl.weight * (lbl.posGap) ^ 2).sum + st.exitedEnergy := by
    unfold dt_step_ord dt_step_ord_with_mix DTState.totalEnergy DTState.activeEnergy DTState.exitedEnergy
    simp only [List.map_append, List.sum_append, List.map_map]
    have hcomp : ((preExit.filter isEx).map (Function.comp
          (fun lbl : DTExitedLabel P => lbl.weight * (lbl.posGap) ^ 2) DTLabel.toExited)).sum =
        ((preExit.filter isEx).map fun lbl => lbl.weight * (lbl.posGap) ^ 2).sum := by
      refine list_sum_map_congr _ _ _ fun lbl _ => rfl
    rw [hcomp]
    have hsplit := list_sum_map_filter_add_not preExit isEx fun lbl => lbl.weight * (lbl.posGap) ^ 2
    dsimp only [preExit, isEx, γ] at hsplit ⊢
    linarith
  -- Apply `RateChecks.Endpoint.ordinary_energy` on `ι = Fin st.active.length × Fin P.gridSize × P.LevelIdx`.
  let ι := Fin st.active.length × Fin P.gridSize × P.LevelIdx
  let lblOf : Fin st.active.length → DTLabel P j := fun i => st.active.get i
  let πOf : Fin st.active.length → DQInternalNode P := fun i =>
    (lblOf i).toInternal hj (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)
  let f : ι → ℝ := fun ⟨i, q, v⟩ => γ q * splitFrac sol (πOf i) q (lblOf i).cost v * (lblOf i).weight
  let Xv : ι → ℝ := fun ⟨i, _, _⟩ => (lblOf i).planCost - (lblOf i).g
  let Yv : ι → ℝ := fun ⟨i, _, v⟩ =>
    (P.levelVal v : ℝ) - divCost W (dtMixInput sol γ (lblOf i) hj
      (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)) Q
  have hf_nn : ∀ t : ι, 0 ≤ f t := fun ⟨i, q, v⟩ =>
    mul_nonneg (mul_nonneg (γ.nonneg q) ((splitFrac sol (πOf i) q (lblOf i).cost).nonneg v))
      (st.active_weight_nonneg _ (List.get_mem _ i))
  have hy_bd : ∀ t : ι, |Yv t| ≤ (P.C_int : ℝ) := by
    rintro ⟨i, _, v⟩
    have hv0 : (0 : ℝ) ≤ (P.levelVal v : ℝ) := P.levelVal_nonneg v
    have hvC : (P.levelVal v : ℝ) ≤ (P.C_int : ℝ) := P.levelVal_le_C_int v
    have hd0 : 0 ≤ divCost W (dtMixInput sol γ (lblOf i) hj
        (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)) Q :=
      divCost_nonneg W _ hQ
    have hdC : divCost W (dtMixInput sol γ (lblOf i) hj
        (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)) Q ≤ (P.C_int : ℝ) :=
      (divCost_le_L W _ hQ).trans P.L_lt_C_int.le
    rw [abs_le]
    dsimp only [Yv]
    constructor <;> linarith
  have hsum_f : ∑ t : ι, f t = st.activeWeight := by
    dsimp only [ι, f]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin st.active.length,
        ∑ p : Fin P.gridSize × P.LevelIdx,
          γ p.1 * splitFrac sol (πOf i) p.1 (lblOf i).cost p.2 * (lblOf i).weight =
        (lblOf i).weight := by
      intro i
      rw [Fintype.sum_prod_type]
      have hq : ∀ q : Fin P.gridSize,
          ∑ v : P.LevelIdx, γ q * splitFrac sol (πOf i) q (lblOf i).cost v * (lblOf i).weight =
          γ q * (lblOf i).weight := fun q => by
        have hsf := (splitFrac sol (πOf i) q (lblOf i).cost).sum_eq_one
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsf, mul_one]
      simp_rw [hq, ← Finset.sum_mul, γ.sum_eq_one, one_mul]
    simp_rw [hinner]
    unfold DTState.activeWeight
    rw [list_sum_map_eq_fin_sum]
  have hs_le : ∑ t : ι, f t ≤ (P.S_int : ℝ) := by
    rw [hsum_f]
    exact st.activeWeight_le_S
  have hdrift : ∑ t : ι, f t * max (Xv t) 0 * Yv t ≤
      4 * (P.C_int : ℝ) * (P.S_int : ℝ) * (P.ν : ℝ) := by
    have hrewrite : ∑ t : ι, f t * max (Xv t) 0 * Yv t =
        ∑ i : Fin st.active.length, (lblOf i).weight * (lblOf i).posGap *
          (dtMixCost sol γ (lblOf i) hj (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl) -
            divCost W (dtMixInput sol γ (lblOf i) hj
              (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)) Q) := by
      dsimp only [ι, f, Xv, Yv]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      let d_i : ℝ := divCost W (dtMixInput sol γ (lblOf i) hj
        (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)) Q
      have hq : ∀ q : Fin P.gridSize,
          ∑ v : P.LevelIdx,
            (γ q * splitFrac sol (πOf i) q (lblOf i).cost v * (lblOf i).weight) *
              max ((lblOf i).planCost - (lblOf i).g) 0 * ((P.levelVal v : ℝ) - d_i) =
          (lblOf i).weight * (lblOf i).posGap *
            (γ q * gridCost sol (πOf i) q (lblOf i).cost - γ q * d_i) := by
        intro q
        have h1 : ∀ v : P.LevelIdx,
            (γ q * splitFrac sol (πOf i) q (lblOf i).cost v * (lblOf i).weight) *
              max ((lblOf i).planCost - (lblOf i).g) 0 * ((P.levelVal v : ℝ) - d_i) =
            (lblOf i).weight * (lblOf i).posGap *
              (γ q * (splitFrac sol (πOf i) q (lblOf i).cost v * (P.levelVal v : ℝ)) -
               γ q * (splitFrac sol (πOf i) q (lblOf i).cost v * d_i)) := by
          intro v; unfold DTLabel.posGap; ring
        have hsf := (splitFrac sol (πOf i) q (lblOf i).cost).sum_eq_one
        simp_rw [h1]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_mul, hsf, one_mul]
        rfl
      rw [Finset.sum_congr rfl fun q _ => hq q, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_mul, γ.sum_eq_one, one_mul]
      rfl
    rw [hrewrite]
    have hsep := dtChooseMix_spec st hj hl Q hQ
    have hsum_wz : ∑ i : Fin st.active.length, (lblOf i).weight * (lblOf i).posGap ≤
        (P.C_int : ℝ) * (P.S_int : ℝ) := by
      calc ∑ i : Fin st.active.length, (lblOf i).weight * (lblOf i).posGap
          ≤ ∑ i : Fin st.active.length, (lblOf i).weight * (P.C_int : ℝ) := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left
                ((lblOf i).posGap_le_C_int st.hj_le (st.active_g_nonneg _ (List.get_mem _ i)))
                (st.active_weight_nonneg _ (List.get_mem _ i))
        _ = st.activeWeight * (P.C_int : ℝ) := by
            rw [← Finset.sum_mul]
            unfold DTState.activeWeight
            rw [list_sum_map_eq_fin_sum]
        _ ≤ (P.S_int : ℝ) * (P.C_int : ℝ) :=
            mul_le_mul_of_nonneg_right st.activeWeight_le_S (Nat.cast_nonneg _)
        _ = (P.C_int : ℝ) * (P.S_int : ℝ) := mul_comm _ _
    have hν_nn : (0 : ℝ) ≤ (P.ν : ℝ) := Rat.cast_nonneg.mpr P.hν_pos.le
    calc ∑ i : Fin st.active.length, (lblOf i).weight * (lblOf i).posGap *
            (dtMixCost sol γ (lblOf i) hj (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl) -
              divCost W (dtMixInput sol γ (lblOf i) hj
                (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)) Q)
        ≤ 4 * (P.ν : ℝ) * ∑ i : Fin st.active.length, (lblOf i).weight * (lblOf i).posGap := hsep
      _ ≤ 4 * (P.ν : ℝ) * ((P.C_int : ℝ) * (P.S_int : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_wz (by positivity)
      _ = 4 * (P.C_int : ℝ) * (P.S_int : ℝ) * (P.ν : ℝ) := by ring
  have hord_en := RateChecks.Endpoint.ordinary_energy f Xv Yv hf_nn hy_bd
    (Rat.cast_nonneg.mpr P.h_pos.le) hs_le hdrift
  -- Match LHS and RHS of `ordinary_energy` with `preExit` energy and `st.activeEnergy`.
  have hLHS : (preExit.map fun lbl => lbl.weight * (lbl.posGap) ^ 2).sum =
      ∑ t : ι, f t * (max (Xv t + (P.h : ℝ) * Yv t) 0) ^ 2 := by
    dsimp only [preExit, ι]
    rw [list_sum_map_flatMap, list_sum_map_finRange, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ordChildrenOf
    rw [list_sum_map_flatMap, list_sum_map_finRange, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [List.map_map, Function.comp_def, list_sum_map_finRange]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [f, Xv, Yv, DTLabel.posGap, DTLabel.planCost]
    congr 1
    congr 2
    dsimp only [DQParams.costVal, DQParams.levelVal, lblOf]
    push_cast
    ring
  have hRHS : ∑ t : ι, f t * (max (Xv t) 0) ^ 2 = st.activeEnergy := by
    dsimp only [ι, f, Xv]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin st.active.length,
        ∑ p : Fin P.gridSize × P.LevelIdx,
          (γ p.1 * splitFrac sol (πOf i) p.1 (lblOf i).cost p.2 * (lblOf i).weight) *
            (max ((lblOf i).planCost - (lblOf i).g) 0) ^ 2 =
        (lblOf i).weight * ((lblOf i).posGap) ^ 2 := by
      intro i
      rw [Fintype.sum_prod_type]
      have hq : ∀ q : Fin P.gridSize,
          ∑ v : P.LevelIdx,
            (γ q * splitFrac sol (πOf i) q (lblOf i).cost v * (lblOf i).weight) *
              (max ((lblOf i).planCost - (lblOf i).g) 0) ^ 2 =
          γ q * ((lblOf i).weight * ((lblOf i).posGap) ^ 2) := fun q => by
        have h1 : ∀ v : P.LevelIdx,
            (γ q * splitFrac sol (πOf i) q (lblOf i).cost v * (lblOf i).weight) *
              (max ((lblOf i).planCost - (lblOf i).g) 0) ^ 2 =
            splitFrac sol (πOf i) q (lblOf i).cost v *
              (γ q * ((lblOf i).weight * ((lblOf i).posGap) ^ 2)) := by
          intro v; unfold DTLabel.posGap; ring
        have hsf := (splitFrac sol (πOf i) q (lblOf i).cost).sum_eq_one
        simp_rw [h1]
        rw [← Finset.sum_mul, hsf, one_mul]
      simp_rw [hq, ← Finset.sum_mul, γ.sum_eq_one, one_mul]
    simp_rw [hinner]
    unfold DTState.activeEnergy
    rw [list_sum_map_eq_fin_sum]
  rw [htot_eq, hLHS]
  rw [hRHS] at hord_en
  unfold DTState.totalEnergy dtStepDelta
  linarith

/-- Jump-segment pre-exit children of one parent label `lbl` under mixing `γ` and jump column
    `y ∈ ZCols W`: jump-`y` children (weight factor `(1 - θ) / λ`) followed by ordinary children
    (weight factor `θ (1 - δ₀) / λ`), all debited by `g' = g + h C` (`DT` §4). -/
noncomputable def jumpChildrenOf (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (y : { y : Y // y ∈ ZCols W }) {j : ℕ} (lbl : DTLabel P j)
    (hj : j < P.H) (hl : lbl.node.jumps < P.J) : List (DTLabel P (j + 1)) :=
  let πInt := lbl.toInternal hj hl
  let gNext := lbl.g + (P.h : ℝ) * (P.C_int : ℝ)
  let cJump : ℝ := (1 - (P.θ : ℝ)) / (P.lam : ℝ)
  let cOrd : ℝ := (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)
  let jumpPart : List (DTLabel P (j + 1)) :=
    (List.finRange P.gridSize).map fun q =>
      { node := πInt.extendJump q y
        hdepth := congrArg Nat.succ lbl.hdepth
        cost := ⟨lbl.cost.1, jumpChildCostLt P lbl.cost⟩
        weight := cJump * γ q * lbl.weight * (kappa W * colLoad W (gridInput sol πInt q lbl.cost) y.1)
        g := gNext }
  let ordPart : List (DTLabel P (j + 1)) :=
    (List.finRange P.gridSize).flatMap fun q =>
      (List.finRange (P.maxLevelIdx + 1)).map fun v =>
        { node := πInt.extendOrd q
          hdepth := congrArg Nat.succ lbl.hdepth
          cost := ⟨lbl.cost.1 + v.1, ordChildCostLt P lbl.cost v⟩
          weight := cOrd * γ q * splitFrac sol πInt q lbl.cost v * lbl.weight
          g := gNext }
  jumpPart ++ ordPart

lemma jumpChildrenOf_length (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (y : { y : Y // y ∈ ZCols W }) {j : ℕ} (lbl : DTLabel P j)
    (hj : j < P.H) (hl : lbl.node.jumps < P.J) :
    (jumpChildrenOf sol γ y lbl hj hl).length =
      P.gridSize + P.gridSize * (P.maxLevelIdx + 1) := by
  unfold jumpChildrenOf
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

lemma jumpChildrenOf_weight_sum (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (y : { y : Y // y ∈ ZCols W }) {j : ℕ} (lbl : DTLabel P j)
    (hj : j < P.H) (hl : lbl.node.jumps < P.J) :
    ((jumpChildrenOf sol γ y lbl hj hl).map DTLabel.weight).sum =
      lbl.weight * (((1 - (P.θ : ℝ)) / (P.lam : ℝ)) *
          (kappa W * colLoad W (dtMixInput sol γ lbl hj hl) y.1) +
        (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) := by
  unfold jumpChildrenOf
  rw [List.map_append, List.sum_append]
  have h1 : (((List.finRange P.gridSize).map fun q =>
        ({ node := (lbl.toInternal hj hl).extendJump q y
           hdepth := congrArg Nat.succ lbl.hdepth
           cost := ⟨lbl.cost.1, jumpChildCostLt P lbl.cost⟩
           weight := (1 - (P.θ : ℝ)) / (P.lam : ℝ) * γ q * lbl.weight *
             (kappa W * colLoad W (gridInput sol (lbl.toInternal hj hl) q lbl.cost) y.1)
           g := lbl.g + (P.h : ℝ) * (P.C_int : ℝ) } : DTLabel P (j + 1))).map DTLabel.weight).sum =
      lbl.weight * (((1 - (P.θ : ℝ)) / (P.lam : ℝ)) *
        (kappa W * colLoad W (dtMixInput sol γ lbl hj hl) y.1)) := by
    simp only [List.map_map, Function.comp_def, list_sum_map_finRange]
    unfold dtMixInput
    rw [colLoad_mixSimplex, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  have h2 : ((((List.finRange P.gridSize).flatMap fun q =>
        (List.finRange (P.maxLevelIdx + 1)).map fun v =>
          ({ node := (lbl.toInternal hj hl).extendOrd q
             hdepth := congrArg Nat.succ lbl.hdepth
             cost := ⟨lbl.cost.1 + v.1, ordChildCostLt P lbl.cost v⟩
             weight := (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ) * γ q *
               splitFrac sol (lbl.toInternal hj hl) q lbl.cost v * lbl.weight
             g := lbl.g + (P.h : ℝ) * (P.C_int : ℝ) } : DTLabel P (j + 1))).map DTLabel.weight).sum) =
      lbl.weight * ((P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) := by
    rw [list_sum_map_flatMap, list_sum_map_finRange]
    have hq : ∀ q : Fin P.gridSize,
        (((List.finRange (P.maxLevelIdx + 1)).map fun v =>
          ({ node := (lbl.toInternal hj hl).extendOrd q
             hdepth := congrArg Nat.succ lbl.hdepth
             cost := ⟨lbl.cost.1 + v.1, ordChildCostLt P lbl.cost v⟩
             weight := (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ) * γ q *
               splitFrac sol (lbl.toInternal hj hl) q lbl.cost v * lbl.weight
             g := lbl.g + (P.h : ℝ) * (P.C_int : ℝ) } : DTLabel P (j + 1))).map DTLabel.weight).sum =
        γ q * (lbl.weight * ((P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ))) := by
      intro q
      simp only [List.map_map, Function.comp_def, list_sum_map_finRange]
      have hterm : ∀ v : P.LevelIdx,
          (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ) * γ q *
            splitFrac sol (lbl.toInternal hj hl) q lbl.cost v * lbl.weight =
          splitFrac sol (lbl.toInternal hj hl) q lbl.cost v *
            (γ q * (lbl.weight * ((P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)))) := fun _ => by ring
      have hsf := (splitFrac sol (lbl.toInternal hj hl) q lbl.cost).sum_eq_one
      simp_rw [hterm]
      rw [← Finset.sum_mul, hsf, one_mul]
    simp_rw [hq, ← Finset.sum_mul, γ.sum_eq_one, one_mul]
  rw [h1, h2]
  ring

/-- **Per-parent jump-mass inequality (`DT` (4))**, proved via `RateChecks.Endpoint.combine_jump`:
    `w_i * κ * λ_y(P̄_i) ≤ λ * ∑_{a ∈ children(i)} w'_a`. -/
theorem dt_jump_parent_mass_bound (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (y : { y : Y // y ∈ ZCols W }) {j : ℕ} (lbl : DTLabel P j)
    (hw : 0 ≤ lbl.weight) (hj : j < P.H) (hl : lbl.node.jumps < P.J) :
    lbl.weight * (kappa W * colLoad W (dtTiltedInput P sol γ lbl hj hl) y.1) ≤
      (P.lam : ℝ) * ((jumpChildrenOf sol γ y lbl hj hl).map DTLabel.weight).sum := by
  have hlam_pos : (0 : ℝ) < (P.lam : ℝ) := Rat.cast_pos.mpr P.lam_pos
  have hlam_ne : (P.lam : ℝ) ≠ 0 := hlam_pos.ne'
  have hU0_slack : kappa W * colLoad W P.U0.toSimplex y.1 ≤ 1 - (P.δ0 : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr (P.hU0_slack y.1 y.2)
    rw [colLoad_eq_sum_mul_suppMat]
    simpa [kappa, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub] using hq
  have heq : (P.lam : ℝ) * ((jumpChildrenOf sol γ y lbl hj hl).map DTLabel.weight).sum =
      lbl.weight * ((1 - (P.θ : ℝ)) * (kappa W * colLoad W (dtMixInput sol γ lbl hj hl) y.1) +
        (P.θ : ℝ) * (1 - (P.δ0 : ℝ))) := by
    rw [jumpChildrenOf_weight_sum]
    field_simp [hlam_ne]
  have hcomb := (RateChecks.Endpoint.combine_jump
    (u := (P.θ : ℝ)) (r := (P.δ0 : ℝ)) (l := (P.lam : ℝ))
    (s := lbl.weight) (p := kappa W * colLoad W (dtMixInput sol γ lbl hj hl) y.1)
    (q := kappa W * colLoad W P.U0.toSimplex y.1)
    (t := ((jumpChildrenOf sol γ y lbl hj hl).map DTLabel.weight).sum)
    (Rat.cast_nonneg.mpr P.θ_pos.le) hU0_slack P.lam_eq_real hw heq).1
  have hcol_tilt : kappa W * colLoad W (dtTiltedInput P sol γ lbl hj hl) y.1 =
      (1 - (P.θ : ℝ)) * (kappa W * colLoad W (dtMixInput sol γ lbl hj hl) y.1) +
        (P.θ : ℝ) * (kappa W * colLoad W P.U0.toSimplex y.1) := by
    rw [colLoad_eq_sum_mul_suppMat]
    simp only [dtTiltedInput, convSimplex_apply, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    rw [← colLoad_eq_sum_mul_suppMat, ← colLoad_eq_sum_mul_suppMat]
    ring
  rw [hcol_tilt]
  exact hcomb

/-- Every jump/ordinary child of `lbl` on a jump segment shares the debited credit
    `g' = g + h C` (`DT` §4 & `DU` §3). -/
lemma jumpChildrenOf_g_eq (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (y : { y : Y // y ∈ ZCols W }) {j : ℕ} (lbl : DTLabel P j)
    (hj : j < P.H) (hl : lbl.node.jumps < P.J)
    {ch : DTLabel P (j + 1)} (hch : ch ∈ jumpChildrenOf sol γ y lbl hj hl) :
    ch.g = lbl.g + (P.h : ℝ) * (P.C_int : ℝ) := by
  unfold jumpChildrenOf at hch
  rw [List.mem_append] at hch
  rcases hch with h1 | h2
  · rw [List.mem_map] at h1
    obtain ⟨_, _, rfl⟩ := h1
    rfl
  · rw [List.mem_flatMap] at h2
    obtain ⟨_, _, hq⟩ := h2
    rw [List.mem_map] at hq
    obtain ⟨_, _, rfl⟩ := hq
    rfl

/-- **Scaled per-parent jump-mass inequality (`DU` §2)**:
    `A_{j, l} (1 + u / H) w_i κ λ_y(P̄_i) ≤ A_{j+1, l+1} ∑_{a ∈ children(i)} w'_a`. -/
theorem dt_jump_duScale_bound (sol : DQSolution P ℝ b) (γ : Simplex (Fin P.gridSize))
    (y : { y : Y // y ∈ ZCols W }) {j l : ℕ} (lbl : DTLabel P j)
    (hw : 0 ≤ lbl.weight) (hj : j < P.H) (hl : lbl.node.jumps < P.J) :
    duScale P j l * (1 + (P.u : ℝ) / (P.H : ℝ)) *
        (lbl.weight * (kappa W * colLoad W (dtTiltedInput P sol γ lbl hj hl) y.1)) ≤
      duScale P (j + 1) (l + 1) * ((jumpChildrenOf sol γ y lbl hj hl).map DTLabel.weight).sum := by
  have hpref_nn : 0 ≤ duScale P j l * (1 + (P.u : ℝ) / (P.H : ℝ)) := by
    have h1 := duScale_nonneg P j l
    have h2 : 0 ≤ 1 + (P.u : ℝ) / (P.H : ℝ) := by
      have hu : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
      have hH : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
      positivity
    exact mul_nonneg h1 h2
  have h := mul_le_mul_of_nonneg_left (dt_jump_parent_mass_bound sol γ y lbl hw hj hl) hpref_nn
  rw [duScale_step_jump]
  linarith

/-- Updated node mixture weights after a jump-`y` segment (`DT` §4). -/
noncomputable def jumpNodeWeight (P : DQParams W e) (nodeWeight : DQNode P → ℝ)
    (γ : Simplex (Fin P.gridSize)) (y : { y : Y // y ∈ ZCols W }) : DQNode P → ℝ := fun π' => by
  classical
  exact ∑ π : DQInternalNode P, ∑ q : Fin P.gridSize,
    ((if π.extendJump q y = π' then
        ((1 - (P.θ : ℝ)) / (P.lam : ℝ)) * γ q * nodeWeight π.1
      else 0) +
     (if π.extendOrd q = π' then
        ((P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) * γ q * nodeWeight π.1
      else 0))

private lemma inner_jump_trans (sol : DQSolution P ℝ b) (π : DQInternalNode P)
    (q : Fin P.gridSize) (y : { y : Y // y ∈ ZCols W }) (π' : DQNode P) (c' : P.CostIdx π'.depth)
    (h : π.extendJump q y = π') :
    (∑ c : P.CostIdx π.1.depth,
      if c.1 = c'.1 then
        kappa W * ∑ v : P.LevelIdx, ∑ x : X, (suppMatQ W x y.1 : ℝ) * sol.alloc π q c v x
      else 0) = sol.mass π' c' := by
  subst h
  simpa [kappa] using (sol.jump_trans π q y c').symm

private lemma jump_preExit_mass_match {sol : DQSolution P ℝ b} {j l_real : ℕ}
    (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J)
    (γ : Simplex (Fin P.gridSize)) (y : { y : Y // y ∈ ZCols W }) :
    let preExit : List (DTLabel P (j + 1)) :=
      (List.finRange st.active.length).flatMap fun i =>
        jumpChildrenOf sol γ y (st.active.get i) hj
          (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)
    ∀ (π' : DQNode P) (c' : P.CostIdx π'.depth),
      labelWeightAt preExit π' c' = jumpNodeWeight P st.nodeWeight γ y π' * sol.mass π' c' := by
  classical
  intro preExit π' c'
  unfold labelWeightAt jumpNodeWeight
  let cJump : ℝ := (1 - (P.θ : ℝ)) / (P.lam : ℝ)
  let cOrd : ℝ := (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)
  dsimp only [preExit]
  rw [list_sum_map_flatMap, list_sum_map_finRange]
  have hchild : ∀ i : Fin st.active.length,
      ((jumpChildrenOf sol γ y (st.active.get i) hj
          (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)).map fun lbl =>
        if lbl.node = π' ∧ lbl.cost.1 = c'.1 then lbl.weight else 0).sum =
      (∑ π : DQInternalNode P, ∑ q : Fin P.gridSize, ∑ c : P.CostIdx π.1.depth,
        if π.extendJump q y = π' ∧ c.1 = c'.1 then
          cJump * γ q *
            (if (st.active.get i).node = π.1 ∧ (st.active.get i).cost.1 = c.1 then
              (st.active.get i).weight else 0) *
            (kappa W * colLoad W (gridInput sol π q c) y.1)
        else 0) +
      (∑ π : DQInternalNode P, ∑ q : Fin P.gridSize, ∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
        if π.extendOrd q = π' ∧ c.1 + v.1 = c'.1 then
          cOrd * γ q * splitFrac sol π q c v *
            (if (st.active.get i).node = π.1 ∧ (st.active.get i).cost.1 = c.1 then
              (st.active.get i).weight else 0)
        else 0) := by
    intro i
    let lbl := st.active.get i
    let π₀ : DQInternalNode P := lbl.toInternal hj (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)
    let c₀ : P.CostIdx π₀.1.depth := lbl.cost
    unfold jumpChildrenOf
    rw [List.map_append, List.sum_append]
    congr 1
    · simp only [List.map_map, Function.comp_def, list_sum_map_finRange]
      symm
      rw [Finset.sum_eq_single π₀]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single c₀]
        · have hnode : (st.active.get i).node = π₀.1 := rfl
          have hcost : (st.active.get i).cost.1 = c₀.1 := rfl
          simp only [hnode, hcost, and_self, ↓reduceIte, cJump]
          rfl
        · intro c _ hne
          have hne' : (st.active.get i).cost.1 ≠ c.1 := fun h => hne (Fin.ext h.symm)
          split_ifs with h1 h2
          · exact (hne' h2.2).elim
          · simp
          · rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro π _ hne
        have hne1 : (st.active.get i).node ≠ π.1 := fun h => hne (Subtype.ext h.symm)
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ => ?_
        split_ifs with h1 h2
        · exact (hne1 h2.1).elim
        · simp
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [list_sum_map_flatMap, list_sum_map_finRange]
      symm
      rw [Finset.sum_eq_single π₀]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single c₀]
        · simp only [List.map_map, Function.comp_def, list_sum_map_finRange]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hnode : (st.active.get i).node = π₀.1 := rfl
          have hcost : (st.active.get i).cost.1 = c₀.1 := rfl
          simp only [hnode, hcost, and_self, ↓reduceIte, cOrd]
          rfl
        · intro c _ hne
          have hne' : (st.active.get i).cost.1 ≠ c.1 := fun h => hne (Fin.ext h.symm)
          refine Finset.sum_eq_zero fun v _ => ?_
          split_ifs with h1 h2
          · exact (hne' h2.2).elim
          · simp
          · rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro π _ hne
        have hne1 : (st.active.get i).node ≠ π.1 := fun h => hne (Subtype.ext h.symm)
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun v _ => ?_
        split_ifs with h1 h2
        · exact (hne1 h2.1).elim
        · simp
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hchild, Finset.sum_add_distrib]
  have hpart1 : (∑ i : Fin st.active.length, ∑ π : DQInternalNode P, ∑ q : Fin P.gridSize,
        ∑ c : P.CostIdx π.1.depth,
          if π.extendJump q y = π' ∧ c.1 = c'.1 then
            cJump * γ q *
              (if (st.active.get i).node = π.1 ∧ (st.active.get i).cost.1 = c.1 then
                (st.active.get i).weight else 0) *
              (kappa W * colLoad W (gridInput sol π q c) y.1)
          else 0) =
      (∑ π : DQInternalNode P, ∑ q : Fin P.gridSize,
        if π.extendJump q y = π' then cJump * γ q * st.nodeWeight π.1 else 0) * sol.mass π' c' := by
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hjmp : π.extendJump q y = π'
    · simp only [hjmp, ↓reduceIte, true_and]
      rw [Finset.sum_comm]
      have hpull : (∑ c : P.CostIdx π.1.depth, ∑ i : Fin st.active.length,
            if c.1 = c'.1 then
              cJump * γ q *
                (if (st.active.get i).node = π.1 ∧ (st.active.get i).cost.1 = c.1 then
                  (st.active.get i).weight else 0) *
                (kappa W * colLoad W (gridInput sol π q c) y.1)
            else 0) =
          cJump * γ q * st.nodeWeight π.1 *
            ∑ c : P.CostIdx π.1.depth,
              if c.1 = c'.1 then
                kappa W * ∑ v : P.LevelIdx, ∑ x : X, (suppMatQ W x y.1 : ℝ) * sol.alloc π q c v x
              else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c.1 = c'.1
        · have hite : (∑ i : Fin st.active.length,
              if c.1 = c'.1 then
                cJump * γ q *
                  (if (st.active.get i).node = π.1 ∧ (st.active.get i).cost.1 = c.1 then
                    (st.active.get i).weight else 0) *
                  (kappa W * colLoad W (gridInput sol π q c) y.1)
              else 0) =
            ∑ i : Fin st.active.length,
              cJump * γ q *
                (if (st.active.get i).node = π.1 ∧ (st.active.get i).cost.1 = c.1 then
                  (st.active.get i).weight else 0) *
                (kappa W * colLoad W (gridInput sol π q c) y.1) :=
            Finset.sum_congr rfl fun _ _ => by simp only [hc, ↓reduceIte]
          rw [hite, ite_eq_left_iff.mpr fun h => (h hc).elim, ← Finset.sum_mul, ← Finset.mul_sum]
          have hmatch := st.mass_match π.1 c
          unfold labelWeightAt at hmatch
          rw [list_sum_map_eq_fin_sum] at hmatch
          rw [hmatch]
          have hcol := gridInput_colLoad_mul_activeMass sol π q c y.1
          calc cJump * γ q * (st.nodeWeight π.1 * activeMass sol π.1 c) *
                (kappa W * colLoad W (gridInput sol π q c) y.1)
              = cJump * γ q * st.nodeWeight π.1 *
                (activeMass sol π.1 c * (kappa W * colLoad W (gridInput sol π q c) y.1)) := by ring
            _ = cJump * γ q * st.nodeWeight π.1 *
                (kappa W * ∑ v : P.LevelIdx, ∑ x : X, (suppMatQ W x y.1 : ℝ) * sol.alloc π q c v x) := by
                rw [hcol]
        · have hite : (∑ i : Fin st.active.length,
              if c.1 = c'.1 then
                cJump * γ q *
                  (if (st.active.get i).node = π.1 ∧ (st.active.get i).cost.1 = c.1 then
                    (st.active.get i).weight else 0) *
                  (kappa W * colLoad W (gridInput sol π q c) y.1)
              else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp only [hc, ↓reduceIte]
          rw [hite, ite_eq_right_iff.mpr fun h => (hc h).elim, mul_zero]
      rw [hpull, inner_jump_trans sol π q y π' c' hjmp]
    · simp [hjmp]
  have hpart2 : (∑ i : Fin st.active.length, ∑ π : DQInternalNode P, ∑ q : Fin P.gridSize,
        ∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
          if π.extendOrd q = π' ∧ c.1 + v.1 = c'.1 then
            cOrd * γ q * splitFrac sol π q c v *
              (if (st.active.get i).node = π.1 ∧ (st.active.get i).cost.1 = c.1 then
                (st.active.get i).weight else 0)
          else 0) =
      (∑ π : DQInternalNode P, ∑ q : Fin P.gridSize,
        if π.extendOrd q = π' then cOrd * γ q * st.nodeWeight π.1 else 0) * sol.mass π' c' := by
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hord : π.extendOrd q = π'
    · simp only [hord, ↓reduceIte, true_and]
      rw [Finset.sum_comm]
      have hpull : (∑ c : P.CostIdx π.1.depth, ∑ i : Fin st.active.length, ∑ v : P.LevelIdx,
            if c.1 + v.1 = c'.1 then
              cOrd * γ q * splitFrac sol π q c v *
                (if (st.active.get i).node = π.1 ∧ (st.active.get i).cost.1 = c.1 then
                  (st.active.get i).weight else 0)
            else 0) =
          cOrd * γ q * st.nodeWeight π.1 *
            ∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
              if c.1 + v.1 = c'.1 then levelMass sol π q c v else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hcv : c.1 + v.1 = c'.1
        · simp only [hcv, ↓reduceIte, ← Finset.mul_sum]
          have hmatch := st.mass_match π.1 c
          unfold labelWeightAt at hmatch
          rw [list_sum_map_eq_fin_sum] at hmatch
          rw [hmatch]
          have hsf := splitFrac_mul_activeMass sol π q c v
          calc cOrd * γ q * splitFrac sol π q c v * (st.nodeWeight π.1 * activeMass sol π.1 c)
              = cOrd * γ q * st.nodeWeight π.1 * (splitFrac sol π q c v * activeMass sol π.1 c) := by ring
            _ = cOrd * γ q * st.nodeWeight π.1 * levelMass sol π q c v := by rw [hsf]
        · simp [hcv]
      rw [hpull, inner_ord_trans sol π q π' c' hord]
    · simp [hord]
  rw [hpart1, hpart2, ← add_mul, ← Finset.sum_add_distrib]

/-- One-step jump update with an explicit mixing distribution `γ` (`DT` §4). -/
noncomputable def dt_step_jump_with_mix {sol : DQSolution P ℝ b} {j l_real : ℕ}
    (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J)
    (γ : Simplex (Fin P.gridSize)) (y : { y : Y // y ∈ ZCols W }) :
    DTState P sol (j + 1) (l_real + 1) :=
  let preExit : List (DTLabel P (j + 1)) :=
    (List.finRange st.active.length).flatMap fun i =>
      jumpChildrenOf sol γ y (st.active.get i) hj
        (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)
  let isEx : DTLabel P (j + 1) → Bool := fun lbl => P.isExited b lbl.node.depth lbl.cost
  have hcJump_nn : 0 ≤ (1 - (P.θ : ℝ)) / (P.lam : ℝ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast P.θ_lt_one.le)) (Rat.cast_nonneg.mpr P.lam_pos.le)
  have hcOrd_nn : 0 ≤ (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ) :=
    div_nonneg (mul_nonneg (Rat.cast_nonneg.mpr P.θ_pos.le)
      (sub_nonneg.mpr (by exact_mod_cast P.hδ0_le))) (Rat.cast_nonneg.mpr P.lam_pos.le)
  have hcSum : (1 - (P.θ : ℝ)) / (P.lam : ℝ) + (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ) = 1 := by
    have hlam_ne : (P.lam : ℝ) ≠ 0 := (Rat.cast_pos.mpr P.lam_pos).ne'
    have hlam_eq : (P.lam : ℝ) = 1 - (P.θ : ℝ) * (P.δ0 : ℝ) := P.lam_eq_real
    field_simp [hlam_ne]
    linarith
  { active := preExit.filter fun lbl => !isEx lbl
    exited := st.exited ++ (preExit.filter isEx).map DTLabel.toExited
    nodeWeight := jumpNodeWeight P st.nodeWeight γ y
    hj_le := Nat.succ_le_of_lt hj
    hl_le := Nat.succ_le_of_lt hl
    nodeWeight_nonneg := fun π' => by
      classical
      unfold jumpNodeWeight
      refine Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun q _ => add_nonneg ?_ ?_
      · split_ifs
        · exact mul_nonneg (mul_nonneg hcJump_nn (γ.nonneg q)) (st.nodeWeight_nonneg π.1)
        · exact le_rfl
      · split_ifs
        · exact mul_nonneg (mul_nonneg hcOrd_nn (γ.nonneg q)) (st.nodeWeight_nonneg π.1)
        · exact le_rfl
    nodeWeight_sum := by
      classical
      unfold jumpNodeWeight
      rw [Finset.sum_comm]
      have h1 : (∑ π : DQInternalNode P, ∑ π' : DQNode P, ∑ q : Fin P.gridSize,
            ((if π.extendJump q y = π' then
                ((1 - (P.θ : ℝ)) / (P.lam : ℝ)) * γ q * st.nodeWeight π.1
              else 0) +
             (if π.extendOrd q = π' then
                ((P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) * γ q * st.nodeWeight π.1
              else 0))) =
          ∑ π : DQInternalNode P, st.nodeWeight π.1 := by
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_comm]
        have hq : ∀ q : Fin P.gridSize,
            (∑ π' : DQNode P,
              ((if π.extendJump q y = π' then
                  ((1 - (P.θ : ℝ)) / (P.lam : ℝ)) * γ q * st.nodeWeight π.1
                else 0) +
               (if π.extendOrd q = π' then
                  ((P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) * γ q * st.nodeWeight π.1
                else 0))) =
            γ q * st.nodeWeight π.1 := fun q => by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          have hfac : ((1 - (P.θ : ℝ)) / (P.lam : ℝ)) * γ q * st.nodeWeight π.1 +
              ((P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) * γ q * st.nodeWeight π.1 =
              ((1 - (P.θ : ℝ)) / (P.lam : ℝ) + (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) *
                (γ q * st.nodeWeight π.1) := by ring
          rw [hfac, hcSum, one_mul]
        simp_rw [hq, ← Finset.sum_mul, γ.sum_eq_one, one_mul]
      rw [h1]
      exact (sum_dqInternalNode_eq st hj hl).trans st.nodeWeight_sum
    nodeWeight_support := fun π' hpos => by
      classical
      unfold jumpNodeWeight at hpos
      have hex : ∃ π : DQInternalNode P, ∃ q : Fin P.gridSize,
          (π.extendJump q y = π' ∧ 0 < ((1 - (P.θ : ℝ)) / (P.lam : ℝ)) * γ q * st.nodeWeight π.1) ∨
          (π.extendOrd q = π' ∧ 0 < ((P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) * γ q * st.nodeWeight π.1) := by
        by_contra hno
        push Not at hno
        have hle0 : (∑ π : DQInternalNode P, ∑ q : Fin P.gridSize,
            ((if π.extendJump q y = π' then
                ((1 - (P.θ : ℝ)) / (P.lam : ℝ)) * γ q * st.nodeWeight π.1
              else 0) +
             (if π.extendOrd q = π' then
                ((P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) * γ q * st.nodeWeight π.1
              else 0))) ≤ 0 := by
          refine Finset.sum_nonpos fun π _ => Finset.sum_nonpos fun q _ => add_nonpos ?_ ?_
          · split_ifs with h1
            · exact (hno π q).1 h1
            · exact le_rfl
          · split_ifs with h2
            · exact (hno π q).2 h2
            · exact le_rfl
        linarith
      obtain ⟨π, q, ⟨heq, hmul⟩ | ⟨heq, hmul⟩⟩ := hex
      · have hwpos : 0 < st.nodeWeight π.1 := pos_of_mul_pos_right hmul (mul_nonneg hcJump_nn (γ.nonneg q))
        obtain ⟨hd, hjmp⟩ := st.nodeWeight_support π.1 hwpos
        rw [← heq, DQInternalNode.extendJump_depth, DQInternalNode.extendJump_jumps]
        exact ⟨congrArg Nat.succ hd, Nat.succ_le_succ hjmp⟩
      · have hwpos : 0 < st.nodeWeight π.1 := pos_of_mul_pos_right hmul (mul_nonneg hcOrd_nn (γ.nonneg q))
        obtain ⟨hd, hjmp⟩ := st.nodeWeight_support π.1 hwpos
        rw [← heq, DQInternalNode.extendOrd_depth, DQInternalNode.extendOrd_jumps]
        exact ⟨congrArg Nat.succ hd, hjmp.trans (Nat.le_succ l_real)⟩
    active_weight_nonneg := fun lbl hlbl => by
      have hmem := (List.mem_filter.mp hlbl).1
      rw [List.mem_flatMap] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      unfold jumpChildrenOf at hi
      rw [List.mem_append] at hi
      rcases hi with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨q, _, rfl⟩ := h1
        exact mul_nonneg (mul_nonneg (mul_nonneg hcJump_nn (γ.nonneg q))
            (st.active_weight_nonneg _ (List.get_mem _ i)))
          (mul_nonneg (kappa_pos W).le (colLoad_nonneg W (fun x => (gridInput sol _ q _).nonneg x) y.1))
      · rw [List.mem_flatMap] at h2
        obtain ⟨q, _, hq⟩ := h2
        rw [List.mem_map] at hq
        obtain ⟨v, _, rfl⟩ := hq
        exact mul_nonneg (mul_nonneg (mul_nonneg hcOrd_nn (γ.nonneg q))
            ((splitFrac sol _ q _).nonneg v))
          (st.active_weight_nonneg _ (List.get_mem _ i))
    active_g_nonneg := fun lbl hlbl => by
      have hmem := (List.mem_filter.mp hlbl).1
      rw [List.mem_flatMap] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      unfold jumpChildrenOf at hi
      rw [List.mem_append] at hi
      rcases hi with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨_, _, rfl⟩ := h1
        exact add_nonneg (st.active_g_nonneg _ (List.get_mem _ i))
          (mul_nonneg (Rat.cast_nonneg.mpr P.h_pos.le) (Nat.cast_nonneg _))
      · rw [List.mem_flatMap] at h2
        obtain ⟨_, _, hq⟩ := h2
        rw [List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        exact add_nonneg (st.active_g_nonneg _ (List.get_mem _ i))
          (mul_nonneg (Rat.cast_nonneg.mpr P.h_pos.le) (Nat.cast_nonneg _))
    active_g_le := fun lbl hlbl => by
      have hmem := (List.mem_filter.mp hlbl).1
      rw [List.mem_flatMap] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      unfold jumpChildrenOf at hi
      rw [List.mem_append] at hi
      rcases hi with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨_, _, rfl⟩ := h1
        have hg_old := st.active_g_le _ (List.get_mem _ i)
        dsimp only; push_cast; linarith
      · rw [List.mem_flatMap] at h2
        obtain ⟨_, _, hq⟩ := h2
        rw [List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        have hg_old := st.active_g_le _ (List.get_mem _ i)
        dsimp only; push_cast; linarith
    active_jumps_le := fun lbl hlbl => by
      have hmem := (List.mem_filter.mp hlbl).1
      rw [List.mem_flatMap] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      unfold jumpChildrenOf at hi
      rw [List.mem_append] at hi
      rcases hi with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨_, _, rfl⟩ := h1
        dsimp only
        rw [DQInternalNode.extendJump_jumps]
        exact Nat.succ_le_succ (st.active_jumps_le _ (List.get_mem _ i))
      · rw [List.mem_flatMap] at h2
        obtain ⟨_, _, hq⟩ := h2
        rw [List.mem_map] at hq
        obtain ⟨_, _, rfl⟩ := hq
        dsimp only
        rw [DQInternalNode.extendOrd_jumps]
        exact (st.active_jumps_le _ (List.get_mem _ i)).trans (Nat.le_succ l_real)
    active_not_exited := fun lbl hlbl => by
      have h := (List.mem_filter.mp hlbl).2
      simpa [isEx] using h
    mass_match := fun π' c' => by
      classical
      unfold labelWeightAt activeMass
      rw [list_sum_map_filter_eq_ite]
      have hpre := jump_preExit_mass_match st hj hl γ y π' c'
      unfold labelWeightAt at hpre
      by_cases hex : P.isExited b π'.depth c' = true
      · have hact0 : P.activeCoeff b π'.depth c' = 0 := by simp [DQParams.activeCoeff, hex]
        rw [hact0, Rat.cast_zero, zero_mul, mul_zero]
        have hzero : ∀ lbl ∈ preExit,
            (if !isEx lbl then if lbl.node = π' ∧ lbl.cost.1 = c'.1 then lbl.weight else 0 else 0) = 0 := by
          intro lbl _
          by_cases hmatch : lbl.node = π' ∧ lbl.cost.1 = c'.1
          · rcases hmatch with ⟨hnode, hcost⟩
            have hEx : isEx lbl = true := by
              dsimp only [isEx]
              rcases lbl with ⟨n, hd, c, w, g⟩
              dsimp only at hnode hcost ⊢
              subst hnode
              have hc : c = c' := Fin.ext hcost
              subst hc
              exact hex
            simp [hEx]
          · simp [hmatch]
        rw [list_sum_map_congr preExit _ (fun _ => 0) hzero]
        simp
      · have hexF : P.isExited b π'.depth c' = false := Bool.eq_false_iff.mpr hex
        have hact1 : P.activeCoeff b π'.depth c' = 1 := by simp [DQParams.activeCoeff, hexF]
        rw [hact1, Rat.cast_one, one_mul, ← hpre]
        refine list_sum_map_congr preExit _ _ fun lbl _ => ?_
        by_cases hmatch : lbl.node = π' ∧ lbl.cost.1 = c'.1
        · rcases hmatch with ⟨hnode, hcost⟩
          have hEx : isEx lbl = false := by
            dsimp only [isEx]
            rcases lbl with ⟨n, hd, c, w, g⟩
            dsimp only at hnode hcost ⊢
            subst hnode
            have hc : c = c' := Fin.ext hcost
            subst hc
            exact hexF
          simp [hEx, hnode, hcost]
        · simp [hmatch]
    exited_weight_nonneg := fun lbl hlbl => by
      rw [List.mem_append] at hlbl
      rcases hlbl with h1 | h2
      · exact st.exited_weight_nonneg lbl h1
      · rw [List.mem_map] at h2
        obtain ⟨a, ha, rfl⟩ := h2
        have hmem := (List.mem_filter.mp ha).1
        rw [List.mem_flatMap] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        unfold jumpChildrenOf at hi
        rw [List.mem_append] at hi
        rcases hi with h1' | h2'
        · rw [List.mem_map] at h1'
          obtain ⟨q, _, rfl⟩ := h1'
          exact mul_nonneg (mul_nonneg (mul_nonneg hcJump_nn (γ.nonneg q))
              (st.active_weight_nonneg _ (List.get_mem _ i)))
            (mul_nonneg (kappa_pos W).le (colLoad_nonneg W (fun x => (gridInput sol _ q _).nonneg x) y.1))
        · rw [List.mem_flatMap] at h2'
          obtain ⟨q, _, hq⟩ := h2'
          rw [List.mem_map] at hq
          obtain ⟨v, _, rfl⟩ := hq
          exact mul_nonneg (mul_nonneg (mul_nonneg hcOrd_nn (γ.nonneg q))
              ((splitFrac sol _ q _).nonneg v))
            (st.active_weight_nonneg _ (List.get_mem _ i))
    exited_g_nonneg := fun lbl hlbl => by
      rw [List.mem_append] at hlbl
      rcases hlbl with h1 | h2
      · exact st.exited_g_nonneg lbl h1
      · rw [List.mem_map] at h2
        obtain ⟨a, ha, rfl⟩ := h2
        have hmem := (List.mem_filter.mp ha).1
        rw [List.mem_flatMap] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        unfold jumpChildrenOf at hi
        rw [List.mem_append] at hi
        rcases hi with h1' | h2'
        · rw [List.mem_map] at h1'
          obtain ⟨_, _, rfl⟩ := h1'
          exact add_nonneg (st.active_g_nonneg _ (List.get_mem _ i))
            (mul_nonneg (Rat.cast_nonneg.mpr P.h_pos.le) (Nat.cast_nonneg _))
        · rw [List.mem_flatMap] at h2'
          obtain ⟨_, _, hq⟩ := h2'
          rw [List.mem_map] at hq
          obtain ⟨_, _, rfl⟩ := hq
          exact add_nonneg (st.active_g_nonneg _ (List.get_mem _ i))
            (mul_nonneg (Rat.cast_nonneg.mpr P.h_pos.le) (Nat.cast_nonneg _))
    exited_depth_le := fun lbl hlbl => by
      rw [List.mem_append] at hlbl
      rcases hlbl with h1 | h2
      · exact (st.exited_depth_le lbl h1).trans (Nat.le_succ j)
      · rw [List.mem_map] at h2
        obtain ⟨a, _, rfl⟩ := h2
        exact le_of_eq a.hdepth
    exited_isExited := fun lbl hlbl => by
      rw [List.mem_append] at hlbl
      rcases hlbl with h1 | h2
      · exact st.exited_isExited lbl h1
      · rw [List.mem_map] at h2
        obtain ⟨a, ha, rfl⟩ := h2
        exact (List.mem_filter.mp ha).2
    active_len_le := by
      have hfilt : (preExit.filter fun lbl => !isEx lbl).length ≤ preExit.length :=
        List.length_filter_le _ _
      have hpre_len : preExit.length ≤ st.active.length * (2 * P.gridSize * (P.maxLevelIdx + 1)) := by
        dsimp only [preExit]
        have hlen := list_length_flatMap_le (List.finRange st.active.length)
          (fun i => jumpChildrenOf sol γ y (st.active.get i) hj
            (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl))
          (2 * P.gridSize * (P.maxLevelIdx + 1))
          (fun i _ => by
            rw [jumpChildrenOf_length]
            have h1 : P.gridSize ≤ P.gridSize * (P.maxLevelIdx + 1) :=
              Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
            have h2 : 2 * P.gridSize * (P.maxLevelIdx + 1) =
                P.gridSize * (P.maxLevelIdx + 1) + P.gridSize * (P.maxLevelIdx + 1) := by ring
            omega)
        simpa [List.length_finRange] using hlen
      calc (preExit.filter fun lbl => !isEx lbl).length
          ≤ preExit.length := hfilt
        _ ≤ st.active.length * (2 * P.gridSize * (P.maxLevelIdx + 1)) := hpre_len
        _ ≤ (2 * P.gridSize * (P.maxLevelIdx + 1)) ^ j * (2 * P.gridSize * (P.maxLevelIdx + 1)) :=
            Nat.mul_le_mul_right _ st.active_len_le
        _ = (2 * P.gridSize * (P.maxLevelIdx + 1)) ^ (j + 1) := (pow_succ _ j).symm }

/-- Canonical causal jump step using `γ = dtChooseMix st hj hl` (`DT` §4). -/
noncomputable def dt_step_jump {sol : DQSolution P ℝ b} {j l_real : ℕ}
    (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J)
    (y : { y : Y // y ∈ ZCols W }) :
    DTState P sol (j + 1) (l_real + 1) :=
  dt_step_jump_with_mix st hj hl (dtChooseMix st hj hl) y

/-- **One-step jump energy inequality (`DT` (3) + `DT` §5)**, proved by calling
    `RateChecks.Endpoint.jump_factor` and `RateChecks.Endpoint.withdrawal_step` verbatim. -/
theorem dt_step_jump_energy_with_mix {sol : DQSolution P ℝ b} {j l_real : ℕ}
    (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J)
    (γ : Simplex (Fin P.gridSize)) (y : { y : Y // y ∈ ZCols W }) :
    (dt_step_jump_with_mix st hj hl γ y).totalEnergy ≤ kappa W * st.totalEnergy := by
  let preExit : List (DTLabel P (j + 1)) :=
    (List.finRange st.active.length).flatMap fun i =>
      jumpChildrenOf sol γ y (st.active.get i) hj
        (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)
  let isEx : DTLabel P (j + 1) → Bool := fun lbl => P.isExited b lbl.node.depth lbl.cost
  have hcJump_nn : 0 ≤ (1 - (P.θ : ℝ)) / (P.lam : ℝ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast P.θ_lt_one.le)) (Rat.cast_nonneg.mpr P.lam_pos.le)
  have hcOrd_nn : 0 ≤ (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ) :=
    div_nonneg (mul_nonneg (Rat.cast_nonneg.mpr P.θ_pos.le)
      (sub_nonneg.mpr (by exact_mod_cast P.hδ0_le))) (Rat.cast_nonneg.mpr P.lam_pos.le)
  -- Per-parent pre-exit energy bound `≤ κ * w_i * z_i^2`.
  have hpre_le : (preExit.map fun lbl => lbl.weight * (lbl.posGap) ^ 2).sum ≤
      kappa W * st.activeEnergy := by
    dsimp only [preExit]
    rw [list_sum_map_flatMap, list_sum_map_finRange]
    unfold DTState.activeEnergy
    rw [list_sum_map_eq_fin_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    let lbl := st.active.get i
    have hli : lbl.node.jumps < P.J := lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl
    have hw_nn : 0 ≤ lbl.weight := st.active_weight_nonneg _ (List.get_mem _ i)
    have hch_bound : ∀ ch ∈ jumpChildrenOf sol γ y lbl hj hli,
        ch.weight * (ch.posGap) ^ 2 ≤ ch.weight * (lbl.posGap) ^ 2 := by
      intro ch hch
      unfold jumpChildrenOf at hch
      rw [List.mem_append] at hch
      rcases hch with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨q, _, rfl⟩ := h1
        have hcw : 0 ≤ (1 - (P.θ : ℝ)) / (P.lam : ℝ) * γ q * lbl.weight *
            (kappa W * colLoad W (gridInput sol (lbl.toInternal hj hli) q lbl.cost) y.1) :=
          mul_nonneg (mul_nonneg (mul_nonneg hcJump_nn (γ.nonneg q)) hw_nn)
            (mul_nonneg (kappa_pos W).le (colLoad_nonneg W (fun x => (gridInput sol _ q _).nonneg x) y.1))
        apply mul_le_mul_of_nonneg_left _ hcw
        have hgap : (max ((P.costVal (⟨lbl.cost.1, jumpChildCostLt P lbl.cost⟩ : P.CostIdx (lbl.node.depth + 1)) : ℝ) -
              (lbl.g + (P.h : ℝ) * (P.C_int : ℝ))) 0) ≤ lbl.posGap := by
          have hc_eq : (P.costVal (⟨lbl.cost.1, jumpChildCostLt P lbl.cost⟩ : P.CostIdx (lbl.node.depth + 1)) : ℝ) =
              lbl.planCost := rfl
          rw [hc_eq]
          unfold DTLabel.posGap
          have hhC : 0 ≤ (P.h : ℝ) * (P.C_int : ℝ) :=
            mul_nonneg (Rat.cast_nonneg.mpr P.h_pos.le) (Nat.cast_nonneg _)
          exact max_le_max_right 0 (by linarith)
        exact pow_le_pow_left₀ (le_max_right _ _) hgap 2
      · rw [List.mem_flatMap] at h2
        obtain ⟨q, _, hq⟩ := h2
        rw [List.mem_map] at hq
        obtain ⟨v, _, rfl⟩ := hq
        have hcw : 0 ≤ (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ) * γ q *
            splitFrac sol (lbl.toInternal hj hli) q lbl.cost v * lbl.weight :=
          mul_nonneg (mul_nonneg (mul_nonneg hcOrd_nn (γ.nonneg q)) ((splitFrac sol _ q _).nonneg v)) hw_nn
        apply mul_le_mul_of_nonneg_left _ hcw
        have hgap : (max ((P.costVal (⟨lbl.cost.1 + v.1, ordChildCostLt P lbl.cost v⟩ :
              P.CostIdx (lbl.node.depth + 1)) : ℝ) -
              (lbl.g + (P.h : ℝ) * (P.C_int : ℝ))) 0) ≤ lbl.posGap := by
          have hc_eq := costVal_add_levelVal P lbl.cost v
            ⟨lbl.cost.1 + v.1, ordChildCostLt P lbl.cost v⟩ rfl
          rw [hc_eq]
          unfold DTLabel.posGap DTLabel.planCost
          have hvC := mul_le_mul_of_nonneg_left (P.levelVal_le_C_int v) (Rat.cast_nonneg.mpr P.h_pos.le)
          exact max_le_max_right 0 (by linarith)
        exact pow_le_pow_left₀ (le_max_right _ _) hgap 2
    have hsum1 := list_sum_map_le_sum_map (jumpChildrenOf sol γ y lbl hj hli) _ _ hch_bound
    rw [list_sum_map_mul_const, jumpChildrenOf_weight_sum] at hsum1
    have hcol_le : kappa W * colLoad W (dtMixInput sol γ lbl hj hli) y.1 ≤ kappa W := by
      have h1 := colLoad_le_one W (dtMixInput sol γ lbl hj hli) y.1
      have h2 := mul_le_mul_of_nonneg_left h1 (kappa_pos W).le
      linarith
    have hfac := RateChecks.Endpoint.jump_factor
      (l := (P.lam : ℝ)) (u := (P.θ : ℝ)) (r := (P.δ0 : ℝ)) (k := kappa W)
      (p := kappa W * colLoad W (dtMixInput sol γ lbl hj hli) y.1)
      (Rat.cast_pos.mpr P.lam_pos) (Rat.cast_nonneg.mpr P.θ_pos.le)
      (by exact_mod_cast P.θ_lt_one.le) (by exact_mod_cast P.hδ0_le)
      (one_le_kappa W) hcol_le P.lam_eq_real
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfac hw_nn) (sq_nonneg lbl.posGap)
    calc ((jumpChildrenOf sol γ y lbl hj hli).map fun ch => ch.weight * (ch.posGap) ^ 2).sum
        ≤ lbl.weight * ((1 - (P.θ : ℝ)) / (P.lam : ℝ) *
            (kappa W * colLoad W (dtMixInput sol γ lbl hj hli) y.1) +
            (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) * (lbl.posGap) ^ 2 := hsum1
      _ ≤ lbl.weight * kappa W * (lbl.posGap) ^ 2 := hmul
      _ = kappa W * (lbl.weight * (lbl.posGap) ^ 2) := by ring
  -- Apply `RateChecks.Endpoint.withdrawal_step` to carry `st.exitedEnergy` through.
  have hsplit := list_sum_map_filter_add_not preExit isEx fun lbl => lbl.weight * (lbl.posGap) ^ 2
  have hwith := RateChecks.Endpoint.withdrawal_step
    (v := st.exitedEnergy) (k := kappa W)
    (g := ((preExit.filter fun lbl => !isEx lbl).map fun lbl => lbl.weight * (lbl.posGap) ^ 2).sum)
    (w := ((preExit.filter isEx).map fun lbl => lbl.weight * (lbl.posGap) ^ 2).sum)
    (x := st.activeEnergy)
    st.exitedEnergy_nonneg (one_le_kappa W) (by linarith)
  unfold dt_step_jump_with_mix DTState.totalEnergy DTState.activeEnergy DTState.exitedEnergy at *
  simp only [List.map_append, List.sum_append, List.map_map]
  have hcomp : ((preExit.filter isEx).map (Function.comp
        (fun lbl : DTExitedLabel P => lbl.weight * (lbl.posGap) ^ 2) DTLabel.toExited)).sum =
      ((preExit.filter isEx).map fun lbl => lbl.weight * (lbl.posGap) ^ 2).sum := by
    refine list_sum_map_congr _ _ _ fun lbl _ => rfl
  dsimp only [preExit, isEx] at hwith hcomp ⊢
  rw [hcomp]
  exact hwith

theorem dt_step_jump_energy {sol : DQSolution P ℝ b} {j l_real : ℕ}
    (st : DTState P sol j l_real) (hj : j < P.H) (hl : l_real < P.J)
    (y : { y : Y // y ∈ ZCols W }) :
    (dt_step_jump st hj hl y).totalEnergy ≤ kappa W * st.totalEnergy :=
  dt_step_jump_energy_with_mix st hj hl (dtChooseMix st hj hl) y

end Steps

/-! ### 7. Pathwise Cumulative Exit-Loss & Terminal Mass Theorem (`dt_pathwise_bound`, `DT` (5)) -/

section Pathwise

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
  {W : DMC X Y} {e : ℚ}

/-- Realized outcome of one segment: either an ordinary block with empirical/projected output
    `Q ∈ optOutputDists W`, or a jump block triggered by its first non-core output `y ∈ ZCols W`. -/
inductive DTBlockOutcome (W : DMC X Y) where
  | ord (Q : Simplex Y) (hQ : Q ∈ optOutputDists W)
  | jump (y : { y : Y // y ∈ ZCols W })

/-- Predicate testing whether a block outcome is a jump. -/
def DTBlockOutcome.isJump : DTBlockOutcome W → Bool
  | .ord _ _ => false
  | .jump _ => true

/-- Total number of jump segments in a length-`t` block history `hist`. -/
def outcomeJumps {t : ℕ} (hist : Fin t → DTBlockOutcome W) : ℕ :=
  (Finset.univ.filter fun s : Fin t => (hist s).isJump).card

/-- Number of jump segments among the first `k` steps of `hist` (`s < k`). -/
def outcomeJumpsBefore {t : ℕ} (hist : Fin t → DTBlockOutcome W) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin t => s.1 < k ∧ (hist s).isJump).card

/-- Validity predicate for a stopped causal history of length `t`: `t ≤ H` and every strict prefix
    has `< J` jumps (hence every step runs at `j < H` and `l_real < J`, and total jumps `≤ J`). -/
def IsValidDTHistory (P : DQParams W e) {t : ℕ} (hist : Fin t → DTBlockOutcome W) : Prop :=
  t ≤ P.H ∧ ∀ k : ℕ, k < t → outcomeJumpsBefore hist k < P.J

lemma outcomeJumpsBefore_zero {t : ℕ} (hist : Fin t → DTBlockOutcome W) :
    outcomeJumpsBefore hist 0 = 0 := by
  unfold outcomeJumpsBefore
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _; simp

lemma outcomeJumpsBefore_self {t : ℕ} (hist : Fin t → DTBlockOutcome W) :
    outcomeJumpsBefore hist t = outcomeJumps hist := by
  unfold outcomeJumpsBefore outcomeJumps
  congr 1; ext s; simp

lemma outcomeJumpsBefore_succ {t : ℕ} (hist : Fin t → DTBlockOutcome W) (k : ℕ) (hk : k < t) :
    outcomeJumpsBefore hist (k + 1) =
      outcomeJumpsBefore hist k + if (hist ⟨k, hk⟩).isJump then 1 else 0 := by
  unfold outcomeJumpsBefore
  let S₁ := Finset.univ.filter fun s : Fin t => s.1 < k + 1 ∧ (hist s).isJump
  let S₀ := Finset.univ.filter fun s : Fin t => s.1 < k ∧ (hist s).isJump
  change S₁.card = S₀.card + if (hist ⟨k, hk⟩).isJump then 1 else 0
  by_cases hj : (hist ⟨k, hk⟩).isJump = true
  · have hEq : S₁ = insert ⟨k, hk⟩ S₀ := by
      ext s
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hjs⟩
        by_cases hsk : s.1 = k
        · left; exact Fin.ext hsk
        · right; exact ⟨by omega, hjs⟩
      · rintro (rfl | ⟨hlt, hjs⟩)
        · exact ⟨Nat.lt_succ_self k, hj⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hjs⟩
    have hnotmem : (⟨k, hk⟩ : Fin t) ∉ S₀ := by
      simp [S₀]
    rw [hEq, Finset.card_insert_of_notMem hnotmem, hj]
    simp
  · have hjF : (hist ⟨k, hk⟩).isJump = false := Bool.eq_false_iff.mpr hj
    have hEq : S₁ = S₀ := by
      ext s
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hjs⟩
        refine ⟨?_, hjs⟩
        by_contra hge
        have hval : s.1 = k := by omega
        have hsk : s = ⟨k, hk⟩ := Fin.ext hval
        rw [hsk, hjF] at hjs
        simp at hjs
      · rintro ⟨hlt, hjs⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hjs⟩
    rw [hEq, hjF]
    simp

lemma outcomeJumps_le_J {P : DQParams W e} {t : ℕ} {hist : Fin t → DTBlockOutcome W}
    (hvalid : IsValidDTHistory P hist) : outcomeJumps hist ≤ P.J := by
  cases t with
  | zero =>
    have h0 : outcomeJumps hist = 0 := by
      unfold outcomeJumps
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _; exact Fin.elim0 s
    omega
  | succ k =>
    have hlt := hvalid.2 k (Nat.lt_succ_self k)
    have hstep := outcomeJumpsBefore_succ hist k (Nat.lt_succ_self k)
    rw [outcomeJumpsBefore_self] at hstep
    split_ifs at hstep <;> omega

/-- Single causal step dispatched on a realized block outcome `out : DTBlockOutcome W`. -/
noncomputable def dtStepOutcome {P : DQParams W e} {b : ℚ} {sol : DQSolution P ℝ b}
    {j l : ℕ} (st : DTState P sol j l) (hj : j < P.H) (hl : l < P.J)
    (out : DTBlockOutcome W) :
    DTState P sol (j + 1) (l + if out.isJump then 1 else 0) :=
  match out with
  | .ord Q hQ => dt_step_ord st hj hl Q hQ
  | .jump y => dt_step_jump st hj hl y

private lemma dtStepOutcome_energy {P : DQParams W e} {b : ℚ} {sol : DQSolution P ℝ b}
    {j l : ℕ} (st : DTState P sol j l) (hj : j < P.H) (hl : l < P.J)
    (out : DTBlockOutcome W) :
    (out.isJump = false ∧ (dtStepOutcome st hj hl out).totalEnergy ≤ st.totalEnergy + dtStepDelta P) ∨
    (out.isJump = true ∧ (dtStepOutcome st hj hl out).totalEnergy ≤ kappa W * st.totalEnergy) := by
  cases out with
  | ord Q hQ => exact Or.inl ⟨rfl, dt_step_ord_energy st hj hl Q hQ⟩
  | jump y => exact Or.inr ⟨rfl, dt_step_jump_energy st hj hl y⟩

/-- Causal prefix execution of `DT` through the first `k ≤ t` steps of `hist`. -/
noncomputable def dtRunPrefix {P : DQParams W e} {b : ℚ} (sol : DQSolution P ℝ b)
    {t : ℕ} (hist : Fin t → DTBlockOutcome W) (hvalid : IsValidDTHistory P hist) :
    (k : ℕ) → (hk : k ≤ t) → DTState P sol k (outcomeJumpsBefore hist k)
  | 0, _ => (outcomeJumpsBefore_zero hist).symm ▸ DTState.init P sol
  | k + 1, hk =>
      (outcomeJumpsBefore_succ hist k hk).symm ▸
        dtStepOutcome (dtRunPrefix sol hist hvalid k (Nat.le_of_succ_le hk))
          (lt_of_lt_of_le hk hvalid.1) (hvalid.2 k hk) (hist ⟨k, hk⟩)

/-- Full causal online execution of `DT` along a valid history `hist : Fin t → DTBlockOutcome W`. -/
noncomputable def dtRun {P : DQParams W e} {b : ℚ} (sol : DQSolution P ℝ b)
    {t : ℕ} (hist : Fin t → DTBlockOutcome W) (hvalid : IsValidDTHistory P hist) :
    DTState P sol t (outcomeJumps hist) :=
  outcomeJumpsBefore_self hist ▸ dtRunPrefix sol hist hvalid t le_rfl

private lemma totalEnergy_cast {P : DQParams W e} {b : ℚ} {sol : DQSolution P ℝ b}
    {k l₁ l₂ : ℕ} (h : l₁ = l₂) (st : DTState P sol k l₁) :
    (h ▸ st : DTState P sol k l₂).totalEnergy = st.totalEnergy := by
  subst h; rfl

/-- **Pathwise energy bound (`DT` (5))**, proved by calling `RateChecks.Endpoint.energy_trace`
    verbatim. -/
theorem dt_pathwise_energy {P : DQParams W e} {b : ℚ} (sol : DQSolution P ℝ b)
    {t : ℕ} (hist : Fin t → DTBlockOutcome W) (hvalid : IsValidDTHistory P hist) :
    (dtRun sol hist hvalid).totalEnergy ≤
      (kappa W) ^ (outcomeJumps hist) * (t : ℝ) * dtStepDelta P ∧
    (dtRun sol hist hvalid).totalEnergy ≤ (P.u : ℝ) * (e : ℝ) ^ 2 := by
  let F : ℕ → ℝ := fun k =>
    if hk : k ≤ t then (dtRunPrefix sol hist hvalid k hk).totalEnergy else 0
  let L : ℕ → ℕ := fun k => outcomeJumpsBefore hist k
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    simp only [Nat.zero_le, ↓reduceDIte, dtRunPrefix]
    rw [totalEnergy_cast]
    exact DTState.init_totalEnergy P sol
  have hstep : ∀ k < t,
      (L (k + 1) = L k ∧ F (k + 1) ≤ F k + dtStepDelta P) ∨
      (L (k + 1) = L k + 1 ∧ F (k + 1) ≤ kappa W * F k) := by
    intro k hk
    have hk_le : k ≤ t := le_of_lt hk
    have hk1_le : k + 1 ≤ t := hk
    have hj_lt : k < P.H := lt_of_lt_of_le hk hvalid.1
    have hl_lt : outcomeJumpsBefore hist k < P.J := hvalid.2 k hk
    have hjump_eq := outcomeJumpsBefore_succ hist k hk
    dsimp only [F, L]
    simp only [hk_le, hk1_le, ↓reduceDIte, dtRunPrefix]
    rw [totalEnergy_cast]
    rcases dtStepOutcome_energy (dtRunPrefix sol hist hvalid k hk_le) hj_lt hl_lt (hist ⟨k, hk⟩) with
      ⟨hfalse, hen⟩ | ⟨htrue, hen⟩
    · left
      exact ⟨by rw [hjump_eq, hfalse]; simp, hen⟩
    · right
      exact ⟨by rw [hjump_eq, htrue]; simp, hen⟩
  have htrace := RateChecks.Endpoint.energy_trace F L t (one_le_kappa W) (dtStepDelta_nonneg P) hF0 hstep
  have hFt : F t = (dtRun sol hist hvalid).totalEnergy := by
    dsimp only [F, dtRun]
    simp only [le_rfl, ↓reduceDIte]
    rw [totalEnergy_cast]
  have hLt : L t = outcomeJumps hist := outcomeJumpsBefore_self hist
  rw [hFt, hLt] at htrace
  refine ⟨htrace, ?_⟩
  have hJ_le : outcomeJumps hist ≤ P.J := outcomeJumps_le_J hvalid
  have hκ_pow : (kappa W) ^ (outcomeJumps hist) ≤ (kappa W) ^ P.J :=
    pow_le_pow_right₀ (one_le_kappa W) hJ_le
  have ht_le : (t : ℝ) ≤ (P.H : ℝ) := Nat.cast_le.mpr hvalid.1
  have hH_pos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hstep1 : (kappa W) ^ (outcomeJumps hist) * (t : ℝ) * dtStepDelta P ≤
      (kappa W) ^ P.J * (P.H : ℝ) * dtStepDelta P := by
    have h1 : (kappa W) ^ (outcomeJumps hist) * (t : ℝ) ≤ (kappa W) ^ P.J * (P.H : ℝ) :=
      mul_le_mul hκ_pow ht_le (Nat.cast_nonneg t) (pow_nonneg (kappa_pos W).le P.J)
    exact mul_le_mul_of_nonneg_right h1 (dtStepDelta_nonneg P)
  have hstep2 : (kappa W) ^ P.J * (P.H : ℝ) * dtStepDelta P ≤
      (kappa W) ^ P.J * (P.S_int : ℝ) *
        (10 * (P.C_int : ℝ) * (P.ν : ℝ) + (P.C_int : ℝ) ^ 2 * (1 / (P.H : ℝ))) := by
    unfold dtStepDelta
    have hh : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
    rw [hh]
    have hEq : (P.H : ℝ) *
        (8 * (P.C_int : ℝ) * (P.S_int : ℝ) * (1 / (P.H : ℝ)) * (P.ν : ℝ) +
          (P.C_int : ℝ) ^ 2 * (P.S_int : ℝ) * (1 / (P.H : ℝ)) ^ 2) =
        (P.S_int : ℝ) * (8 * (P.C_int : ℝ) * (P.ν : ℝ) + (P.C_int : ℝ) ^ 2 * (1 / (P.H : ℝ))) := by
      field_simp [hH_pos.ne']
    rw [mul_assoc, hEq, ← mul_assoc]
    have hCν_nn : 0 ≤ (P.C_int : ℝ) * (P.ν : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr P.hν_pos.le)
    have hfac_nn : 0 ≤ (kappa W) ^ P.J * (P.S_int : ℝ) :=
      mul_nonneg (pow_nonneg (kappa_pos W).le P.J) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith) hfac_nn
  have hDQ2 : (kappa W) ^ P.J * (P.S_int : ℝ) *
      (10 * (P.C_int : ℝ) * (P.ν : ℝ) + (P.C_int : ℝ) ^ 2 * (1 / (P.H : ℝ))) ≤
      (P.u : ℝ) * (e : ℝ) ^ 2 := by
    have h := Rat.cast_le (K := ℝ).mpr P.hDQ2_b
    simpa [kappa] using h
  exact htrace.trans (hstep1.trans (hstep2.trans hDQ2))

/-- **Master Theorem (`dt_pathwise_bound`, `DT` (5))**:
    Along ANY valid causal history `hist : Fin t → DTBlockOutcome W` (`t ≤ P.H`, strict prefixes
    `< P.J` jumps), letting `st := dtRun sol hist hvalid` and `l := outcomeJumps hist`:
    1. **Active cost-deficit & energy bound**: every active label has `0 ≤ weight`,
       `0 ≤ g ≤ C_int`, `posGap ≤ C_int`, `node.jumps ≤ l`, `weight * posGap² ≤ u * e²`,
       and `st.totalEnergy ≤ u * e²`.
    2. **Bad-exit mass bound (`DT` (5))**: total weight of all exited batches with overestimate
       `c - g > e` (and even `c - g ≥ e`) is `≤ u`.
    3. **Normal-exit cost bound**: every exited batch with `c - g ≤ e` satisfies
       `b - e ≤ g + (1 - depth * h) * B_-`.
    4. **Remaining non-exited terminal mass bounds** (for `RestoreCodeDU.lean`):
       - always `st.activeWeight ≤ S_int`,
       - at horizon (`t = P.H ∧ l < P.J`): `st.activeWeight ≤ a_+` and
         `duScale P t l * st.activeWeight ≤ (1 - ω) * (1 + 2 u) * λ^l * a_+`,
       - upon hitting jump cap (`l = P.J`): `2 * λ^J * st.activeWeight ≤ a_0 / 4`,
       - at either terminal condition (`t = P.H ∨ l = P.J`):
         `duScale P t l * st.activeWeight ≤ (1 + 2 u) * a_+`.
    5. **Uniform finite label-count cap**: `st.active.length ≤ (2 * gridSize * (maxLevelIdx + 1)) ^ t`. -/
theorem dt_pathwise_bound {P : DQParams W e} {b : ℚ} (sol : DQSolution P ℝ b)
    {t : ℕ} (hist : Fin t → DTBlockOutcome W) (hvalid : IsValidDTHistory P hist) :
    let st := dtRun sol hist hvalid
    let l := outcomeJumps hist
    -- (1) Active deficit, invariant, and total energy
    (st.totalEnergy ≤ (P.u : ℝ) * (e : ℝ) ^ 2) ∧
    (∀ lbl ∈ st.active,
      0 ≤ lbl.weight ∧ 0 ≤ lbl.g ∧ lbl.g ≤ (P.C_int : ℝ) ∧
      lbl.posGap ≤ (P.C_int : ℝ) ∧ lbl.node.jumps ≤ l ∧
      lbl.weight * (lbl.posGap) ^ 2 ≤ (P.u : ℝ) * (e : ℝ) ^ 2) ∧
    -- (2) Cumulative bad-exit mass bound (`DT` (5))
    (st.badExitWeight ≤ (P.u : ℝ) ∧ st.badExitWeightLe ≤ (P.u : ℝ)) ∧
    -- (3) Normal-exit cost bound (`DU` §3)
    (∀ lbl ∈ st.exited, lbl.planCost - lbl.g ≤ (e : ℝ) →
      (b : ℝ) - (e : ℝ) ≤ lbl.g + (1 - (lbl.node.depth : ℝ) * (P.h : ℝ)) * (P.B_minus : ℝ)) ∧
    -- (4) Remaining non-exited mass bounds (`DU` §5)
    (st.activeWeight ≤ (P.S_int : ℝ)) ∧
    (t = P.H → l < P.J →
      st.activeWeight ≤ (P.a_plus : ℝ) ∧
      duScale P t l * st.activeWeight ≤
        (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) ^ l * (P.a_plus : ℝ)) ∧
    (l = P.J → 2 * (P.lam : ℝ) ^ P.J * st.activeWeight ≤ (P.a0 : ℝ) / 4) ∧
    ((t = P.H ∨ l = P.J) → duScale P t l * st.activeWeight ≤ (1 + 2 * (P.u : ℝ)) * (P.a_plus : ℝ)) ∧
    -- (5) Uniform finite label-count bound
    (st.active.length ≤ (2 * P.gridSize * (P.maxLevelIdx + 1)) ^ t) := by
  classical
  dsimp only
  let st := dtRun sol hist hvalid
  let l := outcomeJumps hist
  have henergy : st.totalEnergy ≤ (P.u : ℝ) * (e : ℝ) ^ 2 :=
    (dt_pathwise_energy sol hist hvalid).2
  have hbadLe : st.badExitWeightLe ≤ (P.u : ℝ) := by
    let badList : List (DTExitedLabel P) :=
      st.exited.filter fun lbl => decide ((e : ℝ) ≤ lbl.planCost - lbl.g)
    have hbad_eq : st.badExitWeightLe = ∑ i : Fin badList.length, (badList.get i).weight := by
      unfold DTState.badExitWeightLe
      rw [← list_sum_map_eq_fin_sum]
      dsimp only [badList]
      rw [list_sum_map_filter_eq_ite]
      refine list_sum_map_congr st.exited _ _ fun lbl _ => by simp
    have hsum_sq_le : ∑ i : Fin badList.length, (badList.get i).weight * ((badList.get i).posGap) ^ 2 ≤
        (P.u : ℝ) * (e : ℝ) ^ 2 := by
      rw [← list_sum_map_eq_fin_sum badList (fun lbl => lbl.weight * (lbl.posGap) ^ 2)]
      dsimp only [badList]
      rw [list_sum_map_filter_eq_ite]
      have hle_ex : (st.exited.map fun lbl =>
            if decide ((e : ℝ) ≤ lbl.planCost - lbl.g) then lbl.weight * (lbl.posGap) ^ 2 else 0).sum ≤
          st.exitedEnergy := by
        unfold DTState.exitedEnergy
        refine list_sum_map_le_sum_map st.exited _ _ fun lbl hlbl => ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (st.exited_weight_nonneg lbl hlbl) (sq_nonneg _)
      have hex_le_tot : st.exitedEnergy ≤ st.totalEnergy := by
        unfold DTState.totalEnergy
        linarith [st.activeEnergy_nonneg]
      exact hle_ex.trans (hex_le_tot.trans henergy)
    rw [hbad_eq]
    exact RateChecks.Endpoint.exit_mass
      (f := fun i : Fin badList.length => (badList.get i).weight)
      (X := fun i : Fin badList.length => (badList.get i).posGap)
      (fun i => st.exited_weight_nonneg _ (List.mem_filter.mp (List.get_mem badList i)).1)
      (Rat.cast_pos.mpr P.he_pos)
      (fun i => by
        have hge : (e : ℝ) ≤ (badList.get i).planCost - (badList.get i).g :=
          of_decide_eq_true (List.mem_filter.mp (List.get_mem badList i)).2
        exact hge.trans (le_max_left _ _))
      hsum_sq_le
  refine ⟨henergy, ?_, ⟨st.badExitWeight_le_badExitWeightLe.trans hbadLe, hbadLe⟩,
    ?_, st.activeWeight_le_S, ?_, ?_, ?_, st.active_len_le⟩
  · intro lbl hlbl
    have hw_nn := st.active_weight_nonneg lbl hlbl
    have hg_nn := st.active_g_nonneg lbl hlbl
    have hg_le_mul := st.active_g_le lbl hlbl
    have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
    have hth : (t : ℝ) * (P.h : ℝ) ≤ 1 := by
      have hh : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
      rw [hh, mul_one_div, div_le_one hHpos]
      exact Nat.cast_le.mpr st.hj_le
    have hg_le_C : lbl.g ≤ (P.C_int : ℝ) := by
      have h1 : (t : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) ≤ 1 * (P.C_int : ℝ) :=
        mul_le_mul_of_nonneg_right hth (Nat.cast_nonneg _)
      linarith
    have hterm_le : lbl.weight * (lbl.posGap) ^ 2 ≤ st.activeEnergy :=
      list_mem_sum_le st.active (fun a => a.weight * (a.posGap) ^ 2)
        (fun a ha => mul_nonneg (st.active_weight_nonneg a ha) (sq_nonneg _)) hlbl
    have hact_le_tot : st.activeEnergy ≤ st.totalEnergy := by
      unfold DTState.totalEnergy
      linarith [st.exitedEnergy_nonneg]
    exact ⟨hw_nn, hg_nn, hg_le_C, lbl.posGap_le_C_int st.hj_le hg_nn,
      st.active_jumps_le lbl hlbl, hterm_le.trans (hact_le_tot.trans henergy)⟩
  · intro lbl hlbl hnorm
    have hex := st.exited_isExited lbl hlbl
    unfold DQParams.isExited at hex
    have hleQ : b ≤ P.costVal lbl.cost + (1 - (lbl.node.depth : ℚ) * P.h) * P.B_minus :=
      of_decide_eq_true hex
    have hleR : (b : ℝ) ≤ lbl.planCost + (1 - (lbl.node.depth : ℝ) * (P.h : ℝ)) * (P.B_minus : ℝ) := by
      have hcast := Rat.cast_le (K := ℝ).mpr hleQ
      simpa [DTExitedLabel.planCost] using hcast
    linarith
  · intro ht hl_lt
    have haw := st.activeWeight_le_a_plus ht hl_lt
    refine ⟨haw, ?_⟩
    have hsc := duScale_le_one_add_two_u_mul_lam P st.hj_le l
    have hsc_nn : 0 ≤ (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) ^ l := by
      have h1 : 0 ≤ 1 - (P.ω : ℝ) := sub_nonneg.mpr P.ω_lt_one.le
      have h2 : 0 ≤ 1 + 2 * (P.u : ℝ) := by linarith [Rat.cast_nonneg (K := ℝ).mpr P.hu_pos.le]
      have h3 : 0 ≤ (P.lam : ℝ) ^ l := pow_nonneg (Rat.cast_nonneg.mpr P.lam_pos.le) l
      positivity
    calc duScale P t l * st.activeWeight
        ≤ ((1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) ^ l) * st.activeWeight :=
          mul_le_mul_of_nonneg_right hsc st.activeWeight_nonneg
      _ ≤ ((1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) ^ l) * (P.a_plus : ℝ) :=
          mul_le_mul_of_nonneg_left haw hsc_nn
  · intro hl_eq
    exact st.jumpCap_scaled_activeWeight_le hl_eq
  · intro hterm
    by_cases hl_eq : l = P.J
    · have h1 := duScale_le_two_mul_lam P st.hj_le l
      have h2 : duScale P t l * st.activeWeight ≤ 2 * (P.lam : ℝ) ^ P.J * st.activeWeight := by
        rw [← hl_eq]
        exact mul_le_mul_of_nonneg_right h1 st.activeWeight_nonneg
      have h3 := st.jumpCap_scaled_activeWeight_le hl_eq
      have ha0_le_ap : (P.a0 : ℝ) ≤ (P.a_plus : ℝ) := P.ha0_le.trans P.ha_plus_ge
      have ha0_pos : (0 : ℝ) < (P.a0 : ℝ) := Rat.cast_pos.mpr P.ha0_pos
      have hu_nn : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
      have hap_nn : (0 : ℝ) ≤ (P.a_plus : ℝ) := Rat.cast_nonneg.mpr P.a_plus_pos.le
      nlinarith
    · have ht_eq : t = P.H := hterm.resolve_right hl_eq
      have hl_lt : l < P.J := lt_of_le_of_ne (outcomeJumps_le_J hvalid) hl_eq
      have haw := st.activeWeight_le_a_plus ht_eq hl_lt
      have hsc := duScale_le_one_add_two_u P st.hj_le l
      have h12u_nn : 0 ≤ 1 + 2 * (P.u : ℝ) := by linarith [Rat.cast_nonneg (K := ℝ).mpr P.hu_pos.le]
      calc duScale P t l * st.activeWeight
          ≤ (1 + 2 * (P.u : ℝ)) * st.activeWeight :=
            mul_le_mul_of_nonneg_right hsc st.activeWeight_nonneg
        _ ≤ (1 + 2 * (P.u : ℝ)) * (P.a_plus : ℝ) :=
            mul_le_mul_of_nonneg_left haw h12u_nn

end Pathwise

end FeedbackDMC.TrackD
