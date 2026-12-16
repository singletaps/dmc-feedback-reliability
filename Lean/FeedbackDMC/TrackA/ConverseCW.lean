module

public import FeedbackDMC.TrackA.RecordGame
public import RateChecks.BlockDual

/-!
# Converse for Strictly Positive Finite DMCs via the Finite-Dimensional Record Game (CW)

Formalizes **CW** (`任意反馈码给出的博弈下界.md`): for every strictly positive finite DMC `W`,
rate `R ≥ 0`, capacity `K ≥ 1`, accuracy `η ∈ (0, 1/16]`, and uniform step count
`D ≥ 64 * C^2 * η^(-6) * ln(2 K D)` where `C = C_const_CW W R`:
`∀ᶠ n in atTop, V_KD W K D hK R hR ≤ U_n W n (M n) + 100 * C^2 * η`,
together with the filter corollary `converse_CW_eventually` matching `RateChecks.Records.record_formula`.
-/

@[expose] public section

namespace FeedbackDMC.TrackA

open Finset BigOperators Filter Topology

/-! ### 1. Constants, Parameter Inequalities, and Analytic Helpers -/

/-- Explicit constant `C = 2 + L + R + |X| + |Y|` used in CW. -/
noncomputable def C_const_CW {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R : ℝ) : ℝ :=
  2 + W.L + R + (Fintype.card X : ℝ) + (Fintype.card Y : ℝ)

lemma four_le_C_const_CW {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 ≤ R) : 4 ≤ C_const_CW W R := by
  unfold C_const_CW
  have hL : 0 ≤ W.L := W.L_nonneg
  have hX : (1 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hY : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  linarith

lemma L_le_C_const_CW {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 ≤ R) : W.L ≤ C_const_CW W R := by
  unfold C_const_CW
  have hX : (1 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hY : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  linarith

lemma L_add_log_card_le_C_const_CW {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 ≤ R) :
    W.L + Real.log (Fintype.card Y : ℝ) ≤ C_const_CW W R := by
  unfold C_const_CW
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (Fintype.card Y : ℝ) ≤ (Fintype.card Y : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hYpos
  have hX : (1 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  linarith

lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp_le : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hp : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hp.le
    rw [inv_mul_cancel₀ hp.ne'] at hmul
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp] at hlog

lemma half_le_log_two_mul_KD {K D : ℕ} (hK : 1 ≤ K) (hD : 1 ≤ D) :
    (1 : ℝ) / 2 ≤ Real.log (2 * (K : ℝ) * (D : ℝ)) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have h2le : (2 : ℝ) ≤ 2 * (K : ℝ) * (D : ℝ) := by nlinarith
  exact half_le_log_two.trans (Real.log_le_log (by norm_num) h2le)

lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h1
  have hpos : 0 < 1 - x := by linarith
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right h1 hexp.le
    rwa [inv_mul_cancel₀ hexp.ne'] at h
  have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  nlinarith

/-- Second-order Taylor upper bound for the CU §4 smooth barrier `psi η`:
    `psi η (x + δ) - psi η x - q_deriv η x * δ ≤ ((1 / η)^2 / (2 * η^2)) * δ^2`. -/
lemma psi_sub_tangent_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (x δ : ℝ) :
    psi η (x + δ) - psi η x - q_deriv η x * δ ≤ ((1 / η) ^ 2 / (2 * η ^ 2)) * δ ^ 2 := by
  let M : ℝ := (1 / η) ^ 2 / η ^ 2
  have hM_nn : 0 ≤ M := by positivity
  let g : ℝ → ℝ := fun t => psi η (x + t) - psi η x - q_deriv η x * t - (M / 2) * t ^ 2
  have hg_d : ∀ t : ℝ, HasDerivAt g (q_deriv η (x + t) - q_deriv η x - M * t) t := by
    intro t
    have h1 : HasDerivAt (fun s => psi η (x + s)) (q_deriv η (x + t)) t := by
      have ha : HasDerivAt (fun s => x + s) 1 t := by simpa using (hasDerivAt_id t).const_add x
      have hc := (psi_hasDerivAt hη0 hη1 (x + t)).comp t ha
      convert hc using 1
      · funext s; rfl
      · ring
    have h2 : HasDerivAt (fun s => q_deriv η x * s) (q_deriv η x) t := by
      simpa using (hasDerivAt_id t).const_mul (q_deriv η x)
    have h3 : HasDerivAt (fun s => (M / 2) * s ^ 2) (M * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (M / 2)
      convert hp using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    exact ((h1.sub_const (psi η x)).fun_sub h2).fun_sub h3
  have hg0 : g 0 = 0 := by dsimp [g]; rw [add_zero]; ring
  have hle0 : g δ ≤ 0 := by
    rcases le_total 0 δ with hδ | hδ
    · have hanti : AntitoneOn g (Set.Icc 0 δ) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 δ)
        · exact (continuous_iff_continuousAt.mpr (fun t => (hg_d t).continuousAt)).continuousOn
        · exact fun t _ => (hg_d t).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht0 : 0 ≤ t := (interior_subset ht).1
          rw [(hg_d t).deriv]
          have hlip := q_deriv_lipschitz hη0 hη1 (x + t) x
          have hsub : |(x + t) - x| = t := by rw [add_sub_cancel_left, abs_of_nonneg ht0]
          rw [hsub] at hlip
          linarith [(abs_le.mp hlip).2]
      have h := hanti (Set.left_mem_Icc.mpr hδ) (Set.right_mem_Icc.mpr hδ) hδ
      linarith
    · have hmono : MonotoneOn g (Set.Icc δ 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc δ 0)
        · exact (continuous_iff_continuousAt.mpr (fun t => (hg_d t).continuousAt)).continuousOn
        · exact fun t _ => (hg_d t).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht0 : t ≤ 0 := (interior_subset ht).2
          rw [(hg_d t).deriv]
          have hlip := q_deriv_lipschitz hη0 hη1 (x + t) x
          have hsub : |(x + t) - x| = -t := by rw [add_sub_cancel_left, abs_of_nonpos ht0]
          rw [hsub] at hlip
          linarith [(abs_le.mp hlip).1]
      have h := hmono (Set.left_mem_Icc.mpr hδ) (Set.right_mem_Icc.mpr hδ) hδ
      linarith
  dsimp [g, M] at hle0
  have hEq : ((1 / η) ^ 2 / η ^ 2 / 2) * δ ^ 2 = ((1 / η) ^ 2 / (2 * η ^ 2)) * δ ^ 2 := by ring
  linarith

/-- Repeated application of `multiLogSumExp_pure_at_one`: on any finite set `S` of coordinates
    with price `ExtPrice.finite 1`, we can replace `pis j` by pure rows without increasing
    `multiLogSumExp`. -/
lemma multiLogSumExp_pure_on_finset {X Y ι : Type*}
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype ι] [DecidableEq ι]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (lam : Simplex ι)
    (q : ι → ExtPrice) (S : Finset ι) (hqS : ∀ j ∈ S, q j = ExtPrice.finite 1)
    (pis : ι → Simplex X) :
    ∃ (pis' : ι → Simplex X),
      multiLogSumExp W lam q pis' ≤ multiLogSumExp W lam q pis ∧
      (∀ j ∉ S, pis' j = pis j) ∧
      (∀ j ∈ S, ∃ a : X, pis' j = Simplex.pure a) := by
  classical
  revert hqS pis
  refine Finset.induction_on S ?_ ?_
  · intro _ pis
    exact ⟨pis, le_rfl, fun _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  · intro j₀ S' hj₀ ih hqS pis
    have hqS' : ∀ j ∈ S', q j = ExtPrice.finite 1 :=
      fun j hj => hqS j (Finset.mem_insert_of_mem hj)
    have hqj0 : q j₀ = ExtPrice.finite 1 := hqS j₀ (Finset.mem_insert_self j₀ S')
    obtain ⟨a₀, ha₀⟩ := multiLogSumExp_pure_at_one W hpos lam q pis hqj0
    let pis1 := Function.update pis j₀ (Simplex.pure a₀)
    obtain ⟨pis', hle', hout', hin'⟩ := ih hqS' pis1
    refine ⟨pis', hle'.trans ha₀, ?_, ?_⟩
    · intro j hj
      have hjne : j ≠ j₀ := fun h => hj (h ▸ Finset.mem_insert_self j₀ S')
      have hjnot : j ∉ S' := fun h => hj (Finset.mem_insert_of_mem h)
      rw [hout' j hjnot]
      exact Function.update_of_ne hjne _ _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjS'
      · refine ⟨a₀, ?_⟩
        rw [hout' j hj₀]
        exact Function.update_self j _ _
      · exact hin' j hjS'

/-- Near-optimal `pis` for `H_star` with pure rows on every coordinate in `S` where `q = 1`. -/
lemma H_star_near_opt_pure {X Y ι : Type*}
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype ι] [DecidableEq ι]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (lam : Simplex ι)
    {q : ι → ExtPrice} (_hq : ∀ j, (q j).Valid)
    (S : Finset ι) (hqS : ∀ j ∈ S, q j = ExtPrice.finite 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (pis : ι → Simplex X),
      multiLogSumExp W lam q pis ≤ H_star W lam q + ε ∧
      (∀ j ∈ S, ∃ a : X, pis j = Simplex.pure a) := by
  have : Nonempty (ι → Simplex X) := ⟨fun _ => Simplex.uniform⟩
  have hlt : H_star W lam q < H_star W lam q + ε := by linarith
  obtain ⟨_, ⟨pis0, rfl⟩, hpis0⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  obtain ⟨pis, hle, _, hpure⟩ := multiLogSumExp_pure_on_finset W hpos lam q S hqS pis0
  exact ⟨pis, hle.trans hpis0.le, hpure⟩

/-- Parameter bundle inequalities derived from `hD` in CW. -/
lemma cw_param_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {R : ℝ} (hR : 0 ≤ R)
    {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hD : 64 * (C_const_CW W R) ^ 2 * η ^ (-6 : ℤ) * Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ)) :
    let C := C_const_CW W R
    let h := (1 : ℝ) / (D : ℝ)
    let τ := η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))
    0 < τ ∧
    τ ≤ η ∧
    h ≤ η / (4 * C ^ 2) * τ ∧
    W.L * h < η ^ 2 / 8 ∧
    τ * Real.log (K : ℝ) / η ≤ η ^ 4 / 16 ∧
    τ * (K : ℝ) * Real.exp (-(2 * η / τ)) ≤ η * h ∧
    ((1 / η) ^ 2 / η ^ 2) * W.L ^ 2 * h ^ 2 ≤ η * h ∧
    W.L ^ 2 * h ^ 2 / τ ≤ C ^ 2 * η * h := by
  dsimp only
  set C := C_const_CW W R
  set h := (1 : ℝ) / (D : ℝ)
  set lg := Real.log (2 * (K : ℝ) * (D : ℝ))
  set τ := η ^ 5 / (16 * lg)
  have hC4 : 4 ≤ C := four_le_C_const_CW W hR
  have hCpos : 0 < C := by linarith
  have hLleC : W.L ≤ C := L_le_C_const_CW W hR
  have hLnn : 0 ≤ W.L := W.L_nonneg
  have hlg_half : (1 : ℝ) / 2 ≤ lg := half_le_log_two_mul_KD hK hD1
  have hlg_pos : 0 < lg := by linarith
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := one_div_pos.mpr hDpos
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hη6_eq : η ^ (-6 : ℤ) = (η ^ 6)⁻¹ := by
    rw [zpow_neg]; rfl
  have hD' : 64 * C ^ 2 * lg ≤ (D : ℝ) * η ^ 6 := by
    rw [hη6_eq] at hD
    have hmul := mul_le_mul_of_nonneg_right hD (show 0 ≤ η ^ 6 by positivity)
    have hcancel : 64 * C ^ 2 * (η ^ 6)⁻¹ * lg * η ^ 6 = 64 * C ^ 2 * lg := by
      field_simp [hη0.ne']
    linarith
  have hh_le : h ≤ η ^ 6 / (64 * C ^ 2 * lg) := by
    dsimp [h]
    rw [div_le_div_iff₀ hDpos (by positivity)]
    linarith
  have hτ_le_η : τ ≤ η := by
    dsimp [τ]
    rw [div_le_iff₀ (by positivity)]
    have hη4 : η ^ 4 ≤ 1 := by
      have : η ≤ 1 := by linarith
      exact pow_le_one₀ hη0.le this
    have h8 : 8 ≤ 16 * lg := by linarith
    have h5 : η ^ 5 = η * η ^ 4 := by ring
    nlinarith
  have hh_div_τ : h ≤ η / (4 * C ^ 2) * τ := by
    have hEq : η / (4 * C ^ 2) * τ = η ^ 6 / (64 * C ^ 2 * lg) := by
      dsimp [τ]; field_simp [hCpos.ne', hlg_pos.ne']; ring
    rw [hEq]; exact hh_le
  have hLh : W.L * h < η ^ 2 / 8 := by
    have h1 : W.L * h ≤ C * (η ^ 6 / (64 * C ^ 2 * lg)) :=
      mul_le_mul hLleC hh_le hh_pos.le hCpos.le
    have h2 : C * (η ^ 6 / (64 * C ^ 2 * lg)) = η ^ 6 / (64 * C * lg) := by
      field_simp [hCpos.ne', hlg_pos.ne']
    have hden : 128 ≤ 64 * C * lg := by nlinarith
    have h3 : η ^ 6 / (64 * C * lg) ≤ η ^ 6 / 128 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    have hη2_le : η ^ 2 ≤ 1 / 16 := by nlinarith
    have hη4 : η ^ 4 ≤ 1 / 16 := by
      have : η ^ 4 = (η ^ 2) ^ 2 := by ring
      nlinarith
    have h4 : η ^ 6 / 128 < η ^ 2 / 8 := by
      have hpos2 : 0 < η ^ 2 := sq_pos_of_pos hη0
      have h6 : η ^ 6 = η ^ 2 * η ^ 4 := by ring
      nlinarith
    linarith
  have hspan : τ * Real.log (K : ℝ) / η ≤ η ^ 4 / 16 := by
    have hK_le : (K : ℝ) ≤ 2 * (K : ℝ) * (D : ℝ) := by
      have hD1R : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
      nlinarith
    have hlogK : Real.log (K : ℝ) ≤ lg := Real.log_le_log hKpos hK_le
    have hEq : τ * lg / η = η ^ 4 / 16 := by
      dsimp [τ]; field_simp [hη0.ne', hlg_pos.ne']
    rw [← hEq]
    apply div_le_div_of_nonneg_right _ hη0.le
    exact mul_le_mul_of_nonneg_left hlogK hτ_pos.le
  have hreorg : τ * (K : ℝ) * Real.exp (-(2 * η / τ)) ≤ η * h := by
    have hratio : lg ≤ 2 * η / τ := by
      have hEq : 2 * η / τ = 32 * lg / η ^ 4 := by
        dsimp [τ]; field_simp [hη0.ne', hlg_pos.ne']; ring
      rw [hEq, le_div_iff₀ (by positivity)]
      have hη4 : η ^ 4 ≤ 1 := pow_le_one₀ hη0.le (by linarith)
      nlinarith
    have hexp_le : Real.exp (-(2 * η / τ)) ≤ 1 / (2 * (K : ℝ) * (D : ℝ)) := by
      calc Real.exp (-(2 * η / τ))
          ≤ Real.exp (-lg) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (2 * (K : ℝ) * (D : ℝ)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    calc τ * (K : ℝ) * Real.exp (-(2 * η / τ))
        ≤ τ * (K : ℝ) * (1 / (2 * (K : ℝ) * (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (τ / 2) * h := by dsimp [h]; field_simp [hKpos.ne', hDpos.ne']
      _ ≤ η * h := mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
  have hquad_psi : ((1 / η) ^ 2 / η ^ 2) * W.L ^ 2 * h ^ 2 ≤ η * h := by
    have hL2 : W.L ^ 2 ≤ C ^ 2 := sq_le_sq' (by linarith) hLleC
    have h1 : ((1 / η) ^ 2 / η ^ 2) * W.L ^ 2 * h ^ 2 ≤
        ((1 / η) ^ 2 / η ^ 2) * C ^ 2 * (η ^ 6 / (64 * C ^ 2 * lg)) * h := by
      have hsq : h ^ 2 = h * h := sq h
      rw [hsq]
      have ha : W.L ^ 2 * h ≤ C ^ 2 * (η ^ 6 / (64 * C ^ 2 * lg)) :=
        mul_le_mul hL2 hh_le hh_pos.le (sq_nonneg C)
      have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ (1 / η) ^ 2 / η ^ 2 by positivity)
      have hc := mul_le_mul_of_nonneg_right hb hh_pos.le
      linarith
    have h2 : ((1 / η) ^ 2 / η ^ 2) * C ^ 2 * (η ^ 6 / (64 * C ^ 2 * lg)) = η ^ 2 / (64 * lg) := by
      field_simp [hη0.ne', hCpos.ne', hlg_pos.ne']
    rw [h2] at h1
    have h3 : η ^ 2 / (64 * lg) ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      have hηle1 : η ≤ 1 := by linarith
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 hh_pos.le)
  have hlse : W.L ^ 2 * h ^ 2 / τ ≤ C ^ 2 * η * h := by
    have hL2 : W.L ^ 2 ≤ C ^ 2 := sq_le_sq' (by linarith) hLleC
    rw [div_le_iff₀ hτ_pos]
    have h1 : W.L ^ 2 * h ^ 2 ≤ C ^ 2 * (h * (η / (4 * C ^ 2) * τ)) := by
      have hsq : h ^ 2 = h * h := sq h
      rw [hsq]
      exact mul_le_mul hL2 (mul_le_mul_of_nonneg_left hh_div_τ hh_pos.le) (by positivity) (sq_nonneg C)
    have h2 : C ^ 2 * (h * (η / (4 * C ^ 2) * τ)) = (1 / 4) * η * h * τ := by
      field_simp [hCpos.ne']
    have hC2_ge1 : (1 : ℝ) ≤ C ^ 2 := by nlinarith
    have hpos_prod : 0 ≤ η * h * τ := by positivity
    have hstep : (1 / 4) * (η * h * τ) ≤ C ^ 2 * (η * h * τ) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos_prod
    have hring1 : (1 / 4) * η * h * τ = (1 / 4) * (η * h * τ) := by ring
    have hring2 : C ^ 2 * η * h * τ = C ^ 2 * (η * h * τ) := by ring
    linarith
  exact ⟨hτ_pos, hτ_le_η, hh_div_τ, hLh, hspan, hreorg, hquad_psi, hlse⟩

/-! ### 2. Descending Order Statistics and Top-`k` Averages on `Fin M → ℝ` -/

/-- Every finite real vector `Y : Fin M → ℝ` admits a permutation sorting it in nonincreasing order. -/
lemma exists_antitone_perm : ∀ {M : ℕ} (Y : Fin M → ℝ), ∃ π : Fin M ≃ Fin M, Antitone (Y ∘ π)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | M + 1, Y => by
    obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (M + 1))) Y Finset.univ_nonempty
    let s0 : Equiv.Perm (Fin (M + 1)) := Equiv.swap 0 m₀
    let Y' : Fin M → ℝ := fun i => Y (s0 i.succ)
    obtain ⟨π', hπ'⟩ := exists_antitone_perm Y'
    let lift : Fin (M + 1) ≃ Fin (M + 1) :=
      { toFun := Fin.cases 0 (fun i => (π' i).succ)
        invFun := Fin.cases 0 (fun i => (π'.symm i).succ)
        left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
        right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
    refine ⟨lift.trans s0, ?_⟩
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp only [Function.comp_apply, Equiv.trans_apply, lift, Equiv.coe_fn_mk, Fin.cases_zero,
        s0, Equiv.swap_apply_left]
      exact hm₀ _ (Finset.mem_univ _)
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
      · have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
        simpa [Function.comp_apply, Equiv.trans_apply, lift, Y'] using hπ' hij'

/-- Chosen descending-sort permutation for `Y : Fin M → ℝ`. -/
noncomputable def rankPerm {M : ℕ} (Y : Fin M → ℝ) : Fin M ≃ Fin M :=
  Classical.choose (exists_antitone_perm Y)

lemma rankPerm_antitone {M : ℕ} (Y : Fin M → ℝ) : Antitone (Y ∘ rankPerm Y) :=
  Classical.choose_spec (exists_antitone_perm Y)

/-- 1-indexed `k`-th largest entry `Y_{(k)}` (`1 ≤ k ≤ M`). -/
noncomputable def rankVal {M : ℕ} (Y : Fin M → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) : ℝ :=
  Y (rankPerm Y ⟨k - 1, by omega⟩)

/-- Set of top `k` indices of `Y` (cardinality `k` when `k ≤ M`). -/
noncomputable def topSet {M : ℕ} (Y : Fin M → ℝ) (k : ℕ) : Finset (Fin M) :=
  (Finset.univ.filter (fun i : Fin M => i.1 < k)).image (rankPerm Y)

/-- Average of the top `T` entries of `Y`: `T⁻¹ ∑_{i ∈ topSet Y T} Y i`. -/
noncomputable def topAvg {M : ℕ} (Y : Fin M → ℝ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ i ∈ topSet Y T, Y i

lemma topSet_card {M : ℕ} (Y : Fin M → ℝ) {k : ℕ} (hkM : k ≤ M) :
    (topSet Y k).card = k := by
  unfold topSet
  rw [Finset.card_image_of_injective _ (rankPerm Y).injective]
  have hbij : (Finset.univ.filter (fun i : Fin M => i.1 < k)).card = (Finset.range k).card := by
    apply Finset.card_bij (fun i _ => i.1)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      exact ⟨⟨j, lt_of_lt_of_le hjk hkM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
  rw [hbij, Finset.card_range]

lemma rankVal_antitone {M : ℕ} (Y : Fin M → ℝ) {k₁ k₂ : ℕ}
    (hk1 : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2M : k₂ ≤ M) :
    rankVal Y k₂ (hk1.trans hk12) hk2M ≤ rankVal Y k₁ hk1 (hk12.trans hk2M) := by
  unfold rankVal
  exact rankPerm_antitone Y (show (⟨k₁ - 1, by omega⟩ : Fin M) ≤ ⟨k₂ - 1, by omega⟩ by
    change k₁ - 1 ≤ k₂ - 1; omega)

lemma rankVal_le_of_mem_topSet {M : ℕ} (Y : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {m : Fin M} (hm : m ∈ topSet Y k) :
    rankVal Y k hk1 hkM ≤ Y m := by
  unfold topSet at hm
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
  have htk : t.1 < k := (Finset.mem_filter.mp ht).2
  unfold rankVal
  exact rankPerm_antitone Y (show t ≤ ⟨k - 1, by omega⟩ by change t.1 ≤ k - 1; omega)

lemma le_rankVal_of_notMem_topSet {M : ℕ} (Y : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {m : Fin M} (hm : m ∉ topSet Y k) :
    Y m ≤ rankVal Y k hk1 hkM := by
  let t : Fin M := (rankPerm Y).symm m
  have ht_ge : k ≤ t.1 := by
    by_contra hlt
    push Not at hlt
    apply hm
    unfold topSet
    refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩, ?_⟩
    exact (rankPerm Y).apply_symm_apply m
  have hEq : Y m = Y (rankPerm Y t) := by dsimp [t]; rw [(rankPerm Y).apply_symm_apply m]
  rw [hEq]
  unfold rankVal
  exact rankPerm_antitone Y (show (⟨k - 1, by omega⟩ : Fin M) ≤ t by change k - 1 ≤ t.1; omega)

/-- Order-statistic lower bound: if at least `k` coordinates of `Y` are `≥ v`, then `Y_{(k)} ≥ v`. -/
lemma le_rankVal_of_card_le {M : ℕ} (Y : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {S : Finset (Fin M)} (hcard : k ≤ S.card) {v : ℝ} (hS : ∀ m ∈ S, v ≤ Y m) :
    v ≤ rankVal Y k hk1 hkM := by
  by_contra hlt
  push Not at hlt
  have hsub : S.image (rankPerm Y).symm ⊆ Finset.univ.filter (fun t : Fin M => t.1 < k - 1) := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    push Not at hge
    have hle : Y (rankPerm Y ((rankPerm Y).symm m)) ≤ rankVal Y k hk1 hkM :=
      rankPerm_antitone Y (show (⟨k - 1, by omega⟩ : Fin M) ≤ (rankPerm Y).symm m by
        change k - 1 ≤ ((rankPerm Y).symm m).1; omega)
    rw [(rankPerm Y).apply_symm_apply m] at hle
    linarith [hS m hm]
  have hc1 : (S.image (rankPerm Y).symm).card = S.card :=
    Finset.card_image_of_injective _ (rankPerm Y).symm.injective
  have hc2 : (Finset.univ.filter (fun t : Fin M => t.1 < k - 1)).card = k - 1 := by
    have hbij : (Finset.univ.filter (fun t : Fin M => t.1 < k - 1)).card = (Finset.range (k - 1)).card := by
      apply Finset.card_bij (fun t _ => t.1)
      · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro j hj
        have hjk : j < k - 1 := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcle := Finset.card_le_card hsub
  omega

/-- Top-`T` sum maximizes the sum over all subsets of cardinality `T`. -/
lemma sum_le_sum_topSet {M : ℕ} (Y : Fin M → ℝ) {T : ℕ} (hT1 : 1 ≤ T) (hTM : T ≤ M)
    {S : Finset (Fin M)} (hcard : S.card = T) :
    ∑ m ∈ S, Y m ≤ ∑ m ∈ topSet Y T, Y m := by
  classical
  let A := topSet Y T
  have hAcard : A.card = T := topSet_card Y hTM
  have hSsplit : ∑ m ∈ S, Y m = (∑ m ∈ S ∩ A, Y m) + ∑ m ∈ S \ A, Y m := by
    rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
  have hAsplit : ∑ m ∈ A, Y m = (∑ m ∈ S ∩ A, Y m) + ∑ m ∈ A \ S, Y m := by
    rw [Finset.inter_comm S A, add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter A S),
      Finset.sdiff_union_inter]
  have hcard_eq : (S \ A).card = (A \ S).card := by
    have h1 : (S \ A).card + (S ∩ A).card = S.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
    have h2 : (A \ S).card + (A ∩ S).card = A.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter A S), Finset.sdiff_union_inter]
    rw [Finset.inter_comm A S] at h2
    omega
  have hlo : ∑ m ∈ S \ A, Y m ≤ ((S \ A).card : ℝ) * rankVal Y T hT1 hTM := by
    calc ∑ m ∈ S \ A, Y m
        ≤ ∑ _m ∈ S \ A, rankVal Y T hT1 hTM := Finset.sum_le_sum (fun m hm =>
          le_rankVal_of_notMem_topSet Y hT1 hTM (Finset.mem_sdiff.mp hm).2)
      _ = ((S \ A).card : ℝ) * rankVal Y T hT1 hTM := by simp
  have hhi : ((A \ S).card : ℝ) * rankVal Y T hT1 hTM ≤ ∑ m ∈ A \ S, Y m := by
    calc ((A \ S).card : ℝ) * rankVal Y T hT1 hTM
        = ∑ _m ∈ A \ S, rankVal Y T hT1 hTM := by simp
      _ ≤ ∑ m ∈ A \ S, Y m := Finset.sum_le_sum (fun m hm =>
          rankVal_le_of_mem_topSet Y hT1 hTM (Finset.mem_sdiff.mp hm).1)
  rw [hSsplit, hAsplit, hcard_eq] at *
  linarith

lemma topAvg_add_ge {M : ℕ} (Y ζ : Fin M → ℝ) {T : ℕ} (hT1 : 1 ≤ T) (hTM : T ≤ M) :
    topAvg Y T + (1 / (T : ℝ)) * (∑ m ∈ topSet Y T, ζ m) ≤ topAvg (fun m => Y m + ζ m) T := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold topAvg
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_topSet (fun m => Y m + ζ m) hT1 hTM (topSet_card Y hTM)

lemma topAvg_ge_rankVal {M : ℕ} (Y : Fin M → ℝ) {T : ℕ} (hT1 : 1 ≤ T) (hTM : T ≤ M) :
    rankVal Y T hT1 hTM ≤ topAvg Y T := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold topAvg
  calc rankVal Y T hT1 hTM
      = (1 / (T : ℝ)) * ((topSet Y T).card * rankVal Y T hT1 hTM) := by
        rw [topSet_card Y hTM]; field_simp [hTpos.ne']
    _ = (1 / (T : ℝ)) * ∑ _m ∈ topSet Y T, rankVal Y T hT1 hTM := by simp
    _ ≤ (1 / (T : ℝ)) * ∑ m ∈ topSet Y T, Y m :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m hm => rankVal_le_of_mem_topSet Y hT1 hTM hm))
          (by positivity)

/-- `g_unnorm n M Y` equals `∑_{t ≠ 0} exp(n * Y (rankPerm Y t))`. -/
lemma g_unnorm_eq_sum_erase_zero {n M : ℕ} (hM : 0 < M) (Y : Fin M → ℝ) :
    g_unnorm n M Y =
      ∑ t ∈ Finset.univ.erase (⟨0, hM⟩ : Fin M), Real.exp ((n : ℝ) * Y (rankPerm Y t)) := by
  classical
  simp only [g_unnorm, hM, ↓reduceDIte]
  have hsum_perm : ∑ i : Fin M, Real.exp ((n : ℝ) * Y i) =
      ∑ t : Fin M, Real.exp ((n : ℝ) * Y (rankPerm Y t)) :=
    (Equiv.sum_comp (rankPerm Y) (fun i => Real.exp ((n : ℝ) * Y i))).symm
  have hsup_eq : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
      (fun i : Fin M => Real.exp ((n : ℝ) * Y i)) =
      Real.exp ((n : ℝ) * Y (rankPerm Y ⟨0, hM⟩)) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      have h := rankPerm_antitone Y (show (⟨0, hM⟩ : Fin M) ≤ (rankPerm Y).symm i from Nat.zero_le _)
      simpa using h
    · exact Finset.le_sup' (fun i : Fin M => Real.exp ((n : ℝ) * Y i)) (Finset.mem_univ _)
  rw [hsum_perm, hsup_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hM⟩ : Fin M))]
  ring

/-- Any non-argmax coordinate `j ≠ rankPerm Y 0` satisfies `Y j ≤ g_n n M Y`. -/
lemma val_le_g_n_of_ne_argmax {n M : ℕ} (hn : 0 < n) (hM : 2 ≤ M) (Y : Fin M → ℝ)
    {j : Fin M} (hj : j ≠ rankPerm Y ⟨0, by omega⟩) :
    Y j ≤ g_n n M Y := by
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMpos : 0 < M := by omega
  let t : Fin M := (rankPerm Y).symm j
  have ht_ne : t ≠ ⟨0, hMpos⟩ := by
    intro h
    apply hj
    have := congrArg (rankPerm Y) h
    simpa [t] using this
  have hmem : t ∈ Finset.univ.erase (⟨0, hMpos⟩ : Fin M) :=
    Finset.mem_erase.mpr ⟨ht_ne, Finset.mem_univ t⟩
  have hterm : Real.exp ((n : ℝ) * Y j) ≤ g_unnorm n M Y := by
    rw [g_unnorm_eq_sum_erase_zero hMpos Y]
    have hEq : Real.exp ((n : ℝ) * Y j) = Real.exp ((n : ℝ) * Y (rankPerm Y t)) := by
      dsimp [t]; rw [(rankPerm Y).apply_symm_apply j]
    rw [hEq]
    exact Finset.single_le_sum (f := fun u : Fin M => Real.exp ((n : ℝ) * Y (rankPerm Y u)))
      (fun _ _ => (Real.exp_pos _).le) hmem
  have hlog := Real.log_le_log (Real.exp_pos _) hterm
  rw [Real.log_exp] at hlog
  unfold g_n
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 / (n : ℝ) by positivity)
  have hcancel : 1 / (n : ℝ) * ((n : ℝ) * Y j) = Y j := by field_simp [hnR.ne']
  linarith

/-- CW §1 terminal rank inequality: for `2 ≤ k ≤ M`, `Y_{(k)} + ln k / n ≤ g_n(Y) + ln 2 / n`. -/
lemma rankVal_add_log_le_g_n {n M : ℕ} (hn : 0 < n) (hM : 2 ≤ M) (Y : Fin M → ℝ)
    {k : ℕ} (hk2 : 2 ≤ k) (hkM : k ≤ M) :
    rankVal Y k (by omega) hkM + Real.log (k : ℝ) / (n : ℝ) ≤
      g_n n M Y + Real.log 2 / (n : ℝ) := by
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMpos : 0 < M := by omega
  let S : Finset (Fin M) := Finset.univ.filter (fun t : Fin M => 1 ≤ t.1 ∧ t.1 < k)
  have hSsub : S ⊆ Finset.univ.erase (⟨0, hMpos⟩ : Fin M) := by
    intro t ht
    have h1 := (Finset.mem_filter.mp ht).2.1
    refine Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ t⟩
  have hScard : S.card = k - 1 := by
    have hbij : S.card = (Finset.range (k - 1)).card := by
      apply Finset.card_bij (fun t _ => t.1 - 1)
      · intro t ht
        have h := (Finset.mem_filter.mp ht).2
        exact Finset.mem_range.mpr (by omega)
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 := (Finset.mem_filter.mp ht₁).2.1
        have h2 := (Finset.mem_filter.mp ht₂).2.1
        exact Fin.ext (by omega)
      · intro j hj
        have hjk : j < k - 1 := Finset.mem_range.mp hj
        refine ⟨⟨j + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
        · change 1 ≤ j + 1; omega
        · change j + 1 < k; omega
    rw [hbij, Finset.card_range]
  have hge : ((k : ℝ) / 2) * Real.exp ((n : ℝ) * rankVal Y k (by omega) hkM) ≤ g_unnorm n M Y := by
    rw [g_unnorm_eq_sum_erase_zero hMpos Y]
    have hkm1 : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      have hk1 : (1 : ℕ) ≤ k := by omega
      rw [Nat.cast_sub hk1]
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
      push_cast; linarith
    calc ((k : ℝ) / 2) * Real.exp ((n : ℝ) * rankVal Y k (by omega) hkM)
        ≤ (S.card : ℝ) * Real.exp ((n : ℝ) * rankVal Y k (by omega) hkM) := by
          rw [hScard]; exact mul_le_mul_of_nonneg_right hkm1 (Real.exp_pos _).le
      _ = ∑ _t ∈ S, Real.exp ((n : ℝ) * rankVal Y k (by omega) hkM) := by simp
      _ ≤ ∑ t ∈ S, Real.exp ((n : ℝ) * Y (rankPerm Y t)) := by
          apply Finset.sum_le_sum; intro t ht
          have htk : t.1 < k := (Finset.mem_filter.mp ht).2.2
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ hnR.le
          unfold rankVal
          exact rankPerm_antitone Y (show t ≤ ⟨k - 1, by omega⟩ by change t.1 ≤ k - 1; omega)
      _ ≤ ∑ t ∈ Finset.univ.erase (⟨0, hMpos⟩ : Fin M), Real.exp ((n : ℝ) * Y (rankPerm Y t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => (Real.exp_pos _).le)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_log (by positivity) hge
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div hkpos.ne' two_ne_zero,
    Real.log_exp] at hlog
  unfold g_n
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 / (n : ℝ) by positivity)
  have hEq : 1 / (n : ℝ) * (Real.log (k : ℝ) - Real.log 2 + (n : ℝ) * rankVal Y k (by omega) hkM) =
      rankVal Y k (by omega) hkM + Real.log (k : ℝ) / (n : ℝ) - Real.log 2 / (n : ℝ) := by
    field_simp [hnR.ne']; ring
  linarith

/-- CW §1 terminal average bound on `[-L, 0]^M`: `topAvg Y T ≤ g_n(Y) + L / T`. -/
lemma topAvg_le_g_n {n M T : ℕ} (hn : 0 < n) (hM : 2 ≤ M) (hT1 : 1 ≤ T) (hTM : T ≤ M)
    {L : ℝ} (_hL : 0 ≤ L) (Y : Fin M → ℝ) (hY : ∀ m, -L ≤ Y m ∧ Y m ≤ 0) :
    topAvg Y T ≤ g_n n M Y + L / (T : ℝ) := by
  classical
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : 0 < M := by omega
  let m0 : Fin M := rankPerm Y ⟨0, hMpos⟩
  have hm0_mem : m0 ∈ topSet Y T := by
    unfold topSet
    refine Finset.mem_image.mpr ⟨⟨0, hMpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    change 0 < T; omega
  have hY2_le : rankVal Y 2 (by norm_num) hM ≤ g_n n M Y := by
    have hne : rankPerm Y ⟨1, hM⟩ ≠ m0 := fun h => by
      have := (rankPerm Y).injective h
      have := congrArg Fin.val this; dsimp at this; omega
    exact val_le_g_n_of_ne_argmax hn hM Y hne
  have hother : ∀ m ∈ (topSet Y T).erase m0, Y m ≤ rankVal Y 2 (by norm_num) hM := by
    intro m hm
    have hne : m ≠ m0 := (Finset.mem_erase.mp hm).1
    let t : Fin M := (rankPerm Y).symm m
    have ht_ne : t ≠ ⟨0, hMpos⟩ := fun h => by
      apply hne; have := congrArg (rankPerm Y) h; simpa [t, m0] using this
    have ht1 : 1 ≤ t.1 := by
      have h0 : t.1 ≠ 0 := fun h => ht_ne (Fin.ext h)
      omega
    have hEq : Y m = Y (rankPerm Y t) := by dsimp [t]; rw [(rankPerm Y).apply_symm_apply m]
    rw [hEq]; unfold rankVal
    exact rankPerm_antitone Y (show (⟨1, hM⟩ : Fin M) ≤ t by change 1 ≤ t.1; omega)
  have hsum_le : ∑ m ∈ topSet Y T, Y m ≤ (T : ℝ) * rankVal Y 2 (by norm_num) hM + L := by
    rw [← Finset.add_sum_erase _ _ hm0_mem]
    have hcard_er : ((topSet Y T).erase m0).card = T - 1 := by
      rw [Finset.card_erase_of_mem hm0_mem, topSet_card Y hTM]
    have h1 : Y m0 ≤ rankVal Y 2 (by norm_num) hM + L := by
      unfold rankVal
      linarith [(hY m0).2, (hY (rankPerm Y ⟨1, hM⟩)).1]
    have h2 : ∑ m ∈ (topSet Y T).erase m0, Y m ≤
        ((T - 1 : ℕ) : ℝ) * rankVal Y 2 (by norm_num) hM := by
      calc ∑ m ∈ (topSet Y T).erase m0, Y m
          ≤ ∑ _m ∈ (topSet Y T).erase m0, rankVal Y 2 (by norm_num) hM :=
            Finset.sum_le_sum hother
        _ = ((T - 1 : ℕ) : ℝ) * rankVal Y 2 (by norm_num) hM := by simp [hcard_er]
    rw [Nat.cast_sub hT1] at h2
    push_cast at h2
    linarith
  unfold topAvg
  calc (1 / (T : ℝ)) * ∑ m ∈ topSet Y T, Y m
      ≤ (1 / (T : ℝ)) * ((T : ℝ) * rankVal Y 2 (by norm_num) hM + L) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = rankVal Y 2 (by norm_num) hM + L / (T : ℝ) := by field_simp [hTpos.ne']
    _ ≤ g_n n M Y + L / (T : ℝ) := by linarith

/-- CW §2 top-`2K` lower bound on `[-L, 0]^M`: `topAvg Y T - (2K) * L / T ≤ Y_{(2K)}`. -/
lemma rankVal_ge_topAvg_sub {M T r : ℕ} (hr1 : 1 ≤ r) (hrT : r ≤ T) (hTM : T ≤ M)
    {L : ℝ} (Y : Fin M → ℝ) (hY : ∀ m, -L ≤ Y m ∧ Y m ≤ 0) :
    topAvg Y T - (r : ℝ) * L / (T : ℝ) ≤ rankVal Y r hr1 (hrT.trans hTM) := by
  classical
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : topSet Y r ⊆ topSet Y T := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    have htr : t.1 < r := (Finset.mem_filter.mp ht).2
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, lt_of_lt_of_le htr hrT⟩, rfl⟩
  have hsum : ∑ m ∈ topSet Y T, Y m =
      (∑ m ∈ topSet Y r, Y m) + ∑ m ∈ topSet Y T \ topSet Y r, Y m :=
    (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  have h1 : ∑ m ∈ topSet Y r, Y m ≤ (r : ℝ) * (rankVal Y r hr1 (hrT.trans hTM) + L) := by
    calc ∑ m ∈ topSet Y r, Y m
        ≤ ∑ _m ∈ topSet Y r, (rankVal Y r hr1 (hrT.trans hTM) + L) := by
          apply Finset.sum_le_sum; intro m _
          unfold rankVal
          linarith [(hY m).2, (hY (rankPerm Y ⟨r - 1, by omega⟩)).1]
      _ = (r : ℝ) * (rankVal Y r hr1 (hrT.trans hTM) + L) := by
          rw [Finset.sum_const, topSet_card Y (hrT.trans hTM), nsmul_eq_mul]
  have hcard_sdiff : (topSet Y T \ topSet Y r).card = T - r := by
    rw [Finset.card_sdiff_of_subset hsub, topSet_card Y hTM, topSet_card Y (hrT.trans hTM)]
  have h2 : ∑ m ∈ topSet Y T \ topSet Y r, Y m ≤ ((T - r : ℕ) : ℝ) * rankVal Y r hr1 (hrT.trans hTM) := by
    calc ∑ m ∈ topSet Y T \ topSet Y r, Y m
        ≤ ∑ _m ∈ topSet Y T \ topSet Y r, rankVal Y r hr1 (hrT.trans hTM) :=
          Finset.sum_le_sum (fun m hm =>
            le_rankVal_of_notMem_topSet Y hr1 (hrT.trans hTM) (Finset.mem_sdiff.mp hm).2)
      _ = ((T - r : ℕ) : ℝ) * rankVal Y r hr1 (hrT.trans hTM) := by simp [hcard_sdiff]
  have htot : ∑ m ∈ topSet Y T, Y m ≤ (T : ℝ) * rankVal Y r hr1 (hrT.trans hTM) + (r : ℝ) * L := by
    rw [Nat.cast_sub hrT] at h2
    linarith
  unfold topAvg
  have hmul := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (T : ℝ) by positivity)
  have hEq : 1 / (T : ℝ) * ((T : ℝ) * rankVal Y r hr1 (hrT.trans hTM) + (r : ℝ) * L) =
      rankVal Y r hr1 (hrT.trans hTM) + (r : ℝ) * L / (T : ℝ) := by
    field_simp [hTpos.ne']
  linarith

/-! ### 3. CW Comparison Functional `Psi_CW` (CW §1) -/

/-- Reference type for a cloud group in CW §1. -/
inductive CloudRef (M : ℕ) where
  | rank (k : Fin M) : CloudRef M
  | avg : CloudRef M
  deriving DecidableEq

/-- Reference type for an atom in CW §1. -/
inductive AtomRef (M : ℕ) where
  | rank (k : Fin M) : AtomRef M
  | direct (j : Fin M) : AtomRef M
  deriving DecidableEq

instance instFiniteCloudRef (M : ℕ) : Finite (CloudRef M) :=
  Finite.of_equiv (Option (Fin M))
    { toFun := fun o => match o with | some k => .rank k | none => .avg
      invFun := fun r => match r with | .rank k => some k | .avg => none
      left_inv := fun o => by cases o <;> rfl
      right_inv := fun r => by cases r <;> rfl }

instance instFiniteAtomRef (M : ℕ) : Finite (AtomRef M) :=
  Finite.of_equiv (Fin M ⊕ Fin M)
    { toFun := fun s => match s with | .inl k => .rank k | .inr j => .direct j
      invFun := fun r => match r with | .rank k => .inl k | .direct j => .inr j
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun r => by cases r <;> rfl }

/-- Valid CW §1 assignment of clouds (into `≤ K` groups) and atoms (into rank/direct refs). -/
structure CWAssign (K n M : ℕ) (η : ℝ) (st : GameState K) where
  grp : Fin st.recs.length → Fin K
  cloudRef : Fin K → CloudRef M
  atomRef : Fin st.recs.length → AtomRef M
  cloudRank_valid : ∀ (i : Fin st.recs.length) (k : Fin M),
    (st.recs[i]).isCloud = true → cloudRef (grp i) = .rank k →
      η ^ 2 ≤ Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)
  atomRank_valid : ∀ (i : Fin st.recs.length) (k : Fin M),
    (st.recs[i]).isCloud = false → atomRef i = .rank k →
      η ^ 2 ≤ Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)
  direct_inj : ∀ (i₁ i₂ : Fin st.recs.length) (j : Fin M),
    (st.recs[i₁]).isCloud = false → (st.recs[i₂]).isCloud = false →
    atomRef i₁ = .direct j → atomRef i₂ = .direct j → i₁ = i₂

instance instFiniteCWAssign (K n M : ℕ) (η : ℝ) (st : GameState K) :
    Finite (CWAssign K n M η st) := by
  refine Finite.of_injective
    (fun A : CWAssign K n M η st => (A.grp, A.cloudRef, A.atomRef)) ?_
  intro A B h
  cases A; cases B
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

noncomputable instance instFintypeCWAssign (K n M : ℕ) (η : ℝ) (st : GameState K) :
    Fintype (CWAssign K n M η st) :=
  Fintype.ofFinite _

lemma cwAssign_nonempty {K n M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) (η : ℝ) (st : GameState K) :
    Nonempty (CWAssign K n M η st) := by
  refine ⟨{
    grp := fun _ => ⟨0, hK⟩
    cloudRef := fun _ => .avg
    atomRef := fun i => .direct ⟨i.1, lt_of_lt_of_le i.2 (st.len_le.trans hKM)⟩
    cloudRank_valid := fun _ _ _ h => by cases h
    atomRank_valid := fun _ _ _ h => by cases h
    direct_inj := fun i₁ i₂ j _ _ h1 h2 => by
      injection h1 with h1'
      injection h2 with h2'
      exact Fin.ext (by have := congrArg Fin.val (h1'.trans h2'.symm); simpa using this)
  }⟩

/-- Cloud members of group `g : Fin K` under assignment `A`. -/
def groupMembers {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st) (g : Fin K) :
    Finset (Fin st.recs.length) :=
  Finset.univ.filter (fun i : Fin st.recs.length => (st.recs[i]).isCloud = true ∧ A.grp i = g)

/-- Active cloud groups (those containing at least one cloud). -/
def activeGroups {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st) :
    Finset (Fin K) :=
  Finset.univ.filter (fun g : Fin K => (groupMembers st A g).Nonempty)

/-- Atom index finset of `st`. -/
def atomIndices {K : ℕ} (st : GameState K) : Finset (Fin st.recs.length) :=
  Finset.univ.filter (fun i : Fin st.recs.length => (st.recs[i]).isCloud = false)

lemma activeGroups_nonempty {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st) :
    (activeGroups st A).Nonempty := by
  obtain ⟨i, hi⟩ := st.exists_cloud_idx
  refine ⟨A.grp i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, rfl⟩⟩⟩⟩

/-- Cost of a single cloud `i` under reference `ref`. -/
noncomputable def cloudCost {K n M T : ℕ} (η : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (ref : CloudRef M) (i : Fin st.recs.length) : ℝ :=
  let x := (st.recs[i]).score
  let s := (st.recs[i]).rate
  match ref with
  | .rank k =>
      let r := Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)
      x + psi η (s - r) - rankVal Y (k.1 + 1) (Nat.succ_pos k.1) k.2
  | .avg =>
      x + (1 / η) * s - 3 * η - topAvg Y T

/-- Group cost `d_G = max_{i ∈ G} cloudCost(i)` for an active group `g`. -/
noncomputable def groupCost {K n M T : ℕ} {η : ℝ} (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) (g : Fin K) (hg : g ∈ activeGroups st A) : ℝ :=
  (groupMembers st A g).sup' (Finset.mem_filter.mp hg).2 (cloudCost (n := n) (T := T) η st Y (A.cloudRef g))

/-- Cost of a single atom `i` under reference `ref`. -/
noncomputable def atomCost {K n M : ℕ} (η : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (ref : AtomRef M) (i : Fin st.recs.length) : ℝ :=
  let x := (st.recs[i]).score
  match ref with
  | .rank k =>
      let r := Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)
      x - 6 * η - r - rankVal Y (k.1 + 1) (Nat.succ_pos k.1) k.2
  | .direct j =>
      x - 6 * η - 2 * η ^ 2 - Y j

/-- Pairs of clouds sharing the same group under `A`. -/
def sameGroupCloudPairs {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st) :
    Finset (Fin st.recs.length × Fin st.recs.length) :=
  Finset.univ.filter (fun p =>
    (st.recs[p.1]).isCloud = true ∧ (st.recs[p.2]).isCloud = true ∧ A.grp p.1 = A.grp p.2)

lemma sameGroupCloudPairs_nonempty {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st) :
    (sameGroupCloudPairs st A).Nonempty := by
  obtain ⟨i, hi⟩ := st.exists_cloud_idx
  exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hi, rfl⟩⟩

/-- Maximum within-group rate span `ω(A) = max_{i₁, i₂ same group} (s_{i₁} - s_{i₂}) ≥ 0`. -/
noncomputable def groupSpan {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st) : ℝ :=
  (sameGroupCloudPairs st A).sup' (sameGroupCloudPairs_nonempty st A)
    (fun p => (st.recs[p.1]).rate - (st.recs[p.2]).rate)

lemma groupSpan_nonneg {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st) :
    0 ≤ groupSpan st A := by
  obtain ⟨i, hi⟩ := st.exists_cloud_idx
  have hmem : (i, i) ∈ sameGroupCloudPairs st A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hi, rfl⟩
  have h := Finset.le_sup' (f := fun p : Fin st.recs.length × Fin st.recs.length =>
    (st.recs[p.1]).rate - (st.recs[p.2]).rate) hmem
  rw [sub_self] at h
  exact h

lemma rate_sub_le_groupSpan {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st)
    {i₁ i₂ : Fin st.recs.length} (h1 : (st.recs[i₁]).isCloud = true)
    (h2 : (st.recs[i₂]).isCloud = true) (hg : A.grp i₁ = A.grp i₂) :
    (st.recs[i₁]).rate - (st.recs[i₂]).rate ≤ groupSpan st A := by
  have hmem : (i₁, i₂) ∈ sameGroupCloudPairs st A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hg⟩
  exact Finset.le_sup' (f := fun p : Fin st.recs.length × Fin st.recs.length =>
    (st.recs[p.1]).rate - (st.recs[p.2]).rate) hmem

lemma groupSpan_le_iff {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st) (B : ℝ) :
    groupSpan st A ≤ B ↔
      ∀ i₁ i₂ : Fin st.recs.length,
        (st.recs[i₁]).isCloud = true → (st.recs[i₂]).isCloud = true → A.grp i₁ = A.grp i₂ →
        (st.recs[i₁]).rate - (st.recs[i₂]).rate ≤ B := by
  unfold groupSpan
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i₁ i₂ h1 h2 hg
    exact h (i₁, i₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hg⟩)
  · intro h p hp
    have hp' := (Finset.mem_filter.mp hp).2
    exact h p.1 p.2 hp'.1 hp'.2.1 hp'.2.2

/-- Exponential sum `∑_G exp(d_G / τ) + ∑_{i atom} exp(d_i / τ)`. -/
noncomputable def cwExpSum {K n M T : ℕ} (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) : ℝ :=
  (∑ g ∈ (activeGroups st A).attach, Real.exp (groupCost (n := n) (T := T) st Y A g.1 g.2 / τ)) +
  (∑ i ∈ atomIndices st, Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ))

lemma cwExpSum_pos {K n M T : ℕ} (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) : 0 < cwExpSum (T := T) η τ st Y A := by
  unfold cwExpSum
  obtain ⟨g, hg⟩ := activeGroups_nonempty st A
  have h1 : 0 < ∑ g' ∈ (activeGroups st A).attach,
      Real.exp (groupCost (n := n) (T := T) st Y A g'.1 g'.2 / τ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨g, hg⟩, Finset.mem_attach _ _⟩
  have h2 : 0 ≤ ∑ i ∈ atomIndices st, Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ) :=
    Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  linarith

/-- Objective `η * ω(A) + τ * ln(cwExpSum A)` of assignment `A`. -/
noncomputable def cwObj {K n M T : ℕ} (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) : ℝ :=
  η * groupSpan st A + τ * Real.log (cwExpSum (T := T) η τ st Y A)

/-- CW §1 comparison functional `Ψ(st, Y) = min_A cwObj A`. -/
noncomputable def Psi_CW {K M : ℕ} (n T : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M)
    (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ) : ℝ :=
  have : Nonempty (CWAssign K n M η st) := cwAssign_nonempty hK hKM η st
  (Finset.univ : Finset (CWAssign K n M η st)).inf' Finset.univ_nonempty (cwObj (T := T) η τ st Y)

lemma Psi_CW_le {K M : ℕ} (n T : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M)
    (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ) (A : CWAssign K n M η st) :
    Psi_CW n T hK hKM η τ st Y ≤ cwObj (T := T) η τ st Y A := by
  unfold Psi_CW
  exact Finset.inf'_le (cwObj (T := T) η τ st Y) (Finset.mem_univ A)

lemma Psi_CW_attained {K M : ℕ} (n T : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M)
    (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ) :
    ∃ A : CWAssign K n M η st, cwObj (T := T) η τ st Y A = Psi_CW n T hK hKM η τ st Y := by
  have : Nonempty (CWAssign K n M η st) := cwAssign_nonempty hK hKM η st
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := CWAssign K n M η st))
    (cwObj (T := T) η τ st Y)
  exact ⟨A, hA.symm⟩

lemma groupCost_le_cwObj {K n M T : ℕ} {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (st : GameState K) (Y : Fin M → ℝ) (A : CWAssign K n M η st)
    (g : Fin K) (hg : g ∈ activeGroups st A) :
    groupCost (n := n) (T := T) st Y A g hg ≤ cwObj (T := T) η τ st Y A := by
  have hexp : Real.exp (groupCost (n := n) (T := T) st Y A g hg / τ) ≤
      cwExpSum (T := T) η τ st Y A := by
    unfold cwExpSum
    have h1 : Real.exp (groupCost (n := n) (T := T) st Y A g hg / τ) ≤
        ∑ g' ∈ (activeGroups st A).attach,
          Real.exp (groupCost (n := n) (T := T) st Y A g'.1 g'.2 / τ) :=
      Finset.single_le_sum (f := fun g' : {x // x ∈ activeGroups st A} =>
        Real.exp (groupCost (n := n) (T := T) st Y A g'.1 g'.2 / τ))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_attach _ ⟨g, hg⟩)
    have h2 : 0 ≤ ∑ i ∈ atomIndices st, Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ) :=
      Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
  rw [mul_div_cancel₀ _ hτ.ne'] at hmul
  unfold cwObj
  linarith [mul_nonneg hη.le (groupSpan_nonneg st A)]

lemma atomCost_le_cwObj {K n M T : ℕ} {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (st : GameState K) (Y : Fin M → ℝ) (A : CWAssign K n M η st)
    {i : Fin st.recs.length} (hi : i ∈ atomIndices st) :
    atomCost (n := n) η st Y (A.atomRef i) i ≤ cwObj (T := T) η τ st Y A := by
  have hexp : Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ) ≤
      cwExpSum (T := T) η τ st Y A := by
    unfold cwExpSum
    have h1 : 0 ≤ ∑ g' ∈ (activeGroups st A).attach,
        Real.exp (groupCost (n := n) (T := T) st Y A g'.1 g'.2 / τ) :=
      Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    have h2 : Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ) ≤
        ∑ j ∈ atomIndices st, Real.exp (atomCost (n := n) η st Y (A.atomRef j) j / τ) :=
      Finset.single_le_sum (f := fun j => Real.exp (atomCost (n := n) η st Y (A.atomRef j) j / τ))
        (fun _ _ => (Real.exp_pos _).le) hi
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
  rw [mul_div_cancel₀ _ hτ.ne'] at hmul
  unfold cwObj
  linarith [mul_nonneg hη.le (groupSpan_nonneg st A)]

/-- CW §1 Initial bound: `Ψ(initState, 0) ≤ (1 / η) * |R - ln M / n|`. -/
lemma cw_initial {K n M T : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {η τ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hτ : 0 < τ)
    {R : ℝ} (hR : 0 ≤ R) :
    Psi_CW n T hK hKM η τ (initState K hK R hR) (fun _ => 0) ≤
      (1 / η) * |R - Real.log (M : ℝ) / (n : ℝ)| := by
  have hMpos : 0 < M := lt_of_lt_of_le hK hKM
  set st0 := initState K hK R hR
  set Y0 : Fin M → ℝ := fun _ => 0
  set Rn := Real.log (M : ℝ) / (n : ℝ)
  let z0 : Fin st0.recs.length := ⟨0, by simp [st0, initState]⟩
  have hz0_uniq : ∀ i : Fin st0.recs.length, i = z0 := fun i =>
    Fin.ext (by have hlt : i.1 < 1 := i.2; change i.1 = 0; omega)
  have hz0_get : st0.recs[z0] = Record.cloud 0 R := rfl
  have hatoms_empty : atomIndices st0 = ∅ := by
    ext i; simp only [atomIndices, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    rw [hz0_uniq i, hz0_get]; simp [Record.isCloud]
  have hrank0 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M), rankVal Y0 k hk1 hkM = 0 :=
    fun _ _ _ => rfl
  have havg0 : topAvg Y0 T = 0 := by simp [topAvg, Y0]
  -- Evaluate `cwObj` for any assignment putting `z0` into group `⟨0, hK⟩` with reference `ref`.
  have hsingle_obj : ∀ (A : CWAssign K n M η st0),
      A.grp z0 = ⟨0, hK⟩ →
      cwObj (T := T) η τ st0 Y0 A = cloudCost (n := n) (T := T) η st0 Y0 (A.cloudRef ⟨0, hK⟩) z0 := by
    intro A hgrp0
    have hspan0 : groupSpan st0 A = 0 := by
      apply le_antisymm _ (groupSpan_nonneg st0 A)
      rw [groupSpan_le_iff]
      intro i₁ i₂ _ _ _
      rw [hz0_uniq i₁, hz0_uniq i₂, sub_self]
    have hact : activeGroups st0 A = {⟨0, hK⟩} := by
      ext g
      rw [Finset.mem_singleton]
      unfold activeGroups
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨i, hi⟩⟩
        have hgi := (Finset.mem_filter.mp hi).2.2
        rw [hz0_uniq i, hgrp0] at hgi
        exact hgi.symm
      · rintro rfl
        exact ⟨Finset.mem_univ _, ⟨z0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hz0_get]; rfl, hgrp0⟩⟩⟩
    have hmem0 : (⟨0, hK⟩ : Fin K) ∈ activeGroups st0 A := by rw [hact]; exact Finset.mem_singleton_self _
    have hgm0 : groupMembers st0 A ⟨0, hK⟩ = {z0} := by
      ext i
      rw [Finset.mem_singleton]
      unfold groupMembers
      rw [Finset.mem_filter]
      constructor
      · intro _; exact hz0_uniq i
      · rintro rfl; exact ⟨Finset.mem_univ _, by rw [hz0_get]; rfl, hgrp0⟩
    have hgc : groupCost (n := n) (T := T) st0 Y0 A ⟨0, hK⟩ hmem0 =
        cloudCost (n := n) (T := T) η st0 Y0 (A.cloudRef ⟨0, hK⟩) z0 := by
      unfold groupCost
      simp_rw [hgm0]
      simp
    have hsum_eq : cwExpSum (T := T) η τ st0 Y0 A =
        Real.exp (cloudCost (n := n) (T := T) η st0 Y0 (A.cloudRef ⟨0, hK⟩) z0 / τ) := by
      unfold cwExpSum
      rw [hatoms_empty, Finset.sum_empty, add_zero]
      rw [Finset.sum_eq_single ⟨⟨0, hK⟩, hmem0⟩]
      · rw [hgc]
      · intro g' _ hne
        exfalso; apply hne; apply Subtype.ext
        have hg' : g'.1 ∈ ({⟨0, hK⟩} : Finset (Fin K)) := hact ▸ g'.2
        exact Finset.mem_singleton.mp hg'
      · intro h; exact absurd (Finset.mem_attach _ _) h
    unfold cwObj
    rw [hspan0, mul_zero, zero_add, hsum_eq, Real.log_exp, mul_div_cancel₀ _ hτ.ne']
  by_cases hRn : η ^ 2 ≤ Rn
  · let kM : Fin M := ⟨M - 1, by omega⟩
    have hkM_val : kM.1 + 1 = M := by dsimp [kM]; omega
    let A : CWAssign K n M η st0 :=
      { grp := fun _ => ⟨0, hK⟩
        cloudRef := fun _ => .rank kM
        atomRef := fun _ => .direct ⟨0, hMpos⟩
        cloudRank_valid := fun _ k _ hk => by
          injection hk with hk'
          subst hk'
          rw [hkM_val]; exact hRn
        atomRank_valid := fun i _ hi _ => by
          rw [hz0_uniq i, hz0_get] at hi; simp [Record.isCloud] at hi
        direct_inj := fun i₁ i₂ _ _ _ _ _ => (hz0_uniq i₁).trans (hz0_uniq i₂).symm }
    refine (Psi_CW_le n T hK hKM η τ st0 Y0 A).trans ?_
    rw [hsingle_obj A rfl]
    have hscore0 : (st0.recs[z0]).score = 0 := rfl
    have hrate0 : (st0.recs[z0]).rate = R := rfl
    change (st0.recs[z0]).score + psi η ((st0.recs[z0]).rate - Real.log ((kM.1 + 1 : ℕ) : ℝ) / (n : ℝ)) -
      rankVal Y0 (kM.1 + 1) (Nat.succ_pos kM.1) kM.2 ≤ _
    rw [hscore0, hrate0, hrank0, hkM_val, zero_add, sub_zero]
    have hpsi0 : psi η 0 = 0 := by unfold psi; simp
    have hlip := psi_lipschitz hη0 hη1 (R - Rn) 0
    rw [hpsi0, sub_zero, sub_zero] at hlip
    exact (le_abs_self _).trans hlip
  · push Not at hRn
    let A : CWAssign K n M η st0 :=
      { grp := fun _ => ⟨0, hK⟩
        cloudRef := fun _ => .avg
        atomRef := fun _ => .direct ⟨0, hMpos⟩
        cloudRank_valid := fun _ _ _ h => by cases h
        atomRank_valid := fun i _ hi _ => by
          rw [hz0_uniq i, hz0_get] at hi; simp [Record.isCloud] at hi
        direct_inj := fun i₁ i₂ _ _ _ _ _ => (hz0_uniq i₁).trans (hz0_uniq i₂).symm }
    refine (Psi_CW_le n T hK hKM η τ st0 Y0 A).trans ?_
    rw [hsingle_obj A rfl]
    have hscore0 : (st0.recs[z0]).score = 0 := rfl
    have hrate0 : (st0.recs[z0]).rate = R := rfl
    change (st0.recs[z0]).score + (1 / η) * (st0.recs[z0]).rate - 3 * η - topAvg Y0 T ≤ _
    rw [hscore0, hrate0, havg0, zero_add, sub_zero]
    have h1 : (1 / η) * R = (1 / η) * (R - Rn) + (1 / η) * Rn := by ring
    have h2 : (1 / η) * Rn ≤ η := by
      have := mul_le_mul_of_nonneg_left hRn.le (show 0 ≤ 1 / η by positivity)
      have hcancel : (1 / η) * η ^ 2 = η := by field_simp [hη0.ne']
      linarith
    have h3 : (1 / η) * (R - Rn) ≤ (1 / η) * |R - Rn| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    linarith

/-- CW §1 Terminal bound: on `Y ∈ [-L, 0]^M`,
    `terminalVal st - g_n n M Y ≤ Psi_CW st Y + 8 * η + max (ln 2 / n) (L / T)`. -/
lemma cw_terminal {K n M T : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) (hn : 0 < n) (hM : 2 ≤ M)
    (hT1 : 1 ≤ T) (hTM : T ≤ M)
    {η τ L : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) (hτ : 0 < τ) (hL : 0 ≤ L)
    (st : GameState K) (Y : Fin M → ℝ) (hY : ∀ m, -L ≤ Y m ∧ Y m ≤ 0) :
    terminalVal st - g_n n M Y ≤
      Psi_CW n T hK hKM η τ st Y + 8 * η + max (Real.log 2 / (n : ℝ)) (L / (T : ℝ)) := by
  obtain ⟨A, hA⟩ := Psi_CW_attained n T hK hKM η τ st Y
  rw [← hA, sub_le_iff_le_add']
  rw [terminalVal_le_iff]
  have hη_lt1 : η < 1 := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hP_ge1 : 1 ≤ 1 / η := (one_le_div hη0).mpr hη_lt1.le
  constructor
  · intro i x s hi
    have hci : (st.recs[i]).isCloud = true := by rw [hi]; rfl
    have hg_mem : A.grp i ∈ activeGroups st A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci, rfl⟩⟩⟩
    have hi_mem : i ∈ groupMembers st A (A.grp i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci, rfl⟩
    have hcost_le : cloudCost (n := n) (T := T) η st Y (A.cloudRef (A.grp i)) i ≤
        cwObj (T := T) η τ st Y A :=
      (Finset.le_sup' (f := cloudCost (n := n) (T := T) η st Y (A.cloudRef (A.grp i))) hi_mem).trans
        (groupCost_le_cwObj hη0 hτ st Y A (A.grp i) hg_mem)
    have hscore_i : (st.recs[i]).score = x := by rw [hi]; rfl
    have hrate_i : (st.recs[i]).rate = s := by rw [hi]; rfl
    cases href : A.cloudRef (A.grp i) with
    | rank k =>
      have hr_ge : η ^ 2 ≤ Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) :=
        A.cloudRank_valid i k hci href
      have hk2 : 2 ≤ k.1 + 1 := by
        by_contra hlt
        have hk0 : k.1 = 0 := by omega
        simp [hk0] at hr_ge
        nlinarith [sq_pos_of_pos hη0]
      have hterm_rk := rankVal_add_log_le_g_n hn hM Y hk2 k.2
      have hpsi := psi_ge_id hη0 hη_lt1 (s - Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ))
      rw [href] at hcost_le
      change (st.recs[i]).score + psi η ((st.recs[i]).rate - Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)) -
        rankVal Y (k.1 + 1) (Nat.succ_pos k.1) k.2 ≤ _ at hcost_le
      rw [hscore_i, hrate_i] at hcost_le
      have hmax : Real.log 2 / (n : ℝ) ≤ max (Real.log 2 / (n : ℝ)) (L / (T : ℝ)) := le_max_left _ _
      linarith
    | avg =>
      have havg := topAvg_le_g_n hn hM hT1 hTM hL Y hY
      have hs0 : 0 ≤ s := st.rate_nonneg_of_get i hi
      rw [href] at hcost_le
      change (st.recs[i]).score + (1 / η) * (st.recs[i]).rate - 3 * η - topAvg Y T ≤ _ at hcost_le
      rw [hscore_i, hrate_i] at hcost_le
      have hPs : s ≤ (1 / η) * s := by nlinarith
      have hmax : L / (T : ℝ) ≤ max (Real.log 2 / (n : ℝ)) (L / (T : ℝ)) := le_max_right _ _
      linarith
  · intro i₁ i₂ x₁ x₂ hne hi₁ hi₂
    have ha1 : (st.recs[i₁]).isCloud = false := by rw [hi₁]; rfl
    have ha2 : (st.recs[i₂]).isCloud = false := by rw [hi₂]; rfl
    have hsc1 : (st.recs[i₁]).score = x₁ := by rw [hi₁]; rfl
    have hsc2 : (st.recs[i₂]).score = x₂ := by rw [hi₂]; rfl
    have hmem1 : i₁ ∈ atomIndices st := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩
    have hmem2 : i₂ ∈ atomIndices st := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩
    have hc1 := atomCost_le_cwObj (T := T) hη0 hτ st Y A hmem1
    have hc2 := atomCost_le_cwObj (T := T) hη0 hτ st Y A hmem2
    have hrank_case : ∀ (i : Fin st.recs.length) (x : ℝ) (k : Fin M),
        st.recs[i] = Record.atom x → A.atomRef i = .rank k →
        atomCost (n := n) η st Y (A.atomRef i) i ≤ cwObj (T := T) η τ st Y A →
        x ≤ g_n n M Y + (cwObj (T := T) η τ st Y A + 8 * η + max (Real.log 2 / (n : ℝ)) (L / (T : ℝ))) := by
      intro i x k hi href hc
      have ha : (st.recs[i]).isCloud = false := by rw [hi]; rfl
      have hsc : (st.recs[i]).score = x := by rw [hi]; rfl
      have hr_ge : η ^ 2 ≤ Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) := A.atomRank_valid i k ha href
      have hk2 : 2 ≤ k.1 + 1 := by
        by_contra hlt
        have hk0 : k.1 = 0 := by omega
        simp [hk0] at hr_ge
        nlinarith [sq_pos_of_pos hη0]
      have hterm_rk := rankVal_add_log_le_g_n hn hM Y hk2 k.2
      rw [href] at hc
      change (st.recs[i]).score - 6 * η - Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) -
        rankVal Y (k.1 + 1) (Nat.succ_pos k.1) k.2 ≤ _ at hc
      rw [hsc] at hc
      have hmax : Real.log 2 / (n : ℝ) ≤ max (Real.log 2 / (n : ℝ)) (L / (T : ℝ)) := le_max_left _ _
      linarith
    cases href1 : A.atomRef i₁ with
    | rank k =>
      exact (min_le_left x₁ x₂).trans (hrank_case i₁ x₁ k hi₁ href1 hc1)
    | direct j₁ =>
      cases href2 : A.atomRef i₂ with
      | rank k =>
        exact (min_le_right x₁ x₂).trans (hrank_case i₂ x₂ k hi₂ href2 hc2)
      | direct j₂ =>
        have hjne : j₁ ≠ j₂ := fun h => hne (A.direct_inj i₁ i₂ j₁ ha1 ha2 href1 (h ▸ href2))
        have hMpos : 0 < M := by omega
        have h2σ : 2 * η ^ 2 ≤ 2 * η := by nlinarith
        have hmax_nn : 0 ≤ max (Real.log 2 / (n : ℝ)) (L / (T : ℝ)) :=
          le_trans (div_nonneg hL (Nat.cast_nonneg T)) (le_max_right _ _)
        by_cases hj1 : j₁ = rankPerm Y ⟨0, hMpos⟩
        · have hj2 : j₂ ≠ rankPerm Y ⟨0, hMpos⟩ := fun h => hjne (hj1.trans h.symm)
          have hYj2 := val_le_g_n_of_ne_argmax hn hM Y hj2
          rw [href2] at hc2
          change (st.recs[i₂]).score - 6 * η - 2 * η ^ 2 - Y j₂ ≤ _ at hc2
          rw [hsc2] at hc2
          exact (min_le_right x₁ x₂).trans (by linarith)
        · have hYj1 := val_le_g_n_of_ne_argmax hn hM Y hj1
          rw [href1] at hc1
          change (st.recs[i₁]).score - 6 * η - 2 * η ^ 2 - Y j₁ ≤ _ at hc1
          rw [hsc1] at hc1
          exact (min_le_left x₁ x₂).trans (by linarith)

/-- CW §1 Group Span bound: at any optimal assignment `A`, `groupSpan st A ≤ τ * ln K / η`. -/
lemma cw_opt_span_le {K n M T : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {η τ : ℝ} (hη0 : 0 < η) (hτ : 0 < τ)
    (st : GameState K) (Y : Fin M → ℝ) (A : CWAssign K n M η st)
    (hopt : cwObj (T := T) η τ st Y A = Psi_CW n T hK hKM η τ st Y) :
    groupSpan st A ≤ τ * Real.log (K : ℝ) / η := by
  classical
  -- Construct singleton-group refinement `A'` keeping every cloud's reference and every atom's reference.
  let A' : CWAssign K n M η st :=
    { grp := fun i => ⟨i.1, lt_of_lt_of_le i.2 st.len_le⟩
      cloudRef := fun g =>
        if hg : g.1 < st.recs.length then A.cloudRef (A.grp ⟨g.1, hg⟩) else .avg
      atomRef := A.atomRef
      cloudRank_valid := fun i k hci hk => by
        have hlt : i.1 < st.recs.length := i.2
        simp only [hlt, ↓reduceDIte] at hk
        exact A.cloudRank_valid i k hci hk
      atomRank_valid := A.atomRank_valid
      direct_inj := A.direct_inj }
  have hspan' : groupSpan st A' = 0 := by
    apply le_antisymm _ (groupSpan_nonneg st A')
    rw [groupSpan_le_iff]
    intro i₁ i₂ _ _ hg
    have hval : i₁.1 = i₂.1 := congrArg (Fin.val : Fin K → ℕ) hg
    have heq : i₁ = i₂ := Fin.ext hval
    rw [heq, sub_self]
  have hsum_le : cwExpSum (T := T) η τ st Y A' ≤ (K : ℝ) * cwExpSum (T := T) η τ st Y A := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    -- Bound the active-group sum of `A'` by `K *` active-group sum of `A`.
    have hgrp_sum :
        (∑ g' ∈ (activeGroups st A').attach,
          Real.exp (groupCost (n := n) (T := T) st Y A' g'.1 g'.2 / τ)) ≤
        (K : ℝ) * ∑ g ∈ (activeGroups st A).attach,
          Real.exp (groupCost (n := n) (T := T) st Y A g.1 g.2 / τ) := by
      -- Map each active group `g'` of `A'` to its unique cloud `i` with `i.1 = g'.1`.
      have h1 : (∑ g' ∈ (activeGroups st A').attach,
            Real.exp (groupCost (n := n) (T := T) st Y A' g'.1 g'.2 / τ)) ≤
          ∑ i ∈ cloudIndices st,
            Real.exp (cloudCost (n := n) (T := T) η st Y (A.cloudRef (A.grp i)) i / τ) := by
        let f : {g' : Fin K // g' ∈ activeGroups st A'} → Fin st.recs.length := fun g' =>
          ⟨g'.1.1, by
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp g'.2).2
            have hgi := (Finset.mem_filter.mp hi).2.2
            have heq : i.1 = g'.1.1 := congrArg Fin.val hgi
            omega⟩
        have hf_mem : ∀ g' ∈ (activeGroups st A').attach, f g' ∈ cloudIndices st := by
          intro g' _
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp g'.2).2
          have hgi := (Finset.mem_filter.mp hi).2
          have hval : i.1 = g'.1.1 := congrArg Fin.val hgi.2
          have heq : f g' = i := Fin.ext hval.symm
          rw [heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi.1⟩
        have hf_inj : ∀ g₁ ∈ (activeGroups st A').attach, ∀ g₂ ∈ (activeGroups st A').attach,
            f g₁ = f g₂ → g₁ = g₂ := by
          intro g₁ _ g₂ _ h
          have hval : g₁.1.1 = g₂.1.1 := congrArg (Fin.val : Fin st.recs.length → ℕ) h
          exact Subtype.ext (Fin.ext hval)
        have hf_eq : ∀ g' ∈ (activeGroups st A').attach,
            Real.exp (groupCost (n := n) (T := T) st Y A' g'.1 g'.2 / τ) =
            Real.exp (cloudCost (n := n) (T := T) η st Y (A.cloudRef (A.grp (f g'))) (f g') / τ) := by
          intro g' _
          congr 1; congr 1
          have hgm : groupMembers st A' g'.1 = {f g'} := by
            ext i
            simp only [groupMembers, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hi
              have hval : i.1 = g'.1.1 := congrArg Fin.val hi.2
              exact Fin.ext hval
            · rintro rfl
              have hci := (Finset.mem_filter.mp (hf_mem g' (Finset.mem_attach _ _))).2
              exact ⟨hci, Fin.ext rfl⟩
          unfold groupCost
          simp_rw [hgm]
          simp only [Finset.sup'_singleton]
          have hlt : g'.1.1 < st.recs.length := (f g').2
          have href : A'.cloudRef g'.1 = A.cloudRef (A.grp (f g')) := by
            dsimp [A']; simp only [hlt, ↓reduceDIte]; rfl
          rw [href]
        calc ∑ g' ∈ (activeGroups st A').attach,
              Real.exp (groupCost (n := n) (T := T) st Y A' g'.1 g'.2 / τ)
            = ∑ g' ∈ (activeGroups st A').attach,
                Real.exp (cloudCost (n := n) (T := T) η st Y (A.cloudRef (A.grp (f g'))) (f g') / τ) :=
              Finset.sum_congr rfl hf_eq
          _ = ∑ i ∈ (activeGroups st A').attach.image f,
                Real.exp (cloudCost (n := n) (T := T) η st Y (A.cloudRef (A.grp i)) i / τ) :=
              (Finset.sum_image (f := fun i => Real.exp (cloudCost (n := n) (T := T) η st Y (A.cloudRef (A.grp i)) i / τ)) hf_inj).symm
          _ ≤ ∑ i ∈ cloudIndices st,
                Real.exp (cloudCost (n := n) (T := T) η st Y (A.cloudRef (A.grp i)) i / τ) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.image_subset_iff.mpr hf_mem) (fun _ _ _ => (Real.exp_pos _).le)
      -- Now partition `cloudIndices st` by `A.grp i ∈ activeGroups st A`.
      have h2 : (∑ i ∈ cloudIndices st,
            Real.exp (cloudCost (n := n) (T := T) η st Y (A.cloudRef (A.grp i)) i / τ)) ≤
          (K : ℝ) * ∑ g ∈ (activeGroups st A).attach,
            Real.exp (groupCost (n := n) (T := T) st Y A g.1 g.2 / τ) := by
        have hpart : (∑ i ∈ cloudIndices st,
              Real.exp (cloudCost (n := n) (T := T) η st Y (A.cloudRef (A.grp i)) i / τ)) =
            ∑ g ∈ (activeGroups st A).attach,
              ∑ i ∈ groupMembers st A g.1,
                Real.exp (cloudCost (n := n) (T := T) η st Y (A.cloudRef g.1) i / τ) := by
          have hfib := Finset.sum_fiberwise_of_maps_to (s := cloudIndices st) (t := activeGroups st A)
            (g := A.grp) (f := fun i => Real.exp (cloudCost (n := n) (T := T) η st Y (A.cloudRef (A.grp i)) i / τ))
            (fun i hi => by
              have hci := (Finset.mem_filter.mp hi).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci, rfl⟩⟩⟩)
          rw [← hfib, ← Finset.sum_attach (activeGroups st A)]
          apply Finset.sum_congr rfl
          intro g _
          have hfilt : (cloudIndices st).filter (fun i => A.grp i = g.1) = groupMembers st A g.1 := by
            ext i; simp [cloudIndices, groupMembers]
          rw [hfilt]
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2.2]
        rw [hpart, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro g _
        have hcard_le : ((groupMembers st A g.1).card : ℝ) ≤ (K : ℝ) := by
          have h1' : (groupMembers st A g.1).card ≤ Fintype.card (Fin st.recs.length) :=
            Finset.card_le_univ _
          rw [Fintype.card_fin] at h1'
          exact Nat.cast_le.mpr (h1'.trans st.len_le)
        calc ∑ i ∈ groupMembers st A g.1,
              Real.exp (cloudCost (n := n) (T := T) η st Y (A.cloudRef g.1) i / τ)
            ≤ ∑ _i ∈ groupMembers st A g.1,
                Real.exp (groupCost (n := n) (T := T) st Y A g.1 g.2 / τ) := by
              apply Finset.sum_le_sum; intro i hi
              apply Real.exp_le_exp.mpr
              exact div_le_div_of_nonneg_right
                (Finset.le_sup' (f := cloudCost (n := n) (T := T) η st Y (A.cloudRef g.1)) hi) hτ.le
          _ = ((groupMembers st A g.1).card : ℝ) *
                Real.exp (groupCost (n := n) (T := T) st Y A g.1 g.2 / τ) := by simp
          _ ≤ (K : ℝ) * Real.exp (groupCost (n := n) (T := T) st Y A g.1 g.2 / τ) :=
              mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      exact h1.trans h2
    unfold cwExpSum
    have hatom_nn : 0 ≤ ∑ i ∈ atomIndices st, Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ) :=
      Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    have hA'_atom : A'.atomRef = A.atomRef := rfl
    rw [hA'_atom]
    nlinarith
  have hle_opt : cwObj (T := T) η τ st Y A ≤ cwObj (T := T) η τ st Y A' := by
    rw [hopt]; exact Psi_CW_le n T hK hKM η τ st Y A'
  have hlog_le : Real.log (cwExpSum (T := T) η τ st Y A') ≤
      Real.log (K : ℝ) + Real.log (cwExpSum (T := T) η τ st Y A) := by
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSpos : 0 < cwExpSum (T := T) η τ st Y A := cwExpSum_pos η τ st Y A
    have h := Real.log_le_log (cwExpSum_pos η τ st Y A') hsum_le
    rwa [Real.log_mul hKpos.ne' hSpos.ne'] at h
  unfold cwObj at hle_opt
  rw [hspan', mul_zero, zero_add] at hle_opt
  rw [le_div_iff₀ hη0]
  have hmul := mul_le_mul_of_nonneg_left hlog_le hτ.le
  linarith

/-! ### 4. Reorganization Bound (CW §2) -/

/-- Pigeonhole injection: if `S.card + V.card ≤ U.card`, there is an injection on `S`
    mapping into `U \ V`. -/
lemma exists_inj_into_sdiff {α β : Type*} [DecidableEq β] [Nonempty β]
    (S : Finset α) (U V : Finset β) (hcard : S.card + V.card ≤ U.card) :
    ∃ f : α → β, (∀ a ∈ S, f a ∈ U ∧ f a ∉ V) ∧
      (∀ a₁ ∈ S, ∀ a₂ ∈ S, f a₁ = f a₂ → a₁ = a₂) := by
  classical
  have hsdiff_card : S.card ≤ (U \ V).card := by
    have h := Finset.le_card_sdiff V U
    omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hsdiff_card
  have hcard_eq : Fintype.card {a // a ∈ S} = Fintype.card {b // b ∈ W} := by
    simp [hWcard]
  let e : {a // a ∈ S} ≃ {b // b ∈ W} := Fintype.equivOfCardEq hcard_eq
  obtain ⟨b₀⟩ := ‹Nonempty β›
  refine ⟨fun a => if h : a ∈ S then (e ⟨a, h⟩).1 else b₀, ?_, ?_⟩
  · intro a ha
    simp only [ha, ↓reduceDIte]
    have hmem : (e ⟨a, ha⟩).1 ∈ U \ V := hWsub (e ⟨a, ha⟩).2
    exact Finset.mem_sdiff.mp hmem
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [ha₁, ha₂, ↓reduceDIte] at heq
    have hsub : e ⟨a₁, ha₁⟩ = e ⟨a₂, ha₂⟩ := Subtype.ext heq
    have := e.injective hsub
    exact congrArg Subtype.val this

lemma ReorgMove.score_eq {K : ℕ} {st : GameState K} (reorg : ReorgMove K st)
    (j : Fin reorg.next.recs.length) :
    (reorg.next.recs[j]).score = (st.recs[reorg.parent j]).score := by
  have hv := reorg.valid j
  cases h1 : reorg.next.recs[j] <;> cases h0 : st.recs[reorg.parent j] <;>
    simp_all [Record.score]

lemma ReorgMove.cloud_parent {K : ℕ} {st : GameState K} (reorg : ReorgMove K st)
    (j : Fin reorg.next.recs.length) (hc : (reorg.next.recs[j]).isCloud = true) :
    (st.recs[reorg.parent j]).isCloud = true ∧
      (reorg.next.recs[j]).rate = (st.recs[reorg.parent j]).rate := by
  have hv := reorg.valid j
  cases h1 : reorg.next.recs[j] <;> cases h0 : st.recs[reorg.parent j] <;>
    simp_all [Record.isCloud, Record.rate]

lemma exp_groupCost_le_cwExpSum {K n M T : ℕ} (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) (g : Fin K) (hg : g ∈ activeGroups st A) :
    Real.exp (groupCost (n := n) (T := T) st Y A g hg / τ) ≤ cwExpSum (T := T) η τ st Y A := by
  unfold cwExpSum
  have h1 : Real.exp (groupCost (n := n) (T := T) st Y A g hg / τ) ≤
      ∑ g' ∈ (activeGroups st A).attach,
        Real.exp (groupCost (n := n) (T := T) st Y A g'.1 g'.2 / τ) :=
    Finset.single_le_sum (f := fun g' : {x // x ∈ activeGroups st A} =>
      Real.exp (groupCost (n := n) (T := T) st Y A g'.1 g'.2 / τ))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_attach _ ⟨g, hg⟩)
  have h2 : 0 ≤ ∑ i ∈ atomIndices st, Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ) :=
    Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  linarith

/-- Top-level helper building the lifted assignment `A'` on `reorg.next` for CW §2.
    Keeping it top-level avoids local `let`-unfolding overhead during `isDefEq`. -/
private def reorgAssign {K n M : ℕ} {η : ℝ} {st : GameState K} (reorg : ReorgMove K st)
    (A : CWAssign K n M η st) (f : Fin reorg.next.recs.length → Fin M)
    (hf_disj : ∀ (j₁ j₂ : Fin reorg.next.recs.length) (m : Fin M),
      (reorg.next.recs[j₁]).isCloud = false → (reorg.next.recs[j₂]).isCloud = false →
      (st.recs[reorg.parent j₁]).isCloud = false →
      (st.recs[reorg.parent j₂]).isCloud = true →
      A.atomRef (reorg.parent j₁) = .direct m →
      A.cloudRef (A.grp (reorg.parent j₂)) = .avg → f j₂ ≠ m)
    (hf_inj : ∀ (j₁ j₂ : Fin reorg.next.recs.length),
      (reorg.next.recs[j₁]).isCloud = false → (reorg.next.recs[j₂]).isCloud = false →
      (st.recs[reorg.parent j₁]).isCloud = true →
      (st.recs[reorg.parent j₂]).isCloud = true →
      A.cloudRef (A.grp (reorg.parent j₁)) = .avg →
      A.cloudRef (A.grp (reorg.parent j₂)) = .avg →
      f j₁ = f j₂ → j₁ = j₂) :
    CWAssign K n M η reorg.next where
  grp j := A.grp (reorg.parent j)
  cloudRef := A.cloudRef
  atomRef j :=
    if (st.recs[reorg.parent j]).isCloud = false then
      A.atomRef (reorg.parent j)
    else
      match A.cloudRef (A.grp (reorg.parent j)) with
      | .rank k => .rank k
      | .avg => .direct (f j)
  cloudRank_valid j k hcj hk :=
    A.cloudRank_valid (reorg.parent j) k (reorg.cloud_parent j hcj).1 hk
  atomRank_valid j k _ hk := by
    by_cases hp : (st.recs[reorg.parent j]).isCloud = false
    · simp only [hp, ↓reduceIte] at hk
      exact A.atomRank_valid (reorg.parent j) k hp hk
    · have hpc : (st.recs[reorg.parent j]).isCloud = true := by
        cases h : (st.recs[reorg.parent j]).isCloud
        · exact absurd h hp
        · rfl
      simp only [hp] at hk
      cases href : A.cloudRef (A.grp (reorg.parent j)) with
      | rank k' =>
        rw [href] at hk; injection hk with hk'
        rw [← hk']
        exact A.cloudRank_valid (reorg.parent j) k' hpc href
      | avg => rw [href] at hk; cases hk
  direct_inj j₁ j₂ m ha1 ha2 h1 h2 := by
    by_cases hp1 : (st.recs[reorg.parent j₁]).isCloud = false
    · simp only [hp1, ↓reduceIte] at h1
      by_cases hp2 : (st.recs[reorg.parent j₂]).isCloud = false
      · simp only [hp2, ↓reduceIte] at h2
        have hpar := A.direct_inj (reorg.parent j₁) (reorg.parent j₂) m hp1 hp2 h1 h2
        exact reorg.atom_inj j₁ j₂ hp1 hpar
      · have hpc2 : (st.recs[reorg.parent j₂]).isCloud = true := by
          cases h : (st.recs[reorg.parent j₂]).isCloud
          · exact absurd h hp2
          · rfl
        simp only [hp2] at h2
        cases href2 : A.cloudRef (A.grp (reorg.parent j₂)) with
        | rank _ => rw [href2] at h2; cases h2
        | avg =>
          rw [href2] at h2; injection h2 with hf2
          exact absurd hf2 (hf_disj j₁ j₂ m ha1 ha2 hp1 hpc2 h1 href2)
    · have hpc1 : (st.recs[reorg.parent j₁]).isCloud = true := by
        cases h : (st.recs[reorg.parent j₁]).isCloud
        · exact absurd h hp1
        · rfl
      simp only [hp1] at h1
      cases href1 : A.cloudRef (A.grp (reorg.parent j₁)) with
      | rank _ => rw [href1] at h1; cases h1
      | avg =>
        rw [href1] at h1; injection h1 with hf1
        by_cases hp2 : (st.recs[reorg.parent j₂]).isCloud = false
        · simp only [hp2, ↓reduceIte] at h2
          exact absurd hf1 (hf_disj j₂ j₁ m ha2 ha1 hp2 hpc1 h2 href1)
        · have hpc2 : (st.recs[reorg.parent j₂]).isCloud = true := by
            cases h : (st.recs[reorg.parent j₂]).isCloud
            · exact absurd h hp2
            · rfl
          simp only [hp2] at h2
          cases href2 : A.cloudRef (A.grp (reorg.parent j₂)) with
          | rank _ => rw [href2] at h2; cases h2
          | avg =>
            rw [href2] at h2; injection h2 with hf2
            exact hf_inj j₁ j₂ ha1 ha2 hpc1 hpc2 href1 href2 (hf1.trans hf2.symm)

/-- CW §2 Reorganization bound: on `Y ∈ [-L, 0]^M`,
    `Psi_CW reorg.next Y ≤ Psi_CW st Y + η * h`. -/
lemma cw_reorg_bound {K n M T : ℕ} (hK : 1 ≤ K) (hKM2 : 2 * K ≤ M)
    (hT2K : 2 * K ≤ T) (hTM : T ≤ M)
    {η τ h L : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) (hτ : 0 < τ)
    (hτ_reorg : τ * (K : ℝ) * Real.exp (-(2 * η / τ)) ≤ η * h)
    (hT_err : 2 * (K : ℝ) * L / (T : ℝ) ≤ η)
    (st : GameState K) (reorg : ReorgMove K st)
    (Y : Fin M → ℝ) (hY : ∀ m, -L ≤ Y m ∧ Y m ≤ 0) :
    Psi_CW n T hK (by omega) η τ reorg.next Y ≤
      Psi_CW n T hK (by omega) η τ st Y + η * h := by
  classical
  have hKM : K ≤ M := by omega
  have hMpos : 0 < M := by omega
  have : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
  have hη_lt1 : η < 1 := by linarith
  obtain ⟨A, hA⟩ := Psi_CW_attained n T hK hKM η τ st Y
  -- Partition `atomIndices reorg.next` into old surviving atoms, rank-extracted, and avg-extracted.
  let oldAtoms : Finset (Fin reorg.next.recs.length) :=
    (atomIndices reorg.next).filter (fun j => (st.recs[reorg.parent j]).isCloud = false)
  let newRankAtoms : Finset (Fin reorg.next.recs.length) :=
    (atomIndices reorg.next).filter (fun j =>
      (st.recs[reorg.parent j]).isCloud = true ∧ A.cloudRef (A.grp (reorg.parent j)) ≠ .avg)
  let newAvgAtoms : Finset (Fin reorg.next.recs.length) :=
    (atomIndices reorg.next).filter (fun j =>
      (st.recs[reorg.parent j]).isCloud = true ∧ A.cloudRef (A.grp (reorg.parent j)) = .avg)
  let occDirect : Finset (Fin M) :=
    oldAtoms.biUnion (fun j =>
      match A.atomRef (reorg.parent j) with
      | .direct m => {m}
      | .rank _ => ∅)
  have hcard_occ : occDirect.card ≤ oldAtoms.card := by
    calc occDirect.card
        ≤ ∑ j ∈ oldAtoms, (match A.atomRef (reorg.parent j) with | .direct m => ({m} : Finset (Fin M)) | .rank _ => ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ oldAtoms, 1 := by
          apply Finset.sum_le_sum; intro j _
          cases A.atomRef (reorg.parent j) <;> simp
      _ = oldAtoms.card := by simp
  have hdisj_new_old : Disjoint newAvgAtoms oldAtoms := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2.1
    have h2 := (Finset.mem_filter.mp hj2).2
    rw [h1] at h2; exact Bool.noConfusion h2
  have hcard_fit : newAvgAtoms.card + occDirect.card ≤ (topSet Y (2 * K)).card := by
    rw [topSet_card Y hKM2]
    have hunion : (newAvgAtoms ∪ oldAtoms).card ≤ K := by
      have h1 : (newAvgAtoms ∪ oldAtoms).card ≤ Fintype.card (Fin reorg.next.recs.length) :=
        Finset.card_le_univ _
      rw [Fintype.card_fin] at h1
      exact h1.trans reorg.next.len_le
    rw [Finset.card_union_of_disjoint hdisj_new_old] at hunion
    omega
  obtain ⟨f, hf_mem, hf_inj⟩ := exists_inj_into_sdiff newAvgAtoms (topSet Y (2 * K)) occDirect hcard_fit
  -- Construct valid assignment `A'` on `reorg.next` using top-level `reorgAssign`.
  set A' : CWAssign K n M η reorg.next := reorgAssign reorg A f
    (fun j₁ j₂ m ha1 ha2 hp1 hpc2 h1 href2 hEq => by
      have hm_occ : m ∈ occDirect := by
        refine Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩, hp1⟩, ?_⟩
        rw [h1]; exact Finset.mem_singleton_self m
      have hj2_mem : j₂ ∈ newAvgAtoms :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩, hpc2, href2⟩
      exact (hf_mem j₂ hj2_mem).2 (hEq ▸ hm_occ))
    (fun j₁ j₂ ha1 ha2 hpc1 hpc2 href1 href2 hEq =>
      hf_inj j₁ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩, hpc1, href1⟩)
        j₂ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩, hpc2, href2⟩) hEq)
  have hA'_grp : ∀ j, A'.grp j = A.grp (reorg.parent j) := fun _ => rfl
  have hA'_cloudRef : ∀ g, A'.cloudRef g = A.cloudRef g := fun _ => rfl
  have hA'_atomRef : ∀ j, A'.atomRef j =
      if (st.recs[reorg.parent j]).isCloud = false then A.atomRef (reorg.parent j)
      else match A.cloudRef (A.grp (reorg.parent j)) with
        | .rank k => .rank k
        | .avg => .direct (f j) := fun _ => rfl
  -- 1. Span does not increase: `groupSpan reorg.next A' ≤ groupSpan st A`.
  have hspan_le : groupSpan reorg.next A' ≤ groupSpan st A := by
    rw [groupSpan_le_iff]
    intro j₁ j₂ hc1 hc2 hgrp
    have hr1 := reorg.cloud_parent j₁ hc1
    have hr2 := reorg.cloud_parent j₂ hc2
    rw [hr1.2, hr2.2]
    exact rate_sub_le_groupSpan st A hr1.1 hr2.1 hgrp
  -- 2. Active groups of `A'` are a subset of active groups of `A`, with `groupCost A' g ≤ groupCost A g`.
  have hact_sub : activeGroups reorg.next A' ⊆ activeGroups st A := by
    intro g hg
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hg).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨reorg.parent j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (reorg.cloud_parent j hj'.1).1, hj'.2⟩⟩⟩
  have hgrp_cost_le : ∀ (g : Fin K) (hg' : g ∈ activeGroups reorg.next A'),
      groupCost (n := n) (T := T) reorg.next Y A' g hg' ≤
        groupCost (n := n) (T := T) st Y A g (hact_sub hg') := by
    intro g hg'
    unfold groupCost
    rw [Finset.sup'_le_iff]
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hpar_c := reorg.cloud_parent j hj'.1
    have hpar_s := reorg.score_eq j
    have hpmem : reorg.parent j ∈ groupMembers st A g :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar_c.1, hj'.2⟩
    have hcost_eq : cloudCost (n := n) (T := T) η reorg.next Y (A'.cloudRef g) j =
        cloudCost (n := n) (T := T) η st Y (A.cloudRef g) (reorg.parent j) := by
      rw [hA'_cloudRef g]
      unfold cloudCost
      cases A.cloudRef g <;> simp only [hpar_s, hpar_c.2]
    rw [hcost_eq]
    exact Finset.le_sup' (f := cloudCost (n := n) (T := T) η st Y (A.cloudRef g)) hpmem
  -- 3. Bound the active-group sum of `A'` by the active-group sum of `A`.
  have hgrp_sum_le :
      (∑ g ∈ (activeGroups reorg.next A').attach,
        Real.exp (groupCost (n := n) (T := T) reorg.next Y A' g.1 g.2 / τ)) ≤
      ∑ g ∈ (activeGroups st A).attach,
        Real.exp (groupCost (n := n) (T := T) st Y A g.1 g.2 / τ) := by
    let emb : {g : Fin K // g ∈ activeGroups reorg.next A'} → {g : Fin K // g ∈ activeGroups st A} :=
      fun g => ⟨g.1, hact_sub g.2⟩
    have hemb_inj : ∀ g₁ ∈ (activeGroups reorg.next A').attach, ∀ g₂ ∈ (activeGroups reorg.next A').attach,
        emb g₁ = emb g₂ → g₁ = g₂ := fun _ _ _ _ h =>
      Subtype.ext (congrArg (Subtype.val : {g : Fin K // g ∈ activeGroups st A} → Fin K) h)
    calc ∑ g ∈ (activeGroups reorg.next A').attach,
          Real.exp (groupCost (n := n) (T := T) reorg.next Y A' g.1 g.2 / τ)
        ≤ ∑ g ∈ (activeGroups reorg.next A').attach,
            Real.exp (groupCost (n := n) (T := T) st Y A (emb g).1 (emb g).2 / τ) :=
          Finset.sum_le_sum (fun g _ => Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (hgrp_cost_le g.1 g.2) hτ.le))
      _ = ∑ g ∈ (activeGroups reorg.next A').attach.image emb,
            Real.exp (groupCost (n := n) (T := T) st Y A g.1 g.2 / τ) :=
          (Finset.sum_image (f := fun g : {x // x ∈ activeGroups st A} =>
            Real.exp (groupCost (n := n) (T := T) st Y A g.1 g.2 / τ)) hemb_inj).symm
      _ ≤ ∑ g ∈ (activeGroups st A).attach,
            Real.exp (groupCost (n := n) (T := T) st Y A g.1 g.2 / τ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun g _ => Finset.mem_attach _ g)
            (fun _ _ _ => (Real.exp_pos _).le)
  -- 4. Bound the surviving-old-atoms sum by the old atoms sum of `A`.
  have hold_sum_le :
      (∑ j ∈ oldAtoms, Real.exp (atomCost (n := n) η reorg.next Y (A'.atomRef j) j / τ)) ≤
      ∑ i ∈ atomIndices st, Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ) := by
    have hp_inj : ∀ j₁ ∈ oldAtoms, ∀ j₂ ∈ oldAtoms, reorg.parent j₁ = reorg.parent j₂ → j₁ = j₂ :=
      fun j₁ hj₁ j₂ _ h => reorg.atom_inj j₁ j₂ (Finset.mem_filter.mp hj₁).2 h
    have hp_mem : ∀ j ∈ oldAtoms, reorg.parent j ∈ atomIndices st :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have hcost_eq : ∀ j ∈ oldAtoms,
        Real.exp (atomCost (n := n) η reorg.next Y (A'.atomRef j) j / τ) =
        Real.exp (atomCost (n := n) η st Y (A.atomRef (reorg.parent j)) (reorg.parent j) / τ) := by
      intro j hj
      have hpj : (st.recs[reorg.parent j]).isCloud = false := (Finset.mem_filter.mp hj).2
      have hsc : (reorg.next.recs[j]).score = (st.recs[reorg.parent j]).score := reorg.score_eq j
      have href : A'.atomRef j = A.atomRef (reorg.parent j) := by
        rw [hA'_atomRef j]; simp only [hpj, ↓reduceIte]
      rw [href]
      congr 1; congr 1
      unfold atomCost
      cases A.atomRef (reorg.parent j) <;> simp only [hsc]
    calc ∑ j ∈ oldAtoms, Real.exp (atomCost (n := n) η reorg.next Y (A'.atomRef j) j / τ)
        = ∑ j ∈ oldAtoms, Real.exp (atomCost (n := n) η st Y (A.atomRef (reorg.parent j)) (reorg.parent j) / τ) :=
          Finset.sum_congr rfl hcost_eq
      _ = ∑ i ∈ oldAtoms.image reorg.parent, Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ) :=
          (Finset.sum_image (f := fun i => Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ)) hp_inj).symm
      _ ≤ ∑ i ∈ atomIndices st, Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hp_mem)
            (fun _ _ _ => (Real.exp_pos _).le)
  -- 5. Each newly extracted atom (`newRankAtoms ∪ newAvgAtoms`) has `cost ≤ d_G - 2*η`.
  have hnew_each : ∀ j ∈ newRankAtoms ∪ newAvgAtoms,
      Real.exp (atomCost (n := n) η reorg.next Y (A'.atomRef j) j / τ) ≤
        Real.exp (-(2 * η / τ)) * cwExpSum (T := T) η τ st Y A := by
    intro j hj
    have hpar_cloud : (st.recs[reorg.parent j]).isCloud = true := by
      rcases Finset.mem_union.mp hj with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.1
      · exact (Finset.mem_filter.mp h2).2.1
    have hpar_not_false : ¬ ((st.recs[reorg.parent j]).isCloud = false) := by
      rw [hpar_cloud]; decide
    have hsc : (reorg.next.recs[j]).score = (st.recs[reorg.parent j]).score := reorg.score_eq j
    let p := reorg.parent j
    let g := A.grp p
    have hp_mem : p ∈ groupMembers st A g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar_cloud, rfl⟩
    have hg_act : g ∈ activeGroups st A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hp_mem⟩⟩
    have hcost_diff : atomCost (n := n) η reorg.next Y (A'.atomRef j) j ≤
        cloudCost (n := n) (T := T) η st Y (A.cloudRef g) p - 2 * η := by
      have hs0 : 0 ≤ (st.recs[p]).rate := st.rate_nonneg_idx p
      cases href : A.cloudRef g with
      | rank k =>
        have ha' : A'.atomRef j = .rank k := by
          rw [hA'_atomRef j]; simp only [hpar_not_false]
          change (match A.cloudRef g with | .rank k => AtomRef.rank k | .avg => AtomRef.direct (f j)) = .rank k
          rw [href]
        rw [ha']
        unfold atomCost cloudCost
        have hpsi := psi_ge_id hη0 hη_lt1 ((st.recs[p]).rate - Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ))
        dsimp only
        rw [hsc]
        linarith
      | avg =>
        have hj_avg : j ∈ newAvgAtoms := by
          rcases Finset.mem_union.mp hj with h1 | h2
          · exact absurd href (Finset.mem_filter.mp h1).2.2
          · exact h2
        have ha' : A'.atomRef j = .direct (f j) := by
          rw [hA'_atomRef j]; simp only [hpar_not_false]
          change (match A.cloudRef g with | .rank k => AtomRef.rank k | .avg => AtomRef.direct (f j)) = .direct (f j)
          rw [href]
        rw [ha']
        unfold atomCost cloudCost
        have hfj_top : f j ∈ topSet Y (2 * K) := (hf_mem j hj_avg).1
        have hYfj : rankVal Y (2 * K) (by omega) hKM2 ≤ Y (f j) :=
          rankVal_le_of_mem_topSet Y (by omega) hKM2 hfj_top
        have hrank_lb : topAvg Y T - ((2 * K : ℕ) : ℝ) * L / (T : ℝ) ≤ rankVal Y (2 * K) (by omega) hKM2 :=
          rankVal_ge_topAvg_sub (by omega) hT2K hTM Y hY
        have hcast2K : ((2 * K : ℕ) : ℝ) * L / (T : ℝ) = 2 * (K : ℝ) * L / (T : ℝ) := by push_cast; ring
        rw [hcast2K] at hrank_lb
        have hPs : 0 ≤ (1 / η) * (st.recs[p]).rate := mul_nonneg (by positivity) hs0
        dsimp only
        rw [hsc]
        linarith [sq_nonneg η, hYfj, hrank_lb, hPs, hT_err]
    have hle_gc : cloudCost (n := n) (T := T) η st Y (A.cloudRef g) p ≤
        groupCost (n := n) (T := T) st Y A g hg_act :=
      Finset.le_sup' (f := cloudCost (n := n) (T := T) η st Y (A.cloudRef g)) hp_mem
    have hgc_exp : Real.exp (groupCost (n := n) (T := T) st Y A g hg_act / τ) ≤
        cwExpSum (T := T) η τ st Y A :=
      exp_groupCost_le_cwExpSum η τ st Y A g hg_act
    have hdiv : atomCost (n := n) η reorg.next Y (A'.atomRef j) j / τ ≤
        -(2 * η / τ) + groupCost (n := n) (T := T) st Y A g hg_act / τ := by
      have hsub : (groupCost (n := n) (T := T) st Y A g hg_act - 2 * η) / τ =
          -(2 * η / τ) + groupCost (n := n) (T := T) st Y A g hg_act / τ := by ring
      rw [← hsub]
      exact div_le_div_of_nonneg_right (by linarith) hτ.le
    calc Real.exp (atomCost (n := n) η reorg.next Y (A'.atomRef j) j / τ)
        ≤ Real.exp (-(2 * η / τ) + groupCost (n := n) (T := T) st Y A g hg_act / τ) :=
          Real.exp_le_exp.mpr hdiv
      _ = Real.exp (-(2 * η / τ)) * Real.exp (groupCost (n := n) (T := T) st Y A g hg_act / τ) :=
          Real.exp_add _ _
      _ ≤ Real.exp (-(2 * η / τ)) * cwExpSum (T := T) η τ st Y A :=
          mul_le_mul_of_nonneg_left hgc_exp (Real.exp_pos _).le
  -- 6. Combine exponential sums across `oldAtoms` and `newRankAtoms ∪ newAvgAtoms`.
  have hatoms_eq : atomIndices reorg.next = oldAtoms ∪ (newRankAtoms ∪ newAvgAtoms) := by
    ext j
    simp only [oldAtoms, newRankAtoms, newAvgAtoms, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      cases hp : (st.recs[reorg.parent j]).isCloud
      · exact Or.inl ⟨hj, rfl⟩
      · by_cases havg : A.cloudRef (A.grp (reorg.parent j)) = .avg
        · exact Or.inr (Or.inr ⟨hj, rfl, havg⟩)
        · exact Or.inr (Or.inl ⟨hj, rfl, havg⟩)
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj_old_new : Disjoint oldAtoms (newRankAtoms ∪ newAvgAtoms) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    rcases Finset.mem_union.mp hj2 with h2 | h2
    · rw [(Finset.mem_filter.mp h2).2.1] at h1; exact Bool.noConfusion h1
    · rw [(Finset.mem_filter.mp h2).2.1] at h1; exact Bool.noConfusion h1
  have hcard_new : ((newRankAtoms ∪ newAvgAtoms).card : ℝ) ≤ (K : ℝ) := by
    have h1 : (newRankAtoms ∪ newAvgAtoms).card ≤ Fintype.card (Fin reorg.next.recs.length) :=
      Finset.card_le_univ _
    rw [Fintype.card_fin] at h1
    exact Nat.cast_le.mpr (h1.trans reorg.next.len_le)
  have hnew_sum :
      (∑ j ∈ newRankAtoms ∪ newAvgAtoms, Real.exp (atomCost (n := n) η reorg.next Y (A'.atomRef j) j / τ)) ≤
      (K : ℝ) * Real.exp (-(2 * η / τ)) * cwExpSum (T := T) η τ st Y A := by
    calc ∑ j ∈ newRankAtoms ∪ newAvgAtoms, Real.exp (atomCost (n := n) η reorg.next Y (A'.atomRef j) j / τ)
        ≤ ∑ _j ∈ newRankAtoms ∪ newAvgAtoms,
            (Real.exp (-(2 * η / τ)) * cwExpSum (T := T) η τ st Y A) :=
          Finset.sum_le_sum hnew_each
      _ = ((newRankAtoms ∪ newAvgAtoms).card : ℝ) *
            (Real.exp (-(2 * η / τ)) * cwExpSum (T := T) η τ st Y A) := by simp
      _ ≤ (K : ℝ) * (Real.exp (-(2 * η / τ)) * cwExpSum (T := T) η τ st Y A) :=
          mul_le_mul_of_nonneg_right hcard_new (mul_nonneg (Real.exp_pos _).le (cwExpSum_pos η τ st Y A).le)
      _ = (K : ℝ) * Real.exp (-(2 * η / τ)) * cwExpSum (T := T) η τ st Y A := by ring
  have hexp_total : cwExpSum (T := T) η τ reorg.next Y A' ≤
      (1 + (K : ℝ) * Real.exp (-(2 * η / τ))) * cwExpSum (T := T) η τ st Y A := by
    unfold cwExpSum
    rw [hatoms_eq, Finset.sum_union hdisj_old_new]
    unfold cwExpSum at hnew_sum
    linarith
  have hS_pos : 0 < cwExpSum (T := T) η τ st Y A := cwExpSum_pos η τ st Y A
  have hfac_pos : 0 < 1 + (K : ℝ) * Real.exp (-(2 * η / τ)) := by positivity
  have hlog_step : Real.log (cwExpSum (T := T) η τ reorg.next Y A') ≤
      Real.log (cwExpSum (T := T) η τ st Y A) + (K : ℝ) * Real.exp (-(2 * η / τ)) := by
    have h1 := Real.log_le_log (cwExpSum_pos η τ reorg.next Y A') hexp_total
    rw [Real.log_mul hfac_pos.ne' hS_pos.ne'] at h1
    have h2 : Real.log (1 + (K : ℝ) * Real.exp (-(2 * η / τ))) ≤ (K : ℝ) * Real.exp (-(2 * η / τ)) := by
      linarith [Real.log_le_sub_one_of_pos hfac_pos]
    linarith
  refine (Psi_CW_le n T hK hKM η τ reorg.next Y A').trans ?_
  rw [← hA]
  unfold cwObj
  have hmul_span : η * groupSpan reorg.next A' ≤ η * groupSpan st A :=
    mul_le_mul_of_nonneg_left hspan_le hη0.le
  have hmul_log : τ * Real.log (cwExpSum (T := T) η τ reorg.next Y A') ≤
      τ * Real.log (cwExpSum (T := T) η τ st Y A) + τ * (K : ℝ) * Real.exp (-(2 * η / τ)) := by
    have h := mul_le_mul_of_nonneg_left hlog_step hτ.le
    linarith
  linarith

/-! ### 5. Real-Tree Test Function `cwTestB` and Multi-Step Lower Bound (CW §3) -/

/-- Active position index type of an assignment `A`: active cloud groups + atoms. -/
abbrev PosIdx {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st) :=
  { g : Fin K // g ∈ activeGroups st A } ⊕ { i : Fin st.recs.length // i ∈ atomIndices st }

/-- Cost `d_p` of an active position `p : PosIdx st A`. -/
noncomputable def posCost {K n M T : ℕ} {η : ℝ} (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) : PosIdx st A → ℝ
  | .inl g => groupCost (n := n) (T := T) st Y A g.1 g.2
  | .inr i => atomCost (n := n) η st Y (A.atomRef i.1) i.1

lemma sum_exp_posCost_eq_cwExpSum {K n M T : ℕ} (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) :
    (∑ p : PosIdx st A, Real.exp (posCost (T := T) st Y A p / τ)) =
      cwExpSum (T := T) η τ st Y A := by
  rw [Fintype.sum_sum_type]
  unfold cwExpSum
  congr 1
  exact Finset.sum_coe_sort (atomIndices st)
    (fun i => Real.exp (atomCost (n := n) η st Y (A.atomRef i) i / τ))

/-- Boltzmann weights `λ_p = exp(d_p / τ) / cwExpSum A` on `PosIdx st A`. -/
noncomputable def posWeights {K n M T : ℕ} (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) : Simplex (PosIdx st A) where
  val p := Real.exp (posCost (T := T) st Y A p / τ) / cwExpSum (T := T) η τ st Y A
  nonneg _ := div_nonneg (Real.exp_pos _).le (cwExpSum_pos η τ st Y A).le
  sum_eq_one := by
    rw [← Finset.sum_div, sum_exp_posCost_eq_cwExpSum, div_self (cwExpSum_pos η τ st Y A).ne']

/-- Minimum barrier slope `q_G = min_{i ∈ G} q_deriv η (s_i - r_k)` inside an active rank group `g`. -/
noncomputable def groupMinSlope {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st)
    (g : Fin K) (hg : g ∈ activeGroups st A) (k : Fin M) : ℝ :=
  (groupMembers st A g).inf' (Finset.mem_filter.mp hg).2
    (fun i => q_deriv η ((st.recs[i]).rate - Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)))

lemma groupMinSlope_bounds {K n M : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (st : GameState K) (A : CWAssign K n M η st)
    (g : Fin K) (hg : g ∈ activeGroups st A) (k : Fin M) :
    1 ≤ groupMinSlope st A g hg k ∧ groupMinSlope st A g hg k ≤ 1 / η := by
  unfold groupMinSlope
  constructor
  · rw [Finset.le_inf'_iff]
    intro i _
    exact (q_deriv_bounds hη0 hη1 _).1
  · obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hg).2
    exact (Finset.inf'_le _ hi₀).trans (q_deriv_bounds hη0 hη1 _).2

lemma groupMinSlope_le_member {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st)
    (g : Fin K) (hg : g ∈ activeGroups st A) (k : Fin M)
    {i : Fin st.recs.length} (hi : i ∈ groupMembers st A g) :
    groupMinSlope st A g hg k ≤
      q_deriv η ((st.recs[i]).rate - Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)) :=
  Finset.inf'_le _ hi

/-- Extended price `q_p ∈ [1, ∞]` assigned to each active position `p : PosIdx st A` (CW §3). -/
noncomputable def posPrice {K n M : ℕ} {η : ℝ} (st : GameState K) (A : CWAssign K n M η st) :
    PosIdx st A → ExtPrice
  | .inl g =>
      match A.cloudRef g.1 with
      | .rank k => .finite (groupMinSlope st A g.1 g.2 k)
      | .avg => .infty
  | .inr _ => .finite 1

lemma posPrice_valid {K n M : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (st : GameState K) (A : CWAssign K n M η st) (p : PosIdx st A) :
    (posPrice st A p).Valid := by
  cases p with
  | inl g =>
    simp only [posPrice]
    cases h : A.cloudRef g.1 with
    | rank k => exact (groupMinSlope_bounds hη0 hη1 st A g.1 g.2 k).1
    | avg => trivial
  | inr _ => exact le_rfl

/-- Per-position real-tree test functional `B_p(ζ)` (CW §3). -/
noncomputable def posTestB {K n M T : ℕ} {η : ℝ} (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) : PosIdx st A → (Fin M → ℝ) → ℝ
  | .inl g, ζ =>
      match A.cloudRef g.1 with
      | .rank k =>
          let q := groupMinSlope st A g.1 g.2 k
          (q / (n : ℝ)) * Real.log
            ((1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m / q))
      | .avg =>
          (1 / (T : ℝ)) * ∑ m ∈ topSet Y T, ζ m
  | .inr i, ζ =>
      match A.atomRef i.1 with
      | .rank k =>
          (1 / (n : ℝ)) * Real.log
            ((1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m))
      | .direct j => ζ j

/-- Weighted real-tree test function `B(ζ) = ∑_p λ_p B_p(ζ)` (CW §3). -/
noncomputable def cwTestB {K n M T : ℕ} (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) (ζ : Fin M → ℝ) : ℝ :=
  ∑ p : PosIdx st A, posWeights (T := T) η τ st Y A p * posTestB (T := T) st Y A p ζ

lemma posTestB_zero {K n M T : ℕ} {η : ℝ} (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) (p : PosIdx st A) :
    posTestB (T := T) st Y A p (fun _ => 0) = 0 := by
  cases p with
  | inl g =>
    simp only [posTestB]
    cases A.cloudRef g.1 with
    | rank k =>
      have hkpos : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k.1)
      simp only [mul_zero, zero_div, Real.exp_zero, Finset.sum_const, topSet_card Y k.2, nsmul_eq_mul,
        mul_one, one_div_mul_cancel hkpos.ne', Real.log_one, mul_zero]
    | avg => simp
  | inr i =>
    simp only [posTestB]
    cases A.atomRef i.1 with
    | rank k =>
      have hkpos : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k.1)
      simp only [mul_zero, Real.exp_zero, Finset.sum_const, topSet_card Y k.2, nsmul_eq_mul,
        mul_one, one_div_mul_cancel hkpos.ne', Real.log_one, mul_zero]
    | direct _ => rfl

lemma cwTestB_zero {K n M T : ℕ} (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) :
    cwTestB (T := T) η τ st Y A (fun _ => 0) = 0 := by
  unfold cwTestB
  simp [posTestB_zero]

lemma posTestB_bounds {K n M T : ℕ} (hn : 0 < n) (hT1 : 1 ≤ T) (hTM : T ≤ M)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (st : GameState K) (Y : Fin M → ℝ) (A : CWAssign K n M η st)
    (p : PosIdx st A) {B : ℝ} (_hB : 0 ≤ B) {ζ : Fin M → ℝ}
    (hζ : ∀ m, -B ≤ ζ m ∧ ζ m ≤ 0) :
    -B ≤ posTestB (T := T) st Y A p ζ ∧ posTestB (T := T) st Y A p ζ ≤ 0 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrank_bd : ∀ (k : Fin M) (q : ℝ), 0 < q →
      -B ≤ (q / (n : ℝ)) * Real.log
          ((1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m / q)) ∧
      (q / (n : ℝ)) * Real.log
          ((1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m / q)) ≤ 0 := by
    intro k q hq
    have hkpos : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k.1)
    have hlo : Real.exp ((n : ℝ) * (-B) / q) ≤
        (1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m / q) := by
      calc Real.exp ((n : ℝ) * (-B) / q)
          = (1 / ((k.1 + 1 : ℕ) : ℝ)) * (((topSet Y (k.1 + 1)).card : ℝ) * Real.exp ((n : ℝ) * (-B) / q)) := by
            rw [topSet_card Y k.2]; field_simp [hkpos.ne']
        _ = (1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ _m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * (-B) / q) := by simp
        _ ≤ (1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m / q) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum; intro m _
            apply Real.exp_le_exp.mpr
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hζ m).1 hnR.le) hq.le
    have hhi : (1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m / q) ≤ 1 := by
      calc (1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m / q)
          ≤ (1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ _m ∈ topSet Y (k.1 + 1), (1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum; intro m _
            exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos hnR.le (hζ m).2) hq.le)
        _ = 1 := by rw [Finset.sum_const, topSet_card Y k.2, nsmul_eq_mul, mul_one, one_div_mul_cancel hkpos.ne']
    have hpos_avg : 0 < (1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m / q) :=
      lt_of_lt_of_le (Real.exp_pos _) hlo
    constructor
    · have hlog := Real.log_le_log (Real.exp_pos _) hlo
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ q / (n : ℝ) by positivity)
      have hcancel : q / (n : ℝ) * ((n : ℝ) * (-B) / q) = -B := by field_simp [hnR.ne', hq.ne']
      linarith
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos hpos_avg.le hhi)
  cases p with
  | inl g =>
    simp only [posTestB]
    cases A.cloudRef g.1 with
    | rank k =>
      exact hrank_bd k (groupMinSlope st A g.1 g.2 k)
        (lt_of_lt_of_le zero_lt_one (groupMinSlope_bounds hη0 hη1 st A g.1 g.2 k).1)
    | avg =>
      constructor
      · calc -B = (1 / (T : ℝ)) * (((topSet Y T).card : ℝ) * (-B)) := by
              rw [topSet_card Y hTM]; field_simp [hTpos.ne']
          _ = (1 / (T : ℝ)) * ∑ _m ∈ topSet Y T, (-B) := by simp
          _ ≤ (1 / (T : ℝ)) * ∑ m ∈ topSet Y T, ζ m :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => (hζ m).1)) (by positivity)
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (Finset.sum_nonpos (fun m _ => (hζ m).2))
  | inr i =>
    simp only [posTestB]
    cases A.atomRef i.1 with
    | rank k =>
      have h := hrank_bd k 1 zero_lt_one
      simpa only [div_one] using h
    | direct j => exact hζ j

/-- Single-step increment identity for `posTestB`: for ANY encoder input `a : Fin M → X` and
    current displacement `ζ : Fin M → ℝ`, there exists `π_p : Simplex X` (independent of `y`)
    such that `posTestB p (ζ + log W(a ·, y)/n) - posTestB p ζ = (1/n) * ellExt W π_p (posPrice p) y`. -/
lemma posTestB_one_step_ident {X Yt : Type*} [Fintype X] [DecidableEq X] [Fintype Yt]
    (W : DMC X Yt) (hpos : W.IsStrictlyPositive)
    {K n M T : ℕ} (hn : 0 < n) (hT1 : 1 ≤ T) (hTM : T ≤ M)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (st : GameState K) (Y : Fin M → ℝ) (A : CWAssign K n M η st)
    (a : Fin M → X) (ζ : Fin M → ℝ) (p : PosIdx st A) :
    ∃ π : Simplex X, ∀ y : Yt,
      posTestB (T := T) st Y A p (fun m => ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) -
        posTestB (T := T) st Y A p ζ =
      (1 / (n : ℝ)) * ellExt W π (posPrice st A p) y := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Helper for any rank test set `A_k` and finite price `q > 0`.
  have hrank_step : ∀ (k : Fin M) (q : ℝ), 0 < q →
      ∃ π : Simplex X, ∀ y : Yt,
        (q / (n : ℝ)) * Real.log ((1 / ((k.1 + 1 : ℕ) : ℝ)) *
          ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * (ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) / q)) -
        (q / (n : ℝ)) * Real.log ((1 / ((k.1 + 1 : ℕ) : ℝ)) *
          ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m / q)) =
        (1 / (n : ℝ)) * ell W π q y := by
    intro k q hq
    let Ak := topSet Y (k.1 + 1)
    have hAk_ne : Ak.Nonempty := Finset.card_pos.mp (by rw [topSet_card Y k.2]; omega)
    let Z : ℝ := ∑ m ∈ Ak, Real.exp ((n : ℝ) * ζ m / q)
    have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) hAk_ne
    let π : Simplex X :=
      { val := fun x => (∑ m ∈ Ak, if a m = x then Real.exp ((n : ℝ) * ζ m / q) else 0) / Z
        nonneg := fun x => div_nonneg
          (Finset.sum_nonneg (fun m _ => by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]))
          hZ_pos.le
        sum_eq_one := by
          rw [← Finset.sum_div, Finset.sum_comm]
          have hinner : ∀ m ∈ Ak, (∑ x : X, if a m = x then Real.exp ((n : ℝ) * ζ m / q) else 0) =
              Real.exp ((n : ℝ) * ζ m / q) := by
            intro m _
            rw [Finset.sum_eq_single (a m)]
            · simp
            · intro x _ hx; simp [Ne.symm hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl hinner]
          exact div_self hZ_pos.ne' }
    refine ⟨π, ?_⟩
    intro y
    have hkpos : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k.1)
    have hsum_eq : (∑ m ∈ Ak, Real.exp ((n : ℝ) * (ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) / q)) =
        Z * ∑ x : X, π x * (W.prob x y) ^ (1 / q) := by
      have hterm : ∀ m ∈ Ak, Real.exp ((n : ℝ) * (ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) / q) =
          Real.exp ((n : ℝ) * ζ m / q) * (W.prob (a m) y) ^ (1 / q) := by
        intro m _
        have harg : (n : ℝ) * (ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) / q =
            (n : ℝ) * ζ m / q + Real.log (W.prob (a m) y) * (1 / q) := by
          field_simp [hnR.ne', hq.ne']
        rw [harg, Real.exp_add, Real.rpow_def_of_pos (hpos (a m) y)]
      rw [Finset.sum_congr rfl hterm]
      have hrhs : Z * ∑ x : X, π x * (W.prob x y) ^ (1 / q) =
          ∑ x : X, ∑ m ∈ Ak, (if a m = x then Real.exp ((n : ℝ) * ζ m / q) * (W.prob x y) ^ (1 / q) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        dsimp [π]
        rw [← mul_assoc, mul_div_cancel₀ _ hZ_pos.ne', Finset.sum_mul]
        apply Finset.sum_congr rfl; intro m _
        split_ifs <;> ring
      rw [hrhs, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.sum_eq_single (a m)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hS_pos : 0 < ∑ x : X, π x * (W.prob x y) ^ (1 / q) :=
      sum_pi_rpow_pos W π (fun x => hpos x y) (1 / q)
    have hA_eq : (1 / ((k.1 + 1 : ℕ) : ℝ)) *
        (∑ m ∈ Ak, Real.exp ((n : ℝ) * (ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) / q)) =
        ((1 / ((k.1 + 1 : ℕ) : ℝ)) * Z) * (∑ x : X, π x * (W.prob x y) ^ (1 / q)) := by
      rw [hsum_eq]; ring
    rw [show topSet Y (k.1 + 1) = Ak from rfl, hA_eq,
      Real.log_mul (by positivity) hS_pos.ne']
    unfold ell
    have hEq : q / (n : ℝ) * (Real.log (1 / ((k.1 + 1 : ℕ) : ℝ) * Z) +
          Real.log (∑ x : X, π x * (W.prob x y) ^ (1 / q))) -
        q / (n : ℝ) * Real.log (1 / ((k.1 + 1 : ℕ) : ℝ) * Z) =
        1 / (n : ℝ) * (q * Real.log (∑ x : X, π x * (W.prob x y) ^ (1 / q))) := by ring
    exact hEq
  cases p with
  | inl g =>
    simp only [posTestB, posPrice]
    cases href : A.cloudRef g.1 with
    | rank k =>
      exact hrank_step k (groupMinSlope st A g.1 g.2 k)
        (lt_of_lt_of_le zero_lt_one (groupMinSlope_bounds hη0 hη1 st A g.1 g.2 k).1)
    | avg =>
      let AT := topSet Y T
      let π : Simplex X :=
        { val := fun x => (∑ m ∈ AT, if a m = x then (1 : ℝ) else 0) / (T : ℝ)
          nonneg := fun x => div_nonneg
            (Finset.sum_nonneg (fun m _ => by split_ifs <;> norm_num)) hTpos.le
          sum_eq_one := by
            rw [← Finset.sum_div, Finset.sum_comm]
            have hinner : ∀ m ∈ AT, (∑ x : X, if a m = x then (1 : ℝ) else 0) = 1 := by
              intro m _
              rw [Finset.sum_eq_single (a m)]
              · simp
              · intro x _ hx; simp [Ne.symm hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, topSet_card Y hTM, nsmul_eq_mul,
              mul_one, div_self hTpos.ne'] }
      refine ⟨π, ?_⟩
      intro y
      have hdiff : (1 / (T : ℝ)) * ∑ m ∈ AT, (ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) -
          (1 / (T : ℝ)) * ∑ m ∈ AT, ζ m =
          (1 / (n : ℝ)) * ((1 / (T : ℝ)) * ∑ m ∈ AT, Real.log (W.prob (a m) y)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]; ring
      change (1 / (T : ℝ)) * ∑ m ∈ AT, (ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) -
          (1 / (T : ℝ)) * ∑ m ∈ AT, ζ m = _
      rw [hdiff]
      congr 1
      unfold ellExt ell_inf
      have hrhs : ∑ x : X, π x * Real.log (W.prob x y) =
          (1 / (T : ℝ)) * ∑ x : X, ∑ m ∈ AT, if a m = x then Real.log (W.prob x y) else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        dsimp [π]
        rw [div_eq_mul_inv, mul_comm _ (T : ℝ)⁻¹, mul_assoc, one_div, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl; intro m _
        split_ifs <;> ring
      rw [hrhs, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.sum_eq_single (a m)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
  | inr i =>
    simp only [posTestB, posPrice]
    cases A.atomRef i.1 with
    | rank k =>
      obtain ⟨π, hπ⟩ := hrank_step k 1 zero_lt_one
      refine ⟨π, ?_⟩
      intro y
      have hy := hπ y
      simpa only [div_one, ellExt] using hy
    | direct j =>
      refine ⟨Simplex.pure (a j), ?_⟩
      intro y
      dsimp only [ellExt]
      rw [ell_pure W (a j) one_ne_zero (hpos (a j) y)]
      ring

/-- CW §3 single-step real-tree lower bound: `B(ζ) + (1/n) * H_* ≤ T_n B ζ`. -/
lemma T_n_cwTestB_step {X Yt : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Yt] [Nonempty Yt]
    (W : DMC X Yt) (hpos : W.IsStrictlyPositive)
    {K n M T : ℕ} (hn : 0 < n) (hT1 : 1 ≤ T) (hTM : T ≤ M)
    {η τ : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (st : GameState K) (Y : Fin M → ℝ) (A : CWAssign K n M η st) (ζ : Fin M → ℝ) :
    cwTestB (T := T) η τ st Y A ζ +
        (1 / (n : ℝ)) * H_star W (posWeights (T := T) η τ st Y A) (posPrice st A) ≤
      T_n W n M (cwTestB (T := T) η τ st Y A) ζ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold T_n
  rw [Finset.le_inf'_iff]
  intro a _
  have hstep_ex : ∀ p : PosIdx st A, ∃ π : Simplex X, ∀ y : Yt,
      posTestB (T := T) st Y A p (fun m => ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) -
        posTestB (T := T) st Y A p ζ =
      (1 / (n : ℝ)) * ellExt W π (posPrice st A p) y :=
    fun p => posTestB_one_step_ident W hpos hn hT1 hTM hη0 hη1 st Y A a ζ p
  choose pis hpis using hstep_ex
  have hB_next : ∀ y : Yt,
      cwTestB (T := T) η τ st Y A (fun m => ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) =
      cwTestB (T := T) η τ st Y A ζ +
        (1 / (n : ℝ)) * ∑ p : PosIdx st A,
          posWeights (T := T) η τ st Y A p * ellExt W (pis p) (posPrice st A p) y := by
    intro y
    unfold cwTestB
    have hterm : ∀ p : PosIdx st A,
        posWeights (T := T) η τ st Y A p *
          posTestB (T := T) st Y A p (fun m => ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) =
        posWeights (T := T) η τ st Y A p * posTestB (T := T) st Y A p ζ +
          (1 / (n : ℝ)) * (posWeights (T := T) η τ st Y A p * ellExt W (pis p) (posPrice st A p) y) := by
      intro p
      have hp := hpis p y
      have h1 : posTestB (T := T) st Y A p (fun m => ζ m + Real.log (W.prob (a m) y) / (n : ℝ)) =
          posTestB (T := T) st Y A p ζ + (1 / (n : ℝ)) * ellExt W (pis p) (posPrice st A p) y := by linarith
      rw [h1]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_fac : (∑ y : Yt, Real.exp ((n : ℝ) *
        cwTestB (T := T) η τ st Y A (fun m => ζ m + Real.log (W.prob (a m) y) / (n : ℝ)))) =
      Real.exp ((n : ℝ) * cwTestB (T := T) η τ st Y A ζ) *
        ∑ y : Yt, Real.exp (∑ p : PosIdx st A,
          posWeights (T := T) η τ st Y A p * ellExt W (pis p) (posPrice st A p) y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [hB_next y, mul_add, ← mul_assoc, mul_one_div_cancel hnR.ne', one_mul, Real.exp_add]
  rw [hsum_fac, Real.log_mul (Real.exp_pos _).ne'
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_exp]
  have hmul_cancel : (1 / (n : ℝ)) * ((n : ℝ) * cwTestB (T := T) η τ st Y A ζ +
      multiLogSumExp W (posWeights (T := T) η τ st Y A) (posPrice st A) pis) =
      cwTestB (T := T) η τ st Y A ζ +
        (1 / (n : ℝ)) * multiLogSumExp W (posWeights (T := T) η τ st Y A) (posPrice st A) pis := by
    field_simp [hnR.ne']
  change _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * cwTestB (T := T) η τ st Y A ζ +
      multiLogSumExp W (posWeights (T := T) η τ st Y A) (posPrice st A) pis)
  rw [hmul_cancel]
  have hH := H_star_le_multiLogSumExp W hpos (posWeights (T := T) η τ st Y A)
    (posPrice_valid hη0 hη1 st A) pis
  have hmul := mul_le_mul_of_nonneg_left hH (show 0 ≤ 1 / (n : ℝ) by positivity)
  linarith

/-- CW §3 Eq. (2): `(d / n) * H_* ≤ (T_n^[d] B)(0)`. -/
lemma T_n_iter_cwTestB_zero {X Yt : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Yt] [Nonempty Yt]
    (W : DMC X Yt) (hpos : W.IsStrictlyPositive)
    {K n M T : ℕ} (hn : 0 < n) (hT1 : 1 ≤ T) (hTM : T ≤ M)
    {η τ : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (st : GameState K) (Y : Fin M → ℝ) (A : CWAssign K n M η st) (d : ℕ) :
    ((d : ℝ) / (n : ℝ)) * H_star W (posWeights (T := T) η τ st Y A) (posPrice st A) ≤
      (T_n W n M)^[d] (cwTestB (T := T) η τ st Y A) (fun _ => 0) := by
  set B := cwTestB (T := T) η τ st Y A
  set H := H_star W (posWeights (T := T) η τ st Y A) (posPrice st A)
  have hall : ∀ (k : ℕ) (ζ : Fin M → ℝ), B ζ + ((k : ℝ) / (n : ℝ)) * H ≤ (T_n W n M)^[k] B ζ := by
    intro k
    induction k with
    | zero => intro ζ; simp
    | succ k ih =>
      intro ζ
      rw [Function.iterate_succ_apply']
      have hmono := T_n_mono W hn ih ζ
      rw [T_n_add_const W hn B (((k : ℝ) / (n : ℝ)) * H) ζ] at hmono
      have hstep := T_n_cwTestB_step (τ := τ) W hpos hn hT1 hTM hη0 hη1 st Y A ζ
      have hcast : ((k + 1 : ℕ) : ℝ) / (n : ℝ) = (k : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
        push_cast; ring
      rw [hcast]
      linarith
  have h0 := hall d (fun _ => 0)
  rw [show B (fun _ => 0) = 0 from cwTestB_zero η τ st Y A, zero_add] at h0
  exact h0

/-- Iterated translation equivariance of `T_n`. -/
lemma T_n_iter_add_const {X Yt : Type*} [Fintype X] [Nonempty X] [Fintype Yt] [Nonempty Yt]
    (W : DMC X Yt) {n M : ℕ} (hn : 0 < n) (U : (Fin M → ℝ) → ℝ) (c : ℝ) :
    ∀ d v, (T_n W n M)^[d] (fun u => U u + c) v = (T_n W n M)^[d] U v + c
  | 0, _ => rfl
  | d + 1, v => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (T_n W n M)^[d] (fun u => U u + c) = fun u => (T_n W n M)^[d] U u + c :=
      funext (T_n_iter_add_const W hn U c d)
    rw [hfun, T_n_add_const W hn _ c v]

/-- Argument-shift equivariance of `T_n^[d]`: `(T_n^[d] (U (Y + ·)))(0) = (T_n^[d] U)(Y)`. -/
lemma T_n_iter_shift_arg {X Yt : Type*} [Fintype X] [Nonempty X] [Fintype Yt] [Nonempty Yt]
    (W : DMC X Yt) {n M : ℕ} (U : (Fin M → ℝ) → ℝ) (Y : Fin M → ℝ) :
    ∀ d v, (T_n W n M)^[d] (fun ζ => U (fun m => Y m + ζ m)) v =
      (T_n W n M)^[d] U (fun m => Y m + v m)
  | 0, _ => rfl
  | d + 1, v => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (T_n W n M)^[d] (fun ζ => U (fun m => Y m + ζ m)) =
        fun ζ => (T_n W n M)^[d] U (fun m => Y m + ζ m) :=
      funext (T_n_iter_shift_arg W U Y d)
    rw [hfun]
    change Finset.univ.inf' Finset.univ_nonempty (fun a : Fin M → X =>
        (1 / (n : ℝ)) * Real.log (∑ y : Yt, Real.exp ((n : ℝ) *
          (T_n W n M)^[d] U (fun m => Y m + (v m + Real.log (W.prob (a m) y) / (n : ℝ)))))) =
      Finset.univ.inf' Finset.univ_nonempty (fun a : Fin M → X =>
        (1 / (n : ℝ)) * Real.log (∑ y : Yt, Real.exp ((n : ℝ) *
          (T_n W n M)^[d] U (fun m => (Y m + v m) + Real.log (W.prob (a m) y) / (n : ℝ)))))
    congr 1; funext a; congr 1; congr 1
    apply Finset.sum_congr rfl; intro y _
    have harg : (fun m => Y m + (v m + Real.log (W.prob (a m) y) / (n : ℝ))) =
        (fun m => (Y m + v m) + Real.log (W.prob (a m) y) / (n : ℝ)) := by
      funext m; ring
    rw [harg]

/-- Local-box monotonicity of `T_n^[d]`: only displacements in `[-(d/n)*W.L, 0]^M` matter! -/
lemma T_n_iter_mono_box {X Yt : Type*} [Fintype X] [Nonempty X] [Fintype Yt] [Nonempty Yt]
    (W : DMC X Yt) (hpos : W.IsStrictlyPositive) {n M : ℕ} (hn : 0 < n)
    {U₁ U₂ : (Fin M → ℝ) → ℝ} :
    ∀ (d : ℕ) (lo : ℝ),
      (∀ u : Fin M → ℝ, (∀ m, -(lo + (d : ℝ) / (n : ℝ) * W.L) ≤ u m ∧ u m ≤ 0) → U₁ u ≤ U₂ u) →
      ∀ v : Fin M → ℝ, (∀ m, -lo ≤ v m ∧ v m ≤ 0) →
        (T_n W n M)^[d] U₁ v ≤ (T_n W n M)^[d] U₂ v
  | 0, lo, hU, v, hv => by
    simp only [Function.iterate_zero_apply]
    exact hU v (fun m => by simpa using hv m)
  | d + 1, lo, hU, v, hv => by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    unfold T_n
    rw [Finset.le_inf'_iff]
    intro a _
    refine (Finset.inf'_le _ (Finset.mem_univ a)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
    apply Finset.sum_le_sum; intro y _
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hnR.le
    refine T_n_iter_mono_box W hpos hn d (lo + W.L / (n : ℝ)) ?_ _ ?_
    · intro u hu
      apply hU u
      intro m
      have hcast : lo + ((d + 1 : ℕ) : ℝ) / (n : ℝ) * W.L =
          lo + W.L / (n : ℝ) + (d : ℝ) / (n : ℝ) * W.L := by push_cast; ring
      rw [hcast]; exact hu m
    · intro m
      have hlog_lo : -W.L / (n : ℝ) ≤ Real.log (W.prob (a m) y) / (n : ℝ) :=
        div_le_div_of_nonneg_right (W.neg_L_le_log (hpos (a m) y)) hnR.le
      have hlog_hi : Real.log (W.prob (a m) y) / (n : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (W.log_prob_le_zero (a m) y) hnR.le
      have hneg : -(W.L / (n : ℝ)) = -W.L / (n : ℝ) := by ring
      constructor <;> linarith [(hv m).1, (hv m).2]

lemma T_n_iter_mono_dispBox {X Yt : Type*} [Fintype X] [Nonempty X] [Fintype Yt] [Nonempty Yt]
    (W : DMC X Yt) (hpos : W.IsStrictlyPositive) {n M : ℕ} (hn : 0 < n)
    {U₁ U₂ : (Fin M → ℝ) → ℝ} (d : ℕ)
    (hU : ∀ ζ : Fin M → ℝ, (∀ m, -((d : ℝ) / (n : ℝ) * W.L) ≤ ζ m ∧ ζ m ≤ 0) → U₁ ζ ≤ U₂ ζ) :
    (T_n W n M)^[d] U₁ (fun _ => 0) ≤ (T_n W n M)^[d] U₂ (fun _ => 0) :=
  T_n_iter_mono_box W hpos hn d 0 (fun u hu => hU u (fun m => by simpa using hu m))
    (fun _ => 0) (fun _ => by norm_num)

/-! ### 6. Displacement Binning (CW §4) -/

/-- Uniform binning error `ε_n = (1 + (1/η) * ln(⌈L * n⌉ + 1)) / n` valid for every block `d ≤ n`. -/
noncomputable def binErr (L η : ℝ) (n : ℕ) : ℝ :=
  (1 + (1 / η) * Real.log ((Nat.ceil (L * (n : ℝ)) + 1 : ℕ) : ℝ)) / (n : ℝ)

lemma binErr_nonneg {L η : ℝ} (hη0 : 0 < η) (n : ℕ) : 0 ≤ binErr L η n := by
  unfold binErr
  have h1 : (1 : ℝ) ≤ ((Nat.ceil (L * (n : ℝ)) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (Nat.ceil (L * (n : ℝ)))
  have hlog : 0 ≤ Real.log ((Nat.ceil (L * (n : ℝ)) + 1 : ℕ) : ℝ) := Real.log_nonneg h1
  positivity

/-- CW §4 Eq. (3): integer binning of `n * ζ_m` over `topSet Y (k.1 + 1)`. -/
lemma cw_binning {n M d : ℕ} (hn : 0 < n) (hd : d ≤ n)
    {L η q : ℝ} (hL : 0 ≤ L) (_hη0 : 0 < η) (hq1 : 1 ≤ q) (hqP : q ≤ 1 / η)
    (Y ζ : Fin M → ℝ) (hζ : ∀ m, -((d : ℝ) / (n : ℝ) * L) ≤ ζ m ∧ ζ m ≤ 0)
    (k : Fin M) :
    ∃ (k' : Fin M) (a : ℝ),
      k'.1 + 1 ≤ k.1 + 1 ∧
      -((d : ℝ) / (n : ℝ) * L) ≤ a ∧ a ≤ 0 ∧
      rankVal Y (k.1 + 1) (Nat.succ_pos k.1) k.2 + a ≤
        rankVal (fun m => Y m + ζ m) (k'.1 + 1) (Nat.succ_pos k'.1) k'.2 ∧
      (q / (n : ℝ)) * Real.log
        ((1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m / q)) -
          binErr L η n ≤
        a + q * (Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
      0 ≤ q * (Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
      q * (Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        (d : ℝ) / (n : ℝ) * L + binErr L η n := by
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hkpos : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k.1)
  let Ak := topSet Y (k.1 + 1)
  have hAk_card : Ak.card = k.1 + 1 := topSet_card Y k.2
  have hAk_ne : Ak.Nonempty := Finset.card_pos.mp (by omega)
  let Bcnt : ℕ := Nat.ceil (L * (n : ℝ)) + 1
  have hBcnt_pos : 0 < Bcnt := Nat.succ_pos _
  have hBcntR_ge1 : (1 : ℝ) ≤ (Bcnt : ℝ) := Nat.one_le_cast.mpr hBcnt_pos
  have hBcntR_pos : (0 : ℝ) < (Bcnt : ℝ) := by linarith
  let binIdx : Fin M → ℕ := fun m => Nat.floor (-(n : ℝ) * ζ m)
  have hbin_maps : ∀ m ∈ Ak, binIdx m ∈ Finset.range Bcnt := by
    intro m _
    rw [Finset.mem_range]
    have hnn : 0 ≤ -(n : ℝ) * ζ m := mul_nonneg_of_nonpos_of_nonpos (by linarith) (hζ m).2
    have hup : -(n : ℝ) * ζ m ≤ L * (n : ℝ) := by
      have h1 : -(n : ℝ) * ζ m ≤ (d : ℝ) * L := by
        have hm := mul_le_mul_of_nonneg_left (hζ m).1 hnR.le
        have hcancel : (n : ℝ) * -((d : ℝ) / (n : ℝ) * L) = -((d : ℝ) * L) := by
          field_simp [hnR.ne']
        linarith
      have hdR : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hd
      nlinarith
    have hceil : -(n : ℝ) * ζ m ≤ (Nat.ceil (L * (n : ℝ)) : ℝ) := hup.trans (Nat.le_ceil _)
    have hfl : binIdx m ≤ Nat.ceil (L * (n : ℝ)) :=
      Nat.floor_le_of_le (by exact_mod_cast hceil)
    dsimp [Bcnt]; omega
  -- Partition `∑_{m ∈ Ak} exp(n ζ_m / q)` by `binIdx` and pick the heaviest bin `j₀`.
  let binSum : ℕ → ℝ := fun j =>
    ∑ m ∈ Ak.filter (fun m => binIdx m = j), Real.exp ((n : ℝ) * ζ m / q)
  have hpart : ∑ m ∈ Ak, Real.exp ((n : ℝ) * ζ m / q) = ∑ j ∈ Finset.range Bcnt, binSum j :=
    (Finset.sum_fiberwise_of_maps_to hbin_maps _).symm
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
    Finset.exists_max_image (Finset.range Bcnt) binSum (Finset.nonempty_range_iff.mpr hBcnt_pos.ne')
  have htot_le : ∑ m ∈ Ak, Real.exp ((n : ℝ) * ζ m / q) ≤ (Bcnt : ℝ) * binSum j₀ := by
    rw [hpart]
    calc ∑ j ∈ Finset.range Bcnt, binSum j
        ≤ ∑ _j ∈ Finset.range Bcnt, binSum j₀ := Finset.sum_le_sum (fun j hj => hj₀_max j hj)
      _ = (Bcnt : ℝ) * binSum j₀ := by simp
  let S : Finset (Fin M) := Ak.filter (fun m => binIdx m = j₀)
  have htot_pos : 0 < ∑ m ∈ Ak, Real.exp ((n : ℝ) * ζ m / q) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) hAk_ne
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : binSum j₀ = 0 := by dsimp [binSum]; change ∑ m ∈ S, _ = 0; rw [h]; simp
    rw [hz, mul_zero] at htot_le
    linarith
  have hS_sub : S ⊆ Ak := Finset.filter_subset _ _
  have hS_card_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  have hS_card_le : S.card ≤ k.1 + 1 := (Finset.card_le_card hS_sub).trans_eq hAk_card
  let k' : Fin M := ⟨S.card - 1, by omega⟩
  have hk'_val : k'.1 + 1 = S.card := by dsimp [k']; omega
  let a : ℝ := S.inf' hS_ne ζ
  obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_inf' hS_ne ζ
  have ha_eq : a = ζ m₀ := hm₀_eq
  have ha_bd : -((d : ℝ) / (n : ℝ) * L) ≤ a ∧ a ≤ 0 := by
    rw [ha_eq]; exact hζ m₀
  -- Every `m ∈ S` has `ζ m ≤ a + 1 / n`.
  have hS_upper : ∀ m ∈ S, (n : ℝ) * ζ m / q ≤ (n : ℝ) * a / q + 1 / q := by
    intro m hm
    have hb_m : binIdx m = j₀ := (Finset.mem_filter.mp hm).2
    have hb_0 : binIdx m₀ = j₀ := (Finset.mem_filter.mp hm₀_mem).2
    have hnn_m : 0 ≤ -(n : ℝ) * ζ m := mul_nonneg_of_nonpos_of_nonpos (by linarith) (hζ m).2
    have hnn_0 : 0 ≤ -(n : ℝ) * ζ m₀ := mul_nonneg_of_nonpos_of_nonpos (by linarith) (hζ m₀).2
    have hm_lo : (j₀ : ℝ) ≤ -(n : ℝ) * ζ m := by rw [← hb_m]; exact Nat.floor_le hnn_m
    have h0_hi : -(n : ℝ) * ζ m₀ < (j₀ : ℝ) + 1 := by rw [← hb_0]; exact Nat.lt_floor_add_one _
    have hdiff : (n : ℝ) * ζ m ≤ (n : ℝ) * a + 1 := by rw [ha_eq]; linarith
    have hdiv := div_le_div_of_nonneg_right hdiff hqp.le
    rwa [add_div] at hdiv
  have hbinSum_le : binSum j₀ ≤ (S.card : ℝ) * Real.exp ((n : ℝ) * a / q + 1 / q) := by
    calc binSum j₀
        = ∑ m ∈ S, Real.exp ((n : ℝ) * ζ m / q) := rfl
      _ ≤ ∑ _m ∈ S, Real.exp ((n : ℝ) * a / q + 1 / q) :=
          Finset.sum_le_sum (fun m hm => Real.exp_le_exp.mpr (hS_upper m hm))
      _ = (S.card : ℝ) * Real.exp ((n : ℝ) * a / q + 1 / q) := by simp
  -- Take `(q / n) * log` of the bin inequality.
  have havg_le : (1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ Ak, Real.exp ((n : ℝ) * ζ m / q) ≤
      ((Bcnt : ℝ) * ((k'.1 + 1 : ℕ) : ℝ) / ((k.1 + 1 : ℕ) : ℝ)) *
        Real.exp ((n : ℝ) * a / q + 1 / q) := by
    rw [hk'_val]
    have h1 := mul_le_mul_of_nonneg_left (htot_le.trans (mul_le_mul_of_nonneg_left hbinSum_le hBcntR_pos.le))
      (show 0 ≤ 1 / ((k.1 + 1 : ℕ) : ℝ) by positivity)
    have hEq : 1 / ((k.1 + 1 : ℕ) : ℝ) * ((Bcnt : ℝ) * ((S.card : ℝ) * Real.exp ((n : ℝ) * a / q + 1 / q))) =
        ((Bcnt : ℝ) * (S.card : ℝ) / ((k.1 + 1 : ℕ) : ℝ)) * Real.exp ((n : ℝ) * a / q + 1 / q) := by ring
    linarith
  have hk'pos : (0 : ℝ) < ((k'.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k'.1)
  have hlog_main := Real.log_le_log (by positivity) havg_le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_div (by positivity) hkpos.ne',
    Real.log_mul hBcntR_pos.ne' hk'pos.ne',
    Real.log_exp] at hlog_main
  have hmul_qn := mul_le_mul_of_nonneg_left hlog_main (show 0 ≤ q / (n : ℝ) by positivity)
  have hR_eq : q / (n : ℝ) * (Real.log (Bcnt : ℝ) + Real.log ((k'.1 + 1 : ℕ) : ℝ) -
        Real.log ((k.1 + 1 : ℕ) : ℝ) + ((n : ℝ) * a / q + 1 / q)) =
      a + q * (Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)) +
        (1 + q * Real.log (Bcnt : ℝ)) / (n : ℝ) := by
    field_simp [hnR.ne', hqp.ne']; ring
  rw [hR_eq] at hmul_qn
  have herr_le : (1 + q * Real.log (Bcnt : ℝ)) / (n : ℝ) ≤ binErr L η n := by
    unfold binErr
    apply div_le_div_of_nonneg_right _ hnR.le
    have hlogB_nn : 0 ≤ Real.log (Bcnt : ℝ) := Real.log_nonneg hBcntR_ge1
    have hmulq := mul_le_mul_of_nonneg_right hqP hlogB_nn
    linarith
  have hmain_ineq :
      (q / (n : ℝ)) * Real.log ((1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ Ak, Real.exp ((n : ℝ) * ζ m / q)) -
        binErr L η n ≤
      a + q * (Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    linarith
  -- Order-statistic lower bound on `Y + ζ`.
  have hrank_new : rankVal Y (k.1 + 1) (Nat.succ_pos k.1) k.2 + a ≤
      rankVal (fun m => Y m + ζ m) (k'.1 + 1) (Nat.succ_pos k'.1) k'.2 := by
    apply le_rankVal_of_card_le (fun m => Y m + ζ m) (Nat.succ_pos k'.1) k'.2 (S := S)
      (by omega)
    intro m hm
    have hYm := rankVal_le_of_mem_topSet Y (Nat.succ_pos k.1) k.2 (hS_sub hm)
    have hζm : a ≤ ζ m := Finset.inf'_le ζ hm
    linarith
  -- Bounds on `q * (r - r')`.
  have hqdiff_nn : 0 ≤ q * (Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    apply mul_nonneg hqp.le
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_right _ hnR.le
    exact Real.log_le_log hk'pos (Nat.cast_le.mpr (by omega))
  have hBp_lb : -((d : ℝ) / (n : ℝ) * L) ≤
      (q / (n : ℝ)) * Real.log ((1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ Ak, Real.exp ((n : ℝ) * ζ m / q)) := by
    have hlo : Real.exp ((n : ℝ) * (-((d : ℝ) / (n : ℝ) * L)) / q) ≤
        (1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ Ak, Real.exp ((n : ℝ) * ζ m / q) := by
      calc Real.exp ((n : ℝ) * (-((d : ℝ) / (n : ℝ) * L)) / q)
          = (1 / ((k.1 + 1 : ℕ) : ℝ)) * ((Ak.card : ℝ) * Real.exp ((n : ℝ) * (-((d : ℝ) / (n : ℝ) * L)) / q)) := by
            rw [hAk_card]; field_simp [hkpos.ne']
        _ = (1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ _m ∈ Ak, Real.exp ((n : ℝ) * (-((d : ℝ) / (n : ℝ) * L)) / q) := by simp
        _ ≤ (1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ Ak, Real.exp ((n : ℝ) * ζ m / q) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum; intro m _
            apply Real.exp_le_exp.mpr
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hζ m).1 hnR.le) hqp.le
    have hlog := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ q / (n : ℝ) by positivity)
    have hcancel : q / (n : ℝ) * ((n : ℝ) * (-((d : ℝ) / (n : ℝ) * L)) / q) = -((d : ℝ) / (n : ℝ) * L) := by
      field_simp [hnR.ne', hqp.ne']
    linarith
  have hqdiff_hi : q * (Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      (d : ℝ) / (n : ℝ) * L + binErr L η n := by
    linarith [ha_bd.2, hBp_lb, hmain_ineq]
  exact ⟨k', a, by omega, ha_bd.1, ha_bd.2, hrank_new, hmain_ineq, hqdiff_nn, hqdiff_hi⟩

/-- Non-dependent chosen binning outcome `(k', a)` from `cw_binning`. -/
noncomputable def binResult {n M d : ℕ} (hn : 0 < n) (hd : d ≤ n)
    {L η q : ℝ} (hL : 0 ≤ L) (hη0 : 0 < η) (hq1 : 1 ≤ q) (hqP : q ≤ 1 / η)
    (Y ζ : Fin M → ℝ) (hζ : ∀ m, -((d : ℝ) / (n : ℝ) * L) ≤ ζ m ∧ ζ m ≤ 0)
    (k : Fin M) : Fin M × ℝ :=
  let h := cw_binning hn hd hL hη0 hq1 hqP Y ζ hζ k
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

lemma binResult_spec {n M d : ℕ} (hn : 0 < n) (hd : d ≤ n)
    {L η q : ℝ} (hL : 0 ≤ L) (hη0 : 0 < η) (hq1 : 1 ≤ q) (hqP : q ≤ 1 / η)
    (Y ζ : Fin M → ℝ) (hζ : ∀ m, -((d : ℝ) / (n : ℝ) * L) ≤ ζ m ∧ ζ m ≤ 0)
    (k : Fin M) :
    let p := binResult hn hd hL hη0 hq1 hqP Y ζ hζ k
    p.1.1 + 1 ≤ k.1 + 1 ∧
    -((d : ℝ) / (n : ℝ) * L) ≤ p.2 ∧ p.2 ≤ 0 ∧
    rankVal Y (k.1 + 1) (Nat.succ_pos k.1) k.2 + p.2 ≤
      rankVal (fun m => Y m + ζ m) (p.1.1 + 1) (Nat.succ_pos p.1.1) p.1.2 ∧
    (q / (n : ℝ)) * Real.log
      ((1 / ((k.1 + 1 : ℕ) : ℝ)) * ∑ m ∈ topSet Y (k.1 + 1), Real.exp ((n : ℝ) * ζ m / q)) -
        binErr L η n ≤
      p.2 + q * (Real.log ((p.1.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
    0 ≤ q * (Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((p.1.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
    q * (Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((p.1.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      (d : ℝ) / (n : ℝ) * L + binErr L η n :=
  Classical.choose_spec (Classical.choose_spec (cw_binning hn hd hL hη0 hq1 hqP Y ζ hζ k))

/-! ### 7. Per-Position Drift, Update Drift (CW §5–§6), and One-Block Propagation -/

/-- `Q`-averaged log-ratio Lipschitz bound on `f_price`. -/
lemma abs_f_price_sub_le_log_ratio {X Yt : Type*} [Fintype X] [Nonempty X] [Fintype Yt]
    (W : DMC X Yt) (hpos : W.IsStrictlyPositive) (π : Simplex X) (Q : Simplex Yt)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    |f_price W π Q q₁ - f_price W π Q q₂| ≤ W.L * |Real.log (q₁ / q₂)| := by
  unfold f_price
  rw [← Finset.sum_sub_distrib]
  calc |∑ y : Yt, (Q y * ell W π q₁ y - Q y * ell W π q₂ y)|
      = |∑ y : Yt, Q y * (ell W π q₁ y - ell W π q₂ y)| := by
        congr 1; apply Finset.sum_congr rfl; intro y _; ring
    _ ≤ ∑ y : Yt, |Q y * (ell W π q₁ y - ell W π q₂ y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : Yt, Q y * (W.L * |Real.log (q₁ / q₂)|) := by
        apply Finset.sum_le_sum; intro y _
        rw [abs_mul, abs_of_nonneg (Q.nonneg y)]
        exact mul_le_mul_of_nonneg_left (abs_ell_sub_ell_le_log_ratio W hpos π y hq₁ hq₂) (Q.nonneg y)
    _ = W.L * |Real.log (q₁ / q₂)| := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]

/-- Extract cloud update equation from `UpdateMove.valid` without local `simp_all`. -/
lemma UpdateMove.cloud_parent_valid {X Yt : Type*} [Fintype X] [Nonempty X] [Fintype Yt]
    {W : DMC X Yt} {K : ℕ} {h : ℝ} {st : GameState K} {assign : MinAssign X st}
    (upd : UpdateMove W K h st assign) (j : Fin upd.next.recs.length)
    (hc : (upd.next.recs[j]).isCloud = true) :
    (st.recs[upd.parent j]).isCloud = true ∧
    0 ≤ upd.spend j ∧ upd.spend j ≤ W.L ∧
    (upd.next.recs[j]).score =
      (st.recs[upd.parent j]).score + h * F_gain W (assign.cloudDist (upd.parent j)) upd.Q (upd.spend j) ∧
    (upd.next.recs[j]).rate = (st.recs[upd.parent j]).rate - h * upd.spend j := by
  have hv := upd.valid j
  cases h1 : upd.next.recs[j] with
  | cloud x' s' =>
    cases h0 : st.recs[upd.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv
      exact ⟨rfl, hv.1, hv.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
    | atom _ => simp only [h1, h0] at hv
  | atom _ => rw [h1] at hc; exact Bool.noConfusion hc

/-- Extract atom update equation from `UpdateMove.valid` without local `simp_all`. -/
lemma UpdateMove.atom_parent_valid {X Yt : Type*} [Fintype X] [Nonempty X] [Fintype Yt]
    {W : DMC X Yt} {K : ℕ} {h : ℝ} {st : GameState K} {assign : MinAssign X st}
    (upd : UpdateMove W K h st assign) (j : Fin upd.next.recs.length)
    (ha : (upd.next.recs[j]).isCloud = false) :
    (st.recs[upd.parent j]).isCloud = false ∧
    (upd.next.recs[j]).score =
      (st.recs[upd.parent j]).score +
        h * ∑ y : Yt, upd.Q y * Real.log (W.prob (assign.atomInput (upd.parent j)) y) := by
  have hv := upd.valid j
  cases h1 : upd.next.recs[j] with
  | cloud _ _ => rw [h1] at ha; exact Bool.noConfusion ha
  | atom x' =>
    cases h0 : st.recs[upd.parent j] with
    | cloud _ _ => simp only [h1, h0] at hv
    | atom x =>
      simp only [h1, h0] at hv
      exact ⟨rfl, hv⟩

/-- Per-position expected log-likelihood gain `A_p(Q) = ∑_y Q(y) ellExt W (pis p) (posPrice p) y`. -/
noncomputable def posGain {X Yt : Type*} [Fintype X] [Fintype Yt]
    (W : DMC X Yt) {K n M : ℕ} {η : ℝ} {st : GameState K} {A : CWAssign K n M η st}
    (pis : PosIdx st A → Simplex X) (Q : Simplex Yt) (p : PosIdx st A) : ℝ :=
  ∑ y : Yt, Q y * ellExt W (pis p) (posPrice st A p) y

/-- Weighted expected gain `A(Q) = ∑_p λ_p A_p(Q)`. -/
noncomputable def totalGain {X Yt : Type*} [Fintype X] [Fintype Yt]
    (W : DMC X Yt) {K n M T : ℕ} (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) (pis : PosIdx st A → Simplex X) (Q : Simplex Yt) : ℝ :=
  ∑ p : PosIdx st A, posWeights (T := T) η τ st Y A p * posGain W pis Q p

lemma posGain_bounds {X Yt : Type*} [Fintype X] [Nonempty X] [Fintype Yt]
    (W : DMC X Yt) (hpos : W.IsStrictlyPositive)
    {K n M : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {st : GameState K} {A : CWAssign K n M η st}
    (pis : PosIdx st A → Simplex X) (Q : Simplex Yt) (p : PosIdx st A) :
    -W.L ≤ posGain W pis Q p ∧ posGain W pis Q p ≤ 0 := by
  unfold posGain
  have hval := posPrice_valid hη0 hη1 st A p
  constructor
  · calc -W.L = ∑ y : Yt, Q y * (-W.L) := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]
      _ ≤ ∑ y : Yt, Q y * ellExt W (pis p) (posPrice st A p) y :=
          Finset.sum_le_sum (fun y _ =>
            mul_le_mul_of_nonneg_left (ellExt_bounds W hpos (pis p) hval y).1 (Q.nonneg y))
  · exact Finset.sum_nonpos (fun y _ =>
      mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y) (ellExt_bounds W hpos (pis p) hval y).2)

lemma entropy_add_totalGain_le {X Yt : Type*} [Fintype X] [Fintype Yt] [Nonempty Yt]
    (W : DMC X Yt) {K n M T : ℕ} (η τ : ℝ) (st : GameState K) (Y : Fin M → ℝ)
    (A : CWAssign K n M η st) (pis : PosIdx st A → Simplex X) (Q : Simplex Yt) :
    entropy Q + totalGain (T := T) W η τ st Y A pis Q ≤
      multiLogSumExp W (posWeights (T := T) η τ st Y A) (posPrice st A) pis := by
  have hswap : totalGain (T := T) W η τ st Y A pis Q =
      ∑ y : Yt, Q y * (∑ p : PosIdx st A, posWeights (T := T) η τ st Y A p *
        ellExt W (pis p) (posPrice st A p) y) := by
    unfold totalGain posGain
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro p _; ring
  rw [hswap]
  exact multiLogSumExp_gibbs_le W (posWeights (T := T) η τ st Y A) (posPrice st A) pis Q

/-- Per-position extra error term in CW §5 Eq. (4). -/
noncomputable def posDriftErr (C L η : ℝ) (h : ℝ) (n : ℕ) : ℝ :=
  C ^ 2 * η * h + (2 * η * (L / (n : ℝ) + binErr L η n) +
    ((1 / η) ^ 2 / η ^ 2) * (L / (n : ℝ) + binErr L η n) ^ 2 + binErr L η n)

/-- Per-block vanishing error term `δ_upd(n)` in CW §5–§6. -/
noncomputable def updVanishErr (L η τ : ℝ) (n : ℕ) : ℝ :=
  2 * η * (L / (n : ℝ) + binErr L η n) +
    ((1 / η) ^ 2 / η ^ 2) * (L / (n : ℝ) + binErr L η n) ^ 2 +
    binErr L η n + L ^ 2 / (τ * (n : ℝ) ^ 2)

lemma posDriftErr_ge_half_L2 {C L η h : ℝ} {n : ℕ}
    (hC4 : 4 ≤ C) (hLC : L ≤ C) (hL : 0 ≤ L) (hη0 : 0 < η) (hh : 0 ≤ h) :
    (1 / 2) * L ^ 2 * η * h ≤ posDriftErr C L η h n := by
  unfold posDriftErr
  have hL2 : L ^ 2 ≤ C ^ 2 := sq_le_sq' (by linarith) hLC
  have hbe : 0 ≤ binErr L η n := binErr_nonneg hη0 n
  have h1 : 0 ≤ 2 * η * (L / (n : ℝ) + binErr L η n) := by positivity
  have h2 : 0 ≤ ((1 / η) ^ 2 / η ^ 2) * (L / (n : ℝ) + binErr L η n) ^ 2 := by positivity
  have hhalf : (1 / 2) * L ^ 2 ≤ C ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hhalf (mul_nonneg hη0.le hh)
  linarith

private lemma add_sq_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- CW §5 Eq. (4) core algebra for a single cloud `j` in an active rank group `g`:
    bounds the virtual post-update cost `x' + ψ(s' - r') - (Y_{(k)} + a)` against the old cloud cost. -/
lemma cw_rank_cloud_virtual_drift {X Yt : Type*} [Fintype X] [Nonempty X] [Fintype Yt] [Nonempty Yt]
    (W : DMC X Yt) (hpos : W.IsStrictlyPositive)
    {R : ℝ} (hR : 0 ≤ R) {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hD : 64 * (C_const_CW W R) ^ 2 * η ^ (-6 : ℤ) * Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ))
    {n M T d : ℕ} (hKM : K ≤ M)
    (hd_close : |(d : ℝ) / (n : ℝ) - 1 / (D : ℝ)| ≤ 1 / (n : ℝ))
    (st : GameState K) (Y : Fin M → ℝ) (A : CWAssign K n M η st)
    (hopt : cwObj (T := T) η (η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))) st Y A =
      Psi_CW n T hK hKM η (η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))) st Y)
    (g : Fin K) (hg : g ∈ activeGroups st A) (k : Fin M)
    (p : Fin st.recs.length) (hp_mem : p ∈ groupMembers st A g)
    (πg : Simplex X) (Q : Simplex Yt) {b : ℝ} (hb0 : 0 ≤ b) (hbL : b ≤ W.L)
    (ζ : Fin M → ℝ) {k' : Fin M} {a : ℝ}
    (hbin_main : posTestB (T := T) st Y A (.inl ⟨g, hg⟩) ζ - binErr W.L η n ≤
      a + groupMinSlope st A g hg k *
        (Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)))
    (hbin_lo : 0 ≤ groupMinSlope st A g hg k *
      (Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ)))
    (hbin_hi : groupMinSlope st A g hg k *
      (Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      (d : ℝ) / (n : ℝ) * W.L + binErr W.L η n) :
    let C := C_const_CW W R
    let h := (1 : ℝ) / (D : ℝ)
    let x := (st.recs[p]).score
    let s := (st.recs[p]).rate
    let r' := Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ)
    (x + h * F_gain W πg Q b) + psi η ((s - h * b) - r') -
        (rankVal Y (k.1 + 1) (Nat.succ_pos k.1) k.2 + a) ≤
      cloudCost (n := n) (T := T) η st Y (.rank k) p +
        (h * f_price W πg Q (groupMinSlope st A g hg k) - posTestB (T := T) st Y A (.inl ⟨g, hg⟩) ζ) +
        posDriftErr C W.L η h n := by
  dsimp only
  set C := C_const_CW W R
  set h := (1 : ℝ) / (D : ℝ)
  set τ := η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))
  set x := (st.recs[p]).score
  set s := (st.recs[p]).rate
  set r := Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)
  set r' := Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ)
  set Δ := r - r'
  set qg := groupMinSlope st A g hg k
  set qi := q_deriv η (s - r)
  have hη_lt1 : η < 1 := by linarith
  have hC4 : 4 ≤ C := four_le_C_const_CW W hR
  have hLC : W.L ≤ C := L_le_C_const_CW W hR
  have hLnn : 0 ≤ W.L := W.L_nonneg
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hpar := cw_param_bounds W hR hK hη0 hη1 hD1 hD
  have hτ_pos : 0 < τ := hpar.1
  have hspan_le_par : τ * Real.log (K : ℝ) / η ≤ η ^ 4 / 16 := hpar.2.2.2.2.1
  have hquad_psi : ((1 / η) ^ 2 / η ^ 2) * W.L ^ 2 * h ^ 2 ≤ η * h := hpar.2.2.2.2.2.2.1
  have hspan_opt : groupSpan st A ≤ η ^ 4 / 16 :=
    (cw_opt_span_le hK hKM hη0 hτ_pos st Y A hopt).trans hspan_le_par
  -- Relate `qi` to `qg`: `qg ≤ qi ≤ (1 + 2*η) * qg` and `|log(qi / qg)| ≤ η`.
  have hqg_bd := groupMinSlope_bounds hη0 hη_lt1 st A g hg k
  have hqg_pos : 0 < qg := lt_of_lt_of_le zero_lt_one hqg_bd.1
  have hqi_bd := q_deriv_bounds hη0 hη_lt1 (s - r)
  have hqi_pos : 0 < qi := lt_of_lt_of_le zero_lt_one hqi_bd.1
  have hqg_le_qi : qg ≤ qi := groupMinSlope_le_member st A g hg k hp_mem
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := Finset.exists_mem_eq_inf' (Finset.mem_filter.mp hg).2
    (fun i => q_deriv η ((st.recs[i]).rate - r))
  have hqg_eq : qg = q_deriv η ((st.recs[p₀]).rate - r) := hp₀_eq
  have hs_diff : |s - (st.recs[p₀]).rate| ≤ η ^ 4 / 16 := by
    have hp_info := (Finset.mem_filter.mp hp_mem).2
    have hp0_info := (Finset.mem_filter.mp hp₀_mem).2
    rw [abs_le]
    constructor
    · have h1 := rate_sub_le_groupSpan st A hp0_info.1 hp_info.1 (hp0_info.2.trans hp_info.2.symm)
      linarith
    · have h2 := rate_sub_le_groupSpan st A hp_info.1 hp0_info.1 (hp_info.2.trans hp0_info.2.symm)
      linarith
  have hlog_ratio : |Real.log (qi / qg)| ≤ η := by
    rw [Real.log_div hqi_pos.ne' hqg_pos.ne', hqg_eq]
    have h1 := abs_log_q_deriv_sub_le hη0 hη_lt1 (s - r) ((st.recs[p₀]).rate - r)
    have hsub : (s - r) - ((st.recs[p₀]).rate - r) = s - (st.recs[p₀]).rate := by ring
    rw [hsub] at h1
    have h2 : (1 / η) * |s - (st.recs[p₀]).rate| / η ^ 2 ≤ (1 / η) * (η ^ 4 / 16) / η ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg η)
      exact mul_le_mul_of_nonneg_left hs_diff (by positivity)
    have h3 : (1 / η) * (η ^ 4 / 16) / η ^ 2 = η / 16 := by field_simp [hη0.ne']
    linarith
  have hqi_sub_qg : qi - qg ≤ 2 * η * qg := by
    have hlog_le : Real.log (qi / qg) ≤ η := (abs_le.mp hlog_ratio).2
    have hdiv_le : qi / qg ≤ Real.exp η := by
      have := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (div_pos hqi_pos hqg_pos)] at this
    have hexp_le : Real.exp η ≤ 1 + 2 * η := exp_le_one_add_two_mul hη0.le (by linarith)
    have hmul := (div_le_iff₀ hqg_pos).mp (hdiv_le.trans hexp_le)
    linarith
  -- Step 1: Taylor bound on `psi`.
  have hpsi_t : psi η ((s - h * b) - r') - psi η (s - r) ≤
      qi * (Δ - h * b) + ((1 / η) ^ 2 / (2 * η ^ 2)) * (Δ - h * b) ^ 2 := by
    have harg : (s - h * b) - r' = (s - r) + (Δ - h * b) := by dsimp [Δ]; ring
    rw [harg]
    linarith [psi_sub_tangent_le hη0 hη_lt1 (s - r) (Δ - h * b)]
  -- Step 2: `F_gain` test at `qi` + log-ratio Lipschitz to `qg`.
  have hF_test : F_gain W πg Q b - qi * b ≤ f_price W πg Q qg + W.L * η := by
    have ht := F_gain_test W hpos πg Q hqi_bd.1 hb0
    have hlip := (abs_le.mp (abs_f_price_sub_le_log_ratio W hpos πg Q hqi_pos hqg_pos)).2
    have hLlip : W.L * |Real.log (qi / qg)| ≤ W.L * η :=
      mul_le_mul_of_nonneg_left hlog_ratio hLnn
    linarith
  -- Step 3: `Δ` bounds and `(qi - qg) * Δ`.
  have hd_hi : (d : ℝ) / (n : ℝ) ≤ h + 1 / (n : ℝ) := by linarith [(abs_le.mp hd_close).2]
  have hqΔ_hi : qg * Δ ≤ W.L * h + (W.L / (n : ℝ) + binErr W.L η n) := by
    have h1 : (d : ℝ) / (n : ℝ) * W.L ≤ (h + 1 / (n : ℝ)) * W.L :=
      mul_le_mul_of_nonneg_right hd_hi hLnn
    have h2 : (h + 1 / (n : ℝ)) * W.L = W.L * h + W.L / (n : ℝ) := by ring
    linarith [hbin_hi]
  have hΔ_nn : 0 ≤ Δ := nonneg_of_mul_nonneg_right hbin_lo hqg_pos
  have hΔ_hi : Δ ≤ W.L * h + (W.L / (n : ℝ) + binErr W.L η n) := by
    have h1 : Δ ≤ qg * Δ := by
      have hm := mul_le_mul_of_nonneg_right hqg_bd.1 hΔ_nn
      linarith
    linarith
  have hqi_Δ : (qi - qg) * Δ ≤ 2 * W.L * η * h + 2 * η * (W.L / (n : ℝ) + binErr W.L η n) := by
    have h1 : (qi - qg) * Δ ≤ (2 * η * qg) * Δ := mul_le_mul_of_nonneg_right hqi_sub_qg hΔ_nn
    have h2 : (2 * η) * (qg * Δ) ≤ (2 * η) * (W.L * h + (W.L / (n : ℝ) + binErr W.L η n)) :=
      mul_le_mul_of_nonneg_left hqΔ_hi (by positivity)
    linarith
  -- Step 4: Quadratic remainder `((1/η)^2 / (2 η^2)) * (Δ - h b)^2`.
  have hquad_rem : ((1 / η) ^ 2 / (2 * η ^ 2)) * (Δ - h * b) ^ 2 ≤
      η * h + ((1 / η) ^ 2 / η ^ 2) * (W.L / (n : ℝ) + binErr W.L η n) ^ 2 := by
    have hbe : 0 ≤ binErr W.L η n := binErr_nonneg hη0 n
    have hhb_nn : 0 ≤ h * b := mul_nonneg hh_pos.le hb0
    have hhb_hi : h * b ≤ W.L * h :=
      mul_comm h W.L ▸ mul_le_mul_of_nonneg_left hbL hh_pos.le
    have habs : |Δ - h * b| ≤ W.L * h + (W.L / (n : ℝ) + binErr W.L η n) := by
      rw [abs_le]; constructor <;> linarith [div_nonneg hLnn (Nat.cast_nonneg n)]
    have hsq1 : (Δ - h * b) ^ 2 ≤ (W.L * h + (W.L / (n : ℝ) + binErr W.L η n)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq2 : (W.L * h + (W.L / (n : ℝ) + binErr W.L η n)) ^ 2 ≤
        2 * (W.L * h) ^ 2 + 2 * (W.L / (n : ℝ) + binErr W.L η n) ^ 2 :=
      add_sq_le_two_mul_sq (W.L * h) (W.L / (n : ℝ) + binErr W.L η n)
    have hfac_nn : 0 ≤ (1 / η) ^ 2 / (2 * η ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hsq1.trans hsq2) hfac_nn
    have hEq : (1 / η) ^ 2 / (2 * η ^ 2) * (2 * (W.L * h) ^ 2 + 2 * (W.L / (n : ℝ) + binErr W.L η n) ^ 2) =
        ((1 / η) ^ 2 / η ^ 2) * W.L ^ 2 * h ^ 2 +
          ((1 / η) ^ 2 / η ^ 2) * (W.L / (n : ℝ) + binErr W.L η n) ^ 2 := by ring
    linarith
  -- Step 5: Combine everything.
  have h3L_le : (3 * W.L + 1) * η * h ≤ C ^ 2 * η * h := by
    have hCC : 4 * C ≤ C ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hC4 (by linarith)
    have h1 : 3 * W.L + 1 ≤ C ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hη0.le hh_pos.le)
    linarith
  have hF_mul := mul_le_mul_of_nonneg_left hF_test hh_pos.le
  unfold cloudCost posDriftErr
  dsimp only
  linarith [hpsi_t, hF_mul, hqi_Δ, hquad_rem, hbin_main, h3L_le]

/-- Top-level assignment constructor after one `UpdateMove` (CW §4–§5). -/
private def updAssign {X Yt : Type*} [Fintype X] [Nonempty X] [Fintype Yt]
    {W : DMC X Yt} {K n M : ℕ} {h η : ℝ} {st : GameState K} {assign : MinAssign X st}
    (upd : UpdateMove W K h st assign) (A : CWAssign K n M η st)
    (newCloudRef : Fin K → CloudRef M)
    (newAtomRef : Fin upd.next.recs.length → AtomRef M)
    (hcr : ∀ (g : Fin K) (k' : Fin M), g ∈ activeGroups st A → newCloudRef g = .rank k' →
      η ^ 2 ≤ Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ))
    (har : ∀ (j : Fin upd.next.recs.length) (k' : Fin M),
      (upd.next.recs[j]).isCloud = false → newAtomRef j = .rank k' →
      η ^ 2 ≤ Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ))
    (hinj : ∀ (j₁ j₂ : Fin upd.next.recs.length) (m : Fin M),
      (upd.next.recs[j₁]).isCloud = false → (upd.next.recs[j₂]).isCloud = false →
      newAtomRef j₁ = .direct m → newAtomRef j₂ = .direct m → j₁ = j₂) :
    CWAssign K n M η upd.next where
  grp j := A.grp (upd.parent j)
  cloudRef := newCloudRef
  atomRef := newAtomRef
  cloudRank_valid j k' hcj hk' := by
    have hpc := (upd.cloud_parent_valid j hcj).1
    have hg : A.grp (upd.parent j) ∈ activeGroups st A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨upd.parent j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc, rfl⟩⟩⟩
    exact hcr (A.grp (upd.parent j)) k' hg hk'
  atomRank_valid := har
  direct_inj := hinj

/-- CW §5–§6 Eq. (5) Update Drift: for an optimal assignment `A` at `st` and pure-atom `pis`,
    EVERY legal `upd` and EVERY displacement `ζ ∈ [-(d/n)*W.L, 0]^M` satisfies
    `Ψ(upd.next, Y + ζ) ≤ Ψ(st, Y) + h * A(upd.Q) - B(ζ) + 3 * C^2 * η * h + δ_upd`. -/
lemma cw_update_drift {X Yt : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Yt] [Nonempty Yt]
    (W : DMC X Yt) (hpos : W.IsStrictlyPositive)
    {R : ℝ} (hR : 0 ≤ R) {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hD : 64 * (C_const_CW W R) ^ 2 * η ^ (-6 : ℤ) * Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ))
    {n M T d : ℕ} (hn : 0 < n) (hd_le : d ≤ n) (hKM2 : 2 * K ≤ M)
    (hT1 : 1 ≤ T) (hTM : T ≤ M)
    (hd_close : |(d : ℝ) / (n : ℝ) - 1 / (D : ℝ)| ≤ 1 / (n : ℝ))
    (hsmall_bin : W.L / (n : ℝ) + binErr W.L η n ≤ η ^ 2 / 8)
    (hfallback_T : ∀ (k' : Fin M), 3 * η ^ 2 / 4 ≤ Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ) →
      T ≤ k'.1 + 1 ∧ 2 * K ≤ k'.1 + 1)
    (st : GameState K) (Y : Fin M → ℝ) (A : CWAssign K n M η st)
    (hopt : cwObj (T := T) η (η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))) st Y A =
      Psi_CW n T hK (by omega) η (η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))) st Y)
    (pis : PosIdx st A → Simplex X) (atomInp : Fin st.recs.length → X)
    (hpure : ∀ i : {i // i ∈ atomIndices st}, pis (.inr i) = Simplex.pure (atomInp i.1))
    (assign : MinAssign X st)
    (hassign_cloud : ∀ (i : Fin st.recs.length) (hg : A.grp i ∈ activeGroups st A),
      assign.cloudDist i = pis (.inl ⟨A.grp i, hg⟩))
    (hassign_atom : ∀ i : Fin st.recs.length, assign.atomInput i = atomInp i)
    (upd : UpdateMove W K (1 / (D : ℝ)) st assign)
    (ζ : Fin M → ℝ) (hζ : ∀ m, -((d : ℝ) / (n : ℝ) * W.L) ≤ ζ m ∧ ζ m ≤ 0) :
    let C := C_const_CW W R
    let h := (1 : ℝ) / (D : ℝ)
    let τ := η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))
    Psi_CW n T hK (by omega) η τ upd.next (fun m => Y m + ζ m) ≤
      Psi_CW n T hK (by omega) η τ st Y +
        h * totalGain (T := T) W η τ st Y A pis upd.Q -
        cwTestB (T := T) η τ st Y A ζ +
        3 * C ^ 2 * η * h + updVanishErr W.L η τ n := by
  classical
  revert upd
  dsimp only
  set C := C_const_CW W R
  set h := (1 : ℝ) / (D : ℝ)
  intro upd
  set τ := η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))
  set Y' : Fin M → ℝ := fun m => Y m + ζ m
  set E_pos := posDriftErr C W.L η h n
  have hKM : K ≤ M := by omega
  have hMpos : 0 < M := by omega
  have : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
  have hη_lt1 : η < 1 := by linarith
  have hC4 : 4 ≤ C := four_le_C_const_CW W hR
  have hLC : W.L ≤ C := L_le_C_const_CW W hR
  have hLnn : 0 ≤ W.L := W.L_nonneg
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hpar := cw_param_bounds W hR hK hη0 hη1 hD1 hD
  have hτ_pos : 0 < τ := hpar.1
  have hLh : W.L * h < η ^ 2 / 8 := hpar.2.2.2.1
  have hlse_par : W.L ^ 2 * h ^ 2 / τ ≤ C ^ 2 * η * h := hpar.2.2.2.2.2.2.2
  have hd_hi : (d : ℝ) / (n : ℝ) ≤ h + 1 / (n : ℝ) := by linarith [(abs_le.mp hd_close).2]
  have h1P : (1 : ℝ) ≤ 1 / η := (one_le_div hη0).mpr hη_lt1.le
  -- 1. Non-dependent binning results for every cloud group `g` and every atom `j`.
  let newCloudRef : Fin K → CloudRef M := fun g =>
    if hg : g ∈ activeGroups st A then
      match A.cloudRef g with
      | .rank k =>
          let k' := (binResult hn hd_le hLnn hη0
            (groupMinSlope_bounds hη0 hη_lt1 st A g hg k).1
            (groupMinSlope_bounds hη0 hη_lt1 st A g hg k).2 Y ζ hζ k).1
          if η ^ 2 ≤ Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ) then .rank k' else .avg
      | .avg => .avg
    else .avg
  let atomBinK : Fin upd.next.recs.length → Option (Fin M) := fun j =>
    match A.atomRef (upd.parent j) with
    | .rank k => some (binResult hn hd_le hLnn hη0 le_rfl h1P Y ζ hζ k).1
    | .direct _ => none
  let fallbackAtoms : Finset (Fin upd.next.recs.length) :=
    (atomIndices upd.next).filter (fun j =>
      match atomBinK j with
      | some k' => ¬ (η ^ 2 ≤ Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ))
      | none => False)
  let directAtoms : Finset (Fin upd.next.recs.length) :=
    (atomIndices upd.next).filter (fun j =>
      match A.atomRef (upd.parent j) with
      | .direct _ => True
      | .rank _ => False)
  let occDirect : Finset (Fin M) :=
    directAtoms.biUnion (fun j =>
      match A.atomRef (upd.parent j) with
      | .direct m => {m}
      | .rank _ => ∅)
  have hcard_occ : occDirect.card ≤ directAtoms.card := by
    calc occDirect.card
        ≤ ∑ j ∈ directAtoms,
            (match A.atomRef (upd.parent j) with | .direct m => ({m} : Finset (Fin M)) | .rank _ => ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ directAtoms, 1 := by
          apply Finset.sum_le_sum; intro j _
          cases A.atomRef (upd.parent j) <;> simp
      _ = directAtoms.card := by simp
  have hdisj_fb_dir : Disjoint fallbackAtoms directAtoms := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    cases h : A.atomRef (upd.parent j) with
    | rank k => simp [h] at h2
    | direct m =>
      have hnone : atomBinK j = none := by dsimp only [atomBinK]; rw [h]
      rw [hnone] at h1; exact h1
  have hcard_fit : fallbackAtoms.card + occDirect.card ≤ (topSet Y' (2 * K)).card := by
    rw [topSet_card Y' hKM2]
    have hunion : (fallbackAtoms ∪ directAtoms).card ≤ K := by
      have h1 : (fallbackAtoms ∪ directAtoms).card ≤ Fintype.card (Fin upd.next.recs.length) :=
        Finset.card_le_univ _
      rw [Fintype.card_fin] at h1
      exact h1.trans upd.next.len_le
    rw [Finset.card_union_of_disjoint hdisj_fb_dir] at hunion
    omega
  obtain ⟨f, hf_mem, hf_inj⟩ :=
    exists_inj_into_sdiff fallbackAtoms (topSet Y' (2 * K)) occDirect hcard_fit
  let newAtomRef : Fin upd.next.recs.length → AtomRef M := fun j =>
    match atomBinK j with
    | some k' =>
        if η ^ 2 ≤ Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ) then .rank k' else .direct (f j)
    | none => A.atomRef (upd.parent j)
  -- Build `A' : CWAssign K n M η upd.next`.
  set A' : CWAssign K n M η upd.next := updAssign upd A newCloudRef newAtomRef
    (fun g k' hg hk' => by
      dsimp only [newCloudRef] at hk'
      simp only [hg, ↓reduceDIte] at hk'
      cases href : A.cloudRef g with
      | rank k =>
        rw [href] at hk'; dsimp only at hk'
        by_cases hr' : η ^ 2 ≤ Real.log
            (((binResult hn hd_le hLnn hη0
              (groupMinSlope_bounds hη0 hη_lt1 st A g hg k).1
              (groupMinSlope_bounds hη0 hη_lt1 st A g hg k).2 Y ζ hζ k).1.1 + 1 : ℕ) : ℝ) / (n : ℝ)
        · simp only [hr', ↓reduceIte] at hk'
          injection hk' with hEq; exact hEq ▸ hr'
        · simp only [hr', ↓reduceIte] at hk'; cases hk'
      | avg => rw [href] at hk'; cases hk')
    (fun j k' haj hk' => by
      dsimp only [newAtomRef] at hk'
      cases hab : atomBinK j with
      | some k0 =>
        rw [hab] at hk'; dsimp only at hk'
        by_cases hr' : η ^ 2 ≤ Real.log ((k0.1 + 1 : ℕ) : ℝ) / (n : ℝ)
        · simp only [hr', ↓reduceIte] at hk'
          injection hk' with hEq; exact hEq ▸ hr'
        · simp only [hr', ↓reduceIte] at hk'; cases hk'
      | none =>
        rw [hab] at hk'; dsimp only at hk'
        have hp_atom := (upd.atom_parent_valid j haj).1
        exact A.atomRank_valid (upd.parent j) k' hp_atom hk')
    (fun j₁ j₂ m ha1 ha2 h1 h2 => by
      have hdirect_case : ∀ j, (upd.next.recs[j]).isCloud = false → newAtomRef j = .direct m →
          (A.atomRef (upd.parent j) = .direct m ∧ m ∈ occDirect) ∨
          (j ∈ fallbackAtoms ∧ f j = m) := by
        intro j haj hjm
        dsimp only [newAtomRef] at hjm
        cases hab : atomBinK j with
        | some k0 =>
          rw [hab] at hjm; dsimp only at hjm
          by_cases hr' : η ^ 2 ≤ Real.log ((k0.1 + 1 : ℕ) : ℝ) / (n : ℝ)
          · simp only [hr', ↓reduceIte] at hjm; cases hjm
          · simp only [hr', ↓reduceIte] at hjm
            injection hjm with hfj
            refine Or.inr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩, ?_⟩, hfj⟩
            rw [hab]; exact hr'
        | none =>
          rw [hab] at hjm; dsimp only at hjm
          refine Or.inl ⟨hjm, Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩, ?_⟩, ?_⟩⟩
          · rw [hjm]; trivial
          · rw [hjm]; exact Finset.mem_singleton_self m
      rcases hdirect_case j₁ ha1 h1 with ⟨hd1, hm1⟩ | ⟨hfb1, hf1⟩ <;>
      rcases hdirect_case j₂ ha2 h2 with ⟨hd2, hm2⟩ | ⟨hfb2, hf2⟩
      · have hp1 := (upd.atom_parent_valid j₁ ha1).1
        have hp2 := (upd.atom_parent_valid j₂ ha2).1
        exact upd.atom_inj j₁ j₂ hp1 (A.direct_inj (upd.parent j₁) (upd.parent j₂) m hp1 hp2 hd1 hd2)
      · exact absurd (hf2 ▸ hm1) (hf_mem j₂ hfb2).2
      · exact absurd (hf1 ▸ hm2) (hf_mem j₁ hfb1).2
      · exact hf_inj j₁ hfb1 j₂ hfb2 (hf1.trans hf2.symm))
  have hA'_grp : ∀ j, A'.grp j = A.grp (upd.parent j) := fun _ => rfl
  have hA'_cloudRef : ∀ g, A'.cloudRef g = newCloudRef g := fun _ => rfl
  have hA'_atomRef : ∀ j, A'.atomRef j = newAtomRef j := fun _ => rfl
  -- 2. Group span increases by at most `h * W.L`.
  have hspan_le : groupSpan upd.next A' ≤ groupSpan st A + h * W.L := by
    rw [groupSpan_le_iff]
    intro j₁ j₂ hc1 hc2 hgrp
    have hv1 := upd.cloud_parent_valid j₁ hc1
    have hv2 := upd.cloud_parent_valid j₂ hc2
    have hsp := rate_sub_le_groupSpan st A hv1.1 hv2.1 hgrp
    rw [hv1.2.2.2.2, hv2.2.2.2.2]
    have h1 : 0 ≤ h * upd.spend j₁ := mul_nonneg hh_pos.le hv1.2.1
    have h2 : h * upd.spend j₂ ≤ h * W.L := mul_le_mul_of_nonneg_left hv2.2.2.1 hh_pos.le
    linarith
  -- 3. Active groups of `A'` ⊆ active groups of `A`, with drift bound on `groupCost`.
  have hact_sub : activeGroups upd.next A' ⊆ activeGroups st A := by
    intro g hg
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hg).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨upd.parent j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (upd.cloud_parent_valid j hj'.1).1, hj'.2⟩⟩⟩
  let t : PosIdx st A → ℝ := fun p =>
    h * posGain W pis upd.Q p - posTestB (T := T) st Y A p ζ
  have hgrp_drift : ∀ (g : Fin K) (hg' : g ∈ activeGroups upd.next A'),
      groupCost (n := n) (T := T) upd.next Y' A' g hg' ≤
        posCost (T := T) st Y A (.inl ⟨g, hact_sub hg'⟩) + t (.inl ⟨g, hact_sub hg'⟩) + E_pos := by
    intro g hg'
    have hg : g ∈ activeGroups st A := hact_sub hg'
    unfold groupCost
    rw [Finset.sup'_le_iff]
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hv := upd.cloud_parent_valid j hj'.1
    set p := upd.parent j
    have hgp : A.grp p = g := hj'.2
    have hp_mem : p ∈ groupMembers st A g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1, hgp⟩
    have hcost_le_gc : cloudCost (n := n) (T := T) η st Y (A.cloudRef g) p ≤
        posCost (T := T) st Y A (.inl ⟨g, hg⟩) :=
      Finset.le_sup' (f := cloudCost (n := n) (T := T) η st Y (A.cloudRef g)) hp_mem
    have hcd : assign.cloudDist p = pis (.inl ⟨g, hg⟩) := by
      have h1 := hassign_cloud p (hgp.symm ▸ hg)
      have h2 : (⟨A.grp p, hgp.symm ▸ hg⟩ : {x // x ∈ activeGroups st A}) = ⟨g, hg⟩ := Subtype.ext hgp
      rw [h1, h2]
    cases href : A.cloudRef g with
    | rank k =>
      have hqbd := groupMinSlope_bounds hη0 hη_lt1 st A g hg k
      set binOut := binResult hn hd_le hLnn hη0 hqbd.1 hqbd.2 Y ζ hζ k
      have hbin := binResult_spec hn hd_le hLnn hη0 hqbd.1 hqbd.2 Y ζ hζ k
      set k' := binOut.1
      set a := binOut.2
      set r := Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)
      set r' := Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ)
      have hgain_eq : posGain W pis upd.Q (.inl ⟨g, hg⟩) =
          f_price W (pis (.inl ⟨g, hg⟩)) upd.Q (groupMinSlope st A g hg k) := by
        unfold posGain f_price
        simp only [posPrice, href, ellExt]
      have hbin_B : posTestB (T := T) st Y A (.inl ⟨g, hg⟩) ζ - binErr W.L η n ≤
          a + groupMinSlope st A g hg k * (r' - r) := by
        simp only [posTestB, href]
        exact hbin.2.2.2.2.1
      have hvirt := cw_rank_cloud_virtual_drift W hpos hR hK hη0 hη1 hD1 hD hKM hd_close
        st Y A hopt g hg k p hp_mem (pis (.inl ⟨g, hg⟩)) upd.Q hv.2.1 hv.2.2.1 ζ
        hbin_B hbin.2.2.2.2.2.1 hbin.2.2.2.2.2.2
      have hnew_ref_eq : A'.cloudRef g =
          if η ^ 2 ≤ r' then .rank k' else .avg := by
        rw [hA'_cloudRef g]; dsimp only [newCloudRef]
        simp only [hg, ↓reduceDIte, href]
        rfl
      rw [hnew_ref_eq]
      have hsc_j := hv.2.2.2.1
      have hrt_j := hv.2.2.2.2
      rw [hcd] at hsc_j
      have hbase : cloudCost (n := n) (T := T) η upd.next Y' (if η ^ 2 ≤ r' then .rank k' else .avg) j ≤
          ((st.recs[p]).score + h * F_gain W (pis (.inl ⟨g, hg⟩)) upd.Q (upd.spend j)) +
            psi η (((st.recs[p]).rate - h * upd.spend j) - r') -
            (rankVal Y (k.1 + 1) (Nat.succ_pos k.1) k.2 + a) := by
        split_ifs with hr'
        · unfold cloudCost; dsimp only; rw [hsc_j, hrt_j]
          linarith [hbin.2.2.2.1]
        · push Not at hr'
          unfold cloudCost; dsimp only; rw [hsc_j, hrt_j]
          have hr_ge : η ^ 2 ≤ r := A.cloudRank_valid p k hv.1 (hgp.symm ▸ href)
          have hr_diff : r - r' ≤ (d : ℝ) / (n : ℝ) * W.L + binErr W.L η n := by
            have hnn : 0 ≤ r - r' := nonneg_of_mul_nonneg_right hbin.2.2.2.2.2.1
              (lt_of_lt_of_le zero_lt_one hqbd.1)
            have h1 : r - r' ≤ groupMinSlope st A g hg k * (r - r') := by
              have hm := mul_le_mul_of_nonneg_right hqbd.1 hnn; linarith
            linarith [hbin.2.2.2.2.2.2]
          have hr'_ge : 3 * η ^ 2 / 4 ≤ r' := by
            have h1 : (d : ℝ) / (n : ℝ) * W.L ≤ W.L * h + W.L / (n : ℝ) := by
              have hm := mul_le_mul_of_nonneg_right hd_hi hLnn
              have hEq : (h + 1 / (n : ℝ)) * W.L = W.L * h + W.L / (n : ℝ) := by ring
              linarith
            linarith [hLh, hsmall_bin]
          have hTk' : T ≤ k'.1 + 1 := (hfallback_T k' hr'_ge).1
          have havg_ge : rankVal Y (k.1 + 1) (Nat.succ_pos k.1) k.2 + a ≤ topAvg Y' T :=
            hbin.2.2.2.1.trans ((rankVal_antitone Y' hT1 hTk' k'.2).trans (topAvg_ge_rankVal Y' hT1 hTM))
          have hpsi_lin := psi_ge_linear hη0 hη_lt1 (((st.recs[p]).rate - h * upd.spend j) - r')
          have hPσ : (1 / η) * η ^ 2 = η := by field_simp [hη0.ne']
          have hPr' : (1 / η) * r' ≤ η := by
            have := mul_le_mul_of_nonneg_left hr'.le (show 0 ≤ 1 / η by positivity)
            linarith
          linarith
      rw [href] at hcost_le_gc
      dsimp [t, E_pos]
      rw [hgain_eq]
      linarith
    | avg =>
      have hnew_ref_eq : A'.cloudRef g = .avg := by
        rw [hA'_cloudRef g]; dsimp only [newCloudRef]
        simp only [hg, ↓reduceDIte, href]
      rw [hnew_ref_eq]
      have hgain_eq : posGain W pis upd.Q (.inl ⟨g, hg⟩) = f_inf W (pis (.inl ⟨g, hg⟩)) upd.Q := by
        unfold posGain f_inf; simp only [posPrice, href, ellExt]
      have hB_eq : posTestB (T := T) st Y A (.inl ⟨g, hg⟩) ζ =
          (1 / (T : ℝ)) * ∑ m ∈ topSet Y T, ζ m := by
        simp only [posTestB, href]
      have hF1 := F_gain_test W hpos (pis (.inl ⟨g, hg⟩)) upd.Q h1P hv.2.1
      have hF2 := f_price_sub_f_inf_le W hpos (pis (.inl ⟨g, hg⟩)) upd.Q (lt_of_lt_of_le zero_lt_one h1P)
      have hvar_eq : W.L ^ 2 / (2 * (1 / η)) = (1 / 2) * W.L ^ 2 * η := by field_simp [hη0.ne']
      have havg_ge := topAvg_add_ge Y ζ hT1 hTM
      have hsc_j := hv.2.2.2.1; rw [hcd] at hsc_j
      have hrt_j := hv.2.2.2.2
      rw [href] at hcost_le_gc
      unfold cloudCost at hcost_le_gc ⊢
      dsimp only at hcost_le_gc ⊢
      rw [hsc_j, hrt_j]
      dsimp only [t, E_pos, p, Y'] at hcost_le_gc ⊢
      rw [hgain_eq, hB_eq]
      have hmul_F : h * F_gain W (pis (.inl ⟨g, hg⟩)) upd.Q (upd.spend j) -
          (1 / η) * (h * upd.spend j) ≤
          h * f_inf W (pis (.inl ⟨g, hg⟩)) upd.Q + (1 / 2) * W.L ^ 2 * η * h := by
        have hm := mul_le_mul_of_nonneg_left
          (show F_gain W (pis (.inl ⟨g, hg⟩)) upd.Q (upd.spend j) - (1 / η) * upd.spend j ≤
            f_inf W (pis (.inl ⟨g, hg⟩)) upd.Q + (1 / 2) * W.L ^ 2 * η by linarith) hh_pos.le
        have hEqL : h * (F_gain W (pis (.inl ⟨g, hg⟩)) upd.Q (upd.spend j) - (1 / η) * upd.spend j) =
            h * F_gain W (pis (.inl ⟨g, hg⟩)) upd.Q (upd.spend j) - (1 / η) * (h * upd.spend j) := by ring
        have hEqR : h * (f_inf W (pis (.inl ⟨g, hg⟩)) upd.Q + (1 / 2) * W.L ^ 2 * η) =
            h * f_inf W (pis (.inl ⟨g, hg⟩)) upd.Q + (1 / 2) * W.L ^ 2 * η * h := by ring
        linarith
      have hE := posDriftErr_ge_half_L2 (n := n) hC4 hLC hLnn hη0 hh_pos.le
      have hrate_dist : (1 / η) * ((st.recs[upd.parent j]).rate - h * upd.spend j) =
          (1 / η) * (st.recs[upd.parent j]).rate - (1 / η) * (h * upd.spend j) := by ring
      rw [hrate_dist]
      linarith
  -- 4. Surviving atoms map injectively to `atomIndices st` with drift bound on `atomCost`.
  have hatom_drift : ∀ (j : Fin upd.next.recs.length) (hj : j ∈ atomIndices upd.next),
      let hp : upd.parent j ∈ atomIndices st :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (upd.atom_parent_valid j (Finset.mem_filter.mp hj).2).1⟩
      atomCost (n := n) η upd.next Y' (A'.atomRef j) j ≤
        posCost (T := T) st Y A (.inr ⟨upd.parent j, hp⟩) + t (.inr ⟨upd.parent j, hp⟩) + E_pos := by
    intro j hj
    have haj : (upd.next.recs[j]).isCloud = false := (Finset.mem_filter.mp hj).2
    have hv := upd.atom_parent_valid j haj
    have hp : upd.parent j ∈ atomIndices st := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩
    have hgain_eq : posGain W pis upd.Q (.inr ⟨upd.parent j, hp⟩) =
        ∑ y : Yt, upd.Q y * Real.log (W.prob (assign.atomInput (upd.parent j)) y) := by
      unfold posGain
      rw [hpure ⟨upd.parent j, hp⟩, hassign_atom (upd.parent j)]
      apply Finset.sum_congr rfl; intro y _
      simp only [posPrice, ellExt, ell_pure W _ one_ne_zero (hpos _ y)]
    have hE_ge_bin : binErr W.L η n ≤ E_pos := by
      dsimp [E_pos]; unfold posDriftErr
      have hbe : 0 ≤ binErr W.L η n := binErr_nonneg hη0 n
      have h1 : 0 ≤ C ^ 2 * η * h := by positivity
      have h2 : 0 ≤ 2 * η * (W.L / (n : ℝ) + binErr W.L η n) := by positivity
      have h3 : 0 ≤ ((1 / η) ^ 2 / η ^ 2) * (W.L / (n : ℝ) + binErr W.L η n) ^ 2 := by positivity
      linarith
    have hE_nn : 0 ≤ E_pos := (binErr_nonneg hη0 n).trans hE_ge_bin
    cases href : A.atomRef (upd.parent j) with
    | rank k =>
      set binOut := binResult hn hd_le hLnn hη0 le_rfl h1P Y ζ hζ k
      have hbin := binResult_spec hn hd_le hLnn hη0 le_rfl h1P Y ζ hζ k
      set k' := binOut.1
      set a := binOut.2
      set r := Real.log ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)
      set r' := Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ)
      have hab_eq : atomBinK j = some k' := by
        dsimp only [atomBinK]; rw [href]
      have hnew_ref : A'.atomRef j =
          if η ^ 2 ≤ r' then .rank k' else .direct (f j) := by
        rw [hA'_atomRef j]; dsimp only [newAtomRef]; rw [hab_eq]
      have hbin_B : posTestB (T := T) st Y A (.inr ⟨upd.parent j, hp⟩) ζ - binErr W.L η n ≤
          a + (r' - r) := by
        have h1 := hbin.2.2.2.2.1
        simp only [div_one, one_mul] at h1
        simp only [posTestB, href]
        exact h1
      rw [hnew_ref]
      dsimp only [posCost, t]
      rw [hgain_eq, href]
      split_ifs with hr'
      · unfold atomCost; dsimp only
        linarith [hv.2, hbin.2.2.2.1, hbin_B, hE_ge_bin]
      · push Not at hr'
        have hj_fb : j ∈ fallbackAtoms := by
          refine Finset.mem_filter.mpr ⟨hj, ?_⟩
          rw [hab_eq]; exact not_le_of_gt hr'
        have hr_ge : η ^ 2 ≤ r := A.atomRank_valid (upd.parent j) k hv.1 href
        have hr'_ge : 3 * η ^ 2 / 4 ≤ r' := by
          have h1 : (d : ℝ) / (n : ℝ) * W.L ≤ W.L * h + W.L / (n : ℝ) := by
            have hm := mul_le_mul_of_nonneg_right hd_hi hLnn
            have hEq : (h + 1 / (n : ℝ)) * W.L = W.L * h + W.L / (n : ℝ) := by ring
            linarith
          have h2 : r - r' ≤ (d : ℝ) / (n : ℝ) * W.L + binErr W.L η n := by
            have hb := hbin.2.2.2.2.2.2
            simp only [one_mul] at hb
            exact hb
          linarith [hLh, hsmall_bin]
        have h2Kk' : 2 * K ≤ k'.1 + 1 := (hfallback_T k' hr'_ge).2
        have hY'f : rankVal Y (k.1 + 1) (Nat.succ_pos k.1) k.2 + a ≤ Y' (f j) :=
          hbin.2.2.2.1.trans ((rankVal_antitone Y' (by omega) h2Kk' k'.2).trans
            (rankVal_le_of_mem_topSet Y' (by omega) hKM2 (hf_mem j hj_fb).1))
        unfold atomCost; dsimp only
        have h2σ : r' ≤ 2 * η ^ 2 := by linarith [sq_nonneg η]
        linarith [hv.2, hY'f, hbin_B, hE_ge_bin]
    | direct m =>
      have hab_eq : atomBinK j = none := by dsimp only [atomBinK]; rw [href]
      have hnew_ref : A'.atomRef j = .direct m := by
        rw [hA'_atomRef j]; dsimp only [newAtomRef]; rw [hab_eq, href]
      have hB_eq : posTestB (T := T) st Y A (.inr ⟨upd.parent j, hp⟩) ζ = ζ m := by
        simp only [posTestB, href]
      rw [hnew_ref]
      dsimp only [posCost, t]
      rw [hgain_eq, hB_eq, href]
      unfold atomCost; dsimp only [Y']; rw [hv.2]
      linarith
  -- 5. Combine `cwExpSum A'` into a sub-sum over `PosIdx st A` and apply `lse_taylor_upper`.
  have hexp_le : cwExpSum (T := T) η τ upd.next Y' A' ≤
      Real.exp (E_pos / τ) * ∑ p : PosIdx st A, Real.exp ((posCost (T := T) st Y A p + t p) / τ) := by
    have hsplit : Real.exp (E_pos / τ) * ∑ p : PosIdx st A, Real.exp ((posCost (T := T) st Y A p + t p) / τ) =
        (∑ g ∈ (activeGroups st A).attach,
          Real.exp ((posCost (T := T) st Y A (.inl g) + t (.inl g) + E_pos) / τ)) +
        (∑ i ∈ (atomIndices st).attach,
          Real.exp ((posCost (T := T) st Y A (.inr i) + t (.inr i) + E_pos) / τ)) := by
      rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_coe_sort_eq_attach]
        apply Finset.sum_congr rfl; intro g _
        rw [← Real.exp_add]; congr 1; ring
      · rw [Finset.sum_coe_sort_eq_attach]
        apply Finset.sum_congr rfl; intro i _
        rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    unfold cwExpSum
    apply add_le_add
    · let embG : {g : Fin K // g ∈ activeGroups upd.next A'} → {g : Fin K // g ∈ activeGroups st A} :=
        fun g => ⟨g.1, hact_sub g.2⟩
      have hembG_inj : ∀ g₁ ∈ (activeGroups upd.next A').attach, ∀ g₂ ∈ (activeGroups upd.next A').attach,
          embG g₁ = embG g₂ → g₁ = g₂ := fun _ _ _ _ hEq =>
        Subtype.ext (congrArg (Subtype.val : {g : Fin K // g ∈ activeGroups st A} → Fin K) hEq)
      calc ∑ g ∈ (activeGroups upd.next A').attach,
            Real.exp (groupCost (n := n) (T := T) upd.next Y' A' g.1 g.2 / τ)
          ≤ ∑ g ∈ (activeGroups upd.next A').attach,
              Real.exp ((posCost (T := T) st Y A (.inl (embG g)) + t (.inl (embG g)) + E_pos) / τ) :=
            Finset.sum_le_sum (fun g _ => Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (hgrp_drift g.1 g.2) hτ_pos.le))
        _ = ∑ g ∈ (activeGroups upd.next A').attach.image embG,
              Real.exp ((posCost (T := T) st Y A (.inl g) + t (.inl g) + E_pos) / τ) :=
            (Finset.sum_image (f := fun g : {x // x ∈ activeGroups st A} =>
              Real.exp ((posCost (T := T) st Y A (.inl g) + t (.inl g) + E_pos) / τ)) hembG_inj).symm
        _ ≤ ∑ g ∈ (activeGroups st A).attach,
              Real.exp ((posCost (T := T) st Y A (.inl g) + t (.inl g) + E_pos) / τ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun g _ => Finset.mem_attach _ g)
              (fun _ _ _ => (Real.exp_pos _).le)
    · let embA : {j : Fin upd.next.recs.length // j ∈ atomIndices upd.next} →
          {i : Fin st.recs.length // i ∈ atomIndices st} :=
        fun j => ⟨upd.parent j.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (upd.atom_parent_valid j.1 (Finset.mem_filter.mp j.2).2).1⟩⟩
      have hembA_inj : ∀ j₁ ∈ (atomIndices upd.next).attach, ∀ j₂ ∈ (atomIndices upd.next).attach,
          embA j₁ = embA j₂ → j₁ = j₂ := by
        intro j₁ _ j₂ _ hEq
        have hp1 := (upd.atom_parent_valid j₁.1 (Finset.mem_filter.mp j₁.2).2).1
        have hpar : upd.parent j₁.1 = upd.parent j₂.1 :=
          congrArg (Subtype.val : {i : Fin st.recs.length // i ∈ atomIndices st} → Fin st.recs.length) hEq
        exact Subtype.ext (upd.atom_inj j₁.1 j₂.1 hp1 hpar)
      rw [← Finset.sum_attach (atomIndices upd.next)]
      calc ∑ j ∈ (atomIndices upd.next).attach,
            Real.exp (atomCost (n := n) η upd.next Y' (A'.atomRef j.1) j.1 / τ)
          ≤ ∑ j ∈ (atomIndices upd.next).attach,
              Real.exp ((posCost (T := T) st Y A (.inr (embA j)) + t (.inr (embA j)) + E_pos) / τ) :=
            Finset.sum_le_sum (fun j _ => Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (hatom_drift j.1 j.2) hτ_pos.le))
        _ = ∑ i ∈ (atomIndices upd.next).attach.image embA,
              Real.exp ((posCost (T := T) st Y A (.inr i) + t (.inr i) + E_pos) / τ) :=
            (Finset.sum_image (f := fun i : {x // x ∈ atomIndices st} =>
              Real.exp ((posCost (T := T) st Y A (.inr i) + t (.inr i) + E_pos) / τ)) hembA_inj).symm
        _ ≤ ∑ i ∈ (atomIndices st).attach,
              Real.exp ((posCost (T := T) st Y A (.inr i) + t (.inr i) + E_pos) / τ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun i _ => Finset.mem_attach _ i)
              (fun _ _ _ => (Real.exp_pos _).le)
  -- 6. Apply `lse_taylor_upper` on `PosIdx st A` with `M_t = W.L * (h + 1/n)`.
  have : Nonempty (PosIdx st A) := by
    obtain ⟨g0, hg0⟩ := activeGroups_nonempty st A
    exact ⟨.inl ⟨g0, hg0⟩⟩
  have ht_bd : ∀ p : PosIdx st A, |t p| ≤ W.L * (h + 1 / (n : ℝ)) := by
    intro p
    have hA_bd := posGain_bounds W hpos hη0 hη_lt1 pis upd.Q p
    have hB_bd := posTestB_bounds hn hT1 hTM hη0 hη_lt1 st Y A p
      (mul_nonneg (div_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg n)) hLnn) hζ
    have h1 : -(W.L * (h + 1 / (n : ℝ))) ≤ h * posGain W pis upd.Q p := by
      have hm := mul_le_mul_of_nonneg_left hA_bd.1 hh_pos.le
      have hnn : 0 ≤ W.L / (n : ℝ) := div_nonneg hLnn (Nat.cast_nonneg n)
      have hEq : -(W.L * (h + 1 / (n : ℝ))) = h * (-W.L) - W.L / (n : ℝ) := by ring
      linarith
    have h2 : h * posGain W pis upd.Q p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh_pos.le hA_bd.2
    have h3 : -(W.L * (h + 1 / (n : ℝ))) ≤ posTestB (T := T) st Y A p ζ := by
      have := mul_le_mul_of_nonneg_right hd_hi hLnn
      linarith [hB_bd.1]
    dsimp [t]; rw [abs_le]; constructor <;> linarith [hB_bd.2]
  have hlse := lse_taylor_upper τ hτ_pos (posCost (T := T) st Y A) t ht_bd
  dsimp only at hlse
  rw [sum_exp_posCost_eq_cwExpSum η τ st Y A] at hlse
  have hlin_eq : (∑ p : PosIdx st A,
        Real.exp (posCost (T := T) st Y A p / τ) / cwExpSum (T := T) η τ st Y A * t p) =
      h * totalGain (T := T) W η τ st Y A pis upd.Q - cwTestB (T := T) η τ st Y A ζ := by
    unfold totalGain cwTestB posWeights
    dsimp only [t]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro p _; ring
  rw [hlin_eq] at hlse
  have hlog_exp : τ * Real.log (cwExpSum (T := T) η τ upd.next Y' A') ≤
      E_pos + τ * Real.log (∑ p : PosIdx st A, Real.exp ((posCost (T := T) st Y A p + t p) / τ)) := by
    have hpos_sum : 0 < ∑ p : PosIdx st A, Real.exp ((posCost (T := T) st Y A p + t p) / τ) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hlog := Real.log_le_log (cwExpSum_pos η τ upd.next Y' A') hexp_le
    rw [Real.log_mul (Real.exp_pos _).ne' hpos_sum.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hτ_pos.le
    rw [mul_add, mul_div_cancel₀ _ hτ_pos.ne'] at hmul
    exact hmul
  have hquad_t : (W.L * (h + 1 / (n : ℝ))) ^ 2 / (2 * τ) ≤ C ^ 2 * η * h + W.L ^ 2 / (τ * (n : ℝ) ^ 2) := by
    have hsq : (h + 1 / (n : ℝ)) ^ 2 ≤ 2 * h ^ 2 + 2 * (1 / (n : ℝ)) ^ 2 :=
      add_sq_le_two_mul_sq h (1 / (n : ℝ))
    have h1 : (W.L * (h + 1 / (n : ℝ))) ^ 2 ≤ W.L ^ 2 * (2 * h ^ 2 + 2 * (1 / (n : ℝ)) ^ 2) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg W.L)
    have h2 : (W.L * (h + 1 / (n : ℝ))) ^ 2 / (2 * τ) ≤
        W.L ^ 2 * h ^ 2 / τ + W.L ^ 2 / (τ * (n : ℝ) ^ 2) := by
      have hdiv := div_le_div_of_nonneg_right h1 (show 0 ≤ 2 * τ by positivity)
      have hEq : W.L ^ 2 * (2 * h ^ 2 + 2 * (1 / (n : ℝ)) ^ 2) / (2 * τ) =
          W.L ^ 2 * h ^ 2 / τ + W.L ^ 2 / (τ * (n : ℝ) ^ 2) := by
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hτ_pos.ne', hnR]
      linarith
    linarith
  have hspan_term : η * groupSpan upd.next A' ≤ η * groupSpan st A + C ^ 2 * η * h := by
    have h1 : η * groupSpan upd.next A' ≤ η * groupSpan st A + W.L * η * h := by
      have := mul_le_mul_of_nonneg_left hspan_le hη0.le; linarith
    have hWL : W.L ≤ C ^ 2 :=
      hLC.trans (by rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith))
    have h2 := mul_le_mul_of_nonneg_right hWL (mul_nonneg hη0.le hh_pos.le)
    linarith
  refine (Psi_CW_le n T hK hKM η τ upd.next Y' A').trans ?_
  rw [← hopt]
  dsimp only [E_pos] at hlog_exp
  unfold cwObj
  unfold posDriftErr at hlog_exp
  unfold updVanishErr
  linarith [hlog_exp, hlse, hquad_t, hspan_term]

/-- CW §6 One-Block Backward Propagation: propagates `V_next - U_next ≤ c + Psi_CW`
    across one Record Game step of length `h = 1/D` vs `d` real-tree steps (`|d/n - h| ≤ 1/n`). -/
lemma cw_one_block_step {X Yt : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Yt] [Nonempty Yt]
    (W : DMC X Yt) (hpos : W.IsStrictlyPositive)
    {R : ℝ} (hR : 0 ≤ R) {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hD : 64 * (C_const_CW W R) ^ 2 * η ^ (-6 : ℤ) * Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ))
    {n M T t d : ℕ} (hn : 0 < n) (htd : t + d ≤ n) (hKM2 : 2 * K ≤ M)
    (hT2K : 2 * K ≤ T) (hTM : T ≤ M)
    (hd_close : |(d : ℝ) / (n : ℝ) - 1 / (D : ℝ)| ≤ 1 / (n : ℝ))
    (hT_err : 2 * (K : ℝ) * W.L / (T : ℝ) ≤ η)
    (hsmall_bin : W.L / (n : ℝ) + binErr W.L η n ≤ η ^ 2 / 8)
    (hfallback_T : ∀ (k' : Fin M), 3 * η ^ 2 / 4 ≤ Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ) →
      T ≤ k'.1 + 1 ∧ 2 * K ≤ k'.1 + 1)
    {hs : List ℝ} (hhs : ∀ r ∈ hs, 0 ≤ r)
    {U_next : (Fin M → ℝ) → ℝ} {c : ℝ}
    (hIH : ∀ (st' : GameState K) (Y' : Fin M → ℝ),
      (∀ m, -(((t + d : ℕ) : ℝ) / (n : ℝ) * W.L) ≤ Y' m ∧ Y' m ≤ 0) →
      gameVal W K hs st' - U_next Y' ≤
        c + Psi_CW n T hK (by omega) η (η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))) st' Y')
    (st : GameState K) (Y : Fin M → ℝ)
    (hY_box : ∀ m, -((t : ℝ) / (n : ℝ) * W.L) ≤ Y m ∧ Y m ≤ 0) :
    let C := C_const_CW W R
    let h := (1 : ℝ) / (D : ℝ)
    let τ := η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))
    gameVal W K (h :: hs) st - (T_n W n M)^[d] U_next Y ≤
      (c + 5 * C ^ 2 * η * h + updVanishErr W.L η τ n + C / (n : ℝ)) +
        Psi_CW n T hK (by omega) η τ st Y := by
  classical
  dsimp only
  set C := C_const_CW W R
  set h := (1 : ℝ) / (D : ℝ)
  set τ := η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))
  have hKM : K ≤ M := by omega
  have hT1 : 1 ≤ T := by omega
  have hη_lt1 : η < 1 := by linarith
  have hC4 : 4 ≤ C := four_le_C_const_CW W hR
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hpar := cw_param_bounds W hR hK hη0 hη1 hD1 hD
  have hτ_pos : 0 < τ := hpar.1
  have hτ_reorg : τ * (K : ℝ) * Real.exp (-(2 * η / τ)) ≤ η * h := hpar.2.2.2.2.2.1
  -- `Y` lies in `[-W.L, 0]^M` since `t ≤ n`.
  have hY_L : ∀ m, -W.L ≤ Y m ∧ Y m ≤ 0 := by
    intro m
    refine ⟨?_, (hY_box m).2⟩
    have ht_le : (t : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (by omega))
    have hmul := mul_le_mul_of_nonneg_right ht_le W.L_nonneg
    linarith [(hY_box m).1]
  have hbdd := gameVal_step_bdd W hpos K hh_pos.le hhs st
  unfold gameVal stepVal
  rw [sub_le_iff_le_add]
  apply ciSup_le
  intro reorg
  -- Step 1: CW §2 reorganization bound on `reorg`.
  have hreorg := cw_reorg_bound (n := n) hK hKM2 hT2K hTM hη0 hη1 hτ_pos hτ_reorg hT_err st reorg Y hY_L
  -- Step 2: Optimal assignment `A` at `reorg.next` and near-optimal pure-atom `pis` for `H_star`.
  obtain ⟨A, hA⟩ := Psi_CW_attained n T hK hKM η τ reorg.next Y
  let S_atoms : Finset (PosIdx reorg.next A) := Finset.univ.image Sum.inr
  have hqS : ∀ p ∈ S_atoms, posPrice reorg.next A p = .finite 1 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    rfl
  obtain ⟨pis, hpis_near, hpis_pure⟩ := H_star_near_opt_pure W hpos
    (posWeights (T := T) η τ reorg.next Y A) (posPrice_valid hη0 hη_lt1 reorg.next A)
    S_atoms hqS hη0
  have hatom_ex : ∀ i : Fin reorg.next.recs.length, ∃ a : X,
      ∀ (hi : i ∈ atomIndices reorg.next), pis (.inr ⟨i, hi⟩) = Simplex.pure a := by
    intro i
    by_cases hi : i ∈ atomIndices reorg.next
    · obtain ⟨a, ha⟩ := hpis_pure (.inr ⟨i, hi⟩) (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
      exact ⟨a, fun _ => ha⟩
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      exact ⟨x₀, fun h' => absurd h' hi⟩
  choose atomInp hatomInp using hatom_ex
  let assign : MinAssign X reorg.next :=
    { cloudDist := fun i =>
        if hg : A.grp i ∈ activeGroups reorg.next A then pis (.inl ⟨A.grp i, hg⟩) else Simplex.uniform
      atomInput := atomInp }
  -- Step 3: Specialize `⨅` to `assign`, then bound uniformly over all `upd`.
  refine (ciInf_le (hbdd.2.1 reorg) assign).trans ?_
  apply ciSup_le
  intro upd
  -- Step 4: For EVERY `ζ ∈ DispBox`, combine IH and `cw_update_drift`.
  let k_const : ℝ :=
    gameVal W K hs upd.next -
      (c + Psi_CW n T hK hKM η τ reorg.next Y +
        h * totalGain (T := T) W η τ reorg.next Y A pis upd.Q +
        3 * C ^ 2 * η * h + updVanishErr W.L η τ n)
  have hbox_le : ∀ ζ : Fin M → ℝ, (∀ m, -((d : ℝ) / (n : ℝ) * W.L) ≤ ζ m ∧ ζ m ≤ 0) →
      cwTestB (T := T) η τ reorg.next Y A ζ + k_const ≤ U_next (fun m => Y m + ζ m) := by
    intro ζ hζ
    have hY'_box : ∀ m, -(((t + d : ℕ) : ℝ) / (n : ℝ) * W.L) ≤ Y m + ζ m ∧ Y m + ζ m ≤ 0 := by
      intro m
      have hadd : ((t + d : ℕ) : ℝ) / (n : ℝ) * W.L =
          (t : ℝ) / (n : ℝ) * W.L + (d : ℝ) / (n : ℝ) * W.L := by push_cast; ring
      rw [hadd]
      constructor <;> linarith [(hY_box m).1, (hY_box m).2, (hζ m).1, (hζ m).2]
    have hih := hIH upd.next (fun m => Y m + ζ m) hY'_box
    have hdrift := cw_update_drift W hpos hR hK hη0 hη1 hD1 hD hn (by omega) hKM2 hT1 hTM
      hd_close hsmall_bin hfallback_T reorg.next Y A hA pis atomInp
      (fun i => hatomInp i.1 i.2) assign
      (fun i hg => by dsimp [assign]; simp only [hg, ↓reduceDIte]) (fun _ => rfl) upd ζ hζ
    dsimp [k_const]
    linarith
  -- Step 5: Apply `d`-step local monotonicity + shift equivariance + CW §3 Eq. (2).
  have hT_mono := T_n_iter_mono_dispBox W hpos hn d hbox_le
  rw [T_n_iter_add_const W hn _ k_const d (fun _ => 0),
    T_n_iter_shift_arg W U_next Y d (fun _ => 0)] at hT_mono
  have hY0 : (fun m => Y m + (0 : ℝ)) = Y := by funext m; ring
  rw [hY0] at hT_mono
  have hB_lb := T_n_iter_cwTestB_zero (τ := τ) W hpos hn hT1 hTM hη0 hη_lt1 reorg.next Y A d
  -- Step 6: Gibbs dual `entropy upd.Q + totalGain upd.Q ≤ H_* + η` and block-length mismatch.
  have hgibbs := entropy_add_totalGain_le (T := T) W η τ reorg.next Y A pis upd.Q
  have hH_abs : |H_star W (posWeights (T := T) η τ reorg.next Y A) (posPrice reorg.next A)| ≤ C :=
    (abs_H_star_le W hpos _ (posPrice_valid hη0 hη_lt1 reorg.next A)).trans
      (L_add_log_card_le_C_const_CW W hR)
  have hdiff_H : (h - (d : ℝ) / (n : ℝ)) *
      H_star W (posWeights (T := T) η τ reorg.next Y A) (posPrice reorg.next A) ≤ C / (n : ℝ) := by
    have h1 : (h - (d : ℝ) / (n : ℝ)) *
        H_star W (posWeights (T := T) η τ reorg.next Y A) (posPrice reorg.next A) ≤
        |(h - (d : ℝ) / (n : ℝ)) *
          H_star W (posWeights (T := T) η τ reorg.next Y A) (posPrice reorg.next A)| :=
      le_abs_self _
    rw [abs_mul, abs_sub_comm] at h1
    have h2 : |(d : ℝ) / (n : ℝ) - h| *
        |H_star W (posWeights (T := T) η τ reorg.next Y A) (posPrice reorg.next A)| ≤
        (1 / (n : ℝ)) * C :=
      mul_le_mul hd_close hH_abs (abs_nonneg _) (by positivity)
    have h3 : (1 / (n : ℝ)) * C = C / (n : ℝ) := by ring
    linarith
  have hmul_g := mul_le_mul_of_nonneg_left (hgibbs.trans hpis_near) hh_pos.le
  have h2η : 2 * η * h ≤ 2 * C ^ 2 * η * h := by
    have h1 : (1 : ℝ) ≤ C ^ 2 := by
      rw [sq]; exact le_trans (by linarith) (mul_le_mul_of_nonneg_right hC4 (by linarith))
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * η * h by positivity)
    linarith
  dsimp [k_const] at hT_mono
  linarith

/-! ### 8. `D`-Block Backward Induction, Asymptotics, and Main Theorems (`converse_CW`) -/

/-- Cutpoint `⌊j * n / D⌋` splitting `n` real steps into `D` blocks. -/
private def cwCut (D n j : ℕ) : ℕ := j * n / D

private lemma cwCut_step_le {D n j : ℕ} (hD : 1 ≤ D) (hDn : D ≤ n) :
    cwCut D n j + 1 ≤ cwCut D n (j + 1) := by
  dsimp [cwCut]
  have h1 : j * n + D ≤ (j + 1) * n := by
    have : (j + 1) * n = j * n + n := by ring
    omega
  have h2 := Nat.div_le_div_right (c := D) h1
  rwa [Nat.add_div_right _ (by omega : 0 < D)] at h2

private lemma cwCut_le_n {D n j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) : cwCut D n j ≤ n := by
  dsimp [cwCut]
  calc j * n / D ≤ D * n / D := Nat.div_le_div_right (Nat.mul_le_mul_right n hj)
    _ = n := Nat.mul_div_cancel_left n (by omega)

private lemma cwCut_block_close {D n j : ℕ} (hD : 1 ≤ D) (hDn : D ≤ n) :
    |((cwCut D n (j + 1) - cwCut D n j : ℕ) : ℝ) / (n : ℝ) - 1 / (D : ℝ)| ≤ 1 / (n : ℝ) := by
  have hDpos : 0 < D := by omega
  have hn_pos : 0 < n := lt_of_lt_of_le hDpos hDn
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlo1 : (j : ℝ) * (n : ℝ) - (D : ℝ) < (cwCut D n j : ℝ) * (D : ℝ) := by
    have hdiv := Nat.div_add_mod (j * n) D
    have hmod : (j * n) % D < D := Nat.mod_lt _ hDpos
    have h1 : (D : ℝ) * (cwCut D n j : ℝ) + (((j * n) % D : ℕ) : ℝ) = ((j * n : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have h2 : (((j * n) % D : ℕ) : ℝ) < (D : ℝ) := Nat.cast_lt.mpr hmod
    have h3 : ((j * n : ℕ) : ℝ) = (j : ℝ) * (n : ℝ) := by push_cast; ring
    linarith
  have hhi1 : (cwCut D n j : ℝ) * (D : ℝ) ≤ (j : ℝ) * (n : ℝ) := by
    have h := Nat.div_mul_le_self (j * n) D
    have h' : ((cwCut D n j * D : ℕ) : ℝ) ≤ ((j * n : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at h'; exact h'
  have hlo2 : ((j + 1 : ℕ) : ℝ) * (n : ℝ) - (D : ℝ) < (cwCut D n (j + 1) : ℝ) * (D : ℝ) := by
    have hdiv := Nat.div_add_mod ((j + 1) * n) D
    have hmod : ((j + 1) * n) % D < D := Nat.mod_lt _ hDpos
    have h1 : (D : ℝ) * (cwCut D n (j + 1) : ℝ) + ((((j + 1) * n) % D : ℕ) : ℝ) =
        (((j + 1) * n : ℕ) : ℝ) := by exact_mod_cast hdiv
    have h2 : ((((j + 1) * n) % D : ℕ) : ℝ) < (D : ℝ) := Nat.cast_lt.mpr hmod
    have h3 : (((j + 1) * n : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * (n : ℝ) := by push_cast; ring
    linarith
  have hhi2 : (cwCut D n (j + 1) : ℝ) * (D : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (n : ℝ) := by
    have h := Nat.div_mul_le_self ((j + 1) * n) D
    have h' : ((cwCut D n (j + 1) * D : ℕ) : ℝ) ≤ (((j + 1) * n : ℕ) : ℝ) := Nat.cast_le.mpr h
    simpa [Nat.cast_mul] using h'
  have hle : cwCut D n j ≤ cwCut D n (j + 1) := by have := cwCut_step_le (j := j) hD hDn; omega
  have hd_cast : ((cwCut D n (j + 1) - cwCut D n j : ℕ) : ℝ) =
      (cwCut D n (j + 1) : ℝ) - (cwCut D n j : ℝ) := Nat.cast_sub hle
  set mR : ℝ := ((cwCut D n (j + 1) - cwCut D n j : ℕ) : ℝ)
  have hmul_lo : (n : ℝ) - (D : ℝ) < mR * (D : ℝ) := by
    rw [hd_cast, sub_mul]; push_cast at hlo2; linarith
  have hmul_hi : mR * (D : ℝ) < (n : ℝ) + (D : ℝ) := by
    rw [hd_cast, sub_mul]; push_cast at hhi2; linarith
  rw [abs_le]
  have hnD_pos : 0 < (n : ℝ) * (D : ℝ) := mul_pos hnR hDR
  have hdiff_eq : mR / (n : ℝ) - 1 / (D : ℝ) = (mR * (D : ℝ) - (n : ℝ)) / ((n : ℝ) * (D : ℝ)) := by
    field_simp [hnR.ne', hDR.ne']
  rw [hdiff_eq]
  constructor
  · rw [show -(1 / (n : ℝ)) = (-(D : ℝ)) / ((n : ℝ) * (D : ℝ)) by field_simp [hnR.ne', hDR.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hnD_pos.le
  · rw [show 1 / (n : ℝ) = (D : ℝ) / ((n : ℝ) * (D : ℝ)) by field_simp [hnR.ne', hDR.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hnD_pos.le

/-- Finite-`n` deterministic `D`-block converse bound before taking `n → ∞`. -/
lemma cw_fixed_n_bound {X Yt : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Yt] [Nonempty Yt]
    (W : DMC X Yt) (hpos : W.IsStrictlyPositive)
    {R : ℝ} (hR : 0 ≤ R) {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hD : 64 * (C_const_CW W R) ^ 2 * η ^ (-6 : ℤ) * Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ))
    {n M T : ℕ} (hDn : D ≤ n) (hM2 : 2 ≤ M) (hKM2 : 2 * K ≤ M)
    (hT2K : 2 * K ≤ T) (hTM : T ≤ M)
    (hT_err : 2 * (K : ℝ) * W.L / (T : ℝ) ≤ η)
    (hsmall_bin : W.L / (n : ℝ) + binErr W.L η n ≤ η ^ 2 / 8)
    (hfallback_T : ∀ (k' : Fin M), 3 * η ^ 2 / 4 ≤ Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ) →
      T ≤ k'.1 + 1 ∧ 2 * K ≤ k'.1 + 1) :
    let C := C_const_CW W R
    let τ := η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))
    V_KD W K D hK R hR ≤ U_n W n M +
      6 * C ^ 2 * η +
      max (Real.log 2 / (n : ℝ)) (W.L / (T : ℝ)) +
      (D : ℝ) * (updVanishErr W.L η τ n + C / (n : ℝ)) +
      (1 / η) * |R - Real.log (M : ℝ) / (n : ℝ)| := by
  dsimp only
  set C := C_const_CW W R
  set h := (1 : ℝ) / (D : ℝ)
  set τ := η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))
  have hn : 0 < n := lt_of_lt_of_le (by omega) hDn
  have hKM : K ≤ M := by omega
  have hT1 : 1 ≤ T := by omega
  have hη_lt1 : η < 1 := by linarith
  have hC4 : 4 ≤ C := four_le_C_const_CW W hR
  have hpar := cw_param_bounds W hR hK hη0 hη1 hD1 hD
  have hτ_pos : 0 < τ := hpar.1
  set c0 : ℝ := 8 * η + max (Real.log 2 / (n : ℝ)) (W.L / (T : ℝ))
  set stepErr : ℝ := 5 * C ^ 2 * η * h + updVanishErr W.L η τ n + C / (n : ℝ)
  have hind : ∀ (m : ℕ), m ≤ D →
      ∀ (st : GameState K) (Y : Fin M → ℝ),
        (∀ i, -((cwCut D n (D - m) : ℝ) / (n : ℝ) * W.L) ≤ Y i ∧ Y i ≤ 0) →
        gameVal W K (List.replicate m h) st - (T_n W n M)^[n - cwCut D n (D - m)] (g_n n M) Y ≤
          (c0 + (m : ℝ) * stepErr) + Psi_CW n T hK hKM η τ st Y := by
    intro m
    induction m with
    | zero =>
      intro _ st Y hY
      have hcutD : cwCut D n D = n := Nat.mul_div_cancel_left n (by omega)
      simp only [Nat.sub_zero, hcutD, Nat.sub_self, List.replicate_zero, gameVal,
        Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero]
      have hY_L : ∀ i, -W.L ≤ Y i ∧ Y i ≤ 0 := by
        intro i
        have hi := hY i
        simp only [Nat.sub_zero, hcutD] at hi
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        rw [div_self hnR, one_mul] at hi
        exact hi
      have hterm := cw_terminal (n := n) (T := T) hK hKM hn hM2 hT1 hTM hη0 hη1 hτ_pos W.L_nonneg st Y hY_L
      dsimp [c0]; linarith
    | succ m ih =>
      intro hm st Y hY
      let j : ℕ := D - (m + 1)
      have hj_lt : j < D := by dsimp [j]; omega
      have hj1 : j + 1 = D - m := by dsimp [j]; omega
      let t : ℕ := cwCut D n j
      let d : ℕ := cwCut D n (j + 1) - cwCut D n j
      have hcut_le : cwCut D n j ≤ cwCut D n (j + 1) := by
        have := cwCut_step_le (j := j) hD1 hDn; omega
      have htd_eq : t + d = cwCut D n (D - m) := by dsimp [t, d]; rw [← hj1]; omega
      have htd_le : t + d ≤ n := by rw [htd_eq]; exact cwCut_le_n hD1 (Nat.sub_le D m)
      have hrem_eq : n - cwCut D n j = d + (n - cwCut D n (D - m)) := by
        have hcut_n : cwCut D n (D - m) ≤ n := cwCut_le_n hD1 (Nat.sub_le D m)
        dsimp [t, d] at htd_eq ⊢
        omega
      have hiter_eq : (T_n W n M)^[n - cwCut D n (D - (m + 1))] (g_n n M) Y =
          (T_n W n M)^[d] ((T_n W n M)^[n - cwCut D n (D - m)] (g_n n M)) Y := by
        change (T_n W n M)^[n - cwCut D n j] (g_n n M) Y = _
        rw [hrem_eq, Function.iterate_add_apply]
      have hrep : List.replicate (m + 1) h = h :: List.replicate m h := rfl
      rw [hrep, hiter_eq]
      have hhs : ∀ r ∈ List.replicate m h, 0 ≤ r := by
        intro r hr; rw [(List.mem_replicate.mp hr).2]; positivity
      have hstep := cw_one_block_step W hpos hR hK hη0 hη1 hD1 hD hn htd_le hKM2 hT2K hTM
        (cwCut_block_close (j := j) hD1 hDn) hT_err hsmall_bin hfallback_T hhs
        (U_next := (T_n W n M)^[n - cwCut D n (D - m)] (g_n n M))
        (c := c0 + (m : ℝ) * stepErr)
        (fun st' Y' hY' => ih (Nat.le_of_succ_le hm) st' Y' (by rwa [← htd_eq]))
        st Y hY
      have hcast : c0 + ((m + 1 : ℕ) : ℝ) * stepErr =
          (c0 + (m : ℝ) * stepErr) + stepErr := by push_cast; ring
      rw [hcast]
      dsimp [stepErr] at hstep ⊢
      linarith
  have h0 := hind D le_rfl (initState K hK R hR) (fun _ => 0) (fun _ => by
    simp [cwCut])
  have hcut0 : cwCut D n (D - D) = 0 := by simp [cwCut]
  rw [hcut0, Nat.sub_zero] at h0
  have hinit := cw_initial (n := n) (T := T) hK hKM hη0 hη_lt1 hτ_pos hR
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_step : (D : ℝ) * stepErr =
      5 * C ^ 2 * η + (D : ℝ) * (updVanishErr W.L η τ n + C / (n : ℝ)) := by
    dsimp [stepErr, h]
    field_simp [hDR]; ring
  have h8η : 8 * η ≤ C ^ 2 * η := by
    have h1 : (8 : ℝ) ≤ C ^ 2 := by
      rw [sq]; exact le_trans (by linarith) (mul_le_mul_of_nonneg_right hC4 (by linarith))
    exact mul_le_mul_of_nonneg_right h1 hη0.le
  unfold V_KD U_n
  rw [hD_step] at h0
  dsimp [c0] at h0
  linarith

/-- Elementary limit `c / n → 0`. -/
private lemma tendsto_const_div_nat_zero (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|c| / ε)
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N).trans hn))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
  have h1 : |c| / ε < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr ((le_max_right 1 N).trans hn))
  have h2 : |c| < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h1
  linarith

/-- Elementary limit `binErr L η n → 0` as `n → ∞`. -/
private lemma tendsto_binErr_zero {L η : ℝ} (hL : 0 ≤ L) (hη0 : 0 < η) :
    Tendsto (fun n : ℕ => binErr L η n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε * η / (2 * (L + 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let A : ℝ := 1 + (1 / η) * |Real.log δ|
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * A / ε)
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbe_nn : 0 ≤ binErr L η n := binErr_nonneg hη0 n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hbe_nn]
  have hceil_le : ((Nat.ceil (L * (n : ℝ)) + 1 : ℕ) : ℝ) ≤ (L + 2) * (n : ℝ) := by
    have h1 : (Nat.ceil (L * (n : ℝ)) : ℝ) < L * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    push_cast; nlinarith
  have hlog_le : Real.log ((Nat.ceil (L * (n : ℝ)) + 1 : ℕ) : ℝ) ≤
      δ * ((L + 2) * (n : ℝ)) + |Real.log δ| := by
    have hpos1 : (0 : ℝ) < ((Nat.ceil (L * (n : ℝ)) + 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.succ_pos _)
    have h1 : Real.log ((Nat.ceil (L * (n : ℝ)) + 1 : ℕ) : ℝ) ≤ Real.log ((L + 2) * (n : ℝ)) :=
      Real.log_le_log hpos1 hceil_le
    have h2 : Real.log ((L + 2) * (n : ℝ)) = Real.log (δ * ((L + 2) * (n : ℝ))) - Real.log δ := by
      rw [Real.log_mul hδ.ne' (by positivity)]; ring
    have h3 : Real.log (δ * ((L + 2) * (n : ℝ))) ≤ δ * ((L + 2) * (n : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith [neg_le_abs (Real.log δ)]
  have hmul_η : (1 / η) * Real.log ((Nat.ceil (L * (n : ℝ)) + 1 : ℕ) : ℝ) ≤
      (ε / 2) * (n : ℝ) + (1 / η) * |Real.log δ| := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 1 / η by positivity)
    have hEq : (1 / η) * (δ * ((L + 2) * (n : ℝ))) = (ε / 2) * (n : ℝ) := by
      dsimp [δ]; field_simp [hη0.ne', show L + 2 ≠ 0 by linarith]
    linarith
  have hAn : A / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hnR]
    have h1 : 2 * A / ε < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr ((le_max_right 1 N).trans hn))
    have h2 : 2 * A < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  unfold binErr
  have hnum : (1 + (1 / η) * Real.log ((Nat.ceil (L * (n : ℝ)) + 1 : ℕ) : ℝ)) / (n : ℝ) ≤
      ε / 2 + A / (n : ℝ) := by
    have h1 : 1 + (1 / η) * Real.log ((Nat.ceil (L * (n : ℝ)) + 1 : ℕ) : ℝ) ≤
        (ε / 2) * (n : ℝ) + A := by dsimp [A]; linarith
    have hdiv := div_le_div_of_nonneg_right h1 hnR.le
    have hEq : ((ε / 2) * (n : ℝ) + A) / (n : ℝ) = ε / 2 + A / (n : ℝ) := by
      field_simp [hnR.ne']
    linarith
  linarith

/-- **Main Converse Theorem (CW)**:
    For every strictly positive finite DMC `W`, rate `R ≥ 0`, capacity `K ≥ 1`, accuracy
    `η ∈ (0, 1/16]`, uniform step count `D ≥ 64 * C^2 * η^(-6) * ln(2 K D)` where
    `C = C_const_CW W R`, and every message sequence `M n → ∞` with `ln(M n) / n → R`,
    eventually `V_KD W K D hK R hR ≤ U_n W n (M n) + 100 * C^2 * η`. -/
theorem converse_CW {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive)
    (R : ℝ) (hR : 0 ≤ R)
    (K : ℕ) (hK : 1 ≤ K)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (D : ℕ) (hD1 : 1 ≤ D)
    (hD : 64 * (C_const_CW W R) ^ 2 * η ^ (-6 : ℤ) * Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ))
    (M : ℕ → ℕ)
    (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    ∀ᶠ n in atTop,
      V_KD W K D hK R hR ≤ U_n W n (M n) + 100 * (C_const_CW W R) ^ 2 * η := by
  classical
  set C := C_const_CW W R
  set τ := η ^ 5 / (16 * Real.log (2 * (K : ℝ) * (D : ℝ)))
  have hC4 : 4 ≤ C := four_le_C_const_CW W hR
  have hCpos : 0 < C := by linarith
  have hLnn : 0 ≤ W.L := W.L_nonneg
  have hpar := cw_param_bounds W hR hK hη0 hη1 hD1 hD
  have hτ_pos : 0 < τ := hpar.1
  -- Define `T n = min (M n) ⌈exp(n * η^2 / 2)⌉`.
  let T : ℕ → ℕ := fun n => min (M n) (Nat.ceil (Real.exp ((n : ℝ) * η ^ 2 / 2)))
  have hT_top : Tendsto T atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp hM_top b
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (b : ℝ) / η ^ 2)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    apply le_min (hN₁ n ((le_max_left N₁ N₂).trans hn))
    have h1 : 2 * (b : ℝ) / η ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hN₂ (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn))
    have h2 : (b : ℝ) < (n : ℝ) * η ^ 2 / 2 := by
      have hm := (div_lt_iff₀ (sq_pos_of_pos hη0)).mp h1
      linarith
    have h3 : (b : ℝ) ≤ (Nat.ceil (Real.exp ((n : ℝ) * η ^ 2 / 2)) : ℝ) :=
      le_trans (by linarith [Real.add_one_le_exp ((n : ℝ) * η ^ 2 / 2)]) (Nat.le_ceil _)
    exact_mod_cast h3
  -- Vanishing limits for all `o_n(1)` terms.
  have h_inv_T : Tendsto (fun n : ℕ => (1 : ℝ) / (T n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_nat_zero 1).comp hT_top
  have h_L_div_T : Tendsto (fun n : ℕ => W.L / (T n : ℝ)) atTop (𝓝 0) := by
    have hEq : (fun n : ℕ => W.L / (T n : ℝ)) = fun n => W.L * ((1 : ℝ) / (T n : ℝ)) := by
      funext n; ring
    rw [hEq]; simpa using h_inv_T.const_mul W.L
  have h_2KL_div_T : Tendsto (fun n : ℕ => 2 * (K : ℝ) * W.L / (T n : ℝ)) atTop (𝓝 0) := by
    have hEq : (fun n : ℕ => 2 * (K : ℝ) * W.L / (T n : ℝ)) = fun n => (2 * (K : ℝ) * W.L) * ((1 : ℝ) / (T n : ℝ)) := by
      funext n; ring
    rw [hEq]; simpa using h_inv_T.const_mul (2 * (K : ℝ) * W.L)
  have h_log2_div_n : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_nat_zero (Real.log 2)
  have h_L_div_n : Tendsto (fun n : ℕ => W.L / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_nat_zero W.L
  have h_C_div_n : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_nat_zero C
  have h_bin : Tendsto (fun n : ℕ => binErr W.L η n) atTop (𝓝 0) :=
    tendsto_binErr_zero hLnn hη0
  have h_small : Tendsto (fun n : ℕ => W.L / (n : ℝ) + binErr W.L η n) atTop (𝓝 0) := by
    simpa using h_L_div_n.add h_bin
  have h_inv_n2 : Tendsto (fun n : ℕ => W.L ^ 2 / (τ * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h1 := tendsto_const_div_nat_zero (1 : ℝ)
    have h2 : Tendsto (fun n : ℕ => (W.L ^ 2 / τ) * ((1 / (n : ℝ)) * (1 / (n : ℝ)))) atTop (𝓝 0) := by
      simpa using (h1.mul h1).const_mul (W.L ^ 2 / τ)
    refine h2.congr (fun n => ?_)
    ring
  have h_upd : Tendsto (fun n : ℕ => updVanishErr W.L η τ n) atTop (𝓝 0) := by
    unfold updVanishErr
    have h1 : Tendsto (fun n : ℕ => 2 * η * (W.L / (n : ℝ) + binErr W.L η n)) atTop (𝓝 0) := by
      simpa using h_small.const_mul (2 * η)
    have h2 : Tendsto (fun n : ℕ => ((1 / η) ^ 2 / η ^ 2) * (W.L / (n : ℝ) + binErr W.L η n) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => ((1 / η) ^ 2 / η ^ 2) *
          ((W.L / (n : ℝ) + binErr W.L η n) * (W.L / (n : ℝ) + binErr W.L η n))) atTop (𝓝 0) := by
        have hmul := (h_small.mul h_small).const_mul ((1 / η) ^ 2 / η ^ 2)
        rwa [mul_zero, mul_zero] at hmul
      exact hsq.congr (fun n => by ring)
    simpa using ((h1.add h2).add h_bin).add h_inv_n2
  have h_rate_err : Tendsto (fun n : ℕ => (1 / η) * |R - Real.log (M n : ℝ) / (n : ℝ)|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ => R - Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := R)).sub hM_rate
    simpa using hsub.abs.const_mul (1 / η)
  have h_max : Tendsto (fun n : ℕ => max (Real.log 2 / (n : ℝ)) (W.L / (T n : ℝ))) atTop (𝓝 0) := by
    simpa using h_log2_div_n.max h_L_div_T
  have h_total_vanish : Tendsto (fun n : ℕ =>
      max (Real.log 2 / (n : ℝ)) (W.L / (T n : ℝ)) +
        (D : ℝ) * (updVanishErr W.L η τ n + C / (n : ℝ)) +
        (1 / η) * |R - Real.log (M n : ℝ) / (n : ℝ)|) atTop (𝓝 0) := by
    have hD_part : Tendsto (fun n : ℕ => (D : ℝ) * (updVanishErr W.L η τ n + C / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (h_upd.add h_C_div_n).const_mul (D : ℝ)
    simpa using (h_max.add hD_part).add h_rate_err
  -- Eventual fallback threshold `n * η^2 / 4 ≥ 1` and `3 * n * η^2 / 4 ≥ 2 * K`.
  obtain ⟨N_fb1, hN_fb1⟩ := exists_nat_gt (4 / η ^ 2)
  obtain ⟨N_fb2, hN_fb2⟩ := exists_nat_gt (8 * (K : ℝ) / (3 * η ^ 2))
  have hev_fb : ∀ᶠ n : ℕ in atTop,
      ∀ (k' : Fin (M n)), 3 * η ^ 2 / 4 ≤ Real.log ((k'.1 + 1 : ℕ) : ℝ) / (n : ℝ) →
        T n ≤ k'.1 + 1 ∧ 2 * K ≤ k'.1 + 1 := by
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (max N_fb1 N_fb2), fun n hn k' hr' => ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge : 3 * (n : ℝ) * η ^ 2 / 4 ≤ Real.log ((k'.1 + 1 : ℕ) : ℝ) := by
      have hm := (le_div_iff₀ hnR).mp hr'
      linarith
    have hk'pos : (0 : ℝ) < ((k'.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k'.1)
    have hk'_ge_exp : Real.exp (3 * (n : ℝ) * η ^ 2 / 4) ≤ ((k'.1 + 1 : ℕ) : ℝ) := by
      have h := Real.exp_le_exp.mpr hlog_ge
      rwa [Real.exp_log hk'pos] at h
    have hge1 : 1 ≤ (n : ℝ) * η ^ 2 / 4 := by
      have h1 : 4 / η ^ 2 < (n : ℝ) :=
        lt_of_lt_of_le hN_fb1 (Nat.cast_le.mpr ((le_max_left N_fb1 N_fb2).trans ((le_max_right 1 _).trans hn)))
      have h2 := (div_lt_iff₀ (sq_pos_of_pos hη0)).mp h1
      linarith
    have hexp_ge2 : 2 ≤ Real.exp ((n : ℝ) * η ^ 2 / 4) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * η ^ 2 / 4)]
    have hsplit : Real.exp (3 * (n : ℝ) * η ^ 2 / 4) =
        Real.exp ((n : ℝ) * η ^ 2 / 4) * Real.exp ((n : ℝ) * η ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2_ge1 : 1 ≤ Real.exp ((n : ℝ) * η ^ 2 / 2) :=
      Real.one_le_exp (by positivity)
    have hceil_lt : (Nat.ceil (Real.exp ((n : ℝ) * η ^ 2 / 2)) : ℝ) < Real.exp ((n : ℝ) * η ^ 2 / 2) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hceil_le : Nat.ceil (Real.exp ((n : ℝ) * η ^ 2 / 2)) ≤ k'.1 + 1 := by
      have hR_le : (Nat.ceil (Real.exp ((n : ℝ) * η ^ 2 / 2)) : ℝ) ≤ ((k'.1 + 1 : ℕ) : ℝ) := by
        have hmul : 2 * Real.exp ((n : ℝ) * η ^ 2 / 2) ≤ Real.exp (3 * (n : ℝ) * η ^ 2 / 4) := by
          rw [hsplit]; exact mul_le_mul_of_nonneg_right hexp_ge2 (Real.exp_pos _).le
        linarith
      exact_mod_cast hR_le
    have h2K_le : 2 * K ≤ k'.1 + 1 := by
      have h1 : 8 * (K : ℝ) / (3 * η ^ 2) < (n : ℝ) :=
        lt_of_lt_of_le hN_fb2 (Nat.cast_le.mpr ((le_max_right N_fb1 N_fb2).trans ((le_max_right 1 _).trans hn)))
      have h2 := (div_lt_iff₀ (show 0 < 3 * η ^ 2 by positivity)).mp h1
      have h3 : 2 * (K : ℝ) ≤ 3 * (n : ℝ) * η ^ 2 / 4 := by linarith
      have h4 : 2 * (K : ℝ) ≤ ((k'.1 + 1 : ℕ) : ℝ) := by
        have hexp := Real.add_one_le_exp (3 * (n : ℝ) * η ^ 2 / 4)
        linarith
      exact_mod_cast h4
    exact ⟨(min_le_right _ _).trans hceil_le, h2K_le⟩
  -- Combine all eventual conditions via `filter_upwards`.
  have hev_Dn : ∀ᶠ n : ℕ in atTop, D ≤ n := Filter.eventually_ge_atTop D
  have hev_M2 : ∀ᶠ n : ℕ in atTop, 2 ≤ M n := hM_top.eventually (Filter.eventually_ge_atTop 2)
  have hev_KM2 : ∀ᶠ n : ℕ in atTop, 2 * K ≤ M n := hM_top.eventually (Filter.eventually_ge_atTop (2 * K))
  have hev_T2K : ∀ᶠ n : ℕ in atTop, 2 * K ≤ T n := hT_top.eventually (Filter.eventually_ge_atTop (2 * K))
  have hev_Terr : ∀ᶠ n : ℕ in atTop, 2 * (K : ℝ) * W.L / (T n : ℝ) ≤ η :=
    (h_2KL_div_T.eventually (gt_mem_nhds hη0)).mono (fun _ h => le_of_lt h)
  have hev_small : ∀ᶠ n : ℕ in atTop, W.L / (n : ℝ) + binErr W.L η n ≤ η ^ 2 / 8 :=
    (h_small.eventually (gt_mem_nhds (show 0 < η ^ 2 / 8 by positivity))).mono (fun _ h => le_of_lt h)
  have hev_van : ∀ᶠ n : ℕ in atTop,
      max (Real.log 2 / (n : ℝ)) (W.L / (T n : ℝ)) +
        (D : ℝ) * (updVanishErr W.L η τ n + C / (n : ℝ)) +
        (1 / η) * |R - Real.log (M n : ℝ) / (n : ℝ)| ≤ 94 * C ^ 2 * η :=
    (h_total_vanish.eventually (gt_mem_nhds (show 0 < 94 * C ^ 2 * η by positivity))).mono
      (fun _ h => le_of_lt h)
  filter_upwards [hev_Dn, hev_M2, hev_KM2, hev_T2K, hev_Terr, hev_small, hev_fb, hev_van] with
    n hDn hM2 hKM2 hT2K hTerr hsm hfb hvan
  have hbd := cw_fixed_n_bound W hpos hR hK hη0 hη1 hD1 hD hDn hM2 hKM2 hT2K (min_le_left _ _)
    hTerr hsm hfb
  linarith

/-- **Filter Corollary (`converse_CW_eventually`)**:
    Matches the `cw` hypothesis of `RateChecks.Records.record_formula` directly. -/
theorem converse_CW_eventually {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive)
    (R : ℝ) (hR : 0 ≤ R)
    (M : ℕ → ℕ)
    (hM_top : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun n => Real.log (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    ∀ K (hK : 1 ≤ K) (t : ℝ), 0 < t →
      ∀ᶠ D in atTop, ∀ᶠ n in atTop, V_KD W K D hK R hR ≤ U_n W n (M n) + t := by
  intro K hK t ht
  set C := C_const_CW W R
  have hC4 : 4 ≤ C := four_le_C_const_CW W hR
  have hCpos : 0 < C := by linarith
  let η : ℝ := min (1 / 16) (t / (100 * C ^ 2))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 16 := min_le_left _ _
  have hη_t : 100 * C ^ 2 * η ≤ t := by
    have h1 : η ≤ t / (100 * C ^ 2) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 100 * C ^ 2 by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at h2
  let A : ℝ := 64 * C ^ 2 * η ^ (-6 : ℤ)
  have hA_pos : 0 < A := by
    dsimp [A]
    have hη6 : 0 < η ^ (-6 : ℤ) := zpow_pos hη0 (-6)
    positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := 1 / (4 * A * (K : ℝ))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (2 * A * |Real.log c|)
  rw [Filter.eventually_atTop]
  refine ⟨max 1 D₀, fun D hD_ge => ?_⟩
  have hD1 : 1 ≤ D := (le_max_left 1 D₀).trans hD_ge
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_cond : 64 * C ^ 2 * η ^ (-6 : ℤ) * Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ) := by
    have hlog_split : Real.log (2 * (K : ℝ) * (D : ℝ)) =
        Real.log (c * (2 * (K : ℝ) * (D : ℝ))) - Real.log c := by
      rw [Real.log_mul hc_pos.ne' (by positivity)]; ring
    have hlog_le : Real.log (c * (2 * (K : ℝ) * (D : ℝ))) ≤ c * (2 * (K : ℝ) * (D : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hprod : A * (c * (2 * (K : ℝ) * (D : ℝ))) = (D : ℝ) / 2 := by
      dsimp [c]; field_simp [hA_pos.ne', hKpos.ne']; ring
    have hD_big : 2 * A * |Real.log c| < (D : ℝ) :=
      lt_of_lt_of_le hD₀ (Nat.cast_le.mpr ((le_max_right 1 D₀).trans hD_ge))
    have h1 : A * Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ) / 2 + A * |Real.log c| := by
      have hm := mul_le_mul_of_nonneg_left (show Real.log (2 * (K : ℝ) * (D : ℝ)) ≤
          c * (2 * (K : ℝ) * (D : ℝ)) + |Real.log c| by linarith [neg_le_abs (Real.log c)]) hA_pos.le
      linarith
    change A * Real.log (2 * (K : ℝ) * (D : ℝ)) ≤ (D : ℝ)
    linarith
  filter_upwards [converse_CW W hpos R hR K hK η hη0 hη1 D hD1 hD_cond M hM_top hM_rate] with n hn
  linarith

end FeedbackDMC.TrackA
