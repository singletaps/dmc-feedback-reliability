module

public import FeedbackDMC.FeedbackCode
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Shared Analytic & Finite-Martingale Tools for Feedback DMC Proofs

Provides zero-MeasureTheory analytic and finite-probability building blocks
shared across Tracks A, B, C, and D:

- Shannon entropy `entropy` (`0 ≤ H(Q) ≤ ln |Y|`)
- KL divergence `klDiv` and Gibbs' inequality (`klDiv_nonneg`)
- Gibbs variational identity (`gibbs_variational_le`, `gibbs_variational_attained`)
- Hoeffding's lemma (`log_mgf_le`) and log-sum-exp / softmin 2nd-order Taylor bounds
  (`lse_taylor_upper`, `softmin_taylor_lower`)
- Finite-sum causal-tree martingale `L²` orthogonality (`causal_l2_orthogonality`)
  and bounded-difference variance/L1/Chebyshev bounds (`causal_l2_bound`,
  `causal_l1_bound`, `causal_chebyshev`).
-/

@[expose] public section

namespace FeedbackDMC

open Finset BigOperators

/-! ### 1. Shannon Entropy, KL Divergence, and Gibbs Variational Identity -/

/-- Shannon entropy `H(Q) = -∑_y Q(y) ln Q(y)`. Since `Real.log 0 = 0`, `0 * log 0 = 0`. -/
noncomputable def entropy {Y : Type*} [Fintype Y] (Q : Simplex Y) : ℝ :=
  -∑ y : Y, Q y * Real.log (Q y)

/-- KL divergence `D(Q ‖ P) = ∑_y Q(y) ln (Q(y) / P(y))`. -/
noncomputable def klDiv {Y : Type*} [Fintype Y] (Q : Simplex Y) (P : Y → ℝ) : ℝ :=
  ∑ y : Y, Q y * Real.log (Q y / P y)

lemma entropy_nonneg {Y : Type*} [Fintype Y] (Q : Simplex Y) : 0 ≤ entropy Q := by
  unfold entropy
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro y _
  exact mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y)
    (Real.log_nonpos (Q.nonneg y) (Q.le_one y))

lemma klDiv_nonneg {Y : Type*} [Fintype Y] (Q : Simplex Y) {P : Y → ℝ}
    (hP_nn : ∀ y, 0 ≤ P y) (hP_pos : ∀ y, 0 < Q y → 0 < P y) (hP_sum : ∑ y : Y, P y ≤ 1) :
    0 ≤ klDiv Q P := by
  unfold klDiv
  have hterm : ∀ y : Y, Q y - P y ≤ Q y * Real.log (Q y / P y) := by
    intro y
    by_cases hq : Q y = 0
    · rw [hq, zero_mul, zero_sub]; linarith [hP_nn y]
    · have hqp : 0 < Q y := lt_of_le_of_ne (Q.nonneg y) (Ne.symm hq)
      have hpp : 0 < P y := hP_pos y hqp
      have hlog : Real.log (P y / Q y) ≤ P y / Q y - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hpp hqp)
      have hinv : Real.log (Q y / P y) = -Real.log (P y / Q y) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      have hmul := mul_le_mul_of_nonneg_left hlog hqp.le
      rw [mul_sub, mul_div_cancel₀ _ hqp.ne', mul_one] at hmul
      linarith
  have hsum : ∑ y : Y, (Q y - P y) ≤ ∑ y : Y, Q y * Real.log (Q y / P y) :=
    Finset.sum_le_sum (fun y _ => hterm y)
  rw [Finset.sum_sub_distrib, Q.sum_eq_one] at hsum
  linarith

lemma entropy_le_log_card {Y : Type*} [Fintype Y] [Nonempty Y] (Q : Simplex Y) :
    entropy Q ≤ Real.log (Fintype.card Y : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let U : Simplex Y := Simplex.uniform
  have hkl : 0 ≤ klDiv Q U := klDiv_nonneg Q U.nonneg (fun y _ => by dsimp [U, Simplex.uniform]; positivity)
    (le_of_eq U.sum_eq_one)
  have hrewrite : klDiv Q U = Real.log (Fintype.card Y : ℝ) - entropy Q := by
    unfold klDiv entropy
    have hterm : ∀ y : Y, Q y * Real.log (Q y / U y) =
        Q y * Real.log (Q y) + Q y * Real.log (Fintype.card Y : ℝ) := by
      intro y
      by_cases hq : Q y = 0
      · simp [hq]
      · have hqp : 0 < Q y := lt_of_le_of_ne (Q.nonneg y) (Ne.symm hq)
        dsimp [U, Simplex.uniform]
        rw [div_div_eq_mul_div, div_one, Real.log_mul hqp.ne' hcard_pos.ne', mul_add]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Q.sum_eq_one, one_mul]
    ring
  linarith

lemma klDiv_eq_sub_entropy {Y : Type*} [Fintype Y] (Q : Simplex Y) {P : Y → ℝ}
    (hP : ∀ y, 0 < P y) :
    klDiv Q P = -entropy Q - ∑ y : Y, Q y * Real.log (P y) := by
  unfold klDiv entropy
  have hterm : ∀ y : Y, Q y * Real.log (Q y / P y) =
      Q y * Real.log (Q y) - Q y * Real.log (P y) := by
    intro y
    by_cases hq : Q y = 0
    · simp [hq]
    · have hqp : 0 < Q y := lt_of_le_of_ne (Q.nonneg y) (Ne.symm hq)
      rw [Real.log_div hqp.ne' (hP y).ne', mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib]
  ring

/-- **Gibbs variational upper bound**: `H(Q) + ∑ Q(y) u(y) ≤ ln ∑ exp(u(y))`. -/
lemma gibbs_variational_le {Y : Type*} [Fintype Y] [Nonempty Y]
    (u : Y → ℝ) (Q : Simplex Y) :
    entropy Q + ∑ y : Y, Q y * u y ≤ Real.log (∑ y : Y, Real.exp (u y)) := by
  let Z : ℝ := ∑ y : Y, Real.exp (u y)
  have hZ : 0 < Z := Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  let P : Simplex Y :=
    { val := fun y => Real.exp (u y) / Z
      nonneg := fun y => div_nonneg (Real.exp_pos _).le hZ.le
      sum_eq_one := by rw [← Finset.sum_div, div_self hZ.ne'] }
  have hP_pos : ∀ y, 0 < P y := fun y => div_pos (Real.exp_pos _) hZ
  have hkl : 0 ≤ klDiv Q P := klDiv_nonneg Q P.nonneg (fun y _ => hP_pos y) (le_of_eq P.sum_eq_one)
  rw [klDiv_eq_sub_entropy Q hP_pos] at hkl
  have hlogP : ∀ y : Y, Real.log (P y) = u y - Real.log Z := by
    intro y
    dsimp [P]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  simp_rw [hlogP, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_eq_one, one_mul] at hkl
  linarith

/-- **Gibbs variational attainment**: equality is attained by the Boltzmann distribution. -/
lemma gibbs_variational_attained {Y : Type*} [Fintype Y] [Nonempty Y] (u : Y → ℝ) :
    ∃ Q : Simplex Y, entropy Q + ∑ y : Y, Q y * u y = Real.log (∑ y : Y, Real.exp (u y)) := by
  let Z : ℝ := ∑ y : Y, Real.exp (u y)
  have hZ : 0 < Z := Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  let Q : Simplex Y :=
    { val := fun y => Real.exp (u y) / Z
      nonneg := fun y => div_nonneg (Real.exp_pos _).le hZ.le
      sum_eq_one := by rw [← Finset.sum_div, div_self hZ.ne'] }
  refine ⟨Q, ?_⟩
  unfold entropy
  have hterm : ∀ y : Y, Q y * Real.log (Q y) = Q y * u y - Q y * Real.log Z := by
    intro y
    dsimp [Q]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_eq_one, one_mul]
  ring

/-! ### 2. Hoeffding's Lemma and Log-Sum-Exp / Softmin Second-Order Bounds -/

/-- Elementary bounded-range variance bound: if `a ≤ x i ≤ b`, then `Var_p(x) ≤ (b - a)^2 / 4`. -/
lemma bounded_variance_le {ι : Type*} [Fintype ι] (p : Simplex ι) (x : ι → ℝ) {a b : ℝ}
    (hlo : ∀ i, a ≤ x i) (hhi : ∀ i, x i ≤ b) :
    (∑ i : ι, p i * (x i) ^ 2) - (∑ i : ι, p i * x i) ^ 2 ≤ (b - a) ^ 2 / 4 := by
  let m : ℝ := (a + b) / 2
  let μ : ℝ := ∑ i : ι, p i * x i
  have hshift : (∑ i : ι, p i * (x i - m) ^ 2) =
      (∑ i : ι, p i * (x i) ^ 2) - 2 * m * μ + m ^ 2 := by
    have h1 : ∀ i, p i * (x i - m) ^ 2 = p i * (x i) ^ 2 - 2 * m * (p i * x i) + m ^ 2 * p i := by
      intro i; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_eq_one]
    ring
  have hvar : (∑ i : ι, p i * (x i) ^ 2) - μ ^ 2 =
      (∑ i : ι, p i * (x i - m) ^ 2) - (μ - m) ^ 2 := by linarith
  rw [hvar]
  have hsq : ∀ i : ι, (x i - m) ^ 2 ≤ (b - a) ^ 2 / 4 := by
    intro i
    have h1 : -(b - a) / 2 ≤ x i - m := by dsimp [m]; linarith [hlo i]
    have h2 : x i - m ≤ (b - a) / 2 := by dsimp [m]; linarith [hhi i]
    nlinarith
  have hsum : ∑ i : ι, p i * (x i - m) ^ 2 ≤ (b - a) ^ 2 / 4 := by
    calc ∑ i : ι, p i * (x i - m) ^ 2
        ≤ ∑ i : ι, p i * ((b - a) ^ 2 / 4) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hsq i) (p.nonneg i))
      _ = (b - a) ^ 2 / 4 := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
  nlinarith [sq_nonneg (μ - m)]

/-- **Hoeffding's Lemma**: for any finite distribution `w` and `x : ι → ℝ` with `a ≤ x i ≤ b`,
    `ln (∑ w_i exp(x_i)) ≤ ∑ w_i x_i + (b - a)^2 / 8`. -/
theorem hoeffding_log_mgf {ι : Type*} [Fintype ι] (w : Simplex ι) (x : ι → ℝ) {a b : ℝ}
    (hlo : ∀ i, a ≤ x i) (hhi : ∀ i, x i ≤ b) :
    Real.log (∑ i : ι, w i * Real.exp (x i)) ≤ (∑ i : ι, w i * x i) + (b - a) ^ 2 / 8 := by
  let Z : ℝ → ℝ := fun s => ∑ i : ι, w i * Real.exp (s * x i)
  let N : ℝ → ℝ := fun s => ∑ i : ι, w i * Real.exp (s * x i) * x i
  let Q : ℝ → ℝ := fun s => ∑ i : ι, w i * Real.exp (s * x i) * (x i) ^ 2
  have hZ_pos : ∀ s, 0 < Z s := by
    intro s
    have hsum1 : ∑ i : ι, w i = 1 := w.sum_eq_one
    have hex : ∃ i : ι, 0 < w i := by
      by_contra h
      push Not at h
      have hz : ∑ i : ι, w i = 0 := Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (w.nonneg i))
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos hi₀ (Real.exp_pos _))
      (Finset.single_le_sum (fun i _ => mul_nonneg (w.nonneg i) (Real.exp_pos _).le) (Finset.mem_univ i₀))
  have hZ_deriv : ∀ s, HasDerivAt Z (N s) s := by
    intro s
    have hterm : ∀ i : ι, HasDerivAt (fun t => w i * Real.exp (t * x i))
        (w i * Real.exp (s * x i) * x i) s := by
      intro i
      have h1 : HasDerivAt (fun t => t * x i) (x i) s := by
        simpa using (hasDerivAt_id s).mul_const (x i)
      have h2 := h1.exp
      simpa [mul_assoc, mul_left_comm, mul_comm] using h2.const_mul (w i)
    simpa [Z, N] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  have hN_deriv : ∀ s, HasDerivAt N (Q s) s := by
    intro s
    have hterm : ∀ i : ι, HasDerivAt (fun t => w i * Real.exp (t * x i) * x i)
        (w i * Real.exp (s * x i) * (x i) ^ 2) s := by
      intro i
      have h1 : HasDerivAt (fun t => t * x i) (x i) s := by
        simpa using (hasDerivAt_id s).mul_const (x i)
      have h2 := (h1.exp.const_mul (w i)).mul_const (x i)
      convert h2 using 1
      ring
    simpa [N, Q] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  let ψ : ℝ → ℝ := fun s => Real.log (Z s)
  let ψ' : ℝ → ℝ := fun s => N s / Z s
  have hψ_deriv : ∀ s, HasDerivAt ψ (ψ' s) s := fun s =>
    (hZ_deriv s).log (hZ_pos s).ne'
  have hψ'_deriv : ∀ s, HasDerivAt ψ' ((Q s * Z s - (N s) ^ 2) / (Z s) ^ 2) s := by
    intro s
    have h := (hN_deriv s).div (hZ_deriv s) (hZ_pos s).ne'
    convert h using 1
    ring
  let M : ℝ := (b - a) ^ 2 / 4
  have hψ''_le : ∀ s, (Q s * Z s - (N s) ^ 2) / (Z s) ^ 2 ≤ M := by
    intro s
    let ps : Simplex ι :=
      { val := fun i => w i * Real.exp (s * x i) / Z s
        nonneg := fun i => div_nonneg (mul_nonneg (w.nonneg i) (Real.exp_pos _).le) (hZ_pos s).le
        sum_eq_one := by rw [← Finset.sum_div, div_self (hZ_pos s).ne'] }
    have hv := bounded_variance_le ps x hlo hhi
    have h1 : ∑ i : ι, ps i * (x i) ^ 2 = Q s / Z s := by
      dsimp [ps, Q]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; ring
    have h2 : ∑ i : ι, ps i * x i = N s / Z s := by
      dsimp [ps, N]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, h2] at hv
    have hEq : (Q s * Z s - (N s) ^ 2) / (Z s) ^ 2 = Q s / Z s - (N s / Z s) ^ 2 := by
      field_simp [(hZ_pos s).ne']
    rw [hEq]
    exact hv
  -- Step 1: `g(s) = ψ'(s) - ψ'(0) - M * s` is antitone on `[0, 1]`, so `ψ'(s) ≤ ψ'(0) + M * s`.
  let g : ℝ → ℝ := fun s => ψ' s - ψ' 0 - M * s
  have hg_deriv : ∀ s, HasDerivAt g ((Q s * Z s - (N s) ^ 2) / (Z s) ^ 2 - M) s := by
    intro s
    have h1 := ((hψ'_deriv s).sub_const (ψ' 0)).fun_sub ((hasDerivAt_id s).const_mul M)
    simpa [g] using h1
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (continuous_iff_continuousAt.mpr (fun s => (hg_deriv s).continuousAt)).continuousOn
    · exact fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hg_deriv s).deriv]
      linarith [hψ''_le s]
  have hψ'_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ' s ≤ ψ' 0 + M * s := by
    intro s hs
    have h0 : g s ≤ g 0 := hg_anti (by simp) hs hs.1
    dsimp [g] at h0
    linarith
  -- Step 2: `h(s) = ψ(s) - ψ(0) - ψ'(0) * s - (M / 2) * s^2` is antitone on `[0, 1]`.
  let h : ℝ → ℝ := fun s => ψ s - ψ 0 - ψ' 0 * s - (M / 2) * s ^ 2
  have hh_deriv : ∀ s, HasDerivAt h (ψ' s - ψ' 0 - M * s) s := by
    intro s
    have h1 := (((hψ_deriv s).sub_const (ψ 0)).fun_sub ((hasDerivAt_id s).const_mul (ψ' 0))).fun_sub
      ((hasDerivAt_pow 2 s).const_mul (M / 2))
    have hval : ψ' s - ψ' 0 - M * s = ψ' s - ψ' 0 * 1 - M / 2 * ((2 : ℕ) * s ^ (2 - 1)) := by
      norm_num; ring
    rw [hval]
    exact h1
  have hh_anti : AntitoneOn h (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (continuous_iff_continuousAt.mpr (fun s => (hh_deriv s).continuousAt)).continuousOn
    · exact fun s _ => (hh_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hh_deriv s).deriv]
      have hss : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
      linarith [hψ'_le s hss]
  have h10 : h 1 ≤ h 0 := hh_anti (by simp) (by simp) (by norm_num)
  have hZ0 : Z 0 = 1 := by simp [Z, w.sum_eq_one]
  have hψ0 : ψ 0 = 0 := by simp [ψ, hZ0]
  have hψ'0 : ψ' 0 = ∑ i : ι, w i * x i := by simp [ψ', N, hZ0]
  have hψ1 : ψ 1 = Real.log (∑ i : ι, w i * Real.exp (x i)) := by simp [ψ, Z]
  dsimp [h, M] at h10
  rw [hψ1, hψ0, hψ'0] at h10
  linarith

/-- **Log-sum-exp 2nd-order upper bound** (`lse_taylor_upper`):
    for `τ > 0`, `|t i| ≤ M`, `w_i = e^{d_i/τ} / ∑ e^{d_k/τ}`,
    `τ ln ∑ e^{(d_i + t_i)/τ} ≤ τ ln ∑ e^{d_i/τ} + ∑ w_i t_i + M^2 / (2 τ)`. -/
theorem lse_taylor_upper {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ : ℝ) (hτ : 0 < τ) (d t : ι → ℝ) {M : ℝ} (ht : ∀ i, |t i| ≤ M) :
    let Z := ∑ i : ι, Real.exp (d i / τ)
    let w : ι → ℝ := fun i => Real.exp (d i / τ) / Z
    τ * Real.log (∑ i : ι, Real.exp ((d i + t i) / τ)) ≤
      τ * Real.log Z + (∑ i : ι, w i * t i) + M ^ 2 / (2 * τ) := by
  dsimp only
  let Z := ∑ i : ι, Real.exp (d i / τ)
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  let w : Simplex ι :=
    { val := fun i => Real.exp (d i / τ) / Z
      nonneg := fun i => div_nonneg (Real.exp_pos _).le hZ.le
      sum_eq_one := by rw [← Finset.sum_div, div_self hZ.ne'] }
  have hfac : ∑ i : ι, Real.exp ((d i + t i) / τ) = Z * ∑ i : ι, w i * Real.exp (t i / τ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    rw [add_div, Real.exp_add]
    field_simp [hZ.ne']
  have hpos_rhs : 0 < ∑ i : ι, w i * Real.exp (t i / τ) := by
    apply Finset.sum_pos (fun i _ => mul_pos (div_pos (Real.exp_pos _) hZ) (Real.exp_pos _))
      Finset.univ_nonempty
  rw [hfac, Real.log_mul hZ.ne' hpos_rhs.ne', mul_add]
  have hhoeff := hoeffding_log_mgf w (fun i => t i / τ) (a := -M / τ) (b := M / τ)
    (fun i => div_le_div_of_nonneg_right (neg_le_of_abs_le (ht i)) hτ.le)
    (fun i => div_le_div_of_nonneg_right (le_of_abs_le (ht i)) hτ.le)
  have hmul := mul_le_mul_of_nonneg_left hhoeff hτ.le
  have hlin : τ * ∑ i : ι, w i * (t i / τ) = ∑ i : ι, w i * t i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; field_simp [hτ.ne']
  have hquad : τ * ((M / τ - -M / τ) ^ 2 / 8) = M ^ 2 / (2 * τ) := by
    field_simp [hτ.ne']; ring
  rw [mul_add, hlin, hquad] at hmul
  linarith

/-- **Softmin 2nd-order lower bound** (`softmin_taylor_lower`, dual of `lse_taylor_upper`). -/
theorem softmin_taylor_lower {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ : ℝ) (hτ : 0 < τ) (d t : ι → ℝ) {M : ℝ} (ht : ∀ i, |t i| ≤ M) :
    let Z := ∑ i : ι, Real.exp (-d i / τ);
    let w : ι → ℝ := fun i => Real.exp (-d i / τ) / Z;
    -τ * Real.log Z + (∑ i : ι, w i * t i) - M ^ 2 / (2 * τ) ≤
      -τ * Real.log (∑ i : ι, Real.exp (-(d i + t i) / τ)) := by
  dsimp only
  have h := lse_taylor_upper τ hτ (fun i => -d i) (fun i => -t i)
    (fun i => by rw [abs_neg]; exact ht i)
  dsimp only at h
  have h1 : ∀ i, (-d i + -t i) / τ = -(d i + t i) / τ := fun i => by ring
  have h2 : ∑ i : ι, Real.exp (-d i / τ) / (∑ j : ι, Real.exp (-d j / τ)) * (-t i) =
      -(∑ i : ι, Real.exp (-d i / τ) / (∑ j : ι, Real.exp (-d j / τ)) * t i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  simp_rw [h1] at h
  rw [h2] at h
  linarith

/-! ### 3. Finite-Sum Causal Martingale `L²` Orthogonality & Chebyshev Bounds -/

/-- Prefix of a trajectory `ω : Fin n → α` up to step `s : Fin n`. -/
def trajPref {α : Type*} {n : ℕ} (ω : Fin n → α) (s : Fin n) : Fin s.1 → α :=
  fun u => ω ⟨u.1, lt_trans u.2 s.2⟩

/-- Causal product probability `∏_{s < n} stepProb s (pref_s ω) (ω s)` on `Fin n → α`. -/
noncomputable def causalProb {α : Type*} {n : ℕ}
    (stepProb : (s : Fin n) → (Fin s.1 → α) → α → ℝ) (ω : Fin n → α) : ℝ :=
  ∏ s : Fin n, stepProb s (trajPref ω s) (ω s)

lemma causalProb_nonneg {α : Type*} {n : ℕ}
    {stepProb : (s : Fin n) → (Fin s.1 → α) → α → ℝ}
    (hnn : ∀ s pref a, 0 ≤ stepProb s pref a) (ω : Fin n → α) :
    0 ≤ causalProb stepProb ω :=
  Finset.prod_nonneg (fun s _ => hnn s _ _)

lemma causalProb_sum_one {α : Type*} [Fintype α] :
    ∀ (n : ℕ) (stepProb : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
      (_ : ∀ s pref, ∑ a : α, stepProb s pref a = 1),
    ∑ ω : Fin n → α, causalProb stepProb ω = 1
  | 0, _, _ => by
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [causalProb]
    · intro ω _ hω; exact absurd (funext (fun i => Fin.elim0 i)) hω
    · intro h; exact absurd (Finset.mem_univ _) h
  | n + 1, stepProb, hsum => by
    let e : (Fin (n + 1) → α) ≃ (Fin n → α) × α :=
      { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last n))
        invFun := fun p => snocSeq p.1 p.2
        left_inv := fun ω => by
          funext i; refine Fin.lastCases ?_ ?_ i
          · exact snocSeq_last _ _
          · intro j; exact snocSeq_castSucc _ _ j
        right_inv := fun ⟨ω, a⟩ => by
          ext i
          · exact snocSeq_castSucc ω a i
          · exact snocSeq_last ω a }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    dsimp only [e, Equiv.coe_fn_symm_mk]
    have hstep : ∀ ω : Fin n → α,
        (∑ a : α, causalProb stepProb (snocSeq ω a)) =
        causalProb (fun s => stepProb s.castSucc) ω := by
      intro ω
      have hterm : ∀ a : α, causalProb stepProb (snocSeq ω a) =
          causalProb (fun s => stepProb s.castSucc) ω * stepProb (Fin.last n) ω a := by
        intro a
        unfold causalProb
        rw [Fin.prod_univ_castSucc]
        congr 1
        · apply Finset.prod_congr rfl
          intro s _
          have h1 : snocSeq ω a s.castSucc = ω s := snocSeq_castSucc ω a s
          have h2 : trajPref (snocSeq ω a) s.castSucc = trajPref ω s := by
            funext u; exact snocSeq_castSucc ω a ⟨u.1, lt_trans u.2 s.2⟩
          rw [h1, h2]
        · have h3 : trajPref (snocSeq ω a) (Fin.last n) = ω := by
            funext u; exact snocSeq_castSucc ω a u
          rw [h3, snocSeq_last]
      simp_rw [hterm, ← Finset.mul_sum, hsum, mul_one]
    simp_rw [hstep]
    exact causalProb_sum_one n (fun s => stepProb s.castSucc) (fun s => hsum s.castSucc)

/-- Causal expectation of any function depending only on the first `k` coordinates
    equals the expectation under the truncated `k`-step causal law. -/
lemma causal_expect_prefix {α : Type*} [Fintype α] :
    ∀ {n : ℕ} (stepProb : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
      (_ : ∀ s pref, ∑ a : α, stepProb s pref a = 1)
      (k : ℕ) (hk : k ≤ n) (f : (Fin k → α) → ℝ),
    ∑ ω : Fin n → α, causalProb stepProb ω * f (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hk⟩) =
      ∑ p : Fin k → α,
        causalProb (fun s : Fin k => stepProb ⟨s.1, lt_of_lt_of_le s.2 hk⟩) p * f p
  | 0, stepProb, _, k, hk, f => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rfl
  | n + 1, stepProb, hsum, k, hk, f => by
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · have hk' : k ≤ n := by omega
      let e : (Fin (n + 1) → α) ≃ (Fin n → α) × α :=
        { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last n))
          invFun := fun p => snocSeq p.1 p.2
          left_inv := fun ω => by
            funext i; refine Fin.lastCases ?_ ?_ i
            · exact snocSeq_last _ _
            · intro j; exact snocSeq_castSucc _ _ j
          right_inv := fun ⟨ω, a⟩ => by
            ext i
            · exact snocSeq_castSucc ω a i
            · exact snocSeq_last ω a }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      dsimp only [e, Equiv.coe_fn_symm_mk]
      have hstep : ∀ ω : Fin n → α,
          (∑ a : α, causalProb stepProb (snocSeq ω a) *
              f (fun u => snocSeq ω a ⟨u.1, lt_of_lt_of_le u.2 hk⟩)) =
          causalProb (fun s => stepProb s.castSucc) ω *
              f (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hk'⟩) := by
        intro ω
        have hterm : ∀ a : α, causalProb stepProb (snocSeq ω a) *
              f (fun u => snocSeq ω a ⟨u.1, lt_of_lt_of_le u.2 hk⟩) =
            (causalProb (fun s => stepProb s.castSucc) ω *
              f (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hk'⟩)) *
              stepProb (Fin.last n) ω a := by
          intro a
          have hf_eq : f (fun u => snocSeq ω a ⟨u.1, lt_of_lt_of_le u.2 hk⟩) =
              f (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hk'⟩) := by
            congr 1; funext u; exact snocSeq_castSucc ω a ⟨u.1, lt_of_lt_of_le u.2 hk'⟩
          rw [hf_eq]
          have hcp : causalProb stepProb (snocSeq ω a) =
              causalProb (fun s => stepProb s.castSucc) ω * stepProb (Fin.last n) ω a := by
            unfold causalProb
            rw [Fin.prod_univ_castSucc]
            congr 1
            · apply Finset.prod_congr rfl
              intro s _
              have h1 : snocSeq ω a s.castSucc = ω s := snocSeq_castSucc ω a s
              have h2 : trajPref (snocSeq ω a) s.castSucc = trajPref ω s := by
                funext u; exact snocSeq_castSucc ω a ⟨u.1, lt_trans u.2 s.2⟩
              rw [h1, h2]
            · have h3 : trajPref (snocSeq ω a) (Fin.last n) = ω := by
                funext u; exact snocSeq_castSucc ω a u
              rw [h3, snocSeq_last]
          rw [hcp]; ring
        simp_rw [hterm, ← Finset.mul_sum, hsum, mul_one]
      simp_rw [hstep]
      exact causal_expect_prefix (fun s => stepProb s.castSucc) (fun s => hsum s.castSucc) k hk' f

/-- Martingale cross-term vanishes whenever `s₁ < s₂` and `D s₂` has zero conditional mean. -/
lemma causal_martingale_cross_zero {α : Type*} [Fintype α] {n : ℕ}
    (stepProb : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hsum : ∀ s pref, ∑ a : α, stepProb s pref a = 1)
    (D : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hmean : ∀ s pref, ∑ a : α, stepProb s pref a * D s pref a = 0)
    {s₁ s₂ : Fin n} (hlt : s₁ < s₂) :
    ∑ ω : Fin n → α, causalProb stepProb ω *
      (D s₁ (trajPref ω s₁) (ω s₁) * D s₂ (trajPref ω s₂) (ω s₂)) = 0 := by
  have hk : s₂.1 + 1 ≤ n := s₂.2
  let f : (Fin (s₂.1 + 1) → α) → ℝ := fun p =>
    D s₁ (fun u => p ⟨u.1, by omega⟩) (p ⟨s₁.1, by omega⟩) *
    D s₂ (fun u => p ⟨u.1, by omega⟩) (p (Fin.last s₂.1))
  have h1 := causal_expect_prefix stepProb hsum (s₂.1 + 1) hk f
  have hEq : (∑ ω : Fin n → α, causalProb stepProb ω *
        (D s₁ (trajPref ω s₁) (ω s₁) * D s₂ (trajPref ω s₂) (ω s₂))) =
      ∑ p : Fin (s₂.1 + 1) → α,
        causalProb (fun s : Fin (s₂.1 + 1) => stepProb ⟨s.1, lt_of_lt_of_le s.2 hk⟩) p * f p := by
    rw [← h1]; rfl
  rw [hEq]
  let e : (Fin (s₂.1 + 1) → α) ≃ (Fin s₂.1 → α) × α :=
    { toFun := fun p => (fun i => p i.castSucc, p (Fin.last s₂.1))
      invFun := fun q => snocSeq q.1 q.2
      left_inv := fun p => by
        funext i; refine Fin.lastCases ?_ ?_ i
        · exact snocSeq_last _ _
        · intro j; exact snocSeq_castSucc _ _ j
      right_inv := fun ⟨p, a⟩ => by
        ext i
        · exact snocSeq_castSucc p a i
        · exact snocSeq_last p a }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  dsimp only [e, Equiv.coe_fn_symm_mk]
  apply Finset.sum_eq_zero
  intro p _
  have hterm : ∀ a : α,
      causalProb (fun s : Fin (s₂.1 + 1) => stepProb ⟨s.1, lt_of_lt_of_le s.2 hk⟩) (snocSeq p a) *
        f (snocSeq p a) =
      (causalProb (fun s : Fin s₂.1 => stepProb ⟨s.1, lt_trans s.2 s₂.2⟩) p *
        D s₁ (fun u => p ⟨u.1, lt_trans u.2 hlt⟩) (p ⟨s₁.1, hlt⟩)) *
        (stepProb s₂ p a * D s₂ p a) := by
    intro a
    have hcp : causalProb (fun s : Fin (s₂.1 + 1) => stepProb ⟨s.1, lt_of_lt_of_le s.2 hk⟩) (snocSeq p a) =
        causalProb (fun s : Fin s₂.1 => stepProb ⟨s.1, lt_trans s.2 s₂.2⟩) p * stepProb s₂ p a := by
      unfold causalProb
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl
        intro s _
        have h1' : snocSeq p a s.castSucc = p s := snocSeq_castSucc p a s
        have h2' : trajPref (snocSeq p a) s.castSucc = trajPref p s := by
          funext u; exact snocSeq_castSucc p a ⟨u.1, lt_trans u.2 s.2⟩
        rw [h1', h2']
        rfl
      · have h3' : trajPref (snocSeq p a) (Fin.last s₂.1) = p := by
          funext u; exact snocSeq_castSucc p a u
        rw [h3', snocSeq_last]; rfl
    have hf : f (snocSeq p a) = D s₁ (fun u => p ⟨u.1, lt_trans u.2 hlt⟩) (p ⟨s₁.1, hlt⟩) * D s₂ p a := by
      dsimp [f]
      have ha1 : snocSeq p a ⟨s₁.1, by omega⟩ = p ⟨s₁.1, hlt⟩ :=
        snocSeq_castSucc p a ⟨s₁.1, hlt⟩
      have ha2 : (fun u : Fin s₁.1 => snocSeq p a ⟨u.1, by omega⟩) =
          (fun u : Fin s₁.1 => p ⟨u.1, lt_trans u.2 hlt⟩) := by
        funext u; exact snocSeq_castSucc p a ⟨u.1, lt_trans u.2 hlt⟩
      have ha3 : (fun u : Fin s₂.1 => snocSeq p a ⟨u.1, by omega⟩) = p := by
        funext u; exact snocSeq_castSucc p a u
      rw [ha1, ha2, ha3, snocSeq_last]
    rw [hcp, hf]; ring
  simp_rw [hterm, ← Finset.mul_sum, hmean s₂ p, mul_zero]

/-- **Finite-sum causal martingale `L²` orthogonality**:
    `E[(∑_s D_s)^2] = ∑_s E[D_s^2]`. -/
theorem causal_l2_orthogonality {α : Type*} [Fintype α] {n : ℕ}
    (stepProb : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hsum : ∀ s pref, ∑ a : α, stepProb s pref a = 1)
    (D : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hmean : ∀ s pref, ∑ a : α, stepProb s pref a * D s pref a = 0) :
    ∑ ω : Fin n → α, causalProb stepProb ω * (∑ s : Fin n, D s (trajPref ω s) (ω s)) ^ 2 =
      ∑ s : Fin n, ∑ ω : Fin n → α, causalProb stepProb ω * (D s (trajPref ω s) (ω s)) ^ 2 := by
  have hexpand : ∀ ω : Fin n → α,
      causalProb stepProb ω * (∑ s : Fin n, D s (trajPref ω s) (ω s)) ^ 2 =
      ∑ s₁ : Fin n, ∑ s₂ : Fin n,
        causalProb stepProb ω * (D s₁ (trajPref ω s₁) (ω s₁) * D s₂ (trajPref ω s₂) (ω s₂)) := by
    intro ω
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s₁ _
    rw [Finset.mul_sum]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s₁ _
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single s₁]
  · apply Finset.sum_congr rfl; intro ω _; rw [sq]
  · intro s₂ _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := causal_martingale_cross_zero stepProb hsum D hmean hlt
      convert h using 1
      apply Finset.sum_congr rfl; intro ω _; ring
    · exact causal_martingale_cross_zero stepProb hsum D hmean hgt
  · intro h; exact absurd (Finset.mem_univ s₁) h

/-- Bounded-difference `L²` bound: if `|D_s| ≤ B`, then `E[(∑ D_s)^2] ≤ n * B^2`. -/
theorem causal_l2_bound {α : Type*} [Fintype α] {n : ℕ}
    (stepProb : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hnn : ∀ s pref a, 0 ≤ stepProb s pref a)
    (hsum : ∀ s pref, ∑ a : α, stepProb s pref a = 1)
    (D : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hmean : ∀ s pref, ∑ a : α, stepProb s pref a * D s pref a = 0)
    {B : ℝ} (_hB : 0 ≤ B) (hbd : ∀ s pref a, |D s pref a| ≤ B) :
    ∑ ω : Fin n → α, causalProb stepProb ω * (∑ s : Fin n, D s (trajPref ω s) (ω s)) ^ 2 ≤
      (n : ℝ) * B ^ 2 := by
  rw [causal_l2_orthogonality stepProb hsum D hmean]
  calc ∑ s : Fin n, ∑ ω : Fin n → α, causalProb stepProb ω * (D s (trajPref ω s) (ω s)) ^ 2
      ≤ ∑ _s : Fin n, ∑ ω : Fin n → α, causalProb stepProb ω * B ^ 2 := by
        apply Finset.sum_le_sum; intro s _
        apply Finset.sum_le_sum; intro ω _
        apply mul_le_mul_of_nonneg_left _ (causalProb_nonneg hnn ω)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd s _ _) 2
    _ = (n : ℝ) * B ^ 2 := by
        have h1 : (∑ ω : Fin n → α, causalProb stepProb ω * B ^ 2) = B ^ 2 := by
          rw [← Finset.sum_mul, causalProb_sum_one n stepProb hsum, one_mul]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h1]

/-- Bounded-difference `L¹` bound via Cauchy-Schwarz: `E[|∑ D_s|] ≤ B * √n`. -/
theorem causal_l1_bound {α : Type*} [Fintype α] {n : ℕ}
    (stepProb : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hnn : ∀ s pref a, 0 ≤ stepProb s pref a)
    (hsum : ∀ s pref, ∑ a : α, stepProb s pref a = 1)
    (D : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hmean : ∀ s pref, ∑ a : α, stepProb s pref a * D s pref a = 0)
    {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ s pref a, |D s pref a| ≤ B) :
    ∑ ω : Fin n → α, causalProb stepProb ω * |∑ s : Fin n, D s (trajPref ω s) (ω s)| ≤
      B * Real.sqrt (n : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → α))
    (fun ω => Real.sqrt (causalProb stepProb ω))
    (fun ω => Real.sqrt (causalProb stepProb ω) * |∑ s : Fin n, D s (trajPref ω s) (ω s)|)
  have hL : ∑ ω : Fin n → α, Real.sqrt (causalProb stepProb ω) *
        (Real.sqrt (causalProb stepProb ω) * |∑ s : Fin n, D s (trajPref ω s) (ω s)|) =
      ∑ ω : Fin n → α, causalProb stepProb ω * |∑ s : Fin n, D s (trajPref ω s) (ω s)| := by
    apply Finset.sum_congr rfl; intro ω _
    rw [← mul_assoc, Real.mul_self_sqrt (causalProb_nonneg hnn ω)]
  have hR1 : ∑ ω : Fin n → α, (Real.sqrt (causalProb stepProb ω)) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (causalProb_nonneg hnn _)]
    exact causalProb_sum_one n stepProb hsum
  have hR2 : ∑ ω : Fin n → α,
        (Real.sqrt (causalProb stepProb ω) * |∑ s : Fin n, D s (trajPref ω s) (ω s)|) ^ 2 =
      ∑ ω : Fin n → α, causalProb stepProb ω * (∑ s : Fin n, D s (trajPref ω s) (ω s)) ^ 2 := by
    apply Finset.sum_congr rfl; intro ω _
    rw [mul_pow, Real.sq_sqrt (causalProb_nonneg hnn ω), sq_abs]
  rw [hL, hR1, hR2, one_mul] at hcs
  have hl2 := causal_l2_bound stepProb hnn hsum D hmean hB hbd
  have hsq : (∑ ω : Fin n → α, causalProb stepProb ω * |∑ s : Fin n, D s (trajPref ω s) (ω s)|) ^ 2 ≤
      (B * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  have hnn_sum : 0 ≤ ∑ ω : Fin n → α, causalProb stepProb ω * |∑ s : Fin n, D s (trajPref ω s) (ω s)| :=
    Finset.sum_nonneg (fun ω _ => mul_nonneg (causalProb_nonneg hnn ω) (abs_nonneg _))
  nlinarith [mul_nonneg hB (Real.sqrt_nonneg (n : ℝ))]

/-- Bounded-difference Chebyshev tail bound: `P(|∑ D_s| ≥ ε) ≤ n * B^2 / ε^2`. -/
theorem causal_chebyshev {α : Type*} [Fintype α] {n : ℕ}
    (stepProb : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hnn : ∀ s pref a, 0 ≤ stepProb s pref a)
    (hsum : ∀ s pref, ∑ a : α, stepProb s pref a = 1)
    (D : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hmean : ∀ s pref, ∑ a : α, stepProb s pref a * D s pref a = 0)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hbd : ∀ s pref a, |D s pref a| ≤ B) :
    (∑ ω : Fin n → α, if ε ≤ |∑ s : Fin n, D s (trajPref ω s) (ω s)| then causalProb stepProb ω else 0) ≤
      (n : ℝ) * B ^ 2 / ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [le_div_iff₀ hε2]
  calc (∑ ω : Fin n → α,
          if ε ≤ |∑ s : Fin n, D s (trajPref ω s) (ω s)| then causalProb stepProb ω else 0) * ε ^ 2
      = ∑ ω : Fin n → α,
          (if ε ≤ |∑ s : Fin n, D s (trajPref ω s) (ω s)| then causalProb stepProb ω * ε ^ 2 else 0) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
    _ ≤ ∑ ω : Fin n → α, causalProb stepProb ω * (∑ s : Fin n, D s (trajPref ω s) (ω s)) ^ 2 := by
        apply Finset.sum_le_sum; intro ω _
        split_ifs with h
        · apply mul_le_mul_of_nonneg_left _ (causalProb_nonneg hnn ω)
          rw [← sq_abs (∑ s : Fin n, D s (trajPref ω s) (ω s))]
          exact pow_le_pow_left₀ hε.le h 2
        · exact mul_nonneg (causalProb_nonneg hnn ω) (sq_nonneg _)
    _ ≤ (n : ℝ) * B ^ 2 := causal_l2_bound stepProb hnn hsum D hmean hB hbd

end FeedbackDMC
