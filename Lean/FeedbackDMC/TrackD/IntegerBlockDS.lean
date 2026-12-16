module

public import FeedbackDMC.TrackD.PlanLP
public import RateChecks.CriticalMix
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences

/-!
# Single-Block Integer Realization by Joint Type (`DS`)

Formalizes the single-block adaptive feedback encoder realization (`普通段的整数实现.md`, `DS`)
for Track D, including Catches #4 and #5 from the G20 blueprint:

1. Elementary bounds (`log_one_add_ge`, `reserve_sum_poly`, `asymptotic_block_err_bound`)
   and prefix helpers (`prefixLen`).
2. Empirical distributions (`empOutputDist`, `jointCount`, `empJointType`, `encJointType`),
   the support polytope `jointSuppPolytope`, conditional KL divergence `jointCondDiv` (`I_W`),
   uniform continuity on `jointSuppPolytope`, exact evaluation `I_W(κ P_x Q_y 1_{S_x}) = divCost W P Q`,
   and the block-type change-of-measure identity `pathProb_eq_typeAuxProb_mul_exp_neg_jointCondDiv`
   (plus corollary `jointCondDiv_le_neg_log_pathProb_div`).
3. Canonical `ℓ∞`-projection `projOptOutput` onto `optOutputDists W` (`𝒬`) and Catch #5
   compactness bypass (`optOutputDefect` `φ_𝒬(Θ) = ∑_x max(1 - κ Θ(S_x), 0) → 0 ⇒ dist(Θ, 𝒬) → 0`).
4. Deterministic floor-and-fill integer rounding (`roundAlloc`) with per-input error `≤ 1`.
5. Strictly causal single-block state machine (`DSBlockRule`, `ds_integer_block_core`, and
   `DU`-ready `ds_integer_block`) with Catch #4 uniform `F_j ∈ [1/2, 3/2]`, `RateChecks.CriticalMix`
   stock/propagation bounds, and `Analytic.causal_chebyshev` exception control.
-/

@[expose] public section

namespace FeedbackDMC.TrackD

open Finset BigOperators Filter Topology

/-! ### 1. Elementary Inequalities, Prefix Helpers, and Asymptotic Error Bound -/

/-- Elementary lower bound `v - 2 v^2 ≤ ln(1 + v)` for all `|v| ≤ 1/2`. -/
lemma log_one_add_ge {v : ℝ} (hv : |v| ≤ 1 / 2) :
    v - 2 * v ^ 2 ≤ Real.log (1 + v) := by
  have hlo : -(1 / 2 : ℝ) ≤ v := (abs_le.mp hv).1
  have hpos : 0 < 1 + v := by linarith
  have hinv_pos : 0 < (1 + v)⁻¹ := inv_pos.mpr hpos
  have hlog := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlog
  have hge : 1 - (1 + v)⁻¹ ≤ Real.log (1 + v) := by linarith
  have halg : v - 2 * v ^ 2 ≤ 1 - (1 + v)⁻¹ := by
    have h1 : 1 - (1 + v)⁻¹ - (v - 2 * v ^ 2) = v ^ 2 * (1 + 2 * v) / (1 + v) := by
      field_simp [hpos.ne']
      ring
    have hnn : 0 ≤ v ^ 2 * (1 + 2 * v) / (1 + v) :=
      div_nonneg (mul_nonneg (sq_nonneg v) (by linarith)) hpos.le
    linarith
  exact halg.trans hge

/-- Universe-polymorphic reserve sum inequality via `RateChecks.Boundary.reserve_scalar`. -/
lemma reserve_sum_poly {ι : Type*} [Fintype ι] {s t γ e : ℝ} (z q : ι → ℝ)
    (hs : t ≤ s + γ * (∑ i : ι, z i * (q i - 1)) + e) :
    t + (∑ i : ι, z i * (1 + γ * (1 - q i))) ≤ s + (∑ i : ι, z i) + e := by
  have hterm : ∀ i : ι, z i * (1 + γ * (1 - q i)) = z i - γ * (z i * (q i - 1)) := by
    intro i
    have hsc := RateChecks.Boundary.reserve_scalar 0 (z i) γ (q i) 1
    linarith
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Prefix of length `t.1` of a sequence `y : Fin N → Y` (for `t : Fin (N + 1)`). -/
def prefixLen {Y : Type*} {N : ℕ} (y : Fin N → Y) (t : Fin (N + 1)) : Fin t.1 → Y :=
  fun s => y ⟨s.1, lt_of_lt_of_le s.2 (Nat.lt_succ_iff.mp t.2)⟩

@[simp]
lemma prefixLen_zero {Y : Type*} {N : ℕ} (y : Fin N → Y) :
    prefixLen y 0 = Fin.elim0 := by
  funext s
  exact Fin.elim0 s

@[simp]
lemma prefixLen_last {Y : Type*} {N : ℕ} (y : Fin N → Y) :
    prefixLen y (Fin.last N) = y := by
  funext s
  rfl

lemma prefixLen_castSucc {Y : Type*} {N : ℕ} (y : Fin N → Y) (t : Fin N) :
    prefixLen y t.castSucc = prefixOf y t := rfl

lemma prefixLen_succ_eq_snoc {Y : Type*} {N : ℕ} (y : Fin N → Y) (t : Fin N) :
    prefixLen y t.succ = snocSeq (prefixLen y t.castSucc) (y t) := by
  funext s
  refine Fin.lastCases ?_ ?_ s
  · simp [prefixLen, snocSeq]
  · intro j
    simp [prefixLen, snocSeq]

/-- Elementary stretched-exponential decay: for `κ > 1`, `h_blk > 0`, `N_min`, `ε_err > 0`,
    once `n` is large enough, every `(q, N)` with `⌈√n⌉ ≤ q - N` and `h_blk * n ≤ N ≤ n`
    satisfies `N_min ≤ N` and `N * d * (N + 1)^(d * m) / κ^(q - N) ≤ ε_err`. -/
lemma asymptotic_block_err_bound {κ h_blk ε_err : ℝ}
    (hκ : 1 < κ) (hh : 0 < h_blk) (hε : 0 < ε_err) (d m N_min : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ q N : ℕ,
      Nat.ceil (Real.sqrt (n : ℝ)) ≤ q - N →
      h_blk * (n : ℝ) ≤ (N : ℝ) →
      N ≤ n →
      N_min ≤ N ∧
      (N : ℝ) * (d : ℝ) * ((N : ℝ) + 1) ^ (d * m) / κ ^ (q - N) ≤ ε_err := by
  let K : ℕ := d * m + 1
  let c : ℝ := Real.log κ
  have hc_pos : 0 < c := Real.log_pos hκ
  let Cconst : ℝ :=
    (d : ℝ) * (2 : ℝ) ^ K * ((Nat.factorial (2 * K + 1) : ℝ)) / (c ^ (2 * K + 1) * ε_err)
  have hC_nn : 0 ≤ Cconst := by
    dsimp only [Cconst]
    positivity
  let n1 : ℕ := Nat.ceil ((N_min : ℝ) / h_blk)
  let n2 : ℕ := Nat.ceil (Cconst ^ 2) + 1
  refine ⟨max 1 (max n1 n2), fun n hn q N hqN hNlo hNhi => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnn1 : n1 ≤ n := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hnn2 : n2 ≤ n := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · have h1 : (N_min : ℝ) / h_blk ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hnn1)
    have h2 : (N_min : ℝ) ≤ h_blk * (n : ℝ) := by
      have hmul := (div_le_iff₀ hh).mp h1
      linarith
    exact_mod_cast h2.trans hNlo
  · have hκ_pos : 0 < κ := by linarith
    have hκpow_pos : 0 < κ ^ (q - N) := pow_pos hκ_pos (q - N)
    -- Step 1: bound numerator by `d * 2^K * n^K`
    have hN_le_n : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNhi
    have hnum_le : (N : ℝ) * (d : ℝ) * ((N : ℝ) + 1) ^ (d * m) ≤
        (d : ℝ) * (2 : ℝ) ^ K * (n : ℝ) ^ K := by
      have hN1_le : (N : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hpow1 : ((N : ℝ) + 1) ^ (d * m) ≤ (2 * (n : ℝ)) ^ (d * m) :=
        pow_le_pow_left₀ (by positivity) hN1_le (d * m)
      have hN_le_2n : (N : ℝ) ≤ 2 * (n : ℝ) := by linarith
      calc (N : ℝ) * (d : ℝ) * ((N : ℝ) + 1) ^ (d * m)
          = (d : ℝ) * ((N : ℝ) * ((N : ℝ) + 1) ^ (d * m)) := by ring
        _ ≤ (d : ℝ) * ((2 * (n : ℝ)) * (2 * (n : ℝ)) ^ (d * m)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
            exact mul_le_mul hN_le_2n hpow1 (by positivity) (by positivity)
        _ = (d : ℝ) * (2 * (n : ℝ)) ^ K := by
            dsimp only [K]; rw [pow_succ']
        _ = (d : ℝ) * (2 : ℝ) ^ K * (n : ℝ) ^ K := by rw [mul_pow]; ring
    -- Step 2: lower bound `κ^(q - N) ≥ c^(2K+1) / (2K+1)! * n^K * √n`
    let u : ℝ := Real.sqrt (n : ℝ) * c
    have hu_nn : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) hc_pos.le
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((q - N : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hqN)
    have hexp_le_pow : Real.exp u ≤ κ ^ (q - N) := by
      have hpow_eq : κ ^ (q - N) = Real.exp (((q - N : ℕ) : ℝ) * c) := by
        dsimp only [c]
        rw [Real.exp_nat_mul, Real.exp_log hκ_pos]
      rw [hpow_eq]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsqrt_le hc_pos.le)
    have htaylor : u ^ (2 * K + 1) / (Nat.factorial (2 * K + 1) : ℝ) ≤ Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu_nn (2 * K + 2)
      have hmem : 2 * K + 1 ∈ Finset.range (2 * K + 2) := Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hsingle := Finset.single_le_sum (f := fun i => u ^ i / (Nat.factorial i : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hu_nn i) (Nat.cast_nonneg _)) hmem
      exact hsingle.trans hsum
    have hu_pow : u ^ (2 * K + 1) = c ^ (2 * K + 1) * (n : ℝ) ^ K * Real.sqrt (n : ℝ) := by
      dsimp only [u]
      rw [mul_pow, pow_succ, pow_mul, Real.sq_sqrt hn_pos.le]
      ring
    have hden_ge : c ^ (2 * K + 1) * (n : ℝ) ^ K * Real.sqrt (n : ℝ) /
        (Nat.factorial (2 * K + 1) : ℝ) ≤ κ ^ (q - N) := by
      rw [← hu_pow]
      exact htaylor.trans hexp_le_pow
    -- Step 3: `Cconst ≤ √n`
    have hC_le_sqrt : Cconst ≤ Real.sqrt (n : ℝ) := by
      have hsq : Cconst ^ 2 ≤ (n : ℝ) := by
        have h1 : Cconst ^ 2 ≤ (Nat.ceil (Cconst ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Cconst ^ 2) : ℝ) ≤ (n : ℝ) := by
          have : Nat.ceil (Cconst ^ 2) ≤ n := by omega
          exact_mod_cast this
        exact h1.trans h2
      have hsqrt_sq : Real.sqrt (Cconst ^ 2) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hC_nn] at hsqrt_sq
    -- Step 4: combine
    rw [div_le_iff₀ hκpow_pos]
    have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * K + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hc_pow_pos : 0 < c ^ (2 * K + 1) := pow_pos hc_pos _
    have hC_mul : (d : ℝ) * (2 : ℝ) ^ K * (Nat.factorial (2 * K + 1) : ℝ) ≤
        ε_err * c ^ (2 * K + 1) * Real.sqrt (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hC_le_sqrt (mul_nonneg hε.le hc_pow_pos.le)
      have hcancel : ε_err * c ^ (2 * K + 1) * Cconst =
          (d : ℝ) * (2 : ℝ) ^ K * (Nat.factorial (2 * K + 1) : ℝ) := by
        dsimp only [Cconst]
        field_simp [hε.ne', hc_pow_pos.ne']
      linarith
    have hstep1 : (d : ℝ) * (2 : ℝ) ^ K * (n : ℝ) ^ K ≤
        ε_err * (c ^ (2 * K + 1) * (n : ℝ) ^ K * Real.sqrt (n : ℝ) /
          (Nat.factorial (2 * K + 1) : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hC_mul (pow_nonneg hn_pos.le K)
      have hdiv := div_le_div_of_nonneg_right hmul hfac_pos.le
      have hL : (d : ℝ) * (2 : ℝ) ^ K * (Nat.factorial (2 * K + 1) : ℝ) * (n : ℝ) ^ K /
          (Nat.factorial (2 * K + 1) : ℝ) = (d : ℝ) * (2 : ℝ) ^ K * (n : ℝ) ^ K := by
        field_simp [hfac_pos.ne']
      have hR : ε_err * c ^ (2 * K + 1) * Real.sqrt (n : ℝ) * (n : ℝ) ^ K /
          (Nat.factorial (2 * K + 1) : ℝ) =
          ε_err * (c ^ (2 * K + 1) * (n : ℝ) ^ K * Real.sqrt (n : ℝ) /
            (Nat.factorial (2 * K + 1) : ℝ)) := by ring
      linarith
    exact hnum_le.trans (hstep1.trans (mul_le_mul_of_nonneg_left hden_ge hε.le))

/-! ### 2. Empirical Distributions, Joint Types, and Conditional KL Divergence `I_W` -/

/-- Empirical output distribution `Θ(y^N)` of a nonempty output block `y : Fin N → Y`. -/
noncomputable def empOutputDist {Y : Type*} [Fintype Y] {N : ℕ} (hN : 0 < N)
    (y : Fin N → Y) : Simplex Y where
  val y' := by
    classical
    exact ((Finset.univ.filter (fun t : Fin N => y t = y')).card : ℝ) / (N : ℝ)
  nonneg y' := by
    classical
    positivity
  sum_eq_one := by
    classical
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [← Finset.sum_div]
    have hcard : ∑ y' : Y, (Finset.univ.filter (fun t : Fin N => y t = y')).card = N := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
        (t := (Finset.univ : Finset Y)) (f := y) (fun _ _ => Finset.mem_univ _)
      simpa using h.symm
    have hcast : (∑ y' : Y, ((Finset.univ.filter (fun t : Fin N => y t = y')).card : ℝ)) = (N : ℝ) := by
      exact_mod_cast hcard
    rw [hcast, div_self hNpos.ne']

lemma empOutputDist_apply {Y : Type*} [Fintype Y] {N : ℕ} (hN : 0 < N)
    (y : Fin N → Y) (y' : Y) :
    letI := Classical.decEq Y
    empOutputDist hN y y' = ((Finset.univ.filter (fun t : Fin N => y t = y')).card : ℝ) / (N : ℝ) := by
  classical
  rfl

lemma rowSuppMass_empOutputDist {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {N : ℕ} (hN : 0 < N) (y : Fin N → Y) (x : X) :
    letI := Classical.decPred (fun t : Fin N => 0 < W.prob x (y t))
    rowSuppMass W (empOutputDist hN y) x =
      ((Finset.univ.filter (fun t : Fin N => 0 < W.prob x (y t))).card : ℝ) / (N : ℝ) := by
  classical
  unfold rowSuppMass
  simp_rw [empOutputDist_apply]
  rw [← Finset.sum_div]
  congr 1
  have hcard :
      ∑ y' ∈ W.supp x, (Finset.univ.filter (fun t : Fin N => y t = y')).card =
        (Finset.univ.filter (fun t : Fin N => 0 < W.prob x (y t))).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun t : Fin N => 0 < W.prob x (y t)))
      (t := W.supp x) (f := y) (fun t ht => (W.mem_supp_iff x (y t)).mpr (Finset.mem_filter.mp ht).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun y' hy' => ?_
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨h.symm ▸ (W.mem_supp_iff x y').mp hy', h⟩
    · exact And.right
  exact_mod_cast hcard

/-- Joint count table `(x, y) ↦ #{t | xs t = x ∧ ys t = y}` of a length-`N` pair `(xs, ys)`. -/
noncomputable def jointCount {X Y : Type*} {N : ℕ} (xs : Fin N → X) (ys : Fin N → Y)
    (p : X × Y) : ℕ := by
  classical
  exact (Finset.univ.filter (fun t : Fin N => xs t = p.1 ∧ ys t = p.2)).card

lemma sum_jointCount {X Y : Type*} [Fintype X] [Fintype Y] {N : ℕ}
    (xs : Fin N → X) (ys : Fin N → Y) :
    ∑ p : X × Y, jointCount xs ys p = N := by
  classical
  unfold jointCount
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset (X × Y))) (f := fun t => (xs t, ys t))
    (fun _ _ => Finset.mem_univ _)
  have hrew : ∀ p : X × Y,
      (Finset.univ.filter (fun t : Fin N => (xs t, ys t) = p)).card =
      (Finset.univ.filter (fun t : Fin N => xs t = p.1 ∧ ys t = p.2)).card := by
    intro p; simp [Prod.ext_iff]
  simp_rw [hrew] at h
  simpa using h.symm

lemma jointCount_le {X Y : Type*} {N : ℕ} (xs : Fin N → X) (ys : Fin N → Y) (p : X × Y) :
    jointCount xs ys p ≤ N := by
  classical
  unfold jointCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Empirical joint type `ζ(xs, ys) ∈ Δ(X × Y)`. -/
noncomputable def empJointType {X Y : Type*} [Fintype X] [Fintype Y] {N : ℕ} (hN : 0 < N)
    (xs : Fin N → X) (ys : Fin N → Y) : Simplex (X × Y) where
  val p := (jointCount xs ys p : ℝ) / (N : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [← Finset.sum_div]
    have hcast : (∑ p : X × Y, (jointCount xs ys p : ℝ)) = (N : ℝ) := by
      exact_mod_cast sum_jointCount xs ys
    rw [hcast, div_self hNpos.ne']

/-- Empirical joint type induced by a causal encoder `enc`, message `i`, and output block `y`. -/
noncomputable def encJointType {X Y : Type*} [Fintype X] [Fintype Y] {N m₀ : ℕ} (hN : 0 < N)
    (enc : FeedbackEncoder X Y N m₀) (i : Fin m₀) (y : Fin N → Y) : Simplex (X × Y) :=
  empJointType hN (fun t => enc.encode t i (prefixOf y t)) y

/-- Support polytope `𝒥_W = { ζ ∈ Δ(X × Y) | W(y|x) = 0 → ζ(x, y) = 0 }`. -/
def jointSuppPolytope {X Y : Type*} [Fintype X] [Fintype Y] (W : DMC X Y) : Set (X × Y → ℝ) :=
  { ζ | (∀ p, 0 ≤ ζ p) ∧ (∑ p : X × Y, ζ p = 1) ∧ ∀ x y, W.prob x y = 0 → ζ (x, y) = 0 }

lemma encJointType_mem_jointSuppPolytope {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {N m₀ : ℕ} (hN : 0 < N) (enc : FeedbackEncoder X Y N m₀)
    (i : Fin m₀) (y : Fin N → Y) (hpos : 0 < pathProb W enc i y) :
    (encJointType hN enc i y).val ∈ jointSuppPolytope W := by
  classical
  refine ⟨(encJointType hN enc i y).nonneg, (encJointType hN enc i y).sum_eq_one, ?_⟩
  intro x y' hW0
  change (jointCount (fun t => enc.encode t i (prefixOf y t)) y (x, y') : ℝ) / (N : ℝ) = 0
  have hcnt0 : jointCount (fun t => enc.encode t i (prefixOf y t)) y (x, y') = 0 := by
    unfold jointCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ⟨hx, hy⟩
    have hstep_pos : 0 < W.prob (enc.encode t i (prefixOf y t)) (y t) := by
      by_contra hnot
      have h0 : W.prob (enc.encode t i (prefixOf y t)) (y t) = 0 :=
        le_antisymm (not_lt.mp hnot) (W.nonneg _ _)
      have hprod0 : pathProb W enc i y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) h0
      linarith
    dsimp only at hx hy
    rw [hx, hy, hW0] at hstep_pos
    exact lt_irrefl 0 hstep_pos
  simp [hcnt0]

private lemma continuous_sum_finset_ds {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α => (0 : ℝ))
  | insert a s ha ih =>
    have hEq : (fun x : α => ∑ i ∈ insert a s, f i x) = fun x : α => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Compactness of the joint support polytope `𝒥_W ⊂ (X × Y → ℝ)`. -/
lemma isCompact_jointSuppPolytope {X Y : Type*} [Fintype X] [Fintype Y] (W : DMC X Y) :
    IsCompact (jointSuppPolytope W) := by
  have hsub : jointSuppPolytope W ⊆ Set.pi Set.univ (fun _ : X × Y => Set.Icc (0 : ℝ) 1) := by
    intro ζ ⟨hnn, hsum, _⟩ p _
    refine ⟨hnn p, ?_⟩
    have hle := Finset.single_le_sum (fun q _ => hnn q) (Finset.mem_univ p)
    linarith
  have hclosed : IsClosed (jointSuppPolytope W) := by
    have hEq : jointSuppPolytope W =
        (⋂ p : X × Y, { ζ : X × Y → ℝ | 0 ≤ ζ p }) ∩
        { ζ : X × Y → ℝ | ∑ p : X × Y, ζ p = 1 } ∩
        ⋂ p : X × Y, { ζ : X × Y → ℝ | W.prob p.1 p.2 = 0 → ζ p = 0 } := by
      ext ζ
      simp only [jointSuppPolytope, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall]
      tauto
    rw [hEq]
    refine ((isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)).inter
      (isClosed_eq (continuous_sum_finset_ds _ (fun p (ζ : X × Y → ℝ) => ζ p)
        fun p _ => continuous_apply p) continuous_const)).inter
      (isClosed_iInter fun p => ?_)
    by_cases hW : W.prob p.1 p.2 = 0
    · simp only [hW, true_implies]
      exact isClosed_eq (continuous_apply p) continuous_const
    · simp only [hW, false_implies, Set.ofPred_true, isClosed_univ]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Conditional KL divergence `I_W(ζ) = ∑_{x, y} ζ(x, y) ln(ζ(x, y) / (ζ_X(x) W(y | x)))` (`DS` (1)). -/
noncomputable def jointCondDiv {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (ζ : X × Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, ζ (x, y) * Real.log (ζ (x, y) / ((∑ y' : Y, ζ (x, y')) * W.prob x y))

/-- Globally continuous entropy-difference formula matching `jointCondDiv` on `jointSuppPolytope W`. -/
noncomputable def jointCondDivCont {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (ζ : X × Y → ℝ) : ℝ := by
  classical
  exact (∑ x : X, ∑ y : Y, ζ (x, y) * Real.log (ζ (x, y))) -
    (∑ x : X, (∑ y : Y, ζ (x, y)) * Real.log (∑ y : Y, ζ (x, y))) -
    (∑ x : X, ∑ y : Y, if 0 < W.prob x y then ζ (x, y) * Real.log (W.prob x y) else 0)

lemma jointCondDiv_eq_cont {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {ζ : X × Y → ℝ} (hζ : ζ ∈ jointSuppPolytope W) :
    jointCondDiv W ζ = jointCondDivCont W ζ := by
  classical
  unfold jointCondDiv jointCondDivCont
  have hrow : ∀ x : X,
      (∑ y : Y, ζ (x, y) * Real.log (ζ (x, y) / ((∑ y' : Y, ζ (x, y')) * W.prob x y))) =
      (∑ y : Y, ζ (x, y) * Real.log (ζ (x, y))) -
      (∑ y : Y, ζ (x, y)) * Real.log (∑ y : Y, ζ (x, y)) -
      (∑ y : Y, if 0 < W.prob x y then ζ (x, y) * Real.log (W.prob x y) else 0) := by
    intro x
    let mx : ℝ := ∑ y' : Y, ζ (x, y')
    have hmx_nn : 0 ≤ mx := Finset.sum_nonneg fun y' _ => hζ.1 (x, y')
    have hterm : ∀ y : Y,
        ζ (x, y) * Real.log (ζ (x, y) / (mx * W.prob x y)) =
        ζ (x, y) * Real.log (ζ (x, y)) - ζ (x, y) * Real.log mx -
        (if 0 < W.prob x y then ζ (x, y) * Real.log (W.prob x y) else 0) := by
      intro y
      rcases eq_or_lt_of_le (hζ.1 (x, y)) with h0 | hpos
      · rw [← h0]; simp
      · have hmx_pos : 0 < mx :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (fun y' _ => hζ.1 (x, y')) (Finset.mem_univ y))
        have hWpos : 0 < W.prob x y := by
          by_contra hnot
          have hW0 : W.prob x y = 0 := le_antisymm (not_lt.mp hnot) (W.nonneg x y)
          have hζ0 := hζ.2.2 x y hW0
          linarith
        rw [Real.log_div hpos.ne' (mul_pos hmx_pos hWpos).ne',
          Real.log_mul hmx_pos.ne' hWpos.ne']
        simp only [hWpos, ↓reduceIte]
        ring
    dsimp only [mx] at hterm
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]

lemma continuous_jointCondDivCont {X Y : Type*} [Fintype X] [Fintype Y] (W : DMC X Y) :
    Continuous (jointCondDivCont W) := by
  classical
  unfold jointCondDivCont
  have h1 : Continuous (fun ζ : X × Y → ℝ => ∑ x : X, ∑ y : Y, ζ (x, y) * Real.log (ζ (x, y))) :=
    continuous_sum_finset_ds _ (fun x (ζ : X × Y → ℝ) => ∑ y : Y, ζ (x, y) * Real.log (ζ (x, y)))
      fun x _ =>
        continuous_sum_finset_ds _ (fun y (ζ : X × Y → ℝ) => ζ (x, y) * Real.log (ζ (x, y)))
          fun y _ => Real.continuous_mul_log.comp (continuous_apply (x, y))
  have h2 : Continuous (fun ζ : X × Y → ℝ =>
      ∑ x : X, (∑ y : Y, ζ (x, y)) * Real.log (∑ y : Y, ζ (x, y))) :=
    continuous_sum_finset_ds _
      (fun x (ζ : X × Y → ℝ) => (∑ y : Y, ζ (x, y)) * Real.log (∑ y : Y, ζ (x, y)))
      fun x _ =>
        Real.continuous_mul_log.comp
          (continuous_sum_finset_ds _ (fun y (ζ : X × Y → ℝ) => ζ (x, y)) fun y _ =>
            continuous_apply (x, y))
  have h3 : Continuous (fun ζ : X × Y → ℝ =>
      ∑ x : X, ∑ y : Y, if 0 < W.prob x y then ζ (x, y) * Real.log (W.prob x y) else 0) :=
    continuous_sum_finset_ds _
      (fun x (ζ : X × Y → ℝ) =>
        ∑ y : Y, if 0 < W.prob x y then ζ (x, y) * Real.log (W.prob x y) else 0)
      fun x _ =>
        continuous_sum_finset_ds _
          (fun y (ζ : X × Y → ℝ) => if 0 < W.prob x y then ζ (x, y) * Real.log (W.prob x y) else 0)
          fun y _ => by
            split_ifs
            · exact (continuous_apply (x, y)).mul continuous_const
            · exact continuous_const
  exact (h1.sub h2).sub h3

/-- Uniform continuity of `jointCondDiv W` on the compact support polytope `jointSuppPolytope W`. -/
lemma jointCondDiv_uniformContinuous {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {χ : ℝ} (hχ : 0 < χ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {ζ₁ ζ₂ : X × Y → ℝ}, ζ₁ ∈ jointSuppPolytope W → ζ₂ ∈ jointSuppPolytope W →
        (∀ p : X × Y, |ζ₁ p - ζ₂ p| ≤ δ) →
        |jointCondDiv W ζ₁ - jointCondDiv W ζ₂| ≤ χ := by
  have huc : UniformContinuousOn (jointCondDivCont W) (jointSuppPolytope W) :=
    (isCompact_jointSuppPolytope W).uniformContinuousOn_of_continuous
      (continuous_jointCondDivCont W).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc χ hχ
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun {ζ₁ ζ₂} h1 h2 hclose => ?_⟩
  rw [jointCondDiv_eq_cont W h1, jointCondDiv_eq_cont W h2]
  have hdist : dist ζ₁ ζ₂ < δ₀ := by
    rw [dist_pi_lt_iff hδ₀_pos]
    intro p
    rw [Real.dist_eq]
    linarith [hclose p]
  have hlt := hδ₀ ζ₁ h1 ζ₂ h2 hdist
  rw [Real.dist_eq] at hlt
  exact hlt.le

/-- Nonnegativity `0 ≤ I_W(ζ)` on `jointSuppPolytope W`. -/
lemma jointCondDiv_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {ζ : X × Y → ℝ} (hζ : ζ ∈ jointSuppPolytope W) :
    0 ≤ jointCondDiv W ζ := by
  unfold jointCondDiv
  refine Finset.sum_nonneg fun x _ => ?_
  let mx : ℝ := ∑ y' : Y, ζ (x, y')
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun y' _ => hζ.1 (x, y')) with hmx0 | hmx_pos
  · have hzero : ∀ y : Y, ζ (x, y) = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => hζ.1 (x, y')).mp hmx0.symm y (Finset.mem_univ y)
    simp [hzero]
  · let V : Simplex Y :=
      { val := fun y => ζ (x, y) / mx
        nonneg := fun y => div_nonneg (hζ.1 (x, y)) hmx_pos.le
        sum_eq_one := by rw [← Finset.sum_div, div_self hmx_pos.ne'] }
    have hkl : 0 ≤ klDiv V (W.prob x) := by
      refine klDiv_nonneg V (W.nonneg x) ?_ (le_of_eq (W.row_sum x))
      intro y hVy
      by_contra hnot
      have hW0 : W.prob x y = 0 := le_antisymm (not_lt.mp hnot) (W.nonneg x y)
      have hζ0 : ζ (x, y) = 0 := hζ.2.2 x y hW0
      change 0 < ζ (x, y) / mx at hVy
      rw [hζ0, zero_div] at hVy
      exact lt_irrefl 0 hVy
    have heq : (∑ y : Y, ζ (x, y) * Real.log (ζ (x, y) / (mx * W.prob x y))) =
        mx * klDiv V (W.prob x) := by
      unfold klDiv
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [V]
      have hmul : mx * (ζ (x, y) / mx) = ζ (x, y) := mul_div_cancel₀ _ hmx_pos.ne'
      have hdiv : ζ (x, y) / mx / W.prob x y = ζ (x, y) / (mx * W.prob x y) := by
        rw [div_div]
      rw [← mul_assoc, hmul, hdiv]
    rw [heq]
    exact mul_nonneg hmx_pos.le hkl

/-- Target joint distribution `ζ*(x, y) = κ P(x) Q(y) 1_{W(y|x) > 0}`. -/
noncomputable def targetJointDist {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (P : X → ℝ) (Q : Y → ℝ) (p : X × Y) : ℝ := by
  classical
  exact if 0 < W.prob p.1 p.2 then kappa W * P p.1 * Q p.2 else 0

lemma targetJointDist_mem_jointSuppPolytope {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {P : Simplex X} (hP : P ∈ coreBalancedInputs W)
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) :
    targetJointDist W P Q ∈ jointSuppPolytope W := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hsup : P ∈ supportOptInputs W := coreBalancedInputs_subset_supportOptInputs W hP
  refine ⟨?_, ?_, ?_⟩
  · intro p
    unfold targetJointDist
    split_ifs
    · exact mul_nonneg (mul_nonneg hκ_pos.le (P.nonneg p.1)) (Q.nonneg p.2)
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    have hrow : ∀ x : X, ∑ y : Y, targetJointDist W P Q (x, y) = P x := by
      intro x
      unfold targetJointDist
      have hpull : (∑ y : Y, if 0 < W.prob x y then kappa W * P x * Q y else 0) =
          kappa W * P x * rowSuppMass W Q x := by
        rw [rowSuppMass_eq_sum_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      rw [hpull]
      rcases eq_or_lt_of_le (P.nonneg x) with h0 | hpos
      · rw [← h0]; ring
      · rw [hsup x hpos Q hQ]
        field_simp [hκ_pos.ne']
    simp_rw [hrow]
    exact P.sum_eq_one
  · intro x y hW0
    unfold targetJointDist
    simp [hW0]

/-- Exact evaluation `I_W(κ P_x Q_y 1_{W(y|x) > 0}) = divCost W P Q` for `(P, Q) ∈ Π_* × 𝒬`. -/
lemma jointCondDiv_target_eq_divCost {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {P : Simplex X} (hP : P ∈ coreBalancedInputs W)
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) :
    jointCondDiv W (targetJointDist W P Q) = divCost W P Q := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hsup : P ∈ supportOptInputs W := coreBalancedInputs_subset_supportOptInputs W hP
  unfold jointCondDiv divCost
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmarg : (∑ y' : Y, targetJointDist W P Q (x, y')) = P x := by
    unfold targetJointDist
    have hpull : (∑ y' : Y, if 0 < W.prob x y' then kappa W * P x * Q y' else 0) =
        kappa W * P x * rowSuppMass W Q x := by
      rw [rowSuppMass_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      split_ifs <;> ring
    rw [hpull]
    rcases eq_or_lt_of_le (P.nonneg x) with h0 | hpos
    · rw [← h0]; ring
    · rw [hsup x hpos Q hQ]
      field_simp [hκ_pos.ne']
  rw [hmarg]
  rcases eq_or_lt_of_le (P.nonneg x) with h0 | hpos
  · have hzero : ∀ y : Y, targetJointDist W P Q (x, y) = 0 := fun y => by
      unfold targetJointDist; split_ifs <;> simp [← h0]
    simp [hzero, ← h0]
  · have hrow : rowSuppMass W Q x = 1 / kappa W := hsup x hpos Q hQ
    unfold klDivFun tiltedKernel
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold targetJointDist
    split_ifs with hWpos
    · have hratio : kappa W * P x * Q y / (P x * W.prob x y) =
          Q y / rowSuppMass W Q x / W.prob x y := by
        rw [hrow]
        field_simp [hκ_pos.ne', hpos.ne', hWpos.ne']
      rw [hratio, hrow]
      field_simp [hκ_pos.ne']
    · simp

/-- Type-induced auxiliary channel `V_ζ(y | x) = ζ(x, y) / ζ_X(x)` when `ζ_X(x) > 0`,
    defaulting to `W.prob x y` on empty input rows (used for `DU` §6 change-of-measure). -/
noncomputable def typeAuxKernel {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (ζ : X × Y → ℝ) (x : X) (y : Y) : ℝ :=
  let mx := ∑ y' : Y, ζ (x, y')
  if 0 < mx then ζ (x, y) / mx else W.prob x y

lemma typeAuxKernel_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {ζ : X × Y → ℝ} (hnn : ∀ p, 0 ≤ ζ p) (x : X) (y : Y) :
    0 ≤ typeAuxKernel W ζ x y := by
  unfold typeAuxKernel
  dsimp only
  split_ifs with h
  · exact div_nonneg (hnn (x, y)) h.le
  · exact W.nonneg x y

lemma typeAuxKernel_row_sum {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (ζ : X × Y → ℝ) (x : X) :
    ∑ y : Y, typeAuxKernel W ζ x y = 1 := by
  unfold typeAuxKernel
  dsimp only
  split_ifs with h
  · rw [← Finset.sum_div, div_self h.ne']
  · exact W.row_sum x

/-- **Exact block-type change-of-measure identity** (`DU` §6):
    For any `enc`, `i`, and `y` with `0 < pathProb W enc i y`, letting `ζ = encJointType hN enc i y`,
    `pathProb W enc i y = (∏ t, V_ζ(y_t | x_t)) * exp(-N * I_W(ζ))`. -/
theorem pathProb_eq_typeAuxProb_mul_exp_neg_jointCondDiv {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {N m₀ : ℕ} (hN : 0 < N) (enc : FeedbackEncoder X Y N m₀)
    (i : Fin m₀) (y : Fin N → Y) (hpos : 0 < pathProb W enc i y) :
    let ζ := encJointType hN enc i y
    pathProb W enc i y =
      (∏ t : Fin N, typeAuxKernel W ζ (enc.encode t i (prefixOf y t)) (y t)) *
        Real.exp (-(N : ℝ) * jointCondDiv W ζ) := by
  classical
  dsimp only
  let xs : Fin N → X := fun t => enc.encode t i (prefixOf y t)
  let ζ : Simplex (X × Y) := encJointType hN enc i y
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep_pos : ∀ t : Fin N, 0 < W.prob (xs t) (y t) := by
    intro t
    by_contra hnot
    have h0 : W.prob (xs t) (y t) = 0 := le_antisymm (not_lt.mp hnot) (W.nonneg _ _)
    have hp0 : pathProb W enc i y = 0 := Finset.prod_eq_zero (Finset.mem_univ t) h0
    linarith
  have hcnt_pos : ∀ t : Fin N, 0 < jointCount xs y (xs t, y t) := by
    intro t
    unfold jointCount
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl, rfl⟩⟩
  have hζ_pos : ∀ t : Fin N, 0 < ζ (xs t, y t) := fun t =>
    div_pos (Nat.cast_pos.mpr (hcnt_pos t)) hNpos
  have hmx_pos : ∀ t : Fin N, 0 < ∑ y' : Y, ζ (xs t, y') := fun t =>
    lt_of_lt_of_le (hζ_pos t)
      (Finset.single_le_sum (fun y' _ => ζ.nonneg (xs t, y')) (Finset.mem_univ (y t)))
  have haux_pos : ∀ t : Fin N, 0 < typeAuxKernel W ζ (xs t) (y t) := by
    intro t
    unfold typeAuxKernel
    dsimp only
    simp only [hmx_pos t, ↓reduceIte]
    exact div_pos (hζ_pos t) (hmx_pos t)
  have hprod_aux_pos : 0 < ∏ t : Fin N, typeAuxKernel W ζ (xs t) (y t) :=
    Finset.prod_pos fun t _ => haux_pos t
  -- Compare logarithms of both positive sides!
  suffices hlog :
      Real.log (pathProb W enc i y) =
        Real.log ((∏ t : Fin N, typeAuxKernel W ζ (xs t) (y t)) *
          Real.exp (-(N : ℝ) * jointCondDiv W ζ)) by
    exact Real.log_injOn_pos hpos (mul_pos hprod_aux_pos (Real.exp_pos _)) hlog
  rw [Real.log_mul hprod_aux_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlog_lhs : Real.log (pathProb W enc i y) = ∑ t : Fin N, Real.log (W.prob (xs t) (y t)) := by
    unfold pathProb
    exact Real.log_prod fun t _ => (hstep_pos t).ne'
  have hlog_aux : Real.log (∏ t : Fin N, typeAuxKernel W ζ (xs t) (y t)) =
      ∑ t : Fin N, Real.log (typeAuxKernel W ζ (xs t) (y t)) :=
    Real.log_prod fun t _ => (haux_pos t).ne'
  rw [hlog_lhs, hlog_aux]
  -- Show `∑ t, (log(V_ζ(y_t|x_t)) - log(W(y_t|x_t))) = N * jointCondDiv W ζ`
  suffices hdiff :
      (∑ t : Fin N, (Real.log (typeAuxKernel W ζ (xs t) (y t)) - Real.log (W.prob (xs t) (y t)))) =
        (N : ℝ) * jointCondDiv W ζ by
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hfib :
      (∑ t : Fin N, (Real.log (typeAuxKernel W ζ (xs t) (y t)) - Real.log (W.prob (xs t) (y t)))) =
      ∑ p : X × Y, (jointCount xs y p : ℝ) *
        (Real.log (typeAuxKernel W ζ p.1 p.2) - Real.log (W.prob p.1 p.2)) := by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset (X × Y))) (g := fun t => (xs t, y t))
      (fun _ _ => Finset.mem_univ _)
      (fun t => Real.log (typeAuxKernel W ζ (xs t) (y t)) - Real.log (W.prob (xs t) (y t)))
    rw [← hpart]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hconst :
        ∑ t ∈ Finset.univ.filter (fun t : Fin N => (xs t, y t) = p),
          (Real.log (typeAuxKernel W ζ (xs t) (y t)) - Real.log (W.prob (xs t) (y t))) =
        ∑ _t ∈ Finset.univ.filter (fun t : Fin N => (xs t, y t) = p),
          (Real.log (typeAuxKernel W ζ p.1 p.2) - Real.log (W.prob p.1 p.2)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have heq : (xs t, y t) = p := (Finset.mem_filter.mp ht).2
      rw [← heq]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
  rw [hfib, Fintype.sum_prod_type]
  unfold jointCondDiv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  by_cases hcnt0 : jointCount xs y (x, y') = 0
  · have hζ0 : ζ (x, y') = 0 := by
      change (jointCount xs y (x, y') : ℝ) / (N : ℝ) = 0
      simp [hcnt0]
    simp [hcnt0, hζ0]
  · have hcntp : 0 < jointCount xs y (x, y') := Nat.pos_of_ne_zero hcnt0
    have hζp : 0 < ζ (x, y') := div_pos (Nat.cast_pos.mpr hcntp) hNpos
    have hmxp : 0 < ∑ y'' : Y, ζ (x, y'') :=
      lt_of_lt_of_le hζp (Finset.single_le_sum (fun y'' _ => ζ.nonneg (x, y'')) (Finset.mem_univ y'))
    have hWp : 0 < W.prob x y' := by
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hcntp
      have ⟨hxt, hyt⟩ := (Finset.mem_filter.mp ht).2
      dsimp only at hxt hyt
      rw [← hxt, ← hyt]
      exact hstep_pos t
    have hNζ : (N : ℝ) * ζ (x, y') = (jointCount xs y (x, y') : ℝ) := by
      change (N : ℝ) * ((jointCount xs y (x, y') : ℝ) / (N : ℝ)) = _
      exact mul_div_cancel₀ _ hNpos.ne'
    have hVeq : typeAuxKernel W ζ x y' = ζ (x, y') / ∑ y'' : Y, ζ (x, y'') := by
      unfold typeAuxKernel; simp [hmxp]
    rw [← mul_assoc, hNζ, hVeq]
    congr 1
    rw [← Real.log_div (div_pos hζp hmxp).ne' hWp.ne', div_div]

/-- Immediate corollary: `I_W(ζ(i, y)) ≤ -ln(pathProb W enc i y) / N` whenever `pathProb > 0`. -/
lemma jointCondDiv_le_neg_log_pathProb_div {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {N m₀ : ℕ} (hN : 0 < N) (enc : FeedbackEncoder X Y N m₀)
    (i : Fin m₀) (y : Fin N → Y) (hpos : 0 < pathProb W enc i y) :
    jointCondDiv W (encJointType hN enc i y) ≤ -Real.log (pathProb W enc i y) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hid := pathProb_eq_typeAuxProb_mul_exp_neg_jointCondDiv W hN enc i y hpos
  dsimp only at hid
  let ζ := encJointType hN enc i y
  have hprod_le1 : ∏ t : Fin N, typeAuxKernel W ζ (enc.encode t i (prefixOf y t)) (y t) ≤ 1 := by
    have hpt : ∀ t : Fin N,
        0 ≤ typeAuxKernel W ζ (enc.encode t i (prefixOf y t)) (y t) ∧
        typeAuxKernel W ζ (enc.encode t i (prefixOf y t)) (y t) ≤ 1 := by
      intro t
      refine ⟨typeAuxKernel_nonneg W ζ.nonneg _ _, ?_⟩
      have h1 := Finset.single_le_sum (fun y' _ => typeAuxKernel_nonneg W ζ.nonneg
        (enc.encode t i (prefixOf y t)) y') (Finset.mem_univ (y t))
      linarith [typeAuxKernel_row_sum W ζ (enc.encode t i (prefixOf y t))]
    have haux : ∀ s : Finset (Fin N),
        ∏ t ∈ s, typeAuxKernel W ζ (enc.encode t i (prefixOf y t)) (y t) ≤ 1 := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hnn_s : 0 ≤ ∏ t ∈ s, typeAuxKernel W ζ (enc.encode t i (prefixOf y t)) (y t) :=
          Finset.prod_nonneg fun t _ => (hpt t).1
        calc typeAuxKernel W ζ (enc.encode a i (prefixOf y a)) (y a) *
              ∏ t ∈ s, typeAuxKernel W ζ (enc.encode t i (prefixOf y t)) (y t)
            ≤ 1 * 1 := mul_le_mul (hpt a).2 ih hnn_s zero_le_one
          _ = 1 := one_mul 1
    exact haux Finset.univ
  have hle : pathProb W enc i y ≤ Real.exp (-(N : ℝ) * jointCondDiv W ζ) := by
    calc pathProb W enc i y
        = (∏ t : Fin N, typeAuxKernel W ζ (enc.encode t i (prefixOf y t)) (y t)) *
            Real.exp (-(N : ℝ) * jointCondDiv W ζ) := hid
      _ ≤ 1 * Real.exp (-(N : ℝ) * jointCondDiv W ζ) :=
          mul_le_mul_of_nonneg_right hprod_le1 (Real.exp_pos _).le
      _ = Real.exp (-(N : ℝ) * jointCondDiv W ζ) := one_mul _
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_exp] at hlog
  rw [le_div_iff₀ hNpos]
  linarith

/-! ### 3. Canonical `𝒬`-Projection and Catch #5 Compactness Bypass -/

/-- Sup-norm distance `max_y |p y - q y|` on `Y → ℝ`. -/
noncomputable def supDist {Y : Type*} [Fintype Y] [Nonempty Y] (p q : Y → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y : Y => |p y - q y|)

lemma abs_sub_le_supDist {Y : Type*} [Fintype Y] [Nonempty Y] (p q : Y → ℝ) (y : Y) :
    |p y - q y| ≤ supDist p q :=
  Finset.le_sup' (fun y' : Y => |p y' - q y'|) (Finset.mem_univ y)

lemma supDist_le_iff {Y : Type*} [Fintype Y] [Nonempty Y] {p q : Y → ℝ} {r : ℝ} :
    supDist p q ≤ r ↔ ∀ y : Y, |p y - q y| ≤ r := by
  unfold supDist
  simp [Finset.sup'_le_iff]

lemma supDist_nonneg {Y : Type*} [Fintype Y] [Nonempty Y] (p q : Y → ℝ) :
    0 ≤ supDist p q := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact (abs_nonneg _).trans (abs_sub_le_supDist p q y₀)

lemma continuous_supDist_right {Y : Type*} [Fintype Y] [Nonempty Y] (p : Y → ℝ) :
    Continuous (fun q : Y → ℝ => supDist p q) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun q' hq' => ?_⟩
  rw [Real.dist_eq]
  have hpt : ∀ y : Y, |q' y - q y| < ε := fun y => by
    have h := (dist_pi_lt_iff hε).mp hq' y
    rwa [Real.dist_eq] at h
  have hle1 : supDist p q' - supDist p q < ε := by
    obtain ⟨y₁, _, hmax1⟩ :=
      Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Y)) (fun y => |p y - q' y|)
    have hle_q : |p y₁ - q y₁| ≤ supDist p q := abs_sub_le_supDist p q y₁
    have htri : |p y₁ - q' y₁| - |p y₁ - q y₁| ≤ |q' y₁ - q y₁| := by
      have h := abs_sub_abs_le_abs_sub (p y₁ - q' y₁) (p y₁ - q y₁)
      have hsub : (p y₁ - q' y₁) - (p y₁ - q y₁) = -(q' y₁ - q y₁) := by ring
      rw [hsub, abs_neg] at h
      exact h
    change Finset.univ.sup' Finset.univ_nonempty (fun y => |p y - q' y|) - supDist p q < ε
    linarith [hpt y₁]
  have hle2 : supDist p q - supDist p q' < ε := by
    obtain ⟨y₂, _, hmax2⟩ :=
      Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Y)) (fun y => |p y - q y|)
    have hle_q' : |p y₂ - q' y₂| ≤ supDist p q' := abs_sub_le_supDist p q' y₂
    have htri : |p y₂ - q y₂| - |p y₂ - q' y₂| ≤ |q' y₂ - q y₂| := by
      have h := abs_sub_abs_le_abs_sub (p y₂ - q y₂) (p y₂ - q' y₂)
      have hsub : (p y₂ - q y₂) - (p y₂ - q' y₂) = q' y₂ - q y₂ := by ring
      rw [hsub] at h
      exact h
    change Finset.univ.sup' Finset.univ_nonempty (fun y => |p y - q y|) - supDist p q' < ε
    linarith [hpt y₂]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Coordinate-space view of `optOutputDists W` (`𝒬 ⊂ (Y → ℝ)`). -/
def optOutputSet {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] (W : DMC X Y) : Set (Y → ℝ) :=
  { q | (∀ y, 0 ≤ q y) ∧ (∑ y : Y, q y = 1) ∧ ∀ x : X, 1 / kappa W ≤ rowSuppMass W q x }

lemma isCompact_simplexSet_local {α : Type*} [Fintype α] :
    IsCompact { p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a : α, p a = 1 } := by
  have hsub : { p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a : α, p a = 1 } ⊆
      Set.pi Set.univ (fun _ : α => Set.Icc (0 : ℝ) 1) := by
    intro p ⟨hnn, hsum⟩ a _
    refine ⟨hnn a, ?_⟩
    have hle := Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)
    linarith
  have hclosed : IsClosed { p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a : α, p a = 1 } := by
    have hEq : { p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a : α, p a = 1 } =
        (⋂ a : α, { p : α → ℝ | 0 ≤ p a }) ∩ { p : α → ℝ | ∑ a : α, p a = 1 } := by
      ext p; simp
    rw [hEq]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_sum_finset_ds _ (fun a (p : α → ℝ) => p a) fun a _ =>
        continuous_apply a) continuous_const)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

lemma isCompact_optOutputSet_local {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : IsCompact (optOutputSet W) := by
  have hEq : optOutputSet W =
      { q : Y → ℝ | (∀ y, 0 ≤ q y) ∧ ∑ y : Y, q y = 1 } ∩
      ⋂ x : X, { q : Y → ℝ | 1 / kappa W ≤ rowSuppMass W q x } := by
    ext q; simp [optOutputSet, and_assoc]
  rw [hEq]
  refine isCompact_simplexSet_local.inter_right (isClosed_iInter fun x => ?_)
  have hcont : Continuous (fun q : Y → ℝ => rowSuppMass W q x) :=
    continuous_sum_finset_ds (W.supp x) (fun y (q : Y → ℝ) => q y) fun y _ => continuous_apply y
  exact isClosed_le continuous_const hcont

lemma optOutputSet_nonempty {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : (optOutputSet W).Nonempty := by
  obtain ⟨Q, hQ⟩ := optOutputDists_nonempty W
  exact ⟨Q.val, Q.nonneg, Q.sum_eq_one, hQ⟩

/-- Existence of an `ℓ∞`-nearest point in `optOutputDists W` to any `Θ : Y → ℝ`. -/
lemma exists_projOptOutput {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (Θ : Y → ℝ) :
    have : Nonempty Y := nonempty_Y_of_dmc W
    ∃ Q : Simplex Y, Q ∈ optOutputDists W ∧
      ∀ Q' ∈ optOutputDists W, supDist Θ Q ≤ supDist Θ Q' := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := (isCompact_optOutputSet_local W).exists_isMinOn
    (optOutputSet_nonempty W) (continuous_supDist_right Θ).continuousOn
  refine ⟨⟨q₀, hq₀_mem.1, hq₀_mem.2.1⟩, hq₀_mem.2.2, fun Q' hQ' => ?_⟩
  exact hq₀_min ⟨Q'.nonneg, Q'.sum_eq_one, hQ'⟩

/-- Canonical `ℓ∞`-nearest point `Q∘(Θ) ∈ optOutputDists W` depending ONLY on `(W, Θ)`.
    All parallel batches in `DU` share the exact same `projOptOutput W (empOutputDist hN y)`. -/
noncomputable def projOptOutput {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (Θ : Y → ℝ) : Simplex Y :=
  Classical.choose (exists_projOptOutput W Θ)

lemma projOptOutput_mem {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (Θ : Y → ℝ) :
    projOptOutput W Θ ∈ optOutputDists W :=
  (Classical.choose_spec (exists_projOptOutput W Θ)).1

lemma projOptOutput_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (Θ : Y → ℝ) {Q' : Simplex Y} (hQ' : Q' ∈ optOutputDists W) :
    have : Nonempty Y := nonempty_Y_of_dmc W
    supDist Θ (projOptOutput W Θ) ≤ supDist Θ Q' :=
  (Classical.choose_spec (exists_projOptOutput W Θ)).2 Q' hQ'

/-- **Catch #5 defect functional**: `φ_𝒬(Θ) = ∑_x max(1 - κ Θ(S_x), 0)`. -/
noncomputable def optOutputDefect {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (Θ : Y → ℝ) : ℝ :=
  ∑ x : X, max (1 - kappa W * rowSuppMass W Θ x) 0

lemma optOutputDefect_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (Θ : Y → ℝ) : 0 ≤ optOutputDefect W Θ :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma optOutputDefect_eq_zero_iff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (Θ : Simplex Y) :
    optOutputDefect W Θ = 0 ↔ Θ ∈ optOutputDists W := by
  have hκ_pos : 0 < kappa W := kappa_pos W
  unfold optOutputDefect
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => le_max_right _ _]
  constructor
  · intro h x
    have hx := h x (Finset.mem_univ x)
    have hle : 1 - kappa W * rowSuppMass W Θ x ≤ 0 := by
      have h1 := le_max_left (1 - kappa W * rowSuppMass W Θ x) 0
      linarith
    rw [div_le_iff₀ hκ_pos]
    linarith
  · intro h x _
    have hx := h x
    rw [div_le_iff₀ hκ_pos] at hx
    exact max_eq_right (by linarith)

/-- **Catch #5 (Compactness bypass for `dist(Θ, 𝒬) → 0`)**:
    For every `ε > 0`, there exists `δ > 0` such that any `Θ ∈ Δ(Y)` with
    `φ_𝒬(Θ) = optOutputDefect W Θ ≤ δ` lies within sup-norm distance `ε` of `projOptOutput W Θ ∈ 𝒬`. -/
theorem exists_optOutputDefect_delta {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ε : ℝ} (hε : 0 < ε) :
    have : Nonempty Y := nonempty_Y_of_dmc W
    ∃ δ : ℝ, 0 < δ ∧
      ∀ Θ : Simplex Y, optOutputDefect W Θ ≤ δ →
        supDist Θ (projOptOutput W Θ) ≤ ε := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  dsimp only
  by_contra hno
  push Not at hno
  have hseq : ∀ k : ℕ, ∃ Θ : Simplex Y,
      optOutputDefect W Θ ≤ 1 / ((k : ℝ) + 1) ∧ ε < supDist Θ (projOptOutput W Θ) :=
    fun k => hno (1 / ((k : ℝ) + 1)) (by positivity)
  choose Θseq hdef hfar using hseq
  obtain ⟨θ₀, hθ₀_mem, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_simplexSet_local.tendsto_subseq (x := fun k => (Θseq k).val)
      (fun k => ⟨(Θseq k).nonneg, (Θseq k).sum_eq_one⟩)
  let Θ₀ : Simplex Y := ⟨θ₀, hθ₀_mem.1, hθ₀_mem.2⟩
  have hdef_cont : Continuous (optOutputDefect W) := by
    unfold optOutputDefect
    refine continuous_sum_finset_ds _ (fun x q => max (1 - kappa W * rowSuppMass W q x) 0) fun x _ => ?_
    have hrow : Continuous (fun q : Y → ℝ => rowSuppMass W q x) :=
      continuous_sum_finset_ds (W.supp x) (fun y (q : Y → ℝ) => q y) fun y _ => continuous_apply y
    exact (continuous_const.sub (continuous_const.mul hrow)).max continuous_const
  have hdef_tend : Tendsto (fun k => optOutputDefect W (Θseq (φ k))) atTop
      (nhds (optOutputDefect W Θ₀)) :=
    hdef_cont.continuousAt.tendsto.comp hφ_tend
  have hinv_tend : Tendsto (fun k => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hdef0_le : optOutputDefect W Θ₀ ≤ 0 :=
    le_of_tendsto_of_tendsto hdef_tend hinv_tend (Eventually.of_forall fun k => hdef (φ k))
  have hΘ₀_mem : Θ₀ ∈ optOutputDists W :=
    (optOutputDefect_eq_zero_iff W Θ₀).mp (le_antisymm hdef0_le (optOutputDefect_nonneg W Θ₀))
  have hdist_tend : Tendsto (fun k => supDist (Θseq (φ k)) Θ₀) atTop (nhds 0) := by
    have hcont_dist : Continuous (fun q : Y → ℝ => supDist Θ₀ q) := continuous_supDist_right Θ₀
    have hsymm : ∀ k, supDist (Θseq (φ k)) Θ₀ = supDist Θ₀ (Θseq (φ k)) := by
      intro k
      unfold supDist
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun y _ => abs_sub_comm _ _
    simp_rw [hsymm]
    have h0 : supDist Θ₀.val θ₀ = 0 := by
      apply le_antisymm _ (supDist_nonneg _ _)
      rw [supDist_le_iff]; intro y; simp [Θ₀]
    have hcomp : Tendsto (fun k => supDist Θ₀ (Θseq (φ k))) atTop (nhds (supDist Θ₀.val θ₀)) :=
      (hcont_dist.continuousAt (x := θ₀)).tendsto.comp hφ_tend
    rwa [h0] at hcomp
  have hev : ∀ᶠ k in atTop, supDist (Θseq (φ k)) Θ₀ < ε :=
    hdist_tend.eventually (gt_mem_nhds hε)
  obtain ⟨k, hk⟩ := hev.exists
  have hproj_le := projOptOutput_le W (Θseq (φ k)) hΘ₀_mem
  linarith [hfar (φ k)]

/-- Coordinatewise form of Catch #5: `∀ x, 1 - κ Θ(S_x) ≤ δ ⇒ supDist Θ (projOptOutput W Θ) ≤ ε`. -/
lemma exists_rowDefect_delta {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ε : ℝ} (hε : 0 < ε) :
    have : Nonempty Y := nonempty_Y_of_dmc W
    ∃ δ : ℝ, 0 < δ ∧
      ∀ Θ : Simplex Y, (∀ x : X, 1 - kappa W * rowSuppMass W Θ x ≤ δ) →
        supDist Θ (projOptOutput W Θ) ≤ ε := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_optOutputDefect_delta W hε
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨δ₀ / (Fintype.card X : ℝ), div_pos hδ₀_pos hXpos, fun Θ hrow => ?_⟩
  apply hδ₀ Θ
  unfold optOutputDefect
  calc ∑ x : X, max (1 - kappa W * rowSuppMass W Θ x) 0
      ≤ ∑ _x : X, (δ₀ / (Fintype.card X : ℝ)) :=
        Finset.sum_le_sum fun x _ => max_le (hrow x) (div_nonneg hδ₀_pos.le hXpos.le)
    _ = (Fintype.card X : ℝ) * (δ₀ / (Fintype.card X : ℝ)) := by simp
    _ = δ₀ := mul_div_cancel₀ _ hXpos.ne'

/-! ### 4. Deterministic Floor-and-Fill Integer Rounding (`roundAlloc`) -/

/-- Deterministic floor-and-fill integer rounding of a finite batch `S` according to `p : Simplex X`:
    every input `x : X` receives `⌊|S| * p x⌋` or `⌊|S| * p x⌋ + 1` elements of `S`,
    so `|card {i ∈ S | roundAlloc S p i = x} - |S| * p x| ≤ 1`. -/
noncomputable def roundAlloc {X ι : Type*} [Fintype X] [Nonempty X] [DecidableEq ι]
    (S : Finset ι) (p : Simplex X) : ι → X := by
  classical
  let d : ℕ := Fintype.card X
  let eX : X ≃ Fin d := Fintype.equivFin X
  let k : ℕ := S.card
  let fl : Fin d → ℕ := fun r => Nat.floor ((k : ℝ) * p (eX.symm r))
  let rem : ℕ := k - ∑ r : Fin d, fl r
  let cnt : Fin d → ℕ := fun r => fl r + if r.1 < rem then 1 else 0
  have hsum_fl : ∑ r : Fin d, fl r ≤ k := by
    have hR : ((∑ r : Fin d, fl r : ℕ) : ℝ) ≤ (k : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ r : Fin d, (fl r : ℝ)
          ≤ ∑ r : Fin d, (k : ℝ) * p (eX.symm r) :=
            Finset.sum_le_sum fun r _ =>
              Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (p.nonneg _))
        _ = (k : ℝ) * ∑ r : Fin d, p (eX.symm r) := (Finset.mul_sum _ _ _).symm
        _ = (k : ℝ) * ∑ x : X, p x := by rw [Equiv.sum_comp eX.symm]
        _ = (k : ℝ) := by rw [p.sum_eq_one, mul_one]
    exact_mod_cast hR
  have hrem_lt : rem < d := by
    have hR : (k : ℝ) < ((∑ r : Fin d, fl r : ℕ) : ℝ) + (d : ℝ) := by
      have h1 : (k : ℝ) = ∑ r : Fin d, (k : ℝ) * p (eX.symm r) := by
        rw [← Finset.mul_sum, Equiv.sum_comp eX.symm, p.sum_eq_one, mul_one]
      rw [h1, Nat.cast_sum]
      have hlt_all : ∀ r : Fin d, (k : ℝ) * p (eX.symm r) < (fl r : ℝ) + 1 :=
        fun r => Nat.lt_floor_add_one _
      have hd_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨eX (Classical.arbitrary X)⟩
      calc ∑ r : Fin d, (k : ℝ) * p (eX.symm r)
          < ∑ r : Fin d, ((fl r : ℝ) + 1) :=
            Finset.sum_lt_sum_of_nonempty hd_ne fun r _ => hlt_all r
        _ = (∑ r : Fin d, (fl r : ℝ)) + (d : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    have hN : k < (∑ r : Fin d, fl r) + d := by exact_mod_cast hR
    omega
  have hsum_cnt : ∑ r : Fin d, cnt r = k := by
    dsimp only [cnt]
    rw [Finset.sum_add_distrib]
    have hrem_sum : (∑ r : Fin d, if r.1 < rem then 1 else 0) = rem := by
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter (fun r : Fin d => r.1 < rem)).card =
          (Finset.univ : Finset (Fin rem)).card := by
        refine Finset.card_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
        · intro j _
          exact ⟨⟨j.1, lt_trans j.2 hrem_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
      simpa using hbij
    rw [hrem_sum]
    omega
  have hcard_sig : Fintype.card (Σ r : Fin d, Fin (cnt r)) = S.card := by
    simp [Fintype.card_sigma, hsum_cnt, k]
  let eqS : S ≃ Σ r : Fin d, Fin (cnt r) :=
    (Fintype.equivFinOfCardEq (by simp)).trans (Fintype.equivFinOfCardEq hcard_sig).symm
  exact fun i => if hi : i ∈ S then eX.symm (eqS ⟨i, hi⟩).1 else Classical.arbitrary X

/-- Exact per-input count bound for `roundAlloc`:
    `|card {i ∈ S | roundAlloc S p i = x} - |S| * p x| ≤ 1`. -/
lemma roundAlloc_card_sub_le_one {X ι : Type*} [Fintype X] [Nonempty X] [DecidableEq ι]
    (S : Finset ι) (p : Simplex X) (x : X) :
    letI := Classical.decEq X
    |((S.filter (fun i => roundAlloc S p i = x)).card : ℝ) - (S.card : ℝ) * p x| ≤ 1 := by
  classical
  let d : ℕ := Fintype.card X
  let eX : X ≃ Fin d := Fintype.equivFin X
  let k : ℕ := S.card
  let fl : Fin d → ℕ := fun r => Nat.floor ((k : ℝ) * p (eX.symm r))
  let rem : ℕ := k - ∑ r : Fin d, fl r
  let cnt : Fin d → ℕ := fun r => fl r + if r.1 < rem then 1 else 0
  have hsum_fl : ∑ r : Fin d, fl r ≤ k := by
    have hR : ((∑ r : Fin d, fl r : ℕ) : ℝ) ≤ (k : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ r : Fin d, (fl r : ℝ)
          ≤ ∑ r : Fin d, (k : ℝ) * p (eX.symm r) :=
            Finset.sum_le_sum fun r _ =>
              Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (p.nonneg _))
        _ = (k : ℝ) * ∑ r : Fin d, p (eX.symm r) := (Finset.mul_sum _ _ _).symm
        _ = (k : ℝ) * ∑ x' : X, p x' := by rw [Equiv.sum_comp eX.symm]
        _ = (k : ℝ) := by rw [p.sum_eq_one, mul_one]
    exact_mod_cast hR
  have hrem_lt : rem < d := by
    have hR : (k : ℝ) < ((∑ r : Fin d, fl r : ℕ) : ℝ) + (d : ℝ) := by
      have h1 : (k : ℝ) = ∑ r : Fin d, (k : ℝ) * p (eX.symm r) := by
        rw [← Finset.mul_sum, Equiv.sum_comp eX.symm, p.sum_eq_one, mul_one]
      rw [h1, Nat.cast_sum]
      have hd_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨eX (Classical.arbitrary X)⟩
      calc ∑ r : Fin d, (k : ℝ) * p (eX.symm r)
          < ∑ r : Fin d, ((fl r : ℝ) + 1) :=
            Finset.sum_lt_sum_of_nonempty hd_ne fun r _ => Nat.lt_floor_add_one _
        _ = (∑ r : Fin d, (fl r : ℝ)) + (d : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    have hN : k < (∑ r : Fin d, fl r) + d := by exact_mod_cast hR
    omega
  have hsum_cnt : ∑ r : Fin d, cnt r = k := by
    dsimp only [cnt]
    rw [Finset.sum_add_distrib]
    have hrem_sum : (∑ r : Fin d, if r.1 < rem then 1 else 0) = rem := by
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter (fun r : Fin d => r.1 < rem)).card =
          (Finset.univ : Finset (Fin rem)).card := by
        refine Finset.card_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
        · intro j _
          exact ⟨⟨j.1, lt_trans j.2 hrem_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
      simpa using hbij
    rw [hrem_sum]
    omega
  have hcard_sig : Fintype.card (Σ r : Fin d, Fin (cnt r)) = S.card := by
    simp [Fintype.card_sigma, hsum_cnt, k]
  let eqS : S ≃ Σ r : Fin d, Fin (cnt r) :=
    (Fintype.equivFinOfCardEq (by simp)).trans (Fintype.equivFinOfCardEq hcard_sig).symm
  have hfib : (S.filter (fun i => roundAlloc S p i = x)).card = cnt (eX x) := by
    symm
    have hbij : (Finset.univ : Finset (Fin (cnt (eX x)))).card =
        (S.filter (fun i => roundAlloc S p i = x)).card := by
      refine Finset.card_bij (fun j _ => (eqS.symm ⟨eX x, j⟩).1) ?_ ?_ ?_
      · intro j _
        have hmem : (eqS.symm ⟨eX x, j⟩).1 ∈ S := (eqS.symm ⟨eX x, j⟩).2
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        change (if hi : (eqS.symm ⟨eX x, j⟩).1 ∈ S then
            eX.symm (eqS ⟨(eqS.symm ⟨eX x, j⟩).1, hi⟩).1 else Classical.arbitrary X) = x
        simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      · intro j₁ _ j₂ _ heq
        have hsub : eqS.symm ⟨eX x, j₁⟩ = eqS.symm ⟨eX x, j₂⟩ := Subtype.ext heq
        have hsig := eqS.symm.injective hsub
        exact eq_of_heq (Sigma.mk.inj hsig).2
      · intro i hi
        have ⟨hiS, hxeq⟩ := Finset.mem_filter.mp hi
        change (if h : i ∈ S then eX.symm (eqS ⟨i, h⟩).1 else Classical.arbitrary X) = x at hxeq
        simp only [hiS, ↓reduceDIte] at hxeq
        have hr : (eqS ⟨i, hiS⟩).1 = eX x := by
          rw [← hxeq, Equiv.apply_symm_apply]
        cases hmk : eqS ⟨i, hiS⟩ with
        | mk r j =>
          simp only [hmk] at hr
          subst hr
          refine ⟨j, Finset.mem_univ j, ?_⟩
          have hback : eqS.symm ⟨eX x, j⟩ = ⟨i, hiS⟩ := by
            rw [← hmk, Equiv.symm_apply_apply]
          exact congr_arg Subtype.val hback
    simpa using hbij
  rw [hfib]
  have hfl_le : (fl (eX x) : ℝ) ≤ (k : ℝ) * p x := by
    have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (p.nonneg x))
    simpa [fl] using h
  have hfl_gt : (k : ℝ) * p x < (fl (eX x) : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one ((k : ℝ) * p x)
    simpa [fl] using h
  dsimp only [cnt, k] at *
  split_ifs with hlt
  · rw [Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Nat.cast_add, Nat.cast_zero, add_zero]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Single-batch compatible survivor count error under `roundAlloc`:
    `|card {i ∈ S | W(y | roundAlloc S p i) > 0} - |S| * colLoad W p y| ≤ |X|`. -/
lemma roundAlloc_compat_error {X Y ι : Type*} [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq ι]
    (W : DMC X Y) (S : Finset ι) (p : Simplex X) (y : Y) :
    letI := Classical.decPred (fun i : ι => 0 < W.prob (roundAlloc S p i) y)
    |((S.filter (fun i => 0 < W.prob (roundAlloc S p i) y)).card : ℝ) -
      (S.card : ℝ) * colLoad W p y| ≤ (Fintype.card X : ℝ) := by
  classical
  have hfib : ((S.filter (fun i => 0 < W.prob (roundAlloc S p i) y)).card : ℝ) =
      ∑ x : X, if 0 < W.prob x y then
        ((S.filter (fun i => roundAlloc S p i = x)).card : ℝ) else 0 := by
    have hN : (S.filter (fun i => 0 < W.prob (roundAlloc S p i) y)).card =
        ∑ x : X, if 0 < W.prob x y then (S.filter (fun i => roundAlloc S p i = x)).card else 0 := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := S.filter (fun i => 0 < W.prob (roundAlloc S p i) y))
        (t := (Finset.univ : Finset X)) (f := roundAlloc S p) (fun _ _ => Finset.mem_univ _)
      rw [h]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hWp
      · congr 1; ext i; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hiS, _⟩, hx⟩; exact ⟨hiS, hx⟩
        · rintro ⟨hiS, hx⟩; exact ⟨⟨hiS, hx.symm ▸ hWp⟩, hx⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hx
        have hpos := (Finset.mem_filter.mp hi).2
        rw [hx] at hpos
        exact hWp hpos
    have hcast : ((S.filter (fun i => 0 < W.prob (roundAlloc S p i) y)).card : ℝ) =
        ((∑ x : X, if 0 < W.prob x y then (S.filter (fun i => roundAlloc S p i = x)).card else 0 : ℕ) : ℝ) :=
      congr_arg Nat.cast hN
    simpa [Nat.cast_sum, apply_ite Nat.cast] using hcast
  have hcol : (S.card : ℝ) * colLoad W p y =
      ∑ x : X, if 0 < W.prob x y then (S.card : ℝ) * p x else 0 := by
    unfold colLoad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hfib, hcol, ← Finset.sum_sub_distrib]
  calc |∑ x : X, ((if 0 < W.prob x y then ((S.filter (fun i => roundAlloc S p i = x)).card : ℝ) else 0) -
          (if 0 < W.prob x y then (S.card : ℝ) * p x else 0))|
      ≤ ∑ x : X, |(if 0 < W.prob x y then ((S.filter (fun i => roundAlloc S p i = x)).card : ℝ) else 0) -
          (if 0 < W.prob x y then (S.card : ℝ) * p x else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · exact roundAlloc_card_sub_le_one S p x
        · simp
    _ = (Fintype.card X : ℝ) := by simp

/-! ### 5. Causal Single-Block Adaptive State Machine (`DSBlockRule`, `DSState`, `dsRunState`) -/

/-- Strictly causal single-block realization rule produced by `DS`:
    a length-`N` deterministic feedback encoder for `m₀` messages together with
    causal tracked and newly-handed-over message subsets at every step `0 ≤ t ≤ N`. -/
structure DSBlockRule (X Y : Type*) (N m₀ : ℕ) where
  enc : FeedbackEncoder X Y N m₀
  trackedAt : (t : Fin (N + 1)) → (Fin t.1 → Y) → Finset (Fin m₀)
  handoverAt : (t : Fin (N + 1)) → (Fin t.1 → Y) → Finset (Fin m₀)

/-- Internal causal state of the `DS` single-block encoder after `t` steps. -/
structure DSState (X Y : Type*) (m₀ : ℕ) where
  tracked : Finset (Fin m₀)
  handover : Finset (Fin m₀)
  reserve : X → ℝ
  jumped : Bool
  jointCnt : Fin m₀ → X × Y → ℕ

/-- Tilted step input distribution `P_j = (1 - γ Z_b / s) P + (γ / s) z` (`DS` §2),
    falling back safely to `P` outside the reachable invariant region. -/
noncomputable def dsStepSimplex {X : Type*} [Fintype X] (P : Simplex X)
    (γ s : ℝ) (z : X → ℝ) : Simplex X :=
  if h : 0 < s ∧ 0 ≤ γ ∧ γ * (∑ x : X, z x) ≤ s ∧ ∀ x : X, 0 ≤ z x then
    { val := fun x => (1 - γ * (∑ x' : X, z x') / s) * P x + (γ / s) * z x
      nonneg := fun x => by
        have h1 : 0 ≤ 1 - γ * (∑ x' : X, z x') / s := by
          rw [sub_nonneg, div_le_one h.1]
          exact h.2.2.1
        exact add_nonneg (mul_nonneg h1 (P.nonneg x))
          (mul_nonneg (div_nonneg h.2.1 h.1.le) (h.2.2.2 x))
      sum_eq_one := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_eq_one, mul_one, ← Finset.mul_sum]
        field_simp [h.1.ne']
        ring }
  else P

lemma dsStepSimplex_apply {X : Type*} [Fintype X] (P : Simplex X)
    {γ s : ℝ} {z : X → ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hγZ : γ * (∑ x : X, z x) ≤ s) (hz : ∀ x : X, 0 ≤ z x) (x : X) :
    dsStepSimplex P γ s z x = (1 - γ * (∑ x' : X, z x') / s) * P x + (γ / s) * z x := by
  unfold dsStepSimplex
  split_ifs with h
  · rfl
  · exact (h ⟨hs, hγ, hγZ, hz⟩).elim

/-- `ℓ₁` deviation bound `‖P_j - P‖₁ ≤ 2 γ Z_b / s` (`DS` §2). -/
lemma dsStepSimplex_l1_sub {X : Type*} [Fintype X] (P : Simplex X)
    {γ s : ℝ} {z : X → ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hγZ : γ * (∑ x : X, z x) ≤ s) (hz : ∀ x : X, 0 ≤ z x) :
    ∑ x : X, |dsStepSimplex P γ s z x - P x| ≤ 2 * γ * (∑ x : X, z x) / s := by
  let Zb : ℝ := ∑ x : X, z x
  have hZb_nn : 0 ≤ Zb := Finset.sum_nonneg fun x _ => hz x
  have hterm : ∀ x : X, |dsStepSimplex P γ s z x - P x| ≤ (γ / s) * z x + (γ * Zb / s) * P x := by
    intro x
    rw [dsStepSimplex_apply P hs hγ hγZ hz x]
    have hrew : (1 - γ * Zb / s) * P x + (γ / s) * z x - P x =
        (γ / s) * z x - (γ * Zb / s) * P x := by ring
    change |(1 - γ * Zb / s) * P x + (γ / s) * z x - P x| ≤ _
    rw [hrew]
    calc |(γ / s) * z x - (γ * Zb / s) * P x|
        ≤ |(γ / s) * z x| + |(γ * Zb / s) * P x| := abs_sub _ _
      _ = (γ / s) * z x + (γ * Zb / s) * P x := by
          rw [abs_of_nonneg (mul_nonneg (div_nonneg hγ hs.le) (hz x)),
            abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hγ hZb_nn) hs.le) (P.nonneg x))]
  calc ∑ x : X, |dsStepSimplex P γ s z x - P x|
      ≤ ∑ x : X, ((γ / s) * z x + (γ * Zb / s) * P x) := Finset.sum_le_sum fun x _ => hterm x
    _ = (γ / s) * Zb + (γ * Zb / s) * 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_eq_one]
    _ = 2 * γ * Zb / s := by ring

/-- Exact column-load identity on `Y_*` for `P ∈ Π_*` (`DS` §2). -/
lemma dsStepSimplex_colLoad_active {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {P : Simplex X} (hP : P ∈ coreBalancedInputs W)
    {γ s : ℝ} {z : X → ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hγZ : γ * (∑ x : X, z x) ≤ s) (hz : ∀ x : X, 0 ≤ z x)
    {y : Y} (hy : y ∈ activeOptimalOutputs W) :
    s * (kappa W * colLoad W (dsStepSimplex P γ s z) y) =
      s + γ * ∑ x : X, z x * ((if 0 < W.prob x y then kappa W else 0) - 1) := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hcolP : kappa W * colLoad W P y = 1 := by
    rw [hP y hy]; field_simp [hκ_pos.ne']
  let Zb : ℝ := ∑ x : X, z x
  have hcol : colLoad W (dsStepSimplex P γ s z) y =
      (1 - γ * Zb / s) * colLoad W P y + (γ / s) * ∑ x : X, if 0 < W.prob x y then z x else 0 := by
    unfold colLoad
    have hpt : ∀ x : X, (if 0 < W.prob x y then dsStepSimplex P γ s z x else 0) =
        (1 - γ * Zb / s) * (if 0 < W.prob x y then P x else 0) +
        (γ / s) * (if 0 < W.prob x y then z x else 0) := by
      intro x
      split_ifs
      · exact dsStepSimplex_apply P hs hγ hγZ hz x
      · ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcol]
  have h1 : s * (kappa W * ((1 - γ * Zb / s) * colLoad W P y)) = s - γ * Zb := by
    have hmul : kappa W * ((1 - γ * Zb / s) * colLoad W P y) =
        (1 - γ * Zb / s) * (kappa W * colLoad W P y) := by ring
    rw [hmul, hcolP, mul_one]
    field_simp [hs.ne']
  have h2 : s * (kappa W * ((γ / s) * ∑ x : X, if 0 < W.prob x y then z x else 0)) =
      γ * ∑ x : X, z x * (if 0 < W.prob x y then kappa W else 0) := by
    have hpull : s * (kappa W * ((γ / s) * ∑ x : X, if 0 < W.prob x y then z x else 0)) =
        γ * (kappa W * ∑ x : X, if 0 < W.prob x y then z x else 0) := by
      field_simp [hs.ne']
    rw [hpull, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have h3 : (∑ x : X, z x * ((if 0 < W.prob x y then kappa W else 0) - 1)) =
      (∑ x : X, z x * (if 0 < W.prob x y then kappa W else 0)) - Zb := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rfl
  rw [mul_add, mul_add, h1, h2, h3]
  ring

/-- **Catch #4 uniform factor bound**: `|F_j - 1| ≤ 2 γ κ Z_b / s`, so `F_j ∈ [1/2, 3/2]`
    uniformly over all `P ∈ Π_*`, `y ∈ Y_*`, `s ≥ a`, `Z_b ≤ B_tot` whenever `2 γ κ B_tot / a ≤ 1/2`. -/
lemma dsStepSimplex_factor_sub_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {P : Simplex X} (hP : P ∈ coreBalancedInputs W)
    {γ s : ℝ} {z : X → ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hγZ : γ * (∑ x : X, z x) ≤ s) (hz : ∀ x : X, 0 ≤ z x)
    {y : Y} (hy : y ∈ activeOptimalOutputs W) :
    |kappa W * colLoad W (dsStepSimplex P γ s z) y - 1| ≤
      2 * γ * kappa W * (∑ x : X, z x) / s := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hcolP : kappa W * colLoad W P y = 1 := by
    rw [hP y hy]; field_simp [hκ_pos.ne']
  have hdiff : kappa W * colLoad W (dsStepSimplex P γ s z) y - 1 =
      kappa W * ∑ x : X, if 0 < W.prob x y then dsStepSimplex P γ s z x - P x else 0 := by
    rw [← hcolP, ← mul_sub]
    congr 1
    unfold colLoad
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hdiff, abs_mul, abs_of_pos hκ_pos]
  calc kappa W * |∑ x : X, if 0 < W.prob x y then dsStepSimplex P γ s z x - P x else 0|
      ≤ kappa W * ∑ x : X, |if 0 < W.prob x y then dsStepSimplex P γ s z x - P x else 0| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hκ_pos.le
    _ ≤ kappa W * ∑ x : X, |dsStepSimplex P γ s z x - P x| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hκ_pos.le
        split_ifs
        · exact le_rfl
        · simp
    _ ≤ kappa W * (2 * γ * (∑ x : X, z x) / s) :=
        mul_le_mul_of_nonneg_left (dsStepSimplex_l1_sub P hs hγ hγZ hz) hκ_pos.le
    _ = 2 * γ * kappa W * (∑ x : X, z x) / s := by ring

/-- Jump-column load upper bound (`DS` §2):
    `s * κ * λ_y(P_j) ≤ s * κ * λ_y(P) + κ * γ * Z_b`. -/
lemma dsStepSimplex_colLoad_jump {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (P : Simplex X)
    {γ s : ℝ} {z : X → ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hγZ : γ * (∑ x : X, z x) ≤ s) (hz : ∀ x : X, 0 ≤ z x) (y : Y) :
    s * (kappa W * colLoad W (dsStepSimplex P γ s z) y) ≤
      s * (kappa W * colLoad W P y) + kappa W * γ * (∑ x : X, z x) := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hZb_nn : 0 ≤ ∑ x : X, z x := Finset.sum_nonneg fun x _ => hz x
  have hpt : ∀ x : X, dsStepSimplex P γ s z x ≤ P x + (γ / s) * z x := by
    intro x
    rw [dsStepSimplex_apply P hs hγ hγZ hz x]
    have hnn : 0 ≤ γ * (∑ x' : X, z x') / s * P x :=
      mul_nonneg (div_nonneg (mul_nonneg hγ hZb_nn) hs.le) (P.nonneg x)
    linarith
  have hcol_le : colLoad W (dsStepSimplex P γ s z) y ≤ colLoad W P y + (γ / s) * ∑ x : X, z x := by
    unfold colLoad
    calc ∑ x : X, (if 0 < W.prob x y then dsStepSimplex P γ s z x else 0)
        ≤ ∑ x : X, ((if 0 < W.prob x y then P x else 0) + (γ / s) * z x) := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs
          · exact hpt x
          · exact add_nonneg le_rfl (mul_nonneg (div_nonneg hγ hs.le) (hz x))
      _ = colLoad W P y + (γ / s) * ∑ x : X, z x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcol_le hκ_pos.le) hs.le
  have hR : s * (kappa W * (colLoad W P y + (γ / s) * ∑ x : X, z x)) =
      s * (kappa W * colLoad W P y) + kappa W * γ * ∑ x : X, z x := by
    field_simp [hs.ne']
  linarith


/-- Natural-indexed prefix `prefixLenNat y k hk : Fin k → Y` (avoids `Fin (Fin.val _)` casts). -/
def prefixLenNat {Y : Type*} {N : ℕ} (y : Fin N → Y) (k : ℕ) (hk : k ≤ N) : Fin k → Y :=
  fun s => y ⟨s.1, lt_of_lt_of_le s.2 hk⟩

lemma prefixLenNat_eq_prefixLen {Y : Type*} {N : ℕ} (y : Fin N → Y) (t : Fin (N + 1)) :
    prefixLenNat y t.1 (Nat.lt_succ_iff.mp t.2) = prefixLen y t := rfl

/-- Causal input assignment at step `t` from state `st` (pure term-mode with `Classical`). -/
noncomputable def dsStepInput {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) : Fin m₀ → X :=
  open Classical in
  if st.tracked = ∅ ∨ st.jumped = true then
    roundAlloc st.tracked U0
  else
    let s : ℝ := (st.tracked.card : ℝ) / (kappa W) ^ (q_rem + N - t)
    let Pj : Simplex X := dsStepSimplex P γ s st.reserve
    fun i => roundAlloc (st.tracked.filter (fun i' => st.jointCnt i' = st.jointCnt i)) Pj i

lemma dsStepInput_of_active {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) (hne : st.tracked.Nonempty) (hnotJ : st.jumped = false) :
    open Classical in
    dsStepInput W U0 P q_rem N m₀ γ t st =
      fun i => roundAlloc (st.tracked.filter (fun i' => st.jointCnt i' = st.jointCnt i))
        (dsStepSimplex P γ ((st.tracked.card : ℝ) / (kappa W) ^ (q_rem + N - t)) st.reserve) i := by
  classical
  have hcond : ¬ (st.tracked = ∅ ∨ st.jumped = true) := by
    push Not
    exact ⟨hne, by simp [hnotJ]⟩
  unfold dsStepInput
  simp only [hcond, ↓reduceIte]

lemma dsStepInput_of_jumped {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) (hJ : st.jumped = true) :
    dsStepInput W U0 P q_rem N m₀ γ t st = roundAlloc st.tracked U0 := by
  classical
  unfold dsStepInput
  simp only [hJ, or_true, ↓reduceIte]

/-- Initial state at `t = 0`: immediately hand over all messages if `s₀ < a`. -/
noncomputable def dsInitState {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (q_rem N m₀ : ℕ) (a η : ℝ) : DSState X Y m₀ :=
  if (m₀ : ℝ) / (kappa W) ^ (q_rem + N) < a then
    { tracked := ∅
      handover := Finset.univ
      reserve := fun _ => 0
      jumped := false
      jointCnt := fun _ _ => 0 }
  else
    { tracked := Finset.univ
      handover := ∅
      reserve := fun _ => η * ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) / (4 * (Fintype.card X : ℝ))
      jumped := false
      jointCnt := fun _ _ => 0 }

lemma dsInitState_of_lt {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (q_rem N m₀ : ℕ) (a η : ℝ)
    (hlt : (m₀ : ℝ) / (kappa W) ^ (q_rem + N) < a) :
    dsInitState W q_rem N m₀ a η =
      { tracked := ∅, handover := Finset.univ, reserve := fun _ => 0,
        jumped := false, jointCnt := fun _ _ => 0 } := by
  unfold dsInitState
  simp only [hlt, ↓reduceIte]

lemma dsInitState_of_ge {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (q_rem N m₀ : ℕ) (a η : ℝ)
    (hge : a ≤ (m₀ : ℝ) / (kappa W) ^ (q_rem + N)) :
    dsInitState W q_rem N m₀ a η =
      { tracked := Finset.univ, handover := ∅,
        reserve := fun _ => η * ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) / (4 * (Fintype.card X : ℝ)),
        jumped := false, jointCnt := fun _ _ => 0 } := by
  unfold dsInitState
  simp only [not_lt.mpr hge, ↓reduceIte]

/-- Causal state transition upon observing output `y` at step `t` (pure term-mode). -/
noncomputable def dsNextState {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) (y : Y) : DSState X Y m₀ :=
  open Classical in
  let xOf := dsStepInput W U0 P q_rem N m₀ γ t st
  let compat := st.tracked.filter (fun i => 0 < W.prob (xOf i) y)
  let jCnt' : Fin m₀ → X × Y → ℕ := fun i p =>
    st.jointCnt i p + if p = (xOf i, y) then 1 else 0
  let yIsZ : Bool := decide (y ∈ ZCols W)
  let s' : ℝ := (compat.card : ℝ) / (kappa W) ^ (q_rem + N - (t + 1))
  if st.tracked = ∅ then
    { tracked := ∅, handover := ∅, reserve := st.reserve,
      jumped := st.jumped || yIsZ, jointCnt := jCnt' }
  else if st.jumped = true then
    { tracked := compat, handover := ∅, reserve := st.reserve,
      jumped := true, jointCnt := jCnt' }
  else if yIsZ = true then
    { tracked := compat, handover := ∅, reserve := st.reserve,
      jumped := true, jointCnt := jCnt' }
  else if s' < a then
    { tracked := ∅, handover := compat, reserve := fun _ => 0,
      jumped := false, jointCnt := jCnt' }
  else
    { tracked := compat, handover := ∅,
      reserve := fun x => st.reserve x * (1 + γ * (1 - if 0 < W.prob x y then kappa W else 0)),
      jumped := false, jointCnt := jCnt' }

lemma dsNextState_jointCnt {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) (y : Y) (i : Fin m₀) (p : X × Y) :
    open Classical in
    (dsNextState W U0 P q_rem N m₀ a γ t st y).jointCnt i p =
      st.jointCnt i p + if p = (dsStepInput W U0 P q_rem N m₀ γ t st i, y) then 1 else 0 := by
  classical
  unfold dsNextState
  dsimp only
  by_cases h1 : st.tracked = ∅
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : st.jumped = true
    · simp only [h1, h2, ↓reduceIte]
    · by_cases h3 : decide (y ∈ ZCols W) = true
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      · by_cases h4 : ((st.tracked.filter (fun i =>
            0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ t st i) y)).card : ℝ) /
            (kappa W) ^ (q_rem + N - (t + 1)) < a
        · simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
        · simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]

lemma dsNextState_of_empty {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) (y : Y) (hemp : st.tracked = ∅) :
    (dsNextState W U0 P q_rem N m₀ a γ t st y).tracked = ∅ ∧
    (dsNextState W U0 P q_rem N m₀ a γ t st y).handover = ∅ := by
  classical
  unfold dsNextState
  dsimp only
  simp only [hemp, ↓reduceIte, and_self]

lemma dsNextState_of_jumped {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) (y : Y) (hne : st.tracked.Nonempty) (hJ : st.jumped = true) :
    open Classical in
    (dsNextState W U0 P q_rem N m₀ a γ t st y).tracked =
      st.tracked.filter (fun i => 0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ t st i) y) ∧
    (dsNextState W U0 P q_rem N m₀ a γ t st y).handover = ∅ ∧
    (dsNextState W U0 P q_rem N m₀ a γ t st y).jumped = true := by
  classical
  have hne' : st.tracked ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
  unfold dsNextState
  dsimp only
  simp only [hne', hJ, ↓reduceIte, and_self]

lemma dsNextState_of_zcol {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) (y : Y)
    (hne : st.tracked.Nonempty) (hnotJ : st.jumped = false) (hyZ : y ∈ ZCols W) :
    open Classical in
    (dsNextState W U0 P q_rem N m₀ a γ t st y).tracked =
      st.tracked.filter (fun i => 0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ t st i) y) ∧
    (dsNextState W U0 P q_rem N m₀ a γ t st y).handover = ∅ ∧
    (dsNextState W U0 P q_rem N m₀ a γ t st y).jumped = true := by
  classical
  have hne' : st.tracked ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
  have hnotJ' : ¬ (st.jumped = true) := by simp [hnotJ]
  have hyZ' : decide (y ∈ ZCols W) = true := by simp [hyZ]
  unfold dsNextState
  dsimp only
  simp only [hne', hnotJ', hyZ', Bool.false_eq_true, ↓reduceIte, and_self]

lemma dsNextState_of_ord_below {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) (y : Y)
    (hne : st.tracked.Nonempty) (hnotJ : st.jumped = false) (hyAct : y ∈ activeOptimalOutputs W)
    (hlt : open Classical in
      ((st.tracked.filter (fun i =>
        0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ t st i) y)).card : ℝ) /
        (kappa W) ^ (q_rem + N - (t + 1)) < a) :
    (dsNextState W U0 P q_rem N m₀ a γ t st y).tracked = ∅ := by
  classical
  have hne' : st.tracked ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
  have hnotJ' : ¬ (st.jumped = true) := by simp [hnotJ]
  have hyNotZ : ¬ (decide (y ∈ ZCols W) = true) := by
    simp [mem_ZCols_iff, hyAct]
  unfold dsNextState
  dsimp only
  simp only [hne', hnotJ', hyNotZ, hlt, Bool.false_eq_true, ↓reduceIte]

lemma dsNextState_of_ord_keep {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) (y : Y)
    (hne : st.tracked.Nonempty) (hnotJ : st.jumped = false) (hyAct : y ∈ activeOptimalOutputs W)
    (hge : open Classical in
      a ≤ ((st.tracked.filter (fun i =>
        0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ t st i) y)).card : ℝ) /
        (kappa W) ^ (q_rem + N - (t + 1))) :
    open Classical in
    (dsNextState W U0 P q_rem N m₀ a γ t st y).tracked =
      st.tracked.filter (fun i => 0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ t st i) y) ∧
    (dsNextState W U0 P q_rem N m₀ a γ t st y).handover = ∅ ∧
    (dsNextState W U0 P q_rem N m₀ a γ t st y).jumped = false ∧
    ∀ x : X, (dsNextState W U0 P q_rem N m₀ a γ t st y).reserve x =
      st.reserve x * (1 + γ * (1 - if 0 < W.prob x y then kappa W else 0)) := by
  classical
  have hne' : st.tracked ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
  have hnotJ' : ¬ (st.jumped = true) := by simp [hnotJ]
  have hyNotZ : ¬ (decide (y ∈ ZCols W) = true) := by
    simp [mem_ZCols_iff, hyAct]
  have hnotlt : ¬ (((st.tracked.filter (fun i =>
      0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ t st i) y)).card : ℝ) /
      (kappa W) ^ (q_rem + N - (t + 1)) < a) := not_lt.mpr hge
  unfold dsNextState
  dsimp only
  simp only [hne', hnotJ', hyNotZ, hnotlt, Bool.false_eq_true, ↓reduceIte, and_self, implies_true]

/-- Recursive execution of the causal state machine on any output prefix `pref : Fin t → Y`. -/
noncomputable def dsRunState {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ) :
    (t : ℕ) → (Fin t → Y) → DSState X Y m₀
  | 0, _ => dsInitState W q_rem N m₀ a η
  | t + 1, pref =>
      dsNextState W U0 P q_rem N m₀ a γ t
        (dsRunState W U0 P q_rem N m₀ a η γ t (fun s => pref s.castSucc))
        (pref (Fin.last t))

/-- Strictly causal length-`N` feedback encoder induced by `dsRunState`. -/
noncomputable def dsEncoder {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ) :
    FeedbackEncoder X Y N m₀ where
  encode t i pref :=
    dsStepInput W U0 P q_rem N m₀ γ t.1 (dsRunState W U0 P q_rem N m₀ a η γ t.1 pref) i

/-- State along a full output sequence `y : Fin N → Y` at step `k ≤ N`. -/
noncomputable def dsStateAt {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) (k : ℕ) (hk : k ≤ N) : DSState X Y m₀ :=
  dsRunState W U0 P q_rem N m₀ a η γ k (prefixLenNat y k hk)

/-- Normalized tracked message count `|B_k| / κ^{q_rem + N - k}` along `y` at step `k ≤ N`. -/
noncomputable def dsNormCount {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) (k : ℕ) (hk : k ≤ N) : ℝ :=
  ((dsStateAt W U0 P q_rem N m₀ a η γ y k hk).tracked.card : ℝ) / (kappa W) ^ (q_rem + N - k)

lemma dsStateAt_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ) (y : Fin N → Y) :
    dsStateAt W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N) = dsInitState W q_rem N m₀ a η := rfl

lemma dsStateAt_succ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) {k : ℕ} (hk : k + 1 ≤ N) :
    dsStateAt W U0 P q_rem N m₀ a η γ y (k + 1) hk =
      dsNextState W U0 P q_rem N m₀ a γ k
        (dsStateAt W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk))
        (y ⟨k, hk⟩) := rfl

lemma dsStateAt_N {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ) (y : Fin N → Y) :
    dsStateAt W U0 P q_rem N m₀ a η γ y N le_rfl =
      dsRunState W U0 P q_rem N m₀ a η γ N y := rfl

lemma dsRunState_snoc {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    {t : ℕ} (pref : Fin t → Y) (y : Y) :
    dsRunState W U0 P q_rem N m₀ a η γ (t + 1) (snocSeq pref y) =
      dsNextState W U0 P q_rem N m₀ a γ t (dsRunState W U0 P q_rem N m₀ a η γ t pref) y := by
  conv_lhs => unfold dsRunState
  have h1 : (fun s : Fin t => snocSeq pref y s.castSucc) = pref := by
    funext s; exact snocSeq_castSucc pref y s
  rw [h1, snocSeq_last]

lemma dsInitState_partition {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (q_rem N m₀ : ℕ) (a η : ℝ) :
    let st := dsInitState W q_rem N m₀ a η
    st.tracked ∪ st.handover = Finset.univ ∧ Disjoint st.tracked st.handover := by
  dsimp only [dsInitState]
  split_ifs <;> simp

lemma dsNextState_partition {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) (y : Y) :
    open Classical in
    let st' := dsNextState W U0 P q_rem N m₀ a γ t st y
    st'.tracked ∪ st'.handover =
      st.tracked.filter (fun i => 0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ t st i) y) ∧
    Disjoint st'.tracked st'.handover := by
  classical
  dsimp only [dsNextState]
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp
  · simp
  · simp
  · simp

lemma dsNextState_jumped_iff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a γ : ℝ)
    (t : ℕ) (st : DSState X Y m₀) (y : Y) :
    (dsNextState W U0 P q_rem N m₀ a γ t st y).jumped = true ↔
      st.jumped = true ∨ y ∈ ZCols W := by
  classical
  dsimp only [dsNextState]
  split_ifs with h1 h2 h3 h4
  · simp [Bool.or_eq_true]
  · simp [h2]
  · simp at h3; simp [h3]
  · simp at h3; simp [h2, h3]
  · simp at h3; simp [h2, h3]

lemma dsRunState_jumped_iff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    {t : ℕ} (pref : Fin t → Y) :
    (dsRunState W U0 P q_rem N m₀ a η γ t pref).jumped = true ↔
      ∃ s : Fin t, pref s ∈ ZCols W := by
  induction t with
  | zero =>
    have h0 : (dsInitState W q_rem N m₀ a η).jumped = false := by
      unfold dsInitState; split_ifs <;> rfl
    simp [dsRunState, h0]
  | succ t ih =>
    conv_lhs => unfold dsRunState
    rw [dsNextState_jumped_iff, ih]
    constructor
    · rintro (⟨s, hs⟩ | hlast)
      · exact ⟨s.castSucc, hs⟩
      · exact ⟨Fin.last t, hlast⟩
    · rintro ⟨s, hs⟩
      refine Fin.lastCases ?_ ?_ s hs
      · intro h; exact Or.inr h
      · intro s' h; exact Or.inl ⟨s', h⟩

lemma dsStateAt_empty_stays_empty {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) :
    ∀ {k j : ℕ} (hk : k ≤ N) (hj : j ≤ N), k < j →
      (dsStateAt W U0 P q_rem N m₀ a η γ y k hk).tracked = ∅ →
      (dsStateAt W U0 P q_rem N m₀ a η γ y j hj).tracked = ∅ ∧
      (dsStateAt W U0 P q_rem N m₀ a η γ y j hj).handover = ∅ := by
  intro k j hk hj hlt hemp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  induction d with
  | zero =>
    rw [dsStateAt_succ]
    exact dsNextState_of_empty W U0 P q_rem N m₀ a γ k _ _ hemp
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hstep : dsStateAt W U0 P q_rem N m₀ a η γ y (k.succ + (d + 1)) hj =
        dsNextState W U0 P q_rem N m₀ a γ (k.succ + d)
          (dsStateAt W U0 P q_rem N m₀ a η γ y (k.succ + d) (by omega))
          (y ⟨k.succ + d, by omega⟩) := rfl
    rw [hstep]
    exact dsNextState_of_empty W U0 P q_rem N m₀ a γ _ _ _ hprev.1

lemma dsRunState_handover_bound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    {t : ℕ} (pref : Fin t → Y)
    (hne : (dsRunState W U0 P q_rem N m₀ a η γ t pref).handover.Nonempty) :
    (dsRunState W U0 P q_rem N m₀ a η γ t pref).tracked = ∅ ∧
    ((dsRunState W U0 P q_rem N m₀ a η γ t pref).handover.card : ℝ) /
      (kappa W) ^ (q_rem + N - t) < a := by
  classical
  cases t with
  | zero =>
    unfold dsRunState dsInitState at hne ⊢
    split_ifs at hne ⊢ with h
    · simpa using h
    · exact (Finset.not_nonempty_empty hne).elim
  | succ t =>
    unfold dsRunState dsNextState at hne ⊢
    dsimp only at hne ⊢
    split_ifs at hne ⊢ with h1 h2 h3 h4
    · exact (Finset.not_nonempty_empty hne).elim
    · exact (Finset.not_nonempty_empty hne).elim
    · exact (Finset.not_nonempty_empty hne).elim
    · exact ⟨rfl, h4⟩
    · exact (Finset.not_nonempty_empty hne).elim

lemma dsStateAt_tracked_pos_prefixProb {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) :
    ∀ {k : ℕ} (hk : k ≤ N) (i : Fin m₀),
      i ∈ (dsStateAt W U0 P q_rem N m₀ a η γ y k hk).tracked →
      0 < prefixProb W (dsEncoder W U0 P q_rem N m₀ a η γ) i k hk (prefixLenNat y k hk) := by
  classical
  intro k hk i hi
  induction k with
  | zero =>
    simp [prefixProb]
  | succ k ih =>
    have hpart := dsNextState_partition W U0 P q_rem N m₀ a γ k
      (dsStateAt W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk)) (y ⟨k, hk⟩)
    rw [dsStateAt_succ] at hi
    have hmem : i ∈ (dsStateAt W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk)).tracked.filter
        (fun j => 0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ k
          (dsStateAt W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk)) j) (y ⟨k, hk⟩)) := by
      rw [← hpart.1]
      exact Finset.mem_union_left _ hi
    have ⟨hi_prev, hstep_pos⟩ := Finset.mem_filter.mp hmem
    have hih := ih (Nat.le_of_succ_le hk) hi_prev
    unfold prefixProb
    rw [Fin.prod_univ_castSucc]
    exact mul_pos hih hstep_pos

lemma dsStateAt_jointCnt_eq {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) :
    ∀ {k : ℕ} (hk : k ≤ N) (i : Fin m₀) (p : X × Y),
      (dsStateAt W U0 P q_rem N m₀ a η γ y k hk).jointCnt i p =
        jointCount
          (fun s : Fin k => (dsEncoder W U0 P q_rem N m₀ a η γ).encode
            ⟨s.1, lt_of_lt_of_le s.2 hk⟩ i (prefixOf y ⟨s.1, lt_of_lt_of_le s.2 hk⟩))
          (prefixLenNat y k hk) p := by
  classical
  intro k hk i p
  induction k with
  | zero =>
    have h0 : (dsInitState W q_rem N m₀ a η).jointCnt i p = 0 := by
      unfold dsInitState; split_ifs <;> rfl
    simp [dsStateAt_zero, h0, jointCount]
  | succ k ih =>
    rw [dsStateAt_succ, dsNextState_jointCnt, ih (Nat.le_of_succ_le hk)]
    unfold jointCount
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    congr 1
    have henc_eq : dsStepInput W U0 P q_rem N m₀ γ k
        (dsStateAt W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk)) i =
        (dsEncoder W U0 P q_rem N m₀ a η γ).encode ⟨k, hk⟩ i (prefixOf y ⟨k, hk⟩) := rfl
    rw [henc_eq]
    by_cases hp : p = ((dsEncoder W U0 P q_rem N m₀ a η γ).encode ⟨k, hk⟩ i (prefixOf y ⟨k, hk⟩),
        y ⟨k, hk⟩)
    · have hc : (fun s : Fin (k + 1) =>
          (dsEncoder W U0 P q_rem N m₀ a η γ).encode ⟨s.1, lt_of_lt_of_le s.2 hk⟩ i
            (prefixOf y ⟨s.1, lt_of_lt_of_le s.2 hk⟩)) (Fin.last k) = p.1 ∧
          prefixLenNat y (k + 1) hk (Fin.last k) = p.2 :=
        ⟨(congr_arg Prod.fst hp).symm, (congr_arg Prod.snd hp).symm⟩
      simp only [hp, hc, and_self, ↓reduceIte]
    · have hc : ¬ ((fun s : Fin (k + 1) =>
          (dsEncoder W U0 P q_rem N m₀ a η γ).encode ⟨s.1, lt_of_lt_of_le s.2 hk⟩ i
            (prefixOf y ⟨s.1, lt_of_lt_of_le s.2 hk⟩)) (Fin.last k) = p.1 ∧
          prefixLenNat y (k + 1) hk (Fin.last k) = p.2) :=
        fun h => hp (Prod.ext h.1.symm h.2.symm)
      simp only [hp, hc, ↓reduceIte]

lemma dsStateAt_jointCnt_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) {k : ℕ} (hk : k ≤ N) (i : Fin m₀) (p : X × Y) :
    (dsStateAt W U0 P q_rem N m₀ a η γ y k hk).jointCnt i p ≤ N := by
  rw [dsStateAt_jointCnt_eq W U0 P q_rem N m₀ a η γ y hk i p]
  exact (jointCount_le _ _ p).trans hk

/-! ### 6. Type-Stratified Rounding Error, §2 Stock/Jump Bounds, and §3 Output Frequency -/

/-- One-step normalized rounding error bound `e_step = |X| * (N + 1)^{|X||Y|} / κ^{q_rem}`. -/
noncomputable def dsStepErr {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (q_rem N : ℕ) : ℝ :=
  (Fintype.card X : ℝ) * ((N : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) / (kappa W) ^ q_rem

lemma dsStepErr_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (q_rem N : ℕ) : 0 ≤ dsStepErr W q_rem N := by
  unfold dsStepErr
  have hκ : 0 < kappa W := kappa_pos W
  positivity

/-- One-step type-stratified survivor count error `≤ |X| * (N + 1)^{|X||Y|}`. -/
lemma typeStrat_compat_error {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {N m₀ : ℕ} (S : Finset (Fin m₀)) (J : Fin m₀ → X × Y → ℕ)
    (hJle : ∀ i ∈ S, ∀ p : X × Y, J i p ≤ N) (Pj : Simplex X) (y : Y) :
    open Classical in
    |((S.filter (fun i => 0 < W.prob (roundAlloc (S.filter (fun i' => J i' = J i)) Pj i) y)).card : ℝ) -
      (S.card : ℝ) * colLoad W Pj y| ≤
      (Fintype.card X : ℝ) * ((N : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) := by
  classical
  let xOf : Fin m₀ → X := fun i => roundAlloc (S.filter (fun i' => J i' = J i)) Pj i
  let Tset : Finset (X × Y → ℕ) := S.image J
  have hcard_S : (S.card : ℝ) = ∑ T ∈ Tset, ((S.filter (fun i => J i = T)).card : ℝ) := by
    have hN : S.card = ∑ T ∈ Tset, (S.filter (fun i => J i = T)).card :=
      Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_image_of_mem J hi)
    exact_mod_cast hN
  have hcard_compat :
      ((S.filter (fun i => 0 < W.prob (xOf i) y)).card : ℝ) =
      ∑ T ∈ Tset, (((S.filter (fun i => J i = T)).filter
        (fun i => 0 < W.prob (roundAlloc (S.filter (fun i' => J i' = T)) Pj i) y)).card : ℝ) := by
    have hN : (S.filter (fun i => 0 < W.prob (xOf i) y)).card =
        ∑ T ∈ Tset, ((S.filter (fun i => J i = T)).filter
          (fun i => 0 < W.prob (roundAlloc (S.filter (fun i' => J i' = T)) Pj i) y)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := S.filter (fun i => 0 < W.prob (xOf i) y)) (t := Tset) (f := J)
        (fun i hi => Finset.mem_image_of_mem J (Finset.mem_filter.mp hi).1)
      rw [hfib]
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1; ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hiS, hpos⟩, hJT⟩
        refine ⟨⟨hiS, hJT⟩, ?_⟩
        dsimp only [xOf] at hpos
        rwa [hJT] at hpos
      · rintro ⟨⟨hiS, hJT⟩, hpos⟩
        refine ⟨⟨hiS, ?_⟩, hJT⟩
        dsimp only [xOf]
        rwa [hJT]
    exact_mod_cast hN
  have hTcard_le : Tset.card ≤ (N + 1) ^ (Fintype.card X * Fintype.card Y) := by
    let toFin : (X × Y → ℕ) → (X × Y → Fin (N + 1)) := fun T p =>
      if h : T p < N + 1 then ⟨T p, h⟩ else ⟨0, Nat.succ_pos N⟩
    have hinj : Set.InjOn toFin (Tset : Set (X × Y → ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      obtain ⟨i₁, hi₁S, rfl⟩ := Finset.mem_image.mp hT₁
      obtain ⟨i₂, hi₂S, rfl⟩ := Finset.mem_image.mp hT₂
      funext p
      have h1 : J i₁ p < N + 1 := Nat.lt_succ_of_le (hJle i₁ hi₁S p)
      have h2 : J i₂ p < N + 1 := Nat.lt_succ_of_le (hJle i₂ hi₂S p)
      have hp := congr_fun heq p
      simp only [toFin, h1, h2, ↓reduceDIte, Fin.mk.injEq] at hp
      exact hp
    have hcard_img := Finset.card_image_of_injOn hinj
    have hle : (Tset.image toFin).card ≤ Fintype.card (X × Y → Fin (N + 1)) := Finset.card_le_univ _
    have hfin : Fintype.card (X × Y → Fin (N + 1)) = (N + 1) ^ (Fintype.card X * Fintype.card Y) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    omega
  change |((S.filter (fun i => 0 < W.prob (xOf i) y)).card : ℝ) - (S.card : ℝ) * colLoad W Pj y| ≤ _
  rw [hcard_compat, hcard_S, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc |∑ T ∈ Tset,
          ((((S.filter (fun i => J i = T)).filter
              (fun i => 0 < W.prob (roundAlloc (S.filter (fun i' => J i' = T)) Pj i) y)).card : ℝ) -
            ((S.filter (fun i => J i = T)).card : ℝ) * colLoad W Pj y)|
      ≤ ∑ T ∈ Tset,
          |(((S.filter (fun i => J i = T)).filter
              (fun i => 0 < W.prob (roundAlloc (S.filter (fun i' => J i' = T)) Pj i) y)).card : ℝ) -
            ((S.filter (fun i => J i = T)).card : ℝ) * colLoad W Pj y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ Tset, (Fintype.card X : ℝ) :=
        Finset.sum_le_sum fun T _ => roundAlloc_compat_error W (S.filter (fun i => J i = T)) Pj y
    _ = (Tset.card : ℝ) * (Fintype.card X : ℝ) := by simp
    _ ≤ (((N + 1) ^ (Fintype.card X * Fintype.card Y) : ℕ) : ℝ) * (Fintype.card X : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hTcard_le) (Nat.cast_nonneg _)
    _ = (Fintype.card X : ℝ) * ((N : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) := by
        push_cast; ring

/-- Normalized one-step count deviation for a type-stratified step:
    `|s_compat - F_k * s_k| ≤ dsStepErr W q_rem N`. -/
lemma dsStep_norm_compat_error {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) {k : ℕ} (hk : k < N)
    (hne : (dsStateAt W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)).tracked.Nonempty)
    (hnotJ : (dsStateAt W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)).jumped = false) :
    open Classical in
    let st := dsStateAt W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)
    let s := dsNormCount W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)
    let Pj := dsStepSimplex P γ s st.reserve
    let compat := st.tracked.filter (fun i =>
      0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ k st i) (y ⟨k, hk⟩))
    |((compat.card : ℝ) / (kappa W) ^ (q_rem + N - (k + 1))) -
      (kappa W * colLoad W Pj (y ⟨k, hk⟩)) * s| ≤ dsStepErr W q_rem N := by
  classical
  dsimp only
  let st := dsStateAt W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)
  let s := dsNormCount W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)
  let Pj := dsStepSimplex P γ s st.reserve
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ_ge1 : 1 ≤ kappa W := one_le_kappa W
  have hpow_pos : 0 < (kappa W) ^ (q_rem + N - (k + 1)) := pow_pos hκ_pos _
  have hpow_succ : (kappa W) ^ (q_rem + N - k) =
      (kappa W) ^ (q_rem + N - (k + 1)) * kappa W := by
    have heq : q_rem + N - k = (q_rem + N - (k + 1)) + 1 := by omega
    rw [heq, pow_succ]
  have hrew_F : (kappa W * colLoad W Pj (y ⟨k, hk⟩)) * s =
      ((st.tracked.card : ℝ) * colLoad W Pj (y ⟨k, hk⟩)) / (kappa W) ^ (q_rem + N - (k + 1)) := by
    dsimp only [s, dsNormCount, st]
    rw [hpow_succ]
    field_simp [hκ_pos.ne', hpow_pos.ne']
  have hinput_eq : dsStepInput W U0 P q_rem N m₀ γ k st =
      fun i => roundAlloc (st.tracked.filter (fun i' => st.jointCnt i' = st.jointCnt i)) Pj i := by
    have h := dsStepInput_of_active W U0 P q_rem N m₀ γ k st hne hnotJ
    exact h
  rw [hrew_F, ← sub_div, abs_div, abs_of_pos hpow_pos]
  have hnum := typeStrat_compat_error W st.tracked st.jointCnt
    (fun i _ p => dsStateAt_jointCnt_le W U0 P q_rem N m₀ a η γ y (le_of_lt hk) i p) Pj (y ⟨k, hk⟩)
  have hnum' : |((st.tracked.filter (fun i =>
      0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ k st i) (y ⟨k, hk⟩))).card : ℝ) -
      (st.tracked.card : ℝ) * colLoad W Pj (y ⟨k, hk⟩)| ≤
      (Fintype.card X : ℝ) * ((N : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) := by
    rw [hinput_eq]
    exact hnum
  have hpow_ge : (kappa W) ^ q_rem ≤ (kappa W) ^ (q_rem + N - (k + 1)) :=
    pow_le_pow_right₀ hκ_ge1 (by omega)
  unfold dsStepErr
  calc |((st.tracked.filter (fun i =>
          0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ k st i) (y ⟨k, hk⟩))).card : ℝ) -
          (st.tracked.card : ℝ) * colLoad W Pj (y ⟨k, hk⟩)| / (kappa W) ^ (q_rem + N - (k + 1))
      ≤ ((Fintype.card X : ℝ) * ((N : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y)) /
          (kappa W) ^ (q_rem + N - (k + 1)) :=
        div_le_div_of_nonneg_right hnum' hpow_pos.le
    _ ≤ ((Fintype.card X : ℝ) * ((N : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y)) /
          (kappa W) ^ q_rem :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hκ_pos q_rem) hpow_ge

/-- Normalized one-step count bound for a post-jump (`U0`) step:
    `s_{k+1} ≤ s_k + dsStepErr W q_rem N`. -/
lemma dsStep_jump_U0_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {U0 : Simplex X} (hU0 : U0 ∈ optInputDists W)
    (P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) {k : ℕ} (hk : k < N)
    (hJ : (dsStateAt W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)).jumped = true) :
    dsNormCount W U0 P q_rem N m₀ a η γ y (k + 1) hk ≤
      dsNormCount W U0 P q_rem N m₀ a η γ y k (le_of_lt hk) + dsStepErr W q_rem N := by
  classical
  let st := dsStateAt W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ_ge1 : 1 ≤ kappa W := one_le_kappa W
  have hpow_pos : 0 < (kappa W) ^ (q_rem + N - (k + 1)) := pow_pos hκ_pos _
  by_cases hemp : st.tracked = ∅
  · have hnext := dsNextState_of_empty W U0 P q_rem N m₀ a γ k st (y ⟨k, hk⟩) hemp
    unfold dsNormCount
    rw [dsStateAt_succ, hnext.1, Finset.card_empty, Nat.cast_zero, zero_div]
    exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hκ_pos.le _))
      (dsStepErr_nonneg W q_rem N)
  · have hne : st.tracked.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have hnext := dsNextState_of_jumped W U0 P q_rem N m₀ a γ k st (y ⟨k, hk⟩) hne hJ
    have hinput := dsStepInput_of_jumped W U0 P q_rem N m₀ γ k st hJ
    unfold dsNormCount
    rw [dsStateAt_succ, hnext.1, hinput]
    have herr := roundAlloc_compat_error W st.tracked U0 (y ⟨k, hk⟩)
    have hupper : ((st.tracked.filter (fun i =>
        0 < W.prob (roundAlloc st.tracked U0 i) (y ⟨k, hk⟩))).card : ℝ) ≤
        (st.tracked.card : ℝ) * colLoad W U0 (y ⟨k, hk⟩) + (Fintype.card X : ℝ) := by
      linarith [(abs_le.mp herr).2]
    have hcol : colLoad W U0 (y ⟨k, hk⟩) ≤ 1 / kappa W := hU0 (y ⟨k, hk⟩)
    have hpow_succ : (kappa W) ^ (q_rem + N - k) =
        (kappa W) ^ (q_rem + N - (k + 1)) * kappa W := by
      have heq : q_rem + N - k = (q_rem + N - (k + 1)) + 1 := by omega
      rw [heq, pow_succ]
    have hterm1 : (st.tracked.card : ℝ) * colLoad W U0 (y ⟨k, hk⟩) /
        (kappa W) ^ (q_rem + N - (k + 1)) ≤
        (st.tracked.card : ℝ) / (kappa W) ^ (q_rem + N - k) := by
      rw [hpow_succ]
      have h1 : (st.tracked.card : ℝ) * colLoad W U0 (y ⟨k, hk⟩) ≤
          (st.tracked.card : ℝ) * (1 / kappa W) :=
        mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg _)
      have h2 := div_le_div_of_nonneg_right h1 hpow_pos.le
      have hR : (st.tracked.card : ℝ) * (1 / kappa W) / (kappa W) ^ (q_rem + N - (k + 1)) =
          (st.tracked.card : ℝ) / ((kappa W) ^ (q_rem + N - (k + 1)) * kappa W) := by
        field_simp [hκ_pos.ne', hpow_pos.ne']
      linarith
    have hterm2 : (Fintype.card X : ℝ) / (kappa W) ^ (q_rem + N - (k + 1)) ≤ dsStepErr W q_rem N := by
      unfold dsStepErr
      have hpow_ge : (kappa W) ^ q_rem ≤ (kappa W) ^ (q_rem + N - (k + 1)) :=
        pow_le_pow_right₀ hκ_ge1 (by omega)
      have hone_le : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
      calc (Fintype.card X : ℝ) / (kappa W) ^ (q_rem + N - (k + 1))
          ≤ (Fintype.card X : ℝ) / (kappa W) ^ q_rem :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hκ_pos q_rem) hpow_ge
        _ ≤ (Fintype.card X : ℝ) * ((N : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) /
              (kappa W) ^ q_rem := by
            refine div_le_div_of_nonneg_right ?_ (pow_pos hκ_pos q_rem).le
            simpa using mul_le_mul_of_nonneg_left hone_le (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
    calc ((st.tracked.filter (fun i =>
            0 < W.prob (roundAlloc st.tracked U0 i) (y ⟨k, hk⟩))).card : ℝ) /
            (kappa W) ^ (q_rem + N - (k + 1))
        ≤ ((st.tracked.card : ℝ) * colLoad W U0 (y ⟨k, hk⟩) + (Fintype.card X : ℝ)) /
            (kappa W) ^ (q_rem + N - (k + 1)) := div_le_div_of_nonneg_right hupper hpow_pos.le
      _ = (st.tracked.card : ℝ) * colLoad W U0 (y ⟨k, hk⟩) / (kappa W) ^ (q_rem + N - (k + 1)) +
          (Fintype.card X : ℝ) / (kappa W) ^ (q_rem + N - (k + 1)) := add_div _ _ _
      _ ≤ (st.tracked.card : ℝ) / (kappa W) ^ (q_rem + N - k) + dsStepErr W q_rem N :=
          add_le_add hterm1 hterm2

/-- **Core §2 inductive invariants along an ordinary prefix** (with Catch #4):
    Whenever all outputs before step `k` lie in `Y_*` and `st_k.tracked` is nonempty,
    every step `j ≤ k` maintains `a ≤ s_j`, `0 < z_x(j)`, `s_j + Z_b(j) ≤ (1 + η/4) s₀ + j e_step`,
    `s_j + Z_b(j) ≤ (1 + η/2) s₀ ≤ (1 + η) M`, and `F_j ∈ [1/2, 3/2]`. -/
lemma dsStateAt_ordinary_invariants {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 : Simplex X) {P : Simplex X} (hP : P ∈ coreBalancedInputs W)
    (q_rem N m₀ : ℕ) {M a η γ : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hη : 0 < η) (hγ : 0 < γ)
    (hγk : γ * kappa W ≤ 1 / 2)
    (hCatch4 : 2 * γ * kappa W * ((1 + η) * M) ≤ a / 2)
    (hNe : (N : ℝ) * dsStepErr W q_rem N ≤ η * a / 4)
    (hs0_le : (m₀ : ℝ) / (kappa W) ^ (q_rem + N) ≤ M)
    (y : Fin N → Y) {k : ℕ} (hk : k ≤ N)
    (hord : ∀ s : Fin k, y ⟨s.1, lt_of_lt_of_le s.2 hk⟩ ∈ activeOptimalOutputs W)
    (hne_k : (dsStateAt W U0 P q_rem N m₀ a η γ y k hk).tracked.Nonempty) :
    (∀ j (hj : j ≤ k),
      (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).tracked.Nonempty ∧
      (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).handover = ∅ ∧
      (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).jumped = false ∧
      a ≤ dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) ∧
      (∀ x : X, 0 < (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ∧
      dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) +
        (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ≤
          (1 + η / 4) * ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) + (j : ℝ) * dsStepErr W q_rem N ∧
      dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) +
        (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ≤
          (1 + η / 2) * ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) ∧
      dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) +
        (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ≤
          (1 + η) * M) ∧
    (∀ j (hj : j < k),
      let Pj := dsStepSimplex P γ
        (dsNormCount W U0 P q_rem N m₀ a η γ y j ((le_of_lt hj).trans hk))
        (dsStateAt W U0 P q_rem N m₀ a η γ y j ((le_of_lt hj).trans hk)).reserve
      let Fj := kappa W * colLoad W Pj (y ⟨j, lt_of_lt_of_le hj hk⟩)
      1 / 2 ≤ Fj ∧ Fj ≤ 3 / 2 ∧
      |dsNormCount W U0 P q_rem N m₀ a η γ y (j + 1) ((Nat.succ_le_of_lt hj).trans hk) -
        Fj * dsNormCount W U0 P q_rem N m₀ a η γ y j ((le_of_lt hj).trans hk)| ≤
        dsStepErr W q_rem N ∧
      ∀ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y (j + 1) ((Nat.succ_le_of_lt hj).trans hk)).reserve x =
        (dsStateAt W U0 P q_rem N m₀ a η γ y j ((le_of_lt hj).trans hk)).reserve x *
          (1 + γ * (1 - if 0 < W.prob x (y ⟨j, lt_of_lt_of_le hj hk⟩) then kappa W else 0))) := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ_ge1 : 1 ≤ kappa W := one_le_kappa W
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let s₀ : ℝ := (m₀ : ℝ) / (kappa W) ^ (q_rem + N)
  -- Step 1: Every `j ≤ k` has `tracked.Nonempty` and `jumped = false`.
  have hne_all : ∀ j (hj : j ≤ k),
      (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).tracked.Nonempty := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact hne_k
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 := (dsStateAt_empty_stays_empty W U0 P q_rem N m₀ a η γ y (hj.trans hk) hk hlt hemp).1
      exact Finset.nonempty_iff_ne_empty.mp hne_k h0
  have hnotJ_all : ∀ j (hj : j ≤ k),
      (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).jumped = false := by
    intro j hj
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨r, hr⟩ := (dsRunState_jumped_iff W U0 P q_rem N m₀ a η γ _).mp htrue
    have hy_act := hord ⟨r.1, lt_of_lt_of_le r.2 hj⟩
    exact (mem_ZCols_iff W _).mp hr hy_act
  -- Step 2: `a ≤ s₀`, and at every `j ≤ k`, `a ≤ s_j` and `handover = ∅`.
  have hs0_ge : a ≤ s₀ := by
    have hne0 := hne_all 0 (Nat.zero_le k)
    by_contra hlt
    push Not at hlt
    have hinit := dsInitState_of_lt W q_rem N m₀ a η hlt
    have hemp0 : (dsStateAt W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N)).tracked = ∅ := by
      rw [dsStateAt_zero, hinit]
    exact Finset.nonempty_iff_ne_empty.mp hne0 hemp0
  have hge_step : ∀ j (hj : j < k),
      a ≤ (((dsStateAt W U0 P q_rem N m₀ a η γ y j ((le_of_lt hj).trans hk)).tracked.filter
        (fun i => 0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ j
          (dsStateAt W U0 P q_rem N m₀ a η γ y j ((le_of_lt hj).trans hk)) i)
          (y ⟨j, lt_of_lt_of_le hj hk⟩))).card : ℝ) / (kappa W) ^ (q_rem + N - (j + 1)) := by
    intro j hj
    by_contra hlt
    push Not at hlt
    have hemp := dsNextState_of_ord_below W U0 P q_rem N m₀ a γ j
      (dsStateAt W U0 P q_rem N m₀ a η γ y j ((le_of_lt hj).trans hk))
      (y ⟨j, lt_of_lt_of_le hj hk⟩)
      (hne_all j (le_of_lt hj)) (hnotJ_all j (le_of_lt hj)) (hord ⟨j, hj⟩) hlt
    have hne_next := hne_all (j + 1) (Nat.succ_le_of_lt hj)
    rw [dsStateAt_succ] at hne_next
    exact Finset.nonempty_iff_ne_empty.mp hne_next hemp
  have hstep_keep : ∀ j (hj : j < k),
      (dsStateAt W U0 P q_rem N m₀ a η γ y (j + 1) ((Nat.succ_le_of_lt hj).trans hk)).tracked =
        (dsStateAt W U0 P q_rem N m₀ a η γ y j ((le_of_lt hj).trans hk)).tracked.filter
          (fun i => 0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ j
            (dsStateAt W U0 P q_rem N m₀ a η γ y j ((le_of_lt hj).trans hk)) i)
            (y ⟨j, lt_of_lt_of_le hj hk⟩)) ∧
      (dsStateAt W U0 P q_rem N m₀ a η γ y (j + 1) ((Nat.succ_le_of_lt hj).trans hk)).handover = ∅ ∧
      (dsStateAt W U0 P q_rem N m₀ a η γ y (j + 1) ((Nat.succ_le_of_lt hj).trans hk)).jumped = false ∧
      ∀ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y (j + 1) ((Nat.succ_le_of_lt hj).trans hk)).reserve x =
        (dsStateAt W U0 P q_rem N m₀ a η γ y j ((le_of_lt hj).trans hk)).reserve x *
          (1 + γ * (1 - if 0 < W.prob x (y ⟨j, lt_of_lt_of_le hj hk⟩) then kappa W else 0)) := by
    intro j hj
    rw [dsStateAt_succ]
    exact dsNextState_of_ord_keep W U0 P q_rem N m₀ a γ j
      (dsStateAt W U0 P q_rem N m₀ a η γ y j ((le_of_lt hj).trans hk))
      (y ⟨j, lt_of_lt_of_le hj hk⟩)
      (hne_all j (le_of_lt hj)) (hnotJ_all j (le_of_lt hj)) (hord ⟨j, hj⟩) (hge_step j hj)
  have hge_and_ho : ∀ j (hj : j ≤ k),
      a ≤ dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) ∧
      (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).handover = ∅ := by
    intro j hj
    cases j with
    | zero =>
      have hinit := dsInitState_of_ge W q_rem N m₀ a η hs0_ge
      refine ⟨?_, ?_⟩
      · unfold dsNormCount
        rw [dsStateAt_zero, hinit]
        simpa [s₀] using hs0_ge
      · rw [dsStateAt_zero, hinit]
    | succ j =>
      have hjlt : j < k := Nat.lt_of_succ_le hj
      refine ⟨?_, (hstep_keep j hjlt).2.1⟩
      unfold dsNormCount
      rw [(hstep_keep j hjlt).1]
      exact hge_step j hjlt
  -- Step 3: Reserve positivity.
  have hres_pos : ∀ j (hj : j ≤ k) (x : X),
      0 < (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x := by
    intro j hj
    induction j with
    | zero =>
      intro x
      have hinit := dsInitState_of_ge W q_rem N m₀ a η hs0_ge
      rw [dsStateAt_zero, hinit]
      have hs0_pos : 0 < s₀ := lt_of_lt_of_le ha hs0_ge
      change 0 < η * s₀ / (4 * (Fintype.card X : ℝ))
      positivity
    | succ j ih =>
      intro x
      have hjlt : j < k := Nat.lt_of_succ_le hj
      rw [(hstep_keep j hjlt).2.2.2 x]
      have hfac_pos : 0 < 1 + γ * (1 - if 0 < W.prob x (y ⟨j, lt_of_lt_of_le hjlt hk⟩)
          then kappa W else 0) := by
        split_ifs <;> linarith
      exact mul_pos (ih (le_of_lt hjlt) x) hfac_pos
  -- Step 4: Stock induction.
  have hstock : ∀ j (hj : j ≤ k),
      dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) +
        (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ≤
          (1 + η / 4) * s₀ + (j : ℝ) * dsStepErr W q_rem N ∧
      dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) +
        (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ≤
          (1 + η / 2) * s₀ ∧
      dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) +
        (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ≤
          (1 + η) * M := by
    have hderive : ∀ (j : ℕ) (hj : j ≤ k),
        dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) +
          (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ≤
            (1 + η / 4) * s₀ + (j : ℝ) * dsStepErr W q_rem N →
        dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) +
          (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ≤
            (1 + η / 2) * s₀ ∧
        dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) +
          (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ≤
            (1 + η) * M := by
      intro j hj hmain
      have hj_le_N : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hj.trans hk)
      have hje : (j : ℝ) * dsStepErr W q_rem N ≤ η * a / 4 :=
        (mul_le_mul_of_nonneg_right hj_le_N (dsStepErr_nonneg W q_rem N)).trans hNe
      have h1 : dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) +
          (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ≤
            (1 + η / 2) * s₀ := by nlinarith [hs0_ge, hη]
      have h2 : dsNormCount W U0 P q_rem N m₀ a η γ y j (hj.trans hk) +
          (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (hj.trans hk)).reserve x) ≤
            (1 + η) * M := by
        have hs0_nn : 0 ≤ s₀ := le_trans ha.le hs0_ge
        nlinarith [hs0_le, hη, hM]
      exact ⟨h1, h2⟩
    intro j hj
    induction j with
    | zero =>
      have hinit := dsInitState_of_ge W q_rem N m₀ a η hs0_ge
      have hs_eq : dsNormCount W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N) = s₀ := by
        unfold dsNormCount
        rw [dsStateAt_zero, hinit]
        simp [s₀]
      have hZ_eq : ∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N)).reserve x =
          η / 4 * s₀ := by
        rw [dsStateAt_zero, hinit]
        change ∑ _x : X, (η * s₀ / (4 * (Fintype.card X : ℝ))) = η / 4 * s₀
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hXpos.ne']
      have hmain : dsNormCount W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N) +
          (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N)).reserve x) ≤
            (1 + η / 4) * s₀ + ((0 : ℕ) : ℝ) * dsStepErr W q_rem N := by
        rw [hs_eq, hZ_eq, Nat.cast_zero, zero_mul, add_zero]
        linarith
      exact ⟨hmain, hderive 0 hj hmain⟩
    | succ j ih =>
      have hjlt : j < k := Nat.lt_of_succ_le hj
      have hjN : j < N := lt_of_lt_of_le hjlt hk
      obtain ⟨hprev_main, _, hprev_M⟩ := ih (le_of_lt hjlt)
      have hs_ge_a : a ≤ dsNormCount W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN) :=
        (hge_and_ho j (le_of_lt hjlt)).1
      have hs_pos : 0 < dsNormCount W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN) :=
        lt_of_lt_of_le ha hs_ge_a
      have hZb_le : ∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve x ≤
          (1 + η) * M := by linarith [hs_pos]
      have hγZ_le : γ * (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve x) ≤
          dsNormCount W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN) := by
        have h1 := mul_le_mul_of_nonneg_left hZb_le hγ.le
        have h2 : γ * ((1 + η) * M) ≤ γ * kappa W * ((1 + η) * M) := by
          have hnn : 0 ≤ γ * ((1 + η) * M) := by positivity
          nlinarith [hκ_ge1]
        linarith [hCatch4, hs_ge_a]
      have hz_nn : ∀ x : X, 0 ≤ (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve x :=
        fun x => (hres_pos j (le_of_lt hjlt) x).le
      have herr := dsStep_norm_compat_error W U0 P q_rem N m₀ a η γ y hjN
        (hne_all j (le_of_lt hjlt)) (hnotJ_all j (le_of_lt hjlt))
      dsimp only at herr
      have hcompat_eq : ((dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).tracked.filter
          (fun i => 0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ j
            (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)) i) (y ⟨j, hjN⟩))).card =
          (dsStateAt W U0 P q_rem N m₀ a η γ y (j + 1) hjN).tracked.card := by
        rw [(hstep_keep j hjlt).1]
      rw [hcompat_eq] at herr
      have hs_upper : dsNormCount W U0 P q_rem N m₀ a η γ y (j + 1) hjN ≤
          dsNormCount W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN) +
          γ * ∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve x *
            ((if 0 < W.prob x (y ⟨j, hjN⟩) then kappa W else 0) - 1) +
          dsStepErr W q_rem N := by
        have h1 : dsNormCount W U0 P q_rem N m₀ a η γ y (j + 1) hjN ≤
            (kappa W * colLoad W (dsStepSimplex P γ
              (dsNormCount W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN))
              (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve) (y ⟨j, hjN⟩)) *
              dsNormCount W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN) +
            dsStepErr W q_rem N := by
          conv_lhs => unfold dsNormCount
          linarith [(abs_le.mp herr).2]
        have hid := dsStepSimplex_colLoad_active W hP hs_pos hγ.le hγZ_le hz_nn (hord ⟨j, hjlt⟩)
        linarith
      have hstep_sum := reserve_sum_poly
        (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve
        (fun x => if 0 < W.prob x (y ⟨j, hjN⟩) then kappa W else 0) hs_upper
      have hsum_eq : ∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y (j + 1) hjN).reserve x =
          ∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve x *
            (1 + γ * (1 - if 0 < W.prob x (y ⟨j, hjN⟩) then kappa W else 0)) :=
        Finset.sum_congr rfl fun x _ => (hstep_keep j hjlt).2.2.2 x
      rw [← hsum_eq] at hstep_sum
      have hmain : dsNormCount W U0 P q_rem N m₀ a η γ y (j + 1) hjN +
          (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y (j + 1) hjN).reserve x) ≤
          (1 + η / 4) * s₀ + ((j + 1 : ℕ) : ℝ) * dsStepErr W q_rem N := by
        push_cast; linarith
      exact ⟨hmain, hderive (j + 1) hj hmain⟩
  -- Assemble both halves cleanly.
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · exact ⟨hne_all j hj, (hge_and_ho j hj).2, hnotJ_all j hj, (hge_and_ho j hj).1,
      hres_pos j hj, (hstock j hj).1, (hstock j hj).2.1, (hstock j hj).2.2⟩
  · have hjN : j < N := lt_of_lt_of_le hj hk
    have hs_ge_a : a ≤ dsNormCount W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN) :=
      (hge_and_ho j (le_of_lt hj)).1
    have hs_pos : 0 < dsNormCount W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN) :=
      lt_of_lt_of_le ha hs_ge_a
    have hZb_le : ∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve x ≤
        (1 + η) * M := by linarith [(hstock j (le_of_lt hj)).2.2, hs_pos]
    have hγZ_le : γ * (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve x) ≤
        dsNormCount W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN) := by
      have h1 := mul_le_mul_of_nonneg_left hZb_le hγ.le
      have h2 : γ * ((1 + η) * M) ≤ γ * kappa W * ((1 + η) * M) := by
        have hnn : 0 ≤ γ * ((1 + η) * M) := by positivity
        nlinarith [hκ_ge1]
      linarith [hCatch4, hs_ge_a]
    have hz_nn : ∀ x : X, 0 ≤ (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve x :=
      fun x => (hres_pos j (le_of_lt hj) x).le
    have hFsub := dsStepSimplex_factor_sub_one W hP hs_pos hγ.le hγZ_le hz_nn (hord ⟨j, hj⟩)
    have hhalf : 2 * γ * kappa W *
        (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve x) /
        dsNormCount W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN) ≤ 1 / 2 := by
      rw [div_le_iff₀ hs_pos]
      have h1 : 2 * γ * kappa W *
          (∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).reserve x) ≤
          2 * γ * kappa W * ((1 + η) * M) :=
        mul_le_mul_of_nonneg_left hZb_le (by positivity)
      linarith [hCatch4, hs_ge_a]
    have hFabs := hFsub.trans hhalf
    have herr := dsStep_norm_compat_error W U0 P q_rem N m₀ a η γ y hjN
      (hne_all j (le_of_lt hj)) (hnotJ_all j (le_of_lt hj))
    dsimp only at herr
    have hcompat_eq : ((dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)).tracked.filter
        (fun i => 0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ j
          (dsStateAt W U0 P q_rem N m₀ a η γ y j (le_of_lt hjN)) i) (y ⟨j, hjN⟩))).card =
        (dsStateAt W U0 P q_rem N m₀ a η γ y (j + 1) hjN).tracked.card := by
      rw [(hstep_keep j hj).1]
    rw [hcompat_eq] at herr
    refine ⟨by linarith [(abs_le.mp hFabs).1], by linarith [(abs_le.mp hFabs).2], herr,
      (hstep_keep j hj).2.2.2⟩

/-- **§2 Jump-block end-of-block survivor bound (`DS` (2))**:
    If `t_first` is the first step with `y t_first ∈ ZCols W`, then at the end of the block,
    `s_N ≤ (1 + η) s₀ * κ * λ_{y(t_first)}(P) + τ`. -/
lemma dsStateAt_jump_bound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {U0 : Simplex X} (hU0 : U0 ∈ optInputDists W)
    {P : Simplex X} (hP : P ∈ coreBalancedInputs W)
    (q_rem N m₀ : ℕ) {M a η τ γ : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hη : 0 < η) (hτ : 0 < τ) (hγ : 0 < γ)
    (hγk : γ * kappa W ≤ 1 / 2)
    (hCatch4 : 2 * γ * kappa W * ((1 + η) * M) ≤ a / 2)
    (hγJump : kappa W * γ * ((1 + η) * M) ≤ τ / 2)
    (hNe_eta : (N : ℝ) * dsStepErr W q_rem N ≤ η * a / 4)
    (hNe_tau : (N : ℝ) * dsStepErr W q_rem N ≤ τ / 2)
    (hs0_le : (m₀ : ℝ) / (kappa W) ^ (q_rem + N) ≤ M)
    (y : Fin N → Y) (t_first : Fin N)
    (ht_Z : y t_first ∈ ZCols W)
    (hbefore : ∀ s : Fin N, s < t_first → y s ∈ activeOptimalOutputs W) :
    ((dsRunState W U0 P q_rem N m₀ a η γ N y).tracked.card : ℝ) / (kappa W) ^ q_rem ≤
      (1 + η) * ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) * kappa W * colLoad W P (y t_first) + τ := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ_ge1 : 1 ≤ kappa W := one_le_kappa W
  let s₀ : ℝ := (m₀ : ℝ) / (kappa W) ^ (q_rem + N)
  have hs0_nn : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hκ_pos.le _)
  have hcol_nn : 0 ≤ colLoad W P (y t_first) := colLoad_nonneg W P.nonneg _
  let st_f := dsStateAt W U0 P q_rem N m₀ a η γ y t_first.1 (le_of_lt t_first.2)
  by_cases hemp : st_f.tracked = ∅
  · have hN_emp : (dsStateAt W U0 P q_rem N m₀ a η γ y N le_rfl).tracked = ∅ :=
      (dsStateAt_empty_stays_empty W U0 P q_rem N m₀ a η γ y (le_of_lt t_first.2) le_rfl t_first.2 hemp).1
    rw [← dsStateAt_N, hN_emp, Finset.card_empty, Nat.cast_zero, zero_div]
    have hmain_nn : 0 ≤ (1 + η) * s₀ * kappa W * colLoad W P (y t_first) := by positivity
    linarith
  · have hne_f : st_f.tracked.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have hord_f : ∀ s : Fin t_first.1,
        y ⟨s.1, lt_of_lt_of_le s.2 (le_of_lt t_first.2)⟩ ∈ activeOptimalOutputs W :=
      fun s => hbefore ⟨s.1, lt_trans s.2 t_first.2⟩ s.2
    obtain ⟨hinv_f, _⟩ := dsStateAt_ordinary_invariants W U0 hP q_rem N m₀ hM ha hη hγ
      hγk hCatch4 hNe_eta hs0_le y (le_of_lt t_first.2) hord_f hne_f
    obtain ⟨_, _, hnotJ_f, hsa_f, hres_pos_f, _, hstock_eta, hstock_M⟩ := hinv_f t_first.1 le_rfl
    let s_f : ℝ := dsNormCount W U0 P q_rem N m₀ a η γ y t_first.1 (le_of_lt t_first.2)
    have hs_pos_f : 0 < s_f := lt_of_lt_of_le ha hsa_f
    have hZb_nn_f : 0 ≤ ∑ x : X, st_f.reserve x := Finset.sum_nonneg fun x _ => (hres_pos_f x).le
    have hZb_le_M : ∑ x : X, st_f.reserve x ≤ (1 + η) * M := by linarith [hstock_M, hs_pos_f]
    have hsf_le : s_f ≤ (1 + η / 2) * s₀ := by linarith [hstock_eta, hZb_nn_f]
    have hγZ_le : γ * (∑ x : X, st_f.reserve x) ≤ s_f := by
      have h1 := mul_le_mul_of_nonneg_left hZb_le_M hγ.le
      have h2 : γ * ((1 + η) * M) ≤ γ * kappa W * ((1 + η) * M) := by
        have hnn : 0 ≤ γ * ((1 + η) * M) := by positivity
        nlinarith [hκ_ge1]
      linarith [hCatch4, hsa_f]
    have hcompat_err := dsStep_norm_compat_error W U0 P q_rem N m₀ a η γ y t_first.2 hne_f hnotJ_f
    dsimp only at hcompat_err
    have hnext_z := dsNextState_of_zcol W U0 P q_rem N m₀ a γ t_first.1 st_f (y t_first)
      hne_f hnotJ_f ht_Z
    have hs_after_first :
        dsNormCount W U0 P q_rem N m₀ a η γ y (t_first.1 + 1) t_first.2 ≤
          (1 + η) * s₀ * kappa W * colLoad W P (y t_first) + τ / 2 + dsStepErr W q_rem N := by
      unfold dsNormCount
      rw [dsStateAt_succ, hnext_z.1]
      have h1 : ((st_f.tracked.filter (fun i =>
            0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ t_first.1 st_f i) (y t_first))).card : ℝ) /
            (kappa W) ^ (q_rem + N - (t_first.1 + 1)) ≤
          s_f * (kappa W * colLoad W (dsStepSimplex P γ s_f st_f.reserve) (y t_first)) +
            dsStepErr W q_rem N := by
        linarith [(abs_le.mp hcompat_err).2]
      have h2 := dsStepSimplex_colLoad_jump W P hs_pos_f hγ.le hγZ_le
        (fun x => (hres_pos_f x).le) (y t_first)
      have h3 : s_f * (kappa W * colLoad W P (y t_first)) ≤
          (1 + η / 2) * s₀ * (kappa W * colLoad W P (y t_first)) :=
        mul_le_mul_of_nonneg_right hsf_le (mul_nonneg hκ_pos.le hcol_nn)
      have h4 : (1 + η / 2) * s₀ * (kappa W * colLoad W P (y t_first)) ≤
          (1 + η) * s₀ * kappa W * colLoad W P (y t_first) := by
        have hnn : 0 ≤ s₀ * kappa W * colLoad W P (y t_first) := by positivity
        nlinarith [hη]
      have h5 : kappa W * γ * (∑ x : X, st_f.reserve x) ≤ τ / 2 :=
        (mul_le_mul_of_nonneg_left hZb_le_M (by positivity)).trans hγJump
      linarith
    have hind : ∀ d : ℕ, (hd : t_first.1 + 1 + d ≤ N) →
        dsNormCount W U0 P q_rem N m₀ a η γ y (t_first.1 + 1 + d) hd ≤
        dsNormCount W U0 P q_rem N m₀ a η γ y (t_first.1 + 1) t_first.2 +
        (d : ℝ) * dsStepErr W q_rem N := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hJ_cur : (dsStateAt W U0 P q_rem N m₀ a η γ y (t_first.1 + 1 + d) (by omega)).jumped = true := by
          unfold dsStateAt
          rw [dsRunState_jumped_iff]
          exact ⟨⟨t_first.1, by omega⟩, by simpa [prefixLenNat] using ht_Z⟩
        have hstep := dsStep_jump_U0_le W hU0 P q_rem N m₀ a η γ y (by omega : t_first.1 + 1 + d < N) hJ_cur
        have hih := ih (by omega)
        change dsNormCount W U0 P q_rem N m₀ a η γ y (t_first.1 + 1 + d + 1) hd ≤ _
        push_cast; linarith
    have hfinal := hind (N - (t_first.1 + 1)) (by omega)
    have hN_lhs :
        dsNormCount W U0 P q_rem N m₀ a η γ y (t_first.1 + 1 + (N - (t_first.1 + 1))) (by omega) =
        ((dsRunState W U0 P q_rem N m₀ a η γ N y).tracked.card : ℝ) / (kappa W) ^ q_rem := by
      have haux : ∀ (m : ℕ) (hm : m ≤ N), m = N →
          dsNormCount W U0 P q_rem N m₀ a η γ y m hm =
          ((dsRunState W U0 P q_rem N m₀ a η γ N y).tracked.card : ℝ) / (kappa W) ^ q_rem := by
        intro m hm heq; subst heq; simp [dsNormCount, dsStateAt_N]
      exact haux _ (by omega) (by omega)
    rw [hN_lhs] at hfinal
    have hstep_cnt : ((N - (t_first.1 + 1) : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
      have : (N - (t_first.1 + 1)) + 1 ≤ N := by omega
      exact_mod_cast this
    have herr_tot : (1 + ((N - (t_first.1 + 1) : ℕ) : ℝ)) * dsStepErr W q_rem N ≤ τ / 2 :=
      (mul_le_mul_of_nonneg_right (by linarith) (dsStepErr_nonneg W q_rem N)).trans hNe_tau
    linarith

/-- **§3 Output frequency bound (`DS` §3)**:
    Along any all-`Y_*` path whose tracked set remains nonempty at step `N`, every input row `x`
    satisfies `1 - κ Θ(S_x) ≤ 2 γ κ² + ln(4 |X| (1 + η) M / (η a)) / (γ N)`. -/
lemma dsStateAt_output_freq_bound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 : Simplex X) {P : Simplex X} (hP : P ∈ coreBalancedInputs W)
    (q_rem N m₀ : ℕ) (hN : 0 < N) {M a η γ : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hη : 0 < η) (hγ : 0 < γ)
    (hγk : γ * kappa W ≤ 1 / 2)
    (hCatch4 : 2 * γ * kappa W * ((1 + η) * M) ≤ a / 2)
    (hNe : (N : ℝ) * dsStepErr W q_rem N ≤ η * a / 4)
    (hs0_le : (m₀ : ℝ) / (kappa W) ^ (q_rem + N) ≤ M)
    (y : Fin N → Y)
    (hord : ∀ t : Fin N, y t ∈ activeOptimalOutputs W)
    (hne_N : (dsRunState W U0 P q_rem N m₀ a η γ N y).tracked.Nonempty) (x : X) :
    1 - kappa W * rowSuppMass W (empOutputDist hN y) x ≤
      2 * γ * (kappa W) ^ 2 +
        Real.log (4 * (Fintype.card X : ℝ) * ((1 + η) * M) / (η * a)) / (γ * (N : ℝ)) := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ_ge1 : 1 ≤ kappa W := one_le_kappa W
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hinv, hstep⟩ := dsStateAt_ordinary_invariants W U0 hP q_rem N m₀ hM ha hη hγ
    hγk hCatch4 hNe hs0_le y le_rfl hord hne_N
  let v : Fin N → ℝ := fun j => γ * (1 - if 0 < W.prob x (y j) then kappa W else 0)
  have hv_abs : ∀ j : Fin N, |v j| ≤ 1 / 2 := by
    intro j
    dsimp only [v]
    rw [abs_mul, abs_of_pos hγ]
    have hinner : |1 - if 0 < W.prob x (y j) then kappa W else 0| ≤ kappa W := by
      split_ifs
      · rw [abs_le]; constructor <;> linarith
      · rw [sub_zero, abs_one]; exact hκ_ge1
    exact (mul_le_mul_of_nonneg_left hinner hγ.le).trans hγk
  have hv_sq : ∀ j : Fin N, (v j) ^ 2 ≤ γ ^ 2 * (kappa W) ^ 2 := by
    intro j
    dsimp only [v]
    rw [mul_pow]
    have hinner : |1 - if 0 < W.prob x (y j) then kappa W else 0| ≤ kappa W := by
      split_ifs
      · rw [abs_le]; constructor <;> linarith
      · rw [sub_zero, abs_one]; exact hκ_ge1
    have hsq : (1 - if 0 < W.prob x (y j) then kappa W else 0) ^ 2 ≤ (kappa W) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hinner 2
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg γ)
  have h1v_pos : ∀ j : Fin N, 0 < 1 + v j := fun j => by
    linarith [(abs_le.mp (hv_abs j)).1]
  have hres_prod : ∀ k (hk : k ≤ N),
      (dsStateAt W U0 P q_rem N m₀ a η γ y k hk).reserve x =
        (dsStateAt W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N)).reserve x *
          ∏ j : Fin k, (1 + v ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc, ← mul_assoc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (Nat.le_of_succ_le hk)]
      exact (hstep k hk).2.2.2 x
  have hresN := hres_prod N le_rfl
  have hs0_ge : a ≤ (m₀ : ℝ) / (kappa W) ^ (q_rem + N) := by
    have hne0 := (hinv 0 (Nat.zero_le N)).1
    by_contra hlt; push Not at hlt
    have hemp0 : (dsStateAt W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N)).tracked = ∅ := by
      rw [dsStateAt_zero, dsInitState_of_lt W q_rem N m₀ a η hlt]
    exact Finset.nonempty_iff_ne_empty.mp hne0 hemp0
  have hz0_ge : η * a / (4 * (Fintype.card X : ℝ)) ≤
      (dsStateAt W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N)).reserve x := by
    rw [dsStateAt_zero, dsInitState_of_ge W q_rem N m₀ a η hs0_ge]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs0_ge hη.le) (by positivity)
  have hzN_le : (dsStateAt W U0 P q_rem N m₀ a η γ y N le_rfl).reserve x ≤ (1 + η) * M := by
    have hstockN := (hinv N le_rfl).2.2.2.2.2.2.2
    have hsN_nn : 0 ≤ dsNormCount W U0 P q_rem N m₀ a η γ y N le_rfl :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg hκ_pos.le _)
    have hsingle : (dsStateAt W U0 P q_rem N m₀ a η γ y N le_rfl).reserve x ≤
        ∑ x' : X, (dsStateAt W U0 P q_rem N m₀ a η γ y N le_rfl).reserve x' :=
      Finset.single_le_sum (fun x' _ => ((hinv N le_rfl).2.2.2.2.1 x').le) (Finset.mem_univ x)
    linarith
  have hz0_pos : 0 < η * a / (4 * (Fintype.card X : ℝ)) := by positivity
  have hprod_pos : 0 < ∏ j : Fin N, (1 + v j) := Finset.prod_pos fun j _ => h1v_pos j
  have hprod_le : (η * a / (4 * (Fintype.card X : ℝ))) * (∏ j : Fin N, (1 + v j)) ≤ (1 + η) * M := by
    calc (η * a / (4 * (Fintype.card X : ℝ))) * (∏ j : Fin N, (1 + v j))
        ≤ (dsStateAt W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N)).reserve x *
            (∏ j : Fin N, (1 + v j)) :=
          mul_le_mul_of_nonneg_right hz0_ge hprod_pos.le
      _ = (dsStateAt W U0 P q_rem N m₀ a η γ y N le_rfl).reserve x := hresN.symm
      _ ≤ (1 + η) * M := hzN_le
  have hlog_prod : ∑ j : Fin N, Real.log (1 + v j) ≤
      Real.log (4 * (Fintype.card X : ℝ) * ((1 + η) * M) / (η * a)) := by
    have hle_div : ∏ j : Fin N, (1 + v j) ≤
        4 * (Fintype.card X : ℝ) * ((1 + η) * M) / (η * a) := by
      have h1 := (le_div_iff₀' hz0_pos).mpr hprod_le
      have hEq : (1 + η) * M / (η * a / (4 * (Fintype.card X : ℝ))) =
          4 * (Fintype.card X : ℝ) * ((1 + η) * M) / (η * a) := by
        field_simp [hη.ne', ha.ne', hXpos.ne']
      linarith
    have hlog := Real.log_le_log hprod_pos hle_div
    rwa [Real.log_prod fun j _ => (h1v_pos j).ne'] at hlog
  have hlog_lb : (∑ j : Fin N, v j) - 2 * (N : ℝ) * γ ^ 2 * (kappa W) ^ 2 ≤
      ∑ j : Fin N, Real.log (1 + v j) := by
    have h1 : ∑ j : Fin N, (v j - 2 * (v j) ^ 2) ≤ ∑ j : Fin N, Real.log (1 + v j) :=
      Finset.sum_le_sum fun j _ => log_one_add_ge (hv_abs j)
    rw [Finset.sum_sub_distrib] at h1
    have h2 : ∑ j : Fin N, 2 * (v j) ^ 2 ≤ 2 * (N : ℝ) * γ ^ 2 * (kappa W) ^ 2 := by
      calc ∑ j : Fin N, 2 * (v j) ^ 2
          ≤ ∑ _j : Fin N, (2 * (γ ^ 2 * (kappa W) ^ 2)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv_sq j) zero_le_two
        _ = (N : ℝ) * (2 * (γ ^ 2 * (kappa W) ^ 2)) := by simp
        _ = 2 * (N : ℝ) * γ ^ 2 * (kappa W) ^ 2 := by ring
    linarith
  have hsum_v : ∑ j : Fin N, v j =
      γ * (N : ℝ) * (1 - kappa W * rowSuppMass W (empOutputDist hN y) x) := by
    rw [rowSuppMass_empOutputDist W hN y x]
    dsimp only [v]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsum_ite : (∑ j : Fin N, if 0 < W.prob x (y j) then kappa W else 0) =
        kappa W * ((Finset.univ.filter (fun t : Fin N => 0 < W.prob x (y t))).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_ite]
    field_simp [hNpos.ne']
  rw [hsum_v] at hlog_lb
  have hcomb : γ * (N : ℝ) * (1 - kappa W * rowSuppMass W (empOutputDist hN y) x) ≤
      2 * (N : ℝ) * γ ^ 2 * (kappa W) ^ 2 +
        Real.log (4 * (Fintype.card X : ℝ) * ((1 + η) * M) / (η * a)) := by linarith
  have hγN_pos : 0 < γ * (N : ℝ) := mul_pos hγ hNpos
  have hdiv := div_le_div_of_nonneg_right hcomb hγN_pos.le
  rw [mul_div_cancel_left₀ _ hγN_pos.ne', add_div] at hdiv
  have hterm1 : 2 * (N : ℝ) * γ ^ 2 * (kappa W) ^ 2 / (γ * (N : ℝ)) = 2 * γ * (kappa W) ^ 2 := by
    field_simp [hγ.ne', hNpos.ne']
  linarith

/-! ### 7. §4 Linear Operator Perturbation and Chebyshev Exception Bound -/

/-- Finite space of length-bounded joint count tables `X × Y → Fin (N + 1)`. -/
abbrev TableSpace (X Y : Type*) (N : ℕ) := X × Y → Fin (N + 1)

/-- All-zero joint count table. -/
def zeroTable {X Y : Type*} (N : ℕ) : TableSpace X Y N := fun _ => ⟨0, Nat.succ_pos N⟩

/-- Decrement coordinate `p₀` of a table by `1` (used as the unique inverse of adding `e_{p₀}`). -/
noncomputable def decTable {X Y : Type*} {N : ℕ} (T : TableSpace X Y N) (p₀ : X × Y) :
    TableSpace X Y N :=
  open Classical in
  fun p => if p = p₀ then ⟨(T p₀).1 - 1, by omega⟩ else T p

/-- Pack an unbounded `ℕ`-valued count table into `TableSpace X Y N`. -/
def tableOfCnt {X Y : Type*} (cnt : X × Y → ℕ) (N : ℕ) : TableSpace X Y N :=
  fun p => if h : cnt p < N + 1 then ⟨cnt p, h⟩ else ⟨0, Nat.succ_pos N⟩

lemma decTable_injOn {X Y : Type*} {N : ℕ} (p₀ : X × Y) {T₁ T₂ : TableSpace X Y N}
    (h1 : 0 < (T₁ p₀).1) (h2 : 0 < (T₂ p₀).1) (heq : decTable T₁ p₀ = decTable T₂ p₀) :
    T₁ = T₂ := by
  classical
  funext p
  have hp := congr_fun heq p
  unfold decTable at hp
  by_cases hpp : p = p₀
  · subst hpp
    simp only [↓reduceIte, Fin.mk.injEq] at hp
    exact Fin.ext (by omega)
  · simp only [hpp, ↓reduceIte] at hp
    exact hp

lemma tableOfCnt_apply_of_le {X Y : Type*} {N : ℕ} {cnt : X × Y → ℕ} {p : X × Y} (hle : cnt p ≤ N) :
    (tableOfCnt cnt N p).1 = cnt p := by
  have hlt : cnt p < N + 1 := Nat.lt_succ_of_le hle
  unfold tableOfCnt
  simp only [hlt, ↓reduceDIte]

lemma tableOfCnt_eq_iff {X Y : Type*} {N : ℕ} {cnt₁ cnt₂ : X × Y → ℕ}
    (h1 : ∀ p, cnt₁ p ≤ N) (h2 : ∀ p, cnt₂ p ≤ N) :
    tableOfCnt cnt₁ N = tableOfCnt cnt₂ N ↔ cnt₁ = cnt₂ := by
  constructor
  · intro heq
    funext p
    have hp := congr_arg Fin.val (congr_fun heq p)
    rwa [tableOfCnt_apply_of_le (h1 p), tableOfCnt_apply_of_le (h2 p)] at hp
  · intro heq; rw [heq]

lemma tableOfCnt_zero {X Y : Type*} (N : ℕ) :
    tableOfCnt (fun _ : X × Y => 0) N = zeroTable N := by
  funext p
  exact Fin.ext (tableOfCnt_apply_of_le (Nat.zero_le N))

/-- Exact one-step characterization of `tableOfCnt` after incrementing coordinate `p₀` by `1`. -/
lemma tableOfCnt_succ {X Y : Type*} {N : ℕ} {cnt : X × Y → ℕ} (hlt : ∀ p, cnt p < N)
    (p₀ : X × Y) (T' : TableSpace X Y N) :
    open Classical in
    tableOfCnt (fun p => cnt p + if p = p₀ then 1 else 0) N = T' ↔
      0 < (T' p₀).1 ∧ tableOfCnt cnt N = decTable T' p₀ := by
  classical
  let cnt' : X × Y → ℕ := fun p => cnt p + if p = p₀ then 1 else 0
  have hcnt'_le : ∀ p, cnt' p ≤ N := fun p => by
    dsimp only [cnt']; split_ifs <;> have := hlt p <;> omega
  constructor
  · intro heq
    have hp0 : (T' p₀).1 = cnt p₀ + 1 := by
      have h := congr_arg Fin.val (congr_fun heq p₀)
      rw [tableOfCnt_apply_of_le (hcnt'_le p₀)] at h
      simpa [cnt'] using h.symm
    refine ⟨by omega, ?_⟩
    funext p
    apply Fin.ext
    rw [tableOfCnt_apply_of_le (le_of_lt (hlt p))]
    unfold decTable
    by_cases hpp : p = p₀
    · subst hpp; simp only [↓reduceIte]; omega
    · simp only [hpp, ↓reduceIte]
      have h := congr_arg Fin.val (congr_fun heq p)
      rw [tableOfCnt_apply_of_le (hcnt'_le p)] at h
      simpa [cnt', hpp] using h
  · rintro ⟨hpos, hdec⟩
    funext p
    apply Fin.ext
    rw [tableOfCnt_apply_of_le (hcnt'_le p)]
    have hp := congr_arg Fin.val (congr_fun hdec p)
    rw [tableOfCnt_apply_of_le (le_of_lt (hlt p))] at hp
    unfold decTable at hp
    dsimp only [cnt']
    by_cases hpp : p = p₀
    · subst hpp
      simp only [↓reduceIte] at hp ⊢
      omega
    · simp only [hpp, ↓reduceIte, add_zero] at hp ⊢
      exact hp

/-- Positive linear step operator `T_k` on `TableSpace X Y N → ℝ` (`DS` §4). -/
noncomputable def dsLinOp {X Y : Type*} [Fintype X] [Fintype Y] {N : ℕ}
    (aStep : X → ℝ) (y_step : Y) (v : TableSpace X Y N → ℝ) (T' : TableSpace X Y N) : ℝ :=
  ∑ x : X, if 0 < (T' (x, y_step)).1 then aStep x * v (decTable T' (x, y_step)) else 0

lemma dsLinOp_sub {X Y : Type*} [Fintype X] [Fintype Y] {N : ℕ}
    (aStep : X → ℝ) (y_step : Y) (u v : TableSpace X Y N → ℝ) (T' : TableSpace X Y N) :
    dsLinOp aStep y_step (fun T => u T - v T) T' =
      dsLinOp aStep y_step u T' - dsLinOp aStep y_step v T' := by
  unfold dsLinOp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

/-- Exact `ℓ₁` operator-norm bound `‖T_k u‖₁ ≤ (∑ x, aStep x) * ‖u‖₁` for ANY signed vector `u`. -/
lemma dsLinOp_l1_le {X Y : Type*} [Fintype X] [Fintype Y] {N : ℕ}
    {aStep : X → ℝ} (ha : ∀ x, 0 ≤ aStep x) (y_step : Y) (u : TableSpace X Y N → ℝ) :
    open Classical in
    ∑ T' : TableSpace X Y N, |dsLinOp aStep y_step u T'| ≤
      (∑ x : X, aStep x) * ∑ T : TableSpace X Y N, |u T| := by
  classical
  have h1 : ∑ T' : TableSpace X Y N, |dsLinOp aStep y_step u T'| ≤
      ∑ x : X, aStep x *
        ∑ T' ∈ Finset.univ.filter (fun T' : TableSpace X Y N => 0 < (T' (x, y_step)).1),
          |u (decTable T' (x, y_step))| := by
    calc ∑ T' : TableSpace X Y N, |dsLinOp aStep y_step u T'|
        ≤ ∑ T' : TableSpace X Y N, ∑ x : X,
            |if 0 < (T' (x, y_step)).1 then aStep x * u (decTable T' (x, y_step)) else 0| :=
          Finset.sum_le_sum fun T' _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : X, ∑ T' : TableSpace X Y N,
            if 0 < (T' (x, y_step)).1 then aStep x * |u (decTable T' (x, y_step))| else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun T' _ => ?_
          split_ifs
          · rw [abs_mul, abs_of_nonneg (ha x)]
          · simp
      _ = ∑ x : X, aStep x *
            ∑ T' ∈ Finset.univ.filter (fun T' : TableSpace X Y N => 0 < (T' (x, y_step)).1),
              |u (decTable T' (x, y_step))| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum]
  have h2 : ∀ x : X,
      ∑ T' ∈ Finset.univ.filter (fun T' : TableSpace X Y N => 0 < (T' (x, y_step)).1),
        |u (decTable T' (x, y_step))| ≤ ∑ T : TableSpace X Y N, |u T| := by
    intro x
    let S : Finset (TableSpace X Y N) :=
      Finset.univ.filter (fun T' : TableSpace X Y N => 0 < (T' (x, y_step)).1)
    have hinj : Set.InjOn (fun T' : TableSpace X Y N => decTable T' (x, y_step))
        (S : Set (TableSpace X Y N)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      exact decTable_injOn (x, y_step)
        (Finset.mem_filter.mp hT₁).2 (Finset.mem_filter.mp hT₂).2 heq
    rw [← Finset.sum_image (f := fun T => |u T|) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun T => abs_nonneg (u T)
  calc ∑ T' : TableSpace X Y N, |dsLinOp aStep y_step u T'|
      ≤ ∑ x : X, aStep x *
          ∑ T' ∈ Finset.univ.filter (fun T' : TableSpace X Y N => 0 < (T' (x, y_step)).1),
            |u (decTable T' (x, y_step))| := h1
    _ ≤ ∑ x : X, aStep x * ∑ T : TableSpace X Y N, |u T| :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h2 x) (ha x)
    _ = (∑ x : X, aStep x) * ∑ T : TableSpace X Y N, |u T| := (Finset.sum_mul _ _ _).symm

/-- Actual normalized type-count vector `v^(k)` along `y` at step `k ≤ N`. -/
noncomputable def dsActualVec {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) (k : ℕ) (hk : k ≤ N) (T : TableSpace X Y N) : ℝ :=
  open Classical in
  let st := dsStateAt W U0 P q_rem N m₀ a η γ y k hk
  ((st.tracked.filter (fun i => tableOfCnt (st.jointCnt i) N = T)).card : ℝ) /
    (kappa W) ^ (q_rem + N - k)

/-- Step transition coefficient `a_{j, x} = κ P_j(x) 1_{W(y_j | x) > 0}` along `y`. -/
noncomputable def dsStepCoeff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) (j : Fin N) (x : X) : ℝ :=
  open Classical in
  let st := dsStateAt W U0 P q_rem N m₀ a η γ y j.1 (le_of_lt j.2)
  let s := dsNormCount W U0 P q_rem N m₀ a η γ y j.1 (le_of_lt j.2)
  let Pj := dsStepSimplex P γ s st.reserve
  if 0 < W.prob x (y j) then kappa W * Pj x else 0

lemma dsStepCoeff_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) (j : Fin N) (x : X) :
    0 ≤ dsStepCoeff W U0 P q_rem N m₀ a η γ y j x := by
  classical
  unfold dsStepCoeff
  dsimp only
  split_ifs
  · exact mul_nonneg (kappa_pos W).le (Simplex.nonneg _ x)
  · exact le_rfl

lemma sum_dsStepCoeff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) (j : Fin N) :
    ∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y j x =
      kappa W * colLoad W (dsStepSimplex P γ
        (dsNormCount W U0 P q_rem N m₀ a η γ y j.1 (le_of_lt j.2))
        (dsStateAt W U0 P q_rem N m₀ a η γ y j.1 (le_of_lt j.2)).reserve) (y j) := by
  classical
  unfold dsStepCoeff colLoad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

/-- Exact `ℓ₁` one-step type-vector rounding error:
    `‖v^(k+1) - T_k v^(k)‖₁ ≤ dsStepErr W q_rem N`. -/
lemma dsActualVec_step_l1_err {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) {k : ℕ} (hk : k < N)
    (hne : (dsStateAt W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)).tracked.Nonempty)
    (hnotJ : (dsStateAt W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)).jumped = false)
    (hkeep : open Classical in
      (dsStateAt W U0 P q_rem N m₀ a η γ y (k + 1) hk).tracked =
        (dsStateAt W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)).tracked.filter (fun i =>
          0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ k
            (dsStateAt W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)) i) (y ⟨k, hk⟩))) :
    open Classical in
    ∑ T' : TableSpace X Y N,
      |dsActualVec W U0 P q_rem N m₀ a η γ y (k + 1) hk T' -
        dsLinOp (dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩) (y ⟨k, hk⟩)
          (dsActualVec W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)) T'| ≤
      dsStepErr W q_rem N := by
  classical
  let st := dsStateAt W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)
  let st' := dsStateAt W U0 P q_rem N m₀ a η γ y (k + 1) hk
  let s := dsNormCount W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)
  let Pj := dsStepSimplex P γ s st.reserve
  let yk : Y := y ⟨k, hk⟩
  let xOf : Fin m₀ → X := dsStepInput W U0 P q_rem N m₀ γ k st
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ_ge1 : 1 ≤ kappa W := one_le_kappa W
  have hpow_pos : 0 < (kappa W) ^ (q_rem + N - (k + 1)) := pow_pos hκ_pos _
  have hpow_succ : (kappa W) ^ (q_rem + N - k) = (kappa W) ^ (q_rem + N - (k + 1)) * kappa W := by
    have heq : q_rem + N - k = (q_rem + N - (k + 1)) + 1 := by omega
    rw [heq, pow_succ]
  have hjCnt_lt : ∀ (i : Fin m₀) (p : X × Y), st.jointCnt i p < N := fun i p => by
    have hle : st.jointCnt i p ≤ k := by
      rw [dsStateAt_jointCnt_eq W U0 P q_rem N m₀ a η γ y (le_of_lt hk) i p]
      exact jointCount_le _ _ p
    exact lt_of_le_of_lt hle hk
  have hinput_eq : xOf = fun i => roundAlloc (st.tracked.filter (fun i' => st.jointCnt i' = st.jointCnt i)) Pj i :=
    dsStepInput_of_active W U0 P q_rem N m₀ γ k st hne hnotJ
  -- Decompose `actualVec (k + 1) T'` by `x : X`
  have hact_decomp : ∀ T' : TableSpace X Y N,
      dsActualVec W U0 P q_rem N m₀ a η γ y (k + 1) hk T' =
      ∑ x : X, if 0 < (T' (x, yk)).1 then
        (if 0 < W.prob x yk then
          (((st.tracked.filter (fun i => tableOfCnt (st.jointCnt i) N = decTable T' (x, yk))).filter
              (fun i => xOf i = x)).card : ℝ) / (kappa W) ^ (q_rem + N - (k + 1))
        else 0)
      else 0 := by
    intro T'
    unfold dsActualVec
    dsimp only
    change ((st'.tracked.filter (fun i => tableOfCnt (st'.jointCnt i) N = T')).card : ℝ) / _ = _
    have hcard_eq : (st'.tracked.filter (fun i => tableOfCnt (st'.jointCnt i) N = T')).card =
        ∑ x : X, if 0 < (T' (x, yk)).1 then
          (if 0 < W.prob x yk then
            ((st.tracked.filter (fun i => tableOfCnt (st.jointCnt i) N = decTable T' (x, yk))).filter
              (fun i => xOf i = x)).card
          else 0)
        else 0 := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := st'.tracked.filter (fun i => tableOfCnt (st'.jointCnt i) N = T'))
        (t := (Finset.univ : Finset X)) (f := xOf) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hjCnt_step : ∀ i : Fin m₀,
          st'.jointCnt i = fun p => st.jointCnt i p + if p = (xOf i, yk) then 1 else 0 := by
        intro i
        funext p
        exact dsNextState_jointCnt W U0 P q_rem N m₀ a γ k st yk i p
      have hkeep' : st'.tracked = st.tracked.filter (fun i => 0 < W.prob (xOf i) yk) := hkeep
      split_ifs with hTpos hWpos
      · congr 1; ext i
        rw [hkeep']
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨⟨hi_tr, _⟩, hTeq⟩, hx⟩
          rw [hjCnt_step i, hx, tableOfCnt_succ (hjCnt_lt i) (x, yk) T'] at hTeq
          exact ⟨⟨hi_tr, hTeq.2⟩, hx⟩
        · rintro ⟨⟨hi_tr, hTdec⟩, hx⟩
          refine ⟨⟨⟨hi_tr, hx.symm ▸ hWpos⟩, ?_⟩, hx⟩
          rw [hjCnt_step i, hx, tableOfCnt_succ (hjCnt_lt i) (x, yk) T']
          exact ⟨hTpos, hTdec⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hx
        have htr : i ∈ st'.tracked := (Finset.mem_filter.mp hi).1
        rw [hkeep'] at htr
        have hWp := (Finset.mem_filter.mp htr).2
        rw [hx] at hWp
        exact hWpos hWp
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hx
        have hTeq : tableOfCnt (st'.jointCnt i) N = T' := (Finset.mem_filter.mp hi).2
        rw [hjCnt_step i, hx, tableOfCnt_succ (hjCnt_lt i) (x, yk) T'] at hTeq
        exact hTpos hTeq.1
    rw [hcard_eq, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  -- Term-by-term bound using `roundAlloc_card_sub_le_one`
  have hterm_bd : ∀ (T' : TableSpace X Y N) (x : X),
      |((if 0 < (T' (x, yk)).1 then
          (if 0 < W.prob x yk then
            (((st.tracked.filter (fun i => tableOfCnt (st.jointCnt i) N = decTable T' (x, yk))).filter
                (fun i => xOf i = x)).card : ℝ) / (kappa W) ^ (q_rem + N - (k + 1))
          else 0)
        else 0) -
        (if 0 < (T' (x, yk)).1 then
          dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩ x *
            dsActualVec W U0 P q_rem N m₀ a η γ y k (le_of_lt hk) (decTable T' (x, yk))
        else 0))| ≤ 1 / (kappa W) ^ q_rem := by
    intro T' x
    by_cases hTpos : 0 < (T' (x, yk)).1
    · simp only [hTpos, ↓reduceIte]
      by_cases hWpos : 0 < W.prob x yk
      · simp only [hWpos, ↓reduceIte]
        let T := decTable T' (x, yk)
        let fib := st.tracked.filter (fun i => tableOfCnt (st.jointCnt i) N = T)
        have hlin_eq : dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩ x *
            dsActualVec W U0 P q_rem N m₀ a η γ y k (le_of_lt hk) T =
            ((fib.card : ℝ) * Pj x) / (kappa W) ^ (q_rem + N - (k + 1)) := by
          unfold dsStepCoeff dsActualVec
          dsimp only
          have hWpos' : 0 < W.prob x (y ⟨k, hk⟩) := hWpos
          simp only [hWpos', ↓reduceIte]
          change (kappa W * Pj x) * ((fib.card : ℝ) / (kappa W) ^ (q_rem + N - k)) = _
          rw [hpow_succ]
          field_simp [hκ_pos.ne', hpow_pos.ne']
        have hfib_x : (fib.filter (fun i => xOf i = x)).card =
            (fib.filter (fun i => roundAlloc fib Pj i = x)).card := by
          congr 1; ext i
          simp only [Finset.mem_filter]
          refine and_congr_right fun hi => ?_
          rw [hinput_eq]
          dsimp only
          have hfib_eq : st.tracked.filter (fun i' => st.jointCnt i' = st.jointCnt i) = fib := by
            ext i'
            simp only [fib, Finset.mem_filter]
            refine and_congr_right fun _ => ?_
            have hTi : tableOfCnt (st.jointCnt i) N = T := (Finset.mem_filter.mp hi).2
            rw [← tableOfCnt_eq_iff (fun p => le_of_lt (hjCnt_lt i' p))
              (fun p => le_of_lt (hjCnt_lt i p)), hTi]
          rw [hfib_eq]
        rw [hlin_eq, hfib_x, ← sub_div, abs_div, abs_of_pos hpow_pos]
        have hpow_ge : (kappa W) ^ q_rem ≤ (kappa W) ^ (q_rem + N - (k + 1)) :=
          pow_le_pow_right₀ hκ_ge1 (by omega)
        calc |((fib.filter (fun i => roundAlloc fib Pj i = x)).card : ℝ) - (fib.card : ℝ) * Pj x| /
              (kappa W) ^ (q_rem + N - (k + 1))
            ≤ 1 / (kappa W) ^ (q_rem + N - (k + 1)) :=
              div_le_div_of_nonneg_right (roundAlloc_card_sub_le_one fib Pj x) hpow_pos.le
          _ ≤ 1 / (kappa W) ^ q_rem :=
              div_le_div_of_nonneg_left zero_le_one (pow_pos hκ_pos q_rem) hpow_ge
      · have hcoeff0 : dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩ x = 0 := by
          unfold dsStepCoeff
          have hWpos' : ¬ 0 < W.prob x (y ⟨k, hk⟩) := hWpos
          simp only [hWpos', ↓reduceIte]
        simp only [hWpos, ↓reduceIte, hcoeff0, zero_mul, sub_zero, abs_zero]
        exact div_nonneg zero_le_one (pow_nonneg hκ_pos.le _)
    · simp only [hTpos, ↓reduceIte, sub_zero, abs_zero]
      exact div_nonneg zero_le_one (pow_nonneg hκ_pos.le _)
  -- Sum over `T'` and `x`
  calc ∑ T' : TableSpace X Y N,
        |dsActualVec W U0 P q_rem N m₀ a η γ y (k + 1) hk T' -
          dsLinOp (dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩) yk
            (dsActualVec W U0 P q_rem N m₀ a η γ y k (le_of_lt hk)) T'|
      ≤ ∑ T' : TableSpace X Y N, ∑ x : X, (1 / (kappa W) ^ q_rem) := by
        refine Finset.sum_le_sum fun T' _ => ?_
        rw [hact_decomp T']
        unfold dsLinOp
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hterm_bd T' x)
    _ = ((Fintype.card (TableSpace X Y N) : ℝ) * (Fintype.card X : ℝ)) / (kappa W) ^ q_rem := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ = dsStepErr W q_rem N := by
        unfold dsStepErr
        have hcard : Fintype.card (TableSpace X Y N) = (N + 1) ^ (Fintype.card X * Fintype.card Y) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
        rw [hcard]
        push_cast
        ring

/-- Linear-model type-count vector `w^(k)` (`w^(0) = v^(0)`, `w^(k+1) = T_k w^(k)`). -/
noncomputable def dsLinearVec {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) : (k : ℕ) → k ≤ N → TableSpace X Y N → ℝ
  | 0, hk => dsActualVec W U0 P q_rem N m₀ a η γ y 0 hk
  | k + 1, hk =>
      dsLinOp (dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩) (y ⟨k, hk⟩)
        (dsLinearVec W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk))

/-- Exact path-sum representation of `dsLinearVec` as `s₀` times a weighted sum over `Fin k → X`. -/
lemma dsLinearVec_eq_sum_paths {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) (hs0_ge : a ≤ (m₀ : ℝ) / (kappa W) ^ (q_rem + N)) :
    ∀ (k : ℕ) (hk : k ≤ N) (T : TableSpace X Y N),
      open Classical in
      dsLinearVec W U0 P q_rem N m₀ a η γ y k hk T =
        ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) *
          ∑ xs : Fin k → X,
            if tableOfCnt (jointCount xs (prefixLenNat y k hk)) N = T then
              ∏ j : Fin k, dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (xs j)
            else 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro hk T
    unfold dsLinearVec dsActualVec
    dsimp only
    rw [dsStateAt_zero, dsInitState_of_ge W q_rem N m₀ a η hs0_ge, Nat.sub_zero]
    have hsum0 : (∑ xs : Fin 0 → X,
        if tableOfCnt (jointCount xs (prefixLenNat y 0 hk)) N = T then
          (∏ j : Fin 0, dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (xs j))
        else 0) = if zeroTable N = T then 1 else 0 := by
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → X)]
      · have hcnt0 : jointCount (Fin.elim0 : Fin 0 → X) (prefixLenNat y 0 hk) = fun _ => 0 := by
          funext p; simp [jointCount]
        simp [hcnt0, tableOfCnt_zero]
      · intro xs _ hne; exact (hne (funext fun i => Fin.elim0 i)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum0]
    dsimp only
    by_cases hT : zeroTable N = T
    · simp only [← hT, tableOfCnt_zero, ↓reduceIte, Finset.filter_true,
        Finset.card_univ, Fintype.card_fin, mul_one]
    · have hemp : Finset.univ.filter (fun _ : Fin m₀ => tableOfCnt (fun _ : X × Y => 0) N = T) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro _ _; rw [tableOfCnt_zero]; exact hT
      rw [hemp]
      simp [hT]
  | succ k ih =>
    intro hk T'
    unfold dsLinearVec dsLinOp
    -- Rewrite RHS using `(Fin (k + 1) → X) ≃ (Fin k → X) × X` via `snocSeq`
    let e : (Fin (k + 1) → X) ≃ (Fin k → X) × X :=
      { toFun := fun xs => (fun i => xs i.castSucc, xs (Fin.last k))
        invFun := fun p => snocSeq p.1 p.2
        left_inv := fun xs => by
          funext i; refine Fin.lastCases ?_ ?_ i
          · exact snocSeq_last _ _
          · intro j; exact snocSeq_castSucc _ _ j
        right_inv := fun ⟨xs, x⟩ => by
          ext i
          · exact snocSeq_castSucc xs x i
          · exact snocSeq_last xs x }
    symm
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hstep_cnt : ∀ xs : Fin k → X,
        jointCount (snocSeq xs x) (prefixLenNat y (k + 1) hk) =
        fun p => jointCount xs (prefixLenNat y k (Nat.le_of_succ_le hk)) p +
          if p = (x, y ⟨k, hk⟩) then 1 else 0 := by
      intro xs
      funext p
      unfold jointCount
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : snocSeq xs x j.castSucc = xs j := snocSeq_castSucc xs x j
        have h2 : prefixLenNat y (k + 1) hk j.castSucc =
            prefixLenNat y k (Nat.le_of_succ_le hk) j := rfl
        rw [h1, h2]
      · have h1 : snocSeq xs x (Fin.last k) = x := snocSeq_last xs x
        have h2 : prefixLenNat y (k + 1) hk (Fin.last k) = y ⟨k, hk⟩ := rfl
        rw [h1, h2]
        by_cases hcond : x = p.1 ∧ y ⟨k, hk⟩ = p.2
        · have hp : p = (x, y ⟨k, hk⟩) := Prod.ext hcond.1.symm hcond.2.symm
          rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim), ite_eq_left_iff.mpr (fun h => (h hp).elim)]
        · have hp : p ≠ (x, y ⟨k, hk⟩) := fun heq =>
            hcond ⟨(congr_arg Prod.fst heq).symm, (congr_arg Prod.snd heq).symm⟩
          rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim), ite_eq_right_iff.mpr (fun h => (hp h).elim)]
    have hprod_snoc : ∀ xs : Fin k → X,
        (∏ j : Fin (k + 1), dsStepCoeff W U0 P q_rem N m₀ a η γ y
          ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (snocSeq xs x j)) =
        (∏ j : Fin k, dsStepCoeff W U0 P q_rem N m₀ a η γ y
          ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ (xs j)) *
        dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩ x := by
      intro xs
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [snocSeq_castSucc]
        rfl
      · rw [snocSeq_last]
        rfl
    have hlt_cnt : ∀ (xs : Fin k → X) (p : X × Y),
        jointCount xs (prefixLenNat y k (Nat.le_of_succ_le hk)) p < N := fun xs p =>
      lt_of_le_of_lt (jointCount_le xs _ p) hk
    dsimp only [e, Equiv.coe_fn_symm_mk]
    by_cases hTpos : 0 < (T' (x, y ⟨k, hk⟩)).1
    · simp only [hTpos, ↓reduceIte]
      rw [ih (Nat.le_of_succ_le hk) (decTable T' (x, y ⟨k, hk⟩))]
      have hterm : ∀ xs : Fin k → X,
          (if tableOfCnt (jointCount (snocSeq xs x) (prefixLenNat y (k + 1) hk)) N = T' then
            ∏ j : Fin (k + 1), dsStepCoeff W U0 P q_rem N m₀ a η γ y
              ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (snocSeq xs x j)
          else 0) =
          dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩ x *
            (if tableOfCnt (jointCount xs (prefixLenNat y k (Nat.le_of_succ_le hk))) N =
                decTable T' (x, y ⟨k, hk⟩) then
              ∏ j : Fin k, dsStepCoeff W U0 P q_rem N m₀ a η γ y
                ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ (xs j)
            else 0) := by
        intro xs
        simp only [hstep_cnt xs, tableOfCnt_succ (hlt_cnt xs) (x, y ⟨k, hk⟩) T', hTpos, true_and,
          hprod_snoc xs]
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    · simp only [hTpos, ↓reduceIte]
      have hzero : ∀ xs : Fin k → X,
          (if tableOfCnt (jointCount (snocSeq xs x) (prefixLenNat y (k + 1) hk)) N = T' then
            ∏ j : Fin (k + 1), dsStepCoeff W U0 P q_rem N m₀ a η γ y
              ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (snocSeq xs x j)
          else 0) = 0 := by
        intro xs
        simp only [hstep_cnt xs, tableOfCnt_succ (hlt_cnt xs) (x, y ⟨k, hk⟩) T', hTpos, false_and,
          ↓reduceIte]
      simp [hzero]

/-- Telescoping product bound `∏_{k₀ ≤ r < k₁} F_r ≤ (s_{k₁} / s_{k₀}) * exp((k₁ - k₀) e_step / a)`
    using `RateChecks.Boundary.propagation_ratio`. -/
lemma dsProd_factor_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 : Simplex X) {P : Simplex X} (hP : P ∈ coreBalancedInputs W)
    (q_rem N m₀ : ℕ) {M a η γ : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hη : 0 < η) (hγ : 0 < γ)
    (hγk : γ * kappa W ≤ 1 / 2)
    (hCatch4 : 2 * γ * kappa W * ((1 + η) * M) ≤ a / 2)
    (hNe : (N : ℝ) * dsStepErr W q_rem N ≤ η * a / 4)
    (hs0_le : (m₀ : ℝ) / (kappa W) ^ (q_rem + N) ≤ M)
    (y : Fin N → Y) (hord : ∀ t : Fin N, y t ∈ activeOptimalOutputs W)
    (hne_N : (dsRunState W U0 P q_rem N m₀ a η γ N y).tracked.Nonempty) :
    ∀ (k₀ m : ℕ) (hkm : k₀ + m ≤ N),
      (∏ j : Fin m, ∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k₀ + j.1, by omega⟩ x) ≤
        (dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) hkm /
          dsNormCount W U0 P q_rem N m₀ a η γ y k₀ (by omega)) *
        Real.exp ((m : ℝ) * dsStepErr W q_rem N / a) := by
  obtain ⟨hinv, hstep⟩ := dsStateAt_ordinary_invariants W U0 hP q_rem N m₀ hM ha hη hγ
    hγk hCatch4 hNe hs0_le y le_rfl hord hne_N
  intro k₀ m
  induction m with
  | zero =>
    intro hkm
    have hs_pos : 0 < dsNormCount W U0 P q_rem N m₀ a η γ y k₀ (by omega) :=
      lt_of_lt_of_le ha (hinv k₀ (by omega)).2.2.2.1
    simp [div_self hs_pos.ne']
  | succ m ih =>
    intro hkm
    have hlt : k₀ + m < N := by omega
    have hih := ih (by omega)
    rw [Fin.prod_univ_castSucc]
    have hF_step : (∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k₀ + m, hlt⟩ x) ≤
        (dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m + 1) hkm /
          dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega)) *
        Real.exp (dsStepErr W q_rem N / a) := by
      rw [sum_dsStepCoeff]
      have hs_cur_ge : a ≤ dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega) :=
        (hinv (k₀ + m) (by omega)).2.2.2.1
      have hs_cur_pos : 0 < dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega) :=
        lt_of_lt_of_le ha hs_cur_ge
      have hs_next_ge : a ≤ dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m + 1) hkm :=
        (hinv (k₀ + m + 1) hkm).2.2.2.1
      have herr := (hstep (k₀ + m) hlt).2.2.1
      have hFs_le : kappa W * colLoad W (dsStepSimplex P γ
          (dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega))
          (dsStateAt W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega)).reserve) (y ⟨k₀ + m, hlt⟩) *
          dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega) ≤
          dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m + 1) hkm + 4 * (dsStepErr W q_rem N / 4) := by
        linarith [(abs_le.mp herr).1]
      have hprop := RateChecks.Boundary.propagation_ratio ha
        (div_nonneg (dsStepErr_nonneg W q_rem N) (by norm_num))
        hs_cur_pos hs_next_ge hFs_le
      have hratio_nn : 0 ≤ dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m + 1) hkm /
          dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega) :=
        div_nonneg (ha.le.trans hs_next_ge) hs_cur_pos.le
      have hexp : 1 + 4 * (dsStepErr W q_rem N / 4) / a ≤ Real.exp (dsStepErr W q_rem N / a) := by
        have hEq : 1 + 4 * (dsStepErr W q_rem N / 4) / a = dsStepErr W q_rem N / a + 1 := by ring
        rw [hEq]
        exact Real.add_one_le_exp _
      exact hprop.trans (mul_le_mul_of_nonneg_left hexp hratio_nn)
    have hprod_nn : 0 ≤ ∏ j : Fin m, ∑ x : X,
        dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k₀ + j.1, by omega⟩ x :=
      Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun x _ => dsStepCoeff_nonneg _ _ _ _ _ _ _ _ _ _ _ _
    have hF_nn : 0 ≤ ∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k₀ + m, hlt⟩ x :=
      Finset.sum_nonneg fun x _ => dsStepCoeff_nonneg _ _ _ _ _ _ _ _ _ _ _ _
    have hmul := mul_le_mul hih hF_step hF_nn
      (mul_nonneg (div_nonneg (ha.le.trans (hinv (k₀ + m) (by omega)).2.2.2.1)
        (lt_of_lt_of_le ha (hinv k₀ (by omega)).2.2.2.1).le) (Real.exp_pos _).le)
    have hs_mid_pos : 0 < dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega) :=
      lt_of_lt_of_le ha (hinv (k₀ + m) (by omega)).2.2.2.1
    have hcomb :
        (dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega) /
          dsNormCount W U0 P q_rem N m₀ a η γ y k₀ (by omega)) *
        Real.exp ((m : ℝ) * dsStepErr W q_rem N / a) *
        ((dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m + 1) hkm /
          dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega)) *
        Real.exp (dsStepErr W q_rem N / a)) =
        (dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + (m + 1)) hkm /
          dsNormCount W U0 P q_rem N m₀ a η γ y k₀ (by omega)) *
        Real.exp (((m + 1 : ℕ) : ℝ) * dsStepErr W q_rem N / a) := by
      have hdiv_cancel :
          (dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega) /
            dsNormCount W U0 P q_rem N m₀ a η γ y k₀ (by omega)) *
          (dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m + 1) hkm /
            dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega)) =
          dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + (m + 1)) hkm /
            dsNormCount W U0 P q_rem N m₀ a η γ y k₀ (by omega) := by
        change (dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega) /
            dsNormCount W U0 P q_rem N m₀ a η γ y k₀ (by omega)) *
          (dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m + 1) hkm /
            dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega)) =
          dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m + 1) hkm /
            dsNormCount W U0 P q_rem N m₀ a η γ y k₀ (by omega)
        field_simp [hs_mid_pos.ne']
      have hexp_add : Real.exp ((m : ℝ) * dsStepErr W q_rem N / a) * Real.exp (dsStepErr W q_rem N / a) =
          Real.exp (((m + 1 : ℕ) : ℝ) * dsStepErr W q_rem N / a) := by
        rw [← Real.exp_add]
        congr 1; push_cast; ring
      calc _ = ((dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega) /
              dsNormCount W U0 P q_rem N m₀ a η γ y k₀ (by omega)) *
            (dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m + 1) hkm /
              dsNormCount W U0 P q_rem N m₀ a η γ y (k₀ + m) (by omega))) *
            (Real.exp ((m : ℝ) * dsStepErr W q_rem N / a) * Real.exp (dsStepErr W q_rem N / a)) := by ring
        _ = _ := by rw [hdiv_cancel, hexp_add]
    have hprod_eq : (∏ i : Fin m, ∑ x : X,
          dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k₀ + i.castSucc.1, by omega⟩ x) *
        (∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k₀ + (Fin.last m).1, by omega⟩ x) =
        (∏ j : Fin m, ∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k₀ + j.1, by omega⟩ x) *
        (∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k₀ + m, hlt⟩ x) := rfl
    rw [hprod_eq]
    linarith

/-- Global `ℓ₁` perturbation bound between the actual type vector `v^(N)` and the linear model `w^(N)`:
    `‖v^(N) - w^(N)‖₁ ≤ 3 * ((1 + η) * M) / a * (N * dsStepErr W q_rem N)`. -/
lemma dsActualVec_sub_linearVec_l1 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 : Simplex X) {P : Simplex X} (hP : P ∈ coreBalancedInputs W)
    (q_rem N m₀ : ℕ) {M a η γ : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hη : 0 < η) (hγ : 0 < γ)
    (hγk : γ * kappa W ≤ 1 / 2)
    (hCatch4 : 2 * γ * kappa W * ((1 + η) * M) ≤ a / 2)
    (hNe_eta : (N : ℝ) * dsStepErr W q_rem N ≤ η * a / 4)
    (hNe_a : (N : ℝ) * dsStepErr W q_rem N ≤ a)
    (hs0_le : (m₀ : ℝ) / (kappa W) ^ (q_rem + N) ≤ M)
    (y : Fin N → Y) (hord : ∀ t : Fin N, y t ∈ activeOptimalOutputs W)
    (hne_N : (dsRunState W U0 P q_rem N m₀ a η γ N y).tracked.Nonempty) :
    open Classical in
    ∑ T : TableSpace X Y N,
      |dsActualVec W U0 P q_rem N m₀ a η γ y N le_rfl T -
        dsLinearVec W U0 P q_rem N m₀ a η γ y N le_rfl T| ≤
      3 * ((1 + η) * M) / a * ((N : ℝ) * dsStepErr W q_rem N) := by
  classical
  obtain ⟨hinv, _⟩ := dsStateAt_ordinary_invariants W U0 hP q_rem N m₀ hM ha hη hγ
    hγk hCatch4 hNe_eta hs0_le y le_rfl hord hne_N
  let F : Fin N → ℝ := fun j => ∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y j x
  have hF_nn : ∀ j : Fin N, 0 ≤ F j := fun j =>
    Finset.sum_nonneg fun x _ => dsStepCoeff_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  -- Step 1: exact inductive perturbation sum
  have hind : ∀ (k : ℕ) (hk : k ≤ N),
      ∑ T : TableSpace X Y N,
        |dsActualVec W U0 P q_rem N m₀ a η γ y k hk T -
          dsLinearVec W U0 P q_rem N m₀ a η γ y k hk T| ≤
      ∑ j : Fin k,
        (∏ r : Fin (k - (j.1 + 1)), F ⟨j.1 + 1 + r.1, by omega⟩) * dsStepErr W q_rem N := by
    intro k
    induction k with
    | zero => intro hk; simp [dsLinearVec]
    | succ k ih =>
      intro hk
      have hne_k := (hinv k (Nat.le_of_succ_le hk)).1
      have hnotJ_k := (hinv k (Nat.le_of_succ_le hk)).2.2.1
      have hho_next := (hinv (k + 1) hk).2.1
      have hkeep_k : (dsStateAt W U0 P q_rem N m₀ a η γ y (k + 1) hk).tracked =
          (dsStateAt W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk)).tracked.filter (fun i =>
            0 < W.prob (dsStepInput W U0 P q_rem N m₀ γ k
              (dsStateAt W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk)) i) (y ⟨k, hk⟩)) := by
        have hpart := (dsNextState_partition W U0 P q_rem N m₀ a γ k
          (dsStateAt W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk)) (y ⟨k, hk⟩)).1
        change (dsStateAt W U0 P q_rem N m₀ a η γ y (k + 1) hk).tracked ∪
          (dsStateAt W U0 P q_rem N m₀ a η γ y (k + 1) hk).handover = _ at hpart
        rw [hho_next, Finset.union_empty] at hpart
        exact hpart
      have hstep_err := dsActualVec_step_l1_err W U0 P q_rem N m₀ a η γ y hk hne_k hnotJ_k hkeep_k
      have hop_err := dsLinOp_l1_le (dsStepCoeff_nonneg W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩) (y ⟨k, hk⟩)
        (fun T => dsActualVec W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk) T -
          dsLinearVec W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk) T)
      have htri : ∑ T : TableSpace X Y N,
          |dsActualVec W U0 P q_rem N m₀ a η γ y (k + 1) hk T -
            dsLinearVec W U0 P q_rem N m₀ a η γ y (k + 1) hk T| ≤
          (∑ T : TableSpace X Y N,
            |dsActualVec W U0 P q_rem N m₀ a η γ y (k + 1) hk T -
              dsLinOp (dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩) (y ⟨k, hk⟩)
                (dsActualVec W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk)) T|) +
          (∑ T : TableSpace X Y N,
            |dsLinOp (dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩) (y ⟨k, hk⟩)
              (fun T₀ => dsActualVec W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk) T₀ -
                dsLinearVec W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk) T₀) T|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun T _ => ?_
        rw [dsLinOp_sub]
        change |dsActualVec W U0 P q_rem N m₀ a η γ y (k + 1) hk T -
          dsLinOp (dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨k, hk⟩) (y ⟨k, hk⟩)
            (dsLinearVec W U0 P q_rem N m₀ a η γ y k (Nat.le_of_succ_le hk)) T| ≤ _
        exact abs_sub_le _ _ _
      have hcomb : ∑ T : TableSpace X Y N,
          |dsActualVec W U0 P q_rem N m₀ a η γ y (k + 1) hk T -
            dsLinearVec W U0 P q_rem N m₀ a η γ y (k + 1) hk T| ≤
          dsStepErr W q_rem N +
          F ⟨k, hk⟩ * ∑ j : Fin k,
            (∏ r : Fin (k - (j.1 + 1)), F ⟨j.1 + 1 + r.1, by omega⟩) * dsStepErr W q_rem N := by
        have hih := ih (Nat.le_of_succ_le hk)
        have h2 := hop_err.trans (mul_le_mul_of_nonneg_left hih (hF_nn ⟨k, hk⟩))
        linarith
      have hrhs_eq : dsStepErr W q_rem N +
          F ⟨k, hk⟩ * ∑ j : Fin k,
            (∏ r : Fin (k - (j.1 + 1)), F ⟨j.1 + 1 + r.1, by omega⟩) * dsStepErr W q_rem N =
          ∑ j : Fin (k + 1),
            (∏ r : Fin (k + 1 - (j.1 + 1)), F ⟨j.1 + 1 + r.1, by omega⟩) * dsStepErr W q_rem N := by
        rw [Fin.sum_univ_castSucc, Finset.mul_sum, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : k + 1 - (j.1 + 1) = (k - (j.1 + 1)) + 1 := by omega
          have hprod_eq : ∀ (m : ℕ) (hm : m = (k - (j.1 + 1)) + 1),
              (∏ r : Fin m, F ⟨j.1 + 1 + r.1, by omega⟩) =
              (∏ r : Fin (k - (j.1 + 1)), F ⟨j.1 + 1 + r.1, by omega⟩) * F ⟨k, hk⟩ := by
            intro m hm; subst hm
            rw [Fin.prod_univ_castSucc]
            congr 1
            have hidx : j.1 + 1 + (Fin.last (k - (j.1 + 1))).1 = k := by
              rw [Fin.val_last]; omega
            congr 1; exact Fin.ext hidx
          simp only [Fin.val_castSucc]
          rw [hprod_eq (k + 1 - (j.1 + 1)) hsub]
          ring
        · have hsub : k + 1 - ((Fin.last k).1 + 1) = 0 := by simp
          have hprod0 : ∀ (m : ℕ) (hm : m = 0),
              (∏ r : Fin m, F ⟨(Fin.last k).1 + 1 + r.1, by omega⟩) = 1 := by
            intro m hm; subst hm; simp
          rw [hprod0 _ hsub, one_mul]
      linarith
  -- Step 2: bound each tail product `∏_{r ≥ j+1} F_r ≤ 3 * (1 + η) * M / a`
  have hexp_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have htail_bd : ∀ j : Fin N,
      (∏ r : Fin (N - (j.1 + 1)), F ⟨j.1 + 1 + r.1, by omega⟩) ≤ 3 * ((1 + η) * M) / a := by
    intro j
    have hprod := dsProd_factor_le W U0 hP q_rem N m₀ hM ha hη hγ hγk hCatch4 hNe_eta hs0_le
      y hord hne_N (j.1 + 1) (N - (j.1 + 1)) (by omega)
    have hidxN : dsNormCount W U0 P q_rem N m₀ a η γ y (j.1 + 1 + (N - (j.1 + 1))) (by omega) ≤
        (1 + η) * M := by
      have hstock := (hinv (j.1 + 1 + (N - (j.1 + 1))) (by omega)).2.2.2.2.2.2.2
      have hZb_nn : 0 ≤ ∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y
          (j.1 + 1 + (N - (j.1 + 1))) (by omega)).reserve x :=
        Finset.sum_nonneg fun x _ => ((hinv (j.1 + 1 + (N - (j.1 + 1))) (by omega)).2.2.2.2.1 x).le
      linarith
    have hs_ge_a : a ≤ dsNormCount W U0 P q_rem N m₀ a η γ y (j.1 + 1) (by omega) :=
      (hinv (j.1 + 1) (by omega)).2.2.2.1
    have hratio : dsNormCount W U0 P q_rem N m₀ a η γ y (j.1 + 1 + (N - (j.1 + 1))) (by omega) /
        dsNormCount W U0 P q_rem N m₀ a η γ y (j.1 + 1) (by omega) ≤ ((1 + η) * M) / a := by
      have h1 : dsNormCount W U0 P q_rem N m₀ a η γ y (j.1 + 1 + (N - (j.1 + 1))) (by omega) /
          dsNormCount W U0 P q_rem N m₀ a η γ y (j.1 + 1) (by omega) ≤
          ((1 + η) * M) / dsNormCount W U0 P q_rem N m₀ a η γ y (j.1 + 1) (by omega) :=
        div_le_div_of_nonneg_right hidxN (ha.le.trans hs_ge_a)
      have h2 : ((1 + η) * M) / dsNormCount W U0 P q_rem N m₀ a η γ y (j.1 + 1) (by omega) ≤
          ((1 + η) * M) / a :=
        div_le_div_of_nonneg_left (by positivity) ha hs_ge_a
      exact h1.trans h2
    have hexp_le : Real.exp (((N - (j.1 + 1) : ℕ) : ℝ) * dsStepErr W q_rem N / a) ≤ 3 := by
      have hle1 : ((N - (j.1 + 1) : ℕ) : ℝ) * dsStepErr W q_rem N / a ≤ 1 := by
        rw [div_le_one ha]
        have hNle : ((N - (j.1 + 1) : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
        exact (mul_le_mul_of_nonneg_right hNle (dsStepErr_nonneg W q_rem N)).trans hNe_a
      exact (Real.exp_le_exp.mpr hle1).trans hexp_le3
    calc (∏ r : Fin (N - (j.1 + 1)), F ⟨j.1 + 1 + r.1, by omega⟩)
        ≤ (dsNormCount W U0 P q_rem N m₀ a η γ y (j.1 + 1 + (N - (j.1 + 1))) (by omega) /
            dsNormCount W U0 P q_rem N m₀ a η γ y (j.1 + 1) (by omega)) *
          Real.exp (((N - (j.1 + 1) : ℕ) : ℝ) * dsStepErr W q_rem N / a) := hprod
      _ ≤ (((1 + η) * M) / a) * 3 := mul_le_mul hratio hexp_le (Real.exp_pos _).le (by positivity)
      _ = 3 * ((1 + η) * M) / a := by ring
  calc ∑ T : TableSpace X Y N,
        |dsActualVec W U0 P q_rem N m₀ a η γ y N le_rfl T -
          dsLinearVec W U0 P q_rem N m₀ a η γ y N le_rfl T|
      ≤ ∑ j : Fin N,
          (∏ r : Fin (N - (j.1 + 1)), F ⟨j.1 + 1 + r.1, by omega⟩) * dsStepErr W q_rem N :=
        hind N le_rfl
    _ ≤ ∑ _j : Fin N, (3 * ((1 + η) * M) / a * dsStepErr W q_rem N) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (htail_bd j) (dsStepErr_nonneg W q_rem N)
    _ = 3 * ((1 + η) * M) / a * ((N : ℝ) * dsStepErr W q_rem N) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Expected joint-type frequency `μ_{x, y'}` under the independent linear-model draws `a_{j,·} / F_j`. -/
noncomputable def dsExpectedJoint {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ : ℝ)
    (y : Fin N → Y) (p : X × Y) : ℝ :=
  open Classical in
  (∑ j : Fin N, if y j = p.2 then
    dsStepCoeff W U0 P q_rem N m₀ a η γ y j p.1 /
      (∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y j x)
  else 0) / (N : ℝ)

/-- Exceptional-type predicate at tolerance `tol = δ_I / 3` (`DS` §4). -/
def dsIsExceptTable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ δ_I : ℝ)
    (y : Fin N → Y) (T : TableSpace X Y N) : Prop :=
  ∃ p : X × Y, δ_I / 3 < |((T p).1 : ℝ) / (N : ℝ) - dsExpectedJoint W U0 P q_rem N m₀ a η γ y p|

/-- **§4 Mean-to-empirical-target bound**:
    `|μ(x, y') - κ P(x) Θ(y') 1_{W(y'|x) > 0}| ≤ 8 γ κ² (1 + η) M / a`. -/
lemma dsExpectedJoint_sub_empTarget {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 : Simplex X) {P : Simplex X} (hP : P ∈ coreBalancedInputs W)
    (q_rem N m₀ : ℕ) (hN : 0 < N) {M a η γ : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hη : 0 < η) (hγ : 0 < γ)
    (hγk : γ * kappa W ≤ 1 / 2)
    (hCatch4 : 2 * γ * kappa W * ((1 + η) * M) ≤ a / 2)
    (hNe : (N : ℝ) * dsStepErr W q_rem N ≤ η * a / 4)
    (hs0_le : (m₀ : ℝ) / (kappa W) ^ (q_rem + N) ≤ M)
    (y : Fin N → Y) (hord : ∀ t : Fin N, y t ∈ activeOptimalOutputs W)
    (hne_N : (dsRunState W U0 P q_rem N m₀ a η γ N y).tracked.Nonempty) (p : X × Y) :
    open Classical in
    |dsExpectedJoint W U0 P q_rem N m₀ a η γ y p -
      (if 0 < W.prob p.1 p.2 then kappa W * P p.1 * empOutputDist hN y p.2 else 0)| ≤
      8 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ_ge1 : 1 ≤ kappa W := one_le_kappa W
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hinv, hstep⟩ := dsStateAt_ordinary_invariants W U0 hP q_rem N m₀ hM ha hη hγ
    hγk hCatch4 hNe hs0_le y le_rfl hord hne_N
  by_cases hWp : 0 < W.prob p.1 p.2
  · simp only [hWp, ↓reduceIte]
    have htarget : kappa W * P p.1 * empOutputDist hN y p.2 =
        (∑ j : Fin N, if y j = p.2 then kappa W * P p.1 else 0) / (N : ℝ) := by
      rw [empOutputDist_apply hN y p.2, ← mul_div_assoc, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [htarget]
    unfold dsExpectedJoint
    rw [← sub_div, abs_div, abs_of_pos hNpos, ← Finset.sum_sub_distrib]
    have hstep_bd : ∀ j : Fin N,
        |(if y j = p.2 then
            dsStepCoeff W U0 P q_rem N m₀ a η γ y j p.1 /
              (∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y j x)
          else 0) -
          (if y j = p.2 then kappa W * P p.1 else 0)| ≤
        8 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a := by
      intro j
      by_cases hyj : y j = p.2
      · simp only [hyj, ↓reduceIte]
        let st := dsStateAt W U0 P q_rem N m₀ a η γ y j.1 (le_of_lt j.2)
        let s := dsNormCount W U0 P q_rem N m₀ a η γ y j.1 (le_of_lt j.2)
        let Pj := dsStepSimplex P γ s st.reserve
        let Fj := kappa W * colLoad W Pj (y j)
        have hF_eq : ∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y j x = Fj :=
          sum_dsStepCoeff W U0 P q_rem N m₀ a η γ y j
        have ha_eq : dsStepCoeff W U0 P q_rem N m₀ a η γ y j p.1 = kappa W * Pj p.1 := by
          unfold dsStepCoeff
          have hWp' : 0 < W.prob p.1 (y j) := by rwa [hyj]
          simp [hWp', st, s, Pj]
        have hF_ge : 1 / 2 ≤ Fj := (hstep j.1 j.2).1
        have hF_pos : 0 < Fj := by linarith
        have hs_ge_a : a ≤ s := (hinv j.1 (le_of_lt j.2)).2.2.2.1
        have hs_pos : 0 < s := lt_of_lt_of_le ha hs_ge_a
        have hZb_le : ∑ x : X, st.reserve x ≤ (1 + η) * M := by
          linarith [(hinv j.1 (le_of_lt j.2)).2.2.2.2.2.2.2, hs_pos]
        have hγZ_le : γ * (∑ x : X, st.reserve x) ≤ s := by
          have h1 := mul_le_mul_of_nonneg_left hZb_le hγ.le
          have h2 : γ * ((1 + η) * M) ≤ γ * kappa W * ((1 + η) * M) := by
            have hnn : 0 ≤ γ * ((1 + η) * M) := by positivity
            nlinarith [hκ_ge1]
          linarith [hCatch4, hs_ge_a]
        have hz_nn : ∀ x : X, 0 ≤ st.reserve x := fun x => ((hinv j.1 (le_of_lt j.2)).2.2.2.2.1 x).le
        have hP_diff : |Pj p.1 - P p.1| ≤ 2 * γ * ((1 + η) * M) / a := by
          have h1 : |Pj p.1 - P p.1| ≤ ∑ x : X, |Pj x - P x| :=
            Finset.single_le_sum (f := fun x : X => |Pj x - P x|)
              (fun x _ => abs_nonneg _) (Finset.mem_univ p.1)
          have h2 := dsStepSimplex_l1_sub P hs_pos hγ.le hγZ_le hz_nn
          have h3 : 2 * γ * (∑ x : X, st.reserve x) / s ≤ 2 * γ * ((1 + η) * M) / a := by
            have ha1 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hZb_le (by positivity : 0 ≤ 2 * γ)) hs_pos.le
            have ha2 := div_le_div_of_nonneg_left
              (by positivity : 0 ≤ 2 * γ * ((1 + η) * M)) ha hs_ge_a
            exact ha1.trans ha2
          exact h1.trans (h2.trans h3)
        have hF_diff : |Fj - 1| ≤ 2 * γ * kappa W * ((1 + η) * M) / a := by
          have h1 := dsStepSimplex_factor_sub_one W hP hs_pos hγ.le hγZ_le hz_nn (hord j)
          have ha1 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hZb_le (by positivity : 0 ≤ 2 * γ * kappa W)) hs_pos.le
          have ha2 := div_le_div_of_nonneg_left
            (by positivity : 0 ≤ 2 * γ * kappa W * ((1 + η) * M)) ha hs_ge_a
          exact h1.trans (ha1.trans ha2)
        rw [hF_eq, ha_eq]
        have hnum : kappa W * Pj p.1 / Fj - kappa W * P p.1 =
            (kappa W * (Pj p.1 - P p.1) - (Fj - 1) * (kappa W * P p.1)) / Fj := by
          field_simp [hF_pos.ne']; ring
        rw [hnum, abs_div, abs_of_pos hF_pos]
        have hnum_bd : |kappa W * (Pj p.1 - P p.1) - (Fj - 1) * (kappa W * P p.1)| ≤
            4 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a := by
          have ht1 : |kappa W * (Pj p.1 - P p.1)| ≤ 2 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a := by
            rw [abs_mul, abs_of_pos hκ_pos]
            have h1 := mul_le_mul_of_nonneg_left hP_diff hκ_pos.le
            have h2 : kappa W * (2 * γ * ((1 + η) * M) / a) ≤
                2 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a := by
              have hnn : 0 ≤ 2 * γ * kappa W * ((1 + η) * M) / a := by positivity
              have hEq1 : kappa W * (2 * γ * ((1 + η) * M) / a) =
                  1 * (2 * γ * kappa W * ((1 + η) * M) / a) := by ring
              have hEq2 : 2 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a =
                  kappa W * (2 * γ * kappa W * ((1 + η) * M) / a) := by ring
              rw [hEq1, hEq2]
              exact mul_le_mul_of_nonneg_right hκ_ge1 hnn
            exact h1.trans h2
          have ht2 : |(Fj - 1) * (kappa W * P p.1)| ≤ 2 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hκ_pos.le (P.nonneg p.1))]
            have hP_le : kappa W * P p.1 ≤ kappa W := by
              have h1 := mul_le_mul_of_nonneg_left (P.le_one p.1) hκ_pos.le
              linarith
            calc |Fj - 1| * (kappa W * P p.1)
                ≤ (2 * γ * kappa W * ((1 + η) * M) / a) * kappa W :=
                  mul_le_mul hF_diff hP_le (mul_nonneg hκ_pos.le (P.nonneg p.1)) (by positivity)
              _ = 2 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a := by ring
          calc |kappa W * (Pj p.1 - P p.1) - (Fj - 1) * (kappa W * P p.1)|
              ≤ |kappa W * (Pj p.1 - P p.1)| + |(Fj - 1) * (kappa W * P p.1)| := abs_sub _ _
            _ ≤ 2 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a +
                2 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a := add_le_add ht1 ht2
            _ = 4 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a := by ring
        calc |kappa W * (Pj p.1 - P p.1) - (Fj - 1) * (kappa W * P p.1)| / Fj
            ≤ (4 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a) / (1 / 2) := by
              have h1 := div_le_div_of_nonneg_right hnum_bd hF_pos.le
              have h2 := div_le_div_of_nonneg_left
                (by positivity : 0 ≤ 4 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a)
                (by norm_num : (0 : ℝ) < 1 / 2) hF_ge
              exact h1.trans h2
          _ = 8 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a := by ring
      · simp only [hyj, ↓reduceIte, sub_self, abs_zero]
        positivity
    calc |∑ j : Fin N, ((if y j = p.2 then
            dsStepCoeff W U0 P q_rem N m₀ a η γ y j p.1 /
              (∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y j x)
          else 0) -
          (if y j = p.2 then kappa W * P p.1 else 0))| / (N : ℝ)
        ≤ (∑ j : Fin N, |(if y j = p.2 then
            dsStepCoeff W U0 P q_rem N m₀ a η γ y j p.1 /
              (∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y j x)
          else 0) -
          (if y j = p.2 then kappa W * P p.1 else 0)|) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNpos.le
      _ ≤ (∑ _j : Fin N, (8 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hstep_bd j) hNpos.le
      _ = 8 * γ * (kappa W) ^ 2 * ((1 + η) * M) / a := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hNpos.ne']
  · simp only [hWp, ↓reduceIte, sub_zero]
    have hzero : dsExpectedJoint W U0 P q_rem N m₀ a η γ y p = 0 := by
      unfold dsExpectedJoint
      have hterm : ∀ j : Fin N, (if y j = p.2 then
          dsStepCoeff W U0 P q_rem N m₀ a η γ y j p.1 /
            (∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y j x)
        else 0) = 0 := by
        intro j
        split_ifs with hyj
        · have ha0 : dsStepCoeff W U0 P q_rem N m₀ a η γ y j p.1 = 0 := by
            unfold dsStepCoeff; rw [hyj]; simp [hWp]
          rw [ha0, zero_div]
        · rfl
      simp [hterm]
    rw [hzero, abs_zero]
    positivity

/-- **§4 Chebyshev + Operator Perturbation Exception Bound**:
    The normalized count of tracked messages at step `N` whose joint type is exceptional
    (`dsIsExceptTable`) is at most
    `27 * |X| * |Y| * (1 + η) * M / (N * δ_I²) + 3 * (1 + η) * M / a * (N * dsStepErr)`. -/
lemma dsExceptSet_norm_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 : Simplex X) {P : Simplex X} (hP : P ∈ coreBalancedInputs W)
    (q_rem N m₀ : ℕ) (hN : 0 < N) {M a η γ δ_I : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hη : 0 < η) (hγ : 0 < γ) (hδI : 0 < δ_I)
    (hγk : γ * kappa W ≤ 1 / 2)
    (hCatch4 : 2 * γ * kappa W * ((1 + η) * M) ≤ a / 2)
    (hNe_eta : (N : ℝ) * dsStepErr W q_rem N ≤ η * a / 4)
    (hNe_a : (N : ℝ) * dsStepErr W q_rem N ≤ a)
    (hs0_le : (m₀ : ℝ) / (kappa W) ^ (q_rem + N) ≤ M)
    (y : Fin N → Y) (hord : ∀ t : Fin N, y t ∈ activeOptimalOutputs W)
    (hne_N : (dsRunState W U0 P q_rem N m₀ a η γ N y).tracked.Nonempty) :
    open Classical in
    let stN := dsRunState W U0 P q_rem N m₀ a η γ N y
    let exc := stN.tracked.filter (fun i =>
      dsIsExceptTable W U0 P q_rem N m₀ a η γ δ_I y (tableOfCnt (stN.jointCnt i) N))
    (exc.card : ℝ) / (kappa W) ^ q_rem ≤
      27 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * ((1 + η) * M) / ((N : ℝ) * δ_I ^ 2) +
      3 * ((1 + η) * M) / a * ((N : ℝ) * dsStepErr W q_rem N) := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hinv, hstep⟩ := dsStateAt_ordinary_invariants W U0 hP q_rem N m₀ hM ha hη hγ
    hγk hCatch4 hNe_eta hs0_le y le_rfl hord hne_N
  let stN := dsRunState W U0 P q_rem N m₀ a η γ N y
  let Bad : TableSpace X Y N → Prop := dsIsExceptTable W U0 P q_rem N m₀ a η γ δ_I y
  let F : Fin N → ℝ := fun j => ∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y j x
  have hF_pos : ∀ j : Fin N, 0 < F j := fun j => by
    have hge : 1 / 2 ≤ F j := by
      rw [show F j = kappa W * colLoad W (dsStepSimplex P γ
        (dsNormCount W U0 P q_rem N m₀ a η γ y j.1 (le_of_lt j.2))
        (dsStateAt W U0 P q_rem N m₀ a η γ y j.1 (le_of_lt j.2)).reserve) (y j) from
        sum_dsStepCoeff W U0 P q_rem N m₀ a η γ y j]
      exact (hstep j.1 j.2).1
    linarith
  have hs0_ge : a ≤ (m₀ : ℝ) / (kappa W) ^ (q_rem + N) := by
    have hne0 := (hinv 0 (Nat.zero_le N)).1
    by_contra hlt; push Not at hlt
    have hemp0 : (dsStateAt W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N)).tracked = ∅ := by
      rw [dsStateAt_zero, dsInitState_of_lt W q_rem N m₀ a η hlt]
    exact Finset.nonempty_iff_ne_empty.mp hne0 hemp0
  -- Step 1: Express `(exc.card : ℝ) / κ^{q_rem}` as `∑_{T : Bad T} dsActualVec N T`
  have hexc_eq : ((stN.tracked.filter (fun i => Bad (tableOfCnt (stN.jointCnt i) N))).card : ℝ) /
      (kappa W) ^ q_rem =
      ∑ T ∈ Finset.univ.filter Bad, dsActualVec W U0 P q_rem N m₀ a η γ y N le_rfl T := by
    unfold dsActualVec
    rw [← Finset.sum_div]
    have hsubN : q_rem + N - N = q_rem := by omega
    rw [hsubN]
    congr 1
    have hcard : (stN.tracked.filter (fun i => Bad (tableOfCnt (stN.jointCnt i) N))).card =
        ∑ T ∈ Finset.univ.filter Bad,
          (stN.tracked.filter (fun i => tableOfCnt (stN.jointCnt i) N = T)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := stN.tracked.filter (fun i => Bad (tableOfCnt (stN.jointCnt i) N)))
        (t := Finset.univ.filter Bad)
        (f := fun i => tableOfCnt (stN.jointCnt i) N)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      rw [hfib]
      refine Finset.sum_congr rfl fun T hT => ?_
      congr 1; ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hiS, _⟩, hTeq⟩; exact ⟨hiS, hTeq⟩
      · rintro ⟨hiS, hTeq⟩; exact ⟨⟨hiS, hTeq.symm ▸ (Finset.mem_filter.mp hT).2⟩, hTeq⟩
    exact_mod_cast hcard
  -- Step 2: Split into linear model mass + `ℓ₁` perturbation error
  have hsplit : (∑ T ∈ Finset.univ.filter Bad, dsActualVec W U0 P q_rem N m₀ a η γ y N le_rfl T) ≤
      (∑ T ∈ Finset.univ.filter Bad, dsLinearVec W U0 P q_rem N m₀ a η γ y N le_rfl T) +
      ∑ T : TableSpace X Y N,
        |dsActualVec W U0 P q_rem N m₀ a η γ y N le_rfl T -
          dsLinearVec W U0 P q_rem N m₀ a η γ y N le_rfl T| := by
    have h1 : (∑ T ∈ Finset.univ.filter Bad, dsActualVec W U0 P q_rem N m₀ a η γ y N le_rfl T) -
        (∑ T ∈ Finset.univ.filter Bad, dsLinearVec W U0 P q_rem N m₀ a η γ y N le_rfl T) ≤
        ∑ T ∈ Finset.univ.filter Bad,
          |dsActualVec W U0 P q_rem N m₀ a η γ y N le_rfl T -
            dsLinearVec W U0 P q_rem N m₀ a η γ y N le_rfl T| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun T _ => le_abs_self _
    have h2 : ∑ T ∈ Finset.univ.filter Bad,
          |dsActualVec W U0 P q_rem N m₀ a η γ y N le_rfl T -
            dsLinearVec W U0 P q_rem N m₀ a η γ y N le_rfl T| ≤
        ∑ T : TableSpace X Y N,
          |dsActualVec W U0 P q_rem N m₀ a η γ y N le_rfl T -
            dsLinearVec W U0 P q_rem N m₀ a η γ y N le_rfl T| :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    linarith
  have hpert := dsActualVec_sub_linearVec_l1 W U0 hP q_rem N m₀ hM ha hη hγ
    hγk hCatch4 hNe_eta hNe_a hs0_le y hord hne_N
  -- Step 3: Bound `s₀ * ∏ F_j ≤ 3 * (1 + η) * M`
  have hprodF_le : ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) * (∏ j : Fin N, F j) ≤ 3 * ((1 + η) * M) := by
    have hprod := dsProd_factor_le W U0 hP q_rem N m₀ hM ha hη hγ hγk hCatch4 hNe_eta hs0_le
      y hord hne_N 0 N (by omega)
    have hF_eq : (∏ j : Fin N, ∑ x : X, dsStepCoeff W U0 P q_rem N m₀ a η γ y ⟨0 + j.1, by omega⟩ x) =
        ∏ j : Fin N, F j := by
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [F]
      have hfin : (⟨0 + j.1, by omega⟩ : Fin N) = j := Fin.ext (Nat.zero_add j.1)
      rw [hfin]
    rw [hF_eq] at hprod
    have hs0_eq : dsNormCount W U0 P q_rem N m₀ a η γ y 0 (Nat.zero_le N) =
        (m₀ : ℝ) / (kappa W) ^ (q_rem + N) := by
      unfold dsNormCount
      rw [dsStateAt_zero, dsInitState_of_ge W q_rem N m₀ a η hs0_ge]
      simp
    have hs0_pos : 0 < (m₀ : ℝ) / (kappa W) ^ (q_rem + N) := lt_of_lt_of_le ha hs0_ge
    have hsN_le : dsNormCount W U0 P q_rem N m₀ a η γ y (0 + N) (by omega) ≤ (1 + η) * M := by
      have hstock := (hinv (0 + N) (by omega)).2.2.2.2.2.2.2
      have hZb_nn : 0 ≤ ∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y (0 + N) (by omega)).reserve x :=
        Finset.sum_nonneg fun x _ => ((hinv (0 + N) (by omega)).2.2.2.2.1 x).le
      linarith
    have hexp_le : Real.exp ((N : ℝ) * dsStepErr W q_rem N / a) ≤ 3 :=
      (Real.exp_le_exp.mpr ((div_le_one ha).mpr hNe_a)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    rw [hs0_eq] at hprod
    have hmul := mul_le_mul_of_nonneg_left hprod hs0_pos.le
    have hm0_ne : (m₀ : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hs0_pos
      exact lt_irrefl 0 hs0_pos
    have hpow_ne : (kappa W) ^ (q_rem + N) ≠ 0 := (pow_pos hκ_pos _).ne'
    have hcancel : ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) *
        (dsNormCount W U0 P q_rem N m₀ a η γ y (0 + N) (by omega) /
          ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) * Real.exp ((N : ℝ) * dsStepErr W q_rem N / a)) =
        dsNormCount W U0 P q_rem N m₀ a η γ y (0 + N) (by omega) *
          Real.exp ((N : ℝ) * dsStepErr W q_rem N / a) := by
      field_simp [hm0_ne, hpow_ne]
    rw [hcancel] at hmul
    have h2 : dsNormCount W U0 P q_rem N m₀ a η γ y (0 + N) (by omega) *
        Real.exp ((N : ℝ) * dsStepErr W q_rem N / a) ≤ ((1 + η) * M) * 3 :=
      mul_le_mul hsN_le hexp_le (Real.exp_pos _).le (by positivity)
    linarith
  -- Step 4: Express linear model mass of `Bad` via `causalProb` and apply `causal_chebyshev`
  let pStep : Fin N → X → ℝ := fun j x => dsStepCoeff W U0 P q_rem N m₀ a η γ y j x / F j
  let stepProb : (j : Fin N) → (Fin j.1 → X) → X → ℝ := fun j _ x => pStep j x
  have hps_nn : ∀ j x, 0 ≤ pStep j x := fun j x =>
    div_nonneg (dsStepCoeff_nonneg _ _ _ _ _ _ _ _ _ _ _ _) (hF_pos j).le
  have hps_sum : ∀ j, ∑ x : X, pStep j x = 1 := fun j => by
    dsimp only [pStep]
    rw [← Finset.sum_div, div_self (hF_pos j).ne']
  have hsp_nn : ∀ j pref x, 0 ≤ stepProb j pref x := fun j _ x => hps_nn j x
  have hsp_sum : ∀ j pref, ∑ x : X, stepProb j pref x = 1 := fun j _ => hps_sum j
  have hlin_bad_eq :
      (∑ T ∈ Finset.univ.filter Bad, dsLinearVec W U0 P q_rem N m₀ a η γ y N le_rfl T) =
      (((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) * ∏ j : Fin N, F j) *
      ∑ xs : Fin N → X, if Bad (tableOfCnt (jointCount xs y) N) then causalProb stepProb xs else 0 := by
    have hlin_path := dsLinearVec_eq_sum_paths W U0 P q_rem N m₀ a η γ y hs0_ge N le_rfl
    simp_rw [hlin_path]
    rw [← Finset.mul_sum]
    have hswap : (∑ T ∈ Finset.univ.filter Bad, ∑ xs : Fin N → X,
        if tableOfCnt (jointCount xs (prefixLenNat y N le_rfl)) N = T then
          ∏ j : Fin N, dsStepCoeff W U0 P q_rem N m₀ a η γ y j (xs j)
        else 0) =
      ∑ xs : Fin N → X, if Bad (tableOfCnt (jointCount xs y) N) then
        ∏ j : Fin N, dsStepCoeff W U0 P q_rem N m₀ a η γ y j (xs j)
      else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xs _ => ?_
      change (∑ T ∈ Finset.univ.filter Bad,
          if tableOfCnt (jointCount xs y) N = T then
            ∏ j : Fin N, dsStepCoeff W U0 P q_rem N m₀ a η γ y j (xs j)
          else 0) = _
      by_cases hB : Bad (tableOfCnt (jointCount xs y) N)
      · simp only [hB, ↓reduceIte]
        rw [Finset.sum_eq_single (tableOfCnt (jointCount xs y) N)]
        · simp
        · intro T _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)).elim
      · simp only [hB, ↓reduceIte]
        refine Finset.sum_eq_zero fun T hT => ?_
        have hne : tableOfCnt (jointCount xs y) N ≠ T := fun heq =>
          hB (heq.symm ▸ (Finset.mem_filter.mp hT).2)
        simp [hne]
    rw [hswap, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xs _ => ?_
    split_ifs
    · unfold causalProb
      dsimp only [stepProb, pStep]
      rw [Finset.prod_div_distrib]
      have hprod_ne : (∏ j : Fin N, F j) ≠ 0 := (Finset.prod_pos fun j _ => hF_pos j).ne'
      field_simp [hprod_ne]
    · ring
  -- Union bound + `Analytic.causal_chebyshev` for each cell `p : X × Y`
  have hcell_cheb : ∀ p : X × Y,
      (∑ xs : Fin N → X,
        if δ_I / 3 ≤ |((tableOfCnt (jointCount xs y) N p).1 : ℝ) / (N : ℝ) -
            dsExpectedJoint W U0 P q_rem N m₀ a η γ y p|
        then causalProb stepProb xs else 0) ≤
      9 / ((N : ℝ) * δ_I ^ 2) := by
    intro p
    let D : (j : Fin N) → (Fin j.1 → X) → X → ℝ := fun j _ x =>
      if y j = p.2 then (if x = p.1 then 1 else 0) - pStep j p.1 else 0
    have hD_mean : ∀ j pref, ∑ x : X, stepProb j pref x * D j pref x = 0 := by
      intro j pref
      dsimp only [D, stepProb]
      by_cases hyj : y j = p.2
      · simp only [hyj, ↓reduceIte, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hps_sum j, one_mul]
        have h1 : (∑ x : X, pStep j x * if x = p.1 then (1 : ℝ) else 0) = pStep j p.1 := by
          rw [Finset.sum_eq_single p.1]
          · simp
          · intro x _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ p.1)).elim
        rw [h1, sub_self]
      · simp [hyj]
    have hD_bd : ∀ j pref x, |D j pref x| ≤ 1 := by
      intro j pref x
      dsimp only [D]
      split_ifs with hyj hx
      · have h0 : 0 ≤ pStep j p.1 := hps_nn j p.1
        have h1 : pStep j p.1 ≤ 1 := by
          have := Finset.single_le_sum (fun x' _ => hps_nn j x') (Finset.mem_univ p.1)
          linarith [hps_sum j]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h0 : 0 ≤ pStep j p.1 := hps_nn j p.1
        have h1 : pStep j p.1 ≤ 1 := by
          have := Finset.single_le_sum (fun x' _ => hps_nn j x') (Finset.mem_univ p.1)
          linarith [hps_sum j]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp
    have hD_sum : ∀ xs : Fin N → X,
        (∑ j : Fin N, D j (trajPref xs j) (xs j)) =
        (N : ℝ) * (((tableOfCnt (jointCount xs y) N p).1 : ℝ) / (N : ℝ) -
          dsExpectedJoint W U0 P q_rem N m₀ a η γ y p) := by
      intro xs
      rw [tableOfCnt_apply_of_le (jointCount_le xs y p)]
      have hterm : ∀ j : Fin N, D j (trajPref xs j) (xs j) =
          (if xs j = p.1 ∧ y j = p.2 then (1 : ℝ) else 0) -
          (if y j = p.2 then dsStepCoeff W U0 P q_rem N m₀ a η γ y j p.1 / F j else 0) := by
        intro j
        dsimp only [D, pStep]
        by_cases hyj : y j = p.2 <;> by_cases hxj : xs j = p.1 <;> simp [hyj, hxj]
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hcnt : (∑ j : Fin N, if xs j = p.1 ∧ y j = p.2 then (1 : ℝ) else 0) =
          (jointCount xs y p : ℝ) := by
        unfold jointCount
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcnt]
      unfold dsExpectedJoint
      field_simp [hNpos.ne']
      rfl
    have hcheb := causal_chebyshev stepProb hsp_nn hsp_sum D hD_mean
      (B := 1) (ε := (N : ℝ) * (δ_I / 3)) zero_le_one (by positivity) hD_bd
    have hcond_eq : ∀ xs : Fin N → X,
        ((N : ℝ) * (δ_I / 3) ≤ |∑ j : Fin N, D j (trajPref xs j) (xs j)|) ↔
        (δ_I / 3 ≤ |((tableOfCnt (jointCount xs y) N p).1 : ℝ) / (N : ℝ) -
          dsExpectedJoint W U0 P q_rem N m₀ a η γ y p|) := by
      intro xs
      rw [hD_sum xs, abs_mul, abs_of_pos hNpos]
      exact mul_le_mul_iff_right₀ hNpos
    have hsum_eq :
        (∑ xs : Fin N → X,
          if δ_I / 3 ≤ |((tableOfCnt (jointCount xs y) N p).1 : ℝ) / (N : ℝ) -
              dsExpectedJoint W U0 P q_rem N m₀ a η γ y p|
          then causalProb stepProb xs else 0) =
        ∑ xs : Fin N → X,
          if (N : ℝ) * (δ_I / 3) ≤ |∑ j : Fin N, D j (trajPref xs j) (xs j)|
          then causalProb stepProb xs else 0 := by
      refine Finset.sum_congr rfl fun xs _ => ?_
      simp only [hcond_eq xs]
    rw [hsum_eq]
    have hEq_rhs : (N : ℝ) * 1 ^ 2 / ((N : ℝ) * (δ_I / 3)) ^ 2 = 9 / ((N : ℝ) * δ_I ^ 2) := by
      field_simp [hNpos.ne', hδI.ne']
      ring
    linarith
  have hunion :
      (∑ xs : Fin N → X, if Bad (tableOfCnt (jointCount xs y) N) then causalProb stepProb xs else 0) ≤
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (9 / ((N : ℝ) * δ_I ^ 2)) := by
    calc (∑ xs : Fin N → X, if Bad (tableOfCnt (jointCount xs y) N) then causalProb stepProb xs else 0)
        ≤ ∑ xs : Fin N → X, ∑ p : X × Y,
            if δ_I / 3 ≤ |((tableOfCnt (jointCount xs y) N p).1 : ℝ) / (N : ℝ) -
                dsExpectedJoint W U0 P q_rem N m₀ a η γ y p|
            then causalProb stepProb xs else 0 := by
          refine Finset.sum_le_sum fun xs _ => ?_
          split_ifs with hB
          · obtain ⟨p₀, hp₀⟩ := hB
            have hle : δ_I / 3 ≤ |((tableOfCnt (jointCount xs y) N p₀).1 : ℝ) / (N : ℝ) -
                dsExpectedJoint W U0 P q_rem N m₀ a η γ y p₀| := le_of_lt hp₀
            have hsingle := Finset.single_le_sum
              (f := fun p : X × Y =>
                if δ_I / 3 ≤ |((tableOfCnt (jointCount xs y) N p).1 : ℝ) / (N : ℝ) -
                    dsExpectedJoint W U0 P q_rem N m₀ a η γ y p|
                then causalProb stepProb xs else 0)
              (fun p _ => by split_ifs <;> [exact causalProb_nonneg hsp_nn xs; exact le_rfl])
              (Finset.mem_univ p₀)
            simpa [hle] using hsingle
          · exact Finset.sum_nonneg fun p _ => by
              split_ifs <;> [exact causalProb_nonneg hsp_nn xs; exact le_rfl]
      _ = ∑ p : X × Y, ∑ xs : Fin N → X,
            if δ_I / 3 ≤ |((tableOfCnt (jointCount xs y) N p).1 : ℝ) / (N : ℝ) -
                dsExpectedJoint W U0 P q_rem N m₀ a η γ y p|
            then causalProb stepProb xs else 0 := Finset.sum_comm
      _ ≤ ∑ _p : X × Y, (9 / ((N : ℝ) * δ_I ^ 2)) := Finset.sum_le_sum fun p _ => hcell_cheb p
      _ = (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (9 / ((N : ℝ) * δ_I ^ 2)) := by
          simp [Finset.sum_const, Fintype.card_prod, nsmul_eq_mul]
  have hlin_bd :
      (∑ T ∈ Finset.univ.filter Bad, dsLinearVec W U0 P q_rem N m₀ a η γ y N le_rfl T) ≤
      27 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * ((1 + η) * M) / ((N : ℝ) * δ_I ^ 2) := by
    rw [hlin_bad_eq]
    have hprob_nn : 0 ≤ ∑ xs : Fin N → X,
        if Bad (tableOfCnt (jointCount xs y) N) then causalProb stepProb xs else 0 :=
      Finset.sum_nonneg fun xs _ => by
        split_ifs <;> [exact causalProb_nonneg hsp_nn xs; exact le_rfl]
    calc (((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) * ∏ j : Fin N, F j) *
          (∑ xs : Fin N → X, if Bad (tableOfCnt (jointCount xs y) N) then causalProb stepProb xs else 0)
        ≤ (3 * ((1 + η) * M)) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (9 / ((N : ℝ) * δ_I ^ 2))) :=
          mul_le_mul hprodF_le hunion hprob_nn (by positivity)
      _ = 27 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * ((1 + η) * M) / ((N : ℝ) * δ_I ^ 2) := by
          ring
  dsimp only
  rw [hexc_eq]
  linarith

/-! ### 8. Final `DSBlockRule` Assembly and Main Single-Block Realization Theorems (`DS`) -/

/-- Final `DSBlockRule` combining `dsRunState` with end-of-block exceptional-type handover
    on all-`Y_*` paths. -/
noncomputable def dsFinalRule {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U0 P : Simplex X) (q_rem N m₀ : ℕ) (a η γ δ_I : ℝ) :
    DSBlockRule X Y N m₀ where
  enc := dsEncoder W U0 P q_rem N m₀ a η γ
  trackedAt t pref :=
    open Classical in
    if ht : t.1 < N then
      (dsRunState W U0 P q_rem N m₀ a η γ t.1 pref).tracked
    else
      let y : Fin N → Y := fun s => pref ⟨s.1, by omega⟩
      let stN := dsRunState W U0 P q_rem N m₀ a η γ N y
      if stN.jumped = true ∨ stN.tracked = ∅ then stN.tracked
      else stN.tracked \ stN.tracked.filter (fun i =>
        dsIsExceptTable W U0 P q_rem N m₀ a η γ δ_I y (tableOfCnt (stN.jointCnt i) N))
  handoverAt t pref :=
    open Classical in
    if ht : t.1 < N then
      (dsRunState W U0 P q_rem N m₀ a η γ t.1 pref).handover
    else
      let y : Fin N → Y := fun s => pref ⟨s.1, by omega⟩
      let stN := dsRunState W U0 P q_rem N m₀ a η γ N y
      if stN.jumped = true ∨ stN.tracked = ∅ then stN.handover
      else stN.handover ∪ stN.tracked.filter (fun i =>
        dsIsExceptTable W U0 P q_rem N m₀ a η γ δ_I y (tableOfCnt (stN.jointCnt i) N))

/-- **Core Single-Block Integer Realization Theorem (`DS`, parameterized by `(N, q_rem)`)**:
    Given `W` (`1 < kappa W`), `U0 ∈ optInputDists W`, and uniform tolerances `M, η, τ, χ, δ_out > 0`,
    there exist `N₀ > 0` and `ε_err > 0` (uniform over ALL `P ∈ coreBalancedInputs W` and `m₀` with
    `m₀ / κ^{q_rem + N} ≤ M`) such that whenever `N ≥ N₀` and `N * dsStepErr W q_rem N ≤ ε_err`,
    there exists a strictly causal `rule : DSBlockRule X Y N m₀` satisfying:
    1. Exact initial and per-step causal partition into `trackedAt` and `handoverAt`;
    2. Every end-tracked message has strictly positive `pathProb`;
    3. Along EVERY output sequence `y : Fin N → Y`, total normalized handover mass is `≤ τ`;
    4. On every ordinary block (`∀ t, y t ∈ activeOptimalOutputs W`):
       - normalized tracked survivor count is `≤ (1 + η) * (m₀ / κ^{q_rem + N})`,
       - if nonempty, `supDist (empOutputDist _ y) (projOptOutput W (empOutputDist _ y)) ≤ δ_out`,
       - for every tracked survivor `i`, BOTH `I_W(ζ(i, y)) ≥ divCost W P Q∘ - χ` (`DS` (1))
         AND `-log(pathProb W enc i y) / N ≥ divCost W P Q∘ - χ`;
    5. On every jump block (first non-core output `y t_first ∈ ZCols W`):
       - normalized tracked survivor count is
         `≤ (1 + η) * (m₀ / κ^{q_rem + N}) * κ * colLoad W P (y t_first) + τ` (`DS` (2)). -/
theorem ds_integer_block_core {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (_hκ : 1 < kappa W)
    (U0 : Simplex X) (hU0 : U0 ∈ optInputDists W)
    (M η τ χ δ_out : ℝ)
    (hM : 0 < M) (hη : 0 < η) (hτ : 0 < τ) (hχ : 0 < χ) (hδ_out : 0 < δ_out) :
    have : Nonempty Y := nonempty_Y_of_dmc W
    ∃ (N₀ : ℕ) (ε_err : ℝ), 0 < N₀ ∧ 0 < ε_err ∧
      ∀ (N q_rem : ℕ), N₀ ≤ N →
        (N : ℝ) * dsStepErr W q_rem N ≤ ε_err →
        ∀ (P : Simplex X), P ∈ coreBalancedInputs W →
        ∀ (m₀ : ℕ), (m₀ : ℝ) / (kappa W) ^ (q_rem + N) ≤ M →
          ∃ rule : DSBlockRule X Y N m₀,
            -- (1) Initial causal partition
            (rule.trackedAt 0 Fin.elim0 ∪ rule.handoverAt 0 Fin.elim0 = Finset.univ ∧
              Disjoint (rule.trackedAt 0 Fin.elim0) (rule.handoverAt 0 Fin.elim0)) ∧
            -- (2) Per-step causal partition
            (∀ (t : Fin N) (pref : Fin t.1 → Y) (y_next : Y),
              open Classical in
              let compat := (rule.trackedAt t.castSucc pref).filter
                (fun i => 0 < W.prob (rule.enc.encode t i pref) y_next)
              rule.trackedAt t.succ (snocSeq pref y_next) ∪
                rule.handoverAt t.succ (snocSeq pref y_next) = compat ∧
              Disjoint (rule.trackedAt t.succ (snocSeq pref y_next))
                (rule.handoverAt t.succ (snocSeq pref y_next))) ∧
            -- (3) End-tracked implies strictly positive pathProb
            (∀ (y : Fin N → Y) (i : Fin m₀),
              i ∈ rule.trackedAt (Fin.last N) y → 0 < pathProb W rule.enc i y) ∧
            -- (4) Pathwise cumulative normalized handover budget `≤ τ`
            (∀ y : Fin N → Y,
              ∑ t : Fin (N + 1),
                ((rule.handoverAt t (prefixLen y t)).card : ℝ) / (kappa W) ^ (q_rem + N - t.1) ≤ τ) ∧
            -- (5) Ordinary block (`∀ t, y t ∈ activeOptimalOutputs W`)
            (∀ (y : Fin N → Y) (hN_pos : 0 < N),
              (∀ t : Fin N, y t ∈ activeOptimalOutputs W) →
              ((rule.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ q_rem ≤
                (1 + η) * ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) ∧
              ((rule.trackedAt (Fin.last N) y).Nonempty →
                supDist (empOutputDist hN_pos y) (projOptOutput W (empOutputDist hN_pos y)) ≤ δ_out) ∧
              (∀ i ∈ rule.trackedAt (Fin.last N) y,
                divCost W P (projOptOutput W (empOutputDist hN_pos y)) - χ ≤
                  jointCondDiv W (encJointType hN_pos rule.enc i y) ∧
                divCost W P (projOptOutput W (empOutputDist hN_pos y)) - χ ≤
                  -Real.log (pathProb W rule.enc i y) / (N : ℝ))) ∧
            -- (6) Jump block (first output `y t_first ∈ ZCols W`)
            (∀ (y : Fin N → Y) (t_first : Fin N),
              y t_first ∈ ZCols W →
              (∀ s : Fin N, s < t_first → y s ∈ activeOptimalOutputs W) →
              ((rule.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ q_rem ≤
                (1 + η) * ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) * kappa W * colLoad W P (y t_first) + τ) := by
  classical
  have : Nonempty Y := nonempty_Y_of_dmc W
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Uniform parameter selection (independent of `P, m₀, N, q_rem`)
  let B_tot : ℝ := (1 + η) * M
  have hB_pos : 0 < B_tot := by positivity
  let a : ℝ := min (τ / 16) (1 / 2)
  have ha_pos : 0 < a := lt_min (by positivity) (by norm_num)
  have ha_le_tau : a ≤ τ / 16 := min_le_left _ _
  -- Continuity modulus `δ_I` of `jointCondDiv` on `jointSuppPolytope W`
  obtain ⟨δ_I, hδI_pos, hδI_uc⟩ := jointCondDiv_uniformContinuous W hχ
  -- Catch #5 compactness threshold `δ_Q`
  let ε_Q : ℝ := min δ_out (δ_I / (3 * kappa W))
  have hεQ_pos : 0 < ε_Q := lt_min hδ_out (by positivity)
  obtain ⟨δ_Q, hδQ_pos, hδQ⟩ := exists_rowDefect_delta W hεQ_pos
  -- Catch #4 + uniform `γ`
  let γ : ℝ :=
    min (1 / (2 * kappa W))
      (min (a / (4 * kappa W * B_tot))
        (min (τ / (2 * kappa W * B_tot))
          (min (δ_Q / (4 * (kappa W) ^ 2))
            (a * δ_I / (24 * (kappa W) ^ 2 * B_tot)))))
  have hγ_pos : 0 < γ :=
    lt_min (by positivity)
      (lt_min (by positivity)
        (lt_min (by positivity)
          (lt_min (by positivity) (by positivity))))
  have hγk : γ * kappa W ≤ 1 / 2 := by
    have h1 : γ ≤ 1 / (2 * kappa W) := min_le_left _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * kappa W)).mp h1
    linarith
  have hCatch4 : 2 * γ * kappa W * B_tot ≤ a / 2 := by
    have h1 : γ ≤ a / (4 * kappa W * B_tot) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * kappa W * B_tot)).mp h1
    linarith
  have hγJump : kappa W * γ * B_tot ≤ τ / 2 := by
    have h1 : γ ≤ τ / (2 * kappa W * B_tot) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * kappa W * B_tot)).mp h1
    linarith
  have hγQ : 2 * γ * (kappa W) ^ 2 ≤ δ_Q / 2 := by
    have h1 : γ ≤ δ_Q / (4 * (kappa W) ^ 2) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * (kappa W) ^ 2)).mp h1
    linarith
  have hγMean : 8 * γ * (kappa W) ^ 2 * B_tot / a ≤ δ_I / 3 := by
    have h1 : γ ≤ a * δ_I / (24 * (kappa W) ^ 2 * B_tot) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 24 * (kappa W) ^ 2 * B_tot)).mp h1
    rw [div_le_iff₀ ha_pos]
    linarith
  -- Uniform block-length threshold `N₀` and rounding-error tolerance `ε_err`
  let L_res : ℝ := max 0 (Real.log (4 * (Fintype.card X : ℝ) * B_tot / (η * a)))
  have hL_nn : 0 ≤ L_res := le_max_left _ _
  let N1 : ℕ := Nat.ceil (2 * L_res / (γ * δ_Q)) + 1
  let N2 : ℕ := Nat.ceil (108 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * B_tot / (τ * δ_I ^ 2)) + 1
  let N₀ : ℕ := max 1 (max N1 N2)
  let ε_err : ℝ := min (η * a / 4) (min (τ / 2) (min a (a * τ / (12 * B_tot))))
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hε_pos : 0 < ε_err :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min ha_pos (by positivity)))
  refine ⟨N₀, ε_err, hN₀_pos, hε_pos, fun N q_rem hN_ge hNe P hP m₀ hm₀ => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀_pos hN_ge
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNe_eta : (N : ℝ) * dsStepErr W q_rem N ≤ η * a / 4 := hNe.trans (min_le_left _ _)
  have hNe_tau : (N : ℝ) * dsStepErr W q_rem N ≤ τ / 2 :=
    hNe.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hNe_a : (N : ℝ) * dsStepErr W q_rem N ≤ a :=
    hNe.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hNe_pert : 3 * B_tot / a * ((N : ℝ) * dsStepErr W q_rem N) ≤ τ / 4 := by
    have h1 : (N : ℝ) * dsStepErr W q_rem N ≤ a * τ / (12 * B_tot) :=
      hNe.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * B_tot / a)
    have hEq : 3 * B_tot / a * (a * τ / (12 * B_tot)) = τ / 4 := by
      field_simp [ha_pos.ne', hB_pos.ne']; ring
    linarith
  have hN_Q : Real.log (4 * (Fintype.card X : ℝ) * B_tot / (η * a)) / (γ * (N : ℝ)) ≤ δ_Q / 2 := by
    have hN1 : (N1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge)
    have hceil : 2 * L_res / (γ * δ_Q) ≤ (N : ℝ) := by
      have h1 : 2 * L_res / (γ * δ_Q) ≤ (Nat.ceil (2 * L_res / (γ * δ_Q)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * L_res / (γ * δ_Q)) : ℝ) ≤ (N1 : ℝ) := by
        dsimp only [N1]; push_cast; linarith
      linarith
    have hL_le : L_res / (γ * (N : ℝ)) ≤ δ_Q / 2 := by
      have hmul := (div_le_iff₀ (mul_pos hγ_pos hδQ_pos)).mp hceil
      rw [div_le_iff₀ (mul_pos hγ_pos hNposR)]
      linarith
    exact (div_le_div_of_nonneg_right (le_max_right 0 _) (mul_pos hγ_pos hNposR).le).trans hL_le
  have hN_cheb : 27 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * B_tot / ((N : ℝ) * δ_I ^ 2) ≤ τ / 4 := by
    have hN2 : (N2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hN_ge)
    have hceil : 108 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * B_tot / (τ * δ_I ^ 2) ≤ (N : ℝ) := by
      have h1 := Nat.le_ceil (108 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * B_tot / (τ * δ_I ^ 2))
      have h2 : (Nat.ceil (108 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * B_tot / (τ * δ_I ^ 2)) : ℝ) ≤
          (N2 : ℝ) := by dsimp only [N2]; push_cast; linarith
      linarith
    have hmul := (div_le_iff₀ (by positivity : 0 < τ * δ_I ^ 2)).mp hceil
    rw [div_le_iff₀ (by positivity : 0 < (N : ℝ) * δ_I ^ 2)]
    linarith
  let rule := dsFinalRule W U0 P q_rem N m₀ a η γ δ_I
  refine ⟨rule, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Initial partition
  · dsimp only [rule, dsFinalRule]
    simp only [Fin.val_zero, hN_pos, ↓reduceDIte]
    exact dsInitState_partition W q_rem N m₀ a η
  -- (2) Per-step causal partition
  · intro t pref y_next
    dsimp only [rule, dsFinalRule]
    have ht_lt : t.castSucc.1 < N := t.2
    simp only [ht_lt, ↓reduceDIte]
    have hpart := dsNextState_partition W U0 P q_rem N m₀ a γ t.1
      (dsRunState W U0 P q_rem N m₀ a η γ t.1 pref) y_next
    have hsnoc := dsRunState_snoc W U0 P q_rem N m₀ a η γ pref y_next
    by_cases hsucc_lt : t.succ.1 < N
    · simp only [hsucc_lt, ↓reduceDIte]
      have h1 : dsRunState W U0 P q_rem N m₀ a η γ t.succ.1 (snocSeq pref y_next) =
          dsNextState W U0 P q_rem N m₀ a γ t.1 (dsRunState W U0 P q_rem N m₀ a η γ t.1 pref) y_next := hsnoc
      rw [h1]
      exact hpart
    · simp only [hsucc_lt, ↓reduceDIte]
      have ht_eq : t.1 + 1 = N := by have := t.2; simp only [Fin.val_succ] at hsucc_lt; omega
      let y_full : Fin N → Y := fun s => snocSeq pref y_next ⟨s.1, by omega⟩
      have hstN_eq : dsRunState W U0 P q_rem N m₀ a η γ N y_full =
          dsNextState W U0 P q_rem N m₀ a γ t.1 (dsRunState W U0 P q_rem N m₀ a η γ t.1 pref) y_next := by
        rw [← hsnoc]
        have hcast : ∀ (m : ℕ) (hm : m = t.1 + 1) (f : Fin m → Y),
            (∀ s : Fin m, f s = snocSeq pref y_next ⟨s.1, by omega⟩) →
            dsRunState W U0 P q_rem N m₀ a η γ m f =
              dsRunState W U0 P q_rem N m₀ a η γ (t.1 + 1) (snocSeq pref y_next) := by
          intro m hm f hf; subst hm; congr 1; funext s; exact hf s
        exact hcast N ht_eq.symm y_full fun s => rfl
      rw [hstN_eq]
      split_ifs
      · exact hpart
      · refine ⟨?_, ?_⟩
        · let stNext := dsNextState W U0 P q_rem N m₀ a γ t.1
            (dsRunState W U0 P q_rem N m₀ a η γ t.1 pref) y_next
          let exc := stNext.tracked.filter (fun i =>
            dsIsExceptTable W U0 P q_rem N m₀ a η γ δ_I y_full (tableOfCnt (stNext.jointCnt i) N))
          have hunion_eq : (stNext.tracked \ exc) ∪ (stNext.handover ∪ exc) =
              stNext.tracked ∪ stNext.handover := by
            ext i
            simp only [Finset.mem_union, Finset.mem_sdiff, exc, Finset.mem_filter]
            tauto
          change (stNext.tracked \ exc) ∪ (stNext.handover ∪ exc) = _
          rw [hunion_eq]
          exact hpart.1
        · rw [Finset.disjoint_union_right]
          exact ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset hpart.2, Finset.sdiff_disjoint⟩
  -- (3) End-tracked implies `0 < pathProb`
  · intro y i hi
    have hi_stN : i ∈ (dsStateAt W U0 P q_rem N m₀ a η γ y N le_rfl).tracked := by
      dsimp only [rule, dsFinalRule] at hi
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] at hi
      split_ifs at hi
      · exact hi
      · exact (Finset.mem_sdiff.mp hi).1
    exact dsStateAt_tracked_pos_prefixProb W U0 P q_rem N m₀ a η γ y le_rfl i hi_stN
  -- (4) Pathwise cumulative normalized handover budget `≤ τ`
  · intro y
    -- Case split: did `dsRunState` have any nonempty handover along `y`?
    by_cases hex : ∃ t₀ : Fin (N + 1),
        (dsStateAt W U0 P q_rem N m₀ a η γ y t₀.1 (Nat.lt_succ_iff.mp t₀.2)).handover.Nonempty
    · obtain ⟨t₀, ht₀_ne⟩ := hex
      have hbd₀ := dsRunState_handover_bound W U0 P q_rem N m₀ a η γ
        (prefixLenNat y t₀.1 (Nat.lt_succ_iff.mp t₀.2)) ht₀_ne
      change (dsStateAt W U0 P q_rem N m₀ a η γ y t₀.1 (Nat.lt_succ_iff.mp t₀.2)).tracked = ∅ ∧
        (((dsStateAt W U0 P q_rem N m₀ a η γ y t₀.1 (Nat.lt_succ_iff.mp t₀.2)).handover.card : ℝ) /
          (kappa W) ^ (q_rem + N - t₀.1) < a) at hbd₀
      -- Show `t₀` is the ONLY index with nonempty `rule.handoverAt`
      have huniq : ∀ t : Fin (N + 1), t ≠ t₀ → rule.handoverAt t (prefixLen y t) = ∅ := by
        intro t hne
        have hlt_or_gt : t.1 < t₀.1 ∨ t₀.1 < t.1 := lt_or_gt_of_ne fun heq => hne (Fin.ext heq)
        rcases hlt_or_gt with hlt | hgt
        · -- If `t < t₀`, `st_t.handover` must be `∅` (else `st_t.tracked = ∅`, forcing `st_{t₀}.handover = ∅`)
          have htN : t.1 < N := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp t₀.2)
          dsimp only [rule, dsFinalRule]
          simp only [htN, ↓reduceDIte]
          by_contra hne_t
          have hne_t' : (dsRunState W U0 P q_rem N m₀ a η γ t.1 (prefixLen y t)).handover.Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr hne_t
          have hemp_t := (dsRunState_handover_bound W U0 P q_rem N m₀ a η γ (prefixLen y t) hne_t').1
          have hemp_t0 := (dsStateAt_empty_stays_empty W U0 P q_rem N m₀ a η γ y
            (Nat.lt_succ_iff.mp t.2) (Nat.lt_succ_iff.mp t₀.2) hlt hemp_t).2
          exact Finset.nonempty_iff_ne_empty.mp ht₀_ne hemp_t0
        · -- If `t₀ < t`, `st_t.tracked = ∅` and `st_t.handover = ∅`
          have hemp_t := dsStateAt_empty_stays_empty W U0 P q_rem N m₀ a η γ y
            (Nat.lt_succ_iff.mp t₀.2) (Nat.lt_succ_iff.mp t.2) hgt hbd₀.1
          dsimp only [rule, dsFinalRule]
          by_cases htN : t.1 < N
          · simp only [htN, ↓reduceDIte]
            exact hemp_t.2
          · simp only [htN, ↓reduceDIte]
            have ht_eq : t.1 = N := by have := t.2; omega
            have hst_eq : dsRunState W U0 P q_rem N m₀ a η γ N (fun s => prefixLen y t ⟨s.1, by omega⟩) =
                dsStateAt W U0 P q_rem N m₀ a η γ y t.1 (Nat.lt_succ_iff.mp t.2) := by
              have haux : ∀ (m : ℕ) (hm : m ≤ N) (heq : m = N),
                  dsRunState W U0 P q_rem N m₀ a η γ N y =
                  dsStateAt W U0 P q_rem N m₀ a η γ y m hm := by
                intro m hm heq; subst heq; rfl
              exact haux t.1 (Nat.lt_succ_iff.mp t.2) ht_eq
            rw [hst_eq]
            simp only [hemp_t.1, or_true, ↓reduceIte]
            exact hemp_t.2
      rw [Finset.sum_eq_single t₀]
      · have hho_t0 : rule.handoverAt t₀ (prefixLen y t₀) =
            (dsStateAt W U0 P q_rem N m₀ a η γ y t₀.1 (Nat.lt_succ_iff.mp t₀.2)).handover := by
          dsimp only [rule, dsFinalRule]
          by_cases htN : t₀.1 < N
          · simp only [htN, ↓reduceDIte]; rfl
          · simp only [htN, ↓reduceDIte]
            have ht_eq : t₀.1 = N := by have := t₀.2; omega
            have hst_eq : dsRunState W U0 P q_rem N m₀ a η γ N (fun s => prefixLen y t₀ ⟨s.1, by omega⟩) =
                dsStateAt W U0 P q_rem N m₀ a η γ y t₀.1 (Nat.lt_succ_iff.mp t₀.2) := by
              have haux : ∀ (m : ℕ) (hm : m ≤ N) (heq : m = N),
                  dsRunState W U0 P q_rem N m₀ a η γ N y =
                  dsStateAt W U0 P q_rem N m₀ a η γ y m hm := by
                intro m hm heq; subst heq; rfl
              exact haux t₀.1 (Nat.lt_succ_iff.mp t₀.2) ht_eq
            rw [hst_eq]
            simp only [hbd₀.1, or_true, ↓reduceIte]
        rw [hho_t0]
        linarith [hbd₀.2, ha_le_tau]
      · intro t _ hne; rw [huniq t hne]; simp
      · intro h; exact (h (Finset.mem_univ t₀)).elim
    · -- No `dsRunState` handover at any `t ≤ N`: only possible handover is `exc` at `t = Fin.last N`!
      push Not at hex
      rw [Finset.sum_eq_single (Fin.last N)]
      · dsimp only [rule, dsFinalRule]
        simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, prefixLen_last]
        have hhoN : (dsRunState W U0 P q_rem N m₀ a η γ N y).handover = ∅ := hex (Fin.last N)
        split_ifs with hstop
        · rw [hhoN]; simp [hτ.le]
        · push Not at hstop
          have hnotJ : (dsRunState W U0 P q_rem N m₀ a η γ N y).jumped = false :=
            Bool.eq_false_iff.mpr hstop.1
          have hord : ∀ s : Fin N, y s ∈ activeOptimalOutputs W := by
            intro s
            by_contra hnot
            have hZ : y s ∈ ZCols W := (mem_ZCols_iff W _).mpr hnot
            have hJ : (dsRunState W U0 P q_rem N m₀ a η γ N y).jumped = true :=
              (dsRunState_jumped_iff W U0 P q_rem N m₀ a η γ y).mpr ⟨s, hZ⟩
            exact hstop.1 hJ
          rw [hhoN, Finset.empty_union, Nat.add_sub_cancel]
          have hexc := dsExceptSet_norm_le W U0 hP q_rem N m₀ hN_pos hM ha_pos hη hγ_pos hδI_pos
            hγk hCatch4 hNe_eta hNe_a hm₀ y hord hstop.2
          dsimp only at hexc
          linarith [hexc, hN_cheb, hNe_pert]
      · intro t _ hne
        have htN : t.1 < N := by
          have := t.2
          have hne' : t.1 ≠ N := fun h => hne (Fin.ext h)
          omega
        dsimp only [rule, dsFinalRule]
        simp only [htN, ↓reduceDIte]
        have h0 := hex t
        change (dsRunState W U0 P q_rem N m₀ a η γ t.1 (prefixLen y t)).handover = ∅ at h0
        rw [h0]; simp
      · intro h; exact (h (Finset.mem_univ _)).elim
  -- (5) Ordinary block (`∀ t, y t ∈ activeOptimalOutputs W`)
  · intro y hN_pos' hord
    let stN := dsRunState W U0 P q_rem N m₀ a η γ N y
    have hnotJ : stN.jumped = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      obtain ⟨s, hs⟩ := (dsRunState_jumped_iff W U0 P q_rem N m₀ a η γ y).mp htrue
      exact (mem_ZCols_iff W _).mp hs (hord s)
    by_cases hemp : stN.tracked = ∅
    · have htr_emp : rule.trackedAt (Fin.last N) y = ∅ := by
        dsimp only [rule, dsFinalRule]
        simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
        change (if stN.jumped = true ∨ stN.tracked = ∅ then stN.tracked else _) = ∅
        simp [hemp]
      rw [htr_emp]
      refine ⟨by rw [Finset.card_empty, Nat.cast_zero, zero_div]; positivity,
        fun h => (Finset.not_nonempty_empty h).elim,
        fun i hi => (Finset.notMem_empty i hi).elim⟩
    · have hneN : stN.tracked.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨hinv, _⟩ := dsStateAt_ordinary_invariants W U0 hP q_rem N m₀ hM ha_pos hη hγ_pos
        hγk hCatch4 hNe_eta hm₀ y le_rfl hord hneN
      have htr_eq : rule.trackedAt (Fin.last N) y =
          stN.tracked \ stN.tracked.filter (fun i =>
            dsIsExceptTable W U0 P q_rem N m₀ a η γ δ_I y (tableOfCnt (stN.jointCnt i) N)) := by
        dsimp only [rule, dsFinalRule]
        simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
        have hcond : ¬ (stN.jumped = true ∨ stN.tracked = ∅) := by
          push Not; exact ⟨by simp [hnotJ], hneN⟩
        have hy_eta : (fun s : Fin N => y ⟨s.1, by omega⟩) = y := funext fun s => rfl
        rw [hy_eta]
        change (if stN.jumped = true ∨ stN.tracked = ∅ then stN.tracked else _) = _
        simp only [hcond, ↓reduceIte]
        rfl
      -- Output frequency proximity to `projOptOutput W (empOutputDist hN_pos' y)`
      have hrow_def : ∀ x : X, 1 - kappa W * rowSuppMass W (empOutputDist hN_pos' y) x ≤ δ_Q := by
        intro x
        have hbd := dsStateAt_output_freq_bound W U0 hP q_rem N m₀ hN_pos' hM ha_pos hη hγ_pos
          hγk hCatch4 hNe_eta hm₀ y hord hneN x
        linarith [hbd, hγQ, hN_Q]
      have hdist_Q : supDist (empOutputDist hN_pos' y) (projOptOutput W (empOutputDist hN_pos' y)) ≤ ε_Q :=
        hδQ (empOutputDist hN_pos' y) hrow_def
      refine ⟨?_, ?_, ?_⟩
      · -- Survivor count `≤ (1 + η) * s₀`
        have hsub : (rule.trackedAt (Fin.last N) y).card ≤ stN.tracked.card := by
          rw [htr_eq]; exact Finset.card_le_card Finset.sdiff_subset
        have hstock := (hinv N le_rfl).2.2.2.2.2.2.1
        have hZb_nn : 0 ≤ ∑ x : X, (dsStateAt W U0 P q_rem N m₀ a η γ y N le_rfl).reserve x :=
          Finset.sum_nonneg fun x _ => ((hinv N le_rfl).2.2.2.2.1 x).le
        have hsN_le : (stN.tracked.card : ℝ) / (kappa W) ^ q_rem ≤
            (1 + η / 2) * ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) := by
          have h1 : dsNormCount W U0 P q_rem N m₀ a η γ y N le_rfl ≤
              (1 + η / 2) * ((m₀ : ℝ) / (kappa W) ^ (q_rem + N)) := by linarith
          simpa [dsNormCount, dsStateAt_N, stN] using h1
        have hs0_nn : 0 ≤ (m₀ : ℝ) / (kappa W) ^ (q_rem + N) :=
          div_nonneg (Nat.cast_nonneg _) (pow_nonneg hκ_pos.le _)
        have hcardR : ((rule.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ q_rem ≤
            (stN.tracked.card : ℝ) / (kappa W) ^ q_rem :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) (pow_nonneg hκ_pos.le _)
        nlinarith [hη]
      · -- Empirical output proximity `≤ δ_out`
        intro _
        exact hdist_Q.trans (min_le_left _ _)
      · -- Joint-type divergence `DS` (1) and `-log(pathProb)/N` lower bound
        intro i hi
        rw [htr_eq] at hi
        have ⟨hi_tr, hi_not_exc⟩ := Finset.mem_sdiff.mp hi
        have hnot_bad : ¬ dsIsExceptTable W U0 P q_rem N m₀ a η γ δ_I y (tableOfCnt (stN.jointCnt i) N) :=
          fun hbad => hi_not_exc (Finset.mem_filter.mpr ⟨hi_tr, hbad⟩)
        unfold dsIsExceptTable at hnot_bad
        push Not at hnot_bad
        have hpos_path : 0 < pathProb W rule.enc i y :=
          dsStateAt_tracked_pos_prefixProb W U0 P q_rem N m₀ a η γ y le_rfl i hi_tr
        let Θ := empOutputDist hN_pos' y
        let Qcirc := projOptOutput W Θ
        have hQcirc_mem : Qcirc ∈ optOutputDists W := projOptOutput_mem W Θ
        have hζ_mem : (encJointType hN_pos' rule.enc i y).val ∈ jointSuppPolytope W :=
          encJointType_mem_jointSuppPolytope W hN_pos' rule.enc i y hpos_path
        have htar_mem : targetJointDist W P Qcirc ∈ jointSuppPolytope W :=
          targetJointDist_mem_jointSuppPolytope W hP hQcirc_mem
        have hclose : ∀ p : X × Y,
            |(encJointType hN_pos' rule.enc i y).val p - targetJointDist W P Qcirc p| ≤ δ_I := by
          intro p
          have hcnt_eq : (tableOfCnt (stN.jointCnt i) N p).1 =
              jointCount (fun t => rule.enc.encode t i (prefixOf y t)) y p := by
            change (tableOfCnt ((dsStateAt W U0 P q_rem N m₀ a η γ y N le_rfl).jointCnt i) N p).1 = _
            rw [tableOfCnt_apply_of_le (dsStateAt_jointCnt_le W U0 P q_rem N m₀ a η γ y le_rfl i p)]
            exact dsStateAt_jointCnt_eq W U0 P q_rem N m₀ a η γ y le_rfl i p
          have h1 : |(encJointType hN_pos' rule.enc i y).val p -
              dsExpectedJoint W U0 P q_rem N m₀ a η γ y p| ≤ δ_I / 3 := by
            have h := hnot_bad p
            rwa [hcnt_eq] at h
          have h2 : |dsExpectedJoint W U0 P q_rem N m₀ a η γ y p -
              (if 0 < W.prob p.1 p.2 then kappa W * P p.1 * Θ p.2 else 0)| ≤ δ_I / 3 :=
            (dsExpectedJoint_sub_empTarget W U0 hP q_rem N m₀ hN_pos' hM ha_pos hη hγ_pos
              hγk hCatch4 hNe_eta hm₀ y hord hneN p).trans hγMean
          have h3 : |(if 0 < W.prob p.1 p.2 then kappa W * P p.1 * Θ p.2 else 0) -
              targetJointDist W P Qcirc p| ≤ δ_I / 3 := by
            unfold targetJointDist
            split_ifs
            · have hsub : kappa W * P p.1 * Θ p.2 - kappa W * P p.1 * Qcirc p.2 =
                  kappa W * P p.1 * (Θ p.2 - Qcirc p.2) := by ring
              rw [hsub, abs_mul, abs_of_nonneg (mul_nonneg hκ_pos.le (P.nonneg p.1))]
              have hP1 : kappa W * P p.1 ≤ kappa W := by
                have := mul_le_mul_of_nonneg_left (P.le_one p.1) hκ_pos.le; linarith
              have hQd : |Θ p.2 - Qcirc p.2| ≤ δ_I / (3 * kappa W) :=
                (abs_sub_le_supDist Θ Qcirc p.2).trans (hdist_Q.trans (min_le_right _ _))
              calc kappa W * P p.1 * |Θ p.2 - Qcirc p.2|
                  ≤ kappa W * (δ_I / (3 * kappa W)) :=
                    mul_le_mul hP1 hQd (abs_nonneg _) hκ_pos.le
                _ = δ_I / 3 := by field_simp [hκ_pos.ne']
            · simp; positivity
          have htri1 := abs_sub_le ((encJointType hN_pos' rule.enc i y).val p)
            (dsExpectedJoint W U0 P q_rem N m₀ a η γ y p) (targetJointDist W P Qcirc p)
          have htri2 := abs_sub_le (dsExpectedJoint W U0 P q_rem N m₀ a η γ y p)
            (if 0 < W.prob p.1 p.2 then kappa W * P p.1 * Θ p.2 else 0)
            (targetJointDist W P Qcirc p)
          linarith
        have hdiv_close := hδI_uc hζ_mem htar_mem hclose
        rw [jointCondDiv_target_eq_divCost W hP hQcirc_mem] at hdiv_close
        have hI_ge : divCost W P Qcirc - χ ≤ jointCondDiv W (encJointType hN_pos' rule.enc i y) := by
          linarith [(abs_le.mp hdiv_close).1]
        exact ⟨hI_ge, hI_ge.trans (jointCondDiv_le_neg_log_pathProb_div W hN_pos' rule.enc i y hpos_path)⟩
  -- (6) Jump block (first output `y t_first ∈ ZCols W`)
  · intro y t_first ht_Z hbefore
    have htr_le : (rule.trackedAt (Fin.last N) y).card ≤
        (dsRunState W U0 P q_rem N m₀ a η γ N y).tracked.card := by
      dsimp only [rule, dsFinalRule]
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
      split_ifs
      · exact le_rfl
      · exact Finset.card_le_card Finset.sdiff_subset
    have hcardR : ((rule.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ q_rem ≤
        ((dsRunState W U0 P q_rem N m₀ a η γ N y).tracked.card : ℝ) / (kappa W) ^ q_rem :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr htr_le) (pow_nonneg hκ_pos.le _)
    exact hcardR.trans (dsStateAt_jump_bound W hU0 hP q_rem N m₀ hM ha_pos hη hτ hγ_pos
      hγk hCatch4 hγJump hNe_eta hNe_tau hm₀ y t_first ht_Z hbefore)

/-- **Main Single-Block Integer Realization Theorem (`ds_integer_block`, `DU`-ready asymptotic form)**:
    Matches `普通段的整数实现.md` (`DS`) verbatim for blocks of length `N` with
    `h_blk * n ≤ N ≤ n`, `⌈√n⌉ ≤ q - N`, and initial batch size `m₀ / κ^q ≤ M`.
    Uniform over all `P ∈ coreBalancedInputs W`, all `q, N`, and all `m₀` in range. -/
theorem ds_integer_block {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hκ : 1 < kappa W)
    (U0 : Simplex X) (hU0 : U0 ∈ optInputDists W)
    (M η τ χ δ_out h_blk : ℝ)
    (hM : 0 < M) (hη : 0 < η) (hτ : 0 < τ) (hχ : 0 < χ) (hδ_out : 0 < δ_out) (hh : 0 < h_blk) :
    have : Nonempty Y := nonempty_Y_of_dmc W
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (q N : ℕ),
      Nat.ceil (Real.sqrt (n : ℝ)) ≤ q - N →
      h_blk * (n : ℝ) ≤ (N : ℝ) →
      N ≤ n →
      N ≤ q →
      ∀ (P : Simplex X), P ∈ coreBalancedInputs W →
      ∀ (m₀ : ℕ), (m₀ : ℝ) / (kappa W) ^ q ≤ M →
        0 < N ∧
        ∃ rule : DSBlockRule X Y N m₀,
          (rule.trackedAt 0 Fin.elim0 ∪ rule.handoverAt 0 Fin.elim0 = Finset.univ ∧
            Disjoint (rule.trackedAt 0 Fin.elim0) (rule.handoverAt 0 Fin.elim0)) ∧
          (∀ (t : Fin N) (pref : Fin t.1 → Y) (y_next : Y),
            open Classical in
            let compat := (rule.trackedAt t.castSucc pref).filter
              (fun i => 0 < W.prob (rule.enc.encode t i pref) y_next)
            rule.trackedAt t.succ (snocSeq pref y_next) ∪
              rule.handoverAt t.succ (snocSeq pref y_next) = compat ∧
            Disjoint (rule.trackedAt t.succ (snocSeq pref y_next))
              (rule.handoverAt t.succ (snocSeq pref y_next))) ∧
          (∀ (y : Fin N → Y) (i : Fin m₀),
            i ∈ rule.trackedAt (Fin.last N) y → 0 < pathProb W rule.enc i y) ∧
          (∀ y : Fin N → Y,
            ∑ t : Fin (N + 1),
              ((rule.handoverAt t (prefixLen y t)).card : ℝ) / (kappa W) ^ (q - t.1) ≤ τ) ∧
          (∀ (y : Fin N → Y) (hN_pos : 0 < N),
            (∀ t : Fin N, y t ∈ activeOptimalOutputs W) →
            ((rule.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ (q - N) ≤
              (1 + η) * ((m₀ : ℝ) / (kappa W) ^ q) ∧
            ((rule.trackedAt (Fin.last N) y).Nonempty →
              supDist (empOutputDist hN_pos y) (projOptOutput W (empOutputDist hN_pos y)) ≤ δ_out) ∧
            (∀ i ∈ rule.trackedAt (Fin.last N) y,
              divCost W P (projOptOutput W (empOutputDist hN_pos y)) - χ ≤
                jointCondDiv W (encJointType hN_pos rule.enc i y) ∧
              divCost W P (projOptOutput W (empOutputDist hN_pos y)) - χ ≤
                -Real.log (pathProb W rule.enc i y) / (N : ℝ))) ∧
          (∀ (y : Fin N → Y) (t_first : Fin N),
            y t_first ∈ ZCols W →
            (∀ s : Fin N, s < t_first → y s ∈ activeOptimalOutputs W) →
            ((rule.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ (q - N) ≤
              (1 + η) * ((m₀ : ℝ) / (kappa W) ^ q) * kappa W * colLoad W P (y t_first) + τ) := by
  have : Nonempty Y := nonempty_Y_of_dmc W
  obtain ⟨N₀, ε_err, hN₀_pos, hε_pos, hcore⟩ :=
    ds_integer_block_core W hκ U0 hU0 M η τ χ δ_out hM hη hτ hχ hδ_out
  obtain ⟨n₀, hn₀⟩ := asymptotic_block_err_bound hκ hh hε_pos (Fintype.card X) (Fintype.card Y) N₀
  refine ⟨n₀, fun n hn q N hqN hNlo hNhi hNq P hP m₀ hm₀ => ?_⟩
  obtain ⟨hN_ge, hNe_raw⟩ := hn₀ n hn q N hqN hNlo hNhi
  have hNe : (N : ℝ) * dsStepErr W (q - N) N ≤ ε_err := by
    unfold dsStepErr
    have hrew : (N : ℝ) * ((Fintype.card X : ℝ) * ((N : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) /
        (kappa W) ^ (q - N)) =
        (N : ℝ) * (Fintype.card X : ℝ) * ((N : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) /
        (kappa W) ^ (q - N) := by ring
    rw [hrew]
    exact hNe_raw
  have hq_eq : q - N + N = q := Nat.sub_add_cancel hNq
  have hm₀' : (m₀ : ℝ) / (kappa W) ^ (q - N + N) ≤ M := by rwa [hq_eq]
  obtain ⟨rule, h1, h2, h3, h4, h5, h6⟩ := hcore N (q - N) hN_ge hNe P hP m₀ hm₀'
  refine ⟨lt_of_lt_of_le hN₀_pos hN_ge, rule, h1, h2, h3, ?_, ?_, ?_⟩
  · intro y
    simpa only [hq_eq] using h4 y
  · intro y hN_pos hord
    simpa only [hq_eq] using h5 y hN_pos hord
  · intro y t_first ht_Z hbefore
    simpa only [hq_eq] using h6 y t_first ht_Z hbefore

end FeedbackDMC.TrackD
