module

public import FeedbackDMC.TrackC.ConverseR
public import FeedbackDMC.TrackC.ListCoding
public import FeedbackDMC.TrackD.PlanLP
public import RateChecks.PriceBlocks

/-!
# Constant-Multiple Critical Remainder Converse (`DM`)

Formalizes the constant-multiple critical remainder converse (`DM` §1–5):

1. **Auxiliary channel family (`DM` §2)**:
   From `exists_optOutput_divCost_le_B` (`CS`) and real LP strong duality
   (`RatLP.lp_strong_duality_fintype`), we extract `Q₀ ∈ optOutputDists W` and nonnegative dual
   multipliers `u : Y → ℝ` (`U = ∑ u`) satisfying `d_x(0) ≤ B + κ u(S_x) - U`. For small `a ∈ [0, a₀]`,
   `Q_a = (1 - a U) Q₀ + a u` and `V_{a,x} = Q_a(· | S_x)` satisfy
   `a (d_x(a) - B - δ) ≤ ln (κ Q_a(S_x))` together with a uniform conditional second-moment bound
   `Var_{V_{a,x}}[ln(V_{a,x} / W_x)] ≤ 4 |Y| + 2 L²`.
2. **Dynamic pricing potential & finite public reference mixture (`DM` §3)**:
   Piecewise-hyperbolic/linear convex potential `potF` analyzed algebraically via
   `RateChecks.Boundary.slope_bounds`, `price_gain`, `full_price`, `last_price`, `slope_threshold`,
   and `prior_budget`. Truncating block indices at a finite horizon `L(n)` yields a purely finite-sum
   message-independent reference law `refPrefixProb` on output prefixes.
3. **Stopped causal martingale & change of measure (`DM` §4)**:
   A finite-sum conditional-variance causal Chebyshev bound (via `causal_l2_orthogonality` and
   `causal_expect_prefix`, zero `MeasureTheory`) together with `RateChecks.Boundary.prefix_loss`
   establishes the pathwise prefix lower bound `V_i(y^τ) exp(-τ B - 6 δ n) ≤ W_i(y^τ)` outside
   auxiliary probability `≤ 1/6`.
4. **Switching back to real error & main theorems (`DM` §5)**:
   - `DM_converse`: for every finite DMC `W` and `δ > 0`, `∃ S₀ N₀, 1 ≤ S₀ ∧ ∀ j ≥ N₀, ∀ M,
     S₀ * κ^j ≤ M → exp(-j (B + δ)) ≤ optAvgErr W j M`.
   - `exists_DQParams_unconditional`: unconditional non-vacuity of `DQParams W e` for every DMC
     with `2 ≤ disjointSupportCount W < kappa W` and `0 < e < 1/100`.
   - `DM_superconstant_upper`, `DM_superconstant_limit`, and `DM_superconstant_tendsto`:
     converse and full two-sided limit at `R₀(W)` whenever `M_n / κ^n → ∞` and `ln M_n / n → R₀(W)`.
-/

@[expose] public section

namespace FeedbackDMC.TrackD

open Finset BigOperators Filter Topology

/-! ### 1. Auxiliary Distribution Family, Uniform Second Moment, and Conditional-Variance Chebyshev -/

private lemma log_one_add_ge_sub_two_sq_dm {t : ℝ} (ht : |t| ≤ 1 / 2) :
    t - 2 * t ^ 2 ≤ Real.log (1 + t) := by
  have h1 : 0 < 1 + t := by linarith [(abs_le.mp ht).1]
  have h2 : Real.log ((1 + t)⁻¹) ≤ (1 + t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h2
  have h3 : t - 2 * t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
    have hmul : (t - 2 * t ^ 2) * (1 + t) ≤ t := by
      have hid : t - (t - 2 * t ^ 2) * (1 + t) = t ^ 2 * (1 + 2 * t) := by ring
      have hpos : 0 ≤ t ^ 2 * (1 + 2 * t) :=
        mul_nonneg (sq_nonneg t) (by linarith [(abs_le.mp ht).1])
      linarith
    have hrew : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1.ne']; ring
    rw [hrew, le_div_iff₀ h1]
    exact hmul
  linarith

/-- Elementary bound `z * (ln z)^2 ≤ 2` for `z ∈ (0, 1]`. -/
private lemma mul_log_sq_le_two {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    z * (Real.log z) ^ 2 ≤ 2 := by
  let t : ℝ := -Real.log z
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    linarith [Real.log_nonpos hz0.le hz1]
  have hz_eq : z = Real.exp (-t) := by
    dsimp only [t]
    rw [neg_neg, Real.exp_log hz0]
  have hlog_sq : (Real.log z) ^ 2 = t ^ 2 := by dsimp only [t]; ring
  rw [hlog_sq, hz_eq, Real.exp_neg]
  rw [inv_mul_le_iff₀ (Real.exp_pos t)]
  have hsum := Real.sum_le_exp_of_nonneg ht0 3
  have heval : ∑ i ∈ Finset.range 3, t ^ i / (Nat.factorial i : ℝ) = 1 + t + t ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [heval] at hsum
  linarith

/-- Elementary polynomial-vs-exponential bound: for `c > 0`, `x ≥ 0`, `x ≥ 2 A / c^2`, `A * x ≤ exp (c * x)`. -/
private lemma linear_le_exp_of_ge {A c x : ℝ} (hc : 0 < c)
    (hx0 : 0 ≤ x) (hx : 2 * A / c ^ 2 ≤ x) :
    A * x ≤ Real.exp (c * x) := by
  have hcx : 0 ≤ c * x := mul_nonneg hc.le hx0
  have hsum := Real.sum_le_exp_of_nonneg hcx 3
  have heval : ∑ i ∈ Finset.range 3, (c * x) ^ i / (Nat.factorial i : ℝ) =
      1 + c * x + (c * x) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [heval] at hsum
  have hmul : 2 * A ≤ c ^ 2 * x := by
    have := (div_le_iff₀ (sq_pos_of_pos hc)).mp hx
    linarith
  have hquad : A * x ≤ (c * x) ^ 2 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hmul hx0
    nlinarith
  linarith

/-- Uniform upper bound `D(V ‖ W_x) ≤ W.L` for any `V : Simplex Y` supported inside `W.supp x`. -/
private lemma klDiv_le_L_of_supp {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (x : X) (V : Simplex Y) (hsupp : ∀ y : Y, 0 < V y → 0 < W.prob x y) :
    klDiv V (W.prob x) ≤ W.L := by
  have hterm : ∀ y : Y, V y * Real.log (V y / W.prob x y) ≤ V y * W.L := by
    intro y
    rcases eq_or_lt_of_le (V.nonneg y) with hV0 | hVp
    · simp [← hV0]
    · have hWp : 0 < W.prob x y := hsupp y hVp
      have hlogV : Real.log (V y) ≤ 0 := Real.log_nonpos hVp.le (V.le_one y)
      have hlogW : -W.L ≤ Real.log (W.prob x y) := W.neg_L_le_log hWp
      have hdiv : Real.log (V y / W.prob x y) ≤ W.L := by
        rw [Real.log_div hVp.ne' hWp.ne']
        linarith
      exact mul_le_mul_of_nonneg_left hdiv hVp.le
  calc klDiv V (W.prob x)
      = ∑ y : Y, V y * Real.log (V y / W.prob x y) := rfl
    _ ≤ ∑ y : Y, V y * W.L := Finset.sum_le_sum fun y _ => hterm y
    _ = W.L := by rw [← Finset.sum_mul, V.sum_eq_one, one_mul]

/-- Uniform variance bound on the step log-likelihood ratio `ln(V(y)/W(y|x)) - D(V ‖ W_x)`. -/
private lemma kl_second_moment_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (x : X) (V : Simplex Y) (hsupp : ∀ y : Y, 0 < V y → 0 < W.prob x y) :
    ∑ y : Y, V y * ((if 0 < V y then Real.log (V y / W.prob x y) else 0) - klDiv V (W.prob x)) ^ 2 ≤
      4 * (Fintype.card Y : ℝ) + 2 * W.L ^ 2 := by
  let z : Y → ℝ := fun y => if 0 < V y then Real.log (V y / W.prob x y) else 0
  let μ : ℝ := klDiv V (W.prob x)
  have hmean : ∑ y : Y, V y * z y = μ := by
    unfold μ klDiv
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [z]
    rcases eq_or_lt_of_le (V.nonneg y) with h0 | hpos
    · simp [← h0]
    · simp [hpos]
  have hvar : ∑ y : Y, V y * (z y - μ) ^ 2 = (∑ y : Y, V y * (z y) ^ 2) - μ ^ 2 := by
    have hpt : ∀ y : Y, V y * (z y - μ) ^ 2 = V y * (z y) ^ 2 - 2 * μ * (V y * z y) + μ ^ 2 * V y := by
      intro y; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, V.sum_eq_one]
    ring
  have hle_sq : ∑ y : Y, V y * (z y - μ) ^ 2 ≤ ∑ y : Y, V y * (z y) ^ 2 := by
    rw [hvar]; nlinarith [sq_nonneg μ]
  have hpt_sq : ∀ y : Y, V y * (z y) ^ 2 ≤ 4 + 2 * W.L ^ 2 * V y := by
    intro y
    rcases eq_or_lt_of_le (V.nonneg y) with h0 | hVp
    · rw [← h0, zero_mul, mul_zero, add_zero]; norm_num
    · have hWp : 0 < W.prob x y := hsupp y hVp
      have hz_eq : z y = Real.log (V y) - Real.log (W.prob x y) := by
        dsimp only [z]
        simp only [hVp, ↓reduceIte]
        exact Real.log_div hVp.ne' hWp.ne'
      rw [hz_eq]
      have hsq : (Real.log (V y) - Real.log (W.prob x y)) ^ 2 ≤
          2 * (Real.log (V y)) ^ 2 + 2 * (Real.log (W.prob x y)) ^ 2 := by
        nlinarith [sq_nonneg (Real.log (V y) + Real.log (W.prob x y))]
      have hlogW_sq : (Real.log (W.prob x y)) ^ 2 ≤ W.L ^ 2 := by
        have h1 : -W.L ≤ Real.log (W.prob x y) := W.neg_L_le_log hWp
        have h2 : Real.log (W.prob x y) ≤ 0 := W.log_prob_le_zero x y
        nlinarith [W.L_nonneg]
      have hV_log : V y * (Real.log (V y)) ^ 2 ≤ 2 := mul_log_sq_le_two hVp (V.le_one y)
      calc V y * (Real.log (V y) - Real.log (W.prob x y)) ^ 2
          ≤ V y * (2 * (Real.log (V y)) ^ 2 + 2 * (Real.log (W.prob x y)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hVp.le
        _ = 2 * (V y * (Real.log (V y)) ^ 2) + 2 * (Real.log (W.prob x y)) ^ 2 * V y := by ring
        _ ≤ 2 * 2 + 2 * W.L ^ 2 * V y := by
            have h1 := mul_le_mul_of_nonneg_right hlogW_sq (mul_nonneg zero_le_two hVp.le)
            linarith
        _ = 4 + 2 * W.L ^ 2 * V y := by ring
  calc ∑ y : Y, V y * (z y - μ) ^ 2
      ≤ ∑ y : Y, V y * (z y) ^ 2 := hle_sq
    _ ≤ ∑ y : Y, (4 + 2 * W.L ^ 2 * V y) := Finset.sum_le_sum fun y _ => hpt_sq y
    _ = 4 * (Fintype.card Y : ℝ) + 2 * W.L ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, V.sum_eq_one, mul_one]
        ring

/-- Conditional-variance finite-sum causal Chebyshev inequality (requiring NO pointwise bound on `D`). -/
private theorem causal_chebyshev_cond_var {α : Type*} [Fintype α] {n : ℕ}
    (stepProb : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hnn : ∀ s pref a, 0 ≤ stepProb s pref a)
    (hsum : ∀ s pref, ∑ a : α, stepProb s pref a = 1)
    (D : (s : Fin n) → (Fin s.1 → α) → α → ℝ)
    (hmean : ∀ s pref, ∑ a : α, stepProb s pref a * D s pref a = 0)
    {σ2 Δ : ℝ} (hΔ : 0 < Δ)
    (hvar : ∀ s pref, ∑ a : α, stepProb s pref a * (D s pref a) ^ 2 ≤ σ2) :
    (∑ ω : Fin n → α, if Δ ≤ |∑ s : Fin n, D s (trajPref ω s) (ω s)| then causalProb stepProb ω else 0) ≤
      (n : ℝ) * σ2 / Δ ^ 2 := by
  have hstep_sq : ∀ s : Fin n,
      ∑ ω : Fin n → α, causalProb stepProb ω * (D s (trajPref ω s) (ω s)) ^ 2 ≤ σ2 := by
    intro s
    have hk : s.1 + 1 ≤ n := s.2
    let f : (Fin (s.1 + 1) → α) → ℝ := fun p =>
      (D s (fun u => p u.castSucc) (p (Fin.last s.1))) ^ 2
    have hpref := causal_expect_prefix stepProb hsum (s.1 + 1) hk f
    have hEq : (∑ ω : Fin n → α, causalProb stepProb ω * (D s (trajPref ω s) (ω s)) ^ 2) =
        ∑ p : Fin (s.1 + 1) → α,
          causalProb (fun t : Fin (s.1 + 1) => stepProb ⟨t.1, lt_of_lt_of_le t.2 hk⟩) p * f p := by
      rw [← hpref]; rfl
    rw [hEq]
    let e : (Fin (s.1 + 1) → α) ≃ (Fin s.1 → α) × α :=
      { toFun := fun p => (fun i => p i.castSucc, p (Fin.last s.1))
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
    have hinner : ∀ p : Fin s.1 → α,
        (∑ a : α, causalProb (fun t : Fin (s.1 + 1) => stepProb ⟨t.1, lt_of_lt_of_le t.2 hk⟩) (snocSeq p a) *
            f (snocSeq p a)) ≤
        causalProb (fun t : Fin s.1 => stepProb ⟨t.1, lt_trans t.2 s.2⟩) p * σ2 := by
      intro p
      have hterm : ∀ a : α,
          causalProb (fun t : Fin (s.1 + 1) => stepProb ⟨t.1, lt_of_lt_of_le t.2 hk⟩) (snocSeq p a) *
            f (snocSeq p a) =
          causalProb (fun t : Fin s.1 => stepProb ⟨t.1, lt_trans t.2 s.2⟩) p *
            (stepProb s p a * (D s p a) ^ 2) := by
        intro a
        have hcp : causalProb (fun t : Fin (s.1 + 1) => stepProb ⟨t.1, lt_of_lt_of_le t.2 hk⟩) (snocSeq p a) =
            causalProb (fun t : Fin s.1 => stepProb ⟨t.1, lt_trans t.2 s.2⟩) p * stepProb s p a := by
          unfold causalProb
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun t _ => ?_
            have h1 : snocSeq p a t.castSucc = p t := snocSeq_castSucc p a t
            have h2 : trajPref (snocSeq p a) t.castSucc = trajPref p t := by
              funext u; exact snocSeq_castSucc p a ⟨u.1, lt_trans u.2 t.2⟩
            rw [h1, h2]; rfl
          · have h3 : trajPref (snocSeq p a) (Fin.last s.1) = p := by
              funext u; exact snocSeq_castSucc p a u
            rw [h3, snocSeq_last]; rfl
        have hf : f (snocSeq p a) = (D s p a) ^ 2 := by
          dsimp only [f]
          have h1 : (fun u : Fin s.1 => snocSeq p a u.castSucc) = p := by
            funext u; exact snocSeq_castSucc p a u
          rw [h1, snocSeq_last]
        rw [hcp, hf]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hvar s p)
        (causalProb_nonneg (fun t pref a => hnn ⟨t.1, lt_trans t.2 s.2⟩ pref a) p)
    calc (∑ p : Fin s.1 → α, ∑ a : α,
            causalProb (fun t : Fin (s.1 + 1) => stepProb ⟨t.1, lt_of_lt_of_le t.2 hk⟩) (snocSeq p a) *
              f (snocSeq p a))
        ≤ ∑ p : Fin s.1 → α,
            causalProb (fun t : Fin s.1 => stepProb ⟨t.1, lt_trans t.2 s.2⟩) p * σ2 :=
          Finset.sum_le_sum fun p _ => hinner p
      _ = σ2 := by
          rw [← Finset.sum_mul, causalProb_sum_one s.1 _ (fun t pref => hsum ⟨t.1, lt_trans t.2 s.2⟩ pref),
            one_mul]
  have hl2 : ∑ ω : Fin n → α, causalProb stepProb ω * (∑ s : Fin n, D s (trajPref ω s) (ω s)) ^ 2 ≤
      (n : ℝ) * σ2 := by
    rw [causal_l2_orthogonality stepProb hsum D hmean]
    calc ∑ s : Fin n, ∑ ω : Fin n → α, causalProb stepProb ω * (D s (trajPref ω s) (ω s)) ^ 2
        ≤ ∑ _s : Fin n, σ2 := Finset.sum_le_sum fun s _ => hstep_sq s
      _ = (n : ℝ) * σ2 := by simp
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  rw [le_div_iff₀ hΔ2]
  calc (∑ ω : Fin n → α,
          if Δ ≤ |∑ s : Fin n, D s (trajPref ω s) (ω s)| then causalProb stepProb ω else 0) * Δ ^ 2
      = ∑ ω : Fin n → α,
          (if Δ ≤ |∑ s : Fin n, D s (trajPref ω s) (ω s)| then causalProb stepProb ω * Δ ^ 2 else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    _ ≤ ∑ ω : Fin n → α, causalProb stepProb ω * (∑ s : Fin n, D s (trajPref ω s) (ω s)) ^ 2 := by
        refine Finset.sum_le_sum fun ω _ => ?_
        split_ifs with h
        · apply mul_le_mul_of_nonneg_left _ (causalProb_nonneg hnn ω)
          rw [← sq_abs (∑ s : Fin n, D s (trajPref ω s) (ω s))]
          exact pow_le_pow_left₀ hΔ.le h 2
        · exact mul_nonneg (causalProb_nonneg hnn ω) (sq_nonneg _)
    _ ≤ (n : ℝ) * σ2 := hl2

/-- Linearly mixed output distribution `Q_a = (1 - a U) Q₀ + a u`. -/
def mixOut {Y : Type*} [Fintype Y] (Q₀ : Simplex Y) (u : Y → ℝ) (a : ℝ) (y : Y) : ℝ :=
  (1 - a * ∑ y' : Y, u y') * Q₀ y + a * u y

private lemma mixOut_nonneg {Y : Type*} [Fintype Y] (Q₀ : Simplex Y) {u : Y → ℝ}
    (hu : ∀ y, 0 ≤ u y) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a * ∑ y : Y, u y ≤ 1) (y : Y) :
    0 ≤ mixOut Q₀ u a y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (Q₀.nonneg y)) (mul_nonneg ha0 (hu y))

private lemma mixOut_sum_one {Y : Type*} [Fintype Y] (Q₀ : Simplex Y) (u : Y → ℝ) (a : ℝ) :
    ∑ y : Y, mixOut Q₀ u a y = 1 := by
  unfold mixOut
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Q₀.sum_eq_one]
  ring

private lemma rowSuppMass_mixOut {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (Q₀ : Simplex Y) (u : Y → ℝ) (a : ℝ) (x : X) :
    rowSuppMass W (mixOut Q₀ u a) x =
      (1 - a * ∑ y : Y, u y) * rowSuppMass W Q₀ x + a * rowSuppMass W u x := by
  unfold rowSuppMass mixOut
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma rowSuppMass_mixOut_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {Q₀ : Simplex Y} (hQ₀ : Q₀ ∈ optOutputDists W)
    {u : Y → ℝ} (hu : ∀ y, 0 ≤ u y) {a : ℝ} (ha0 : 0 ≤ a)
    (h1m : 1 / 2 ≤ 1 - a * ∑ y : Y, u y) (x : X) :
    0 < rowSuppMass W (mixOut Q₀ u a) x := by
  rw [rowSuppMass_mixOut]
  have h1 : 0 < (1 - a * ∑ y : Y, u y) * rowSuppMass W Q₀ x :=
    mul_pos (by linarith) (rowSuppMass_pos_of_mem_optOutputDists W hQ₀ x)
  have h2 : 0 ≤ a * rowSuppMass W u x := mul_nonneg ha0 (rowSuppMass_nonneg W hu x)
  linarith

/-- Tilted conditional kernel `V_{a, x} = Q_a(· | S_x)` as a `Simplex Y`. -/
noncomputable def mixKernel {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {Q₀ : Simplex Y} (hQ₀ : Q₀ ∈ optOutputDists W)
    {u : Y → ℝ} (hu : ∀ y, 0 ≤ u y) {a : ℝ} (ha0 : 0 ≤ a)
    (h1m : 1 / 2 ≤ 1 - a * ∑ y : Y, u y) (x : X) : Simplex Y where
  val y := tiltedKernel W (mixOut Q₀ u a) x y
  nonneg y := by
    classical
    unfold tiltedKernel
    split_ifs
    · exact div_nonneg (mixOut_nonneg Q₀ hu ha0 (by linarith) y)
        (rowSuppMass_mixOut_pos W hQ₀ hu ha0 h1m x).le
    · exact le_rfl
  sum_eq_one := by
    classical
    unfold tiltedKernel
    have hpos := rowSuppMass_mixOut_pos W hQ₀ hu ha0 h1m x
    have hrew : (∑ y : Y, if 0 < W.prob x y then mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x else 0) =
        (∑ y : Y, if 0 < W.prob x y then mixOut Q₀ u a y else 0) / rowSuppMass W (mixOut Q₀ u a) x := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    rw [hrew, ← rowSuppMass_eq_sum_ite, div_self hpos.ne']

private lemma mixKernel_supp {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {Q₀ : Simplex Y} (hQ₀ : Q₀ ∈ optOutputDists W)
    {u : Y → ℝ} (hu : ∀ y, 0 ≤ u y) {a : ℝ} (ha0 : 0 ≤ a)
    (h1m : 1 / 2 ≤ 1 - a * ∑ y : Y, u y) (x : X) {y : Y}
    (hy : 0 < mixKernel W hQ₀ hu ha0 h1m x y) : 0 < W.prob x y := by
  classical
  change 0 < if 0 < W.prob x y then mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x else 0 at hy
  by_contra hnot
  simp only [hnot, ↓reduceIte] at hy
  exact lt_irrefl 0 hy

/-- `DM` §2 LP duality: extract `Q₀ ∈ 𝒬` and nonnegative `u : Y → ℝ` with `d_x(0) ≤ B + κ u(S_x) - ∑ u`. -/
private lemma exists_dual_multipliers {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ (Q₀ : Simplex Y) (hQ₀ : Q₀ ∈ optOutputDists W) (u : Y → ℝ),
      (∀ y, 0 ≤ u y) ∧
      ∀ x : X, klDiv (tiltedSimplex W hQ₀ x) (W.prob x) ≤
        spherePackingReal W (R0 W) + kappa W * rowSuppMass W u x - ∑ y : Y, u y := by
  obtain ⟨Q₀, hQ₀, hQ₀_le⟩ := exists_optOutput_divCost_le_B W
  let d₀ : X → ℝ := fun x => klDiv (tiltedSimplex W hQ₀ x) (W.prob x)
  let A : (Y ⊕ Unit ⊕ Unit) → X → ℝ
    | Sum.inl y => fun x => -(suppMatQ W x y : ℝ)
    | Sum.inr (Sum.inl ()) => fun _ => -1
    | Sum.inr (Sum.inr ()) => fun _ => 1
  let b : (Y ⊕ Unit ⊕ Unit) → ℝ
    | Sum.inl _ => -(1 / kappa W)
    | Sum.inr (Sum.inl ()) => -1
    | Sum.inr (Sum.inr ()) => 1
  let c : X → ℝ := fun x => -d₀ x
  have hP : ∃ π : X → ℝ, (∀ x, 0 ≤ π x) ∧ ∀ i, b i ≤ ∑ x, A i x * π x := by
    obtain ⟨π₀, hπ₀⟩ := optInputDists_nonempty W
    refine ⟨π₀, π₀.nonneg, ?_⟩
    rintro (y | ⟨⟩ | ⟨⟩)
    · dsimp only [A, b]
      have hcol := hπ₀ y
      rw [colLoad_eq_sum_mul_suppMat] at hcol
      have hrew : (∑ x : X, -((suppMatQ W x y : ℝ)) * π₀ x) = -∑ x : X, π₀ x * (suppMatQ W x y : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hrew]; linarith
    · simp [A, b, π₀.sum_eq_one]
    · simp [A, b, π₀.sum_eq_one]
  have hD : ∃ w : (Y ⊕ Unit ⊕ Unit) → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ x, ∑ i, w i * A i x ≤ c x := by
    let w : (Y ⊕ Unit ⊕ Unit) → ℝ
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl ()) => W.L
      | Sum.inr (Sum.inr ()) => 0
    refine ⟨w, ?_, ?_⟩
    · rintro (y | ⟨⟩ | ⟨⟩) <;> simp [w, W.L_nonneg]
    · intro x
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [w, A, c, zero_mul, neg_zero, Finset.sum_const_zero, zero_add, Fintype.sum_unique,
        mul_neg, mul_one, add_zero]
      linarith [klDiv_tiltedSimplex_le_L W hQ₀ x]
  obtain ⟨π, w, hπ0, hAπ, hw0, hwA, heq⟩ := RatLP.lp_strong_duality_fintype A b c hP hD
  have hπ_sum : ∑ x : X, π x = 1 := by
    have h1 := hAπ (Sum.inr (Sum.inl ()))
    have h2 := hAπ (Sum.inr (Sum.inr ()))
    simp only [A, b, neg_mul, one_mul, Finset.sum_neg_distrib] at h1 h2
    linarith
  let πS : Simplex X := ⟨π, hπ0, hπ_sum⟩
  have hπ_mem : πS ∈ optInputDists W := by
    intro y
    have hy := hAπ (Sum.inl y)
    simp only [A, b, neg_mul, Finset.sum_neg_distrib] at hy
    rw [colLoad_eq_sum_mul_suppMat]
    have hcomm : (∑ x : X, π x * (suppMatQ W x y : ℝ)) = ∑ x : X, (suppMatQ W x y : ℝ) * π x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    dsimp only [πS]
    rw [hcomm]
    linarith
  let v : Y → ℝ := fun y => w (Sum.inl y)
  let lam : ℝ := w (Sum.inr (Sum.inl ())) - w (Sum.inr (Sum.inr ()))
  have hv0 : ∀ y, 0 ≤ v y := fun y => hw0 (Sum.inl y)
  have hκ_pos : 0 < kappa W := kappa_pos W
  have heq_simp : -(∑ x : X, πS x * d₀ x) = -(1 / kappa W) * (∑ y : Y, v y) - lam := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at heq
    simp only [c, b, Fintype.sum_unique, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib] at heq
    have h1 : (∑ x : X, d₀ x * π x) = ∑ x : X, πS x * d₀ x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    have h2 : (∑ y : Y, w (Sum.inl y) * (1 / kappa W)) = (1 / kappa W) * ∑ y : Y, v y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by dsimp [v]; ring
    rw [h1, h2] at heq
    dsimp only [lam]
    linarith
  have hdiv_le : ∑ x : X, πS x * d₀ x ≤ spherePackingReal W (R0 W) := by
    have h := hQ₀_le πS hπ_mem
    rwa [divCost_eq_sum_klDiv W πS hQ₀] at h
  let u : Y → ℝ := fun y => v y / kappa W
  have hu0 : ∀ y, 0 ≤ u y := fun y => div_nonneg (hv0 y) hκ_pos.le
  have hU_eq : ∑ y : Y, u y = (1 / kappa W) * ∑ y : Y, v y := by
    dsimp only [u]; rw [← Finset.sum_div]; ring
  have hlam_le : lam ≤ spherePackingReal W (R0 W) - ∑ y : Y, u y := by
    rw [hU_eq]; linarith
  refine ⟨Q₀, hQ₀, u, hu0, fun x => ?_⟩
  have hx := hwA x
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hx
  simp only [A, c, Fintype.sum_unique, mul_neg, mul_one, Finset.sum_neg_distrib] at hx
  have hrow : ∑ y : Y, w (Sum.inl y) * (suppMatQ W x y : ℝ) = kappa W * rowSuppMass W u x := by
    rw [rowSuppMass_eq_sum_mul_suppMat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [u, v]
    field_simp [hκ_pos.ne']
  rw [hrow] at hx
  change d₀ x ≤ spherePackingReal W (R0 W) + kappa W * rowSuppMass W u x - ∑ y : Y, u y
  dsimp only [lam] at hlam_le
  linarith

/-- Continuity of `a ↦ klDivFun (tiltedKernel W (mixOut Q₀ u a) x) (W.prob x)` on `[0, aMax]`. -/
private lemma continuousOn_mixCost {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {Q₀ : Simplex Y} (hQ₀ : Q₀ ∈ optOutputDists W)
    {u : Y → ℝ} (hu : ∀ y, 0 ≤ u y) {aMax : ℝ}
    (h1m : 1 / 2 ≤ 1 - aMax * ∑ y : Y, u y) (x : X) :
    ContinuousOn (fun a : ℝ => klDivFun (tiltedKernel W (mixOut Q₀ u a) x) (W.prob x))
      (Set.Icc 0 aMax) := by
  classical
  have hU_nn : 0 ≤ ∑ y : Y, u y := Finset.sum_nonneg fun y _ => hu y
  have hrew : ∀ a ∈ Set.Icc (0 : ℝ) aMax,
      klDivFun (tiltedKernel W (mixOut Q₀ u a) x) (W.prob x) =
        ∑ y ∈ W.supp x,
          ((mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) *
            Real.log (mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) -
          (mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) * Real.log (W.prob x y)) := by
    intro a ha
    have h1ma : 1 / 2 ≤ 1 - a * ∑ y : Y, u y := by
      have := mul_le_mul_of_nonneg_right ha.2 hU_nn
      linarith
    have hRpos := rowSuppMass_mixOut_pos W hQ₀ hu ha.1 h1ma x
    unfold klDivFun tiltedKernel DMC.supp
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hWp
    · by_cases hq : mixOut Q₀ u a y = 0
      · simp [hq]
      · have hq_pos : 0 < mixOut Q₀ u a y :=
          lt_of_le_of_ne (mixOut_nonneg Q₀ hu ha.1 (by linarith) y) (Ne.symm hq)
        rw [Real.log_div (div_pos hq_pos hRpos).ne' hWp.ne', mul_sub]
    · simp
  refine ContinuousOn.congr ?_ hrew
  have hR_cont : Continuous (fun a : ℝ => rowSuppMass W (mixOut Q₀ u a) x) := by
    have hEq : (fun a : ℝ => rowSuppMass W (mixOut Q₀ u a) x) =
        fun a => (1 - a * ∑ y : Y, u y) * rowSuppMass W Q₀ x + a * rowSuppMass W u x :=
      funext fun a => rowSuppMass_mixOut W Q₀ u a x
    rw [hEq]
    exact ((continuous_const.sub (continuous_id.mul continuous_const)).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hR_ne : ∀ a ∈ Set.Icc (0 : ℝ) aMax, rowSuppMass W (mixOut Q₀ u a) x ≠ 0 := by
    intro a ha
    have h1ma : 1 / 2 ≤ 1 - a * ∑ y : Y, u y := by
      have := mul_le_mul_of_nonneg_right ha.2 hU_nn
      linarith
    exact (rowSuppMass_mixOut_pos W hQ₀ hu ha.1 h1ma x).ne'
  have hsum_cont : ∀ s : Finset Y,
      (∀ y ∈ s, ContinuousOn (fun a : ℝ =>
          (mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) *
            Real.log (mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) -
          (mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) * Real.log (W.prob x y))
        (Set.Icc 0 aMax)) →
      ContinuousOn (fun a : ℝ => ∑ y ∈ s,
          ((mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) *
            Real.log (mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) -
          (mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) * Real.log (W.prob x y)))
        (Set.Icc 0 aMax) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using continuousOn_const
    | @insert y t hy ih =>
      intro hterm
      have hfun : (fun a : ℝ => ∑ y' ∈ insert y t,
          ((mixOut Q₀ u a y' / rowSuppMass W (mixOut Q₀ u a) x) *
            Real.log (mixOut Q₀ u a y' / rowSuppMass W (mixOut Q₀ u a) x) -
          (mixOut Q₀ u a y' / rowSuppMass W (mixOut Q₀ u a) x) * Real.log (W.prob x y'))) =
          fun a => ((mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) *
            Real.log (mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) -
          (mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x) * Real.log (W.prob x y)) +
          ∑ y' ∈ t, ((mixOut Q₀ u a y' / rowSuppMass W (mixOut Q₀ u a) x) *
            Real.log (mixOut Q₀ u a y' / rowSuppMass W (mixOut Q₀ u a) x) -
          (mixOut Q₀ u a y' / rowSuppMass W (mixOut Q₀ u a) x) * Real.log (W.prob x y')) := by
        funext a; exact Finset.sum_insert hy
      rw [hfun]
      exact (hterm y (Finset.mem_insert_self y t)).add
        (ih fun y' hy' => hterm y' (Finset.mem_insert_of_mem hy'))
  refine hsum_cont (W.supp x) fun y _ => ?_
  have hq_cont : Continuous (fun a : ℝ => mixOut Q₀ u a y) := by
    unfold mixOut
    exact ((continuous_const.sub (continuous_id.mul continuous_const)).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hratio : ContinuousOn (fun a : ℝ => mixOut Q₀ u a y / rowSuppMass W (mixOut Q₀ u a) x)
      (Set.Icc 0 aMax) :=
    hq_cont.continuousOn.div hR_cont.continuousOn hR_ne
  exact (Real.continuous_mul_log.comp_continuousOn hratio).sub (hratio.mul continuousOn_const)

/-- Elementary geometric-linear bound: `∀ l : ℕ, (l + 1) * (1 - θ)^l ≤ 1 / θ^2` for `0 < θ < 1`. -/
private lemma geom_linear_bound {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (l : ℕ) :
    ((l + 1 : ℕ) : ℝ) * (1 - θ) ^ l ≤ 1 / θ ^ 2 := by
  let r : ℝ := 1 - θ
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have h1mr : 1 - r = θ := by dsimp only [r]; ring
  have hG : ∀ k : ℕ, θ * ∑ i ∈ Finset.range (k + 1), r ^ i = 1 - r ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [r]
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      dsimp only [r]; ring
  have hS : ∀ k : ℕ,
      θ * ∑ i ∈ Finset.range (k + 1), ((i + 1 : ℕ) : ℝ) * r ^ i =
        (∑ i ∈ Finset.range (k + 1), r ^ i) - ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [r]
    | succ k ih =>
      conv_lhs => rw [Finset.sum_range_succ]
      rw [mul_add, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      have hpow : r ^ (k + 1 + 1) = r ^ (k + 1) * r := pow_succ r (k + 1)
      rw [hpow]
      push_cast
      dsimp only [r]; ring
  have hGle : ∑ i ∈ Finset.range (l + 1), r ^ i ≤ 1 / θ := by
    rw [le_div_iff₀ hθ0, mul_comm, hG l]
    linarith [pow_nonneg hr0 (l + 1)]
  have hSle : ∑ i ∈ Finset.range (l + 1), ((i + 1 : ℕ) : ℝ) * r ^ i ≤ 1 / θ ^ 2 := by
    have h1 : θ * ∑ i ∈ Finset.range (l + 1), ((i + 1 : ℕ) : ℝ) * r ^ i ≤ 1 / θ := by
      rw [hS l]
      have hnn : 0 ≤ ((l + 1 : ℕ) : ℝ) * r ^ (l + 1) := by positivity
      linarith
    have hmul := (le_div_iff₀ hθ0).mpr (by linarith : (∑ i ∈ Finset.range (l + 1), ((i + 1 : ℕ) : ℝ) * r ^ i) * θ ≤ 1 / θ)
    have hdiv : (1 / θ) / θ = 1 / θ ^ 2 := by field_simp [hθ0.ne']
    linarith
  have hsingle : ((l + 1 : ℕ) : ℝ) * r ^ l ≤
      ∑ i ∈ Finset.range (l + 1), ((i + 1 : ℕ) : ℝ) * r ^ i :=
    Finset.single_le_sum (f := fun i => ((i + 1 : ℕ) : ℝ) * r ^ i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self l))
  exact hsingle.trans hSle

/-- Channel-and-tolerance dependent constants for `DM` §2–3 (independent of blocklength `n`). -/
structure DMSetup {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (δ : ℝ) where
  hδ_pos : 0 < δ
  hδ_half : δ ≤ 1 / 2
  Q₀ : Simplex Y
  hQ₀ : Q₀ ∈ optOutputDists W
  u : Y → ℝ
  hu_nn : ∀ y, 0 ≤ u y
  a₀ : ℝ
  ha₀_pos : 0 < a₀
  h1m_half : 1 / 2 ≤ 1 - a₀ * ∑ y : Y, u y
  hDM2 : ∀ a : ℝ, 0 ≤ a → a ≤ a₀ → ∀ x : X,
    a * (klDivFun (tiltedKernel W (mixOut Q₀ u a) x) (W.prob x) - spherePackingReal W (R0 W) - δ) ≤
      Real.log (kappa W * rowSuppMass W (mixOut Q₀ u a) x)
  θ : ℝ
  hθ_pos : 0 < θ
  hθ_le : θ ≤ 1 / 8
  h8C0θ : 8 * (4 + W.L + spherePackingReal W (R0 W)) * θ ≤ δ / 2
  M₀ : ℝ
  hM₀_ge1 : 1 ≤ M₀
  hM₀_full : ∀ l : ℕ, ((l + 1 : ℕ) : ℝ) * Real.log 2 ≤
    (M₀ * δ ^ 2 * θ / (8 * (4 + W.L + spherePackingReal W (R0 W)) ^ 2)) * ((1 - θ) ^ l)⁻¹
  hM₀_last : ∀ l : ℕ, 2 * (((l + 1 : ℕ) : ℝ) * Real.log 2) ≤
    (M₀ * δ / (2 * (4 + W.L + spherePackingReal W (R0 W)) * (1 + θ))) * ((1 - θ) ^ l)⁻¹

namespace DMSetup

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] {W : DMC X Y} {δ : ℝ}

noncomputable def B (_S : DMSetup W δ) : ℝ := spherePackingReal W (R0 W)
noncomputable def C₀ (_S : DMSetup W δ) : ℝ := 4 + W.L + spherePackingReal W (R0 W)
noncomputable def σ2 (_S : DMSetup W δ) : ℝ := 4 * (Fintype.card Y : ℝ) + 2 * W.L ^ 2
noncomputable def γ (S : DMSetup W δ) : ℝ := S.a₀ * δ / 3

lemma B_nonneg (S : DMSetup W δ) : 0 ≤ S.B := spherePackingReal_nonneg W (R0 W)
lemma B_le_L (S : DMSetup W δ) : S.B ≤ W.L := (B_finite W).2
lemma C₀_ge_four (S : DMSetup W δ) : 4 ≤ S.C₀ := by
  unfold C₀; linarith [W.L_nonneg, spherePackingReal_nonneg W (R0 W)]
lemma C₀_pos (S : DMSetup W δ) : 0 < S.C₀ := by linarith [S.C₀_ge_four]
lemma γ_pos (S : DMSetup W δ) : 0 < S.γ := by
  unfold γ; exact div_pos (mul_pos S.ha₀_pos S.hδ_pos) (by norm_num)
lemma one_sub_θ_pos (S : DMSetup W δ) : 0 < 1 - S.θ := by linarith [S.hθ_le]
lemma one_sub_θ_lt_one (S : DMSetup W δ) : 1 - S.θ < 1 := by linarith [S.hθ_pos]
lemma M₀_pos (S : DMSetup W δ) : 0 < S.M₀ := by linarith [S.hM₀_ge1]

lemma h1m_of_le (S : DMSetup W δ) {a : ℝ} (ha : a ≤ S.a₀) :
    1 / 2 ≤ 1 - a * ∑ y : Y, S.u y := by
  have hU_nn : 0 ≤ ∑ y : Y, S.u y := Finset.sum_nonneg fun y _ => S.hu_nn y
  have := mul_le_mul_of_nonneg_right ha hU_nn
  linarith [S.h1m_half]

noncomputable def kernel (S : DMSetup W δ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ S.a₀) (x : X) :
    Simplex Y :=
  mixKernel W S.hQ₀ S.hu_nn ha0 (S.h1m_of_le ha1) x

noncomputable def cost (S : DMSetup W δ) (a : ℝ) (x : X) : ℝ :=
  klDivFun (tiltedKernel W (mixOut S.Q₀ S.u a) x) (W.prob x)

lemma cost_eq_klDiv (S : DMSetup W δ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ S.a₀) (x : X) :
    S.cost a x = klDiv (S.kernel ha0 ha1 x) (W.prob x) := rfl

lemma cost_nonneg (S : DMSetup W δ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ S.a₀) (x : X) :
    0 ≤ S.cost a x := by
  rw [S.cost_eq_klDiv ha0 ha1 x]
  exact klDiv_nonneg (S.kernel ha0 ha1 x) (W.nonneg x)
    (fun _ hy => mixKernel_supp W S.hQ₀ S.hu_nn ha0 (S.h1m_of_le ha1) x hy)
    (le_of_eq (W.row_sum x))

lemma cost_le_L (S : DMSetup W δ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ S.a₀) (x : X) :
    S.cost a x ≤ W.L := by
  rw [S.cost_eq_klDiv ha0 ha1 x]
  exact klDiv_le_L_of_supp W x (S.kernel ha0 ha1 x)
    (fun _ hy => mixKernel_supp W S.hQ₀ S.hu_nn ha0 (S.h1m_of_le ha1) x hy)

lemma abs_step_drift_le_C0 (S : DMSetup W δ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ S.a₀) (x : X) :
    |S.cost a x - S.B - 2 * δ| ≤ S.C₀ := by
  have h1 := S.cost_nonneg ha0 ha1 x
  have h2 := S.cost_le_L ha0 ha1 x
  have hB0 := S.B_nonneg
  have hδ0 := S.hδ_pos
  have hδh := S.hδ_half
  rw [abs_le]
  unfold C₀ B at *
  constructor <;> linarith

end DMSetup

/-- Construct `DMSetup W δ` for any finite DMC `W` and any `0 < δ ≤ 1/2` (`DM` §2–3). -/
private lemma exists_dmSetup {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    Nonempty (DMSetup W δ) := by
  classical
  obtain ⟨Q₀, hQ₀, u, hu_nn, hdual⟩ := exists_dual_multipliers W
  let U : ℝ := ∑ y : Y, u y
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun y _ => hu_nn y
  let aMax : ℝ := 1 / (2 * (U + 1))
  have haMax_pos : 0 < aMax := by dsimp only [aMax]; positivity
  have h1m_aMax : 1 / 2 ≤ 1 - aMax * U := by
    have hle : aMax * U ≤ 1 / 2 := by
      dsimp only [aMax]
      have hden : 0 < 2 * (U + 1) := by linarith
      rw [one_div_mul_eq_div, div_le_iff₀ hden]
      linarith
    linarith
  have hper_x : ∀ x : X, ∃ ax : ℝ, 0 < ax ∧ ax ≤ aMax ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ ax →
        a * (klDivFun (tiltedKernel W (mixOut Q₀ u a) x) (W.prob x) -
            spherePackingReal W (R0 W) - δ) ≤
          Real.log (kappa W * rowSuppMass W (mixOut Q₀ u a) x) := by
    intro x
    have hκ_pos : 0 < kappa W := kappa_pos W
    have hr₀_ge1 : 1 ≤ kappa W * rowSuppMass W Q₀ x := by
      have h := mul_le_mul_of_nonneg_left (hQ₀ x) hκ_pos.le
      rwa [mul_one_div_cancel hκ_pos.ne'] at h
    rcases eq_or_lt_of_le hr₀_ge1 with hr₀_eq | hr₀_gt1
    · let g : ℝ := kappa W * rowSuppMass W u x - U
      have hcont := continuousOn_mixCost W hQ₀ hu_nn h1m_aMax x
      have hcont0 : ContinuousWithinAt (fun a => klDivFun (tiltedKernel W (mixOut Q₀ u a) x) (W.prob x))
          (Set.Icc 0 aMax) 0 := hcont 0 ⟨le_rfl, haMax_pos.le⟩
      rw [Metric.continuousWithinAt_iff] at hcont0
      obtain ⟨η, hη_pos, hη⟩ := hcont0 (δ / 2) (by linarith)
      let ax : ℝ := min aMax (min (η / 2) (min (1 / (2 * (|g| + 1))) (δ / (4 * (g ^ 2 + 1)))))
      have hax_pos : 0 < ax := by
        dsimp only [ax]
        exact lt_min haMax_pos (lt_min (by linarith) (lt_min (by positivity) (by positivity)))
      refine ⟨ax, hax_pos, min_le_left _ _, fun a ha0 ha_le => ?_⟩
      have ha_aMax : a ≤ aMax := ha_le.trans (min_le_left _ _)
      have ha_η : a < η := lt_of_le_of_lt (ha_le.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
      have hcost_near : klDivFun (tiltedKernel W (mixOut Q₀ u a) x) (W.prob x) ≤
          klDiv (tiltedSimplex W hQ₀ x) (W.prob x) + δ / 2 := by
        have hdist : dist a 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ha0]; exact ha_η
        have hlt := hη ⟨ha0, ha_aMax⟩ hdist
        rw [Real.dist_eq] at hlt
        have h0eq : mixOut Q₀ u 0 = Q₀.val := by funext y; simp [mixOut]
        have h0cost : klDivFun (tiltedKernel W (mixOut Q₀ u 0) x) (W.prob x) =
            klDiv (tiltedSimplex W hQ₀ x) (W.prob x) := by rw [h0eq]; rfl
        rw [h0cost] at hlt
        linarith [(abs_lt.mp hlt).2]
      have harg_eq : kappa W * rowSuppMass W (mixOut Q₀ u a) x = 1 + a * g := by
        rw [rowSuppMass_mixOut, mul_add]
        have h1 : kappa W * ((1 - a * U) * rowSuppMass W Q₀ x) = 1 - a * U := by
          calc kappa W * ((1 - a * U) * rowSuppMass W Q₀ x)
              = (1 - a * U) * (kappa W * rowSuppMass W Q₀ x) := by ring
            _ = (1 - a * U) * 1 := by rw [← hr₀_eq]
            _ = 1 - a * U := mul_one _
        change kappa W * ((1 - a * U) * rowSuppMass W Q₀ x) + kappa W * (a * rowSuppMass W u x) = 1 + a * g
        rw [h1]
        dsimp only [g]; ring
      rw [harg_eq]
      have hag_le : |a * g| ≤ 1 / 2 := by
        have h1 : a ≤ 1 / (2 * (|g| + 1)) :=
          ha_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        rw [abs_mul, abs_of_nonneg ha0]
        have hden : 0 < 2 * (|g| + 1) := by positivity
        have hmul := (le_div_iff₀ hden).mp h1
        nlinarith [abs_nonneg g]
      have hlog := log_one_add_ge_sub_two_sq_dm hag_le
      have hquad : 2 * a * g ^ 2 ≤ δ / 2 := by
        have h1 : a ≤ δ / (4 * (g ^ 2 + 1)) :=
          ha_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hden : 0 < 4 * (g ^ 2 + 1) := by positivity
        have hmul := (le_div_iff₀ hden).mp h1
        nlinarith [sq_nonneg g]
      have hdual_x : klDiv (tiltedSimplex W hQ₀ x) (W.prob x) - spherePackingReal W (R0 W) ≤ g := by
        have h := hdual x
        dsimp only [g, U]; linarith
      have hstep : klDivFun (tiltedKernel W (mixOut Q₀ u a) x) (W.prob x) -
          spherePackingReal W (R0 W) - δ ≤ g - 2 * a * g ^ 2 := by
        linarith
      have hmul_a := mul_le_mul_of_nonneg_left hstep ha0
      nlinarith
    · have hlog_pos : 0 < Real.log (kappa W * rowSuppMass W Q₀ x) := Real.log_pos hr₀_gt1
      have hcont0 : ContinuousAt (fun a : ℝ => Real.log (kappa W * rowSuppMass W (mixOut Q₀ u a) x)) 0 := by
        have hlin : Continuous (fun a : ℝ => kappa W * rowSuppMass W (mixOut Q₀ u a) x) := by
          have hEq : (fun a : ℝ => kappa W * rowSuppMass W (mixOut Q₀ u a) x) =
              fun a => kappa W * ((1 - a * U) * rowSuppMass W Q₀ x + a * rowSuppMass W u x) :=
            funext fun a => by rw [rowSuppMass_mixOut]
          rw [hEq]
          exact continuous_const.mul
            (((continuous_const.sub (continuous_id.mul continuous_const)).mul continuous_const).add
              (continuous_id.mul continuous_const))
        have h0eq : kappa W * rowSuppMass W (mixOut Q₀ u 0) x = kappa W * rowSuppMass W Q₀ x := by
          have : mixOut Q₀ u 0 = Q₀.val := by funext y; simp [mixOut]
          rw [this]
        have hne : kappa W * rowSuppMass W (mixOut Q₀ u 0) x ≠ 0 := by rw [h0eq]; linarith
        exact hlin.continuousAt.log hne
      rw [Metric.continuousAt_iff] at hcont0
      obtain ⟨η, hη_pos, hη⟩ := hcont0 (Real.log (kappa W * rowSuppMass W Q₀ x) / 2) (by linarith)
      let ax : ℝ := min aMax (min (η / 2) (Real.log (kappa W * rowSuppMass W Q₀ x) / (2 * (W.L + 1))))
      have hax_pos : 0 < ax := by
        have hL0 : 0 ≤ W.L := W.L_nonneg
        exact lt_min haMax_pos (lt_min (by linarith) (by positivity))
      refine ⟨ax, hax_pos, min_le_left _ _, fun a ha0 ha_le => ?_⟩
      have ha_aMax : a ≤ aMax := ha_le.trans (min_le_left _ _)
      have ha_η : a < η := lt_of_le_of_lt (ha_le.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
      have hlog_ge : Real.log (kappa W * rowSuppMass W Q₀ x) / 2 ≤
          Real.log (kappa W * rowSuppMass W (mixOut Q₀ u a) x) := by
        have hdist : dist a 0 < η := by rw [Real.dist_eq, sub_zero, abs_of_nonneg ha0]; exact ha_η
        have hlt := hη hdist
        rw [Real.dist_eq] at hlt
        have h0eq : mixOut Q₀ u 0 = Q₀.val := by funext y; simp [mixOut]
        rw [h0eq] at hlt
        linarith [(abs_lt.mp hlt).1]
      have h1ma : 1 / 2 ≤ 1 - a * U := by
        have := mul_le_mul_of_nonneg_right ha_aMax hU_nn; linarith
      have hcost_le : klDivFun (tiltedKernel W (mixOut Q₀ u a) x) (W.prob x) ≤ W.L :=
        klDiv_le_L_of_supp W x (mixKernel W hQ₀ hu_nn ha0 h1ma x)
          (fun _ hy => mixKernel_supp W hQ₀ hu_nn ha0 h1ma x hy)
      have hprod_le : a * (klDivFun (tiltedKernel W (mixOut Q₀ u a) x) (W.prob x) -
          spherePackingReal W (R0 W) - δ) ≤ Real.log (kappa W * rowSuppMass W Q₀ x) / 2 := by
        have hle1 : klDivFun (tiltedKernel W (mixOut Q₀ u a) x) (W.prob x) -
            spherePackingReal W (R0 W) - δ ≤ W.L + 1 := by
          linarith [spherePackingReal_nonneg W (R0 W)]
        have ha_b : a ≤ Real.log (kappa W * rowSuppMass W Q₀ x) / (2 * (W.L + 1)) :=
          ha_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hden : 0 < 2 * (W.L + 1) := by linarith [W.L_nonneg]
        have hmul := (le_div_iff₀ hden).mp ha_b
        have h2 := mul_le_mul_of_nonneg_left hle1 ha0
        linarith
      exact hprod_le.trans hlog_ge
  choose ax hax_pos hax_le hax_spec using hper_x
  let a₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty ax
  have ha₀_pos : 0 < a₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ => hax_pos x
  have ha₀_le_aMax : a₀ ≤ aMax := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (Finset.inf'_le ax (Finset.mem_univ x₀)).trans (hax_le x₀)
  have h1m_a₀ : 1 / 2 ≤ 1 - a₀ * U := by
    have := mul_le_mul_of_nonneg_right ha₀_le_aMax hU_nn; linarith
  let C₀ : ℝ := 4 + W.L + spherePackingReal W (R0 W)
  have hC₀_ge4 : 4 ≤ C₀ := by dsimp only [C₀]; linarith [W.L_nonneg, spherePackingReal_nonneg W (R0 W)]
  have hC₀_pos : 0 < C₀ := by linarith
  let θ : ℝ := min (1 / 16) (δ / (16 * C₀))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le : θ ≤ 1 / 8 := (min_le_left _ _).trans (by norm_num)
  have hθ_lt1 : θ < 1 := by linarith
  have h8C0θ : 8 * C₀ * θ ≤ δ / 2 := by
    have h1 : θ ≤ δ / (16 * C₀) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * C₀)).mp h1
    linarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2
    rwa [Real.log_exp] at this
  let M₀ : ℝ := max 1 (max (8 * C₀ ^ 2 / (δ ^ 2 * θ ^ 3)) (4 * C₀ * (1 + θ) / (δ * θ ^ 2)))
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_full : ∀ l : ℕ, ((l + 1 : ℕ) : ℝ) * Real.log 2 ≤
      (M₀ * δ ^ 2 * θ / (8 * C₀ ^ 2)) * ((1 - θ) ^ l)⁻¹ := by
    intro l
    have hpow_pos : 0 < (1 - θ) ^ l := pow_pos (by linarith) l
    have hgeom := geom_linear_bound hθ_pos hθ_lt1 l
    have hM1 : 8 * C₀ ^ 2 / (δ ^ 2 * θ ^ 3) ≤ M₀ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hcoef : 1 / θ ^ 2 ≤ M₀ * δ ^ 2 * θ / (8 * C₀ ^ 2) := by
      have hden1 : 0 < δ ^ 2 * θ ^ 3 := by positivity
      have hden2 : 0 < 8 * C₀ ^ 2 := by positivity
      have hmul := (div_le_iff₀ hden1).mp hM1
      rw [div_le_div_iff₀ (sq_pos_of_pos hθ_pos) hden2]
      nlinarith
    have h1 : ((l + 1 : ℕ) : ℝ) * Real.log 2 * (1 - θ) ^ l ≤ 1 / θ ^ 2 := by
      have hle : ((l + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((l + 1 : ℕ) : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact (mul_le_mul_of_nonneg_right hle hpow_pos.le).trans hgeom
    have h2 := h1.trans hcoef
    exact (le_mul_inv_iff₀ hpow_pos).mpr h2
  have hM₀_last : ∀ l : ℕ, 2 * (((l + 1 : ℕ) : ℝ) * Real.log 2) ≤
      (M₀ * δ / (2 * C₀ * (1 + θ))) * ((1 - θ) ^ l)⁻¹ := by
    intro l
    have hpow_pos : 0 < (1 - θ) ^ l := pow_pos (by linarith) l
    have hgeom := geom_linear_bound hθ_pos hθ_lt1 l
    have hM2 : 4 * C₀ * (1 + θ) / (δ * θ ^ 2) ≤ M₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hcoef : 2 / θ ^ 2 ≤ M₀ * δ / (2 * C₀ * (1 + θ)) := by
      have hden1 : 0 < δ * θ ^ 2 := by positivity
      have hden2 : 0 < 2 * C₀ * (1 + θ) := by positivity
      have hmul := (div_le_iff₀ hden1).mp hM2
      rw [div_le_div_iff₀ (sq_pos_of_pos hθ_pos) hden2]
      nlinarith
    have h1 : 2 * (((l + 1 : ℕ) : ℝ) * Real.log 2) * (1 - θ) ^ l ≤ 2 / θ ^ 2 := by
      have hle : ((l + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((l + 1 : ℕ) : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hle hpow_pos.le
      have hrew : 2 * (((l + 1 : ℕ) : ℝ) * Real.log 2) * (1 - θ) ^ l =
          2 * (((l + 1 : ℕ) : ℝ) * Real.log 2 * (1 - θ) ^ l) := by ring
      have h2div : 2 * (1 / θ ^ 2) = 2 / θ ^ 2 := by ring
      rw [hrew]
      linarith [hgeom]
    have h2 := h1.trans hcoef
    exact (le_mul_inv_iff₀ hpow_pos).mpr h2
  exact ⟨{
    hδ_pos := hδ_pos
    hδ_half := hδ_half
    Q₀ := Q₀
    hQ₀ := hQ₀
    u := u
    hu_nn := hu_nn
    a₀ := a₀
    ha₀_pos := ha₀_pos
    h1m_half := h1m_a₀
    hDM2 := fun a ha0 ha_le x => hax_spec x a ha0 (ha_le.trans (Finset.inf'_le ax (Finset.mem_univ x)))
    θ := θ
    hθ_pos := hθ_pos
    hθ_le := hθ_le
    h8C0θ := h8C0θ
    M₀ := M₀
    hM₀_ge1 := hM₀_ge1
    hM₀_full := hM₀_full
    hM₀_last := hM₀_last }⟩

/-! ### 2. Dynamic Pricing Potential `potF` & Block Pricing Configuration (`DM` §3) -/

/-- Piecewise hyperbolic/linear convex potential `f(y)` from `DM` §3. -/
noncomputable def potF (M₀ T a₀ gStar y : ℝ) : ℝ :=
  if y ≤ T - gStar then M₀ * T / (T - y)
  else M₀ * T / gStar + a₀ * (y - T + gStar)

private lemma potF_nonneg {M₀ T a₀ gStar : ℝ} (hM₀ : 0 < M₀) (hT : 0 < T)
    (ha₀ : 0 < a₀) (hgStar : 0 < gStar) (y : ℝ) :
    0 ≤ potF M₀ T a₀ gStar y := by
  unfold potF
  split_ifs with h
  · exact div_nonneg (mul_pos hM₀ hT).le (by linarith)
  · push Not at h
    exact add_nonneg (div_nonneg (mul_pos hM₀ hT).le hgStar.le) (mul_nonneg ha₀.le (by linarith))

private lemma potF_zero_eq {M₀ T a₀ gStar : ℝ} (hT : 0 < T) (hg : gStar ≤ T) :
    potF M₀ T a₀ gStar 0 = M₀ := by
  unfold potF
  have h0 : (0 : ℝ) ≤ T - gStar := by linarith
  simp only [h0, ↓reduceIte, sub_zero]
  exact mul_div_cancel_right₀ M₀ hT.ne'

/-- Uniform lower bound `M₀ * T / max (T - y) gStar ≤ potF y` across both regimes (Catch #10). -/
private lemma potF_ge_div_max {M₀ T a₀ gStar : ℝ} (ha₀ : 0 < a₀) (y : ℝ) :
    M₀ * T / max (T - y) gStar ≤ potF M₀ T a₀ gStar y := by
  unfold potF
  split_ifs with h
  · have hmax : max (T - y) gStar = T - y := max_eq_left (by linarith)
    rw [hmax]
  · push Not at h
    have hmax : max (T - y) gStar = gStar := max_eq_right (by linarith)
    rw [hmax]
    have hlin : 0 ≤ a₀ * (y - T + gStar) := mul_nonneg ha₀.le (by linarith)
    linarith

/-- Lower bound `a₀ * T ≤ potF y` whenever `2 * T ≤ y` (trigger threshold). -/
private lemma potF_ge_linear_of_trigger {M₀ T a₀ gStar : ℝ} (hM₀ : 0 < M₀) (hT : 0 < T)
    (ha₀ : 0 < a₀) (hgStar : 0 < gStar) {y : ℝ} (hy : 2 * T ≤ y) :
    a₀ * T ≤ potF M₀ T a₀ gStar y := by
  unfold potF
  have hnot : ¬ (y ≤ T - gStar) := by linarith
  simp only [hnot, ↓reduceIte]
  have h1 : 0 ≤ M₀ * T / gStar := div_nonneg (mul_pos hM₀ hT).le hgStar.le
  have h2 : a₀ * T ≤ a₀ * (y - T + gStar) := mul_le_mul_of_nonneg_left (by linarith) ha₀.le
  linarith

/-- Purely algebraic single-step slope comparison for `potF` via `RateChecks.Boundary.slope_bounds`. -/
private lemma potF_step_le {M₀ T a₀ gStar θ g y₁ y₂ : ℝ}
    (hM₀ : 0 < M₀) (hT : 0 < T) (ha₀ : 0 < a₀) (hgStar : 0 < gStar)
    (hgStar_sq : gStar ^ 2 = M₀ * T / a₀)
    (hθ0 : 0 ≤ θ) (hθ8 : θ ≤ 1 / 8) (hg : 0 < g)
    (h1_lo : (1 - 2 * θ) * g ≤ max (T - y₁) gStar) (h1_hi : max (T - y₁) gStar ≤ (1 + θ) * g)
    (h2_lo : (1 - 2 * θ) * g ≤ max (T - y₂) gStar) (h2_hi : max (T - y₂) gStar ≤ (1 + θ) * g) :
    let a := M₀ * T / g ^ 2
    potF M₀ T a₀ gStar y₂ - potF M₀ T a₀ gStar y₁ ≤ a * (y₂ - y₁) + 8 * θ * a * |y₂ - y₁| := by
  dsimp only
  set a : ℝ := M₀ * T / g ^ 2
  have ha_pos : 0 < a := div_pos (mul_pos hM₀ hT) (sq_pos_of_pos hg)
  have hsec_band : ∀ u₁ u₂ : ℝ,
      (1 - 2 * θ) * g ≤ u₁ → u₁ ≤ (1 + θ) * g →
      (1 - 2 * θ) * g ≤ u₂ → u₂ ≤ (1 + θ) * g →
      |M₀ * T / (u₁ * u₂) - a| ≤ 8 * θ * a := by
    intro u₁ u₂ hu1l hu1h hu2l hu2h
    have h12 : 0 < 1 - 2 * θ := by linarith
    have hu1_pos : 0 < u₁ := lt_of_lt_of_le (mul_pos h12 hg) hu1l
    have hu2_pos : 0 < u₂ := lt_of_lt_of_le (mul_pos h12 hg) hu2l
    let x : ℝ := Real.sqrt (u₁ * u₂) / g
    have hx_lo : 1 - 2 * θ ≤ x := by
      dsimp only [x]
      rw [le_div_iff₀ hg]
      have hprod : ((1 - 2 * θ) * g) ^ 2 ≤ u₁ * u₂ := by
        rw [sq]; exact mul_le_mul hu1l hu2l (mul_pos h12 hg).le hu1_pos.le
      calc (1 - 2 * θ) * g = Real.sqrt (((1 - 2 * θ) * g) ^ 2) :=
            (Real.sqrt_sq (mul_pos h12 hg).le).symm
        _ ≤ Real.sqrt (u₁ * u₂) := Real.sqrt_le_sqrt hprod
    have hx_hi : x ≤ 1 + θ := by
      dsimp only [x]
      rw [div_le_iff₀ hg]
      have hprod : u₁ * u₂ ≤ ((1 + θ) * g) ^ 2 := by
        rw [sq]; exact mul_le_mul hu1h hu2h hu2_pos.le (by positivity)
      calc Real.sqrt (u₁ * u₂) ≤ Real.sqrt (((1 + θ) * g) ^ 2) := Real.sqrt_le_sqrt hprod
        _ = (1 + θ) * g := Real.sqrt_sq (by positivity)
    have hsb := RateChecks.Boundary.slope_bounds hθ0 hθ8 hx_lo hx_hi
    have hx2 : 1 / x ^ 2 = g ^ 2 / (u₁ * u₂) := by
      dsimp only [x]
      rw [div_pow, Real.sq_sqrt (mul_pos hu1_pos hu2_pos).le]
      field_simp [hg.ne', hu1_pos.ne', hu2_pos.ne']
    rw [hx2] at hsb
    have hratio : M₀ * T / (u₁ * u₂) = a * (g ^ 2 / (u₁ * u₂)) := by
      dsimp only [a]; field_simp [hg.ne', hu1_pos.ne', hu2_pos.ne']
    rw [hratio, abs_le]
    have hlo := mul_le_mul_of_nonneg_left hsb.1 ha_pos.le
    have hhi := mul_le_mul_of_nonneg_left hsb.2 ha_pos.le
    constructor <;> linarith
  have hlin_from_sec : ∀ s d : ℝ, |s - a| ≤ 8 * θ * a → s * d ≤ a * d + 8 * θ * a * |d| := by
    intro s d hs
    have h1 : (s - a) * d ≤ |(s - a) * d| := le_abs_self _
    rw [abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hs (abs_nonneg d)
    linarith
  have ha0_eq : a₀ = M₀ * T / (gStar * gStar) := by
    rw [← sq, hgStar_sq]
    field_simp [ha₀.ne', (mul_pos hM₀ hT).ne']
  have hsame_le : ∀ z₁ z₂ : ℝ, z₁ ≤ T - gStar → z₂ ≤ T - gStar →
      (1 - 2 * θ) * g ≤ T - z₁ → T - z₁ ≤ (1 + θ) * g →
      (1 - 2 * θ) * g ≤ T - z₂ → T - z₂ ≤ (1 + θ) * g →
      potF M₀ T a₀ gStar z₂ - potF M₀ T a₀ gStar z₁ ≤ a * (z₂ - z₁) + 8 * θ * a * |z₂ - z₁| := by
    intro z₁ z₂ hz1 hz2 hl1 hh1 hl2 hh2
    unfold potF
    simp only [hz1, hz2, ↓reduceIte]
    have hpos1 : 0 < T - z₁ := by linarith
    have hpos2 : 0 < T - z₂ := by linarith
    have hdiff : M₀ * T / (T - z₂) - M₀ * T / (T - z₁) =
        (M₀ * T / ((T - z₁) * (T - z₂))) * (z₂ - z₁) := by
      field_simp [hpos1.ne', hpos2.ne']; ring
    rw [hdiff]
    exact hlin_from_sec _ _ (hsec_band (T - z₁) (T - z₂) hl1 hh1 hl2 hh2)
  have hsame_ge : ∀ z₁ z₂ : ℝ, T - gStar ≤ z₁ → T - gStar ≤ z₂ →
      (1 - 2 * θ) * g ≤ gStar → gStar ≤ (1 + θ) * g →
      potF M₀ T a₀ gStar z₂ - potF M₀ T a₀ gStar z₁ ≤ a * (z₂ - z₁) + 8 * θ * a * |z₂ - z₁| := by
    intro z₁ z₂ hz1 hz2 hgl hgh
    have heval : ∀ z : ℝ, T - gStar ≤ z → potF M₀ T a₀ gStar z = M₀ * T / gStar + a₀ * (z - T + gStar) := by
      intro z hz
      unfold potF
      split_ifs with h
      · have hEq : z = T - gStar := le_antisymm h hz
        rw [hEq]; ring_nf
      · rfl
    rw [heval z₁ hz1, heval z₂ hz2]
    have hdiff : (M₀ * T / gStar + a₀ * (z₂ - T + gStar)) -
        (M₀ * T / gStar + a₀ * (z₁ - T + gStar)) = a₀ * (z₂ - z₁) := by ring
    rw [hdiff, ha0_eq]
    exact hlin_from_sec _ _ (hsec_band gStar gStar hgl hgh hgl hgh)
  by_cases hy1 : y₁ ≤ T - gStar
  · have hm1 : max (T - y₁) gStar = T - y₁ := max_eq_left (by linarith)
    rw [hm1] at h1_lo h1_hi
    by_cases hy2 : y₂ ≤ T - gStar
    · have hm2 : max (T - y₂) gStar = T - y₂ := max_eq_left (by linarith)
      rw [hm2] at h2_lo h2_hi
      exact hsame_le y₁ y₂ hy1 hy2 h1_lo h1_hi h2_lo h2_hi
    · push Not at hy2
      have hm2 : max (T - y₂) gStar = gStar := max_eq_right (by linarith)
      rw [hm2] at h2_lo h2_hi
      let ym : ℝ := T - gStar
      have hp1 := hsame_le y₁ ym hy1 le_rfl h1_lo h1_hi (by dsimp [ym]; linarith) (by dsimp [ym]; linarith)
      have hp2 := hsame_ge ym y₂ le_rfl hy2.le h2_lo h2_hi
      have habs : |ym - y₁| + |y₂ - ym| = |y₂ - y₁| := by
        rw [abs_of_nonneg (by dsimp [ym]; linarith), abs_of_nonneg (by dsimp [ym]; linarith),
          abs_of_nonneg (by linarith)]
        ring
      have hmul : 8 * θ * a * |ym - y₁| + 8 * θ * a * |y₂ - ym| = 8 * θ * a * |y₂ - y₁| := by
        rw [← mul_add, habs]
      linarith
  · push Not at hy1
    have hm1 : max (T - y₁) gStar = gStar := max_eq_right (by linarith)
    rw [hm1] at h1_lo h1_hi
    by_cases hy2 : y₂ ≤ T - gStar
    · have hm2 : max (T - y₂) gStar = T - y₂ := max_eq_left (by linarith)
      rw [hm2] at h2_lo h2_hi
      let ym : ℝ := T - gStar
      have hp1 := hsame_ge y₁ ym hy1.le le_rfl h1_lo h1_hi
      have hp2 := hsame_le ym y₂ le_rfl hy2 (by dsimp [ym]; linarith) (by dsimp [ym]; linarith) h2_lo h2_hi
      have habs : |ym - y₁| + |y₂ - ym| = |y₂ - y₁| := by
        rw [abs_of_nonpos (by dsimp [ym]; linarith), abs_of_nonpos (by dsimp [ym]; linarith),
          abs_of_nonpos (by linarith)]
        ring
      have hmul : 8 * θ * a * |ym - y₁| + 8 * θ * a * |y₂ - ym| = 8 * θ * a * |y₂ - y₁| := by
        rw [← mul_add, habs]
      linarith
    · push Not at hy2
      exact hsame_ge y₁ y₂ hy1.le hy2.le h1_lo h1_hi

/-- Blocklength-specific dynamic pricing configuration (`n` large enough, finite block cutoff `L`). -/
structure DMBlockCfg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (δ : ℝ) where
  S : DMSetup W δ
  n : ℕ
  hn_pos : 0 < n
  L : ℕ
  hgStar_le_T : Real.sqrt (S.M₀ * (δ * (n : ℝ)) / S.a₀) ≤ δ * (n : ℝ)
  h2C0_le_gStar : 2 * S.C₀ / S.θ ≤ Real.sqrt (S.M₀ * (δ * (n : ℝ)) / S.a₀)
  hC0_le_T : S.C₀ ≤ δ * (n : ℝ)
  h6M0_le : 6 * S.M₀ ≤ S.a₀ * (δ * (n : ℝ))
  hL_small : (1 - S.θ) * (2 * S.C₀ * (n : ℝ) * (1 - S.θ) ^ L) <
    Real.sqrt (S.M₀ * (δ * (n : ℝ)) / S.a₀)

namespace DMBlockCfg

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] {W : DMC X Y} {δ : ℝ}

noncomputable def T (cfg : DMBlockCfg W δ) : ℝ := δ * (cfg.n : ℝ)
noncomputable def gStar (cfg : DMBlockCfg W δ) : ℝ :=
  Real.sqrt (cfg.S.M₀ * cfg.T / cfg.S.a₀)

lemma n_posR (cfg : DMBlockCfg W δ) : (0 : ℝ) < (cfg.n : ℝ) := Nat.cast_pos.mpr cfg.hn_pos
lemma T_pos (cfg : DMBlockCfg W δ) : 0 < cfg.T := mul_pos cfg.S.hδ_pos cfg.n_posR
lemma gStar_pos (cfg : DMBlockCfg W δ) : 0 < cfg.gStar := by
  unfold gStar
  exact Real.sqrt_pos.mpr (div_pos (mul_pos cfg.S.M₀_pos cfg.T_pos) cfg.S.ha₀_pos)
lemma gStar_sq (cfg : DMBlockCfg W δ) : cfg.gStar ^ 2 = cfg.S.M₀ * cfg.T / cfg.S.a₀ :=
  Real.sq_sqrt (div_nonneg (mul_pos cfg.S.M₀_pos cfg.T_pos).le cfg.S.ha₀_pos.le)

noncomputable def f (cfg : DMBlockCfg W δ) (y : ℝ) : ℝ :=
  potF cfg.S.M₀ cfg.T cfg.S.a₀ cfg.gStar y

noncomputable def blockG (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) : ℝ :=
  2 * cfg.S.C₀ * (cfg.n : ℝ) * (1 - cfg.S.θ) ^ l.1

lemma blockG_pos (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) : 0 < cfg.blockG l := by
  unfold blockG
  have := cfg.S.C₀_pos; have := cfg.n_posR; have := cfg.S.one_sub_θ_pos
  positivity

noncomputable def blockLen (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) : ℕ :=
  max 1 (Nat.floor (cfg.S.θ * cfg.blockG l / cfg.S.C₀))

lemma one_le_blockLen (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) : 1 ≤ cfg.blockLen l :=
  le_max_left _ _

lemma blockLen_pos (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) : 0 < cfg.blockLen l :=
  lt_of_lt_of_le Nat.zero_lt_one (cfg.one_le_blockLen l)

noncomputable def blockPrice (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) : ℝ :=
  min cfg.S.a₀ (cfg.S.M₀ * cfg.T / (cfg.blockG l) ^ 2)

lemma blockPrice_nonneg (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) : 0 ≤ cfg.blockPrice l :=
  le_min cfg.S.ha₀_pos.le (div_nonneg (mul_pos cfg.S.M₀_pos cfg.T_pos).le (sq_nonneg _))

lemma blockPrice_le_a0 (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) : cfg.blockPrice l ≤ cfg.S.a₀ :=
  min_le_left _ _

lemma blockPrice_eq_of_ge_gStar (cfg : DMBlockCfg W δ) {l : Fin (cfg.L + 1)}
    (hg : cfg.gStar ≤ cfg.blockG l) :
    cfg.blockPrice l = cfg.S.M₀ * cfg.T / (cfg.blockG l) ^ 2 := by
  unfold blockPrice
  apply min_eq_right
  have hsq : cfg.gStar ^ 2 ≤ (cfg.blockG l) ^ 2 :=
    pow_le_pow_left₀ cfg.gStar_pos.le hg 2
  rw [cfg.gStar_sq] at hsq
  have h1 := (div_le_iff₀ cfg.S.ha₀_pos).mp hsq
  rw [div_le_iff₀ (sq_pos_of_pos (cfg.blockG_pos l))]
  linarith

lemma blockLen_bounds_of_ge_gStar (cfg : DMBlockCfg W δ) {l : Fin (cfg.L + 1)}
    (hg : cfg.gStar ≤ cfg.blockG l) :
    cfg.S.θ * cfg.blockG l / (2 * cfg.S.C₀) ≤ (cfg.blockLen l : ℝ) ∧
    (cfg.blockLen l : ℝ) ≤ cfg.S.θ * cfg.blockG l / cfg.S.C₀ := by
  have hge2 : 2 ≤ cfg.S.θ * cfg.blockG l / cfg.S.C₀ := by
    have h1 := cfg.h2C0_le_gStar.trans hg
    have h2 := (div_le_iff₀ cfg.S.hθ_pos).mp h1
    rw [le_div_iff₀ cfg.S.C₀_pos]
    linarith
  have hfl1 : 1 ≤ Nat.floor (cfg.S.θ * cfg.blockG l / cfg.S.C₀) :=
    Nat.le_floor (by linarith)
  have hlen : cfg.blockLen l = Nat.floor (cfg.S.θ * cfg.blockG l / cfg.S.C₀) :=
    max_eq_right hfl1
  rw [hlen]
  constructor
  · have hlt := Nat.lt_floor_add_one (cfg.S.θ * cfg.blockG l / cfg.S.C₀)
    have hhalf : cfg.S.θ * cfg.blockG l / (2 * cfg.S.C₀) =
        (cfg.S.θ * cfg.blockG l / cfg.S.C₀) / 2 := by ring
    linarith
  · exact Nat.floor_le (by linarith)

noncomputable def blockFee (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) : ℝ :=
  ((l.1 + 1 : ℕ) : ℝ) * Real.log 2

/-- Truncated geometric block prior on `Fin (L + 1)` summing to `1` and dominating `2^{-(l+1)}`. -/
noncomputable def blockPrior (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) : ℝ :=
  if l.1 = 0 then (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (cfg.L + 1) else (1 / 2 : ℝ) ^ (l.1 + 1)

lemma blockPrior_nonneg (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) : 0 ≤ cfg.blockPrior l := by
  unfold blockPrior
  split_ifs <;> positivity

lemma exp_neg_blockFee_le_blockPrior (cfg : DMBlockCfg W δ) (l : Fin (cfg.L + 1)) :
    Real.exp (-cfg.blockFee l) ≤ cfg.blockPrior l := by
  have hpow : Real.exp (-cfg.blockFee l) = (1 / 2 : ℝ) ^ (l.1 + 1) := by
    unfold blockFee
    rw [← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [hpow]
  unfold blockPrior
  split_ifs with h0
  · rw [h0, zero_add, pow_one]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (cfg.L + 1) := by positivity
    linarith
  · exact le_rfl

lemma blockPrior_sum_one (cfg : DMBlockCfg W δ) :
    ∑ l : Fin (cfg.L + 1), cfg.blockPrior l = 1 := by
  have hgeom : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hsplit : ∑ l : Fin (cfg.L + 1), cfg.blockPrior l =
      (1 / 2 : ℝ) ^ (cfg.L + 1) + ∑ l : Fin (cfg.L + 1), (1 / 2 : ℝ) ^ (l.1 + 1) := by
    have hpt : ∀ l : Fin (cfg.L + 1), cfg.blockPrior l =
        (if l.1 = 0 then (1 / 2 : ℝ) ^ (cfg.L + 1) else 0) + (1 / 2 : ℝ) ^ (l.1 + 1) := by
      intro l
      unfold blockPrior
      split_ifs with h0
      · rw [h0]; ring
      · ring
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (0 : Fin (cfg.L + 1))]
    · simp
    · intro l _ hne
      have h0 : l.1 ≠ 0 := fun h => hne (Fin.ext h)
      simp [h0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsplit, Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1)), hgeom cfg.L]
  ring

/-- Canonical block index `l ∈ Fin (L + 1)` chosen from current drift `y`. -/
noncomputable def chooseBlock (cfg : DMBlockCfg W δ) (y : ℝ) : Fin (cfg.L + 1) := by
  classical
  let z : ℝ := max (cfg.T - y) cfg.gStar
  let S : Finset (Fin (cfg.L + 1)) := Finset.univ.filter (fun l => z ≤ cfg.blockG l)
  exact if h : S.Nonempty then S.max' h else 0

lemma chooseBlock_spec (cfg : DMBlockCfg W δ) {y : ℝ} (hy : |y| ≤ (cfg.n : ℝ) * cfg.S.C₀) :
    let l := cfg.chooseBlock y
    (1 - cfg.S.θ) * cfg.blockG l < max (cfg.T - y) cfg.gStar ∧
    max (cfg.T - y) cfg.gStar ≤ cfg.blockG l ∧
    cfg.gStar ≤ cfg.blockG l := by
  classical
  dsimp only
  set z : ℝ := max (cfg.T - y) cfg.gStar
  set S : Finset (Fin (cfg.L + 1)) := Finset.univ.filter (fun l => z ≤ cfg.blockG l)
  have hz_le_g0 : z ≤ cfg.blockG 0 := by
    unfold blockG
    simp only [Fin.val_zero, pow_zero, mul_one]
    have hTy : cfg.T - y ≤ 2 * cfg.S.C₀ * (cfg.n : ℝ) := by
      have hy_lo : -((cfg.n : ℝ) * cfg.S.C₀) ≤ y := (abs_le.mp hy).1
      have hT_le : cfg.T ≤ cfg.S.C₀ * (cfg.n : ℝ) := by
        unfold T
        have h1 : δ ≤ cfg.S.C₀ := by linarith [cfg.S.hδ_half, cfg.S.C₀_ge_four]
        exact mul_le_mul_of_nonneg_right h1 cfg.n_posR.le
      linarith
    have hg_le : cfg.gStar ≤ 2 * cfg.S.C₀ * (cfg.n : ℝ) := by
      have h1 : cfg.gStar ≤ cfg.T := cfg.hgStar_le_T
      have h2 : cfg.T ≤ cfg.S.C₀ * (cfg.n : ℝ) := by
        unfold T
        exact mul_le_mul_of_nonneg_right (by linarith [cfg.S.hδ_half, cfg.S.C₀_ge_four]) cfg.n_posR.le
      linarith [mul_pos cfg.S.C₀_pos cfg.n_posR]
    exact max_le hTy hg_le
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hz_le_g0⟩⟩
  have hcb : cfg.chooseBlock y = S.max' hS_ne := by
    dsimp only [chooseBlock]
    simp only [S, z, hS_ne, ↓reduceDIte]
  rw [hcb]
  set l := S.max' hS_ne
  have hl_le : z ≤ cfg.blockG l := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hg_le : cfg.gStar ≤ cfg.blockG l := (le_max_right _ _).trans hl_le
  refine ⟨?_, hl_le, hg_le⟩
  by_cases hlt : l.1 < cfg.L
  · let l' : Fin (cfg.L + 1) := ⟨l.1 + 1, Nat.succ_lt_succ hlt⟩
    have hnot : l' ∉ S := by
      intro hmem
      have hle := Finset.le_max' S l' hmem
      have : l.1 + 1 ≤ l.1 := hle
      omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    have hEq : cfg.blockG l' = (1 - cfg.S.θ) * cfg.blockG l := by
      unfold blockG; dsimp only [l']; rw [pow_succ]; ring
    linarith
  · have hl_eq : l.1 = cfg.L := by have := l.2; omega
    have hEq : (1 - cfg.S.θ) * cfg.blockG l =
        (1 - cfg.S.θ) * (2 * cfg.S.C₀ * (cfg.n : ℝ) * (1 - cfg.S.θ) ^ cfg.L) := by
      unfold blockG; rw [hl_eq]
    rw [hEq]
    exact lt_of_lt_of_le cfg.hL_small (le_max_right _ _)

/-- Full-block fee bound (`DM` §3): `c_l ≤ δ * a * ℓ_l / 2` whenever `gStar ≤ g_l`. -/
lemma full_block_fee_le (cfg : DMBlockCfg W δ) {l : Fin (cfg.L + 1)}
    (hg : cfg.gStar ≤ cfg.blockG l) :
    cfg.blockFee l ≤ δ * cfg.blockPrice l * (cfg.blockLen l : ℝ) / 2 := by
  have hprice := cfg.blockPrice_eq_of_ge_gStar hg
  have hlen := (cfg.blockLen_bounds_of_ge_gStar hg).1
  have hgl_pos := cfg.blockG_pos l
  have hC0_pos := cfg.S.C₀_pos
  have hn_pos := cfg.n_posR
  have hpow_pos : 0 < (1 - cfg.S.θ) ^ l.1 := pow_pos cfg.S.one_sub_θ_pos l.1
  have hstep1 :
      (cfg.S.M₀ * δ ^ 2 * cfg.S.θ / (8 * cfg.S.C₀ ^ 2)) * ((1 - cfg.S.θ) ^ l.1)⁻¹ ≤
        δ * cfg.blockPrice l * (cfg.blockLen l : ℝ) / 2 := by
    rw [hprice]
    have hmul := mul_le_mul_of_nonneg_left hlen
      (mul_nonneg cfg.S.hδ_pos.le (div_nonneg (mul_pos cfg.S.M₀_pos cfg.T_pos).le (sq_nonneg (cfg.blockG l))))
    have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2)
    have hEq : δ * (cfg.S.M₀ * cfg.T / (cfg.blockG l) ^ 2) *
          (cfg.S.θ * cfg.blockG l / (2 * cfg.S.C₀)) / 2 =
        (cfg.S.M₀ * δ ^ 2 * cfg.S.θ / (8 * cfg.S.C₀ ^ 2)) * ((1 - cfg.S.θ) ^ l.1)⁻¹ := by
      unfold T blockG
      field_simp [hC0_pos.ne', hn_pos.ne', hpow_pos.ne']
      ring
    linarith
  exact (cfg.S.hM₀_full l.1).trans hstep1

/-- Last-block fee bound (`DM` §3, Catch #10): `2 * c_l ≤ f(y)` whenever `max (T - y) gStar ≤ (1 + θ) g_l`. -/
lemma last_block_fee_le (cfg : DMBlockCfg W δ) {l : Fin (cfg.L + 1)} {y : ℝ}
    (hmax : max (cfg.T - y) cfg.gStar ≤ (1 + cfg.S.θ) * cfg.blockG l) :
    2 * cfg.blockFee l ≤ cfg.f y := by
  have hm_pos : 0 < max (cfg.T - y) cfg.gStar := lt_of_lt_of_le cfg.gStar_pos (le_max_right _ _)
  have hgl_pos := cfg.blockG_pos l
  have h1θ_pos : 0 < 1 + cfg.S.θ := by linarith [cfg.S.hθ_pos]
  have hC0_pos := cfg.S.C₀_pos
  have hn_pos := cfg.n_posR
  have hpow_pos : 0 < (1 - cfg.S.θ) ^ l.1 := pow_pos cfg.S.one_sub_θ_pos l.1
  have hdiv : cfg.S.M₀ * cfg.T / ((1 + cfg.S.θ) * cfg.blockG l) ≤
      cfg.S.M₀ * cfg.T / max (cfg.T - y) cfg.gStar :=
    div_le_div_of_nonneg_left (mul_pos cfg.S.M₀_pos cfg.T_pos).le hm_pos hmax
  have hEq : cfg.S.M₀ * cfg.T / ((1 + cfg.S.θ) * cfg.blockG l) =
      (cfg.S.M₀ * δ / (2 * cfg.S.C₀ * (1 + cfg.S.θ))) * ((1 - cfg.S.θ) ^ l.1)⁻¹ := by
    unfold T blockG
    field_simp [hC0_pos.ne', hn_pos.ne', h1θ_pos.ne', hpow_pos.ne']
  exact ((cfg.S.hM₀_last l.1).trans (le_of_eq hEq.symm)).trans
    (hdiv.trans (potF_ge_div_max cfg.S.ha₀_pos y))

/-! ### 3. Block Schedule, Finite Public Reference Mixture `Q_ref`, and Causal State Machine -/

/-- Cumulative starting time of block `k` under schedule `ls : Fin n → Fin (L + 1)`. -/
noncomputable def blockStart (cfg : DMBlockCfg W δ) (ls : Fin cfg.n → Fin (cfg.L + 1)) (k : ℕ) : ℕ :=
  ∑ i : Fin cfg.n, if i.1 < k then cfg.blockLen (ls i) else 0

lemma blockStart_zero (cfg : DMBlockCfg W δ) (ls : Fin cfg.n → Fin (cfg.L + 1)) :
    cfg.blockStart ls 0 = 0 := by
  simp [blockStart]

lemma blockStart_succ (cfg : DMBlockCfg W δ) (ls : Fin cfg.n → Fin (cfg.L + 1))
    {k : ℕ} (hk : k < cfg.n) :
    cfg.blockStart ls (k + 1) = cfg.blockStart ls k + cfg.blockLen (ls ⟨k, hk⟩) := by
  unfold blockStart
  have hsplit : ∀ i : Fin cfg.n,
      (if i.1 < k + 1 then cfg.blockLen (ls i) else 0) =
        (if i.1 < k then cfg.blockLen (ls i) else 0) +
        (if i = ⟨k, hk⟩ then cfg.blockLen (ls i) else 0) := by
    intro i
    by_cases hlt : i.1 < k
    · have hne : i ≠ ⟨k, hk⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
      have hlt' : i.1 < k + 1 := by omega
      simp [hlt, hne, hlt']
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq; simp
      · have hne : i.1 ≠ k := fun h => heq (Fin.ext h)
        have hnot : ¬ (i.1 < k + 1) := by omega
        simp [hlt, heq, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  simp

lemma blockStart_mono (cfg : DMBlockCfg W δ) (ls : Fin cfg.n → Fin (cfg.L + 1))
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    cfg.blockStart ls k₁ ≤ cfg.blockStart ls k₂ := by
  unfold blockStart
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

lemma blockStart_strictMono (cfg : DMBlockCfg W δ) (ls : Fin cfg.n → Fin (cfg.L + 1))
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (hk₂ : k₂ ≤ cfg.n) :
    cfg.blockStart ls k₁ < cfg.blockStart ls k₂ := by
  have hk₁ : k₁ < cfg.n := lt_of_lt_of_le hlt hk₂
  have h1 := cfg.blockStart_succ ls hk₁
  have h2 := cfg.blockStart_mono ls (Nat.add_one_le_iff.mpr hlt)
  have hlen := cfg.blockLen_pos (ls ⟨k₁, hk₁⟩)
  omega

lemma blockStart_congr (cfg : DMBlockCfg W δ) {ls₁ ls₂ : Fin cfg.n → Fin (cfg.L + 1)}
    {k : ℕ} (h : ∀ i : Fin cfg.n, i.1 < k → ls₁ i = ls₂ i) :
    cfg.blockStart ls₁ k = cfg.blockStart ls₂ k := by
  unfold blockStart
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [h i hi]
  · rfl

lemma le_blockStart (cfg : DMBlockCfg W δ) (ls : Fin cfg.n → Fin (cfg.L + 1)) :
    ∀ k ≤ cfg.n, k ≤ cfg.blockStart ls k
  | 0, _ => by simp [blockStart_zero]
  | k + 1, hk => by
    rw [cfg.blockStart_succ ls hk]
    have ih := cfg.le_blockStart ls k (Nat.le_of_succ_le hk)
    have h1 := cfg.one_le_blockLen (ls ⟨k, hk⟩)
    omega

/-- Block index `l ∈ Fin (L + 1)` active at step `s : Fin n` under schedule `ls`. -/
noncomputable def refBlockIdx (cfg : DMBlockCfg W δ) (ls : Fin cfg.n → Fin (cfg.L + 1))
    (s : Fin cfg.n) : Fin (cfg.L + 1) := by
  classical
  let S : Finset (Fin cfg.n) := Finset.univ.filter (fun k => cfg.blockStart ls k.1 ≤ s.1)
  have hne : S.Nonempty := ⟨⟨0, cfg.hn_pos⟩, by simp [S, blockStart_zero]⟩
  exact ls (S.max' hne)

lemma refBlockIdx_eq_of_in_block (cfg : DMBlockCfg W δ) (ls : Fin cfg.n → Fin (cfg.L + 1))
    (b : Fin cfg.n) (s : Fin cfg.n)
    (hlo : cfg.blockStart ls b.1 ≤ s.1)
    (hhi : s.1 < cfg.blockStart ls (b.1 + 1)) :
    cfg.refBlockIdx ls s = ls b := by
  classical
  dsimp only [refBlockIdx]
  set S : Finset (Fin cfg.n) := Finset.univ.filter (fun k => cfg.blockStart ls k.1 ≤ s.1)
  have hne : S.Nonempty := ⟨⟨0, cfg.hn_pos⟩, by simp [S, blockStart_zero]⟩
  have hmax_eq : S.max' hne = b := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro k hk
      have hks : cfg.blockStart ls k.1 ≤ s.1 := (Finset.mem_filter.mp hk).2
      by_contra hgt
      have hge : b.1 + 1 ≤ k.1 := by
        change ¬ (k.1 ≤ b.1) at hgt; omega
      have := cfg.blockStart_mono ls hge
      omega
    · exact Finset.le_max' S b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlo⟩)
  exact congr_arg ls hmax_eq

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := (hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hft hga

lemma refBlockIdx_congr_prefix (cfg : DMBlockCfg W δ) {ls₁ ls₂ : Fin cfg.n → Fin (cfg.L + 1)}
    {K : ℕ} (hagree : ∀ i : Fin cfg.n, i.1 < K → ls₁ i = ls₂ i)
    {s : Fin cfg.n} (hs : s.1 < cfg.blockStart ls₁ K) :
    cfg.refBlockIdx ls₁ s = cfg.refBlockIdx ls₂ s := by
  classical
  have hstart_eq : ∀ k : ℕ, k ≤ K → cfg.blockStart ls₁ k = cfg.blockStart ls₂ k :=
    fun k hk => cfg.blockStart_congr fun i hi => hagree i (lt_of_lt_of_le hi hk)
  have hset_eq :
      (Finset.univ.filter (fun k : Fin cfg.n => cfg.blockStart ls₁ k.1 ≤ s.1)) =
      (Finset.univ.filter (fun k : Fin cfg.n => cfg.blockStart ls₂ k.1 ≤ s.1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk : k.1 < K
    · rw [hstart_eq k.1 hk.le]
    · have hge : K ≤ k.1 := by omega
      have h1 : cfg.blockStart ls₁ K ≤ cfg.blockStart ls₁ k.1 := cfg.blockStart_mono ls₁ hge
      have h2 : cfg.blockStart ls₂ K ≤ cfg.blockStart ls₂ k.1 := cfg.blockStart_mono ls₂ hge
      rw [← hstart_eq K le_rfl] at h2
      constructor <;> intro h <;> omega
  dsimp only [refBlockIdx]
  set S₁ := Finset.univ.filter (fun k : Fin cfg.n => cfg.blockStart ls₁ k.1 ≤ s.1)
  set S₂ := Finset.univ.filter (fun k : Fin cfg.n => cfg.blockStart ls₂ k.1 ≤ s.1)
  have hne₁ : S₁.Nonempty := ⟨⟨0, cfg.hn_pos⟩, by simp [S₁, blockStart_zero]⟩
  have hne₂ : S₂.Nonempty := ⟨⟨0, cfg.hn_pos⟩, by simp [S₂, blockStart_zero]⟩
  have hm_lt : (S₁.max' hne₁).1 < K := by
    have hmem : cfg.blockStart ls₁ (S₁.max' hne₁).1 ≤ s.1 :=
      (Finset.mem_filter.mp (Finset.max'_mem S₁ hne₁)).2
    by_contra hnot
    have hge : K ≤ (S₁.max' hne₁).1 := by omega
    have := cfg.blockStart_mono ls₁ hge
    omega
  have hm_eq : S₁.max' hne₁ = S₂.max' hne₂ := by
    congr 1
  exact (hagree (S₁.max' hne₁) hm_lt).trans (congr_arg ls₂ hm_eq)

/-- Public message-independent reference distribution on `Fin j → Y` (`j ≤ n`). -/
noncomputable def refPrefixProb (cfg : DMBlockCfg W δ) (j : ℕ) (hj : j ≤ cfg.n)
    (yPref : Fin j → Y) : ℝ :=
  ∑ ls : Fin cfg.n → Fin (cfg.L + 1),
    (∏ r : Fin cfg.n, cfg.blockPrior (ls r)) *
      (∏ s : Fin j,
        mixOut cfg.S.Q₀ cfg.S.u
          (cfg.blockPrice (cfg.refBlockIdx ls ⟨s.1, lt_of_lt_of_le s.2 hj⟩)) (yPref s))

lemma refPrefixProb_nonneg (cfg : DMBlockCfg W δ) (j : ℕ) (hj : j ≤ cfg.n) (yPref : Fin j → Y) :
    0 ≤ cfg.refPrefixProb j hj yPref := by
  unfold refPrefixProb
  refine Finset.sum_nonneg fun ls _ => mul_nonneg
    (Finset.prod_nonneg fun r _ => cfg.blockPrior_nonneg (ls r))
    (Finset.prod_nonneg fun s _ => mixOut_nonneg cfg.S.Q₀ cfg.S.hu_nn
      (cfg.blockPrice_nonneg _)
      (by linarith [cfg.S.h1m_of_le (cfg.blockPrice_le_a0 (cfg.refBlockIdx ls ⟨s.1, lt_of_lt_of_le s.2 hj⟩))]) _)

lemma refPrefixProb_sum_one (cfg : DMBlockCfg W δ) (j : ℕ) (hj : j ≤ cfg.n) :
    ∑ yPref : Fin j → Y, cfg.refPrefixProb j hj yPref = 1 := by
  unfold refPrefixProb
  rw [Finset.sum_comm]
  have hinner : ∀ ls : Fin cfg.n → Fin (cfg.L + 1),
      (∑ yPref : Fin j → Y,
        (∏ r : Fin cfg.n, cfg.blockPrior (ls r)) *
          (∏ s : Fin j, mixOut cfg.S.Q₀ cfg.S.u
            (cfg.blockPrice (cfg.refBlockIdx ls ⟨s.1, lt_of_lt_of_le s.2 hj⟩)) (yPref s))) =
      ∏ r : Fin cfg.n, cfg.blockPrior (ls r) := by
    intro ls
    rw [← Finset.mul_sum, ← Fintype.prod_sum]
    have h1 : (∏ s : Fin j, ∑ y : Y, mixOut cfg.S.Q₀ cfg.S.u
        (cfg.blockPrice (cfg.refBlockIdx ls ⟨s.1, lt_of_lt_of_le s.2 hj⟩)) y) = 1 :=
      Finset.prod_eq_one fun s _ => mixOut_sum_one cfg.S.Q₀ cfg.S.u _
    rw [h1, mul_one]
  simp_rw [hinner]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => cfg.blockPrior_sum_one

/-- Helper: split a product over `Fin n` at `j ≤ n`. -/
private lemma prod_fin_split {M : Type*} [CommMonoid M] {n j : ℕ} (hj : j ≤ n) (f : Fin n → M) :
    ∏ s : Fin n, f s =
      (∏ s : Fin j, f ⟨s.1, lt_of_lt_of_le s.2 hj⟩) *
      (∏ s : Fin (n - j), f ⟨j + s.1, by omega⟩) := by
  have hEq : j + (n - j) = n := Nat.add_sub_of_le hj
  rw [← Equiv.prod_comp (finCongr hEq) f, Fin.prod_univ_add]
  rfl

/-- Helper: split a sum over `Fin n` at `j ≤ n`. -/
private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {n j : ℕ} (hj : j ≤ n) (f : Fin n → M) :
    ∑ s : Fin n, f s =
      (∑ s : Fin j, f ⟨s.1, lt_of_lt_of_le s.2 hj⟩) +
      (∑ s : Fin (n - j), f ⟨j + s.1, by omega⟩) := by
  have hEq : j + (n - j) = n := Nat.add_sub_of_le hj
  rw [← Equiv.sum_comp (finCongr hEq) f, Fin.sum_univ_add]
  rfl

/-- Helper: split a sequence `Fin n → α` into `(Fin j → α) × (Fin (n - j) → α)`. -/
def splitPrefix {α : Type*} {n : ℕ} (j : ℕ) (hj : j ≤ n) (y : Fin n → α) : Fin j → α :=
  fun u => y ⟨u.1, lt_of_lt_of_le u.2 hj⟩

def splitSuffix {α : Type*} {n : ℕ} (j : ℕ) (hj : j ≤ n) (y : Fin n → α) : Fin (n - j) → α :=
  fun u => y ⟨j + u.1, by omega⟩

def appendSeq {α : Type*} {n : ℕ} (j : ℕ) (hj : j ≤ n)
    (yPref : Fin j → α) (ySuf : Fin (n - j) → α) : Fin n → α :=
  fun s => if hs : s.1 < j then yPref ⟨s.1, hs⟩ else ySuf ⟨s.1 - j, by omega⟩

def seqSplitEquiv {α : Type*} {n : ℕ} (j : ℕ) (hj : j ≤ n) :
    (Fin n → α) ≃ (Fin j → α) × (Fin (n - j) → α) where
  toFun y := (splitPrefix j hj y, splitSuffix j hj y)
  invFun p := appendSeq j hj p.1 p.2
  left_inv y := by
    funext s
    dsimp only [appendSeq, splitPrefix, splitSuffix]
    split_ifs with hs
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨yPref, ySuf⟩
    ext u
    · dsimp only [splitPrefix, appendSeq]
      simp [u.2]
    · dsimp only [splitSuffix, appendSeq]
      have hnot : ¬ (j + u.1 < j) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega

/-- Public reference lower bound along any `K`-block prefix covering `j` steps (`DM` §4). -/
lemma refPrefixProb_ge_of_blockPrefix (cfg : DMBlockCfg W δ)
    (ls₀ : Fin cfg.n → Fin (cfg.L + 1)) {K j : ℕ} (hKn : K ≤ cfg.n) (hjn : j ≤ cfg.n)
    (hj_cov : j ≤ cfg.blockStart ls₀ K) (yPref : Fin j → Y) :
    Real.exp (-(∑ b : Fin K, cfg.blockFee (ls₀ ⟨b.1, lt_of_lt_of_le b.2 hKn⟩))) *
      (∏ s : Fin j, mixOut cfg.S.Q₀ cfg.S.u
        (cfg.blockPrice (cfg.refBlockIdx ls₀ ⟨s.1, lt_of_lt_of_le s.2 hjn⟩)) (yPref s)) ≤
      cfg.refPrefixProb j hjn yPref := by
  classical
  let Ext : Finset (Fin cfg.n → Fin (cfg.L + 1)) :=
    Finset.univ.filter (fun ls => ∀ i : Fin cfg.n, i.1 < K → ls i = ls₀ i)
  let Qprod : ℝ := ∏ s : Fin j, mixOut cfg.S.Q₀ cfg.S.u
    (cfg.blockPrice (cfg.refBlockIdx ls₀ ⟨s.1, lt_of_lt_of_le s.2 hjn⟩)) (yPref s)
  have hQprod_nn : 0 ≤ Qprod := Finset.prod_nonneg fun s _ =>
    mixOut_nonneg cfg.S.Q₀ cfg.S.hu_nn (cfg.blockPrice_nonneg _)
      (by linarith [cfg.S.h1m_of_le (cfg.blockPrice_le_a0 (cfg.refBlockIdx ls₀ ⟨s.1, lt_of_lt_of_le s.2 hjn⟩))]) _
  have hsub :
      (∑ ls ∈ Ext, (∏ r : Fin cfg.n, cfg.blockPrior (ls r)) * Qprod) ≤
        cfg.refPrefixProb j hjn yPref := by
    have hmatch : ∀ ls ∈ Ext,
        (∏ r : Fin cfg.n, cfg.blockPrior (ls r)) * Qprod =
          (∏ r : Fin cfg.n, cfg.blockPrior (ls r)) *
            (∏ s : Fin j, mixOut cfg.S.Q₀ cfg.S.u
              (cfg.blockPrice (cfg.refBlockIdx ls ⟨s.1, lt_of_lt_of_le s.2 hjn⟩)) (yPref s)) := by
      intro ls hls
      have hagree := (Finset.mem_filter.mp hls).2
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      have hlt : (⟨s.1, lt_of_lt_of_le s.2 hjn⟩ : Fin cfg.n).1 < cfg.blockStart ls₀ K :=
        lt_of_lt_of_le s.2 hj_cov
      have hcongr := cfg.refBlockIdx_congr_prefix (fun i hi => (hagree i hi).symm) hlt
      rw [hcongr]
    rw [Finset.sum_congr rfl hmatch]
    exact Finset.sum_le_univ_sum_of_nonneg fun ls =>
      mul_nonneg (Finset.prod_nonneg fun r _ => cfg.blockPrior_nonneg (ls r))
        (Finset.prod_nonneg fun s _ => mixOut_nonneg cfg.S.Q₀ cfg.S.hu_nn
          (cfg.blockPrice_nonneg _)
          (by linarith [cfg.S.h1m_of_le (cfg.blockPrice_le_a0 (cfg.refBlockIdx ls ⟨s.1, lt_of_lt_of_le s.2 hjn⟩))]) _)
  have hExt_sum : ∑ ls ∈ Ext, ∏ r : Fin cfg.n, cfg.blockPrior (ls r) =
      ∏ b : Fin K, cfg.blockPrior (ls₀ ⟨b.1, lt_of_lt_of_le b.2 hKn⟩) := by
    let p₀ : Fin K → Fin (cfg.L + 1) := splitPrefix K hKn ls₀
    have hbij : ∑ ls ∈ Ext, (∏ r : Fin cfg.n, cfg.blockPrior (ls r)) =
        ∑ suf : Fin (cfg.n - K) → Fin (cfg.L + 1),
          ∏ r : Fin cfg.n, cfg.blockPrior (appendSeq K hKn p₀ suf r) := by
      symm
      refine Finset.sum_nbij (fun suf => appendSeq K hKn p₀ suf) ?_ ?_ ?_ ?_
      · intro suf _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
        dsimp only [appendSeq, p₀, splitPrefix]
        simp [hi]
      · intro s₁ _ s₂ _ heq
        funext u
        have h := congr_fun heq ⟨K + u.1, by omega⟩
        dsimp only [appendSeq] at h
        have hnot : ¬ (K + u.1 < K) := by omega
        simp only [hnot, ↓reduceDIte] at h
        have hu1 : (⟨K + u.1 - K, by omega⟩ : Fin (cfg.n - K)) = u := Fin.ext (by dsimp; omega)
        rwa [hu1] at h
      · intro ls hls
        have hagree := (Finset.mem_filter.mp hls).2
        refine ⟨splitSuffix K hKn ls, Finset.mem_univ _, ?_⟩
        funext i
        dsimp only [appendSeq, p₀, splitPrefix, splitSuffix]
        split_ifs with hi
        · exact (hagree i hi).symm
        · congr 1; apply Fin.ext; dsimp; omega
      · intro _ _; rfl
    rw [hbij]
    have hsplit_term : ∀ suf : Fin (cfg.n - K) → Fin (cfg.L + 1),
        (∏ r : Fin cfg.n, cfg.blockPrior (appendSeq K hKn p₀ suf r)) =
        (∏ b : Fin K, cfg.blockPrior (ls₀ ⟨b.1, lt_of_lt_of_le b.2 hKn⟩)) *
          (∏ u : Fin (cfg.n - K), cfg.blockPrior (suf u)) := by
      intro suf
      rw [prod_fin_split hKn]
      congr 1
      · refine Finset.prod_congr rfl fun b _ => ?_
        dsimp only [appendSeq, p₀, splitPrefix]
        simp [b.2]
      · refine Finset.prod_congr rfl fun u _ => ?_
        dsimp only [appendSeq]
        have hnot : ¬ (K + u.1 < K) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 2; apply Fin.ext; dsimp; omega
    simp_rw [hsplit_term, ← Finset.mul_sum, ← Fintype.prod_sum]
    have h1 : (∏ _u : Fin (cfg.n - K), ∑ l : Fin (cfg.L + 1), cfg.blockPrior l) = 1 :=
      Finset.prod_eq_one fun _ _ => cfg.blockPrior_sum_one
    rw [h1, mul_one]
  have hfee_le :
      Real.exp (-(∑ b : Fin K, cfg.blockFee (ls₀ ⟨b.1, lt_of_lt_of_le b.2 hKn⟩))) ≤
        ∏ b : Fin K, cfg.blockPrior (ls₀ ⟨b.1, lt_of_lt_of_le b.2 hKn⟩) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod_of_nonneg Finset.univ
      (fun b : Fin K => Real.exp (-cfg.blockFee (ls₀ ⟨b.1, lt_of_lt_of_le b.2 hKn⟩)))
      (fun b : Fin K => cfg.blockPrior (ls₀ ⟨b.1, lt_of_lt_of_le b.2 hKn⟩))
      (fun _ _ => (Real.exp_pos _).le)
      (fun b _ => cfg.exp_neg_blockFee_le_blockPrior _)
  rw [← Finset.sum_mul, hExt_sum] at hsub
  exact (mul_le_mul_of_nonneg_right hfee_le hQprod_nn).trans hsub

/-! #### Causal Dynamic Pricing State Machine (`DMState`) -/

/-- Causal dynamic pricing state for a fixed message policy along a trajectory of length `≤ n`. -/
structure DMState (n L : ℕ) where
  Yval : ℝ
  Tval : ℝ
  triggered : Bool
  stopTime : ℕ
  curBlock : Fin (L + 1)
  remSteps : ℕ
  blocksUsed : ℕ
  blockSeq : Fin n → Fin (L + 1)
  blockStartStep : ℕ
  blockStartY : ℝ
  blockStartT : ℝ
  prevCost : ℝ

/-- Initial state at `t = 0`. -/
noncomputable def dmInitState (cfg : DMBlockCfg W δ) : DMState cfg.n cfg.L :=
  let l₀ := cfg.chooseBlock 0
  { Yval := 0
    Tval := 0
    triggered := false
    stopTime := 0
    curBlock := l₀
    remSteps := cfg.blockLen l₀
    blocksUsed := 1
    blockSeq := fun _ => l₀
    blockStartStep := 0
    blockStartY := 0
    blockStartT := 0
    prevCost := 0 }

/-- Single-step state transition from `t` to `t + 1` (`t < n`), given input `x = pol t pref`. -/
noncomputable def dmNextState (cfg : DMBlockCfg W δ) (t : ℕ) (st : DMState cfg.n cfg.L) (x : X) :
    DMState cfg.n cfg.L := by
  classical
  exact
    if st.triggered then st
    else
      let a := cfg.blockPrice st.curBlock
      let Y' := st.Yval + (cfg.S.cost a x - cfg.S.B - 2 * δ)
      let T' := st.Tval + Real.log (kappa W * rowSuppMass W (mixOut cfg.S.Q₀ cfg.S.u a) x)
      if 2 * cfg.T ≤ Y' then
        { st with
          Yval := Y'
          Tval := T'
          triggered := true
          stopTime := t + 1
          remSteps := st.remSteps - 1 }
      else if t + 1 = cfg.n then
        { st with
          Yval := Y'
          Tval := T'
          triggered := false
          stopTime := t + 1
          remSteps := st.remSteps - 1 }
      else if 1 < st.remSteps then
        { st with
          Yval := Y'
          Tval := T'
          triggered := false
          stopTime := t + 1
          remSteps := st.remSteps - 1 }
      else
        let lNew := cfg.chooseBlock Y'
        { Yval := Y'
          Tval := T'
          triggered := false
          stopTime := t + 1
          curBlock := lNew
          remSteps := cfg.blockLen lNew
          blocksUsed := st.blocksUsed + 1
          blockSeq := fun i => if i.1 = st.blocksUsed then lNew else st.blockSeq i
          blockStartStep := t + 1
          blockStartY := Y'
          blockStartT := T'
          prevCost := st.prevCost + cfg.blockFee st.curBlock }

/-- Causal state after `t ≤ n` steps as a function of the output prefix `pref : Fin t → Y`. -/
noncomputable def dmState (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) :
    (t : ℕ) → t ≤ cfg.n → (Fin t → Y) → DMState cfg.n cfg.L
  | 0, _, _ => cfg.dmInitState
  | t + 1, ht, pref =>
    let initPref : Fin t → Y := fun u => pref u.castSucc
    let prev := cfg.dmState pol t (Nat.le_of_succ_le ht) initPref
    let x := pol ⟨t, ht⟩ initPref
    cfg.dmNextState t prev x

/-- Non-dependent evaluation of `dmState` along a full trajectory `y : Fin n → Y`. -/
noncomputable def dmStateAt (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y) (t : ℕ) :
    DMState cfg.n cfg.L :=
  if ht : t ≤ cfg.n then cfg.dmState pol t ht (splitPrefix t ht y)
  else cfg.dmState pol cfg.n le_rfl y

lemma dmStateAt_zero (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y) :
    cfg.dmStateAt pol y 0 = cfg.dmInitState := by
  simp [dmStateAt, dmState]

lemma dmStateAt_succ (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y) {t : ℕ} (ht : t + 1 ≤ cfg.n) :
    cfg.dmStateAt pol y (t + 1) =
      cfg.dmNextState t (cfg.dmStateAt pol y t) (pol ⟨t, ht⟩ (trajPref y ⟨t, ht⟩)) := by
  simp only [dmStateAt, ht, Nat.le_of_succ_le ht, ↓reduceDIte]
  rfl

lemma dmState_congr_prefix (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) :
    ∀ (t : ℕ) (ht : t ≤ cfg.n) (p₁ p₂ : Fin t → Y), p₁ = p₂ →
      cfg.dmState pol t ht p₁ = cfg.dmState pol t ht p₂ := by
  intro t ht p₁ p₂ h; rw [h]

lemma dmStateAt_eq_of_triggered (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2n : t₂ ≤ cfg.n)
    (htrig : (cfg.dmStateAt pol y t₁).triggered = true) :
    cfg.dmStateAt pol y t₂ = cfg.dmStateAt pol y t₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : t₁ + k + 1 ≤ cfg.n := by omega
    rw [← Nat.add_assoc, cfg.dmStateAt_succ pol y hlt, ih (by omega)]
    simp [dmNextState, htrig]

/-- Inductive deterministic invariant for `dmStateAt pol y t` (`0 ≤ t ≤ n`). -/
private structure DMInv (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y)
    (t : ℕ) (ht : t ≤ cfg.n) (st : DMState cfg.n cfg.L) : Prop where
  stop_le : st.stopTime ≤ t
  stop_eq_of_untrig : st.triggered = false → st.stopTime = t
  trig_spec : st.triggered = true → 1 ≤ st.stopTime ∧ 2 * cfg.T ≤ st.Yval
  untrig_Y_lt : st.triggered = false → st.Yval < 2 * cfg.T
  Y_le_cap : st.Yval ≤ 2 * cfg.T + cfg.S.C₀
  abs_Y_le : |st.Yval| ≤ (st.stopTime : ℝ) * cfg.S.C₀
  blocks_ge1 : 1 ≤ st.blocksUsed
  blocks_le_start : st.blocksUsed - 1 ≤ st.blockStartStep
  start_le_stop : st.blockStartStep ≤ st.stopTime
  rem_spec : st.triggered = false → t < cfg.n →
    1 ≤ st.remSteps ∧ st.stopTime - st.blockStartStep + st.remSteps = cfg.blockLen st.curBlock
  end_spec : (st.triggered = true ∨ t = cfg.n) →
    st.blockStartStep < st.stopTime ∧ st.stopTime - st.blockStartStep ≤ cfg.blockLen st.curBlock
  last_block_eq : ∀ hlt : st.blocksUsed - 1 < cfg.n, st.blockSeq ⟨st.blocksUsed - 1, hlt⟩ = st.curBlock
  start_eq_blockStart : cfg.blockStart st.blockSeq (st.blocksUsed - 1) = st.blockStartStep
  prevCost_eq : st.prevCost =
    ∑ b : Fin cfg.n, if b.1 + 1 < st.blocksUsed then cfg.blockFee (st.blockSeq b) else 0
  curBlock_lo : (1 - cfg.S.θ) * cfg.blockG st.curBlock < max (cfg.T - st.blockStartY) cfg.gStar
  curBlock_hi : max (cfg.T - st.blockStartY) cfg.gStar ≤ cfg.blockG st.curBlock
  curBlock_ge_gStar : cfg.gStar ≤ cfg.blockG st.curBlock
  pot_prev : cfg.f st.blockStartY - cfg.S.M₀ ≤ st.blockStartT - st.prevCost
  block_drift : |st.Yval - st.blockStartY| ≤ ((st.stopTime - st.blockStartStep : ℕ) : ℝ) * cfg.S.C₀
  block_pot :
    cfg.f st.Yval - cfg.f st.blockStartY +
      δ * cfg.blockPrice st.curBlock * ((st.stopTime - st.blockStartStep : ℕ) : ℝ) / 2 ≤
    st.Tval - st.blockStartT
  step_match : ∀ s : Fin cfg.n, s.1 < st.stopTime →
    cfg.refBlockIdx st.blockSeq s = (cfg.dmStateAt pol y s.1).curBlock
  Y_sum : st.Yval = ∑ s : Fin cfg.n,
    if s.1 < st.stopTime then
      let a := cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock
      let x := pol s (trajPref y s)
      cfg.S.cost a x - cfg.S.B - 2 * δ
    else 0
  T_sum : st.Tval = ∑ s : Fin cfg.n,
    if s.1 < st.stopTime then
      let a := cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock
      let x := pol s (trajPref y s)
      Real.log (kappa W * rowSuppMass W (mixOut cfg.S.Q₀ cfg.S.u a) x)
    else 0

/-- Proof of the deterministic pathwise invariant `DMInv` by induction on `t ≤ n`. -/
private theorem dmStateAt_inv (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y) :
    ∀ (t : ℕ) (ht : t ≤ cfg.n), DMInv cfg pol y t ht (cfg.dmStateAt pol y t)
  | 0, _ => by
    rw [cfg.dmStateAt_zero pol y]
    have hcb := cfg.chooseBlock_spec (y := 0) (by simp; exact mul_nonneg cfg.n_posR.le cfg.S.C₀_pos.le)
    refine {
      stop_le := le_rfl
      stop_eq_of_untrig := fun _ => rfl
      trig_spec := fun h => by simp [dmInitState] at h
      untrig_Y_lt := fun _ => by simp [dmInitState]; linarith [cfg.T_pos]
      Y_le_cap := by simp [dmInitState]; linarith [cfg.T_pos, cfg.S.C₀_pos]
      abs_Y_le := by simp [dmInitState]
      blocks_ge1 := le_rfl
      blocks_le_start := by simp [dmInitState]
      start_le_stop := le_rfl
      rem_spec := fun _ _ => ⟨cfg.one_le_blockLen _, by simp [dmInitState]⟩
      end_spec := fun h => by
        rcases h with h1 | h2
        · simp [dmInitState] at h1
        · have := cfg.hn_pos; omega
      last_block_eq := fun _ => rfl
      start_eq_blockStart := by simp [dmInitState, blockStart_zero]
      prevCost_eq := by simp [dmInitState]
      curBlock_lo := hcb.1
      curBlock_hi := hcb.2.1
      curBlock_ge_gStar := hcb.2.2
      pot_prev := by
        simp only [dmInitState, sub_zero]
        have hf0 : cfg.f 0 = cfg.S.M₀ := potF_zero_eq cfg.T_pos cfg.hgStar_le_T
        linarith
      block_drift := by simp [dmInitState]
      block_pot := by simp [dmInitState]
      step_match := fun s hs => by simp [dmInitState] at hs
      Y_sum := by simp [dmInitState]
      T_sum := by simp [dmInitState] }
  | t + 1, ht => by
    classical
    have ht_le : t ≤ cfg.n := Nat.le_of_succ_le ht
    have ht_lt : t < cfg.n := ht
    have ih := cfg.dmStateAt_inv pol y t ht_le
    rw [cfg.dmStateAt_succ pol y ht]
    set st := cfg.dmStateAt pol y t
    set x := pol ⟨t, ht⟩ (trajPref y ⟨t, ht⟩)
    by_cases htrig : st.triggered = true
    · -- Already triggered: state is frozen!
      have hnext : cfg.dmNextState t st x = st := by simp [dmNextState, htrig]
      rw [hnext]
      exact {
        stop_le := ih.stop_le.trans (Nat.le_succ t)
        stop_eq_of_untrig := fun h => by rw [htrig] at h; simp at h
        trig_spec := ih.trig_spec
        untrig_Y_lt := fun h => by rw [htrig] at h; simp at h
        Y_le_cap := ih.Y_le_cap
        abs_Y_le := ih.abs_Y_le
        blocks_ge1 := ih.blocks_ge1
        blocks_le_start := ih.blocks_le_start
        start_le_stop := ih.start_le_stop
        rem_spec := fun h _ => by rw [htrig] at h; simp at h
        end_spec := fun _ => ih.end_spec (Or.inl htrig)
        last_block_eq := ih.last_block_eq
        start_eq_blockStart := ih.start_eq_blockStart
        prevCost_eq := ih.prevCost_eq
        curBlock_lo := ih.curBlock_lo
        curBlock_hi := ih.curBlock_hi
        curBlock_ge_gStar := ih.curBlock_ge_gStar
        pot_prev := ih.pot_prev
        block_drift := ih.block_drift
        block_pot := ih.block_pot
        step_match := ih.step_match
        Y_sum := ih.Y_sum
        T_sum := ih.T_sum }
    · -- Not yet triggered: execute step `t`!
      have huntrig : st.triggered = false := Bool.eq_false_iff.mpr htrig
      have hstop_t : st.stopTime = t := ih.stop_eq_of_untrig huntrig
      have ⟨hrem1, hrem_eq⟩ := ih.rem_spec huntrig ht_lt
      have hstart_le_t : st.blockStartStep ≤ t := hstop_t ▸ ih.start_le_stop
      have hbm1_lt : st.blocksUsed - 1 < cfg.n := by have := ih.blocks_le_start; omega
      have hlast_eq : st.blockSeq ⟨st.blocksUsed - 1, hbm1_lt⟩ = st.curBlock :=
        ih.last_block_eq hbm1_lt
      -- Single-step drift and potential gain inequalities (shared across all 4 subbranches!)
      set a := cfg.blockPrice st.curBlock
      set dy := cfg.S.cost a x - cfg.S.B - 2 * δ
      set dT := Real.log (kappa W * rowSuppMass W (mixOut cfg.S.Q₀ cfg.S.u a) x)
      set Y' := st.Yval + dy
      set T' := st.Tval + dT
      have ha0 : 0 ≤ a := cfg.blockPrice_nonneg st.curBlock
      have ha1 : a ≤ cfg.S.a₀ := cfg.blockPrice_le_a0 st.curBlock
      have hdy_abs : |dy| ≤ cfg.S.C₀ := cfg.S.abs_step_drift_le_C0 ha0 ha1 x
      have hY'_cap : Y' ≤ 2 * cfg.T + cfg.S.C₀ := by
        have hlt := ih.untrig_Y_lt huntrig
        have hle := (abs_le.mp hdy_abs).2
        linarith
      have hY'_abs : |Y'| ≤ ((t + 1 : ℕ) : ℝ) * cfg.S.C₀ := by
        have h1 := ih.abs_Y_le
        rw [hstop_t] at h1
        have htri : |Y'| ≤ |st.Yval| + |dy| := abs_add_le _ _
        push_cast; linarith
      have hsteps_le_len : t + 1 - st.blockStartStep ≤ cfg.blockLen st.curBlock := by omega
      have hblock_drift' : |Y' - st.blockStartY| ≤ ((t + 1 - st.blockStartStep : ℕ) : ℝ) * cfg.S.C₀ := by
        have htri : |Y' - st.blockStartY| ≤ |st.Yval - st.blockStartY| + |dy| := by
          have hrew : Y' - st.blockStartY = (st.Yval - st.blockStartY) + dy := by dsimp [Y']; ring
          rw [hrew]; exact abs_add_le _ _
        have h1 := ih.block_drift
        rw [hstop_t] at h1
        have hcast : ((t + 1 - st.blockStartStep : ℕ) : ℝ) = ((t - st.blockStartStep : ℕ) : ℝ) + 1 := by
          have : t + 1 - st.blockStartStep = (t - st.blockStartStep) + 1 := by omega
          rw [this]; push_cast; rfl
        rw [hcast]; linarith
      -- Show `max (T - st.Yval) gStar` and `max (T - Y') gStar` lie in `[(1 - 2 θ) g_l, (1 + θ) g_l]`
      have hlen_le_R : (cfg.blockLen st.curBlock : ℝ) ≤ cfg.S.θ * cfg.blockG st.curBlock / cfg.S.C₀ :=
        (cfg.blockLen_bounds_of_ge_gStar ih.curBlock_ge_gStar).2
      have hlenC0_le : (cfg.blockLen st.curBlock : ℝ) * cfg.S.C₀ ≤ cfg.S.θ * cfg.blockG st.curBlock :=
        (le_div_iff₀ cfg.S.C₀_pos).mp hlen_le_R
      have hband_of_drift : ∀ z : ℝ, |z - st.blockStartY| ≤ cfg.S.θ * cfg.blockG st.curBlock →
          (1 - 2 * cfg.S.θ) * cfg.blockG st.curBlock ≤ max (cfg.T - z) cfg.gStar ∧
          max (cfg.T - z) cfg.gStar ≤ (1 + cfg.S.θ) * cfg.blockG st.curBlock := by
        intro z hz
        have hlo_z := (abs_le.mp hz).1
        have hhi_z := (abs_le.mp hz).2
        have hlip1 : max (cfg.T - z) cfg.gStar ≤ max (cfg.T - st.blockStartY) cfg.gStar +
            cfg.S.θ * cfg.blockG st.curBlock := by
          refine max_le ?_ ?_
          · have : cfg.T - z ≤ (cfg.T - st.blockStartY) + cfg.S.θ * cfg.blockG st.curBlock := by linarith
            linarith [le_max_left (cfg.T - st.blockStartY) cfg.gStar]
          · have hnn : 0 ≤ cfg.S.θ * cfg.blockG st.curBlock :=
              mul_nonneg cfg.S.hθ_pos.le (cfg.blockG_pos _).le
            linarith [le_max_right (cfg.T - st.blockStartY) cfg.gStar]
        have hlip2 : max (cfg.T - st.blockStartY) cfg.gStar ≤
            max (cfg.T - z) cfg.gStar + cfg.S.θ * cfg.blockG st.curBlock := by
          refine max_le ?_ ?_
          · have : cfg.T - st.blockStartY ≤ (cfg.T - z) + cfg.S.θ * cfg.blockG st.curBlock := by linarith
            linarith [le_max_left (cfg.T - z) cfg.gStar]
          · have hnn : 0 ≤ cfg.S.θ * cfg.blockG st.curBlock :=
              mul_nonneg cfg.S.hθ_pos.le (cfg.blockG_pos _).le
            linarith [le_max_right (cfg.T - z) cfg.gStar]
        exact ⟨by linarith [ih.curBlock_lo], by linarith [ih.curBlock_hi]⟩
      have hb_cur := hband_of_drift st.Yval (by
        have h1 : |st.Yval - st.blockStartY| ≤ ((t - st.blockStartStep : ℕ) : ℝ) * cfg.S.C₀ := by
          simpa [hstop_t] using ih.block_drift
        have h2 : ((t - st.blockStartStep : ℕ) : ℝ) ≤ (cfg.blockLen st.curBlock : ℝ) := by
          exact_mod_cast (by omega : t - st.blockStartStep ≤ cfg.blockLen st.curBlock)
        exact h1.trans ((mul_le_mul_of_nonneg_right h2 cfg.S.C₀_pos.le).trans hlenC0_le))
      have hb_next := hband_of_drift Y' (by
        have h2 : ((t + 1 - st.blockStartStep : ℕ) : ℝ) ≤ (cfg.blockLen st.curBlock : ℝ) := by
          exact_mod_cast hsteps_le_len
        exact hblock_drift'.trans ((mul_le_mul_of_nonneg_right h2 cfg.S.C₀_pos.le).trans hlenC0_le))
      have hstep_pot : cfg.f Y' - cfg.f st.Yval + δ * a / 2 ≤ dT := by
        have hpeq : a = cfg.S.M₀ * cfg.T / (cfg.blockG st.curBlock) ^ 2 :=
          cfg.blockPrice_eq_of_ge_gStar ih.curBlock_ge_gStar
        have hpf := potF_step_le cfg.S.M₀_pos cfg.T_pos cfg.S.ha₀_pos cfg.gStar_pos cfg.gStar_sq
          cfg.S.hθ_pos.le cfg.S.hθ_le (cfg.blockG_pos st.curBlock)
          hb_cur.1 hb_cur.2 hb_next.1 hb_next.2
        dsimp only at hpf
        rw [← hpeq] at hpf
        have hdiff_eq : Y' - st.Yval = dy := by dsimp [Y']; ring
        rw [hdiff_eq] at hpf
        have hDM2 : a * (dy + δ) ≤ dT := by
          have h := cfg.S.hDM2 a ha0 ha1 x
          have hrew : dy + δ = cfg.S.cost a x - cfg.S.B - δ := by
            dsimp only [dy, DMSetup.cost, DMSetup.B]; ring
          rw [hrew]; exact h
        exact RateChecks.Boundary.price_gain ha0 cfg.S.hθ_pos.le cfg.S.h8C0θ hdy_abs hpf hDM2
      have hblock_pot' :
          cfg.f Y' - cfg.f st.blockStartY +
            δ * a * ((t + 1 - st.blockStartStep : ℕ) : ℝ) / 2 ≤ T' - st.blockStartT := by
        have h1 := ih.block_pot
        rw [hstop_t] at h1
        have hcast : ((t + 1 - st.blockStartStep : ℕ) : ℝ) = ((t - st.blockStartStep : ℕ) : ℝ) + 1 := by
          have : t + 1 - st.blockStartStep = (t - st.blockStartStep) + 1 := by omega
          rw [this]; push_cast; rfl
        rw [hcast]
        dsimp only [T', a] at hstep_pot ⊢
        linarith
      -- Match `refBlockIdx st.blockSeq s` for all `s.1 < t + 1`!
      have hstep_match_same : ∀ s : Fin cfg.n, s.1 < t + 1 →
          cfg.refBlockIdx st.blockSeq s = (cfg.dmStateAt pol y s.1).curBlock := by
        intro s hs
        by_cases hlt_t : s.1 < t
        · exact ih.step_match s (hstop_t.symm ▸ hlt_t)
        · have hs_eq : s.1 = t := by omega
          have hstart_hi : cfg.blockStart st.blockSeq (st.blocksUsed - 1 + 1) =
              st.blockStartStep + cfg.blockLen st.curBlock := by
            rw [cfg.blockStart_succ st.blockSeq hbm1_lt, ih.start_eq_blockStart, hlast_eq]
          have hlo : cfg.blockStart st.blockSeq (st.blocksUsed - 1) ≤ s.1 := by
            rw [ih.start_eq_blockStart, hs_eq]; exact hstart_le_t
          have hhi : s.1 < cfg.blockStart st.blockSeq (st.blocksUsed - 1 + 1) := by
            rw [hstart_hi, hs_eq]; omega
          rw [cfg.refBlockIdx_eq_of_in_block st.blockSeq ⟨st.blocksUsed - 1, hbm1_lt⟩ s hlo hhi,
            hlast_eq, hs_eq]
      -- `Y_sum` and `T_sum` at `t + 1`!
      have hY_sum' : Y' = ∑ s : Fin cfg.n,
          if s.1 < t + 1 then
            let a' := cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock
            let x' := pol s (trajPref y s)
            cfg.S.cost a' x' - cfg.S.B - 2 * δ
          else 0 := by
        have hihY := ih.Y_sum
        rw [hstop_t] at hihY
        dsimp only [Y', dy, a, x, st]
        rw [hihY]
        have hsplit : ∀ s : Fin cfg.n,
            (if s.1 < t + 1 then
              cfg.S.cost (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock) (pol s (trajPref y s)) -
                cfg.S.B - 2 * δ else 0) =
            (if s.1 < t then
              cfg.S.cost (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock) (pol s (trajPref y s)) -
                cfg.S.B - 2 * δ else 0) +
            (if s = ⟨t, ht⟩ then
              cfg.S.cost (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock) (pol s (trajPref y s)) -
                cfg.S.B - 2 * δ else 0) := by
          intro s
          by_cases hlt : s.1 < t
          · have hlt' : s.1 < t + 1 := by omega
            have hne : s ≠ ⟨t, ht⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
            simp [hlt, hlt', hne]
          · by_cases heq : s = ⟨t, ht⟩
            · subst heq; simp
            · have hne : s.1 ≠ t := fun h => heq (Fin.ext h)
              have hnot : ¬ (s.1 < t + 1) := by omega
              simp [hlt, heq, hnot]
        dsimp only
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp
      have hT_sum' : T' = ∑ s : Fin cfg.n,
          if s.1 < t + 1 then
            let a' := cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock
            let x' := pol s (trajPref y s)
            Real.log (kappa W * rowSuppMass W (mixOut cfg.S.Q₀ cfg.S.u a') x')
          else 0 := by
        have hihT := ih.T_sum
        rw [hstop_t] at hihT
        dsimp only [T', dT, a, x, st]
        rw [hihT]
        have hsplit : ∀ s : Fin cfg.n,
            (if s.1 < t + 1 then
              Real.log (kappa W * rowSuppMass W (mixOut cfg.S.Q₀ cfg.S.u
                (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock)) (pol s (trajPref y s))) else 0) =
            (if s.1 < t then
              Real.log (kappa W * rowSuppMass W (mixOut cfg.S.Q₀ cfg.S.u
                (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock)) (pol s (trajPref y s))) else 0) +
            (if s = ⟨t, ht⟩ then
              Real.log (kappa W * rowSuppMass W (mixOut cfg.S.Q₀ cfg.S.u
                (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock)) (pol s (trajPref y s))) else 0) := by
          intro s
          by_cases hlt : s.1 < t
          · have hlt' : s.1 < t + 1 := by omega
            have hne : s ≠ ⟨t, ht⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
            simp [hlt, hlt', hne]
          · by_cases heq : s = ⟨t, ht⟩
            · subst heq; simp
            · have hne : s.1 ≠ t := fun h => heq (Fin.ext h)
              have hnot : ¬ (s.1 < t + 1) := by omega
              simp [hlt, heq, hnot]
        dsimp only
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp
      -- Now split into the 4 branches of `dmNextState`!
      unfold dmNextState
      simp only [huntrig, Bool.false_eq_true, ↓reduceIte]
      change DMInv cfg pol y (t + 1) ht
        (if 2 * cfg.T ≤ Y' then
          { st with
            Yval := Y'
            Tval := T'
            triggered := true
            stopTime := t + 1
            remSteps := st.remSteps - 1 }
         else if t + 1 = cfg.n then
          { st with
            Yval := Y'
            Tval := T'
            triggered := false
            stopTime := t + 1
            remSteps := st.remSteps - 1 }
         else if 1 < st.remSteps then
          { st with
            Yval := Y'
            Tval := T'
            triggered := false
            stopTime := t + 1
            remSteps := st.remSteps - 1 }
         else
          let lNew := cfg.chooseBlock Y'
          { Yval := Y'
            Tval := T'
            triggered := false
            stopTime := t + 1
            curBlock := lNew
            remSteps := cfg.blockLen lNew
            blocksUsed := st.blocksUsed + 1
            blockSeq := fun i => if i.1 = st.blocksUsed then lNew else st.blockSeq i
            blockStartStep := t + 1
            blockStartY := Y'
            blockStartT := T'
            prevCost := st.prevCost + cfg.blockFee st.curBlock })
      split_ifs with h1 h2 h3
      · -- Branch 1: triggered at `t + 1`!
        exact {
          stop_le := le_rfl
          stop_eq_of_untrig := fun h => by simp at h
          trig_spec := fun _ => ⟨Nat.succ_pos t, h1⟩
          untrig_Y_lt := fun h => by simp at h
          Y_le_cap := hY'_cap
          abs_Y_le := hY'_abs
          blocks_ge1 := ih.blocks_ge1
          blocks_le_start := ih.blocks_le_start
          start_le_stop := by dsimp only; omega
          rem_spec := fun h _ => by simp at h
          end_spec := fun _ => ⟨by dsimp only; omega, hsteps_le_len⟩
          last_block_eq := ih.last_block_eq
          start_eq_blockStart := ih.start_eq_blockStart
          prevCost_eq := ih.prevCost_eq
          curBlock_lo := ih.curBlock_lo
          curBlock_hi := ih.curBlock_hi
          curBlock_ge_gStar := ih.curBlock_ge_gStar
          pot_prev := ih.pot_prev
          block_drift := hblock_drift'
          block_pot := hblock_pot'
          step_match := hstep_match_same
          Y_sum := hY_sum'
          T_sum := hT_sum' }
      · -- Branch 2: untriggered, hit horizon `t + 1 = n`!
        exact {
          stop_le := le_rfl
          stop_eq_of_untrig := fun _ => rfl
          trig_spec := fun h => by simp at h
          untrig_Y_lt := fun _ => lt_of_not_ge h1
          Y_le_cap := hY'_cap
          abs_Y_le := hY'_abs
          blocks_ge1 := ih.blocks_ge1
          blocks_le_start := ih.blocks_le_start
          start_le_stop := by dsimp only; omega
          rem_spec := fun _ hlt => by omega
          end_spec := fun _ => ⟨by dsimp only; omega, hsteps_le_len⟩
          last_block_eq := ih.last_block_eq
          start_eq_blockStart := ih.start_eq_blockStart
          prevCost_eq := ih.prevCost_eq
          curBlock_lo := ih.curBlock_lo
          curBlock_hi := ih.curBlock_hi
          curBlock_ge_gStar := ih.curBlock_ge_gStar
          pot_prev := ih.pot_prev
          block_drift := hblock_drift'
          block_pot := hblock_pot'
          step_match := hstep_match_same
          Y_sum := hY_sum'
          T_sum := hT_sum' }
      · -- Branch 3: untriggered, `t + 1 < n`, continuing same block (`1 < st.remSteps`)!
        exact {
          stop_le := le_rfl
          stop_eq_of_untrig := fun _ => rfl
          trig_spec := fun h => by simp at h
          untrig_Y_lt := fun _ => lt_of_not_ge h1
          Y_le_cap := hY'_cap
          abs_Y_le := hY'_abs
          blocks_ge1 := ih.blocks_ge1
          blocks_le_start := ih.blocks_le_start
          start_le_stop := by dsimp only; omega
          rem_spec := fun _ _ => ⟨by dsimp only; omega, by dsimp only; omega⟩
          end_spec := fun h => by rcases h with h' | h' <;> [simp at h'; omega]
          last_block_eq := ih.last_block_eq
          start_eq_blockStart := ih.start_eq_blockStart
          prevCost_eq := ih.prevCost_eq
          curBlock_lo := ih.curBlock_lo
          curBlock_hi := ih.curBlock_hi
          curBlock_ge_gStar := ih.curBlock_ge_gStar
          pot_prev := ih.pot_prev
          block_drift := hblock_drift'
          block_pot := hblock_pot'
          step_match := hstep_match_same
          Y_sum := hY_sum'
          T_sum := hT_sum' }
      · -- Branch 4: untriggered, `t + 1 < n`, full block finished (`st.remSteps = 1`), start `lNew`!
        have hrem_eq1 : st.remSteps = 1 := by omega
        have hfull_len : t + 1 - st.blockStartStep = cfg.blockLen st.curBlock := by omega
        have hbu_lt : st.blocksUsed < cfg.n := by have := ih.blocks_le_start; omega
        have hY'_le_nC0 : |Y'| ≤ (cfg.n : ℝ) * cfg.S.C₀ :=
          hY'_abs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) cfg.S.C₀_pos.le)
        have hcb := cfg.chooseBlock_spec hY'_le_nC0
        set lNew := cfg.chooseBlock Y'
        set seq' : Fin cfg.n → Fin (cfg.L + 1) :=
          fun i => if i.1 = st.blocksUsed then lNew else st.blockSeq i
        have hfull_pot : cfg.f Y' - cfg.S.M₀ ≤ T' - (st.prevCost + cfg.blockFee st.curBlock) := by
          have hfee := cfg.full_block_fee_le ih.curBlock_ge_gStar
          have hpot_full : cfg.f Y' - cfg.f st.blockStartY +
              δ * a * (cfg.blockLen st.curBlock : ℝ) / 2 ≤ T' - st.blockStartT := by
            simpa [hfull_len] using hblock_pot'
          have hfp := RateChecks.Boundary.full_price hfee hpot_full
          linarith [ih.pot_prev]
        have hstart_bu : cfg.blockStart st.blockSeq st.blocksUsed = t + 1 := by
          have hEq : st.blocksUsed = (st.blocksUsed - 1) + 1 := by have := ih.blocks_ge1; omega
          conv_lhs => rw [hEq]
          rw [cfg.blockStart_succ st.blockSeq hbm1_lt, ih.start_eq_blockStart, hlast_eq]
          omega
        have hstart_seq' : cfg.blockStart seq' st.blocksUsed = t + 1 := by
          rw [← hstart_bu]
          refine cfg.blockStart_congr fun i hi => ?_
          dsimp only [seq']
          have hne : i.1 ≠ st.blocksUsed := by omega
          simp [hne]
        have hprevCost' :
            st.prevCost + cfg.blockFee st.curBlock =
              ∑ b : Fin cfg.n, if b.1 + 1 < st.blocksUsed + 1 then cfg.blockFee (seq' b) else 0 := by
          rw [ih.prevCost_eq]
          have hsplit : ∀ b : Fin cfg.n,
              (if b.1 + 1 < st.blocksUsed + 1 then cfg.blockFee (seq' b) else 0) =
                (if b.1 + 1 < st.blocksUsed then cfg.blockFee (st.blockSeq b) else 0) +
                (if b = ⟨st.blocksUsed - 1, hbm1_lt⟩ then cfg.blockFee st.curBlock else 0) := by
            intro b
            have hge1 := ih.blocks_ge1
            by_cases hlt : b.1 + 1 < st.blocksUsed
            · have hne1 : b ≠ ⟨st.blocksUsed - 1, hbm1_lt⟩ := fun h => by
                have := congr_arg Fin.val h; dsimp at this; omega
              have hne2 : b.1 ≠ st.blocksUsed := by omega
              have hlt' : b.1 + 1 < st.blocksUsed + 1 := by omega
              simp [hlt, hne1, hlt', seq', hne2]
            · by_cases heq : b = ⟨st.blocksUsed - 1, hbm1_lt⟩
              · subst heq
                have hne2 : st.blocksUsed - 1 ≠ st.blocksUsed := by omega
                have hlt' : st.blocksUsed - 1 + 1 < st.blocksUsed + 1 := by omega
                have hnot : ¬ (st.blocksUsed - 1 + 1 < st.blocksUsed) := by omega
                simp only [hlt', ↓reduceIte, hnot, zero_add, seq', hne2]
                rw [hlast_eq]
              · have hne1 : b.1 ≠ st.blocksUsed - 1 := fun h => heq (Fin.ext h)
                have hnot : ¬ (b.1 + 1 < st.blocksUsed + 1) := by omega
                simp [hlt, heq, hnot]
          simp_rw [hsplit, Finset.sum_add_distrib]
          simp
        exact {
          stop_le := le_rfl
          stop_eq_of_untrig := fun _ => rfl
          trig_spec := fun h => by simp at h
          untrig_Y_lt := fun _ => lt_of_not_ge h1
          Y_le_cap := hY'_cap
          abs_Y_le := hY'_abs
          blocks_ge1 := by dsimp only; omega
          blocks_le_start := by dsimp only; have := ih.blocks_le_start; omega
          start_le_stop := le_rfl
          rem_spec := fun _ _ => ⟨cfg.one_le_blockLen lNew, by simp⟩
          end_spec := fun h => by rcases h with h' | h' <;> [simp at h'; omega]
          last_block_eq := fun _ => by simp
          start_eq_blockStart := by simpa using hstart_seq'
          prevCost_eq := hprevCost'
          curBlock_lo := hcb.1
          curBlock_hi := hcb.2.1
          curBlock_ge_gStar := hcb.2.2
          pot_prev := hfull_pot
          block_drift := by simp
          block_pot := by simp
          step_match := fun s hs => by
            dsimp only at hs ⊢
            have hagree : ∀ i : Fin cfg.n, i.1 < st.blocksUsed → st.blockSeq i = seq' i := by
              intro i hi
              dsimp only [seq']
              have hne : i.1 ≠ st.blocksUsed := by omega
              simp [hne]
            have hcongr := cfg.refBlockIdx_congr_prefix (ls₁ := st.blockSeq) (ls₂ := seq')
              (K := st.blocksUsed) hagree (by rw [hstart_bu]; exact hs)
            change cfg.refBlockIdx seq' s = (cfg.dmStateAt pol y s.1).curBlock
            rw [← hcongr]
            exact hstep_match_same s hs
          Y_sum := hY_sum'
          T_sum := hT_sum' }

/-- Fundamental `DM` (4) potential-cost inequality at any stopping state (`triggered = true` or `t = n`). -/
lemma dm_pot_cost_bound (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y)
    {t : ℕ} (ht : t ≤ cfg.n)
    (hend : (cfg.dmStateAt pol y t).triggered = true ∨ t = cfg.n) :
    let st := cfg.dmStateAt pol y t
    ∃ hbu : st.blocksUsed ≤ cfg.n,
      st.stopTime ≤ cfg.blockStart st.blockSeq st.blocksUsed ∧
      cfg.f st.Yval / 2 - cfg.S.M₀ ≤
        st.Tval - ∑ b : Fin st.blocksUsed,
          cfg.blockFee (st.blockSeq ⟨b.1, lt_of_lt_of_le b.2 hbu⟩) := by
  have hinv := cfg.dmStateAt_inv pol y t ht
  set st := cfg.dmStateAt pol y t
  have ⟨hstart_lt, hsteps_le⟩ := hinv.end_spec hend
  have hbu_le_stop : st.blocksUsed ≤ st.stopTime := by
    have := hinv.blocks_ge1; have := hinv.blocks_le_start; omega
  have hbu_le_n : st.blocksUsed ≤ cfg.n := hbu_le_stop.trans (hinv.stop_le.trans ht)
  have hbm1_lt : st.blocksUsed - 1 < cfg.n := by have := hinv.blocks_ge1; omega
  have hcov : st.stopTime ≤ cfg.blockStart st.blockSeq st.blocksUsed := by
    have hEq : st.blocksUsed = (st.blocksUsed - 1) + 1 := by have := hinv.blocks_ge1; omega
    conv_rhs => rw [hEq]
    rw [cfg.blockStart_succ st.blockSeq hbm1_lt, hinv.start_eq_blockStart, hinv.last_block_eq hbm1_lt]
    omega
  refine ⟨hbu_le_n, hcov, ?_⟩
  have hsum_eq :
      (∑ b : Fin st.blocksUsed, cfg.blockFee (st.blockSeq ⟨b.1, lt_of_lt_of_le b.2 hbu_le_n⟩)) =
        st.prevCost + cfg.blockFee st.curBlock := by
    rw [hinv.prevCost_eq]
    have hsplit :
        (∑ b : Fin st.blocksUsed, cfg.blockFee (st.blockSeq ⟨b.1, lt_of_lt_of_le b.2 hbu_le_n⟩)) =
          (∑ b : Fin cfg.n, if b.1 < st.blocksUsed then cfg.blockFee (st.blockSeq b) else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun b : Fin st.blocksUsed => (⟨b.1, lt_of_lt_of_le b.2 hbu_le_n⟩ : Fin cfg.n))
        ?_ ?_ ?_ ?_
      · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
      · intro b₁ _ b₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
      · intro b hb
        have hlt : b.1 < st.blocksUsed := (Finset.mem_filter.mp hb).2
        exact ⟨⟨b.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hsplit]
    have hpt : ∀ b : Fin cfg.n,
        (if b.1 < st.blocksUsed then cfg.blockFee (st.blockSeq b) else 0) =
          (if b.1 + 1 < st.blocksUsed then cfg.blockFee (st.blockSeq b) else 0) +
          (if b = ⟨st.blocksUsed - 1, hbm1_lt⟩ then cfg.blockFee st.curBlock else 0) := by
      intro b
      by_cases hlt1 : b.1 + 1 < st.blocksUsed
      · have hlt2 : b.1 < st.blocksUsed := by omega
        have hne : b ≠ ⟨st.blocksUsed - 1, hbm1_lt⟩ := fun h => by
          have := congr_arg Fin.val h; dsimp at this; omega
        simp [hlt1, hlt2, hne]
      · by_cases heq : b = ⟨st.blocksUsed - 1, hbm1_lt⟩
        · subst heq
          have hlt2 : st.blocksUsed - 1 < st.blocksUsed := by have := hinv.blocks_ge1; omega
          simp only [hlt2, ↓reduceIte, hlt1, zero_add]
          rw [hinv.last_block_eq hbm1_lt]
        · have hne : b.1 ≠ st.blocksUsed - 1 := fun h => heq (Fin.ext h)
          have hnot : ¬ (b.1 < st.blocksUsed) := by omega
          simp [hlt1, heq, hnot]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp
  rw [hsum_eq]
  -- Apply `last_block_fee_le` + `RateChecks.Boundary.last_price`!
  have hlen_le_R : (cfg.blockLen st.curBlock : ℝ) ≤ cfg.S.θ * cfg.blockG st.curBlock / cfg.S.C₀ :=
    (cfg.blockLen_bounds_of_ge_gStar hinv.curBlock_ge_gStar).2
  have hlenC0_le : (cfg.blockLen st.curBlock : ℝ) * cfg.S.C₀ ≤ cfg.S.θ * cfg.blockG st.curBlock :=
    (le_div_iff₀ cfg.S.C₀_pos).mp hlen_le_R
  have hdrift_le : |st.Yval - st.blockStartY| ≤ cfg.S.θ * cfg.blockG st.curBlock := by
    have h2 : ((st.stopTime - st.blockStartStep : ℕ) : ℝ) ≤ (cfg.blockLen st.curBlock : ℝ) := by
      exact_mod_cast hsteps_le
    exact hinv.block_drift.trans ((mul_le_mul_of_nonneg_right h2 cfg.S.C₀_pos.le).trans hlenC0_le)
  have hmax_le : max (cfg.T - st.Yval) cfg.gStar ≤ (1 + cfg.S.θ) * cfg.blockG st.curBlock := by
    have hlo_y := (abs_le.mp hdrift_le).1
    have hlip : max (cfg.T - st.Yval) cfg.gStar ≤
        max (cfg.T - st.blockStartY) cfg.gStar + cfg.S.θ * cfg.blockG st.curBlock := by
      refine max_le ?_ ?_
      · linarith [le_max_left (cfg.T - st.blockStartY) cfg.gStar]
      · have hnn : 0 ≤ cfg.S.θ * cfg.blockG st.curBlock :=
          mul_nonneg cfg.S.hθ_pos.le (cfg.blockG_pos _).le
        linarith [le_max_right (cfg.T - st.blockStartY) cfg.gStar]
    linarith [hinv.curBlock_hi]
  have hfee := cfg.last_block_fee_le hmax_le
  have hcost : cfg.f st.Yval - cfg.f st.blockStartY ≤ st.Tval - st.blockStartT := by
    have hnn : 0 ≤ δ * cfg.blockPrice st.curBlock * ((st.stopTime - st.blockStartStep : ℕ) : ℝ) / 2 := by
      have := cfg.S.hδ_pos; have := cfg.blockPrice_nonneg st.curBlock; positivity
    linarith [hinv.block_pot]
  exact RateChecks.Boundary.last_price hfee hcost hinv.pot_prev

/-! ### 4. Stopped Causal Martingale, Pathwise Bounds, Marginalization, and Residual Suffix Code -/

lemma dmStateAt_untrig_before_stop (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y)
    {t s : ℕ} (ht : t ≤ cfg.n) (hs : s < (cfg.dmStateAt pol y t).stopTime) :
    (cfg.dmStateAt pol y s).triggered = false := by
  have hinv_t := cfg.dmStateAt_inv pol y t ht
  have hst : s ≤ t := le_trans hs.le hinv_t.stop_le
  cases h : (cfg.dmStateAt pol y s).triggered with
  | false => rfl
  | true =>
    have heq := cfg.dmStateAt_eq_of_triggered pol y hst ht h
    have hinv_s := cfg.dmStateAt_inv pol y s (hst.trans ht)
    have hle : (cfg.dmStateAt pol y t).stopTime ≤ s := by rw [heq]; exact hinv_s.stop_le
    omega

lemma dmStateAt_stopTime_eq_self (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y) :
    ∀ {t : ℕ}, t ≤ cfg.n →
      cfg.dmStateAt pol y (cfg.dmStateAt pol y t).stopTime = cfg.dmStateAt pol y t
  | 0, _ => by simp [dmStateAt_zero, dmInitState]
  | t + 1, ht => by
    have hle : t ≤ cfg.n := Nat.le_of_succ_le ht
    rw [cfg.dmStateAt_succ pol y ht]
    by_cases htrig : (cfg.dmStateAt pol y t).triggered = true
    · have hnext : cfg.dmNextState t (cfg.dmStateAt pol y t) (pol ⟨t, ht⟩ (trajPref y ⟨t, ht⟩)) =
          cfg.dmStateAt pol y t := by
        simp [dmNextState, htrig]
      rw [hnext]
      exact cfg.dmStateAt_stopTime_eq_self pol y hle
    · have huntrig : (cfg.dmStateAt pol y t).triggered = false :=
        Bool.eq_false_iff.mpr htrig
      have hstop : (cfg.dmNextState t (cfg.dmStateAt pol y t)
          (pol ⟨t, ht⟩ (trajPref y ⟨t, ht⟩))).stopTime = t + 1 := by
        dsimp only [dmNextState]
        rw [huntrig]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl
      rw [hstop, cfg.dmStateAt_succ pol y ht]

/-- Causal auxiliary transition kernel: follows `V_{a_t, x_t}` before triggering, and `W(· | x_t)` after. -/
noncomputable def dmStepProb (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (s : Fin cfg.n) (pref : Fin s.1 → Y) (a : Y) : ℝ :=
  let st := cfg.dmState pol s.1 s.2.le pref
  if st.triggered then W.prob (pol s pref) a
  else cfg.S.kernel (cfg.blockPrice_nonneg st.curBlock) (cfg.blockPrice_le_a0 st.curBlock) (pol s pref) a

lemma dmStepProb_nonneg (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (s : Fin cfg.n) (pref : Fin s.1 → Y) (a : Y) :
    0 ≤ cfg.dmStepProb pol s pref a := by
  dsimp only [dmStepProb]
  split_ifs
  · exact W.nonneg _ _
  · exact (cfg.S.kernel _ _ _).nonneg a

lemma dmStepProb_sum_one (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (s : Fin cfg.n) (pref : Fin s.1 → Y) :
    ∑ a : Y, cfg.dmStepProb pol s pref a = 1 := by
  dsimp only [dmStepProb]
  split_ifs
  · exact W.row_sum _
  · exact (cfg.S.kernel _ _ _).sum_eq_one

lemma dmStepProb_eq_W_of_trig (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (s : Fin cfg.n) (pref : Fin s.1 → Y) (a : Y)
    (htrig : (cfg.dmState pol s.1 s.2.le pref).triggered = true) :
    cfg.dmStepProb pol s pref a = W.prob (pol s pref) a := by
  dsimp only [dmStepProb]
  simp only [htrig, ↓reduceIte]

lemma dmStepProb_eq_kernel_of_untrig (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (s : Fin cfg.n) (pref : Fin s.1 → Y) (a : Y)
    {st : DMState cfg.n cfg.L} (hst : cfg.dmState pol s.1 s.2.le pref = st)
    (huntrig : st.triggered = false) :
    cfg.dmStepProb pol s pref a =
      cfg.S.kernel (cfg.blockPrice_nonneg st.curBlock) (cfg.blockPrice_le_a0 st.curBlock) (pol s pref) a := by
  subst hst
  dsimp only [dmStepProb]
  simp only [huntrig, Bool.false_eq_true, ↓reduceIte]

/-- Stopped martingale increment `D_s`: centered log-likelihood increment before trigger, `0` after. -/
noncomputable def dmMartDiff (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (s : Fin cfg.n) (pref : Fin s.1 → Y) (a : Y) : ℝ :=
  let st := cfg.dmState pol s.1 s.2.le pref
  if st.triggered then 0
  else
    let x := pol s pref
    let V := cfg.S.kernel (cfg.blockPrice_nonneg st.curBlock) (cfg.blockPrice_le_a0 st.curBlock) x
    (if 0 < V a then Real.log (V a / W.prob x a) else 0) - cfg.S.cost (cfg.blockPrice st.curBlock) x

lemma dmMartDiff_eq_zero_of_trig (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (s : Fin cfg.n) (pref : Fin s.1 → Y) (a : Y)
    (htrig : (cfg.dmState pol s.1 s.2.le pref).triggered = true) :
    cfg.dmMartDiff pol s pref a = 0 := by
  dsimp only [dmMartDiff]
  simp only [htrig, ↓reduceIte]

lemma dmMartDiff_eq_of_untrig (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (s : Fin cfg.n) (pref : Fin s.1 → Y) (a : Y)
    {st : DMState cfg.n cfg.L} (hst : cfg.dmState pol s.1 s.2.le pref = st)
    (huntrig : st.triggered = false) :
    cfg.dmMartDiff pol s pref a =
      let x := pol s pref
      let V := cfg.S.kernel (cfg.blockPrice_nonneg st.curBlock) (cfg.blockPrice_le_a0 st.curBlock) x
      (if 0 < V a then Real.log (V a / W.prob x a) else 0) - cfg.S.cost (cfg.blockPrice st.curBlock) x := by
  subst hst
  dsimp only [dmMartDiff]
  simp only [huntrig, Bool.false_eq_true, ↓reduceIte]

lemma dmMartDiff_mean_zero (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (s : Fin cfg.n) (pref : Fin s.1 → Y) :
    ∑ a : Y, cfg.dmStepProb pol s pref a * cfg.dmMartDiff pol s pref a = 0 := by
  dsimp only [dmStepProb, dmMartDiff]
  split_ifs with htrig
  · simp
  · set st := cfg.dmState pol s.1 s.2.le pref
    set x := pol s pref
    set V := cfg.S.kernel (cfg.blockPrice_nonneg st.curBlock) (cfg.blockPrice_le_a0 st.curBlock) x
    have hcost : cfg.S.cost (cfg.blockPrice st.curBlock) x = klDiv V (W.prob x) := rfl
    rw [hcost]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, V.sum_eq_one, one_mul]
    have hkl : ∑ a : Y, V a * (if 0 < V a then Real.log (V a / W.prob x a) else 0) = klDiv V (W.prob x) := by
      unfold klDiv
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases eq_or_lt_of_le (V.nonneg a) with h0 | hp
      · simp [← h0]
      · simp [hp]
    rw [hkl, sub_self]

lemma dmMartDiff_sq_le (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (s : Fin cfg.n) (pref : Fin s.1 → Y) :
    ∑ a : Y, cfg.dmStepProb pol s pref a * (cfg.dmMartDiff pol s pref a) ^ 2 ≤ cfg.S.σ2 := by
  dsimp only [dmStepProb, dmMartDiff]
  split_ifs with htrig
  · simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
    unfold DMSetup.σ2; positivity
  · set st := cfg.dmState pol s.1 s.2.le pref
    set x := pol s pref
    set V := cfg.S.kernel (cfg.blockPrice_nonneg st.curBlock) (cfg.blockPrice_le_a0 st.curBlock) x
    exact kl_second_moment_le W x V (fun _ hy =>
      mixKernel_supp W cfg.S.hQ₀ cfg.S.hu_nn (cfg.blockPrice_nonneg st.curBlock)
        (cfg.S.h1m_of_le (cfg.blockPrice_le_a0 st.curBlock)) x hy)

/-- Causal auxiliary prefix probability `V_pol(y^j)` for `j ≤ n`. -/
noncomputable def dmPrefixProb (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (j : ℕ) (hj : j ≤ cfg.n) (yPref : Fin j → Y) : ℝ :=
  ∏ s : Fin j, cfg.dmStepProb pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref yPref s) (yPref s)

lemma dmPrefixProb_nonneg (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (j : ℕ) (hj : j ≤ cfg.n) (yPref : Fin j → Y) :
    0 ≤ cfg.dmPrefixProb pol j hj yPref :=
  Finset.prod_nonneg fun _s _ => cfg.dmStepProb_nonneg pol _ _ _

lemma dmPrefixProb_n_eq (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y) :
    cfg.dmPrefixProb pol cfg.n le_rfl y = causalProb (cfg.dmStepProb pol) y := rfl

lemma dmStateAt_appendSeq_of_le (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    {k : ℕ} (hk : k ≤ cfg.n) (yPref : Fin k → Y) (ySuf : Fin (cfg.n - k) → Y) :
    ∀ {t : ℕ} (htk : t ≤ k),
      cfg.dmStateAt pol (appendSeq k hk yPref ySuf) t =
        cfg.dmState pol t (htk.trans hk) (fun u => yPref ⟨u.1, lt_of_lt_of_le u.2 htk⟩) := by
  intro t htk
  have htn : t ≤ cfg.n := htk.trans hk
  simp only [dmStateAt, htn, ↓reduceDIte]
  congr 1
  funext u
  dsimp only [splitPrefix, appendSeq]
  have hlt : u.1 < k := lt_of_lt_of_le u.2 htk
  simp [hlt]

lemma dmStateAt_appendSeq_eq (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    {k : ℕ} (hk : k ≤ cfg.n) (yPref : Fin k → Y) (ySuf : Fin (cfg.n - k) → Y) :
    cfg.dmStateAt pol (appendSeq k hk yPref ySuf) k = cfg.dmState pol k hk yPref := by
  simpa using cfg.dmStateAt_appendSeq_of_le pol hk yPref ySuf le_rfl

/-- Unified pathwise upper bound comparing `dmPrefixProb` against `refPrefixProb` at any stop state. -/
private lemma dmPrefixProb_le_ref (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y)
    {t : ℕ} (ht : t ≤ cfg.n)
    (hend : (cfg.dmStateAt pol y t).triggered = true ∨ t = cfg.n) :
    let st := cfg.dmStateAt pol y t
    let hj : st.stopTime ≤ cfg.n := (cfg.dmStateAt_inv pol y t ht).stop_le.trans ht
    cfg.dmPrefixProb pol st.stopTime hj (splitPrefix st.stopTime hj y) ≤
      cfg.refPrefixProb st.stopTime hj (splitPrefix st.stopTime hj y) *
        (kappa W) ^ st.stopTime * Real.exp (cfg.S.M₀ - cfg.f st.Yval / 2) := by
  dsimp only
  have hinv := cfg.dmStateAt_inv pol y t ht
  set st := cfg.dmStateAt pol y t
  have hj : st.stopTime ≤ cfg.n := hinv.stop_le.trans ht
  obtain ⟨hbu, hcov, hpot⟩ := cfg.dm_pot_cost_bound pol y ht hend
  let Qprod : ℝ := ∏ s : Fin st.stopTime,
    mixOut cfg.S.Q₀ cfg.S.u
      (cfg.blockPrice (cfg.refBlockIdx st.blockSeq ⟨s.1, lt_of_lt_of_le s.2 hj⟩))
      (splitPrefix st.stopTime hj y s)
  have hQprod_nn : 0 ≤ Qprod := Finset.prod_nonneg fun s _ =>
    mixOut_nonneg cfg.S.Q₀ cfg.S.hu_nn (cfg.blockPrice_nonneg _)
      (by linarith [cfg.S.h1m_of_le (cfg.blockPrice_le_a0
        (cfg.refBlockIdx st.blockSeq ⟨s.1, lt_of_lt_of_le s.2 hj⟩))]) _
  have hstep_le : ∀ s : Fin st.stopTime,
      cfg.dmStepProb pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref (splitPrefix st.stopTime hj y) s)
        (splitPrefix st.stopTime hj y s) ≤
      mixOut cfg.S.Q₀ cfg.S.u
        (cfg.blockPrice (cfg.refBlockIdx st.blockSeq ⟨s.1, lt_of_lt_of_le s.2 hj⟩))
        (splitPrefix st.stopTime hj y s) *
      (kappa W * Real.exp (-Real.log (kappa W * rowSuppMass W
        (mixOut cfg.S.Q₀ cfg.S.u (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock))
        (pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref y ⟨s.1, lt_of_lt_of_le s.2 hj⟩))))) := by
    intro s
    have hsn : s.1 < cfg.n := lt_of_lt_of_le s.2 hj
    have hpref_eq : trajPref (splitPrefix st.stopTime hj y) s = trajPref y ⟨s.1, hsn⟩ := rfl
    have huntrig : (cfg.dmStateAt pol y s.1).triggered = false :=
      cfg.dmStateAt_untrig_before_stop pol y ht s.2
    have hst_eq : cfg.dmState pol s.1 hsn.le (trajPref y ⟨s.1, hsn⟩) = cfg.dmStateAt pol y s.1 := by
      simp only [dmStateAt, hsn.le, ↓reduceDIte]; rfl
    have hmatch : cfg.refBlockIdx st.blockSeq ⟨s.1, hsn⟩ = (cfg.dmStateAt pol y s.1).curBlock :=
      hinv.step_match ⟨s.1, hsn⟩ s.2
    rw [hpref_eq, hmatch, cfg.dmStepProb_eq_kernel_of_untrig pol ⟨s.1, hsn⟩ (trajPref y ⟨s.1, hsn⟩) _ hst_eq huntrig]
    set a_s := cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock
    set x_s := pol ⟨s.1, hsn⟩ (trajPref y ⟨s.1, hsn⟩)
    set y_s := splitPrefix st.stopTime hj y s
    have hRpos : 0 < rowSuppMass W (mixOut cfg.S.Q₀ cfg.S.u a_s) x_s :=
      rowSuppMass_mixOut_pos W cfg.S.hQ₀ cfg.S.hu_nn (cfg.blockPrice_nonneg _)
        (cfg.S.h1m_of_le (cfg.blockPrice_le_a0 _)) x_s
    have hκ_pos : 0 < kappa W := kappa_pos W
    have hκR_pos : 0 < kappa W * rowSuppMass W (mixOut cfg.S.Q₀ cfg.S.u a_s) x_s :=
      mul_pos hκ_pos hRpos
    have hQnn : 0 ≤ mixOut cfg.S.Q₀ cfg.S.u a_s y_s :=
      mixOut_nonneg cfg.S.Q₀ cfg.S.hu_nn (cfg.blockPrice_nonneg _)
        (by linarith [cfg.S.h1m_of_le (cfg.blockPrice_le_a0 (cfg.dmStateAt pol y s.1).curBlock)]) y_s
    have hinv_eq : mixOut cfg.S.Q₀ cfg.S.u a_s y_s / rowSuppMass W (mixOut cfg.S.Q₀ cfg.S.u a_s) x_s =
        mixOut cfg.S.Q₀ cfg.S.u a_s y_s *
          (kappa W * Real.exp (-Real.log (kappa W * rowSuppMass W (mixOut cfg.S.Q₀ cfg.S.u a_s) x_s))) := by
      rw [Real.exp_neg, Real.exp_log hκR_pos]
      field_simp [hκ_pos.ne', hRpos.ne']
    rw [← hinv_eq]
    change tiltedKernel W (mixOut cfg.S.Q₀ cfg.S.u a_s) x_s y_s ≤ _
    unfold tiltedKernel
    split_ifs
    · exact le_rfl
    · exact div_nonneg hQnn hRpos.le
  have hT_eq : st.Tval = ∑ s : Fin st.stopTime,
      Real.log (kappa W * rowSuppMass W
        (mixOut cfg.S.Q₀ cfg.S.u (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock))
        (pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref y ⟨s.1, lt_of_lt_of_le s.2 hj⟩))) := by
    rw [hinv.T_sum, ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun s : Fin st.stopTime => (⟨s.1, lt_of_lt_of_le s.2 hj⟩ : Fin cfg.n))
      ?_ ?_ ?_ ?_
    · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩
    · intro s₁ _ s₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
    · intro s hs
      have hlt : s.1 < st.stopTime := (Finset.mem_filter.mp hs).2
      exact ⟨⟨s.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  have hprod_le : cfg.dmPrefixProb pol st.stopTime hj (splitPrefix st.stopTime hj y) ≤
      (Qprod * (kappa W) ^ st.stopTime) * Real.exp (-st.Tval) := by
    have h1 := prod_le_prod_of_nonneg Finset.univ
      (fun s : Fin st.stopTime => cfg.dmStepProb pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩
        (trajPref (splitPrefix st.stopTime hj y) s) (splitPrefix st.stopTime hj y s))
      (fun s : Fin st.stopTime =>
        mixOut cfg.S.Q₀ cfg.S.u
          (cfg.blockPrice (cfg.refBlockIdx st.blockSeq ⟨s.1, lt_of_lt_of_le s.2 hj⟩))
          (splitPrefix st.stopTime hj y s) *
        (kappa W * Real.exp (-Real.log (kappa W * rowSuppMass W
          (mixOut cfg.S.Q₀ cfg.S.u (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock))
          (pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref y ⟨s.1, lt_of_lt_of_le s.2 hj⟩))))))
      (fun s _ => cfg.dmStepProb_nonneg pol _ _ _)
      (fun s _ => hstep_le s)
    have hrhs : (∏ s : Fin st.stopTime,
        mixOut cfg.S.Q₀ cfg.S.u
          (cfg.blockPrice (cfg.refBlockIdx st.blockSeq ⟨s.1, lt_of_lt_of_le s.2 hj⟩))
          (splitPrefix st.stopTime hj y s) *
        (kappa W * Real.exp (-Real.log (kappa W * rowSuppMass W
          (mixOut cfg.S.Q₀ cfg.S.u (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock))
          (pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref y ⟨s.1, lt_of_lt_of_le s.2 hj⟩)))))) =
        (Qprod * (kappa W) ^ st.stopTime) * Real.exp (-st.Tval) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib, ← hT_eq]
      dsimp only [Qprod]; ring
    rwa [hrhs] at h1
  let cFee : ℝ := ∑ b : Fin st.blocksUsed,
    cfg.blockFee (st.blockSeq ⟨b.1, lt_of_lt_of_le b.2 hbu⟩)
  have hu_nn : 0 ≤ Qprod * (kappa W) ^ st.stopTime :=
    mul_nonneg hQprod_nn (pow_nonneg (kappa_pos W).le _)
  have hpb := RateChecks.Boundary.prior_budget hprod_le hu_nn hpot
  have href := cfg.refPrefixProb_ge_of_blockPrefix st.blockSeq hbu hj hcov (splitPrefix st.stopTime hj y)
  have href_mul : (Qprod * (kappa W) ^ st.stopTime * Real.exp (-cFee)) *
        Real.exp (cfg.S.M₀ - cfg.f st.Yval / 2) ≤
      cfg.refPrefixProb st.stopTime hj (splitPrefix st.stopTime hj y) *
        (kappa W) ^ st.stopTime * Real.exp (cfg.S.M₀ - cfg.f st.Yval / 2) := by
    have hrearr : Qprod * (kappa W) ^ st.stopTime * Real.exp (-cFee) =
        (Real.exp (-cFee) * Qprod) * (kappa W) ^ st.stopTime := by ring
    rw [hrearr]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right href (pow_nonneg (kappa_pos W).le _))
      (Real.exp_pos _).le
  exact hpb.trans href_mul

/-- Untriggered pathwise prior bound (`DM` §5.1). -/
lemma dm_untrig_prior_bound (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (y : Fin cfg.n → Y)
    (huntrig : (cfg.dmStateAt pol y cfg.n).triggered = false) :
    causalProb (cfg.dmStepProb pol) y ≤
      cfg.refPrefixProb cfg.n le_rfl y * (kappa W) ^ cfg.n * Real.exp cfg.S.M₀ := by
  have hinv := cfg.dmStateAt_inv pol y cfg.n le_rfl
  have hstop : (cfg.dmStateAt pol y cfg.n).stopTime = cfg.n := hinv.stop_eq_of_untrig huntrig
  have hbound := cfg.dmPrefixProb_le_ref pol y le_rfl (Or.inr rfl)
  dsimp only at hbound
  have hf_nn : 0 ≤ cfg.f (cfg.dmStateAt pol y cfg.n).Yval :=
    potF_nonneg cfg.S.M₀_pos cfg.T_pos cfg.S.ha₀_pos cfg.gStar_pos _
  have hexp : Real.exp (cfg.S.M₀ - cfg.f (cfg.dmStateAt pol y cfg.n).Yval / 2) ≤ Real.exp cfg.S.M₀ :=
    Real.exp_le_exp.mpr (by linarith)
  have hsplit_eq : ∀ (k : ℕ) (hs : k = cfg.n) (hj : k ≤ cfg.n),
      cfg.dmPrefixProb pol k hj (splitPrefix k hj y) = causalProb (cfg.dmStepProb pol) y ∧
      cfg.refPrefixProb k hj (splitPrefix k hj y) = cfg.refPrefixProb cfg.n le_rfl y := by
    intro k hs hj
    cases hs
    exact ⟨rfl, rfl⟩
  have ⟨h1, h2⟩ := hsplit_eq (cfg.dmStateAt pol y cfg.n).stopTime hstop (hinv.stop_le.trans le_rfl)
  rw [h1, h2, hstop] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left hexp
    (mul_nonneg (cfg.refPrefixProb_nonneg cfg.n le_rfl y) (pow_nonneg (kappa_pos W).le _)))

/-- Triggered prefix prior bound (`DM` §5.2): `V_pol(y^{j+1}) ≤ Q_ref(y^{j+1}) κ^{j+1} exp(-γ n)`. -/
lemma dm_trig_prior_bound (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (j : Fin cfg.n) (yPref : Fin (j.1 + 1) → Y)
    (htrig : (cfg.dmState pol (j.1 + 1) j.2 yPref).triggered = true)
    (hstop : (cfg.dmState pol (j.1 + 1) j.2 yPref).stopTime = j.1 + 1) :
    cfg.dmPrefixProb pol (j.1 + 1) j.2 yPref ≤
      cfg.refPrefixProb (j.1 + 1) j.2 yPref * (kappa W) ^ (j.1 + 1) *
        Real.exp (-cfg.S.γ * (cfg.n : ℝ)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, _⟩ := W.supp_nonempty x₀
  let y : Fin cfg.n → Y := appendSeq (j.1 + 1) j.2 yPref (fun _ => y₀)
  have hst_eq : cfg.dmStateAt pol y (j.1 + 1) = cfg.dmState pol (j.1 + 1) j.2 yPref :=
    cfg.dmStateAt_appendSeq_eq pol j.2 yPref (fun _ => y₀)
  have hinv := cfg.dmStateAt_inv pol y (j.1 + 1) j.2
  have htrig' : (cfg.dmStateAt pol y (j.1 + 1)).triggered = true := by rw [hst_eq]; exact htrig
  have hstop' : (cfg.dmStateAt pol y (j.1 + 1)).stopTime = j.1 + 1 := by rw [hst_eq]; exact hstop
  have hbound := cfg.dmPrefixProb_le_ref pol y j.2 (Or.inl htrig')
  dsimp only at hbound
  have hsplit_eq : ∀ (k : ℕ) (hs : k = j.1 + 1) (hj : k ≤ cfg.n),
      cfg.dmPrefixProb pol k hj (splitPrefix k hj y) =
        cfg.dmPrefixProb pol (j.1 + 1) j.2 yPref ∧
      cfg.refPrefixProb k hj (splitPrefix k hj y) =
        cfg.refPrefixProb (j.1 + 1) j.2 yPref := by
    intro k hs hj
    cases hs
    have hy_eq : splitPrefix (j.1 + 1) j.2 y = yPref := by
      funext u; dsimp only [splitPrefix, y, appendSeq]; simp [u.2]
    rw [hy_eq]; exact ⟨rfl, rfl⟩
  have ⟨h1, h2⟩ := hsplit_eq (cfg.dmStateAt pol y (j.1 + 1)).stopTime hstop' (hinv.stop_le.trans j.2)
  rw [h1, h2, hstop'] at hbound
  have hY_ge : 2 * cfg.T ≤ (cfg.dmStateAt pol y (j.1 + 1)).Yval := (hinv.trig_spec htrig').2
  have hf_ge : cfg.S.a₀ * cfg.T ≤ cfg.f (cfg.dmStateAt pol y (j.1 + 1)).Yval :=
    potF_ge_linear_of_trigger cfg.S.M₀_pos cfg.T_pos cfg.S.ha₀_pos cfg.gStar_pos hY_ge
  have hsl := RateChecks.Boundary.slope_threshold hf_ge cfg.h6M0_le
  have hγ_eq : cfg.S.a₀ * cfg.T / 3 = cfg.S.γ * (cfg.n : ℝ) := by
    unfold DMSetup.γ T; ring
  have hexp : Real.exp (cfg.S.M₀ - cfg.f (cfg.dmStateAt pol y (j.1 + 1)).Yval / 2) ≤
      Real.exp (-cfg.S.γ * (cfg.n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact hbound.trans (mul_le_mul_of_nonneg_left hexp
    (mul_nonneg (cfg.refPrefixProb_nonneg (j.1 + 1) j.2 yPref) (pow_nonneg (kappa_pos W).le _)))

/-- Pathwise change-of-measure prefix lower bound (`DM` (5)):
    `V_m(y^j) exp(-j B - 6 δ n) ≤ W_m(y^j)` whenever `j = stopTime` and the martingale sum is `≤ δ n`. -/
private lemma dm_prefix_loss_bound (cfg : DMBlockCfg W δ)
    {M : ℕ} (enc : FeedbackEncoder X Y cfg.n M) (m : Fin M)
    (y : Fin cfg.n → Y) {t : ℕ} (ht : t ≤ cfg.n)
    (hmart : ∑ s : Fin (cfg.dmStateAt (fun s => enc.encode s m) y t).stopTime,
        cfg.dmMartDiff (fun s => enc.encode s m)
          ⟨s.1, lt_of_lt_of_le s.2 ((cfg.dmStateAt_inv (fun s => enc.encode s m) y t ht).stop_le.trans ht)⟩
          (trajPref y ⟨s.1, lt_of_lt_of_le s.2 ((cfg.dmStateAt_inv (fun s => enc.encode s m) y t ht).stop_le.trans ht)⟩)
          (y ⟨s.1, lt_of_lt_of_le s.2 ((cfg.dmStateAt_inv (fun s => enc.encode s m) y t ht).stop_le.trans ht)⟩) ≤
        δ * (cfg.n : ℝ)) :
    let pol := fun s => enc.encode s m
    let st := cfg.dmStateAt pol y t
    let hj : st.stopTime ≤ cfg.n := (cfg.dmStateAt_inv pol y t ht).stop_le.trans ht
    cfg.dmPrefixProb pol st.stopTime hj (splitPrefix st.stopTime hj y) *
        Real.exp (-(st.stopTime : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ)) ≤
      prefixProb W enc m st.stopTime hj (splitPrefix st.stopTime hj y) := by
  dsimp only
  let pol := fun s => enc.encode s m
  have hinv := cfg.dmStateAt_inv pol y t ht
  set st := cfg.dmStateAt pol y t
  have hj : st.stopTime ≤ cfg.n := hinv.stop_le.trans ht
  let yPref : Fin st.stopTime → Y := splitPrefix st.stopTime hj y
  rcases eq_or_lt_of_le (cfg.dmPrefixProb_nonneg pol st.stopTime hj yPref) with hV0 | hVpos
  · rw [← hV0, zero_mul]
    exact prefixProb_nonneg W enc m st.stopTime hj yPref
  · have hstep_pos : ∀ s : Fin st.stopTime,
        0 < cfg.dmStepProb pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref yPref s) (yPref s) := by
      intro s
      by_contra hnot
      have h0 : cfg.dmStepProb pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref yPref s) (yPref s) = 0 :=
        le_antisymm (le_of_not_gt hnot) (cfg.dmStepProb_nonneg pol _ _ _)
      have hprod0 : cfg.dmPrefixProb pol st.stopTime hj yPref = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) h0
      linarith
    have hW_pos : ∀ s : Fin st.stopTime,
        0 < W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 hj⟩ m (trajPref yPref s)) (yPref s) := by
      intro s
      have hsn : s.1 < cfg.n := lt_of_lt_of_le s.2 hj
      have huntrig := cfg.dmStateAt_untrig_before_stop pol y ht s.2
      have hst_eq : cfg.dmState pol s.1 hsn.le (trajPref yPref s) = cfg.dmStateAt pol y s.1 := by
        simp only [dmStateAt, hsn.le, ↓reduceDIte]; rfl
      have hVp := hstep_pos s
      rw [cfg.dmStepProb_eq_kernel_of_untrig pol ⟨s.1, hsn⟩ (trajPref yPref s) (yPref s) hst_eq huntrig] at hVp
      exact mixKernel_supp W cfg.S.hQ₀ cfg.S.hu_nn (cfg.blockPrice_nonneg _)
        (cfg.S.h1m_of_le (cfg.blockPrice_le_a0 _)) _ hVp
    have hWpref_pos : 0 < prefixProb W enc m st.stopTime hj yPref :=
      Finset.prod_pos fun s _ => hW_pos s
    have hlog_ratio :
        Real.log (cfg.dmPrefixProb pol st.stopTime hj yPref /
          prefixProb W enc m st.stopTime hj yPref) =
        ∑ s : Fin st.stopTime,
          Real.log (cfg.dmStepProb pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref yPref s) (yPref s) /
            W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 hj⟩ m (trajPref yPref s)) (yPref s)) := by
      unfold dmPrefixProb prefixProb
      rw [← Finset.prod_div_distrib]
      exact Real.log_prod (fun s _ => (div_pos (hstep_pos s) (hW_pos s)).ne')
    have hterm_eq : ∀ s : Fin st.stopTime,
        Real.log (cfg.dmStepProb pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref yPref s) (yPref s) /
          W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 hj⟩ m (trajPref yPref s)) (yPref s)) =
        cfg.dmMartDiff pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref y ⟨s.1, lt_of_lt_of_le s.2 hj⟩)
          (y ⟨s.1, lt_of_lt_of_le s.2 hj⟩) +
        cfg.S.cost (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock)
          (pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref y ⟨s.1, lt_of_lt_of_le s.2 hj⟩)) := by
      intro s
      have hsn : s.1 < cfg.n := lt_of_lt_of_le s.2 hj
      have huntrig := cfg.dmStateAt_untrig_before_stop pol y ht s.2
      have hst_eq : cfg.dmState pol s.1 hsn.le (trajPref y ⟨s.1, hsn⟩) = cfg.dmStateAt pol y s.1 := by
        simp only [dmStateAt, hsn.le, ↓reduceDIte]; rfl
      have hpref_eq : trajPref yPref s = trajPref y ⟨s.1, hsn⟩ := rfl
      have hy_eq : yPref s = y ⟨s.1, hsn⟩ := rfl
      have hVp := hstep_pos s
      rw [hpref_eq, hy_eq,
        cfg.dmStepProb_eq_kernel_of_untrig pol ⟨s.1, hsn⟩ (trajPref y ⟨s.1, hsn⟩) (y ⟨s.1, hsn⟩) hst_eq huntrig] at hVp ⊢
      rw [cfg.dmMartDiff_eq_of_untrig pol ⟨s.1, hsn⟩ (trajPref y ⟨s.1, hsn⟩) (y ⟨s.1, hsn⟩) hst_eq huntrig]
      dsimp only
      simp only [hVp, ↓reduceIte]
      ring
    have hY_eq : st.Yval =
        (∑ s : Fin st.stopTime,
          cfg.S.cost (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock)
            (pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref y ⟨s.1, lt_of_lt_of_le s.2 hj⟩))) -
        (st.stopTime : ℝ) * (cfg.S.B + 2 * δ) := by
      rw [hinv.Y_sum, ← Finset.sum_filter]
      have hbij :
          (∑ s ∈ Finset.univ.filter (fun s : Fin cfg.n => s.1 < st.stopTime),
            (cfg.S.cost (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock) (pol s (trajPref y s)) -
              cfg.S.B - 2 * δ)) =
          ∑ s : Fin st.stopTime,
            (cfg.S.cost (cfg.blockPrice (cfg.dmStateAt pol y s.1).curBlock)
              (pol ⟨s.1, lt_of_lt_of_le s.2 hj⟩ (trajPref y ⟨s.1, lt_of_lt_of_le s.2 hj⟩)) -
              (cfg.S.B + 2 * δ)) := by
        symm
        refine Finset.sum_nbij (fun s : Fin st.stopTime => (⟨s.1, lt_of_lt_of_le s.2 hj⟩ : Fin cfg.n))
          ?_ ?_ ?_ ?_
        · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩
        · intro s₁ _ s₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
        · intro s hs
          have hlt : s.1 < st.stopTime := (Finset.mem_filter.mp hs).2
          exact ⟨⟨s.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; ring
      rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hX_le_pre :
        Real.log (cfg.dmPrefixProb pol st.stopTime hj yPref / prefixProb W enc m st.stopTime hj yPref) ≤
          st.Yval + (st.stopTime : ℝ) * (cfg.S.B + 2 * δ) + δ * (cfg.n : ℝ) := by
      rw [hlog_ratio]
      simp_rw [hterm_eq]
      rw [Finset.sum_add_distrib]
      linarith
    have hY_cap : st.Yval ≤ 2 * δ * (cfg.n : ℝ) + cfg.S.C₀ := by
      simpa [T, mul_assoc] using hinv.Y_le_cap
    have hjR : (st.stopTime : ℝ) ≤ (cfg.n : ℝ) := by exact_mod_cast hj
    have hX_le := RateChecks.Boundary.prefix_loss hY_cap cfg.hC0_le_T hjR cfg.S.hδ_pos.le hX_le_pre
    have hdiv_le : cfg.dmPrefixProb pol st.stopTime hj yPref / prefixProb W enc m st.stopTime hj yPref ≤
        Real.exp ((st.stopTime : ℝ) * cfg.S.B + 6 * δ * (cfg.n : ℝ)) := by
      rw [← Real.exp_log (div_pos hVpos hWpref_pos)]
      exact Real.exp_le_exp.mpr hX_le
    have h1 := (div_le_iff₀ hWpref_pos).mp hdiv_le
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(st.stopTime : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ))).le
    have hcancel : Real.exp ((st.stopTime : ℝ) * cfg.S.B + 6 * δ * (cfg.n : ℝ)) *
        Real.exp (-(st.stopTime : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc cfg.dmPrefixProb pol st.stopTime hj yPref *
            Real.exp (-(st.stopTime : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ))
        ≤ prefixProb W enc m st.stopTime hj yPref *
            (Real.exp ((st.stopTime : ℝ) * cfg.S.B + 6 * δ * (cfg.n : ℝ)) *
              Real.exp (-(st.stopTime : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ))) := by linarith
      _ = prefixProb W enc m st.stopTime hj yPref := by rw [hcancel, mul_one]

/-- Prefix-only triggered good event at stopping time `j.1 + 1` (`j : Fin n`). -/
def dmPrefGood (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (j : Fin cfg.n) (yPref : Fin (j.1 + 1) → Y) : Prop :=
  let st := cfg.dmState pol (j.1 + 1) j.2 yPref
  st.triggered = true ∧ st.stopTime = j.1 + 1 ∧
  |∑ s : Fin (j.1 + 1),
    cfg.dmMartDiff pol ⟨s.1, lt_of_lt_of_le s.2 j.2⟩ (trajPref yPref s) (yPref s)| <
    δ * (cfg.n : ℝ)

lemma dmPrefGood_iff_appendSeq (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X)
    (j : Fin cfg.n) (yPref : Fin (j.1 + 1) → Y) (ySuf : Fin (cfg.n - (j.1 + 1)) → Y) :
    let y := appendSeq (j.1 + 1) j.2 yPref ySuf
    (|∑ s : Fin cfg.n, cfg.dmMartDiff pol s (trajPref y s) (y s)| < δ * (cfg.n : ℝ) ∧
      (cfg.dmStateAt pol y cfg.n).triggered = true ∧
      (cfg.dmStateAt pol y cfg.n).stopTime = j.1 + 1) ↔
    cfg.dmPrefGood pol j yPref := by
  dsimp only [dmPrefGood]
  set y := appendSeq (j.1 + 1) j.2 yPref ySuf
  have hst_j : cfg.dmStateAt pol y (j.1 + 1) = cfg.dmState pol (j.1 + 1) j.2 yPref :=
    cfg.dmStateAt_appendSeq_eq pol j.2 yPref ySuf
  have hmart_split : (cfg.dmState pol (j.1 + 1) j.2 yPref).triggered = true →
      (∑ s : Fin cfg.n, cfg.dmMartDiff pol s (trajPref y s) (y s)) =
      ∑ s : Fin (j.1 + 1),
        cfg.dmMartDiff pol ⟨s.1, lt_of_lt_of_le s.2 j.2⟩ (trajPref yPref s) (yPref s) := by
    intro htrig
    rw [sum_fin_split j.2]
    have hpre : (∑ s : Fin (j.1 + 1),
        cfg.dmMartDiff pol ⟨s.1, lt_of_lt_of_le s.2 j.2⟩
          (trajPref y ⟨s.1, lt_of_lt_of_le s.2 j.2⟩) (y ⟨s.1, lt_of_lt_of_le s.2 j.2⟩)) =
        ∑ s : Fin (j.1 + 1),
          cfg.dmMartDiff pol ⟨s.1, lt_of_lt_of_le s.2 j.2⟩ (trajPref yPref s) (yPref s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hy_s : y ⟨s.1, lt_of_lt_of_le s.2 j.2⟩ = yPref s := by
        dsimp only [y, appendSeq]; simp [s.2]
      have htp_s : trajPref y ⟨s.1, lt_of_lt_of_le s.2 j.2⟩ = trajPref yPref s := by
        funext u; dsimp only [trajPref, y, appendSeq]
        have hu : u.1 < j.1 + 1 := lt_trans u.2 s.2
        simp [hu]
      rw [hy_s, htp_s]
    have hsuf : (∑ s : Fin (cfg.n - (j.1 + 1)),
        cfg.dmMartDiff pol ⟨j.1 + 1 + s.1, by omega⟩
          (trajPref y ⟨j.1 + 1 + s.1, by omega⟩) (y ⟨j.1 + 1 + s.1, by omega⟩)) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      have hidx_lt : j.1 + 1 + s.1 < cfg.n := by omega
      have hst_s : cfg.dmState pol (j.1 + 1 + s.1) hidx_lt.le (trajPref y ⟨j.1 + 1 + s.1, hidx_lt⟩) =
          cfg.dmStateAt pol y (j.1 + 1 + s.1) := by
        simp only [dmStateAt, hidx_lt.le, ↓reduceDIte]; rfl
      have htrig_s : (cfg.dmStateAt pol y (j.1 + 1 + s.1)).triggered = true := by
        rw [cfg.dmStateAt_eq_of_triggered pol y (Nat.le_add_right _ _) hidx_lt.le (by rwa [hst_j])]
        rwa [hst_j]
      exact cfg.dmMartDiff_eq_zero_of_trig pol ⟨j.1 + 1 + s.1, hidx_lt⟩ _ _ (by rw [hst_s]; exact htrig_s)
    rw [hpre, hsuf, add_zero]
  constructor
  · rintro ⟨hmart, htrig_n, hstop_n⟩
    have hEq_n : cfg.dmStateAt pol y (j.1 + 1) = cfg.dmStateAt pol y cfg.n := by
      have h := cfg.dmStateAt_stopTime_eq_self pol y le_rfl
      rwa [hstop_n] at h
    have htrig_j : (cfg.dmState pol (j.1 + 1) j.2 yPref).triggered = true := by
      rw [← hst_j, hEq_n]; exact htrig_n
    have hstop_j : (cfg.dmState pol (j.1 + 1) j.2 yPref).stopTime = j.1 + 1 := by
      rw [← hst_j, hEq_n]; exact hstop_n
    exact ⟨htrig_j, hstop_j, by rwa [← hmart_split htrig_j]⟩
  · rintro ⟨htrig_j, hstop_j, hmart_j⟩
    have hEq_n : cfg.dmStateAt pol y cfg.n = cfg.dmState pol (j.1 + 1) j.2 yPref := by
      rw [cfg.dmStateAt_eq_of_triggered pol y j.2 le_rfl (by rwa [hst_j]), hst_j]
    exact ⟨by rwa [hmart_split htrig_j], by rw [hEq_n]; exact htrig_j, by rw [hEq_n]; exact hstop_j⟩

section
open Classical

/-- Exact marginalization of triggered good trajectories at stopping time `j.1 + 1`. -/
lemma sum_causalProb_trig_at (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) (j : Fin cfg.n) :
    (∑ y : Fin cfg.n → Y,
      if (|∑ s : Fin cfg.n, cfg.dmMartDiff pol s (trajPref y s) (y s)| < δ * (cfg.n : ℝ) ∧
          (cfg.dmStateAt pol y cfg.n).triggered = true ∧
          (cfg.dmStateAt pol y cfg.n).stopTime = j.1 + 1)
      then causalProb (cfg.dmStepProb pol) y else 0) =
    ∑ yPref : Fin (j.1 + 1) → Y,
      if cfg.dmPrefGood pol j yPref then cfg.dmPrefixProb pol (j.1 + 1) j.2 yPref else 0 := by
  rw [← Equiv.sum_comp (seqSplitEquiv (j.1 + 1) j.2).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun yPref _ => ?_
  by_cases hgood : cfg.dmPrefGood pol j yPref
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hgood)]
    have htrig_j : (cfg.dmState pol (j.1 + 1) j.2 yPref).triggered = true := hgood.1
    have hfactor : ∀ ySuf : Fin (cfg.n - (j.1 + 1)) → Y,
        (if (|∑ s : Fin cfg.n, cfg.dmMartDiff pol s
                (trajPref ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf)) s)
                ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf) s)| < δ * (cfg.n : ℝ) ∧
              (cfg.dmStateAt pol ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf)) cfg.n).triggered = true ∧
              (cfg.dmStateAt pol ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf)) cfg.n).stopTime = j.1 + 1)
          then causalProb (cfg.dmStepProb pol) ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf)) else 0) =
          cfg.dmPrefixProb pol (j.1 + 1) j.2 yPref *
            ∏ s : Fin (cfg.n - (j.1 + 1)),
              W.prob (pol ⟨j.1 + 1 + s.1, by omega⟩
                (fun u : Fin (j.1 + 1 + s.1) =>
                  if hu : u.1 < j.1 + 1 then yPref ⟨u.1, hu⟩ else ySuf ⟨u.1 - (j.1 + 1), by omega⟩))
                (ySuf s) := by
      intro ySuf
      have hcond : |∑ s : Fin cfg.n, cfg.dmMartDiff pol s
              (trajPref ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf)) s)
              ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf) s)| < δ * (cfg.n : ℝ) ∧
            (cfg.dmStateAt pol ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf)) cfg.n).triggered = true ∧
            (cfg.dmStateAt pol ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf)) cfg.n).stopTime = j.1 + 1 :=
        (cfg.dmPrefGood_iff_appendSeq pol j yPref ySuf).mpr hgood
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      set y := appendSeq (j.1 + 1) j.2 yPref ySuf
      change causalProb (cfg.dmStepProb pol) y = _
      unfold causalProb
      rw [prod_fin_split j.2]
      congr 1
      · unfold dmPrefixProb
        refine Finset.prod_congr rfl fun s _ => ?_
        have hy_s : y ⟨s.1, lt_of_lt_of_le s.2 j.2⟩ = yPref s := by
          dsimp only [y, appendSeq]; simp [s.2]
        have htp_s : trajPref y ⟨s.1, lt_of_lt_of_le s.2 j.2⟩ = trajPref yPref s := by
          funext u; dsimp only [trajPref, y, appendSeq]
          have hu : u.1 < j.1 + 1 := lt_trans u.2 s.2
          simp [hu]
        rw [hy_s, htp_s]
      · refine Finset.prod_congr rfl fun s _ => ?_
        have hidx_lt : j.1 + 1 + s.1 < cfg.n := by omega
        have hst_j : cfg.dmStateAt pol y (j.1 + 1) = cfg.dmState pol (j.1 + 1) j.2 yPref :=
          cfg.dmStateAt_appendSeq_eq pol j.2 yPref ySuf
        have hst_s : cfg.dmState pol (j.1 + 1 + s.1) hidx_lt.le (trajPref y ⟨j.1 + 1 + s.1, hidx_lt⟩) =
            cfg.dmStateAt pol y (j.1 + 1 + s.1) := by
          simp only [dmStateAt, hidx_lt.le, ↓reduceDIte]; rfl
        have htrig_s : (cfg.dmStateAt pol y (j.1 + 1 + s.1)).triggered = true := by
          rw [cfg.dmStateAt_eq_of_triggered pol y (Nat.le_add_right _ _) hidx_lt.le (by rwa [hst_j])]
          rwa [hst_j]
        have hy_s : y ⟨j.1 + 1 + s.1, hidx_lt⟩ = ySuf s := by
          dsimp only [y, appendSeq]
          have hnot : ¬ (j.1 + 1 + s.1 < j.1 + 1) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        have htp_s : trajPref y ⟨j.1 + 1 + s.1, hidx_lt⟩ =
            (fun u : Fin (j.1 + 1 + s.1) =>
              if hu : u.1 < j.1 + 1 then yPref ⟨u.1, hu⟩ else ySuf ⟨u.1 - (j.1 + 1), by omega⟩) := rfl
        rw [cfg.dmStepProb_eq_W_of_trig pol ⟨j.1 + 1 + s.1, hidx_lt⟩ _ _ (by rw [hst_s]; exact htrig_s),
          hy_s, htp_s]
    simp_rw [hfactor, ← Finset.mul_sum]
    rw [causal_suffix_sum_one (fun _ => W.prob) (fun _ => W.row_sum) pol (j.1 + 1) j.2 yPref, mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hgood)]
    refine Finset.sum_eq_zero fun ySuf _ => ?_
    have hnot : ¬ (|∑ s : Fin cfg.n, cfg.dmMartDiff pol s
            (trajPref ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf)) s)
            ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf) s)| < δ * (cfg.n : ℝ) ∧
          (cfg.dmStateAt pol ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf)) cfg.n).triggered = true ∧
          (cfg.dmStateAt pol ((seqSplitEquiv (j.1 + 1) j.2).symm (yPref, ySuf)) cfg.n).stopTime = j.1 + 1) :=
      mt (cfg.dmPrefGood_iff_appendSeq pol j yPref ySuf).mp hgood
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

/-- Total triggered good auxiliary mass decomposes over stopping times `j : Fin n` and prefixes `yPref`. -/
lemma sum_causalProb_trig_total (cfg : DMBlockCfg W δ)
    (pol : (s : Fin cfg.n) → (Fin s.1 → Y) → X) :
    (∑ y : Fin cfg.n → Y,
      if (|∑ s : Fin cfg.n, cfg.dmMartDiff pol s (trajPref y s) (y s)| < δ * (cfg.n : ℝ) ∧
          (cfg.dmStateAt pol y cfg.n).triggered = true)
      then causalProb (cfg.dmStepProb pol) y else 0) =
    ∑ j : Fin cfg.n, ∑ yPref : Fin (j.1 + 1) → Y,
      if cfg.dmPrefGood pol j yPref then cfg.dmPrefixProb pol (j.1 + 1) j.2 yPref else 0 := by
  simp_rw [← cfg.sum_causalProb_trig_at pol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : |∑ s : Fin cfg.n, cfg.dmMartDiff pol s (trajPref y s) (y s)| < δ * (cfg.n : ℝ) ∧
      (cfg.dmStateAt pol y cfg.n).triggered = true
  · have hinv := cfg.dmStateAt_inv pol y cfg.n le_rfl
    have hge1 : 1 ≤ (cfg.dmStateAt pol y cfg.n).stopTime := (hinv.trig_spec h.2).1
    have hle_n : (cfg.dmStateAt pol y cfg.n).stopTime ≤ cfg.n := hinv.stop_le
    let j₀ : Fin cfg.n := ⟨(cfg.dmStateAt pol y cfg.n).stopTime - 1, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), Finset.sum_eq_single j₀]
    · have heq : (cfg.dmStateAt pol y cfg.n).stopTime = j₀.1 + 1 := by dsimp only [j₀]; omega
      exact (ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1, h.2, heq⟩)).symm
    · intro j _ hne
      have hne_val : (cfg.dmStateAt pol y cfg.n).stopTime ≠ j.1 + 1 := by
        intro heq; apply hne; apply Fin.ext; dsimp only [j₀]; omega
      exact ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hne_val h'.2.2))
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ (|∑ s : Fin cfg.n, cfg.dmMartDiff pol s (trajPref y s) (y s)| < δ * (cfg.n : ℝ) ∧
        (cfg.dmStateAt pol y cfg.n).triggered = true ∧
        (cfg.dmStateAt pol y cfg.n).stopTime = j.1 + 1) := fun h' => h ⟨h'.1, h'.2.1⟩
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

end

/-- Prefix-level `DM` (5) inequality directly from `dmPrefGood`. -/
lemma dm_prefix_loss_of_prefGood (cfg : DMBlockCfg W δ)
    {M : ℕ} (enc : FeedbackEncoder X Y cfg.n M) (m : Fin M)
    (j : Fin cfg.n) (yPref : Fin (j.1 + 1) → Y)
    (hgood : cfg.dmPrefGood (fun s => enc.encode s m) j yPref) :
    cfg.dmPrefixProb (fun s => enc.encode s m) (j.1 + 1) j.2 yPref *
        Real.exp (-((j.1 + 1 : ℕ) : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ)) ≤
      prefixProb W enc m (j.1 + 1) j.2 yPref := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, _⟩ := W.supp_nonempty x₀
  let pol := fun s => enc.encode s m
  let y : Fin cfg.n → Y := appendSeq (j.1 + 1) j.2 yPref (fun _ => y₀)
  have hst_j : cfg.dmStateAt pol y (j.1 + 1) = cfg.dmState pol (j.1 + 1) j.2 yPref :=
    cfg.dmStateAt_appendSeq_eq pol j.2 yPref (fun _ => y₀)
  have hstop : (cfg.dmStateAt pol y (j.1 + 1)).stopTime = j.1 + 1 := by
    rw [hst_j]; exact hgood.2.1
  have hinv := cfg.dmStateAt_inv pol y (j.1 + 1) j.2
  have hmart_le :
      (∑ s : Fin (cfg.dmStateAt pol y (j.1 + 1)).stopTime,
        cfg.dmMartDiff pol ⟨s.1, lt_of_lt_of_le s.2 (hinv.stop_le.trans j.2)⟩
          (trajPref y ⟨s.1, lt_of_lt_of_le s.2 (hinv.stop_le.trans j.2)⟩)
          (y ⟨s.1, lt_of_lt_of_le s.2 (hinv.stop_le.trans j.2)⟩)) ≤ δ * (cfg.n : ℝ) := by
    have hsum_eq : ∀ (k : ℕ) (hk_eq : k = j.1 + 1) (hk : k ≤ cfg.n),
        (∑ s : Fin k, cfg.dmMartDiff pol ⟨s.1, lt_of_lt_of_le s.2 hk⟩
          (trajPref y ⟨s.1, lt_of_lt_of_le s.2 hk⟩) (y ⟨s.1, lt_of_lt_of_le s.2 hk⟩)) =
        ∑ s : Fin (j.1 + 1),
          cfg.dmMartDiff pol ⟨s.1, lt_of_lt_of_le s.2 j.2⟩ (trajPref yPref s) (yPref s) := by
      intro k hk_eq hk
      cases hk_eq
      refine Finset.sum_congr rfl fun s _ => ?_
      have hy_s : y ⟨s.1, lt_of_lt_of_le s.2 j.2⟩ = yPref s := by
        dsimp only [y, appendSeq]; simp [s.2]
      have htp_s : trajPref y ⟨s.1, lt_of_lt_of_le s.2 j.2⟩ = trajPref yPref s := by
        funext u; dsimp only [trajPref, y, appendSeq]
        have hu : u.1 < j.1 + 1 := lt_trans u.2 s.2
        simp [hu]
      rw [hy_s, htp_s]
    rw [hsum_eq _ hstop (hinv.stop_le.trans j.2)]
    exact (abs_lt.mp hgood.2.2).2.le
  have hloss := cfg.dm_prefix_loss_bound enc m y j.2 hmart_le
  dsimp only at hloss
  have hrew : ∀ (k : ℕ) (hk_eq : k = j.1 + 1) (hk : k ≤ cfg.n),
      cfg.dmPrefixProb pol k hk (splitPrefix k hk y) = cfg.dmPrefixProb pol (j.1 + 1) j.2 yPref ∧
      prefixProb W enc m k hk (splitPrefix k hk y) = prefixProb W enc m (j.1 + 1) j.2 yPref := by
    intro k hk_eq hk
    cases hk_eq
    have hy_eq : splitPrefix (j.1 + 1) j.2 y = yPref := by
      funext u; dsimp only [splitPrefix, y, appendSeq]; simp [u.2]
    rw [hy_eq]; exact ⟨rfl, rfl⟩
  have ⟨h1, h2⟩ := hrew _ hstop (hinv.stop_le.trans j.2)
  rw [h1, h2, hstop] at hloss
  exact hloss

end DMBlockCfg

/-- Residual suffix code obtained by conditioning `C` on an observed prefix `yPref : Fin k → Y`. -/
def residualCode {X Y : Type*} {n M : ℕ} (C : FeedbackCode X Y n M)
    (k : ℕ) (hk : k ≤ n) (yPref : Fin k → Y) : FeedbackCode X Y (n - k) M where
  enc := ⟨fun s m sufPref =>
    C.enc.encode ⟨k + s.1, by omega⟩ m (fun u : Fin (k + s.1) =>
      if hu : u.1 < k then yPref ⟨u.1, hu⟩ else sufPref ⟨u.1 - k, by omega⟩)⟩
  dec := fun ySuf => C.dec (DMBlockCfg.appendSeq k hk yPref ySuf)

/-- Exact prefix-suffix factorization of `condErr W C m`. -/
lemma condErr_eq_sum_prefix_residual {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (C : FeedbackCode X Y n M)
    (k : ℕ) (hk : k ≤ n) (m : Fin M) :
    condErr W C m =
      ∑ yPref : Fin k → Y,
        prefixProb W C.enc m k hk yPref * condErr W (residualCode C k hk yPref) m := by
  classical
  unfold condErr
  rw [← Equiv.sum_comp (DMBlockCfg.seqSplitEquiv k hk).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun yPref _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ySuf _ => ?_
  by_cases hdec : C.dec ((DMBlockCfg.seqSplitEquiv k hk).symm (yPref, ySuf)) = m
  · have h1 : (if C.dec ((DMBlockCfg.seqSplitEquiv k hk).symm (yPref, ySuf)) = m then (0 : ℝ)
        else pathProb W C.enc m ((DMBlockCfg.seqSplitEquiv k hk).symm (yPref, ySuf))) = 0 :=
      ite_eq_left_of_eq_true _ _ (eq_true hdec)
    have h2 : (if (residualCode C k hk yPref).dec ySuf = m then (0 : ℝ)
        else pathProb W (residualCode C k hk yPref).enc m ySuf) = 0 :=
      ite_eq_left_of_eq_true _ _ (eq_true hdec)
    rw [h1, h2, mul_zero]
  · have h1 : (if C.dec ((DMBlockCfg.seqSplitEquiv k hk).symm (yPref, ySuf)) = m then (0 : ℝ)
        else pathProb W C.enc m ((DMBlockCfg.seqSplitEquiv k hk).symm (yPref, ySuf))) =
        pathProb W C.enc m ((DMBlockCfg.seqSplitEquiv k hk).symm (yPref, ySuf)) :=
      ite_eq_right_of_eq_false _ _ (eq_false hdec)
    have h2 : (if (residualCode C k hk yPref).dec ySuf = m then (0 : ℝ)
        else pathProb W (residualCode C k hk yPref).enc m ySuf) =
        pathProb W (residualCode C k hk yPref).enc m ySuf :=
      ite_eq_right_of_eq_false _ _ (eq_false hdec)
    rw [h1, h2]
    change pathProb W C.enc m (DMBlockCfg.appendSeq k hk yPref ySuf) = _
    unfold pathProb prefixProb
    rw [DMBlockCfg.prod_fin_split hk]
    congr 1
    · refine Finset.prod_congr rfl fun s _ => ?_
      have hy_s : DMBlockCfg.appendSeq k hk yPref ySuf ⟨s.1, lt_of_lt_of_le s.2 hk⟩ = yPref s := by
        dsimp only [DMBlockCfg.appendSeq]; simp [s.2]
      have hp_s : prefixOf (DMBlockCfg.appendSeq k hk yPref ySuf) ⟨s.1, lt_of_lt_of_le s.2 hk⟩ =
          (fun u : Fin s.1 => yPref ⟨u.1, lt_trans u.2 s.2⟩) := by
        funext u; dsimp only [prefixOf, DMBlockCfg.appendSeq]
        have hu : u.1 < k := lt_trans u.2 s.2
        simp [hu]
      rw [hy_s, hp_s]
    · refine Finset.prod_congr rfl fun s _ => ?_
      have hy_s : DMBlockCfg.appendSeq k hk yPref ySuf ⟨k + s.1, by omega⟩ = ySuf s := by
        dsimp only [DMBlockCfg.appendSeq]
        have hnot : ¬ (k + s.1 < k) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      have hp_s : prefixOf (DMBlockCfg.appendSeq k hk yPref ySuf) ⟨k + s.1, by omega⟩ =
          (fun u : Fin (k + s.1) =>
            if hu : u.1 < k then yPref ⟨u.1, hu⟩ else prefixOf ySuf s ⟨u.1 - k, by omega⟩) :=
        rfl
      rw [hy_s, hp_s]
      rfl

/-- Unified weighted residual error lower bound for ALL `h ≤ n` (combining `converse_R_weighted_finite`
    for `h ≥ h₀` and the finite-alphabet union bound for `h < h₀`, including `h = 0`). -/
private lemma weighted_residual_err_lb {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) {h₀ n : ℕ}
    (hconv : ∀ h ≥ h₀, ∀ (M : ℕ) (C : FeedbackCode X Y h M) (w : Simplex (Fin M)),
      (∀ m : Fin M, w m ≤ Real.exp (-(h : ℝ) * (R0 W + γ / 2))) →
      Real.exp (-(h : ℝ) * (spherePackingReal W (R0 W + γ / 2) + δ)) ≤
        ∑ m : Fin M, w m * condErr W C m)
    (h6n_half : 6 * (n : ℝ) ≤ Real.exp (γ * (n : ℝ) / 2))
    (hsmall_h : 2 * ((Fintype.card Y : ℝ) ^ h₀) * (6 * (n : ℝ)) ≤ Real.exp (γ * (n : ℝ)))
    {h M : ℕ} (hhn : h ≤ n) (C : FeedbackCode X Y h M) (w : Simplex (Fin M))
    (hw : ∀ m : Fin M, w m ≤ 6 * (n : ℝ) * Real.exp (-γ * (n : ℝ)) / (kappa W) ^ h) :
    (1 / 2 : ℝ) * Real.exp (-(h : ℝ) * (spherePackingReal W (R0 W) + δ)) ≤
      ∑ m : Fin M, w m * condErr W C m := by
  classical
  by_cases hge : h₀ ≤ h
  · -- Large residual horizon `h ≥ h₀`: apply `TrackC.converse_R_weighted_finite`!
    have hw_exp : ∀ m : Fin M, w m ≤ Real.exp (-(h : ℝ) * (R0 W + γ / 2)) := by
      intro m
      have hκ_pow : (kappa W) ^ h = Real.exp ((h : ℝ) * R0 W) := by
        rw [Real.exp_nat_mul, R0, Real.exp_log (kappa_pos W)]
      have h1 := hw m
      rw [hκ_pow] at h1
      have hdiv_eq : 6 * (n : ℝ) * Real.exp (-γ * (n : ℝ)) / Real.exp ((h : ℝ) * R0 W) =
          (6 * (n : ℝ) * Real.exp (-γ * (n : ℝ) / 2)) *
            Real.exp (-γ * (n : ℝ) / 2 - (h : ℝ) * R0 W) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc (6 * (n : ℝ)), mul_assoc (6 * (n : ℝ)),
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      rw [hdiv_eq] at h1
      have hfac1 : 6 * (n : ℝ) * Real.exp (-γ * (n : ℝ) / 2) ≤ 1 := by
        have hpos := Real.exp_pos (γ * (n : ℝ) / 2)
        have hrew : -γ * (n : ℝ) / 2 = -(γ * (n : ℝ) / 2) := by ring
        rw [hrew, Real.exp_neg, mul_inv_le_iff₀ hpos, one_mul]
        exact h6n_half
      have hfac2 : Real.exp (-γ * (n : ℝ) / 2 - (h : ℝ) * R0 W) ≤
          Real.exp (-(h : ℝ) * (R0 W + γ / 2)) := by
        apply Real.exp_le_exp.mpr
        have hhR : (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhn
        nlinarith
      calc w m
          ≤ (6 * (n : ℝ) * Real.exp (-γ * (n : ℝ) / 2)) *
              Real.exp (-γ * (n : ℝ) / 2 - (h : ℝ) * R0 W) := h1
        _ ≤ 1 * Real.exp (-(h : ℝ) * (R0 W + γ / 2)) :=
            mul_le_mul hfac1 hfac2 (Real.exp_pos _).le zero_le_one
        _ = Real.exp (-(h : ℝ) * (R0 W + γ / 2)) := one_mul _
    have hlb := hconv h hge M C w hw_exp
    have hanti : spherePackingReal W (R0 W + γ / 2) ≤ spherePackingReal W (R0 W) :=
      spherePackingReal_antitone W (le_rfl : R0 W ≤ R0 W) (show R0 W ≤ R0 W + γ / 2 by linarith) (by linarith)
    have hexp_le : Real.exp (-(h : ℝ) * (spherePackingReal W (R0 W) + δ)) ≤
        Real.exp (-(h : ℝ) * (spherePackingReal W (R0 W + γ / 2) + δ)) := by
      apply Real.exp_le_exp.mpr
      have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      nlinarith
    have hhalf : (1 / 2 : ℝ) * Real.exp (-(h : ℝ) * (spherePackingReal W (R0 W) + δ)) ≤
        Real.exp (-(h : ℝ) * (spherePackingReal W (R0 W) + δ)) := by
      linarith [Real.exp_pos (-(h : ℝ) * (spherePackingReal W (R0 W) + δ))]
    exact hhalf.trans (hexp_le.trans hlb)
  · -- Small residual horizon `h < h₀`: finite-alphabet union bound gives `≥ 1/2`!
    have hlt : h < h₀ := lt_of_not_ge hge
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀, _⟩ := W.supp_nonempty x₀
    have hcardY_ge1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨y₀⟩
    have hcorr_id : ∀ m : Fin M,
        1 - condErr W C m = ∑ y : Fin h → Y, if C.dec y = m then pathProb W C.enc m y else 0 := by
      intro m
      have htot := pathProb_sum_one W C.enc m
      have hsplit : ∑ y : Fin h → Y, pathProb W C.enc m y =
          (∑ y : Fin h → Y, if C.dec y = m then pathProb W C.enc m y else 0) +
          (∑ y : Fin h → Y, if C.dec y = m then 0 else pathProb W C.enc m y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      unfold condErr; linarith
    have hcorr_le : ∑ m : Fin M, w m * (1 - condErr W C m) ≤ 1 / 2 := by
      simp_rw [hcorr_id, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ y : Fin h → Y,
          (∑ m : Fin M, w m * (if C.dec y = m then pathProb W C.enc m y else 0)) ≤
            6 * (n : ℝ) * Real.exp (-γ * (n : ℝ)) := by
        intro y
        rw [Finset.sum_eq_single (C.dec y)]
        · simp only [↓reduceIte]
          have hp_le1 : pathProb W C.enc (C.dec y) y ≤ 1 := by
            calc pathProb W C.enc (C.dec y) y
                ≤ ∑ y' : Fin h → Y, pathProb W C.enc (C.dec y) y' :=
                  Finset.single_le_sum (f := fun y' => pathProb W C.enc (C.dec y) y')
                    (fun y' _ => pathProb_nonneg W C.enc (C.dec y) y') (Finset.mem_univ y)
              _ = 1 := pathProb_sum_one W C.enc _
          have hκ_ge1 : (1 : ℝ) ≤ (kappa W) ^ h := one_le_pow₀ (one_le_kappa W)
          have hwm : w (C.dec y) ≤ 6 * (n : ℝ) * Real.exp (-γ * (n : ℝ)) := by
            have h1 := hw (C.dec y)
            have hnn : 0 ≤ 6 * (n : ℝ) * Real.exp (-γ * (n : ℝ)) := by positivity
            exact h1.trans (div_le_self hnn hκ_ge1)
          calc w (C.dec y) * pathProb W C.enc (C.dec y) y
              ≤ w (C.dec y) * 1 := mul_le_mul_of_nonneg_left hp_le1 (w.nonneg _)
            _ = w (C.dec y) := mul_one _
            _ ≤ 6 * (n : ℝ) * Real.exp (-γ * (n : ℝ)) := hwm
        · intro m _ hne; simp [Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      calc (∑ y : Fin h → Y, ∑ m : Fin M, w m * (if C.dec y = m then pathProb W C.enc m y else 0))
          ≤ ∑ _y : Fin h → Y, (6 * (n : ℝ) * Real.exp (-γ * (n : ℝ))) :=
            Finset.sum_le_sum fun y _ => hinner y
        _ = (Fintype.card Y : ℝ) ^ h * (6 * (n : ℝ) * Real.exp (-γ * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
            push_cast; rfl
        _ ≤ (Fintype.card Y : ℝ) ^ h₀ * (6 * (n : ℝ) * Real.exp (-γ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hcardY_ge1 hlt.le) (by positivity)
        _ ≤ 1 / 2 := by
            have hpos := Real.exp_pos (γ * (n : ℝ))
            have hrew : -γ * (n : ℝ) = -(γ * (n : ℝ)) := by ring
            rw [hrew, Real.exp_neg]
            have h1 : (Fintype.card Y : ℝ) ^ h₀ * (6 * (n : ℝ)) * (Real.exp (γ * (n : ℝ)))⁻¹ ≤ 1 / 2 := by
              rw [mul_inv_le_iff₀ hpos]; linarith
            linarith
    have herr_ge : 1 / 2 ≤ ∑ m : Fin M, w m * condErr W C m := by
      have hsum1 : (∑ m : Fin M, w m * (1 - condErr W C m)) + ∑ m : Fin M, w m * condErr W C m = 1 := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ m : Fin M, w m * (1 - condErr W C m) + w m * condErr W C m = w m := fun m => by ring
        simp_rw [hpt]; exact w.sum_eq_one
      linarith
    have hexp_le1 : Real.exp (-(h : ℝ) * (spherePackingReal W (R0 W) + δ)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      have hB0 : 0 ≤ spherePackingReal W (R0 W) := spherePackingReal_nonneg W (R0 W)
      nlinarith
    linarith

/-! ### 5. Fixed-`n` Proof, Main Converse (`DM_converse`), Unconditional `DQParams`, and Critical Limit -/

section
open Classical

/-- Fixed-blocklength constant-multiple converse (`DM` §5):
    for any valid `DMBlockCfg` satisfying the explicit Chebyshev and residual-tail thresholds,
    every code with `S₀ * κ^n ≤ M` (`8 exp M₀ ≤ S₀`) has `avgErr W C ≥ (1 / (12 n)) exp(-n (B + 7 δ))`. -/
private theorem dm_fixed_n_lower_bound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {δ : ℝ} (cfg : DMBlockCfg W δ)
    {h₀ : ℕ}
    (hconv : ∀ h ≥ h₀, ∀ (M : ℕ) (C : FeedbackCode X Y h M) (w : Simplex (Fin M)),
      (∀ m : Fin M, w m ≤ Real.exp (-(h : ℝ) * (R0 W + cfg.S.γ / 2))) →
      Real.exp (-(h : ℝ) * (spherePackingReal W (R0 W + cfg.S.γ / 2) + δ)) ≤
        ∑ m : Fin M, w m * condErr W C m)
    (hcheb : 6 * cfg.S.σ2 ≤ δ ^ 2 * (cfg.n : ℝ))
    (h6n_half : 6 * (cfg.n : ℝ) ≤ Real.exp (cfg.S.γ * (cfg.n : ℝ) / 2))
    (hsmall_h : 2 * ((Fintype.card Y : ℝ) ^ h₀) * (6 * (cfg.n : ℝ)) ≤ Real.exp (cfg.S.γ * (cfg.n : ℝ)))
    {S₀ M : ℕ} (hS₀_ge1 : 1 ≤ S₀) (hS₀_exp : 8 * Real.exp cfg.S.M₀ ≤ (S₀ : ℝ))
    (hM_ge : (S₀ : ℝ) * (kappa W) ^ cfg.n ≤ (M : ℝ))
    (C : FeedbackCode X Y cfg.n M) :
    (1 / (12 * (cfg.n : ℝ))) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ)) ≤ avgErr W C := by
  have hn_posR : (0 : ℝ) < (cfg.n : ℝ) := cfg.n_posR
  have hS₀_posR : (0 : ℝ) < (S₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκn_pos : 0 < (kappa W) ^ cfg.n := pow_pos (kappa_pos W) cfg.n
  have hM_posR : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (mul_pos hS₀_posR hκn_pos) hM_ge
  let pol : Fin M → (s : Fin cfg.n) → (Fin s.1 → Y) → X := fun m s pref => C.enc.encode s m pref
  let V : Fin M → (Fin cfg.n → Y) → ℝ := fun m y => causalProb (cfg.dmStepProb (pol m)) y
  let Good : Fin M → (Fin cfg.n → Y) → Prop := fun m y =>
    |∑ s : Fin cfg.n, cfg.dmMartDiff (pol m) s (trajPref y s) (y s)| < δ * (cfg.n : ℝ)
  let Untrig : Fin M → (Fin cfg.n → Y) → Prop := fun m y =>
    Good m y ∧ (cfg.dmStateAt (pol m) y cfg.n).triggered = false
  let Trig : Fin M → (Fin cfg.n → Y) → Prop := fun m y =>
    Good m y ∧ (cfg.dmStateAt (pol m) y cfg.n).triggered = true
  have hV_nn : ∀ m y, 0 ≤ V m y := fun m y =>
    causalProb_nonneg (cfg.dmStepProb_nonneg (pol m)) y
  have hgood_ge : ∀ m : Fin M,
      (5 / 6 : ℝ) ≤ ∑ y : Fin cfg.n → Y, if Good m y then V m y else 0 := by
    intro m
    have hbad : (∑ y : Fin cfg.n → Y, if ¬ Good m y then V m y else 0) ≤ 1 / 6 := by
      have hrew : (∑ y : Fin cfg.n → Y, if ¬ Good m y then V m y else 0) =
          ∑ y : Fin cfg.n → Y,
            if δ * (cfg.n : ℝ) ≤ |∑ s : Fin cfg.n, cfg.dmMartDiff (pol m) s (trajPref y s) (y s)|
            then V m y else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [Good]; simp [not_lt]
      rw [hrew]
      have hcb := causal_chebyshev_cond_var
        (cfg.dmStepProb (pol m)) (cfg.dmStepProb_nonneg (pol m)) (cfg.dmStepProb_sum_one (pol m))
        (cfg.dmMartDiff (pol m)) (cfg.dmMartDiff_mean_zero (pol m))
        cfg.T_pos (cfg.dmMartDiff_sq_le (pol m))
      have hle : (cfg.n : ℝ) * cfg.S.σ2 / (δ * (cfg.n : ℝ)) ^ 2 ≤ 1 / 6 := by
        have hden : 0 < (δ * (cfg.n : ℝ)) ^ 2 := sq_pos_of_pos cfg.T_pos
        rw [div_le_iff₀ hden]
        have hsq : (δ * (cfg.n : ℝ)) ^ 2 = (δ ^ 2 * (cfg.n : ℝ)) * (cfg.n : ℝ) := by ring
        rw [hsq]
        nlinarith [cfg.n_posR]
      exact hcb.trans hle
    have htot : (∑ y : Fin cfg.n → Y, if Good m y then V m y else 0) +
        (∑ y : Fin cfg.n → Y, if ¬ Good m y then V m y else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ y, (if Good m y then V m y else 0) + (if ¬ Good m y then V m y else 0) = V m y := by
        intro y; split_ifs <;> ring
      simp_rw [hpt]
      exact causalProb_sum_one cfg.n (cfg.dmStepProb (pol m)) (cfg.dmStepProb_sum_one (pol m))
    linarith
  let massUntrig : ℝ := (1 / (M : ℝ)) * ∑ m : Fin M, ∑ y : Fin cfg.n → Y, if Untrig m y then V m y else 0
  let massTrig : ℝ := (1 / (M : ℝ)) * ∑ m : Fin M, ∑ y : Fin cfg.n → Y, if Trig m y then V m y else 0
  have hsum_masses : (5 / 6 : ℝ) ≤ massUntrig + massTrig := by
    have hpart : ∀ m : Fin M,
        (∑ y : Fin cfg.n → Y, if Good m y then V m y else 0) =
        (∑ y : Fin cfg.n → Y, if Untrig m y then V m y else 0) +
        (∑ y : Fin cfg.n → Y, if Trig m y then V m y else 0) := by
      intro m
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [Untrig, Trig]
      cases htr : (cfg.dmStateAt (pol m) y cfg.n).triggered <;> by_cases hg : Good m y <;> simp [hg]
    have hsum_all : (5 / 6 : ℝ) * (M : ℝ) ≤
        (∑ m : Fin M, ∑ y : Fin cfg.n → Y, if Untrig m y then V m y else 0) +
        (∑ m : Fin M, ∑ y : Fin cfg.n → Y, if Trig m y then V m y else 0) := by
      rw [← Finset.sum_add_distrib]
      calc (5 / 6 : ℝ) * (M : ℝ)
          = ∑ _m : Fin M, (5 / 6 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ m : Fin M, ∑ y : Fin cfg.n → Y, if Good m y then V m y else 0 :=
            Finset.sum_le_sum fun m _ => hgood_ge m
        _ = ∑ m : Fin M, ((∑ y : Fin cfg.n → Y, if Untrig m y then V m y else 0) +
              (∑ y : Fin cfg.n → Y, if Trig m y then V m y else 0)) :=
            Finset.sum_congr rfl fun m _ => hpart m
    dsimp only [massUntrig, massTrig]
    rw [← mul_add, one_div_mul_eq_div, le_div_iff₀ hM_posR]
    exact hsum_all
  have hcases : (1 / 2 : ℝ) ≤ massUntrig ∨ (1 / 3 : ℝ) ≤ massTrig := by
    by_contra hnot
    push Not at hnot
    linarith
  rcases hcases with hU_big | hT_big
  · -- Branch 1: Untriggered mass `≥ 1/2` (`DM` §5.1)!
    let massCorr : ℝ := (1 / (M : ℝ)) *
      ∑ m : Fin M, ∑ y : Fin cfg.n → Y, if Untrig m y ∧ C.dec y = m then V m y else 0
    let massErr : ℝ := (1 / (M : ℝ)) *
      ∑ m : Fin M, ∑ y : Fin cfg.n → Y, if Untrig m y ∧ C.dec y ≠ m then V m y else 0
    have hU_split : massUntrig = massCorr + massErr := by
      dsimp only [massUntrig, massCorr, massErr]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hu : Untrig m y <;> by_cases hd : C.dec y = m <;> simp [hu, hd]
    have hCorr_le : massCorr ≤ 1 / 8 := by
      have hsum_corr : (∑ m : Fin M, ∑ y : Fin cfg.n → Y,
            if Untrig m y ∧ C.dec y = m then V m y else 0) ≤
          (kappa W) ^ cfg.n * Real.exp cfg.S.M₀ := by
        rw [Finset.sum_comm]
        have hinner : ∀ y : Fin cfg.n → Y,
            (∑ m : Fin M, if Untrig m y ∧ C.dec y = m then V m y else 0) ≤
              cfg.refPrefixProb cfg.n le_rfl y * (kappa W) ^ cfg.n * Real.exp cfg.S.M₀ := by
          intro y
          rw [Finset.sum_eq_single (C.dec y)]
          · split_ifs with h
            · exact cfg.dm_untrig_prior_bound (pol (C.dec y)) y h.1.2
            · exact mul_nonneg (mul_nonneg (cfg.refPrefixProb_nonneg cfg.n le_rfl y) hκn_pos.le)
                (Real.exp_pos _).le
          · intro m _ hne; simp [Ne.symm hne]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        calc (∑ y : Fin cfg.n → Y, ∑ m : Fin M, if Untrig m y ∧ C.dec y = m then V m y else 0)
            ≤ ∑ y : Fin cfg.n → Y, cfg.refPrefixProb cfg.n le_rfl y *
                (kappa W) ^ cfg.n * Real.exp cfg.S.M₀ :=
              Finset.sum_le_sum fun y _ => hinner y
          _ = (∑ y : Fin cfg.n → Y, cfg.refPrefixProb cfg.n le_rfl y) *
                ((kappa W) ^ cfg.n * Real.exp cfg.S.M₀) := by
              simp_rw [mul_assoc, ← Finset.sum_mul]
          _ = (kappa W) ^ cfg.n * Real.exp cfg.S.M₀ := by
              rw [cfg.refPrefixProb_sum_one cfg.n le_rfl, one_mul]
      have hex := RateChecks.Boundary.excess_prior hS₀_posR hS₀_exp
      dsimp only [massCorr]
      rw [one_div_mul_eq_div]
      calc (∑ m : Fin M, ∑ y : Fin cfg.n → Y, if Untrig m y ∧ C.dec y = m then V m y else 0) / (M : ℝ)
          ≤ ((kappa W) ^ cfg.n * Real.exp cfg.S.M₀) / (M : ℝ) :=
            div_le_div_of_nonneg_right hsum_corr hM_posR.le
        _ ≤ ((kappa W) ^ cfg.n * Real.exp cfg.S.M₀) / ((S₀ : ℝ) * (kappa W) ^ cfg.n) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hS₀_posR hκn_pos) hM_ge
        _ = Real.exp cfg.S.M₀ / (S₀ : ℝ) := by field_simp [hS₀_posR.ne', hκn_pos.ne']
        _ ≤ 1 / 8 := hex
    have hErr_ge : (3 / 8 : ℝ) ≤ massErr := by
      have hcc := RateChecks.Boundary.correct_charge hU_big hCorr_le
      linarith
    have herr_lb : massErr * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 6 * δ)) ≤ avgErr W C := by
      unfold avgErr
      dsimp only [massErr]
      rw [one_div_mul_eq_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hM_posR.le
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Finset.sum_mul]
      unfold condErr
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases h : Untrig m y ∧ C.dec y ≠ m
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false h.2)]
        have hinv := cfg.dmStateAt_inv (pol m) y cfg.n le_rfl
        have hstop : (cfg.dmStateAt (pol m) y cfg.n).stopTime = cfg.n :=
          hinv.stop_eq_of_untrig h.1.2
        have hmart : ∑ s : Fin (cfg.dmStateAt (pol m) y cfg.n).stopTime,
            cfg.dmMartDiff (pol m) ⟨s.1, lt_of_lt_of_le s.2 (hinv.stop_le.trans le_rfl)⟩
              (trajPref y ⟨s.1, lt_of_lt_of_le s.2 (hinv.stop_le.trans le_rfl)⟩)
              (y ⟨s.1, lt_of_lt_of_le s.2 (hinv.stop_le.trans le_rfl)⟩) ≤ δ * (cfg.n : ℝ) := by
          have hrew : ∀ (k : ℕ) (hk_eq : k = cfg.n) (hk : k ≤ cfg.n),
              (∑ s : Fin k, cfg.dmMartDiff (pol m) ⟨s.1, lt_of_lt_of_le s.2 hk⟩
                (trajPref y ⟨s.1, lt_of_lt_of_le s.2 hk⟩) (y ⟨s.1, lt_of_lt_of_le s.2 hk⟩)) =
              ∑ s : Fin cfg.n, cfg.dmMartDiff (pol m) s (trajPref y s) (y s) := by
            intro k hk_eq hk; cases hk_eq; rfl
          rw [hrew _ hstop (hinv.stop_le.trans le_rfl)]
          exact (abs_lt.mp h.1.1).2.le
        have hloss := cfg.dm_prefix_loss_bound C.enc m y le_rfl hmart
        dsimp only at hloss
        have hrew2 : ∀ (k : ℕ) (hk_eq : k = cfg.n) (hk : k ≤ cfg.n),
            cfg.dmPrefixProb (pol m) k hk (DMBlockCfg.splitPrefix k hk y) = V m y ∧
            prefixProb W C.enc m k hk (DMBlockCfg.splitPrefix k hk y) = pathProb W C.enc m y := by
          intro k hk_eq hk; cases hk_eq; exact ⟨rfl, rfl⟩
        have ⟨h1, h2⟩ := hrew2 _ hstop (hinv.stop_le.trans le_rfl)
        rw [h1, h2, hstop] at hloss
        have hexp_eq : -(cfg.n : ℝ) * (cfg.S.B + 6 * δ) = -(cfg.n : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ) := by ring
        rw [hexp_eq]
        exact hloss
      · simp only [h, ↓reduceIte, zero_mul]
        split_ifs
        · exact le_rfl
        · exact pathProb_nonneg W C.enc m y
    have hcoeff : (1 / (12 * (cfg.n : ℝ))) ≤ (3 / 8 : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (cfg.n : ℝ) := by exact_mod_cast cfg.hn_pos
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hexp_mon : Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ)) ≤
        Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 6 * δ)) := by
      apply Real.exp_le_exp.mpr
      have := cfg.S.hδ_pos
      nlinarith
    calc (1 / (12 * (cfg.n : ℝ))) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ))
        ≤ (3 / 8 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 6 * δ)) :=
          mul_le_mul hcoeff hexp_mon (Real.exp_pos _).le (by norm_num)
      _ ≤ massErr * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 6 * δ)) :=
          mul_le_mul_of_nonneg_right hErr_ge (Real.exp_pos _).le
      _ ≤ avgErr W C := herr_lb
  · -- Branch 2: Triggered mass `≥ 1/3` (`DM` §5.2)!
    let q : (j : Fin cfg.n) → (Fin (j.1 + 1) → Y) → ℝ := fun j yPref =>
      (1 / (M : ℝ)) * ∑ m : Fin M,
        if cfg.dmPrefGood (pol m) j yPref then cfg.dmPrefixProb (pol m) (j.1 + 1) j.2 yPref else 0
    have hq_nn : ∀ j yPref, 0 ≤ q j yPref := fun j yPref =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => by
        split_ifs
        · exact cfg.dmPrefixProb_nonneg _ _ _ _
        · exact le_rfl)
    have hT_eq : massTrig = ∑ j : Fin cfg.n, ∑ yPref : Fin (j.1 + 1) → Y, q j yPref := by
      dsimp only [massTrig, Trig, Good, V, q]
      simp_rw [cfg.sum_causalProb_trig_total]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
    let Small : (j : Fin cfg.n) → (Fin (j.1 + 1) → Y) → Prop := fun j yPref =>
      q j yPref = 0 ∨ q j yPref < cfg.refPrefixProb (j.1 + 1) j.2 yPref / (6 * (cfg.n : ℝ))
    have hSmall_le : (∑ j : Fin cfg.n, ∑ yPref : Fin (j.1 + 1) → Y,
        if Small j yPref then q j yPref else 0) ≤ 1 / 6 := by
      have hper_j : ∀ j : Fin cfg.n,
          (∑ yPref : Fin (j.1 + 1) → Y, if Small j yPref then q j yPref else 0) ≤
            1 / (6 * (cfg.n : ℝ)) := by
        intro j
        calc (∑ yPref : Fin (j.1 + 1) → Y, if Small j yPref then q j yPref else 0)
            ≤ ∑ yPref : Fin (j.1 + 1) → Y,
                cfg.refPrefixProb (j.1 + 1) j.2 yPref / (6 * (cfg.n : ℝ)) := by
              refine Finset.sum_le_sum fun yPref _ => ?_
              split_ifs with hsm
              · rcases hsm with h0 | hlt
                · rw [h0]; exact div_nonneg (cfg.refPrefixProb_nonneg _ _ _) (by positivity)
                · exact hlt.le
              · exact div_nonneg (cfg.refPrefixProb_nonneg _ _ _) (by positivity)
          _ = (∑ yPref : Fin (j.1 + 1) → Y, cfg.refPrefixProb (j.1 + 1) j.2 yPref) /
                (6 * (cfg.n : ℝ)) := (Finset.sum_div _ _ _).symm
          _ = 1 / (6 * (cfg.n : ℝ)) := by rw [cfg.refPrefixProb_sum_one (j.1 + 1) j.2]
      calc (∑ j : Fin cfg.n, ∑ yPref : Fin (j.1 + 1) → Y, if Small j yPref then q j yPref else 0)
          ≤ ∑ _j : Fin cfg.n, (1 / (6 * (cfg.n : ℝ))) := Finset.sum_le_sum fun j _ => hper_j j
        _ = (cfg.n : ℝ) * (1 / (6 * (cfg.n : ℝ))) := by simp
        _ = 1 / 6 := by field_simp [hn_posR.ne']
    have hRet_ge : (1 / 6 : ℝ) ≤
        ∑ j : Fin cfg.n, ∑ yPref : Fin (j.1 + 1) → Y, if ¬ Small j yPref then q j yPref else 0 := by
      have htot : (∑ j : Fin cfg.n, ∑ yPref : Fin (j.1 + 1) → Y, if Small j yPref then q j yPref else 0) +
          (∑ j : Fin cfg.n, ∑ yPref : Fin (j.1 + 1) → Y, if ¬ Small j yPref then q j yPref else 0) =
          massTrig := by
        rw [hT_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun yPref _ => by split_ifs <;> ring
      linarith
    have hper_ret : ∀ (j : Fin cfg.n) (yPref : Fin (j.1 + 1) → Y),
        (if ¬ Small j yPref then q j yPref else 0) *
            ((1 / 2 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ))) ≤
          (1 / (M : ℝ)) * ∑ m : Fin M,
            prefixProb W C.enc m (j.1 + 1) j.2 yPref *
              condErr W (residualCode C (j.1 + 1) j.2 yPref) m := by
      intro j yPref
      by_cases hret : ¬ Small j yPref
      · simp only [hret]
        have hq_pos : 0 < q j yPref := by
          have hne0 : q j yPref ≠ 0 := fun h0 => hret (Or.inl h0)
          exact lt_of_le_of_ne (hq_nn j yPref) (Ne.symm hne0)
        have hQ_le : cfg.refPrefixProb (j.1 + 1) j.2 yPref ≤ 6 * (cfg.n : ℝ) * q j yPref := by
          have hnotlt : ¬ (q j yPref < cfg.refPrefixProb (j.1 + 1) j.2 yPref / (6 * (cfg.n : ℝ))) :=
            fun hlt => hret (Or.inr hlt)
          have hge := le_of_not_gt hnotlt
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * (cfg.n : ℝ))).mp hge
          linarith
        let h : ℕ := cfg.n - (j.1 + 1)
        have hhn : h ≤ cfg.n := Nat.sub_le _ _
        have hκ_split : (kappa W) ^ (j.1 + 1) * (kappa W) ^ h = (kappa W) ^ cfg.n := by
          rw [← pow_add]; congr 1; dsimp only [h]; omega
        have hκn_le_M : (kappa W) ^ cfg.n ≤ (M : ℝ) := by
          have h1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀_ge1
          nlinarith [hκn_pos]
        let w : Simplex (Fin M) :=
          { val := fun m =>
              ((1 / (M : ℝ)) *
                (if cfg.dmPrefGood (pol m) j yPref then cfg.dmPrefixProb (pol m) (j.1 + 1) j.2 yPref else 0)) /
                q j yPref
            nonneg := fun m => div_nonneg (mul_nonneg (by positivity) (by
              split_ifs
              · exact cfg.dmPrefixProb_nonneg _ _ _ _
              · exact le_rfl)) hq_pos.le
            sum_eq_one := by
              rw [← Finset.sum_div, ← Finset.mul_sum]
              exact div_self hq_pos.ne' }
        have hw_ub : ∀ m : Fin M,
            w m ≤ 6 * (cfg.n : ℝ) * Real.exp (-cfg.S.γ * (cfg.n : ℝ)) / (kappa W) ^ h := by
          intro m
          let pm : ℝ := (1 / (M : ℝ)) *
            (if cfg.dmPrefGood (pol m) j yPref then cfg.dmPrefixProb (pol m) (j.1 + 1) j.2 yPref else 0)
          have hpm_le : pm * (kappa W) ^ h ≤
              cfg.refPrefixProb (j.1 + 1) j.2 yPref * Real.exp (-cfg.S.γ * (cfg.n : ℝ)) := by
            dsimp only [pm]
            split_ifs with hgood
            · have hprior := cfg.dm_trig_prior_bound (pol m) j yPref hgood.1 hgood.2.1
              have hmul : cfg.dmPrefixProb (pol m) (j.1 + 1) j.2 yPref * (kappa W) ^ h ≤
                  cfg.refPrefixProb (j.1 + 1) j.2 yPref * (kappa W) ^ cfg.n *
                    Real.exp (-cfg.S.γ * (cfg.n : ℝ)) := by
                have h1 := mul_le_mul_of_nonneg_right hprior (pow_nonneg (kappa_pos W).le h)
                have hEq : cfg.refPrefixProb (j.1 + 1) j.2 yPref * (kappa W) ^ (j.1 + 1) *
                      Real.exp (-cfg.S.γ * (cfg.n : ℝ)) * (kappa W) ^ h =
                    cfg.refPrefixProb (j.1 + 1) j.2 yPref *
                      ((kappa W) ^ (j.1 + 1) * (kappa W) ^ h) * Real.exp (-cfg.S.γ * (cfg.n : ℝ)) := by ring
                rw [hEq, hκ_split] at h1; exact h1
              calc (1 / (M : ℝ)) * cfg.dmPrefixProb (pol m) (j.1 + 1) j.2 yPref * (kappa W) ^ h
                  = (cfg.dmPrefixProb (pol m) (j.1 + 1) j.2 yPref * (kappa W) ^ h) / (M : ℝ) := by ring
                _ ≤ (cfg.refPrefixProb (j.1 + 1) j.2 yPref * (kappa W) ^ cfg.n *
                      Real.exp (-cfg.S.γ * (cfg.n : ℝ))) / (M : ℝ) :=
                    div_le_div_of_nonneg_right hmul hM_posR.le
                _ ≤ (cfg.refPrefixProb (j.1 + 1) j.2 yPref * (kappa W) ^ cfg.n *
                      Real.exp (-cfg.S.γ * (cfg.n : ℝ))) / (kappa W) ^ cfg.n :=
                    div_le_div_of_nonneg_left
                      (mul_nonneg (mul_nonneg (cfg.refPrefixProb_nonneg _ _ _) hκn_pos.le) (Real.exp_pos _).le)
                      hκn_pos hκn_le_M
                _ = cfg.refPrefixProb (j.1 + 1) j.2 yPref * Real.exp (-cfg.S.γ * (cfg.n : ℝ)) := by
                    field_simp [hκn_pos.ne']
            · rw [mul_zero, zero_mul]
              exact mul_nonneg (cfg.refPrefixProb_nonneg _ _ _) (Real.exp_pos _).le
          have hpm_le' : pm * (kappa W) ^ h ≤
              cfg.refPrefixProb (j.1 + 1) j.2 yPref * Real.exp (-(cfg.S.γ * (cfg.n : ℝ))) := by
            simpa [neg_mul] using hpm_le
          have hret_a := RateChecks.Boundary.retained_atoms hpm_le' hQ_le hq_pos
          have hκh_pos : 0 < (kappa W) ^ h := pow_pos (kappa_pos W) h
          rw [le_div_iff₀ hκh_pos]
          have hEq : w m * (kappa W) ^ h = pm * (kappa W) ^ h / q j yPref := by
            dsimp only [w, pm]; ring
          rw [hEq]
          simpa [neg_mul] using hret_a
        have hres := weighted_residual_err_lb W cfg.S.γ_pos cfg.S.hδ_pos hconv h6n_half hsmall_h
          hhn (residualCode C (j.1 + 1) j.2 yPref) w hw_ub
        have hres_mul : q j yPref * ((1 / 2 : ℝ) * Real.exp (-(h : ℝ) * (cfg.S.B + δ))) ≤
            (1 / (M : ℝ)) * ∑ m : Fin M,
              (if cfg.dmPrefGood (pol m) j yPref then cfg.dmPrefixProb (pol m) (j.1 + 1) j.2 yPref else 0) *
                condErr W (residualCode C (j.1 + 1) j.2 yPref) m := by
          have h1 := mul_le_mul_of_nonneg_left hres hq_pos.le
          have hrhs_eq : q j yPref * (∑ m : Fin M, w m * condErr W (residualCode C (j.1 + 1) j.2 yPref) m) =
              (1 / (M : ℝ)) * ∑ m : Fin M,
                (if cfg.dmPrefGood (pol m) j yPref then cfg.dmPrefixProb (pol m) (j.1 + 1) j.2 yPref else 0) *
                  condErr W (residualCode C (j.1 + 1) j.2 yPref) m := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp only [w]
            field_simp [hq_pos.ne']
          rwa [hrhs_eq] at h1
        have hmul_loss := mul_le_mul_of_nonneg_right hres_mul
          (Real.exp_pos (-((j.1 + 1 : ℕ) : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ))).le
        have hlhs_le : q j yPref * ((1 / 2 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ))) ≤
            q j yPref * ((1 / 2 : ℝ) * Real.exp (-(h : ℝ) * (cfg.S.B + δ))) *
              Real.exp (-((j.1 + 1 : ℕ) : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ)) := by
          have hEq : q j yPref * ((1 / 2 : ℝ) * Real.exp (-(h : ℝ) * (cfg.S.B + δ))) *
                Real.exp (-((j.1 + 1 : ℕ) : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ)) =
              q j yPref * ((1 / 2 : ℝ) *
                Real.exp (-(h : ℝ) * (cfg.S.B + δ) +
                  (-((j.1 + 1 : ℕ) : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ)))) := by
            rw [Real.exp_add]; ring
          rw [hEq]
          apply mul_le_mul_of_nonneg_left _ hq_pos.le
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          have hsum_nat : (h : ℝ) + ((j.1 + 1 : ℕ) : ℝ) = (cfg.n : ℝ) := by
            exact_mod_cast (show h + (j.1 + 1) = cfg.n by dsimp only [h]; omega)
          have hhR : (h : ℝ) ≤ (cfg.n : ℝ) := by exact_mod_cast hhn
          have hδ0 := cfg.S.hδ_pos
          have hdiff : (-(h : ℝ) * (cfg.S.B + δ) + (-((j.1 + 1 : ℕ) : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ))) -
              (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ)) = ((cfg.n : ℝ) - (h : ℝ)) * δ := by
            rw [← hsum_nat]; ring
          have hnn : 0 ≤ ((cfg.n : ℝ) - (h : ℝ)) * δ := mul_nonneg (by linarith) hδ0.le
          linarith
        have hrhs_le :
            ((1 / (M : ℝ)) * ∑ m : Fin M,
              (if cfg.dmPrefGood (pol m) j yPref then cfg.dmPrefixProb (pol m) (j.1 + 1) j.2 yPref else 0) *
                condErr W (residualCode C (j.1 + 1) j.2 yPref) m) *
              Real.exp (-((j.1 + 1 : ℕ) : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ)) ≤
            (1 / (M : ℝ)) * ∑ m : Fin M,
              prefixProb W C.enc m (j.1 + 1) j.2 yPref *
                condErr W (residualCode C (j.1 + 1) j.2 yPref) m := by
          rw [mul_assoc, Finset.sum_mul]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun m _ => ?_
          split_ifs with hgood
          · have hloss := cfg.dm_prefix_loss_of_prefGood C.enc m j yPref hgood
            have hrearr : cfg.dmPrefixProb (pol m) (j.1 + 1) j.2 yPref *
                  condErr W (residualCode C (j.1 + 1) j.2 yPref) m *
                  Real.exp (-((j.1 + 1 : ℕ) : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ)) =
                (cfg.dmPrefixProb (pol m) (j.1 + 1) j.2 yPref *
                  Real.exp (-((j.1 + 1 : ℕ) : ℝ) * cfg.S.B - 6 * δ * (cfg.n : ℝ))) *
                  condErr W (residualCode C (j.1 + 1) j.2 yPref) m := by ring
            rw [hrearr]
            exact mul_le_mul_of_nonneg_right hloss (condErr_nonneg W _ m)
          · rw [zero_mul, zero_mul]
            exact mul_nonneg (prefixProb_nonneg W C.enc m _ _ _) (condErr_nonneg W _ m)
        exact hlhs_le.trans (hmul_loss.trans hrhs_le)
      · simp only [hret, ↓reduceIte, zero_mul]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
          mul_nonneg (prefixProb_nonneg W C.enc m _ _ _) (condErr_nonneg W _ m))
    have hsum_j : ∀ j : Fin cfg.n,
        (∑ yPref : Fin (j.1 + 1) → Y, if ¬ Small j yPref then q j yPref else 0) *
            ((1 / 2 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ))) ≤
          avgErr W C := by
      intro j
      calc (∑ yPref : Fin (j.1 + 1) → Y, if ¬ Small j yPref then q j yPref else 0) *
              ((1 / 2 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ)))
          = ∑ yPref : Fin (j.1 + 1) → Y,
              (if ¬ Small j yPref then q j yPref else 0) *
                ((1 / 2 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ))) := Finset.sum_mul _ _ _
        _ ≤ ∑ yPref : Fin (j.1 + 1) → Y,
              (1 / (M : ℝ)) * ∑ m : Fin M,
                prefixProb W C.enc m (j.1 + 1) j.2 yPref *
                  condErr W (residualCode C (j.1 + 1) j.2 yPref) m :=
            Finset.sum_le_sum fun yPref _ => hper_ret j yPref
        _ = (1 / (M : ℝ)) * ∑ m : Fin M,
              ∑ yPref : Fin (j.1 + 1) → Y,
                prefixProb W C.enc m (j.1 + 1) j.2 yPref *
                  condErr W (residualCode C (j.1 + 1) j.2 yPref) m := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = avgErr W C := by
            simp_rw [← condErr_eq_sum_prefix_residual W C (j.1 + 1) j.2]
            unfold avgErr; ring
    have hsum_all :
        (1 / 6 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ))) ≤
          (cfg.n : ℝ) * avgErr W C := by
      calc (1 / 6 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ)))
          ≤ (∑ j : Fin cfg.n, ∑ yPref : Fin (j.1 + 1) → Y, if ¬ Small j yPref then q j yPref else 0) *
              ((1 / 2 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ))) :=
            mul_le_mul_of_nonneg_right hRet_ge (by positivity)
        _ = ∑ j : Fin cfg.n,
              (∑ yPref : Fin (j.1 + 1) → Y, if ¬ Small j yPref then q j yPref else 0) *
                ((1 / 2 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ))) := Finset.sum_mul _ _ _
        _ ≤ ∑ _j : Fin cfg.n, avgErr W C := Finset.sum_le_sum fun j _ => hsum_j j
        _ = (cfg.n : ℝ) * avgErr W C := by simp
    have hdiv := (div_le_iff₀ hn_posR).mpr (by linarith :
      ((1 / 12 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ))) ≤ avgErr W C * (cfg.n : ℝ))
    have hEq : (1 / (12 * (cfg.n : ℝ))) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ)) =
        ((1 / 12 : ℝ) * Real.exp (-(cfg.n : ℝ) * (cfg.S.B + 7 * δ))) / (cfg.n : ℝ) := by
      field_simp [hn_posR.ne']
    rw [hEq]
    exact hdiv

end

/-- **Constant-Multiple Critical Remainder Converse (`DM`)**:
    For every finite DMC `W` and every `ε > 0`, there exist `S₀ ≥ 1` and `N₀` such that for all
    `j ≥ N₀` and all `M` with `S₀ * (kappa W) ^ j ≤ M`,
    `Real.exp (-j * (spherePackingReal W (R0 W) + ε)) ≤ optAvgErr W j M`. -/
theorem DM_converse {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S₀ : ℕ) (N₀ : ℕ), 1 ≤ S₀ ∧ ∀ j ≥ N₀, ∀ M : ℕ,
      (S₀ : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + ε)) ≤ optAvgErr W j M := by
  let δ : ℝ := min (ε / 8) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have h8δ_le : 8 * δ ≤ ε := by
    have : δ ≤ ε / 8 := min_le_left _ _
    linarith
  obtain ⟨S⟩ := exists_dmSetup W hδ_pos hδ_half
  obtain ⟨h₀, hconv⟩ := TrackC.converse_R_weighted_finite W (R := R0 W + S.γ / 2) (ε := δ)
    (by linarith [S.γ_pos]) hδ_pos
  let S₀ : ℕ := max 1 (Nat.ceil (8 * Real.exp S.M₀))
  have hS₀_ge1 : 1 ≤ S₀ := le_max_left _ _
  have hS₀_exp : 8 * Real.exp S.M₀ ≤ (S₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  -- Explicit threshold `N₀` covering all polynomial and exponential requirements in `j`.
  let N_real : ℝ :=
    1 + S.M₀ / (S.a₀ * δ) +
    ((2 * S.C₀ / S.θ) ^ 2 * S.a₀) / (S.M₀ * δ) +
    S.C₀ / δ +
    (6 * S.M₀) / (S.a₀ * δ) +
    (6 * S.σ2) / δ ^ 2 +
    (2 * 6) / (S.γ / 2) ^ 2 +
    (2 * (12 * (Fintype.card Y : ℝ) ^ h₀)) / S.γ ^ 2 +
    (2 * 12) / δ ^ 2
  let N₀ : ℕ := max 1 (Nat.ceil N_real)
  refine ⟨S₀, N₀, hS₀_ge1, fun j hj M hM_ge => ?_⟩
  have hj_pos : 0 < j := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hj
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
  have hj_ge_Nreal : N_real ≤ (j : ℝ) :=
    (Nat.le_ceil N_real).trans ((Nat.cast_le.mpr (le_max_right 1 (Nat.ceil N_real))).trans
      (Nat.cast_le.mpr hj))
  have hpos_terms :
      0 ≤ S.M₀ / (S.a₀ * δ) ∧
      0 ≤ ((2 * S.C₀ / S.θ) ^ 2 * S.a₀) / (S.M₀ * δ) ∧
      0 ≤ S.C₀ / δ ∧
      0 ≤ (6 * S.M₀) / (S.a₀ * δ) ∧
      0 ≤ (6 * S.σ2) / δ ^ 2 ∧
      0 ≤ (2 * 6 : ℝ) / (S.γ / 2) ^ 2 ∧
      0 ≤ (2 * (12 * (Fintype.card Y : ℝ) ^ h₀)) / S.γ ^ 2 ∧
      0 ≤ (2 * 12 : ℝ) / δ ^ 2 := by
    have := S.M₀_pos; have := S.ha₀_pos; have := S.C₀_pos; have := S.hθ_pos
    have := S.γ_pos; unfold DMSetup.σ2
    refine ⟨by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity, by positivity, by positivity⟩
  have hgStar_le_T : Real.sqrt (S.M₀ * (δ * (j : ℝ)) / S.a₀) ≤ δ * (j : ℝ) := by
    have h1 : S.M₀ / (S.a₀ * δ) ≤ (j : ℝ) := by dsimp only [N_real] at hj_ge_Nreal; linarith
    have h2 : S.M₀ ≤ S.a₀ * δ * (j : ℝ) := by
      have := (div_le_iff₀ (mul_pos S.ha₀_pos hδ_pos)).mp h1; linarith
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg hδ_pos.le hjR.le, ?_⟩
    rw [div_le_iff₀ S.ha₀_pos]
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos hδ_pos hjR).le
    nlinarith
  have h2C0_le_gStar : 2 * S.C₀ / S.θ ≤ Real.sqrt (S.M₀ * (δ * (j : ℝ)) / S.a₀) := by
    have h1 : ((2 * S.C₀ / S.θ) ^ 2 * S.a₀) / (S.M₀ * δ) ≤ (j : ℝ) := by
      dsimp only [N_real] at hj_ge_Nreal; linarith
    have h2 : (2 * S.C₀ / S.θ) ^ 2 * S.a₀ ≤ S.M₀ * (δ * (j : ℝ)) := by
      have := (div_le_iff₀ (mul_pos S.M₀_pos hδ_pos)).mp h1; linarith
    rw [Real.le_sqrt (div_nonneg (by linarith [S.C₀_pos]) S.hθ_pos.le)
      (div_nonneg (mul_pos S.M₀_pos (mul_pos hδ_pos hjR)).le S.ha₀_pos.le)]
    exact (le_div_iff₀ S.ha₀_pos).mpr h2
  have hC0_le_T : S.C₀ ≤ δ * (j : ℝ) := by
    have h1 : S.C₀ / δ ≤ (j : ℝ) := by dsimp only [N_real] at hj_ge_Nreal; linarith
    exact (div_le_iff₀ hδ_pos).mp h1 |>.trans_eq (mul_comm _ _)
  have h6M0_le : 6 * S.M₀ ≤ S.a₀ * (δ * (j : ℝ)) := by
    have h1 : (6 * S.M₀) / (S.a₀ * δ) ≤ (j : ℝ) := by dsimp only [N_real] at hj_ge_Nreal; linarith
    have := (div_le_iff₀ (mul_pos S.ha₀_pos hδ_pos)).mp h1
    linarith
  have hcheb : 6 * S.σ2 ≤ δ ^ 2 * (j : ℝ) := by
    have h1 : (6 * S.σ2) / δ ^ 2 ≤ (j : ℝ) := by dsimp only [N_real] at hj_ge_Nreal; linarith
    have := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp h1
    linarith
  have h6n_half : 6 * (j : ℝ) ≤ Real.exp (S.γ * (j : ℝ) / 2) := by
    have h1 : (2 * 6 : ℝ) / (S.γ / 2) ^ 2 ≤ (j : ℝ) := by dsimp only [N_real] at hj_ge_Nreal; linarith
    have hlin := linear_le_exp_of_ge (A := 6) (c := S.γ / 2) (x := (j : ℝ))
      (by linarith [S.γ_pos]) hjR.le h1
    have hrew : S.γ / 2 * (j : ℝ) = S.γ * (j : ℝ) / 2 := by ring
    rwa [hrew] at hlin
  have hsmall_h : 2 * ((Fintype.card Y : ℝ) ^ h₀) * (6 * (j : ℝ)) ≤ Real.exp (S.γ * (j : ℝ)) := by
    have h1 : (2 * (12 * (Fintype.card Y : ℝ) ^ h₀)) / S.γ ^ 2 ≤ (j : ℝ) := by
      dsimp only [N_real] at hj_ge_Nreal; linarith
    have hlin := linear_le_exp_of_ge (A := 12 * (Fintype.card Y : ℝ) ^ h₀) (c := S.γ) (x := (j : ℝ))
      S.γ_pos hjR.le h1
    have hrew : 2 * ((Fintype.card Y : ℝ) ^ h₀) * (6 * (j : ℝ)) =
        (12 * (Fintype.card Y : ℝ) ^ h₀) * (j : ℝ) := by ring
    rwa [hrew]
  have h12n_exp : 12 * (j : ℝ) ≤ Real.exp (δ * (j : ℝ)) := by
    have h1 : (2 * 12 : ℝ) / δ ^ 2 ≤ (j : ℝ) := by dsimp only [N_real] at hj_ge_Nreal; linarith
    exact linear_le_exp_of_ge (A := 12) (c := δ) (x := (j : ℝ)) hδ_pos hjR.le h1
  -- Choose finite block cutoff `L` for this blocklength `j`.
  have hgStar_pos : 0 < Real.sqrt (S.M₀ * (δ * (j : ℝ)) / S.a₀) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos S.M₀_pos (mul_pos hδ_pos hjR)) S.ha₀_pos)
  have hden_pos : 0 < (1 - S.θ) * (2 * S.C₀ * (j : ℝ)) :=
    mul_pos S.one_sub_θ_pos (mul_pos (mul_pos two_pos S.C₀_pos) hjR)
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (div_pos hgStar_pos hden_pos) S.one_sub_θ_lt_one
  have hL_small : (1 - S.θ) * (2 * S.C₀ * (j : ℝ) * (1 - S.θ) ^ L) <
      Real.sqrt (S.M₀ * (δ * (j : ℝ)) / S.a₀) := by
    have h1 := (lt_div_iff₀ hden_pos).mp hL
    linarith
  let cfg : DMBlockCfg W δ :=
    { S := S
      n := j
      hn_pos := hj_pos
      L := L
      hgStar_le_T := hgStar_le_T
      h2C0_le_gStar := h2C0_le_gStar
      hC0_le_T := hC0_le_T
      h6M0_le := h6M0_le
      hL_small := hL_small }
  have hM_pos : 0 < M := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by
      have hS1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀_ge1
      have hκ1 : (1 : ℝ) ≤ (kappa W) ^ j := one_le_pow₀ (one_le_kappa W)
      nlinarith
    exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)
  obtain ⟨C, hC⟩ := optAvgErr_attained W j M hM_pos
  rw [← hC]
  have hlb := dm_fixed_n_lower_bound cfg hconv hcheb h6n_half hsmall_h hS₀_ge1 hS₀_exp hM_ge C
  have hinv_le : Real.exp (-(j : ℝ) * δ) ≤ 1 / (12 * (j : ℝ)) := by
    rw [one_div, le_inv_comm₀ (Real.exp_pos _) (by positivity), ← Real.exp_neg]
    have hrew : -(-(j : ℝ) * δ) = δ * (j : ℝ) := by ring
    rw [hrew]
    exact h12n_exp
  calc Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + ε))
      ≤ Real.exp (-(j : ℝ) * (cfg.S.B + 8 * δ)) := by
        apply Real.exp_le_exp.mpr
        change -(j : ℝ) * (spherePackingReal W (R0 W) + ε) ≤
          -(j : ℝ) * (spherePackingReal W (R0 W) + 8 * δ)
        nlinarith
    _ = Real.exp (-(j : ℝ) * δ) * Real.exp (-(j : ℝ) * (cfg.S.B + 7 * δ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (1 / (12 * (j : ℝ))) * Real.exp (-(j : ℝ) * (cfg.S.B + 7 * δ)) :=
        mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le
    _ ≤ avgErr W C := hlb

/-- **Unconditional non-vacuity of `DQParams W e`**:
    Combines `DM_converse` with `PlanLP.exists_DQParams` to prove unconditionally that every DMC
    with `2 ≤ disjointSupportCount W < kappa W` and rational `0 < e < 1/100` admits a valid `DQParams W e`. -/
theorem exists_DQParams_unconditional {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W)
    (hκ : (disjointSupportCount W : ℝ) < kappa W)
    (e : ℚ) (he_pos : 0 < e) (he_small : e < 1 / 100) :
    Nonempty (DQParams W e) := by
  obtain ⟨S₀, N₀, _, hDM⟩ := DM_converse W (Rat.cast_pos.mpr he_pos)
  exact exists_DQParams W hr hκ e he_pos he_small S₀ ⟨N₀, hDM⟩

/-- **Super-constant critical converse (general DMC)**:
    Whenever `M n / (kappa W)^n → ∞`, we eventually have `0 < optAvgErr W n (M n)` and
    `expAvReal W n (M n) ≤ spherePackingReal W (R0 W) + δ` for every `δ > 0`. -/
theorem DM_superconstant_upper {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (M : ℕ → ℕ)
    (hsuper : Tendsto (fun n : ℕ => (M n : ℝ) / (kappa W) ^ n) atTop atTop) :
    ∀ δ > 0, ∀ᶠ n in atTop,
      0 < optAvgErr W n (M n) ∧ expAvReal W n (M n) ≤ spherePackingReal W (R0 W) + δ := by
  intro δ hδ
  obtain ⟨S₀, N₀, _, hDM⟩ := DM_converse W hδ
  have hev_M : ∀ᶠ n in atTop, (S₀ : ℝ) ≤ (M n : ℝ) / (kappa W) ^ n :=
    hsuper.eventually (eventually_ge_atTop (S₀ : ℝ))
  filter_upwards [hev_M, eventually_ge_atTop (max 1 N₀)] with n hMn hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N₀ ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < (kappa W) ^ n := pow_pos (kappa_pos W) n
  have hM_ge : (S₀ : ℝ) * (kappa W) ^ n ≤ (M n : ℝ) := (le_div_iff₀ hκ_pos).mp hMn
  have hlb := hDM n hnN (M n) hM_ge
  have hpos : 0 < optAvgErr W n (M n) := lt_of_lt_of_le (Real.exp_pos _) hlb
  refine ⟨hpos, ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos _) hlb
  rw [Real.log_exp] at hlog
  unfold expAvReal
  have h1 : -(1 / (n : ℝ)) * Real.log (optAvgErr W n (M n)) ≤
      -(1 / (n : ℝ)) * (-(n : ℝ) * (spherePackingReal W (R0 W) + δ)) := by
    have hnn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
    nlinarith
  have hEq : -(1 / (n : ℝ)) * (-(n : ℝ) * (spherePackingReal W (R0 W) + δ)) =
      spherePackingReal W (R0 W) + δ := by
    field_simp [hnR.ne']
  linarith

/-- **Super-constant critical converse corollary (`DM_superconstant_limit`)**:
    Under `2 ≤ disjointSupportCount W`, `M n / (kappa W)^n → ∞`, and `log (M n) / n → R0 W`,
    we have `∀ δ > 0, ∀ᶠ n, expAvReal W n (M n) ≤ spherePackingReal W (R0 W) + δ`. -/
theorem DM_superconstant_limit {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (_hr : 2 ≤ disjointSupportCount W) (M : ℕ → ℕ)
    (hsuper : Tendsto (fun n : ℕ => (M n : ℝ) / (kappa W) ^ n) atTop atTop)
    (_hlog : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (nhds (R0 W))) :
    ∀ δ > 0, ∀ᶠ n in atTop, expAvReal W n (M n) ≤ spherePackingReal W (R0 W) + δ :=
  fun δ hδ => (DM_superconstant_upper W M hsuper δ hδ).mono fun _ h => h.2

/-- **Full two-sided critical limit at `R₀(W)` (`DM` + Track C ListCoding)**:
    Whenever `2 ≤ disjointSupportCount W`, `M n / (kappa W)^n → ∞`, and `log (M n) / n → R0 W`,
    all four error exponents (`expAv`, `expMax`, `expAvReal`, `expMaxReal`) converge to the
    sphere-packing exponent at `R₀(W)`. -/
theorem DM_superconstant_tendsto {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) (M : ℕ → ℕ)
    (hsuper : Tendsto (fun n : ℕ => (M n : ℝ) / (kappa W) ^ n) atTop atTop)
    (hlog : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (nhds (R0 W))) :
    Tendsto (fun n => expAv W n (M n)) atTop (nhds (spherePackingExp W (R0 W))) ∧
    Tendsto (fun n => expMax W n (M n)) atTop (nhds (spherePackingExp W (R0 W))) ∧
    Tendsto (fun n => expAvReal W n (M n)) atTop (nhds (spherePackingReal W (R0 W))) ∧
    Tendsto (fun n => expMaxReal W n (M n)) atTop (nhds (spherePackingReal W (R0 W))) := by
  have hev_M1 : ∀ᶠ n in atTop, 1 ≤ M n := by
    filter_upwards [hsuper.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
    have hκ1 : (1 : ℝ) ≤ (kappa W) ^ n := one_le_pow₀ (one_le_kappa W)
    have h1 : (1 : ℝ) ≤ (M n : ℝ) := by
      have hmul := (le_div_iff₀ (pow_pos (kappa_pos W) n)).mp hn
      linarith
    exact_mod_cast h1
  let M' : ℕ → ℕ := fun n => max 1 (M n)
  have hM'_ge1 : ∀ n, 1 ≤ M' n := fun n => le_max_left _ _
  have hM'_eq : M' =ᶠ[atTop] M := hev_M1.mono fun n hn => max_eq_right hn
  have hlog' : Tendsto (fun n : ℕ => Real.log (M' n : ℝ) / (n : ℝ)) atTop (nhds (R0 W)) :=
    hlog.congr' (hM'_eq.symm.mono fun n hn => by simp [hn])
  have hlim_E : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M' n : ℝ) / (n : ℝ))) atTop ≤
      ENNReal.ofReal (R0 W) := by
    have htendE : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.log (M' n : ℝ) / (n : ℝ)))
        atTop (nhds (ENNReal.ofReal (R0 W))) := (ENNReal.continuous_ofReal.tendsto (R0 W)).comp hlog'
    rw [htendE.limsup_eq]
  have hev_pos_av : ∀ᶠ n in atTop, 0 < optAvgErr W n (M n) :=
    (DM_superconstant_upper W M hsuper 1 one_pos).mono fun _ h => h.1
  have hev_pos_max : ∀ᶠ n in atTop, 0 < optMaxErr W n (M n) := by
    filter_upwards [hev_pos_av, hev_M1] with n hpos hM1
    exact lt_of_lt_of_le hpos (optAvgErr_le_optMaxErr W n (M n) hM1)
  have hev_pos_max' : ∀ᶠ n in atTop, 0 < optMaxErr W n (M' n) := by
    filter_upwards [hev_pos_max, hM'_eq] with n hpos heq
    rwa [heq]
  have hev_le_real : ∀ᶠ n in atTop, expMaxReal W n (M n) ≤ expAvReal W n (M n) := by
    filter_upwards [hev_pos_av, hev_M1] with n hpos hM1
    exact expMaxReal_le_expAvReal W hM1 hpos
  have hev_lower : ∀ t < spherePackingReal W (R0 W), ∀ᶠ n in atTop, t < expMaxReal W n (M n) := by
    intro t ht
    let t' : ℝ := (t + spherePackingReal W (R0 W)) / 2
    have ht'1 : t < t' := by dsimp only [t']; linarith
    have ht'2 : t' < spherePackingReal W (R0 W) := by dsimp only [t']; linarith
    filter_upwards [TrackC.eventually_expMaxReal_ge_of_pos W hr le_rfl M' hM'_ge1 hlim_E
        hev_pos_max' ht'2, hM'_eq] with n hn heq
    rw [heq] at hn
    linarith
  have hev_upper : ∀ t > spherePackingReal W (R0 W), ∀ᶠ n in atTop, expAvReal W n (M n) < t := by
    intro t ht
    let δ : ℝ := (t - spherePackingReal W (R0 W)) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    filter_upwards [DM_superconstant_upper W M hsuper δ hδ] with n hn
    dsimp only [δ] at hn
    linarith [hn.2]
  have htend_avReal : Tendsto (fun n => expAvReal W n (M n)) atTop (nhds (spherePackingReal W (R0 W))) := by
    rw [tendsto_order]
    refine ⟨fun t ht => ?_, fun t ht => hev_upper t ht⟩
    filter_upwards [hev_lower t ht, hev_le_real] with n hlt hle
    exact lt_of_lt_of_le hlt hle
  have htend_maxReal : Tendsto (fun n => expMaxReal W n (M n)) atTop (nhds (spherePackingReal W (R0 W))) := by
    rw [tendsto_order]
    refine ⟨fun t ht => hev_lower t ht, fun t ht => ?_⟩
    filter_upwards [hev_upper t ht, hev_le_real] with n hlt hle
    exact lt_of_le_of_lt hle hlt
  have htend_av : Tendsto (fun n => expAv W n (M n)) atTop (nhds (spherePackingExp W (R0 W))) := by
    rw [spherePackingExp_eq_ofReal_of_ge_R0 W le_rfl]
    have hcomp := (ENNReal.continuous_ofReal.tendsto (spherePackingReal W (R0 W))).comp htend_avReal
    refine hcomp.congr' ?_
    filter_upwards [hev_pos_av] with n hpos
    exact (expAv_eq_ofReal W hpos).symm
  have htend_max : Tendsto (fun n => expMax W n (M n)) atTop (nhds (spherePackingExp W (R0 W))) := by
    rw [spherePackingExp_eq_ofReal_of_ge_R0 W le_rfl]
    have hcomp := (ENNReal.continuous_ofReal.tendsto (spherePackingReal W (R0 W))).comp htend_maxReal
    refine hcomp.congr' ?_
    filter_upwards [hev_pos_max] with n hpos
    exact (expMax_eq_ofReal W hpos).symm
  exact ⟨htend_av, htend_max, htend_avReal, htend_maxReal⟩

end FeedbackDMC.TrackD
