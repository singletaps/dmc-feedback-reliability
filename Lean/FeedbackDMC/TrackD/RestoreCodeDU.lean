module

public import FeedbackDMC.TrackC.ListCoding
public import FeedbackDMC.TrackD.IntegerBlockDS
public import FeedbackDMC.TrackD.RemoveLookaheadDT
public import RateChecks.EndpointLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push

/-!
# Restoring Exact Critical-Message-Count Feedback Codes (`DU`)

Formalizes Theorem `DU` (`从临界分配还原反馈码.md`) end-to-end over literal
`FeedbackEncoder` / `FeedbackCode` / `optMaxErr` / `expMaxReal` / `exactMsgCount`
for every finite DMC `W` satisfying `2 ≤ disjointSupportCount W < kappa W`:

1. **Schedule, Low-Target Branch, and `DQ` (6) Bound** (Catches #3, #8):
   - Positivity `0 < optMaxErr W n (exactMsgCount n (R0 W))` for all `n ≥ 1`,
   - General `DQSolution.le_max_B_Bstar` bound `(b : ℝ) ≤ max B_- (B_* + 4 ν)`,
   - Low-target branch `(b : ℝ) ≤ B_- + e` via `TrackC.ListCoding.eventually_expMaxReal_ge_of_pos`
     with zero root pruning,
   - Uniform block schedule `k_n = ⌈√n⌉`, `t_j = ⌊j (n - k_n) / H⌋`, `N_j = t_{j+1} - t_j`,
     `q_j = n - t_j`.
2. **Multi-Block Joint-Type Change-of-Measure Lemma (`DU` §6)**:
   - Groups output prefixes `y^{t_j}` by their tuple of block joint count tables
     (`≤ (n + 1)^{j |X| |Y|}` types) and combines `pathProb_eq_typeAuxProb_mul_exp_neg_jointCondDiv`
     with `causal_kernel_sum_one` to bound `∑_{y ∈ E} prefixProb ≤ (n + 1)^{j |X| |Y|} exp(-L)`.
3. **DS Finset Wrapper, Sequential Packing, and Causal Multi-Block State Machine (`DU` §§1–5)**:
   - Wraps `ds_integer_block` onto arbitrary message finsets `S ⊆ Fin M_n`,
   - Pure list packer `packList` with exact label alignment, disjointness, and leftover bound,
   - Strictly causal boundary state machine combining `DT`, parallel `DS` on all tracked labels and
     the reserve batch (`P^*`), step-by-step `U⁰` rounding on permanent protection, frozen canonical
     non-feedback `k`-list codebooks on normally exited batches, and a shared length-`k_n`
     zero-error feedback suffix (`PackingDJ.exists_zeroErr_feedbackCode`).
4. **Terminal Capacity Verification (`DU` §5) & Per-Message Error Bound (`DU` §6)**:
   - Verifies all three cases of `DU` (4) strictly below `alphaPack W` via
     `RateChecks.Endpoint.{stock_expansion, initial_slack, after_jump_slack, last_jump_slack}`,
   - Proves `restore_DU_of_solution`, `restore_DU_achievability`, and `restore_DU_liminf_ge`.
-/

@[expose] public section

namespace FeedbackDMC.TrackD

open Finset BigOperators Filter Topology

/-! ### 1. Positivity, `DQ` (6) Bound, Finite `ρ > 0`, and Block Schedule -/

section BasicBoundsAndSchedule

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

lemma kappa_pow_eq_exp_mul_R0 (W : DMC X Y) (n : ℕ) :
    (kappa W) ^ n = Real.exp ((n : ℝ) * R0 W) := by
  rw [Real.exp_nat_mul, R0, Real.exp_log (kappa_pos W)]

lemma kappa_pow_le_exactMsgCount_du (W : DMC X Y) (n : ℕ) :
    (kappa W) ^ n ≤ (exactMsgCount n (R0 W) : ℝ) := by
  rw [kappa_pow_eq_exp_mul_R0]
  exact Nat.le_ceil _

lemma exactMsgCount_lt_kappa_pow_add_one_du (W : DMC X Y) (n : ℕ) :
    (exactMsgCount n (R0 W) : ℝ) < (kappa W) ^ n + 1 := by
  rw [kappa_pow_eq_exp_mul_R0]
  exact Nat.ceil_lt_add_one (Real.exp_pos _).le

/-- When `r(W) < κ(W)`, `zeroErrMaxMsg W n < exactMsgCount n (R0 W)` for every `n ≥ 1`,
    hence `0 < optMaxErr W n (exactMsgCount n (R0 W))`. -/
lemma optMaxErr_exactMsgCount_pos_du (W : DMC X Y)
    (hκ : (disjointSupportCount W : ℝ) < kappa W) {n : ℕ} (hn : 1 ≤ n) :
    0 < optMaxErr W n (exactMsgCount n (R0 W)) := by
  have hMpos : 0 < exactMsgCount n (R0 W) := exactMsgCount_pos n (R0 W)
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hpow_pos : 0 < (kappa W) ^ n := pow_pos hκ_pos n
  have hnorm_le : normZeroErr W n ≤ normZeroErr W 1 := normZeroErr_antitone W hn
  have hnorm1_lt : normZeroErr W 1 < 1 := by
    unfold normZeroErr
    rw [zeroErrMaxMsg_one, pow_one, div_lt_one hκ_pos]
    exact hκ
  have hnorm_lt : (zeroErrMaxMsg W n : ℝ) / (kappa W) ^ n < 1 :=
    lt_of_le_of_lt hnorm_le hnorm1_lt
  have hAj_lt_pow : (zeroErrMaxMsg W n : ℝ) < (kappa W) ^ n :=
    (div_lt_one hpow_pos).mp hnorm_lt
  have hAj_lt_M : zeroErrMaxMsg W n < exactMsgCount n (R0 W) := by
    have hR : (zeroErrMaxMsg W n : ℝ) < (exactMsgCount n (R0 W) : ℝ) :=
      lt_of_lt_of_le hAj_lt_pow (kappa_pow_le_exactMsgCount_du W n)
    exact_mod_cast hR
  rcases eq_or_lt_of_le (optMaxErr_nonneg W n (exactMsgCount n (R0 W)) hMpos) with h0 | hpos
  · have hle := le_zeroErrMaxMsg_of_optMaxErr_eq_zero W hMpos h0.symm
    omega
  · exact hpos

lemma optMaxErr_exactMsgCount_pos_eventually_du (W : DMC X Y)
    (hκ : (disjointSupportCount W : ℝ) < kappa W) :
    ∀ᶠ n in Filter.atTop, 0 < optMaxErr W n (exactMsgCount n (R0 W)) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact optMaxErr_exactMsgCount_pos_du W hκ hn

omit [Nonempty X] in
lemma expMaxReal_ge_of_optMaxErr_le (W : DMC X Y) {n M : ℕ} (hn : 0 < n)
    (hpos : 0 < optMaxErr W n M) {t : ℝ}
    (hle : optMaxErr W n M ≤ Real.exp (-(n : ℝ) * t)) :
    t ≤ expMaxReal W n M := by
  unfold expMaxReal
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : Real.log (optMaxErr W n M) ≤ -(n : ℝ) * t := by
    have h := Real.log_le_log hpos hle
    rwa [Real.log_exp] at h
  have hdiv := div_le_div_of_nonneg_right (neg_le_neg hlog) hnR.le
  have hL : -(-(n : ℝ) * t) / (n : ℝ) = t := by field_simp [hnR.ne']
  have hR : -Real.log (optMaxErr W n M) / (n : ℝ) = -(1 / (n : ℝ)) * Real.log (optMaxErr W n M) := by
    ring
  linarith

/-- **General `DQ` (6) bound for any real `DQSolution`**:
    for every `b : ℚ` admitting a `DQSolution P ℝ b`, `(b : ℝ) ≤ max B_- (B_* + 4 ν)`. -/
theorem DQSolution.le_max_B_Bstar {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}
    (sol : DQSolution P ℝ b) :
    (b : ℝ) ≤ max (P.B_minus : ℝ) (B_star W + 4 * (P.ν : ℝ)) := by
  by_contra hgt
  push Not at hgt
  obtain ⟨Qstar, hQstar_mem, hQstar_le⟩ := exists_optOutput_le_B_star W
  obtain ⟨qstar, hqstar_net⟩ := P.hGrid_net Qstar hQstar_mem
  have hdHat_ub : ∀ U ∈ coreBalancedInputs W,
      ∑ x : X, (P.dHatCoeff qstar x : ℝ) * U x ≤ B_star W + 2 * (P.ν : ℝ) := by
    intro U hU
    have h1 := (abs_le.mp (P.hdHat_approx qstar U hU)).2
    have h2 := (abs_le.mp (hqstar_net U hU)).1
    have h3 := hQstar_le U hU
    linarith
  let ordPath : (j : ℕ) → j ≤ P.H → { π : DQNode P // π.depth = j ∧ π.jumps = 0 } :=
    fun j => Nat.recOn j
      (fun _ => ⟨DQNode.root P, rfl, DQNode.root_jumps P⟩)
      (fun k ih hk =>
        let prev := ih (Nat.le_of_succ_le hk)
        let prevInt : DQInternalNode P := ⟨prev.1, by rw [prev.2.1]; exact hk, by rw [prev.2.2]; exact P.hJ_pos⟩
        ⟨prevInt.extendOrd qstar,
          by change prev.1.depth + 1 = k + 1; rw [prev.2.1],
          by rw [DQInternalNode.extendOrd_jumps]; exact prev.2.2⟩)
  have hno_exit : ∀ (j : ℕ) (hj : j ≤ P.H) (c : P.CostIdx j),
      (P.costVal c : ℝ) ≤ ((j : ℝ) * (P.h : ℝ)) * (B_star W + 4 * (P.ν : ℝ)) →
      P.activeCoeff b j c = 1 := by
    intro j hj c hc_le
    have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
    have hjh_nn : 0 ≤ (j : ℝ) * (P.h : ℝ) := mul_nonneg (Nat.cast_nonneg j) (Rat.cast_nonneg.mpr P.h_pos.le)
    have hjh_le1 : (j : ℝ) * (P.h : ℝ) ≤ 1 := by
      have hhR : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
      rw [hhR, mul_one_div, div_le_one hHpos]
      exact Nat.cast_le.mpr hj
    have h1m_nn : 0 ≤ 1 - (j : ℝ) * (P.h : ℝ) := sub_nonneg.mpr hjh_le1
    have hlt_b : (P.costVal c : ℝ) + (1 - (j : ℝ) * (P.h : ℝ)) * (P.B_minus : ℝ) < (b : ℝ) := by
      have h1 : (j : ℝ) * (P.h : ℝ) * (B_star W + 4 * (P.ν : ℝ)) ≤
          (j : ℝ) * (P.h : ℝ) * max (P.B_minus : ℝ) (B_star W + 4 * (P.ν : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hjh_nn
      have h2 : (1 - (j : ℝ) * (P.h : ℝ)) * (P.B_minus : ℝ) ≤
          (1 - (j : ℝ) * (P.h : ℝ)) * max (P.B_minus : ℝ) (B_star W + 4 * (P.ν : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) h1m_nn
      linarith
    have hlt_bQ : P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus < b := by
      have hcast : ((P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus : ℚ) : ℝ) < (b : ℝ) := by
        simpa using hlt_b
      exact Rat.cast_lt.mp hcast
    have hnot : ¬ (b ≤ P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus) := not_le_of_gt hlt_bQ
    simp [DQParams.activeCoeff, DQParams.isExited, hnot]
  have hinv : ∀ (j : ℕ) (hj : j ≤ P.H),
      let π := (ordPath j hj).1
      (∑ c : P.CostIdx π.depth, sol.mass π c = 1) ∧
      (∀ c : P.CostIdx π.depth, 0 < sol.mass π c →
        (P.costVal c : ℝ) ≤ ((π.depth : ℝ) * (P.h : ℝ)) * (B_star W + 4 * (P.ν : ℝ))) := by
    intro j
    induction j with
    | zero =>
      intro _
      dsimp only [ordPath]
      constructor
      · have h0 : (Finset.univ : Finset (P.CostIdx (DQNode.root P).depth)) = {⟨0, Nat.succ_pos _⟩} := by
          ext c
          have hc0 : c.1 = 0 := by
            have hlt := c.2; change c.1 < 0 * P.maxLevelIdx + 1 at hlt; omega
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext hc0
        change ∑ c : P.CostIdx (DQNode.root P).depth, sol.mass (DQNode.root P) c = 1
        rw [h0, Finset.sum_singleton]
        simpa using sol.root_mass ⟨0, Nat.succ_pos _⟩
      · intro c _
        have hc0 : c.1 = 0 := by
          have hlt := c.2; change c.1 < 0 * P.maxLevelIdx + 1 at hlt; omega
        change (P.costVal c : ℝ) ≤ ((0 : ℕ) : ℝ) * (P.h : ℝ) * (B_star W + 4 * (P.ν : ℝ))
        simp [DQParams.costVal, hc0]
    | succ k ih =>
      intro hk
      obtain ⟨hsum_k, hcost_k⟩ := ih (Nat.le_of_succ_le hk)
      let prev := ordPath k (Nat.le_of_succ_le hk)
      let prevInt : DQInternalNode P := ⟨prev.1, by rw [prev.2.1]; exact hk, by rw [prev.2.2]; exact P.hJ_pos⟩
      have hactive_eq : ∀ c : P.CostIdx prev.1.depth,
          (P.activeCoeff b prev.1.depth c : ℝ) * sol.mass prev.1 c = sol.mass prev.1 c := by
        intro c
        rcases eq_or_lt_of_le (sol.mass_nonneg prev.1 c) with h0 | hpos
        · rw [← h0, mul_zero]
        · have hact : P.activeCoeff b prev.1.depth c = 1 :=
            hno_exit prev.1.depth prev.1.depth_le_H c (hcost_k c hpos)
          rw [hact, Rat.cast_one, one_mul]
      have hlevel_ub : ∀ (c : P.CostIdx prev.1.depth) (v : P.LevelIdx),
          0 < ∑ x : X, sol.alloc prevInt qstar c v x →
          (P.levelVal v : ℝ) ≤ B_star W + 4 * (P.ν : ℝ) := by
        intro c v hp_pos
        let pR : ℝ := ∑ x : X, sol.alloc prevInt qstar c v x
        let U : Simplex X :=
          { val := fun x => sol.alloc prevInt qstar c v x / pR
            nonneg := fun x => div_nonneg (sol.alloc_nonneg prevInt qstar c v x) hp_pos.le
            sum_eq_one := by rw [← Finset.sum_div, div_self hp_pos.ne'] }
        have hU_core : U ∈ coreBalancedInputs W := by
          intro y hy
          have hbal := sol.col_balance prevInt qstar c v ⟨y, hy⟩
          rw [colLoad_eq_sum_mul_suppMat]
          have hcol_rew : ∑ x : X, U x * (suppMatQ W x y : ℝ) =
              (∑ x : X, (suppMatQ W x y : ℝ) * sol.alloc prevInt qstar c v x) / pR := by
            dsimp only [U]
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hcol_rew]
          have hκ_pos : 0 < kappa W := kappa_pos W
          have hbal' : kappa W * (∑ x : X, (suppMatQ W x y : ℝ) * sol.alloc prevInt qstar c v x) = pR := by
            simpa [kappa, pR] using hbal
          rw [div_eq_iff hp_pos.ne']
          have h1 : (1 / kappa W) * pR = ∑ x : X, (suppMatQ W x y : ℝ) * sol.alloc prevInt qstar c v x := by
            rw [← hbal']
            field_simp [hκ_pos.ne']
          exact h1.symm
        have hband := (abs_le.mp (sol.cost_band prevInt qstar c v)).1
        have hdiv_band : (P.levelVal v : ℝ) - 2 * (P.ν : ℝ) ≤
            ∑ x : X, (P.dHatCoeff qstar x : ℝ) * U x := by
          have hrew : ∑ x : X, (P.dHatCoeff qstar x : ℝ) * U x =
              (∑ x : X, (P.dHatCoeff qstar x : ℝ) * sol.alloc prevInt qstar c v x) / pR := by
            dsimp only [U]; rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hrew, le_div_iff₀ hp_pos]
          linarith
        linarith [hdHat_ub U hU_core]
      dsimp only [ordPath]
      change (∑ c' : P.CostIdx (prev.1.depth + 1), sol.mass (prevInt.extendOrd qstar) c' = 1) ∧
        (∀ c' : P.CostIdx (prev.1.depth + 1), 0 < sol.mass (prevInt.extendOrd qstar) c' →
          (P.costVal c' : ℝ) ≤ (((prevInt.extendOrd qstar).depth : ℝ) * (P.h : ℝ)) * (B_star W + 4 * (P.ν : ℝ)))
      constructor
      · have hsum_ord : (∑ c' : P.CostIdx (prev.1.depth + 1), sol.mass (prevInt.extendOrd qstar) c') =
            ∑ c' : P.CostIdx (prev.1.depth + 1),
              ∑ c : P.CostIdx prev.1.depth, ∑ v : P.LevelIdx,
                if c.1 + v.1 = c'.1 then ∑ x : X, sol.alloc prevInt qstar c v x else 0 :=
          Finset.sum_congr rfl fun c' _ => sol.ord_trans prevInt qstar c'
        rw [hsum_ord, Finset.sum_comm]
        have hswap : (∑ c : P.CostIdx prev.1.depth, ∑ c' : P.CostIdx (prev.1.depth + 1),
            ∑ v : P.LevelIdx, if c.1 + v.1 = c'.1 then ∑ x : X, sol.alloc prevInt qstar c v x else 0) =
            ∑ c : P.CostIdx prev.1.depth, ∑ v : P.LevelIdx, ∑ x : X, sol.alloc prevInt qstar c v x := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          let cTarget : P.CostIdx (prev.1.depth + 1) := ⟨c.1 + v.1, ordChildCostLt P c v⟩
          rw [Finset.sum_eq_single cTarget]
          · simp [cTarget]
          · intro c' _ hne
            have hne' : c.1 + v.1 ≠ c'.1 := fun h => hne (Fin.ext h.symm)
            simp [hne']
          · intro h; exact (h (Finset.mem_univ cTarget)).elim
        rw [hswap]
        have hcons_all : ∀ c : P.CostIdx prev.1.depth,
            ∑ v : P.LevelIdx, ∑ x : X, sol.alloc prevInt qstar c v x = sol.mass prev.1 c := fun c =>
          (sol.mass_conserv prevInt qstar c).trans (hactive_eq c)
        simp_rw [hcons_all]
        exact hsum_k
      · intro c' hc'_pos
        rw [sol.ord_trans prevInt qstar c'] at hc'_pos
        have hex_cv : ∃ c : P.CostIdx prev.1.depth, ∃ v : P.LevelIdx,
            c.1 + v.1 = c'.1 ∧ 0 < ∑ x : X, sol.alloc prevInt qstar c v x := by
          by_contra hno
          push Not at hno
          have h0 : (∑ c : P.CostIdx prev.1.depth, ∑ v : P.LevelIdx,
              if c.1 + v.1 = c'.1 then ∑ x : X, sol.alloc prevInt qstar c v x else 0) = 0 := by
            refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun v _ => ?_
            split_ifs with hcv
            · exact le_antisymm (hno c v hcv) (Finset.sum_nonneg fun x _ => sol.alloc_nonneg prevInt qstar c v x)
            · rfl
          linarith
        obtain ⟨c, v, hcv, hp_pos⟩ := hex_cv
        have hmass_pos : 0 < sol.mass prev.1 c := by
          have hcons := (sol.mass_conserv prevInt qstar c).trans (hactive_eq c)
          have hle : ∑ x : X, sol.alloc prevInt qstar c v x ≤
              ∑ v' : P.LevelIdx, ∑ x : X, sol.alloc prevInt qstar c v' x :=
            Finset.single_le_sum (fun v' _ => Finset.sum_nonneg fun x _ => sol.alloc_nonneg prevInt qstar c v' x)
              (Finset.mem_univ v)
          linarith
        have hc_le := hcost_k c hmass_pos
        have hv_le := hlevel_ub c v hp_pos
        have hcost_add : (P.costVal c' : ℝ) = (P.costVal c : ℝ) + (P.h : ℝ) * (P.levelVal v : ℝ) := by
          have hcvR : (c'.1 : ℝ) = (c.1 : ℝ) + (v.1 : ℝ) := by exact_mod_cast hcv.symm
          simp only [DQParams.costVal, DQParams.levelVal, Rat.cast_mul, Rat.cast_natCast]
          rw [hcvR]; ring
        have hh_nn : (0 : ℝ) ≤ (P.h : ℝ) := Rat.cast_nonneg.mpr P.h_pos.le
        have hmul_v := mul_le_mul_of_nonneg_left hv_le hh_nn
        have hd_eq : (((prevInt.extendOrd qstar).depth : ℕ) : ℝ) = (prev.1.depth : ℝ) + 1 := by
          change ((prev.1.depth + 1 : ℕ) : ℝ) = (prev.1.depth : ℝ) + 1
          push_cast; rfl
        rw [hcost_add, hd_eq]
        linarith
  obtain ⟨hsum_H, hcost_H⟩ := hinv P.H le_rfl
  let leaf : DQHorizonLeaf P := ⟨(ordPath P.H le_rfl).1, (ordPath P.H le_rfl).2.1,
    by rw [(ordPath P.H le_rfl).2.2]; exact P.hJ_pos⟩
  have hterm := sol.term_cap leaf
  have hact_H : ∀ c : P.CostIdx leaf.1.depth,
      (P.activeCoeff b leaf.1.depth c : ℝ) * sol.mass leaf.1 c = sol.mass leaf.1 c := by
    intro c
    rcases eq_or_lt_of_le (sol.mass_nonneg leaf.1 c) with h0 | hpos
    · rw [← h0, mul_zero]
    · have h1 := hno_exit leaf.1.depth leaf.1.depth_le_H c (hcost_H c hpos)
      rw [h1, Rat.cast_one, one_mul]
  simp_rw [hact_H] at hterm
  rw [hsum_H] at hterm
  linarith [P.a_plus_lt_one]

/-- Existence of a finite positive `ρ > 0` attaining `G_W(ρ) - ρ R₀ ≥ B_- - e` (`DU` §4). -/
lemma exists_pos_rho_ge_B_minus_sub_e (W : DMC X Y) {e : ℚ} (P : DQParams W e) :
    ∃ ρ : ℝ, 0 < ρ ∧ (P.B_minus : ℝ) - (e : ℝ) ≤ gallagerG W ρ - ρ * R0 W := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  have hlt_B : (P.B_minus : ℝ) - (e : ℝ) < spherePackingReal W (R0 W) := by
    linarith [P.hB_le]
  by_cases hneg : (P.B_minus : ℝ) - (e : ℝ) < 0
  · have hlt_BY : (P.B_minus : ℝ) - (e : ℝ) < B_Y W := lt_of_lt_of_le hneg (B_Y_nonneg W)
    have htend := tendsto_gallager_sub_mul_R0_B_Y W
    have hev1 : ∀ᶠ ρ in atTop, (P.B_minus : ℝ) - (e : ℝ) < gallagerG W ρ - ρ * R0 W :=
      htend.eventually (lt_mem_nhds hlt_BY)
    have hev2 : ∀ᶠ ρ in atTop, (0 : ℝ) < ρ := eventually_gt_atTop 0
    obtain ⟨ρ, hρ_gt, hρ_pos⟩ := (hev1.and hev2).exists
    exact ⟨ρ, hρ_pos, hρ_gt.le⟩
  · push Not at hneg
    have hsp_pos : 0 < spherePackingReal W (R0 W) := lt_of_le_of_lt hneg hlt_B
    have hltE : ENNReal.ofReal ((P.B_minus : ℝ) - (e : ℝ)) < spherePackingExp W (R0 W) := by
      rw [spherePackingExp_eq_ofReal_of_ge_R0 W le_rfl]
      exact (ENNReal.ofReal_lt_ofReal_iff hsp_pos).mpr hlt_B
    rw [spherePackingExp, lt_iSup_iff] at hltE
    obtain ⟨ρ, hρE⟩ := hltE
    rw [lt_iSup_iff] at hρE
    obtain ⟨hρ_nn, hlt_val⟩ := hρE
    have hgt : (P.B_minus : ℝ) - (e : ℝ) < gallagerG W ρ - ρ * R0 W := by
      by_contra hle
      push Not at hle
      have hleE : ENNReal.ofReal (gallagerG W ρ - ρ * R0 W) ≤
          ENNReal.ofReal ((P.B_minus : ℝ) - (e : ℝ)) := ENNReal.ofReal_le_ofReal hle
      exact not_lt_of_ge hleE hlt_val
    rcases eq_or_lt_of_le hρ_nn with rfl | hρ_pos
    · rw [gallagerG_zero, zero_mul, sub_zero] at hgt
      linarith
    · exact ⟨ρ, hρ_pos, hgt.le⟩

/-! #### Block Schedule (`k_n = ⌈√n⌉`, `t_j = ⌊j (n - k_n) / H⌋`) -/

/-- Reserved zero-error suffix length `k_n = ⌈√n⌉`. -/
noncomputable def duSuffixLen (n : ℕ) : ℕ := Nat.ceil (Real.sqrt (n : ℝ))

/-- Segment boundary `t_j = ⌊j (n - k_n) / H⌋`. -/
noncomputable def duBnd (H n j : ℕ) : ℕ := j * (n - duSuffixLen n) / H

/-- Length `N_j = t_{j+1} - t_j` of segment `j`. -/
noncomputable def duBlkLen (H n j : ℕ) : ℕ := duBnd H n (j + 1) - duBnd H n j

/-- Remaining horizon `q_j = n - t_j` at boundary `j`. -/
noncomputable def duRem (H n j : ℕ) : ℕ := n - duBnd H n j

/-- Basic well-formedness of the block schedule at blocklength `n`. -/
def duValidSched (H n : ℕ) : Prop :=
  0 < H ∧ 0 < duSuffixLen n ∧ 2 * H ≤ n - duSuffixLen n ∧ duSuffixLen n < n

lemma duBnd_zero (H n : ℕ) : duBnd H n 0 = 0 := by simp [duBnd]

lemma duBnd_H {H n : ℕ} (hH : 0 < H) : duBnd H n H = n - duSuffixLen n := by
  unfold duBnd
  exact Nat.mul_div_right _ hH

lemma duBnd_mono (H n : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : duBnd H n j₁ ≤ duBnd H n j₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

lemma duBnd_le_sub (H n j : ℕ) (hH : 0 < H) (hj : j ≤ H) :
    duBnd H n j ≤ n - duSuffixLen n := by
  simpa [duBnd_H hH] using duBnd_mono H n hj

lemma duBnd_le_n (H n j : ℕ) (hH : 0 < H) (hj : j ≤ H) :
    duBnd H n j ≤ n :=
  (duBnd_le_sub H n j hH hj).trans (Nat.sub_le n _)

lemma duBlkLen_add_eq (H n j : ℕ) : duBnd H n j + duBlkLen H n j = duBnd H n (j + 1) :=
  Nat.add_sub_cancel' (duBnd_mono H n (Nat.le_succ j))

lemma duRem_zero (H n : ℕ) : duRem H n 0 = n := by simp [duRem, duBnd]

lemma duRem_H {H n : ℕ} (hH : 0 < H) (hk : duSuffixLen n ≤ n) :
    duRem H n H = duSuffixLen n := by
  unfold duRem
  rw [duBnd_H hH, Nat.sub_sub_self hk]

lemma duRem_sub_blkLen {H n j : ℕ} (hH : 0 < H) (hj : j < H) :
    duRem H n j - duBlkLen H n j = duRem H n (j + 1) := by
  have h1 := duBlkLen_add_eq H n j
  have h2 := duBnd_le_n H n (j + 1) hH hj
  unfold duRem
  omega

lemma duSuffixLen_le_duRem {H n j : ℕ} (hH : 0 < H) (hj : j ≤ H) (hk : duSuffixLen n ≤ n) :
    duSuffixLen n ≤ duRem H n j := by
  have h1 := duBnd_le_sub H n j hH hj
  unfold duRem
  omega

lemma duBlkLen_bounds {H n j : ℕ} (hH : 0 < H) :
    (n - duSuffixLen n) / H ≤ duBlkLen H n j ∧ duBlkLen H n j ≤ (n - duSuffixLen n) / H + 1 := by
  unfold duBlkLen duBnd
  set A := n - duSuffixLen n
  set q := A / H
  set r := A % H
  have hA : A = q * H + r := by
    have h1 := (Nat.div_add_mod A H).symm
    rw [Nat.mul_comm] at h1
    exact h1
  have hr_lt : r < H := Nat.mod_lt A hH
  have hdiv : ∀ k : ℕ, k * A / H = k * q + k * r / H := by
    intro k
    have hmul : k * A = k * r + (k * q) * H := by rw [hA]; ring
    rw [hmul, Nat.add_mul_div_right _ _ hH]
    omega
  rw [hdiv (j + 1), hdiv j]
  have hjr_le : j * r / H ≤ (j + 1) * r / H :=
    Nat.div_le_div_right (Nat.mul_le_mul_right r (Nat.le_succ j))
  have hjr_ub : (j + 1) * r / H ≤ j * r / H + 1 := by
    have hle : (j + 1) * r ≤ j * r + H := by rw [Nat.add_one_mul]; omega
    have h1 := Nat.div_le_div_right (c := H) hle
    rw [Nat.add_div_right _ hH] at h1
    exact h1
  have hmul_eq : (j + 1) * q = j * q + q := Nat.add_one_mul j q
  have h1 : q ≤ (j + 1) * q + (j + 1) * r / H - (j * q + j * r / H) := by
    rw [hmul_eq]; exact Nat.le_sub_of_add_le (by linarith)
  have h2 : (j + 1) * q + (j + 1) * r / H - (j * q + j * r / H) ≤ q + 1 := by
    rw [hmul_eq]; exact Nat.sub_le_of_le_add (by linarith)
  exact ⟨h1, h2⟩

lemma duBlkLen_pos {H n j : ℕ} (hs : duValidSched H n) : 0 < duBlkLen H n j := by
  have hlo := (duBlkLen_bounds (n := n) (j := j) hs.1).1
  have hq : 2 ≤ (n - duSuffixLen n) / H := by
    have h1 := Nat.div_le_div_right (c := H) hs.2.2.1
    rw [Nat.mul_div_left 2 hs.1] at h1
    exact h1
  omega

lemma duBnd_strictMono {H n : ℕ} (hs : duValidSched H n) {j₁ j₂ : ℕ} (h : j₁ < j₂) :
    duBnd H n j₁ < duBnd H n j₂ := by
  have hstep : duBnd H n j₁ < duBnd H n (j₁ + 1) := by
    have hp := duBlkLen_pos (j := j₁) hs
    have heq := duBlkLen_add_eq H n j₁
    omega
  exact lt_of_lt_of_le hstep (duBnd_mono H n h)

lemma duBlkLen_le_n {H n j : ℕ} (hH : 0 < H) (hj : j < H) : duBlkLen H n j ≤ n := by
  have h1 := duBlkLen_add_eq H n j
  have h2 := duBnd_le_n H n (j + 1) hH hj
  omega

lemma duBlkLen_le_duRem {H n j : ℕ} (hH : 0 < H) (hj : j < H) :
    duBlkLen H n j ≤ duRem H n j := by
  have h1 := duBlkLen_add_eq H n j
  have h2 := duBnd_le_n H n (j + 1) hH hj
  unfold duRem
  omega

/-- Real lower bound on `duBlkLen H n j` relative to `n / H`. -/
lemma duBlkLen_real_ge {H n j : ℕ} (hs : duValidSched H n) :
    ((n : ℝ) - (duSuffixLen n : ℝ)) / (H : ℝ) - 1 ≤ (duBlkLen H n j : ℝ) := by
  have hH : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hs.1
  have hlo := (duBlkLen_bounds (n := n) (j := j) hs.1).1
  have hdiv : ((n - duSuffixLen n : ℕ) : ℝ) < ((n - duSuffixLen n) / H : ℕ) * (H : ℝ) + (H : ℝ) := by
    have hnat : n - duSuffixLen n < ((n - duSuffixLen n) / H) * H + H := by
      have hm := Nat.mod_lt (n - duSuffixLen n) hs.1
      have hdm := Nat.div_add_mod (n - duSuffixLen n) H
      nlinarith
    exact_mod_cast hnat
  have hsub : ((n - duSuffixLen n : ℕ) : ℝ) = (n : ℝ) - (duSuffixLen n : ℝ) :=
    Nat.cast_sub hs.2.2.2.le
  rw [hsub] at hdiv
  have hq : ((n : ℝ) - (duSuffixLen n : ℝ)) / (H : ℝ) - 1 < ((n - duSuffixLen n) / H : ℕ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hH]
    linarith
  have hcast : (((n - duSuffixLen n) / H : ℕ) : ℝ) ≤ (duBlkLen H n j : ℝ) := Nat.cast_le.mpr hlo
  linarith

/-- Real approximation of `duRem H n j` vs `(1 - j / H) * n`. -/
lemma abs_duRem_sub_ideal {H n j : ℕ} (hs : duValidSched H n) (hj : j ≤ H) :
    |(duRem H n j : ℝ) - (1 - (j : ℝ) * (1 / (H : ℝ))) * (n : ℝ)| ≤ (duSuffixLen n : ℝ) + 1 := by
  have hH : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hs.1
  have hsub_n : ((n - duSuffixLen n : ℕ) : ℝ) = (n : ℝ) - (duSuffixLen n : ℝ) :=
    Nat.cast_sub hs.2.2.2.le
  have hsub_rem : (duRem H n j : ℝ) = (n : ℝ) - (duBnd H n j : ℝ) :=
    Nat.cast_sub (duBnd_le_n H n j hs.1 hj)
  have hbnd_le : (duBnd H n j : ℝ) ≤ (j : ℝ) * ((n : ℝ) - (duSuffixLen n : ℝ)) / (H : ℝ) := by
    rw [le_div_iff₀ hH]
    have hnat : duBnd H n j * H ≤ j * (n - duSuffixLen n) := Nat.div_mul_le_self _ H
    have hR : (duBnd H n j : ℝ) * (H : ℝ) ≤ (j : ℝ) * ((n - duSuffixLen n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [hsub_n] at hR
  have hbnd_ge : (j : ℝ) * ((n : ℝ) - (duSuffixLen n : ℝ)) / (H : ℝ) - 1 < (duBnd H n j : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hH]
    have hnat : j * (n - duSuffixLen n) < duBnd H n j * H + H := by
      have hm := Nat.mod_lt (j * (n - duSuffixLen n)) hs.1
      have hdm := Nat.div_add_mod (j * (n - duSuffixLen n)) H
      unfold duBnd
      nlinarith
    have hR : (j : ℝ) * ((n - duSuffixLen n : ℕ) : ℝ) < (duBnd H n j : ℝ) * (H : ℝ) + (H : ℝ) := by
      exact_mod_cast hnat
    rw [hsub_n] at hR
    linarith
  have hjH : (j : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hH).mpr (Nat.cast_le.mpr hj)
  have hjH_nn : 0 ≤ (j : ℝ) / (H : ℝ) := div_nonneg (Nat.cast_nonneg _) hH.le
  have hdiff : (1 - (j : ℝ) * (1 / (H : ℝ))) * (n : ℝ) =
      (n : ℝ) - (j : ℝ) * (n : ℝ) / (H : ℝ) := by ring
  have hsplit : (j : ℝ) * ((n : ℝ) - (duSuffixLen n : ℝ)) / (H : ℝ) =
      (j : ℝ) * (n : ℝ) / (H : ℝ) - ((j : ℝ) / (H : ℝ)) * (duSuffixLen n : ℝ) := by ring
  have hkn_nn : (0 : ℝ) ≤ (duSuffixLen n : ℝ) := Nat.cast_nonneg _
  have hprod_le : ((j : ℝ) / (H : ℝ)) * (duSuffixLen n : ℝ) ≤ (duSuffixLen n : ℝ) := by
    nlinarith
  have hprod_nn : 0 ≤ ((j : ℝ) / (H : ℝ)) * (duSuffixLen n : ℝ) := mul_nonneg hjH_nn hkn_nn
  rw [hsub_rem, hdiff, abs_le]
  rw [hsplit] at hbnd_le hbnd_ge
  constructor <;> linarith

lemma exists_duBlockOfStep {H n : ℕ} (hs : duValidSched H n) (step : ℕ)
    (hstep : step < n - duSuffixLen n) :
    ∃ j : Fin H, duBnd H n j.1 ≤ step ∧ step < duBnd H n (j.1 + 1) := by
  classical
  let S : Finset (Fin H) := Finset.univ.filter fun j : Fin H => duBnd H n j.1 ≤ step
  have h0 : (⟨0, hs.1⟩ : Fin H) ∈ S := by
    simp [S, duBnd_zero]
  obtain ⟨jmax, hjmax_mem, hjmax_ge⟩ := Finset.exists_max_image S (fun j : Fin H => j.1) ⟨⟨0, hs.1⟩, h0⟩
  refine ⟨jmax, (Finset.mem_filter.mp hjmax_mem).2, ?_⟩
  by_cases hlast : jmax.1 + 1 = H
  · rw [hlast, duBnd_H hs.1]; exact hstep
  · have hltH : jmax.1 + 1 < H := by have := jmax.2; omega
    by_contra hge
    push Not at hge
    have hmem : (⟨jmax.1 + 1, hltH⟩ : Fin H) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    have hle := hjmax_ge ⟨jmax.1 + 1, hltH⟩ hmem
    dsimp only at hle
    omega

/-- Unique block index `j < H` containing step `step < n - k_n`. -/
noncomputable def duBlockOfStep {H n : ℕ} (hs : duValidSched H n) (step : ℕ)
    (hstep : step < n - duSuffixLen n) : Fin H :=
  Classical.choose (exists_duBlockOfStep hs step hstep)

lemma duBlockOfStep_spec {H n : ℕ} (hs : duValidSched H n) (step : ℕ)
    (hstep : step < n - duSuffixLen n) :
    duBnd H n (duBlockOfStep hs step hstep).1 ≤ step ∧
      step < duBnd H n ((duBlockOfStep hs step hstep).1 + 1) :=
  Classical.choose_spec (exists_duBlockOfStep hs step hstep)

lemma duBlockOfStep_eq_of_bounds {H n : ℕ} (hs : duValidSched H n) (step : ℕ)
    (hstep : step < n - duSuffixLen n) (j : Fin H)
    (hlo : duBnd H n j.1 ≤ step) (hhi : step < duBnd H n (j.1 + 1)) :
    duBlockOfStep hs step hstep = j := by
  have ⟨hlo', hhi'⟩ := duBlockOfStep_spec hs step hstep
  set j' := duBlockOfStep hs step hstep
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : duBnd H n (j'.1 + 1) ≤ duBnd H n j.1 := duBnd_mono H n hlt
    omega
  · have hle : duBnd H n (j.1 + 1) ≤ duBnd H n j'.1 := duBnd_mono H n hgt
    omega

/-! #### Elementary Asymptotics for `k_n = ⌈√n⌉` -/

lemma tendsto_duSuffixLen_div_n :
    Tendsto (fun n : ℕ => (duSuffixLen n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
    have hsplit : (fun n : ℕ => (Real.sqrt (n : ℝ) + 1) / (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => 1 / Real.sqrt (n : ℝ) + 1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnR.le
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
      field_simp [hnR.ne', hsq_pos.ne']
      linarith
    rw [tendsto_congr' hsplit]
    have hsq_atTop : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr
        fun n => by simp [Real.sqrt_eq_rpow]
    have ha : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsq_atTop
    have hb : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ha.add hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt : (duSuffixLen n : ℝ) < Real.sqrt (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_right hlt.le hnR.le

lemma duValidSched_eventually {H : ℕ} (hH : 0 < H) :
    ∀ᶠ n in atTop, duValidSched H n := by
  have hev1 : ∀ᶠ n in atTop, (duSuffixLen n : ℝ) / (n : ℝ) < 1 / 2 :=
    tendsto_duSuffixLen_div_n.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev1, eventually_ge_atTop (4 * H + 4)] with n hn1 hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn_pos : 0 < duSuffixLen n := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hkn_lt : (duSuffixLen n : ℝ) < (n : ℝ) / 2 := by
    have := (div_lt_iff₀ hn_pos).mp hn1
    linarith
  have h2kn_lt : 2 * duSuffixLen n < n := by
    have hR : ((2 * duSuffixLen n : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  exact ⟨hH, hkn_pos, by omega, by omega⟩

lemma eventually_duBlkLen_ge_half_div_H {H : ℕ} (hH : 0 < H) :
    ∀ᶠ (n : ℕ) in atTop, ∀ j : ℕ, (1 / (2 * (H : ℝ))) * (n : ℝ) ≤ (duBlkLen H n j : ℝ) := by
  have hev1 : ∀ᶠ n in atTop, (duSuffixLen n : ℝ) / (n : ℝ) < 1 / 4 :=
    tendsto_duSuffixLen_div_n.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [duValidSched_eventually hH, hev1, eventually_ge_atTop (4 * H + 4)] with n hs hn1 hn2 j
  have hHR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hge := duBlkLen_real_ge (j := j) hs
  have hkn_lt : (duSuffixLen n : ℝ) < (n : ℝ) / 4 := by
    have := (div_lt_iff₀ hnR).mp hn1; linarith
  have hH4 : 4 * (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * H ≤ n)
  have h1_le : (1 : ℝ) ≤ (n : ℝ) / (4 * (H : ℝ)) := (one_le_div (by positivity)).mpr hH4
  have hcal : (1 / (2 * (H : ℝ))) * (n : ℝ) ≤ ((n : ℝ) - (duSuffixLen n : ℝ)) / (H : ℝ) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hHR]
    have hEq : ((1 / (2 * (H : ℝ))) * (n : ℝ) + 1) * (H : ℝ) = (n : ℝ) / 2 + (H : ℝ) := by
      field_simp [hHR.ne']
    linarith
  exact hcal.trans hge

/-- Exponential beats polynomial at `k_n = ⌈√n⌉`:
    for `κ > 1` and any `A, d`, `A * (n + 1)^d / κ^{k_n} → 0`. -/
lemma tendsto_poly_div_kappa_pow_duSuffixLen {κ : ℝ} (hκ : 1 < κ) (A : ℝ) (d : ℕ) :
    Tendsto (fun n : ℕ => A * ((n : ℝ) + 1) ^ d / κ ^ (duSuffixLen n)) atTop (nhds 0) := by
  have hκ_pos : 0 < κ := by linarith
  have hlog_pos : 0 < Real.log κ := Real.log_pos hκ
  have hbase : Tendsto (fun t : ℝ => t ^ (2 * d) * Real.exp (-(Real.log κ) * t)) atTop (nhds 0) := by
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * d)
    have hcomp := h0.comp (tendsto_id.const_mul_atTop hlog_pos)
    have hscale := hcomp.const_mul ((Real.log κ) ^ (2 * d))⁻¹
    rw [mul_zero] at hscale
    refine hscale.congr fun t => ?_
    dsimp only [Function.comp_def, id_eq]
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos hlog_pos (2 * d)).ne', one_mul, neg_mul]
  have hconst : Tendsto (fun t : ℝ => Real.exp (-(Real.log κ) * t)) atTop (nhds 0) := by
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero
    have hcomp := h0.comp (tendsto_id.const_mul_atTop hlog_pos)
    refine hcomp.congr fun t => ?_
    dsimp only [Function.comp_def, id_eq]
    rw [neg_mul]
  have hsum_t : Tendsto (fun t : ℝ => |A| * (2 : ℝ) ^ d * (t ^ (2 * d) * Real.exp (-(Real.log κ) * t) +
      Real.exp (-(Real.log κ) * t))) atTop (nhds 0) := by
    simpa using (hbase.add hconst).const_mul (|A| * (2 : ℝ) ^ d)
  have hsq_atTop : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr
      fun n => by simp [Real.sqrt_eq_rpow]
  have hhi : Tendsto (fun n : ℕ => |A| * (2 : ℝ) ^ d *
      ((Real.sqrt (n : ℝ)) ^ (2 * d) * Real.exp (-(Real.log κ) * Real.sqrt (n : ℝ)) +
        Real.exp (-(Real.log κ) * Real.sqrt (n : ℝ)))) atTop (nhds 0) :=
    hsum_t.comp hsq_atTop
  have hlo : Tendsto (fun n : ℕ => -(|A| * (2 : ℝ) ^ d *
      ((Real.sqrt (n : ℝ)) ^ (2 * d) * Real.exp (-(Real.log κ) * Real.sqrt (n : ℝ)) +
        Real.exp (-(Real.log κ) * Real.sqrt (n : ℝ))))) atTop (nhds 0) := by
    simpa using hhi.neg
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |A * ((n : ℝ) + 1) ^ d / κ ^ (duSuffixLen n)| ≤
        |A| * (2 : ℝ) ^ d * ((Real.sqrt (n : ℝ)) ^ (2 * d) * Real.exp (-(Real.log κ) * Real.sqrt (n : ℝ)) +
          Real.exp (-(Real.log κ) * Real.sqrt (n : ℝ))) := by
    intro n _
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hsq_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR
    have hpoly : ((n : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * ((Real.sqrt (n : ℝ)) ^ (2 * d) + 1) := by
      have hmax : (n : ℝ) + 1 ≤ 2 * max (n : ℝ) 1 := by
        have h1 := le_max_left (n : ℝ) 1
        have h2 := le_max_right (n : ℝ) 1
        linarith
      have hpow1 : ((n : ℝ) + 1) ^ d ≤ (2 * max (n : ℝ) 1) ^ d :=
        pow_le_pow_left₀ (by positivity) hmax d
      rw [mul_pow] at hpow1
      have hmax_pow : (max (n : ℝ) 1) ^ d ≤ (Real.sqrt (n : ℝ)) ^ (2 * d) + 1 := by
        rcases le_total (n : ℝ) 1 with hle | hge
        · rw [max_eq_right hle, one_pow]
          have : 0 ≤ (Real.sqrt (n : ℝ)) ^ (2 * d) := pow_nonneg hsq_nn _
          linarith
        · rw [max_eq_left hge, pow_mul, hsq_sq]
          linarith
      exact hpow1.trans (mul_le_mul_of_nonneg_left hmax_pow (by positivity))
    have hκ_ge : Real.exp (Real.log κ * Real.sqrt (n : ℝ)) ≤ κ ^ (duSuffixLen n) := by
      have h1 : κ ^ (duSuffixLen n) = Real.exp (Real.log κ * (duSuffixLen n : ℝ)) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log hκ_pos]
      rw [h1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hlog_pos.le)
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) d),
      abs_of_pos (pow_pos hκ_pos (duSuffixLen n))]
    have hinv : (κ ^ (duSuffixLen n))⁻¹ ≤ Real.exp (-(Real.log κ) * Real.sqrt (n : ℝ)) := by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hκ_ge
    calc |A| * ((n : ℝ) + 1) ^ d / κ ^ (duSuffixLen n)
        = |A| * ((n : ℝ) + 1) ^ d * (κ ^ (duSuffixLen n))⁻¹ := div_eq_mul_inv _ _
      _ ≤ |A| * ((2 : ℝ) ^ d * ((Real.sqrt (n : ℝ)) ^ (2 * d) + 1)) *
            Real.exp (-(Real.log κ) * Real.sqrt (n : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpoly (abs_nonneg A)) hinv (by positivity)
          positivity
      _ = |A| * (2 : ℝ) ^ d * ((Real.sqrt (n : ℝ)) ^ (2 * d) * Real.exp (-(Real.log κ) * Real.sqrt (n : ℝ)) +
            Real.exp (-(Real.log κ) * Real.sqrt (n : ℝ))) := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (abs_le.mp (hbound n hn)).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (abs_le.mp (hbound n hn)).2

lemma tendsto_log_poly_div_n (C : ℝ) (hC : 0 < C) (d : ℕ) :
    Tendsto (fun n : ℕ => Real.log (C * ((n : ℝ) + 1) ^ d) / (n : ℝ)) atTop (nhds 0) := by
  have hrew : (fun n : ℕ => Real.log (C * ((n : ℝ) + 1) ^ d) / (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => Real.log C / (n : ℝ) + (d : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.log_mul hC.ne' (pow_pos hp d).ne', Real.log_pow]
    ring
  rw [tendsto_congr' hrew]
  have h1 : Tendsto (fun n : ℕ => Real.log C / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
    have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp := hlog_div.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hrat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
      have heq : (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) =ᶠ[atTop] (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        field_simp [hnR.ne']
      rw [tendsto_congr' heq]
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa using hadd
    have hmul := hcomp.mul hrat
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [Function.comp_def]
    field_simp [hp.ne']
  simpa using h1.add (h2.const_mul (d : ℝ))

end BasicBoundsAndSchedule

/-! ### 2. Low-Target Branch (`b ≤ B_- + e`, Catch #3) -/

section LowTargetBranch

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- When `(b : ℝ) ≤ B_- + e`, the `CQ` fixed-list + zero-error suffix code
    (`TrackC.ListCoding.eventually_expMaxReal_ge_of_pos`) immediately achieves
    `expMaxReal W n (exactMsgCount n (R0 W)) ≥ b - 4 * e - δ` (in fact `≥ b - e - δ`)
    with zero root pruning. -/
theorem restore_DU_low_target (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) {b : ℚ} (hb_low : (b : ℝ) ≤ (P.B_minus : ℝ) + (e : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop,
      (b : ℝ) - 4 * (e : ℝ) - δ ≤ expMaxReal W n (exactMsgCount n (R0 W)) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  have hR0 : 0 ≤ R0 W := R0_nonneg W
  have hM : ∀ n, 1 ≤ exactMsgCount n (R0 W) := fun n => exactMsgCount_pos n (R0 W)
  have hlim : Filter.limsup
      (fun n : ℕ => ENNReal.ofReal (Real.log (exactMsgCount n (R0 W) : ℝ) / (n : ℝ))) atTop ≤
      ENNReal.ofReal (R0 W) := by
    have htend : Tendsto (fun n : ℕ => Real.log (exactMsgCount n (R0 W) : ℝ) / (n : ℝ))
        atTop (nhds (R0 W)) := by
      have hhi : Tendsto (fun n : ℕ => R0 W + Real.log 2 / (n : ℝ)) atTop (nhds (R0 W)) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have h1 : Real.exp ((n : ℝ) * R0 W) ≤ (exactMsgCount n (R0 W) : ℝ) := Nat.le_ceil _
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rw [Real.log_exp] at h2
        rw [le_div_iff₀ hnR]
        linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hexp1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R0 W) :=
          Real.one_le_exp (mul_nonneg hnR.le hR0)
        have h1 : (exactMsgCount n (R0 W) : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R0 W) := by
          unfold exactMsgCount
          linarith [Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R0 W)).le]
        have hMpos : (0 : ℝ) < (exactMsgCount n (R0 W) : ℝ) :=
          Nat.cast_pos.mpr (exactMsgCount_pos n (R0 W))
        have h2 := Real.log_le_log hMpos h1
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
        rw [div_le_iff₀ hnR, add_mul, div_mul_cancel₀ _ hnR.ne']
        linarith
    have htendE : Tendsto
        (fun n : ℕ => ENNReal.ofReal (Real.log (exactMsgCount n (R0 W) : ℝ) / (n : ℝ)))
        atTop (nhds (ENNReal.ofReal (R0 W))) :=
      (ENNReal.continuous_ofReal.tendsto (R0 W)).comp htend
    rw [htendE.limsup_eq]
  have hpos := optMaxErr_exactMsgCount_pos_eventually_du W hκ
  have ht : (b : ℝ) - 4 * (e : ℝ) - δ < spherePackingReal W (R0 W) := by
    linarith [P.hB_le]
  exact TrackC.eventually_expMaxReal_ge_of_pos W hr le_rfl (fun n => exactMsgCount n (R0 W))
    hM hlim hpos ht

end LowTargetBranch

/-! ### 3. Multi-Block Joint-Type Change-of-Measure Lemma (`DU` §6) -/

section BlockTypeChangeOfMeasure

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Slice of an output prefix `y : Fin (duBnd H n j) → Y` on segment `r : Fin j`. -/
noncomputable def blockSlice {H n j : ℕ} (y : Fin (duBnd H n j) → Y) (r : Fin j) :
    Fin (duBlkLen H n r.1) → Y :=
  fun s => y ⟨duBnd H n r.1 + s.1, by
    have hs := s.2
    have heq := duBlkLen_add_eq H n r.1
    have hle : duBnd H n (r.1 + 1) ≤ duBnd H n j := duBnd_mono H n r.2
    omega⟩

/-- Prefix of `y : Fin (duBnd H n j) → Y` up to boundary `r ≤ j`. -/
noncomputable def prefixToBnd {H n j : ℕ} (y : Fin (duBnd H n j) → Y) (r : ℕ) (hr : r ≤ j) :
    Fin (duBnd H n r) → Y :=
  fun u => y ⟨u.1, lt_of_lt_of_le u.2 (duBnd_mono H n hr)⟩

/-- Induced length-`N_r` feedback encoder on segment `r` given fixed earlier outputs `yPre`. -/
noncomputable def segEncoder {H n M : ℕ} (hH : 0 < H) (enc : FeedbackEncoder X Y n M)
    (r : ℕ) (hr : r < H) (yPre : Fin (duBnd H n r) → Y) :
    FeedbackEncoder X Y (duBlkLen H n r) M where
  encode s m blkPref :=
    enc.encode ⟨duBnd H n r + s.1, by
      have hs := s.2
      have heq := duBlkLen_add_eq H n r
      have hle := duBnd_le_n H n (r + 1) hH hr
      omega⟩ m (fun u =>
        if hu : u.1 < duBnd H n r then yPre ⟨u.1, hu⟩
        else blkPref ⟨u.1 - duBnd H n r, by
          have hu2 : u.1 < duBnd H n r + s.1 := u.2
          omega⟩)

/-- Realized input sequence of `enc` on segment `r` for message `m` along `y`. -/
noncomputable def blockInputs {H n j M : ℕ} (hH : 0 < H) (hj : j ≤ H) (enc : FeedbackEncoder X Y n M)
    (m : Fin M) (y : Fin (duBnd H n j) → Y) (r : Fin j) : Fin (duBlkLen H n r.1) → X :=
  fun s => (segEncoder hH enc r.1 (lt_of_lt_of_le r.2 hj) (prefixToBnd y r.1 r.2.le)).encode
    s m (prefixOf (blockSlice y r) s)

omit [Fintype X] [Fintype Y] in
lemma blockInputs_eq_enc {H n j M : ℕ} (hH : 0 < H) (hj : j ≤ H) (enc : FeedbackEncoder X Y n M)
    (m : Fin M) (y : Fin (duBnd H n j) → Y) (r : Fin j) (s : Fin (duBlkLen H n r.1)) :
    blockInputs hH hj enc m y r s =
      enc.encode ⟨duBnd H n r.1 + s.1, by
        have hs := s.2; have heq := duBlkLen_add_eq H n r.1
        have hle := duBnd_le_n H n (r.1 + 1) hH (lt_of_lt_of_le r.2 hj); omega⟩
        m (fun u => y ⟨u.1, by
          have hu : u.1 < duBnd H n r.1 + s.1 := u.2
          have _ := s.2; have heq := duBlkLen_add_eq H n r.1
          have hle : duBnd H n (r.1 + 1) ≤ duBnd H n j := duBnd_mono H n r.2; omega⟩) := by
  dsimp only [blockInputs, segEncoder, prefixToBnd, blockSlice, prefixOf]
  congr 1
  funext u
  split_ifs with hu
  · rfl
  · congr 1
    exact Fin.ext (by dsimp; omega)

/-- Empirical joint type of `(m, y)` on segment `r : Fin j`. -/
noncomputable def blockEmpJointType {H n j M : ℕ} (hs : duValidSched H n) (hj : j ≤ H)
    (enc : FeedbackEncoder X Y n M) (m : Fin M) (y : Fin (duBnd H n j) → Y) (r : Fin j) :
    Simplex (X × Y) :=
  empJointType (duBlkLen_pos (j := r.1) hs) (blockInputs hs.1 hj enc m y r) (blockSlice y r)

/-- Weighted sum `∑_{r < j} N_r * I_W(ζ_r)` across segments `0, ..., j - 1`. -/
noncomputable def blockCondDivSum (W : DMC X Y) {H n j M : ℕ} (hs : duValidSched H n) (hj : j ≤ H)
    (enc : FeedbackEncoder X Y n M) (m : Fin M) (y : Fin (duBnd H n j) → Y) : ℝ :=
  ∑ r : Fin j, (duBlkLen H n r.1 : ℝ) * jointCondDiv W (blockEmpJointType hs hj enc m y r)

/-- Exact factorization of `prefixProb W enc m (duBnd H n j) y` across segments `0, ..., j - 1`. -/
lemma prefixProb_duBnd_eq_prod (W : DMC X Y) {H n M : ℕ} (hH : 0 < H)
    (enc : FeedbackEncoder X Y n M) (m : Fin M) :
    ∀ (j : ℕ) (hj : j ≤ H) (y : Fin (duBnd H n j) → Y),
      prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hH hj) y =
        ∏ r : Fin j, pathProb W
          (segEncoder hH enc r.1 (lt_of_lt_of_le r.2 hj) (prefixToBnd y r.1 r.2.le))
          m (blockSlice y r)
  | 0, _, y => by
    unfold prefixProb
    have h0 : duBnd H n 0 = 0 := duBnd_zero H n
    have hemp : (Finset.univ : Finset (Fin (duBnd H n 0))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s
      have hs := s.2
      omega
    rw [hemp, Finset.prod_empty, Fin.prod_univ_zero]
  | j + 1, hj, y => by
    have hj_le : j ≤ H := Nat.le_of_succ_le hj
    rw [Fin.prod_univ_castSucc]
    have hsplit : prefixProb W enc m (duBnd H n (j + 1)) (duBnd_le_n H n (j + 1) hH hj) y =
        prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hH hj_le) (prefixToBnd y j (Nat.le_succ j)) *
        pathProb W (segEncoder hH enc j hj (prefixToBnd y j (Nat.le_succ j))) m
          (blockSlice y (Fin.last j)) := by
      unfold prefixProb pathProb
      have hadd := duBlkLen_add_eq H n j
      let eIdx : Fin (duBnd H n j) ⊕ Fin (duBlkLen H n j) ≃ Fin (duBnd H n (j + 1)) :=
        { toFun := fun s => match s with
            | Sum.inl u => ⟨u.1, lt_of_lt_of_le u.2 (duBnd_mono H n (Nat.le_succ j))⟩
            | Sum.inr v => ⟨duBnd H n j + v.1, by omega⟩
          invFun := fun t =>
            if ht : t.1 < duBnd H n j then Sum.inl ⟨t.1, ht⟩
            else Sum.inr ⟨t.1 - duBnd H n j, by omega⟩
          left_inv := fun s => by
            cases s with
            | inl u => simp [u.2]
            | inr v =>
              have hnot : ¬ (duBnd H n j + v.1 < duBnd H n j) := by omega
              simp only [hnot, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
          right_inv := fun t => by
            dsimp only
            split_ifs with ht
            · rfl
            · exact Fin.ext (by dsimp; omega) }
      rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun u _ => rfl) (Finset.prod_congr rfl fun v _ => ?_)
      have hEq := blockInputs_eq_enc hH hj enc m y (Fin.last j) v
      change W.prob _ (blockSlice y (Fin.last j) v) =
        W.prob (blockInputs hH hj enc m y (Fin.last j) v) (blockSlice y (Fin.last j) v)
      rw [hEq]
      rfl
    rw [hsplit, prefixProb_duBnd_eq_prod W hH enc m j hj_le (prefixToBnd y j (Nat.le_succ j))]
    congr 1

/-- **Multi-block joint-type change-of-measure bound (`DU` §6)**:
    for any causal encoder `enc`, fixed message `m`, boundary `j ≤ H`, predicate `E` on `y^{t_j}`,
    and lower bound `L_bound` on `∑_{r < j} N_r * I_W(ζ_r)` over all compatible `y ∈ E`,
    `∑_{y : E y} prefixProb W enc m (t_j) y ≤ (n + 1)^{j |X| |Y|} * exp(-L_bound)`. -/
theorem sum_prefixProb_le_typeCount_mul_exp (W : DMC X Y) {H n j M : ℕ}
    (hs : duValidSched H n) (hj : j ≤ H)
    (enc : FeedbackEncoder X Y n M) (m : Fin M)
    (E : (Fin (duBnd H n j) → Y) → Prop) (L_bound : ℝ)
    (hL : ∀ y : Fin (duBnd H n j) → Y, E y →
      0 < prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y →
      L_bound ≤ blockCondDivSum W hs hj enc m y) :
    letI := Classical.decPred E
    (∑ y : Fin (duBnd H n j) → Y,
      if E y then prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y else 0) ≤
    ((n : ℝ) + 1) ^ (j * Fintype.card X * Fintype.card Y) * Real.exp (-L_bound) := by
  classical
  let Tab := Fin j → (X × Y → Fin (n + 1))
  let tabOf : (Fin (duBnd H n j) → Y) → Tab := fun y r p =>
    ⟨jointCount (blockInputs hs.1 hj enc m y r) (blockSlice y r) p,
      Nat.lt_succ_of_le ((jointCount_le _ _ _).trans (duBlkLen_le_n hs.1 (lt_of_lt_of_le r.2 hj)))⟩
  have hcard_Tab : (Fintype.card Tab : ℝ) = ((n : ℝ) + 1) ^ (j * Fintype.card X * Fintype.card Y) := by
    have hnat : Fintype.card Tab = (n + 1) ^ (j * Fintype.card X * Fintype.card Y) := by
      dsimp only [Tab]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_prod, ← pow_mul]
      congr 1; ring
    rw [hnat]
    push_cast
    rfl
  have hpart : (∑ y : Fin (duBnd H n j) → Y,
        if E y then prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y else 0) =
      ∑ T : Tab, ∑ y ∈ Finset.univ.filter (fun y => tabOf y = T),
        if E y then prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y else 0 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := tabOf)
      (fun _ _ => Finset.mem_univ _) _
  rw [hpart]
  have hperT : ∀ T : Tab,
      (∑ y ∈ Finset.univ.filter (fun y => tabOf y = T),
        if E y then prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y else 0) ≤
      Real.exp (-L_bound) := by
    intro T
    by_cases hex : ∃ y₀ : Fin (duBnd H n j) → Y, tabOf y₀ = T ∧ E y₀ ∧
        0 < prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y₀
    · obtain ⟨y₀, hy₀T, hy₀E, hy₀pos⟩ := hex
      let ζOf : (r : Fin j) → (X × Y → ℝ) := fun r p =>
        ((T r p).1 : ℝ) / (duBlkLen H n r.1 : ℝ)
      have hζ_match : ∀ (y : Fin (duBnd H n j) → Y) (r : Fin j), tabOf y = T →
          (blockEmpJointType hs hj enc m y r).val = ζOf r := by
        intro y r hyT
        funext p
        have hp : (tabOf y r p).1 = (T r p).1 := congrArg Fin.val (congrFun (congrFun hyT r) p)
        unfold blockEmpJointType empJointType ζOf
        dsimp only
        rw [← hp]
      let V : (t : Fin (duBnd H n j)) → X → Y → ℝ := fun t x a =>
        have ht_lt : t.1 < n - duSuffixLen n :=
          lt_of_lt_of_le t.2 (duBnd_le_sub H n j hs.1 hj)
        let r := duBlockOfStep hs t.1 ht_lt
        if hr : r.1 < j then typeAuxKernel W (ζOf ⟨r.1, hr⟩) x a else W.prob x a
      have hV_nn : ∀ t x a, 0 ≤ V t x a := by
        intro t x a
        dsimp only [V]
        split_ifs with hr
        · exact typeAuxKernel_nonneg W (fun p => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) x a
        · exact W.nonneg x a
      have hV_sum : ∀ t x, ∑ a : Y, V t x a = 1 := by
        intro t x
        dsimp only [V]
        split_ifs with hr
        · exact typeAuxKernel_row_sum W (ζOf ⟨_, hr⟩) x
        · exact W.row_sum x
      let auxProb : (Fin (duBnd H n j) → Y) → ℝ := fun y =>
        ∏ t : Fin (duBnd H n j),
          V t (enc.encode ⟨t.1, lt_of_lt_of_le t.2 (duBnd_le_n H n j hs.1 hj)⟩ m
            (fun u => y ⟨u.1, lt_trans u.2 t.2⟩)) (y t)
      have haux_nn : ∀ y, 0 ≤ auxProb y := fun y => Finset.prod_nonneg fun t _ => hV_nn t _ _
      have haux_sum : ∑ y : Fin (duBnd H n j) → Y, auxProb y = 1 :=
        causal_kernel_sum_one (duBnd H n j) V hV_sum
          (fun t pref => enc.encode ⟨t.1, lt_of_lt_of_le t.2 (duBnd_le_n H n j hs.1 hj)⟩ m pref)
      have hdiv_ge : L_bound ≤ ∑ r : Fin j, (duBlkLen H n r.1 : ℝ) * jointCondDiv W (ζOf r) := by
        have h0 := hL y₀ hy₀E hy₀pos
        unfold blockCondDivSum at h0
        have hEq : (∑ r : Fin j, (duBlkLen H n r.1 : ℝ) *
            jointCondDiv W (blockEmpJointType hs hj enc m y₀ r)) =
            ∑ r : Fin j, (duBlkLen H n r.1 : ℝ) * jointCondDiv W (ζOf r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hζ_match y₀ r hy₀T]
        rwa [hEq] at h0
      have hpt : ∀ y ∈ Finset.univ.filter (fun y => tabOf y = T),
          (if E y then prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y else 0) ≤
          auxProb y * Real.exp (-L_bound) := by
        intro y hy
        have hyT : tabOf y = T := (Finset.mem_filter.mp hy).2
        split_ifs with hEy
        · rcases eq_or_lt_of_le (prefixProb_nonneg W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y) with h0 | hpos
          · rw [← h0]; exact mul_nonneg (haux_nn y) (Real.exp_pos _).le
          · have hfac_W := prefixProb_duBnd_eq_prod W hs.1 enc m j hj y
            have hblk_pos : ∀ r : Fin j, 0 < pathProb W
                (segEncoder hs.1 enc r.1 (lt_of_lt_of_le r.2 hj) (prefixToBnd y r.1 r.2.le))
                m (blockSlice y r) := by
              intro r
              by_contra hnot
              have h0 : pathProb W
                  (segEncoder hs.1 enc r.1 (lt_of_lt_of_le r.2 hj) (prefixToBnd y r.1 r.2.le))
                  m (blockSlice y r) = 0 :=
                le_antisymm (not_lt.mp hnot) (pathProb_nonneg W _ m _)
              rw [hfac_W, Finset.prod_eq_zero (Finset.mem_univ r) h0] at hpos
              exact lt_irrefl 0 hpos
            have hblk_id : ∀ r : Fin j,
                pathProb W (segEncoder hs.1 enc r.1 (lt_of_lt_of_le r.2 hj) (prefixToBnd y r.1 r.2.le))
                  m (blockSlice y r) =
                (∏ s : Fin (duBlkLen H n r.1),
                  typeAuxKernel W (ζOf r) (blockInputs hs.1 hj enc m y r s) (blockSlice y r s)) *
                Real.exp (-(duBlkLen H n r.1 : ℝ) * jointCondDiv W (ζOf r)) := by
              intro r
              have hid := pathProb_eq_typeAuxProb_mul_exp_neg_jointCondDiv W
                (duBlkLen_pos (j := r.1) hs)
                (segEncoder hs.1 enc r.1 (lt_of_lt_of_le r.2 hj) (prefixToBnd y r.1 r.2.le))
                m (blockSlice y r) (hblk_pos r)
              dsimp only at hid
              have hζr : (encJointType (duBlkLen_pos (j := r.1) hs)
                  (segEncoder hs.1 enc r.1 (lt_of_lt_of_le r.2 hj) (prefixToBnd y r.1 r.2.le))
                  m (blockSlice y r)).val = ζOf r := hζ_match y r hyT
              simpa only [hζr, blockInputs] using hid
            have hfac_aux : auxProb y =
                ∏ r : Fin j, ∏ s : Fin (duBlkLen H n r.1),
                  typeAuxKernel W (ζOf r) (blockInputs hs.1 hj enc m y r s) (blockSlice y r s) := by
              let eBlk : (Σ r : Fin j, Fin (duBlkLen H n r.1)) ≃ Fin (duBnd H n j) :=
                { toFun := fun ⟨r, s⟩ => ⟨duBnd H n r.1 + s.1, by
                    have hs2 := s.2; have heq := duBlkLen_add_eq H n r.1
                    have hle : duBnd H n (r.1 + 1) ≤ duBnd H n j := duBnd_mono H n r.2; omega⟩
                  invFun := fun t =>
                    have ht_lt : t.1 < n - duSuffixLen n :=
                      lt_of_lt_of_le t.2 (duBnd_le_sub H n j hs.1 hj)
                    let r := duBlockOfStep hs t.1 ht_lt
                    have hspec := duBlockOfStep_spec hs t.1 ht_lt
                    have hr_lt_j : r.1 < j := by
                      by_contra hge
                      push Not at hge
                      have hle : duBnd H n j ≤ duBnd H n r.1 := duBnd_mono H n hge
                      have ht2 := t.2
                      have hlo : duBnd H n r.1 ≤ t.1 := hspec.1
                      omega
                    ⟨⟨r.1, hr_lt_j⟩, ⟨t.1 - duBnd H n r.1, by
                      have heq := duBlkLen_add_eq H n r.1
                      have hlo : duBnd H n r.1 ≤ t.1 := hspec.1
                      have hhi : t.1 < duBnd H n (r.1 + 1) := hspec.2
                      change t.1 - duBnd H n r.1 < duBlkLen H n r.1
                      omega⟩⟩
                  left_inv := fun ⟨r, s⟩ => by
                    dsimp only
                    have hstep_lt : duBnd H n r.1 + s.1 < n - duSuffixLen n := by
                      have hs2 := s.2; have heq := duBlkLen_add_eq H n r.1
                      have hle : duBnd H n (r.1 + 1) ≤ n - duSuffixLen n :=
                        duBnd_le_sub H n (r.1 + 1) hs.1 (Nat.succ_le_of_lt (lt_of_lt_of_le r.2 hj))
                      omega
                    have hblk_eq : duBlockOfStep hs (duBnd H n r.1 + s.1) hstep_lt =
                        ⟨r.1, lt_of_lt_of_le r.2 hj⟩ :=
                      duBlockOfStep_eq_of_bounds hs _ hstep_lt ⟨r.1, lt_of_lt_of_le r.2 hj⟩
                        (Nat.le_add_right _ _) (by
                          have hs2 := s.2; have heq := duBlkLen_add_eq H n r.1
                          change duBnd H n r.1 + s.1 < duBnd H n (r.1 + 1)
                          omega)
                    have hfin_eq : (⟨(duBlockOfStep hs (duBnd H n r.1 + s.1) hstep_lt).1,
                        by rw [hblk_eq]; exact r.2⟩ : Fin j) = r := Fin.ext (by simp [hblk_eq])
                    refine Sigma.ext hfin_eq ?_
                    have hheq : ∀ (r₁ r₂ : Fin j) (hr : r₁ = r₂)
                        (s₁ : Fin (duBlkLen H n r₁.1)) (s₂ : Fin (duBlkLen H n r₂.1)),
                        s₁.1 = s₂.1 → HEq s₁ s₂ := by
                      intro r₁ r₂ hr s₁ s₂ hsEq; subst hr; exact heq_of_eq (Fin.ext hsEq)
                    exact hheq _ r hfin_eq _ s (by simp [hblk_eq])
                  right_inv := fun t => by
                    dsimp only
                    have ht_lt : t.1 < n - duSuffixLen n :=
                      lt_of_lt_of_le t.2 (duBnd_le_sub H n j hs.1 hj)
                    have hspec := duBlockOfStep_spec hs t.1 ht_lt
                    exact Fin.ext (by dsimp; omega) }
              unfold auxProb
              rw [← Equiv.prod_comp eBlk, Fintype.prod_sigma]
              refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun s _ => ?_
              have hstep_lt : duBnd H n r.1 + s.1 < n - duSuffixLen n := by
                have hs2 := s.2; have heq := duBlkLen_add_eq H n r.1
                have hle : duBnd H n (r.1 + 1) ≤ n - duSuffixLen n :=
                  duBnd_le_sub H n (r.1 + 1) hs.1 (Nat.succ_le_of_lt (lt_of_lt_of_le r.2 hj))
                omega
              have hblk_eq : duBlockOfStep hs (duBnd H n r.1 + s.1) hstep_lt =
                  ⟨r.1, lt_of_lt_of_le r.2 hj⟩ :=
                duBlockOfStep_eq_of_bounds hs _ hstep_lt ⟨r.1, lt_of_lt_of_le r.2 hj⟩
                  (Nat.le_add_right _ _) (by
                    have hs2 := s.2; have heq := duBlkLen_add_eq H n r.1
                    change duBnd H n r.1 + s.1 < duBnd H n (r.1 + 1)
                    omega)
              have hV_eq : V (eBlk ⟨r, s⟩) = typeAuxKernel W (ζOf r) := by
                funext x a
                dsimp only [V, eBlk, Equiv.coe_fn_mk]
                have hr_lt : (duBlockOfStep hs (duBnd H n r.1 + s.1) hstep_lt).1 < j := by
                  rw [hblk_eq]; exact r.2
                split_ifs with h1
                · have hfin : (⟨(duBlockOfStep hs (duBnd H n r.1 + s.1) hstep_lt).1, h1⟩ : Fin j) = r :=
                    Fin.ext (by simp [hblk_eq])
                  rw [hfin]
                · exact absurd hr_lt h1
              rw [hV_eq, blockInputs_eq_enc hs.1 hj enc m y r s]
              rfl
            have hprefix_eq : prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y =
                auxProb y * Real.exp (-(∑ r : Fin j, (duBlkLen H n r.1 : ℝ) * jointCondDiv W (ζOf r))) := by
              rw [hfac_W]
              simp_rw [hblk_id]
              rw [Finset.prod_mul_distrib, ← hfac_aux, ← Real.exp_sum]
              congr 2
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r _ => by ring
            rw [hprefix_eq]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hdiv_ge)) (haux_nn y)
        · exact mul_nonneg (haux_nn y) (Real.exp_pos _).le
      calc (∑ y ∈ Finset.univ.filter (fun y => tabOf y = T),
              if E y then prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y else 0)
          ≤ ∑ y ∈ Finset.univ.filter (fun y => tabOf y = T), auxProb y * Real.exp (-L_bound) :=
            Finset.sum_le_sum hpt
        _ ≤ ∑ y : Fin (duBnd H n j) → Y, auxProb y * Real.exp (-L_bound) :=
            Finset.sum_le_univ_sum_of_nonneg fun y => mul_nonneg (haux_nn y) (Real.exp_pos _).le
        _ = (∑ y : Fin (duBnd H n j) → Y, auxProb y) * Real.exp (-L_bound) :=
            (Finset.sum_mul _ _ _).symm
        _ = Real.exp (-L_bound) := by rw [haux_sum, one_mul]
    · push Not at hex
      have h0 : (∑ y ∈ Finset.univ.filter (fun y => tabOf y = T),
          if E y then prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        split_ifs with hEy
        · exact le_antisymm (hex y (Finset.mem_filter.mp hy).2 hEy)
            (prefixProb_nonneg W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y)
        · rfl
      rw [h0]
      exact (Real.exp_pos _).le
  calc (∑ T : Tab, ∑ y ∈ Finset.univ.filter (fun y => tabOf y = T),
          if E y then prefixProb W enc m (duBnd H n j) (duBnd_le_n H n j hs.1 hj) y else 0)
      ≤ ∑ _T : Tab, Real.exp (-L_bound) := Finset.sum_le_sum fun T _ => hperT T
    _ = (Fintype.card Tab : ℝ) * Real.exp (-L_bound) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ((n : ℝ) + 1) ^ (j * Fintype.card X * Fintype.card Y) * Real.exp (-L_bound) := by
        rw [hcard_Tab]

end BlockTypeChangeOfMeasure

/-! ### 4. List Packing, `U⁰` Rounding Step, and `DSFinsetRule` Wrapper -/

section PackAndDSWrapper

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- Union of a list of finsets. -/
def finsetUnionList {ι : Type*} [DecidableEq ι] : List (Finset ι) → Finset ι
  | [] => ∅
  | s :: rest => s ∪ finsetUnionList rest

lemma mem_finsetUnionList {ι : Type*} [DecidableEq ι] {x : ι} :
    ∀ {L : List (Finset ι)}, x ∈ finsetUnionList L ↔ ∃ s ∈ L, x ∈ s
  | [] => by simp [finsetUnionList]
  | s :: rest => by
    simp only [finsetUnionList, Finset.mem_union, List.mem_cons, exists_eq_or_imp,
      mem_finsetUnionList]

lemma finsetUnionList_append {ι : Type*} [DecidableEq ι] (L₁ L₂ : List (Finset ι)) :
    finsetUnionList (L₁ ++ L₂) = finsetUnionList L₁ ∪ finsetUnionList L₂ := by
  induction L₁ with
  | nil => simp [finsetUnionList]
  | cons s rest ih => simp [finsetUnionList, ih, Finset.union_assoc]

lemma finsetUnionList_subset {ι : Type*} [DecidableEq ι] {L : List (Finset ι)} {T : Finset ι}
    (h : ∀ s ∈ L, s ⊆ T) : finsetUnionList L ⊆ T := by
  intro x hx
  obtain ⟨s, hsL, hxs⟩ := mem_finsetUnionList.mp hx
  exact h s hsL hxs

lemma disjoint_finsetUnionList_left {ι : Type*} [DecidableEq ι] {L : List (Finset ι)} {T : Finset ι} :
    Disjoint (finsetUnionList L) T ↔ ∀ s ∈ L, Disjoint s T := by
  rw [Finset.disjoint_left]
  constructor
  · intro h s hsL
    rw [Finset.disjoint_left]
    intro x hxs
    exact h (mem_finsetUnionList.mpr ⟨s, hsL, hxs⟩)
  · intro h x hx
    obtain ⟨s, hsL, hxs⟩ := mem_finsetUnionList.mp hx
    exact Finset.disjoint_left.mp (h s hsL) hxs

lemma disjoint_finsetUnionList_right {ι : Type*} [DecidableEq ι] {T : Finset ι} {L : List (Finset ι)} :
    Disjoint T (finsetUnionList L) ↔ ∀ s ∈ L, Disjoint T s := by
  simpa [disjoint_comm] using disjoint_finsetUnionList_left (L := L) (T := T)

lemma card_finsetUnionList_le {ι : Type*} [DecidableEq ι] :
    ∀ (L : List (Finset ι)), (finsetUnionList L).card ≤ (L.map Finset.card).sum
  | [] => by simp [finsetUnionList]
  | s :: rest => by
    simp only [finsetUnionList, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le s _).trans (Nat.add_le_add_left (card_finsetUnionList_le rest) _)

lemma card_finsetUnionList_real_le {ι : Type*} [DecidableEq ι] (L : List (Finset ι)) :
    ((finsetUnionList L).card : ℝ) ≤ (L.map fun s => (s.card : ℝ)).sum := by
  have hcast : (((L.map Finset.card).sum : ℕ) : ℝ) = (L.map fun s => (s.card : ℝ)).sum := by
    induction L with
    | nil => simp
    | cons s rest ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add]; rw [ih]
  rw [← hcast]
  exact Nat.cast_le.mpr (card_finsetUnionList_le L)

lemma finsetUnionList_filter_union_not {α ι : Type*} [DecidableEq ι]
    (L : List (α × Finset ι)) (p : α → Bool) :
    finsetUnionList ((L.filter fun x => p x.1).map Prod.snd) ∪
      finsetUnionList ((L.filter fun x => !p x.1).map Prod.snd) =
    finsetUnionList (L.map Prod.snd) := by
  ext m
  simp only [Finset.mem_union, mem_finsetUnionList, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨s, ⟨x, ⟨hxL, _⟩, rfl⟩, hms⟩ | ⟨s, ⟨x, ⟨hxL, _⟩, rfl⟩, hms⟩)
    · exact ⟨x.2, ⟨x, hxL, rfl⟩, hms⟩
    · exact ⟨x.2, ⟨x, hxL, rfl⟩, hms⟩
  · rintro ⟨s, ⟨x, hxL, rfl⟩, hms⟩
    cases hp : p x.1
    · right; exact ⟨x.2, ⟨x, ⟨hxL, by simp [hp]⟩, rfl⟩, hms⟩
    · left; exact ⟨x.2, ⟨x, ⟨hxL, hp⟩, rfl⟩, hms⟩

lemma disjoint_finsetUnionList_filter_not {α ι : Type*} [DecidableEq ι]
    {L : List (α × Finset ι)} (hpw : (L.map Prod.snd).Pairwise Disjoint) (p : α → Bool) :
    Disjoint (finsetUnionList ((L.filter fun x => p x.1).map Prod.snd))
      (finsetUnionList ((L.filter fun x => !p x.1).map Prod.snd)) := by
  induction L with
  | nil => simp [finsetUnionList]
  | cons a rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hdisj_a : ∀ s ∈ rest.map Prod.snd, Disjoint a.2 s := hpw.1
    have hdisj_filt : ∀ (q : α → Bool), Disjoint a.2 (finsetUnionList ((rest.filter fun x => q x.1).map Prod.snd)) := by
      intro q
      rw [disjoint_finsetUnionList_right]
      intro s hs
      rw [List.mem_map] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      exact hdisj_a x.2 (List.mem_map_of_mem (List.mem_filter.mp hx).1)
    cases hpa : p a.1
    · simp only [List.filter_cons, hpa, Bool.not_false, ↓reduceIte, List.map_cons, finsetUnionList,
        Finset.disjoint_union_right]
      exact ⟨(hdisj_filt p).symm, ih hpw.2⟩
    · simp only [List.filter_cons, hpa, Bool.not_true, ↓reduceIte, List.map_cons, finsetUnionList,
        Finset.disjoint_union_left]
      exact ⟨hdisj_filt (fun x => !p x), ih hpw.2⟩

lemma pairwise_filter_snd {α ι : Type*} [DecidableEq ι]
    {L : List (α × Finset ι)} (hpw : (L.map Prod.snd).Pairwise Disjoint) (p : α → Bool) :
    ((L.filter fun x => p x.1).map Prod.snd).Pairwise Disjoint := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hpw
    cases hpa : p a.1
    · simp only [List.filter_cons, hpa]
      exact ih hpw.2
    · simp only [List.filter_cons, hpa, ↓reduceIte, List.map_cons, List.pairwise_cons]
      refine ⟨fun s hs => ?_, ih hpw.2⟩
      rw [List.mem_map] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      exact hpw.1 x.2 (List.mem_map_of_mem (List.mem_filter.mp hx).1)

lemma pairwise_append_of_disjoint {ι : Type*} [DecidableEq ι]
    {L₁ L₂ : List (Finset ι)}
    (h1 : L₁.Pairwise Disjoint) (h2 : L₂.Pairwise Disjoint)
    (h12 : Disjoint (finsetUnionList L₁) (finsetUnionList L₂)) :
    (L₁ ++ L₂).Pairwise Disjoint := by
  rw [List.pairwise_append]
  refine ⟨h1, h2, fun s₁ hs₁ s₂ hs₂ => ?_⟩
  have h := (disjoint_finsetUnionList_left.mp h12) s₁ hs₁
  exact (disjoint_finsetUnionList_right.mp h) s₂ hs₂

/-- Sequential deterministic packer filling a list of labeled capacities from a finset `S`,
    returning packed `(label, subset)` pairs and the unpacked leftover subset (`DU` §2). -/
noncomputable def packList {ι α : Type*} [DecidableEq ι] :
    Finset ι → List (α × ℕ) → List (α × Finset ι) × Finset ι
  | S, [] => ([], S)
  | S, (a, cap) :: rest =>
      let taken : Finset ι :=
        if h : cap ≤ S.card then Classical.choose (Finset.exists_subset_card_eq h) else S
      let res := packList (S \ taken) rest
      ((a, taken) :: res.1, res.2)

lemma packList_fst {ι α : Type*} [DecidableEq ι] :
    ∀ (S : Finset ι) (caps : List (α × ℕ)),
      (packList S caps).1.map Prod.fst = caps.map Prod.fst
  | _, [] => rfl
  | S, (a, cap) :: rest => by
    simp only [packList, List.map_cons]
    exact congrArg (a :: ·) (packList_fst _ rest)

lemma packList_union {ι α : Type*} [DecidableEq ι] :
    ∀ (S : Finset ι) (caps : List (α × ℕ)),
      finsetUnionList ((packList S caps).1.map Prod.snd) ∪ (packList S caps).2 = S
  | S, [] => by simp [packList, finsetUnionList]
  | S, (a, cap) :: rest => by
    dsimp only [packList]
    set taken : Finset ι :=
      if h : cap ≤ S.card then Classical.choose (Finset.exists_subset_card_eq h) else S
    have htaken_sub : taken ⊆ S := by
      dsimp only [taken]
      split_ifs with h
      · exact (Classical.choose_spec (Finset.exists_subset_card_eq h)).1
      · exact Finset.Subset.rfl
    have ih := packList_union (S \ taken) rest
    simp only [List.map_cons, finsetUnionList, Finset.union_assoc]
    rw [ih, Finset.union_sdiff_of_subset htaken_sub]

lemma packList_disjoint_rem {ι α : Type*} [DecidableEq ι] :
    ∀ (S : Finset ι) (caps : List (α × ℕ)),
      Disjoint (finsetUnionList ((packList S caps).1.map Prod.snd)) (packList S caps).2
  | S, [] => by simp [packList, finsetUnionList]
  | S, (a, cap) :: rest => by
    dsimp only [packList]
    set taken : Finset ι :=
      if h : cap ≤ S.card then Classical.choose (Finset.exists_subset_card_eq h) else S
    have ih_d := packList_disjoint_rem (S \ taken) rest
    have ih_u := packList_union (S \ taken) rest
    have hrem_sub : (packList (S \ taken) rest).2 ⊆ S \ taken := fun x hx => by
      rw [← ih_u]; exact Finset.mem_union_right _ hx
    simp only [List.map_cons, finsetUnionList, Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_left.mpr fun x hx h2 => (Finset.mem_sdiff.mp (hrem_sub h2)).2 hx, ih_d⟩

lemma packList_pairwise {ι α : Type*} [DecidableEq ι] :
    ∀ (S : Finset ι) (caps : List (α × ℕ)),
      ((packList S caps).1.map Prod.snd).Pairwise Disjoint
  | S, [] => by simp [packList]
  | S, (a, cap) :: rest => by
    dsimp only [packList]
    set taken : Finset ι :=
      if h : cap ≤ S.card then Classical.choose (Finset.exists_subset_card_eq h) else S
    have ih_pw := packList_pairwise (S \ taken) rest
    have ih_u := packList_union (S \ taken) rest
    have hsub_rest : finsetUnionList ((packList (S \ taken) rest).1.map Prod.snd) ⊆ S \ taken := fun x hx => by
      rw [← ih_u]; exact Finset.mem_union_left _ hx
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨fun s hs => ?_, ih_pw⟩
    have hs_sub : s ⊆ S \ taken := fun x hx => hsub_rest (mem_finsetUnionList.mpr ⟨s, hs, hx⟩)
    exact Finset.disjoint_left.mpr fun x hx h2 => (Finset.mem_sdiff.mp (hs_sub h2)).2 hx

lemma packList_cap_le {ι α : Type*} [DecidableEq ι] (capFn : α → ℕ) :
    ∀ (S : Finset ι) (labels : List α) (p : α × Finset ι),
      p ∈ (packList S (labels.map fun a => (a, capFn a))).1 → p.2.card ≤ capFn p.1
  | _, [], _, hp => by simp [packList] at hp
  | S, a :: rest, p, hp => by
    simp only [List.map_cons, packList, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · dsimp only
      split_ifs with h
      · exact le_of_eq (Classical.choose_spec (Finset.exists_subset_card_eq h)).2
      · omega
    · exact packList_cap_le capFn _ rest p hp'

lemma packList_empty_rem {ι α : Type*} [DecidableEq ι] :
    ∀ (caps : List (α × ℕ)), (packList (∅ : Finset ι) caps).2 = ∅
  | [] => rfl
  | (a, cap) :: rest => by
    dsimp only [packList]
    have hsub : (∅ : Finset ι) \ (if h : cap ≤ (∅ : Finset ι).card then
        Classical.choose (Finset.exists_subset_card_eq h) else ∅) = ∅ := Finset.empty_sdiff _
    rw [hsub]
    exact packList_empty_rem rest

lemma packList_rem_card_le {ι α : Type*} [DecidableEq ι] :
    ∀ (S : Finset ι) (caps : List (α × ℕ)),
      (packList S caps).2.card ≤ S.card - (caps.map Prod.snd).sum
  | S, [] => by simp [packList]
  | S, (a, cap) :: rest => by
    dsimp only [packList]
    simp only [List.map_cons, List.sum_cons]
    split_ifs with h
    · set taken := Classical.choose (Finset.exists_subset_card_eq h)
      have hspec := Classical.choose_spec (Finset.exists_subset_card_eq h)
      have hcard_sdiff : (S \ taken).card = S.card - cap := by
        rw [Finset.card_sdiff_of_subset hspec.1, hspec.2]
      have ih := packList_rem_card_le (S \ taken) rest
      rw [hcard_sdiff, Nat.sub_sub] at ih
      exact ih
    · rw [Finset.sdiff_self, packList_empty_rem, Finset.card_empty]
      exact Nat.zero_le _

lemma packList_rem_card_real_le {ι α : Type*} [DecidableEq ι]
    (S : Finset ι) (caps : List (α × ℕ)) {R : ℝ} (hR0 : 0 ≤ R)
    (hdiff : (S.card : ℝ) - ((caps.map Prod.snd).sum : ℝ) ≤ R) :
    ((packList S caps).2.card : ℝ) ≤ R := by
  have hnat := packList_rem_card_le S caps
  by_cases hle : (caps.map Prod.snd).sum ≤ S.card
  · have hcast : ((S.card - (caps.map Prod.snd).sum : ℕ) : ℝ) =
        (S.card : ℝ) - ((caps.map Prod.snd).sum : ℝ) := Nat.cast_sub hle
    have hR : ((packList S caps).2.card : ℝ) ≤ ((S.card - (caps.map Prod.snd).sum : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    linarith
  · have h0 : S.card - (caps.map Prod.snd).sum = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    rw [h0] at hnat
    have hrem0 : (packList S caps).2.card = 0 := Nat.eq_zero_of_le_zero hnat
    rw [hrem0, Nat.cast_zero]
    exact hR0

/-! #### One-Step `U⁰` Rounding for Permanent Protection (`DU` §1) -/

/-- One-step survival set of permanent protection `S` under `roundAlloc S U0` after observing `y`. -/
noncomputable def u0StepNext (W : DMC X Y) (U0 : Simplex X) {M : ℕ}
    (S : Finset (Fin M)) (y : Y) : Finset (Fin M) := by
  classical
  exact S.filter fun m => 0 < W.prob (roundAlloc S U0 m) y

lemma u0StepNext_subset (W : DMC X Y) (U0 : Simplex X) {M : ℕ}
    (S : Finset (Fin M)) (y : Y) : u0StepNext W U0 S y ⊆ S := by
  classical
  exact Finset.filter_subset _ S

lemma u0StepNext_card_le (W : DMC X Y) {U0 : Simplex X} (hU0 : U0 ∈ optInputDists W)
    {M : ℕ} (S : Finset (Fin M)) (y : Y) :
    ((u0StepNext W U0 S y).card : ℝ) ≤ (S.card : ℝ) / kappa W + (Fintype.card X : ℝ) := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise (s := u0StepNext W U0 S y)
    (t := Finset.univ) (f := roundAlloc S U0) (fun _ _ => Finset.mem_univ _)
  have hcast : ((u0StepNext W U0 S y).card : ℝ) =
      ∑ x : X, (((u0StepNext W U0 S y).filter fun m => roundAlloc S U0 m = x).card : ℝ) := by
    rw [hfib, Nat.cast_sum]
  rw [hcast]
  have hterm : ∀ x : X,
      (((u0StepNext W U0 S y).filter fun m => roundAlloc S U0 m = x).card : ℝ) ≤
        (if 0 < W.prob x y then (S.card : ℝ) * U0 x else 0) + 1 := by
    intro x
    by_cases hWp : 0 < W.prob x y
    · simp only [hWp, ↓reduceIte]
      have hsub : ((u0StepNext W U0 S y).filter fun m => roundAlloc S U0 m = x) ⊆
          S.filter fun m => roundAlloc S U0 m = x :=
        Finset.filter_subset_filter _ (u0StepNext_subset W U0 S y)
      have hle1 : (((u0StepNext W U0 S y).filter fun m => roundAlloc S U0 m = x).card : ℝ) ≤
          ((S.filter fun m => roundAlloc S U0 m = x).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hbd := (abs_le.mp (roundAlloc_card_sub_le_one S U0 x)).2
      linarith
    · simp only [hWp, ↓reduceIte, zero_add]
      have hemp : ((u0StepNext W U0 S y).filter fun m => roundAlloc S U0 m = x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        have ⟨hm1, hmx⟩ := Finset.mem_filter.mp hm
        have hpos := (Finset.mem_filter.mp hm1).2
        rw [hmx] at hpos
        exact hWp hpos
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact zero_le_one
  calc ∑ x : X, (((u0StepNext W U0 S y).filter fun m => roundAlloc S U0 m = x).card : ℝ)
      ≤ ∑ x : X, ((if 0 < W.prob x y then (S.card : ℝ) * U0 x else 0) + 1) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = (S.card : ℝ) * colLoad W U0 y + (Fintype.card X : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        congr 1
        unfold colLoad
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    _ ≤ (S.card : ℝ) * (1 / kappa W) + (Fintype.card X : ℝ) := by
        have hcol := hU0 y
        linarith [mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg (α := ℝ) S.card)]
    _ = (S.card : ℝ) / kappa W + (Fintype.card X : ℝ) := by ring

lemma u0StepNext_norm_le (W : DMC X Y) {U0 : Simplex X} (hU0 : U0 ∈ optInputDists W)
    {M q k : ℕ} (hq : 1 ≤ q) (hk : k ≤ q - 1) (S : Finset (Fin M)) (y : Y) :
    ((u0StepNext W U0 S y).card : ℝ) / (kappa W) ^ (q - 1) ≤
      (S.card : ℝ) / (kappa W) ^ q + (Fintype.card X : ℝ) / (kappa W) ^ k := by
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ1 : 1 ≤ kappa W := one_le_kappa W
  have hpow_pos : 0 < (kappa W) ^ (q - 1) := pow_pos hκ_pos _
  have h1 := div_le_div_of_nonneg_right (u0StepNext_card_le W hU0 S y) hpow_pos.le
  rw [add_div] at h1
  have hpow_eq : kappa W * (kappa W) ^ (q - 1) = (kappa W) ^ q := by
    rw [← pow_succ', Nat.sub_add_cancel hq]
  have hfirst : (S.card : ℝ) / kappa W / (kappa W) ^ (q - 1) = (S.card : ℝ) / (kappa W) ^ q := by
    rw [div_div, hpow_eq]
  have hsec : (Fintype.card X : ℝ) / (kappa W) ^ (q - 1) ≤ (Fintype.card X : ℝ) / (kappa W) ^ k := by
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hκ_pos k) (pow_le_pow_right₀ hκ1 hk)
  linarith

/-! #### `DSFinsetRule`: Lifting `DSBlockRule X Y N S.card` to `Finset (Fin M)` -/

/-- Single-block `DS` rule lifted to a message subset `base : Finset (Fin M)`. -/
structure DSFinsetRule (X Y : Type*) (N M : ℕ) where
  base : Finset (Fin M)
  enc : FeedbackEncoder X Y N M
  trackedAt : (t : Fin (N + 1)) → (Fin t.1 → Y) → Finset (Fin M)
  handoverAt : (t : Fin (N + 1)) → (Fin t.1 → Y) → Finset (Fin M)

/-- Dummy empty `DSFinsetRule` on `∅` (used when no rule is active). -/
noncomputable def DSFinsetRule.empty (X Y : Type*) [Nonempty X] (N M : ℕ) :
    DSFinsetRule X Y N M where
  base := ∅
  enc := ⟨fun _ _ _ => Classical.arbitrary X⟩
  trackedAt := fun _ _ => ∅
  handoverAt := fun _ _ => ∅

/-- Pull back a `DSBlockRule X Y N S.card` onto `S : Finset (Fin M)`. -/
noncomputable def DSFinsetRule.ofDSBlockRule {N M : ℕ}
    (S : Finset (Fin M)) (rule : DSBlockRule X Y N S.card) :
    DSFinsetRule X Y N M := by
  classical
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let emb : Fin S.card ↪ Fin M := ⟨fun i => (eS.symm i).1, fun i j h => eS.symm.injective (Subtype.ext h)⟩
  exact {
    base := S
    enc := ⟨fun t m pref =>
      if hm : m ∈ S then rule.enc.encode t (eS ⟨m, hm⟩) pref else Classical.arbitrary X⟩
    trackedAt := fun t pref => (rule.trackedAt t pref).map emb
    handoverAt := fun t pref => (rule.handoverAt t pref).map emb }

/-- Bundled validity predicate for a `DSFinsetRule` matching `ds_integer_block`. -/
structure DSFinsetRule.Valid (W : DMC X Y) (q N : ℕ) {M : ℕ}
    (P_in : Simplex X) (η τ χ : ℝ) (fr : DSFinsetRule X Y N M) : Prop where
  tracked_sub : ∀ (t : Fin (N + 1)) (pref : Fin t.1 → Y), fr.trackedAt t pref ⊆ fr.base
  handover_sub : ∀ (t : Fin (N + 1)) (pref : Fin t.1 → Y), fr.handoverAt t pref ⊆ fr.base
  init_union : fr.trackedAt 0 Fin.elim0 ∪ fr.handoverAt 0 Fin.elim0 = fr.base
  init_disj : Disjoint (fr.trackedAt 0 Fin.elim0) (fr.handoverAt 0 Fin.elim0)
  step_union : ∀ (t : Fin N) (pref : Fin t.1 → Y) (y_next : Y),
    open Classical in
    fr.trackedAt t.succ (snocSeq pref y_next) ∪ fr.handoverAt t.succ (snocSeq pref y_next) =
      (fr.trackedAt t.castSucc pref).filter (fun m => 0 < W.prob (fr.enc.encode t m pref) y_next)
  step_disj : ∀ (t : Fin N) (pref : Fin t.1 → Y) (y_next : Y),
    Disjoint (fr.trackedAt t.succ (snocSeq pref y_next)) (fr.handoverAt t.succ (snocSeq pref y_next))
  end_pos : ∀ (y : Fin N → Y) (m : Fin M), m ∈ fr.trackedAt (Fin.last N) y → 0 < pathProb W fr.enc m y
  handover_budget : ∀ y : Fin N → Y,
    ∑ t : Fin (N + 1), ((fr.handoverAt t (prefixLen y t)).card : ℝ) / (kappa W) ^ (q - t.1) ≤ τ
  ord_card : ∀ (y : Fin N → Y), 0 < N → (∀ t : Fin N, y t ∈ activeOptimalOutputs W) →
    ((fr.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ (q - N) ≤
      (1 + η) * ((fr.base.card : ℝ) / (kappa W) ^ q)
  ord_div : ∀ (y : Fin N → Y) (hN_pos : 0 < N), (∀ t : Fin N, y t ∈ activeOptimalOutputs W) →
    ∀ m ∈ fr.trackedAt (Fin.last N) y,
      divCost W P_in (projOptOutput W (empOutputDist hN_pos y)) - χ ≤
        jointCondDiv W (encJointType hN_pos fr.enc m y)
  jump_card : ∀ (y : Fin N → Y) (t_first : Fin N),
    y t_first ∈ ZCols W → (∀ s : Fin N, s < t_first → y s ∈ activeOptimalOutputs W) →
    ((fr.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ (q - N) ≤
      (1 + η) * ((fr.base.card : ℝ) / (kappa W) ^ q) * kappa W * colLoad W P_in (y t_first) + τ

lemma DSFinsetRule.valid_ofDSBlockRule (W : DMC X Y) {q N M : ℕ}
    {P_in : Simplex X} {η τ χ δ_out : ℝ} (S : Finset (Fin M)) (rule : DSBlockRule X Y N S.card)
    (h1 : rule.trackedAt 0 Fin.elim0 ∪ rule.handoverAt 0 Fin.elim0 = Finset.univ ∧
      Disjoint (rule.trackedAt 0 Fin.elim0) (rule.handoverAt 0 Fin.elim0))
    (h2 : ∀ (t : Fin N) (pref : Fin t.1 → Y) (y_next : Y),
      open Classical in
      let compat := (rule.trackedAt t.castSucc pref).filter
        (fun i => 0 < W.prob (rule.enc.encode t i pref) y_next)
      rule.trackedAt t.succ (snocSeq pref y_next) ∪ rule.handoverAt t.succ (snocSeq pref y_next) = compat ∧
      Disjoint (rule.trackedAt t.succ (snocSeq pref y_next)) (rule.handoverAt t.succ (snocSeq pref y_next)))
    (h3 : ∀ (y : Fin N → Y) (i : Fin S.card), i ∈ rule.trackedAt (Fin.last N) y → 0 < pathProb W rule.enc i y)
    (h4 : ∀ y : Fin N → Y,
      ∑ t : Fin (N + 1), ((rule.handoverAt t (prefixLen y t)).card : ℝ) / (kappa W) ^ (q - t.1) ≤ τ)
    (h5 : ∀ (y : Fin N → Y) (hN_pos : 0 < N),
      (∀ t : Fin N, y t ∈ activeOptimalOutputs W) →
      ((rule.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ (q - N) ≤
        (1 + η) * ((S.card : ℝ) / (kappa W) ^ q) ∧
      ((rule.trackedAt (Fin.last N) y).Nonempty →
        have : Nonempty Y := nonempty_Y_of_dmc W
        supDist (empOutputDist hN_pos y) (projOptOutput W (empOutputDist hN_pos y)) ≤ δ_out) ∧
      (∀ i ∈ rule.trackedAt (Fin.last N) y,
        divCost W P_in (projOptOutput W (empOutputDist hN_pos y)) - χ ≤
          jointCondDiv W (encJointType hN_pos rule.enc i y) ∧
        divCost W P_in (projOptOutput W (empOutputDist hN_pos y)) - χ ≤
          -Real.log (pathProb W rule.enc i y) / (N : ℝ)))
    (h6 : ∀ (y : Fin N → Y) (t_first : Fin N),
      y t_first ∈ ZCols W → (∀ s : Fin N, s < t_first → y s ∈ activeOptimalOutputs W) →
      ((rule.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ (q - N) ≤
        (1 + η) * ((S.card : ℝ) / (kappa W) ^ q) * kappa W * colLoad W P_in (y t_first) + τ) :
    DSFinsetRule.Valid W q N P_in η τ χ (DSFinsetRule.ofDSBlockRule S rule) := by
  classical
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let emb : Fin S.card ↪ Fin M := ⟨fun i => (eS.symm i).1, fun i j h => eS.symm.injective (Subtype.ext h)⟩
  have hdisj_map : ∀ (A B : Finset (Fin S.card)), Disjoint A B → Disjoint (A.map emb) (B.map emb) := by
    intro A B hAB
    rw [Finset.disjoint_left]
    intro m hmA hmB
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_map.mp hmA
    obtain ⟨j, hjB, hEq⟩ := Finset.mem_map.mp hmB
    have hij : j = i := emb.injective hEq
    subst hij
    exact Finset.disjoint_left.mp hAB hiA hjB
  have henc_eq : ∀ (t : Fin N) (i : Fin S.card) (pref : Fin t.1 → Y),
      (DSFinsetRule.ofDSBlockRule S rule).enc.encode t (emb i) pref = rule.enc.encode t i pref := by
    intro t i pref
    have hmem : emb i ∈ S := (eS.symm i).2
    change (if hm : (eS.symm i).1 ∈ S then rule.enc.encode t (eS ⟨(eS.symm i).1, hm⟩) pref
      else Classical.arbitrary X) = rule.enc.encode t i pref
    split_ifs with hm
    · have hsub : (⟨(eS.symm i).1, hm⟩ : S) = eS.symm i := Subtype.ext rfl
      rw [hsub, eS.apply_symm_apply]
    · exact absurd hmem hm
  have htr_def : ∀ t pref, (DSFinsetRule.ofDSBlockRule S rule).trackedAt t pref = (rule.trackedAt t pref).map emb :=
    fun _ _ => rfl
  have hho_def : ∀ t pref, (DSFinsetRule.ofDSBlockRule S rule).handoverAt t pref = (rule.handoverAt t pref).map emb :=
    fun _ _ => rfl
  have hbase_def : (DSFinsetRule.ofDSBlockRule S rule).base = S := rfl
  refine {
    tracked_sub := fun t pref m hm => by
      rw [htr_def] at hm
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hm; exact (eS.symm i).2
    handover_sub := fun t pref m hm => by
      rw [hho_def] at hm
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hm; exact (eS.symm i).2
    init_union := by
      change (rule.trackedAt 0 Fin.elim0).map emb ∪ (rule.handoverAt 0 Fin.elim0).map emb = S
      rw [← Finset.map_union, h1.1]
      ext m
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (eS.symm i).2
      · intro hm
        refine ⟨eS ⟨m, hm⟩, ?_⟩
        change (eS.symm (eS ⟨m, hm⟩)).1 = m
        rw [eS.symm_apply_apply]
    init_disj := by
      change Disjoint ((rule.trackedAt 0 Fin.elim0).map emb) ((rule.handoverAt 0 Fin.elim0).map emb)
      exact hdisj_map _ _ h1.2
    step_union := fun t pref y_next => by
      rw [htr_def, hho_def, htr_def, ← Finset.map_union, (h2 t pref y_next).1]
      ext m
      simp only [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨hi_tr, hi_W⟩, rfl⟩
        refine ⟨⟨i, hi_tr, rfl⟩, ?_⟩
        rwa [henc_eq t i pref]
      · rintro ⟨⟨i, hi_tr, rfl⟩, hW⟩
        refine ⟨i, ⟨hi_tr, ?_⟩, rfl⟩
        rwa [henc_eq t i pref] at hW
    step_disj := fun t pref y_next => by
      rw [htr_def, hho_def]
      exact hdisj_map _ _ (h2 t pref y_next).2
    end_pos := fun y m hm => by
      rw [htr_def] at hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
      have hp : pathProb W (DSFinsetRule.ofDSBlockRule S rule).enc (emb i) y = pathProb W rule.enc i y := by
        unfold pathProb
        refine Finset.prod_congr rfl fun t _ => by rw [henc_eq]
      exact hp.symm ▸ h3 y i hi
    handover_budget := fun y => by
      have hcard : ∀ t : Fin (N + 1),
          ((DSFinsetRule.ofDSBlockRule S rule).handoverAt t (prefixLen y t)).card =
          (rule.handoverAt t (prefixLen y t)).card := fun t => Finset.card_map _
      simpa only [hcard] using h4 y
    ord_card := fun y hN_pos hord => by
      rw [htr_def, hbase_def, Finset.card_map]
      exact (h5 y hN_pos hord).1
    ord_div := fun y hN_pos hord m hm => by
      rw [htr_def] at hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
      have htype : encJointType hN_pos (DSFinsetRule.ofDSBlockRule S rule).enc (emb i) y =
          encJointType hN_pos rule.enc i y := by
        unfold encJointType
        congr 1
        funext t
        exact henc_eq t i (prefixOf y t)
      rw [htype]
      exact ((h5 y hN_pos hord).2.2 i hi).1
    jump_card := fun y t_first ht_Z hbefore => by
      rw [htr_def, hbase_def, Finset.card_map]
      exact h6 y t_first ht_Z hbefore }

/-- Causal dichotomy inside a single block for any valid `DSFinsetRule`:
    if `m ∈ fr.base` and `m` stays compatible along `y` whenever tracked, then either `m` is
    handed over at some step `t ≤ N`, or `m` stays tracked at ALL steps `0, ..., N`! -/
lemma DSFinsetRule.mem_tracked_all_or_handover {W : DMC X Y} {q N M : ℕ}
    {P_in : Simplex X} {η τ χ : ℝ} {fr : DSFinsetRule X Y N M}
    (hv : fr.Valid W q N P_in η τ χ) (y : Fin N → Y) (m : Fin M) (hm : m ∈ fr.base)
    (hcompat : ∀ t : Fin N, m ∈ fr.trackedAt t.castSucc (prefixLen y t.castSucc) →
      0 < W.prob (fr.enc.encode t m (prefixLen y t.castSucc)) (y t)) :
    (∃ t : Fin (N + 1), m ∈ fr.handoverAt t (prefixLen y t)) ∨
      (∀ t : Fin (N + 1), m ∈ fr.trackedAt t (prefixLen y t)) := by
  by_cases hho : ∃ t : Fin (N + 1), m ∈ fr.handoverAt t (prefixLen y t)
  · exact Or.inl hho
  · right
    push Not at hho
    have hall : ∀ (k : ℕ) (hk : k ≤ N), m ∈ fr.trackedAt ⟨k, Nat.lt_succ_of_le hk⟩
        (prefixLen y ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : m ∈ fr.trackedAt 0 Fin.elim0 ∪ fr.handoverAt 0 Fin.elim0 := hv.init_union.symm ▸ hm
        change m ∈ fr.trackedAt 0 (prefixLen y 0)
        rw [prefixLen_zero]
        rcases Finset.mem_union.mp h0 with htr | hho0
        · exact htr
        · exact absurd (by simpa only [prefixLen_zero] using hho0) (hho 0)
      | succ k ih =>
        intro hk
        have htr_k : m ∈ fr.trackedAt (⟨k, hk⟩ : Fin N).castSucc
            (prefixLen y (⟨k, hk⟩ : Fin N).castSucc) := ih (Nat.le_of_succ_le hk)
        have hW : 0 < W.prob (fr.enc.encode ⟨k, hk⟩ m (prefixLen y (⟨k, hk⟩ : Fin N).castSucc))
            (y ⟨k, hk⟩) := hcompat ⟨k, hk⟩ htr_k
        have hmem_u : m ∈ fr.trackedAt (⟨k, hk⟩ : Fin N).succ
              (snocSeq (prefixLen y (⟨k, hk⟩ : Fin N).castSucc) (y ⟨k, hk⟩)) ∪
            fr.handoverAt (⟨k, hk⟩ : Fin N).succ
              (snocSeq (prefixLen y (⟨k, hk⟩ : Fin N).castSucc) (y ⟨k, hk⟩)) := by
          rw [hv.step_union]
          exact Finset.mem_filter.mpr ⟨htr_k, hW⟩
        rw [← prefixLen_succ_eq_snoc y ⟨k, hk⟩] at hmem_u
        rcases Finset.mem_union.mp hmem_u with htr' | hho'
        · exact htr'
        · exact absurd hho' (hho (⟨k, hk⟩ : Fin N).succ)
    intro t
    exact hall t.1 (Nat.lt_succ_iff.mp t.2)

end PackAndDSWrapper

/-! ### 5. High-Target Parameters (`DUConfig`), Terminal Capacity Slack, and Causal State Machine -/

section HighTargetMachine

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- All `n`-independent parameters for the high-target `DU` construction (`b > B_- + e`). -/
structure DUConfig {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ) (sol : DQSolution P ℝ b) where
  hr : 2 ≤ disjointSupportCount W
  hκ : (disjointSupportCount W : ℝ) < kappa W
  hb_hi : (P.B_minus : ℝ) + (e : ℝ) < (b : ℝ)
  hb_le_Bstar : (b : ℝ) ≤ B_star W + 4 * (P.ν : ℝ)
  P_star : Simplex X
  hP_star_mem : P_star ∈ coreBalancedInputs W
  hP_star_ge : ∀ Q ∈ optOutputDists W, B_star W ≤ divCost W P_star Q
  rho : ℝ
  hrho_pos : 0 < rho
  hrho_ge : (P.B_minus : ℝ) - (e : ℝ) ≤ gallagerG W rho - rho * R0 W
  n0_DS : ℕ
  hDS : ∀ n ≥ n0_DS, ∀ (q N : ℕ),
    duSuffixLen n ≤ q - N →
    (1 / (2 * (P.H : ℝ))) * (n : ℝ) ≤ (N : ℝ) →
    N ≤ n → N ≤ q →
    ∀ (P_in : Simplex X), P_in ∈ coreBalancedInputs W →
    ∀ (m₀ : ℕ), (m₀ : ℝ) / (kappa W) ^ q ≤ 2 * (P.S_int : ℝ) + 2 →
      0 < N ∧
      ∃ rule : DSBlockRule X Y N m₀,
        (rule.trackedAt 0 Fin.elim0 ∪ rule.handoverAt 0 Fin.elim0 = Finset.univ ∧
          Disjoint (rule.trackedAt 0 Fin.elim0) (rule.handoverAt 0 Fin.elim0)) ∧
        (∀ (t : Fin N) (pref : Fin t.1 → Y) (y_next : Y),
          open Classical in
          let compat := (rule.trackedAt t.castSucc pref).filter
            (fun i => 0 < W.prob (rule.enc.encode t i pref) y_next)
          rule.trackedAt t.succ (snocSeq pref y_next) ∪ rule.handoverAt t.succ (snocSeq pref y_next) = compat ∧
          Disjoint (rule.trackedAt t.succ (snocSeq pref y_next)) (rule.handoverAt t.succ (snocSeq pref y_next))) ∧
        (∀ (y : Fin N → Y) (i : Fin m₀), i ∈ rule.trackedAt (Fin.last N) y → 0 < pathProb W rule.enc i y) ∧
        (∀ y : Fin N → Y,
          ∑ t : Fin (N + 1), ((rule.handoverAt t (prefixLen y t)).card : ℝ) / (kappa W) ^ (q - t.1) ≤
            (P.u : ℝ) / (4 * ((2 * P.H * ((2 * P.gridSize * (P.maxLevelIdx + 1)) ^ P.H + 1) + 1 : ℕ) : ℝ))) ∧
        (∀ (y : Fin N → Y) (hN_pos : 0 < N),
          (∀ t : Fin N, y t ∈ activeOptimalOutputs W) →
          ((rule.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ (q - N) ≤
            (1 + (P.u : ℝ) / (P.H : ℝ)) * ((m₀ : ℝ) / (kappa W) ^ q) ∧
          ((rule.trackedAt (Fin.last N) y).Nonempty →
            have : Nonempty Y := nonempty_Y_of_dmc W
            supDist (empOutputDist hN_pos y) (projOptOutput W (empOutputDist hN_pos y)) ≤ 1) ∧
          (∀ i ∈ rule.trackedAt (Fin.last N) y,
            divCost W P_in (projOptOutput W (empOutputDist hN_pos y)) - (e : ℝ) / 2 ≤
              jointCondDiv W (encJointType hN_pos rule.enc i y) ∧
            divCost W P_in (projOptOutput W (empOutputDist hN_pos y)) - (e : ℝ) / 2 ≤
              -Real.log (pathProb W rule.enc i y) / (N : ℝ))) ∧
        (∀ (y : Fin N → Y) (t_first : Fin N),
          y t_first ∈ ZCols W → (∀ s : Fin N, s < t_first → y s ∈ activeOptimalOutputs W) →
          ((rule.trackedAt (Fin.last N) y).card : ℝ) / (kappa W) ^ (q - N) ≤
            (1 + (P.u : ℝ) / (P.H : ℝ)) * ((m₀ : ℝ) / (kappa W) ^ q) * kappa W * colLoad W P_in (y t_first) +
              (P.u : ℝ) / (4 * ((2 * P.H * ((2 * P.gridSize * (P.maxLevelIdx + 1)) ^ P.H + 1) + 1 : ℕ) : ℝ)))

namespace DUConfig

variable {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ} {sol : DQSolution P ℝ b}

def B_DT (P : DQParams W e) : ℕ := 2 * P.gridSize * (P.maxLevelIdx + 1)

def N_tau (P : DQParams W e) : ℕ := 2 * P.H * ((B_DT P) ^ P.H + 1) + 1

noncomputable def M_DS (P : DQParams W e) : ℝ := 2 * (P.S_int : ℝ) + 2

noncomputable def η_DS (P : DQParams W e) : ℝ := (P.u : ℝ) / (P.H : ℝ)

noncomputable def τ_DS (P : DQParams W e) : ℝ := (P.u : ℝ) / (4 * ((N_tau P : ℕ) : ℝ))

noncomputable def χ_DS (e : ℚ) : ℝ := (e : ℝ) / 2

noncomputable def k_list (cfg : DUConfig P b sol) : ℕ := max 2 (Nat.ceil cfg.rho)

noncomputable def C_1 (P : DQParams W e) : ℕ := Nat.ceil (2 * kappa W * (P.S_int : ℝ)) + 3

lemma B_DT_pos (P : DQParams W e) : 0 < B_DT P := by
  unfold B_DT
  have hg := P.hGrid_pos
  positivity

lemma N_tau_pos (P : DQParams W e) : 0 < N_tau P := by unfold N_tau; omega

lemma k_list_ge_one (cfg : DUConfig P b sol) : 1 ≤ cfg.k_list :=
  le_trans (by norm_num) (le_max_left 2 _)

lemma rho_le_k_list (cfg : DUConfig P b sol) : cfg.rho ≤ (cfg.k_list : ℝ) :=
  (Nat.le_ceil cfg.rho).trans (Nat.cast_le.mpr (le_max_right 2 _))

lemma kappa_gt_one (cfg : DUConfig P b sol) : 1 < kappa W := by
  have h2 := two_le_kappa_of_two_le_disjoint W cfg.hr
  linarith

/-- The three `DU` (4) terminal normalized protection caps. -/
noncomputable def cap0 (P : DQParams W e) : ℝ :=
  (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) * (P.a_plus : ℝ) + 3 * (P.u : ℝ)

noncomputable def cap1 (P : DQParams W e) : ℝ :=
  (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) * (P.a_plus : ℝ) +
    2 * kappa W * (P.ω : ℝ) + 3 * (P.u : ℝ)

noncomputable def cap2 (P : DQParams W e) : ℝ :=
  (P.a0 : ℝ) / 4 + 2 * kappa W * (P.ω : ℝ) + 3 * (P.u : ℝ)

noncomputable def B_cap (P : DQParams W e) : ℝ :=
  max (cap0 P) (max (cap1 P) (cap2 P))

/-- **Terminal capacity strict slack (`DU` §5 (4))**, proved via `RateChecks.EndpointLimit`. -/
theorem B_cap_lt_alpha (cfg : DUConfig P b sol) : B_cap P < alphaPack W := by
  have hα_nn : 0 ≤ alphaPack W := alphaPack_nonneg W
  have hα_lt1 : alphaPack W < 1 := alphaPack_lt_one W cfg.hκ
  have hu_pos : (0 : ℝ) < (P.u : ℝ) := Rat.cast_pos.mpr P.hu_pos
  have ha0_pos : (0 : ℝ) < (P.a0 : ℝ) := Rat.cast_pos.mpr P.ha0_pos
  have ha0_lt1 : (P.a0 : ℝ) < 1 := lt_of_le_of_lt P.ha0_le hα_lt1
  have hω_pos : (0 : ℝ) < (P.ω : ℝ) := Rat.cast_pos.mpr P.hω_pos
  have hω_le1 : (P.ω : ℝ) ≤ 1 := P.ω_lt_one.le
  have hell_pos : (0 : ℝ) < (P.ell : ℝ) := Rat.cast_pos.mpr P.ell_pos
  have hell_le1 : (P.ell : ℝ) ≤ 1 := by exact_mod_cast P.ell_lt_one.le
  have hκ1 : 1 ≤ kappa W := one_le_kappa W
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκω : kappa W * (P.ω : ℝ) < (P.ell : ℝ) * (P.a0 : ℝ) / 100 := by
    have hq := Rat.cast_lt (K := ℝ).mpr P.hω_lt
    have hq' : (P.ω : ℝ) < (P.ell : ℝ) * (P.a0 : ℝ) / (100 * kappa W) := by
      simpa [DQParams.ell, DQParams.θ, kappa] using hq
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 100 * kappa W)).mp hq'
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
    linarith
  have hu_lt_ω : (P.u : ℝ) < (P.ω : ℝ) * (P.a0 : ℝ) / 100 := by
    have h := Rat.cast_lt (K := ℝ).mpr P.hu_lt1
    simpa using h
  have hu_lt_ω100 : (P.u : ℝ) < (P.ω : ℝ) / 100 := by
    have h1 : (P.ω : ℝ) * (P.a0 : ℝ) < (P.ω : ℝ) * 1 := mul_lt_mul_of_pos_left ha0_lt1 hω_pos
    linarith
  have h0 : cap0 P < alphaPack W := by
    have hst := (RateChecks.Endpoint.stock_expansion hα_nn hu_pos.le P.ha_plus_le P.a_plus_lt_one.le
      hω_pos.le hω_le1).1
    exact RateChecks.Endpoint.initial_slack ha0_pos P.ha0_le hω_pos hu_lt_ω hst
  have h1 : cap1 P < alphaPack W := by
    have hst := (RateChecks.Endpoint.stock_expansion hα_nn hu_pos.le P.ha_plus_le P.a_plus_lt_one.le
      hell_pos.le hell_le1).1
    have hlam_eq : (P.lam : ℝ) = 1 - (P.ell : ℝ) := by simp [DQParams.lam]
    have h1mω_le1 : 1 - (P.ω : ℝ) ≤ 1 := by linarith
    have hprod_nn : 0 ≤ (1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) * (P.a_plus : ℝ) := by
      have hlam_nn : (0 : ℝ) ≤ (P.lam : ℝ) := Rat.cast_nonneg.mpr P.lam_pos.le
      have hap_nn : (0 : ℝ) ≤ (P.a_plus : ℝ) := Rat.cast_nonneg.mpr P.a_plus_pos.le
      positivity
    have hle_cap1 : cap1 P ≤ alphaPack W - (P.ell : ℝ) * alphaPack W + 2 * kappa W * (P.ω : ℝ) + 6 * (P.u : ℝ) := by
      unfold cap1
      have hdrop : (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) * (P.a_plus : ℝ) ≤
          (1 - (P.ell : ℝ)) * (1 + 2 * (P.u : ℝ)) * (P.a_plus : ℝ) := by
        have ha : (1 - (P.ω : ℝ)) * ((1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) * (P.a_plus : ℝ)) ≤
            1 * ((1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) * (P.a_plus : ℝ)) :=
          mul_le_mul_of_nonneg_right h1mω_le1 hprod_nn
        rw [hlam_eq] at ha ⊢
        linarith
      linarith
    exact RateChecks.Endpoint.after_jump_slack hell_pos ha0_pos P.ha0_le hκ1 hω_pos hκω hu_lt_ω100 hle_cap1
  have h2 : cap2 P < alphaPack W :=
    RateChecks.Endpoint.last_jump_slack hell_le1 ha0_pos P.ha0_le hκ1 hω_pos hκω hu_lt_ω100 le_rfl
  exact max_lt h0 (max_lt h1 h2)

noncomputable def δ_slack (P : DQParams W e) : ℝ := alphaPack W - B_cap P

lemma δ_slack_pos (cfg : DUConfig P b sol) : 0 < δ_slack P :=
  sub_pos.mpr cfg.B_cap_lt_alpha

/-- Construct a `DUConfig` from any high-target `DQSolution P ℝ b`. -/
noncomputable def build (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) {b : ℚ} (hb_hi : (P.B_minus : ℝ) + (e : ℝ) < (b : ℝ))
    (sol : DQSolution P ℝ b) : DUConfig P b sol := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  have hb_le_max := sol.le_max_B_Bstar
  have hb_le_Bstar : (b : ℝ) ≤ B_star W + 4 * (P.ν : ℝ) := by
    rcases le_max_iff.mp hb_le_max with hB | hBs
    · linarith
    · exact hBs
  have hPstar_ex := exists_coreBalanced_ge_B_star W
  have hrho_ex := exists_pos_rho_ge_B_minus_sub_e W P
  have hκ1 : 1 < kappa W := by linarith [two_le_kappa_of_two_le_disjoint W hr]
  have hM_pos : 0 < M_DS P := by unfold M_DS; positivity
  have hη_pos : 0 < η_DS P := by
    unfold η_DS
    exact div_pos (Rat.cast_pos.mpr P.hu_pos) (Nat.cast_pos.mpr P.H_pos)
  have hτ_pos : 0 < τ_DS P := by
    unfold τ_DS
    exact div_pos (Rat.cast_pos.mpr P.hu_pos) (mul_pos (by norm_num) (Nat.cast_pos.mpr (N_tau_pos P)))
  have hχ_pos : 0 < χ_DS e := by unfold χ_DS; linarith
  have hh_pos : 0 < 1 / (2 * (P.H : ℝ)) := by
    have : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos; positivity
  have hDS_ex := ds_integer_block W hκ1 P.U0.toSimplex P.hU0_Pi
    (M_DS P) (η_DS P) (τ_DS P) (χ_DS e) 1 (1 / (2 * (P.H : ℝ)))
    hM_pos hη_pos hτ_pos hχ_pos one_pos hh_pos
  exact {
    hr := hr
    hκ := hκ
    hb_hi := hb_hi
    hb_le_Bstar := hb_le_Bstar
    P_star := Classical.choose hPstar_ex
    hP_star_mem := (Classical.choose_spec hPstar_ex).1
    hP_star_ge := (Classical.choose_spec hPstar_ex).2
    rho := Classical.choose hrho_ex
    hrho_pos := (Classical.choose_spec hrho_ex).1
    hrho_ge := (Classical.choose_spec hrho_ex).2
    n0_DS := Classical.choose hDS_ex
    hDS := Classical.choose_spec hDS_ex }

/-- Finite-blocklength admissibility predicate for `n` (proved `∀ᶠ n in atTop`). -/
structure ValidN (cfg : DUConfig P b sol) (n : ℕ) : Prop where
  sched : duValidSched P.H n
  hn_DS : cfg.n0_DS ≤ n
  hblk_lo : ∀ j : ℕ, (1 / (2 * (P.H : ℝ))) * (n : ℝ) ≤ (duBlkLen P.H n j : ℝ)
  herr_prot : (2 + (n : ℝ) * (Fintype.card X : ℝ) +
      (P.H : ℝ) * ((B_DT P : ℕ) : ℝ) ^ (P.H + 1)) / (kappa W) ^ (duSuffixLen n) ≤ (P.u : ℝ) / 4
  hlist_slack : ((P.H * cfg.k_list : ℕ) : ℝ) / (kappa W) ^ (duSuffixLen n) ≤ δ_slack P
  hlen_margin : (P.H : ℝ) * (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) *
      (P.C_int : ℝ) ≤ (e : ℝ) / 4

lemma eventually_validN (cfg : DUConfig P b sol) : ∀ᶠ n in atTop, cfg.ValidN n := by
  have hκ1 : 1 < kappa W := cfg.kappa_gt_one
  have hu4 : (0 : ℝ) < (P.u : ℝ) / 4 := by linarith [Rat.cast_pos (K := ℝ).mpr P.hu_pos]
  have he4 : (0 : ℝ) < (e : ℝ) / 4 := by linarith [Rat.cast_pos (K := ℝ).mpr P.he_pos]
  have hδ : 0 < δ_slack P := cfg.δ_slack_pos
  have hev_prot : ∀ᶠ (n : ℕ) in atTop,
      (2 + (n : ℝ) * (Fintype.card X : ℝ) +
        (P.H : ℝ) * ((B_DT P : ℕ) : ℝ) ^ (P.H + 1)) / (kappa W) ^ (duSuffixLen n) ≤ (P.u : ℝ) / 4 := by
    let A : ℝ := 2 + (Fintype.card X : ℝ) + (P.H : ℝ) * ((B_DT P : ℕ) : ℝ) ^ (P.H + 1)
    have htend := tendsto_poly_div_kappa_pow_duSuffixLen hκ1 A 1
    filter_upwards [htend.eventually (gt_mem_nhds hu4)] with n hn
    have hpow_pos : 0 < (kappa W) ^ (duSuffixLen n) := pow_pos (kappa_pos W) _
    have hnum : 2 + (n : ℝ) * (Fintype.card X : ℝ) + (P.H : ℝ) * ((B_DT P : ℕ) : ℝ) ^ (P.H + 1) ≤
        A * ((n : ℝ) + 1) ^ 1 := by
      dsimp only [A]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hX_nn : (0 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
      have hB_nn : (0 : ℝ) ≤ (P.H : ℝ) * ((B_DT P : ℕ) : ℝ) ^ (P.H + 1) := by positivity
      rw [pow_one]
      nlinarith
    exact (div_le_div_of_nonneg_right hnum hpow_pos.le).trans hn.le
  have hev_list : ∀ᶠ n in atTop,
      ((P.H * cfg.k_list : ℕ) : ℝ) / (kappa W) ^ (duSuffixLen n) ≤ δ_slack P := by
    have htend := tendsto_poly_div_kappa_pow_duSuffixLen hκ1 ((P.H * cfg.k_list : ℕ) : ℝ) 0
    filter_upwards [htend.eventually (gt_mem_nhds hδ)] with n hn
    simpa only [pow_zero, mul_one] using hn.le
  have hev_len : ∀ᶠ n in atTop,
      (P.H : ℝ) * (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) *
        (P.C_int : ℝ) ≤ (e : ℝ) / 4 := by
    have hH_pos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
    have htend : Tendsto (fun n : ℕ => ((duSuffixLen n : ℝ) / (n : ℝ) + (P.H : ℝ) / (n : ℝ)) * (P.C_int : ℝ))
        atTop (nhds 0) := by
      have h1 := tendsto_duSuffixLen_div_n
      have h2 : Tendsto (fun n : ℕ => (P.H : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (h1.add h2).mul_const (P.C_int : ℝ)
    filter_upwards [htend.eventually (gt_mem_nhds he4), eventually_ge_atTop 1] with n hn hn1
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hEq : (P.H : ℝ) * (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ) =
        ((duSuffixLen n : ℝ) / (n : ℝ) + (P.H : ℝ) / (n : ℝ)) * (P.C_int : ℝ) := by
      field_simp [hH_pos.ne', hnR.ne']
    linarith
  filter_upwards [duValidSched_eventually P.H_pos, eventually_ge_atTop cfg.n0_DS,
    eventually_duBlkLen_ge_half_div_H P.H_pos, hev_prot, hev_list, hev_len] with
    n h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end DUConfig

/-! #### `dtRun` Snoc Compatibility Lemmas -/

lemma outcomeJumpsBefore_snoc_le {W : DMC X Y} {t : ℕ}
    (hist : Fin t → DTBlockOutcome W) (out : DTBlockOutcome W) (k : ℕ) (hk : k ≤ t) :
    outcomeJumpsBefore (snocSeq hist out) k = outcomeJumpsBefore hist k := by
  unfold outcomeJumpsBefore
  refine Finset.card_bij (fun s hs => ⟨s.1, lt_of_lt_of_le (Finset.mem_filter.mp hs).2.1 hk⟩) ?_ ?_ ?_
  · intro s hs
    have ⟨hsk, hjs⟩ := (Finset.mem_filter.mp hs).2
    have hcast : s = (⟨s.1, lt_of_lt_of_le hsk hk⟩ : Fin t).castSucc := Fin.ext rfl
    rw [hcast, snocSeq_castSucc] at hjs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, hjs⟩
  · intro s₁ _ s₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    have ⟨hik, hji⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, by rwa [snocSeq_castSucc]⟩, Fin.ext rfl⟩

lemma outcomeJumps_snoc {W : DMC X Y} {t : ℕ}
    (hist : Fin t → DTBlockOutcome W) (out : DTBlockOutcome W) :
    outcomeJumps (snocSeq hist out) = outcomeJumps hist + if out.isJump then 1 else 0 := by
  rw [← outcomeJumpsBefore_self, outcomeJumpsBefore_succ _ t (Nat.lt_succ_self t),
    outcomeJumpsBefore_snoc_le hist out t le_rfl, outcomeJumpsBefore_self]
  have hlast : (snocSeq hist out) ⟨t, Nat.lt_succ_self t⟩ = out := snocSeq_last hist out
  rw [hlast]

lemma isValidDTHistory_snoc {W : DMC X Y} {e : ℚ} {P : DQParams W e} {t : ℕ}
    {hist : Fin t → DTBlockOutcome W} (hvalid : IsValidDTHistory P hist)
    (ht : t < P.H) (hl : outcomeJumps hist < P.J) (out : DTBlockOutcome W) :
    IsValidDTHistory P (snocSeq hist out) := by
  refine ⟨Nat.succ_le_of_lt ht, fun k hk => ?_⟩
  have hkle : k ≤ t := Nat.lt_succ_iff.mp hk
  rw [outcomeJumpsBefore_snoc_le hist out k hkle]
  rcases eq_or_lt_of_le hkle with rfl | hlt
  · rwa [outcomeJumpsBefore_self]
  · exact hvalid.2 k hlt

private lemma dtState_cast_eq_fields {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}
    {sol : DQSolution P ℝ b} {k l₁ l₂ : ℕ} (h : l₁ = l₂) (st : DTState P sol k l₁) :
    (h ▸ st : DTState P sol k l₂).active = st.active ∧
    (h ▸ st : DTState P sol k l₂).exited = st.exited ∧
    (h ▸ st : DTState P sol k l₂).nodeWeight = st.nodeWeight := by
  subst h; exact ⟨rfl, rfl, rfl⟩

private lemma dtState_heq_of_eq {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}
    {sol : DQSolution P ℝ b} {k l₁ l₂ : ℕ} (h : l₁ = l₂)
    (st₁ : DTState P sol k l₁) (st₂ : DTState P sol k l₂)
    (ha : st₁.active = st₂.active) (he : st₁.exited = st₂.exited) (hn : st₁.nodeWeight = st₂.nodeWeight) :
    HEq st₁ st₂ := by
  subst h
  cases st₁; cases st₂
  dsimp only at ha he hn
  subst ha; subst he; subst hn
  rfl

private lemma dtRunPrefix_snoc_eq {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}
    (sol : DQSolution P ℝ b) {t : ℕ} (hist : Fin t → DTBlockOutcome W)
    (hvalid : IsValidDTHistory P hist) (ht : t < P.H) (hl : outcomeJumps hist < P.J)
    (out : DTBlockOutcome W) :
    ∀ (k : ℕ) (hk : k ≤ t),
      HEq (dtRunPrefix sol (snocSeq hist out) (isValidDTHistory_snoc hvalid ht hl out) k (hk.trans (Nat.le_succ t)))
        (dtRunPrefix sol hist hvalid k hk)
  | 0, _ => by
    dsimp only [dtRunPrefix]
    have h1 := dtState_cast_eq_fields (outcomeJumpsBefore_zero (snocSeq hist out)).symm (DTState.init P sol)
    have h2 := dtState_cast_eq_fields (outcomeJumpsBefore_zero hist).symm (DTState.init P sol)
    exact dtState_heq_of_eq (outcomeJumpsBefore_snoc_le hist out 0 (Nat.zero_le t)) _ _
      (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm) (h1.2.2.trans h2.2.2.symm)
  | k + 1, hk => by
    have ih := dtRunPrefix_snoc_eq sol hist hvalid ht hl out k (Nat.le_of_succ_le hk)
    have hl_eq := outcomeJumpsBefore_snoc_le hist out k (Nat.le_of_succ_le hk)
    have hstep_eq : snocSeq hist out ⟨k, hk.trans (Nat.le_succ t)⟩ = hist ⟨k, hk⟩ :=
      snocSeq_castSucc hist out ⟨k, hk⟩
    have hstep_heq : ∀ (l₁ l₂ : ℕ) (hlEq : l₁ = l₂)
        (s₁ : DTState P sol k l₁) (s₂ : DTState P sol k l₂) (_ : HEq s₁ s₂)
        (hj₁ hj₂ : k < P.H) (hl₁ : l₁ < P.J) (hl₂ : l₂ < P.J)
        (o₁ o₂ : DTBlockOutcome W) (_ : o₁ = o₂),
        HEq (dtStepOutcome s₁ hj₁ hl₁ o₁) (dtStepOutcome s₂ hj₂ hl₂ o₂) := by
      intro l₁ l₂ hlEq s₁ s₂ hsEq hj₁ hj₂ hl₁ hl₂ o₁ o₂ hoEq
      subst hlEq; subst hsEq; subst hoEq; rfl
    have hvalid' := isValidDTHistory_snoc hvalid ht hl out
    have hres := hstep_heq _ _ hl_eq _ _ ih
      (lt_of_lt_of_le (hk.trans (Nat.le_succ t)) hvalid'.1) (lt_of_lt_of_le hk hvalid.1)
      (hvalid'.2 k (hk.trans (Nat.le_succ t))) (hvalid.2 k hk)
      _ _ hstep_eq
    have hcast1 : HEq (dtRunPrefix sol (snocSeq hist out) hvalid' (k + 1) (hk.trans (Nat.le_succ t)))
        (dtStepOutcome (dtRunPrefix sol (snocSeq hist out) hvalid' k
          ((Nat.le_of_succ_le hk).trans (Nat.le_succ t)))
          (lt_of_lt_of_le (hk.trans (Nat.le_succ t)) hvalid'.1)
          (hvalid'.2 k (hk.trans (Nat.le_succ t)))
          (snocSeq hist out ⟨k, hk.trans (Nat.le_succ t)⟩)) :=
      eqRec_heq _ _
    have hcast2 : HEq (dtRunPrefix sol hist hvalid (k + 1) hk)
        (dtStepOutcome (dtRunPrefix sol hist hvalid k (Nat.le_of_succ_le hk))
          (lt_of_lt_of_le hk hvalid.1) (hvalid.2 k hk) (hist ⟨k, hk⟩)) :=
      eqRec_heq _ _
    exact hcast1.trans (hres.trans hcast2.symm)

lemma dtRun_snoc_heq {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}
    (sol : DQSolution P ℝ b) {t : ℕ} (hist : Fin t → DTBlockOutcome W)
    (hvalid : IsValidDTHistory P hist) (ht : t < P.H) (hl : outcomeJumps hist < P.J)
    (out : DTBlockOutcome W) :
    HEq (dtRun sol (snocSeq hist out) (isValidDTHistory_snoc hvalid ht hl out))
      (dtStepOutcome (dtRun sol hist hvalid) ht hl out) := by
  have hvalid' := isValidDTHistory_snoc hvalid ht hl out
  have hpre := dtRunPrefix_snoc_eq sol hist hvalid ht hl out t le_rfl
  have h1a : HEq (dtRun sol (snocSeq hist out) hvalid')
      (dtRunPrefix sol (snocSeq hist out) hvalid' (t + 1) le_rfl) :=
    eqRec_heq _ _
  have h1b : HEq (dtRunPrefix sol (snocSeq hist out) hvalid' (t + 1) le_rfl)
      (dtStepOutcome (dtRunPrefix sol (snocSeq hist out) hvalid' t (Nat.le_succ t))
        (lt_of_lt_of_le (Nat.lt_succ_self t) hvalid'.1) (hvalid'.2 t (Nat.lt_succ_self t))
        (snocSeq hist out ⟨t, Nat.lt_succ_self t⟩)) :=
    eqRec_heq _ _
  have h1 := h1a.trans h1b
  have h2 : HEq (dtRunPrefix sol hist hvalid t le_rfl) (dtRun sol hist hvalid) :=
    (eqRec_heq _ _).symm
  have hpre' : HEq (dtRunPrefix sol (snocSeq hist out) hvalid' t (Nat.le_succ t))
      (dtRun sol hist hvalid) := hpre.trans h2
  have hl_eq : outcomeJumpsBefore (snocSeq hist out) t = outcomeJumps hist := by
    rw [outcomeJumpsBefore_snoc_le hist out t le_rfl, outcomeJumpsBefore_self]
  have hout : snocSeq hist out ⟨t, Nat.lt_succ_self t⟩ = out := snocSeq_last hist out
  have hstep : ∀ (l₁ l₂ : ℕ) (hlEq : l₁ = l₂)
      (s₁ : DTState P sol t l₁) (s₂ : DTState P sol t l₂) (_ : HEq s₁ s₂)
      (hl₁ : l₁ < P.J) (hl₂ : l₂ < P.J) (o₁ o₂ : DTBlockOutcome W) (_ : o₁ = o₂),
      HEq (dtStepOutcome s₁ ht hl₁ o₁) (dtStepOutcome s₂ ht hl₂ o₂) := by
    intro l₁ l₂ hlEq s₁ s₂ hsEq hl₁ hl₂ o₁ o₂ hoEq
    subst hlEq; subst hsEq; subst hoEq; rfl
  exact h1.trans (hstep _ _ hl_eq _ _ hpre' _ hl _ _ hout)

lemma dtRun_snoc_active_exited {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}
    (sol : DQSolution P ℝ b) {t : ℕ} (hist : Fin t → DTBlockOutcome W)
    (hvalid : IsValidDTHistory P hist) (ht : t < P.H) (hl : outcomeJumps hist < P.J)
    (out : DTBlockOutcome W) :
    (dtRun sol (snocSeq hist out) (isValidDTHistory_snoc hvalid ht hl out)).active =
      (dtStepOutcome (dtRun sol hist hvalid) ht hl out).active ∧
    (dtRun sol (snocSeq hist out) (isValidDTHistory_snoc hvalid ht hl out)).exited =
      (dtStepOutcome (dtRun sol hist hvalid) ht hl out).exited := by
  have hheq := dtRun_snoc_heq sol hist hvalid ht hl out
  have haux : ∀ (l₁ l₂ : ℕ) (hlEq : l₁ = l₂)
      (s₁ : DTState P sol (t + 1) l₁) (s₂ : DTState P sol (t + 1) l₂),
      HEq s₁ s₂ → s₁.active = s₂.active ∧ s₁.exited = s₂.exited := by
    intro l₁ l₂ hlEq s₁ s₂ hsEq
    subst hlEq; subst hsEq; exact ⟨rfl, rfl⟩
  exact haux _ _ (outcomeJumps_snoc hist out) _ _ hheq

noncomputable def dtBlockChildren {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}
    (sol : DQSolution P ℝ b) {t : ℕ} (γ : Simplex (Fin P.gridSize))
    (out : DTBlockOutcome W) (lbl : DTLabel P t) (ht : t < P.H) (hl : lbl.node.jumps < P.J) :
    List (DTLabel P (t + 1)) :=
  match out with
  | .ord Q _ => ordChildrenOf sol γ Q lbl ht hl
  | .jump yj => jumpChildrenOf sol γ yj lbl ht hl

lemma dtBlockChildren_length_le {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}
    (sol : DQSolution P ℝ b) {t : ℕ} (γ : Simplex (Fin P.gridSize))
    (out : DTBlockOutcome W) (lbl : DTLabel P t) (ht : t < P.H) (hl : lbl.node.jumps < P.J) :
    (dtBlockChildren sol γ out lbl ht hl).length ≤ DUConfig.B_DT P := by
  cases out with
  | ord Q _ =>
    dsimp only [dtBlockChildren]
    rw [ordChildrenOf_length]
    unfold DUConfig.B_DT
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  | jump yj =>
    dsimp only [dtBlockChildren]
    rw [jumpChildrenOf_length]
    unfold DUConfig.B_DT
    have h1 : P.gridSize ≤ P.gridSize * (P.maxLevelIdx + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 : 2 * P.gridSize * (P.maxLevelIdx + 1) =
        P.gridSize * (P.maxLevelIdx + 1) + P.gridSize * (P.maxLevelIdx + 1) := by ring
    omega

lemma dtStepOutcome_active_exited {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}
    {sol : DQSolution P ℝ b} {t l : ℕ} (st : DTState P sol t l)
    (ht : t < P.H) (hl : l < P.J) (out : DTBlockOutcome W) :
    let γ := dtChooseMix st ht hl
    let preExit : List (DTLabel P (t + 1)) :=
      (List.finRange st.active.length).flatMap fun i =>
        let lbl := st.active.get i
        let hl_i := lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl
        dtBlockChildren sol γ out lbl ht hl_i
    (dtStepOutcome st ht hl out).active =
      preExit.filter (fun ch => !P.isExited b ch.node.depth ch.cost) ∧
    (dtStepOutcome st ht hl out).exited =
      st.exited ++ (preExit.filter (fun ch => P.isExited b ch.node.depth ch.cost)).map DTLabel.toExited := by
  cases out <;> exact ⟨rfl, rfl⟩

lemma dtStepOutcome_children_weight_le {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}
    {sol : DQSolution P ℝ b} {t l : ℕ} (st : DTState P sol t l)
    (ht : t < P.H) (hl : l < P.J) (out : DTBlockOutcome W) (i : Fin st.active.length) :
    let γ := dtChooseMix st ht hl
    let lbl := st.active.get i
    let hl_i := lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl
    ((dtBlockChildren sol γ out lbl ht hl_i).map DTLabel.weight).sum ≤
    kappa W * lbl.weight := by
  dsimp only
  have hw_nn := st.active_weight_nonneg _ (List.get_mem _ i)
  cases out with
  | ord Q hQ =>
    dsimp only [dtBlockChildren]
    rw [ordChildrenOf_weight_sum]
    nlinarith [one_le_kappa W]
  | jump yj =>
    dsimp only [dtBlockChildren]
    rw [jumpChildrenOf_weight_sum]
    set U := dtMixInput sol (dtChooseMix st ht hl) (st.active.get i) ht
      (lt_of_le_of_lt (st.active_jumps_le _ (List.get_mem _ i)) hl)
    have hcol_le1 : colLoad W U yj.1 ≤ 1 := colLoad_le_one W U yj.1
    have hlam_pos : (0 : ℝ) < (P.lam : ℝ) := Rat.cast_pos.mpr P.lam_pos
    have h1mθ_nn : 0 ≤ (1 - (P.θ : ℝ)) / (P.lam : ℝ) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast P.θ_lt_one.le)) hlam_pos.le
    have hθδ_nn : 0 ≤ (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ) :=
      div_nonneg (mul_nonneg (Rat.cast_nonneg.mpr P.θ_pos.le)
        (sub_nonneg.mpr (by exact_mod_cast P.hδ0_le))) hlam_pos.le
    have hsum1 : (1 - (P.θ : ℝ)) / (P.lam : ℝ) + (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ) = 1 := by
      have hlam_eq := P.lam_eq_real
      field_simp [hlam_pos.ne']; linarith
    have hcoef : ((1 - (P.θ : ℝ)) / (P.lam : ℝ)) * (kappa W * colLoad W U yj.1) +
        (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ) ≤ kappa W := by
      have h1 : kappa W * colLoad W U yj.1 ≤ kappa W := by nlinarith [kappa_pos W]
      have h2 : ((1 - (P.θ : ℝ)) / (P.lam : ℝ)) * (kappa W * colLoad W U yj.1) ≤
          ((1 - (P.θ : ℝ)) / (P.lam : ℝ)) * kappa W := mul_le_mul_of_nonneg_left h1 h1mθ_nn
      have h3 : (P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ) ≤
          ((P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) * kappa W := by nlinarith [one_le_kappa W]
      have h4 : ((1 - (P.θ : ℝ)) / (P.lam : ℝ)) * kappa W +
          ((P.θ : ℝ) * (1 - (P.δ0 : ℝ)) / (P.lam : ℝ)) * kappa W = kappa W := by
        rw [← add_mul, hsum1, one_mul]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcoef hw_nn
    linarith

/-! #### Causal Multi-Block State Machine (`DUBndData`, `permProtInBlk`, `duRunBnd`) -/

section FixedN

variable {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ} {sol : DQSolution P ℝ b}
  (cfg : DUConfig P b sol) (n : ℕ) (hn : cfg.ValidN n)

/-- Canonical `DSFinsetRule` oracle on block `j` for any `P_in` and message subset `S`,
    returning a valid `DSFinsetRule` whenever `P_in ∈ coreBalancedInputs W` and
    `S.card / κ^{q_j} ≤ M_DS`. -/
noncomputable def duDSOracle (j : Fin P.H) (P_in : Simplex X)
    (S : Finset (Fin (exactMsgCount n (R0 W)))) :
    DSFinsetRule X Y (duBlkLen P.H n j.1) (exactMsgCount n (R0 W)) := by
  classical
  exact if h : P_in ∈ coreBalancedInputs W ∧
      (S.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) ≤ DUConfig.M_DS P then
    let hblk := cfg.hDS n hn.hn_DS (duRem P.H n j.1) (duBlkLen P.H n j.1)
      (by rw [duRem_sub_blkLen P.H_pos j.2]; exact duSuffixLen_le_duRem P.H_pos (Nat.succ_le_of_lt j.2) hn.sched.2.2.2.le)
      (hn.hblk_lo j.1)
      (duBlkLen_le_n P.H_pos j.2)
      (duBlkLen_le_duRem P.H_pos j.2)
      P_in h.1 S.card h.2
    DSFinsetRule.ofDSBlockRule S (Classical.choose hblk.2)
  else
    DSFinsetRule.empty X Y (duBlkLen P.H n j.1) (exactMsgCount n (R0 W))

lemma duDSOracle_valid (j : Fin P.H) {P_in : Simplex X} (hP : P_in ∈ coreBalancedInputs W)
    {S : Finset (Fin (exactMsgCount n (R0 W)))}
    (hS : (S.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) ≤ DUConfig.M_DS P) :
    DSFinsetRule.Valid W (duRem P.H n j.1) (duBlkLen P.H n j.1) P_in
      (DUConfig.η_DS P) (DUConfig.τ_DS P) (DUConfig.χ_DS e)
      (duDSOracle cfg n hn j P_in S) := by
  classical
  have hcond : P_in ∈ coreBalancedInputs W ∧
      (S.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) ≤ DUConfig.M_DS P := ⟨hP, hS⟩
  unfold duDSOracle
  simp only [hcond]
  let hblk := cfg.hDS n hn.hn_DS (duRem P.H n j.1) (duBlkLen P.H n j.1)
    (by rw [duRem_sub_blkLen P.H_pos j.2]; exact duSuffixLen_le_duRem P.H_pos (Nat.succ_le_of_lt j.2) hn.sched.2.2.2.le)
    (hn.hblk_lo j.1) (duBlkLen_le_n P.H_pos j.2) (duBlkLen_le_duRem P.H_pos j.2)
    P_in hP S.card hS
  have hspec := Classical.choose_spec hblk.2
  exact DSFinsetRule.valid_ofDSBlockRule W S (Classical.choose hblk.2)
    hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2

lemma duDSOracle_base_sub (j : Fin P.H) (P_in : Simplex X)
    (S : Finset (Fin (exactMsgCount n (R0 W)))) :
    (duDSOracle cfg n hn j P_in S).base ⊆ S := by
  classical
  unfold duDSOracle
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.empty_subset _

lemma duDSOracle_base_eq (j : Fin P.H) {P_in : Simplex X} (hP : P_in ∈ coreBalancedInputs W)
    {S : Finset (Fin (exactMsgCount n (R0 W)))}
    (hS : (S.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) ≤ DUConfig.M_DS P) :
    (duDSOracle cfg n hn j P_in S).base = S := by
  classical
  have hcond : P_in ∈ coreBalancedInputs W ∧
      (S.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) ≤ DUConfig.M_DS P := ⟨hP, hS⟩
  unfold duDSOracle
  simp only [hcond]
  rfl

/-- Maximum possible normal-exit batch size `M_max(n, j) = max 1 ⌊C_1 κ^{q_j}⌋` at boundary `j`. -/
noncomputable def duExitMaxCard (j : Fin (P.H + 1)) : ℕ :=
  max 1 (Nat.floor ((DUConfig.C_1 P : ℝ) * (kappa W) ^ (duRem P.H n j.1)))

lemma duExitMaxCard_pos (j : Fin (P.H + 1)) : 1 ≤ duExitMaxCard (P := P) n j :=
  le_max_left 1 _

/-- Canonical fixed non-feedback `k_list`-list codebook `(cb, ldec)` at boundary `j` (`DU` §4),
    independent of the realized output prefix `y^{t_j}` (Catch #8). -/
noncomputable def duListCode (j : Fin (P.H + 1)) :
    (Fin (duExitMaxCard (P := P) n j) → Fin (duRem P.H n j.1 - duSuffixLen n) → X) ×
    ((Fin (duRem P.H n j.1 - duSuffixLen n) → Y) → Finset (Fin (duExitMaxCard (P := P) n j))) :=
  let hex := TrackC.exists_det_list_code_max W (duRem P.H n j.1 - duSuffixLen n)
    (duExitMaxCard (P := P) n j) cfg.k_list cfg.k_list_ge_one (duExitMaxCard_pos n j)
    cfg.hrho_pos cfg.rho_le_k_list
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

include hn in
lemma duListCode_spec (j : Fin (P.H + 1)) :
    (∀ y_rem, ((duListCode cfg n j).2 y_rem).card ≤ cfg.k_list) ∧
    (∀ idx : Fin (duExitMaxCard (P := P) n j),
      TrackC.listMissProb W (duListCode cfg n j).1 (duListCode cfg n j).2 idx ≤
        2 * (2 * ((DUConfig.C_1 P : ℝ) + 1)) ^ cfg.rho *
          Real.exp (-(duRem P.H n j.1 : ℝ) * ((P.B_minus : ℝ) - (e : ℝ)) +
            (duSuffixLen n : ℝ) * gallagerG W cfg.rho)) := by
  let hex := TrackC.exists_det_list_code_max W (duRem P.H n j.1 - duSuffixLen n)
    (duExitMaxCard (P := P) n j) cfg.k_list cfg.k_list_ge_one (duExitMaxCard_pos n j)
    cfg.hrho_pos cfg.rho_le_k_list
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  refine ⟨hspec.1, fun idx => ?_⟩
  have hmiss := hspec.2 idx
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ1 : 1 ≤ kappa W := one_le_kappa W
  have hpow_ge1 : (1 : ℝ) ≤ (kappa W) ^ (duRem P.H n j.1) := one_le_pow₀ hκ1
  have hM_le : (duExitMaxCard (P := P) n j : ℝ) ≤ ((DUConfig.C_1 P : ℝ) + 1) * (kappa W) ^ (duRem P.H n j.1) := by
    unfold duExitMaxCard
    have hfl : (Nat.floor ((DUConfig.C_1 P : ℝ) * (kappa W) ^ (duRem P.H n j.1)) : ℝ) ≤
        (DUConfig.C_1 P : ℝ) * (kappa W) ^ (duRem P.H n j.1) :=
      Nat.floor_le (by positivity)
    have hC1_nn : (0 : ℝ) ≤ (DUConfig.C_1 P : ℝ) := Nat.cast_nonneg _
    rcases le_total 1 (Nat.floor ((DUConfig.C_1 P : ℝ) * (kappa W) ^ (duRem P.H n j.1))) with hle | hge
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hge]; simp only [Nat.cast_one]; nlinarith
  have h2M_le : 2 * (duExitMaxCard (P := P) n j : ℝ) ≤
      (2 * ((DUConfig.C_1 P : ℝ) + 1)) * (kappa W) ^ (duRem P.H n j.1) := by linarith
  have hrpow_le : (2 * (duExitMaxCard (P := P) n j : ℝ)) ^ cfg.rho ≤
      (2 * ((DUConfig.C_1 P : ℝ) + 1)) ^ cfg.rho *
        Real.exp ((duRem P.H n j.1 : ℝ) * (cfg.rho * R0 W)) := by
    have h1 := Real.rpow_le_rpow (by positivity) h2M_le cfg.hrho_pos.le
    rw [Real.mul_rpow (by positivity) (pow_nonneg hκ_pos.le _)] at h1
    have hpow_eq : ((kappa W) ^ (duRem P.H n j.1)) ^ cfg.rho =
        Real.exp ((duRem P.H n j.1 : ℝ) * (cfg.rho * R0 W)) := by
      rw [kappa_pow_eq_exp_mul_R0, ← Real.exp_mul]
      congr 1; ring
    rwa [hpow_eq] at h1
  have hkn_le_q : duSuffixLen n ≤ duRem P.H n j.1 :=
    duSuffixLen_le_duRem P.H_pos (Nat.lt_succ_iff.mp j.2) hn.sched.2.2.2.le
  have hsub_cast : ((duRem P.H n j.1 - duSuffixLen n : ℕ) : ℝ) =
      (duRem P.H n j.1 : ℝ) - (duSuffixLen n : ℝ) := Nat.cast_sub hkn_le_q
  calc TrackC.listMissProb W (duListCode cfg n j).1 (duListCode cfg n j).2 idx
      ≤ 2 * (2 * (duExitMaxCard (P := P) n j : ℝ)) ^ cfg.rho *
          Real.exp (-((duRem P.H n j.1 - duSuffixLen n : ℕ) : ℝ) * gallagerG W cfg.rho) := hmiss
    _ ≤ 2 * ((2 * ((DUConfig.C_1 P : ℝ) + 1)) ^ cfg.rho *
          Real.exp ((duRem P.H n j.1 : ℝ) * (cfg.rho * R0 W))) *
          Real.exp (-((duRem P.H n j.1 : ℝ) - (duSuffixLen n : ℝ)) * gallagerG W cfg.rho) := by
        rw [hsub_cast]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)) (Real.exp_pos _).le
    _ = 2 * (2 * ((DUConfig.C_1 P : ℝ) + 1)) ^ cfg.rho *
          Real.exp ((duRem P.H n j.1 : ℝ) * (cfg.rho * R0 W - gallagerG W cfg.rho) +
            (duSuffixLen n : ℝ) * gallagerG W cfg.rho) := by
        calc 2 * ((2 * ((DUConfig.C_1 P : ℝ) + 1)) ^ cfg.rho *
              Real.exp ((duRem P.H n j.1 : ℝ) * (cfg.rho * R0 W))) *
              Real.exp (-((duRem P.H n j.1 : ℝ) - (duSuffixLen n : ℝ)) * gallagerG W cfg.rho)
            = 2 * (2 * ((DUConfig.C_1 P : ℝ) + 1)) ^ cfg.rho *
              (Real.exp ((duRem P.H n j.1 : ℝ) * (cfg.rho * R0 W)) *
                Real.exp (-((duRem P.H n j.1 : ℝ) - (duSuffixLen n : ℝ)) * gallagerG W cfg.rho)) := by ring
          _ = 2 * (2 * ((DUConfig.C_1 P : ℝ) + 1)) ^ cfg.rho *
              Real.exp ((duRem P.H n j.1 : ℝ) * (cfg.rho * R0 W) +
                -((duRem P.H n j.1 : ℝ) - (duSuffixLen n : ℝ)) * gallagerG W cfg.rho) := by
              rw [← Real.exp_add]
          _ = 2 * (2 * ((DUConfig.C_1 P : ℝ) + 1)) ^ cfg.rho *
              Real.exp ((duRem P.H n j.1 : ℝ) * (cfg.rho * R0 W - gallagerG W cfg.rho) +
                (duSuffixLen n : ℝ) * gallagerG W cfg.rho) := by
              congr 2; ring
    _ ≤ 2 * (2 * ((DUConfig.C_1 P : ℝ) + 1)) ^ cfg.rho *
          Real.exp (-(duRem P.H n j.1 : ℝ) * ((P.B_minus : ℝ) - (e : ℝ)) +
            (duSuffixLen n : ℝ) * gallagerG W cfg.rho) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hq_nn : (0 : ℝ) ≤ (duRem P.H n j.1 : ℝ) := Nat.cast_nonneg _
        have hdiff : cfg.rho * R0 W - gallagerG W cfg.rho ≤ -((P.B_minus : ℝ) - (e : ℝ)) := by
          linarith [cfg.hrho_ge]
        have hmul := mul_le_mul_of_nonneg_left hdiff hq_nn
        linarith

/-- Shared length-`k_n` zero-error feedback suffix code (`DU` §5). -/
noncomputable def duSuffixCode : FeedbackCode X Y (duSuffixLen n) (zeroErrMaxMsg W (duSuffixLen n)) :=
  Classical.choose (exists_zeroErr_feedbackCode W (duSuffixLen n))

lemma duSuffixCode_maxErr : maxErr W (duSuffixCode (W := W) n) = 0 :=
  Classical.choose_spec (exists_zeroErr_feedbackCode W (duSuffixLen n))

/-- Boundary state data at boundary `j ≤ P.H` of the causal `DU` state machine. -/
structure DUBndData (P : DQParams W e) (sol : DQSolution P ℝ b) (n j : ℕ) where
  stopped : Bool
  l_real : ℕ
  j_stop : ℕ
  hist : Fin j_stop → DTBlockOutcome W
  hvalid : IsValidDTHistory P hist
  hl_eq : outcomeJumps hist = l_real
  hj_stop_le : j_stop ≤ j
  hnot_stopped : stopped = false → j_stop = j ∧ l_real < P.J ∧ j < P.H
  activePairs : List (DTLabel P j_stop × Finset (Fin (exactMsgCount n (R0 W))))
  reserve : Finset (Fin (exactMsgCount n (R0 W)))
  permProt : Finset (Fin (exactMsgCount n (R0 W)))
  exitedBatch : Fin (P.H + 1) → Finset (Fin (exactMsgCount n (R0 W)))

/-- Initial `t = 0` partition of `Fin (exactMsgCount n (R0 W))` with zero root pruning (`DU` §1, Catch #8). -/
noncomputable def duInitReserveCount : ℕ := Nat.floor ((P.ω : ℝ) * (kappa W) ^ n)

noncomputable def duInitRootCount : ℕ := Nat.floor ((1 - (P.ω : ℝ)) * (kappa W) ^ n)

lemma duInit_counts_le : duInitReserveCount (P := P) n + duInitRootCount (P := P) n ≤
    exactMsgCount n (R0 W) := by
  have h1 : (duInitReserveCount (P := P) n : ℝ) ≤ (P.ω : ℝ) * (kappa W) ^ n :=
    Nat.floor_le (mul_nonneg (Rat.cast_nonneg.mpr P.hω_pos.le) (pow_nonneg (kappa_pos W).le n))
  have h2 : (duInitRootCount (P := P) n : ℝ) ≤ (1 - (P.ω : ℝ)) * (kappa W) ^ n :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr P.ω_lt_one.le) (pow_nonneg (kappa_pos W).le n))
  have h3 := kappa_pow_le_exactMsgCount_du W n
  have hR : ((duInitReserveCount (P := P) n + duInitRootCount (P := P) n : ℕ) : ℝ) ≤
      (exactMsgCount n (R0 W) : ℝ) := by push_cast; linarith
  exact_mod_cast hR

/-- **Catch #8**: Initial root rounding excess is at most `2` messages. -/
lemma duInit_excess_le_two :
    exactMsgCount n (R0 W) - (duInitReserveCount (P := P) n + duInitRootCount (P := P) n) ≤ 2 := by
  have h1 : (P.ω : ℝ) * (kappa W) ^ n < (duInitReserveCount (P := P) n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2 : (1 - (P.ω : ℝ)) * (kappa W) ^ n < (duInitRootCount (P := P) n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h3 := exactMsgCount_lt_kappa_pow_add_one_du W n
  have hR : (exactMsgCount n (R0 W) : ℝ) <
      ((duInitReserveCount (P := P) n + duInitRootCount (P := P) n + 3 : ℕ) : ℝ) := by
    push_cast; linarith
  have hN : exactMsgCount n (R0 W) < duInitReserveCount (P := P) n + duInitRootCount (P := P) n + 3 := by
    exact_mod_cast hR
  omega

/-- Initial boundary state at `j = 0`. -/
noncomputable def duInitBndData : DUBndData P sol n 0 :=
  let M_n := exactMsgCount n (R0 W)
  let nRes := duInitReserveCount (P := P) n
  let nRoot := duInitRootCount (P := P) n
  let c0 : P.CostIdx (DQNode.root P).depth := ⟨0, Nat.succ_pos _⟩
  let rootLbl : DTLabel P 0 := ⟨DQNode.root P, rfl, c0, 1, 0⟩
  { stopped := false
    l_real := 0
    j_stop := 0
    hist := Fin.elim0
    hvalid := ⟨Nat.zero_le P.H, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
    hl_eq := by
      unfold outcomeJumps
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _; exact Fin.elim0 s
    hj_stop_le := le_rfl
    hnot_stopped := fun _ => ⟨rfl, P.hJ_pos, P.H_pos⟩
    activePairs := [(rootLbl, Finset.univ.filter fun m : Fin M_n => nRes ≤ m.1 ∧ m.1 < nRes + nRoot)]
    reserve := Finset.univ.filter fun m : Fin M_n => m.1 < nRes
    permProt := Finset.univ.filter fun m : Fin M_n => nRes + nRoot ≤ m.1
    exitedBatch := fun _ => ∅ }

/-- Helper: list of active `DSFinsetRule`s invoked during block `j` from boundary state `st`. -/
noncomputable def duActiveRules (j : Fin P.H) (st : DUBndData P sol n j.1) :
    List (DSFinsetRule X Y (duBlkLen P.H n j.1) (exactMsgCount n (R0 W))) :=
  if hns : st.stopped = false then
    let hinfo := st.hnot_stopped hns
    let dtSt := dtRun sol st.hist st.hvalid
    let γ := dtChooseMix dtSt (hinfo.1.symm ▸ j.2) (st.hl_eq.symm ▸ hinfo.2.1)
    st.activePairs.map fun p =>
      let P_in : Simplex X :=
        if hl : p.1.node.jumps < P.J then
          dtTiltedInput P sol γ p.1 (hinfo.1.symm ▸ j.2) hl
        else cfg.P_star
      duDSOracle cfg n hn j P_in p.2
  else []

/-- Helper: reserve `DSFinsetRule` invoked during block `j` (active iff `¬ stopped ∧ l_real = 0`). -/
noncomputable def duReserveRule (j : Fin P.H) (st : DUBndData P sol n j.1) :
    DSFinsetRule X Y (duBlkLen P.H n j.1) (exactMsgCount n (R0 W)) :=
  if st.stopped = false ∧ st.l_real = 0 then
    duDSOracle cfg n hn j cfg.P_star st.reserve
  else
    DSFinsetRule.empty X Y (duBlkLen P.H n j.1) (exactMsgCount n (R0 W))

/-- All handovers emitted by active rules and the reserve rule at step `t` inside block `j`. -/
noncomputable def duBlockHandovers (j : Fin P.H) (st : DUBndData P sol n j.1)
    (t : Fin (duBlkLen P.H n j.1 + 1)) (pref : Fin t.1 → Y) :
    Finset (Fin (exactMsgCount n (R0 W))) :=
  finsetUnionList ((duActiveRules cfg n hn j st).map fun r => r.handoverAt t pref) ∪
    (duReserveRule cfg n hn j st).handoverAt t pref

/-- Step-by-step evolution of permanent protection inside block `j` (`0 ≤ s ≤ N_j`). -/
noncomputable def duPermProtInBlk (j : Fin P.H) (st : DUBndData P sol n j.1) :
    (s : ℕ) → (hs : s ≤ duBlkLen P.H n j.1) → (Fin s → Y) → Finset (Fin (exactMsgCount n (R0 W)))
  | 0, _, _ =>
      st.permProt ∪ duBlockHandovers cfg n hn j st 0 Fin.elim0
  | s + 1, hs, pref =>
      let prev := duPermProtInBlk j st s (Nat.le_of_succ_le hs) (fun u => pref u.castSucc)
      u0StepNext W P.U0.toSimplex prev (pref (Fin.last s)) ∪
        duBlockHandovers cfg n hn j st ⟨s + 1, Nat.lt_succ_of_le hs⟩ pref

/-- Realized `DTBlockOutcome` of block `j` from its output slice `y_blk`. -/
noncomputable def duOutcomeOfBlk (j : Fin P.H) (y_blk : Fin (duBlkLen P.H n j.1) → Y) :
    DTBlockOutcome W := by
  classical
  let zSet : Finset (Fin (duBlkLen P.H n j.1)) := Finset.univ.filter fun s => y_blk s ∈ ZCols W
  exact if hz : zSet.Nonempty then
    let t_first := zSet.min' hz
    DTBlockOutcome.jump ⟨y_blk t_first, (Finset.mem_filter.mp (Finset.min'_mem zSet hz)).2⟩
  else
    let Q_j := projOptOutput W (empOutputDist (duBlkLen_pos (j := j.1) hn.sched) y_blk)
    DTBlockOutcome.ord Q_j (projOptOutput_mem W _)

/-- One-block boundary transition `DUBndData n j → DUBndData n (j + 1)` (`DU` §§2–5). -/
noncomputable def duNextBnd (j : Fin P.H) (st : DUBndData P sol n j.1)
    (y_blk : Fin (duBlkLen P.H n j.1) → Y) :
    DUBndData P sol n (j.1 + 1) := by
  classical
  let permEnd := duPermProtInBlk cfg n hn j st (duBlkLen P.H n j.1) le_rfl y_blk
  exact if hns : st.stopped = false then
    let hinfo := st.hnot_stopped hns
    let hj_s : st.j_stop < P.H := hinfo.1.symm ▸ j.2
    let hl_s : outcomeJumps st.hist < P.J := st.hl_eq.symm ▸ hinfo.2.1
    let dtSt := dtRun sol st.hist st.hvalid
    let γ := dtChooseMix dtSt hj_s hl_s
    let out := duOutcomeOfBlk cfg n hn j y_blk
    let histNext := snocSeq st.hist out
    let hvalidNext := isValidDTHistory_snoc st.hvalid hj_s hl_s out
    let lNext := st.l_real + if out.isJump then 1 else 0
    let hlEqNext : outcomeJumps histNext = lNext := by
      dsimp only [histNext, lNext]
      rw [outcomeJumps_snoc, st.hl_eq]
    let capFn : DTLabel P (st.j_stop + 1) → ℕ := fun ch =>
      Nat.floor (duScale P (j.1 + 1) lNext * ch.weight * (kappa W) ^ (duRem P.H n (j.1 + 1)))
    -- Pack each parent active label's DS end-tracked survivors into its DT children
    let perParent : List (List (DTLabel P (st.j_stop + 1) × Finset (Fin (exactMsgCount n (R0 W)))) ×
        Finset (Fin (exactMsgCount n (R0 W)))) :=
      st.activePairs.map fun p =>
        if hl_p : p.1.node.jumps < P.J then
          let P_in := dtTiltedInput P sol γ p.1 hj_s hl_p
          let rule := duDSOracle cfg n hn j P_in p.2
          let surv := rule.trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk
          let children : List (DTLabel P (st.j_stop + 1)) :=
            dtBlockChildren sol γ out p.1 hj_s hl_p
          packList surv (children.map fun ch => (ch, capFn ch))
        else ([], p.2)
    let allPreExit : List (DTLabel P (st.j_stop + 1) × Finset (Fin (exactMsgCount n (R0 W)))) :=
      perParent.flatMap Prod.fst
    let allLeftovers : Finset (Fin (exactMsgCount n (R0 W))) :=
      finsetUnionList (perParent.map Prod.snd)
    let isEx : DTLabel P (st.j_stop + 1) → Bool := fun ch => P.isExited b ch.node.depth ch.cost
    let staying := allPreExit.filter fun p => !isEx p.1
    let exiting := allPreExit.filter fun p => isEx p.1
    let isBadExit : DTLabel P (st.j_stop + 1) → Bool := fun ch => decide ((e : ℝ) < ch.planCost - ch.g)
    let badExitMsgs := finsetUnionList ((exiting.filter fun p => isBadExit p.1).map Prod.snd)
    let normExitMsgs := finsetUnionList ((exiting.filter fun p => !isBadExit p.1).map Prod.snd)
    let resSurv := (duReserveRule cfg n hn j st).trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk
    let resHandover := if st.l_real = 0 ∧ out.isJump then resSurv else ∅
    let resNext := if st.l_real = 0 ∧ !out.isJump then resSurv else ∅
    let stopNow : Bool := decide (lNext = P.J ∨ j.1 + 1 = P.H)
    let termDump := if stopNow then finsetUnionList (staying.map Prod.snd) else ∅
    { stopped := stopNow
      l_real := lNext
      j_stop := st.j_stop + 1
      hist := histNext
      hvalid := hvalidNext
      hl_eq := hlEqNext
      hj_stop_le := by have := hinfo.1; omega
      hnot_stopped := fun hfalse => by
        have hnot : ¬ (lNext = P.J ∨ j.1 + 1 = P.H) := by
          simpa [stopNow] using hfalse
        have h1 : st.j_stop + 1 = j.1 + 1 := congrArg Nat.succ hinfo.1
        have h2 : lNext < P.J := by
          have : lNext ≤ P.J := by
            have := hinfo.2.1
            dsimp only [lNext]; split_ifs <;> omega
          omega
        have h3 : j.1 + 1 < P.H := by have := j.2; omega
        exact ⟨h1, h2, h3⟩
      activePairs := if stopNow then [] else staying
      reserve := resNext
      permProt := permEnd ∪ allLeftovers ∪ badExitMsgs ∪ resHandover ∪ termDump
      exitedBatch := fun r => if r.1 = j.1 + 1 then normExitMsgs else st.exitedBatch r }
  else
    { stopped := true
      l_real := st.l_real
      j_stop := st.j_stop
      hist := st.hist
      hvalid := st.hvalid
      hl_eq := st.hl_eq
      hj_stop_le := st.hj_stop_le.trans (Nat.le_succ j.1)
      hnot_stopped := fun h => by simp at h
      activePairs := []
      reserve := ∅
      permProt := permEnd
      exitedBatch := st.exitedBatch }

/-- Run the boundary state machine causally up to boundary `j ≤ P.H` on `y : Fin (duBnd P.H n j) → Y`. -/
noncomputable def duRunBnd :
    (j : ℕ) → (hj : j ≤ P.H) → (Fin (duBnd P.H n j) → Y) → DUBndData P sol n j
  | 0, _, _ => duInitBndData (P := P) (sol := sol) n
  | j + 1, hj, y =>
      let prev := duRunBnd j (Nat.le_of_succ_le hj) (prefixToBnd y j (Nat.le_succ j))
      duNextBnd cfg n hn ⟨j, hj⟩ prev (blockSlice y (Fin.last j))

/-! ### 6. State-Machine Invariants, Full Feedback Code `duCode`, and Suffix Capacity (`DU` §§2, 4, 5) -/

/-- Monotonicity of `trackedAt` along steps of a valid `DSFinsetRule`. -/
lemma DSFinsetRule.Valid.tracked_succ_subset {q N M : ℕ} {P_in : Simplex X} {η τ χ : ℝ}
    {fr : DSFinsetRule X Y N M} (hv : fr.Valid W q N P_in η τ χ)
    (t : Fin N) (pref : Fin t.1 → Y) (y_next : Y) :
    fr.trackedAt t.succ (snocSeq pref y_next) ⊆ fr.trackedAt t.castSucc pref := by
  intro m hm
  have hu : m ∈ fr.trackedAt t.succ (snocSeq pref y_next) ∪ fr.handoverAt t.succ (snocSeq pref y_next) :=
    Finset.mem_union_left _ hm
  rw [hv.step_union] at hu
  exact (Finset.mem_filter.mp hu).1

/-- Normalized permanent-protection budget at boundary `j` (tracks all error sources additively). -/
noncomputable def duPermBudget (j : ℕ) (st : DUBndData P sol n j) : ℝ :=
  (2 + (duBnd P.H n j : ℝ) * (Fintype.card X : ℝ) +
      (j : ℝ) * ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1)) / (kappa W) ^ (duSuffixLen n) +
  ((2 * j * ((DUConfig.B_DT P) ^ P.H + 1) + (if 0 < st.l_real then 1 else 0) : ℕ) : ℝ) *
      DUConfig.τ_DS P +
  2 * (dtRun sol st.hist st.hvalid).badExitWeight +
  (if 0 < st.l_real then 2 * kappa W * (P.ω : ℝ) else 0) +
  (if st.stopped then
    if st.l_real = P.J then (P.a0 : ℝ) / 4
    else duScale P P.H st.l_real * (dtRun sol st.hist st.hvalid).activeWeight
  else 0)

/-- Full structural, cardinality, and disjointness invariant of `DUBndData` at boundary `j ≤ P.H`. -/
structure DUBndInv (j : ℕ) (hj : j ≤ P.H) (st : DUBndData P sol n j) : Prop where
  active_labels : st.stopped = false →
    st.activePairs.map Prod.fst = (dtRun sol st.hist st.hvalid).active
  active_stopped : st.stopped = true → st.activePairs = []
  stopped_j_stop : st.stopped = true → st.l_real < P.J → st.j_stop = P.H ∧ j = P.H
  stopped_at_H : j = P.H → st.stopped = true
  l_real_le_J : st.l_real ≤ P.J
  active_cap : ∀ p ∈ st.activePairs,
    p.2.card ≤ Nat.floor (duScale P j st.l_real * p.1.weight * (kappa W) ^ (duRem P.H n j))
  reserve_bound : st.l_real = 0 →
    (st.reserve.card : ℝ) / (kappa W) ^ (duRem P.H n j) ≤ (1 + DUConfig.η_DS P) ^ j * (P.ω : ℝ)
  reserve_empty_pos : 0 < st.l_real → st.reserve = ∅
  exited_zero : st.exitedBatch ⟨0, Nat.succ_pos P.H⟩ = ∅
  exited_future : ∀ r : Fin (P.H + 1), j < r.1 → st.exitedBatch r = ∅
  exited_card : ∀ r : Fin (P.H + 1), (st.exitedBatch r).card ≤ duExitMaxCard (P := P) n r
  active_pw : (st.activePairs.map Prod.snd).Pairwise Disjoint
  disj_perm_act : Disjoint st.permProt (finsetUnionList (st.activePairs.map Prod.snd))
  disj_perm_res : Disjoint st.permProt st.reserve
  disj_res_act : Disjoint st.reserve (finsetUnionList (st.activePairs.map Prod.snd))
  disj_exit_perm : ∀ r : Fin (P.H + 1), Disjoint (st.exitedBatch r) st.permProt
  disj_exit_res : ∀ r : Fin (P.H + 1), Disjoint (st.exitedBatch r) st.reserve
  disj_exit_act : ∀ r : Fin (P.H + 1),
    Disjoint (st.exitedBatch r) (finsetUnionList (st.activePairs.map Prod.snd))
  disj_exit_pw : ∀ r₁ r₂ : Fin (P.H + 1), r₁ ≠ r₂ → Disjoint (st.exitedBatch r₁) (st.exitedBatch r₂)
  perm_norm_le : (st.permProt.card : ℝ) / (kappa W) ^ (duRem P.H n j) ≤ duPermBudget (P := P) n j st

include cfg in
/-- At `b > B_- + e`, the root label `(j = 0, c = 0)` does NOT exit at `j = 0`. -/
lemma root_not_exited_of_hi :
    P.isExited b (DQNode.root P).depth ⟨0, Nat.succ_pos _⟩ = false := by
  unfold DQParams.isExited
  rw [decide_eq_false_iff_not]
  intro hle
  have hR : (b : ℝ) ≤ (P.B_minus : ℝ) := by
    have hcast := Rat.cast_le (K := ℝ).mpr hle
    simpa [DQParams.costVal] using hcast
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  linarith [cfg.hb_hi]

include cfg hn in
/-- Initial boundary state `duInitBndData` satisfies `DUBndInv 0`. -/
lemma duInitBndData_inv : DUBndInv (P := P) (sol := sol) n 0 (Nat.zero_le P.H)
    (duInitBndData (P := P) (sol := sol) n) := by
  classical
  let M_n := exactMsgCount n (R0 W)
  let nRes := duInitReserveCount (P := P) n
  let nRoot := duInitRootCount (P := P) n
  have hsum_le : nRes + nRoot ≤ M_n := duInit_counts_le n
  have hroot_noex : P.isExited b 0 0 = false := root_not_exited_of_hi cfg
  have hdt0 : (dtRun sol (duInitBndData (P := P) (sol := sol) n).hist
      (duInitBndData (P := P) (sol := sol) n).hvalid).active =
      [⟨DQNode.root P, rfl, 0, 1, 0⟩] ∧
      (dtRun sol (duInitBndData (P := P) (sol := sol) n).hist
      (duInitBndData (P := P) (sol := sol) n).hvalid).exited = [] := by
    have h1 := dtState_cast_eq_fields
      (outcomeJumpsBefore_self (duInitBndData (P := P) (sol := sol) n).hist)
      (dtRunPrefix sol (duInitBndData (P := P) (sol := sol) n).hist
        (duInitBndData (P := P) (sol := sol) n).hvalid 0 le_rfl)
    have h2 := dtState_cast_eq_fields
      (outcomeJumpsBefore_zero (duInitBndData (P := P) (sol := sol) n).hist).symm
      (DTState.init P sol)
    have hact : (dtRun sol (duInitBndData (P := P) (sol := sol) n).hist
        (duInitBndData (P := P) (sol := sol) n).hvalid).active = (DTState.init P sol).active :=
      h1.1.trans h2.1
    have hex : (dtRun sol (duInitBndData (P := P) (sol := sol) n).hist
        (duInitBndData (P := P) (sol := sol) n).hvalid).exited = (DTState.init P sol).exited :=
      h1.2.1.trans h2.2.1
    rw [hact, hex]
    let rootLbl : DTLabel P 0 := ⟨DQNode.root P, rfl, 0, 1, 0⟩
    change (if P.isExited b 0 0 = true then [] else [rootLbl]) = [rootLbl] ∧
      (if P.isExited b 0 0 = true then [rootLbl.toExited] else []) = []
    simp [hroot_noex]
  have hcard_res : (Finset.univ.filter fun m : Fin (exactMsgCount n (R0 W)) =>
      m.1 < duInitReserveCount (P := P) n).card = duInitReserveCount (P := P) n := by
    have hbij : (Finset.univ.filter fun m : Fin M_n => m.1 < nRes).card =
        (Finset.univ : Finset (Fin nRes)).card := by
      refine Finset.card_bij (fun m hm => ⟨m.1, (Finset.mem_filter.mp hm).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 (le_trans (Nat.le_add_right _ _) hsum_le)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
    simpa using hbij
  have hcard_root : (Finset.univ.filter fun m : Fin (exactMsgCount n (R0 W)) =>
      duInitReserveCount (P := P) n ≤ m.1 ∧
      m.1 < duInitReserveCount (P := P) n + duInitRootCount (P := P) n).card =
      duInitRootCount (P := P) n := by
    have hbij : (Finset.univ.filter fun m : Fin M_n => nRes ≤ m.1 ∧ m.1 < nRes + nRoot).card =
        (Finset.univ : Finset (Fin nRoot)).card := by
      refine Finset.card_bij (fun m hm => ⟨m.1 - nRes, by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hm).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun m₁ hm₁ m₂ hm₂ h => by
          have h1 := (Finset.mem_filter.mp hm₁).2.1
          have h2 := (Finset.mem_filter.mp hm₂).2.1
          have hv : m₁.1 - nRes = m₂.1 - nRes := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun i _ => ⟨⟨nRes + i.1, by have := i.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := i.2; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
    simpa using hbij
  have hcard_perm : (Finset.univ.filter fun m : Fin (exactMsgCount n (R0 W)) =>
      duInitReserveCount (P := P) n + duInitRootCount (P := P) n ≤ m.1).card =
      exactMsgCount n (R0 W) - (duInitReserveCount (P := P) n + duInitRootCount (P := P) n) := by
    have hbij : (Finset.univ.filter fun m : Fin M_n => nRes + nRoot ≤ m.1).card =
        (Finset.univ : Finset (Fin (M_n - (nRes + nRoot)))).card := by
      refine Finset.card_bij (fun m hm => ⟨m.1 - (nRes + nRoot), by
          have h1 := (Finset.mem_filter.mp hm).2; have h2 := m.2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun m₁ hm₁ m₂ hm₂ h => by
          have h1 := (Finset.mem_filter.mp hm₁).2
          have h2 := (Finset.mem_filter.mp hm₂).2
          have hv : m₁.1 - (nRes + nRoot) = m₂.1 - (nRes + nRoot) := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun i _ => ⟨⟨nRes + nRoot + i.1, by have := i.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
    simpa using hbij
  refine {
    active_labels := fun _ => by
      rw [hdt0.1]
      dsimp [duInitBndData]
      rfl
    active_stopped := fun h => by simp [duInitBndData] at h
    stopped_j_stop := fun h => by simp [duInitBndData] at h
    stopped_at_H := fun h => absurd h.symm P.H_pos.ne'
    l_real_le_J := Nat.zero_le P.J
    active_cap := fun p hp => by
      change p ∈ [(⟨DQNode.root P, rfl, 0, 1, 0⟩,
        Finset.univ.filter fun m : Fin (exactMsgCount n (R0 W)) =>
          duInitReserveCount (P := P) n ≤ m.1 ∧
          m.1 < duInitReserveCount (P := P) n + duInitRootCount (P := P) n)] at hp
      rw [List.mem_singleton] at hp
      subst hp
      dsimp [duInitBndData]
      rw [hcard_root, duRem_zero]
      have hsc : duScale P 0 0 * 1 * (kappa W) ^ n = (1 - (P.ω : ℝ)) * (kappa W) ^ n := by
        unfold duScale; ring
      rw [hsc]; exact le_rfl
    reserve_bound := fun _ => by
      dsimp [duInitBndData]
      rw [hcard_res, duRem_zero, pow_zero, one_mul]
      have hpow_pos : 0 < (kappa W) ^ n := pow_pos (kappa_pos W) n
      rw [div_le_iff₀ hpow_pos]
      exact Nat.floor_le (mul_nonneg (Rat.cast_nonneg.mpr P.hω_pos.le) hpow_pos.le)
    reserve_empty_pos := fun h => by simp [duInitBndData] at h
    exited_zero := rfl
    exited_future := fun _ _ => rfl
    exited_card := fun r => by dsimp [duInitBndData]; simp
    active_pw := by dsimp [duInitBndData]; simp
    disj_perm_act := by
      dsimp [duInitBndData, finsetUnionList, List.map]
      rw [Finset.union_empty, Finset.disjoint_left]
      intro m hm1 hm2
      have h1 := (Finset.mem_filter.mp hm1).2
      have h2 := (Finset.mem_filter.mp hm2).2.2
      omega
    disj_perm_res := by
      dsimp [duInitBndData]
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have h1 := (Finset.mem_filter.mp hm1).2
      have h2 := (Finset.mem_filter.mp hm2).2
      omega
    disj_res_act := by
      dsimp [duInitBndData, finsetUnionList, List.map]
      rw [Finset.union_empty, Finset.disjoint_left]
      intro m hm1 hm2
      have h1 := (Finset.mem_filter.mp hm1).2
      have h2 := (Finset.mem_filter.mp hm2).2.1
      omega
    disj_exit_perm := fun _ => by dsimp [duInitBndData]; exact Finset.disjoint_empty_left _
    disj_exit_res := fun _ => by dsimp [duInitBndData]; exact Finset.disjoint_empty_left _
    disj_exit_act := fun _ => by dsimp [duInitBndData]; exact Finset.disjoint_empty_left _
    disj_exit_pw := fun _ _ _ => by dsimp [duInitBndData]; exact Finset.disjoint_empty_left _
    perm_norm_le := by
      unfold duPermBudget
      have hbad0 : (dtRun sol (duInitBndData (P := P) (sol := sol) n).hist
          (duInitBndData (P := P) (sol := sol) n).hvalid).badExitWeight = 0 := by
        unfold DTState.badExitWeight
        rw [hdt0.2]; simp
      rw [hbad0]
      dsimp [duInitBndData]
      rw [hcard_perm, duRem_zero, duBnd_zero]
      simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero]
      have h2 : ((M_n - (nRes + nRoot) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast duInit_excess_le_two (P := P) n
      have hκ_pos : 0 < kappa W := kappa_pos W
      have hkn_le : duSuffixLen n ≤ n := hn.sched.2.2.2.le
      have hpow_le : (kappa W) ^ (duSuffixLen n) ≤ (kappa W) ^ n :=
        pow_le_pow_right₀ (one_le_kappa W) hkn_le
      calc ((M_n - (nRes + nRoot) : ℕ) : ℝ) / (kappa W) ^ n
          ≤ 2 / (kappa W) ^ n := div_le_div_of_nonneg_right h2 (pow_nonneg hκ_pos.le n)
        _ ≤ 2 / (kappa W) ^ (duSuffixLen n) :=
            div_le_div_of_nonneg_left (by norm_num) (pow_pos hκ_pos _) hpow_le }

/-- Useful helper: when `st.stopped = false` and `DUBndInv` holds, every active pair has valid `DS`
    inputs and valid `DSFinsetRule`, and `duReserveRule` is valid if `st.l_real = 0`. -/
lemma duActiveRules_valid (j : Fin P.H) (st : DUBndData P sol n j.1)
    (hinv : DUBndInv (P := P) (sol := sol) n j.1 j.2.le st) (hns : st.stopped = false) :
    let hinfo := st.hnot_stopped hns
    let dtSt := dtRun sol st.hist st.hvalid
    let γ := dtChooseMix dtSt (hinfo.1.symm ▸ j.2) (st.hl_eq.symm ▸ hinfo.2.1)
    (∀ p ∈ st.activePairs,
      p.1.node.jumps < P.J ∧
      (p.2.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) ≤ DUConfig.M_DS P ∧
      ∀ (hl : p.1.node.jumps < P.J),
        DSFinsetRule.Valid W (duRem P.H n j.1) (duBlkLen P.H n j.1)
          (dtTiltedInput P sol γ p.1 (hinfo.1.symm ▸ j.2) hl)
          (DUConfig.η_DS P) (DUConfig.τ_DS P) (DUConfig.χ_DS e)
          (duDSOracle cfg n hn j (dtTiltedInput P sol γ p.1 (hinfo.1.symm ▸ j.2) hl) p.2)) ∧
    (st.l_real = 0 →
      (st.reserve.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) ≤ DUConfig.M_DS P ∧
      DSFinsetRule.Valid W (duRem P.H n j.1) (duBlkLen P.H n j.1)
        cfg.P_star (DUConfig.η_DS P) (DUConfig.τ_DS P) (DUConfig.χ_DS e)
        (duReserveRule cfg n hn j st)) := by
  dsimp only
  have hinfo := st.hnot_stopped hns
  set dtSt := dtRun sol st.hist st.hvalid
  set γ := dtChooseMix dtSt (hinfo.1.symm ▸ j.2) (st.hl_eq.symm ▸ hinfo.2.1)
  have hact_eq := hinv.active_labels hns
  have hκ_pos : 0 < kappa W := kappa_pos W
  constructor
  · intro p hp
    have hp_mem : p.1 ∈ dtSt.active := by
      rw [← hact_eq]; exact List.mem_map_of_mem hp
    have hl_p : p.1.node.jumps < P.J :=
      lt_of_le_of_lt (st.hl_eq ▸ dtSt.active_jumps_le p.1 hp_mem) hinfo.2.1
    have hw_nn : 0 ≤ p.1.weight := dtSt.active_weight_nonneg p.1 hp_mem
    have hw_le_S : p.1.weight ≤ (P.S_int : ℝ) := by
      have hmem_w : p.1.weight ∈ dtSt.active.map DTLabel.weight := List.mem_map_of_mem hp_mem
      have h1 : p.1.weight ≤ (dtSt.active.map DTLabel.weight).sum := by
        have hle_sum : ∀ (L : List ℝ) (x : ℝ), (∀ z ∈ L, 0 ≤ z) → x ∈ L → x ≤ L.sum := by
          intro L x hnn hx
          induction L with
          | nil => simp at hx
          | cons a rest ih =>
            simp only [List.mem_cons, List.sum_cons] at hx ⊢
            have hrest_nn : 0 ≤ rest.sum := List.sum_nonneg fun z hz => hnn z (List.mem_cons_of_mem a hz)
            rcases hx with rfl | hx'
            · linarith
            · have ha_nn : 0 ≤ a := hnn a (List.mem_cons_self ..)
              linarith [ih (fun z hz => hnn z (List.mem_cons_of_mem a hz)) hx']
        exact hle_sum (dtSt.active.map DTLabel.weight) p.1.weight
          (fun z hz => by
            obtain ⟨lbl, hlbl, rfl⟩ := List.mem_map.mp hz
            exact dtSt.active_weight_nonneg lbl hlbl) hmem_w
      exact h1.trans dtSt.activeWeight_le_S
    have hcard_le : (p.2.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) ≤ DUConfig.M_DS P := by
      have hpow_pos : 0 < (kappa W) ^ (duRem P.H n j.1) := pow_pos hκ_pos _
      have hcap := hinv.active_cap p hp
      have hfl : (p.2.card : ℝ) ≤ duScale P j.1 st.l_real * p.1.weight * (kappa W) ^ (duRem P.H n j.1) :=
        (Nat.cast_le.mpr hcap).trans (Nat.floor_le (mul_nonneg (mul_nonneg (duScale_nonneg P _ _) hw_nn) hpow_pos.le))
      have hdiv : (p.2.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) ≤ duScale P j.1 st.l_real * p.1.weight :=
        (div_le_iff₀ hpow_pos).mpr hfl
      have hsc_le2 : duScale P j.1 st.l_real ≤ 2 := by
        have h1 := duScale_le_two_mul_lam P j.2.le st.l_real
        have hlam_le1 : (P.lam : ℝ) ^ st.l_real ≤ 1 :=
          pow_le_one₀ (Rat.cast_nonneg.mpr P.lam_pos.le) (by exact_mod_cast P.lam_lt_one.le)
        linarith
      unfold DUConfig.M_DS
      nlinarith
    refine ⟨hl_p, hcard_le, fun hl => duDSOracle_valid cfg n hn j
      (dtTiltedInput_mem_coreBalancedInputs P sol γ p.1 (hinfo.1.symm ▸ j.2) hl) hcard_le⟩
  · intro hl0
    have hres_le : (st.reserve.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) ≤ DUConfig.M_DS P := by
      have hrb := hinv.reserve_bound hl0
      have hpow_le : (1 + DUConfig.η_DS P) ^ j.1 ≤ 1 + 2 * (P.u : ℝ) :=
        P.one_add_u_div_H_pow_le j.2.le
      have hω_le1 : (P.ω : ℝ) ≤ 1 := P.ω_lt_one.le
      have hω_nn : (0 : ℝ) ≤ (P.ω : ℝ) := Rat.cast_nonneg.mpr P.hω_pos.le
      have hu_half : (P.u : ℝ) < 1 / 2 := P.u_lt_half
      unfold DUConfig.M_DS
      have hS_nn : (0 : ℝ) ≤ (P.S_int : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine ⟨hres_le, ?_⟩
    unfold duReserveRule
    simp only [hns, hl0, and_self, ↓reduceIte]
    exact duDSOracle_valid cfg n hn j cfg.hP_star_mem hres_le

/-- Within-block permanent protection normalized cardinality bound (`DU` §2). -/
lemma duPermProtInBlk_norm_le (j : Fin P.H) (st : DUBndData P sol n j.1)
    (hinv : DUBndInv (P := P) (sol := sol) n j.1 j.2.le st)
    (y_blk : Fin (duBlkLen P.H n j.1) → Y) :
    ((duPermProtInBlk cfg n hn j st (duBlkLen P.H n j.1) le_rfl y_blk).card : ℝ) /
      (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
    (st.permProt.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) +
    (duBlkLen P.H n j.1 : ℝ) * (Fintype.card X : ℝ) / (kappa W) ^ (duSuffixLen n) +
    if st.stopped then 0 else (((DUConfig.B_DT P) ^ P.H + 1 : ℕ) : ℝ) * DUConfig.τ_DS P := by
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hblk_le_rem : duBlkLen P.H n j.1 ≤ duRem P.H n j.1 := duBlkLen_le_duRem P.H_pos j.2
  have hq_sub : duRem P.H n j.1 - duBlkLen P.H n j.1 = duRem P.H n (j.1 + 1) :=
    duRem_sub_blkLen P.H_pos j.2
  have hkn_le_q1 : duSuffixLen n ≤ duRem P.H n (j.1 + 1) :=
    duSuffixLen_le_duRem P.H_pos (Nat.succ_le_of_lt j.2) hn.sched.2.2.2.le
  -- Step induction on `s ≤ duBlkLen P.H n j.1`
  have hstep : ∀ (s : ℕ) (hs : s ≤ duBlkLen P.H n j.1),
      ((duPermProtInBlk cfg n hn j st s hs (prefixLen y_blk ⟨s, Nat.lt_succ_of_le hs⟩)).card : ℝ) /
        (kappa W) ^ (duRem P.H n j.1 - s) ≤
      (st.permProt.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) +
      (s : ℝ) * (Fintype.card X : ℝ) / (kappa W) ^ (duSuffixLen n) +
      ∑ t : Fin (s + 1),
        ((duBlockHandovers cfg n hn j st ⟨t.1, Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp t.2).trans hs)⟩
          (prefixLen y_blk ⟨t.1, Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp t.2).trans hs)⟩)).card : ℝ) /
        (kappa W) ^ (duRem P.H n j.1 - t.1) := by
    intro s
    induction s with
    | zero =>
      intro _
      dsimp only [duPermProtInBlk]
      rw [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_div, add_zero, Fin.sum_univ_one]
      have hpow_pos : 0 < (kappa W) ^ (duRem P.H n j.1) := pow_pos hκ_pos _
      have hu : ((st.permProt ∪ duBlockHandovers cfg n hn j st 0 Fin.elim0).card : ℝ) ≤
          (st.permProt.card : ℝ) + ((duBlockHandovers cfg n hn j st 0 Fin.elim0).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hdiv := div_le_div_of_nonneg_right hu hpow_pos.le
      rw [add_div] at hdiv
      have h0eq : duBlockHandovers cfg n hn j st ⟨0, Nat.succ_pos _⟩
          (prefixLen y_blk ⟨0, Nat.succ_pos _⟩) =
          duBlockHandovers cfg n hn j st 0 Fin.elim0 := by
        change duBlockHandovers cfg n hn j st 0 (prefixLen y_blk 0) = _
        rw [prefixLen_zero]
      simpa only [Fin.val_zero, Nat.sub_zero, h0eq] using hdiv
    | succ s ih =>
      intro hs
      have hs_le : s ≤ duBlkLen P.H n j.1 := Nat.le_of_succ_le hs
      have ih' := ih hs_le
      have hq_ge1 : 1 ≤ duRem P.H n j.1 - s := by omega
      have hkn_le_sub : duSuffixLen n ≤ (duRem P.H n j.1 - s) - 1 := by omega
      have hsub_eq : (duRem P.H n j.1 - s) - 1 = duRem P.H n j.1 - (s + 1) := by omega
      have hpref_prev : (fun u : Fin s => prefixLen y_blk ⟨s + 1, Nat.lt_succ_of_le hs⟩ u.castSucc) =
          prefixLen y_blk ⟨s, Nat.lt_succ_of_le hs_le⟩ := rfl
      have hpow_pos : 0 < (kappa W) ^ (duRem P.H n j.1 - (s + 1)) := pow_pos hκ_pos _
      dsimp only [duPermProtInBlk]
      rw [hpref_prev]
      have hu : ((u0StepNext W P.U0.toSimplex
            (duPermProtInBlk cfg n hn j st s hs_le (prefixLen y_blk ⟨s, Nat.lt_succ_of_le hs_le⟩))
            (prefixLen y_blk ⟨s + 1, Nat.lt_succ_of_le hs⟩ (Fin.last s)) ∪
          duBlockHandovers cfg n hn j st ⟨s + 1, Nat.lt_succ_of_le hs⟩
            (prefixLen y_blk ⟨s + 1, Nat.lt_succ_of_le hs⟩)).card : ℝ) ≤
          ((u0StepNext W P.U0.toSimplex
            (duPermProtInBlk cfg n hn j st s hs_le (prefixLen y_blk ⟨s, Nat.lt_succ_of_le hs_le⟩))
            (prefixLen y_blk ⟨s + 1, Nat.lt_succ_of_le hs⟩ (Fin.last s))).card : ℝ) +
          ((duBlockHandovers cfg n hn j st ⟨s + 1, Nat.lt_succ_of_le hs⟩
            (prefixLen y_blk ⟨s + 1, Nat.lt_succ_of_le hs⟩)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hdiv := div_le_div_of_nonneg_right hu hpow_pos.le
      rw [add_div] at hdiv
      have hu0 := u0StepNext_norm_le W P.hU0_Pi hq_ge1 hkn_le_sub
        (duPermProtInBlk cfg n hn j st s hs_le (prefixLen y_blk ⟨s, Nat.lt_succ_of_le hs_le⟩))
        (prefixLen y_blk ⟨s + 1, Nat.lt_succ_of_le hs⟩ (Fin.last s))
      rw [hsub_eq] at hu0
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hcast_s : ((s + 1 : ℕ) : ℝ) * (Fintype.card X : ℝ) / (kappa W) ^ (duSuffixLen n) =
          (s : ℝ) * (Fintype.card X : ℝ) / (kappa W) ^ (duSuffixLen n) +
          (Fintype.card X : ℝ) / (kappa W) ^ (duSuffixLen n) := by push_cast; ring
      rw [hcast_s]
      linarith
  have hend := hstep (duBlkLen P.H n j.1) le_rfl
  have hlast_pref : prefixLen y_blk ⟨duBlkLen P.H n j.1, Nat.lt_succ_self _⟩ = y_blk := rfl
  rw [hq_sub, hlast_pref] at hend
  refine hend.trans ?_
  have hho_bd :
      (∑ t : Fin (duBlkLen P.H n j.1 + 1),
        ((duBlockHandovers cfg n hn j st t (prefixLen y_blk t)).card : ℝ) /
          (kappa W) ^ (duRem P.H n j.1 - t.1)) ≤
      if st.stopped then 0 else (((DUConfig.B_DT P) ^ P.H + 1 : ℕ) : ℝ) * DUConfig.τ_DS P := by
    by_cases hst : st.stopped = true
    · simp only [hst, ↓reduceIte]
      have hzero : ∀ t : Fin (duBlkLen P.H n j.1 + 1),
          duBlockHandovers cfg n hn j st t (prefixLen y_blk t) = ∅ := by
        intro t
        unfold duBlockHandovers duActiveRules duReserveRule
        simp [hst, finsetUnionList, DSFinsetRule.empty]
      simp [hzero]
    · have hns : st.stopped = false := Bool.eq_false_iff.mpr hst
      simp only [hns, Bool.false_eq_true, ↓reduceIte]
      have hrules_val := duActiveRules_valid cfg n hn j st hinv hns
      -- Bound `duBlockHandovers` pointwise by sum over `duActiveRules` + `duReserveRule`
      have hpt : ∀ t : Fin (duBlkLen P.H n j.1 + 1),
          ((duBlockHandovers cfg n hn j st t (prefixLen y_blk t)).card : ℝ) /
            (kappa W) ^ (duRem P.H n j.1 - t.1) ≤
          (((duActiveRules cfg n hn j st).map fun r =>
              ((r.handoverAt t (prefixLen y_blk t)).card : ℝ) /
                (kappa W) ^ (duRem P.H n j.1 - t.1)).sum) +
          (((duReserveRule cfg n hn j st).handoverAt t (prefixLen y_blk t)).card : ℝ) /
            (kappa W) ^ (duRem P.H n j.1 - t.1) := by
        intro t
        have hpow_pos : 0 < (kappa W) ^ (duRem P.H n j.1 - t.1) := pow_pos hκ_pos _
        unfold duBlockHandovers
        have h1 : ((finsetUnionList ((duActiveRules cfg n hn j st).map fun r => r.handoverAt t (prefixLen y_blk t)) ∪
              (duReserveRule cfg n hn j st).handoverAt t (prefixLen y_blk t)).card : ℝ) ≤
            ((finsetUnionList ((duActiveRules cfg n hn j st).map fun r => r.handoverAt t (prefixLen y_blk t))).card : ℝ) +
            (((duReserveRule cfg n hn j st).handoverAt t (prefixLen y_blk t)).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        have h2 := card_finsetUnionList_real_le
          ((duActiveRules cfg n hn j st).map fun r => r.handoverAt t (prefixLen y_blk t))
        have hdiv_list : ∀ (L : List (DSFinsetRule X Y (duBlkLen P.H n j.1) (exactMsgCount n (R0 W)))) (c : ℝ),
            (L.map fun r => ((r.handoverAt t (prefixLen y_blk t)).card : ℝ)).sum / c =
            (L.map fun r => ((r.handoverAt t (prefixLen y_blk t)).card : ℝ) / c).sum := by
          intro L c
          induction L with
          | nil => simp
          | cons a rest ih => simp [add_div, ih]
        have hmap_eq : ((duActiveRules cfg n hn j st).map fun r => r.handoverAt t (prefixLen y_blk t)).map
              (fun s => (s.card : ℝ)) =
            (duActiveRules cfg n hn j st).map fun r => ((r.handoverAt t (prefixLen y_blk t)).card : ℝ) := by
          rw [List.map_map]; rfl
        rw [hmap_eq] at h2
        have h3 := div_le_div_of_nonneg_right (h1.trans (add_le_add h2 le_rfl)) hpow_pos.le
        rw [add_div, hdiv_list] at h3
        exact h3
      calc (∑ t : Fin (duBlkLen P.H n j.1 + 1),
              ((duBlockHandovers cfg n hn j st t (prefixLen y_blk t)).card : ℝ) /
                (kappa W) ^ (duRem P.H n j.1 - t.1))
          ≤ ∑ t : Fin (duBlkLen P.H n j.1 + 1),
              (((duActiveRules cfg n hn j st).map fun r =>
                  ((r.handoverAt t (prefixLen y_blk t)).card : ℝ) /
                    (kappa W) ^ (duRem P.H n j.1 - t.1)).sum +
               (((duReserveRule cfg n hn j st).handoverAt t (prefixLen y_blk t)).card : ℝ) /
                  (kappa W) ^ (duRem P.H n j.1 - t.1)) :=
            Finset.sum_le_sum fun t _ => hpt t
        _ = ((duActiveRules cfg n hn j st).map fun r =>
              ∑ t : Fin (duBlkLen P.H n j.1 + 1),
                ((r.handoverAt t (prefixLen y_blk t)).card : ℝ) /
                  (kappa W) ^ (duRem P.H n j.1 - t.1)).sum +
            ∑ t : Fin (duBlkLen P.H n j.1 + 1),
              (((duReserveRule cfg n hn j st).handoverAt t (prefixLen y_blk t)).card : ℝ) /
                (kappa W) ^ (duRem P.H n j.1 - t.1) := by
            rw [Finset.sum_add_distrib]
            congr 1
            have hswap : ∀ (L : List (DSFinsetRule X Y (duBlkLen P.H n j.1) (exactMsgCount n (R0 W)))),
                (∑ t : Fin (duBlkLen P.H n j.1 + 1),
                  (L.map fun r => ((r.handoverAt t (prefixLen y_blk t)).card : ℝ) /
                    (kappa W) ^ (duRem P.H n j.1 - t.1)).sum) =
                (L.map fun r => ∑ t : Fin (duBlkLen P.H n j.1 + 1),
                  ((r.handoverAt t (prefixLen y_blk t)).card : ℝ) /
                    (kappa W) ^ (duRem P.H n j.1 - t.1)).sum := by
              intro L
              induction L with
              | nil => simp
              | cons a rest ih => simp [Finset.sum_add_distrib, ih]
            exact hswap _
        _ ≤ (((duActiveRules cfg n hn j st).length : ℕ) : ℝ) * DUConfig.τ_DS P + DUConfig.τ_DS P := by
            refine add_le_add ?_ ?_
            · have hle_each : ∀ r ∈ duActiveRules cfg n hn j st,
                  (∑ t : Fin (duBlkLen P.H n j.1 + 1),
                    ((r.handoverAt t (prefixLen y_blk t)).card : ℝ) /
                      (kappa W) ^ (duRem P.H n j.1 - t.1)) ≤ DUConfig.τ_DS P := by
                intro r hr
                unfold duActiveRules at hr
                simp only [hns, ↓reduceDIte, List.mem_map] at hr
                obtain ⟨p, hp, rfl⟩ := hr
                obtain ⟨hl_p, _, hval_p⟩ := hrules_val.1 p hp
                simp only [hl_p, ↓reduceDIte]
                exact (hval_p hl_p).handover_budget y_blk
              have hlist_bd : ∀ (L : List (DSFinsetRule X Y (duBlkLen P.H n j.1) (exactMsgCount n (R0 W))))
                  (f : DSFinsetRule X Y (duBlkLen P.H n j.1) (exactMsgCount n (R0 W)) → ℝ) (c : ℝ),
                  (∀ r ∈ L, f r ≤ c) → (L.map f).sum ≤ (L.length : ℝ) * c := by
                intro L f c h
                induction L with
                | nil => simp
                | cons a rest ih =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
                  have h1 := h a (List.mem_cons_self ..)
                  have h2 := ih (fun r hr => h r (List.mem_cons_of_mem a hr))
                  linarith
              exact hlist_bd _ _ _ hle_each
            · by_cases hl0 : st.l_real = 0
              · exact (hrules_val.2 hl0).2.handover_budget y_blk
              · unfold duReserveRule
                simp only [hl0, and_false, ↓reduceIte, DSFinsetRule.empty, Finset.card_empty,
                  Nat.cast_zero, zero_div, Finset.sum_const_zero]
                unfold DUConfig.τ_DS
                exact div_nonneg (Rat.cast_nonneg.mpr P.hu_pos.le) (by positivity)
        _ ≤ (((DUConfig.B_DT P) ^ P.H + 1 : ℕ) : ℝ) * DUConfig.τ_DS P := by
            have hlen_le : (duActiveRules cfg n hn j st).length ≤ (DUConfig.B_DT P) ^ P.H := by
              unfold duActiveRules
              simp only [hns, ↓reduceDIte, List.length_map]
              have h1 : st.activePairs.length = (dtRun sol st.hist st.hvalid).active.length := by
                rw [← hinv.active_labels hns, List.length_map]
              rw [h1]
              have h2 := (dtRun sol st.hist st.hvalid).active_len_le
              have h3 : (DUConfig.B_DT P) ^ st.j_stop ≤ (DUConfig.B_DT P) ^ P.H :=
                Nat.pow_le_pow_right (DUConfig.B_DT_pos P) (st.hj_stop_le.trans j.2.le)
              exact h2.trans h3
            have hlenR : ((duActiveRules cfg n hn j st).length : ℝ) ≤ ((DUConfig.B_DT P) ^ P.H : ℕ) :=
              Nat.cast_le.mpr hlen_le
            push_cast at hlenR
            have hτ_nn : 0 ≤ DUConfig.τ_DS P := by
              unfold DUConfig.τ_DS
              exact div_nonneg (Rat.cast_nonneg.mpr P.hu_pos.le) (by positivity)
            push_cast
            nlinarith
  linarith

/-- Helper: `duOutcomeOfBlk` characterizes ordinary vs first-jump block outputs. -/
lemma duOutcomeOfBlk_spec (j : Fin P.H) (y_blk : Fin (duBlkLen P.H n j.1) → Y) :
    (duOutcomeOfBlk cfg n hn j y_blk =
      DTBlockOutcome.ord (projOptOutput W (empOutputDist (duBlkLen_pos (j := j.1) hn.sched) y_blk))
        (projOptOutput_mem W _) ∧
      ∀ s : Fin (duBlkLen P.H n j.1), y_blk s ∈ activeOptimalOutputs W) ∨
    (∃ t_first : Fin (duBlkLen P.H n j.1),
      ∃ ht_Z : y_blk t_first ∈ ZCols W,
        duOutcomeOfBlk cfg n hn j y_blk = DTBlockOutcome.jump ⟨y_blk t_first, ht_Z⟩ ∧
        ∀ s : Fin (duBlkLen P.H n j.1), s < t_first → y_blk s ∈ activeOptimalOutputs W) := by
  classical
  let zSet : Finset (Fin (duBlkLen P.H n j.1)) := Finset.univ.filter fun s => y_blk s ∈ ZCols W
  by_cases hz : zSet.Nonempty
  · right
    let t_first := zSet.min' hz
    have ht_Z : y_blk t_first ∈ ZCols W := (Finset.mem_filter.mp (Finset.min'_mem zSet hz)).2
    refine ⟨t_first, ht_Z, ?_, ?_⟩
    · unfold duOutcomeOfBlk
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd hz h
    · intro s hs
      by_contra hnot
      have hsZ : y_blk s ∈ ZCols W := (mem_ZCols_iff W _).mpr hnot
      have hs_mem : s ∈ zSet := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsZ⟩
      have hle := Finset.min'_le zSet s hs_mem
      exact not_lt_of_ge hle hs
  · left
    refine ⟨?_, ?_⟩
    · unfold duOutcomeOfBlk
      dsimp only
      split_ifs with h
      · exact absurd h hz
      · rfl
    · intro s
      by_contra hnot
      have hsZ : y_blk s ∈ ZCols W := (mem_ZCols_iff W _).mpr hnot
      exact hz ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsZ⟩⟩

/-- Standalone helper: `duPermProtInBlk` stays inside `st.permProt ∪ act ∪ reserve`. -/
lemma duPermProtInBlk_subset_active (j : Fin P.H) (st : DUBndData P sol n j.1)
    (hinv : DUBndInv (P := P) (sol := sol) n j.1 j.2.le st) (hns : st.stopped = false)
    (s : ℕ) (hs : s ≤ duBlkLen P.H n j.1) (pref : Fin s → Y) :
    duPermProtInBlk cfg n hn j st s hs pref ⊆
      st.permProt ∪ finsetUnionList (st.activePairs.map Prod.snd) ∪ st.reserve := by
  have hrules_val := duActiveRules_valid cfg n hn j st hinv hns
  have hho_sub : ∀ (t : Fin (duBlkLen P.H n j.1 + 1)) (pt : Fin t.1 → Y),
      duBlockHandovers cfg n hn j st t pt ⊆
        st.permProt ∪ finsetUnionList (st.activePairs.map Prod.snd) ∪ st.reserve := by
    intro t pt
    unfold duBlockHandovers
    refine Finset.union_subset ?_ ?_
    · refine Finset.Subset.trans ?_ (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
      refine finsetUnionList_subset fun S hS => ?_
      rw [List.mem_map] at hS
      obtain ⟨r, hr, rfl⟩ := hS
      unfold duActiveRules at hr
      simp only [hns, ↓reduceDIte, List.mem_map] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      obtain ⟨hl_p, _, hval_p⟩ := hrules_val.1 p hp
      simp only [hl_p, ↓reduceDIte]
      exact ((hval_p hl_p).handover_sub _ _).trans
        ((duDSOracle_base_sub cfg n hn j _ p.2).trans fun m hm =>
          mem_finsetUnionList.mpr ⟨p.2, List.mem_map_of_mem hp, hm⟩)
    · refine Finset.Subset.trans ?_ Finset.subset_union_right
      by_cases hl0 : st.l_real = 0
      · have hrb : (duReserveRule cfg n hn j st).base ⊆ st.reserve := by
          unfold duReserveRule
          simp only [hns, hl0, and_self, ↓reduceIte]
          exact duDSOracle_base_sub cfg n hn j _ _
        exact ((hrules_val.2 hl0).2.handover_sub _ _).trans hrb
      · unfold duReserveRule; simp [hl0, DSFinsetRule.empty]
  induction s with
  | zero =>
    dsimp only [duPermProtInBlk]
    exact Finset.union_subset
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
      (hho_sub 0 Fin.elim0)
  | succ s ih =>
    dsimp only [duPermProtInBlk]
    exact Finset.union_subset ((u0StepNext_subset _ _ _ _).trans (ih _ _))
      (hho_sub ⟨s + 1, Nat.lt_succ_of_le hs⟩ pref)

/-- Standalone helper: `duPermProtInBlk` is disjoint from every tracked set of a valid `DS` rule
    whose base is disjoint from `st.permProt` and all other invoked rules. -/
lemma duPermProtInBlk_disj_tracked (j : Fin P.H) (st : DUBndData P sol n j.1)
    (hinv : DUBndInv (P := P) (sol := sol) n j.1 j.2.le st) (hns : st.stopped = false)
    (y_blk : Fin (duBlkLen P.H n j.1) → Y)
    (r : DSFinsetRule X Y (duBlkLen P.H n j.1) (exactMsgCount n (R0 W)))
    {P_in : Simplex X} (hv : r.Valid W (duRem P.H n j.1) (duBlkLen P.H n j.1) P_in
      (DUConfig.η_DS P) (DUConfig.τ_DS P) (DUConfig.χ_DS e))
    (hdp : Disjoint st.permProt r.base)
    (hda : ∀ r' ∈ duActiveRules cfg n hn j st, r' ≠ r → Disjoint r'.base r.base)
    (hdr : duReserveRule cfg n hn j st ≠ r → Disjoint (duReserveRule cfg n hn j st).base r.base) :
    ∀ (s : ℕ) (hs : s ≤ duBlkLen P.H n j.1),
      Disjoint (duPermProtInBlk cfg n hn j st s hs (prefixLen y_blk ⟨s, Nat.lt_succ_of_le hs⟩))
        (r.trackedAt ⟨s, Nat.lt_succ_of_le hs⟩ (prefixLen y_blk ⟨s, Nat.lt_succ_of_le hs⟩)) := by
  have hrules_val := duActiveRules_valid cfg n hn j st hinv hns
  have hho_disj : ∀ (t : Fin (duBlkLen P.H n j.1 + 1)),
      Disjoint (duBlockHandovers cfg n hn j st t (prefixLen y_blk t))
        (r.trackedAt t (prefixLen y_blk t)) := by
    intro t
    unfold duBlockHandovers
    rw [Finset.disjoint_union_left]
    constructor
    · rw [disjoint_finsetUnionList_left]
      intro S hS
      rw [List.mem_map] at hS
      obtain ⟨r', hr', rfl⟩ := hS
      by_cases hEq : r' = r
      · subst hEq
        cases t using Fin.cases with
        | zero => simpa only [prefixLen_zero] using hv.init_disj.symm
        | succ t' =>
          simpa only [prefixLen_succ_eq_snoc] using
            (hv.step_disj t' (prefixLen y_blk t'.castSucc) (y_blk t')).symm
      · have hbase' : r'.handoverAt t (prefixLen y_blk t) ⊆ r'.base := by
          unfold duActiveRules at hr'
          simp only [hns, ↓reduceDIte, List.mem_map] at hr'
          obtain ⟨p, hp, rfl⟩ := hr'
          obtain ⟨hl_p, _, hval_p⟩ := hrules_val.1 p hp
          simp only [hl_p, ↓reduceDIte]
          exact (hval_p hl_p).handover_sub t _
        exact (hda r' hr' hEq).mono hbase' (hv.tracked_sub t _)
    · by_cases hEq : duReserveRule cfg n hn j st = r
      · rw [hEq]
        cases t using Fin.cases with
        | zero => simpa only [prefixLen_zero] using hv.init_disj.symm
        | succ t' =>
          simpa only [prefixLen_succ_eq_snoc] using
            (hv.step_disj t' (prefixLen y_blk t'.castSucc) (y_blk t')).symm
      · have hbase_res : (duReserveRule cfg n hn j st).handoverAt t (prefixLen y_blk t) ⊆
            (duReserveRule cfg n hn j st).base := by
          by_cases hl0 : st.l_real = 0
          · exact (hrules_val.2 hl0).2.handover_sub t _
          · unfold duReserveRule; simp [hl0, DSFinsetRule.empty]
        exact (hdr hEq).mono hbase_res (hv.tracked_sub t _)
  intro s
  induction s with
  | zero =>
    intro _
    dsimp only [duPermProtInBlk]
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_of_subset_right (hv.tracked_sub _ _) hdp, ?_⟩
    have h0 := hho_disj 0
    have hmk : (⟨0, Nat.succ_pos (duBlkLen P.H n j.1)⟩ : Fin (duBlkLen P.H n j.1 + 1)) = 0 := rfl
    rw [hmk, prefixLen_zero]
    simpa only [prefixLen_zero] using h0
  | succ s ih =>
    intro hs
    dsimp only [duPermProtInBlk]
    rw [Finset.disjoint_union_left]
    refine ⟨?_, hho_disj ⟨s + 1, Nat.lt_succ_of_le hs⟩⟩
    have hsub_tr : r.trackedAt ⟨s + 1, Nat.lt_succ_of_le hs⟩ (prefixLen y_blk ⟨s + 1, Nat.lt_succ_of_le hs⟩) ⊆
        r.trackedAt ⟨s, Nat.lt_succ_of_le (Nat.le_of_succ_le hs)⟩
          (prefixLen y_blk ⟨s, Nat.lt_succ_of_le (Nat.le_of_succ_le hs)⟩) := by
      have h1 := hv.tracked_succ_subset ⟨s, hs⟩ (prefixLen y_blk (⟨s, hs⟩ : Fin _).castSucc) (y_blk ⟨s, hs⟩)
      rw [← prefixLen_succ_eq_snoc y_blk ⟨s, hs⟩] at h1
      exact h1
    exact (ih (Nat.le_of_succ_le hs)).mono (u0StepNext_subset _ _ _ _) hsub_tr

/-- **Inductive preservation of `DUBndInv` across one block transition `duNextBnd`**. -/
lemma duNextBnd_inv (j : Fin P.H) (st : DUBndData P sol n j.1)
    (hinv : DUBndInv (P := P) (sol := sol) n j.1 j.2.le st)
    (y_blk : Fin (duBlkLen P.H n j.1) → Y) :
    DUBndInv (P := P) (sol := sol) n (j.1 + 1) (Nat.succ_le_of_lt j.2)
      (duNextBnd cfg n hn j st y_blk) := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ1 : 1 ≤ kappa W := one_le_kappa W
  have hpow1_pos : 0 < (kappa W) ^ (duRem P.H n (j.1 + 1)) := pow_pos hκ_pos _
  have hpow0_pos : 0 < (kappa W) ^ (duRem P.H n j.1) := pow_pos hκ_pos _
  have hkn_le_q1 : duSuffixLen n ≤ duRem P.H n (j.1 + 1) :=
    duSuffixLen_le_duRem P.H_pos (Nat.succ_le_of_lt j.2) hn.sched.2.2.2.le
  have hq_sub : duRem P.H n j.1 - duBlkLen P.H n j.1 = duRem P.H n (j.1 + 1) :=
    duRem_sub_blkLen P.H_pos j.2
  have hpermEnd_bd := duPermProtInBlk_norm_le cfg n hn j st hinv y_blk
  by_cases hns : st.stopped = false
  · -- Active transition (`st.stopped = false`)
    have hinfo := st.hnot_stopped hns
    have hj_s : st.j_stop < P.H := hinfo.1.symm ▸ j.2
    have hl_s : outcomeJumps st.hist < P.J := st.hl_eq.symm ▸ hinfo.2.1
    set dtSt := dtRun sol st.hist st.hvalid
    set γ := dtChooseMix dtSt hj_s hl_s
    set out := duOutcomeOfBlk cfg n hn j y_blk
    set histNext := snocSeq st.hist out
    have hvalidNext := isValidDTHistory_snoc st.hvalid hj_s hl_s out
    set lNext := st.l_real + if out.isJump then 1 else 0
    have hlNext_le_J : lNext ≤ P.J := by
      have := hinfo.2.1; dsimp only [lNext]; split_ifs <;> omega
    have hrules_val := duActiveRules_valid cfg n hn j st hinv hns
    have hpermEnd_sub : duPermProtInBlk cfg n hn j st (duBlkLen P.H n j.1) le_rfl y_blk ⊆
        st.permProt ∪ finsetUnionList (st.activePairs.map Prod.snd) ∪ st.reserve :=
      duPermProtInBlk_subset_active cfg n hn j st hinv hns _ le_rfl y_blk
    -- Now unfold `duNextBnd` and prove each field of `DUBndInv`!
    let capFn : DTLabel P (st.j_stop + 1) → ℕ := fun ch =>
      Nat.floor (duScale P (j.1 + 1) lNext * ch.weight * (kappa W) ^ (duRem P.H n (j.1 + 1)))
    let childFn : (lbl : DTLabel P st.j_stop) → lbl.node.jumps < P.J → List (DTLabel P (st.j_stop + 1)) :=
      fun lbl hl_p => dtBlockChildren sol γ out lbl hj_s hl_p
    let parentPack : (DTLabel P st.j_stop × Finset (Fin (exactMsgCount n (R0 W)))) →
        List (DTLabel P (st.j_stop + 1) × Finset (Fin (exactMsgCount n (R0 W)))) ×
        Finset (Fin (exactMsgCount n (R0 W))) := fun p =>
      if hl_p : p.1.node.jumps < P.J then
        let P_in := dtTiltedInput P sol γ p.1 hj_s hl_p
        let rule := duDSOracle cfg n hn j P_in p.2
        let surv := rule.trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk
        packList surv ((childFn p.1 hl_p).map fun ch => (ch, capFn ch))
      else ([], p.2)
    let perParent := st.activePairs.map parentPack
    let allPreExit := perParent.flatMap Prod.fst
    let allLeftovers := finsetUnionList (perParent.map Prod.snd)
    let isEx : DTLabel P (st.j_stop + 1) → Bool := fun ch => P.isExited b ch.node.depth ch.cost
    let staying := allPreExit.filter fun p => !isEx p.1
    let exiting := allPreExit.filter fun p => isEx p.1
    let isBadExit : DTLabel P (st.j_stop + 1) → Bool := fun ch => decide ((e : ℝ) < ch.planCost - ch.g)
    let badExitMsgs := finsetUnionList ((exiting.filter fun p => isBadExit p.1).map Prod.snd)
    let normExitMsgs := finsetUnionList ((exiting.filter fun p => !isBadExit p.1).map Prod.snd)
    let resSurv := (duReserveRule cfg n hn j st).trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk
    let resHandover := if st.l_real = 0 ∧ out.isJump then resSurv else ∅
    let resNext := if st.l_real = 0 ∧ !out.isJump then resSurv else ∅
    let stopNow : Bool := decide (lNext = P.J ∨ j.1 + 1 = P.H)
    let termDump := if stopNow then finsetUnionList (staying.map Prod.snd) else ∅
    let permEnd := duPermProtInBlk cfg n hn j st (duBlkLen P.H n j.1) le_rfl y_blk
    -- Key Fact A: `allPreExit.map Prod.fst` equals the preExit list of `dtStepOutcome dtSt hj_s hl_s out`!
    let dtPreExit : List (DTLabel P (st.j_stop + 1)) :=
      (List.finRange dtSt.active.length).flatMap fun i =>
        let lbl := dtSt.active.get i
        let hl_i : lbl.node.jumps < P.J := lt_of_le_of_lt (dtSt.active_jumps_le _ (List.get_mem _ i)) hl_s
        childFn lbl hl_i
    have hallPre_fst : allPreExit.map Prod.fst = dtPreExit := by
      dsimp only [allPreExit, perParent, dtPreExit]
      rw [List.map_flatMap, List.flatMap_map]
      have haux : ∀ (L : List (DTLabel P st.j_stop × Finset (Fin (exactMsgCount n (R0 W)))))
          (hL : ∀ p ∈ L, p.1.node.jumps < P.J),
          (L.flatMap fun p => (parentPack p).1.map Prod.fst) =
          (L.map Prod.fst).flatMap fun lbl =>
            if hl_p : lbl.node.jumps < P.J then childFn lbl hl_p else [] := by
        intro L hL
        induction L with
        | nil => rfl
        | cons p rest ih =>
          have hlp : p.1.node.jumps < P.J := hL p (List.mem_cons_self ..)
          simp only [List.flatMap_cons, List.map_cons, parentPack, hlp, ↓reduceDIte]
          rw [packList_fst, List.map_map]
          have h1 : (Prod.fst ∘ fun ch : DTLabel P (st.j_stop + 1) => (ch, capFn ch)) = id := rfl
          rw [h1, List.map_id]
          rw [ih fun q hq => hL q (List.mem_cons_of_mem p hq)]
      rw [haux st.activePairs (fun p hp => (hrules_val.1 p hp).1)]
      rw [hinv.active_labels hns]
      have hfin_flat : ∀ (M : List (DTLabel P st.j_stop))
          (f : (lbl : DTLabel P st.j_stop) → lbl.node.jumps < P.J → List (DTLabel P (st.j_stop + 1)))
          (hM : ∀ lbl ∈ M, lbl.node.jumps < P.J),
          (M.flatMap fun lbl => if hl : lbl.node.jumps < P.J then f lbl hl else []) =
          (List.finRange M.length).flatMap fun i => f (M.get i) (hM _ (List.get_mem _ i)) := by
        intro M f hM
        induction M with
        | nil => simp
        | cons a rest ih =>
          simp only [List.flatMap_cons, List.length_cons, List.finRange_succ, List.get_eq_getElem]
          have ha : a.node.jumps < P.J := hM a (List.mem_cons_self ..)
          simp only [ha, ↓reduceDIte]
          congr 1
          rw [List.flatMap_map]
          exact ih (fun lbl hlbl => hM lbl (List.mem_cons_of_mem a hlbl))
      exact hfin_flat dtSt.active childFn
        (fun lbl hlbl => lt_of_le_of_lt (dtSt.active_jumps_le lbl hlbl) hl_s)
    -- Relate `dtPreExit` to `(dtRun sol histNext hvalidNext).active` and `.exited`!
    have hdtNext := dtRun_snoc_active_exited sol st.hist st.hvalid hj_s hl_s out
    have hdtStep := dtStepOutcome_active_exited dtSt hj_s hl_s out
    have hdtNext_act_eq : (dtRun sol histNext hvalidNext).active = dtPreExit.filter fun ch => !isEx ch :=
      hdtNext.1.trans hdtStep.1
    have hdtNext_ex_eq : (dtRun sol histNext hvalidNext).exited =
        dtSt.exited ++ (dtPreExit.filter isEx).map DTLabel.toExited :=
      hdtNext.2.trans hdtStep.2
    have hstay_fst : staying.map Prod.fst = (dtRun sol histNext hvalidNext).active := by
      have h1 : staying.map Prod.fst = dtPreExit.filter fun ch => !isEx ch := by
        dsimp only [staying]
        rw [← hallPre_fst]
        clear hallPre_fst
        induction allPreExit with
        | nil => rfl
        | cons a rest ih =>
          cases h : isEx a.1 <;> simp [h, ih]
      exact h1.trans hdtNext_act_eq.symm
    have hexit_fst : exiting.map Prod.fst = dtPreExit.filter isEx := by
      dsimp only [exiting]
      rw [← hallPre_fst]
      clear hallPre_fst
      induction allPreExit with
      | nil => rfl
      | cons a rest ih =>
        cases h : isEx a.1 <;> simp [h, ih]
    have hdtNext_exited : (dtRun sol histNext hvalidNext).exited =
        dtSt.exited ++ (exiting.map fun p => p.1.toExited) := by
      have hmap : exiting.map (fun p => p.1.toExited) = (dtPreExit.filter isEx).map DTLabel.toExited := by
        rw [← hexit_fst, List.map_map]; rfl
      rw [hmap]
      exact hdtNext_ex_eq
    -- Key Fact B: Per-parent packing properties (cap, subsets, disjointness, leftover bound)
    have hpack_cap : ∀ p ∈ allPreExit, p.2.card ≤ capFn p.1 := by
      intro p hp
      dsimp only [allPreExit, perParent] at hp
      rw [List.mem_flatMap] at hp
      obtain ⟨q, hq, hpq⟩ := hp
      rw [List.mem_map] at hq
      obtain ⟨par, hpar, rfl⟩ := hq
      dsimp only [parentPack] at hpq
      have hl_par := (hrules_val.1 par hpar).1
      simp only [hl_par, ↓reduceDIte] at hpq
      exact packList_cap_le capFn _ _ p hpq
    -- Disjointness of `allPreExit.map Prod.snd`, `allLeftovers`, `permEnd`, `resSurv`, `exitedBatch`
    have hpar_sub : ∀ par ∈ st.activePairs,
        finsetUnionList ((parentPack par).1.map Prod.snd) ∪ (parentPack par).2 ⊆ par.2 ∧
        Disjoint (finsetUnionList ((parentPack par).1.map Prod.snd)) (parentPack par).2 ∧
        ((parentPack par).1.map Prod.snd).Pairwise Disjoint := by
      intro par hpar
      have hl_par := (hrules_val.1 par hpar).1
      have hval_par := (hrules_val.1 par hpar).2.2 hl_par
      dsimp only [parentPack]
      simp only [hl_par, ↓reduceDIte]
      refine ⟨?_, packList_disjoint_rem _ _, packList_pairwise _ _⟩
      rw [packList_union]
      exact (hval_par.tracked_sub _ _).trans (duDSOracle_base_sub cfg n hn j _ par.2)
    have hallPre_pw_and_left :
        (allPreExit.map Prod.snd).Pairwise Disjoint ∧
        Disjoint (finsetUnionList (allPreExit.map Prod.snd)) allLeftovers ∧
        finsetUnionList (allPreExit.map Prod.snd) ∪ allLeftovers ⊆
          finsetUnionList (st.activePairs.map Prod.snd) := by
      have hgen : ∀ (L : List (DTLabel P st.j_stop × Finset (Fin (exactMsgCount n (R0 W))))),
          (L.map Prod.snd).Pairwise Disjoint →
          (∀ par ∈ L, finsetUnionList ((parentPack par).1.map Prod.snd) ∪ (parentPack par).2 ⊆ par.2 ∧
            Disjoint (finsetUnionList ((parentPack par).1.map Prod.snd)) (parentPack par).2 ∧
            ((parentPack par).1.map Prod.snd).Pairwise Disjoint) →
          (((L.map parentPack).flatMap Prod.fst).map Prod.snd).Pairwise Disjoint ∧
          Disjoint (finsetUnionList (((L.map parentPack).flatMap Prod.fst).map Prod.snd))
            (finsetUnionList ((L.map parentPack).map Prod.snd)) ∧
          finsetUnionList (((L.map parentPack).flatMap Prod.fst).map Prod.snd) ∪
            finsetUnionList ((L.map parentPack).map Prod.snd) ⊆
            finsetUnionList (L.map Prod.snd) := by
        intro L
        induction L with
        | nil => intro _ _; simp [finsetUnionList]
        | cons a rest ih =>
          intro hpw hprops
          simp only [List.map_cons, List.pairwise_cons] at hpw
          have ha := hprops a (List.mem_cons_self ..)
          have ⟨hih_pw, hih_disj, hih_sub⟩ := ih hpw.2 fun par hpar => hprops par (List.mem_cons_of_mem a hpar)
          have ha_disj_rest : Disjoint a.2 (finsetUnionList (rest.map Prod.snd)) :=
            disjoint_finsetUnionList_right.mpr hpw.1
          have ha_pack_sub : finsetUnionList ((parentPack a).1.map Prod.snd) ⊆ a.2 :=
            Finset.Subset.trans Finset.subset_union_left ha.1
          have ha_rem_sub : (parentPack a).2 ⊆ a.2 :=
            Finset.Subset.trans Finset.subset_union_right ha.1
          have hrest_pack_sub : finsetUnionList (((rest.map parentPack).flatMap Prod.fst).map Prod.snd) ⊆
              finsetUnionList (rest.map Prod.snd) := Finset.Subset.trans Finset.subset_union_left hih_sub
          have hrest_rem_sub : finsetUnionList ((rest.map parentPack).map Prod.snd) ⊆
              finsetUnionList (rest.map Prod.snd) := Finset.Subset.trans Finset.subset_union_right hih_sub
          simp only [List.map_cons, List.flatMap_cons, List.map_append, finsetUnionList_append, finsetUnionList]
          refine ⟨?_, ?_, ?_⟩
          · exact pairwise_append_of_disjoint ha.2.2 hih_pw
              (ha_disj_rest.mono ha_pack_sub hrest_pack_sub)
          · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
            exact ⟨⟨ha.2.1, ha_disj_rest.mono ha_pack_sub hrest_rem_sub⟩,
              ⟨(ha_disj_rest.mono ha_rem_sub hrest_pack_sub).symm, hih_disj⟩⟩
          · refine Finset.union_subset
              (Finset.union_subset (ha_pack_sub.trans Finset.subset_union_left)
                (hrest_pack_sub.trans Finset.subset_union_right))
              (Finset.union_subset (ha_rem_sub.trans Finset.subset_union_left)
                (hrest_rem_sub.trans Finset.subset_union_right))
      exact hgen st.activePairs hinv.active_pw hpar_sub
    have hallPre_sub_act : finsetUnionList (allPreExit.map Prod.snd) ⊆
        finsetUnionList (st.activePairs.map Prod.snd) :=
      Finset.Subset.trans Finset.subset_union_left hallPre_pw_and_left.2.2
    have hleft_sub_act : allLeftovers ⊆ finsetUnionList (st.activePairs.map Prod.snd) :=
      Finset.Subset.trans Finset.subset_union_right hallPre_pw_and_left.2.2
    -- Disjointness of `permEnd` from `allPreExit ∪ allLeftovers` and `resSurv`!
    have hpermEnd_disj_allPre_left :
        Disjoint permEnd (finsetUnionList (allPreExit.map Prod.snd) ∪ allLeftovers) := by
      have hgen : ∀ par ∈ st.activePairs,
          Disjoint permEnd (finsetUnionList ((parentPack par).1.map Prod.snd) ∪ (parentPack par).2) := by
        intro par hpar
        have hl_par := (hrules_val.1 par hpar).1
        have hval_par := (hrules_val.1 par hpar).2.2 hl_par
        let P_in := dtTiltedInput P sol γ par.1 hj_s hl_par
        let r := duDSOracle cfg n hn j P_in par.2
        have hpack_u : finsetUnionList ((parentPack par).1.map Prod.snd) ∪ (parentPack par).2 =
            r.trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk := by
          dsimp only [parentPack]
          simp only [hl_par, ↓reduceDIte]
          exact packList_union _ _
        rw [hpack_u]
        have hr_base : r.base = par.2 :=
          duDSOracle_base_eq cfg n hn j
            (dtTiltedInput_mem_coreBalancedInputs P sol γ par.1 hj_s hl_par)
            (hrules_val.1 par hpar).2.1
        have hdp : Disjoint st.permProt r.base := by
          rw [hr_base]
          exact (disjoint_finsetUnionList_right.mp hinv.disj_perm_act) par.2 (List.mem_map_of_mem hpar)
        have hda : ∀ r' ∈ duActiveRules cfg n hn j st, r' ≠ r → Disjoint r'.base r.base := by
          intro r' hr' hne
          unfold duActiveRules at hr'
          simp only [hns, ↓reduceDIte, List.mem_map] at hr'
          obtain ⟨par', hpar', rfl⟩ := hr'
          have hl_par' := (hrules_val.1 par' hpar').1
          have hr'_base : (duDSOracle cfg n hn j (if hl : par'.1.node.jumps < P.J then
              dtTiltedInput P sol γ par'.1 hj_s hl else cfg.P_star) par'.2).base = par'.2 := by
            simp only [hl_par', ↓reduceDIte]
            exact duDSOracle_base_eq cfg n hn j
              (dtTiltedInput_mem_coreBalancedInputs P sol γ par'.1 hj_s hl_par')
              (hrules_val.1 par' hpar').2.1
          rw [hr'_base, hr_base]
          have hpar_ne : par' ≠ par := by
            intro hEq; subst hEq
            apply hne
            simp only [hl_par, ↓reduceDIte]; rfl
          have hpw_mem : ∀ (L : List (DTLabel P st.j_stop × Finset (Fin (exactMsgCount n (R0 W))))),
              (L.map Prod.snd).Pairwise Disjoint →
              ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint a.2 b.2 := by
            intro L hpw a ha b hb hab
            induction L with
            | nil => simp at ha
            | cons x rest ih =>
              simp only [List.map_cons, List.pairwise_cons] at hpw
              simp only [List.mem_cons] at ha hb
              rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
              · exact (hab rfl).elim
              · exact hpw.1 b.2 (List.mem_map_of_mem hb')
              · exact (hpw.1 a.2 (List.mem_map_of_mem ha')).symm
              · exact ih hpw.2 ha' hb'
          exact hpw_mem st.activePairs hinv.active_pw par' hpar' par hpar hpar_ne
        have hdr : duReserveRule cfg n hn j st ≠ r → Disjoint (duReserveRule cfg n hn j st).base r.base := by
          intro _
          rw [hr_base]
          by_cases hl0 : st.l_real = 0
          · have hrb : (duReserveRule cfg n hn j st).base = st.reserve := by
              unfold duReserveRule
              simp only [hns, hl0, and_self, ↓reduceIte]
              exact duDSOracle_base_eq cfg n hn j cfg.hP_star_mem (hrules_val.2 hl0).1
            rw [hrb]
            exact (disjoint_finsetUnionList_right.mp hinv.disj_res_act) par.2 (List.mem_map_of_mem hpar)
          · unfold duReserveRule; simp [hl0, DSFinsetRule.empty]
        exact duPermProtInBlk_disj_tracked cfg n hn j st hinv hns y_blk r hval_par hdp hda hdr
          (duBlkLen P.H n j.1) le_rfl
      -- Combine over all `par ∈ st.activePairs`
      have hunion_sub : finsetUnionList (allPreExit.map Prod.snd) ∪ allLeftovers ⊆
          finsetUnionList (st.activePairs.map fun par =>
            finsetUnionList ((parentPack par).1.map Prod.snd) ∪ (parentPack par).2) := by
        intro m hm
        rcases Finset.mem_union.mp hm with h1 | h2
        · obtain ⟨s, hs, hms⟩ := mem_finsetUnionList.mp h1
          rw [List.mem_map] at hs
          obtain ⟨q, hq, rfl⟩ := hs
          dsimp only [allPreExit, perParent] at hq
          rw [List.mem_flatMap] at hq
          obtain ⟨pp, hpp, hqpp⟩ := hq
          rw [List.mem_map] at hpp
          obtain ⟨par, hpar, rfl⟩ := hpp
          exact mem_finsetUnionList.mpr ⟨_, List.mem_map_of_mem hpar,
            Finset.mem_union_left _ (mem_finsetUnionList.mpr ⟨q.2, List.mem_map_of_mem hqpp, hms⟩)⟩
        · obtain ⟨s, hs, hms⟩ := mem_finsetUnionList.mp h2
          dsimp only [perParent] at hs
          rw [List.mem_map] at hs
          obtain ⟨pp, hpp, rfl⟩ := hs
          rw [List.mem_map] at hpp
          obtain ⟨par, hpar, rfl⟩ := hpp
          exact mem_finsetUnionList.mpr ⟨_, List.mem_map_of_mem hpar, Finset.mem_union_right _ hms⟩
      exact Finset.disjoint_of_subset_right hunion_sub (disjoint_finsetUnionList_right.mpr fun s hs => by
        rw [List.mem_map] at hs; obtain ⟨par, hpar, rfl⟩ := hs; exact hgen par hpar)
    have hpermEnd_disj_resSurv : Disjoint permEnd resSurv := by
      by_cases hl0 : st.l_real = 0
      · have hval_res := (hrules_val.2 hl0).2
        have hrb : (duReserveRule cfg n hn j st).base = st.reserve := by
          unfold duReserveRule
          simp only [hns, hl0, and_self, ↓reduceIte]
          exact duDSOracle_base_eq cfg n hn j cfg.hP_star_mem (hrules_val.2 hl0).1
        have hdp : Disjoint st.permProt (duReserveRule cfg n hn j st).base := hrb.symm ▸ hinv.disj_perm_res
        have hda : ∀ r' ∈ duActiveRules cfg n hn j st, r' ≠ duReserveRule cfg n hn j st →
            Disjoint r'.base (duReserveRule cfg n hn j st).base := by
          intro r' hr' _
          rw [hrb]
          unfold duActiveRules at hr'
          simp only [hns, ↓reduceDIte, List.mem_map] at hr'
          obtain ⟨par', hpar', rfl⟩ := hr'
          have hl_par' := (hrules_val.1 par' hpar').1
          have hr'_base : (duDSOracle cfg n hn j (if hl : par'.1.node.jumps < P.J then
              dtTiltedInput P sol γ par'.1 hj_s hl else cfg.P_star) par'.2).base = par'.2 := by
            simp only [hl_par', ↓reduceDIte]
            exact duDSOracle_base_eq cfg n hn j
              (dtTiltedInput_mem_coreBalancedInputs P sol γ par'.1 hj_s hl_par')
              (hrules_val.1 par' hpar').2.1
          rw [hr'_base]
          exact ((disjoint_finsetUnionList_right.mp hinv.disj_res_act) par'.2 (List.mem_map_of_mem hpar')).symm
        exact duPermProtInBlk_disj_tracked cfg n hn j st hinv hns y_blk
          (duReserveRule cfg n hn j st) hval_res hdp hda (fun h => (h rfl).elim)
          (duBlkLen P.H n j.1) le_rfl
      · have h0 : resSurv = ∅ := by dsimp only [resSurv]; unfold duReserveRule; simp [hl0, DSFinsetRule.empty]
        rw [h0]; exact Finset.disjoint_empty_right _
    have hresSurv_sub : resSurv ⊆ st.reserve := by
      by_cases hl0 : st.l_real = 0
      · have hval_res := (hrules_val.2 hl0).2
        have hrb : (duReserveRule cfg n hn j st).base = st.reserve := by
          unfold duReserveRule
          simp only [hns, hl0, and_self, ↓reduceIte]
          exact duDSOracle_base_eq cfg n hn j cfg.hP_star_mem (hrules_val.2 hl0).1
        exact hrb ▸ hval_res.tracked_sub _ _
      · dsimp only [resSurv]; unfold duReserveRule; simp [hl0, DSFinsetRule.empty]
    -- Disjointness among `staying`, `badExitMsgs`, `normExitMsgs`
    have hstay_exit_disj : Disjoint (finsetUnionList (staying.map Prod.snd))
        (finsetUnionList (exiting.map Prod.snd)) :=
      (disjoint_finsetUnionList_filter_not hallPre_pw_and_left.1 isEx).symm
    have hbad_norm_disj : Disjoint badExitMsgs normExitMsgs :=
      disjoint_finsetUnionList_filter_not (pairwise_filter_snd hallPre_pw_and_left.1 isEx) isBadExit
    have hbad_sub_exit : badExitMsgs ⊆ finsetUnionList (exiting.map Prod.snd) := by
      rw [← finsetUnionList_filter_union_not exiting isBadExit]; exact Finset.subset_union_left
    have hnorm_sub_exit : normExitMsgs ⊆ finsetUnionList (exiting.map Prod.snd) := by
      rw [← finsetUnionList_filter_union_not exiting isBadExit]; exact Finset.subset_union_right
    have hstay_sub_pre : finsetUnionList (staying.map Prod.snd) ⊆ finsetUnionList (allPreExit.map Prod.snd) := by
      rw [← finsetUnionList_filter_union_not allPreExit isEx]; exact Finset.subset_union_right
    have hexit_sub_pre : finsetUnionList (exiting.map Prod.snd) ⊆ finsetUnionList (allPreExit.map Prod.snd) := by
      rw [← finsetUnionList_filter_union_not allPreExit isEx]; exact Finset.subset_union_left
    -- Leftover cardinality bound across all active parents!
    have hleftovers_norm_le :
        (allLeftovers.card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
        (((DUConfig.B_DT P) ^ P.H : ℕ) : ℝ) * DUConfig.τ_DS P +
        (((DUConfig.B_DT P) ^ (P.H + 1) : ℕ) : ℝ) / (kappa W) ^ (duSuffixLen n) := by
      have hper : ∀ par ∈ st.activePairs,
          ((parentPack par).2.card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
          DUConfig.τ_DS P + ((DUConfig.B_DT P : ℕ) : ℝ) / (kappa W) ^ (duSuffixLen n) := by
        intro par hpar
        have hl_par := (hrules_val.1 par hpar).1
        have hval_par := (hrules_val.1 par hpar).2.2 hl_par
        have hpar_cap := hinv.active_cap par hpar
        have hpar_w_nn : 0 ≤ par.1.weight :=
          dtSt.active_weight_nonneg par.1 (by rw [← hinv.active_labels hns]; exact List.mem_map_of_mem hpar)
        have hpar_norm_le : (par.2.card : ℝ) / (kappa W) ^ (duRem P.H n j.1) ≤
            duScale P j.1 st.l_real * par.1.weight := by
          rw [div_le_iff₀ hpow0_pos]
          exact (Nat.cast_le.mpr hpar_cap).trans
            (Nat.floor_le (mul_nonneg (mul_nonneg (duScale_nonneg P _ _) hpar_w_nn) hpow0_pos.le))
        dsimp only [parentPack]
        simp only [hl_par, ↓reduceDIte]
        set P_in := dtTiltedInput P sol γ par.1 hj_s hl_par
        set rule := duDSOracle cfg n hn j P_in par.2
        set surv := rule.trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk
        set children : List (DTLabel P (st.j_stop + 1)) := childFn par.1 hl_par
        have hrule_base : rule.base = par.2 :=
          duDSOracle_base_eq cfg n hn j
            (dtTiltedInput_mem_coreBalancedInputs P sol γ par.1 hj_s hl_par)
            (hrules_val.1 par hpar).2.1
        -- Lower bound on sum of integer capacities `∑ capFn ch`
        have hsum_cap : duScale P (j.1 + 1) lNext * (children.map DTLabel.weight).sum *
              (kappa W) ^ (duRem P.H n (j.1 + 1)) - (children.length : ℝ) ≤
            (((children.map fun ch => (ch, capFn ch)).map Prod.snd).sum : ℝ) := by
          have haux : ∀ (L : List (DTLabel P (st.j_stop + 1))),
              duScale P (j.1 + 1) lNext * (L.map DTLabel.weight).sum * (kappa W) ^ (duRem P.H n (j.1 + 1)) -
                (L.length : ℝ) ≤
              (((L.map fun ch => (ch, capFn ch)).map Prod.snd).sum : ℝ) := by
            intro L
            induction L with
            | nil => simp
            | cons ch rest ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              have hfl : duScale P (j.1 + 1) lNext * ch.weight * (kappa W) ^ (duRem P.H n (j.1 + 1)) - 1 ≤
                  (capFn ch : ℝ) := by
                have hlt := Nat.lt_floor_add_one
                  (duScale P (j.1 + 1) lNext * ch.weight * (kappa W) ^ (duRem P.H n (j.1 + 1)))
                linarith
              linarith
          exact haux children
        -- Upper bound on `surv.card / κ^{q_{j+1}}` vs `duScale * ∑ ch.weight + τ_DS`
        have hsurv_le : (surv.card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
            duScale P (j.1 + 1) lNext * (children.map DTLabel.weight).sum + DUConfig.τ_DS P := by
          rcases duOutcomeOfBlk_spec cfg n hn j y_blk with ⟨hout, hord⟩ | ⟨t_first, ht_Z, hout, hbef⟩
          · have hout' : out = DTBlockOutcome.ord
                (projOptOutput W (empOutputDist (duBlkLen_pos (j := j.1) hn.sched) y_blk))
                (projOptOutput_mem W _) := hout
            have hl_eq : lNext = st.l_real := by dsimp only [lNext]; rw [hout']; rfl
            have hch_eq : children = ordChildrenOf sol γ
                (projOptOutput W (empOutputDist (duBlkLen_pos (j := j.1) hn.sched) y_blk)) par.1 hj_s hl_par := by
              dsimp only [children, childFn]; rw [hout']; rfl
            have hord_bd := hval_par.ord_card y_blk (duBlkLen_pos (j := j.1) hn.sched) hord
            rw [hq_sub, hrule_base] at hord_bd
            rw [hl_eq, hch_eq, ordChildrenOf_weight_sum, duScale_step_ord]
            have hη_nn : 0 ≤ 1 + DUConfig.η_DS P := by
              unfold DUConfig.η_DS
              have : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
              have : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
              positivity
            have hτ_nn : 0 ≤ DUConfig.τ_DS P := by
              unfold DUConfig.τ_DS
              exact div_nonneg (Rat.cast_nonneg.mpr P.hu_pos.le) (by positivity)
            have hmul := mul_le_mul_of_nonneg_left hpar_norm_le hη_nn
            dsimp only [DUConfig.η_DS] at hord_bd hmul
            linarith
          · have hout' : out = DTBlockOutcome.jump ⟨y_blk t_first, ht_Z⟩ := hout
            have hl_eq : lNext = st.l_real + 1 := by dsimp only [lNext]; rw [hout']; rfl
            have hch_eq : children = jumpChildrenOf sol γ ⟨y_blk t_first, ht_Z⟩ par.1 hj_s hl_par := by
              dsimp only [children, childFn]; rw [hout']; rfl
            have hjmp_bd := hval_par.jump_card y_blk t_first ht_Z hbef
            rw [hq_sub, hrule_base] at hjmp_bd
            have hdt_bd := dt_jump_duScale_bound (l := st.l_real) sol γ ⟨y_blk t_first, ht_Z⟩ par.1 hpar_w_nn hj_s hl_par
            have hη_nn : 0 ≤ 1 + DUConfig.η_DS P := by
              unfold DUConfig.η_DS
              have : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
              have : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
              positivity
            have hcol_nn : 0 ≤ kappa W * colLoad W P_in (y_blk t_first) :=
              mul_nonneg hκ_pos.le (colLoad_nonneg W P_in.nonneg _)
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpar_norm_le hη_nn) hcol_nn
            rw [hl_eq, hch_eq]
            have h1 : (1 + DUConfig.η_DS P) * (duScale P j.1 st.l_real * par.1.weight) *
                (kappa W * colLoad W P_in (y_blk t_first)) =
                duScale P j.1 st.l_real * (1 + (P.u : ℝ) / (P.H : ℝ)) *
                  (par.1.weight * (kappa W * colLoad W (dtTiltedInput P sol γ par.1 hj_s hl_par) (y_blk t_first))) := by
              unfold DUConfig.η_DS; ring
            have h2 : (1 + DUConfig.η_DS P) * ((par.2.card : ℝ) / (kappa W) ^ (duRem P.H n j.1)) *
                kappa W * colLoad W P_in (y_blk t_first) =
                (1 + DUConfig.η_DS P) * ((par.2.card : ℝ) / (kappa W) ^ (duRem P.H n j.1)) *
                  (kappa W * colLoad W P_in (y_blk t_first)) := by ring
            have hsc1 : duScale P st.j_stop st.l_real = duScale P j.1 st.l_real :=
              congrArg (fun k => duScale P k st.l_real) hinfo.1
            have hsc2 : duScale P (st.j_stop + 1) (st.l_real + 1) = duScale P (j.1 + 1) (st.l_real + 1) :=
              congrArg (fun k => duScale P (k + 1) (st.l_real + 1)) hinfo.1
            rw [hsc1, hsc2] at hdt_bd
            linarith
        have hch_len : children.length ≤ DUConfig.B_DT P :=
          dtBlockChildren_length_le sol γ out par.1 hj_s hl_par
        have hdiff_le : (surv.card : ℝ) - (((children.map fun ch => (ch, capFn ch)).map Prod.snd).sum : ℝ) ≤
            DUConfig.τ_DS P * (kappa W) ^ (duRem P.H n (j.1 + 1)) + (children.length : ℝ) := by
          have hmul := (div_le_iff₀ hpow1_pos).mp hsurv_le
          linarith
        have hrem_nn : 0 ≤ DUConfig.τ_DS P * (kappa W) ^ (duRem P.H n (j.1 + 1)) + (children.length : ℝ) := by
          unfold DUConfig.τ_DS
          have : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
          positivity
        have hrem_bd := packList_rem_card_real_le surv (children.map fun ch => (ch, capFn ch)) hrem_nn hdiff_le
        have hdiv := div_le_div_of_nonneg_right hrem_bd hpow1_pos.le
        rw [add_div, mul_div_cancel_right₀ _ hpow1_pos.ne'] at hdiv
        have hlen_div : (children.length : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
            ((DUConfig.B_DT P : ℕ) : ℝ) / (kappa W) ^ (duSuffixLen n) :=
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hch_len) hpow1_pos.le).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hκ_pos _) (pow_le_pow_right₀ hκ1 hkn_le_q1))
        linarith
      -- Sum `hper` over `par ∈ st.activePairs` (length `≤ B_DT^H`)
      have hcard_all := card_finsetUnionList_real_le (perParent.map Prod.snd)
      have hdiv_all := div_le_div_of_nonneg_right hcard_all hpow1_pos.le
      have hsum_div : ∀ (L : List (DTLabel P st.j_stop × Finset (Fin (exactMsgCount n (R0 W))))) (c : ℝ),
          (((L.map parentPack).map Prod.snd).map fun s => (s.card : ℝ)).sum / c =
          (L.map fun par => ((parentPack par).2.card : ℝ) / c).sum := by
        intro L c
        induction L with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, add_div]
          rw [ih]
      rw [hsum_div] at hdiv_all
      have hlist_bd : ∀ (L : List (DTLabel P st.j_stop × Finset (Fin (exactMsgCount n (R0 W)))))
          (f : (DTLabel P st.j_stop × Finset (Fin (exactMsgCount n (R0 W)))) → ℝ) (c : ℝ),
          (∀ par ∈ L, f par ≤ c) → (L.map f).sum ≤ (L.length : ℝ) * c := by
        intro L f c h
        induction L with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [h a (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem a hq))]
      have hsum_le := hlist_bd st.activePairs _ _ hper
      have hlen_le : st.activePairs.length ≤ (DUConfig.B_DT P) ^ P.H := by
        have h1 : st.activePairs.length = dtSt.active.length := by
          rw [← hinv.active_labels hns, List.length_map]
        rw [h1]
        exact dtSt.active_len_le.trans (Nat.pow_le_pow_right (DUConfig.B_DT_pos P) (st.hj_stop_le.trans j.2.le))
      have hlenR : (st.activePairs.length : ℝ) ≤ (((DUConfig.B_DT P) ^ P.H : ℕ) : ℝ) := Nat.cast_le.mpr hlen_le
      have hc_nn : 0 ≤ DUConfig.τ_DS P + ((DUConfig.B_DT P : ℕ) : ℝ) / (kappa W) ^ (duSuffixLen n) := by
        unfold DUConfig.τ_DS
        have : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
        positivity
      have hmul_le := mul_le_mul_of_nonneg_right hlenR hc_nn
      have hpow_succ : (((DUConfig.B_DT P) ^ P.H : ℕ) : ℝ) * ((DUConfig.B_DT P : ℕ) : ℝ) =
          (((DUConfig.B_DT P) ^ (P.H + 1) : ℕ) : ℝ) := by
        rw [pow_succ]; push_cast; ring
      calc (allLeftovers.card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1))
          ≤ (st.activePairs.map fun par => ((parentPack par).2.card : ℝ) /
              (kappa W) ^ (duRem P.H n (j.1 + 1))).sum := hdiv_all
        _ ≤ (st.activePairs.length : ℝ) *
              (DUConfig.τ_DS P + ((DUConfig.B_DT P : ℕ) : ℝ) / (kappa W) ^ (duSuffixLen n)) := hsum_le
        _ ≤ (((DUConfig.B_DT P) ^ P.H : ℕ) : ℝ) *
              (DUConfig.τ_DS P + ((DUConfig.B_DT P : ℕ) : ℝ) / (kappa W) ^ (duSuffixLen n)) := hmul_le
        _ = (((DUConfig.B_DT P) ^ P.H : ℕ) : ℝ) * DUConfig.τ_DS P +
              (((DUConfig.B_DT P) ^ (P.H + 1) : ℕ) : ℝ) / (kappa W) ^ (duSuffixLen n) := by
            rw [mul_add, ← mul_div_assoc, hpow_succ]
    -- Helper bound for sum of `p.2.card / κ^{q_{j+1}}` over any sublist of `allPreExit`
    have hsublist_norm_le : ∀ (L : List (DTLabel P (st.j_stop + 1) × Finset (Fin (exactMsgCount n (R0 W))))),
        (∀ p ∈ L, p ∈ allPreExit) →
        ((finsetUnionList (L.map Prod.snd)).card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
        duScale P (j.1 + 1) lNext * ((L.map fun p => p.1.weight).sum) := by
      intro L hL
      have h1 := div_le_div_of_nonneg_right (card_finsetUnionList_real_le (L.map Prod.snd)) hpow1_pos.le
      have haux : ∀ (M : List (DTLabel P (st.j_stop + 1) × Finset (Fin (exactMsgCount n (R0 W))))),
          (∀ p ∈ M, p ∈ allPreExit) →
          ((M.map Prod.snd).map fun s => (s.card : ℝ)).sum / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
          duScale P (j.1 + 1) lNext * ((M.map fun p => p.1.weight).sum) := by
        intro M hM
        induction M with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, add_div, mul_add]
          have ha_cap := hpack_cap a (hM a (List.mem_cons_self ..))
          have ha_w_nn : 0 ≤ a.1.weight := by
            have ha_pre : a.1 ∈ dtPreExit := by rw [← hallPre_fst]; exact List.mem_map_of_mem (hM a (List.mem_cons_self ..))
            have ha_mem : a.1 ∈ (dtRun sol histNext hvalidNext).active ∨
                a.1.toExited ∈ (dtRun sol histNext hvalidNext).exited := by
              cases hEx : isEx a.1
              · left
                rw [hdtNext_act_eq]
                exact List.mem_filter.mpr ⟨ha_pre, by simp [hEx]⟩
              · right
                rw [hdtNext_ex_eq, List.mem_append]
                right
                exact List.mem_map_of_mem (f := DTLabel.toExited) (List.mem_filter.mpr ⟨ha_pre, hEx⟩)
            rcases ha_mem with h1 | h2
            · exact (dtRun sol histNext hvalidNext).active_weight_nonneg a.1 h1
            · exact (dtRun sol histNext hvalidNext).exited_weight_nonneg a.1.toExited h2
          have ha_le : (a.2.card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
              duScale P (j.1 + 1) lNext * a.1.weight := by
            rw [div_le_iff₀ hpow1_pos]
            exact (Nat.cast_le.mpr ha_cap).trans
              (Nat.floor_le (mul_nonneg (mul_nonneg (duScale_nonneg P _ _) ha_w_nn) hpow1_pos.le))
          linarith [ih fun q hq => hM q (List.mem_cons_of_mem a hq)]
      exact h1.trans (haux L hL)
    -- Bound `badExitMsgs` by `2 * ((dtRun histNext).badExitWeight - dtSt.badExitWeight)`
    have hbad_norm_le :
        (badExitMsgs.card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
        2 * ((dtRun sol histNext hvalidNext).badExitWeight - dtSt.badExitWeight) := by
      have h1 := hsublist_norm_le (exiting.filter fun p => isBadExit p.1)
        (fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
      have hsc_le2 : duScale P (j.1 + 1) lNext ≤ 2 := by
        have h := duScale_le_two_mul_lam P (Nat.succ_le_of_lt j.2) lNext
        have hlam_le1 : (P.lam : ℝ) ^ lNext ≤ 1 :=
          pow_le_one₀ (Rat.cast_nonneg.mpr P.lam_pos.le) (by exact_mod_cast P.lam_lt_one.le)
        linarith
      have hbad_eq : ((exiting.filter fun p => isBadExit p.1).map fun p => p.1.weight).sum =
          (dtRun sol histNext hvalidNext).badExitWeight - dtSt.badExitWeight := by
        unfold DTState.badExitWeight
        rw [hdtNext_exited, List.map_append, List.sum_append, add_sub_cancel_left, List.map_map]
        have haux : ∀ (L : List (DTLabel P (st.j_stop + 1) × Finset (Fin (exactMsgCount n (R0 W))))),
            ((L.filter fun p => isBadExit p.1).map fun p => p.1.weight).sum =
            (L.map ((fun lbl : DTExitedLabel P => if (e : ℝ) < lbl.planCost - lbl.g then lbl.weight else 0) ∘
              fun p => p.1.toExited)).sum := by
          intro L
          induction L with
          | nil => rfl
          | cons a rest ih =>
            simp only [List.filter_cons, List.map_cons, Function.comp_def]
            by_cases hgt : (e : ℝ) < a.1.planCost - a.1.g
            · have hb : isBadExit a.1 = true := decide_eq_true hgt
              simp only [hb, ↓reduceIte, List.map_cons, List.sum_cons]
              split_ifs with hcond
              · rw [ih]; rfl
              · exact absurd hgt hcond
            · have hb : isBadExit a.1 = false := decide_eq_false hgt
              simp only [hb, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
              split_ifs with hcond
              · exact absurd hcond hgt
              · rw [zero_add]; exact ih
        exact haux exiting
      have hsum_nn : 0 ≤ ((exiting.filter fun p => isBadExit p.1).map fun p => p.1.weight).sum := by
        rw [hbad_eq]
        unfold DTState.badExitWeight
        rw [hdtNext_exited, List.map_append, List.sum_append, add_sub_cancel_left]
        refine List.sum_nonneg fun z hz => ?_
        rw [List.mem_map] at hz
        obtain ⟨lbl, hlbl, rfl⟩ := hz
        split_ifs
        · exact (dtRun sol histNext hvalidNext).exited_weight_nonneg lbl
            (by rw [hdtNext_exited, List.mem_append]; right; exact hlbl)
        · exact le_rfl
      rw [hbad_eq] at h1 hsum_nn
      exact h1.trans (mul_le_mul_of_nonneg_right hsc_le2 hsum_nn)
    -- Bound `normExitMsgs.card ≤ duExitMaxCard n (j + 1)`
    have hnormExit_card : normExitMsgs.card ≤ duExitMaxCard (P := P) n ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
      have hsub := Finset.card_le_card (hnorm_sub_exit.trans hexit_sub_pre)
      have hnorm_le := hsublist_norm_le allPreExit fun _ h => h
      have hsc_le2 : duScale P (j.1 + 1) lNext ≤ 2 := by
        have h := duScale_le_two_mul_lam P (Nat.succ_le_of_lt j.2) lNext
        have hlam_le1 : (P.lam : ℝ) ^ lNext ≤ 1 :=
          pow_le_one₀ (Rat.cast_nonneg.mpr P.lam_pos.le) (by exact_mod_cast P.lam_lt_one.le)
        linarith
      have hsum_pre_le : (allPreExit.map fun p => p.1.weight).sum ≤ kappa W * (P.S_int : ℝ) := by
        have hmap_eq : (allPreExit.map fun p => p.1.weight) = dtPreExit.map DTLabel.weight := by
          rw [← hallPre_fst, List.map_map]; rfl
        rw [hmap_eq]
        have hsum_dt : (dtPreExit.map DTLabel.weight).sum ≤ kappa W * dtSt.activeWeight := by
          dsimp only [dtPreExit]
          have hflat : ∀ (L : List (Fin dtSt.active.length))
              (f : Fin dtSt.active.length → List (DTLabel P (st.j_stop + 1))),
              ((L.flatMap f).map DTLabel.weight).sum = (L.map fun i => ((f i).map DTLabel.weight).sum).sum := by
            intro L f
            induction L with
            | nil => simp
            | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
          rw [hflat]
          have hpt_w : ∀ i : Fin dtSt.active.length,
              ((childFn (dtSt.active.get i)
                (lt_of_le_of_lt (dtSt.active_jumps_le _ (List.get_mem _ i)) hl_s)).map DTLabel.weight).sum ≤
              kappa W * (dtSt.active.get i).weight := fun i =>
            dtStepOutcome_children_weight_le dtSt hj_s hl_s out i
          have hle_map : ∀ (L : List (Fin dtSt.active.length)) (f g : Fin dtSt.active.length → ℝ),
              (∀ i ∈ L, f i ≤ g i) → (L.map f).sum ≤ (L.map g).sum := by
            intro L f g h
            induction L with
            | nil => simp
            | cons a rest ih =>
              simp only [List.map_cons, List.sum_cons]
              linarith [h a (List.mem_cons_self ..), ih (fun i hi => h i (List.mem_cons_of_mem a hi))]
          have h1 := hle_map (List.finRange dtSt.active.length) _ (fun i => kappa W * (dtSt.active.get i).weight)
            (fun i _ => hpt_w i)
          have h2 : ((List.finRange dtSt.active.length).map fun i => kappa W * (dtSt.active.get i).weight).sum =
              kappa W * dtSt.activeWeight := by
            unfold DTState.activeWeight
            have hmul_sum : ∀ (M : List (DTLabel P st.j_stop)),
                ((List.finRange M.length).map fun i => kappa W * (M.get i).weight).sum =
                kappa W * (M.map DTLabel.weight).sum := by
              intro M
              induction M with
              | nil => simp
              | cons a rest ih =>
                simp only [List.length_cons, List.finRange_succ, List.map_cons, List.sum_cons,
                  List.get_eq_getElem, List.map_map, Function.comp_def]
                rw [mul_add, ← ih]
                rfl
            exact hmul_sum dtSt.active
          linarith
        exact hsum_dt.trans (mul_le_mul_of_nonneg_left dtSt.activeWeight_le_S hκ_pos.le)
      have hsum_nn : 0 ≤ (allPreExit.map fun p => p.1.weight).sum := by
        refine List.sum_nonneg fun z hz => ?_
        rw [List.mem_map] at hz
        obtain ⟨p, hp, rfl⟩ := hz
        have h1 : p.1 ∈ dtPreExit := by rw [← hallPre_fst]; exact List.mem_map_of_mem hp
        cases hEx : isEx p.1
        · exact (dtRun sol histNext hvalidNext).active_weight_nonneg p.1 (by
            rw [hdtNext_act_eq]; exact List.mem_filter.mpr ⟨h1, by simp [hEx]⟩)
        · exact (dtRun sol histNext hvalidNext).exited_weight_nonneg p.1.toExited (by
            rw [hdtNext_ex_eq, List.mem_append]; right
            exact List.mem_map_of_mem (f := DTLabel.toExited) (List.mem_filter.mpr ⟨h1, hEx⟩))
      have hcard_R : (normExitMsgs.card : ℝ) ≤ (DUConfig.C_1 P : ℝ) * (kappa W) ^ (duRem P.H n (j.1 + 1)) := by
        have h1 : (normExitMsgs.card : ℝ) ≤ ((finsetUnionList (allPreExit.map Prod.snd)).card : ℝ) :=
          Nat.cast_le.mpr hsub
        have h2 := (div_le_iff₀ hpow1_pos).mp hnorm_le
        have h3 : duScale P (j.1 + 1) lNext * (allPreExit.map fun p => p.1.weight).sum ≤
            2 * kappa W * (P.S_int : ℝ) := by
          have ha := mul_le_mul_of_nonneg_right hsc_le2 hsum_nn
          linarith
        have hC1 : 2 * kappa W * (P.S_int : ℝ) ≤ (DUConfig.C_1 P : ℝ) := by
          unfold DUConfig.C_1
          have h := Nat.le_ceil (2 * kappa W * (P.S_int : ℝ))
          push_cast; linarith
        have h4 := mul_le_mul_of_nonneg_right (h3.trans hC1) hpow1_pos.le
        linarith
      exact (Nat.le_floor hcard_R).trans (le_max_right 1 _)
    -- Reserve batch bounds (both ordinary and first-jump!)
    have hres_ord_bd : st.l_real = 0 → out.isJump = false →
        (resSurv.card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
        (1 + DUConfig.η_DS P) ^ (j.1 + 1) * (P.ω : ℝ) := by
      intro hl0 hnotJ
      rcases duOutcomeOfBlk_spec cfg n hn j y_blk with ⟨_, hord⟩ | ⟨_, _, hout, _⟩
      · have hval_res := (hrules_val.2 hl0).2
        have hbd := hval_res.ord_card y_blk (duBlkLen_pos (j := j.1) hn.sched) hord
        rw [hq_sub] at hbd
        have hrb : (duReserveRule cfg n hn j st).base = st.reserve := by
          unfold duReserveRule
          simp only [hns, hl0, and_self, ↓reduceIte]
          exact duDSOracle_base_eq cfg n hn j cfg.hP_star_mem (hrules_val.2 hl0).1
        rw [hrb] at hbd
        have hη_nn : 0 ≤ 1 + DUConfig.η_DS P := by
          unfold DUConfig.η_DS
          have : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
          have : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
          positivity
        have h1 := mul_le_mul_of_nonneg_left (hinv.reserve_bound hl0) hη_nn
        rw [pow_succ']
        linarith
      · have hout' : out = DTBlockOutcome.jump ⟨_, _⟩ := hout
        rw [hout'] at hnotJ; simp [DTBlockOutcome.isJump] at hnotJ
    have hres_jump_bd : st.l_real = 0 → out.isJump = true →
        (resSurv.card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
        2 * kappa W * (P.ω : ℝ) + DUConfig.τ_DS P := by
      intro hl0 hJ
      rcases duOutcomeOfBlk_spec cfg n hn j y_blk with ⟨hout, _⟩ | ⟨t_first, ht_Z, _, hbef⟩
      · have hout' : out = DTBlockOutcome.ord _ _ := hout
        rw [hout'] at hJ; simp [DTBlockOutcome.isJump] at hJ
      · have hval_res := (hrules_val.2 hl0).2
        have hbd := hval_res.jump_card y_blk t_first ht_Z hbef
        rw [hq_sub] at hbd
        have hrb : (duReserveRule cfg n hn j st).base = st.reserve := by
          unfold duReserveRule
          simp only [hns, hl0, and_self, ↓reduceIte]
          exact duDSOracle_base_eq cfg n hn j cfg.hP_star_mem (hrules_val.2 hl0).1
        rw [hrb] at hbd
        have hη_nn : 0 ≤ 1 + DUConfig.η_DS P := by
          unfold DUConfig.η_DS
          have : (0 : ℝ) ≤ (P.u : ℝ) := Rat.cast_nonneg.mpr P.hu_pos.le
          have : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
          positivity
        have hcol_le1 : colLoad W cfg.P_star (y_blk t_first) ≤ 1 := colLoad_le_one W _ _
        have hcol_nn : 0 ≤ colLoad W cfg.P_star (y_blk t_first) := colLoad_nonneg W cfg.P_star.nonneg _
        have hpow_le2 : (1 + DUConfig.η_DS P) ^ (j.1 + 1) ≤ 2 := by
          have h1 : (1 + DUConfig.η_DS P) ^ (j.1 + 1) ≤ 1 + 2 * (P.u : ℝ) :=
            P.one_add_u_div_H_pow_le (Nat.succ_le_of_lt j.2)
          have hu_half : (P.u : ℝ) < 1 / 2 := P.u_lt_half
          linarith
        have hω_nn : (0 : ℝ) ≤ (P.ω : ℝ) := Rat.cast_nonneg.mpr P.hω_pos.le
        have hstep1 : (1 + DUConfig.η_DS P) * ((st.reserve.card : ℝ) / (kappa W) ^ (duRem P.H n j.1)) ≤
            2 * (P.ω : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left (hinv.reserve_bound hl0) hη_nn
          rw [← mul_assoc, ← pow_succ'] at h1
          have h2 := mul_le_mul_of_nonneg_right hpow_le2 hω_nn
          linarith
        have hstep2 : (1 + DUConfig.η_DS P) * ((st.reserve.card : ℝ) / (kappa W) ^ (duRem P.H n j.1)) *
            kappa W * colLoad W cfg.P_star (y_blk t_first) ≤ 2 * kappa W * (P.ω : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep1 hκ_pos.le) hcol_nn
          have h2 : 2 * (P.ω : ℝ) * kappa W * colLoad W cfg.P_star (y_blk t_first) ≤ 2 * (P.ω : ℝ) * kappa W * 1 :=
            mul_le_mul_of_nonneg_left hcol_le1 (by positivity)
          linarith
        linarith
    -- Terminal dump bound when `stopNow = true`
    have hterm_bd :
        (termDump.card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤
        if stopNow then
          if lNext = P.J then (P.a0 : ℝ) / 4
          else duScale P P.H lNext * (dtRun sol histNext hvalidNext).activeWeight
        else 0 := by
      dsimp only [termDump]
      by_cases hsn : stopNow = true
      · simp only [hsn, ↓reduceIte]
        have h1 := hsublist_norm_le staying (fun p hp => (List.mem_filter.mp hp).1)
        have hsum_eq : (staying.map fun p => p.1.weight).sum = (dtRun sol histNext hvalidNext).activeWeight := by
          unfold DTState.activeWeight
          rw [← hstay_fst, List.map_map]; rfl
        rw [hsum_eq] at h1
        by_cases hlJ : lNext = P.J
        · simp only [hlJ, ↓reduceIte]
          have hsc := duScale_le_two_mul_lam P (Nat.succ_le_of_lt j.2) P.J
          have hwa := (dtRun sol histNext hvalidNext).activeWeight_nonneg
          have hdtJ := (dtRun sol histNext hvalidNext).jumpCap_scaled_activeWeight_le
            (by rw [outcomeJumps_snoc, st.hl_eq]; exact hlJ)
          rw [hlJ] at h1
          exact h1.trans ((mul_le_mul_of_nonneg_right hsc hwa).trans hdtJ)
        · simp only [hlJ, ↓reduceIte]
          have hjH : j.1 + 1 = P.H := by
            have hdisj : lNext = P.J ∨ j.1 + 1 = P.H := by simpa [stopNow] using hsn
            exact hdisj.resolve_left hlJ
          have hsc_eq : duScale P (j.1 + 1) lNext = duScale P P.H lNext := by rw [hjH]
          rwa [hsc_eq] at h1
      · simp only [hsn, Bool.false_eq_true, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_div, le_rfl]
    -- Now assemble `DUBndInv` for `duNextBnd`!
    unfold duNextBnd
    simp only [hns, ↓reduceDIte]
    refine {
      active_labels := fun hfalse => by
        change stopNow = false at hfalse
        change (if stopNow then [] else staying).map Prod.fst = (dtRun sol histNext hvalidNext).active
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact hstay_fst
      active_stopped := fun htrue => by
        change stopNow = true at htrue
        change (if stopNow then [] else staying) = []
        simp only [htrue, ↓reduceIte]
      stopped_j_stop := fun htrue hltJ => by
        change stopNow = true at htrue
        change lNext < P.J at hltJ
        change st.j_stop + 1 = P.H ∧ j.1 + 1 = P.H
        have hdisj : lNext = P.J ∨ j.1 + 1 = P.H := by simpa [stopNow] using htrue
        have hjH : j.1 + 1 = P.H := hdisj.resolve_left (ne_of_lt hltJ)
        exact ⟨by have := hinfo.1; omega, hjH⟩
      stopped_at_H := fun hjH => by
        change decide (lNext = P.J ∨ j.1 + 1 = P.H) = true
        simp [hjH]
      l_real_le_J := hlNext_le_J
      active_cap := fun p hp => by
        change p ∈ (if stopNow then [] else staying) at hp
        change p.2.card ≤ capFn p.1
        by_cases hsn : stopNow = true
        · simp [hsn] at hp
        · have hsnF : stopNow = false := Bool.eq_false_iff.mpr hsn
          simp only [hsnF, Bool.false_eq_true, ↓reduceIte] at hp
          exact hpack_cap p (List.mem_filter.mp hp).1
      reserve_bound := fun hlNext0 => by
        change lNext = 0 at hlNext0
        have hst0 : st.l_real = 0 := by dsimp only [lNext] at hlNext0; split_ifs at hlNext0; omega
        have hnotJ : out.isJump = false := by
          dsimp only [lNext] at hlNext0
          cases hJ : out.isJump
          · rfl
          · simp [hJ] at hlNext0
        change (resNext.card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤ _
        dsimp only [resNext]
        simp only [hst0, hnotJ, Bool.not_false, and_self, ↓reduceIte]
        exact hres_ord_bd hst0 hnotJ
      reserve_empty_pos := fun hlNext_pos => by
        change 0 < lNext at hlNext_pos
        change resNext = ∅
        dsimp only [resNext]
        split_ifs with h
        · exfalso
          have hJ : out.isJump = false := by simpa using h.2
          dsimp only [lNext] at hlNext_pos
          simp [h.1, hJ] at hlNext_pos
        · rfl
      exited_zero := by
        dsimp only
        have hne : (0 : ℕ) ≠ j.1 + 1 := Nat.succ_ne_zero j.1 |>.symm
        simp only [hne, ↓reduceIte]
        exact hinv.exited_zero
      exited_future := fun r hr => by
        dsimp only
        have hne : r.1 ≠ j.1 + 1 := by omega
        simp only [hne, ↓reduceIte]
        exact hinv.exited_future r (by omega)
      exited_card := fun r => by
        change (if r.1 = j.1 + 1 then normExitMsgs else st.exitedBatch r).card ≤ duExitMaxCard (P := P) n r
        split_ifs with hr
        · have hr_eq : r = ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := Fin.ext hr
          subst hr_eq
          exact hnormExit_card
        · exact hinv.exited_card r
      active_pw := by
        change ((if stopNow then [] else staying).map Prod.snd).Pairwise Disjoint
        split_ifs
        · simp
        · exact pairwise_filter_snd hallPre_pw_and_left.1 (fun ch => !isEx ch)
      disj_perm_act := by
        change Disjoint (permEnd ∪ allLeftovers ∪ badExitMsgs ∪ resHandover ∪ termDump)
          (finsetUnionList ((if stopNow then [] else staying).map Prod.snd))
        by_cases hsn : stopNow = true
        · simp [hsn, finsetUnionList]
        · have hsnF : stopNow = false := Bool.eq_false_iff.mpr hsn
          simp only [hsnF, Bool.false_eq_true, ↓reduceIte, termDump, Finset.union_empty]
          rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
          refine ⟨⟨⟨Finset.disjoint_of_subset_right (hstay_sub_pre.trans Finset.subset_union_left)
              hpermEnd_disj_allPre_left,
            (Finset.disjoint_of_subset_left hstay_sub_pre hallPre_pw_and_left.2.1).symm⟩,
            (Finset.disjoint_of_subset_right hbad_sub_exit hstay_exit_disj).symm⟩, ?_⟩
          dsimp only [resHandover]
          split_ifs
          · exact hinv.disj_res_act.mono hresSurv_sub (hstay_sub_pre.trans hallPre_sub_act)
          · exact Finset.disjoint_empty_left _
      disj_perm_res := by
        change Disjoint (permEnd ∪ allLeftovers ∪ badExitMsgs ∪ resHandover ∪ termDump) resNext
        dsimp only [resNext]
        split_ifs with hcond
        · have hnotJ : out.isJump = false := by simpa using hcond.2
          have hrho_empty : resHandover = ∅ := by
            dsimp only [resHandover]
            simp [hnotJ]
          rw [hrho_empty, Finset.union_empty]
          rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
          refine ⟨⟨⟨hpermEnd_disj_resSurv,
            (hinv.disj_res_act.mono hresSurv_sub hleft_sub_act).symm⟩,
            (hinv.disj_res_act.mono hresSurv_sub ((hbad_sub_exit.trans hexit_sub_pre).trans hallPre_sub_act)).symm⟩, ?_⟩
          dsimp only [termDump]
          split_ifs
          · exact (hinv.disj_res_act.mono hresSurv_sub (hstay_sub_pre.trans hallPre_sub_act)).symm
          · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_right _
      disj_res_act := by
        change Disjoint resNext (finsetUnionList ((if stopNow then [] else staying).map Prod.snd))
        split_ifs
        · simp [finsetUnionList]
        · dsimp only [resNext]
          split_ifs
          · exact hinv.disj_res_act.mono hresSurv_sub (hstay_sub_pre.trans hallPre_sub_act)
          · exact Finset.disjoint_empty_left _
      disj_exit_perm := fun r => by
        change Disjoint (if r.1 = j.1 + 1 then normExitMsgs else st.exitedBatch r)
          (permEnd ∪ allLeftovers ∪ badExitMsgs ∪ resHandover ∪ termDump)
        split_ifs with hr
        · rw [Finset.disjoint_union_right, Finset.disjoint_union_right,
            Finset.disjoint_union_right, Finset.disjoint_union_right]
          refine ⟨⟨⟨⟨(Finset.disjoint_of_subset_right
              ((hnorm_sub_exit.trans hexit_sub_pre).trans Finset.subset_union_left)
              hpermEnd_disj_allPre_left).symm,
            Finset.disjoint_of_subset_left (hnorm_sub_exit.trans hexit_sub_pre) hallPre_pw_and_left.2.1⟩,
            hbad_norm_disj.symm⟩, ?_⟩, ?_⟩
          · dsimp only [resHandover]
            split_ifs
            · exact (hinv.disj_res_act.mono hresSurv_sub
                ((hnorm_sub_exit.trans hexit_sub_pre).trans hallPre_sub_act)).symm
            · exact Finset.disjoint_empty_right _
          · dsimp only [termDump]
            split_ifs
            · exact (Finset.disjoint_of_subset_right hnorm_sub_exit hstay_exit_disj).symm
            · exact Finset.disjoint_empty_right _
        · have hsub_old : permEnd ∪ allLeftovers ∪ badExitMsgs ∪ resHandover ∪ termDump ⊆
              st.permProt ∪ finsetUnionList (st.activePairs.map Prod.snd) ∪ st.reserve := by
            refine Finset.union_subset (Finset.union_subset (Finset.union_subset
              (Finset.union_subset hpermEnd_sub
                (hleft_sub_act.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)))
              (((hbad_sub_exit.trans hexit_sub_pre).trans hallPre_sub_act).trans
                (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left))) ?_) ?_
            · dsimp only [resHandover]
              split_ifs
              · exact hresSurv_sub.trans Finset.subset_union_right
              · exact Finset.empty_subset _
            · dsimp only [termDump]
              split_ifs
              · exact (hstay_sub_pre.trans hallPre_sub_act).trans
                  (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
              · exact Finset.empty_subset _
          refine Finset.disjoint_of_subset_right hsub_old ?_
          rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨hinv.disj_exit_perm r, hinv.disj_exit_act r⟩, hinv.disj_exit_res r⟩
      disj_exit_res := fun r => by
        change Disjoint (if r.1 = j.1 + 1 then normExitMsgs else st.exitedBatch r) resNext
        have hres_sub : resNext ⊆ st.reserve := by
          dsimp only [resNext]
          split_ifs
          · exact hresSurv_sub
          · exact Finset.empty_subset _
        split_ifs with hr
        · exact (hinv.disj_res_act.mono hres_sub
            ((hnorm_sub_exit.trans hexit_sub_pre).trans hallPre_sub_act)).symm
        · exact Finset.disjoint_of_subset_right hres_sub (hinv.disj_exit_res r)
      disj_exit_act := fun r => by
        change Disjoint (if r.1 = j.1 + 1 then normExitMsgs else st.exitedBatch r)
          (finsetUnionList ((if stopNow then [] else staying).map Prod.snd))
        by_cases hsn : stopNow = true
        · simp [hsn, finsetUnionList]
        · have hsnF : stopNow = false := Bool.eq_false_iff.mpr hsn
          simp only [hsnF, Bool.false_eq_true, ↓reduceIte]
          split_ifs with hr
          · exact (Finset.disjoint_of_subset_right hnorm_sub_exit hstay_exit_disj).symm
          · exact Finset.disjoint_of_subset_right (hstay_sub_pre.trans hallPre_sub_act) (hinv.disj_exit_act r)
      disj_exit_pw := fun r₁ r₂ hne => by
        change Disjoint (if r₁.1 = j.1 + 1 then normExitMsgs else st.exitedBatch r₁)
          (if r₂.1 = j.1 + 1 then normExitMsgs else st.exitedBatch r₂)
        split_ifs with h1 h2
        · exact (hne (Fin.ext (h1.trans h2.symm))).elim
        · exact (Finset.disjoint_of_subset_right
            ((hnorm_sub_exit.trans hexit_sub_pre).trans hallPre_sub_act) (hinv.disj_exit_act r₂)).symm
        · exact Finset.disjoint_of_subset_right
            ((hnorm_sub_exit.trans hexit_sub_pre).trans hallPre_sub_act) (hinv.disj_exit_act r₁)
        · exact hinv.disj_exit_pw r₁ r₂ hne
      perm_norm_le := by
        change ((permEnd ∪ allLeftovers ∪ badExitMsgs ∪ resHandover ∪ termDump).card : ℝ) /
            (kappa W) ^ (duRem P.H n (j.1 + 1)) ≤ _
        have hunion_card : ((permEnd ∪ allLeftovers ∪ badExitMsgs ∪ resHandover ∪ termDump).card : ℝ) ≤
            (permEnd.card : ℝ) + (allLeftovers.card : ℝ) + (badExitMsgs.card : ℝ) +
            (resHandover.card : ℝ) + (termDump.card : ℝ) := by
          have h1 : (permEnd ∪ allLeftovers ∪ badExitMsgs ∪ resHandover ∪ termDump).card ≤
              permEnd.card + allLeftovers.card + badExitMsgs.card + resHandover.card + termDump.card := by
            calc _ ≤ (permEnd ∪ allLeftovers ∪ badExitMsgs ∪ resHandover).card + termDump.card :=
                  Finset.card_union_le _ _
              _ ≤ (permEnd ∪ allLeftovers ∪ badExitMsgs).card + resHandover.card + termDump.card :=
                  Nat.add_le_add_right (Finset.card_union_le _ _) _
              _ ≤ (permEnd ∪ allLeftovers).card + badExitMsgs.card + resHandover.card + termDump.card :=
                  Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
              _ ≤ permEnd.card + allLeftovers.card + badExitMsgs.card + resHandover.card + termDump.card :=
                  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
          exact_mod_cast h1
        have hdiv_all := div_le_div_of_nonneg_right hunion_card hpow1_pos.le
        simp only [add_div] at hdiv_all
        have hperm0 := hinv.perm_norm_le
        unfold duPermBudget at hperm0 ⊢
        simp only [hns, Bool.false_eq_true, ↓reduceIte, add_zero] at hperm0 hpermEnd_bd
        have hresHo_bd : (resHandover.card : ℝ) / (kappa W) ^ (duRem P.H n (j.1 + 1)) +
            (if 0 < st.l_real then 1 else 0 : ℕ) * DUConfig.τ_DS P +
            (if 0 < st.l_real then 2 * kappa W * (P.ω : ℝ) else 0) ≤
            (if 0 < lNext then 1 else 0 : ℕ) * DUConfig.τ_DS P +
            (if 0 < lNext then 2 * kappa W * (P.ω : ℝ) else 0) := by
          by_cases hl0 : st.l_real = 0
          · by_cases hJ : out.isJump = true
            · have hl1 : 0 < lNext := by dsimp only [lNext]; simp [hl0, hJ]
              simp only [hl0, lt_irrefl, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, hl1,
                Nat.cast_one, one_mul, resHandover, hJ, and_self]
              linarith [hres_jump_bd hl0 hJ]
            · have hJ0 : out.isJump = false := Bool.eq_false_iff.mpr hJ
              have hl0' : lNext = 0 := by dsimp only [lNext]; simp [hl0, hJ0]
              simp [hl0, hJ0, hl0', resHandover]
          · have hl_pos : 0 < st.l_real := Nat.pos_of_ne_zero hl0
            have hl'_pos : 0 < lNext := by dsimp only [lNext]; split_ifs <;> omega
            simp [hl0, hl_pos, hl'_pos, resHandover]
        have hbnd_add : (duBnd P.H n (j.1 + 1) : ℝ) = (duBnd P.H n j.1 : ℝ) + (duBlkLen P.H n j.1 : ℝ) := by
          exact_mod_cast (duBlkLen_add_eq P.H n j.1).symm
        have hterm1 : (2 + (duBnd P.H n j.1 : ℝ) * (Fintype.card X : ℝ) +
              (j.1 : ℝ) * ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1)) / (kappa W) ^ (duSuffixLen n) +
            (duBlkLen P.H n j.1 : ℝ) * (Fintype.card X : ℝ) / (kappa W) ^ (duSuffixLen n) +
            (((DUConfig.B_DT P) ^ (P.H + 1) : ℕ) : ℝ) / (kappa W) ^ (duSuffixLen n) =
            (2 + (duBnd P.H n (j.1 + 1) : ℝ) * (Fintype.card X : ℝ) +
              ((j.1 + 1 : ℕ) : ℝ) * ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1)) / (kappa W) ^ (duSuffixLen n) := by
          rw [hbnd_add]; push_cast; ring
        have hτ_nn : 0 ≤ DUConfig.τ_DS P := by
          unfold DUConfig.τ_DS
          exact div_nonneg (Rat.cast_nonneg.mpr P.hu_pos.le) (by positivity)
        have hterm2 : (((2 * j.1 * ((DUConfig.B_DT P) ^ P.H + 1) : ℕ) : ℝ) +
              (((DUConfig.B_DT P) ^ P.H + 1 : ℕ) : ℝ) + (((DUConfig.B_DT P) ^ P.H : ℕ) : ℝ)) * DUConfig.τ_DS P ≤
            ((2 * (j.1 + 1) * ((DUConfig.B_DT P) ^ P.H + 1) : ℕ) : ℝ) * DUConfig.τ_DS P := by
          apply mul_le_mul_of_nonneg_right _ hτ_nn
          push_cast; linarith
        have hsplit_tau0 : ((2 * j.1 * ((DUConfig.B_DT P) ^ P.H + 1) +
            (if 0 < st.l_real then 1 else 0) : ℕ) : ℝ) * DUConfig.τ_DS P =
            ((2 * j.1 * ((DUConfig.B_DT P) ^ P.H + 1) : ℕ) : ℝ) * DUConfig.τ_DS P +
            ((if 0 < st.l_real then 1 else 0 : ℕ) : ℝ) * DUConfig.τ_DS P := by push_cast; ring
        have hsplit_tau1 : ((2 * (j.1 + 1) * ((DUConfig.B_DT P) ^ P.H + 1) +
            (if 0 < lNext then 1 else 0) : ℕ) : ℝ) * DUConfig.τ_DS P =
            ((2 * (j.1 + 1) * ((DUConfig.B_DT P) ^ P.H + 1) : ℕ) : ℝ) * DUConfig.τ_DS P +
            ((if 0 < lNext then 1 else 0 : ℕ) : ℝ) * DUConfig.τ_DS P := by push_cast; ring
        dsimp only
        rw [hsplit_tau0] at hperm0
        rw [hsplit_tau1]
        linarith }
  · -- Already stopped (`st.stopped = true`)
    have hstT : st.stopped = true := Bool.eq_true_of_not_eq_false hns
    have hpermEnd_sub : duPermProtInBlk cfg n hn j st (duBlkLen P.H n j.1) le_rfl y_blk ⊆ st.permProt := by
      have hsub_s : ∀ (s : ℕ) (hs : s ≤ duBlkLen P.H n j.1) (pref : Fin s → Y),
          duPermProtInBlk cfg n hn j st s hs pref ⊆ st.permProt := by
        intro s
        induction s with
        | zero =>
          intro _ _
          dsimp only [duPermProtInBlk, duBlockHandovers, duActiveRules, duReserveRule]
          simp [hstT, finsetUnionList, DSFinsetRule.empty]
        | succ s ih =>
          intro hs pref
          dsimp only [duPermProtInBlk, duBlockHandovers, duActiveRules, duReserveRule]
          simp only [hstT, Bool.true_eq_false, ↓reduceDIte, false_and, ↓reduceIte,
            List.map_nil, finsetUnionList, DSFinsetRule.empty, Finset.union_empty]
          exact (u0StepNext_subset _ _ _ _).trans (ih _ _)
      exact hsub_s _ le_rfl y_blk
    have hlJ_eq : st.l_real = P.J := by
      by_contra hne
      have hlt : st.l_real < P.J := lt_of_le_of_ne hinv.l_real_le_J hne
      have hH := (hinv.stopped_j_stop hstT hlt).2
      have := j.2
      omega
    unfold duNextBnd
    simp only [hstT, Bool.true_eq_false, ↓reduceDIte]
    refine {
      active_labels := fun h => by simp at h
      active_stopped := fun _ => rfl
      stopped_j_stop := fun _ hlt => absurd hlJ_eq (ne_of_lt hlt)
      stopped_at_H := fun _ => rfl
      l_real_le_J := hinv.l_real_le_J
      active_cap := fun _ h => by simp at h
      reserve_bound := fun hl0 => by dsimp only at hl0; have := P.hJ_pos; omega
      reserve_empty_pos := fun _ => rfl
      exited_zero := hinv.exited_zero
      exited_future := fun r hr => hinv.exited_future r (by omega)
      exited_card := hinv.exited_card
      active_pw := by simp
      disj_perm_act := by simp [finsetUnionList]
      disj_perm_res := Finset.disjoint_empty_right _
      disj_res_act := by simp [finsetUnionList]
      disj_exit_perm := fun r => Finset.disjoint_of_subset_right hpermEnd_sub (hinv.disj_exit_perm r)
      disj_exit_res := fun _ => Finset.disjoint_empty_right _
      disj_exit_act := fun _ => by simp [finsetUnionList]
      disj_exit_pw := hinv.disj_exit_pw
      perm_norm_le := by
        have hperm0 := hinv.perm_norm_le
        unfold duPermBudget at hperm0 ⊢
        simp only [hstT, ↓reduceIte, add_zero] at hpermEnd_bd hperm0 ⊢
        have hbnd_add : (duBnd P.H n (j.1 + 1) : ℝ) = (duBnd P.H n j.1 : ℝ) + (duBlkLen P.H n j.1 : ℝ) := by
          exact_mod_cast (duBlkLen_add_eq P.H n j.1).symm
        have hB_nn : (0 : ℝ) ≤ ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1) / (kappa W) ^ (duSuffixLen n) := by
          positivity
        have hτ_nn : 0 ≤ DUConfig.τ_DS P := by
          unfold DUConfig.τ_DS
          exact div_nonneg (Rat.cast_nonneg.mpr P.hu_pos.le) (by positivity)
        have hterm1 : (2 + (duBnd P.H n j.1 : ℝ) * (Fintype.card X : ℝ) +
              (j.1 : ℝ) * ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1)) / (kappa W) ^ (duSuffixLen n) +
            (duBlkLen P.H n j.1 : ℝ) * (Fintype.card X : ℝ) / (kappa W) ^ (duSuffixLen n) ≤
            (2 + (duBnd P.H n (j.1 + 1) : ℝ) * (Fintype.card X : ℝ) +
              ((j.1 + 1 : ℕ) : ℝ) * ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1)) / (kappa W) ^ (duSuffixLen n) := by
          rw [hbnd_add]; push_cast
          have hEq : (2 + ((duBnd P.H n j.1 : ℝ) + (duBlkLen P.H n j.1 : ℝ)) * (Fintype.card X : ℝ) +
                ((j.1 : ℝ) + 1) * ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1)) / (kappa W) ^ (duSuffixLen n) =
              (2 + (duBnd P.H n j.1 : ℝ) * (Fintype.card X : ℝ) +
                (j.1 : ℝ) * ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1)) / (kappa W) ^ (duSuffixLen n) +
              (duBlkLen P.H n j.1 : ℝ) * (Fintype.card X : ℝ) / (kappa W) ^ (duSuffixLen n) +
              ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1) / (kappa W) ^ (duSuffixLen n) := by ring
          linarith
        have hterm2 : ((2 * j.1 * ((DUConfig.B_DT P) ^ P.H + 1) +
            (if 0 < st.l_real then 1 else 0) : ℕ) : ℝ) * DUConfig.τ_DS P ≤
            ((2 * (j.1 + 1) * ((DUConfig.B_DT P) ^ P.H + 1) +
            (if 0 < st.l_real then 1 else 0) : ℕ) : ℝ) * DUConfig.τ_DS P := by
          apply mul_le_mul_of_nonneg_right _ hτ_nn
          exact_mod_cast Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ j.1))) _
        linarith }

/-- Inductive invariant `DUBndInv` holds for `duRunBnd` at every boundary `j ≤ P.H` and every `y`. -/
lemma duRunBnd_inv :
    ∀ (j : ℕ) (hj : j ≤ P.H) (y : Fin (duBnd P.H n j) → Y),
      DUBndInv (P := P) (sol := sol) n j hj (duRunBnd cfg n hn j hj y)
  | 0, _, _ => duInitBndData_inv cfg n hn
  | j + 1, hj, _ =>
      duNextBnd_inv cfg n hn ⟨j, hj⟩ _ (duRunBnd_inv j (Nat.le_of_succ_le hj) _) _

/-- `exitedBatch` at boundary `r` freezes once boundary `r` is passed. -/
lemma duRunBnd_exitedBatch_eq :
    ∀ (j : ℕ) (hj : j ≤ P.H) (y : Fin (duBnd P.H n j) → Y) (r : Fin (P.H + 1)) (hr : r.1 ≤ j),
      (duRunBnd cfg n hn j hj y).exitedBatch r =
        (duRunBnd cfg n hn r.1 (Nat.lt_succ_iff.mp r.2) (prefixToBnd y r.1 hr)).exitedBatch r
  | 0, _, _, r, hr => by
    have hr0 : r.1 = 0 := Nat.eq_zero_of_le_zero hr
    cases r with | mk rv hrlt =>
    dsimp only at hr0
    subst hr0
    rfl
  | j + 1, hj, y, r, hr => by
    rcases eq_or_lt_of_le hr with heq | hlt
    · cases r with | mk rv hrlt =>
      dsimp only at heq
      subst heq
      rfl
    · have hrj : r.1 ≤ j := Nat.lt_succ_iff.mp hlt
      have hne : r.1 ≠ j + 1 := by omega
      have hstep : (duRunBnd cfg n hn (j + 1) hj y).exitedBatch r =
          (duRunBnd cfg n hn j (Nat.le_of_succ_le hj) (prefixToBnd y j (Nat.le_succ j))).exitedBatch r := by
        dsimp only [duRunBnd, duNextBnd]
        split_ifs <;> simp [hne]
      rw [hstep, duRunBnd_exitedBatch_eq j (Nat.le_of_succ_le hj) (prefixToBnd y j (Nat.le_succ j)) r hrj]
      rfl

/-- **Terminal permanent protection cap (`DU` §5 (4))**:
    at `j = P.H`, for EVERY prefix `y_H : Fin (duBnd P.H n P.H) → Y`,
    `permProt.card / κ^{k_n} ≤ B_cap P`. -/
lemma duRunBnd_H_permProt_le (y_H : Fin (duBnd P.H n P.H) → Y) :
    ((duRunBnd cfg n hn P.H le_rfl y_H).permProt.card : ℝ) / (kappa W) ^ (duSuffixLen n) ≤
      DUConfig.B_cap P := by
  set st := duRunBnd cfg n hn P.H le_rfl y_H
  have hinv := duRunBnd_inv cfg n hn P.H le_rfl y_H
  have hstT : st.stopped = true := hinv.stopped_at_H rfl
  have hbd : (st.permProt.card : ℝ) / (kappa W) ^ (duRem P.H n P.H) ≤
      duPermBudget (P := P) n P.H st := hinv.perm_norm_le
  rw [duRem_H P.H_pos hn.sched.2.2.2.le] at hbd
  unfold duPermBudget at hbd
  simp only [hstT, ↓reduceIte] at hbd
  have hdt := dt_pathwise_bound sol st.hist st.hvalid
  -- Term 1 ≤ u / 4
  have hT1 : (2 + (duBnd P.H n P.H : ℝ) * (Fintype.card X : ℝ) +
        (P.H : ℝ) * ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1)) / (kappa W) ^ (duSuffixLen n) ≤
      (P.u : ℝ) / 4 := by
    have hbnd_le : (duBnd P.H n P.H : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (duBnd_le_n P.H n P.H P.H_pos le_rfl)
    have hpow_pos : 0 < (kappa W) ^ (duSuffixLen n) := pow_pos (kappa_pos W) _
    have hnum : 2 + (duBnd P.H n P.H : ℝ) * (Fintype.card X : ℝ) +
          (P.H : ℝ) * ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1) ≤
        2 + (n : ℝ) * (Fintype.card X : ℝ) +
          (P.H : ℝ) * ((DUConfig.B_DT P : ℕ) : ℝ) ^ (P.H + 1) := by
      have : (0 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (div_le_div_of_nonneg_right hnum hpow_pos.le).trans hn.herr_prot
  -- Term 2 ≤ u / 4
  have hT2 : ((2 * P.H * ((DUConfig.B_DT P) ^ P.H + 1) +
        (if 0 < st.l_real then 1 else 0) : ℕ) : ℝ) * DUConfig.τ_DS P ≤ (P.u : ℝ) / 4 := by
    have hleN : 2 * P.H * ((DUConfig.B_DT P) ^ P.H + 1) + (if 0 < st.l_real then 1 else 0) ≤
        DUConfig.N_tau P := by
      unfold DUConfig.N_tau; split_ifs <;> omega
    have hτ_nn : 0 ≤ DUConfig.τ_DS P := by
      unfold DUConfig.τ_DS
      exact div_nonneg (Rat.cast_nonneg.mpr P.hu_pos.le) (by positivity)
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hleN) hτ_nn
    have hNpos : (0 : ℝ) < (DUConfig.N_tau P : ℝ) := Nat.cast_pos.mpr (DUConfig.N_tau_pos P)
    have hEq : ((DUConfig.N_tau P : ℕ) : ℝ) * DUConfig.τ_DS P = (P.u : ℝ) / 4 := by
      unfold DUConfig.τ_DS; field_simp [hNpos.ne']
    linarith
  -- Term 3 ≤ 2 * u
  have hT3 : 2 * (dtRun sol st.hist st.hvalid).badExitWeight ≤ 2 * (P.u : ℝ) := by
    linarith [hdt.2.2.1.1]
  have hu_pos : (0 : ℝ) < (P.u : ℝ) := Rat.cast_pos.mpr P.hu_pos
  -- Case split on `st.l_real = 0`, `1 ≤ st.l_real < P.J`, `st.l_real = P.J`
  by_cases hlJ : st.l_real = P.J
  · have hJ_pos : 0 < P.J := P.hJ_pos
    simp only [hlJ, hJ_pos, ↓reduceIte] at hbd hT2
    have hle : ((st.permProt.card : ℝ) / (kappa W) ^ (duSuffixLen n)) ≤ DUConfig.cap2 P := by
      unfold DUConfig.cap2; linarith
    exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hltJ : st.l_real < P.J := lt_of_le_of_ne hinv.l_real_le_J hlJ
    have hj_stop_H : st.j_stop = P.H := (hinv.stopped_j_stop hstT hltJ).1
    have hterm_dt := (hdt.2.2.2.2.2.1 hj_stop_H (st.hl_eq.symm ▸ hltJ)).2
    have hsc_eq : duScale P st.j_stop (outcomeJumps st.hist) = duScale P P.H st.l_real :=
      congrArg₂ (duScale P) hj_stop_H st.hl_eq
    have hlam_eq : (P.lam : ℝ) ^ outcomeJumps st.hist = (P.lam : ℝ) ^ st.l_real := by
      rw [st.hl_eq]
    rw [hsc_eq, hlam_eq] at hterm_dt
    by_cases hl0 : st.l_real = 0
    · simp only [hl0, lt_irrefl, ↓reduceIte, add_zero] at hbd hT2
      have h0neJ : ¬ (0 : ℕ) = P.J := by have := P.hJ_pos; omega
      simp only [h0neJ, ↓reduceIte] at hbd
      rw [hl0, pow_zero, mul_one] at hterm_dt
      have hle : ((st.permProt.card : ℝ) / (kappa W) ^ (duSuffixLen n)) ≤ DUConfig.cap0 P := by
        unfold DUConfig.cap0; linarith
      exact hle.trans (le_max_left _ _)
    · have hl_pos : 0 < st.l_real := Nat.pos_of_ne_zero hl0
      simp only [hlJ, hl_pos, ↓reduceIte] at hbd hT2
      have hlam_pow : (P.lam : ℝ) ^ st.l_real ≤ (P.lam : ℝ) := by
        have h1 : (P.lam : ℝ) ^ st.l_real ≤ (P.lam : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (Rat.cast_nonneg.mpr P.lam_pos.le) (by exact_mod_cast P.lam_lt_one.le) hl_pos
        simpa using h1
      have hpref_nn : 0 ≤ (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr P.ω_lt_one.le) (by linarith)
      have hap_nn : (0 : ℝ) ≤ (P.a_plus : ℝ) := Rat.cast_nonneg.mpr P.a_plus_pos.le
      have hterm_le1 : duScale P P.H st.l_real * (dtRun sol st.hist st.hvalid).activeWeight ≤
          (1 - (P.ω : ℝ)) * (1 + 2 * (P.u : ℝ)) * (P.lam : ℝ) * (P.a_plus : ℝ) := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_pow hpref_nn) hap_nn
        linarith
      have hle : ((st.permProt.card : ℝ) / (kappa W) ^ (duSuffixLen n)) ≤ DUConfig.cap1 P := by
        unfold DUConfig.cap1; linarith
      exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))

/-! #### Canonical Exit Ranking, Terminal Candidate Set, and Full Feedback Code `duCode` -/

/-- Canonical injective rank of `m ∈ B` inside `Fin (duExitMaxCard n r)` whenever `B.card ≤ duExitMaxCard n r`. -/
noncomputable def duExitRank (r : Fin (P.H + 1)) (B : Finset (Fin (exactMsgCount n (R0 W))))
    (hcard : B.card ≤ duExitMaxCard (P := P) n r) (m : Fin (exactMsgCount n (R0 W))) (hm : m ∈ B) :
    Fin (duExitMaxCard (P := P) n r) :=
  Fin.castLE hcard ((Fintype.equivFinOfCardEq (Fintype.card_coe B)) ⟨m, hm⟩)

lemma duExitRank_injective (r : Fin (P.H + 1)) (B : Finset (Fin (exactMsgCount n (R0 W))))
    (hcard : B.card ≤ duExitMaxCard (P := P) n r)
    {m₁ m₂ : Fin (exactMsgCount n (R0 W))} (h1 : m₁ ∈ B) (h2 : m₂ ∈ B)
    (heq : duExitRank (P := P) n r B hcard m₁ h1 = duExitRank (P := P) n r B hcard m₂ h2) :
    m₁ = m₂ := by
  unfold duExitRank at heq
  have hsub := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).injective (Fin.castLE_injective hcard heq)
  exact congrArg Subtype.val hsub

/-- Slice of `y_pre : Fin (n - k_n) → Y` from boundary `r` to `n - k_n` (the list-code block). -/
noncomputable def duListSlice (y_pre : Fin (n - duSuffixLen n) → Y) (r : Fin (P.H + 1)) :
    Fin (duRem P.H n r.1 - duSuffixLen n) → Y :=
  fun u => y_pre ⟨duBnd P.H n r.1 + u.1, by
    have hu := u.2
    have hle := duBnd_le_sub P.H n r.1 P.H_pos (Nat.lt_succ_iff.mp r.2)
    have hk := hn.sched.2.2.2.le
    unfold duRem at hu
    omega⟩

/-- Cast `y_pre : Fin (n - k_n) → Y` to `Fin (duBnd P.H n P.H) → Y`. -/
noncomputable def duPreToH (y_pre : Fin (n - duSuffixLen n) → Y) : Fin (duBnd P.H n P.H) → Y :=
  fun u => y_pre ⟨u.1, by rw [← duBnd_H P.H_pos]; exact u.2⟩

/-- Decoded list subset of messages from boundary `r` given `y_pre : Fin (n - k_n) → Y`. -/
noncomputable def duDecodedListAt (y_pre : Fin (n - duSuffixLen n) → Y) (r : Fin (P.H + 1)) :
    Finset (Fin (exactMsgCount n (R0 W))) := by
  classical
  let stH := duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)
  let B := stH.exitedBatch r
  have hcard : B.card ≤ duExitMaxCard (P := P) n r :=
    (duRunBnd_inv cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).exited_card r
  exact B.filter fun m => ∃ hm : m ∈ B,
    duExitRank (P := P) n r B hcard m hm ∈ (duListCode cfg n r).2 (duListSlice cfg n hn y_pre r)

lemma duDecodedListAt_card_le (y_pre : Fin (n - duSuffixLen n) → Y) (r : Fin (P.H + 1)) :
    (duDecodedListAt cfg n hn y_pre r).card ≤ cfg.k_list := by
  classical
  let stH := duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)
  let B := stH.exitedBatch r
  have hcard : B.card ≤ duExitMaxCard (P := P) n r :=
    (duRunBnd_inv cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).exited_card r
  let L := (duListCode cfg n r).2 (duListSlice cfg n hn y_pre r)
  have hle_L : (duDecodedListAt cfg n hn y_pre r).card ≤ L.card := by
    refine Finset.card_le_card_of_injOn
      (fun m => if hm : m ∈ B then duExitRank (P := P) n r B hcard m hm
        else ⟨0, duExitMaxCard_pos (P := P) n r⟩) ?_ ?_
    · intro m hm
      have ⟨hmB, ⟨_, hmem⟩⟩ := Finset.mem_filter.mp hm
      dsimp only
      split_ifs with h
      · exact hmem
      · exact absurd hmB h
    · intro m₁ hm₁ m₂ hm₂ heq
      have hm₁B := (Finset.mem_filter.mp hm₁).1
      have hm₂B := (Finset.mem_filter.mp hm₂).1
      dsimp only at heq
      have h1 : (if hm : m₁ ∈ B then duExitRank (P := P) n r B hcard m₁ hm
          else ⟨0, duExitMaxCard_pos (P := P) n r⟩) = duExitRank (P := P) n r B hcard m₁ hm₁B := by
        split_ifs with h
        · rfl
        · exact absurd hm₁B h
      have h2 : (if hm : m₂ ∈ B then duExitRank (P := P) n r B hcard m₂ hm
          else ⟨0, duExitMaxCard_pos (P := P) n r⟩) = duExitRank (P := P) n r B hcard m₂ hm₂B := by
        split_ifs with h
        · rfl
        · exact absurd hm₂B h
      rw [h1, h2] at heq
      exact duExitRank_injective (P := P) n r B hcard hm₁B hm₂B heq
  exact hle_L.trans ((duListCode_spec cfg n hn r).1 _)

/-- Shared candidate set `candSet(y_pre)` entering the length-`k_n` zero-error suffix (`DU` §5). -/
noncomputable def duCandSet (y_pre : Fin (n - duSuffixLen n) → Y) :
    Finset (Fin (exactMsgCount n (R0 W))) := by
  classical
  let stH := duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)
  exact stH.permProt ∪
    (Finset.univ.filter fun r : Fin (P.H + 1) => 0 < r.1).biUnion (duDecodedListAt cfg n hn y_pre)

/-- **Terminal zero-error suffix fit (`DU` §5)**:
    for EVERY `y_pre : Fin (n - k_n) → Y`, `duCandSet.card ≤ zeroErrMaxMsg W (duSuffixLen n)`. -/
theorem duCandSet_card_le (y_pre : Fin (n - duSuffixLen n) → Y) :
    (duCandSet cfg n hn y_pre).card ≤ zeroErrMaxMsg W (duSuffixLen n) := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hpow_pos : 0 < (kappa W) ^ (duSuffixLen n) := pow_pos hκ_pos _
  let stH := duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)
  have hfilt_card : (Finset.univ.filter fun r : Fin (P.H + 1) => 0 < r.1).card = P.H := by
    have hbij : (Finset.univ.filter fun r : Fin (P.H + 1) => 0 < r.1).card =
        (Finset.univ : Finset (Fin P.H)).card := by
      refine Finset.card_bij (fun r hr => ⟨r.1 - 1, by
          have h1 := (Finset.mem_filter.mp hr).2; have h2 := r.2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ h => by
          have h1 := (Finset.mem_filter.mp hr₁).2
          have h2 := (Finset.mem_filter.mp hr₂).2
          have hv : r₁.1 - 1 = r₂.1 - 1 := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun i _ => ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩, Fin.ext (by dsimp)⟩)
    simpa using hbij
  have hbi_le : ((Finset.univ.filter fun r : Fin (P.H + 1) => 0 < r.1).biUnion
      (duDecodedListAt cfg n hn y_pre)).card ≤ P.H * cfg.k_list := by
    calc _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (P.H + 1) => 0 < r.1),
            (duDecodedListAt cfg n hn y_pre r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin (P.H + 1) => 0 < r.1), cfg.k_list :=
          Finset.sum_le_sum fun r _ => duDecodedListAt_card_le cfg n hn y_pre r
      _ = P.H * cfg.k_list := by rw [Finset.sum_const, hfilt_card, smul_eq_mul]
  have hu_le : ((duCandSet cfg n hn y_pre).card : ℝ) / (kappa W) ^ (duSuffixLen n) ≤
      (zeroErrMaxMsg W (duSuffixLen n) : ℝ) / (kappa W) ^ (duSuffixLen n) := by
    have h1 : ((duCandSet cfg n hn y_pre).card : ℝ) ≤ (stH.permProt.card : ℝ) + ((P.H * cfg.k_list : ℕ) : ℝ) := by
      have hnat : (duCandSet cfg n hn y_pre).card ≤ stH.permProt.card + P.H * cfg.k_list :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left hbi_le _)
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right h1 hpow_pos.le
    rw [add_div] at hdiv
    have hperm := duRunBnd_H_permProt_le cfg n hn (duPreToH (P := P) n y_pre)
    have hlist := hn.hlist_slack
    have hα := alphaPack_le_normZeroErr W (duSuffixLen n)
    unfold DUConfig.δ_slack at hlist
    linarith
  have hR : ((duCandSet cfg n hn y_pre).card : ℝ) ≤ (zeroErrMaxMsg W (duSuffixLen n) : ℝ) :=
    (div_le_div_iff_of_pos_right hpow_pos).mp hu_le
  exact_mod_cast hR

/-- **Full causal length-`n` deterministic feedback encoder for `exactMsgCount n (R0 W)` messages** (`DU` §§1–5). -/
noncomputable def duEncoder : FeedbackEncoder X Y n (exactMsgCount n (R0 W)) where
  encode step m pref := by
    classical
    exact if hlt : step.1 < n - duSuffixLen n then
      let j : Fin P.H := duBlockOfStep hn.sched step.1 hlt
      have hspec : duBnd P.H n j.1 ≤ step.1 ∧ step.1 < duBnd P.H n (j.1 + 1) :=
        duBlockOfStep_spec hn.sched step.1 hlt
      have hs_lt : step.1 - duBnd P.H n j.1 < duBlkLen P.H n j.1 := by
        have := duBlkLen_add_eq P.H n j.1; omega
      let y_j : Fin (duBnd P.H n j.1) → Y := fun u => pref ⟨u.1, lt_of_lt_of_le u.2 hspec.1⟩
      let st := duRunBnd cfg n hn j.1 j.2.le y_j
      let blkPref : Fin (step.1 - duBnd P.H n j.1) → Y := fun u =>
        pref ⟨duBnd P.H n j.1 + u.1, by have := u.2; omega⟩
      let sFin : Fin (duBlkLen P.H n j.1) := ⟨step.1 - duBnd P.H n j.1, hs_lt⟩
      let permS := duPermProtInBlk cfg n hn j st sFin.1 (le_of_lt hs_lt) blkPref
      if m ∈ permS then
        roundAlloc permS P.U0.toSimplex m
      else if m ∈ (duReserveRule cfg n hn j st).trackedAt sFin.castSucc blkPref then
        (duReserveRule cfg n hn j st).enc.encode sFin m blkPref
      else if hact : ∃ r ∈ duActiveRules cfg n hn j st, m ∈ r.trackedAt sFin.castSucc blkPref then
        (Classical.choose hact).enc.encode sFin m blkPref
      else if hex : ∃ r : Fin (P.H + 1), r.1 ≤ j.1 ∧ m ∈ st.exitedBatch r then
        let r := Classical.choose hex
        have hr_spec := Classical.choose_spec hex
        have hcard : (st.exitedBatch r).card ≤ duExitMaxCard (P := P) n r :=
          (duRunBnd_inv cfg n hn j.1 j.2.le y_j).exited_card r
        have hstep_ge : duBnd P.H n r.1 ≤ step.1 :=
          (duBnd_mono P.H n hr_spec.1).trans hspec.1
        have hidx_lt : step.1 - duBnd P.H n r.1 < duRem P.H n r.1 - duSuffixLen n := by
          unfold duRem; omega
        (duListCode cfg n r).1 (duExitRank (P := P) n r (st.exitedBatch r) hcard m hr_spec.2)
          ⟨step.1 - duBnd P.H n r.1, hidx_lt⟩
      else
        Classical.arbitrary X
    else
      let y_pre : Fin (n - duSuffixLen n) → Y := fun u => pref ⟨u.1, by have := u.2; omega⟩
      let cand := duCandSet cfg n hn y_pre
      if hm : m ∈ cand then
        let eqCand : cand ≃ Fin cand.card := Fintype.equivFinOfCardEq (Fintype.card_coe cand)
        let idx : Fin (zeroErrMaxMsg W (duSuffixLen n)) :=
          Fin.castLE (duCandSet_card_le cfg n hn y_pre) (eqCand ⟨m, hm⟩)
        let sufStep : Fin (duSuffixLen n) := ⟨step.1 - (n - duSuffixLen n), by
          have := step.2; have := hn.sched.2.2.2; omega⟩
        let sufPref : Fin sufStep.1 → Y := fun u =>
          pref ⟨(n - duSuffixLen n) + u.1, by have := u.2; dsimp only [sufStep] at this; omega⟩
        (duSuffixCode n).enc.encode sufStep idx sufPref
      else
        Classical.arbitrary X

/-- **Full length-`n` deterministic decoder** (`DU` §5). -/
noncomputable def duDecoder : FeedbackDecoder Y n (exactMsgCount n (R0 W)) := fun y => by
  classical
  let y_pre : Fin (n - duSuffixLen n) → Y := fun u => y ⟨u.1, lt_of_lt_of_le u.2 (Nat.sub_le n _)⟩
  let y_suf : Fin (duSuffixLen n) → Y := fun u => y ⟨(n - duSuffixLen n) + u.1, by
    have := u.2; have := hn.sched.2.2.2; omega⟩
  let cand := duCandSet cfg n hn y_pre
  let eqCand : cand ≃ Fin cand.card := Fintype.equivFinOfCardEq (Fintype.card_coe cand)
  let idx := (duSuffixCode (W := W) n).dec y_suf
  exact if hidx : idx.1 < cand.card then (eqCand.symm ⟨idx.1, hidx⟩).1
    else ⟨0, exactMsgCount_pos n (R0 W)⟩

/-- Complete length-`n` feedback code `duCode cfg n hn : FeedbackCode X Y n (exactMsgCount n (R0 W))`. -/
noncomputable def duCode : FeedbackCode X Y n (exactMsgCount n (R0 W)) :=
  ⟨duEncoder cfg n hn, duDecoder cfg n hn⟩

/-! ### 7. Encoder Agreement, Trajectory Cost Invariant, Per-Message Error Bound, and Main `DU` Theorems -/

/-! #### 7.1 Prefix/Suffix Splitting, Block Cost Recursion, and Encoder Agreement -/

/-- Equivalence splitting `Fin n → Y` into prefix `Fin t → Y` and suffix `Fin (n - t) → Y`. -/
def splitPrefixEquiv {m_len t : ℕ} (ht : t ≤ m_len) :
    (Fin m_len → Y) ≃ (Fin t → Y) × (Fin (m_len - t) → Y) where
  toFun y := (fun u => y ⟨u.1, lt_of_lt_of_le u.2 ht⟩, fun v => y ⟨t + v.1, by omega⟩)
  invFun p s := if h : s.1 < t then p.1 ⟨s.1, h⟩ else p.2 ⟨s.1 - t, by omega⟩
  left_inv y := by
    funext s
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := by
    rcases p with ⟨y1, y2⟩
    refine Prod.ext ?_ ?_
    · funext u; simp [u.2]
    · funext v
      have hnot : ¬ (t + v.1 < t) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)

/-- Exact factorization of `prefixProb` at any intermediate cut `t ≤ m_len ≤ n`. -/
lemma prefixProb_split {m_len t : ℕ} (ht : t ≤ m_len) (hm_le : m_len ≤ n)
    (enc : FeedbackEncoder X Y n (exactMsgCount n (R0 W)))
    (m : Fin (exactMsgCount n (R0 W))) (y1 : Fin t → Y) (y2 : Fin (m_len - t) → Y) :
    prefixProb W enc m m_len hm_le ((splitPrefixEquiv ht).symm (y1, y2)) =
      prefixProb W enc m t (ht.trans hm_le) y1 *
        ∏ s : Fin (m_len - t),
          W.prob (enc.encode ⟨t + s.1, by omega⟩ m (fun u : Fin (t + s.1) =>
            if h : u.1 < t then y1 ⟨u.1, h⟩ else y2 ⟨u.1 - t, by omega⟩)) (y2 s) := by
  unfold prefixProb
  let eIdx : Fin t ⊕ Fin (m_len - t) ≃ Fin m_len :=
    { toFun := fun s => match s with
        | Sum.inl u => ⟨u.1, lt_of_lt_of_le u.2 ht⟩
        | Sum.inr v => ⟨t + v.1, by omega⟩
      invFun := fun s => if h : s.1 < t then Sum.inl ⟨s.1, h⟩ else Sum.inr ⟨s.1 - t, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl u => simp [u.2]
        | inr v =>
          have hnot : ¬ (t + v.1 < t) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun s => by
        dsimp only
        split_ifs with h
        · rfl
        · exact Fin.ext (by dsimp only; omega) }
  rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun u _ => ?_) (Finset.prod_congr rfl fun v _ => ?_)
  · dsimp [eIdx, splitPrefixEquiv]
    have hu : u.1 < t := u.2
    simp only [hu, ↓reduceDIte]
    congr 2
    funext w
    have hw : w.1 < t := lt_trans w.2 u.2
    simp only [hw, ↓reduceDIte]
  · dsimp [eIdx, splitPrefixEquiv]
    have hnot : ¬ (t + v.1 < t) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 2
    exact Fin.ext (by dsimp only; omega)

/-- Causal marginalization of `pathProb` over the suffix after step `t ≤ n`. -/
lemma sum_pathProb_splitPrefix {t : ℕ} (ht : t ≤ n)
    (enc : FeedbackEncoder X Y n (exactMsgCount n (R0 W)))
    (m : Fin (exactMsgCount n (R0 W))) (y_pre : Fin t → Y) :
    (∑ y_suf : Fin (n - t) → Y, pathProb W enc m ((splitPrefixEquiv ht).symm (y_pre, y_suf))) =
      prefixProb W enc m t ht y_pre := by
  have hterm : ∀ y_suf : Fin (n - t) → Y,
      pathProb W enc m ((splitPrefixEquiv ht).symm (y_pre, y_suf)) =
      prefixProb W enc m t ht y_pre *
        ∏ s : Fin (n - t),
          W.prob (enc.encode ⟨t + s.1, by omega⟩ m (fun u : Fin (t + s.1) =>
            if h : u.1 < t then y_pre ⟨u.1, h⟩ else y_suf ⟨u.1 - t, by omega⟩)) (y_suf s) := by
    intro y_suf
    rw [← prefixProb_n_eq_pathProb]
    exact prefixProb_split n ht le_rfl enc m y_pre y_suf
  simp_rw [hterm, ← Finset.mul_sum]
  rw [causal_suffix_sum_one (fun _ => W.prob) (fun _ => W.row_sum) (fun s => enc.encode s m) t ht y_pre,
    mul_one]

/-- Positive `prefixProb` implies every step probability along the prefix is strictly positive. -/
lemma prefixProb_pos_step {t : ℕ} (ht : t ≤ n)
    (enc : FeedbackEncoder X Y n (exactMsgCount n (R0 W)))
    (m : Fin (exactMsgCount n (R0 W))) (y : Fin t → Y)
    (hpos : 0 < prefixProb W enc m t ht y) (s : Fin t) :
    0 < W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 ht⟩ m (fun u => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s) := by
  by_contra hle
  push Not at hle
  have hzero : W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 ht⟩ m (fun u => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s) = 0 :=
    le_antisymm hle (W.nonneg _ _)
  have hp0 : prefixProb W enc m t ht y = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ s) hzero
  linarith

/-- Positive `prefixProb` at `t_2` implies positive `prefixProb` at any earlier prefix `t_1 ≤ t_2`. -/
lemma prefixProb_pos_of_le {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2n : t₂ ≤ n)
    (enc : FeedbackEncoder X Y n (exactMsgCount n (R0 W)))
    (m : Fin (exactMsgCount n (R0 W))) (y : Fin t₂ → Y)
    (hpos : 0 < prefixProb W enc m t₂ h2n y) :
    0 < prefixProb W enc m t₁ (h12.trans h2n) (fun u => y ⟨u.1, lt_of_lt_of_le u.2 h12⟩) := by
  apply Finset.prod_pos
  intro s _
  exact prefixProb_pos_step n h2n enc m y hpos ⟨s.1, lt_of_lt_of_le s.2 h12⟩

/-- One-block recursion for `blockCondDivSum`. -/
lemma blockCondDivSum_succ (j : Fin P.H)
    (enc : FeedbackEncoder X Y n (exactMsgCount n (R0 W)))
    (m : Fin (exactMsgCount n (R0 W))) (y : Fin (duBnd P.H n (j.1 + 1)) → Y) :
    blockCondDivSum W hn.sched (Nat.succ_le_of_lt j.2) enc m y =
      blockCondDivSum W hn.sched j.2.le enc m (prefixToBnd y j.1 (Nat.le_succ j.1)) +
      (duBlkLen P.H n j.1 : ℝ) *
        jointCondDiv W (blockEmpJointType hn.sched (Nat.succ_le_of_lt j.2) enc m y (Fin.last j.1)) := by
  unfold blockCondDivSum
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Unified subset bound for `duPermProtInBlk` (valid whether `st.stopped` is `false` or `true`). -/
lemma duPermProtInBlk_subset_all (j : Fin P.H) (st : DUBndData P sol n j.1)
    (hinv : DUBndInv (P := P) (sol := sol) n j.1 j.2.le st)
    (s : ℕ) (hs : s ≤ duBlkLen P.H n j.1) (pref : Fin s → Y) :
    duPermProtInBlk cfg n hn j st s hs pref ⊆
      st.permProt ∪ finsetUnionList (st.activePairs.map Prod.snd) ∪ st.reserve := by
  by_cases hns : st.stopped = false
  · exact duPermProtInBlk_subset_active cfg n hn j st hinv hns s hs pref
  · have hstT : st.stopped = true := Bool.eq_true_of_not_eq_false hns
    have hsub : duPermProtInBlk cfg n hn j st s hs pref ⊆ st.permProt := by
      induction s with
      | zero =>
        dsimp only [duPermProtInBlk, duBlockHandovers, duActiveRules, duReserveRule]
        simp [hstT, finsetUnionList, DSFinsetRule.empty]
      | succ s ih =>
        dsimp only [duPermProtInBlk, duBlockHandovers, duActiveRules, duReserveRule]
        simp only [hstT, Bool.true_eq_false, ↓reduceDIte, false_and, ↓reduceIte,
          List.map_nil, finsetUnionList, DSFinsetRule.empty, Finset.union_empty]
        exact (u0StepNext_subset _ _ _ _).trans (ih _ _)
    exact hsub.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)

/-- Exact evaluation of `segEncoder P.H_pos (duEncoder cfg n hn) j.1 j.2 y_j` inside block `j`. -/
lemma segEncoder_duEncoder_eq (j : Fin P.H) (y_j : Fin (duBnd P.H n j.1) → Y)
    (s : Fin (duBlkLen P.H n j.1)) (m : Fin (exactMsgCount n (R0 W))) (blkPref : Fin s.1 → Y) :
    let st := duRunBnd cfg n hn j.1 j.2.le y_j
    let permS := duPermProtInBlk cfg n hn j st s.1 s.2.le blkPref
    (segEncoder P.H_pos (duEncoder cfg n hn) j.1 j.2 y_j).encode s m blkPref =
      if m ∈ permS then
        roundAlloc permS P.U0.toSimplex m
      else if m ∈ (duReserveRule cfg n hn j st).trackedAt s.castSucc blkPref then
        (duReserveRule cfg n hn j st).enc.encode s m blkPref
      else if hact : ∃ r ∈ duActiveRules cfg n hn j st, m ∈ r.trackedAt s.castSucc blkPref then
        (Classical.choose hact).enc.encode s m blkPref
      else if hex : ∃ r : Fin (P.H + 1), r.1 ≤ j.1 ∧ m ∈ st.exitedBatch r then
        let r := Classical.choose hex
        have hr_spec := Classical.choose_spec hex
        have hcard : (st.exitedBatch r).card ≤ duExitMaxCard (P := P) n r :=
          (duRunBnd_inv cfg n hn j.1 j.2.le y_j).exited_card r
        have hstep_ge : duBnd P.H n r.1 ≤ duBnd P.H n j.1 + s.1 :=
          (duBnd_mono P.H n hr_spec.1).trans (Nat.le_add_right _ _)
        have hidx_lt : (duBnd P.H n j.1 + s.1) - duBnd P.H n r.1 < duRem P.H n r.1 - duSuffixLen n := by
          have h1 := duBlkLen_add_eq P.H n j.1
          have h2 := duBnd_le_sub P.H n (j.1 + 1) P.H_pos (Nat.succ_le_of_lt j.2)
          have h3 := hn.sched.2.2.2.le
          have _ := s.2
          unfold duRem; omega
        (duListCode cfg n r).1 (duExitRank (P := P) n r (st.exitedBatch r) hcard m hr_spec.2)
          ⟨(duBnd P.H n j.1 + s.1) - duBnd P.H n r.1, hidx_lt⟩
      else
        Classical.arbitrary X := by
  classical
  have hlt : duBnd P.H n j.1 + s.1 < n - duSuffixLen n := by
    have h1 := duBlkLen_add_eq P.H n j.1
    have h2 := duBnd_le_sub P.H n (j.1 + 1) P.H_pos (Nat.succ_le_of_lt j.2)
    have hs2 := s.2
    omega
  have hblk_eq : duBlockOfStep hn.sched (duBnd P.H n j.1 + s.1) hlt = j :=
    duBlockOfStep_eq_of_bounds hn.sched (duBnd P.H n j.1 + s.1) hlt j
      (Nat.le_add_right _ _) (by have := duBlkLen_add_eq P.H n j.1; have := s.2; omega)
  unfold segEncoder duEncoder
  dsimp only
  simp only [hlt, ↓reduceDIte]
  let prefFull : Fin (duBnd P.H n j.1 + s.1) → Y := fun u =>
    if hu : u.1 < duBnd P.H n j.1 then y_j ⟨u.1, hu⟩ else blkPref ⟨u.1 - duBnd P.H n j.1, by omega⟩
  have hgen : ∀ (j' : Fin P.H) (hj' : j' = j)
      (hspec : duBnd P.H n j'.1 ≤ duBnd P.H n j.1 + s.1 ∧
        duBnd P.H n j.1 + s.1 < duBnd P.H n (j'.1 + 1)),
      have hs_lt : (duBnd P.H n j.1 + s.1) - duBnd P.H n j'.1 < duBlkLen P.H n j'.1 := by
        have := duBlkLen_add_eq P.H n j'.1; omega
      let y_j' : Fin (duBnd P.H n j'.1) → Y := fun u => prefFull ⟨u.1, lt_of_lt_of_le u.2 hspec.1⟩
      let st' := duRunBnd cfg n hn j'.1 j'.2.le y_j'
      let blkPref' : Fin ((duBnd P.H n j.1 + s.1) - duBnd P.H n j'.1) → Y := fun u =>
        prefFull ⟨duBnd P.H n j'.1 + u.1, by have := u.2; omega⟩
      let sFin' : Fin (duBlkLen P.H n j'.1) := ⟨(duBnd P.H n j.1 + s.1) - duBnd P.H n j'.1, hs_lt⟩
      let permS' := duPermProtInBlk cfg n hn j' st' sFin'.1 (le_of_lt hs_lt) blkPref'
      (if m ∈ permS' then roundAlloc permS' P.U0.toSimplex m
      else if m ∈ (duReserveRule cfg n hn j' st').trackedAt sFin'.castSucc blkPref' then
        (duReserveRule cfg n hn j' st').enc.encode sFin' m blkPref'
      else if hact : ∃ r ∈ duActiveRules cfg n hn j' st', m ∈ r.trackedAt sFin'.castSucc blkPref' then
        (Classical.choose hact).enc.encode sFin' m blkPref'
      else if hex : ∃ r : Fin (P.H + 1), r.1 ≤ j'.1 ∧ m ∈ st'.exitedBatch r then
        let r := Classical.choose hex
        have hr_spec := Classical.choose_spec hex
        have hcard : (st'.exitedBatch r).card ≤ duExitMaxCard (P := P) n r :=
          (duRunBnd_inv cfg n hn j'.1 j'.2.le y_j').exited_card r
        have hidx_lt : (duBnd P.H n j.1 + s.1) - duBnd P.H n r.1 < duRem P.H n r.1 - duSuffixLen n := by
          have hstep_ge : duBnd P.H n r.1 ≤ duBnd P.H n j.1 + s.1 :=
            (duBnd_mono P.H n hr_spec.1).trans hspec.1
          have hkn := hn.sched.2.2.2.le
          unfold duRem; omega
        (duListCode cfg n r).1 (duExitRank (P := P) n r (st'.exitedBatch r) hcard m hr_spec.2)
          ⟨(duBnd P.H n j.1 + s.1) - duBnd P.H n r.1, hidx_lt⟩
      else Classical.arbitrary X) =
      (let st := duRunBnd cfg n hn j.1 j.2.le y_j
      let permS := duPermProtInBlk cfg n hn j st s.1 s.2.le blkPref
      if m ∈ permS then roundAlloc permS P.U0.toSimplex m
      else if m ∈ (duReserveRule cfg n hn j st).trackedAt s.castSucc blkPref then
        (duReserveRule cfg n hn j st).enc.encode s m blkPref
      else if hact : ∃ r ∈ duActiveRules cfg n hn j st, m ∈ r.trackedAt s.castSucc blkPref then
        (Classical.choose hact).enc.encode s m blkPref
      else if hex : ∃ r : Fin (P.H + 1), r.1 ≤ j.1 ∧ m ∈ st.exitedBatch r then
        let r := Classical.choose hex
        have hr_spec := Classical.choose_spec hex
        have hcard : (st.exitedBatch r).card ≤ duExitMaxCard (P := P) n r :=
          (duRunBnd_inv cfg n hn j.1 j.2.le y_j).exited_card r
        have hidx_lt : (duBnd P.H n j.1 + s.1) - duBnd P.H n r.1 < duRem P.H n r.1 - duSuffixLen n := by
          have h1 := duBlkLen_add_eq P.H n j.1
          have h2 := duBnd_le_sub P.H n (j.1 + 1) P.H_pos (Nat.succ_le_of_lt j.2)
          have h3 := hn.sched.2.2.2.le
          have hs2 := s.2
          have hstep_ge : duBnd P.H n r.1 ≤ duBnd P.H n j.1 + s.1 :=
            (duBnd_mono P.H n hr_spec.1).trans (Nat.le_add_right _ _)
          unfold duRem; omega
        (duListCode cfg n r).1 (duExitRank (P := P) n r (st.exitedBatch r) hcard m hr_spec.2)
          ⟨(duBnd P.H n j.1 + s.1) - duBnd P.H n r.1, hidx_lt⟩
      else Classical.arbitrary X) := by
    intro j' hj' hspec
    subst hj'
    have hy_eq : (fun u : Fin (duBnd P.H n j'.1) => prefFull ⟨u.1, lt_of_lt_of_le u.2 hspec.1⟩) = y_j := by
      funext u; dsimp only [prefFull]; simp [u.2]
    have hsub_eq : (duBnd P.H n j'.1 + s.1) - duBnd P.H n j'.1 = s.1 := Nat.add_sub_cancel_left _ _
    have hgen2 : ∀ (y_j' : Fin (duBnd P.H n j'.1) → Y) (hy' : y_j' = y_j)
        (k : ℕ) (hk : k = s.1) (hk_lt : k < duBlkLen P.H n j'.1)
        (bp : Fin k → Y) (hbp : ∀ (u : Fin k), bp u = blkPref ⟨u.1, hk ▸ u.2⟩),
        let st := duRunBnd cfg n hn j'.1 j'.2.le y_j'
        let sFin : Fin (duBlkLen P.H n j'.1) := ⟨k, hk_lt⟩
        let permS := duPermProtInBlk cfg n hn j' st k (le_of_lt hk_lt) bp
        (if m ∈ permS then roundAlloc permS P.U0.toSimplex m
        else if m ∈ (duReserveRule cfg n hn j' st).trackedAt sFin.castSucc bp then
          (duReserveRule cfg n hn j' st).enc.encode sFin m bp
        else if hact : ∃ r ∈ duActiveRules cfg n hn j' st, m ∈ r.trackedAt sFin.castSucc bp then
          (Classical.choose hact).enc.encode sFin m bp
        else if hex : ∃ r : Fin (P.H + 1), r.1 ≤ j'.1 ∧ m ∈ st.exitedBatch r then
          let r := Classical.choose hex
          have hr_spec := Classical.choose_spec hex
          have hcard : (st.exitedBatch r).card ≤ duExitMaxCard (P := P) n r :=
            (duRunBnd_inv cfg n hn j'.1 j'.2.le y_j').exited_card r
          have hidx_lt : (duBnd P.H n j'.1 + s.1) - duBnd P.H n r.1 < duRem P.H n r.1 - duSuffixLen n := by
            have hstep_ge : duBnd P.H n r.1 ≤ duBnd P.H n j'.1 + s.1 :=
              (duBnd_mono P.H n hr_spec.1).trans hspec.1
            have hkn := hn.sched.2.2.2.le
            unfold duRem; omega
          (duListCode cfg n r).1 (duExitRank (P := P) n r (st.exitedBatch r) hcard m hr_spec.2)
            ⟨(duBnd P.H n j'.1 + s.1) - duBnd P.H n r.1, hidx_lt⟩
        else Classical.arbitrary X) =
        (let st := duRunBnd cfg n hn j'.1 j'.2.le y_j
        let permS := duPermProtInBlk cfg n hn j' st s.1 s.2.le blkPref
        if m ∈ permS then roundAlloc permS P.U0.toSimplex m
        else if m ∈ (duReserveRule cfg n hn j' st).trackedAt s.castSucc blkPref then
          (duReserveRule cfg n hn j' st).enc.encode s m blkPref
        else if hact : ∃ r ∈ duActiveRules cfg n hn j' st, m ∈ r.trackedAt s.castSucc blkPref then
          (Classical.choose hact).enc.encode s m blkPref
        else if hex : ∃ r : Fin (P.H + 1), r.1 ≤ j'.1 ∧ m ∈ st.exitedBatch r then
          let r := Classical.choose hex
          have hr_spec := Classical.choose_spec hex
          have hcard : (st.exitedBatch r).card ≤ duExitMaxCard (P := P) n r :=
            (duRunBnd_inv cfg n hn j'.1 j'.2.le y_j).exited_card r
          have hidx_lt : (duBnd P.H n j'.1 + s.1) - duBnd P.H n r.1 < duRem P.H n r.1 - duSuffixLen n := by
            have h1 := duBlkLen_add_eq P.H n j'.1
            have h2 := duBnd_le_sub P.H n (j'.1 + 1) P.H_pos (Nat.succ_le_of_lt j'.2)
            have h3 := hn.sched.2.2.2.le
            have hs2 := s.2
            have hstep_ge : duBnd P.H n r.1 ≤ duBnd P.H n j'.1 + s.1 :=
              (duBnd_mono P.H n hr_spec.1).trans (Nat.le_add_right _ _)
            unfold duRem; omega
          (duListCode cfg n r).1 (duExitRank (P := P) n r (st.exitedBatch r) hcard m hr_spec.2)
            ⟨(duBnd P.H n j'.1 + s.1) - duBnd P.H n r.1, hidx_lt⟩
        else Classical.arbitrary X) := by
      intro y_j' hy' k hk hk_lt bp hbp
      subst hy'; subst hk
      have hbp_eq : bp = blkPref := funext fun u => hbp u
      subst hbp_eq
      rfl
    have hbp_pt : ∀ u : Fin ((duBnd P.H n j'.1 + s.1) - duBnd P.H n j'.1),
        prefFull ⟨duBnd P.H n j'.1 + u.1, by have := u.2; omega⟩ =
        blkPref ⟨u.1, by have := u.2; omega⟩ := by
      intro u
      dsimp only [prefFull]
      have hnot : ¬ (duBnd P.H n j'.1 + u.1 < duBnd P.H n j'.1) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hs_lt' : (duBnd P.H n j'.1 + s.1) - duBnd P.H n j'.1 < duBlkLen P.H n j'.1 := by
      have := s.2; omega
    exact hgen2 _ hy_eq _ hsub_eq hs_lt' _ hbp_pt
  exact hgen (duBlockOfStep hn.sched (duBnd P.H n j.1 + s.1) hlt) hblk_eq
    (duBlockOfStep_spec hn.sched (duBnd P.H n j.1 + s.1) hlt)

/-- Forward survival inside permanent protection: once `m ∈ duPermProtInBlk` at step `t ≤ N_j`
    along a positive-probability block output `y_blk`, `m` stays in permanent protection through `N_j`. -/
lemma duPermProtInBlk_mem_end_of_mem_step (j : Fin P.H) (y_j : Fin (duBnd P.H n j.1) → Y)
    (y_blk : Fin (duBlkLen P.H n j.1) → Y) (m : Fin (exactMsgCount n (R0 W)))
    (hpos : ∀ s : Fin (duBlkLen P.H n j.1),
      0 < W.prob ((segEncoder P.H_pos (duEncoder cfg n hn) j.1 j.2 y_j).encode s m
        (prefixLen y_blk s.castSucc)) (y_blk s))
    {t : ℕ} (ht : t ≤ duBlkLen P.H n j.1)
    (hm : m ∈ duPermProtInBlk cfg n hn j (duRunBnd cfg n hn j.1 j.2.le y_j) t ht
      (prefixLen y_blk ⟨t, Nat.lt_succ_of_le ht⟩)) :
    m ∈ duPermProtInBlk cfg n hn j (duRunBnd cfg n hn j.1 j.2.le y_j)
      (duBlkLen P.H n j.1) le_rfl y_blk := by
  let st := duRunBnd cfg n hn j.1 j.2.le y_j
  have hstep : ∀ (k : ℕ) (hk : t + k ≤ duBlkLen P.H n j.1),
      m ∈ duPermProtInBlk cfg n hn j st (t + k) hk
        (prefixLen y_blk ⟨t + k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact hm
    | succ k ih =>
      intro hk
      have hk_prev : t + k ≤ duBlkLen P.H n j.1 := Nat.le_of_succ_le hk
      have hmem_prev := ih hk_prev
      let sFin : Fin (duBlkLen P.H n j.1) := ⟨t + k, hk⟩
      have henc := segEncoder_duEncoder_eq cfg n hn j y_j sFin m (prefixLen y_blk sFin.castSucc)
      dsimp only at henc
      have hmem_prev' : m ∈ duPermProtInBlk cfg n hn j (duRunBnd cfg n hn j.1 j.2.le y_j)
          sFin.1 sFin.2.le (prefixLen y_blk sFin.castSucc) := hmem_prev
      simp only [hmem_prev', ↓reduceIte] at henc
      have hW_pos : 0 < W.prob (roundAlloc (duPermProtInBlk cfg n hn j st sFin.1 sFin.2.le
          (prefixLen y_blk sFin.castSucc)) P.U0.toSimplex m) (y_blk sFin) := by
        rw [← henc]; exact hpos sFin
      have hpref_eq : (fun u : Fin (t + k) => prefixLen y_blk ⟨t + k + 1, Nat.lt_succ_of_le hk⟩ u.castSucc) =
          prefixLen y_blk sFin.castSucc := rfl
      have hlast_eq : prefixLen y_blk ⟨t + k + 1, Nat.lt_succ_of_le hk⟩ (Fin.last (t + k)) = y_blk sFin := rfl
      change m ∈ duPermProtInBlk cfg n hn j st ((t + k) + 1) hk
        (prefixLen y_blk ⟨(t + k) + 1, Nat.lt_succ_of_le hk⟩)
      dsimp only [duPermProtInBlk]
      rw [hpref_eq, hlast_eq]
      refine Finset.mem_union_left _ ?_
      unfold u0StepNext
      exact Finset.mem_filter.mpr ⟨hmem_prev', hW_pos⟩
  have hlen : t + (duBlkLen P.H n j.1 - t) = duBlkLen P.H n j.1 := Nat.add_sub_cancel' ht
  have hfin := hstep (duBlkLen P.H n j.1 - t) (by omega)
  have hcast : ∀ (k : ℕ) (hk : k = duBlkLen P.H n j.1) (hk_le : k ≤ duBlkLen P.H n j.1),
      m ∈ duPermProtInBlk cfg n hn j st k hk_le (prefixLen y_blk ⟨k, Nat.lt_succ_of_le hk_le⟩) →
      m ∈ duPermProtInBlk cfg n hn j st (duBlkLen P.H n j.1) le_rfl y_blk := by
    intro k hk hk_le hmem
    subst hk; exact hmem
  exact hcast _ hlen (by omega) hfin

/-- Within-block encoder agreement on tracked reserve messages. -/
lemma segEncoder_duEncoder_eq_reserve (j : Fin P.H) (y_j : Fin (duBnd P.H n j.1) → Y)
    (y_blk : Fin (duBlkLen P.H n j.1) → Y) (m : Fin (exactMsgCount n (R0 W)))
    (hns : (duRunBnd cfg n hn j.1 j.2.le y_j).stopped = false)
    (hl0 : (duRunBnd cfg n hn j.1 j.2.le y_j).l_real = 0)
    (s : Fin (duBlkLen P.H n j.1))
    (hm : m ∈ (duReserveRule cfg n hn j (duRunBnd cfg n hn j.1 j.2.le y_j)).trackedAt
      s.castSucc (prefixLen y_blk s.castSucc)) :
    (segEncoder P.H_pos (duEncoder cfg n hn) j.1 j.2 y_j).encode s m (prefixLen y_blk s.castSucc) =
      (duReserveRule cfg n hn j (duRunBnd cfg n hn j.1 j.2.le y_j)).enc.encode s m
        (prefixLen y_blk s.castSucc) := by
  set st := duRunBnd cfg n hn j.1 j.2.le y_j
  have hinv := duRunBnd_inv cfg n hn j.1 j.2.le y_j
  have hrules_val := duActiveRules_valid cfg n hn j st hinv hns
  have hval_res := (hrules_val.2 hl0).2
  have hrb : (duReserveRule cfg n hn j st).base = st.reserve := by
    unfold duReserveRule
    simp only [hns, hl0, and_self, ↓reduceIte]
    exact duDSOracle_base_eq cfg n hn j cfg.hP_star_mem (hrules_val.2 hl0).1
  have hdp : Disjoint st.permProt (duReserveRule cfg n hn j st).base := hrb.symm ▸ hinv.disj_perm_res
  have hda : ∀ r' ∈ duActiveRules cfg n hn j st, r' ≠ duReserveRule cfg n hn j st →
      Disjoint r'.base (duReserveRule cfg n hn j st).base := by
    intro r' hr' _
    rw [hrb]
    unfold duActiveRules at hr'
    simp only [hns, ↓reduceDIte, List.mem_map] at hr'
    obtain ⟨par', hpar', rfl⟩ := hr'
    exact ((disjoint_finsetUnionList_right.mp hinv.disj_res_act) par'.2
      (List.mem_map_of_mem hpar')).symm.mono_left (duDSOracle_base_sub cfg n hn j _ par'.2)
  have hdisj := duPermProtInBlk_disj_tracked cfg n hn j st hinv hns y_blk
    (duReserveRule cfg n hn j st) hval_res hdp hda (fun h => (h rfl).elim) s.1 s.2.le
  have hnot_perm : m ∉ duPermProtInBlk cfg n hn j st s.1 s.2.le (prefixLen y_blk s.castSucc) :=
    Finset.disjoint_right.mp hdisj hm
  rw [segEncoder_duEncoder_eq]
  change (if m ∈ duPermProtInBlk cfg n hn j st s.1 s.2.le (prefixLen y_blk s.castSucc) then _
    else if m ∈ (duReserveRule cfg n hn j st).trackedAt s.castSucc (prefixLen y_blk s.castSucc) then
      (duReserveRule cfg n hn j st).enc.encode s m (prefixLen y_blk s.castSucc)
    else _) = _
  simp only [hnot_perm, hm, ↓reduceIte]

/-- Within-block encoder agreement on tracked active-label messages. -/
lemma segEncoder_duEncoder_eq_active (j : Fin P.H) (y_j : Fin (duBnd P.H n j.1) → Y)
    (y_blk : Fin (duBlkLen P.H n j.1) → Y) (m : Fin (exactMsgCount n (R0 W)))
    (hns : (duRunBnd cfg n hn j.1 j.2.le y_j).stopped = false)
    {par : DTLabel P (duRunBnd cfg n hn j.1 j.2.le y_j).j_stop × Finset (Fin (exactMsgCount n (R0 W)))}
    (hpar : par ∈ (duRunBnd cfg n hn j.1 j.2.le y_j).activePairs)
    (hl_p : par.1.node.jumps < P.J)
    (s : Fin (duBlkLen P.H n j.1))
    (hm : m ∈ (duDSOracle cfg n hn j
      (dtTiltedInput P sol
        (dtChooseMix (dtRun sol (duRunBnd cfg n hn j.1 j.2.le y_j).hist
          (duRunBnd cfg n hn j.1 j.2.le y_j).hvalid)
          (((duRunBnd cfg n hn j.1 j.2.le y_j).hnot_stopped hns).1.symm ▸ j.2)
          ((duRunBnd cfg n hn j.1 j.2.le y_j).hl_eq.symm ▸
            ((duRunBnd cfg n hn j.1 j.2.le y_j).hnot_stopped hns).2.1))
        par.1 (((duRunBnd cfg n hn j.1 j.2.le y_j).hnot_stopped hns).1.symm ▸ j.2) hl_p)
      par.2).trackedAt s.castSucc (prefixLen y_blk s.castSucc)) :
    (segEncoder P.H_pos (duEncoder cfg n hn) j.1 j.2 y_j).encode s m (prefixLen y_blk s.castSucc) =
      (duDSOracle cfg n hn j
        (dtTiltedInput P sol
          (dtChooseMix (dtRun sol (duRunBnd cfg n hn j.1 j.2.le y_j).hist
            (duRunBnd cfg n hn j.1 j.2.le y_j).hvalid)
            (((duRunBnd cfg n hn j.1 j.2.le y_j).hnot_stopped hns).1.symm ▸ j.2)
            ((duRunBnd cfg n hn j.1 j.2.le y_j).hl_eq.symm ▸
              ((duRunBnd cfg n hn j.1 j.2.le y_j).hnot_stopped hns).2.1))
          par.1 (((duRunBnd cfg n hn j.1 j.2.le y_j).hnot_stopped hns).1.symm ▸ j.2) hl_p)
        par.2).enc.encode s m (prefixLen y_blk s.castSucc) := by
  classical
  let st := duRunBnd cfg n hn j.1 j.2.le y_j
  have hns_st : st.stopped = false := hns
  have hinv := duRunBnd_inv cfg n hn j.1 j.2.le y_j
  have hrules_val := duActiveRules_valid cfg n hn j st hinv hns_st
  have hinfo := st.hnot_stopped hns_st
  have hj_s : st.j_stop < P.H := hinfo.1.symm ▸ j.2
  have hl_s : outcomeJumps st.hist < P.J := st.hl_eq.symm ▸ hinfo.2.1
  let γ := dtChooseMix (dtRun sol st.hist st.hvalid) hj_s hl_s
  let P_in := dtTiltedInput P sol γ par.1 hj_s hl_p
  let r := duDSOracle cfg n hn j P_in par.2
  have hval_r := (hrules_val.1 par hpar).2.2 hl_p
  have hr_base : r.base = par.2 :=
    duDSOracle_base_eq cfg n hn j
      (dtTiltedInput_mem_coreBalancedInputs P sol γ par.1 hj_s hl_p)
      (hrules_val.1 par hpar).2.1
  have hm_par : m ∈ par.2 := hr_base ▸ hval_r.tracked_sub _ _ hm
  have hpw_mem : ∀ (L : List (DTLabel P st.j_stop × Finset (Fin (exactMsgCount n (R0 W))))),
      (L.map Prod.snd).Pairwise Disjoint →
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint a.2 b.2 := by
    intro L hpw a ha b hb hab
    induction L with
    | nil => simp at ha
    | cons x rest ih =>
      simp only [List.map_cons, List.pairwise_cons] at hpw
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hpw.1 b.2 (List.mem_map_of_mem hb')
      · exact (hpw.1 a.2 (List.mem_map_of_mem ha')).symm
      · exact ih hpw.2 ha' hb'
  have hdp : Disjoint st.permProt r.base := by
    rw [hr_base]
    exact (disjoint_finsetUnionList_right.mp hinv.disj_perm_act) par.2 (List.mem_map_of_mem hpar)
  have hda : ∀ r' ∈ duActiveRules cfg n hn j st, r' ≠ r → Disjoint r'.base r.base := by
    intro r' hr' hne
    unfold duActiveRules at hr'
    simp only [hns_st, ↓reduceDIte, List.mem_map] at hr'
    obtain ⟨par', hpar', rfl⟩ := hr'
    have hpar_ne : par' ≠ par := by
      intro hEq; subst hEq
      apply hne
      simp only [hl_p, ↓reduceDIte]; rfl
    rw [hr_base]
    exact (hpw_mem st.activePairs hinv.active_pw par' hpar' par hpar hpar_ne).mono_left
      (duDSOracle_base_sub cfg n hn j _ par'.2)
  have hdr : duReserveRule cfg n hn j st ≠ r → Disjoint (duReserveRule cfg n hn j st).base r.base := by
    intro _
    rw [hr_base]
    have hres_base : (duReserveRule cfg n hn j st).base ⊆ st.reserve := by
      unfold duReserveRule
      split_ifs
      · exact duDSOracle_base_sub cfg n hn j _ _
      · exact Finset.empty_subset _
    exact ((disjoint_finsetUnionList_right.mp hinv.disj_res_act) par.2
      (List.mem_map_of_mem hpar)).mono_left hres_base
  have hnot_perm : m ∉ duPermProtInBlk cfg n hn j st s.1 s.2.le (prefixLen y_blk s.castSucc) :=
    Finset.disjoint_right.mp
      (duPermProtInBlk_disj_tracked cfg n hn j st hinv hns_st y_blk r hval_r hdp hda hdr s.1 s.2.le) hm
  have hnot_res : m ∉ (duReserveRule cfg n hn j st).trackedAt s.castSucc (prefixLen y_blk s.castSucc) := by
    by_cases hl0 : st.l_real = 0
    · intro hmr
      have hmr' : m ∈ st.reserve := by
        have hsub1 := (hrules_val.2 hl0).2.tracked_sub _ _ hmr
        have hsub2 : (duReserveRule cfg n hn j st).base ⊆ st.reserve := by
          unfold duReserveRule
          simp only [hns_st, hl0, and_self, ↓reduceIte]
          exact duDSOracle_base_sub cfg n hn j _ _
        exact hsub2 hsub1
      exact Finset.disjoint_left.mp
        ((disjoint_finsetUnionList_right.mp hinv.disj_res_act) par.2 (List.mem_map_of_mem hpar)) hmr' hm_par
    · unfold duReserveRule; simp [hl0, DSFinsetRule.empty]
  have hr_mem : r ∈ duActiveRules cfg n hn j st := by
    unfold duActiveRules
    simp only [hns_st, ↓reduceDIte, List.mem_map]
    refine ⟨par, hpar, ?_⟩
    simp only [hl_p, ↓reduceDIte]
    rfl
  have hact_ex : ∃ r' ∈ duActiveRules cfg n hn j st, m ∈ r'.trackedAt s.castSucc (prefixLen y_blk s.castSucc) :=
    ⟨r, hr_mem, hm⟩
  have hchoose_eq : Classical.choose hact_ex = r := by
    have hspec := Classical.choose_spec hact_ex
    by_contra hne
    have hdisj' := hda (Classical.choose hact_ex) hspec.1 hne
    have hbase_all : ∀ r' ∈ duActiveRules cfg n hn j st,
        r'.trackedAt s.castSucc (prefixLen y_blk s.castSucc) ⊆ r'.base := by
      intro r' hr'
      unfold duActiveRules at hr'
      simp only [hns_st, ↓reduceDIte, List.mem_map] at hr'
      obtain ⟨par', hpar', rfl⟩ := hr'
      have hl' := (hrules_val.1 par' hpar').1
      simp only [hl', ↓reduceDIte]
      exact ((hrules_val.1 par' hpar').2.2 hl').tracked_sub s.castSucc (prefixLen y_blk s.castSucc)
    exact Finset.disjoint_left.mp hdisj' (hbase_all _ hspec.1 hspec.2) (hr_base ▸ hm_par)
  rw [segEncoder_duEncoder_eq]
  change (if m ∈ duPermProtInBlk cfg n hn j st s.1 s.2.le (prefixLen y_blk s.castSucc) then _
    else if m ∈ (duReserveRule cfg n hn j st).trackedAt s.castSucc (prefixLen y_blk s.castSucc) then _
    else if hact : ∃ r' ∈ duActiveRules cfg n hn j st, m ∈ r'.trackedAt s.castSucc (prefixLen y_blk s.castSucc) then
      (Classical.choose hact).enc.encode s m (prefixLen y_blk s.castSucc)
    else _) = r.enc.encode s m (prefixLen y_blk s.castSucc)
  simp only [hnot_perm, hnot_res, ↓reduceIte, hact_ex, ↓reduceDIte, hchoose_eq]

/-- Helper to align `duListCode` codeword evaluation under equalities of boundary index, batch, and step. -/
lemma duListCode_eval_congr {r₁ r₂ : Fin (P.H + 1)} (hr : r₁ = r₂)
    {B₁ B₂ : Finset (Fin (exactMsgCount n (R0 W)))} (hB : B₁ = B₂)
    (hc₁ : B₁.card ≤ duExitMaxCard (P := P) n r₁) (hc₂ : B₂.card ≤ duExitMaxCard (P := P) n r₂)
    (m : Fin (exactMsgCount n (R0 W))) (hm₁ : m ∈ B₁) (hm₂ : m ∈ B₂)
    (u₁ : Fin (duRem P.H n r₁.1 - duSuffixLen n)) (u₂ : Fin (duRem P.H n r₂.1 - duSuffixLen n))
    (hu : u₁.1 = u₂.1) :
    (duListCode cfg n r₁).1 (duExitRank (P := P) n r₁ B₁ hc₁ m hm₁) u₁ =
      (duListCode cfg n r₂).1 (duExitRank (P := P) n r₂ B₂ hc₂ m hm₂) u₂ := by
  subst hr; subst hB
  have huEq : u₁ = u₂ := Fin.ext hu
  subst huEq
  rfl

/-- Encoder agreement on normally exited messages (`DU` §4):
    after boundary `r` (`0 < r.1`), every `m ∈ B_r` emits its frozen non-feedback list codeword
    `(duListCode cfg n r).1 (duExitRank ...)` on steps `t_r, ..., n - k_n - 1`. -/
lemma duEncoder_eq_exited (r : Fin (P.H + 1)) (_hr_pos : 0 < r.1)
    (y_pre : Fin (n - duSuffixLen n) → Y) (m : Fin (exactMsgCount n (R0 W)))
    (hm : m ∈ (duRunBnd cfg n hn r.1 (Nat.lt_succ_iff.mp r.2)
      (prefixToBnd (duPreToH (P := P) n y_pre) r.1 (Nat.lt_succ_iff.mp r.2))).exitedBatch r)
    (u : Fin (duRem P.H n r.1 - duSuffixLen n)) :
    have hstep_lt : duBnd P.H n r.1 + u.1 < n - duSuffixLen n := by
      have hu := u.2; have h1 := duBnd_le_sub P.H n r.1 P.H_pos (Nat.lt_succ_iff.mp r.2)
      have h2 := hn.sched.2.2.2.le; unfold duRem at hu; omega
    let step : Fin n := ⟨duBnd P.H n r.1 + u.1, lt_of_lt_of_le hstep_lt (Nat.sub_le n _)⟩
    let pref : Fin step.1 → Y := fun v => y_pre ⟨v.1, lt_trans v.2 hstep_lt⟩
    let B_r := (duRunBnd cfg n hn r.1 (Nat.lt_succ_iff.mp r.2)
      (prefixToBnd (duPreToH (P := P) n y_pre) r.1 (Nat.lt_succ_iff.mp r.2))).exitedBatch r
    have hcard_r : B_r.card ≤ duExitMaxCard (P := P) n r :=
      (duRunBnd_inv cfg n hn r.1 (Nat.lt_succ_iff.mp r.2) _).exited_card r
    (duEncoder cfg n hn).encode step m pref =
      (duListCode cfg n r).1 (duExitRank (P := P) n r B_r hcard_r m hm) u := by
  classical
  have hstep_lt : duBnd P.H n r.1 + u.1 < n - duSuffixLen n := by
    have hu := u.2; have h1 := duBnd_le_sub P.H n r.1 P.H_pos (Nat.lt_succ_iff.mp r.2)
    have h2 := hn.sched.2.2.2.le; unfold duRem at hu; omega
  let step : Fin n := ⟨duBnd P.H n r.1 + u.1, lt_of_lt_of_le hstep_lt (Nat.sub_le n _)⟩
  let pref : Fin step.1 → Y := fun v => y_pre ⟨v.1, lt_trans v.2 hstep_lt⟩
  let j : Fin P.H := duBlockOfStep hn.sched step.1 hstep_lt
  have hspec : duBnd P.H n j.1 ≤ step.1 ∧ step.1 < duBnd P.H n (j.1 + 1) :=
    duBlockOfStep_spec hn.sched step.1 hstep_lt
  have hr_le_j : r.1 ≤ j.1 := by
    by_contra hgt
    push Not at hgt
    have hj1_le_r : j.1 + 1 ≤ r.1 := hgt
    have hbd := duBnd_mono P.H n hj1_le_r
    have : duBnd P.H n r.1 ≤ step.1 := Nat.le_add_right _ _
    omega
  let y_j : Fin (duBnd P.H n j.1) → Y := fun v => pref ⟨v.1, lt_of_lt_of_le v.2 hspec.1⟩
  have hy_j_eq : y_j = prefixToBnd (duPreToH (P := P) n y_pre) j.1 j.2.le := rfl
  let st := duRunBnd cfg n hn j.1 j.2.le y_j
  have hinv := duRunBnd_inv cfg n hn j.1 j.2.le y_j
  have hB_eq : st.exitedBatch r = (duRunBnd cfg n hn r.1 (Nat.lt_succ_iff.mp r.2)
      (prefixToBnd (duPreToH (P := P) n y_pre) r.1 (Nat.lt_succ_iff.mp r.2))).exitedBatch r := by
    have h1 := duRunBnd_exitedBatch_eq cfg n hn j.1 j.2.le y_j r hr_le_j
    exact h1
  have hm_st : m ∈ st.exitedBatch r := hB_eq.symm ▸ hm
  -- Show `m` is NOT in `permS`, `duReserveRule.trackedAt`, or any `r' ∈ duActiveRules`
  have hs_lt : step.1 - duBnd P.H n j.1 < duBlkLen P.H n j.1 := by
    have := duBlkLen_add_eq P.H n j.1; omega
  let blkPref : Fin (step.1 - duBnd P.H n j.1) → Y := fun v =>
    pref ⟨duBnd P.H n j.1 + v.1, by have := v.2; omega⟩
  let sFin : Fin (duBlkLen P.H n j.1) := ⟨step.1 - duBnd P.H n j.1, hs_lt⟩
  let permS := duPermProtInBlk cfg n hn j st sFin.1 (le_of_lt hs_lt) blkPref
  have hdisj_all : Disjoint (st.exitedBatch r)
      (st.permProt ∪ finsetUnionList (st.activePairs.map Prod.snd) ∪ st.reserve) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hinv.disj_exit_perm r, hinv.disj_exit_act r⟩, hinv.disj_exit_res r⟩
  have hnot_perm : m ∉ permS :=
    Finset.disjoint_left.mp
      (Finset.disjoint_of_subset_right (duPermProtInBlk_subset_all cfg n hn j st hinv _ _ _) hdisj_all)
      hm_st
  have hnot_res : m ∉ (duReserveRule cfg n hn j st).trackedAt sFin.castSucc blkPref := by
    by_cases hcond : st.stopped = false ∧ st.l_real = 0
    · have hrules_val := duActiveRules_valid cfg n hn j st hinv hcond.1
      have hsub1 := (hrules_val.2 hcond.2).2.tracked_sub sFin.castSucc blkPref
      have hsub2 : (duReserveRule cfg n hn j st).base ⊆ st.reserve := by
        unfold duReserveRule
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
        exact duDSOracle_base_sub cfg n hn j _ _
      exact Finset.disjoint_left.mp (Finset.disjoint_of_subset_right (hsub1.trans hsub2) (hinv.disj_exit_res r)) hm_st
    · unfold duReserveRule; simp [hcond, DSFinsetRule.empty]
  have hnot_act : ¬ (∃ r' ∈ duActiveRules cfg n hn j st, m ∈ r'.trackedAt sFin.castSucc blkPref) := by
    rintro ⟨r', hr', hmr'⟩
    by_cases hns : st.stopped = false
    · have hrules_val := duActiveRules_valid cfg n hn j st hinv hns
      unfold duActiveRules at hr'
      simp only [hns, ↓reduceDIte, List.mem_map] at hr'
      obtain ⟨par', hpar', rfl⟩ := hr'
      have hl' := (hrules_val.1 par' hpar').1
      simp only [hl', ↓reduceDIte] at hmr'
      have hm_par' : m ∈ par'.2 :=
        duDSOracle_base_sub cfg n hn j _ par'.2 (((hrules_val.1 par' hpar').2.2 hl').tracked_sub _ _ hmr')
      exact Finset.disjoint_left.mp (hinv.disj_exit_act r) hm_st
        (mem_finsetUnionList.mpr ⟨par'.2, List.mem_map_of_mem hpar', hm_par'⟩)
    · unfold duActiveRules at hr'; simp [hns] at hr'
  have hex : ∃ r' : Fin (P.H + 1), r'.1 ≤ j.1 ∧ m ∈ st.exitedBatch r' := ⟨r, hr_le_j, hm_st⟩
  have hchoose_r : Classical.choose hex = r := by
    have hsp := Classical.choose_spec hex
    by_contra hne
    exact Finset.disjoint_left.mp (hinv.disj_exit_pw _ _ hne) hsp.2 hm_st
  dsimp only
  unfold duEncoder
  dsimp only
  simp only [hstep_lt, ↓reduceDIte]
  change (if m ∈ permS then roundAlloc permS P.U0.toSimplex m
    else if m ∈ (duReserveRule cfg n hn j st).trackedAt sFin.castSucc blkPref then
      (duReserveRule cfg n hn j st).enc.encode sFin m blkPref
    else if hact : ∃ r' ∈ duActiveRules cfg n hn j st, m ∈ r'.trackedAt sFin.castSucc blkPref then
      (Classical.choose hact).enc.encode sFin m blkPref
    else if hex' : ∃ r' : Fin (P.H + 1), r'.1 ≤ j.1 ∧ m ∈ st.exitedBatch r' then
      let r' := Classical.choose hex'
      have hr'_spec := Classical.choose_spec hex'
      have hcard' : (st.exitedBatch r').card ≤ duExitMaxCard (P := P) n r' := hinv.exited_card r'
      have hidx_lt' : step.1 - duBnd P.H n r'.1 < duRem P.H n r'.1 - duSuffixLen n := by
        have hstep_ge : duBnd P.H n r'.1 ≤ step.1 := (duBnd_mono P.H n hr'_spec.1).trans hspec.1
        have hkn := hn.sched.2.2.2.le
        have hlt_s : step.1 < n - duSuffixLen n := hstep_lt
        unfold duRem; omega
      (duListCode cfg n r').1 (duExitRank (P := P) n r' (st.exitedBatch r') hcard' m hr'_spec.2)
        ⟨step.1 - duBnd P.H n r'.1, hidx_lt'⟩
    else Classical.arbitrary X) = _
  simp only [hnot_perm, hnot_res, ↓reduceIte, hnot_act, ↓reduceDIte, hex]
  exact duListCode_eval_congr cfg n hchoose_r (by rw [hchoose_r, hB_eq]) _ _ m _ hm _ u
    (by dsimp only [step]; rw [hchoose_r]; omega)

/-- **Zero-error suffix guarantee (`DU` §5)**:
    whenever `m ∈ duCandSet cfg n hn y_pre` and `0 < pathProb W (duEncoder cfg n hn) m y`,
    `duDecoder cfg n hn y = m`. -/
lemma duDecoder_eq_of_mem_candSet (m : Fin (exactMsgCount n (R0 W))) (y : Fin n → Y)
    (hm : m ∈ duCandSet cfg n hn (fun u : Fin (n - duSuffixLen n) => y ⟨u.1, lt_of_lt_of_le u.2 (Nat.sub_le n _)⟩))
    (hpos : 0 < pathProb W (duEncoder cfg n hn) m y) :
    duDecoder cfg n hn y = m := by
  classical
  let y_pre : Fin (n - duSuffixLen n) → Y := fun u => y ⟨u.1, lt_of_lt_of_le u.2 (Nat.sub_le n _)⟩
  let y_suf : Fin (duSuffixLen n) → Y := fun u => y ⟨(n - duSuffixLen n) + u.1, by
    have := u.2; have := hn.sched.2.2.2; omega⟩
  let cand := duCandSet cfg n hn y_pre
  let eqCand : cand ≃ Fin cand.card := Fintype.equivFinOfCardEq (Fintype.card_coe cand)
  let idx : Fin (zeroErrMaxMsg W (duSuffixLen n)) :=
    Fin.castLE (duCandSet_card_le cfg n hn y_pre) (eqCand ⟨m, hm⟩)
  -- On every suffix step `s`, `duEncoder` emits `(duSuffixCode n).enc.encode s idx (prefixOf y_suf s)`
  have hsuf_pos : 0 < pathProb W (duSuffixCode (W := W) n).enc idx y_suf := by
    apply Finset.prod_pos
    intro s _
    let step : Fin n := ⟨(n - duSuffixLen n) + s.1, by have := s.2; have := hn.sched.2.2.2; omega⟩
    have hstep_pos : 0 < W.prob ((duEncoder cfg n hn).encode step m (prefixOf y step)) (y step) := by
      have hp' : 0 < prefixProb W (duEncoder cfg n hn) m n le_rfl y := by
        rwa [prefixProb_n_eq_pathProb]
      exact prefixProb_pos_step n le_rfl (duEncoder cfg n hn) m y hp' step
    have hnot_lt : ¬ (step.1 < n - duSuffixLen n) := by dsimp only [step]; omega
    have henc_eq : (duEncoder cfg n hn).encode step m (prefixOf y step) =
        (duSuffixCode (W := W) n).enc.encode s idx (prefixOf y_suf s) := by
      unfold duEncoder
      dsimp only
      simp only [hnot_lt, ↓reduceDIte]
      have hypre_eq : (fun u : Fin (n - duSuffixLen n) => prefixOf y step ⟨u.1, by have := u.2; omega⟩) = y_pre := rfl
      have hsuf_step : (⟨step.1 - (n - duSuffixLen n), by have := step.2; have := hn.sched.2.2.2; omega⟩ :
          Fin (duSuffixLen n)) = s := Fin.ext (by dsimp only [step]; omega)
      have hgen : ∀ (s' : Fin (duSuffixLen n)) (hs' : s' = s) (sp : Fin s'.1 → Y)
          (hsp : ∀ u : Fin s'.1, sp u = prefixOf y_suf s ⟨u.1, hs' ▸ u.2⟩),
          (duSuffixCode (W := W) n).enc.encode s' idx sp =
            (duSuffixCode (W := W) n).enc.encode s idx (prefixOf y_suf s) := by
        intro s' hs' sp hsp
        subst hs'
        have hsp_eq : sp = prefixOf y_suf s' := funext hsp
        subst hsp_eq; rfl
      have hm' : m ∈ duCandSet cfg n hn y_pre := hm
      change (if hm1 : m ∈ duCandSet cfg n hn y_pre then
        (duSuffixCode (W := W) n).enc.encode
          ⟨step.1 - (n - duSuffixLen n), by have := step.2; have := hn.sched.2.2.2; omega⟩
          (Fin.castLE (duCandSet_card_le cfg n hn y_pre) (eqCand ⟨m, hm1⟩))
          (fun u => prefixOf y step ⟨(n - duSuffixLen n) + u.1, by
            have := u.2; dsimp only [step] at *; omega⟩)
        else Classical.arbitrary X) = _
      simp only [hm', ↓reduceDIte]
      exact hgen _ hsuf_step _ (fun u => by rfl)
    rw [← henc_eq]
    exact hstep_pos
  -- Since `maxErr W (duSuffixCode n) = 0`, `(duSuffixCode n).dec y_suf = idx`!
  have hdec_idx : (duSuffixCode (W := W) n).dec y_suf = idx := by
    have hce0 : condErr W (duSuffixCode (W := W) n) idx ≤ 0 := by
      have h1 := condErr_le_maxErr W (duSuffixCode (W := W) n) idx
      rwa [duSuffixCode_maxErr] at h1
    by_contra hne
    have hle_sum : pathProb W (duSuffixCode (W := W) n).enc idx y_suf ≤
        condErr W (duSuffixCode (W := W) n) idx := by
      unfold condErr
      have hterm := Finset.single_le_sum (f := fun z =>
          if (duSuffixCode (W := W) n).dec z = idx then 0
          else pathProb W (duSuffixCode (W := W) n).enc idx z)
        (fun z _ => by
          split_ifs
          · exact le_rfl
          · exact pathProb_nonneg _ _ _ _)
        (Finset.mem_univ y_suf)
      simpa only [hne, ↓reduceIte] using hterm
    linarith
  unfold duDecoder
  dsimp only
  change (if hidx : ((duSuffixCode (W := W) n).dec y_suf).1 < cand.card then
    (eqCand.symm ⟨((duSuffixCode (W := W) n).dec y_suf).1, hidx⟩).1
    else ⟨0, exactMsgCount_pos n (R0 W)⟩) = m
  rw [hdec_idx]
  have hlt_cand : idx.1 < cand.card := (eqCand ⟨m, hm⟩).2
  simp only [hlt_cand, ↓reduceDIte]
  have hfin_eq : (⟨idx.1, hlt_cand⟩ : Fin cand.card) = eqCand ⟨m, hm⟩ := Fin.ext rfl
  rw [hfin_eq, Equiv.symm_apply_apply]

/-! #### 7.2 Trajectory Cost Invariant `DUTrajInv` (`DU` §3) -/

/-- Trajectory invariant along a positive-probability output prefix `y : Fin (duBnd P.H n j) → Y`
    for fixed message `m` (`DU` §§2, 3, 6). -/
structure DUTrajInv (j : ℕ) (hj : j ≤ P.H) (m : Fin (exactMsgCount n (R0 W)))
    (y : Fin (duBnd P.H n j) → Y) : Prop where
  covered :
    let st := duRunBnd cfg n hn j hj y
    m ∈ st.permProt ∨ m ∈ st.reserve ∨ (∃ p ∈ st.activePairs, m ∈ p.2) ∨
      (∃ r : Fin (P.H + 1), 0 < r.1 ∧ r.1 ≤ j ∧ m ∈ st.exitedBatch r)
  active_cost :
    let st := duRunBnd cfg n hn j hj y
    ∀ p ∈ st.activePairs, m ∈ p.2 →
      p.1.g - (st.l_real : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) -
        ((duBnd P.H n j : ℝ) / (n : ℝ)) * ((e : ℝ) / 2 + (P.θ : ℝ) * W.L) -
        (j : ℝ) * (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ) ≤
      blockCondDivSum W hn.sched hj (duEncoder cfg n hn) m y / (n : ℝ)
  reserve_cost :
    let st := duRunBnd cfg n hn j hj y
    m ∈ st.reserve →
      (duBnd P.H n j : ℝ) * (B_star W - (e : ℝ) / 2) ≤
        blockCondDivSum W hn.sched hj (duEncoder cfg n hn) m y
  exited_cost :
    let st := duRunBnd cfg n hn j hj y
    ∀ r : Fin (P.H + 1), 0 < r.1 → ∀ (hr : r.1 ≤ j), m ∈ st.exitedBatch r →
      (n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) - (duRem P.H n r.1 : ℝ) * ((P.B_minus : ℝ) - (e : ℝ)) -
        ((duSuffixLen n : ℝ) + 1) * |(P.B_minus : ℝ) - (e : ℝ)| ≤
      blockCondDivSum W hn.sched (Nat.lt_succ_iff.mp r.2) (duEncoder cfg n hn) m
        (prefixToBnd y r.1 hr)

/-- Base case `j = 0` of `DUTrajInv`. -/
lemma duTrajInv_zero (m : Fin (exactMsgCount n (R0 W))) (y : Fin (duBnd P.H n 0) → Y) :
    DUTrajInv cfg n hn 0 (Nat.zero_le P.H) m y := by
  refine {
    covered := by
      dsimp [duRunBnd, duInitBndData]
      by_cases h1 : m.1 < duInitReserveCount (P := P) n
      · right; left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, h1⟩
      · by_cases h2 : m.1 < duInitReserveCount (P := P) n + duInitRootCount (P := P) n
        · right; right; left
          refine ⟨_, List.mem_singleton.mpr rfl,
            Finset.mem_filter.mpr ⟨Finset.mem_univ m, by omega, h2⟩⟩
        · left
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, by omega⟩
    active_cost := fun p hp _ => by
      dsimp [duRunBnd, duInitBndData] at hp ⊢
      have hpeq : p = (⟨DQNode.root P, rfl, 0, 1, 0⟩,
          Finset.univ.filter fun m : Fin (exactMsgCount n (R0 W)) =>
            duInitReserveCount (P := P) n ≤ m.1 ∧
            m.1 < duInitReserveCount (P := P) n + duInitRootCount (P := P) n) :=
        List.mem_singleton.mp hp
      subst hpeq
      dsimp only
      rw [duBnd_zero]
      unfold blockCondDivSum
      simp
    reserve_cost := fun _ => by
      rw [duBnd_zero]
      unfold blockCondDivSum
      simp
    exited_cost := fun r hr0 hr => by omega }

/-- Helper: backwards monotonicity of `DSFinsetRule.Valid.trackedAt` from `Fin.last N` to every step `s`. -/
lemma DSFinsetRule.Valid.tracked_last_mem_step {q N M : ℕ} {P_in : Simplex X} {η τ χ : ℝ}
    {fr : DSFinsetRule X Y N M} (hv : fr.Valid W q N P_in η τ χ)
    {y : Fin N → Y} {m : Fin M} (hm : m ∈ fr.trackedAt (Fin.last N) y) :
    ∀ s : Fin N, m ∈ fr.trackedAt s.castSucc (prefixLen y s.castSucc) := by
  have hall : ∀ (k : ℕ) (hk : k ≤ N),
      m ∈ fr.trackedAt ⟨N - k, by omega⟩ (prefixLen y ⟨N - k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hlast : (⟨N - 0, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp)
      rw [hlast]
      exact hm
    | succ k ih =>
      intro hk
      have hk_prev := ih (Nat.le_of_succ_le hk)
      have hsub := hv.tracked_succ_subset ⟨N - (k + 1), by omega⟩
        (prefixLen y (⟨N - (k + 1), by omega⟩ : Fin N).castSucc) (y ⟨N - (k + 1), by omega⟩)
      rw [← prefixLen_succ_eq_snoc y ⟨N - (k + 1), by omega⟩] at hsub
      have hsucc_eq : (⟨N - (k + 1), by omega⟩ : Fin N).succ = ⟨N - k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hsucc_eq] at hsub
      exact hsub hk_prev
  intro s
  have h1 := hall (N - s.1) (by omega)
  have heq : (⟨N - (N - s.1), by omega⟩ : Fin (N + 1)) = s.castSucc :=
    Fin.ext (by dsimp; omega)
  rwa [heq] at h1

/-- Inductive step `j → j + 1` of `DUTrajInv` (`DU` §§2, 3, 6). -/
lemma duTrajInv_step (j : Fin P.H) (m : Fin (exactMsgCount n (R0 W)))
    (y : Fin (duBnd P.H n (j.1 + 1)) → Y)
    (hpos : 0 < prefixProb W (duEncoder cfg n hn) m (duBnd P.H n (j.1 + 1))
      (duBnd_le_n P.H n (j.1 + 1) P.H_pos (Nat.succ_le_of_lt j.2)) y)
    (ih : DUTrajInv cfg n hn j.1 j.2.le m (prefixToBnd y j.1 (Nat.le_succ j.1))) :
    DUTrajInv cfg n hn (j.1 + 1) (Nat.succ_le_of_lt j.2) m y := by
  classical
  set y_j : Fin (duBnd P.H n j.1) → Y := prefixToBnd y j.1 (Nat.le_succ j.1)
  set y_blk : Fin (duBlkLen P.H n j.1) → Y := blockSlice y (Fin.last j.1)
  set st := duRunBnd cfg n hn j.1 j.2.le y_j
  have hinv := duRunBnd_inv cfg n hn j.1 j.2.le y_j
  have hn_pos : 0 < n := lt_trans hn.sched.2.1 hn.sched.2.2.2
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hH_pos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hstep_pos : ∀ s : Fin (duBlkLen P.H n j.1),
      0 < W.prob ((segEncoder P.H_pos (duEncoder cfg n hn) j.1 j.2 y_j).encode s m
        (prefixLen y_blk s.castSucc)) (y_blk s) := by
    intro s
    have hlt_bnd : duBnd P.H n j.1 + s.1 < duBnd P.H n (j.1 + 1) := by
      have := duBlkLen_add_eq P.H n j.1; have := s.2; omega
    have hp := prefixProb_pos_step n (duBnd_le_n P.H n (j.1 + 1) P.H_pos (Nat.succ_le_of_lt j.2))
      (duEncoder cfg n hn) m y hpos ⟨duBnd P.H n j.1 + s.1, hlt_bnd⟩
    change 0 < W.prob (blockInputs P.H_pos (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1) s)
      (blockSlice y (Fin.last j.1) s)
    rw [blockInputs_eq_enc P.H_pos (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1) s]
    exact hp
  have hdiv_succ := blockCondDivSum_succ cfg n hn j (duEncoder cfg n hn) m y
  have hdiv_split :
      blockCondDivSum W hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y / (n : ℝ) =
      blockCondDivSum W hn.sched j.2.le (duEncoder cfg n hn) m y_j / (n : ℝ) +
      ((duBlkLen P.H n j.1 : ℝ) *
        jointCondDiv W (blockEmpJointType hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1))) /
        (n : ℝ) := by
    rw [hdiv_succ, add_div]
  have hdiv_blk_nn : 0 ≤ (duBlkLen P.H n j.1 : ℝ) *
      jointCondDiv W (blockEmpJointType hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1)) := by
    have hmem_poly : (blockEmpJointType hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1)).val ∈
        jointSuppPolytope W :=
      encJointType_mem_jointSuppPolytope W (duBlkLen_pos (j := j.1) hn.sched)
        (segEncoder P.H_pos (duEncoder cfg n hn) j.1 j.2 y_j) m y_blk (Finset.prod_pos fun s _ => hstep_pos s)
    exact mul_nonneg (Nat.cast_nonneg _) (jointCondDiv_nonneg W hmem_poly)
  by_cases hns : st.stopped = false
  · -- Active transition (`st.stopped = false`)
    have hinfo := st.hnot_stopped hns
    have hj_s : st.j_stop < P.H := hinfo.1.symm ▸ j.2
    have hl_s : outcomeJumps st.hist < P.J := st.hl_eq.symm ▸ hinfo.2.1
    set dtSt := dtRun sol st.hist st.hvalid
    set γ := dtChooseMix dtSt hj_s hl_s
    set out := duOutcomeOfBlk cfg n hn j y_blk
    set lNext := st.l_real + if out.isJump then 1 else 0
    have hlNext_le_J : lNext ≤ P.J := by
      have := hinfo.2.1; dsimp only [lNext]; split_ifs <;> omega
    have hrules_val := duActiveRules_valid cfg n hn j st hinv hns
    let capFn : DTLabel P (st.j_stop + 1) → ℕ := fun ch =>
      Nat.floor (duScale P (j.1 + 1) lNext * ch.weight * (kappa W) ^ (duRem P.H n (j.1 + 1)))
    let parentPack : (DTLabel P st.j_stop × Finset (Fin (exactMsgCount n (R0 W)))) →
        List (DTLabel P (st.j_stop + 1) × Finset (Fin (exactMsgCount n (R0 W)))) ×
        Finset (Fin (exactMsgCount n (R0 W))) := fun p =>
      if hl_p : p.1.node.jumps < P.J then
        let P_in := dtTiltedInput P sol γ p.1 hj_s hl_p
        let rule := duDSOracle cfg n hn j P_in p.2
        let surv := rule.trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk
        packList surv ((dtBlockChildren sol γ out p.1 hj_s hl_p).map fun ch => (ch, capFn ch))
      else ([], p.2)
    let perParent := st.activePairs.map parentPack
    let allPreExit := perParent.flatMap Prod.fst
    let allLeftovers := finsetUnionList (perParent.map Prod.snd)
    let isEx : DTLabel P (st.j_stop + 1) → Bool := fun ch => P.isExited b ch.node.depth ch.cost
    let staying := allPreExit.filter fun p => !isEx p.1
    let exiting := allPreExit.filter fun p => isEx p.1
    let isBadExit : DTLabel P (st.j_stop + 1) → Bool := fun ch => decide ((e : ℝ) < ch.planCost - ch.g)
    let badExitMsgs := finsetUnionList ((exiting.filter fun p => isBadExit p.1).map Prod.snd)
    let normExitMsgs := finsetUnionList ((exiting.filter fun p => !isBadExit p.1).map Prod.snd)
    let resSurv := (duReserveRule cfg n hn j st).trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk
    let resHandover := if st.l_real = 0 ∧ out.isJump then resSurv else ∅
    let resNext := if st.l_real = 0 ∧ !out.isJump then resSurv else ∅
    let stopNow : Bool := decide (lNext = P.J ∨ j.1 + 1 = P.H)
    let termDump := if stopNow then finsetUnionList (staying.map Prod.snd) else ∅
    let permEnd := duPermProtInBlk cfg n hn j st (duBlkLen P.H n j.1) le_rfl y_blk
    -- Core cost step bound for EVERY `p' ∈ allPreExit` containing `m`!
    have hallPre_cost : ∀ p' ∈ allPreExit, m ∈ p'.2 →
        p'.1.g - (lNext : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) -
          ((duBnd P.H n (j.1 + 1) : ℝ) / (n : ℝ)) * ((e : ℝ) / 2 + (P.θ : ℝ) * W.L) -
          ((j.1 + 1 : ℕ) : ℝ) * (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ) ≤
        blockCondDivSum W hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y / (n : ℝ) := by
      intro p' hp' hmp'
      dsimp only [allPreExit, perParent] at hp'
      rw [List.mem_flatMap] at hp'
      obtain ⟨pp, hpp, hp'pp⟩ := hp'
      rw [List.mem_map] at hpp
      obtain ⟨par, hpar, rfl⟩ := hpp
      have hl_par := (hrules_val.1 par hpar).1
      have hval_par := (hrules_val.1 par hpar).2.2 hl_par
      set P_in := dtTiltedInput P sol γ par.1 hj_s hl_par
      set rule := duDSOracle cfg n hn j P_in par.2
      dsimp only [parentPack] at hp'pp
      simp only [hl_par, ↓reduceDIte] at hp'pp
      have hm_surv : m ∈ rule.trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk := by
        rw [← packList_union (rule.trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk)
          ((dtBlockChildren sol γ out par.1 hj_s hl_par).map fun ch => (ch, capFn ch))]
        exact Finset.mem_union_left _ (mem_finsetUnionList.mpr ⟨p'.2, List.mem_map_of_mem hp'pp, hmp'⟩)
      have hp'_child : p'.1 ∈ dtBlockChildren sol γ out par.1 hj_s hl_par := by
        have hmem_fst : p'.1 ∈ (packList (rule.trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk)
            ((dtBlockChildren sol γ out par.1 hj_s hl_par).map fun ch => (ch, capFn ch))).1.map Prod.fst :=
          List.mem_map_of_mem hp'pp
        rw [packList_fst, List.map_map] at hmem_fst
        simpa [Function.comp_def] using hmem_fst
      have hrule_base : rule.base = par.2 :=
        duDSOracle_base_eq cfg n hn j
          (dtTiltedInput_mem_coreBalancedInputs P sol γ par.1 hj_s hl_par)
          (hrules_val.1 par hpar).2.1
      have hm_par : m ∈ par.2 := hrule_base ▸ hval_par.tracked_sub _ _ hm_surv
      have hih_par : par.1.g - (st.l_real : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) -
          ((duBnd P.H n j.1 : ℝ) / (n : ℝ)) * ((e : ℝ) / 2 + (P.θ : ℝ) * W.L) -
          (j.1 : ℝ) * (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ) ≤
          blockCondDivSum W hn.sched j.2.le (duEncoder cfg n hn) m y_j / (n : ℝ) :=
        ih.active_cost par hpar hm_par
      -- Split on ordinary vs jump block outcome
      rcases duOutcomeOfBlk_spec cfg n hn j y_blk with ⟨hout, hord⟩ | ⟨t_first, ht_Z, hout, _⟩
      · -- Ordinary block
        have hout' : out = DTBlockOutcome.ord
            (projOptOutput W (empOutputDist (duBlkLen_pos (j := j.1) hn.sched) y_blk))
            (projOptOutput_mem W _) := hout
        have hl_eq : lNext = st.l_real := by dsimp only [lNext]; rw [hout']; rfl
        set Q_j := projOptOutput W (empOutputDist (duBlkLen_pos (j := j.1) hn.sched) y_blk)
        have hp'_ord : p'.1 ∈ ordChildrenOf sol γ Q_j par.1 hj_s hl_par := by
          rw [hout'] at hp'_child; exact hp'_child
        have hg_eq : p'.1.g = par.1.g + (P.h : ℝ) * divCost W (dtMixInput sol γ par.1 hj_s hl_par) Q_j :=
          ordChildrenOf_g_eq sol γ Q_j par.1 hj_s hl_par hp'_ord
        -- Show `blockInputs` equals `rule.enc` inputs on this block!
        have hinp_eq : blockInputs P.H_pos (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1) =
            fun s => rule.enc.encode s m (prefixLen y_blk s.castSucc) := by
          funext s
          exact segEncoder_duEncoder_eq_active cfg n hn j y_j y_blk m hns hpar hl_par s
            (hval_par.tracked_last_mem_step hm_surv s)
        have hjt_eq : blockEmpJointType hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1) =
            encJointType (duBlkLen_pos (j := j.1) hn.sched) rule.enc m y_blk := by
          unfold blockEmpJointType encJointType
          rw [hinp_eq]; rfl
        have hord_div : divCost W P_in Q_j - DUConfig.χ_DS e ≤
            jointCondDiv W (blockEmpJointType hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1)) := by
          have h := hval_par.ord_div y_blk (duBlkLen_pos (j := j.1) hn.sched) hord m hm_surv
          rwa [← hjt_eq] at h
        set d_mix := divCost W (dtMixInput sol γ par.1 hj_s hl_par) Q_j
        have htilt : d_mix - (P.θ : ℝ) * W.L ≤ divCost W P_in Q_j :=
          divCost_dtTiltedInput_ge P sol γ par.1 hj_s hl_par (projOptOutput_mem W _)
        have hd_nn : 0 ≤ d_mix := divCost_nonneg W _ (projOptOutput_mem W _)
        have hd_le_C : d_mix ≤ (P.C_int : ℝ) := by
          have h1 : d_mix ≤ W.L := divCost_le_L W _ (projOptOutput_mem W _)
          have h2 : W.L < (P.C_int : ℝ) := by
            have := P.hC_int; have := R0_nonneg W
            linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X), Nat.cast_nonneg (α := ℝ) (Fintype.card Y)]
          linarith
        have hstep_div : d_mix - ((e : ℝ) / 2 + (P.θ : ℝ) * W.L) ≤
            jointCondDiv W (blockEmpJointType hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1)) := by
          unfold DUConfig.χ_DS at hord_div; linarith
        have hmul_N : ((duBlkLen P.H n j.1 : ℝ) / (n : ℝ)) * (d_mix - ((e : ℝ) / 2 + (P.θ : ℝ) * W.L)) ≤
            ((duBlkLen P.H n j.1 : ℝ) *
              jointCondDiv W (blockEmpJointType hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1))) /
              (n : ℝ) := by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left hstep_div (div_nonneg (Nat.cast_nonneg _) hnR_pos.le)
        -- Compare `(P.h : ℝ) * d_mix` with `(duBlkLen / n) * d_mix` using `duBlkLen_real_ge`!
        have hlen_gap : (P.h : ℝ) - (duBlkLen P.H n j.1 : ℝ) / (n : ℝ) ≤
            ((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ)) := by
          have hge := duBlkLen_real_ge (j := j.1) hn.sched
          have hdiv_ge := div_le_div_of_nonneg_right hge hnR_pos.le
          have hh_eq : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
          rw [hh_eq]
          have hEq : 1 / (P.H : ℝ) - (((n : ℝ) - (duSuffixLen n : ℝ)) / (P.H : ℝ) - 1) / (n : ℝ) =
              ((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ)) := by
            field_simp [hH_pos.ne', hnR_pos.ne']; ring
          linarith
        have hgap_mul : ((P.h : ℝ) - (duBlkLen P.H n j.1 : ℝ) / (n : ℝ)) * d_mix ≤
            (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ) := by
          have h1 : ((P.h : ℝ) - (duBlkLen P.H n j.1 : ℝ) / (n : ℝ)) * d_mix ≤
              (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * d_mix :=
            mul_le_mul_of_nonneg_right hlen_gap hd_nn
          have h2 : (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * d_mix ≤
              (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ) :=
            mul_le_mul_of_nonneg_left hd_le_C (by positivity)
          linarith
        have hbnd_add : ((duBnd P.H n (j.1 + 1) : ℝ) / (n : ℝ)) =
            (duBnd P.H n j.1 : ℝ) / (n : ℝ) + (duBlkLen P.H n j.1 : ℝ) / (n : ℝ) := by
          have h1 : (duBnd P.H n (j.1 + 1) : ℝ) = (duBnd P.H n j.1 : ℝ) + (duBlkLen P.H n j.1 : ℝ) := by
            exact_mod_cast (duBlkLen_add_eq P.H n j.1).symm
          rw [h1, add_div]
        rw [hdiv_split, hg_eq, hl_eq, hbnd_add]
        push_cast
        have hring_ord :
            par.1.g + (P.h : ℝ) * d_mix - (st.l_real : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) -
              ((duBnd P.H n j.1 : ℝ) / (n : ℝ) + (duBlkLen P.H n j.1 : ℝ) / (n : ℝ)) * ((e : ℝ) / 2 + (P.θ : ℝ) * W.L) -
              ((j.1 : ℝ) + 1) * (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ) =
            (par.1.g - (st.l_real : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) -
              ((duBnd P.H n j.1 : ℝ) / (n : ℝ)) * ((e : ℝ) / 2 + (P.θ : ℝ) * W.L) -
              (j.1 : ℝ) * (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ)) +
            ((duBlkLen P.H n j.1 : ℝ) / (n : ℝ)) * (d_mix - ((e : ℝ) / 2 + (P.θ : ℝ) * W.L)) +
            (((P.h : ℝ) - (duBlkLen P.H n j.1 : ℝ) / (n : ℝ)) * d_mix -
              (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ)) := by ring
        linarith
      · -- Jump block: `p'.1.g = par.1.g + h * C_int` and `lNext = st.l_real + 1`, so `g - l * h * C` is invariant!
        have hout' : out = DTBlockOutcome.jump ⟨y_blk t_first, ht_Z⟩ := hout
        have hl_eq : lNext = st.l_real + 1 := by dsimp only [lNext]; rw [hout']; rfl
        have hp'_jmp : p'.1 ∈ jumpChildrenOf sol γ ⟨y_blk t_first, ht_Z⟩ par.1 hj_s hl_par := by
          rw [hout'] at hp'_child; exact hp'_child
        have hg_eq : p'.1.g = par.1.g + (P.h : ℝ) * (P.C_int : ℝ) :=
          jumpChildrenOf_g_eq sol γ ⟨y_blk t_first, ht_Z⟩ par.1 hj_s hl_par hp'_jmp
        have hbnd_mono : (duBnd P.H n j.1 : ℝ) / (n : ℝ) ≤ (duBnd P.H n (j.1 + 1) : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (duBnd_mono P.H n (Nat.le_succ j.1))) hnR_pos.le
        have heθ_nn : 0 ≤ (e : ℝ) / 2 + (P.θ : ℝ) * W.L := by
          have : (0 : ℝ) ≤ (e : ℝ) := Rat.cast_nonneg.mpr P.he_pos.le
          have : (0 : ℝ) ≤ (P.θ : ℝ) := Rat.cast_nonneg.mpr P.θ_pos.le
          have := W.L_nonneg
          positivity
        have hmul_eθ := mul_le_mul_of_nonneg_right hbnd_mono heθ_nn
        have htail_nn : 0 ≤ (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ) := by
          positivity
        have hdiv_blk_div_nn : 0 ≤ ((duBlkLen P.H n j.1 : ℝ) *
            jointCondDiv W (blockEmpJointType hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1))) /
            (n : ℝ) := div_nonneg hdiv_blk_nn hnR_pos.le
        rw [hdiv_split, hg_eq, hl_eq]
        push_cast
        have hring1 : par.1.g + (P.h : ℝ) * (P.C_int : ℝ) - ((st.l_real : ℝ) + 1) * (P.h : ℝ) * (P.C_int : ℝ) =
            par.1.g - (st.l_real : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) := by ring
        have hring2 : ((j.1 : ℝ) + 1) * (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ) =
            (j.1 : ℝ) * (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ) +
            (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) * (P.C_int : ℝ) := by ring
        linarith
    -- Assemble all 4 fields of `DUTrajInv (j + 1)`
    have hnext_eq : duRunBnd cfg n hn (j.1 + 1) (Nat.succ_le_of_lt j.2) y =
        duNextBnd cfg n hn j st y_blk := rfl
    refine {
      covered := by
        rw [hnext_eq]
        unfold duNextBnd
        rw [dite_eq_left_of_eq_true (eq_true hns)]
        dsimp only
        change m ∈ permEnd ∪ allLeftovers ∪ badExitMsgs ∪ resHandover ∪ termDump ∨
          m ∈ resNext ∨ (∃ p ∈ (if stopNow then [] else staying), m ∈ p.2) ∨
          (∃ r : Fin (P.H + 1), 0 < r.1 ∧ r.1 ≤ j.1 + 1 ∧
            m ∈ (if r.1 = j.1 + 1 then normExitMsgs else st.exitedBatch r))
        have hmem_perm_of_ho : ∀ (t : Fin (duBlkLen P.H n j.1 + 1)),
            m ∈ duBlockHandovers cfg n hn j st t (prefixLen y_blk t) → m ∈ permEnd := by
          intro t hm_ho
          have hm_t : m ∈ duPermProtInBlk cfg n hn j st t.1 (Nat.lt_succ_iff.mp t.2) (prefixLen y_blk t) := by
            rcases t with ⟨t_val, ht_lt⟩
            cases t_val with
            | zero =>
              dsimp only [duPermProtInBlk]
              refine Finset.mem_union_right _ ?_
              have hho_eq : duBlockHandovers cfg n hn j st ⟨0, ht_lt⟩ (prefixLen y_blk ⟨0, ht_lt⟩) =
                  duBlockHandovers cfg n hn j st 0 Fin.elim0 := by
                have h0 : (⟨0, ht_lt⟩ : Fin (duBlkLen P.H n j.1 + 1)) = 0 := Fin.ext (by simp)
                have hfn : ∀ (t1 t2 : Fin (duBlkLen P.H n j.1 + 1)) (h : t1 = t2) (f1 : Fin t1.1 → Y) (f2 : Fin t2.1 → Y),
                    (∀ i, f1 i = f2 ⟨i.1, h ▸ i.2⟩) →
                    duBlockHandovers cfg n hn j st t1 f1 = duBlockHandovers cfg n hn j st t2 f2 := by
                  rintro t1 _ rfl f1 f2 hf
                  congr 1; exact funext fun i => hf i
                exact hfn _ _ h0 _ Fin.elim0 (fun i => Fin.elim0 i)
              rwa [← hho_eq]
            | succ t' =>
              dsimp only [duPermProtInBlk]
              exact Finset.mem_union_right _ hm_ho
          exact duPermProtInBlk_mem_end_of_mem_step cfg n hn j y_j y_blk m hstep_pos (Nat.lt_succ_iff.mp t.2) hm_t
        rcases ih.covered with hperm | hres | ⟨par, hpar, hm_par⟩ | ⟨r, hr0, hrj, hmr⟩
        · -- `m ∈ st.permProt` → stays in `permEnd`!
          left
          have hm0 : m ∈ duPermProtInBlk cfg n hn j st 0 (Nat.zero_le _) (prefixLen y_blk 0) :=
            Finset.mem_union_left _ hperm
          have hmend := duPermProtInBlk_mem_end_of_mem_step cfg n hn j y_j y_blk m hstep_pos
            (Nat.zero_le _) hm0
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hmend)))
        · -- `m ∈ st.reserve` → either handed over into `permEnd` or survives into `resSurv`!
          have hl0 : st.l_real = 0 := by
            by_contra hne
            have h0 := hinv.reserve_empty_pos (Nat.pos_of_ne_zero hne)
            rw [h0] at hres; exact Finset.notMem_empty m hres
          have hval_res := (hrules_val.2 hl0).2
          have hrb : (duReserveRule cfg n hn j st).base = st.reserve := by
            unfold duReserveRule
            simp only [hns, hl0, and_self, ↓reduceIte]
            exact duDSOracle_base_eq cfg n hn j cfg.hP_star_mem (hrules_val.2 hl0).1
          have hcompat : ∀ s : Fin (duBlkLen P.H n j.1),
              m ∈ (duReserveRule cfg n hn j st).trackedAt s.castSucc (prefixLen y_blk s.castSucc) →
              0 < W.prob ((duReserveRule cfg n hn j st).enc.encode s m (prefixLen y_blk s.castSucc)) (y_blk s) := by
            intro s hms
            rw [← segEncoder_duEncoder_eq_reserve cfg n hn j y_j y_blk m hns hl0 s hms]
            exact hstep_pos s
          rcases DSFinsetRule.mem_tracked_all_or_handover hval_res y_blk m (hrb.symm ▸ hres) hcompat with
            ⟨t, hmt⟩ | hall
          · left
            have hmend := hmem_perm_of_ho t (Finset.mem_union_right _ hmt)
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ hmend)))
          · have hm_resSurv : m ∈ resSurv := hall (Fin.last _)
            cases hJ : out.isJump
            · right; left
              dsimp only [resNext]
              simp only [hl0, hJ, Bool.not_false, and_self, ↓reduceIte]
              exact hm_resSurv
            · left
              have hm_ho : m ∈ resHandover := by
                dsimp only [resHandover]
                simp only [hl0, hJ, and_self, ↓reduceIte]
                exact hm_resSurv
              exact Finset.mem_union_left _ (Finset.mem_union_right _ hm_ho)
        · -- `m ∈ par.2` for some `par ∈ st.activePairs`!
          have hl_par := (hrules_val.1 par hpar).1
          have hval_par := (hrules_val.1 par hpar).2.2 hl_par
          set P_in := dtTiltedInput P sol γ par.1 hj_s hl_par
          set rule := duDSOracle cfg n hn j P_in par.2
          have hrule_base : rule.base = par.2 :=
            duDSOracle_base_eq cfg n hn j
              (dtTiltedInput_mem_coreBalancedInputs P sol γ par.1 hj_s hl_par)
              (hrules_val.1 par hpar).2.1
          have hcompat : ∀ s : Fin (duBlkLen P.H n j.1),
              m ∈ rule.trackedAt s.castSucc (prefixLen y_blk s.castSucc) →
              0 < W.prob (rule.enc.encode s m (prefixLen y_blk s.castSucc)) (y_blk s) := by
            intro s hms
            rw [← segEncoder_duEncoder_eq_active cfg n hn j y_j y_blk m hns hpar hl_par s hms]
            exact hstep_pos s
          rcases DSFinsetRule.mem_tracked_all_or_handover hval_par y_blk m (hrule_base.symm ▸ hm_par) hcompat with
            ⟨t, hmt⟩ | hall
          · left
            have hrule_mem : rule ∈ duActiveRules cfg n hn j st := by
              unfold duActiveRules
              simp only [hns, ↓reduceDIte, List.mem_map]
              refine ⟨par, hpar, ?_⟩
              simp only [hl_par, ↓reduceDIte]
              rfl
            have hmend := hmem_perm_of_ho t
              (Finset.mem_union_left _ (mem_finsetUnionList.mpr ⟨_, List.mem_map_of_mem hrule_mem, hmt⟩))
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ hmend)))
          · have hm_surv : m ∈ rule.trackedAt (Fin.last (duBlkLen P.H n j.1)) y_blk := hall (Fin.last _)
            have hm_pack : m ∈ finsetUnionList ((parentPack par).1.map Prod.snd) ∪ (parentPack par).2 := by
              dsimp only [parentPack]
              simp only [hl_par, ↓reduceDIte]
              rwa [packList_union]
            rcases Finset.mem_union.mp hm_pack with hpacked | hrem
            · obtain ⟨S, hS, hmS⟩ := mem_finsetUnionList.mp hpacked
              rw [List.mem_map] at hS
              obtain ⟨p', hp', rfl⟩ := hS
              have hp'_all : p' ∈ allPreExit :=
                List.mem_flatMap.mpr ⟨parentPack par, List.mem_map_of_mem hpar, hp'⟩
              cases hEx : isEx p'.1
              · have hp'_stay : p' ∈ staying := List.mem_filter.mpr ⟨hp'_all, by simp [hEx]⟩
                by_cases hsn : stopNow = true
                · left
                  have hm_td : m ∈ termDump := by
                    dsimp only [termDump]; simp only [hsn, ↓reduceIte]
                    exact mem_finsetUnionList.mpr ⟨p'.2, List.mem_map_of_mem hp'_stay, hmS⟩
                  exact Finset.mem_union_right _ hm_td
                · right; right; left
                  have hsnF : stopNow = false := Bool.eq_false_iff.mpr hsn
                  simp only [hsnF, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨p', hp'_stay, hmS⟩
              · have hp'_ex : p' ∈ exiting := List.mem_filter.mpr ⟨hp'_all, hEx⟩
                cases hBad : isBadExit p'.1
                · right; right; right
                  refine ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, Nat.succ_pos _, le_rfl, ?_⟩
                  simp only [↓reduceIte]
                  exact mem_finsetUnionList.mpr ⟨p'.2,
                    List.mem_map_of_mem (List.mem_filter.mpr ⟨hp'_ex, by simp [hBad]⟩), hmS⟩
                · left
                  have hm_bad : m ∈ badExitMsgs :=
                    mem_finsetUnionList.mpr ⟨p'.2,
                      List.mem_map_of_mem (List.mem_filter.mpr ⟨hp'_ex, hBad⟩), hmS⟩
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm_bad))
            · left
              have hm_left : m ∈ allLeftovers :=
                mem_finsetUnionList.mpr ⟨(parentPack par).2,
                  List.mem_map_of_mem (List.mem_map_of_mem hpar), hrem⟩
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ hm_left)))
        · -- Already exited at `r ≤ j`: remains in `exitedBatch r`!
          right; right; right
          have hne : r.1 ≠ j.1 + 1 := by omega
          refine ⟨r, hr0, hrj.trans (Nat.le_succ j.1), ?_⟩
          simp only [hne, ↓reduceIte]
          exact hmr
      active_cost := by
        rw [hnext_eq]
        unfold duNextBnd
        rw [dite_eq_left_of_eq_true (eq_true hns)]
        dsimp only
        intro p' hp' hmp'
        change p' ∈ (if stopNow then [] else staying) at hp'
        by_cases hsn : stopNow = true
        · simp [hsn] at hp'
        · have hsnF : stopNow = false := Bool.eq_false_iff.mpr hsn
          simp only [hsnF, Bool.false_eq_true, ↓reduceIte] at hp'
          exact hallPre_cost p' (List.mem_filter.mp hp').1 hmp'
      reserve_cost := fun hm_res => by
        rw [hnext_eq] at hm_res
        unfold duNextBnd at hm_res
        simp only [hns, ↓reduceDIte] at hm_res
        change m ∈ resNext at hm_res
        dsimp only [resNext] at hm_res
        split_ifs at hm_res with hcond
        · obtain ⟨hl0, hnotJ⟩ := hcond
          have hJ_false : out.isJump = false := by simpa using hnotJ
          rcases duOutcomeOfBlk_spec cfg n hn j y_blk with ⟨hout, hord⟩ | ⟨_, _, hout, _⟩
          · have hval_res := (hrules_val.2 hl0).2
            have hrb : (duReserveRule cfg n hn j st).base = st.reserve := by
              unfold duReserveRule
              simp only [hns, hl0, and_self, ↓reduceIte]
              exact duDSOracle_base_eq cfg n hn j cfg.hP_star_mem (hrules_val.2 hl0).1
            have hm_res0 : m ∈ st.reserve := hrb ▸ hval_res.tracked_sub _ _ hm_res
            have hih_res := ih.reserve_cost hm_res0
            have hinp_eq : blockInputs P.H_pos (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1) =
                fun s => (duReserveRule cfg n hn j st).enc.encode s m (prefixLen y_blk s.castSucc) := by
              funext s
              exact segEncoder_duEncoder_eq_reserve cfg n hn j y_j y_blk m hns hl0 s
                (hval_res.tracked_last_mem_step hm_res s)
            have hjt_eq : blockEmpJointType hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1) =
                encJointType (duBlkLen_pos (j := j.1) hn.sched) (duReserveRule cfg n hn j st).enc m y_blk := by
              unfold blockEmpJointType encJointType
              rw [hinp_eq]; rfl
            have hord_div := hval_res.ord_div y_blk (duBlkLen_pos (j := j.1) hn.sched) hord m hm_res
            rw [← hjt_eq] at hord_div
            have hBstar := cfg.hP_star_ge
              (projOptOutput W (empOutputDist (duBlkLen_pos (j := j.1) hn.sched) y_blk))
              (projOptOutput_mem W _)
            have hstep_res : B_star W - (e : ℝ) / 2 ≤
                jointCondDiv W (blockEmpJointType hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y (Fin.last j.1)) := by
              unfold DUConfig.χ_DS at hord_div; linarith
            have hmul_N := mul_le_mul_of_nonneg_left hstep_res (Nat.cast_nonneg (α := ℝ) (duBlkLen P.H n j.1))
            have hbnd_add : (duBnd P.H n (j.1 + 1) : ℝ) = (duBnd P.H n j.1 : ℝ) + (duBlkLen P.H n j.1 : ℝ) := by
              exact_mod_cast (duBlkLen_add_eq P.H n j.1).symm
            dsimp only [y_j] at hih_res
            rw [hdiv_succ, hbnd_add, add_mul]
            linarith
          · have hout' : out = DTBlockOutcome.jump ⟨_, _⟩ := hout
            rw [hout'] at hJ_false; simp [DTBlockOutcome.isJump] at hJ_false
        · exact (Finset.notMem_empty m hm_res).elim
      exited_cost := fun r hr0 hr hmr => by
        rw [hnext_eq] at hmr
        unfold duNextBnd at hmr
        simp only [hns, ↓reduceDIte] at hmr
        change m ∈ (if r.1 = j.1 + 1 then normExitMsgs else st.exitedBatch r) at hmr
        split_ifs at hmr with hrEq
        · -- Newly exited at boundary `r.1 = j.1 + 1`! Apply `RateChecks.Endpoint.suffix_margin`!
          have hr_fin : r = ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := Fin.ext hrEq
          subst hr_fin
          obtain ⟨S, hS, hmS⟩ := mem_finsetUnionList.mp hmr
          rw [List.mem_map] at hS
          obtain ⟨p', hp', rfl⟩ := hS
          have ⟨hp'_ex, hp'_good⟩ := List.mem_filter.mp hp'
          have ⟨hp'_all, hp'_isEx⟩ := List.mem_filter.mp hp'_ex
          have hcost := hallPre_cost p' hp'_all hmS
          -- Bound the 3 error terms by `2 * e`!
          have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
          have hE1 : (lNext : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) ≤ (e : ℝ) := by
            have h1 : (P.C_int : ℝ) * (((P.J + 1 : ℕ) : ℝ)) * (1 / (P.H : ℝ)) ≤ (e : ℝ) := by
              have hq := Rat.cast_le (K := ℝ).mpr P.hDQ2_a
              simpa using hq
            have hleJ : (lNext : ℝ) ≤ ((P.J + 1 : ℕ) : ℝ) := by exact_mod_cast hlNext_le_J.trans (Nat.le_succ P.J)
            have hh_eq : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
            have hC_nn : (0 : ℝ) ≤ (P.C_int : ℝ) := Nat.cast_nonneg _
            have hh_nn : (0 : ℝ) ≤ 1 / (P.H : ℝ) := by positivity
            rw [hh_eq]
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleJ hC_nn) hh_nn
            linarith
          have hE2 : ((duBnd P.H n (j.1 + 1) : ℝ) / (n : ℝ)) * ((e : ℝ) / 2 + (P.θ : ℝ) * W.L) ≤
              (e : ℝ) / 2 + (e : ℝ) / 10 := by
            have hbnd_le1 : (duBnd P.H n (j.1 + 1) : ℝ) / (n : ℝ) ≤ 1 :=
              (div_le_one hnR_pos).mpr (Nat.cast_le.mpr (duBnd_le_n P.H n (j.1 + 1) P.H_pos (Nat.succ_le_of_lt j.2)))
            have hθL : (P.θ : ℝ) * W.L ≤ (e : ℝ) / 10 := by
              have hC_pos : (0 : ℝ) < (P.C_int : ℝ) := Nat.cast_pos.mpr P.C_int_pos
              have hWL_le : W.L ≤ (P.C_int : ℝ) := by
                have := P.hC_int; have := R0_nonneg W
                linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X), Nat.cast_nonneg (α := ℝ) (Fintype.card Y)]
              have hθ_eq : (P.θ : ℝ) = (e : ℝ) / (10 * (P.C_int : ℝ)) := by simp [DQParams.θ]
              rw [hθ_eq]
              have h1 := mul_le_mul_of_nonneg_left hWL_le (div_nonneg he_pos.le (by positivity : (0 : ℝ) ≤ 10 * (P.C_int : ℝ)))
              have h2 : (e : ℝ) / (10 * (P.C_int : ℝ)) * (P.C_int : ℝ) = (e : ℝ) / 10 := by
                field_simp [hC_pos.ne']
              linarith
            have hnn : 0 ≤ (e : ℝ) / 2 + (P.θ : ℝ) * W.L := by
              have : (0 : ℝ) ≤ (P.θ : ℝ) := Rat.cast_nonneg.mpr P.θ_pos.le
              have := W.L_nonneg
              positivity
            have h1 := mul_le_mul_of_nonneg_right hbnd_le1 hnn
            linarith
          have hE3 : ((j.1 + 1 : ℕ) : ℝ) * (((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))) *
              (P.C_int : ℝ) ≤ (e : ℝ) / 4 := by
            have hj_leH : ((j.1 + 1 : ℕ) : ℝ) ≤ (P.H : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt j.2)
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hj_leH (by positivity : 0 ≤ ((duSuffixLen n : ℝ) + (P.H : ℝ)) / ((P.H : ℝ) * (n : ℝ))))
              (Nat.cast_nonneg (α := ℝ) P.C_int)
            exact h1.trans hn.hlen_margin
          have hgx : p'.1.g - 2 * (e : ℝ) ≤
              blockCondDivSum W hn.sched (Nat.succ_le_of_lt j.2) (duEncoder cfg n hn) m y / (n : ℝ) := by
            linarith
          have hag : p'.1.planCost - p'.1.g ≤ (e : ℝ) := by
            dsimp only [isBadExit] at hp'_good
            have hfalse : decide ((e : ℝ) < p'.1.planCost - p'.1.g) = false := by simpa using hp'_good
            exact not_lt.mp (decide_eq_false_iff_not.mp hfalse)
          have hdepth : p'.1.node.depth = j.1 + 1 := p'.1.hdepth.trans (congrArg Nat.succ hinfo.1)
          have hhb : (b : ℝ) ≤ p'.1.planCost + (1 - ((j.1 + 1 : ℕ) : ℝ) * (P.h : ℝ)) * (P.B_minus : ℝ) := by
            dsimp only [isEx] at hp'_isEx
            unfold DQParams.isExited at hp'_isEx
            have hq := decide_eq_true_eq.mp hp'_isEx
            have hR := Rat.cast_le (K := ℝ).mpr hq
            simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast] at hR
            have hcast_d : (p'.1.node.depth : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hdepth
            rw [hcast_d] at hR
            exact hR
          have hr_le1 : 1 - ((j.1 + 1 : ℕ) : ℝ) * (P.h : ℝ) ≤ 1 := by
            have : (0 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) * (P.h : ℝ) :=
              mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr P.h_pos.le)
            linarith
          have hsuf := RateChecks.Endpoint.suffix_margin he_pos.le hgx hag hr_le1 hhb
          have hmul_n := mul_le_mul_of_nonneg_left hsuf hnR_pos.le
          rw [mul_add, mul_div_cancel₀ _ hnR_pos.ne'] at hmul_n
          -- Replace `n * (1 - (j + 1) * h)` by `duRem P.H n (j + 1)` using `abs_duRem_sub_ideal`!
          have habs := abs_duRem_sub_ideal hn.sched (Nat.succ_le_of_lt j.2)
          have hh_eq : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
          have hdiff_le : |(1 - ((j.1 + 1 : ℕ) : ℝ) * (P.h : ℝ)) * (n : ℝ) - (duRem P.H n (j.1 + 1) : ℝ)| ≤
              (duSuffixLen n : ℝ) + 1 := by
            rw [abs_sub_comm, hh_eq]; exact habs
          have hrem_err : (n : ℝ) * ((1 - ((j.1 + 1 : ℕ) : ℝ) * (P.h : ℝ)) * ((P.B_minus : ℝ) - (e : ℝ))) ≤
              (duRem P.H n (j.1 + 1) : ℝ) * ((P.B_minus : ℝ) - (e : ℝ)) +
              ((duSuffixLen n : ℝ) + 1) * |(P.B_minus : ℝ) - (e : ℝ)| := by
            have hdiff_prod : (n : ℝ) * ((1 - ((j.1 + 1 : ℕ) : ℝ) * (P.h : ℝ)) * ((P.B_minus : ℝ) - (e : ℝ))) -
                (duRem P.H n (j.1 + 1) : ℝ) * ((P.B_minus : ℝ) - (e : ℝ)) =
                ((1 - ((j.1 + 1 : ℕ) : ℝ) * (P.h : ℝ)) * (n : ℝ) - (duRem P.H n (j.1 + 1) : ℝ)) *
                  ((P.B_minus : ℝ) - (e : ℝ)) := by ring
            have habs_p : |((1 - ((j.1 + 1 : ℕ) : ℝ) * (P.h : ℝ)) * (n : ℝ) - (duRem P.H n (j.1 + 1) : ℝ)) *
                ((P.B_minus : ℝ) - (e : ℝ))| ≤ ((duSuffixLen n : ℝ) + 1) * |(P.B_minus : ℝ) - (e : ℝ)| := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)
            linarith [(le_abs_self _).trans habs_p]
          have hpre_self : prefixToBnd y (j.1 + 1) le_rfl = y := rfl
          rw [hpre_self]
          linarith
        · -- Previously exited at `r.1 ≤ j.1`: directly from IH!
          have hrj : r.1 ≤ j.1 := by omega
          exact ih.exited_cost r hr0 hrj hmr }
  · -- Already stopped (`st.stopped = true`)
    have hstT : st.stopped = true := Bool.eq_true_of_not_eq_false hns
    have hnext_eq : duRunBnd cfg n hn (j.1 + 1) (Nat.succ_le_of_lt j.2) y =
        duNextBnd cfg n hn j st y_blk := rfl
    refine {
      covered := by
        rw [hnext_eq]
        unfold duNextBnd
        simp only [hstT, Bool.true_eq_false, ↓reduceDIte]
        rcases ih.covered with hperm | hres | ⟨par, hpar, _⟩ | ⟨r, hr0, hrj, hmr⟩
        · left
          have hm0 : m ∈ duPermProtInBlk cfg n hn j st 0 (Nat.zero_le _) (prefixLen y_blk 0) :=
            Finset.mem_union_left _ hperm
          exact duPermProtInBlk_mem_end_of_mem_step cfg n hn j y_j y_blk m hstep_pos (Nat.zero_le _) hm0
        · exfalso
          have hlJ : st.l_real = P.J := by
            by_contra hne
            have hH := (hinv.stopped_j_stop hstT (lt_of_le_of_ne hinv.l_real_le_J hne)).2
            have := j.2; omega
          have h0 := hinv.reserve_empty_pos (by rw [hlJ]; exact P.hJ_pos)
          rw [h0] at hres; exact Finset.notMem_empty m hres
        · rw [hinv.active_stopped hstT] at hpar; simp at hpar
        · right; right; right
          exact ⟨r, hr0, hrj.trans (Nat.le_succ j.1), hmr⟩
      active_cost := by
        rw [hnext_eq]
        unfold duNextBnd
        rw [dite_eq_right_of_eq_false (eq_false hns)]
        dsimp only
        intro p hp _
        simp at hp
      reserve_cost := fun hm_res => by
        rw [hnext_eq] at hm_res; unfold duNextBnd at hm_res; simp [hstT] at hm_res
      exited_cost := fun r hr0 hr hmr => by
        rw [hnext_eq] at hmr; unfold duNextBnd at hmr; simp only [hstT, Bool.true_eq_false, ↓reduceDIte] at hmr
        have hrj : r.1 ≤ j.1 := by
          by_contra hgt
          push Not at hgt
          have h0 := hinv.exited_future r hgt
          rw [h0] at hmr; exact Finset.notMem_empty m hmr
        exact ih.exited_cost r hr0 hrj hmr }

/-- Trajectory cost invariant holds at every boundary `j ≤ P.H` for every positive-probability prefix `y`. -/
lemma duTrajInv_run :
    ∀ (j : ℕ) (hj : j ≤ P.H) (m : Fin (exactMsgCount n (R0 W)))
      (y : Fin (duBnd P.H n j) → Y),
      0 < prefixProb W (duEncoder cfg n hn) m (duBnd P.H n j) (duBnd_le_n P.H n j P.H_pos hj) y →
      DUTrajInv cfg n hn j hj m y
  | 0, _, m, y, _ => duTrajInv_zero cfg n hn m y
  | j + 1, hj, m, y, hpos =>
      duTrajInv_step cfg n hn ⟨j, hj⟩ m y hpos
        (duTrajInv_run j (Nat.le_of_succ_le hj) m (prefixToBnd y j (Nat.le_succ j))
          (prefixProb_pos_of_le n (duBnd_mono P.H n (Nat.le_succ j))
            (duBnd_le_n P.H n (j + 1) P.H_pos hj) (duEncoder cfg n hn) m y hpos))

/-! #### 7.3 Per-Message Error Bound `duCode_condErr_le` (`DU` §6) -/

/-- Tail-overhead constant `C_tail ≥ 0` absorbing `k_n` suffix and rounding terms. -/
noncomputable def duTailConst : ℝ :=
  max |B_star W - (e : ℝ) / 2| (max 0 (gallagerG W cfg.rho) + |(P.B_minus : ℝ) - (e : ℝ)|)

lemma duTailConst_nonneg : 0 ≤ duTailConst cfg :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- List-code prefactor `C_list = 2 (2 (C_1 + 1))^ρ > 0`. -/
noncomputable def duListPrefactor : ℝ :=
  2 * (2 * ((DUConfig.C_1 P : ℝ) + 1)) ^ cfg.rho

lemma duListPrefactor_pos : 0 < duListPrefactor cfg := by
  unfold duListPrefactor
  have h1 : (0 : ℝ) < 2 * ((DUConfig.C_1 P : ℝ) + 1) := by positivity
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos h1 _)

/-- **Per-message maximal-error bound (`DU` §6)**:
    for every `m : Fin (exactMsgCount n (R0 W))`,
    `condErr W (duCode cfg n hn) m ≤ (1 + H * C_list) * (n + 1)^{H |X| |Y|} * exp(-n (b - 4 e) + (k_n + 1) C_tail)`. -/
theorem duCode_condErr_le (m : Fin (exactMsgCount n (R0 W))) :
    condErr W (duCode cfg n hn) m ≤
      (1 + (P.H : ℝ) * duListPrefactor cfg) *
        ((n : ℝ) + 1) ^ (P.H * Fintype.card X * Fintype.card Y) *
        Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) := by
  classical
  have hkn_le : duSuffixLen n ≤ n := hn.sched.2.2.2.le
  have hsub_le : n - duSuffixLen n ≤ n := Nat.sub_le n _
  have hBndH : duBnd P.H n P.H = n - duSuffixLen n := duBnd_H P.H_pos
  -- Step 1: Split `y : Fin n → Y` into `(y_pre, y_suf)` and drop `m ∈ duCandSet` via `duDecoder_eq_of_mem_candSet`
  have hstep1 : condErr W (duCode cfg n hn) m ≤
      ∑ y_pre : Fin (n - duSuffixLen n) → Y,
        if m ∈ duCandSet cfg n hn y_pre then 0
        else prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre := by
    unfold condErr duCode
    dsimp only
    rw [← Equiv.sum_comp (splitPrefixEquiv hsub_le).symm, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun y_pre _ => ?_
    by_cases hmc : m ∈ duCandSet cfg n hn y_pre
    · simp only [hmc, ↓reduceIte]
      have hzero : ∀ y_suf : Fin (n - (n - duSuffixLen n)) → Y,
          (if duDecoder cfg n hn ((splitPrefixEquiv hsub_le).symm (y_pre, y_suf)) = m then 0
          else pathProb W (duEncoder cfg n hn) m ((splitPrefixEquiv hsub_le).symm (y_pre, y_suf))) = 0 := by
        intro y_suf
        split_ifs with hdec
        · rfl
        · rcases eq_or_lt_of_le (pathProb_nonneg W (duEncoder cfg n hn) m _) with h0 | hpos
          · exact h0.symm
          · exfalso
            have hypre_eq : (fun u : Fin (n - duSuffixLen n) =>
                (splitPrefixEquiv hsub_le).symm (y_pre, y_suf) ⟨u.1, lt_of_lt_of_le u.2 (Nat.sub_le n _)⟩) = y_pre := by
              funext u; dsimp only [splitPrefixEquiv]; simp [u.2]
            exact hdec (duDecoder_eq_of_mem_candSet cfg n hn m _ (hypre_eq.symm ▸ hmc) hpos)
      simp [hzero]
    · simp only [hmc, ↓reduceIte]
      calc (∑ y_suf : Fin (n - (n - duSuffixLen n)) → Y,
              if duDecoder cfg n hn ((splitPrefixEquiv hsub_le).symm (y_pre, y_suf)) = m then 0
              else pathProb W (duEncoder cfg n hn) m ((splitPrefixEquiv hsub_le).symm (y_pre, y_suf)))
          ≤ ∑ y_suf : Fin (n - (n - duSuffixLen n)) → Y,
              pathProb W (duEncoder cfg n hn) m ((splitPrefixEquiv hsub_le).symm (y_pre, y_suf)) := by
            refine Finset.sum_le_sum fun y_suf _ => ?_
            split_ifs
            · exact pathProb_nonneg W (duEncoder cfg n hn) m _
            · exact le_rfl
        _ = prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre :=
            sum_pathProb_splitPrefix n hsub_le (duEncoder cfg n hn) m y_pre
  -- Step 2: Decompose `m ∉ duCandSet y_pre` into Reserve miss + union over `r ∈ {1, ..., H}` of Exit list-miss!
  let posR : Finset (Fin (P.H + 1)) := Finset.univ.filter fun r : Fin (P.H + 1) => 0 < r.1
  have hstep2 :
      (∑ y_pre : Fin (n - duSuffixLen n) → Y,
        if m ∈ duCandSet cfg n hn y_pre then 0
        else prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre) ≤
      (∑ y_H : Fin (duBnd P.H n P.H) → Y,
        if m ∈ (duRunBnd cfg n hn P.H le_rfl y_H).reserve then
          prefixProb W (duEncoder cfg n hn) m (duBnd P.H n P.H) (duBnd_le_n P.H n P.H P.H_pos le_rfl) y_H
        else 0) +
      ∑ r ∈ posR,
        ∑ y_pre : Fin (n - duSuffixLen n) → Y,
          if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).exitedBatch r ∧
             m ∉ duDecodedListAt cfg n hn y_pre r then
            prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre
          else 0 := by
    -- Equate the reserve sum over `Fin (duBnd P.H n P.H) → Y` with the sum over `Fin (n - duSuffixLen n) → Y`
    let ePre : (Fin (n - duSuffixLen n) → Y) ≃ (Fin (duBnd P.H n P.H) → Y) :=
      { toFun := duPreToH (P := P) n
        invFun := fun y_H u => y_H ⟨u.1, by rw [hBndH]; exact u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hres_sum_eq :
        (∑ y_H : Fin (duBnd P.H n P.H) → Y,
          if m ∈ (duRunBnd cfg n hn P.H le_rfl y_H).reserve then
            prefixProb W (duEncoder cfg n hn) m (duBnd P.H n P.H) (duBnd_le_n P.H n P.H P.H_pos le_rfl) y_H
          else 0) =
        ∑ y_pre : Fin (n - duSuffixLen n) → Y,
          if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).reserve then
            prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre
          else 0 := by
      rw [← Equiv.sum_comp ePre]
      refine Finset.sum_congr rfl fun y_pre _ => ?_
      have hprob_eq : prefixProb W (duEncoder cfg n hn) m (duBnd P.H n P.H)
          (duBnd_le_n P.H n P.H P.H_pos le_rfl) (duPreToH (P := P) n y_pre) =
          prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre := by
        unfold prefixProb duPreToH
        let eFin : Fin (duBnd P.H n P.H) ≃ Fin (n - duSuffixLen n) :=
          Fin.castOrderIso hBndH |>.toEquiv
        rw [← Equiv.prod_comp eFin.symm]
        refine Finset.prod_congr rfl fun s _ => ?_
        rfl
      change (if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).reserve then
          prefixProb W (duEncoder cfg n hn) m (duBnd P.H n P.H)
            (duBnd_le_n P.H n P.H P.H_pos le_rfl) (duPreToH (P := P) n y_pre)
        else 0) = _
      rw [hprob_eq]
    rw [hres_sum_eq, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y_pre _ => ?_
    by_cases hmc : m ∈ duCandSet cfg n hn y_pre
    · simp only [hmc, ↓reduceIte]
      refine add_nonneg (by split_ifs; exact prefixProb_nonneg _ _ _ _ _ _; exact le_rfl) ?_
      exact Finset.sum_nonneg fun _ _ => by split_ifs; exact prefixProb_nonneg _ _ _ _ _ _; exact le_rfl
    · simp only [hmc, ↓reduceIte]
      rcases eq_or_lt_of_le (prefixProb_nonneg W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre) with
        h0 | hpos
      · calc prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre
            = 0 := h0.symm
          _ ≤ _ := add_nonneg (by split_ifs; exact prefixProb_nonneg _ _ _ _ _ _; exact le_rfl)
              (Finset.sum_nonneg fun _ _ => by split_ifs; exact prefixProb_nonneg _ _ _ _ _ _; exact le_rfl)
      · have hposH : 0 < prefixProb W (duEncoder cfg n hn) m (duBnd P.H n P.H)
            (duBnd_le_n P.H n P.H P.H_pos le_rfl) (duPreToH (P := P) n y_pre) := by
          have hprob_eq : prefixProb W (duEncoder cfg n hn) m (duBnd P.H n P.H)
              (duBnd_le_n P.H n P.H P.H_pos le_rfl) (duPreToH (P := P) n y_pre) =
              prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre := by
            unfold prefixProb duPreToH
            let eFin : Fin (duBnd P.H n P.H) ≃ Fin (n - duSuffixLen n) :=
              Fin.castOrderIso hBndH |>.toEquiv
            rw [← Equiv.prod_comp eFin.symm]
            exact Finset.prod_congr rfl fun _ _ => rfl
          rwa [hprob_eq]
        have htraj := duTrajInv_run cfg n hn P.H le_rfl m (duPreToH (P := P) n y_pre) hposH
        have hinvH := duRunBnd_inv cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)
        have hnot_perm : m ∉ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).permProt :=
          fun hp => hmc (Finset.mem_union_left _ hp)
        rcases htraj.covered with hperm | hres | ⟨p, hp, _⟩ | ⟨r, hr0, _, hmr⟩
        · exact absurd hperm hnot_perm
        · simp only [hres, ↓reduceIte]
          have hnn : 0 ≤ ∑ r ∈ posR,
              if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).exitedBatch r ∧
                 m ∉ duDecodedListAt cfg n hn y_pre r then
                prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre
              else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs; exact prefixProb_nonneg _ _ _ _ _ _; exact le_rfl
          linarith
        · rw [hinvH.active_stopped (hinvH.stopped_at_H rfl)] at hp; simp at hp
        · have hr_posR : r ∈ posR := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩
          have hnot_dec : m ∉ duDecodedListAt cfg n hn y_pre r :=
            fun hd => hmc (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr_posR, hd⟩))
          have hle_sum : prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre ≤
              ∑ r' ∈ posR,
                if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).exitedBatch r' ∧
                   m ∉ duDecodedListAt cfg n hn y_pre r' then
                  prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre
                else 0 := by
            have hterm := Finset.single_le_sum (f := fun r' =>
                if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).exitedBatch r' ∧
                   m ∉ duDecodedListAt cfg n hn y_pre r' then
                  prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre
                else 0)
              (fun _ _ => by split_ifs; exact prefixProb_nonneg _ _ _ _ _ _; exact le_rfl)
              hr_posR
            simpa only [hmr, hnot_dec, not_false_eq_true, and_self, ↓reduceIte] using hterm
          have hnn1 : 0 ≤ if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).reserve then
              prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre else 0 := by
            split_ifs
            · exact prefixProb_nonneg _ _ _ _ _ _
            · exact le_rfl
          linarith
  -- Step 3: Bound the Reserve term via `sum_prefixProb_le_typeCount_mul_exp`!
  have hres_bd :
      (∑ y_H : Fin (duBnd P.H n P.H) → Y,
        if m ∈ (duRunBnd cfg n hn P.H le_rfl y_H).reserve then
          prefixProb W (duEncoder cfg n hn) m (duBnd P.H n P.H) (duBnd_le_n P.H n P.H P.H_pos le_rfl) y_H
        else 0) ≤
      ((n : ℝ) + 1) ^ (P.H * Fintype.card X * Fintype.card Y) *
        Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) := by
    let L_res : ℝ := (n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) - ((duSuffixLen n : ℝ) + 1) * duTailConst cfg
    have hL_res : ∀ y_H : Fin (duBnd P.H n P.H) → Y,
        m ∈ (duRunBnd cfg n hn P.H le_rfl y_H).reserve →
        0 < prefixProb W (duEncoder cfg n hn) m (duBnd P.H n P.H) (duBnd_le_n P.H n P.H P.H_pos le_rfl) y_H →
        L_res ≤ blockCondDivSum W hn.sched le_rfl (duEncoder cfg n hn) m y_H := by
      intro y_H hm_res hposH
      have hrc := (duTrajInv_run cfg n hn P.H le_rfl m y_H hposH).reserve_cost hm_res
      have hν_le : (P.ν : ℝ) ≤ (e : ℝ) / 10 := by exact_mod_cast P.hν_le
      have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
      have hb_le : (b : ℝ) - 4 * (e : ℝ) ≤ B_star W - (e : ℝ) / 2 := by
        linarith [cfg.hb_le_Bstar]
      have hmul_n := mul_le_mul_of_nonneg_left hb_le (Nat.cast_nonneg (α := ℝ) n)
      have hbndR : (duBnd P.H n P.H : ℝ) = (n : ℝ) - (duSuffixLen n : ℝ) := by
        rw [hBndH, Nat.cast_sub hkn_le]
      have htail1 : (duSuffixLen n : ℝ) * (B_star W - (e : ℝ) / 2) ≤
          ((duSuffixLen n : ℝ) + 1) * duTailConst cfg := by
        have h1 : (duSuffixLen n : ℝ) * (B_star W - (e : ℝ) / 2) ≤
            (duSuffixLen n : ℝ) * |B_star W - (e : ℝ) / 2| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
        have h2 : |B_star W - (e : ℝ) / 2| ≤ duTailConst cfg := le_max_left _ _
        have h3 : (duSuffixLen n : ℝ) * |B_star W - (e : ℝ) / 2| ≤
            ((duSuffixLen n : ℝ) + 1) * duTailConst cfg := by
          have := duTailConst_nonneg cfg
          have : (0 : ℝ) ≤ (duSuffixLen n : ℝ) := Nat.cast_nonneg _
          nlinarith
        linarith
      rw [hbndR, sub_mul] at hrc
      dsimp only [L_res]
      linarith
    have hsum := sum_prefixProb_le_typeCount_mul_exp W hn.sched le_rfl (duEncoder cfg n hn) m
      (fun y_H => m ∈ (duRunBnd cfg n hn P.H le_rfl y_H).reserve) L_res hL_res
    have hneg : -L_res = -(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg := by
      dsimp only [L_res]; ring
    rw [hneg] at hsum
    have hcongr :
        (∑ y_H : Fin (duBnd P.H n P.H) → Y,
          if m ∈ (duRunBnd cfg n hn P.H le_rfl y_H).reserve then
            prefixProb W (duEncoder cfg n hn) m (duBnd P.H n P.H) (duBnd_le_n P.H n P.H P.H_pos le_rfl) y_H
          else 0) =
        (∑ y_H : Fin (duBnd P.H n P.H) → Y,
          @ite ℝ (m ∈ (duRunBnd cfg n hn P.H le_rfl y_H).reserve)
            (Classical.decPred (fun y_H => m ∈ (duRunBnd cfg n hn P.H le_rfl y_H).reserve) y_H)
            (prefixProb W (duEncoder cfg n hn) m (duBnd P.H n P.H) (duBnd_le_n P.H n P.H P.H_pos le_rfl) y_H) 0) :=
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    rw [hcongr]
    exact hsum
  -- Step 4: Bound each Normal-Exit term `r ∈ posR` via `duListCode_spec` + `sum_prefixProb_le_typeCount_mul_exp`!
  have hexit_bd : ∀ r ∈ posR,
      (∑ y_pre : Fin (n - duSuffixLen n) → Y,
        if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).exitedBatch r ∧
           m ∉ duDecodedListAt cfg n hn y_pre r then
          prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre
        else 0) ≤
      duListPrefactor cfg * ((n : ℝ) + 1) ^ (P.H * Fintype.card X * Fintype.card Y) *
        Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) := by
    intro r hr_mem
    have hr0 : 0 < r.1 := (Finset.mem_filter.mp hr_mem).2
    have hr_leH : r.1 ≤ P.H := Nat.lt_succ_iff.mp r.2
    have htr_le : duBnd P.H n r.1 ≤ n - duSuffixLen n := duBnd_le_sub P.H n r.1 P.H_pos hr_leH
    have hrem_eq : (n - duSuffixLen n) - duBnd P.H n r.1 = duRem P.H n r.1 - duSuffixLen n := by
      unfold duRem; omega
    -- Split `y_pre : Fin (n - k_n) → Y` into `(y_r, y_rem)` via `splitPrefixEquiv htr_le`!
    rw [← Equiv.sum_comp (splitPrefixEquiv htr_le).symm, Fintype.sum_prod_type]
    have hinner : ∀ y_r : Fin (duBnd P.H n r.1) → Y,
        (∑ y_rem : Fin ((n - duSuffixLen n) - duBnd P.H n r.1) → Y,
          if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n ((splitPrefixEquiv htr_le).symm (y_r, y_rem)))).exitedBatch r ∧
             m ∉ duDecodedListAt cfg n hn ((splitPrefixEquiv htr_le).symm (y_r, y_rem)) r then
            prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le ((splitPrefixEquiv htr_le).symm (y_r, y_rem))
          else 0) ≤
        (if m ∈ (duRunBnd cfg n hn r.1 hr_leH y_r).exitedBatch r then
          prefixProb W (duEncoder cfg n hn) m (duBnd P.H n r.1) (duBnd_le_n P.H n r.1 P.H_pos hr_leH) y_r
        else 0) *
        (duListPrefactor cfg *
          Real.exp (-(duRem P.H n r.1 : ℝ) * ((P.B_minus : ℝ) - (e : ℝ)) +
            (duSuffixLen n : ℝ) * gallagerG W cfg.rho)) := by
      intro y_r
      let B_r := (duRunBnd cfg n hn r.1 hr_leH y_r).exitedBatch r
      have hB_eq : ∀ y_rem : Fin ((n - duSuffixLen n) - duBnd P.H n r.1) → Y,
          (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n ((splitPrefixEquiv htr_le).symm (y_r, y_rem)))).exitedBatch r = B_r := by
        intro y_rem
        have h1 := duRunBnd_exitedBatch_eq cfg n hn P.H le_rfl
          (duPreToH (P := P) n ((splitPrefixEquiv htr_le).symm (y_r, y_rem))) r hr_leH
        have hpre : prefixToBnd (duPreToH (P := P) n ((splitPrefixEquiv htr_le).symm (y_r, y_rem))) r.1 hr_leH = y_r := by
          funext v; dsimp only [prefixToBnd, duPreToH, splitPrefixEquiv]; simp [v.2]
        rwa [hpre] at h1
      by_cases hmB : m ∈ B_r
      · have hmB' : m ∈ (duRunBnd cfg n hn r.1 hr_leH y_r).exitedBatch r := hmB
        simp only [hmB', ↓reduceIte]
        have hcard_r : B_r.card ≤ duExitMaxCard (P := P) n r :=
          (duRunBnd_inv cfg n hn r.1 hr_leH y_r).exited_card r
        let idx_r := duExitRank (P := P) n r B_r hcard_r m hmB
        -- Reindex `y_rem` to `Fin (duRem P.H n r.1 - duSuffixLen n) → Y` and match `TrackC.listMissProb`!
        let eRem : (Fin (duRem P.H n r.1 - duSuffixLen n) → Y) ≃
            (Fin ((n - duSuffixLen n) - duBnd P.H n r.1) → Y) :=
          { toFun := fun z v => z ⟨v.1, hrem_eq ▸ v.2⟩
            invFun := fun z u => z ⟨u.1, hrem_eq.symm ▸ u.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp eRem]
        have hterm_eq : ∀ z : Fin (duRem P.H n r.1 - duSuffixLen n) → Y,
            (if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n ((splitPrefixEquiv htr_le).symm (y_r, eRem z)))).exitedBatch r ∧
                m ∉ duDecodedListAt cfg n hn ((splitPrefixEquiv htr_le).symm (y_r, eRem z)) r then
              prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le ((splitPrefixEquiv htr_le).symm (y_r, eRem z))
            else 0) =
            prefixProb W (duEncoder cfg n hn) m (duBnd P.H n r.1) (duBnd_le_n P.H n r.1 P.H_pos hr_leH) y_r *
              (if idx_r ∈ (duListCode cfg n r).2 z then 0 else TrackC.blockProb W ((duListCode cfg n r).1 idx_r) z) := by
          intro z
          set yp := (splitPrefixEquiv htr_le).symm (y_r, eRem z)
          have hB_yp : (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n yp)).exitedBatch r = B_r := hB_eq (eRem z)
          have hsl_eq : duListSlice cfg n hn yp r = z := by
            funext u
            dsimp [duListSlice, yp, splitPrefixEquiv, eRem]
            have hnot : ¬ (duBnd P.H n r.1 + u.1 < duBnd P.H n r.1) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
          have hmem_dec : m ∈ duDecodedListAt cfg n hn yp r ↔ idx_r ∈ (duListCode cfg n r).2 z := by
            unfold duDecodedListAt
            rw [Finset.mem_filter]
            have hrank_eq : ∀ (h1 : m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n yp)).exitedBatch r),
                duExitRank (P := P) n r _ ((duRunBnd_inv cfg n hn P.H le_rfl (duPreToH (P := P) n yp)).exited_card r) m h1 =
                idx_r := by
              intro h1
              have hgen : ∀ (B' : Finset (Fin (exactMsgCount n (R0 W)))) (hB' : B' = B_r)
                  (hc' : B'.card ≤ duExitMaxCard (P := P) n r) (hm' : m ∈ B'),
                  duExitRank (P := P) n r B' hc' m hm' = idx_r := by
                intro B' hB' hc' hm'; subst hB'; rfl
              exact hgen _ hB_yp _ h1
            constructor
            · rintro ⟨hm1, _, hmem1⟩
              rw [hsl_eq, hrank_eq hm1] at hmem1
              exact hmem1
            · intro hz
              have hm1 : m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n yp)).exitedBatch r := hB_yp.symm ▸ hmB
              refine ⟨hm1, hm1, ?_⟩
              rw [hsl_eq, hrank_eq hm1]
              exact hz
          have hcond_iff : (m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n yp)).exitedBatch r ∧
              m ∉ duDecodedListAt cfg n hn yp r) ↔ idx_r ∉ (duListCode cfg n r).2 z := by
            rw [hB_yp, hmem_dec]
            exact ⟨fun h => h.2, fun h => ⟨hmB, h⟩⟩
          by_cases hhit : idx_r ∈ (duListCode cfg n r).2 z
          · have hnotc : ¬ (m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n yp)).exitedBatch r ∧
                m ∉ duDecodedListAt cfg n hn yp r) := by rw [hcond_iff]; exact not_not.mpr hhit
            simp only [hhit, hnotc, ↓reduceIte, mul_zero]
          · have hc : m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n yp)).exitedBatch r ∧
                m ∉ duDecodedListAt cfg n hn yp r := hcond_iff.mpr hhit
            simp only [hc.1, hc.2, not_false_eq_true, and_self, hhit, ↓reduceIte]
            dsimp only [yp]
            rw [prefixProb_split n htr_le hsub_le (duEncoder cfg n hn) m y_r (eRem z)]
            congr 1
            unfold TrackC.blockProb
            let eFin : Fin ((n - duSuffixLen n) - duBnd P.H n r.1) ≃ Fin (duRem P.H n r.1 - duSuffixLen n) :=
              (Fin.castOrderIso hrem_eq).toEquiv
            rw [← Equiv.prod_comp eFin]
            refine Finset.prod_congr rfl fun v _ => ?_
            have hpre_eq : prefixToBnd (duPreToH (P := P) n yp) r.1 hr_leH = y_r := by
              funext w; dsimp only [prefixToBnd, duPreToH, yp, splitPrefixEquiv]; simp [w.2]
            have hm_yp : m ∈ (duRunBnd cfg n hn r.1 hr_leH (prefixToBnd (duPreToH (P := P) n yp) r.1 hr_leH)).exitedBatch r := by
              rwa [hpre_eq]
            have henc := duEncoder_eq_exited cfg n hn r hr0 yp m hm_yp (eFin v)
            dsimp only at henc
            have hcongr := duListCode_eval_congr cfg n rfl (by rw [hpre_eq])
              ((duRunBnd_inv cfg n hn r.1 hr_leH _).exited_card r) hcard_r m hm_yp hmB (eFin v) (eFin v) rfl
            rw [hcongr] at henc
            dsimp only [eRem, eFin]
            rw [← henc]
            rfl
        simp_rw [hterm_eq, ← Finset.mul_sum]
        have hmiss_eq : (∑ z : Fin (duRem P.H n r.1 - duSuffixLen n) → Y,
            if idx_r ∈ (duListCode cfg n r).2 z then 0
            else TrackC.blockProb W ((duListCode cfg n r).1 idx_r) z) =
            TrackC.listMissProb W (duListCode cfg n r).1 (duListCode cfg n r).2 idx_r := rfl
        rw [hmiss_eq]
        exact mul_le_mul_of_nonneg_left ((duListCode_spec cfg n hn r).2 idx_r)
          (prefixProb_nonneg _ _ _ _ _ _)
      · have hmB' : m ∉ (duRunBnd cfg n hn r.1 hr_leH y_r).exitedBatch r := hmB
        simp only [hmB', ↓reduceIte, zero_mul]
        have hzero : ∀ y_rem : Fin ((n - duSuffixLen n) - duBnd P.H n r.1) → Y,
            (if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n ((splitPrefixEquiv htr_le).symm (y_r, y_rem)))).exitedBatch r ∧
               m ∉ duDecodedListAt cfg n hn ((splitPrefixEquiv htr_le).symm (y_r, y_rem)) r then
              prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le ((splitPrefixEquiv htr_le).symm (y_r, y_rem))
            else 0) = 0 := by
          intro y_rem; rw [hB_eq y_rem]; simp [hmB]
        simp [hzero]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun y_r _ => hinner y_r
    rw [← Finset.sum_mul] at hsum_le
    -- Apply `sum_prefixProb_le_typeCount_mul_exp` to the `y_r` sum!
    let L_r : ℝ := (n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) -
      (duRem P.H n r.1 : ℝ) * ((P.B_minus : ℝ) - (e : ℝ)) -
      ((duSuffixLen n : ℝ) + 1) * |(P.B_minus : ℝ) - (e : ℝ)|
    have hL_r : ∀ y_r : Fin (duBnd P.H n r.1) → Y,
        m ∈ (duRunBnd cfg n hn r.1 hr_leH y_r).exitedBatch r →
        0 < prefixProb W (duEncoder cfg n hn) m (duBnd P.H n r.1) (duBnd_le_n P.H n r.1 P.H_pos hr_leH) y_r →
        L_r ≤ blockCondDivSum W hn.sched hr_leH (duEncoder cfg n hn) m y_r := by
      intro y_r hmB hpos_r
      have htr := (duTrajInv_run cfg n hn r.1 hr_leH m y_r hpos_r).exited_cost r hr0 le_rfl hmB
      have hself : prefixToBnd y_r r.1 le_rfl = y_r := rfl
      rwa [hself] at htr
    have hy_r_bd' := sum_prefixProb_le_typeCount_mul_exp W hn.sched hr_leH (duEncoder cfg n hn) m
      (fun y_r => m ∈ (duRunBnd cfg n hn r.1 hr_leH y_r).exitedBatch r) L_r hL_r
    have hy_r_bd :
        (∑ y_r : Fin (duBnd P.H n r.1) → Y,
          if m ∈ (duRunBnd cfg n hn r.1 hr_leH y_r).exitedBatch r then
            prefixProb W (duEncoder cfg n hn) m (duBnd P.H n r.1) (duBnd_le_n P.H n r.1 P.H_pos hr_leH) y_r
          else 0) ≤
        ((n : ℝ) + 1) ^ (r.1 * Fintype.card X * Fintype.card Y) * Real.exp (-L_r) := by
      have hcongr :
          (∑ y_r : Fin (duBnd P.H n r.1) → Y,
            if m ∈ (duRunBnd cfg n hn r.1 hr_leH y_r).exitedBatch r then
              prefixProb W (duEncoder cfg n hn) m (duBnd P.H n r.1) (duBnd_le_n P.H n r.1 P.H_pos hr_leH) y_r
            else 0) =
          (∑ y_r : Fin (duBnd P.H n r.1) → Y,
            @ite ℝ (m ∈ (duRunBnd cfg n hn r.1 hr_leH y_r).exitedBatch r)
              (Classical.decPred (fun y_r => m ∈ (duRunBnd cfg n hn r.1 hr_leH y_r).exitedBatch r) y_r)
              (prefixProb W (duEncoder cfg n hn) m (duBnd P.H n r.1) (duBnd_le_n P.H n r.1 P.H_pos hr_leH) y_r) 0) :=
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
      rw [hcongr]
      exact hy_r_bd'
    have hlist_nn : 0 ≤ duListPrefactor cfg *
        Real.exp (-(duRem P.H n r.1 : ℝ) * ((P.B_minus : ℝ) - (e : ℝ)) +
          (duSuffixLen n : ℝ) * gallagerG W cfg.rho) :=
      mul_nonneg (duListPrefactor_pos cfg).le (Real.exp_pos _).le
    have hcomb := hsum_le.trans (mul_le_mul_of_nonneg_right hy_r_bd hlist_nn)
    have hpow_mono : ((n : ℝ) + 1) ^ (r.1 * Fintype.card X * Fintype.card Y) ≤
        ((n : ℝ) + 1) ^ (P.H * Fintype.card X * Fintype.card Y) := by
      apply pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr_leH)
    have hexp_le : Real.exp (-L_r) *
        Real.exp (-(duRem P.H n r.1 : ℝ) * ((P.B_minus : ℝ) - (e : ℝ)) +
          (duSuffixLen n : ℝ) * gallagerG W cfg.rho) ≤
        Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [L_r]
      have hG_le : (duSuffixLen n : ℝ) * gallagerG W cfg.rho ≤
          ((duSuffixLen n : ℝ) + 1) * max 0 (gallagerG W cfg.rho) := by
        have h1 : (duSuffixLen n : ℝ) * gallagerG W cfg.rho ≤
            (duSuffixLen n : ℝ) * max 0 (gallagerG W cfg.rho) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
        have h2 : 0 ≤ max 0 (gallagerG W cfg.rho) := le_max_left _ _
        linarith
      have hT_ge : max 0 (gallagerG W cfg.rho) + |(P.B_minus : ℝ) - (e : ℝ)| ≤ duTailConst cfg :=
        le_max_right _ _
      have hmul_T := mul_le_mul_of_nonneg_left hT_ge (by positivity : (0 : ℝ) ≤ (duSuffixLen n : ℝ) + 1)
      linarith
    calc _ ≤ (((n : ℝ) + 1) ^ (r.1 * Fintype.card X * Fintype.card Y) * Real.exp (-L_r)) *
              (duListPrefactor cfg *
                Real.exp (-(duRem P.H n r.1 : ℝ) * ((P.B_minus : ℝ) - (e : ℝ)) +
                  (duSuffixLen n : ℝ) * gallagerG W cfg.rho)) := hcomb
      _ = duListPrefactor cfg * ((n : ℝ) + 1) ^ (r.1 * Fintype.card X * Fintype.card Y) *
            (Real.exp (-L_r) * Real.exp (-(duRem P.H n r.1 : ℝ) * ((P.B_minus : ℝ) - (e : ℝ)) +
              (duSuffixLen n : ℝ) * gallagerG W cfg.rho)) := by ring
      _ ≤ duListPrefactor cfg * ((n : ℝ) + 1) ^ (P.H * Fintype.card X * Fintype.card Y) *
            Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) := by
          have h1 := mul_le_mul_of_nonneg_left hpow_mono (duListPrefactor_pos cfg).le
          exact mul_le_mul h1 hexp_le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (mul_nonneg (duListPrefactor_pos cfg).le (by positivity))
  -- Step 5: Combine Reserve + `P.H` Normal-Exit bounds!
  have hposR_card : posR.card = P.H := by
    have hbij : posR.card = (Finset.univ : Finset (Fin P.H)).card := by
      refine Finset.card_bij (fun r hr => ⟨r.1 - 1, by
          have h1 := (Finset.mem_filter.mp hr).2; have h2 := r.2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ h => by
          have h1 := (Finset.mem_filter.mp hr₁).2
          have h2 := (Finset.mem_filter.mp hr₂).2
          have hv : r₁.1 - 1 = r₂.1 - 1 := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun i _ => ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩, Fin.ext (by dsimp)⟩)
    simpa using hbij
  have hsum_exit :
      (∑ r ∈ posR,
        ∑ y_pre : Fin (n - duSuffixLen n) → Y,
          if m ∈ (duRunBnd cfg n hn P.H le_rfl (duPreToH (P := P) n y_pre)).exitedBatch r ∧
             m ∉ duDecodedListAt cfg n hn y_pre r then
            prefixProb W (duEncoder cfg n hn) m (n - duSuffixLen n) hsub_le y_pre
          else 0) ≤
      (P.H : ℝ) * duListPrefactor cfg * ((n : ℝ) + 1) ^ (P.H * Fintype.card X * Fintype.card Y) *
        Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) := by
    calc _ ≤ ∑ _r ∈ posR,
              duListPrefactor cfg * ((n : ℝ) + 1) ^ (P.H * Fintype.card X * Fintype.card Y) *
                Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) :=
          Finset.sum_le_sum hexit_bd
      _ = (P.H : ℝ) * (duListPrefactor cfg * ((n : ℝ) + 1) ^ (P.H * Fintype.card X * Fintype.card Y) *
            Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg)) := by
          rw [Finset.sum_const, hposR_card, nsmul_eq_mul]
      _ = _ := by ring
  calc condErr W (duCode cfg n hn) m
      ≤ _ := hstep1.trans hstep2
    _ ≤ ((n : ℝ) + 1) ^ (P.H * Fintype.card X * Fintype.card Y) *
          Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) +
        (P.H : ℝ) * duListPrefactor cfg * ((n : ℝ) + 1) ^ (P.H * Fintype.card X * Fintype.card Y) *
          Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) :=
        add_le_add hres_bd hsum_exit
    _ = _ := by ring

/-- Maximal error probability bound for `duCode cfg n hn`. -/
theorem duCode_maxErr_le :
    maxErr W (duCode cfg n hn) ≤
      (1 + (P.H : ℝ) * duListPrefactor cfg) *
        ((n : ℝ) + 1) ^ (P.H * Fintype.card X * Fintype.card Y) *
        Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) := by
  unfold maxErr
  have hM : 0 < exactMsgCount n (R0 W) := exactMsgCount_pos n (R0 W)
  simp only [hM, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun m _ => duCode_condErr_le cfg n hn m

end FixedN

/-! #### 7.4 High-Target Asymptotic Achievability (`DU` §6) -/

/-- High-target branch of Theorem `DU`: given `cfg : DUConfig P b sol` (i.e. `b > B_- + e`),
    for every `δ > 0`, eventually `b - 4 * e - δ ≤ expMaxReal W n (exactMsgCount n (R0 W))`. -/
theorem restore_DU_high_target {W : DMC X Y} {e : ℚ} {P : DQParams W e} {b : ℚ}
    {sol : DQSolution P ℝ b} (cfg : DUConfig P b sol) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop,
      (b : ℝ) - 4 * (e : ℝ) - δ ≤ expMaxReal W n (exactMsgCount n (R0 W)) := by
  let C_pref : ℝ := 1 + (P.H : ℝ) * duListPrefactor cfg
  have hC_pos : 0 < C_pref := by
    have h1 := duListPrefactor_pos cfg
    have h2 : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
    positivity
  let deg : ℕ := P.H * Fintype.card X * Fintype.card Y
  have ht1 : Tendsto (fun n : ℕ => Real.log (C_pref * ((n : ℝ) + 1) ^ deg) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_log_poly_div_n C_pref hC_pos deg
  have ht2 : Tendsto (fun n : ℕ => (((duSuffixLen n : ℝ) + 1) / (n : ℝ)) * duTailConst cfg) atTop (nhds 0) := by
    have h1 := tendsto_duSuffixLen_div_n
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum : Tendsto (fun n : ℕ => ((duSuffixLen n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
      have h := h1.add h2
      simp only [add_zero] at h
      exact h.congr fun n => by rw [add_div]
    simpa using hsum.mul_const (duTailConst cfg)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  filter_upwards [cfg.eventually_validN, optMaxErr_exactMsgCount_pos_eventually_du W cfg.hκ,
    ht1.eventually (gt_mem_nhds hδ2), ht2.eventually (gt_mem_nhds hδ2)] with
    n hn hopt_pos hlog_lt htail_lt
  have hn_pos : 0 < n := lt_trans hn.sched.2.1 hn.sched.2.2.2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hpoly_pos : 0 < C_pref * ((n : ℝ) + 1) ^ deg := by positivity
  have hmax := (optMaxErr_le W (duCode cfg n hn)).trans (duCode_maxErr_le cfg n hn)
  have hlog_mul : Real.log (C_pref * ((n : ℝ) + 1) ^ deg) ≤ (n : ℝ) * (δ / 2) := by
    have h := (div_lt_iff₀ hnR).mp hlog_lt
    linarith
  have htail_mul : ((duSuffixLen n : ℝ) + 1) * duTailConst cfg ≤ (n : ℝ) * (δ / 2) := by
    have hEq : (((duSuffixLen n : ℝ) + 1) / (n : ℝ)) * duTailConst cfg =
        (((duSuffixLen n : ℝ) + 1) * duTailConst cfg) / (n : ℝ) := by ring
    rw [hEq, div_lt_iff₀ hnR] at htail_lt
    linarith
  have hle_exp : optMaxErr W n (exactMsgCount n (R0 W)) ≤
      Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ) - δ)) := by
    calc optMaxErr W n (exactMsgCount n (R0 W))
        ≤ C_pref * ((n : ℝ) + 1) ^ deg *
            Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) := hmax
      _ = Real.exp (Real.log (C_pref * ((n : ℝ) + 1) ^ deg)) *
            Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg) := by
          rw [Real.exp_log hpoly_pos]
      _ = Real.exp (Real.log (C_pref * ((n : ℝ) + 1) ^ deg) +
            (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ)) + ((duSuffixLen n : ℝ) + 1) * duTailConst cfg)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(n : ℝ) * ((b : ℝ) - 4 * (e : ℝ) - δ)) := by
          apply Real.exp_le_exp.mpr
          linarith
  exact expMaxReal_ge_of_optMaxErr_le W hn_pos hopt_pos hle_exp

end HighTargetMachine

/-! ### 8. Top-Level Exported Theorem `DU` Interfaces (for `CriticalMainDP.lean`) -/

section MainAchievability

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- Upper bound `expMaxReal W n M ≤ W.L` whenever `0 < n`, `0 < M`, and `0 < optMaxErr W n M`
    (used for coboundedness in `Filter.liminf`). -/
lemma expMaxReal_le_L_of_pos (W : DMC X Y) {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (hpos : 0 < optMaxErr W n M) :
    expMaxReal W n M ≤ W.L := by
  obtain ⟨C, hC_eq⟩ := optMaxErr_attained W n M hM
  have hmax_pos : 0 < maxErr W C := hC_eq.symm ▸ hpos
  have hex_m : ∃ m : Fin M, 0 < condErr W C m := by
    by_contra hnot
    push Not at hnot
    have hle0 : maxErr W C ≤ 0 := by
      unfold maxErr
      simp only [hM, ↓reduceDIte]
      exact Finset.sup'_le _ _ fun m _ => hnot m
    linarith
  obtain ⟨m, hm_pos⟩ := hex_m
  have hex_y : ∃ y : Fin n → Y, C.dec y ≠ m ∧ 0 < pathProb W C.enc m y := by
    by_contra hnot
    push Not at hnot
    have hle0 : condErr W C m ≤ 0 := by
      unfold condErr
      refine Finset.sum_nonpos fun y _ => ?_
      split_ifs with hdec
      · exact le_rfl
      · exact hnot y hdec
    linarith
  obtain ⟨y, hy_ne, hy_pos⟩ := hex_y
  have hp_ge : Real.exp (-(n : ℝ) * W.L) ≤ pathProb W C.enc m y := by
    have hprod_eq : Real.exp (-(n : ℝ) * W.L) = ∏ _t : Fin n, Real.exp (-W.L) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hprod_eq]
    unfold pathProb
    have ht_pos : ∀ t : Fin n, 0 < W.prob (C.enc.encode t m (prefixOf y t)) (y t) := by
      intro t
      by_contra hle
      push Not at hle
      have h0 : W.prob (C.enc.encode t m (prefixOf y t)) (y t) = 0 :=
        le_antisymm hle (W.nonneg _ _)
      have hp0 : pathProb W C.enc m y = 0 := Finset.prod_eq_zero (Finset.mem_univ t) h0
      linarith
    have hprod_le : ∀ (s : Finset (Fin n)),
        (∏ _t ∈ s, Real.exp (-W.L)) ≤ ∏ t ∈ s, W.prob (C.enc.encode t m (prefixOf y t)) (y t) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (W.exp_neg_L_le (ht_pos a)) ih
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (W.nonneg _ _)
    exact hprod_le Finset.univ
  have hopt_ge : Real.exp (-(n : ℝ) * W.L) ≤ optMaxErr W n M := by
    rw [← hC_eq]
    refine hp_ge.trans ((?_ : pathProb W C.enc m y ≤ condErr W C m).trans (condErr_le_maxErr W C m))
    unfold condErr
    have h1 := Finset.single_le_sum (f := fun z => if C.dec z = m then 0 else pathProb W C.enc m z)
      (fun z _ => by
        split_ifs
        · exact le_rfl
        · exact pathProb_nonneg _ _ _ _)
      (Finset.mem_univ y)
    simpa only [hy_ne, ↓reduceIte] using h1
  unfold expMaxReal
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : -(n : ℝ) * W.L ≤ Real.log (optMaxErr W n M) := by
    have h := Real.log_le_log (Real.exp_pos _) hopt_ge
    rwa [Real.log_exp] at h
  have hdiv := div_le_div_of_nonneg_right (neg_le_neg hlog) hnR.le
  have hL : -(-(n : ℝ) * W.L) / (n : ℝ) = W.L := by field_simp [hnR.ne']
  have hR : -Real.log (optMaxErr W n M) / (n : ℝ) = -(1 / (n : ℝ)) * Real.log (optMaxErr W n M) := by
    ring
  linarith

/-- **Main Solution-Level Theorem `DU` (`restore_DU_of_solution`)**:
    For every DMC `W` with `2 ≤ disjointSupportCount W < kappa W`, every valid `P : DQParams W e`,
    every `b : ℚ` admitting a real `DQSolution P ℝ b`, and every `δ > 0`, eventually
    `(b : ℝ) - 4 * (e : ℝ) - δ ≤ expMaxReal W n (exactMsgCount n (R0 W))`. -/
theorem restore_DU_of_solution (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) {b : ℚ} (sol : DQSolution P ℝ b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop,
      (b : ℝ) - 4 * (e : ℝ) - δ ≤ expMaxReal W n (exactMsgCount n (R0 W)) := by
  by_cases hlo : (b : ℝ) ≤ (P.B_minus : ℝ) + (e : ℝ)
  · exact restore_DU_low_target W hr hκ P hlo hδ
  · have hb_hi : (P.B_minus : ℝ) + (e : ℝ) < (b : ℝ) := not_le.mp hlo
    let cfg : DUConfig P b sol := DUConfig.build W hr hκ P hb_hi sol
    exact restore_DU_high_target cfg hδ

/-- Solution-level `10 * e` form of `DU` (matching `ExtractDR`'s `10 * e` converse margin). -/
theorem restore_DU_of_solution_ten_e (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) {b : ℚ} (sol : DQSolution P ℝ b) :
    ∀ᶠ n in Filter.atTop,
      (b : ℝ) - 10 * (e : ℝ) ≤ expMaxReal W n (exactMsgCount n (R0 W)) := by
  have h6e : (0 : ℝ) < 6 * (e : ℝ) := by linarith [Rat.cast_pos (K := ℝ).mpr P.he_pos]
  filter_upwards [restore_DU_of_solution W hr hκ P sol h6e] with n hn
  linarith

/-- **Sharp `P_e`-Level Theorem `DU` (`restore_DU_achievability_sharp`)**:
    For every DMC `W` with `2 ≤ disjointSupportCount W < kappa W`, every valid `P : DQParams W e`,
    and every `δ > 0`, eventually `P_e P - 4 * (e : ℝ) - δ ≤ expMaxReal W n (exactMsgCount n (R0 W))`. -/
theorem restore_DU_achievability_sharp (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop,
      P_e P - 4 * (e : ℝ) - δ ≤ expMaxReal W n (exactMsgCount n (R0 W)) := by
  obtain ⟨sol⟩ := (DQFeasible_real_iff_solution P (P_eQ P)).mp
    ((DQFeasible_rat_iff_real P (P_eQ P)).mp (DQFeasible_rat_P_eQ P))
  rw [P_e_eq_cast_P_eQ]
  exact restore_DU_of_solution W hr hκ P sol hδ

/-- **Main `DU` Achievability Theorem (`restore_DU_achievability`)**:
    Exact symmetric counterpart to `extract_DR_converse`: eventually
    `0 < optMaxErr W n (exactMsgCount n (R0 W))` and
    `P_e P - 10 * (e : ℝ) ≤ expMaxReal W n (exactMsgCount n (R0 W))`. -/
theorem restore_DU_achievability (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    (∀ᶠ n in Filter.atTop, 0 < optMaxErr W n (exactMsgCount n (R0 W))) ∧
    (∀ᶠ n in Filter.atTop, P_e P - 10 * (e : ℝ) ≤ expMaxReal W n (exactMsgCount n (R0 W))) := by
  refine ⟨optMaxErr_exactMsgCount_pos_eventually_du W hκ, ?_⟩
  have h6e : (0 : ℝ) < 6 * (e : ℝ) := by linarith [Rat.cast_pos (K := ℝ).mpr P.he_pos]
  filter_upwards [restore_DU_achievability_sharp W hr hκ P h6e] with n hn
  linarith

/-- **Sharp `liminf` Form of `DU` (`restore_DU_liminf_ge`)**:
    `P_e P - 4 * (e : ℝ) ≤ Filter.liminf (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop`. -/
theorem restore_DU_liminf_ge (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    P_e P - 4 * (e : ℝ) ≤
      Filter.liminf (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop := by
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n => expMaxReal W n (exactMsgCount n (R0 W))) := by
    refine Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop (x := W.L) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact expMaxReal_le_L_of_pos W hn (exactMsgCount_pos n (R0 W))
      (optMaxErr_exactMsgCount_pos_du W hκ hn)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hle : P_e P - 4 * (e : ℝ) - δ ≤
      Filter.liminf (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop :=
    Filter.le_liminf_of_le hcob (restore_DU_achievability_sharp W hr hκ P hδ)
  linarith

/-- `10 * e` `liminf` form of `DU` (symmetric counterpart to `extract_DR_limsup_le`). -/
theorem restore_DU_liminf_ge_ten_e (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    P_e P - 10 * (e : ℝ) ≤
      Filter.liminf (fun n => expMaxReal W n (exactMsgCount n (R0 W))) Filter.atTop := by
  have h4 := restore_DU_liminf_ge W hr hκ P
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  linarith

end MainAchievability

end FeedbackDMC.TrackD
