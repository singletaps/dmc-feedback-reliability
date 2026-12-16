module

public import FeedbackDMC.TrackD.PlanLP
public import RateChecks.EndpointSplit
public import RateChecks.EndpointLimit

/-!
# Arbitrary Codetree → Critical LP Extraction Converse (`DR`)

Formalizes the converse extraction lemma `DR` (`从任意码树提取临界分配.md`) for finite
asymmetric DMCs with `2 ≤ disjointSupportCount W < kappa W` at the exact critical message count
`M_n = exactMsgCount n (R0 W) = ⌈κ^n⌉`:

1. Block schedule `tailLen n = Nat.sqrt n + 1`, `tBnd P n j = j * (n - tailLen n) / P.H`,
   exact positivity `0 < optAvgErr W n (exactMsgCount n (R0 W))` for all `n ≥ 1`, and
   exact sequence splitting/concatenation with remainder conditional error `remCondErr`.
2. `DR §2` active-mass and event-bound engine (`dr_subset_mass_bound`): high-error pruning via
   `RateChecks.Endpoint.prefix_margin` + zero-double-counting over forced-time tuples (Catch #6),
   and low-error cardinality cap via `P.hS_DM`.
3. `DR §3` compactness bypass (`psiQ`, `projCore`, Catch #5), causal martingale concentration via
   `Analytic.causal_chebyshev`, log-likelihood ratio convergence, and finite-`n` allocation
   extraction satisfying exact column balance and `2ν` cost band.
4. `DR §4` hidden uniform forced-jump extension and exact causal suffix marginalization via
   `Analytic.causal_expect_prefix` and `RateChecks.Endpoint.forced_mean`.
5. `DR §5` recursive tree construction on `DQNode P`, horizon-leaf zero-error capacity bound via
   `PackingDJ.le_zeroErrMaxMsg_of_optMaxErr_eq_zero`, Bolzano-Weierstrass subsequence extraction
   to `DQSolution P ℝ b`, and rational lift via `DQSolution_rat_iff_real` (Catch #1).
6. Main converse theorem `extract_DR_converse`: for every valid `P : DQParams W e`, eventually
   `0 < optAvgErr W n (exactMsgCount n (R0 W))` and
   `expAvReal W n (exactMsgCount n (R0 W)) ≤ P_e P + 10 * (e : ℝ)`.
-/

@[expose] public section

namespace FeedbackDMC.TrackD

open Finset BigOperators Filter Topology

/-! ### 1. Exact Critical Message Count Positivity and Block Schedule -/

section ScheduleAndPositivity

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a t))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih hft fun i hi => hfg i (Finset.mem_insert_of_mem hi)) hprod_nn hga

lemma exp_mul_R0_eq_kappa_pow (W : DMC X Y) (n : ℕ) :
    Real.exp ((n : ℝ) * R0 W) = (kappa W) ^ n := by
  unfold R0
  rw [Real.exp_nat_mul, Real.exp_log (kappa_pos W)]

lemma kappa_pow_le_exactMsgCount (W : DMC X Y) (n : ℕ) :
    (kappa W) ^ n ≤ (exactMsgCount n (R0 W) : ℝ) := by
  unfold exactMsgCount
  rw [exp_mul_R0_eq_kappa_pow]
  exact Nat.le_ceil _

lemma exactMsgCount_lt_kappa_pow_add_one (W : DMC X Y) (n : ℕ) :
    (exactMsgCount n (R0 W) : ℝ) < (kappa W) ^ n + 1 := by
  unfold exactMsgCount
  rw [exp_mul_R0_eq_kappa_pow]
  exact Nat.ceil_lt_add_one (pow_nonneg (kappa_pos W).le n)

/-- Whenever `M > A_n = zeroErrMaxMsg W n`, every length-`n` code has at least one positive-probability
    misdecoded path, yielding `optAvgErr W n M ≥ w_*^n / M > 0`. -/
lemma optAvgErr_ge_minPos_pow_div_of_gt_zeroErrMaxMsg (W : DMC X Y) {n M : ℕ}
    (hgt : zeroErrMaxMsg W n < M) :
    W.minPos ^ n / (M : ℝ) ≤ optAvgErr W n M := by
  have hMpos : 0 < M := lt_trans (zeroErrMaxMsg_pos W n) hgt
  obtain ⟨C, hC⟩ := optAvgErr_attained W n M hMpos
  rw [← hC]
  have hex : ∃ m : Fin M, ∃ y : Fin n → Y, C.dec y ≠ m ∧ 0 < pathProb W C.enc m y := by
    by_contra hno
    push Not at hno
    have hmax0 : maxErr W C = 0 := by
      apply le_antisymm _ (maxErr_nonneg W C)
      simp only [maxErr, hMpos, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun m _ => ?_
      unfold condErr
      refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
      by_cases hdec : C.dec y = m
      · simp [hdec]
      · simp only [hdec, ↓reduceIte]
        exact le_antisymm (hno m y hdec) (pathProb_nonneg W C.enc m y)
    have hopt0 : optMaxErr W n M = 0 :=
      le_antisymm ((optMaxErr_le W C).trans (le_of_eq hmax0)) (optMaxErr_nonneg W n M hMpos)
    have hle := le_zeroErrMaxMsg_of_optMaxErr_eq_zero W hMpos hopt0
    omega
  obtain ⟨m₀, y₀, hdec₀, hpos₀⟩ := hex
  have hpath_lb : W.minPos ^ n ≤ pathProb W C.enc m₀ y₀ := by
    have hfac : ∀ t : Fin n, W.minPos ≤ W.prob (C.enc.encode t m₀ (prefixOf y₀ t)) (y₀ t) := by
      intro t
      have htp : 0 < W.prob (C.enc.encode t m₀ (prefixOf y₀ t)) (y₀ t) := by
        by_contra hle0
        have heq0 : W.prob (C.enc.encode t m₀ (prefixOf y₀ t)) (y₀ t) = 0 :=
          le_antisymm (not_lt.mp hle0) (W.nonneg _ _)
        have hp0 : pathProb W C.enc m₀ y₀ = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t) heq0
        linarith
      exact W.minPos_le htp
    calc W.minPos ^ n
        = ∏ _t : Fin n, W.minPos := by simp
      _ ≤ ∏ t : Fin n, W.prob (C.enc.encode t m₀ (prefixOf y₀ t)) (y₀ t) :=
          prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => W.minPos_pos.le) (fun t _ => hfac t)
  have hcond_lb : W.minPos ^ n ≤ condErr W C m₀ := by
    unfold condErr
    have hterm : (if C.dec y₀ = m₀ then 0 else pathProb W C.enc m₀ y₀) = pathProb W C.enc m₀ y₀ := by
      simp [hdec₀]
    rw [← hterm] at hpath_lb
    refine hpath_lb.trans (Finset.single_le_sum
      (f := fun y : Fin n → Y => if C.dec y = m₀ then 0 else pathProb W C.enc m₀ y)
      (fun y _ => ?_) (Finset.mem_univ y₀))
    split_ifs <;> [exact le_rfl; exact pathProb_nonneg W C.enc m₀ y]
  unfold avgErr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  exact hcond_lb.trans (Finset.single_le_sum (fun m _ => condErr_nonneg W C m) (Finset.mem_univ m₀))

/-- Under `r(W) < κ(W)`, `A_n < ⌈κ^n⌉` for every `n ≥ 1`. -/
lemma zeroErrMaxMsg_lt_exactMsgCount (W : DMC X Y)
    (hκ : (disjointSupportCount W : ℝ) < kappa W) {n : ℕ} (hn : 1 ≤ n) :
    zeroErrMaxMsg W n < exactMsgCount n (R0 W) := by
  have h1 : normZeroErr W n ≤ normZeroErr W 1 := normZeroErr_antitone W hn
  have h1_lt : normZeroErr W 1 < 1 := by
    unfold normZeroErr
    rw [zeroErrMaxMsg_one, pow_one, div_lt_one (kappa_pos W)]
    exact hκ
  have hlt1 : (zeroErrMaxMsg W n : ℝ) / (kappa W) ^ n < 1 := lt_of_le_of_lt h1 h1_lt
  have hlt_pow : (zeroErrMaxMsg W n : ℝ) < (kappa W) ^ n :=
    (div_lt_one (pow_pos (kappa_pos W) n)).mp hlt1
  have hlt_M : (zeroErrMaxMsg W n : ℝ) < (exactMsgCount n (R0 W) : ℝ) :=
    lt_of_lt_of_le hlt_pow (kappa_pow_le_exactMsgCount W n)
  exact_mod_cast hlt_M

/-- For every `n ≥ 1`, `optAvgErr W n (exactMsgCount n (R0 W)) ≥ w_*^n / M_n > 0`. -/
theorem optAvgErr_exactMsgCount_ge_minPos_div (W : DMC X Y)
    (hκ : (disjointSupportCount W : ℝ) < kappa W) {n : ℕ} (hn : 1 ≤ n) :
    W.minPos ^ n / (exactMsgCount n (R0 W) : ℝ) ≤ optAvgErr W n (exactMsgCount n (R0 W)) :=
  optAvgErr_ge_minPos_pow_div_of_gt_zeroErrMaxMsg W (zeroErrMaxMsg_lt_exactMsgCount W hκ hn)

theorem optAvgErr_exactMsgCount_pos (W : DMC X Y)
    (hκ : (disjointSupportCount W : ℝ) < kappa W) {n : ℕ} (hn : 1 ≤ n) :
    0 < optAvgErr W n (exactMsgCount n (R0 W)) := by
  have hpos : 0 < W.minPos ^ n / (exactMsgCount n (R0 W) : ℝ) := by
    have hm : 0 < W.minPos := W.minPos_pos
    have hM : (0 : ℝ) < (exactMsgCount n (R0 W) : ℝ) := Nat.cast_pos.mpr (exactMsgCount_pos n (R0 W))
    positivity
  exact lt_of_lt_of_le hpos (optAvgErr_exactMsgCount_ge_minPos_div W hκ hn)

theorem optAvgErr_exactMsgCount_pos_eventually (W : DMC X Y)
    (hκ : (disjointSupportCount W : ℝ) < kappa W) :
    ∀ᶠ n in Filter.atTop, 0 < optAvgErr W n (exactMsgCount n (R0 W)) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact optAvgErr_exactMsgCount_pos W hκ hn

/-- Terminal zero-error suffix length `k_n = ⌊√n⌋ + 1`. -/
def tailLen (n : ℕ) : ℕ := Nat.sqrt n + 1

/-- Segment boundary `t_j = ⌊j * (n - k_n) / H⌋`. -/
def tBnd {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n j : ℕ) : ℕ :=
  j * (n - tailLen n) / P.H

/-- Block length `N_j = t_{j+1} - t_j`. -/
def blkLen {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n j : ℕ) : ℕ :=
  tBnd P n (j + 1) - tBnd P n j

/-- Remaining time `q_j = n - t_j`. -/
def qRem {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n j : ℕ) : ℕ :=
  n - tBnd P n j

lemma tBnd_zero {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ) :
    tBnd P n 0 = 0 := by
  simp [tBnd]

lemma tBnd_H {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ) :
    tBnd P n P.H = n - tailLen n := by
  unfold tBnd
  exact Nat.mul_div_cancel_left (n - tailLen n) P.H_pos

lemma tBnd_mono {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    tBnd P n j₁ ≤ tBnd P n j₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ hle)

lemma tBnd_le_sub_tailLen {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ) {j : ℕ} (hj : j ≤ P.H) :
    tBnd P n j ≤ n - tailLen n := by
  calc tBnd P n j ≤ tBnd P n P.H := tBnd_mono P n hj
    _ = n - tailLen n := tBnd_H P n

lemma tBnd_le_n {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ) {j : ℕ} (hj : j ≤ P.H) :
    tBnd P n j ≤ n :=
  (tBnd_le_sub_tailLen P n hj).trans (Nat.sub_le n (tailLen n))

lemma tailLen_le_qRem {W : DMC X Y} {e : ℚ} (P : DQParams W e) {n : ℕ} (hkn : tailLen n ≤ n)
    {j : ℕ} (hj : j ≤ P.H) :
    tailLen n ≤ qRem P n j := by
  have h1 := tBnd_le_sub_tailLen P n hj
  unfold qRem
  omega

lemma qRem_H {W : DMC X Y} {e : ℚ} (P : DQParams W e) {n : ℕ} (hkn : tailLen n ≤ n) :
    qRem P n P.H = tailLen n := by
  unfold qRem
  rw [tBnd_H]
  omega

lemma blkLen_le_div_add_one {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n j : ℕ) :
    (blkLen P n j : ℝ) ≤ (n : ℝ) * (P.h : ℝ) + 1 := by
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hle_top : (tBnd P n (j + 1) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) := by
    rw [le_div_iff₀ hHpos]
    have hnat : tBnd P n (j + 1) * P.H ≤ (j + 1) * (n - tailLen n) := Nat.div_mul_le_self _ _
    exact_mod_cast hnat
  have hge_bot : ((j : ℝ) * ((n - tailLen n : ℕ) : ℝ)) / (P.H : ℝ) - 1 < (tBnd P n j : ℝ) := by
    have hnat : j * (n - tailLen n) < (tBnd P n j + 1) * P.H := by
      have hmod := Nat.div_add_mod (j * (n - tailLen n)) P.H
      have hlt := Nat.mod_lt (j * (n - tailLen n)) P.H_pos
      unfold tBnd
      nlinarith
    have hR : (j : ℝ) * ((n - tailLen n : ℕ) : ℝ) < ((tBnd P n j : ℝ) + 1) * (P.H : ℝ) := by
      exact_mod_cast hnat
    have hdiv := (div_lt_iff₀ hHpos).mpr hR
    linarith
  have hsub : (blkLen P n j : ℝ) = (tBnd P n (j + 1) : ℝ) - (tBnd P n j : ℝ) := by
    unfold blkLen
    exact Nat.cast_sub (tBnd_mono P n (Nat.le_succ j))
  have hmn : ((n - tailLen n : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n (tailLen n))
  have hh : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
  rw [hsub, hh]
  have hstep : ((j + 1 : ℕ) : ℝ) * ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) -
      (j : ℝ) * ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) =
      ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) := by
    push_cast
    ring
  have hdiv_le : ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) ≤ (n : ℝ) * (1 / (P.H : ℝ)) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hmn hHpos.le
  linarith

lemma blkLen_ge_sub_one {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n j : ℕ) :
    ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) - 1 ≤ (blkLen P n j : ℝ) := by
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hle_bot : (tBnd P n j : ℝ) ≤ (j : ℝ) * ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) := by
    rw [le_div_iff₀ hHpos]
    have hnat : tBnd P n j * P.H ≤ j * (n - tailLen n) := Nat.div_mul_le_self _ _
    exact_mod_cast hnat
  have hge_top : ((j + 1 : ℕ) : ℝ) * ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) - 1 < (tBnd P n (j + 1) : ℝ) := by
    have hnat : (j + 1) * (n - tailLen n) < (tBnd P n (j + 1) + 1) * P.H := by
      have hmod := Nat.div_add_mod ((j + 1) * (n - tailLen n)) P.H
      have hlt := Nat.mod_lt ((j + 1) * (n - tailLen n)) P.H_pos
      unfold tBnd
      nlinarith
    have hR : ((j + 1 : ℕ) : ℝ) * ((n - tailLen n : ℕ) : ℝ) < ((tBnd P n (j + 1) : ℝ) + 1) * (P.H : ℝ) := by
      exact_mod_cast hnat
    have hdiv := (div_lt_iff₀ hHpos).mpr hR
    linarith
  have hsub : (blkLen P n j : ℝ) = (tBnd P n (j + 1) : ℝ) - (tBnd P n j : ℝ) := by
    unfold blkLen
    exact Nat.cast_sub (tBnd_mono P n (Nat.le_succ j))
  rw [hsub]
  have hstep : ((j + 1 : ℕ) : ℝ) * ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) -
      (j : ℝ) * ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) =
      ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) := by
    push_cast
    ring
  linarith

lemma qRem_le_affine_tail {W : DMC X Y} {e : ℚ} (P : DQParams W e) {n j : ℕ}
    (hkn : tailLen n ≤ n) (hj : j ≤ P.H) :
    (qRem P n j : ℝ) ≤ (n : ℝ) * (1 - (j : ℝ) * (P.h : ℝ)) + ((tailLen n + 1 : ℕ) : ℝ) := by
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have ht_lb : (j : ℝ) * ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) - 1 < (tBnd P n j : ℝ) := by
    have hnat : j * (n - tailLen n) < (tBnd P n j + 1) * P.H := by
      have hmod := Nat.div_add_mod (j * (n - tailLen n)) P.H
      have hlt := Nat.mod_lt (j * (n - tailLen n)) P.H_pos
      unfold tBnd
      nlinarith
    have hR : (j : ℝ) * ((n - tailLen n : ℕ) : ℝ) < ((tBnd P n j : ℝ) + 1) * (P.H : ℝ) := by
      exact_mod_cast hnat
    have hdiv := (div_lt_iff₀ hHpos).mpr hR
    linarith
  have hq : (qRem P n j : ℝ) = (n : ℝ) - (tBnd P n j : ℝ) := by
    unfold qRem
    exact Nat.cast_sub (tBnd_le_n P n hj)
  have hnm : ((n - tailLen n : ℕ) : ℝ) = (n : ℝ) - (tailLen n : ℝ) := Nat.cast_sub hkn
  have hh : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
  have hjh_le : (j : ℝ) / (P.H : ℝ) ≤ 1 := (div_le_one hHpos).mpr (Nat.cast_le.mpr hj)
  have hkt_le : (j : ℝ) * (tailLen n : ℝ) / (P.H : ℝ) ≤ (tailLen n : ℝ) := by
    calc (j : ℝ) * (tailLen n : ℝ) / (P.H : ℝ)
        = ((j : ℝ) / (P.H : ℝ)) * (tailLen n : ℝ) := by ring
      _ ≤ 1 * (tailLen n : ℝ) := mul_le_mul_of_nonneg_right hjh_le (Nat.cast_nonneg _)
      _ = (tailLen n : ℝ) := one_mul _
  rw [hq, hh]
  rw [hnm] at ht_lb
  have hexp : (j : ℝ) * ((n : ℝ) - (tailLen n : ℝ)) / (P.H : ℝ) =
      (n : ℝ) * ((j : ℝ) * (1 / (P.H : ℝ))) - (j : ℝ) * (tailLen n : ℝ) / (P.H : ℝ) := by ring
  rw [hexp] at ht_lb
  push_cast
  linarith

lemma tendsto_tailLen_atTop : Tendsto tailLen atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * b, fun n hn => ?_⟩
  unfold tailLen
  have h1 : b ≤ Nat.sqrt n := Nat.le_sqrt.mpr hn
  omega

lemma tailLen_le_sqrt_add_one (n : ℕ) : (tailLen n : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
  unfold tailLen
  push_cast
  have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hnat : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hR : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith [sq (Nat.sqrt n : ℝ)]
  linarith

lemma tendsto_tailLen_div_n : Tendsto (fun n : ℕ => ((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hinv_sqrt : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop |>.congr
        (fun n => (Real.sqrt_eq_rpow (n : ℝ)).symm)
    exact tendsto_const_nhds.div_atTop hsqrt
  have hinv_n : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ) + (2 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa using hinv_sqrt.add hinv_n
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hle : ((tailLen n + 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) + 2 := by
    push_cast
    linarith [tailLen_le_sqrt_add_one n]
  calc ((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ)
      ≤ (Real.sqrt (n : ℝ) + 2) / (n : ℝ) := div_le_div_of_nonneg_right hle hn_pos.le
    _ = Real.sqrt (n : ℝ) / (n : ℝ) + 2 / (n : ℝ) := add_div _ _ _
    _ = 1 / Real.sqrt (n : ℝ) + 2 / (n : ℝ) := by
        congr 1
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp [hsq_pos.ne', hn_pos.ne']
        linarith

lemma eventually_blkLen_pos {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    ∀ᶠ n in Filter.atTop, tailLen n ≤ n ∧ ∀ j : ℕ, 0 < blkLen P n j := by
  have htail_div := tendsto_tailLen_div_n
  have hlt_half : ∀ᶠ n in Filter.atTop, ((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ) < 1 / 2 :=
    htail_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hlt_half, eventually_ge_atTop (4 * P.H + 4)] with n hhalf hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact Nat.cast_pos.mpr this
  have hkn_lt : ((tailLen n + 1 : ℕ) : ℝ) < (n : ℝ) / 2 := by
    have := (div_lt_iff₀ hn_pos).mp hhalf
    linarith
  have hkn_le : tailLen n ≤ n := by
    have hR : (tailLen n : ℝ) ≤ (n : ℝ) := by push_cast at hkn_lt; linarith
    exact_mod_cast hR
  refine ⟨hkn_le, fun j => ?_⟩
  have hlb := blkLen_ge_sub_one P n j
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hsubR : ((n - tailLen n : ℕ) : ℝ) = (n : ℝ) - (tailLen n : ℝ) := Nat.cast_sub hkn_le
  have hdiff_gt : (2 : ℝ) * (P.H : ℝ) < ((n - tailLen n : ℕ) : ℝ) := by
    rw [hsubR]
    have hgeR : (4 * (P.H : ℝ) + 4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
    push_cast at hkn_lt
    linarith
  have hdiv_gt : (2 : ℝ) < ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) := by
    rw [lt_div_iff₀ hHpos]; linarith
  have hblk_pos : (0 : ℝ) < (blkLen P n j : ℝ) := by linarith
  exact_mod_cast hblk_pos

lemma tendsto_blkLen_min_atTop {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    Tendsto (fun n : ℕ => ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) - 1) atTop atTop := by
  have hlt_half : ∀ᶠ n in Filter.atTop, ((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ) < 1 / 2 :=
    tendsto_tailLen_div_n.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hlin : Tendsto (fun n : ℕ => (n : ℝ) / (2 * (P.H : ℝ)) - 1) atTop atTop := by
    have hH2 : (0 : ℝ) < 2 * (P.H : ℝ) := by
      have hHp : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
      positivity
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (2 * (P.H : ℝ))) atTop atTop :=
      Tendsto.atTop_div_const hH2 tendsto_natCast_atTop_atTop
    exact h1.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [hlt_half, eventually_ge_atTop 1] with n hhalf hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkn_lt : ((tailLen n + 1 : ℕ) : ℝ) < (n : ℝ) / 2 := by
    have := (div_lt_iff₀ hn_pos).mp hhalf; linarith
  have hkn_le : tailLen n ≤ n := by
    have hR : (tailLen n : ℝ) ≤ (n : ℝ) := by push_cast at hkn_lt; linarith
    exact_mod_cast hR
  have hsubR : ((n - tailLen n : ℕ) : ℝ) = (n : ℝ) - (tailLen n : ℝ) := Nat.cast_sub hkn_le
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hge_half : (n : ℝ) / 2 ≤ ((n - tailLen n : ℕ) : ℝ) := by
    rw [hsubR]; push_cast at hkn_lt; linarith
  have hdiv : (n : ℝ) / (2 * (P.H : ℝ)) ≤ ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hge_half hHpos.le
  linarith

lemma eventually_blkLen_mul_L_add_R0_le {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    ∀ᶠ n in Filter.atTop, ∀ j : ℕ,
      (blkLen P n j : ℝ) * W.L + R0 W ≤ (n : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) := by
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hh_pos : (0 : ℝ) < (P.h : ℝ) := Rat.cast_pos.mpr P.h_pos
  have hgap : (10 : ℝ) < (P.C_int : ℝ) - W.L := by
    linarith [P.hC_int, R0_nonneg W, Nat.cast_nonneg (α := ℝ) (Fintype.card X),
      Nat.cast_nonneg (α := ℝ) (Fintype.card Y)]
  let N₀ : ℕ := Nat.ceil ((W.L + R0 W) / (10 * (P.h : ℝ))) + 1
  filter_upwards [eventually_ge_atTop N₀] with n hn j
  have hblk := blkLen_le_div_add_one P n j
  have h1 : (blkLen P n j : ℝ) * W.L + R0 W ≤
      ((n : ℝ) * (P.h : ℝ) + 1) * W.L + R0 W := by
    have := mul_le_mul_of_nonneg_right hblk W.L_nonneg
    linarith
  have h2 : W.L + R0 W ≤ (n : ℝ) * (P.h : ℝ) * 10 := by
    have hge : (W.L + R0 W) / (10 * (P.h : ℝ)) ≤ (n : ℝ) := by
      have hceil : (W.L + R0 W) / (10 * (P.h : ℝ)) ≤ (N₀ : ℝ) := by
        dsimp only [N₀]
        have := Nat.le_ceil ((W.L + R0 W) / (10 * (P.h : ℝ)))
        push_cast
        linarith
      exact hceil.trans (Nat.cast_le.mpr hn)
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 10 * (P.h : ℝ))).mp hge
    linarith
  have h3 : (n : ℝ) * (P.h : ℝ) * 10 ≤ (n : ℝ) * (P.h : ℝ) * ((P.C_int : ℝ) - W.L) :=
    mul_le_mul_of_nonneg_left hgap.le (mul_nonneg (Nat.cast_nonneg n) hh_pos.le)
  linarith

end ScheduleAndPositivity

/-! ### 2. Sequence Splitting, Remainder Conditional Error, and `DR §2` Master Mass Bound -/

section PrefixSplitAndDR2

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- Take the length-`a` prefix of a length-`b` sequence (`a ≤ b`). -/
def prefTake {a b : ℕ} (hab : a ≤ b) (y : Fin b → Y) : Fin a → Y :=
  fun s => y ⟨s.1, lt_of_lt_of_le s.2 hab⟩

/-- Drop the length-`a` prefix of a length-`b` sequence (`a ≤ b`). -/
def prefDrop {a b : ℕ} (hab : a ≤ b) (y : Fin b → Y) : Fin (b - a) → Y :=
  fun s => y ⟨a + s.1, by omega⟩

/-- Concatenate a length-`a` prefix and a length-`(b - a)` suffix (`a ≤ b`). -/
def prefAppend {a b : ℕ} (hab : a ≤ b) (y₁ : Fin a → Y) (y₂ : Fin (b - a) → Y) : Fin b → Y :=
  fun s => if h : s.1 < a then y₁ ⟨s.1, h⟩ else y₂ ⟨s.1 - a, by omega⟩

/-- Concatenate `y₁ : Fin a → Y` with `y₂ : Fin k → Y` into `Fin (a + k) → Y`. -/
def concatUpTo {a k : ℕ} (y₁ : Fin a → Y) (y₂ : Fin k → Y) : Fin (a + k) → Y :=
  fun u => if h : u.1 < a then y₁ ⟨u.1, h⟩ else y₂ ⟨u.1 - a, by omega⟩

/-- Equivalence `(Fin b → Y) ≃ (Fin a → Y) × (Fin (b - a) → Y)` for `a ≤ b`. -/
def splitEquiv {a b : ℕ} (hab : a ≤ b) :
    (Fin b → Y) ≃ (Fin a → Y) × (Fin (b - a) → Y) where
  toFun y := (prefTake hab y, prefDrop hab y)
  invFun p := prefAppend hab p.1 p.2
  left_inv y := by
    funext s
    dsimp [prefAppend, prefTake, prefDrop]
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨y₁, y₂⟩
    ext s
    · dsimp [prefTake, prefAppend]
      simp [s.2]
    · dsimp [prefDrop, prefAppend]
      have hnot : ¬ (a + s.1 < a) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp only; omega

lemma prod_fin_split {M : Type*} [CommMonoid M] {a b : ℕ} (hab : a ≤ b) (f : Fin b → M) :
    (∏ s : Fin b, f s) =
      (∏ s : Fin a, f ⟨s.1, lt_of_lt_of_le s.2 hab⟩) *
      (∏ s : Fin (b - a), f ⟨a + s.1, by omega⟩) := by
  let e : Fin a ⊕ Fin (b - a) ≃ Fin b :=
    { toFun
        | Sum.inl s => ⟨s.1, lt_of_lt_of_le s.2 hab⟩
        | Sum.inr s => ⟨a + s.1, by omega⟩
      invFun s := if h : s.1 < a then Sum.inl ⟨s.1, h⟩ else Sum.inr ⟨s.1 - a, by omega⟩
      left_inv
        | Sum.inl s => by simp [s.2]
        | Sum.inr s => by
            have hnot : ¬ (a + s.1 < a) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; ext; dsimp only; omega
      right_inv s := by
        dsimp only
        split_ifs with h
        · rfl
        · ext; dsimp only; omega }
  rw [← Equiv.prod_comp e f, Fintype.prod_sum_type]
  rfl

/-- Suffix transition probability from time `a` to `b` (`a ≤ b ≤ n`). -/
noncomputable def segProb (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (i : Fin M) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (y₁ : Fin a → Y) (y₂ : Fin (b - a) → Y) : ℝ :=
  ∏ s : Fin (b - a), W.prob
    (enc.encode ⟨a + s.1, by omega⟩ i (concatUpTo y₁ (trajPref y₂ s)))
    (y₂ s)

omit [Nonempty X] in
lemma segProb_nonneg (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (i : Fin M) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (y₁ : Fin a → Y) (y₂ : Fin (b - a) → Y) :
    0 ≤ segProb W enc i hab hbn y₁ y₂ :=
  Finset.prod_nonneg fun _ _ => W.nonneg _ _

omit [Nonempty X] in
lemma prefixProb_prefAppend (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (i : Fin M) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (y₁ : Fin a → Y) (y₂ : Fin (b - a) → Y) :
    prefixProb W enc i b hbn (prefAppend hab y₁ y₂) =
      prefixProb W enc i a (hab.trans hbn) y₁ * segProb W enc i hab hbn y₁ y₂ := by
  unfold prefixProb segProb
  rw [prod_fin_split hab]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    have hy : prefAppend hab y₁ y₂ ⟨s.1, lt_of_lt_of_le s.2 hab⟩ = y₁ s := by
      dsimp [prefAppend]; simp [s.2]
    have hpref : (fun u : Fin s.1 => prefAppend hab y₁ y₂ ⟨u.1, lt_trans u.2 (lt_of_lt_of_le s.2 hab)⟩) =
        (fun u : Fin s.1 => y₁ ⟨u.1, lt_trans u.2 s.2⟩) := by
      funext u; dsimp [prefAppend]; simp [lt_trans u.2 s.2]
    rw [hy, hpref]
  · refine Finset.prod_congr rfl fun s _ => ?_
    have hy : prefAppend hab y₁ y₂ ⟨a + s.1, by omega⟩ = y₂ s := by
      dsimp [prefAppend]
      have hnot : ¬ (a + s.1 < a) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
    have hpref : (fun u : Fin (a + s.1) => prefAppend hab y₁ y₂ ⟨u.1, lt_trans u.2 (by omega)⟩) =
        concatUpTo y₁ (trajPref y₂ s) := by
      funext u
      dsimp [prefAppend, concatUpTo, trajPref]
    rw [hy, hpref]

/-- Conditional remainder error probability `p_i^{err}(y^t)` given prefix `y : Fin t → Y`. -/
noncomputable def remCondErr (W : DMC X Y) {n M : ℕ} (code : FeedbackCode X Y n M)
    (i : Fin M) (t : ℕ) (ht : t ≤ n) (y : Fin t → Y) : ℝ :=
  ∑ suf : Fin (n - t) → Y,
    if code.dec (prefAppend ht y suf) = i then 0 else segProb W code.enc i ht le_rfl y suf

omit [Nonempty X] in
lemma remCondErr_nonneg (W : DMC X Y) {n M : ℕ} (code : FeedbackCode X Y n M)
    (i : Fin M) (t : ℕ) (ht : t ≤ n) (y : Fin t → Y) :
    0 ≤ remCondErr W code i t ht y := by
  unfold remCondErr
  exact Finset.sum_nonneg fun suf _ => by
    split_ifs
    · exact le_rfl
    · exact segProb_nonneg W code.enc i ht le_rfl y suf

omit [Nonempty X] in
lemma sum_prefixProb_mul_remCondErr (W : DMC X Y) {n M : ℕ} (code : FeedbackCode X Y n M)
    (i : Fin M) (t : ℕ) (ht : t ≤ n) :
    ∑ y : Fin t → Y, prefixProb W code.enc i t ht y * remCondErr W code i t ht y =
      condErr W code i := by
  unfold remCondErr condErr
  rw [← Equiv.sum_comp (splitEquiv ht).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun suf _ => ?_
  change prefixProb W code.enc i t ht y *
      (if code.dec (prefAppend ht y suf) = i then 0 else segProb W code.enc i ht le_rfl y suf) =
    if code.dec (prefAppend ht y suf) = i then 0 else pathProb W code.enc i (prefAppend ht y suf)
  rw [← prefixProb_n_eq_pathProb, prefixProb_prefAppend W code.enc i ht le_rfl y suf]
  split_ifs <;> simp

omit [Nonempty X] in
lemma avgErr_eq_sum_prefix_remCondErr (W : DMC X Y) {n M : ℕ} (code : FeedbackCode X Y n M)
    (t : ℕ) (ht : t ≤ n) :
    (∑ i : Fin M, ∑ y : Fin t → Y,
      (M : ℝ)⁻¹ * prefixProb W code.enc i t ht y * remCondErr W code i t ht y) =
    avgErr W code := by
  unfold avgErr
  rw [div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_prefixProb_mul_remCondErr W code i t ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- High-error pruning exponential margin `((k_n + 1) * (B + e))`. -/
noncomputable def hiErrMargin (W : DMC X Y) {e : ℚ} (_P : DQParams W e) (n : ℕ) : ℝ :=
  ((tailLen n + 1 : ℕ) : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))

/-- High-error pruning total mass upper bound `exp(-4 * e * n + (k_n + 1) * (B + e))`. -/
noncomputable def hiErrBound (W : DMC X Y) {e : ℚ} (P : DQParams W e) (n : ℕ) : ℝ :=
  Real.exp (-4 * (e : ℝ) * (n : ℝ) + hiErrMargin W P n)

lemma hiErrBound_pos (W : DMC X Y) {e : ℚ} (P : DQParams W e) (n : ℕ) :
    0 < hiErrBound W P n :=
  Real.exp_pos _

lemma tendsto_hiErrBound_zero (W : DMC X Y) {e : ℚ} (P : DQParams W e) :
    Tendsto (hiErrBound W P) atTop (nhds 0) := by
  unfold hiErrBound hiErrMargin
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  have hB_nn : 0 ≤ spherePackingReal W (R0 W) + (e : ℝ) :=
    add_nonneg (spherePackingReal_nonneg W (R0 W)) he_pos.le
  have hratio : Tendsto (fun n : ℕ =>
      (((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ)) * (spherePackingReal W (R0 W) + (e : ℝ)))
      atTop (nhds 0) := by
    simpa using tendsto_tailLen_div_n.mul tendsto_const_nhds
  have hlt_2e : ∀ᶠ n in Filter.atTop,
      (((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ)) * (spherePackingReal W (R0 W) + (e : ℝ)) < 2 * (e : ℝ) :=
    hratio.eventually (gt_mem_nhds (by positivity))
  have hexp_lim : Tendsto (fun n : ℕ => Real.exp (-2 * (e : ℝ) * (n : ℝ))) atTop (nhds 0) := by
    have hneg : Tendsto (fun n : ℕ => -2 * (e : ℝ) * (n : ℝ)) atTop atBot := by
      have h1 : Tendsto (fun n : ℕ => (2 * (e : ℝ)) * (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      have h2 := tendsto_neg_atTop_atBot.comp h1
      refine h2.congr fun n => by dsimp only [Function.comp_apply]; ring
    exact Real.tendsto_exp_atBot.comp hneg
  refine squeeze_zero' (Eventually.of_forall fun n => (Real.exp_pos _).le) ?_ hexp_lim
  filter_upwards [hlt_2e, eventually_ge_atTop 1] with n h2e hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul : ((tailLen n + 1 : ℕ) : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ)) <
      2 * (e : ℝ) * (n : ℝ) := by
    have hrew : (((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ)) * (spherePackingReal W (R0 W) + (e : ℝ)) =
        (((tailLen n + 1 : ℕ) : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) / (n : ℝ) := by ring
    rw [hrew, div_lt_iff₀ hn_pos] at h2e
    exact h2e
  exact Real.exp_le_exp.mpr (by linarith)

/-- `DR §2` exponent comparison via `RateChecks.Endpoint.prefix_margin`:
    for any active bin `c` at depth `j ≤ H`, jump count `l ≤ J`, and any time `t ≥ t_j`,
    the `(DR 2)` exponent (even with extra `+ h * C`) plus `q * (B + e)` is at most
    `n * (b + 4 * e) + hiErrMargin`. -/
lemma dr2_exp_prefix_margin {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ)
    {n j l t : ℕ} (hkn : tailLen n ≤ n) (hj : j ≤ P.H) (hl : l ≤ P.J)
    (htj : tBnd P n j ≤ t) (_htn : t ≤ n)
    {c : P.CostIdx j} (hact : P.isExited b j c = false) :
    (n : ℝ) * ((P.costVal c : ℝ) + 4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) +
      ((l + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)) ≤
    (n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n -
      ((n - t : ℕ) : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ)) := by
  have he_nn : (0 : ℝ) ≤ (e : ℝ) := (Rat.cast_pos.mpr P.he_pos).le
  have hHpos : (0 : ℝ) < (P.H : ℝ) := Nat.cast_pos.mpr P.H_pos
  have hh_eq : (P.h : ℝ) = 1 / (P.H : ℝ) := by simp [DQParams.h]
  have hjh_nn : 0 ≤ (j : ℝ) * (P.h : ℝ) := mul_nonneg (Nat.cast_nonneg j) (Rat.cast_nonneg.mpr P.h_pos.le)
  have hjh_le1 : (j : ℝ) * (P.h : ℝ) ≤ 1 := by
    rw [hh_eq, mul_one_div, div_le_one hHpos]
    exact Nat.cast_le.mpr hj
  have hlt_b : (P.costVal c : ℝ) + (1 - (j : ℝ) * (P.h : ℝ)) * (P.B_minus : ℝ) < (b : ℝ) := by
    unfold DQParams.isExited at hact
    simp only [decide_eq_false_iff_not, not_le] at hact
    have hcast : ((P.costVal c + (1 - (j : ℚ) * P.h) * P.B_minus : ℚ) : ℝ) < (b : ℝ) :=
      Rat.cast_lt.mpr hact
    simpa using hcast
  have hd_le : 4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) ≤ 4 * ((e : ℝ) / 10) := by
    have hνR : (P.ν : ℝ) ≤ (e : ℝ) / 10 := by
      have h := Rat.cast_le (K := ℝ).mpr P.hν_le
      simpa using h
    have hν_nn : (0 : ℝ) ≤ (P.ν : ℝ) := (Rat.cast_pos.mpr P.hν_pos).le
    calc 4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ)
        = 4 * ((j : ℝ) * (P.h : ℝ)) * (P.ν : ℝ) := by ring
      _ ≤ 4 * 1 * (P.ν : ℝ) := by nlinarith
      _ ≤ 4 * ((e : ℝ) / 10) := by linarith
  have hg_le : ((l + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) ≤ (e : ℝ) := by
    have hDQ2 : ((P.C_int : ℚ) * ((P.J + 1 : ℕ) : ℚ) * (1 / (P.H : ℚ)) : ℚ) ≤ e := P.hDQ2_a
    have hDQ2R : (P.C_int : ℝ) * ((P.J + 1 : ℕ) : ℝ) * (P.h : ℝ) ≤ (e : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hDQ2
      simpa [DQParams.h] using h
    have hl_le : ((l + 1 : ℕ) : ℝ) ≤ ((P.J + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.succ_le_succ hl)
    have hCh_nn : 0 ≤ (P.h : ℝ) * (P.C_int : ℝ) :=
      mul_nonneg (Rat.cast_nonneg.mpr P.h_pos.le) (Nat.cast_nonneg _)
    calc ((l + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)
        = ((l + 1 : ℕ) : ℝ) * ((P.h : ℝ) * (P.C_int : ℝ)) := by ring
      _ ≤ ((P.J + 1 : ℕ) : ℝ) * ((P.h : ℝ) * (P.C_int : ℝ)) :=
          mul_le_mul_of_nonneg_right hl_le hCh_nn
      _ = (P.C_int : ℝ) * ((P.J + 1 : ℕ) : ℝ) * (P.h : ℝ) := by ring
      _ ≤ (e : ℝ) := hDQ2R
  have hmargin := RateChecks.Endpoint.prefix_margin he_nn hlt_b (sub_nonneg.mpr hjh_le1)
    (by linarith) P.hB_approx hd_le hg_le
  have hq_le : ((n - t : ℕ) : ℝ) ≤ (qRem P n j : ℝ) := by
    unfold qRem
    exact Nat.cast_le.mpr (Nat.sub_le_sub_left htj n)
  have hq_aff := hq_le.trans (qRem_le_affine_tail P hkn hj)
  have hBe_nn : 0 ≤ spherePackingReal W (R0 W) + (e : ℝ) :=
    add_nonneg (spherePackingReal_nonneg W (R0 W)) he_nn
  have hmul_q := mul_le_mul_of_nonneg_right hq_aff hBe_nn
  have hmul_n := mul_le_mul_of_nonneg_left hmargin.le (Nat.cast_nonneg n)
  unfold hiErrMargin
  linarith

/-- `DR §2` DM low-error cardinality cap: at any prefix `y : Fin t → Y` with remaining length
    `q = n - t ≥ N₀`, strictly fewer than `(S - 1) * κ^q` messages have remainder conditional
    error `< exp(-q * (B + e))`. -/
lemma dr_lowErr_card_lt {W : DMC X Y} {e : ℚ} (P : DQParams W e)
    {N₀ : ℕ} (hDM : ∀ j ≥ N₀, ∀ M : ℕ,
      ((P.S_int - 1 : ℕ) : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M)
    {n M t : ℕ} (ht : t ≤ n) (hq : N₀ ≤ n - t)
    (code : FeedbackCode X Y n M) (y : Fin t → Y) :
    letI := Classical.decPred (fun i : Fin M =>
      remCondErr W code i t ht y < Real.exp (-((n - t : ℕ) : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))))
    ((Finset.univ.filter (fun i : Fin M =>
      remCondErr W code i t ht y <
        Real.exp (-((n - t : ℕ) : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))))).card : ℝ) <
    ((P.S_int - 1 : ℕ) : ℝ) * (kappa W) ^ (n - t) := by
  classical
  let q : ℕ := n - t
  let thresh : ℝ := Real.exp (-(q : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ)))
  let low : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => remCondErr W code i t ht y < thresh)
  by_contra hge
  push Not at hge
  have hS1_pos : (0 : ℝ) < ((P.S_int - 1 : ℕ) : ℝ) := by
    have : 0 < P.S_int - 1 := by have := P.hS_ge; omega
    exact Nat.cast_pos.mpr this
  have hlow_posR : (0 : ℝ) < (low.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hS1_pos (pow_pos (kappa_pos W) q)) hge
  have hlow_pos : 0 < low.card := by exact_mod_cast hlow_posR
  let eLow : Fin low.card ≃ low := (Fintype.equivFinOfCardEq (by simp)).symm
  let subEnc : FeedbackEncoder X Y q low.card :=
    ⟨fun s m pref => code.enc.encode ⟨t + s.1, by omega⟩ (eLow m).1 (concatUpTo y pref)⟩
  let subDec : FeedbackDecoder Y q low.card := fun suf =>
    let d := code.dec (prefAppend ht y suf)
    if h : d ∈ low then eLow.symm ⟨d, h⟩ else ⟨0, hlow_pos⟩
  let subCode : FeedbackCode X Y q low.card := ⟨subEnc, subDec⟩
  have hcond_le : ∀ m : Fin low.card, condErr W subCode m ≤ remCondErr W code (eLow m).1 t ht y := by
    intro m
    unfold condErr remCondErr
    refine Finset.sum_le_sum fun suf _ => ?_
    have hpath : pathProb W subCode.enc m suf = segProb W code.enc (eLow m).1 ht le_rfl y suf := rfl
    rw [hpath]
    by_cases hdec : code.dec (prefAppend ht y suf) = (eLow m).1
    · have hmem : code.dec (prefAppend ht y suf) ∈ low := hdec ▸ (eLow m).2
      have hsub_dec : subCode.dec suf = m := by
        dsimp only [subCode, subDec]
        simp only [hmem, ↓reduceDIte]
        have hsub : (⟨code.dec (prefAppend ht y suf), hmem⟩ : low) = eLow m := Subtype.ext hdec
        rw [hsub, Equiv.symm_apply_apply]
      simp [hdec, hsub_dec]
    · simp only [hdec, ↓reduceIte]
      split_ifs
      · exact segProb_nonneg W code.enc (eLow m).1 ht le_rfl y suf
      · exact le_rfl
  have hcond_lt : ∀ m : Fin low.card, condErr W subCode m < thresh := fun m =>
    lt_of_le_of_lt (hcond_le m) (Finset.mem_filter.mp (eLow m).2).2
  have havg_lt : avgErr W subCode < thresh := by
    unfold avgErr
    rw [div_lt_iff₀ hlow_posR]
    have hne : (Finset.univ : Finset (Fin low.card)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hlow_pos⟩⟩
    calc ∑ m : Fin low.card, condErr W subCode m
        < ∑ _m : Fin low.card, thresh := Finset.sum_lt_sum_of_nonempty hne (fun m _ => hcond_lt m)
      _ = thresh * (low.card : ℝ) := by simp [mul_comm]
  have hdm := hDM q hq low.card hge
  have hopt := optAvgErr_le W subCode
  linarith

/-- **Unified `DR §2` Master Mass Bound**:
    Simultaneously captures total active mass (Corollary a), reference-event mass (Corollary b),
    and pair-subweighted mass (Corollary c) with zero double-counting over forced-time tuples. -/
theorem dr_subset_mass_bound {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ)
    {N₀ : ℕ} (hDM : ∀ j ≥ N₀, ∀ M : ℕ,
      ((P.S_int - 1 : ℕ) : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M)
    {n M t : ℕ} (ht : t ≤ n) (hq : N₀ ≤ n - t)
    (code : FeedbackCode X Y n M)
    (hcode : avgErr W code ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))))
    {Times : Type} [Fintype Times]
    (pTime : Times → ℝ) (hpTime_nn : ∀ τ, 0 ≤ pTime τ) (hpTime_sum : ∑ τ : Times, pTime τ = 1)
    (pRef : Times → (Fin t → Y) → ℝ) (hpRef_nn : ∀ τ y, 0 ≤ pRef τ y)
    (muAct : Fin M → Times → (Fin t → Y) → ℝ) (hmu_nn : ∀ i τ y, 0 ≤ muAct i τ y)
    (hDR2 : ∀ i τ y, muAct i τ y ≤ pTime τ * (M : ℝ)⁻¹ * prefixProb W code.enc i t ht y *
      Real.exp ((n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n -
        ((n - t : ℕ) : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))))
    (E : Fin M → Times → (Fin t → Y) → Prop) [∀ i τ y, Decidable (E i τ y)]
    (tau : Times → (Fin t → Y) → ℝ) (htau_nn : ∀ τ y, 0 ≤ tau τ y)
    (hE_cap : ∀ i τ y, E i τ y → muAct i τ y ≤ tau τ y * ((kappa W) ^ (n - t))⁻¹ * pRef τ y) :
    (∑ i : Fin M, ∑ τ : Times, ∑ y : Fin t → Y, if E i τ y then muAct i τ y else 0) ≤
      (P.S_int : ℝ) * (∑ τ : Times, ∑ y : Fin t → Y, tau τ y * pRef τ y) + hiErrBound W P n := by
  classical
  let q : ℕ := n - t
  let thresh : ℝ := Real.exp (-(q : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ)))
  let isHi : Fin M → (Fin t → Y) → Prop := fun i y => thresh ≤ remCondErr W code i t ht y
  have hsplit : ∀ (i : Fin M) (τ : Times) (y : Fin t → Y),
      (if E i τ y then muAct i τ y else 0) ≤
      (if ¬ isHi i y ∧ E i τ y then muAct i τ y else 0) +
      (if isHi i y then muAct i τ y else 0) := by
    intro i τ y
    by_cases hhi : isHi i y <;> by_cases hE : E i τ y <;> simp [hhi, hE, hmu_nn i τ y]
  have htot :
      (∑ i : Fin M, ∑ τ : Times, ∑ y : Fin t → Y, if E i τ y then muAct i τ y else 0) ≤
      (∑ i : Fin M, ∑ τ : Times, ∑ y : Fin t → Y, if ¬ isHi i y ∧ E i τ y then muAct i τ y else 0) +
      (∑ i : Fin M, ∑ τ : Times, ∑ y : Fin t → Y, if isHi i y then muAct i τ y else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => hsplit i τ y
  -- High-error part: bounded by `hiErrBound W P n`
  have hHi_part :
      (∑ i : Fin M, ∑ τ : Times, ∑ y : Fin t → Y, if isHi i y then muAct i τ y else 0) ≤
      hiErrBound W P n := by
    have hpt : ∀ (i : Fin M) (τ : Times) (y : Fin t → Y),
        (if isHi i y then muAct i τ y else 0) ≤
        pTime τ * ((M : ℝ)⁻¹ * prefixProb W code.enc i t ht y * remCondErr W code i t ht y) *
          Real.exp ((n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n) := by
      intro i τ y
      split_ifs with hhi
      · have h1_le : 1 ≤ Real.exp ((q : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) *
            remCondErr W code i t ht y := by
          have hpos : 0 < Real.exp ((q : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) := Real.exp_pos _
          have hmul := mul_le_mul_of_nonneg_left hhi hpos.le
          dsimp only [thresh] at hmul
          rw [← Real.exp_add] at hmul
          have hz : (q : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ)) +
              -(q : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ)) = 0 := by ring
          rw [hz, Real.exp_zero] at hmul
          exact hmul
        calc muAct i τ y
            ≤ muAct i τ y * (Real.exp ((q : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) *
                remCondErr W code i t ht y) := by
                have := mul_le_mul_of_nonneg_left h1_le (hmu_nn i τ y)
                linarith
          _ ≤ (pTime τ * (M : ℝ)⁻¹ * prefixProb W code.enc i t ht y *
                Real.exp ((n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n -
                  (q : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ)))) *
                (Real.exp ((q : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) *
                  remCondErr W code i t ht y) := by
                apply mul_le_mul_of_nonneg_right (hDR2 i τ y)
                exact mul_nonneg (Real.exp_pos _).le (remCondErr_nonneg W code i t ht y)
          _ = pTime τ * ((M : ℝ)⁻¹ * prefixProb W code.enc i t ht y * remCondErr W code i t ht y) *
                (Real.exp ((n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n -
                  (q : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) *
                 Real.exp ((q : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ)))) := by ring
          _ = pTime τ * ((M : ℝ)⁻¹ * prefixProb W code.enc i t ht y * remCondErr W code i t ht y) *
                Real.exp ((n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n) := by
                rw [← Real.exp_add]; congr 2; ring
      · exact mul_nonneg (mul_nonneg (hpTime_nn τ)
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
            (prefixProb_nonneg W code.enc i t ht y)) (remCondErr_nonneg W code i t ht y)))
          (Real.exp_pos _).le
    calc (∑ i : Fin M, ∑ τ : Times, ∑ y : Fin t → Y, if isHi i y then muAct i τ y else 0)
        ≤ ∑ i : Fin M, ∑ τ : Times, ∑ y : Fin t → Y,
            pTime τ * ((M : ℝ)⁻¹ * prefixProb W code.enc i t ht y * remCondErr W code i t ht y) *
              Real.exp ((n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun y _ => hpt i τ y
      _ = (∑ τ : Times, pTime τ) *
          (∑ i : Fin M, ∑ y : Fin t → Y,
            (M : ℝ)⁻¹ * prefixProb W code.enc i t ht y * remCondErr W code i t ht y) *
          Real.exp ((n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n) := by
          simp_rw [← Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
      _ = avgErr W code * Real.exp ((n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n) := by
          rw [hpTime_sum, one_mul, avgErr_eq_sum_prefix_remCondErr W code t ht]
      _ ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) *
          Real.exp ((n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n) :=
          mul_le_mul_of_nonneg_right hcode (Real.exp_pos _).le
      _ = hiErrBound W P n := by
          unfold hiErrBound
          rw [← Real.exp_add]
          congr 1; ring
  -- Low-error part: bounded by `P.S_int * ∑ τ, ∑ y, tau τ y * pRef τ y`
  have hLow_part :
      (∑ i : Fin M, ∑ τ : Times, ∑ y : Fin t → Y, if ¬ isHi i y ∧ E i τ y then muAct i τ y else 0) ≤
      (P.S_int : ℝ) * (∑ τ : Times, ∑ y : Fin t → Y, tau τ y * pRef τ y) := by
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    let lowY : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => remCondErr W code i t ht y < thresh)
    have hcap_y : (∑ i : Fin M, if ¬ isHi i y ∧ E i τ y then muAct i τ y else 0) ≤
        (lowY.card : ℝ) * (tau τ y * ((kappa W) ^ q)⁻¹ * pRef τ y) := by
      have hterm : ∀ i : Fin M,
          (if ¬ isHi i y ∧ E i τ y then muAct i τ y else 0) ≤
          if i ∈ lowY then tau τ y * ((kappa W) ^ q)⁻¹ * pRef τ y else 0 := by
        intro i
        have hiff : ¬ isHi i y ↔ i ∈ lowY := by
          simp [isHi, lowY]
        by_cases h1 : ¬ isHi i y
        · have hm : i ∈ lowY := hiff.mp h1
          by_cases h2 : E i τ y
          · simp only [h1, h2, ↓reduceIte, hm]
            exact hE_cap i τ y h2
          · simp only [h1, h2, and_false, ↓reduceIte, hm]
            exact mul_nonneg (mul_nonneg (htau_nn τ y) (inv_nonneg.mpr (pow_nonneg (kappa_pos W).le q)))
              (hpRef_nn τ y)
        · have hnm : i ∉ lowY := mt hiff.mpr h1
          simp [h1, hnm]
      calc (∑ i : Fin M, if ¬ isHi i y ∧ E i τ y then muAct i τ y else 0)
          ≤ ∑ i : Fin M, if i ∈ lowY then tau τ y * ((kappa W) ^ q)⁻¹ * pRef τ y else 0 :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (lowY.card : ℝ) * (tau τ y * ((kappa W) ^ q)⁻¹ * pRef τ y) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hcard_lt := dr_lowErr_card_lt P hDM ht hq code y
    have hcard_le : (lowY.card : ℝ) ≤ (P.S_int : ℝ) * (kappa W) ^ q := by
      have hS_le : ((P.S_int - 1 : ℕ) : ℝ) ≤ (P.S_int : ℝ) := Nat.cast_le.mpr (Nat.sub_le P.S_int 1)
      have h1 : ((P.S_int - 1 : ℕ) : ℝ) * (kappa W) ^ q ≤ (P.S_int : ℝ) * (kappa W) ^ q :=
        mul_le_mul_of_nonneg_right hS_le (pow_nonneg (kappa_pos W).le q)
      exact (le_of_lt hcard_lt).trans h1
    have hcoeff_nn : 0 ≤ tau τ y * ((kappa W) ^ q)⁻¹ * pRef τ y :=
      mul_nonneg (mul_nonneg (htau_nn τ y) (inv_nonneg.mpr (pow_nonneg (kappa_pos W).le q))) (hpRef_nn τ y)
    calc (∑ i : Fin M, if ¬ isHi i y ∧ E i τ y then muAct i τ y else 0)
        ≤ (lowY.card : ℝ) * (tau τ y * ((kappa W) ^ q)⁻¹ * pRef τ y) := hcap_y
      _ ≤ ((P.S_int : ℝ) * (kappa W) ^ q) * (tau τ y * ((kappa W) ^ q)⁻¹ * pRef τ y) :=
          mul_le_mul_of_nonneg_right hcard_le hcoeff_nn
      _ = (P.S_int : ℝ) * (tau τ y * pRef τ y) := by
          have hkp : (kappa W) ^ q ≠ 0 := (pow_pos (kappa_pos W) q).ne'
          field_simp [hkp]
  linarith

/-- Auxiliary node state at depth `j` for blocklength `n`. -/
structure DRState {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n j : ℕ) where
  Times : Type
  [fintypeTimes : Fintype Times]
  pTime : Times → ℝ
  pTime_nonneg : ∀ τ, 0 ≤ pTime τ
  pTime_sum : ∑ τ : Times, pTime τ = 1
  pRef : Times → (Fin (tBnd P n j) → Y) → ℝ
  pRef_nonneg : ∀ τ y, 0 ≤ pRef τ y
  pRef_sum : ∑ τ : Times, ∑ y : Fin (tBnd P n j) → Y, pRef τ y = 1
  mu : Fin (exactMsgCount n (R0 W)) → Times → (Fin (tBnd P n j) → Y) → ℝ
  mu_nonneg : ∀ i τ y, 0 ≤ mu i τ y
  label : Fin (exactMsgCount n (R0 W)) → Times → (Fin (tBnd P n j) → Y) → P.CostIdx j

/-- Incoming bin mass `s_{π, c}` of a `DRState`. -/
noncomputable def DRState.binMass {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n j : ℕ}
    (st : DRState P n j) (c : P.CostIdx j) : ℝ :=
  letI := st.fintypeTimes
  ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times, ∑ y : Fin (tBnd P n j) → Y,
    if st.label i τ y = c then st.mu i τ y else 0

/-- Active mass retention after `DQ` (3) exit pruning. -/
noncomputable def DRState.muAct {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n j : ℕ}
    (st : DRState P n j) (b : ℚ) (i : Fin (exactMsgCount n (R0 W)))
    (τ : st.Times) (y : Fin (tBnd P n j) → Y) : ℝ :=
  if P.isExited b j (st.label i τ y) then 0 else st.mu i τ y

lemma DRState.muAct_nonneg {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n j : ℕ}
    (st : DRState P n j) (b : ℚ) (i : Fin (exactMsgCount n (R0 W)))
    (τ : st.Times) (y : Fin (tBnd P n j) → Y) :
    0 ≤ st.muAct b i τ y := by
  unfold DRState.muAct
  split_ifs
  · exact le_rfl
  · exact st.mu_nonneg i τ y

lemma DRState.muAct_le_mu {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n j : ℕ}
    (st : DRState P n j) (b : ℚ) (i : Fin (exactMsgCount n (R0 W)))
    (τ : st.Times) (y : Fin (tBnd P n j) → Y) :
    st.muAct b i τ y ≤ st.mu i τ y := by
  unfold DRState.muAct
  split_ifs
  · exact st.mu_nonneg i τ y
  · exact le_rfl

lemma DRState.sum_activeCoeff_binMass {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n j : ℕ}
    (st : DRState P n j) (b : ℚ) :
    letI := st.fintypeTimes
    (∑ c : P.CostIdx j, (P.activeCoeff b j c : ℝ) * st.binMass c) =
      ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times, ∑ y : Fin (tBnd P n j) → Y,
        st.muAct b i τ y := by
  let _ := st.fintypeTimes
  unfold DRState.binMass DRState.muAct DQParams.activeCoeff
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (st.label i τ y)]
  · simp only [↓reduceIte]
    split_ifs <;> simp
  · intro c _ hne
    have hne' : st.label i τ y ≠ c := hne.symm
    simp [hne']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Inductive invariant `DRInv` (`DR` (1) & (2) with zero excess slack for large `n`). -/
structure DRInv {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n j : ℕ}
    (hj : j ≤ P.H) (l : ℕ) (code : FeedbackCode X Y n (exactMsgCount n (R0 W)))
    (st : DRState P n j) : Prop where
  dr1 : ∀ i τ y, st.mu i τ y ≤ ((kappa W) ^ (qRem P n j))⁻¹ * st.pRef τ y
  dr2 : ∀ i τ y, st.mu i τ y ≤
    st.pTime τ * (exactMsgCount n (R0 W) : ℝ)⁻¹ *
      prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n hj) y *
      Real.exp ((n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
        4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) +
        (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)))

/-- Boundary active-mass bound (`DR §2` Corollary a) directly from `DRInv`. -/
lemma drInv_active_mass_le {W : DMC X Y} {e : ℚ} {P : DQParams W e} (b : ℚ)
    {N₀ : ℕ} (hDM : ∀ j ≥ N₀, ∀ M : ℕ,
      ((P.S_int - 1 : ℕ) : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M)
    {n j l : ℕ} (hkn : tailLen n ≤ n) (hN₀ : N₀ ≤ tailLen n)
    (hj : j ≤ P.H) (hl : l ≤ P.J)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W)))
    (hcode : avgErr W code ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))))
    {st : DRState P n j} (hinv : DRInv hj l code st) :
    letI := st.fintypeTimes
    (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times, ∑ y : Fin (tBnd P n j) → Y,
      st.muAct b i τ y) ≤ (P.S_int : ℝ) + hiErrBound W P n := by
  let _ := st.fintypeTimes
  have hq : N₀ ≤ n - tBnd P n j := hN₀.trans (tailLen_le_qRem P hkn hj)
  have hDR2_act : ∀ i τ y, st.muAct b i τ y ≤
      st.pTime τ * (exactMsgCount n (R0 W) : ℝ)⁻¹ *
        prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n hj) y *
        Real.exp ((n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n -
          ((n - tBnd P n j : ℕ) : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) := by
    intro i τ y
    unfold DRState.muAct
    split_ifs with hex
    · exact mul_nonneg (mul_nonneg (mul_nonneg (st.pTime_nonneg τ)
        (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (prefixProb_nonneg W code.enc i (tBnd P n j) (tBnd_le_n P n hj) y)) (Real.exp_pos _).le
    · have hex_false : P.isExited b j (st.label i τ y) = false := Bool.eq_false_iff.mpr hex
      have hmargin := dr2_exp_prefix_margin P b hkn hj hl le_rfl (tBnd_le_n P n hj) hex_false
      have hl_le : (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) ≤
          ((l + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) := by
        have hCh : 0 ≤ (P.h : ℝ) * (P.C_int : ℝ) :=
          mul_nonneg (Rat.cast_nonneg.mpr P.h_pos.le) (Nat.cast_nonneg _)
        have h1 : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have hexp_le : (n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
            4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)) ≤
          (n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n -
            ((n - tBnd P n j : ℕ) : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left (by linarith :
          (P.costVal (st.label i τ y) : ℝ) + 4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) +
            (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) ≤
          (P.costVal (st.label i τ y) : ℝ) + 4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) +
            ((l + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)) (Nat.cast_nonneg n)
        exact hmul.trans hmargin
      refine (hinv.dr2 i τ y).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
        (mul_nonneg (mul_nonneg (st.pTime_nonneg τ) (inv_nonneg.mpr (Nat.cast_nonneg _)))
          (prefixProb_nonneg W code.enc i (tBnd P n j) (tBnd_le_n P n hj) y))
  have hbound := dr_subset_mass_bound P b hDM (tBnd_le_n P n hj) hq code hcode
    st.pTime st.pTime_nonneg st.pTime_sum st.pRef st.pRef_nonneg
    (st.muAct b) (st.muAct_nonneg b) hDR2_act
    (fun _ _ _ => True) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun i τ y _ => by
      rw [one_mul]
      exact (st.muAct_le_mu b i τ y).trans (hinv.dr1 i τ y))
  simpa [st.pRef_sum] using hbound

end PrefixSplitAndDR2

/-! ### 3. Compactness Bypass (`Catch #5`) and `DR §3` Ordinary Extension & Allocation Extraction -/

section CompactnessAndDR3

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- Continuous discrepancy functional `ψ_Q(u)` whose zero set on `Δ(X)` is exactly `Π_*` (Catch #5). -/
noncomputable def psiQ (W : DMC X Y) (Q : Simplex Y) (u : X → ℝ) : ℝ :=
  (∑ x : X, u x * Real.log (kappa W * rowSuppMass W Q x)) +
  (∑ y : Y, |Q y - ∑ x : X, u x * tiltedKernel W Q x y|)

private lemma continuous_sum_local {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b t hb ih =>
    have hfun : (fun a => ∑ x ∈ insert b t, f x a) = fun a => f b a + ∑ x ∈ t, f x a := by
      funext a; exact Finset.sum_insert hb
    rw [hfun]
    exact (hf b (Finset.mem_insert_self b t)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma tendsto_sum_local {α β : Type*} {l : Filter α}
    (s : Finset β) (f : β → α → ℝ) (c : β → ℝ)
    (hf : ∀ b ∈ s, Tendsto (f b) l (nhds (c b))) :
    Tendsto (fun a => ∑ b ∈ s, f b a) l (nhds (∑ b ∈ s, c b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b t hb ih =>
    have hfun : (fun a => ∑ x ∈ insert b t, f x a) = fun a => f b a + ∑ x ∈ t, f x a := by
      funext a; exact Finset.sum_insert hb
    rw [hfun, Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma continuous_psiQ (W : DMC X Y) (Q : Simplex Y) : Continuous (psiQ W Q) := by
  unfold psiQ
  refine Continuous.add ?_ ?_
  · exact continuous_sum_local Finset.univ
      (fun x (u : X → ℝ) => u x * Real.log (kappa W * rowSuppMass W Q x))
      fun x _ => (continuous_apply x).mul continuous_const
  · exact continuous_sum_local Finset.univ
      (fun y (u : X → ℝ) => |Q y - ∑ x : X, u x * tiltedKernel W Q x y|)
      fun y _ => (continuous_const.sub (continuous_sum_local Finset.univ
        (fun x (u : X → ℝ) => u x * tiltedKernel W Q x y)
        fun x _ => (continuous_apply x).mul continuous_const)).abs

lemma psiQ_nonneg (W : DMC X Y) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) (U : Simplex X) :
    0 ≤ psiQ W Q U := by
  unfold psiQ
  refine add_nonneg (Finset.sum_nonneg fun x _ => ?_) (Finset.sum_nonneg fun y _ => abs_nonneg _)
  have hge1 : 1 ≤ kappa W * rowSuppMass W Q x := by
    have hx := hQ x
    have hκ : 0 < kappa W := kappa_pos W
    have hmul := mul_le_mul_of_nonneg_left hx hκ.le
    rw [mul_one_div_cancel hκ.ne'] at hmul
    exact hmul
  exact mul_nonneg (U.nonneg x) (Real.log_nonneg hge1)

/-- Exact zero-set characterization for `ψ_Q` on `Δ(X)` when `Q` is strictly positive on `Y_*`. -/
lemma psiQ_eq_zero_iff (W : DMC X Y) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (hQpos : ∀ y ∈ activeOptimalOutputs W, 0 < Q y) (U : Simplex X) :
    psiQ W Q U = 0 ↔ U ∈ coreBalancedInputs W := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hge1 : ∀ x : X, 1 ≤ kappa W * rowSuppMass W Q x := by
    intro x
    have hmul := mul_le_mul_of_nonneg_left (hQ x) hκ_pos.le
    rwa [mul_one_div_cancel hκ_pos.ne'] at hmul
  constructor
  · intro hpsi
    have h1_nn : 0 ≤ ∑ x : X, U x * Real.log (kappa W * rowSuppMass W Q x) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (U.nonneg x) (Real.log_nonneg (hge1 x))
    have h2_nn : 0 ≤ ∑ y : Y, |Q y - ∑ x : X, U x * tiltedKernel W Q x y| :=
      Finset.sum_nonneg fun y _ => abs_nonneg _
    have h1_zero : ∑ x : X, U x * Real.log (kappa W * rowSuppMass W Q x) = 0 := by
      unfold psiQ at hpsi; linarith
    have h2_zero : ∑ y : Y, |Q y - ∑ x : X, U x * tiltedKernel W Q x y| = 0 := by
      unfold psiQ at hpsi; linarith
    have hrow : ∀ x : X, 0 < U x → rowSuppMass W Q x = 1 / kappa W := by
      intro x hx
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ =>
        mul_nonneg (U.nonneg x') (Real.log_nonneg (hge1 x')))).mp h1_zero x (Finset.mem_univ x)
      rcases mul_eq_zero.mp hterm with hUx0 | hlog0
      · linarith
      · have hpos : 0 < kappa W * rowSuppMass W Q x := lt_of_lt_of_le one_pos (hge1 x)
        have heq1 : kappa W * rowSuppMass W Q x = 1 := by
          have := Real.exp_log hpos
          rw [hlog0, Real.exp_zero] at this
          exact this.symm
        field_simp [hκ_pos.ne']
        linarith
    intro y hy
    have hQeq : Q y = ∑ x : X, U x * tiltedKernel W Q x y := by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => abs_nonneg _)).mp h2_zero y
        (Finset.mem_univ y)
      rw [abs_eq_zero] at hterm
      linarith
    have hsum_eq : ∑ x : X, U x * tiltedKernel W Q x y = kappa W * Q y * colLoad W U y := by
      unfold colLoad tiltedKernel
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases eq_or_lt_of_le (U.nonneg x) with hUx0 | hUxpos
      · rw [← hUx0]; split_ifs <;> simp
      · rw [hrow x hUxpos]
        split_ifs
        · field_simp [hκ_pos.ne']
        · simp
    rw [hsum_eq] at hQeq
    have hQy_pos : 0 < Q y := hQpos y hy
    field_simp [hκ_pos.ne']
    nlinarith
  · intro hU
    have hsup : U ∈ supportOptInputs W := coreBalancedInputs_subset_supportOptInputs W hU
    unfold psiQ
    have h1 : ∑ x : X, U x * Real.log (kappa W * rowSuppMass W Q x) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases eq_or_lt_of_le (U.nonneg x) with hUx0 | hUxpos
      · simp [← hUx0]
      · rw [hsup x hUxpos Q hQ, mul_one_div_cancel hκ_pos.ne', Real.log_one, mul_zero]
    have h2 : ∑ y : Y, |Q y - ∑ x : X, U x * tiltedKernel W Q x y| = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      have hsum_eq : ∑ x : X, U x * tiltedKernel W Q x y = kappa W * Q y * colLoad W U y := by
        unfold colLoad tiltedKernel
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rcases eq_or_lt_of_le (U.nonneg x) with hUx0 | hUxpos
        · rw [← hUx0]; split_ifs <;> simp
        · rw [hsup x hUxpos Q hQ]
          split_ifs
          · field_simp [hκ_pos.ne']
          · simp
      rw [hsum_eq, abs_eq_zero]
      by_cases hy : y ∈ activeOptimalOutputs W
      · rw [hU y hy]
        field_simp [hκ_pos.ne']
        ring
      · have hQy0 : Q y = 0 := optOutput_eq_zero_of_not_mem_activeOptimalOutputs W hQ hy
        simp [hQy0]
    rw [h1, h2, add_zero]

/-- Compact vector set representing `coreBalancedInputs W` (`Π_*`). -/
def coreBalancedSet (W : DMC X Y) : Set (X → ℝ) :=
  { u | (∀ x, 0 ≤ u x) ∧ (∑ x : X, u x = 1) ∧
    ∀ y ∈ activeOptimalOutputs W, colLoad W u y ≤ 1 / kappa W }

lemma isCompact_coreBalancedSet (W : DMC X Y) : IsCompact (coreBalancedSet W) := by
  classical
  have hEq : coreBalancedSet W =
      { u : X → ℝ | (∀ x, 0 ≤ u x) ∧ ∑ x : X, u x = 1 } ∩
      ⋂ y ∈ activeOptimalOutputs W, { u : X → ℝ | colLoad W u y ≤ 1 / kappa W } := by
    ext u; simp [coreBalancedSet, and_assoc]
  rw [hEq]
  refine isCompact_simplexSet.inter_right (isClosed_biInter fun y _ => ?_)
  have hcont : Continuous (fun u : X → ℝ => colLoad W u y) := by
    unfold colLoad
    refine continuous_sum_local Finset.univ
      (fun x (u : X → ℝ) => if 0 < W.prob x y then u x else 0) fun x _ => ?_
    split_ifs
    · exact continuous_apply x
    · exact continuous_const
  exact isClosed_le hcont continuous_const

lemma coreBalancedSet_nonempty (W : DMC X Y) : (coreBalancedSet W).Nonempty := by
  obtain ⟨U, hU⟩ := coreBalancedInputs_nonempty W
  exact ⟨U.val, U.nonneg, U.sum_eq_one, fun y hy => le_of_eq (hU y hy)⟩

lemma exists_projCore (W : DMC X Y) (U : Simplex X) :
    ∃ u ∈ coreBalancedSet W, ∀ u' ∈ coreBalancedSet W,
      ∑ x : X, |U x - u x| ≤ ∑ x : X, |U x - u' x| := by
  have hcont : Continuous (fun u : X → ℝ => ∑ x : X, |U x - u x|) :=
    continuous_sum_local Finset.univ (fun x (u : X → ℝ) => |U x - u x|)
      fun x _ => (continuous_const.sub (continuous_apply x)).abs
  obtain ⟨u, hu_mem, hu_min⟩ :=
    (isCompact_coreBalancedSet W).exists_isMinOn (coreBalancedSet_nonempty W) hcont.continuousOn
  exact ⟨u, hu_mem, fun u' hu' => hu_min hu'⟩

/-- Canonical `ℓ₁`-nearest point `projCore W U ∈ coreBalancedInputs W`. -/
noncomputable def projCore (W : DMC X Y) (U : Simplex X) : Simplex X where
  val := Classical.choose (exists_projCore W U)
  nonneg := (Classical.choose_spec (exists_projCore W U)).1.1
  sum_eq_one := (Classical.choose_spec (exists_projCore W U)).1.2.1

lemma projCore_mem (W : DMC X Y) (U : Simplex X) :
    projCore W U ∈ coreBalancedInputs W := by
  rw [mem_coreBalancedInputs_iff_le]
  exact (Classical.choose_spec (exists_projCore W U)).1.2.2

lemma l1Dist_projCore_le (W : DMC X Y) (U : Simplex X) {U' : Simplex X}
    (hU' : U' ∈ coreBalancedInputs W) :
    ∑ x : X, |U x - projCore W U x| ≤ ∑ x : X, |U x - U' x| :=
  (Classical.choose_spec (exists_projCore W U)).2 U'.val
    ⟨U'.nonneg, U'.sum_eq_one, fun y hy => le_of_eq (hU' y hy)⟩

/-- **Catch #5 (Compactness bypass)**: for fixed `Q ∈ 𝒬` strictly positive on `Y_*`,
    `ψ_Q(U) → 0` uniformly forces `∑_x |U x - projCore W U x| → 0`. -/
lemma psiQ_small_implies_projCore_close (W : DMC X Y) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (hQpos : ∀ y ∈ activeOptimalOutputs W, 0 < Q y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : Simplex X,
      psiQ W Q U < δ → ∑ x : X, |U x - projCore W U x| < ε := by
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ U : Simplex X,
      psiQ W Q U < 1 / ((k : ℝ) + 1) ∧ ε ≤ ∑ x : X, |U x - projCore W U x| := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact hno (1 / ((k : ℝ) + 1)) hk
  choose U hU_psi hU_dist using hex
  have hcomp : IsCompact { u : X → ℝ | (∀ x, 0 ≤ u x) ∧ ∑ x : X, u x = 1 } := isCompact_simplexSet
  obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (x := fun k => (U k).val) (fun k => ⟨(U k).nonneg, (U k).sum_eq_one⟩)
  let U₀ : Simplex X := ⟨u₀, hu₀_mem.1, hu₀_mem.2⟩
  have hpsi_tend : Tendsto (fun k => psiQ W Q (U (φ k))) atTop (nhds (psiQ W Q U₀)) :=
    (continuous_psiQ W Q).continuousAt.tendsto.comp hφ_tend
  have hpsi_zero : psiQ W Q U₀ = 0 := by
    apply le_antisymm _ (psiQ_nonneg W hQ U₀)
    have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) := by
      have hsub : Tendsto (fun k : ℕ => (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hsub
    exact le_of_tendsto_of_tendsto hpsi_tend hzero (Eventually.of_forall fun k => (hU_psi (φ k)).le)
  have hU₀_mem : U₀ ∈ coreBalancedInputs W := (psiQ_eq_zero_iff W hQ hQpos U₀).mp hpsi_zero
  have hdist_tend : Tendsto (fun k => ∑ x : X, |U (φ k) x - U₀ x|) atTop (nhds 0) := by
    have hcoord : ∀ x : X, Tendsto (fun k => |U (φ k) x - U₀ x|) atTop (nhds 0) := by
      intro x
      have hx : Tendsto (fun k => U (φ k) x) atTop (nhds (U₀ x)) :=
        (continuous_apply x).continuousAt.tendsto.comp hφ_tend
      have hsub := (hx.sub (tendsto_const_nhds (x := U₀ x))).abs
      simpa using hsub
    simpa using tendsto_sum_local Finset.univ (fun x k => |U (φ k) x - U₀ x|) (fun _ => 0)
      (fun x _ => hcoord x)
  have hev : ∀ᶠ k in atTop, ∑ x : X, |U (φ k) x - U₀ x| < ε :=
    hdist_tend.eventually (gt_mem_nhds hε)
  obtain ⟨k, hk⟩ := hev.exists
  have hle := (hU_dist (φ k)).trans (l1Dist_projCore_le W (U (φ k)) hU₀_mem)
  linarith

/-- Grid-uniform version of `psiQ_small_implies_projCore_close` over all `q : Fin P.gridSize`. -/
lemma exists_delta_projCore_grid {W : DMC X Y} {e : ℚ} (P : DQParams W e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : Fin P.gridSize) (U : Simplex X),
      psiQ W (P.gridQ q).toSimplex U < δ → ∑ x : X, |U x - projCore W U x| < ε := by
  have hex : ∀ q : Fin P.gridSize, ∃ δ : ℝ, 0 < δ ∧ ∀ U : Simplex X,
      psiQ W (P.gridQ q).toSimplex U < δ → ∑ x : X, |U x - projCore W U x| < ε := by
    intro q
    exact psiQ_small_implies_projCore_close W (P.hGrid_QSet q)
      (fun y hy => Rat.cast_pos.mpr (P.hGrid_pos_YStar q y hy)) hε
  choose δf hδf_pos hδf_imp using hex
  have hne : (Finset.univ : Finset (Fin P.gridSize)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, P.hGrid_pos⟩⟩
  refine ⟨Finset.univ.inf' hne δf, (Finset.lt_inf'_iff hne).mpr fun q _ => hδf_pos q, ?_⟩
  intro q U hlt
  exact hδf_imp q U (lt_of_lt_of_le hlt (Finset.inf'_le δf (Finset.mem_univ q)))

/-- Block tolerance `N^{-1/4} = 1 / √(√N)`. -/
noncomputable def drTol (N : ℕ) : ℝ :=
  1 / Real.sqrt (Real.sqrt (N : ℝ))

lemma drTol_pos {N : ℕ} (hN : 0 < N) : 0 < drTol N := by
  unfold drTol
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs1 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN'
  have hs2 : 0 < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr hs1
  positivity

lemma drTol_chebyshev_simp {N : ℕ} (hN : 0 < N) :
    (N : ℝ) / ((N : ℝ) * drTol N) ^ 2 = 1 / Real.sqrt (N : ℝ) := by
  unfold drTol
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs1 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN'
  have hs2 : 0 < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr hs1
  have hsq2 : (Real.sqrt (Real.sqrt (N : ℝ))) ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt hs1.le
  have hsq1 : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN'.le
  field_simp [hN'.ne', hs1.ne', hs2.ne']
  rw [hsq2, ← sq, hsq1]

lemma mul_drTol_ge_sqrt {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (N : ℝ) ≤ (N : ℝ) * drTol N := by
  unfold drTol
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs1_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt zero_le_one (by linarith)]
    linarith
  have hs2_pos : 0 < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hs2_le : Real.sqrt (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  rw [mul_one_div, le_div_iff₀ hs2_pos]
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (by linarith)
  calc Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ))
      ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_left hs2_le (by linarith)
    _ = (N : ℝ) := hsq

lemma drTol_antitone {N₁ N₂ : ℕ} (h1 : 0 < N₁) (hle : N₁ ≤ N₂) :
    drTol N₂ ≤ drTol N₁ := by
  unfold drTol
  have h1' : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr h1
  have hs1 : 0 < Real.sqrt (Real.sqrt (N₁ : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1')
  apply one_div_le_one_div_of_le hs1
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Nat.cast_le.mpr hle))

lemma tendsto_drTol_real_atTop :
    Tendsto (fun x : ℝ => 1 / Real.sqrt (Real.sqrt x)) atTop (nhds 0) := by
  have hs1 : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr (fun x => (Real.sqrt_eq_rpow x).symm)
  have hs2 : Tendsto (fun x : ℝ => Real.sqrt (Real.sqrt x)) atTop atTop := hs1.comp hs1
  exact tendsto_const_nhds.div_atTop hs2

/-- Encoded input at step `s` within block `j` (`t_j + s`). -/
def blkInput {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (yblk : Fin (blkLen P n j) → Y)
    (s : Fin (blkLen P n j)) : X :=
  have hstep : tBnd P n j + s.1 < n := by
    have h1 := tBnd_le_n P n hj
    have h2 : tBnd P n j ≤ tBnd P n (j + 1) := tBnd_mono P n (Nat.le_succ j)
    have hs := s.2
    unfold blkLen at hs
    omega
  code.enc.encode ⟨tBnd P n j + s.1, hstep⟩ i (concatUpTo y (trajPref yblk s))

/-- Causal per-step tilted transition kernel on block `j`. -/
noncomputable def blkStepProb {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    (Q : Simplex Y) (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y)
    (s : Fin (blkLen P n j)) (pref : Fin s.1 → Y) (a : Y) : ℝ :=
  have hstep : tBnd P n j + s.1 < n := by
    have h1 := tBnd_le_n P n hj
    have h2 : tBnd P n j ≤ tBnd P n (j + 1) := tBnd_mono P n (Nat.le_succ j)
    have hs := s.2
    unfold blkLen at hs
    omega
  tiltedKernel W Q (code.enc.encode ⟨tBnd P n j + s.1, hstep⟩ i (concatUpTo y pref)) a

/-- Tilted block transition probability `∏_{s < N_j} V_{Q, X_s}(yblk_s)`. -/
noncomputable def blkTiltedProb {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    (Q : Simplex Y) (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (yblk : Fin (blkLen P n j) → Y) : ℝ :=
  causalProb (blkStepProb Q code j hj i y) yblk

lemma blkStepProb_nonneg {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (s : Fin (blkLen P n j)) (pref : Fin s.1 → Y) (a : Y) :
    0 ≤ blkStepProb Q code j hj i y s pref a :=
  (tiltedSimplex W hQ _).nonneg a

lemma blkStepProb_sum_one {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (s : Fin (blkLen P n j)) (pref : Fin s.1 → Y) :
    ∑ a : Y, blkStepProb Q code j hj i y s pref a = 1 :=
  (tiltedSimplex W hQ _).sum_eq_one

lemma blkTiltedProb_nonneg {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (yblk : Fin (blkLen P n j) → Y) :
    0 ≤ blkTiltedProb Q code j hj i y yblk :=
  causalProb_nonneg (blkStepProb_nonneg hQ code j hj i y) yblk

lemma blkTiltedProb_sum_one {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) :
    ∑ yblk : Fin (blkLen P n j) → Y, blkTiltedProb Q code j hj i y yblk = 1 :=
  causalProb_sum_one (blkLen P n j) (blkStepProb Q code j hj i y)
    (blkStepProb_sum_one hQ code j hj i y)

lemma tiltedKernel_le_kappa_mul {W : DMC X Y} {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (x : X) (y₀ : Y) :
    tiltedKernel W Q x y₀ ≤ kappa W * Q y₀ := by
  classical
  unfold tiltedKernel
  split_ifs
  · have hpos := rowSuppMass_pos_of_mem_optOutputDists W hQ x
    have hκ : 0 < kappa W := kappa_pos W
    rw [div_le_iff₀ hpos]
    have h1 := mul_le_mul_of_nonneg_left (hQ x) hκ.le
    rw [mul_one_div_cancel hκ.ne'] at h1
    calc Q y₀ = 1 * Q y₀ := (one_mul _).symm
      _ ≤ (kappa W * rowSuppMass W Q x) * Q y₀ := mul_le_mul_of_nonneg_right h1 (Q.nonneg y₀)
      _ = kappa W * Q y₀ * rowSuppMass W Q x := by ring
  · exact mul_nonneg (kappa_pos W).le (Q.nonneg y₀)

lemma tiltedKernel_le_exp_L_mul {W : DMC X Y} {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (x : X) (y₀ : Y) :
    tiltedKernel W Q x y₀ ≤ Real.exp W.L * W.prob x y₀ := by
  classical
  have hle1 : tiltedKernel W Q x y₀ ≤ 1 := (tiltedSimplex W hQ x).le_one y₀
  unfold tiltedKernel
  split_ifs with hWp
  · have hmin : Real.exp (-W.L) ≤ W.prob x y₀ := W.exp_neg_L_le hWp
    have h1 : 1 ≤ Real.exp W.L * W.prob x y₀ := by
      have hmul := mul_le_mul_of_nonneg_left hmin (Real.exp_pos W.L).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      exact hmul
    unfold tiltedKernel at hle1
    simp only [hWp, ↓reduceIte] at hle1
    exact hle1.trans h1
  · exact mul_nonneg (Real.exp_pos _).le (W.nonneg x y₀)

lemma blkTiltedProb_le_kappa_pow_mul_prodQ {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (yblk : Fin (blkLen P n j) → Y) :
    blkTiltedProb Q code j hj i y yblk ≤
      (kappa W) ^ (blkLen P n j) * ∏ s : Fin (blkLen P n j), Q (yblk s) := by
  unfold blkTiltedProb causalProb
  calc ∏ s : Fin (blkLen P n j), blkStepProb Q code j hj i y s (trajPref yblk s) (yblk s)
      ≤ ∏ s : Fin (blkLen P n j), (kappa W * Q (yblk s)) :=
        prod_le_prod_nonneg Finset.univ _ _
          (fun s _ => blkStepProb_nonneg hQ code j hj i y s _ _)
          (fun s _ => tiltedKernel_le_kappa_mul hQ _ _)
    _ = (kappa W) ^ (blkLen P n j) * ∏ s : Fin (blkLen P n j), Q (yblk s) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma blkTiltedProb_le_exp_L_mul_segProb {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (yblk : Fin (blkLen P n j) → Y) :
    blkTiltedProb Q code j hj i y yblk ≤
      Real.exp ((blkLen P n j : ℝ) * W.L) *
        segProb W code.enc i (tBnd_mono P n (Nat.le_succ j)) (tBnd_le_n P n hj) y yblk := by
  unfold blkTiltedProb causalProb segProb
  calc ∏ s : Fin (blkLen P n j), blkStepProb Q code j hj i y s (trajPref yblk s) (yblk s)
      ≤ ∏ s : Fin (blkLen P n j), (Real.exp W.L *
          W.prob (blkInput code j hj i y yblk s) (yblk s)) :=
        prod_le_prod_nonneg Finset.univ _ _
          (fun s _ => blkStepProb_nonneg hQ code j hj i y s _ _)
          (fun s _ => tiltedKernel_le_exp_L_mul hQ _ _)
    _ = Real.exp ((blkLen P n j : ℝ) * W.L) *
          segProb W code.enc i (tBnd_mono P n (Nat.le_succ j)) (tBnd_le_n P n hj) y yblk := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_nat_mul]
        congr 1

/-- Empirical output distribution on block `j`. -/
noncomputable def empQ {N : ℕ} (yblk : Fin N → Y) (y₀ : Y) : ℝ :=
  letI := Classical.decEq Y
  (∑ s : Fin N, if yblk s = y₀ then (1 : ℝ) else 0) / (N : ℝ)

/-- Empirical input distribution `Û ∈ Δ(X)` on block `j`. -/
noncomputable def empU {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (yblk : Fin (blkLen P n j) → Y) : Simplex X where
  val x :=
    letI := Classical.decEq X
    (∑ s : Fin (blkLen P n j), if blkInput code j hj i y yblk s = x then (1 : ℝ) else 0) /
      (blkLen P n j : ℝ)
  nonneg x := by
    classical
    refine div_nonneg (Finset.sum_nonneg fun s _ => ?_) (Nat.cast_nonneg _)
    split_ifs <;> norm_num
  sum_eq_one := by
    classical
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ s : Fin (blkLen P n j),
        (∑ x : X, if blkInput code j hj i y yblk s = x then (1 : ℝ) else 0) = 1 := by
      intro s
      rw [Finset.sum_eq_single (blkInput code j hj i y yblk s)]
      · simp
      · intro x _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hNp : (0 : ℝ) < (blkLen P n j : ℝ) := Nat.cast_pos.mpr hN
    exact div_self hNp.ne'

/-- Empirical joint input-output distribution on block `j`. -/
noncomputable def empJ {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (yblk : Fin (blkLen P n j) → Y) (x : X) (y₀ : Y) : ℝ :=
  letI := Classical.decEq X
  letI := Classical.decEq Y
  (∑ s : Fin (blkLen P n j),
    if blkInput code j hj i y yblk s = x ∧ yblk s = y₀ then (1 : ℝ) else 0) /
    (blkLen P n j : ℝ)

lemma sum_empJ_eq_empQ {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (yblk : Fin (blkLen P n j) → Y) (y₀ : Y) :
    ∑ x : X, empJ code j hj i y yblk x y₀ = empQ yblk y₀ := by
  classical
  unfold empJ empQ
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (blkInput code j hj i y yblk s)]
  · simp
  · intro x _ hne; simp [hne.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma sum_blk_fn_eq_mul_empU {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (yblk : Fin (blkLen P n j) → Y) (g : X → ℝ) :
    (∑ s : Fin (blkLen P n j), g (blkInput code j hj i y yblk s)) =
      (blkLen P n j : ℝ) * ∑ x : X, empU code j hj hN i y yblk x * g x := by
  classical
  have hNp : (0 : ℝ) < (blkLen P n j : ℝ) := Nat.cast_pos.mpr hN
  dsimp only [empU]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, mul_div_cancel₀ _ hNp.ne']
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (blkInput code j hj i y yblk s)]
  · simp
  · intro x _ hne; simp [hne.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma sum_blk_fn_eq_mul_empJ {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (yblk : Fin (blkLen P n j) → Y) (g : X → Y → ℝ) :
    (∑ s : Fin (blkLen P n j), g (blkInput code j hj i y yblk s) (yblk s)) =
      (blkLen P n j : ℝ) * ∑ x : X, ∑ y₀ : Y, empJ code j hj i y yblk x y₀ * g x y₀ := by
  classical
  have hNp : (0 : ℝ) < (blkLen P n j : ℝ) := Nat.cast_pos.mpr hN
  unfold empJ
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [mul_div_cancel₀ _ hNp.ne']
  simp_rw [Finset.sum_mul]
  have hswap : (∑ x : X, ∑ y₀ : Y, ∑ s : Fin (blkLen P n j),
      (if blkInput code j hj i y yblk s = x ∧ yblk s = y₀ then (1 : ℝ) else 0) * g x y₀) =
      ∑ s : Fin (blkLen P n j), ∑ x : X, ∑ y₀ : Y,
      (if blkInput code j hj i y yblk s = x ∧ yblk s = y₀ then (1 : ℝ) else 0) * g x y₀ := by
    calc (∑ x : X, ∑ y₀ : Y, ∑ s : Fin (blkLen P n j),
            (if blkInput code j hj i y yblk s = x ∧ yblk s = y₀ then (1 : ℝ) else 0) * g x y₀)
        = ∑ x : X, ∑ s : Fin (blkLen P n j), ∑ y₀ : Y,
            (if blkInput code j hj i y yblk s = x ∧ yblk s = y₀ then (1 : ℝ) else 0) * g x y₀ :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ s : Fin (blkLen P n j), ∑ x : X, ∑ y₀ : Y,
            (if blkInput code j hj i y yblk s = x ∧ yblk s = y₀ then (1 : ℝ) else 0) * g x y₀ :=
          Finset.sum_comm
  rw [hswap]
  symm
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (blkInput code j hj i y yblk s)]
  · rw [Finset.sum_eq_single (yblk s)]
    · simp
    · intro y₀ _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro x _ hne
    refine Finset.sum_eq_zero fun y₀ _ => by simp [hne.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `DR §3` good-path predicate (`DR` (4) with tolerance `drTol N_j`). -/
def IsGoodBlk {W : DMC X Y} {e : ℚ} (P : DQParams W e) {n M : ℕ}
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (q : Fin P.gridSize) (i : Fin M) (y : Fin (tBnd P n j) → Y)
    (yblk : Fin (blkLen P n j) → Y) : Prop :=
  let Q := (P.gridQ q).toSimplex
  0 < blkTiltedProb Q code j hj i y yblk ∧
  (∀ y₀ : Y, |empQ yblk y₀ - Q y₀| ≤ drTol (blkLen P n j)) ∧
  (∀ x : X, ∀ y₀ : Y,
    |empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀| ≤
      drTol (blkLen P n j)) ∧
  (∑ x : X, empU code j hj hN i y yblk x * Real.log (kappa W * rowSuppMass W Q x) ≤
    drTol (blkLen P n j))

/-- On `IsGoodBlk`, `ψ_Q(empU)` is bounded by `(1 + |Y| * (|X| + 1)) * drTol N`. -/
lemma psiQ_empU_le_of_isGoodBlk {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {code : FeedbackCode X Y n M} {j : ℕ} {hj : j + 1 ≤ P.H} {hN : 0 < blkLen P n j}
    {q : Fin P.gridSize} {i : Fin M} {y : Fin (tBnd P n j) → Y} {yblk : Fin (blkLen P n j) → Y}
    (hgood : IsGoodBlk P code j hj hN q i y yblk) :
    psiQ W (P.gridQ q).toSimplex (empU code j hj hN i y yblk) ≤
      (1 + (Fintype.card Y : ℝ) * ((Fintype.card X : ℝ) + 1)) * drTol (blkLen P n j) := by
  let Q := (P.gridQ q).toSimplex
  unfold psiQ
  have h1 := hgood.2.2.2
  have h2 : ∑ y₀ : Y, |Q y₀ - ∑ x : X, empU code j hj hN i y yblk x * tiltedKernel W Q x y₀| ≤
      (Fintype.card Y : ℝ) * ((Fintype.card X : ℝ) + 1) * drTol (blkLen P n j) := by
    have hpt : ∀ y₀ : Y, |Q y₀ - ∑ x : X, empU code j hj hN i y yblk x * tiltedKernel W Q x y₀| ≤
        ((Fintype.card X : ℝ) + 1) * drTol (blkLen P n j) := by
      intro y₀
      have hrew : Q y₀ - ∑ x : X, empU code j hj hN i y yblk x * tiltedKernel W Q x y₀ =
          (Q y₀ - empQ yblk y₀) +
          ∑ x : X, (empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀) := by
        rw [Finset.sum_sub_distrib, sum_empJ_eq_empQ]
        ring
      rw [hrew]
      calc |(Q y₀ - empQ yblk y₀) +
              ∑ x : X, (empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀)|
          ≤ |Q y₀ - empQ yblk y₀| +
              |∑ x : X, (empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀)| :=
            abs_add_le _ _
        _ ≤ |empQ yblk y₀ - Q y₀| +
              ∑ x : X, |empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀| := by
            rw [abs_sub_comm]
            exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ drTol (blkLen P n j) + ∑ _x : X, drTol (blkLen P n j) :=
            add_le_add (hgood.2.1 y₀) (Finset.sum_le_sum fun x _ => hgood.2.2.1 x y₀)
        _ = ((Fintype.card X : ℝ) + 1) * drTol (blkLen P n j) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    calc ∑ y₀ : Y, |Q y₀ - ∑ x : X, empU code j hj hN i y yblk x * tiltedKernel W Q x y₀|
        ≤ ∑ _y₀ : Y, ((Fintype.card X : ℝ) + 1) * drTol (blkLen P n j) :=
          Finset.sum_le_sum fun y₀ _ => hpt y₀
      _ = (Fintype.card Y : ℝ) * ((Fintype.card X : ℝ) + 1) * drTol (blkLen P n j) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  linarith

/-- Per-pair log-likelihood ratio table `A_q(x, y) = log(V_{Q,x}(y) / W(y|x))` on `V_{Q,x}(y) > 0`. -/
noncomputable def llrAtom (W : DMC X Y) (Q : Simplex Y) (x : X) (y₀ : Y) : ℝ :=
  if 0 < tiltedKernel W Q x y₀ then Real.log (tiltedKernel W Q x y₀ / W.prob x y₀) else 0

/-- Finite L1 norm of the log-likelihood table `A_q`. -/
noncomputable def llrConst (W : DMC X Y) (Q : Simplex Y) : ℝ :=
  ∑ x : X, ∑ y₀ : Y, |llrAtom W Q x y₀|

omit [Nonempty X] in
lemma llrConst_nonneg (W : DMC X Y) (Q : Simplex Y) : 0 ≤ llrConst W Q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma divCost_eq_sum_llrAtom (W : DMC X Y) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) (U : Simplex X) :
    divCost W U Q = ∑ x : X, ∑ y₀ : Y, (U x * tiltedKernel W Q x y₀) * llrAtom W Q x y₀ := by
  unfold divCost klDivFun
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  unfold llrAtom
  rcases eq_or_lt_of_le ((tiltedSimplex W hQ x).nonneg y₀) with h0 | hpos
  · change 0 = tiltedKernel W Q x y₀ at h0
    simp [← h0]
  · change 0 < tiltedKernel W Q x y₀ at hpos
    simp only [hpos, ↓reduceIte]
    ring

lemma blkTiltedProb_eq_segProb_mul_exp_llr {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (yblk : Fin (blkLen P n j) → Y)
    (hpos : 0 < blkTiltedProb Q code j hj i y yblk) :
    blkTiltedProb Q code j hj i y yblk =
      segProb W code.enc i (tBnd_mono P n (Nat.le_succ j)) (tBnd_le_n P n hj) y yblk *
        Real.exp ((blkLen P n j : ℝ) *
          ∑ x : X, ∑ y₀ : Y, empJ code j hj i y yblk x y₀ * llrAtom W Q x y₀) := by
  rw [← sum_blk_fn_eq_mul_empJ code j hj hN i y yblk (llrAtom W Q), Real.exp_sum]
  change (∏ s : Fin (blkLen P n j), blkStepProb Q code j hj i y s (trajPref yblk s) (yblk s)) =
    (∏ s : Fin (blkLen P n j), W.prob (blkInput code j hj i y yblk s) (yblk s)) *
      ∏ s : Fin (blkLen P n j), Real.exp (llrAtom W Q (blkInput code j hj i y yblk s) (yblk s))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hstep_pos : 0 < tiltedKernel W Q (blkInput code j hj i y yblk s) (yblk s) := by
    by_contra hle
    have h0 : blkStepProb Q code j hj i y s (trajPref yblk s) (yblk s) = 0 :=
      le_antisymm (not_lt.mp hle) (blkStepProb_nonneg hQ code j hj i y s _ _)
    have hp0 : blkTiltedProb Q code j hj i y yblk = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) h0
    linarith
  have hW_pos : 0 < W.prob (blkInput code j hj i y yblk s) (yblk s) := by
    classical
    unfold tiltedKernel at hstep_pos
    by_contra hle
    simp only [hle, ↓reduceIte] at hstep_pos
    exact lt_irrefl 0 hstep_pos
  unfold llrAtom
  simp only [hstep_pos, ↓reduceIte]
  rw [Real.exp_log (div_pos hstep_pos hW_pos), mul_div_cancel₀ _ hW_pos.ne']
  rfl

lemma llr_avg_approx_divCost {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {code : FeedbackCode X Y n M} {j : ℕ} {hj : j + 1 ≤ P.H} {hN : 0 < blkLen P n j}
    {q : Fin P.gridSize} {i : Fin M} {y : Fin (tBnd P n j) → Y} {yblk : Fin (blkLen P n j) → Y}
    (hgood : IsGoodBlk P code j hj hN q i y yblk) :
    let Q := (P.gridQ q).toSimplex
    let U := empU code j hj hN i y yblk
    let U' := projCore W U
    |(∑ x : X, ∑ y₀ : Y, empJ code j hj i y yblk x y₀ * llrAtom W Q x y₀) - divCost W U' Q| ≤
      (drTol (blkLen P n j) + ∑ x : X, |U x - U' x|) * llrConst W Q := by
  dsimp only
  let Q := (P.gridQ q).toSimplex
  let U := empU code j hj hN i y yblk
  let U' := projCore W U
  have hQ := P.hGrid_QSet q
  rw [divCost_eq_sum_llrAtom W hQ U']
  have hsub :
      (∑ x : X, ∑ y₀ : Y, empJ code j hj i y yblk x y₀ * llrAtom W Q x y₀) -
      (∑ x : X, ∑ y₀ : Y, (U' x * tiltedKernel W Q x y₀) * llrAtom W Q x y₀) =
      ∑ x : X, ∑ y₀ : Y, (empJ code j hj i y yblk x y₀ - U' x * tiltedKernel W Q x y₀) *
        llrAtom W Q x y₀ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y₀ _ => by ring
  rw [hsub]
  have hpt : ∀ x : X, ∀ y₀ : Y,
      |empJ code j hj i y yblk x y₀ - U' x * tiltedKernel W Q x y₀| ≤
        drTol (blkLen P n j) + ∑ x' : X, |U x' - U' x'| := by
    intro x y₀
    have hsplit : empJ code j hj i y yblk x y₀ - U' x * tiltedKernel W Q x y₀ =
        (empJ code j hj i y yblk x y₀ - U x * tiltedKernel W Q x y₀) +
        (U x - U' x) * tiltedKernel W Q x y₀ := by ring
    rw [hsplit]
    have h1 := hgood.2.2.1 x y₀
    have hV0 : 0 ≤ tiltedKernel W Q x y₀ := (tiltedSimplex W hQ x).nonneg y₀
    have hV1 : tiltedKernel W Q x y₀ ≤ 1 := (tiltedSimplex W hQ x).le_one y₀
    have h2 : |(U x - U' x) * tiltedKernel W Q x y₀| ≤ |U x - U' x| := by
      rw [abs_mul, abs_of_nonneg hV0]
      calc |U x - U' x| * tiltedKernel W Q x y₀ ≤ |U x - U' x| * 1 :=
            mul_le_mul_of_nonneg_left hV1 (abs_nonneg _)
        _ = |U x - U' x| := mul_one _
    have h3 : |U x - U' x| ≤ ∑ x' : X, |U x' - U' x'| :=
      Finset.single_le_sum (f := fun x' : X => |U x' - U' x'|) (fun x' _ => abs_nonneg _)
        (Finset.mem_univ x)
    calc |(empJ code j hj i y yblk x y₀ - U x * tiltedKernel W Q x y₀) +
            (U x - U' x) * tiltedKernel W Q x y₀|
        ≤ |empJ code j hj i y yblk x y₀ - U x * tiltedKernel W Q x y₀| +
          |(U x - U' x) * tiltedKernel W Q x y₀| := abs_add_le _ _
      _ ≤ drTol (blkLen P n j) + ∑ x' : X, |U x' - U' x'| := by linarith
  calc |∑ x : X, ∑ y₀ : Y, (empJ code j hj i y yblk x y₀ - U' x * tiltedKernel W Q x y₀) *
          llrAtom W Q x y₀|
      ≤ ∑ x : X, |∑ y₀ : Y, (empJ code j hj i y yblk x y₀ - U' x * tiltedKernel W Q x y₀) *
          llrAtom W Q x y₀| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, ∑ y₀ : Y, |(empJ code j hj i y yblk x y₀ - U' x * tiltedKernel W Q x y₀) *
          llrAtom W Q x y₀| := Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, ∑ y₀ : Y, (drTol (blkLen P n j) + ∑ x' : X, |U x' - U' x'|) *
          |llrAtom W Q x y₀| := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y₀ _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hpt x y₀) (abs_nonneg _)
    _ = (drTol (blkLen P n j) + ∑ x' : X, |U x' - U' x'|) * llrConst W Q := by
        unfold llrConst
        simp_rw [← Finset.mul_sum]

/-- Discretized cost level `v ∈ P.LevelIdx` approximating `divCost W U Q` within `P.ν`. -/
noncomputable def levelOfU {W : DMC X Y} {e : ℚ} (P : DQParams W e) (q : Fin P.gridSize)
    (U : Simplex X) : P.LevelIdx :=
  let k : ℕ := Nat.floor (divCost W U (P.gridQ q).toSimplex / (P.ν : ℝ))
  have hk : k ≤ P.maxLevelIdx := by
    unfold DQParams.maxLevelIdx
    have hν_pos : (0 : ℝ) < (P.ν : ℝ) := Rat.cast_pos.mpr P.hν_pos
    have hdiv_le : divCost W U (P.gridQ q).toSimplex ≤ (P.C_int : ℝ) := by
      have h1 := divCost_le_L W U (P.hGrid_QSet q)
      linarith [P.hC_int, R0_nonneg W, Nat.cast_nonneg (α := ℝ) (Fintype.card X),
        Nat.cast_nonneg (α := ℝ) (Fintype.card Y)]
    have hrat : divCost W U (P.gridQ q).toSimplex / (P.ν : ℝ) ≤ (((P.C_int : ℚ) / P.ν : ℚ) : ℝ) := by
      simpa using div_le_div_of_nonneg_right hdiv_le hν_pos.le
    have hfl : (k : ℝ) ≤ (((P.C_int : ℚ) / P.ν : ℚ) : ℝ) :=
      (Nat.floor_le (div_nonneg (divCost_nonneg W U (P.hGrid_QSet q)) hν_pos.le)).trans hrat
    have hflQ : (k : ℚ) ≤ (P.C_int : ℚ) / P.ν := by exact_mod_cast hfl
    exact Nat.le_floor hflQ
  ⟨k, Nat.lt_succ_of_le hk⟩

lemma levelVal_levelOfU_bounds {W : DMC X Y} {e : ℚ} (P : DQParams W e) (q : Fin P.gridSize)
    (U : Simplex X) :
    (P.levelVal (levelOfU P q U) : ℝ) ≤ divCost W U (P.gridQ q).toSimplex ∧
    divCost W U (P.gridQ q).toSimplex < (P.levelVal (levelOfU P q U) : ℝ) + (P.ν : ℝ) := by
  have hν_pos : (0 : ℝ) < (P.ν : ℝ) := Rat.cast_pos.mpr P.hν_pos
  have hnn : 0 ≤ divCost W U (P.gridQ q).toSimplex / (P.ν : ℝ) :=
    div_nonneg (divCost_nonneg W U (P.hGrid_QSet q)) hν_pos.le
  have h1 := Nat.floor_le hnn
  have h2 := Nat.lt_floor_add_one (divCost W U (P.gridQ q).toSimplex / (P.ν : ℝ))
  have hm1 := (le_div_iff₀ hν_pos).mp h1
  have hm2 := (div_lt_iff₀ hν_pos).mp h2
  dsimp only [DQParams.levelVal, levelOfU]
  push_cast
  exact ⟨hm1, by linarith⟩

lemma dHat_sub_levelOfU_le_two_nu {W : DMC X Y} {e : ℚ} (P : DQParams W e) (q : Fin P.gridSize)
    {U : Simplex X} (hU : U ∈ coreBalancedInputs W) :
    |(∑ x : X, (P.dHatCoeff q x : ℝ) * U x) - (P.levelVal (levelOfU P q U) : ℝ)| ≤
      2 * (P.ν : ℝ) := by
  have h1 := P.hdHat_approx q U hU
  have ⟨hlo, hhi⟩ := levelVal_levelOfU_bounds P q U
  have h2 : |divCost W U (P.gridQ q).toSimplex - (P.levelVal (levelOfU P q U) : ℝ)| ≤ (P.ν : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  have hrew : (∑ x : X, (P.dHatCoeff q x : ℝ) * U x) - (P.levelVal (levelOfU P q U) : ℝ) =
      ((∑ x : X, (P.dHatCoeff q x : ℝ) * U x) - divCost W U (P.gridQ q).toSimplex) +
      (divCost W U (P.gridQ q).toSimplex - (P.levelVal (levelOfU P q U) : ℝ)) := by ring
  rw [hrew]
  exact (abs_add_le _ _).trans (by linarith)

/-- Uniform large-`n` schedule & LLR threshold guaranteeing `DRInv` holds with `ε = 0` at every node. -/
structure ValidSchedule {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ) : Prop where
  tail_le : tailLen n ≤ n
  blk_pos : ∀ j : ℕ, 0 < blkLen P n j
  jump_cost : ∀ j : ℕ, (blkLen P n j : ℝ) * W.L + R0 W ≤ (n : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)
  ord_llr : ∀ (j : ℕ) (q : Fin P.gridSize) (U : Simplex X),
    psiQ W (P.gridQ q).toSimplex U ≤
      (1 + (Fintype.card Y : ℝ) * ((Fintype.card X : ℝ) + 1)) * drTol (blkLen P n j) →
    (drTol (blkLen P n j) + ∑ x : X, |U x - projCore W U x|) * llrConst W (P.gridQ q).toSimplex ≤
      (P.ν : ℝ)
  ord_slack : W.L + 2 * (P.ν : ℝ) ≤ (n : ℝ) * (P.h : ℝ) * (P.ν : ℝ)

lemma eventually_validSchedule {W : DMC X Y} {e : ℚ} (P : DQParams W e) :
    ∀ᶠ n in Filter.atTop, ValidSchedule P n := by
  have hneG : (Finset.univ : Finset (Fin P.gridSize)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, P.hGrid_pos⟩⟩
  let Cmax : ℝ := 1 + Finset.univ.sup' hneG (fun q : Fin P.gridSize => llrConst W (P.gridQ q).toSimplex)
  have hCmax_pos : 0 < Cmax := by
    have hnn : 0 ≤ Finset.univ.sup' hneG (fun q : Fin P.gridSize => llrConst W (P.gridQ q).toSimplex) :=
      (llrConst_nonneg W (P.gridQ ⟨0, P.hGrid_pos⟩).toSimplex).trans
        (Finset.le_sup' (fun q : Fin P.gridSize => llrConst W (P.gridQ q).toSimplex) (Finset.mem_univ _))
    linarith
  have hCmax_ge : ∀ q : Fin P.gridSize, llrConst W (P.gridQ q).toSimplex ≤ Cmax := by
    intro q
    have h := Finset.le_sup' (fun q' : Fin P.gridSize => llrConst W (P.gridQ q').toSimplex) (Finset.mem_univ q)
    dsimp only [Cmax]; linarith
  have hν_pos : (0 : ℝ) < (P.ν : ℝ) := Rat.cast_pos.mpr P.hν_pos
  let ε : ℝ := (P.ν : ℝ) / (2 * Cmax)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨δ, hδ_pos, hδ_imp⟩ := exists_delta_projCore_grid P hε_pos
  let K : ℝ := 1 + (Fintype.card Y : ℝ) * ((Fintype.card X : ℝ) + 1)
  have hK_pos : 0 < K := by positivity
  let tolCap : ℝ := min ε (δ / (2 * K))
  have htolCap_pos : 0 < tolCap := lt_min hε_pos (by positivity)
  have htol_ev : ∀ᶠ n in Filter.atTop,
      1 ≤ ((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) - 1 ∧
      1 / Real.sqrt (Real.sqrt (((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) - 1)) < tolCap := by
    have h1 := (tendsto_blkLen_min_atTop P).eventually (eventually_ge_atTop (1 : ℝ))
    have h2 := (tendsto_drTol_real_atTop.comp (tendsto_blkLen_min_atTop P)).eventually
      (gt_mem_nhds htolCap_pos)
    exact h1.and h2
  have hhν_pos : 0 < (P.h : ℝ) * (P.ν : ℝ) := mul_pos (Rat.cast_pos.mpr P.h_pos) hν_pos
  let Nslack : ℕ := Nat.ceil ((W.L + 2 * (P.ν : ℝ)) / ((P.h : ℝ) * (P.ν : ℝ))) + 1
  filter_upwards [eventually_blkLen_pos P, eventually_blkLen_mul_L_add_R0_le P, htol_ev,
    eventually_ge_atTop Nslack] with n ⟨hkn, hblk⟩ hjump ⟨hmin1, hminTol⟩ hslack
  refine ⟨hkn, hblk, hjump, ?_, ?_⟩
  · intro j q U hpsi
    have hlb := blkLen_ge_sub_one P n j
    have htol_le : drTol (blkLen P n j) ≤
        1 / Real.sqrt (Real.sqrt (((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) - 1)) := by
      unfold drTol
      have hs1 : 0 < Real.sqrt (Real.sqrt (((n - tailLen n : ℕ) : ℝ) / (P.H : ℝ) - 1)) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
      exact one_div_le_one_div_of_le hs1 (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlb))
    have htol_lt : drTol (blkLen P n j) < tolCap := lt_of_le_of_lt htol_le hminTol
    have htol_lt_ε : drTol (blkLen P n j) < ε := lt_of_lt_of_le htol_lt (min_le_left _ _)
    have hpsi_lt_δ : psiQ W (P.gridQ q).toSimplex U < δ := by
      have h1 : drTol (blkLen P n j) < δ / (2 * K) := lt_of_lt_of_le htol_lt (min_le_right _ _)
      have h2 : K * drTol (blkLen P n j) < δ / 2 := by
        have hm := mul_lt_mul_of_pos_left h1 hK_pos
        have hrew : K * (δ / (2 * K)) = δ / 2 := by field_simp [hK_pos.ne']
        linarith
      dsimp only [K] at h2
      linarith
    have hdist_lt : ∑ x : X, |U x - projCore W U x| < ε := hδ_imp q U hpsi_lt_δ
    have hsum_le : drTol (blkLen P n j) + ∑ x : X, |U x - projCore W U x| ≤ 2 * ε := by linarith
    calc (drTol (blkLen P n j) + ∑ x : X, |U x - projCore W U x|) * llrConst W (P.gridQ q).toSimplex
        ≤ (2 * ε) * Cmax :=
          mul_le_mul hsum_le (hCmax_ge q) (llrConst_nonneg W _) (by positivity)
      _ = (P.ν : ℝ) := by dsimp only [ε]; field_simp [hCmax_pos.ne']
  · have hge : (W.L + 2 * (P.ν : ℝ)) / ((P.h : ℝ) * (P.ν : ℝ)) ≤ (n : ℝ) := by
      have h1 : (W.L + 2 * (P.ν : ℝ)) / ((P.h : ℝ) * (P.ν : ℝ)) ≤ (Nslack : ℝ) := by
        dsimp only [Nslack]
        have := Nat.le_ceil ((W.L + 2 * (P.ν : ℝ)) / ((P.h : ℝ) * (P.ν : ℝ)))
        push_cast; linarith
      exact h1.trans (Nat.cast_le.mpr hslack)
    have hmul := (div_le_iff₀ hhν_pos).mp hge
    linarith

/-- Finite-`n` ordinary-step allocation `f^{(n)}_{c, v, x}` (`DR §3`). -/
noncomputable def ordStepAlloc {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (st : DRState P n j) (q : Fin P.gridSize)
    (c : P.CostIdx j) (v : P.LevelIdx) (x : X) : ℝ := by
  classical
  letI := st.fintypeTimes
  let Q := (P.gridQ q).toSimplex
  exact ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
    ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
      if st.label i τ y = c ∧
         IsGoodBlk P code j hj hN q i y yblk ∧
         levelOfU P q (projCore W (empU code j hj hN i y yblk)) = v
      then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
        projCore W (empU code j hj hN i y yblk) x
      else 0

/-- Ordinary child state `(j + 1, l)` obtained by extending `st` under `Q` and keeping only `IsGoodBlk`. -/
noncomputable def ordStepDRState {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (st : DRState P n j) (q : Fin P.gridSize) : DRState P n (j + 1) := by
  classical
  let Q := (P.gridQ q).toSimplex
  have hmono : tBnd P n j ≤ tBnd P n (j + 1) := tBnd_mono P n (Nat.le_succ j)
  exact {
    Times := st.Times
    fintypeTimes := st.fintypeTimes
    pTime := st.pTime
    pTime_nonneg := st.pTime_nonneg
    pTime_sum := st.pTime_sum
    pRef := fun τ y' =>
      st.pRef τ (prefTake hmono y') * ∏ s : Fin (blkLen P n j), Q (prefDrop hmono y' s)
    pRef_nonneg := fun τ y' =>
      mul_nonneg (st.pRef_nonneg τ _) (Finset.prod_nonneg fun s _ => Q.nonneg _)
    pRef_sum := by
      let _ := st.fintypeTimes
      have hinner : ∀ τ : st.Times,
          (∑ y' : Fin (tBnd P n (j + 1)) → Y,
            st.pRef τ (prefTake hmono y') * ∏ s : Fin (blkLen P n j), Q (prefDrop hmono y' s)) =
          ∑ y : Fin (tBnd P n j) → Y, st.pRef τ y := by
        intro τ
        rw [← Equiv.sum_comp (splitEquiv hmono).symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hrew : ∀ yblk : Fin (tBnd P n (j + 1) - tBnd P n j) → Y,
            st.pRef τ (prefTake hmono ((splitEquiv hmono).symm (y, yblk))) *
              ∏ s : Fin (blkLen P n j), Q (prefDrop hmono ((splitEquiv hmono).symm (y, yblk)) s) =
            st.pRef τ y * ∏ s : Fin (blkLen P n j), Q (yblk s) := by
          intro yblk
          have h1 : prefTake hmono ((splitEquiv hmono).symm (y, yblk)) = y :=
            congr_arg Prod.fst ((splitEquiv hmono).apply_symm_apply (y, yblk))
          have h2 : prefDrop hmono ((splitEquiv hmono).symm (y, yblk)) = yblk :=
            congr_arg Prod.snd ((splitEquiv hmono).apply_symm_apply (y, yblk))
          rw [h1, h2]
        have hsum_yblk : (∑ yblk : Fin (tBnd P n (j + 1) - tBnd P n j) → Y,
            st.pRef τ (prefTake hmono ((splitEquiv hmono).symm (y, yblk))) *
              ∏ s : Fin (blkLen P n j), Q (prefDrop hmono ((splitEquiv hmono).symm (y, yblk)) s)) =
            st.pRef τ y * ∑ yblk : Fin (blkLen P n j) → Y, ∏ s : Fin (blkLen P n j), Q (yblk s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun yblk _ => hrew yblk
        rw [hsum_yblk]
        have hQprod : ∑ yblk : Fin (blkLen P n j) → Y, ∏ s : Fin (blkLen P n j), Q (yblk s) = 1 := by
          have h := (Fintype.prod_sum (fun (_ : Fin (blkLen P n j)) (y : Y) => Q y)).symm
          rw [h]
          simp only [Q.sum_eq_one, Finset.prod_const_one]
        rw [hQprod, mul_one]
      simp_rw [hinner]
      exact st.pRef_sum
    mu := fun i τ y' =>
      let y := prefTake hmono y'
      let yblk := prefDrop hmono y'
      if IsGoodBlk P code j hj hN q i y yblk then
        st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk
      else 0
    mu_nonneg := fun i τ y' => by
      dsimp only
      split_ifs
      · exact mul_nonneg (st.muAct_nonneg b i τ _) (blkTiltedProb_nonneg (P.hGrid_QSet q) code j hj i _ _)
      · exact le_rfl
    label := fun i τ y' =>
      let y := prefTake hmono y'
      let yblk := prefDrop hmono y'
      let c := st.label i τ y
      let v := levelOfU P q (projCore W (empU code j hj hN i y yblk))
      ⟨c.1 + v.1, by
        have hc := c.2
        have hv := v.2
        have hmul : (j + 1) * P.maxLevelIdx = j * P.maxLevelIdx + P.maxLevelIdx :=
          Nat.add_one_mul j P.maxLevelIdx
        omega⟩
  }

lemma ordStepAlloc_nonneg {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (st : DRState P n j) (q : Fin P.gridSize)
    (c : P.CostIdx j) (v : P.LevelIdx) (x : X) :
    0 ≤ ordStepAlloc P n code b j hj hN st q c v x := by
  classical
  let _ := st.fintypeTimes
  unfold ordStepAlloc
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun τ _ =>
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun yblk _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (st.muAct_nonneg b i τ y)
      (blkTiltedProb_nonneg (P.hGrid_QSet q) code j hj i y yblk))
      ((projCore W _).nonneg x)
  · exact le_rfl

/-- Exact column balance for `ordStepAlloc` at every finite `n`. -/
lemma ordStepAlloc_col_balance {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (st : DRState P n j) (q : Fin P.gridSize)
    (c : P.CostIdx j) (v : P.LevelIdx) (y₀ : { y : Y // y ∈ activeOptimalOutputs W }) :
    (kappaQ W : ℝ) * (∑ x : X, (suppMatQ W x y₀.1 : ℝ) * ordStepAlloc P n code b j hj hN st q c v x) =
      ∑ x : X, ordStepAlloc P n code b j hj hN st q c v x := by
  classical
  let _ := st.fintypeTimes
  unfold ordStepAlloc
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun yblk _ => ?_
  split_ifs
  · let U' := projCore W (empU code j hj hN i y yblk)
    have hU' : U' ∈ coreBalancedInputs W := projCore_mem W _
    have hbal := hU' y₀.1 y₀.2
    rw [colLoad_eq_sum_mul_suppMat] at hbal
    have hκ : 0 < kappa W := kappa_pos W
    have hκ_mul : (kappaQ W : ℝ) * ∑ x : X, (suppMatQ W x y₀.1 : ℝ) * U' x = 1 := by
      have hcomm : (∑ x : X, (suppMatQ W x y₀.1 : ℝ) * U' x) = ∑ x : X, U' x * (suppMatQ W x y₀.1 : ℝ) :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hcomm, hbal]
      change kappa W * (1 / kappa W) = 1
      exact mul_one_div_cancel hκ.ne'
    have hL : (∑ x : X, (kappaQ W : ℝ) * ((suppMatQ W x y₀.1 : ℝ) *
        (st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk * U' x))) =
        st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk *
          ((kappaQ W : ℝ) * ∑ x : X, (suppMatQ W x y₀.1 : ℝ) * U' x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hR : (∑ x : X, st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk * U' x) =
        st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk * ∑ x : X, U' x := by
      rw [Finset.mul_sum]
    rw [hL, hR, hκ_mul, U'.sum_eq_one]
  · simp

/-- Exact `2 * ν` cost band for `ordStepAlloc` at every finite `n`. -/
lemma ordStepAlloc_cost_band {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (st : DRState P n j) (q : Fin P.gridSize)
    (c : P.CostIdx j) (v : P.LevelIdx) :
    let p : ℝ := ∑ x : X, ordStepAlloc P n code b j hj hN st q c v x
    let dHat : ℝ := ∑ x : X, (P.dHatCoeff q x : ℝ) * ordStepAlloc P n code b j hj hN st q c v x
    |dHat - (P.levelVal v : ℝ) * p| ≤ (2 * (P.ν : ℝ)) * p := by
  classical
  let _ := st.fintypeTimes
  dsimp only
  let w : Fin (exactMsgCount n (R0 W)) → st.Times → (Fin (tBnd P n j) → Y) →
      (Fin (blkLen P n j) → Y) → ℝ := fun i τ y yblk =>
    if st.label i τ y = c ∧
       IsGoodBlk P code j hj hN q i y yblk ∧
       levelOfU P q (projCore W (empU code j hj hN i y yblk)) = v
    then st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk
    else 0
  have hw_nn : ∀ i τ y yblk, 0 ≤ w i τ y yblk := fun i τ y yblk => by
    dsimp only [w]
    split_ifs
    · exact mul_nonneg (st.muAct_nonneg b i τ y)
        (blkTiltedProb_nonneg (P.hGrid_QSet q) code j hj i y yblk)
    · exact le_rfl
  have hp_eq : (∑ x : X, ordStepAlloc P n code b j hj hN st q c v x) =
      ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y, w i τ y yblk := by
    unfold ordStepAlloc
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun yblk _ => ?_
    dsimp only [w]
    split_ifs
    · rw [← Finset.mul_sum, (projCore W _).sum_eq_one, mul_one]
    · simp
  have hd_eq : (∑ x : X, (P.dHatCoeff q x : ℝ) * ordStepAlloc P n code b j hj hN st q c v x) =
      ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          w i τ y yblk * (∑ x : X, (P.dHatCoeff q x : ℝ) * projCore W (empU code j hj hN i y yblk) x) := by
    unfold ordStepAlloc
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun yblk _ => ?_
    dsimp only [w]
    split_ifs
    · refine Finset.sum_congr rfl fun x _ => by ring
    · simp
  rw [hp_eq, hd_eq]
  have hsub :
      (∑ i, ∑ τ, ∑ y, ∑ yblk,
        w i τ y yblk * (∑ x : X, (P.dHatCoeff q x : ℝ) * projCore W (empU code j hj hN i y yblk) x)) -
      (P.levelVal v : ℝ) * (∑ i, ∑ τ, ∑ y, ∑ yblk, w i τ y yblk) =
      ∑ i, ∑ τ, ∑ y, ∑ yblk,
        w i τ y yblk * ((∑ x : X, (P.dHatCoeff q x : ℝ) * projCore W (empU code j hj hN i y yblk) x) -
          (P.levelVal v : ℝ)) := by
    have hmul_rhs : (P.levelVal v : ℝ) * (∑ i, ∑ τ, ∑ y, ∑ yblk, w i τ y yblk) =
        ∑ i, ∑ τ, ∑ y, ∑ yblk, (P.levelVal v : ℝ) * w i τ y yblk := by
      simp_rw [Finset.mul_sum]
    rw [hmul_rhs]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun yblk _ => by ring
  rw [hsub, Finset.mul_sum]
  calc |∑ i, ∑ τ, ∑ y, ∑ yblk, w i τ y yblk *
          ((∑ x : X, (P.dHatCoeff q x : ℝ) * projCore W (empU code j hj hN i y yblk) x) -
            (P.levelVal v : ℝ))|
      ≤ ∑ i, |∑ τ, ∑ y, ∑ yblk, w i τ y yblk *
          ((∑ x : X, (P.dHatCoeff q x : ℝ) * projCore W (empU code j hj hN i y yblk) x) -
            (P.levelVal v : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ τ, ∑ y, ∑ yblk, |w i τ y yblk *
          ((∑ x : X, (P.dHatCoeff q x : ℝ) * projCore W (empU code j hj hN i y yblk) x) -
            (P.levelVal v : ℝ))| := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun τ _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (2 * (P.ν : ℝ)) * ∑ τ, ∑ y, ∑ yblk, w i τ y yblk := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum fun yblk _ => ?_
        by_cases hcond : st.label i τ y = c ∧
            IsGoodBlk P code j hj hN q i y yblk ∧
            levelOfU P q (projCore W (empU code j hj hN i y yblk)) = v
        · rw [abs_mul, abs_of_nonneg (hw_nn i τ y yblk)]
          have hband := dHat_sub_levelOfU_le_two_nu P q (projCore_mem W (empU code j hj hN i y yblk))
          rw [hcond.2.2] at hband
          calc w i τ y yblk * |(∑ x : X, (P.dHatCoeff q x : ℝ) *
                  projCore W (empU code j hj hN i y yblk) x) - (P.levelVal v : ℝ)|
              ≤ w i τ y yblk * (2 * (P.ν : ℝ)) :=
                mul_le_mul_of_nonneg_left hband (hw_nn i τ y yblk)
            _ = (2 * (P.ν : ℝ)) * w i τ y yblk := mul_comm _ _
        · have hw0 : w i τ y yblk = 0 := by dsimp only [w]; simp [hcond]
          simp [hw0]

/-- Exact ordinary transition identity (`ord_trans`) for every finite `n`. -/
lemma ordStep_binMass_eq {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (st : DRState P n j) (q : Fin P.gridSize) (c' : P.CostIdx (j + 1)) :
    (ordStepDRState P n code b j hj hN st q).binMass c' =
      ∑ c : P.CostIdx j, ∑ v : P.LevelIdx,
        if c.1 + v.1 = c'.1 then ∑ x : X, ordStepAlloc P n code b j hj hN st q c v x else 0 := by
  classical
  let _ := st.fintypeTimes
  have hmono : tBnd P n j ≤ tBnd P n (j + 1) := tBnd_mono P n (Nat.le_succ j)
  have hsum_alloc : ∀ (c : P.CostIdx j) (v : P.LevelIdx),
      (∑ x : X, ordStepAlloc P n code b j hj hN st q c v x) =
      ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if st.label i τ y = c ∧
             IsGoodBlk P code j hj hN q i y yblk ∧
             levelOfU P q (projCore W (empU code j hj hN i y yblk)) = v
          then st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk
          else 0 := by
    intro c v
    unfold ordStepAlloc
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun yblk _ => ?_
    split_ifs
    · rw [← Finset.mul_sum, (projCore W _).sum_eq_one, mul_one]
    · simp
  have hL : (ordStepDRState P n code b j hj hN st q).binMass c' =
      ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if (st.label i τ y).1 + (levelOfU P q (projCore W (empU code j hj hN i y yblk))).1 = c'.1 ∧
             IsGoodBlk P code j hj hN q i y yblk
          then st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk
          else 0 := by
    unfold DRState.binMass
    dsimp only [ordStepDRState]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [← Equiv.sum_comp (splitEquiv hmono).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun yblk _ => ?_
    have h1 : prefTake hmono ((splitEquiv hmono).symm (y, yblk)) = y :=
      congr_arg Prod.fst ((splitEquiv hmono).apply_symm_apply (y, yblk))
    have h2 : prefDrop hmono ((splitEquiv hmono).symm (y, yblk)) = yblk :=
      congr_arg Prod.snd ((splitEquiv hmono).apply_symm_apply (y, yblk))
    simp only [h1, h2, Fin.ext_iff]
    by_cases hA : (st.label i τ y).1 + (levelOfU P q (projCore W (empU code j hj hN i y yblk))).1 = c'.1 <;>
    by_cases hB : IsGoodBlk P code j hj hN q i y yblk <;> simp [hA, hB]
  rw [hL]
  simp_rw [hsum_alloc]
  -- Swap `∑ c, ∑ v` inside `∑ i, ∑ τ, ∑ y, ∑ yblk`
  have hR_term : ∀ (c : P.CostIdx j) (v : P.LevelIdx),
      (if c.1 + v.1 = c'.1 then
        ∑ i, ∑ τ, ∑ y, ∑ yblk,
          if st.label i τ y = c ∧ IsGoodBlk P code j hj hN q i y yblk ∧
             levelOfU P q (projCore W (empU code j hj hN i y yblk)) = v
          then st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk else 0
      else 0) =
      ∑ i, ∑ τ, ∑ y, ∑ yblk,
        if c.1 + v.1 = c'.1 ∧ st.label i τ y = c ∧ IsGoodBlk P code j hj hN q i y yblk ∧
           levelOfU P q (projCore W (empU code j hj hN i y yblk)) = v
        then st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk else 0 := by
    intro c v
    split_ifs with hcv
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ =>
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun yblk _ => by simp [hcv]
    · simp [hcv]
  simp_rw [hR_term]
  symm
  rw [Finset.sum_comm]
  have hswap1 : ∀ c : P.CostIdx j,
      (∑ v : P.LevelIdx, ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if c.1 + v.1 = c'.1 ∧ st.label i τ y = c ∧ IsGoodBlk P code j hj hN q i y yblk ∧
             levelOfU P q (projCore W (empU code j hj hN i y yblk)) = v
          then st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk else 0) =
      ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if c.1 + (levelOfU P q (projCore W (empU code j hj hN i y yblk))).1 = c'.1 ∧
             st.label i τ y = c ∧ IsGoodBlk P code j hj hN q i y yblk
          then st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk else 0 := by
    intro c
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun yblk _ => ?_
    rw [Finset.sum_eq_single (levelOfU P q (projCore W (empU code j hj hN i y yblk)))]
    · simp
    · intro v _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_comm]
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun yblk _ => ?_
  rw [Finset.sum_eq_single (st.label i τ y)]
  · simp
  · intro c _ hne; simp [hne.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Preservation of `DRInv` along an ordinary step (`DR §3`, with `ε = 0` under `ValidSchedule`). -/
lemma ordStep_DRInv {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n : ℕ}
    {code : FeedbackCode X Y n (exactMsgCount n (R0 W))} {b : ℚ}
    (hsched : ValidSchedule P n)
    {j l : ℕ} (hj : j + 1 ≤ P.H)
    {st : DRState P n j} (hinv : DRInv (Nat.le_of_succ_le hj) l code st)
    (q : Fin P.gridSize) :
    DRInv hj l code (ordStepDRState P n code b j hj (hsched.blk_pos j) st q) := by
  classical
  have hN := hsched.blk_pos j
  have hmono : tBnd P n j ≤ tBnd P n (j + 1) := tBnd_mono P n (Nat.le_succ j)
  let Q := (P.gridQ q).toSimplex
  have hQ := P.hGrid_QSet q
  have hq_split : qRem P n j = qRem P n (j + 1) + blkLen P n j := by
    unfold qRem blkLen
    have h1 := tBnd_le_n P n hj
    omega
  constructor
  · intro i τ y'
    dsimp only [ordStepDRState]
    let y := prefTake hmono y'
    let yblk := prefDrop hmono y'
    split_ifs
    · have h1 := (st.muAct_le_mu b i τ y).trans (hinv.dr1 i τ y)
      have h2 := blkTiltedProb_le_kappa_pow_mul_prodQ hQ code j hj i y yblk
      have hκ_pos : 0 < kappa W := kappa_pos W
      calc st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk
          ≤ (((kappa W) ^ qRem P n j)⁻¹ * st.pRef τ y) *
            ((kappa W) ^ blkLen P n j * ∏ s : Fin (blkLen P n j), Q (yblk s)) :=
            mul_le_mul h1 h2 (blkTiltedProb_nonneg hQ code j hj i y yblk)
              (mul_nonneg (inv_nonneg.mpr (pow_nonneg hκ_pos.le _)) (st.pRef_nonneg τ y))
        _ = ((kappa W) ^ qRem P n (j + 1))⁻¹ *
            (st.pRef τ y * ∏ s : Fin (blkLen P n j), Q (yblk s)) := by
            rw [hq_split, pow_add]
            have h1p : (kappa W) ^ qRem P n (j + 1) ≠ 0 := (pow_pos hκ_pos _).ne'
            have h2p : (kappa W) ^ blkLen P n j ≠ 0 := (pow_pos hκ_pos _).ne'
            field_simp [h1p, h2p]
    · exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (kappa_pos W).le _))
        (mul_nonneg (st.pRef_nonneg τ _) (Finset.prod_nonneg fun s _ => Q.nonneg _))
  · intro i τ y'
    dsimp only [ordStepDRState]
    let y := prefTake hmono y'
    let yblk := prefDrop hmono y'
    split_ifs with hgood
    · have hy'_eq : prefAppend hmono y yblk = y' := (splitEquiv hmono).left_inv y'
      have hpref_split : prefixProb W code.enc i (tBnd P n (j + 1)) (tBnd_le_n P n hj) y' =
          prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n (Nat.le_of_succ_le hj)) y *
          segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk := by
        conv_lhs => rw [← hy'_eq]
        exact prefixProb_prefAppend W code.enc i hmono (tBnd_le_n P n hj) y yblk
      let U := empU code j hj hN i y yblk
      let U' := projCore W U
      let v := levelOfU P q U'
      have hllr_eq := blkTiltedProb_eq_segProb_mul_exp_llr hQ code j hj hN i y yblk hgood.1
      have hllr_approx := llr_avg_approx_divCost hgood
      have hpsi_le := psiQ_empU_le_of_isGoodBlk hgood
      have herr_le := hsched.ord_llr j q U hpsi_le
      have hdiv_lt := (levelVal_levelOfU_bounds P q U').2
      have hdiv_le_L : (P.levelVal v : ℝ) ≤ W.L :=
        (levelVal_levelOfU_bounds P q U').1.trans (divCost_le_L W U' hQ)
      have havg_le : (∑ x : X, ∑ y₀ : Y, empJ code j hj i y yblk x y₀ * llrAtom W Q x y₀) ≤
          (P.levelVal v : ℝ) + 2 * (P.ν : ℝ) := by
        have habs := (abs_le.mp hllr_approx).2
        dsimp only [U, U', v] at *
        linarith
      have hN_le := blkLen_le_div_add_one P n j
      have hv_nn : 0 ≤ (P.levelVal v : ℝ) + 2 * (P.ν : ℝ) := by
        have h1 : 0 ≤ (P.levelVal v : ℝ) := by
          unfold DQParams.levelVal
          push_cast
          exact mul_nonneg (Nat.cast_nonneg _) (Rat.cast_pos.mpr P.hν_pos).le
        have h2 : 0 ≤ (P.ν : ℝ) := (Rat.cast_pos.mpr P.hν_pos).le
        linarith
      have hllr_exp_le : (blkLen P n j : ℝ) *
            (∑ x : X, ∑ y₀ : Y, empJ code j hj i y yblk x y₀ * llrAtom W Q x y₀) ≤
          (n : ℝ) * ((P.h : ℝ) * (P.levelVal v : ℝ) + 4 * (P.h : ℝ) * (P.ν : ℝ)) := by
        have hstep1 : (blkLen P n j : ℝ) *
            (∑ x : X, ∑ y₀ : Y, empJ code j hj i y yblk x y₀ * llrAtom W Q x y₀) ≤
            ((n : ℝ) * (P.h : ℝ) + 1) * ((P.levelVal v : ℝ) + 2 * (P.ν : ℝ)) := by
          calc (blkLen P n j : ℝ) * (∑ x : X, ∑ y₀ : Y, empJ code j hj i y yblk x y₀ * llrAtom W Q x y₀)
              ≤ (blkLen P n j : ℝ) * ((P.levelVal v : ℝ) + 2 * (P.ν : ℝ)) :=
                mul_le_mul_of_nonneg_left havg_le (Nat.cast_nonneg _)
            _ ≤ ((n : ℝ) * (P.h : ℝ) + 1) * ((P.levelVal v : ℝ) + 2 * (P.ν : ℝ)) :=
                mul_le_mul_of_nonneg_right hN_le hv_nn
        have hnhν_nn : 0 ≤ (n : ℝ) * (P.h : ℝ) * (P.ν : ℝ) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Rat.cast_pos.mpr P.h_pos).le)
            (Rat.cast_pos.mpr P.hν_pos).le
        linarith [hsched.ord_slack]
      have hcost_add : (P.costVal ⟨(st.label i τ y).1 + v.1, by
            have hc := (st.label i τ y).2
            have hv := v.2
            have hmul : (j + 1) * P.maxLevelIdx = j * P.maxLevelIdx + P.maxLevelIdx :=
              Nat.add_one_mul j P.maxLevelIdx
            change (st.label i τ y).1 < j * P.maxLevelIdx + 1 at hc
            change v.1 < P.maxLevelIdx + 1 at hv
            show (st.label i τ y).1 + v.1 < (j + 1) * P.maxLevelIdx + 1
            omega⟩ : ℝ) = (P.costVal (st.label i τ y) : ℝ) + (P.h : ℝ) * (P.levelVal v : ℝ) := by
        simp only [DQParams.costVal, DQParams.levelVal]
        push_cast
        ring
      have h1 := (st.muAct_le_mu b i τ y).trans (hinv.dr2 i τ y)
      rw [hllr_eq, hpref_split]
      have hseg_nn := segProb_nonneg W code.enc i hmono (tBnd_le_n P n hj) y yblk
      calc st.muAct b i τ y * (segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk *
            Real.exp ((blkLen P n j : ℝ) *
              ∑ x : X, ∑ y₀ : Y, empJ code j hj i y yblk x y₀ * llrAtom W Q x y₀))
          ≤ (st.pTime τ * (exactMsgCount n (R0 W) : ℝ)⁻¹ *
              prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n (Nat.le_of_succ_le hj)) y *
              Real.exp ((n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
                4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)))) *
            (segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk *
              Real.exp ((n : ℝ) * ((P.h : ℝ) * (P.levelVal v : ℝ) + 4 * (P.h : ℝ) * (P.ν : ℝ)))) := by
            apply mul_le_mul h1
            · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hllr_exp_le) hseg_nn
            · exact mul_nonneg hseg_nn (Real.exp_pos _).le
            · exact mul_nonneg (mul_nonneg (mul_nonneg (st.pTime_nonneg τ)
                (inv_nonneg.mpr (Nat.cast_nonneg _)))
                (prefixProb_nonneg W code.enc i (tBnd P n j) _ y)) (Real.exp_pos _).le
        _ = st.pTime τ * (exactMsgCount n (R0 W) : ℝ)⁻¹ *
              (prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n (Nat.le_of_succ_le hj)) y *
                segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk) *
              Real.exp ((n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) + (P.h : ℝ) * (P.levelVal v : ℝ) +
                4 * ((j + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.ν : ℝ) +
                (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ))) := by
            have hexp_mul :
                Real.exp ((n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
                  4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ))) *
                Real.exp ((n : ℝ) * ((P.h : ℝ) * (P.levelVal v : ℝ) + 4 * (P.h : ℝ) * (P.ν : ℝ))) =
                Real.exp ((n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) + (P.h : ℝ) * (P.levelVal v : ℝ) +
                  4 * ((j + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.ν : ℝ) +
                  (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ))) := by
              rw [← Real.exp_add]
              congr 1; push_cast; ring
            calc _ = st.pTime τ * (exactMsgCount n (R0 W) : ℝ)⁻¹ *
                  (prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n (Nat.le_of_succ_le hj)) y *
                    segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk) *
                  (Real.exp ((n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
                    4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ))) *
                   Real.exp ((n : ℝ) * ((P.h : ℝ) * (P.levelVal v : ℝ) + 4 * (P.h : ℝ) * (P.ν : ℝ)))) := by
                  ring
              _ = _ := by rw [hexp_mul]
        _ = _ := by rw [hcost_add]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (st.pTime_nonneg τ)
        (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (prefixProb_nonneg W code.enc i (tBnd P n (j + 1)) (tBnd_le_n P n hj) y'))
        (Real.exp_pos _).le

/-- Bad-path total mass upper bound on block `j` (`DR §3`). -/
noncomputable def badBlkBound (W : DMC X Y) {e : ℚ} (P : DQParams W e) (n j : ℕ) : ℝ :=
  (P.S_int : ℝ) * ((Fintype.card Y : ℝ) / Real.sqrt (blkLen P n j : ℝ)) + hiErrBound W P n +
  ((P.S_int : ℝ) + hiErrBound W P n) *
    (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / Real.sqrt (blkLen P n j : ℝ)) +
  ((P.S_int : ℝ) * Real.exp (-Real.sqrt (blkLen P n j : ℝ)) + hiErrBound W P n)

lemma tendsto_badBlkBound_zero (W : DMC X Y) {e : ℚ} (P : DQParams W e) (j : ℕ) :
    Tendsto (fun n => badBlkBound W P n j) atTop (nhds 0) := by
  have hblk_atTop : Tendsto (fun n : ℕ => (blkLen P n j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => blkLen_ge_sub_one P n j) (tendsto_blkLen_min_atTop P)
  have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt (blkLen P n j : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (fun x => (Real.sqrt_eq_rpow x).symm)).comp hblk_atTop
  have hinv_sqrt : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (blkLen P n j : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  have hexp_zero : Tendsto (fun n : ℕ => Real.exp (-Real.sqrt (blkLen P n j : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsqrt_atTop)
  have hhi := tendsto_hiErrBound_zero W P
  have h1 : Tendsto (fun n => (P.S_int : ℝ) * ((Fintype.card Y : ℝ) / Real.sqrt (blkLen P n j : ℝ)))
      atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (P.S_int : ℝ))).mul
      ((tendsto_const_nhds (x := (Fintype.card Y : ℝ))).mul hinv_sqrt)
  have h2 : Tendsto (fun n => ((P.S_int : ℝ) + hiErrBound W P n) *
      (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / Real.sqrt (blkLen P n j : ℝ)))
      atTop (nhds 0) := by
    have ha : Tendsto (fun n => (P.S_int : ℝ) + hiErrBound W P n) atTop (nhds ((P.S_int : ℝ) + 0)) :=
      tendsto_const_nhds.add hhi
    have hb : Tendsto (fun n => ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) /
        Real.sqrt (blkLen P n j : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (Fintype.card X : ℝ) * (Fintype.card Y : ℝ))).mul hinv_sqrt
    simpa using ha.mul hb
  have h3 : Tendsto (fun n => (P.S_int : ℝ) * Real.exp (-Real.sqrt (blkLen P n j : ℝ)) +
      hiErrBound W P n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hexp_zero).add hhi
  unfold badBlkBound
  simpa using ((h1.add hhi).add h2).add h3

/-- Total unpruned ordinary-extension mass on bad paths `¬ IsGoodBlk` (`DR §3`). -/
noncomputable def ordStepBadMass {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (st : DRState P n j) (q : Fin P.gridSize) : ℝ := by
  classical
  letI := st.fintypeTimes
  exact ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
    ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
      if ¬ IsGoodBlk P code j hj hN q i y yblk then
        st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk
      else 0

/-- **`DR §3` Concentration Bound**: Total unpruned ordinary-extension mass on `¬ IsGoodBlk`
    is at most `badBlkBound W P n j → 0`. -/
lemma ordStep_bad_mass_le {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ)
    {N₀ : ℕ} (hDM : ∀ j ≥ N₀, ∀ M : ℕ,
      ((P.S_int - 1 : ℕ) : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M)
    {n j l : ℕ} (hsched : ValidSchedule P n) (hN₀ : N₀ ≤ tailLen n)
    (hj : j + 1 ≤ P.H) (hl : l ≤ P.J)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W)))
    (hcode : avgErr W code ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))))
    {st : DRState P n j} (hinv : DRInv (Nat.le_of_succ_le hj) l code st)
    (q : Fin P.gridSize) :
    ordStepBadMass P n code b j hj (hsched.blk_pos j) st q ≤ badBlkBound W P n j := by
  classical
  let _ := st.fintypeTimes
  unfold ordStepBadMass
  have hN := hsched.blk_pos j
  have hN1 : 1 ≤ blkLen P n j := hN
  have hNp : (0 : ℝ) < (blkLen P n j : ℝ) := Nat.cast_pos.mpr hN
  have htol_pos : 0 < drTol (blkLen P n j) := drTol_pos hN
  have hmono : tBnd P n j ≤ tBnd P n (j + 1) := tBnd_mono P n (Nat.le_succ j)
  let Q := (P.gridQ q).toSimplex
  have hQ := P.hGrid_QSet q
  let pRefExt : st.Times → (Fin (tBnd P n (j + 1)) → Y) → ℝ := fun τ y' =>
    st.pRef τ (prefTake hmono y') * ∏ s : Fin (blkLen P n j), Q (prefDrop hmono y' s)
  let muExt : Fin (exactMsgCount n (R0 W)) → st.Times → (Fin (tBnd P n (j + 1)) → Y) → ℝ :=
    fun i τ y' =>
      st.muAct b i τ (prefTake hmono y') *
        blkTiltedProb Q code j hj i (prefTake hmono y') (prefDrop hmono y')
  have hpRefExt_nn : ∀ τ y', 0 ≤ pRefExt τ y' := fun τ y' =>
    mul_nonneg (st.pRef_nonneg τ _) (Finset.prod_nonneg fun s _ => Q.nonneg _)
  have hmuExt_nn : ∀ i τ y', 0 ≤ muExt i τ y' := fun i τ y' =>
    mul_nonneg (st.muAct_nonneg b i τ _) (blkTiltedProb_nonneg hQ code j hj i _ _)
  have hq_split : qRem P n j = qRem P n (j + 1) + blkLen P n j := by
    unfold qRem blkLen; have := tBnd_le_n P n hj; omega
  have hDR1_ext : ∀ i τ y', muExt i τ y' ≤ ((kappa W) ^ (n - tBnd P n (j + 1)))⁻¹ * pRefExt τ y' := by
    intro i τ y'
    let y := prefTake hmono y'
    let yblk := prefDrop hmono y'
    have h1 := (st.muAct_le_mu b i τ y).trans (hinv.dr1 i τ y)
    have h2 := blkTiltedProb_le_kappa_pow_mul_prodQ hQ code j hj i y yblk
    have hκ_pos : 0 < kappa W := kappa_pos W
    calc muExt i τ y'
        ≤ (((kappa W) ^ qRem P n j)⁻¹ * st.pRef τ y) *
          ((kappa W) ^ blkLen P n j * ∏ s : Fin (blkLen P n j), Q (yblk s)) :=
          mul_le_mul h1 h2 (blkTiltedProb_nonneg hQ code j hj i y yblk)
            (mul_nonneg (inv_nonneg.mpr (pow_nonneg hκ_pos.le _)) (st.pRef_nonneg τ y))
      _ = ((kappa W) ^ (n - tBnd P n (j + 1)))⁻¹ * pRefExt τ y' := by
          dsimp only [pRefExt]
          rw [hq_split, pow_add]
          unfold qRem
          have h1p : (kappa W) ^ (n - tBnd P n (j + 1)) ≠ 0 := (pow_pos hκ_pos _).ne'
          have h2p : (kappa W) ^ blkLen P n j ≠ 0 := (pow_pos hκ_pos _).ne'
          field_simp [h1p, h2p]
          ring
  have hDR2_ext : ∀ i τ y', muExt i τ y' ≤
      st.pTime τ * (exactMsgCount n (R0 W) : ℝ)⁻¹ *
        prefixProb W code.enc i (tBnd P n (j + 1)) (tBnd_le_n P n hj) y' *
        Real.exp ((n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n -
          ((n - tBnd P n (j + 1) : ℕ) : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) := by
    intro i τ y'
    let y := prefTake hmono y'
    let yblk := prefDrop hmono y'
    dsimp only [muExt]
    unfold DRState.muAct
    split_ifs with hex
    · rw [zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (st.pTime_nonneg τ)
        (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (prefixProb_nonneg W code.enc i (tBnd P n (j + 1)) (tBnd_le_n P n hj) y'))
        (Real.exp_pos _).le
    · have hex_false : P.isExited b j (st.label i τ y) = false := Bool.eq_false_iff.mpr hex
      have hmargin := dr2_exp_prefix_margin P b hsched.tail_le (Nat.le_of_succ_le hj) hl
        hmono (tBnd_le_n P n hj) hex_false
      have h1 := hinv.dr2 i τ y
      have h2 := blkTiltedProb_le_exp_L_mul_segProb hQ code j hj i y yblk
      have hjump_cost : (blkLen P n j : ℝ) * W.L ≤ (n : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) := by
        linarith [hsched.jump_cost j, R0_nonneg W]
      have hy'_eq : prefAppend hmono y yblk = y' := (splitEquiv hmono).left_inv y'
      have hpref_split : prefixProb W code.enc i (tBnd P n (j + 1)) (tBnd_le_n P n hj) y' =
          prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n (Nat.le_of_succ_le hj)) y *
          segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk := by
        conv_lhs => rw [← hy'_eq]
        exact prefixProb_prefAppend W code.enc i hmono (tBnd_le_n P n hj) y yblk
      have hexp_le : (n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
            4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)) +
          (blkLen P n j : ℝ) * W.L ≤
          (n : ℝ) * ((b : ℝ) + 4 * (e : ℝ)) + hiErrMargin W P n -
            ((n - tBnd P n (j + 1) : ℕ) : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ)) := by
        have hcomb : (n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
              4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)) +
            (n : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) =
            (n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
              4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) +
              ((l + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)) := by push_cast; ring
        linarith
      rw [hpref_split]
      calc st.mu i τ y * blkTiltedProb Q code j hj i y yblk
          ≤ (st.pTime τ * (exactMsgCount n (R0 W) : ℝ)⁻¹ *
              prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n (Nat.le_of_succ_le hj)) y *
              Real.exp ((n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
                4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)))) *
            (Real.exp ((blkLen P n j : ℝ) * W.L) *
              segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk) :=
            mul_le_mul h1 h2 (blkTiltedProb_nonneg hQ code j hj i y yblk)
              (mul_nonneg (mul_nonneg (mul_nonneg (st.pTime_nonneg τ)
                (inv_nonneg.mpr (Nat.cast_nonneg _)))
                (prefixProb_nonneg W code.enc i (tBnd P n j) _ y)) (Real.exp_pos _).le)
        _ = st.pTime τ * (exactMsgCount n (R0 W) : ℝ)⁻¹ *
              (prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n (Nat.le_of_succ_le hj)) y *
                segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk) *
              Real.exp ((n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
                4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)) +
                (blkLen P n j : ℝ) * W.L) := by
            rw [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
              (mul_nonneg (mul_nonneg (st.pTime_nonneg τ) (inv_nonneg.mpr (Nat.cast_nonneg _)))
                (mul_nonneg (prefixProb_nonneg W code.enc i (tBnd P n j) _ y)
                  (segProb_nonneg W code.enc i hmono (tBnd_le_n P n hj) y yblk)))
  have hq_ge : N₀ ≤ n - tBnd P n (j + 1) := hN₀.trans (tailLen_le_qRem P hsched.tail_le hj)
  -- Define the three failure events
  let bad1 : (Fin (blkLen P n j) → Y) → Prop :=
    fun yblk => ∃ y₀ : Y, drTol (blkLen P n j) < |empQ yblk y₀ - Q y₀|
  let bad2 : Fin (exactMsgCount n (R0 W)) → (Fin (tBnd P n j) → Y) → (Fin (blkLen P n j) → Y) → Prop :=
    fun i y yblk => ∃ x : X, ∃ y₀ : Y,
      drTol (blkLen P n j) <
        |empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀|
  let bad3 : Fin (exactMsgCount n (R0 W)) → (Fin (tBnd P n j) → Y) → (Fin (blkLen P n j) → Y) → Prop :=
    fun i y yblk => 0 < blkTiltedProb Q code j hj i y yblk ∧
      drTol (blkLen P n j) <
        ∑ x : X, empU code j hj hN i y yblk x * Real.log (kappa W * rowSuppMass W Q x)
  have hunion : ∀ i τ y yblk,
      (if ¬ IsGoodBlk P code j hj hN q i y yblk then
        st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) ≤
      (if bad1 yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) +
      (if bad2 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) +
      (if bad3 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) := by
    intro i τ y yblk
    have hnn : 0 ≤ st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk :=
      mul_nonneg (st.muAct_nonneg b i τ y) (blkTiltedProb_nonneg hQ code j hj i y yblk)
    by_cases hgood : IsGoodBlk P code j hj hN q i y yblk
    · simp only [hgood, not_true_eq_false, ↓reduceIte]
      have h1 : 0 ≤ if bad1 yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
        split_ifs <;> linarith
      have h2 : 0 ≤ if bad2 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
        split_ifs <;> linarith
      have h3 : 0 ≤ if bad3 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
        split_ifs <;> linarith
      linarith
    · simp only [hgood, not_false_eq_true, ↓reduceIte]
      by_cases hpos : 0 < blkTiltedProb Q code j hj i y yblk
      · have hor : bad1 yblk ∨ bad2 i y yblk ∨ bad3 i y yblk := by
          by_contra hnone
          push Not at hnone
          rcases hnone with ⟨hn1, hn2, hn3⟩
          apply hgood
          refine ⟨hpos, fun y₀ => ?_, fun x y₀ => ?_, ?_⟩
          · exact not_lt.mp fun hlt => hn1 ⟨y₀, hlt⟩
          · exact not_lt.mp fun hlt => hn2 ⟨x, y₀, hlt⟩
          · exact not_lt.mp fun hlt => hn3 ⟨hpos, hlt⟩
        rcases hor with hb1 | hb2 | hb3
        · have h2 : 0 ≤ if bad2 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
            split_ifs <;> linarith
          have h3 : 0 ≤ if bad3 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
            split_ifs <;> linarith
          simp only [hb1, ↓reduceIte]; linarith
        · have h1 : 0 ≤ if bad1 yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
            split_ifs <;> linarith
          have h3 : 0 ≤ if bad3 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
            split_ifs <;> linarith
          simp only [hb2, ↓reduceIte]; linarith
        · have h1 : 0 ≤ if bad1 yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
            split_ifs <;> linarith
          have h2 : 0 ≤ if bad2 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
            split_ifs <;> linarith
          simp only [hb3, ↓reduceIte]; linarith
      · have h0 : blkTiltedProb Q code j hj i y yblk = 0 :=
          le_antisymm (not_lt.mp hpos) (blkTiltedProb_nonneg hQ code j hj i y yblk)
        simp [h0]
  -- Bound 1: Output empirical deviation `bad1` via `causal_chebyshev` + `dr_subset_mass_bound`
  have hBound1 :
      (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if bad1 yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) ≤
      (P.S_int : ℝ) * ((Fintype.card Y : ℝ) / Real.sqrt (blkLen P n j : ℝ)) + hiErrBound W P n := by
    have hprob1 : ∑ yblk : Fin (blkLen P n j) → Y,
        (if bad1 yblk then (1 : ℝ) else 0) * (∏ s : Fin (blkLen P n j), Q (yblk s)) ≤
        (Fintype.card Y : ℝ) / Real.sqrt (blkLen P n j : ℝ) := by
      have hunion_y : ∀ yblk : Fin (blkLen P n j) → Y,
          (if bad1 yblk then (1 : ℝ) else 0) * (∏ s : Fin (blkLen P n j), Q (yblk s)) ≤
          ∑ y₀ : Y, if drTol (blkLen P n j) ≤ |empQ yblk y₀ - Q y₀| then
            ∏ s : Fin (blkLen P n j), Q (yblk s) else 0 := by
        intro yblk
        have hp_nn : 0 ≤ ∏ s : Fin (blkLen P n j), Q (yblk s) := Finset.prod_nonneg fun _ _ => Q.nonneg _
        split_ifs with hb
        · obtain ⟨y₀, hy₀⟩ := hb
          rw [one_mul]
          let fY : Y → ℝ := fun y' =>
            if drTol (blkLen P n j) ≤ |empQ yblk y' - Q y'| then
              ∏ s : Fin (blkLen P n j), Q (yblk s) else 0
          calc (∏ s : Fin (blkLen P n j), Q (yblk s))
              = fY y₀ := by dsimp only [fY]; simp [hy₀.le]
            _ ≤ ∑ y' : Y, fY y' := Finset.single_le_sum (f := fY)
                (fun y' _ => by dsimp only [fY]; split_ifs <;> [exact hp_nn; exact le_rfl])
                (Finset.mem_univ y₀)
        · rw [zero_mul]
          exact Finset.sum_nonneg fun y' _ => by split_ifs <;> [exact hp_nn; exact le_rfl]
      calc (∑ yblk : Fin (blkLen P n j) → Y,
              (if bad1 yblk then (1 : ℝ) else 0) * (∏ s : Fin (blkLen P n j), Q (yblk s)))
          ≤ ∑ yblk : Fin (blkLen P n j) → Y, ∑ y₀ : Y,
              if drTol (blkLen P n j) ≤ |empQ yblk y₀ - Q y₀| then
                ∏ s : Fin (blkLen P n j), Q (yblk s) else 0 :=
            Finset.sum_le_sum fun yblk _ => hunion_y yblk
        _ = ∑ y₀ : Y, ∑ yblk : Fin (blkLen P n j) → Y,
              if drTol (blkLen P n j) ≤ |empQ yblk y₀ - Q y₀| then
                ∏ s : Fin (blkLen P n j), Q (yblk s) else 0 := Finset.sum_comm
        _ ≤ ∑ _y₀ : Y, (1 / Real.sqrt (blkLen P n j : ℝ)) := by
            refine Finset.sum_le_sum fun y₀ _ => ?_
            let stepQ : (s : Fin (blkLen P n j)) → (Fin s.1 → Y) → Y → ℝ := fun _ _ a => Q a
            let D : (s : Fin (blkLen P n j)) → (Fin s.1 → Y) → Y → ℝ :=
              fun _ _ a => (if a = y₀ then (1 : ℝ) else 0) - Q y₀
            have hcheb := causal_chebyshev stepQ (fun _ _ a => Q.nonneg a) (fun _ _ => Q.sum_eq_one)
              D (fun _ _ => by
                dsimp only [stepQ, D]
                simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_eq_one, one_mul]
                rw [Finset.sum_eq_single y₀]
                · simp
                · intro a _ hne; simp [hne]
                · intro h; exact (h (Finset.mem_univ y₀)).elim)
              (B := 1) (ε := (blkLen P n j : ℝ) * drTol (blkLen P n j))
              zero_le_one (mul_pos hNp htol_pos) (fun _ _ a => by
                dsimp only [D]
                rw [abs_le]
                split_ifs <;> constructor <;> linarith [Q.nonneg y₀, Q.le_one y₀])
            have heq_lhs :
                (∑ yblk : Fin (blkLen P n j) → Y,
                  if drTol (blkLen P n j) ≤ |empQ yblk y₀ - Q y₀| then
                    ∏ s : Fin (blkLen P n j), Q (yblk s) else 0) =
                ∑ yblk : Fin (blkLen P n j) → Y,
                  if (blkLen P n j : ℝ) * drTol (blkLen P n j) ≤
                    |∑ s : Fin (blkLen P n j), D s (trajPref yblk s) (yblk s)| then
                    causalProb stepQ yblk else 0 := by
              refine Finset.sum_congr rfl fun yblk _ => ?_
              have hsumD : (∑ s : Fin (blkLen P n j), D s (trajPref yblk s) (yblk s)) =
                  (blkLen P n j : ℝ) * (empQ yblk y₀ - Q y₀) := by
                dsimp only [D, empQ]
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hNp.ne']
              rw [hsumD, abs_mul, abs_of_pos hNp]
              have hiff : drTol (blkLen P n j) ≤ |empQ yblk y₀ - Q y₀| ↔
                  (blkLen P n j : ℝ) * drTol (blkLen P n j) ≤
                    (blkLen P n j : ℝ) * |empQ yblk y₀ - Q y₀| :=
                (mul_le_mul_iff_right₀ hNp).symm
              simp only [hiff]
              rfl
            rw [heq_lhs]
            calc _ ≤ (blkLen P n j : ℝ) * (1 : ℝ) ^ 2 / ((blkLen P n j : ℝ) * drTol (blkLen P n j)) ^ 2 :=
                  hcheb
              _ = 1 / Real.sqrt (blkLen P n j : ℝ) := by
                  rw [one_pow, mul_one]; exact drTol_chebyshev_simp hN
        _ = (Fintype.card Y : ℝ) / Real.sqrt (blkLen P n j : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hrew1 :
        (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
          ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
            if bad1 yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) =
        ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times, ∑ y' : Fin (tBnd P n (j + 1)) → Y,
          if bad1 (prefDrop hmono y') then muExt i τ y' else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => ?_
      symm
      rw [← Equiv.sum_comp (splitEquiv hmono).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun yblk _ => ?_
      have h1 : prefTake hmono ((splitEquiv hmono).symm (y, yblk)) = y :=
        congr_arg Prod.fst ((splitEquiv hmono).apply_symm_apply (y, yblk))
      have h2 : prefDrop hmono ((splitEquiv hmono).symm (y, yblk)) = yblk :=
        congr_arg Prod.snd ((splitEquiv hmono).apply_symm_apply (y, yblk))
      simp only [muExt, h1, h2]
    rw [hrew1]
    have hmaster := dr_subset_mass_bound P b hDM (tBnd_le_n P n hj) hq_ge code hcode
      st.pTime st.pTime_nonneg st.pTime_sum pRefExt hpRefExt_nn muExt hmuExt_nn hDR2_ext
      (fun _ _ y' => bad1 (prefDrop hmono y'))
      (fun _ y' => if bad1 (prefDrop hmono y') then 1 else 0)
      (fun _ y' => by split_ifs <;> norm_num)
      (fun i τ y' hE => by simp only [hE, ↓reduceIte, one_mul]; exact hDR1_ext i τ y')
    refine hmaster.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) le_rfl)
    have hpRef_bad1 : (∑ τ : st.Times, ∑ y' : Fin (tBnd P n (j + 1)) → Y,
        (if bad1 (prefDrop hmono y') then (1 : ℝ) else 0) * pRefExt τ y') =
        ∑ yblk : Fin (blkLen P n j) → Y,
          (if bad1 yblk then (1 : ℝ) else 0) * ∏ s : Fin (blkLen P n j), Q (yblk s) := by
      have hinner : ∀ τ : st.Times,
          (∑ y' : Fin (tBnd P n (j + 1)) → Y,
            (if bad1 (prefDrop hmono y') then (1 : ℝ) else 0) * pRefExt τ y') =
          (∑ y : Fin (tBnd P n j) → Y, st.pRef τ y) *
          (∑ yblk : Fin (blkLen P n j) → Y,
            (if bad1 yblk then (1 : ℝ) else 0) * ∏ s : Fin (blkLen P n j), Q (yblk s)) := by
        intro τ
        rw [← Equiv.sum_comp (splitEquiv hmono).symm, Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun yblk _ => ?_
        have h1 : prefTake hmono ((splitEquiv hmono).symm (y, yblk)) = y :=
          congr_arg Prod.fst ((splitEquiv hmono).apply_symm_apply (y, yblk))
        have h2 : prefDrop hmono ((splitEquiv hmono).symm (y, yblk)) = yblk :=
          congr_arg Prod.snd ((splitEquiv hmono).apply_symm_apply (y, yblk))
        dsimp only [pRefExt]
        rw [h1, h2]
        ring
      simp_rw [hinner, ← Finset.sum_mul, st.pRef_sum, one_mul]
    rw [hpRef_bad1]
    exact hprob1
  -- Bound 2: Joint empirical deviation `bad2` via per-prefix `causal_chebyshev` + active mass cap
  have hBound2 :
      (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if bad2 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) ≤
      ((P.S_int : ℝ) + hiErrBound W P n) *
        (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / Real.sqrt (blkLen P n j : ℝ)) := by
    have hper : ∀ (i : Fin (exactMsgCount n (R0 W))) (y : Fin (tBnd P n j) → Y),
        (∑ yblk : Fin (blkLen P n j) → Y,
          if bad2 i y yblk then blkTiltedProb Q code j hj i y yblk else 0) ≤
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / Real.sqrt (blkLen P n j : ℝ) := by
      intro i y
      have hunion_xy : ∀ yblk : Fin (blkLen P n j) → Y,
          (if bad2 i y yblk then blkTiltedProb Q code j hj i y yblk else 0) ≤
          ∑ x : X, ∑ y₀ : Y,
            if drTol (blkLen P n j) ≤
              |empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀|
            then blkTiltedProb Q code j hj i y yblk else 0 := by
        intro yblk
        have hp_nn := blkTiltedProb_nonneg hQ code j hj i y yblk
        split_ifs with hb
        · obtain ⟨x, y₀, hxy⟩ := hb
          let fXY : X → Y → ℝ := fun x' y' =>
            if drTol (blkLen P n j) ≤
              |empJ code j hj i y yblk x' y' - empU code j hj hN i y yblk x' * tiltedKernel W Q x' y'|
            then blkTiltedProb Q code j hj i y yblk else 0
          have hinner : blkTiltedProb Q code j hj i y yblk ≤ ∑ y' : Y, fXY x y' := by
            calc blkTiltedProb Q code j hj i y yblk
                = fXY x y₀ := by dsimp only [fXY]; simp [hxy.le]
              _ ≤ ∑ y' : Y, fXY x y' := Finset.single_le_sum (f := fun y' => fXY x y')
                  (fun y' _ => by dsimp only [fXY]; split_ifs <;> [exact hp_nn; exact le_rfl])
                  (Finset.mem_univ y₀)
          exact hinner.trans (Finset.single_le_sum (f := fun x' => ∑ y' : Y, fXY x' y')
            (fun x' _ => Finset.sum_nonneg fun y' _ => by
              dsimp only [fXY]; split_ifs <;> [exact hp_nn; exact le_rfl])
            (Finset.mem_univ x))
        · exact Finset.sum_nonneg fun x' _ =>
            Finset.sum_nonneg fun y' _ => by split_ifs <;> [exact hp_nn; exact le_rfl]
      calc (∑ yblk : Fin (blkLen P n j) → Y,
              if bad2 i y yblk then blkTiltedProb Q code j hj i y yblk else 0)
          ≤ ∑ yblk : Fin (blkLen P n j) → Y, ∑ x : X, ∑ y₀ : Y,
              if drTol (blkLen P n j) ≤
                |empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀|
              then blkTiltedProb Q code j hj i y yblk else 0 :=
            Finset.sum_le_sum fun yblk _ => hunion_xy yblk
        _ = ∑ x : X, ∑ y₀ : Y, ∑ yblk : Fin (blkLen P n j) → Y,
              if drTol (blkLen P n j) ≤
                |empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀|
              then blkTiltedProb Q code j hj i y yblk else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ ≤ ∑ _x : X, ∑ _y₀ : Y, (1 / Real.sqrt (blkLen P n j : ℝ)) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y₀ _ => ?_
            let stepP := blkStepProb Q code j hj i y
            let D : (s : Fin (blkLen P n j)) → (Fin s.1 → Y) → Y → ℝ := fun s pref a =>
              have hstep : tBnd P n j + s.1 < n := by
                have h1 := tBnd_le_n P n hj
                have h2 : tBnd P n j ≤ tBnd P n (j + 1) := tBnd_mono P n (Nat.le_succ j)
                have hs := s.2
                unfold blkLen at hs; omega
              if code.enc.encode ⟨tBnd P n j + s.1, hstep⟩ i (concatUpTo y pref) = x then
                (if a = y₀ then (1 : ℝ) else 0) - tiltedKernel W Q x y₀
              else 0
            have hcheb := causal_chebyshev stepP (blkStepProb_nonneg hQ code j hj i y)
              (blkStepProb_sum_one hQ code j hj i y) D
              (fun s pref => by
                dsimp only [stepP, blkStepProb, D]
                split_ifs with hx
                · rw [hx]
                  have hVsum : ∑ a : Y, tiltedKernel W Q x a = 1 := (tiltedSimplex W hQ x).sum_eq_one
                  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hVsum, one_mul]
                  rw [Finset.sum_eq_single y₀]
                  · simp
                  · intro a _ hne; simp [hne]
                  · intro h; exact (h (Finset.mem_univ y₀)).elim
                · simp)
              (B := 1) (ε := (blkLen P n j : ℝ) * drTol (blkLen P n j))
              zero_le_one (mul_pos hNp htol_pos) (fun s pref a => by
                dsimp only [D]
                have hV0 : 0 ≤ tiltedKernel W Q x y₀ := (tiltedSimplex W hQ x).nonneg y₀
                have hV1 : tiltedKernel W Q x y₀ ≤ 1 := (tiltedSimplex W hQ x).le_one y₀
                split_ifs
                · rw [abs_le]; constructor <;> linarith
                · rw [abs_le]; constructor <;> linarith
                · simp)
            have heq_lhs :
                (∑ yblk : Fin (blkLen P n j) → Y,
                  if drTol (blkLen P n j) ≤
                    |empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀|
                  then blkTiltedProb Q code j hj i y yblk else 0) =
                ∑ yblk : Fin (blkLen P n j) → Y,
                  if (blkLen P n j : ℝ) * drTol (blkLen P n j) ≤
                    |∑ s : Fin (blkLen P n j), D s (trajPref yblk s) (yblk s)|
                  then causalProb stepP yblk else 0 := by
              refine Finset.sum_congr rfl fun yblk _ => ?_
              have hsumD : (∑ s : Fin (blkLen P n j), D s (trajPref yblk s) (yblk s)) =
                  (blkLen P n j : ℝ) *
                    (empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀) := by
                have hterm : ∀ s : Fin (blkLen P n j),
                    D s (trajPref yblk s) (yblk s) =
                    (if blkInput code j hj i y yblk s = x ∧ yblk s = y₀ then (1 : ℝ) else 0) -
                    (if blkInput code j hj i y yblk s = x then (1 : ℝ) else 0) * tiltedKernel W Q x y₀ := by
                  intro s
                  dsimp only [D, blkInput]
                  split_ifs <;> simp_all
                simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
                dsimp only [empJ, empU]
                rw [mul_sub, mul_div_cancel₀ _ hNp.ne', ← mul_assoc, mul_div_cancel₀ _ hNp.ne']
              rw [hsumD, abs_mul, abs_of_pos hNp]
              have hiff : drTol (blkLen P n j) ≤
                  |empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀| ↔
                  (blkLen P n j : ℝ) * drTol (blkLen P n j) ≤
                    (blkLen P n j : ℝ) *
                      |empJ code j hj i y yblk x y₀ - empU code j hj hN i y yblk x * tiltedKernel W Q x y₀| :=
                (mul_le_mul_iff_right₀ hNp).symm
              simp only [hiff]
              rfl
            rw [heq_lhs]
            calc _ ≤ (blkLen P n j : ℝ) * (1 : ℝ) ^ 2 / ((blkLen P n j : ℝ) * drTol (blkLen P n j)) ^ 2 :=
                  hcheb
              _ = 1 / Real.sqrt (blkLen P n j : ℝ) := by
                  rw [one_pow, mul_one]; exact drTol_chebyshev_simp hN
        _ = ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / Real.sqrt (blkLen P n j : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]
    have hact_le := drInv_active_mass_le b hDM hsched.tail_le hN₀ (Nat.le_of_succ_le hj) hl code hcode hinv
    calc (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
            ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
              if bad2 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0)
        = ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times, ∑ y : Fin (tBnd P n j) → Y,
            st.muAct b i τ y * (∑ yblk : Fin (blkLen P n j) → Y,
              if bad2 i y yblk then blkTiltedProb Q code j hj i y yblk else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ =>
            Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun yblk _ => by split_ifs <;> simp
      _ ≤ ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times, ∑ y : Fin (tBnd P n j) → Y,
            st.muAct b i τ y * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) /
              Real.sqrt (blkLen P n j : ℝ)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hper i y) (st.muAct_nonneg b i τ y)
      _ = (∑ i, ∑ τ, ∑ y, st.muAct b i τ y) *
            (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / Real.sqrt (blkLen P n j : ℝ)) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ ((P.S_int : ℝ) + hiErrBound W P n) *
            (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / Real.sqrt (blkLen P n j : ℝ)) :=
          mul_le_mul_of_nonneg_right hact_le (by positivity)
  -- Bound 3: Slack log-sum deviation `bad3` via ratio bound + `dr_subset_mass_bound` (Case c)
  have hBound3 :
      (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if bad3 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) ≤
      (P.S_int : ℝ) * Real.exp (-Real.sqrt (blkLen P n j : ℝ)) + hiErrBound W P n := by
    have hrew3 :
        (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
          ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
            if bad3 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) =
        ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times, ∑ y' : Fin (tBnd P n (j + 1)) → Y,
          if bad3 i (prefTake hmono y') (prefDrop hmono y') then muExt i τ y' else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => ?_
      symm
      rw [← Equiv.sum_comp (splitEquiv hmono).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun yblk _ => ?_
      have h1 : prefTake hmono ((splitEquiv hmono).symm (y, yblk)) = y :=
        congr_arg Prod.fst ((splitEquiv hmono).apply_symm_apply (y, yblk))
      have h2 : prefDrop hmono ((splitEquiv hmono).symm (y, yblk)) = yblk :=
        congr_arg Prod.snd ((splitEquiv hmono).apply_symm_apply (y, yblk))
      simp only [muExt, h1, h2]
    rw [hrew3]
    have hcap3 : ∀ i τ y', bad3 i (prefTake hmono y') (prefDrop hmono y') →
        muExt i τ y' ≤ Real.exp (-Real.sqrt (blkLen P n j : ℝ)) *
          ((kappa W) ^ (n - tBnd P n (j + 1)))⁻¹ * pRefExt τ y' := by
      intro i τ y' hb3
      let y := prefTake hmono y'
      let yblk := prefDrop hmono y'
      have hblk_ratio : blkTiltedProb Q code j hj i y yblk =
          ((kappa W) ^ (blkLen P n j) * ∏ s : Fin (blkLen P n j), Q (yblk s)) *
          Real.exp (-(blkLen P n j : ℝ) *
            ∑ x : X, empU code j hj hN i y yblk x * Real.log (kappa W * rowSuppMass W Q x)) := by
        have hsum_log : (blkLen P n j : ℝ) *
            ∑ x : X, empU code j hj hN i y yblk x * Real.log (kappa W * rowSuppMass W Q x) =
            ∑ s : Fin (blkLen P n j), Real.log (kappa W * rowSuppMass W Q (blkInput code j hj i y yblk s)) :=
          (sum_blk_fn_eq_mul_empU code j hj hN i y yblk
            (fun x => Real.log (kappa W * rowSuppMass W Q x))).symm
        rw [neg_mul, hsum_log, ← Finset.sum_neg_distrib, Real.exp_sum]
        unfold blkTiltedProb causalProb
        have hconst : (kappa W) ^ (blkLen P n j) = ∏ _s : Fin (blkLen P n j), kappa W := by simp
        rw [hconst, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ => ?_
        have hstep_pos : 0 < tiltedKernel W Q (blkInput code j hj i y yblk s) (yblk s) := by
          by_contra hle
          have h0 : blkStepProb Q code j hj i y s (trajPref yblk s) (yblk s) = 0 :=
            le_antisymm (not_lt.mp hle) (blkStepProb_nonneg hQ code j hj i y s _ _)
          have hp0 : blkTiltedProb Q code j hj i y yblk = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ s) h0
          linarith [hb3.1]
        have hW_pos : 0 < W.prob (blkInput code j hj i y yblk s) (yblk s) := by
          unfold tiltedKernel at hstep_pos
          by_contra hle
          simp only [hle, ↓reduceIte] at hstep_pos
          exact lt_irrefl 0 hstep_pos
        have hrow_pos : 0 < rowSuppMass W Q (blkInput code j hj i y yblk s) :=
          rowSuppMass_pos_of_mem_optOutputDists W hQ _
        have hκ_pos : 0 < kappa W := kappa_pos W
        rw [Real.exp_neg, Real.exp_log (mul_pos hκ_pos hrow_pos)]
        change tiltedKernel W Q (blkInput code j hj i y yblk s) (yblk s) = _
        unfold tiltedKernel
        simp only [hW_pos, ↓reduceIte]
        field_simp [hκ_pos.ne', hrow_pos.ne']
      have hexp_le : Real.exp (-(blkLen P n j : ℝ) *
          ∑ x : X, empU code j hj hN i y yblk x * Real.log (kappa W * rowSuppMass W Q x)) ≤
          Real.exp (-Real.sqrt (blkLen P n j : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h1 : (blkLen P n j : ℝ) * drTol (blkLen P n j) <
            (blkLen P n j : ℝ) * ∑ x : X, empU code j hj hN i y yblk x *
              Real.log (kappa W * rowSuppMass W Q x) :=
          mul_lt_mul_of_pos_left hb3.2 hNp
        have h2 := mul_drTol_ge_sqrt hN1
        linarith
      have h1 := (st.muAct_le_mu b i τ y).trans (hinv.dr1 i τ y)
      have hκ_pos : 0 < kappa W := kappa_pos W
      have hprodQ_nn : 0 ≤ ∏ s : Fin (blkLen P n j), Q (yblk s) :=
        Finset.prod_nonneg fun _ _ => Q.nonneg _
      change st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk ≤ _
      rw [hblk_ratio]
      calc st.muAct b i τ y *
            (((kappa W) ^ blkLen P n j * ∏ s : Fin (blkLen P n j), Q (yblk s)) *
              Real.exp (-(blkLen P n j : ℝ) *
                ∑ x : X, empU code j hj hN i y yblk x * Real.log (kappa W * rowSuppMass W Q x)))
          ≤ (((kappa W) ^ qRem P n j)⁻¹ * st.pRef τ y) *
            (((kappa W) ^ blkLen P n j * ∏ s : Fin (blkLen P n j), Q (yblk s)) *
              Real.exp (-Real.sqrt (blkLen P n j : ℝ))) := by
            apply mul_le_mul h1
            · exact mul_le_mul_of_nonneg_left hexp_le
                (mul_nonneg (pow_nonneg hκ_pos.le _) hprodQ_nn)
            · exact mul_nonneg (mul_nonneg (pow_nonneg hκ_pos.le _) hprodQ_nn) (Real.exp_pos _).le
            · exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hκ_pos.le _)) (st.pRef_nonneg τ y)
        _ = Real.exp (-Real.sqrt (blkLen P n j : ℝ)) *
            ((kappa W) ^ (n - tBnd P n (j + 1)))⁻¹ * pRefExt τ y' := by
            dsimp only [pRefExt]
            rw [hq_split, pow_add]
            unfold qRem
            have h1p : (kappa W) ^ (n - tBnd P n (j + 1)) ≠ 0 := (pow_pos hκ_pos _).ne'
            have h2p : (kappa W) ^ blkLen P n j ≠ 0 := (pow_pos hκ_pos _).ne'
            field_simp [h1p, h2p]
            ring
    have hmaster := dr_subset_mass_bound P b hDM (tBnd_le_n P n hj) hq_ge code hcode
      st.pTime st.pTime_nonneg st.pTime_sum pRefExt hpRefExt_nn muExt hmuExt_nn hDR2_ext
      (fun i _ y' => bad3 i (prefTake hmono y') (prefDrop hmono y'))
      (fun _ _ => Real.exp (-Real.sqrt (blkLen P n j : ℝ)))
      (fun _ _ => (Real.exp_pos _).le) hcap3
    have hpRefExt_sum : ∑ τ : st.Times, ∑ y' : Fin (tBnd P n (j + 1)) → Y, pRefExt τ y' = 1 :=
      (ordStepDRState P n code b j hj hN st q).pRef_sum
    have hsum_const : (∑ τ : st.Times, ∑ y' : Fin (tBnd P n (j + 1)) → Y,
        Real.exp (-Real.sqrt (blkLen P n j : ℝ)) * pRefExt τ y') =
        Real.exp (-Real.sqrt (blkLen P n j : ℝ)) := by
      simp_rw [← Finset.mul_sum, hpRefExt_sum, mul_one]
    rw [hsum_const] at hmaster
    exact hmaster
  -- Sum the 3 bounds
  have hsum3 :
      (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if ¬ IsGoodBlk P code j hj hN q i y yblk then
            st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) ≤
      (∑ i, ∑ τ, ∑ y, ∑ yblk, if bad1 yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) +
      (∑ i, ∑ τ, ∑ y, ∑ yblk, if bad2 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) +
      (∑ i, ∑ τ, ∑ y, ∑ yblk, if bad3 i y yblk then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ =>
      Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun yblk _ => hunion i τ y yblk
  unfold badBlkBound
  linarith

/-- Mass conservation gap on a single bin `c`: `0 ≤ activeCoeff * binMass - ∑ v, ∑ x, alloc ≤ badBlkBound`. -/
lemma ordStepAlloc_mass_conserv_bounds {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ)
    {N₀ : ℕ} (hDM : ∀ j ≥ N₀, ∀ M : ℕ,
      ((P.S_int - 1 : ℕ) : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M)
    {n j l : ℕ} (hsched : ValidSchedule P n) (hN₀ : N₀ ≤ tailLen n)
    (hj : j + 1 ≤ P.H) (hl : l ≤ P.J)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W)))
    (hcode : avgErr W code ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))))
    {st : DRState P n j} (hinv : DRInv (Nat.le_of_succ_le hj) l code st)
    (q : Fin P.gridSize) (c : P.CostIdx j) :
    let hN := hsched.blk_pos j
    0 ≤ (P.activeCoeff b j c : ℝ) * st.binMass c -
      ∑ v : P.LevelIdx, ∑ x : X, ordStepAlloc P n code b j hj hN st q c v x ∧
    (P.activeCoeff b j c : ℝ) * st.binMass c -
      ∑ v : P.LevelIdx, ∑ x : X, ordStepAlloc P n code b j hj hN st q c v x ≤
      badBlkBound W P n j := by
  classical
  let _ := st.fintypeTimes
  have hN := hsched.blk_pos j
  let Q := (P.gridQ q).toSimplex
  have hQ := P.hGrid_QSet q
  have hLHS : (P.activeCoeff b j c : ℝ) * st.binMass c =
      ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if st.label i τ y = c then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
    unfold DRState.binMass DRState.muAct DQParams.activeCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hlab : st.label i τ y = c
    · simp only [hlab, ↓reduceIte]
      rw [← Finset.mul_sum, blkTiltedProb_sum_one hQ code j hj i y, mul_one]
      split_ifs <;> simp
    · simp [hlab]
  have hRHS : (∑ v : P.LevelIdx, ∑ x : X, ordStepAlloc P n code b j hj hN st q c v x) =
      ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if st.label i τ y = c ∧ IsGoodBlk P code j hj hN q i y yblk then
            st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
    have hinner : ∀ v : P.LevelIdx,
        (∑ x : X, ordStepAlloc P n code b j hj hN st q c v x) =
        ∑ i, ∑ τ, ∑ y, ∑ yblk,
          if st.label i τ y = c ∧ IsGoodBlk P code j hj hN q i y yblk ∧
             levelOfU P q (projCore W (empU code j hj hN i y yblk)) = v
          then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
      intro v
      unfold ordStepAlloc
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun yblk _ => ?_
      split_ifs
      · rw [← Finset.mul_sum, (projCore W _).sum_eq_one, mul_one]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun yblk _ => ?_
    rw [Finset.sum_eq_single (levelOfU P q (projCore W (empU code j hj hN i y yblk)))]
    · simp
    · intro v _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdiff : (P.activeCoeff b j c : ℝ) * st.binMass c -
      ∑ v : P.LevelIdx, ∑ x : X, ordStepAlloc P n code b j hj hN st q c v x =
      ∑ i, ∑ τ, ∑ y, ∑ yblk,
        if st.label i τ y = c ∧ ¬ IsGoodBlk P code j hj hN q i y yblk then
          st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0 := by
    rw [hLHS, hRHS]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun yblk _ => ?_
    by_cases h1 : st.label i τ y = c <;> by_cases h2 : IsGoodBlk P code j hj hN q i y yblk <;>
      simp [h1, h2]
  dsimp only
  rw [hdiff]
  constructor
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun τ _ =>
      Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun yblk _ => ?_
    split_ifs
    · exact mul_nonneg (st.muAct_nonneg b i τ y) (blkTiltedProb_nonneg hQ code j hj i y yblk)
    · exact le_rfl
  · refine le_trans ?_ (ordStep_bad_mass_le P b hDM hsched hN₀ hj hl code hcode hinv q)
    unfold ordStepBadMass
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ =>
      Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun yblk _ => ?_
    by_cases h1 : st.label i τ y = c <;> by_cases h2 : IsGoodBlk P code j hj hN q i y yblk
    · simp [h1, h2]
    · simp [h1, h2, Q]
    · simp [h1, h2]
    · simp [h1, h2, mul_nonneg (st.muAct_nonneg b i τ y) (blkTiltedProb_nonneg hQ code j hj i y yblk)]

end CompactnessAndDR3

/-! ### 4. `DR §4` Hidden Uniform Forced-Jump Extension & Exact Causal Marginalization -/

section JumpStepDR4

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- Causal step distribution with output forced to `y_jump` at step `T` and tilted kernel `V_{Q,x}`
    at all steps `s ≠ T`. Every row sums to `1`. -/
noncomputable def jumpStepProb {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    (Q : Simplex Y) (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (T : Fin (blkLen P n j)) (y_jump : Y)
    (s : Fin (blkLen P n j)) (pref : Fin s.1 → Y) (a : Y) : ℝ :=
  letI := Classical.decEq Y
  if s = T then (if a = y_jump then 1 else 0)
  else blkStepProb Q code j hj i y s pref a

lemma jumpStepProb_nonneg {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (T : Fin (blkLen P n j)) (y_jump : Y)
    (s : Fin (blkLen P n j)) (pref : Fin s.1 → Y) (a : Y) :
    0 ≤ jumpStepProb Q code j hj i y T y_jump s pref a := by
  classical
  unfold jumpStepProb
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact blkStepProb_nonneg hQ code j hj i y s pref a

lemma jumpStepProb_sum_one {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (T : Fin (blkLen P n j)) (y_jump : Y)
    (s : Fin (blkLen P n j)) (pref : Fin s.1 → Y) :
    ∑ a : Y, jumpStepProb Q code j hj i y T y_jump s pref a = 1 := by
  classical
  unfold jumpStepProb
  split_ifs
  · rw [Finset.sum_eq_single y_jump]
    · simp
    · intro a _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ y_jump)).elim
  · exact blkStepProb_sum_one hQ code j hj i y s pref

/-- Public reference block factor with output forced to `y_jump` at step `T`. -/
noncomputable def jumpRefProd {N : ℕ} (Q : Simplex Y) (T : Fin N) (y_jump : Y)
    (yblk : Fin N → Y) : ℝ :=
  letI := Classical.decEq Y
  ∏ s : Fin N, if s = T then (if yblk s = y_jump then (1 : ℝ) else 0) else Q (yblk s)

omit [Nonempty X] in
lemma jumpRefProd_nonneg {N : ℕ} (Q : Simplex Y) (T : Fin N) (y_jump : Y) (yblk : Fin N → Y) :
    0 ≤ jumpRefProd Q T y_jump yblk := by
  classical
  unfold jumpRefProd
  refine Finset.prod_nonneg fun s _ => ?_
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact Q.nonneg _

omit [Nonempty X] in
lemma jumpRefProd_sum_one {N : ℕ} (Q : Simplex Y) (T : Fin N) (y_jump : Y) :
    ∑ yblk : Fin N → Y, jumpRefProd Q T y_jump yblk = 1 := by
  classical
  unfold jumpRefProd
  have h := (Fintype.prod_sum (fun (s : Fin N) (a : Y) =>
    if s = T then (if a = y_jump then (1 : ℝ) else 0) else Q a)).symm
  rw [h]
  refine Finset.prod_eq_one fun s _ => ?_
  split_ifs
  · rw [Finset.sum_eq_single y_jump]
    · simp
    · intro a _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ y_jump)).elim
  · exact Q.sum_eq_one

/-- Message block jump factor: forces `y_jump` at step `T`, multiplies by `κ` if `y_jump ∈ S_{X_T}`,
    else `0`, and evolves by `V_{Q, X_s}` at all steps `s ≠ T`. -/
noncomputable def blkJumpFactor {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    (Q : Simplex Y) (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (T : Fin (blkLen P n j)) (y_jump : Y)
    (yblk : Fin (blkLen P n j) → Y) : ℝ :=
  causalProb (jumpStepProb Q code j hj i y T y_jump) yblk *
    (if 0 < W.prob (blkInput code j hj i y yblk T) y_jump then kappa W else 0)

lemma blkJumpFactor_nonneg {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (T : Fin (blkLen P n j)) (y_jump : Y)
    (yblk : Fin (blkLen P n j) → Y) :
    0 ≤ blkJumpFactor Q code j hj i y T y_jump yblk := by
  unfold blkJumpFactor
  refine mul_nonneg (causalProb_nonneg (jumpStepProb_nonneg hQ code j hj i y T y_jump) yblk) ?_
  split_ifs
  · exact (kappa_pos W).le
  · exact le_rfl

lemma blkJumpFactor_le_kappa_pow_mul_jumpRefProd {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (T : Fin (blkLen P n j)) (y_jump : Y)
    (yblk : Fin (blkLen P n j) → Y) :
    blkJumpFactor Q code j hj i y T y_jump yblk ≤
      (kappa W) ^ (blkLen P n j) * jumpRefProd Q T y_jump yblk := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hfactor : ∀ s : Fin (blkLen P n j),
      (if s = T then jumpStepProb Q code j hj i y T y_jump s (trajPref yblk s) (yblk s) *
          (if 0 < W.prob (blkInput code j hj i y yblk T) y_jump then kappa W else 0)
        else jumpStepProb Q code j hj i y T y_jump s (trajPref yblk s) (yblk s)) ≤
      kappa W * (if s = T then (if yblk s = y_jump then (1 : ℝ) else 0) else Q (yblk s)) := by
    intro s
    unfold jumpStepProb
    by_cases hs : s = T
    · simp only [hs, ↓reduceIte]
      by_cases hy : yblk T = y_jump <;> by_cases hW : 0 < W.prob (blkInput code j hj i y yblk T) y_jump <;>
        simp [hy, hW, hκ_pos.le]
    · simp only [hs, ↓reduceIte]
      exact tiltedKernel_le_kappa_mul hQ _ _
  have hprod_eq : blkJumpFactor Q code j hj i y T y_jump yblk =
      ∏ s : Fin (blkLen P n j),
        if s = T then jumpStepProb Q code j hj i y T y_jump s (trajPref yblk s) (yblk s) *
            (if 0 < W.prob (blkInput code j hj i y yblk T) y_jump then kappa W else 0)
        else jumpStepProb Q code j hj i y T y_jump s (trajPref yblk s) (yblk s) := by
    unfold blkJumpFactor causalProb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ T)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ T)]
    simp only [↓reduceIte]
    have hrest :
        (∏ s ∈ Finset.univ.erase T,
          if s = T then jumpStepProb Q code j hj i y T y_jump s (trajPref yblk s) (yblk s) *
              (if 0 < W.prob (blkInput code j hj i y yblk T) y_jump then kappa W else 0)
          else jumpStepProb Q code j hj i y T y_jump s (trajPref yblk s) (yblk s)) =
        ∏ s ∈ Finset.univ.erase T,
          jumpStepProb Q code j hj i y T y_jump s (trajPref yblk s) (yblk s) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have hne : s ≠ T := Finset.ne_of_mem_erase hs
      simp [hne]
    rw [hrest]
    ring
  rw [hprod_eq]
  calc ∏ s : Fin (blkLen P n j),
          (if s = T then jumpStepProb Q code j hj i y T y_jump s (trajPref yblk s) (yblk s) *
              (if 0 < W.prob (blkInput code j hj i y yblk T) y_jump then kappa W else 0)
          else jumpStepProb Q code j hj i y T y_jump s (trajPref yblk s) (yblk s))
      ≤ ∏ s : Fin (blkLen P n j),
          (kappa W * (if s = T then (if yblk s = y_jump then (1 : ℝ) else 0) else Q (yblk s))) := by
        refine prod_le_prod_nonneg Finset.univ _ _ (fun s _ => ?_) (fun s _ => hfactor s)
        split_ifs
        · exact mul_nonneg (jumpStepProb_nonneg hQ code j hj i y T y_jump s _ _) hκ_pos.le
        · simp
        · exact jumpStepProb_nonneg hQ code j hj i y T y_jump s _ _
    _ = (kappa W) ^ (blkLen P n j) * jumpRefProd Q T y_jump yblk := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rfl

lemma blkJumpFactor_le_exp_L_add_R0_mul_segProb {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (T : Fin (blkLen P n j)) (y_jump : Y)
    (yblk : Fin (blkLen P n j) → Y) :
    blkJumpFactor Q code j hj i y T y_jump yblk ≤
      Real.exp ((blkLen P n j : ℝ) * W.L + R0 W) *
        segProb W code.enc i (tBnd_mono P n (Nat.le_succ j)) (tBnd_le_n P n hj) y yblk := by
  classical
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ_exp : kappa W = Real.exp (R0 W) := by unfold R0; exact (Real.exp_log hκ_pos).symm
  by_cases hcond : yblk T = y_jump ∧ 0 < W.prob (blkInput code j hj i y yblk T) y_jump
  · have hT_bound : jumpStepProb Q code j hj i y T y_jump T (trajPref yblk T) (yblk T) *
        (if 0 < W.prob (blkInput code j hj i y yblk T) y_jump then kappa W else 0) ≤
        (Real.exp W.L * Real.exp (R0 W)) * W.prob (blkInput code j hj i y yblk T) (yblk T) := by
      unfold jumpStepProb
      simp only [↓reduceIte, hcond.1, hcond.2, one_mul, hκ_exp]
      have hWp : 0 < W.prob (blkInput code j hj i y yblk T) (yblk T) := hcond.1 ▸ hcond.2
      have hmin : Real.exp (-W.L) ≤ W.prob (blkInput code j hj i y yblk T) (yblk T) := W.exp_neg_L_le hWp
      have h1 : 1 ≤ Real.exp W.L * W.prob (blkInput code j hj i y yblk T) (yblk T) := by
        have hmul := mul_le_mul_of_nonneg_left hmin (Real.exp_pos W.L).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        exact hmul
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (R0 W)).le
      rw [hcond.1] at h2
      linarith
    have hprod_eq : blkJumpFactor Q code j hj i y T y_jump yblk =
        (jumpStepProb Q code j hj i y T y_jump T (trajPref yblk T) (yblk T) *
          (if 0 < W.prob (blkInput code j hj i y yblk T) y_jump then kappa W else 0)) *
        ∏ s ∈ Finset.univ.erase T,
          blkStepProb Q code j hj i y s (trajPref yblk s) (yblk s) := by
      unfold blkJumpFactor causalProb
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ T)]
      have hrest :
          (∏ s ∈ Finset.univ.erase T,
            jumpStepProb Q code j hj i y T y_jump s (trajPref yblk s) (yblk s)) =
          ∏ s ∈ Finset.univ.erase T,
            blkStepProb Q code j hj i y s (trajPref yblk s) (yblk s) := by
        refine Finset.prod_congr rfl fun s hs => ?_
        have hne : s ≠ T := Finset.ne_of_mem_erase hs
        unfold jumpStepProb
        simp [hne]
      rw [hrest]
      ring
    have hrest_le :
        (∏ s ∈ Finset.univ.erase T, blkStepProb Q code j hj i y s (trajPref yblk s) (yblk s)) ≤
        ∏ s ∈ Finset.univ.erase T,
          (Real.exp W.L * W.prob (blkInput code j hj i y yblk s) (yblk s)) :=
      prod_le_prod_nonneg (Finset.univ.erase T) _ _
        (fun s _ => blkStepProb_nonneg hQ code j hj i y s _ _)
        (fun s _ => tiltedKernel_le_exp_L_mul hQ _ _)
    rw [hprod_eq]
    calc (jumpStepProb Q code j hj i y T y_jump T (trajPref yblk T) (yblk T) *
            (if 0 < W.prob (blkInput code j hj i y yblk T) y_jump then kappa W else 0)) *
          (∏ s ∈ Finset.univ.erase T, blkStepProb Q code j hj i y s (trajPref yblk s) (yblk s))
        ≤ ((Real.exp W.L * Real.exp (R0 W)) * W.prob (blkInput code j hj i y yblk T) (yblk T)) *
          (∏ s ∈ Finset.univ.erase T,
            (Real.exp W.L * W.prob (blkInput code j hj i y yblk s) (yblk s))) :=
          mul_le_mul hT_bound hrest_le
            (Finset.prod_nonneg fun s _ => blkStepProb_nonneg hQ code j hj i y s _ _)
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (W.nonneg _ _))
      _ = Real.exp (R0 W) *
          ((Real.exp W.L * W.prob (blkInput code j hj i y yblk T) (yblk T)) *
            ∏ s ∈ Finset.univ.erase T,
              (Real.exp W.L * W.prob (blkInput code j hj i y yblk s) (yblk s))) := by ring
      _ = Real.exp (R0 W) *
          ∏ s : Fin (blkLen P n j),
            (Real.exp W.L * W.prob (blkInput code j hj i y yblk s) (yblk s)) := by
          congr 1
          exact Finset.mul_prod_erase Finset.univ
            (fun s => Real.exp W.L * W.prob (blkInput code j hj i y yblk s) (yblk s))
            (Finset.mem_univ T)
      _ = Real.exp ((blkLen P n j : ℝ) * W.L + R0 W) *
            segProb W code.enc i (tBnd_mono P n (Nat.le_succ j)) (tBnd_le_n P n hj) y yblk := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_nat_mul, Real.exp_add]
          have hseg : (∏ s : Fin (blkLen P n j), W.prob (blkInput code j hj i y yblk s) (yblk s)) =
              segProb W code.enc i (tBnd_mono P n (Nat.le_succ j)) (tBnd_le_n P n hj) y yblk := rfl
          rw [hseg]
          ring
  · have hzero : blkJumpFactor Q code j hj i y T y_jump yblk = 0 := by
      unfold blkJumpFactor
      by_cases hy : yblk T = y_jump
      · have hnotW : ¬ (0 < W.prob (blkInput code j hj i y yblk T) y_jump) := fun hW => hcond ⟨hy, hW⟩
        simp [hnotW]
      · have hc0 : causalProb (jumpStepProb Q code j hj i y T y_jump) yblk = 0 := by
          unfold causalProb
          refine Finset.prod_eq_zero (Finset.mem_univ T) ?_
          unfold jumpStepProb
          simp [hy]
        rw [hc0, zero_mul]
    rw [hzero]
    exact mul_nonneg (Real.exp_pos _).le (segProb_nonneg W code.enc i _ _ y yblk)

/-- **Exact Causal Suffix Marginalization (`DR §4` Core Identity)**:
    For any fixed forced step `T`, summing `blkJumpFactor` over all block outputs equals
    `κ` times the unpruned ordinary expectation of `1_{y_jump ∈ S_{X_T}}`. -/
lemma sum_blkJumpFactor_eq {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (T : Fin (blkLen P n j)) (y_jump : Y) :
    (∑ yblk : Fin (blkLen P n j) → Y, blkJumpFactor Q code j hj i y T y_jump yblk) =
      kappa W * ∑ yblk : Fin (blkLen P n j) → Y,
        blkTiltedProb Q code j hj i y yblk *
          (if 0 < W.prob (blkInput code j hj i y yblk T) y_jump then (1 : ℝ) else 0) := by
  have hT_le : T.1 ≤ blkLen P n j := le_of_lt T.2
  have hT_step : tBnd P n j + T.1 < n := by
    have h1 := tBnd_le_n P n hj
    have h2 : tBnd P n j ≤ tBnd P n (j + 1) := tBnd_mono P n (Nat.le_succ j)
    have hT2 := T.2
    unfold blkLen at hT2
    omega
  let f : (Fin T.1 → Y) → ℝ := fun pref =>
    if 0 < W.prob (code.enc.encode ⟨tBnd P n j + T.1, hT_step⟩ i (concatUpTo y pref)) y_jump
    then (1 : ℝ) else 0
  have hLHS : (∑ yblk : Fin (blkLen P n j) → Y, blkJumpFactor Q code j hj i y T y_jump yblk) =
      kappa W * ∑ yblk : Fin (blkLen P n j) → Y,
        causalProb (jumpStepProb Q code j hj i y T y_jump) yblk *
          f (fun u => yblk ⟨u.1, lt_of_lt_of_le u.2 hT_le⟩) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun yblk _ => ?_
    unfold blkJumpFactor
    have hpref_eq : (fun u : Fin T.1 => yblk ⟨u.1, lt_of_lt_of_le u.2 hT_le⟩) = trajPref yblk T := rfl
    have hblk_eq : blkInput code j hj i y yblk T =
        code.enc.encode ⟨tBnd P n j + T.1, hT_step⟩ i (concatUpTo y (trajPref yblk T)) := rfl
    dsimp only [f]
    rw [hpref_eq, hblk_eq]
    by_cases hW : 0 < W.prob (code.enc.encode ⟨tBnd P n j + T.1, hT_step⟩ i (concatUpTo y (trajPref yblk T))) y_jump
    · simp only [hW, ↓reduceIte]; ring
    · simp only [hW, ↓reduceIte]; ring
  rw [hLHS]
  congr 1
  rw [causal_expect_prefix (jumpStepProb Q code j hj i y T y_jump)
      (jumpStepProb_sum_one hQ code j hj i y T y_jump) T.1 hT_le f]
  have hprefix_eq :
      (fun s : Fin T.1 => jumpStepProb Q code j hj i y T y_jump ⟨s.1, lt_of_lt_of_le s.2 hT_le⟩) =
      (fun s : Fin T.1 => blkStepProb Q code j hj i y ⟨s.1, lt_of_lt_of_le s.2 hT_le⟩) := by
    funext s pref a
    have hne : (⟨s.1, lt_of_lt_of_le s.2 hT_le⟩ : Fin (blkLen P n j)) ≠ T := by
      intro heq
      have hval := congr_arg Fin.val heq
      dsimp only at hval
      omega
    unfold jumpStepProb
    simp [hne]
  rw [hprefix_eq]
  rw [← causal_expect_prefix (blkStepProb Q code j hj i y)
      (blkStepProb_sum_one hQ code j hj i y) T.1 hT_le f]
  rfl

/-- **Exact Hidden-Jump Uniform Average (`DR §4` via `RateChecks.Endpoint.forced_mean`)**:
    Averaging `blkJumpFactor` over uniform hidden `T` and all block outputs equals
    `κ * ∑_{yblk} blkTiltedProb * colLoad W (empU) y_jump`. -/
lemma avg_T_sum_blkJumpFactor_eq {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n M : ℕ}
    {Q : Simplex Y} (hQ : Q ∈ optOutputDists W)
    (code : FeedbackCode X Y n M) (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (i : Fin M) (y : Fin (tBnd P n j) → Y) (y_jump : Y) :
    (1 / (blkLen P n j : ℝ)) *
      ∑ T : Fin (blkLen P n j), ∑ yblk : Fin (blkLen P n j) → Y,
        blkJumpFactor Q code j hj i y T y_jump yblk =
    kappa W * ∑ yblk : Fin (blkLen P n j) → Y,
      blkTiltedProb Q code j hj i y yblk * colLoad W (empU code j hj hN i y yblk) y_jump := by
  have hNp : (0 : ℝ) < (blkLen P n j : ℝ) := Nat.cast_pos.mpr hN
  let f : (Fin (blkLen P n j) → Y) → Fin (blkLen P n j) → ℝ := fun yblk T =>
    blkTiltedProb Q code j hj i y yblk *
      (if 0 < W.prob (blkInput code j hj i y yblk T) y_jump then (1 : ℝ) else 0)
  let p : (Fin (blkLen P n j) → Y) → ℝ := fun yblk =>
    blkTiltedProb Q code j hj i y yblk * colLoad W (empU code j hj hN i y yblk) y_jump
  have hp : ∀ yblk : Fin (blkLen P n j) → Y,
      p yblk = (1 / (blkLen P n j : ℝ)) * ∑ T : Fin (blkLen P n j), f yblk T := by
    intro yblk
    dsimp only [p, f]
    rw [← Finset.mul_sum]
    have hcol : colLoad W (empU code j hj hN i y yblk) y_jump =
        (1 / (blkLen P n j : ℝ)) *
          ∑ T : Fin (blkLen P n j), if 0 < W.prob (blkInput code j hj i y yblk T) y_jump then (1 : ℝ) else 0 := by
      have hsum := sum_blk_fn_eq_mul_empU code j hj hN i y yblk
        (fun x => if 0 < W.prob x y_jump then (1 : ℝ) else 0)
      rw [hsum]
      have hcol_eq : colLoad W (empU code j hj hN i y yblk) y_jump =
          ∑ x : X, empU code j hj hN i y yblk x * (if 0 < W.prob x y_jump then (1 : ℝ) else 0) := by
        classical
        unfold colLoad
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [hcol_eq, ← mul_assoc, one_div_mul_cancel hNp.ne', one_mul]
    rw [hcol]
    ring
  have hfm : kappa W * (∑ yblk : Fin (blkLen P n j) → Y, p yblk) =
      kappa W * (1 / (blkLen P n j : ℝ)) *
        ∑ T : Fin (blkLen P n j), ∑ yblk : Fin (blkLen P n j) → Y, f yblk T := by
    simp_rw [hp, ← Finset.mul_sum]
    rw [Finset.sum_comm, mul_assoc]
  rw [hfm]
  simp_rw [sum_blkJumpFactor_eq hQ code j hj i y _ y_jump]
  rw [← Finset.mul_sum]
  ring

/-- Jump child state `(j + 1, l + 1)` obtained by uniformly drawing hidden forced step `T`
    and forcing output `y_jump ∈ Z` at step `T` (`DR §4`). -/
noncomputable def jumpStepDRState {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (st : DRState P n j) (q : Fin P.gridSize) (y_jump : { y : Y // y ∈ ZCols W }) :
    DRState P n (j + 1) := by
  classical
  let Q := (P.gridQ q).toSimplex
  have hmono : tBnd P n j ≤ tBnd P n (j + 1) := tBnd_mono P n (Nat.le_succ j)
  have hNp : (0 : ℝ) < (blkLen P n j : ℝ) := Nat.cast_pos.mpr hN
  letI := st.fintypeTimes
  exact {
    Times := st.Times × Fin (blkLen P n j)
    fintypeTimes := inferInstance
    pTime := fun p => st.pTime p.1 * (1 / (blkLen P n j : ℝ))
    pTime_nonneg := fun p => mul_nonneg (st.pTime_nonneg p.1) (by positivity)
    pTime_sum := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ τ : st.Times,
          (∑ _T : Fin (blkLen P n j), st.pTime τ * (1 / (blkLen P n j : ℝ))) = st.pTime τ := by
        intro τ
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNp.ne']
      simp_rw [hinner]
      exact st.pTime_sum
    pRef := fun p y' =>
      st.pRef p.1 (prefTake hmono y') * (1 / (blkLen P n j : ℝ)) *
        jumpRefProd Q p.2 y_jump.1 (prefDrop hmono y')
    pRef_nonneg := fun p y' =>
      mul_nonneg (mul_nonneg (st.pRef_nonneg p.1 _) (by positivity))
        (jumpRefProd_nonneg Q p.2 y_jump.1 _)
    pRef_sum := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ (τ : st.Times) (T : Fin (blkLen P n j)),
          (∑ y' : Fin (tBnd P n (j + 1)) → Y,
            st.pRef τ (prefTake hmono y') * (1 / (blkLen P n j : ℝ)) *
              jumpRefProd Q T y_jump.1 (prefDrop hmono y')) =
          (1 / (blkLen P n j : ℝ)) * ∑ y : Fin (tBnd P n j) → Y, st.pRef τ y := by
        intro τ T
        rw [← Equiv.sum_comp (splitEquiv hmono).symm, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hrew : ∀ yblk : Fin (tBnd P n (j + 1) - tBnd P n j) → Y,
            st.pRef τ (prefTake hmono ((splitEquiv hmono).symm (y, yblk))) *
              (1 / (blkLen P n j : ℝ)) *
              jumpRefProd Q T y_jump.1 (prefDrop hmono ((splitEquiv hmono).symm (y, yblk))) =
            ((1 / (blkLen P n j : ℝ)) * st.pRef τ y) * jumpRefProd Q T y_jump.1 yblk := by
          intro yblk
          have h1 : prefTake hmono ((splitEquiv hmono).symm (y, yblk)) = y :=
            congr_arg Prod.fst ((splitEquiv hmono).apply_symm_apply (y, yblk))
          have h2 : prefDrop hmono ((splitEquiv hmono).symm (y, yblk)) = yblk :=
            congr_arg Prod.snd ((splitEquiv hmono).apply_symm_apply (y, yblk))
          rw [h1, h2]
          ring
        have hsum_yblk : (∑ yblk : Fin (tBnd P n (j + 1) - tBnd P n j) → Y,
            st.pRef τ (prefTake hmono ((splitEquiv hmono).symm (y, yblk))) *
              (1 / (blkLen P n j : ℝ)) *
              jumpRefProd Q T y_jump.1 (prefDrop hmono ((splitEquiv hmono).symm (y, yblk)))) =
            ((1 / (blkLen P n j : ℝ)) * st.pRef τ y) *
              ∑ yblk : Fin (blkLen P n j) → Y, jumpRefProd Q T y_jump.1 yblk := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun yblk _ => hrew yblk
        rw [hsum_yblk, jumpRefProd_sum_one Q T y_jump.1, mul_one]
      simp_rw [hinner]
      have hsumT : ∀ τ : st.Times,
          (∑ _T : Fin (blkLen P n j), (1 / (blkLen P n j : ℝ)) * ∑ y : Fin (tBnd P n j) → Y, st.pRef τ y) =
          ∑ y : Fin (tBnd P n j) → Y, st.pRef τ y := by
        intro τ
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNp.ne']
      simp_rw [hsumT]
      exact st.pRef_sum
    mu := fun i p y' =>
      st.muAct b i p.1 (prefTake hmono y') * (1 / (blkLen P n j : ℝ)) *
        blkJumpFactor Q code j hj i (prefTake hmono y') p.2 y_jump.1 (prefDrop hmono y')
    mu_nonneg := fun i p y' =>
      mul_nonneg (mul_nonneg (st.muAct_nonneg b i p.1 _) (by positivity))
        (blkJumpFactor_nonneg (P.hGrid_QSet q) code j hj i _ p.2 y_jump.1 _)
    label := fun i p y' =>
      let c := st.label i p.1 (prefTake hmono y')
      ⟨c.1, by
        have hc := c.2
        have hmul : (j + 1) * P.maxLevelIdx = j * P.maxLevelIdx + P.maxLevelIdx :=
          Nat.add_one_mul j P.maxLevelIdx
        change c.1 < j * P.maxLevelIdx + 1 at hc
        show c.1 < (j + 1) * P.maxLevelIdx + 1
        omega⟩
  }

/-- Preservation of `DRInv` along a jump step `(j, l) → (j + 1, l + 1)` (`DR §4`). -/
lemma jumpStep_DRInv {W : DMC X Y} {e : ℚ} {P : DQParams W e} {n : ℕ}
    {code : FeedbackCode X Y n (exactMsgCount n (R0 W))} {b : ℚ}
    (hsched : ValidSchedule P n)
    {j l : ℕ} (hj : j + 1 ≤ P.H)
    {st : DRState P n j} (hinv : DRInv (Nat.le_of_succ_le hj) l code st)
    (q : Fin P.gridSize) (y_jump : { y : Y // y ∈ ZCols W }) :
    DRInv hj (l + 1) code (jumpStepDRState P n code b j hj (hsched.blk_pos j) st q y_jump) := by
  have hN := hsched.blk_pos j
  have hNp : (0 : ℝ) < (blkLen P n j : ℝ) := Nat.cast_pos.mpr hN
  have hmono : tBnd P n j ≤ tBnd P n (j + 1) := tBnd_mono P n (Nat.le_succ j)
  let Q := (P.gridQ q).toSimplex
  have hQ := P.hGrid_QSet q
  have hq_split : qRem P n j = qRem P n (j + 1) + blkLen P n j := by
    unfold qRem blkLen; have := tBnd_le_n P n hj; omega
  constructor
  · intro i p y'
    rcases p with ⟨τ, T⟩
    dsimp only [jumpStepDRState]
    let y := prefTake hmono y'
    let yblk := prefDrop hmono y'
    have h1 := (st.muAct_le_mu b i τ y).trans (hinv.dr1 i τ y)
    have h2 := blkJumpFactor_le_kappa_pow_mul_jumpRefProd hQ code j hj i y T y_jump.1 yblk
    have hκ_pos : 0 < kappa W := kappa_pos W
    calc st.muAct b i τ y * (1 / (blkLen P n j : ℝ)) * blkJumpFactor Q code j hj i y T y_jump.1 yblk
        ≤ ((((kappa W) ^ qRem P n j)⁻¹ * st.pRef τ y) * (1 / (blkLen P n j : ℝ))) *
          ((kappa W) ^ blkLen P n j * jumpRefProd Q T y_jump.1 yblk) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
            (blkJumpFactor_nonneg hQ code j hj i y T y_jump.1 yblk)
            (mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hκ_pos.le _)) (st.pRef_nonneg τ y))
              (by positivity))
      _ = ((kappa W) ^ qRem P n (j + 1))⁻¹ *
          (st.pRef τ y * (1 / (blkLen P n j : ℝ)) * jumpRefProd Q T y_jump.1 yblk) := by
          rw [hq_split, pow_add]
          have h1p : (kappa W) ^ qRem P n (j + 1) ≠ 0 := (pow_pos hκ_pos _).ne'
          have h2p : (kappa W) ^ blkLen P n j ≠ 0 := (pow_pos hκ_pos _).ne'
          field_simp [h1p, h2p]
  · intro i p y'
    rcases p with ⟨τ, T⟩
    dsimp only [jumpStepDRState]
    let y := prefTake hmono y'
    let yblk := prefDrop hmono y'
    have hy'_eq : prefAppend hmono y yblk = y' := (splitEquiv hmono).left_inv y'
    have hpref_split : prefixProb W code.enc i (tBnd P n (j + 1)) (tBnd_le_n P n hj) y' =
        prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n (Nat.le_of_succ_le hj)) y *
        segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk := by
      conv_lhs => rw [← hy'_eq]
      exact prefixProb_prefAppend W code.enc i hmono (tBnd_le_n P n hj) y yblk
    have h1 := (st.muAct_le_mu b i τ y).trans (hinv.dr2 i τ y)
    have h2 := blkJumpFactor_le_exp_L_add_R0_mul_segProb hQ code j hj i y T y_jump.1 yblk
    have hjump_cost := hsched.jump_cost j
    have hexp_le : (n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
          4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)) +
        ((blkLen P n j : ℝ) * W.L + R0 W) ≤
        (n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
          4 * ((j + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.ν : ℝ) +
          ((l + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)) := by
      have hνh_nn : 0 ≤ (n : ℝ) * (4 * (P.h : ℝ) * (P.ν : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (mul_nonneg (by norm_num) (Rat.cast_pos.mpr P.h_pos).le)
          (Rat.cast_pos.mpr P.hν_pos).le)
      push_cast
      linarith
    have hcost_eq : (P.costVal ⟨(st.label i τ y).1, by
          have hc := (st.label i τ y).2
          have hmul : (j + 1) * P.maxLevelIdx = j * P.maxLevelIdx + P.maxLevelIdx :=
            Nat.add_one_mul j P.maxLevelIdx
          change (st.label i τ y).1 < j * P.maxLevelIdx + 1 at hc
          show (st.label i τ y).1 < (j + 1) * P.maxLevelIdx + 1
          omega⟩ : ℝ) = (P.costVal (st.label i τ y) : ℝ) := rfl
    rw [hpref_split]
    calc st.muAct b i τ y * (1 / (blkLen P n j : ℝ)) * blkJumpFactor Q code j hj i y T y_jump.1 yblk
        ≤ ((st.pTime τ * (exactMsgCount n (R0 W) : ℝ)⁻¹ *
            prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n (Nat.le_of_succ_le hj)) y *
            Real.exp ((n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
              4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)))) *
            (1 / (blkLen P n j : ℝ))) *
          (Real.exp ((blkLen P n j : ℝ) * W.L + R0 W) *
            segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
            (blkJumpFactor_nonneg hQ code j hj i y T y_jump.1 yblk)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (st.pTime_nonneg τ)
              (inv_nonneg.mpr (Nat.cast_nonneg _)))
              (prefixProb_nonneg W code.enc i (tBnd P n j) _ y)) (Real.exp_pos _).le) (by positivity))
      _ = st.pTime τ * (1 / (blkLen P n j : ℝ)) * (exactMsgCount n (R0 W) : ℝ)⁻¹ *
          (prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n (Nat.le_of_succ_le hj)) y *
            segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk) *
          Real.exp ((n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
            4 * (j : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)) +
            ((blkLen P n j : ℝ) * W.L + R0 W)) := by
          rw [Real.exp_add ((n : ℝ) * _)]
          ring
      _ ≤ st.pTime τ * (1 / (blkLen P n j : ℝ)) * (exactMsgCount n (R0 W) : ℝ)⁻¹ *
          (prefixProb W code.enc i (tBnd P n j) (tBnd_le_n P n (Nat.le_of_succ_le hj)) y *
            segProb W code.enc i hmono (tBnd_le_n P n hj) y yblk) *
          Real.exp ((n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
            4 * ((j + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.ν : ℝ) +
            ((l + 1 : ℕ) : ℝ) * (P.h : ℝ) * (P.C_int : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
            (mul_nonneg (mul_nonneg (mul_nonneg (st.pTime_nonneg τ) (by positivity))
              (inv_nonneg.mpr (Nat.cast_nonneg _)))
              (mul_nonneg (prefixProb_nonneg W code.enc i (tBnd P n j) _ y)
                (segProb_nonneg W code.enc i hmono (tBnd_le_n P n hj) y yblk)))
      _ = _ := by rw [← hcost_eq]

/-- Exact jump-child incoming mass identity (`DR §4`):
    `M_{jump}(c', y_jump) = κ * ∑_{c : c.1 = c'.1} ∑_{i, τ, y, yblk : label = c} muExt * colLoad(empU, y_jump)`. -/
lemma jumpStep_binMass_eq_exact {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (j : ℕ) (hj : j + 1 ≤ P.H) (hN : 0 < blkLen P n j)
    (st : DRState P n j) (q : Fin P.gridSize) (y_jump : { y : Y // y ∈ ZCols W })
    (c' : P.CostIdx (j + 1)) :
    letI := st.fintypeTimes
    (jumpStepDRState P n code b j hj hN st q y_jump).binMass c' =
      ∑ c : P.CostIdx j, if c.1 = c'.1 then
        kappa W * ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
          ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
            if st.label i τ y = c then
              st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code j hj i y yblk *
                colLoad W (empU code j hj hN i y yblk) y_jump.1
            else 0
      else 0 := by
  classical
  let _ := st.fintypeTimes
  have hmono : tBnd P n j ≤ tBnd P n (j + 1) := tBnd_mono P n (Nat.le_succ j)
  let Q := (P.gridQ q).toSimplex
  have hQ := P.hGrid_QSet q
  have hLHS : (jumpStepDRState P n code b j hj hN st q y_jump).binMass c' =
      kappa W * ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if (st.label i τ y).1 = c'.1 then
            st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
              colLoad W (empU code j hj hN i y yblk) y_jump.1
          else 0 := by
    unfold DRState.binMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ p : st.Times × Fin (blkLen P n j),
        ∑ y : Fin (tBnd P n (j + 1)) → Y,
          if (jumpStepDRState P n code b j hj hN st q y_jump).label i p y = c' then
            (jumpStepDRState P n code b j hj hN st q y_jump).mu i p y
          else 0) = _
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hsplit_T : ∀ T : Fin (blkLen P n j),
        (∑ y' : Fin (tBnd P n (j + 1)) → Y,
          if (jumpStepDRState P n code b j hj hN st q y_jump).label i (τ, T) y' = c' then
            (jumpStepDRState P n code b j hj hN st q y_jump).mu i (τ, T) y'
          else 0) =
        ∑ y : Fin (tBnd P n j) → Y,
          if (st.label i τ y).1 = c'.1 then
            st.muAct b i τ y * ((1 / (blkLen P n j : ℝ)) *
              ∑ yblk : Fin (blkLen P n j) → Y, blkJumpFactor Q code j hj i y T y_jump.1 yblk)
          else 0 := by
      intro T
      rw [← Equiv.sum_comp (splitEquiv hmono).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hrew : ∀ yblk : Fin (tBnd P n (j + 1) - tBnd P n j) → Y,
          (if (jumpStepDRState P n code b j hj hN st q y_jump).label i (τ, T)
                ((splitEquiv hmono).symm (y, yblk)) = c' then
            (jumpStepDRState P n code b j hj hN st q y_jump).mu i (τ, T)
              ((splitEquiv hmono).symm (y, yblk))
          else 0) =
          if (st.label i τ y).1 = c'.1 then
            (st.muAct b i τ y * (1 / (blkLen P n j : ℝ))) *
              blkJumpFactor Q code j hj i y T y_jump.1 yblk
          else 0 := by
        intro yblk
        have h1 : prefTake hmono ((splitEquiv hmono).symm (y, yblk)) = y :=
          congr_arg Prod.fst ((splitEquiv hmono).apply_symm_apply (y, yblk))
        have h2 : prefDrop hmono ((splitEquiv hmono).symm (y, yblk)) = yblk :=
          congr_arg Prod.snd ((splitEquiv hmono).apply_symm_apply (y, yblk))
        dsimp only [jumpStepDRState]
        simp only [h1, h2, Fin.ext_iff]
        change (if (st.label i τ y).1 = c'.1 then
          st.muAct b i τ y * (1 / (blkLen P n j : ℝ)) *
            blkJumpFactor Q code j hj i y T y_jump.1 yblk else 0) = _
        split_ifs <;> ring
      have hsum_eq : (∑ yblk : Fin (tBnd P n (j + 1) - tBnd P n j) → Y,
          if (jumpStepDRState P n code b j hj hN st q y_jump).label i (τ, T)
                ((splitEquiv hmono).symm (y, yblk)) = c' then
            (jumpStepDRState P n code b j hj hN st q y_jump).mu i (τ, T)
              ((splitEquiv hmono).symm (y, yblk))
          else 0) =
          ∑ yblk : Fin (blkLen P n j) → Y,
            if (st.label i τ y).1 = c'.1 then
              (st.muAct b i τ y * (1 / (blkLen P n j : ℝ))) *
                blkJumpFactor Q code j hj i y T y_jump.1 yblk
            else 0 := Finset.sum_congr rfl fun yblk _ => hrew yblk
      rw [hsum_eq]
      by_cases hlab : (st.label i τ y).1 = c'.1
      · simp only [hlab, ↓reduceIte, ← Finset.mul_sum]
        ring
      · simp [hlab]
    simp_rw [hsplit_T]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hlab : (st.label i τ y).1 = c'.1
    · simp only [hlab, ↓reduceIte]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [avg_T_sum_blkJumpFactor_eq hQ code j hj hN i y y_jump.1]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun yblk _ => by dsimp only [Q]; ring
    · simp [hlab]
  rw [hLHS]
  by_cases hlt : c'.1 < j * P.maxLevelIdx + 1
  · let c₀ : P.CostIdx j := ⟨c'.1, hlt⟩
    rw [Finset.sum_eq_single c₀]
    · simp only [c₀, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ =>
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun yblk _ => ?_
      have hiff : (st.label i τ y).1 = c'.1 ↔ st.label i τ y = c₀ := by
        constructor
        · intro h; exact Fin.ext h
        · intro h; exact congr_arg Fin.val h
      simp [hiff, c₀, Q]
    · intro c _ hne
      have hne' : c.1 ≠ c'.1 := fun h => hne (Fin.ext h)
      simp [hne']
    · intro h; exact (h (Finset.mem_univ c₀)).elim
  · have hzeroL : (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
        ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
          if (st.label i τ y).1 = c'.1 then
            st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
              colLoad W (empU code j hj hN i y yblk) y_jump.1
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun τ _ =>
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun yblk _ => ?_
      have hne : (st.label i τ y).1 ≠ c'.1 := by
        have hlt2 := (st.label i τ y).2
        change (st.label i τ y).1 < j * P.maxLevelIdx + 1 at hlt2
        omega
      simp [hne]
    have hzeroR : (∑ c : P.CostIdx j, if c.1 = c'.1 then
        kappa W * ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
          ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
            if st.label i τ y = c then
              st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
                colLoad W (empU code j hj hN i y yblk) y_jump.1
            else 0
      else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : c.1 ≠ c'.1 := by
        have hlt2 := c.2
        change c.1 < j * P.maxLevelIdx + 1 at hlt2
        omega
      simp [hne]
    rw [hzeroL, mul_zero, hzeroR]

/-- Incoming mass cap on jump child bins (needed for uniform boundedness in Bolzano-Weierstrass). -/
lemma jumpStep_binMass_le {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ)
    {N₀ : ℕ} (hDM : ∀ j ≥ N₀, ∀ M : ℕ,
      ((P.S_int - 1 : ℕ) : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M)
    {n j l : ℕ} (hsched : ValidSchedule P n) (hN₀ : N₀ ≤ tailLen n)
    (hj : j + 1 ≤ P.H) (hl : l ≤ P.J)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W)))
    (hcode : avgErr W code ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))))
    {st : DRState P n j} (hinv : DRInv (Nat.le_of_succ_le hj) l code st)
    (q : Fin P.gridSize) (y_jump : { y : Y // y ∈ ZCols W }) (c' : P.CostIdx (j + 1)) :
    (jumpStepDRState P n code b j hj (hsched.blk_pos j) st q y_jump).binMass c' ≤
      kappa W * ((P.S_int : ℝ) + hiErrBound W P n) := by
  classical
  let _ := st.fintypeTimes
  have hN := hsched.blk_pos j
  let Q := (P.gridQ q).toSimplex
  have hQ := P.hGrid_QSet q
  rw [jumpStep_binMass_eq_exact P n code b j hj hN st q y_jump c']
  by_cases hlt : c'.1 < j * P.maxLevelIdx + 1
  · let c₀ : P.CostIdx j := ⟨c'.1, hlt⟩
    rw [Finset.sum_eq_single c₀]
    · simp only [c₀, ↓reduceIte]
      apply mul_le_mul_of_nonneg_left _ (kappa_pos W).le
      have hact_le := drInv_active_mass_le b hDM hsched.tail_le hN₀ (Nat.le_of_succ_le hj) hl code hcode hinv
      calc (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
              ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
                if st.label i τ y = c₀ then
                  st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
                    colLoad W (empU code j hj hN i y yblk) y_jump.1
                else 0)
          ≤ ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
              ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
                st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ =>
              Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun yblk _ => ?_
            have hnn := mul_nonneg (st.muAct_nonneg b i τ y) (blkTiltedProb_nonneg hQ code j hj i y yblk)
            split_ifs
            · calc st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
                    colLoad W (empU code j hj hN i y yblk) y_jump.1
                  ≤ st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk * 1 :=
                    mul_le_mul_of_nonneg_left (colLoad_le_one W _ _) hnn
                _ = st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk := mul_one _
            · exact hnn
        _ = ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
              ∑ y : Fin (tBnd P n j) → Y, st.muAct b i τ y := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ =>
              Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum, blkTiltedProb_sum_one hQ code j hj i y, mul_one]
        _ ≤ (P.S_int : ℝ) + hiErrBound W P n := hact_le
    · intro c _ hne
      have hne' : c.1 ≠ c'.1 := fun h => hne (Fin.ext h)
      simp [hne']
    · intro h; exact (h (Finset.mem_univ c₀)).elim
  · have hzero : (∑ c : P.CostIdx j, if c.1 = c'.1 then
        kappa W * ∑ i, ∑ τ, ∑ y, ∑ yblk,
          if st.label i τ y = c then
            st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
              colLoad W (empU code j hj hN i y yblk) y_jump.1
          else 0
      else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : c.1 ≠ c'.1 := by
        have hc := c.2; change c.1 < j * P.maxLevelIdx + 1 at hc; omega
      simp [hne]
    rw [hzero]
    exact mul_nonneg (kappa_pos W).le (add_nonneg (Nat.cast_nonneg _) (hiErrBound_pos W P n).le)

/-- **Jump Transition Approximation Bound (`DR §4`)**:
    Given uniform `ℓ₁`-projection tolerance `δ_proj ≥ 0` on `IsGoodBlk`, the jump child incoming
    mass matches `(kappaQ W) * ∑_v ∑_x suppMatQ W x y_jump * ordStepAlloc` up to
    `kappa W * (badBlkBound + (S + hiErrBound) * δ_proj)`. -/
lemma jumpStep_trans_diff_le {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ)
    {N₀ : ℕ} (hDM : ∀ j ≥ N₀, ∀ M : ℕ,
      ((P.S_int - 1 : ℕ) : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M)
    {n j l : ℕ} (hsched : ValidSchedule P n) (hN₀ : N₀ ≤ tailLen n)
    (hj : j + 1 ≤ P.H) (hl : l ≤ P.J)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W)))
    (hcode : avgErr W code ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))))
    {st : DRState P n j} (hinv : DRInv (Nat.le_of_succ_le hj) l code st)
    (q : Fin P.gridSize) (y_jump : { y : Y // y ∈ ZCols W }) (c' : P.CostIdx (j + 1))
    {δ_proj : ℝ} (hδ_nn : 0 ≤ δ_proj)
    (hproj : ∀ (i : Fin (exactMsgCount n (R0 W))) (y : Fin (tBnd P n j) → Y)
      (yblk : Fin (blkLen P n j) → Y),
      IsGoodBlk P code j hj (hsched.blk_pos j) q i y yblk →
      ∑ x : X, |empU code j hj (hsched.blk_pos j) i y yblk x -
        projCore W (empU code j hj (hsched.blk_pos j) i y yblk) x| ≤ δ_proj) :
    |(jumpStepDRState P n code b j hj (hsched.blk_pos j) st q y_jump).binMass c' -
      ∑ c : P.CostIdx j, if c.1 = c'.1 then
        (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ x : X,
          (suppMatQ W x y_jump.1 : ℝ) * ordStepAlloc P n code b j hj (hsched.blk_pos j) st q c v x
      else 0| ≤
      kappa W * (badBlkBound W P n j + ((P.S_int : ℝ) + hiErrBound W P n) * δ_proj) := by
  classical
  let _ := st.fintypeTimes
  have hN := hsched.blk_pos j
  let Q := (P.gridQ q).toSimplex
  have hQ := P.hGrid_QSet q
  rw [jumpStep_binMass_eq_exact P n code b j hj hN st q y_jump c']
  by_cases hlt : c'.1 < j * P.maxLevelIdx + 1
  · let c₀ : P.CostIdx j := ⟨c'.1, hlt⟩
    rw [Finset.sum_eq_single c₀ _ (fun h => (h (Finset.mem_univ c₀)).elim),
      Finset.sum_eq_single c₀ _ (fun h => (h (Finset.mem_univ c₀)).elim)]
    · simp only [c₀, ↓reduceIte]
      have hRHS_eq : (∑ v : P.LevelIdx, ∑ x : X,
          (suppMatQ W x y_jump.1 : ℝ) * ordStepAlloc P n code b j hj hN st q c₀ v x) =
          ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
            ∑ y : Fin (tBnd P n j) → Y, ∑ yblk : Fin (blkLen P n j) → Y,
              if st.label i τ y = c₀ ∧ IsGoodBlk P code j hj hN q i y yblk then
                st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
                  colLoad W (projCore W (empU code j hj hN i y yblk)) y_jump.1
              else 0 := by
        have hinner : ∀ v : P.LevelIdx,
            (∑ x : X, (suppMatQ W x y_jump.1 : ℝ) * ordStepAlloc P n code b j hj hN st q c₀ v x) =
            ∑ i, ∑ τ, ∑ y, ∑ yblk,
              if st.label i τ y = c₀ ∧ IsGoodBlk P code j hj hN q i y yblk ∧
                 levelOfU P q (projCore W (empU code j hj hN i y yblk)) = v
              then st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
                colLoad W (projCore W (empU code j hj hN i y yblk)) y_jump.1
              else 0 := by
          intro v
          unfold ordStepAlloc
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun yblk _ => ?_
          split_ifs
          · rw [colLoad_eq_sum_mul_suppMat, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          · simp
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun yblk _ => ?_
        rw [Finset.sum_eq_single (levelOfU P q (projCore W (empU code j hj hN i y yblk)))]
        · simp
        · intro v _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hRHS_eq]
      change |kappa W * _ - kappa W * _| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos (kappa_pos W)]
      apply mul_le_mul_of_nonneg_left _ (kappa_pos W).le
      have hsub :
          (∑ i, ∑ τ, ∑ y, ∑ yblk,
            if st.label i τ y = c₀ then
              st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
                colLoad W (empU code j hj hN i y yblk) y_jump.1 else 0) -
          (∑ i, ∑ τ, ∑ y, ∑ yblk,
            if st.label i τ y = c₀ ∧ IsGoodBlk P code j hj hN q i y yblk then
              st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
                colLoad W (projCore W (empU code j hj hN i y yblk)) y_jump.1 else 0) =
          ∑ i, ∑ τ, ∑ y, ∑ yblk,
            ((if st.label i τ y = c₀ then
              st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
                colLoad W (empU code j hj hN i y yblk) y_jump.1 else 0) -
             (if st.label i τ y = c₀ ∧ IsGoodBlk P code j hj hN q i y yblk then
              st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
                colLoad W (projCore W (empU code j hj hN i y yblk)) y_jump.1 else 0)) := by
        simp_rw [← Finset.sum_sub_distrib]
      rw [hsub]
      have hpt : ∀ i τ y yblk,
          |(if st.label i τ y = c₀ then
              st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
                colLoad W (empU code j hj hN i y yblk) y_jump.1 else 0) -
           (if st.label i τ y = c₀ ∧ IsGoodBlk P code j hj hN q i y yblk then
              st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
                colLoad W (projCore W (empU code j hj hN i y yblk)) y_jump.1 else 0)| ≤
          (if ¬ IsGoodBlk P code j hj hN q i y yblk then
            st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) +
          (st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk) * δ_proj := by
        intro i τ y yblk
        have hnn := mul_nonneg (st.muAct_nonneg b i τ y) (blkTiltedProb_nonneg hQ code j hj i y yblk)
        by_cases hlab : st.label i τ y = c₀ <;> by_cases hgood : IsGoodBlk P code j hj hN q i y yblk
        · simp only [hlab, hgood, and_self, not_true_eq_false, ↓reduceIte, zero_add]
          rw [← mul_sub, abs_mul, abs_of_nonneg hnn]
          apply mul_le_mul_of_nonneg_left _ hnn
          have hcol_diff : |colLoad W (empU code j hj hN i y yblk) y_jump.1 -
              colLoad W (projCore W (empU code j hj hN i y yblk)) y_jump.1| ≤
              ∑ x : X, |empU code j hj hN i y yblk x -
                projCore W (empU code j hj hN i y yblk) x| := by
            unfold colLoad
            rw [← Finset.sum_sub_distrib]
            calc |∑ x : X, ((if 0 < W.prob x y_jump.1 then empU code j hj hN i y yblk x else 0) -
                    (if 0 < W.prob x y_jump.1 then projCore W (empU code j hj hN i y yblk) x else 0))|
                ≤ ∑ x : X, |(if 0 < W.prob x y_jump.1 then empU code j hj hN i y yblk x else 0) -
                    (if 0 < W.prob x y_jump.1 then projCore W (empU code j hj hN i y yblk) x else 0)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ x : X, |empU code j hj hN i y yblk x -
                    projCore W (empU code j hj hN i y yblk) x| := by
                  refine Finset.sum_le_sum fun x _ => ?_
                  split_ifs <;> simp
          exact hcol_diff.trans (hproj i y yblk hgood)
        · simp only [hlab, hgood, and_false, not_false_eq_true, ↓reduceIte, sub_zero]
          rw [abs_of_nonneg (mul_nonneg hnn (colLoad_nonneg W (empU code j hj hN i y yblk).nonneg _))]
          have hle1 : st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
              colLoad W (empU code j hj hN i y yblk) y_jump.1 ≤
              st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk := by
            calc _ ≤ st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk * 1 :=
                  mul_le_mul_of_nonneg_left (colLoad_le_one W _ _) hnn
              _ = _ := mul_one _
          linarith [mul_nonneg hnn hδ_nn]
        · simp only [hlab, hgood, false_and, not_true_eq_false, ↓reduceIte, sub_self, abs_zero, zero_add]
          exact mul_nonneg hnn hδ_nn
        · simp only [hlab, hgood, false_and, not_false_eq_true, ↓reduceIte, sub_self, abs_zero]
          linarith [mul_nonneg hnn hδ_nn]
      have hbad := ordStep_bad_mass_le P b hDM hsched hN₀ hj hl code hcode hinv q
      have hact := drInv_active_mass_le b hDM hsched.tail_le hN₀ (Nat.le_of_succ_le hj) hl code hcode hinv
      calc |∑ i, ∑ τ, ∑ y, ∑ yblk, _|
          ≤ ∑ i, ∑ τ, ∑ y, ∑ yblk, |_| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ =>
                  Finset.abs_sum_le_sum_abs _ _)))
        _ ≤ ∑ i, ∑ τ, ∑ y, ∑ yblk,
              ((if ¬ IsGoodBlk P code j hj hN q i y yblk then
                st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk else 0) +
               (st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk) * δ_proj) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ =>
              Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun yblk _ => hpt i τ y yblk
        _ = ordStepBadMass P n code b j hj hN st q +
            (∑ i, ∑ τ, ∑ y, st.muAct b i τ y) * δ_proj := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            simp_rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ =>
              Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum, blkTiltedProb_sum_one hQ code j hj i y, mul_one]
        _ ≤ badBlkBound W P n j + ((P.S_int : ℝ) + hiErrBound W P n) * δ_proj :=
            add_le_add hbad (mul_le_mul_of_nonneg_right hact hδ_nn)
    · intro c _ hne
      have hne' : c.1 ≠ c'.1 := fun h => hne (Fin.ext h)
      simp [hne']
    · intro c _ hne
      have hne' : c.1 ≠ c'.1 := fun h => hne (Fin.ext h)
      simp [hne']
  · have hzero1 : (∑ c : P.CostIdx j, if c.1 = c'.1 then
        kappa W * ∑ i, ∑ τ, ∑ y, ∑ yblk,
          if st.label i τ y = c then
            st.muAct b i τ y * blkTiltedProb Q code j hj i y yblk *
              colLoad W (empU code j hj hN i y yblk) y_jump.1
          else 0
      else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : c.1 ≠ c'.1 := by
        have hc := c.2; change c.1 < j * P.maxLevelIdx + 1 at hc; omega
      simp [hne]
    have hzero2 : (∑ c : P.CostIdx j, if c.1 = c'.1 then
        (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ x : X,
          (suppMatQ W x y_jump.1 : ℝ) * ordStepAlloc P n code b j hj hN st q c v x
      else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : c.1 ≠ c'.1 := by
        have hc := c.2; change c.1 < j * P.maxLevelIdx + 1 at hc; omega
      simp [hne]
    rw [hzero1, hzero2, sub_self, abs_zero]
    have hbad_nn : 0 ≤ badBlkBound W P n j := by
      unfold badBlkBound
      have hhi_nn := (hiErrBound_pos W P n).le
      positivity
    exact mul_nonneg (kappa_pos W).le (add_nonneg hbad_nn
      (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (hiErrBound_pos W P n).le) hδ_nn))

end JumpStepDR4

/-! ### 5. `DR §5` Recursive Tree Extraction, Horizon Cap, Bolzano-Weierstrass & Rational Lift -/

section TreeExtractionDR5

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- Root state `(j = 0, l = 0)` with uniform message mass `1 / M_n` and cost label `0`. -/
noncomputable def rootDRState {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ) : DRState P n 0 where
  Times := PUnit.{1}
  fintypeTimes := inferInstance
  pTime := fun _ => 1
  pTime_nonneg := fun _ => zero_le_one
  pTime_sum := by simp
  pRef := fun _ _ => 1
  pRef_nonneg := fun _ _ => zero_le_one
  pRef_sum := by
    have hcard : Fintype.card (Fin (tBnd P n 0) → Y) = 1 := by
      rw [Fintype.card_fun, Fintype.card_fin, tBnd_zero, pow_zero]
    simp [Finset.sum_const, hcard]
  mu := fun _ _ _ => (exactMsgCount n (R0 W) : ℝ)⁻¹
  mu_nonneg := fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  label := fun _ _ _ => ⟨0, Nat.succ_pos _⟩

lemma rootDRState_DRInv {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) :
    DRInv (Nat.zero_le P.H) 0 code (rootDRState P n) := by
  constructor
  · intro i τ y
    dsimp only [rootDRState]
    rw [mul_one]
    have hq0 : qRem P n 0 = n := by unfold qRem; rw [tBnd_zero]; simp
    rw [hq0]
    exact inv_anti₀ (pow_pos (kappa_pos W) n) (kappa_pow_le_exactMsgCount W n)
  · intro i τ y
    dsimp only [rootDRState]
    have hpref : prefixProb W code.enc i (tBnd P n 0) (tBnd_le_n P n (Nat.zero_le P.H)) y = 1 := by
      unfold prefixProb
      refine Finset.prod_eq_one fun s _ => ?_
      have hs : s.1 < 0 := by
        have h1 : s.1 < tBnd P n 0 := s.2
        have h2 : tBnd P n 0 = 0 := tBnd_zero P n
        omega
      exact (Nat.not_lt_zero _ hs).elim
    have hcost0 : P.costVal (⟨0, Nat.succ_pos _⟩ : P.CostIdx 0) = 0 := by
      simp [DQParams.costVal]
    rw [one_mul, hpref, mul_one, hcost0]
    simp

lemma rootDRState_binMass {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ) (c : P.CostIdx 0) :
    (rootDRState P n).binMass c = if c.1 = 0 then 1 else 0 := by
  have hc0 : c.1 = 0 := by
    have hc := c.2
    change c.1 < 0 * P.maxLevelIdx + 1 at hc
    omega
  have hc_eq : (⟨0, Nat.succ_pos _⟩ : P.CostIdx 0) = c := Fin.ext hc0.symm
  have hcard : Fintype.card (Fin (tBnd P n 0) → Y) = 1 := by
    rw [Fintype.card_fun, Fintype.card_fin, tBnd_zero, pow_zero]
  have hMpos : (0 : ℝ) < (exactMsgCount n (R0 W) : ℝ) :=
    Nat.cast_pos.mpr (exactMsgCount_pos n (R0 W))
  unfold DRState.binMass
  change (∑ _i : Fin (exactMsgCount n (R0 W)), ∑ _τ : PUnit.{1}, ∑ _y : Fin (tBnd P n 0) → Y,
    if (⟨0, Nat.succ_pos _⟩ : P.CostIdx 0) = c then (exactMsgCount n (R0 W) : ℝ)⁻¹ else 0) = _
  simp only [hc_eq, hc0, ↓reduceIte, Finset.sum_const, Finset.card_univ, hcard, Fintype.card_punit,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul]
  exact mul_inv_cancel₀ hMpos.ne'

/-- Recursive construction of `DRState` along any planning-tree path of length `j ≤ P.H`. -/
noncomputable def drStateOfPath {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (hsched : ValidSchedule P n) :
    ∀ (j : ℕ), j ≤ P.H → (Fin j → DQEdge P.gridSize { y : Y // y ∈ ZCols W }) → DRState P n j
  | 0, _, _ => rootDRState P n
  | j + 1, hj, p =>
      let prev := drStateOfPath P n code b hsched j (Nat.le_of_succ_le hj) (fun i => p i.castSucc)
      match p (Fin.last j) with
      | (q, none) => ordStepDRState P n code b j hj (hsched.blk_pos j) prev q
      | (q, some y) => jumpStepDRState P n code b j hj (hsched.blk_pos j) prev q y

/-- `DRState` associated to any concrete planning-tree node `π : DQNode P`. -/
noncomputable def drStateOfNode {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (hsched : ValidSchedule P n) (π : DQNode P) : DRState P n π.depth :=
  drStateOfPath P n code b hsched π.depth π.depth_le_H π.1.2

lemma drStateOfNode_root {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (hsched : ValidSchedule P n) :
    drStateOfNode P n code b hsched (DQNode.root P) = rootDRState P n := rfl

private lemma drStateOfPath_succ_none {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (hsched : ValidSchedule P n) {j : ℕ} (hj : j + 1 ≤ P.H)
    (p : Fin (j + 1) → DQEdge P.gridSize { y : Y // y ∈ ZCols W })
    (p₀ : Fin j → DQEdge P.gridSize { y : Y // y ∈ ZCols W })
    (q : Fin P.gridSize)
    (hp1 : (fun i : Fin j => p i.castSucc) = p₀) (hp2 : p (Fin.last j) = (q, none)) :
    drStateOfPath P n code b hsched (j + 1) hj p =
      ordStepDRState P n code b j hj (hsched.blk_pos j)
        (drStateOfPath P n code b hsched j (Nat.le_of_succ_le hj) p₀) q := by
  dsimp only [drStateOfPath]
  rw [hp1, hp2]

private lemma drStateOfPath_succ_some {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (hsched : ValidSchedule P n) {j : ℕ} (hj : j + 1 ≤ P.H)
    (p : Fin (j + 1) → DQEdge P.gridSize { y : Y // y ∈ ZCols W })
    (p₀ : Fin j → DQEdge P.gridSize { y : Y // y ∈ ZCols W })
    (q : Fin P.gridSize) (y : { y : Y // y ∈ ZCols W })
    (hp1 : (fun i : Fin j => p i.castSucc) = p₀) (hp2 : p (Fin.last j) = (q, some y)) :
    drStateOfPath P n code b hsched (j + 1) hj p =
      jumpStepDRState P n code b j hj (hsched.blk_pos j)
        (drStateOfPath P n code b hsched j (Nat.le_of_succ_le hj) p₀) q y := by
  dsimp only [drStateOfPath]
  rw [hp1, hp2]

lemma drStateOfNode_extendOrd {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (hsched : ValidSchedule P n) (π : DQInternalNode P) (q : Fin P.gridSize) :
    drStateOfNode P n code b hsched (π.extendOrd q) =
      ordStepDRState P n code b π.1.depth (Nat.succ_le_of_lt π.2.1) (hsched.blk_pos π.1.depth)
        (drStateOfNode P n code b hsched π.1) q :=
  drStateOfPath_succ_none P n code b hsched (Nat.succ_le_of_lt π.2.1)
    (snocSeq π.1.1.2 (q, none)) π.1.1.2 q
    (funext fun i => snocSeq_castSucc π.1.1.2 (q, none) i)
    (snocSeq_last π.1.1.2 (q, none))

lemma drStateOfNode_extendJump {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (hsched : ValidSchedule P n) (π : DQInternalNode P) (q : Fin P.gridSize)
    (y : { y : Y // y ∈ ZCols W }) :
    drStateOfNode P n code b hsched (π.extendJump q y) =
      jumpStepDRState P n code b π.1.depth (Nat.succ_le_of_lt π.2.1) (hsched.blk_pos π.1.depth)
        (drStateOfNode P n code b hsched π.1) q y :=
  drStateOfPath_succ_some P n code b hsched (Nat.succ_le_of_lt π.2.1)
    (snocSeq π.1.1.2 (q, some y)) π.1.1.2 q y
    (funext fun i => snocSeq_castSucc π.1.1.2 (q, some y) i)
    (snocSeq_last π.1.1.2 (q, some y))

private lemma pathJumps_split_last {gridSize : ℕ} {Z : Type*} {j : ℕ}
    (p : Fin (j + 1) → DQEdge gridSize Z) :
    pathJumps p = pathJumps (fun i : Fin j => p i.castSucc) +
      if (p (Fin.last j)).2.isSome then 1 else 0 := by
  classical
  unfold pathJumps
  let S := Finset.univ.filter (fun s : Fin (j + 1) => (p s).2.isSome)
  have hcard_erase : (S.erase (Fin.last j)).card =
      (Finset.univ.filter (fun i : Fin j => (p i.castSucc).2.isSome)).card := by
    refine Finset.card_bij (fun s hs =>
      have hne : s ≠ Fin.last j := Finset.ne_of_mem_erase hs
      ⟨s.1, by have := s.2; have : s.1 ≠ j := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_
    · intro s hs
      have hne : s ≠ Fin.last j := Finset.ne_of_mem_erase hs
      have hsome := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).2
      have hlt : s.1 < j := by have := s.2; have : s.1 ≠ j := fun h => hne (Fin.ext h); omega
      have hcast : s = Fin.castSucc ⟨s.1, hlt⟩ := Fin.ext rfl
      rw [hcast] at hsome
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome⟩
    · intro s₁ _ s₂ _ heq
      exact Fin.ext (by simpa using congr_arg Fin.val heq)
    · intro i hi
      have hsome := (Finset.mem_filter.mp hi).2
      refine ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome⟩⟩, Fin.ext rfl⟩
  by_cases hlast : (p (Fin.last j)).2.isSome
  · have hmem : Fin.last j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
    have hadd := Finset.card_erase_add_one hmem
    change S.card = _ + _
    simp only [hlast, ↓reduceIte]
    omega
  · have hnot : Fin.last j ∉ S := by simp [S, hlast]
    have her : S.erase (Fin.last j) = S := Finset.erase_eq_of_notMem hnot
    have h0 : (if (p (Fin.last j)).2.isSome then 1 else 0) = 0 := by split_ifs; rfl
    change S.card = _ + _
    rw [h0, add_zero, ← her]
    exact hcard_erase

lemma drStateOfPath_DRInv {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (hsched : ValidSchedule P n) :
    ∀ (j : ℕ) (hj : j ≤ P.H) (p : Fin j → DQEdge P.gridSize { y : Y // y ∈ ZCols W }),
      DRInv hj (pathJumps p) code (drStateOfPath P n code b hsched j hj p)
  | 0, hj, p => by
      have hp0 : pathJumps p = 0 := by
        unfold pathJumps
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _; exact Fin.elim0 s
      rw [hp0]
      exact rootDRState_DRInv P n code
  | j + 1, hj, p => by
      have ih := drStateOfPath_DRInv P n code b hsched j (Nat.le_of_succ_le hj) (fun i => p i.castSucc)
      have hsplit := pathJumps_split_last p
      dsimp only [drStateOfPath]
      cases hlast : p (Fin.last j) with
      | mk q opt =>
        cases opt with
        | none =>
          simp only [hlast, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at hsplit
          rw [hsplit]
          exact ordStep_DRInv hsched hj ih q
        | some y =>
          simp only [hlast, Option.isSome_some, ↓reduceIte] at hsplit
          rw [hsplit]
          exact jumpStep_DRInv hsched hj ih q y

lemma drStateOfNode_DRInv {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (hsched : ValidSchedule P n) (π : DQNode P) :
    DRInv π.depth_le_H π.jumps code (drStateOfNode P n code b hsched π) :=
  drStateOfPath_DRInv P n code b hsched π.depth π.depth_le_H π.1.2

/-- **`DR §5` Horizon-Leaf Zero-Error Capacity Bound**:
    At depth `j = P.H` (`q = tailLen n`), total active mass is at most
    `normZeroErr W (tailLen n) + exp(-6 * e * n + tailLen n * W.L)`. -/
lemma horizon_active_mass_le {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ)
    {n l : ℕ} (hkn : tailLen n ≤ n) (hl : l ≤ P.J)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W)))
    (hcode : avgErr W code ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))))
    {st : DRState P n P.H} (hinv : DRInv le_rfl l code st) :
    (∑ c : P.CostIdx P.H, (P.activeCoeff b P.H c : ℝ) * st.binMass c) ≤
      normZeroErr W (tailLen n) + Real.exp (-6 * (e : ℝ) * (n : ℝ) + (tailLen n : ℝ) * W.L) := by
  classical
  let _ := st.fintypeTimes
  rw [st.sum_activeCoeff_binMass b]
  let tH : ℕ := tBnd P n P.H
  have htH : tH ≤ n := tBnd_le_n P n le_rfl
  have hqH : n - tH = tailLen n := qRem_H P hkn
  have hsplit : ∀ (i : Fin (exactMsgCount n (R0 W))) (τ : st.Times) (y : Fin tH → Y),
      st.muAct b i τ y =
      (if remCondErr W code i tH htH y = 0 then st.muAct b i τ y else 0) +
      (if 0 < remCondErr W code i tH htH y then st.muAct b i τ y else 0) := by
    intro i τ y
    rcases eq_or_lt_of_le (remCondErr_nonneg W code i tH htH y) with h0 | hpos
    · simp [h0.symm]
    · have hne : remCondErr W code i tH htH y ≠ 0 := hpos.ne'
      simp [hne, hpos]
  have htot : (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times, ∑ y : Fin tH → Y, st.muAct b i τ y) =
      (∑ i, ∑ τ, ∑ y, if remCondErr W code i tH htH y = 0 then st.muAct b i τ y else 0) +
      (∑ i, ∑ τ, ∑ y, if 0 < remCondErr W code i tH htH y then st.muAct b i τ y else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ =>
      Finset.sum_congr rfl fun y _ => hsplit i τ y
  rw [htot]
  -- Part 1: zero-error pairs at each prefix number `≤ A_{k_n}`
  have hZero_part :
      (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times, ∑ y : Fin tH → Y,
        if remCondErr W code i tH htH y = 0 then st.muAct b i τ y else 0) ≤
      normZeroErr W (tailLen n) := by
    rw [Finset.sum_comm]
    have hinner : ∀ τ : st.Times,
        (∑ i : Fin (exactMsgCount n (R0 W)), ∑ y : Fin tH → Y,
          if remCondErr W code i tH htH y = 0 then st.muAct b i τ y else 0) ≤
        normZeroErr W (tailLen n) * ∑ y : Fin tH → Y, st.pRef τ y := by
      intro τ
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      let zeroY : Finset (Fin (exactMsgCount n (R0 W))) :=
        Finset.univ.filter (fun i => remCondErr W code i tH htH y = 0)
      have hcard_le : zeroY.card ≤ zeroErrMaxMsg W (tailLen n) := by
        by_cases h0 : zeroY.card = 0
        · omega
        · have hzpos : 0 < zeroY.card := Nat.pos_of_ne_zero h0
          let eZ : Fin zeroY.card ≃ zeroY := (Fintype.equivFinOfCardEq (by simp)).symm
          let subEnc : FeedbackEncoder X Y (n - tH) zeroY.card :=
            ⟨fun s m pref => code.enc.encode ⟨tH + s.1, by omega⟩ (eZ m).1 (concatUpTo y pref)⟩
          let subDec : FeedbackDecoder Y (n - tH) zeroY.card := fun suf =>
            let d := code.dec (prefAppend htH y suf)
            if h : d ∈ zeroY then eZ.symm ⟨d, h⟩ else ⟨0, hzpos⟩
          let subCode : FeedbackCode X Y (n - tH) zeroY.card := ⟨subEnc, subDec⟩
          have hcond0 : ∀ m : Fin zeroY.card, condErr W subCode m = 0 := by
            intro m
            apply le_antisymm _ (condErr_nonneg W subCode m)
            have hle_rem : condErr W subCode m ≤ remCondErr W code (eZ m).1 tH htH y := by
              unfold condErr remCondErr
              refine Finset.sum_le_sum fun suf _ => ?_
              have hpath : pathProb W subCode.enc m suf = segProb W code.enc (eZ m).1 htH le_rfl y suf := rfl
              rw [hpath]
              by_cases hdec : code.dec (prefAppend htH y suf) = (eZ m).1
              · have hmem : code.dec (prefAppend htH y suf) ∈ zeroY := hdec ▸ (eZ m).2
                have hsub_dec : subCode.dec suf = m := by
                  dsimp only [subCode, subDec]
                  simp only [hmem, ↓reduceDIte]
                  have hsub : (⟨code.dec (prefAppend htH y suf), hmem⟩ : zeroY) = eZ m := Subtype.ext hdec
                  rw [hsub, Equiv.symm_apply_apply]
                simp [hdec, hsub_dec]
              · simp only [hdec, ↓reduceIte]
                split_ifs
                · exact segProb_nonneg W code.enc (eZ m).1 htH le_rfl y suf
                · exact le_rfl
            have hrem0 : remCondErr W code (eZ m).1 tH htH y = 0 := (Finset.mem_filter.mp (eZ m).2).2
            linarith
          have hmax0 : maxErr W subCode = 0 := by
            apply le_antisymm _ (maxErr_nonneg W subCode)
            simp only [maxErr, hzpos, ↓reduceDIte]
            exact Finset.sup'_le _ _ fun m _ => (hcond0 m).le
          have hopt0 : optMaxErr W (n - tH) zeroY.card = 0 :=
            le_antisymm ((optMaxErr_le W subCode).trans (le_of_eq hmax0))
              (optMaxErr_nonneg W (n - tH) zeroY.card hzpos)
          have hle := le_zeroErrMaxMsg_of_optMaxErr_eq_zero W hzpos hopt0
          rwa [hqH] at hle
      have hsum_le : (∑ i : Fin (exactMsgCount n (R0 W)),
          if remCondErr W code i tH htH y = 0 then st.muAct b i τ y else 0) ≤
          (zeroY.card : ℝ) * (((kappa W) ^ (tailLen n))⁻¹ * st.pRef τ y) := by
        have hpt : ∀ i : Fin (exactMsgCount n (R0 W)),
            (if remCondErr W code i tH htH y = 0 then st.muAct b i τ y else 0) ≤
            if i ∈ zeroY then ((kappa W) ^ (tailLen n))⁻¹ * st.pRef τ y else 0 := by
          intro i
          have hiff : remCondErr W code i tH htH y = 0 ↔ i ∈ zeroY := by simp [zeroY]
          by_cases hz : remCondErr W code i tH htH y = 0
          · have hm : i ∈ zeroY := hiff.mp hz
            simp only [hz, hm, ↓reduceIte]
            have h1 := (st.muAct_le_mu b i τ y).trans (hinv.dr1 i τ y)
            rwa [qRem_H P hkn] at h1
          · have hnm : i ∉ zeroY := mt hiff.mpr hz
            simp [hz, hnm]
        calc _ ≤ ∑ i : Fin (exactMsgCount n (R0 W)),
              if i ∈ zeroY then ((kappa W) ^ (tailLen n))⁻¹ * st.pRef τ y else 0 :=
              Finset.sum_le_sum fun i _ => hpt i
          _ = (zeroY.card : ℝ) * (((kappa W) ^ (tailLen n))⁻¹ * st.pRef τ y) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (zeroY.card : ℝ) * (((kappa W) ^ (tailLen n))⁻¹ * st.pRef τ y) := hsum_le
        _ ≤ (zeroErrMaxMsg W (tailLen n) : ℝ) * (((kappa W) ^ (tailLen n))⁻¹ * st.pRef τ y) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le)
              (mul_nonneg (inv_nonneg.mpr (pow_nonneg (kappa_pos W).le _)) (st.pRef_nonneg τ y))
        _ = normZeroErr W (tailLen n) * st.pRef τ y := by
            unfold normZeroErr; rw [div_eq_mul_inv]; ring
    calc _ ≤ ∑ τ : st.Times, normZeroErr W (tailLen n) * ∑ y : Fin tH → Y, st.pRef τ y :=
          Finset.sum_le_sum fun τ _ => hinner τ
      _ = normZeroErr W (tailLen n) * ∑ τ : st.Times, ∑ y : Fin tH → Y, st.pRef τ y :=
          (Finset.mul_sum _ _ _).symm
      _ = normZeroErr W (tailLen n) := by rw [st.pRef_sum, mul_one]
  -- Part 2: positive-error pairs each have `remCondErr ≥ w_*^{k_n} = exp(-k_n * L)`
  have hPos_part :
      (∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times, ∑ y : Fin tH → Y,
        if 0 < remCondErr W code i tH htH y then st.muAct b i τ y else 0) ≤
      Real.exp (-6 * (e : ℝ) * (n : ℝ) + (tailLen n : ℝ) * W.L) := by
    have hrem_lb : ∀ (i : Fin (exactMsgCount n (R0 W))) (y : Fin tH → Y),
        0 < remCondErr W code i tH htH y →
        Real.exp (-((tailLen n : ℝ) * W.L)) ≤ remCondErr W code i tH htH y := by
      intro i y hpos
      have hex : ∃ suf : Fin (n - tH) → Y,
          code.dec (prefAppend htH y suf) ≠ i ∧ 0 < segProb W code.enc i htH le_rfl y suf := by
        by_contra hno
        push Not at hno
        have hz : remCondErr W code i tH htH y = 0 := by
          unfold remCondErr
          refine Finset.sum_eq_zero fun suf _ => ?_
          by_cases hdec : code.dec (prefAppend htH y suf) = i
          · simp [hdec]
          · simp only [hdec, ↓reduceIte]
            exact le_antisymm (hno suf hdec) (segProb_nonneg W code.enc i htH le_rfl y suf)
        linarith
      obtain ⟨suf₀, hdec₀, hseg_pos⟩ := hex
      have hseg_lb : W.minPos ^ (n - tH) ≤ segProb W code.enc i htH le_rfl y suf₀ := by
        have hfac : ∀ s : Fin (n - tH),
            W.minPos ≤ W.prob (code.enc.encode ⟨tH + s.1, by omega⟩ i (concatUpTo y (trajPref suf₀ s)))
              (suf₀ s) := by
          intro s
          have hsp : 0 < W.prob (code.enc.encode ⟨tH + s.1, by omega⟩ i (concatUpTo y (trajPref suf₀ s)))
              (suf₀ s) := by
            by_contra hle
            have h0 : W.prob (code.enc.encode ⟨tH + s.1, by omega⟩ i (concatUpTo y (trajPref suf₀ s)))
                (suf₀ s) = 0 := le_antisymm (not_lt.mp hle) (W.nonneg _ _)
            have hp0 : segProb W code.enc i htH le_rfl y suf₀ = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ s) h0
            linarith
          exact W.minPos_le hsp
        calc W.minPos ^ (n - tH)
            = ∏ _s : Fin (n - tH), W.minPos := by simp
          _ ≤ ∏ s : Fin (n - tH), W.prob _ (suf₀ s) :=
              prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => W.minPos_pos.le) (fun s _ => hfac s)
      have hexp_eq : Real.exp (-((tailLen n : ℝ) * W.L)) = W.minPos ^ (n - tH) := by
        rw [hqH, ← W.exp_neg_L_eq_minPos, ← Real.exp_nat_mul]
        congr 1; ring
      rw [hexp_eq]
      unfold remCondErr
      have hterm : (if code.dec (prefAppend htH y suf₀) = i then 0 else segProb W code.enc i htH le_rfl y suf₀) =
          segProb W code.enc i htH le_rfl y suf₀ := by simp [hdec₀]
      calc W.minPos ^ (n - tH)
          ≤ segProb W code.enc i htH le_rfl y suf₀ := hseg_lb
        _ = if code.dec (prefAppend htH y suf₀) = i then 0 else segProb W code.enc i htH le_rfl y suf₀ :=
            hterm.symm
        _ ≤ ∑ suf : Fin (n - tH) → Y,
              if code.dec (prefAppend htH y suf) = i then 0 else segProb W code.enc i htH le_rfl y suf :=
            Finset.single_le_sum (f := fun suf : Fin (n - tH) → Y =>
              if code.dec (prefAppend htH y suf) = i then 0 else segProb W code.enc i htH le_rfl y suf)
              (fun suf _ => by split_ifs <;> [exact le_rfl; exact segProb_nonneg W code.enc i htH le_rfl y suf])
              (Finset.mem_univ suf₀)
    have hpt : ∀ (i : Fin (exactMsgCount n (R0 W))) (τ : st.Times) (y : Fin tH → Y),
        (if 0 < remCondErr W code i tH htH y then st.muAct b i τ y else 0) ≤
        st.pTime τ * ((exactMsgCount n (R0 W) : ℝ)⁻¹ *
          prefixProb W code.enc i tH htH y * remCondErr W code i tH htH y) *
          Real.exp ((n : ℝ) * ((b : ℝ) + 2 * (e : ℝ)) + (tailLen n : ℝ) * W.L) := by
      intro i τ y
      split_ifs with hpos
      · unfold DRState.muAct
        split_ifs with hex
        · exact mul_nonneg (mul_nonneg (st.pTime_nonneg τ)
            (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
              (prefixProb_nonneg W code.enc i tH htH y)) (remCondErr_nonneg W code i tH htH y)))
            (Real.exp_pos _).le
        · have hex_false : P.isExited b P.H (st.label i τ y) = false := Bool.eq_false_iff.mpr hex
          have hcost_lt : (P.costVal (st.label i τ y) : ℝ) < (b : ℝ) := by
            unfold DQParams.isExited at hex_false
            simp only [decide_eq_false_iff_not, not_le] at hex_false
            have hH1 : (P.H : ℚ) * P.h = 1 := by
              unfold DQParams.h
              have hHpos : (P.H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr P.H_pos.ne'
              field_simp [hHpos]
            rw [hH1, sub_self, zero_mul, add_zero] at hex_false
            exact Rat.cast_lt.mpr hex_false
          have h4ν : 4 * (P.H : ℝ) * (P.h : ℝ) * (P.ν : ℝ) ≤ (e : ℝ) := by
            have hH1 : (P.H : ℝ) * (P.h : ℝ) = 1 := by
              have hHpos : (P.H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.H_pos.ne'
              simp [DQParams.h, hHpos]
            have hνe : (P.ν : ℝ) ≤ (e : ℝ) / 10 := by
              have := Rat.cast_le (K := ℝ).mpr P.hν_le; simpa using this
            have he_nn : (0 : ℝ) ≤ (e : ℝ) := (Rat.cast_pos.mpr P.he_pos).le
            have hrew : 4 * (P.H : ℝ) * (P.h : ℝ) * (P.ν : ℝ) = 4 * ((P.H : ℝ) * (P.h : ℝ)) * (P.ν : ℝ) := by ring
            rw [hrew, hH1]; linarith
          have hlC : (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ) ≤ (e : ℝ) := by
            have hDQ2R : (P.C_int : ℝ) * ((P.J + 1 : ℕ) : ℝ) * (P.h : ℝ) ≤ (e : ℝ) := by
              have := Rat.cast_le (K := ℝ).mpr P.hDQ2_a; simpa [DQParams.h] using this
            have hl_le : (l : ℝ) ≤ ((P.J + 1 : ℕ) : ℝ) := by exact_mod_cast (hl.trans (Nat.le_succ P.J))
            have hCh : 0 ≤ (P.h : ℝ) * (P.C_int : ℝ) :=
              mul_nonneg (Rat.cast_pos.mpr P.h_pos).le (Nat.cast_nonneg _)
            calc (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)
                = (l : ℝ) * ((P.h : ℝ) * (P.C_int : ℝ)) := by ring
              _ ≤ ((P.J + 1 : ℕ) : ℝ) * ((P.h : ℝ) * (P.C_int : ℝ)) :=
                  mul_le_mul_of_nonneg_right hl_le hCh
              _ = (P.C_int : ℝ) * ((P.J + 1 : ℕ) : ℝ) * (P.h : ℝ) := by ring
              _ ≤ (e : ℝ) := hDQ2R
          have h1_le : 1 ≤ Real.exp ((tailLen n : ℝ) * W.L) * remCondErr W code i tH htH y := by
            have hmul := mul_le_mul_of_nonneg_left (hrem_lb i y hpos)
              (Real.exp_pos ((tailLen n : ℝ) * W.L)).le
            rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          have h2 := hinv.dr2 i τ y
          have hexp_le : (n : ℝ) * ((P.costVal (st.label i τ y) : ℝ) +
                4 * (P.H : ℝ) * (P.h : ℝ) * (P.ν : ℝ) + (l : ℝ) * (P.h : ℝ) * (P.C_int : ℝ)) ≤
              (n : ℝ) * ((b : ℝ) + 2 * (e : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
          calc st.mu i τ y
              ≤ st.mu i τ y * (Real.exp ((tailLen n : ℝ) * W.L) * remCondErr W code i tH htH y) := by
                  have := mul_le_mul_of_nonneg_left h1_le (st.mu_nonneg i τ y); linarith
            _ ≤ (st.pTime τ * (exactMsgCount n (R0 W) : ℝ)⁻¹ * prefixProb W code.enc i tH htH y *
                  Real.exp ((n : ℝ) * ((b : ℝ) + 2 * (e : ℝ)))) *
                (Real.exp ((tailLen n : ℝ) * W.L) * remCondErr W code i tH htH y) := by
                  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.exp_pos _).le (remCondErr_nonneg W code i tH htH y))
                  refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) ?_)
                  exact mul_nonneg (mul_nonneg (st.pTime_nonneg τ) (inv_nonneg.mpr (Nat.cast_nonneg _)))
                    (prefixProb_nonneg W code.enc i tH htH y)
            _ = st.pTime τ * ((exactMsgCount n (R0 W) : ℝ)⁻¹ * prefixProb W code.enc i tH htH y *
                  remCondErr W code i tH htH y) *
                Real.exp ((n : ℝ) * ((b : ℝ) + 2 * (e : ℝ)) + (tailLen n : ℝ) * W.L) := by
                  rw [Real.exp_add]; ring
      · exact mul_nonneg (mul_nonneg (st.pTime_nonneg τ)
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (prefixProb_nonneg W code.enc i tH htH y)) (remCondErr_nonneg W code i tH htH y)))
          (Real.exp_pos _).le
    calc _ ≤ ∑ i, ∑ τ, ∑ y,
            st.pTime τ * ((exactMsgCount n (R0 W) : ℝ)⁻¹ * prefixProb W code.enc i tH htH y *
              remCondErr W code i tH htH y) *
              Real.exp ((n : ℝ) * ((b : ℝ) + 2 * (e : ℝ)) + (tailLen n : ℝ) * W.L) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun y _ => hpt i τ y
      _ = (∑ τ : st.Times, st.pTime τ) *
          (∑ i : Fin (exactMsgCount n (R0 W)), ∑ y : Fin tH → Y,
            (exactMsgCount n (R0 W) : ℝ)⁻¹ * prefixProb W code.enc i tH htH y *
              remCondErr W code i tH htH y) *
          Real.exp ((n : ℝ) * ((b : ℝ) + 2 * (e : ℝ)) + (tailLen n : ℝ) * W.L) := by
          simp_rw [← Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
      _ = avgErr W code * Real.exp ((n : ℝ) * ((b : ℝ) + 2 * (e : ℝ)) + (tailLen n : ℝ) * W.L) := by
          rw [st.pTime_sum, one_mul, avgErr_eq_sum_prefix_remCondErr W code tH htH]
      _ ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) *
          Real.exp ((n : ℝ) * ((b : ℝ) + 2 * (e : ℝ)) + (tailLen n : ℝ) * W.L) :=
          mul_le_mul_of_nonneg_right hcode (Real.exp_pos _).le
      _ = Real.exp (-6 * (e : ℝ) * (n : ℝ) + (tailLen n : ℝ) * W.L) := by
          rw [← Real.exp_add]; congr 1; ring
  linarith

/-- Full finite-`n` LP candidate vector `drVec : DQVarIdx P → ℝ` extracted from a code `code`. -/
noncomputable def drVec {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (hsched : ValidSchedule P n) : DQVarIdx P → ℝ
  | .mass π c => (drStateOfNode P n code b hsched π).binMass c
  | .alloc π q c v x =>
      ordStepAlloc P n code b π.1.depth (Nat.succ_le_of_lt π.2.1) (hsched.blk_pos π.1.depth)
        (drStateOfNode P n code b hsched π.1) q c v x

lemma drVec_nonneg {W : DMC X Y} {e : ℚ} (P : DQParams W e) (n : ℕ)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W))) (b : ℚ)
    (hsched : ValidSchedule P n) (idx : DQVarIdx P) :
    0 ≤ drVec P n code b hsched idx := by
  cases idx with
  | mass π c =>
    let st := drStateOfNode P n code b hsched π
    let _ := st.fintypeTimes
    unfold drVec DRState.binMass
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs <;> [exact st.mu_nonneg i τ y; exact le_rfl]
  | alloc π q c v x =>
    exact ordStepAlloc_nonneg P n code b π.1.depth (Nat.succ_le_of_lt π.2.1)
      (hsched.blk_pos π.1.depth) (drStateOfNode P n code b hsched π.1) q c v x

lemma drVec_le_box {W : DMC X Y} {e : ℚ} (P : DQParams W e) (b : ℚ)
    {N₀ : ℕ} (hDM : ∀ j ≥ N₀, ∀ M : ℕ,
      ((P.S_int - 1 : ℕ) : ℝ) * (kappa W) ^ j ≤ (M : ℝ) →
      Real.exp (-(j : ℝ) * (spherePackingReal W (R0 W) + (e : ℝ))) ≤ optAvgErr W j M)
    {n : ℕ} (hsched : ValidSchedule P n) (hN₀ : N₀ ≤ tailLen n) (hhi1 : hiErrBound W P n ≤ 1)
    (code : FeedbackCode X Y n (exactMsgCount n (R0 W)))
    (hcode : avgErr W code ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))))
    (idx : DQVarIdx P) :
    drVec P n code b hsched idx ≤ kappa W * ((P.S_int : ℝ) + 1) := by
  have hκ1 : 1 ≤ kappa W := one_le_kappa W
  have hS3 : (3 : ℝ) ≤ (P.S_int : ℝ) := by exact_mod_cast P.hS_ge
  cases idx with
  | mass π c =>
    rcases π with ⟨⟨⟨j, hj_lt⟩, p⟩, hvalid⟩
    cases j with
    | zero =>
      let c0 : P.CostIdx 0 := c
      have heq : drVec P n code b hsched (.mass ⟨⟨⟨0, hj_lt⟩, p⟩, hvalid⟩ c) =
          (rootDRState P n).binMass c0 := rfl
      rw [heq, rootDRState_binMass]
      split_ifs <;> nlinarith
    | succ k =>
      have hk_le : k + 1 ≤ P.H := Nat.lt_succ_iff.mp hj_lt
      let p_prev : Fin k → DQEdge P.gridSize { y : Y // y ∈ ZCols W } := fun i => p i.castSucc
      have hvalid_prev : IsValidDQPath P.H P.J p_prev := by
        refine ⟨Nat.le_of_succ_le hk_le, fun m hm => ?_⟩
        have hlt := hvalid.2 m (lt_trans hm (Nat.lt_succ_self k))
        have hcard_eq : (Finset.univ.filter (fun s : Fin k => s.1 < m ∧ (p_prev s).2.isSome)).card =
            (Finset.univ.filter (fun s : Fin (k + 1) => s.1 < m ∧ (p s).2.isSome)).card := by
          refine Finset.card_bij (fun s _ => s.castSucc) ?_ ?_ ?_
          · intro s hs
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          · intro s₁ _ s₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
          · intro s hs
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
            refine ⟨⟨s.1, lt_trans h1 hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, Fin.ext rfl⟩
        rw [hcard_eq]; exact hlt
      have hl_prev : pathJumps p_prev ≤ P.J := by
        have hlt := hvalid.2 k (Nat.lt_succ_self k)
        have hcard_eq : pathJumps p_prev =
            (Finset.univ.filter (fun s : Fin (k + 1) => s.1 < k ∧ (p s).2.isSome)).card := by
          unfold pathJumps
          refine Finset.card_bij (fun s _ => s.castSucc) ?_ ?_ ?_
          · intro s hs
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, (Finset.mem_filter.mp hs).2⟩
          · intro s₁ _ s₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
          · intro s hs
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
            refine ⟨⟨s.1, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, Fin.ext rfl⟩
        rw [hcard_eq]; exact le_of_lt hlt
      let stPrev := drStateOfPath P n code b hsched k (Nat.le_of_succ_le hk_le) p_prev
      have hinvPrev := drStateOfPath_DRInv P n code b hsched k (Nat.le_of_succ_le hk_le) p_prev
      change (drStateOfPath P n code b hsched (k + 1) hk_le p).binMass c ≤ _
      dsimp only [drStateOfPath]
      cases hlast : p (Fin.last k) with
      | mk q opt =>
        cases opt with
        | none =>
          have hN := hsched.blk_pos k
          have hact_le := drInv_active_mass_le b hDM hsched.tail_le hN₀ (Nat.le_of_succ_le hk_le)
            hl_prev code hcode hinvPrev
          let _ := stPrev.fintypeTimes
          have hmono := tBnd_mono P n (Nat.le_succ k)
          have hle_act : (ordStepDRState P n code b k hk_le hN stPrev q).binMass c ≤
              ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : stPrev.Times,
                ∑ y : Fin (tBnd P n k) → Y, stPrev.muAct b i τ y := by
            classical
            unfold DRState.binMass
            dsimp only [ordStepDRState]
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ => ?_
            rw [← Equiv.sum_comp (splitEquiv hmono).symm, Fintype.sum_prod_type]
            refine Finset.sum_le_sum fun y _ => ?_
            have hQ := P.hGrid_QSet q
            calc (∑ yblk : Fin (tBnd P n (k + 1) - tBnd P n k) → Y, _)
                ≤ ∑ yblk : Fin (blkLen P n k) → Y,
                    stPrev.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code k hk_le i y yblk := by
                  refine Finset.sum_le_sum fun yblk _ => ?_
                  have h1 : prefTake hmono ((splitEquiv hmono).symm (y, yblk)) = y :=
                    congr_arg Prod.fst ((splitEquiv hmono).apply_symm_apply (y, yblk))
                  have h2 : prefDrop hmono ((splitEquiv hmono).symm (y, yblk)) = yblk :=
                    congr_arg Prod.snd ((splitEquiv hmono).apply_symm_apply (y, yblk))
                  simp only [h1, h2]
                  have hnn := mul_nonneg (stPrev.muAct_nonneg b i τ y)
                    (blkTiltedProb_nonneg hQ code k hk_le i y yblk)
                  split_ifs <;> linarith
              _ = stPrev.muAct b i τ y := by
                  rw [← Finset.mul_sum, blkTiltedProb_sum_one hQ code k hk_le i y, mul_one]
          have hle1 : (ordStepDRState P n code b k hk_le hN stPrev q).binMass c ≤ (P.S_int : ℝ) + 1 :=
            hle_act.trans (hact_le.trans (by linarith))
          nlinarith
        | some y_jump =>
          have hjb := jumpStep_binMass_le P b hDM hsched hN₀ hk_le hl_prev code hcode hinvPrev q y_jump c
          exact hjb.trans (mul_le_mul_of_nonneg_left (by linarith) (kappa_pos W).le)
  | alloc π q c v x =>
    let st := drStateOfNode P n code b hsched π.1
    let _ := st.fintypeTimes
    have hN := hsched.blk_pos π.1.depth
    have hQ := P.hGrid_QSet q
    have hinv := drStateOfNode_DRInv P n code b hsched π.1
    have hact_le := drInv_active_mass_le b hDM hsched.tail_le hN₀ π.1.depth_le_H
      π.1.jumps_le_J code hcode hinv
    have hle_act : ordStepAlloc P n code b π.1.depth (Nat.succ_le_of_lt π.2.1) hN st q c v x ≤
        ∑ i : Fin (exactMsgCount n (R0 W)), ∑ τ : st.Times,
          ∑ y : Fin (tBnd P n π.1.depth) → Y, st.muAct b i τ y := by
      classical
      unfold ordStepAlloc
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun y _ => ?_
      calc (∑ yblk : Fin (blkLen P n π.1.depth) → Y, _)
          ≤ ∑ yblk : Fin (blkLen P n π.1.depth) → Y,
              st.muAct b i τ y * blkTiltedProb (P.gridQ q).toSimplex code π.1.depth (Nat.succ_le_of_lt π.2.1) i y yblk := by
            refine Finset.sum_le_sum fun yblk _ => ?_
            have hnn := mul_nonneg (st.muAct_nonneg b i τ y)
              (blkTiltedProb_nonneg hQ code π.1.depth (Nat.succ_le_of_lt π.2.1) i y yblk)
            split_ifs
            · calc st.muAct b i τ y * blkTiltedProb _ code _ _ i y yblk * (projCore W _ x)
                  ≤ st.muAct b i τ y * blkTiltedProb _ code _ _ i y yblk * 1 :=
                    mul_le_mul_of_nonneg_left ((projCore W _).le_one x) hnn
                _ = _ := mul_one _
            · exact hnn
        _ = st.muAct b i τ y := by
            rw [← Finset.mul_sum, blkTiltedProb_sum_one hQ code π.1.depth (Nat.succ_le_of_lt π.2.1) i y, mul_one]
    change ordStepAlloc P n code b π.1.depth (Nat.succ_le_of_lt π.2.1) hN st q c v x ≤ _
    have hle1 : ordStepAlloc P n code b π.1.depth (Nat.succ_le_of_lt π.2.1) hN st q c v x ≤ (P.S_int : ℝ) + 1 :=
      hle_act.trans (hact_le.trans (by linarith))
    nlinarith

/-- Helper: extract a strictly increasing subsequence from a `Frequently atTop` predicate on `ℕ`. -/
private lemma exists_strictMono_of_frequently_atTop {p : ℕ → Prop}
    (hp : ∃ᶠ n in Filter.atTop, p n) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ ∀ k, p (seq k) := by
  rw [Filter.frequently_atTop] at hp
  have h0 : ∃ n, p n := by obtain ⟨n, _, hn⟩ := hp 0; exact ⟨n, hn⟩
  have hnext : ∀ m : ℕ, ∃ n, m < n ∧ p n := by
    intro m
    obtain ⟨n, hge, hn⟩ := hp (m + 1)
    exact ⟨n, by omega, hn⟩
  let seq : ℕ → ℕ := Nat.rec (Classical.choose h0) (fun _ prev => Classical.choose (hnext prev))
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun k =>
    (Classical.choose_spec (hnext (seq k))).1
  have hsat : ∀ k, p (seq k) := by
    intro k
    cases k with
    | zero => exact Classical.choose_spec h0
    | succ k => exact (Classical.choose_spec (hnext (seq k))).2
  exact ⟨seq, hmono, hsat⟩

/-- **`DR` Sub-Target Extraction Theorem**:
    If infinitely many blocklengths `n` achieve average error `≤ exp(-n * (b + 8 * e))` at
    `M_n = exactMsgCount n (R0 W)`, then `b` is rationally feasible for `DQ` (`DQFeasible_rat P b`). -/
theorem extract_DR_feasible {W : DMC X Y}
    (_hr : 2 ≤ disjointSupportCount W) (_hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) (b : ℚ)
    (hinf : ∃ᶠ n in Filter.atTop,
      optAvgErr W n (exactMsgCount n (R0 W)) ≤
        Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ)))) :
    DQFeasible_rat P b := by
  classical
  obtain ⟨N₀, hDM⟩ := P.hS_DM
  have hev_N₀ : ∀ᶠ n in Filter.atTop, N₀ ≤ tailLen n :=
    tendsto_tailLen_atTop.eventually (eventually_ge_atTop N₀)
  have hev_hi1 : ∀ᶠ n in Filter.atTop, hiErrBound W P n ≤ 1 :=
    (tendsto_hiErrBound_zero W P).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hgood_freq : ∃ᶠ n in Filter.atTop,
      optAvgErr W n (exactMsgCount n (R0 W)) ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) ∧
      ValidSchedule P n ∧ N₀ ≤ tailLen n ∧ hiErrBound W P n ≤ 1 := by
    have hev_all : ∀ᶠ n in Filter.atTop, ValidSchedule P n ∧ N₀ ≤ tailLen n ∧ hiErrBound W P n ≤ 1 :=
      (eventually_validSchedule P).and (hev_N₀.and hev_hi1)
    exact hinf.and_eventually hev_all
  obtain ⟨seq, hseq_mono, hseq_good⟩ := exists_strictMono_of_frequently_atTop hgood_freq
  have hseq_atTop : Tendsto seq atTop atTop := hseq_mono.tendsto_atTop
  have hcode_ex : ∀ k : ℕ, ∃ code : FeedbackCode X Y (seq k) (exactMsgCount (seq k) (R0 W)),
      avgErr W code ≤ Real.exp (-(seq k : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) := by
    intro k
    obtain ⟨code, hcode⟩ := optAvgErr_attained W (seq k) (exactMsgCount (seq k) (R0 W))
      (exactMsgCount_pos (seq k) (R0 W))
    exact ⟨code, hcode.le.trans (hseq_good k).1⟩
  choose code hcode using hcode_ex
  let vec : ℕ → DQVarIdx P → ℝ := fun k => drVec P (seq k) (code k) b (hseq_good k).2.1
  let Bbox : ℝ := kappa W * ((P.S_int : ℝ) + 1)
  have hbox_comp : IsCompact (Set.univ.pi fun _ : DQVarIdx P => Set.Icc (0 : ℝ) Bbox) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hvec_mem : ∀ k : ℕ, vec k ∈ Set.univ.pi fun _ : DQVarIdx P => Set.Icc (0 : ℝ) Bbox := by
    intro k idx _
    exact ⟨drVec_nonneg P (seq k) (code k) b (hseq_good k).2.1 idx,
      drVec_le_box P b hDM (hseq_good k).2.1 (hseq_good k).2.2.1 (hseq_good k).2.2.2
        (code k) (hcode k) idx⟩
  obtain ⟨xStar, _, φ, hφ_mono, hφ_tend⟩ := hbox_comp.tendsto_subseq hvec_mem
  have hsub_atTop : Tendsto (fun k => seq (φ k)) atTop atTop :=
    hseq_atTop.comp hφ_mono.tendsto_atTop
  have hcoord : ∀ idx : DQVarIdx P, Tendsto (fun k => vec (φ k) idx) atTop (nhds (xStar idx)) :=
    fun idx => (continuous_apply idx).continuousAt.tendsto.comp hφ_tend
  -- Build `DQSolution P ℝ b` from `xStar`
  have hsol : Nonempty (DQSolution P ℝ b) := ⟨{
    mass := fun π c => xStar (.mass π c)
    alloc := fun π q c v x => xStar (.alloc π q c v x)
    mass_nonneg := fun π c =>
      ge_of_tendsto (hcoord (.mass π c))
        (Eventually.of_forall fun k => drVec_nonneg P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 (.mass π c))
    alloc_nonneg := fun π q c v x =>
      ge_of_tendsto (hcoord (.alloc π q c v x))
        (Eventually.of_forall fun k => drVec_nonneg P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 (.alloc π q c v x))
    root_mass := fun c => by
      have hconst : ∀ k, vec (φ k) (.mass (DQNode.root P) c) = if c.1 = 0 then (1 : ℝ) else 0 :=
        fun k => rootDRState_binMass P (seq (φ k)) c
      have ht := hcoord (.mass (DQNode.root P) c)
      simp_rw [hconst] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    mass_cap := fun π => by
      have hL : Tendsto (fun k => ∑ c : P.CostIdx π.depth,
          (P.activeCoeff b π.depth c : ℝ) * vec (φ k) (.mass π c)) atTop
          (nhds (∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * xStar (.mass π c))) :=
        tendsto_sum_local Finset.univ
          (fun c k => (P.activeCoeff b π.depth c : ℝ) * vec (φ k) (.mass π c))
          (fun c => (P.activeCoeff b π.depth c : ℝ) * xStar (.mass π c))
          (fun c _ => tendsto_const_nhds.mul (hcoord (.mass π c)))
      have hR : Tendsto (fun k => (P.S_int : ℝ) + hiErrBound W P (seq (φ k))) atTop (nhds (P.S_int : ℝ)) := by
        simpa using tendsto_const_nhds.add ((tendsto_hiErrBound_zero W P).comp hsub_atTop)
      refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k => ?_)
      let st := drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π
      change ∑ c : P.CostIdx π.depth, (P.activeCoeff b π.depth c : ℝ) * st.binMass c ≤ _
      rw [st.sum_activeCoeff_binMass b]
      exact drInv_active_mass_le b hDM (hseq_good (φ k)).2.1.tail_le (hseq_good (φ k)).2.2.1
        π.depth_le_H π.jumps_le_J (code (φ k)) (hcode (φ k))
        (drStateOfNode_DRInv P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π)
    term_cap := fun π => by
      have hL : Tendsto (fun k => ∑ c : P.CostIdx π.1.depth,
          (P.activeCoeff b π.1.depth c : ℝ) * vec (φ k) (.mass π.1 c)) atTop
          (nhds (∑ c : P.CostIdx π.1.depth, (P.activeCoeff b π.1.depth c : ℝ) * xStar (.mass π.1 c))) :=
        tendsto_sum_local Finset.univ
          (fun c k => (P.activeCoeff b π.1.depth c : ℝ) * vec (φ k) (.mass π.1 c))
          (fun c => (P.activeCoeff b π.1.depth c : ℝ) * xStar (.mass π.1 c))
          (fun c _ => tendsto_const_nhds.mul (hcoord (.mass π.1 c)))
      have hexp0 : Tendsto (fun n : ℕ => Real.exp (-6 * (e : ℝ) * (n : ℝ) + (tailLen n : ℝ) * W.L))
          atTop (nhds 0) := by
        have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
        have hrat : Tendsto (fun n : ℕ => (((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ)) * W.L) atTop (nhds 0) := by
          simpa using tendsto_tailLen_div_n.mul tendsto_const_nhds
        have hlt3e : ∀ᶠ n in atTop, (((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ)) * W.L < 3 * (e : ℝ) :=
          hrat.eventually (gt_mem_nhds (by positivity))
        have hexp_lim : Tendsto (fun n : ℕ => Real.exp (-3 * (e : ℝ) * (n : ℝ))) atTop (nhds 0) := by
          have hneg : Tendsto (fun n : ℕ => -3 * (e : ℝ) * (n : ℝ)) atTop atBot := by
            have h1 := Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 3 * (e : ℝ)) tendsto_natCast_atTop_atTop
            exact (tendsto_neg_atTop_atBot.comp h1).congr fun n => by dsimp; ring
          exact Real.tendsto_exp_atBot.comp hneg
        refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_ hexp_lim
        filter_upwards [hlt3e, eventually_ge_atTop 1] with n h3e hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hrew : (((tailLen n + 1 : ℕ) : ℝ) / (n : ℝ)) * W.L =
            (((tailLen n + 1 : ℕ) : ℝ) * W.L) / (n : ℝ) := by ring
        rw [hrew, div_lt_iff₀ hn_pos] at h3e
        have ht_le : (tailLen n : ℝ) * W.L ≤ ((tailLen n + 1 : ℕ) : ℝ) * W.L :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) W.L_nonneg
        exact Real.exp_le_exp.mpr (by linarith)
      have hR : Tendsto (fun k => normZeroErr W (tailLen (seq (φ k))) +
          Real.exp (-6 * (e : ℝ) * (seq (φ k) : ℝ) + (tailLen (seq (φ k)) : ℝ) * W.L))
          atTop (nhds (alphaPack W)) := by
        have h1 := (tendsto_alphaPack W).comp (tendsto_tailLen_atTop.comp hsub_atTop)
        have h2 := hexp0.comp hsub_atTop
        simpa [normZeroErr] using h1.add h2
      have hle_alpha : (∑ c : P.CostIdx π.1.depth,
          (P.activeCoeff b π.1.depth c : ℝ) * xStar (.mass π.1 c)) ≤ alphaPack W := by
        refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k => ?_)
        have hdH : π.1.depth = P.H := π.2.1
        let st := drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1
        have hinv := drStateOfNode_DRInv P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1
        rcases π with ⟨node, hdH', hlJ'⟩
        rcases node with ⟨⟨⟨d, hd_lt⟩, p⟩, hvalid⟩
        dsimp only [DQNode.depth] at hdH'
        subst hdH'
        exact horizon_active_mass_le P b (hseq_good (φ k)).2.1.tail_le (le_of_lt hlJ')
          (code (φ k)) (hcode (φ k)) hinv
      exact hle_alpha.trans P.ha_plus_ge
    mass_conserv := fun π q c => by
      have hL : Tendsto (fun k => ∑ v : P.LevelIdx, ∑ x : X, vec (φ k) (.alloc π q c v x)) atTop
          (nhds (∑ v : P.LevelIdx, ∑ x : X, xStar (.alloc π q c v x))) :=
        tendsto_sum_local Finset.univ
          (fun v k => ∑ x : X, vec (φ k) (.alloc π q c v x))
          (fun v => ∑ x : X, xStar (.alloc π q c v x))
          (fun v _ => tendsto_sum_local Finset.univ
            (fun x k => vec (φ k) (.alloc π q c v x))
            (fun x => xStar (.alloc π q c v x))
            (fun x _ => hcoord (.alloc π q c v x)))
      have hR : Tendsto (fun k => (P.activeCoeff b π.1.depth c : ℝ) * vec (φ k) (.mass π.1 c)) atTop
          (nhds ((P.activeCoeff b π.1.depth c : ℝ) * xStar (.mass π.1 c))) :=
        tendsto_const_nhds.mul (hcoord (.mass π.1 c))
      have hdiff_tend : Tendsto (fun k =>
          (P.activeCoeff b π.1.depth c : ℝ) * vec (φ k) (.mass π.1 c) -
            ∑ v : P.LevelIdx, ∑ x : X, vec (φ k) (.alloc π q c v x))
          atTop (nhds ((P.activeCoeff b π.1.depth c : ℝ) * xStar (.mass π.1 c) -
            ∑ v : P.LevelIdx, ∑ x : X, xStar (.alloc π q c v x))) := hR.sub hL
      have hbad_zero : Tendsto (fun k => badBlkBound W P (seq (φ k)) π.1.depth) atTop (nhds 0) :=
        (tendsto_badBlkBound_zero W P π.1.depth).comp hsub_atTop
      have hdiff_zero : (P.activeCoeff b π.1.depth c : ℝ) * xStar (.mass π.1 c) -
          ∑ v : P.LevelIdx, ∑ x : X, xStar (.alloc π q c v x) = 0 := by
        apply le_antisymm
        · refine le_of_tendsto_of_tendsto hdiff_tend hbad_zero (Eventually.of_forall fun k => ?_)
          exact (ordStepAlloc_mass_conserv_bounds P b hDM (hseq_good (φ k)).2.1 (hseq_good (φ k)).2.2.1
            (Nat.succ_le_of_lt π.2.1) π.1.jumps_le_J (code (φ k)) (hcode (φ k))
            (drStateOfNode_DRInv P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q c).2
        · refine ge_of_tendsto hdiff_tend (Eventually.of_forall fun k => ?_)
          exact (ordStepAlloc_mass_conserv_bounds P b hDM (hseq_good (φ k)).2.1 (hseq_good (φ k)).2.2.1
            (Nat.succ_le_of_lt π.2.1) π.1.jumps_le_J (code (φ k)) (hcode (φ k))
            (drStateOfNode_DRInv P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q c).1
      linarith
    col_balance := fun π q c v y => by
      have hL : Tendsto (fun k => (kappaQ W : ℝ) *
          ∑ x : X, (suppMatQ W x y.1 : ℝ) * vec (φ k) (.alloc π q c v x)) atTop
          (nhds ((kappaQ W : ℝ) * ∑ x : X, (suppMatQ W x y.1 : ℝ) * xStar (.alloc π q c v x))) :=
        tendsto_const_nhds.mul (tendsto_sum_local Finset.univ
          (fun x k => (suppMatQ W x y.1 : ℝ) * vec (φ k) (.alloc π q c v x))
          (fun x => (suppMatQ W x y.1 : ℝ) * xStar (.alloc π q c v x))
          (fun x _ => tendsto_const_nhds.mul (hcoord (.alloc π q c v x))))
      have hR : Tendsto (fun k => ∑ x : X, vec (φ k) (.alloc π q c v x)) atTop
          (nhds (∑ x : X, xStar (.alloc π q c v x))) :=
        tendsto_sum_local Finset.univ
          (fun x k => vec (φ k) (.alloc π q c v x))
          (fun x => xStar (.alloc π q c v x))
          (fun x _ => hcoord (.alloc π q c v x))
      have heq_k : ∀ k, (kappaQ W : ℝ) *
          ∑ x : X, (suppMatQ W x y.1 : ℝ) * vec (φ k) (.alloc π q c v x) =
          ∑ x : X, vec (φ k) (.alloc π q c v x) := fun k =>
        ordStepAlloc_col_balance P (seq (φ k)) (code (φ k)) b π.1.depth (Nat.succ_le_of_lt π.2.1)
          ((hseq_good (φ k)).2.1.blk_pos π.1.depth)
          (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q c v y
      simp_rw [heq_k] at hL
      exact tendsto_nhds_unique hL hR
    cost_band := fun π q c v => by
      dsimp only
      have hp : Tendsto (fun k => ∑ x : X, vec (φ k) (.alloc π q c v x)) atTop
          (nhds (∑ x : X, xStar (.alloc π q c v x))) :=
        tendsto_sum_local Finset.univ
          (fun x k => vec (φ k) (.alloc π q c v x))
          (fun x => xStar (.alloc π q c v x))
          (fun x _ => hcoord (.alloc π q c v x))
      have hd : Tendsto (fun k => ∑ x : X, (P.dHatCoeff q x : ℝ) * vec (φ k) (.alloc π q c v x)) atTop
          (nhds (∑ x : X, (P.dHatCoeff q x : ℝ) * xStar (.alloc π q c v x))) :=
        tendsto_sum_local Finset.univ
          (fun x k => (P.dHatCoeff q x : ℝ) * vec (φ k) (.alloc π q c v x))
          (fun x => (P.dHatCoeff q x : ℝ) * xStar (.alloc π q c v x))
          (fun x _ => tendsto_const_nhds.mul (hcoord (.alloc π q c v x)))
      have hL : Tendsto (fun k => |∑ x : X, (P.dHatCoeff q x : ℝ) * vec (φ k) (.alloc π q c v x) -
            (P.levelVal v : ℝ) * ∑ x : X, vec (φ k) (.alloc π q c v x)|) atTop
          (nhds |∑ x : X, (P.dHatCoeff q x : ℝ) * xStar (.alloc π q c v x) -
            (P.levelVal v : ℝ) * ∑ x : X, xStar (.alloc π q c v x)|) :=
        (hd.sub (tendsto_const_nhds.mul hp)).abs
      have hR : Tendsto (fun k => (2 * (P.ν : ℝ)) * ∑ x : X, vec (φ k) (.alloc π q c v x)) atTop
          (nhds ((2 * (P.ν : ℝ)) * ∑ x : X, xStar (.alloc π q c v x))) :=
        tendsto_const_nhds.mul hp
      refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k => ?_)
      exact ordStepAlloc_cost_band P (seq (φ k)) (code (φ k)) b π.1.depth
        (Nat.succ_le_of_lt π.2.1) ((hseq_good (φ k)).2.1.blk_pos π.1.depth)
        (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q c v
    ord_trans := fun π q c' => by
      have hL := hcoord (.mass (π.extendOrd q) c')
      have hR : Tendsto (fun k => ∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
          if c.1 + v.1 = c'.1 then ∑ x : X, vec (φ k) (.alloc π q c v x) else 0) atTop
          (nhds (∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
            if c.1 + v.1 = c'.1 then ∑ x : X, xStar (.alloc π q c v x) else 0)) :=
        tendsto_sum_local Finset.univ _ _ fun c _ =>
          tendsto_sum_local Finset.univ _ _ fun v _ => by
            split_ifs
            · exact tendsto_sum_local Finset.univ _ _ fun x _ => hcoord (.alloc π q c v x)
            · exact tendsto_const_nhds
      have heq_k : ∀ k, vec (φ k) (.mass (π.extendOrd q) c') =
          ∑ c : P.CostIdx π.1.depth, ∑ v : P.LevelIdx,
            if c.1 + v.1 = c'.1 then ∑ x : X, vec (φ k) (.alloc π q c v x) else 0 := fun k => by
        change (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 (π.extendOrd q)).binMass c' = _
        rw [drStateOfNode_extendOrd]
        exact ordStep_binMass_eq P (seq (φ k)) (code (φ k)) b π.1.depth
          (Nat.succ_le_of_lt π.2.1) ((hseq_good (φ k)).2.1.blk_pos π.1.depth)
          (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q c'
      simp_rw [heq_k] at hL
      exact tendsto_nhds_unique hL hR
    jump_trans := fun π q y_jump c' => by
      have hL := hcoord (.mass (π.extendJump q y_jump) c')
      have hR : Tendsto (fun k => ∑ c : P.CostIdx π.1.depth,
          if c.1 = c'.1 then
            (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ x : X,
              (suppMatQ W x y_jump.1 : ℝ) * vec (φ k) (.alloc π q c v x)
          else 0) atTop
          (nhds (∑ c : P.CostIdx π.1.depth,
            if c.1 = c'.1 then
              (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ x : X,
                (suppMatQ W x y_jump.1 : ℝ) * xStar (.alloc π q c v x)
            else 0)) :=
        tendsto_sum_local Finset.univ _ _ fun c _ => by
          split_ifs
          · exact tendsto_const_nhds.mul (tendsto_sum_local Finset.univ _ _ fun v _ =>
              tendsto_sum_local Finset.univ _ _ fun x _ =>
                tendsto_const_nhds.mul (hcoord (.alloc π q c v x)))
          · exact tendsto_const_nhds
      have hdiff_tend := (hL.sub hR).abs
      have habs_zero : |xStar (.mass (π.extendJump q y_jump) c') -
          ∑ c : P.CostIdx π.1.depth,
            if c.1 = c'.1 then
              (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ x : X,
                (suppMatQ W x y_jump.1 : ℝ) * xStar (.alloc π q c v x)
            else 0| = 0 := by
        apply le_antisymm _ (abs_nonneg _)
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [zero_add]
        have hκ_pos : 0 < kappa W := kappa_pos W
        have hS1_pos : 0 < (P.S_int : ℝ) + 1 := by positivity
        let δ_proj : ℝ := ε / (kappa W * ((P.S_int : ℝ) + 1))
        have hδp_pos : 0 < δ_proj := by positivity
        obtain ⟨δ_psi, hδpsi_pos, hδpsi_imp⟩ := exists_delta_projCore_grid P hδp_pos
        let K : ℝ := 1 + (Fintype.card Y : ℝ) * ((Fintype.card X : ℝ) + 1)
        have hK_pos : 0 < K := by positivity
        have htol_ev : ∀ᶠ k in atTop,
            1 ≤ ((seq (φ k) - tailLen (seq (φ k)) : ℕ) : ℝ) / (P.H : ℝ) - 1 ∧
            1 / Real.sqrt (Real.sqrt (((seq (φ k) - tailLen (seq (φ k)) : ℕ) : ℝ) / (P.H : ℝ) - 1)) <
              δ_psi / (2 * K) := by
          have h1 := ((tendsto_blkLen_min_atTop P).comp hsub_atTop).eventually (eventually_ge_atTop (1 : ℝ))
          have h2 := ((tendsto_drTol_real_atTop.comp (tendsto_blkLen_min_atTop P)).comp hsub_atTop).eventually
            (gt_mem_nhds (by positivity : 0 < δ_psi / (2 * K)))
          exact h1.and h2
        have hRHS_lim : Tendsto (fun k =>
            kappa W * (badBlkBound W P (seq (φ k)) π.1.depth +
              ((P.S_int : ℝ) + hiErrBound W P (seq (φ k))) * δ_proj))
            atTop (nhds (kappa W * (0 + ((P.S_int : ℝ) + 0) * δ_proj))) := by
          have h1 := (tendsto_badBlkBound_zero W P π.1.depth).comp hsub_atTop
          have h2 := (tendsto_hiErrBound_zero W P).comp hsub_atTop
          exact tendsto_const_nhds.mul (h1.add ((tendsto_const_nhds.add h2).mul tendsto_const_nhds))
        have hle_lim : |xStar (.mass (π.extendJump q y_jump) c') -
            ∑ c : P.CostIdx π.1.depth,
              if c.1 = c'.1 then
                (kappaQ W : ℝ) * ∑ v : P.LevelIdx, ∑ x : X,
                  (suppMatQ W x y_jump.1 : ℝ) * xStar (.alloc π q c v x)
              else 0| ≤
            kappa W * (0 + ((P.S_int : ℝ) + 0) * δ_proj) := by
          refine le_of_tendsto_of_tendsto hdiff_tend hRHS_lim ?_
          filter_upwards [htol_ev] with k ⟨hmin1, hminTol⟩
          have hproj_k : ∀ (i : Fin (exactMsgCount (seq (φ k)) (R0 W)))
              (y : Fin (tBnd P (seq (φ k)) π.1.depth) → Y)
              (yblk : Fin (blkLen P (seq (φ k)) π.1.depth) → Y),
              IsGoodBlk P (code (φ k)) π.1.depth (Nat.succ_le_of_lt π.2.1)
                ((hseq_good (φ k)).2.1.blk_pos π.1.depth) q i y yblk →
              ∑ x : X, |empU (code (φ k)) π.1.depth (Nat.succ_le_of_lt π.2.1)
                  ((hseq_good (φ k)).2.1.blk_pos π.1.depth) i y yblk x -
                projCore W (empU (code (φ k)) π.1.depth (Nat.succ_le_of_lt π.2.1)
                  ((hseq_good (φ k)).2.1.blk_pos π.1.depth) i y yblk) x| ≤ δ_proj := by
            intro i y yblk hgood
            have hpsi := psiQ_empU_le_of_isGoodBlk hgood
            have hlb := blkLen_ge_sub_one P (seq (φ k)) π.1.depth
            have htol_le : drTol (blkLen P (seq (φ k)) π.1.depth) ≤
                1 / Real.sqrt (Real.sqrt (((seq (φ k) - tailLen (seq (φ k)) : ℕ) : ℝ) / (P.H : ℝ) - 1)) := by
              unfold drTol
              have hs1 : 0 < Real.sqrt (Real.sqrt (((seq (φ k) - tailLen (seq (φ k)) : ℕ) : ℝ) / (P.H : ℝ) - 1)) :=
                Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
              exact one_div_le_one_div_of_le hs1 (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlb))
            have htol_lt : drTol (blkLen P (seq (φ k)) π.1.depth) < δ_psi / (2 * K) :=
              lt_of_le_of_lt htol_le hminTol
            have hpsi_lt : psiQ W (P.gridQ q).toSimplex
                (empU (code (φ k)) π.1.depth (Nat.succ_le_of_lt π.2.1)
                  ((hseq_good (φ k)).2.1.blk_pos π.1.depth) i y yblk) < δ_psi := by
              have h1 : K * drTol (blkLen P (seq (φ k)) π.1.depth) < δ_psi / 2 := by
                have hm := mul_lt_mul_of_pos_left htol_lt hK_pos
                have hrew : K * (δ_psi / (2 * K)) = δ_psi / 2 := by field_simp [hK_pos.ne']
                linarith
              dsimp only [K] at h1
              linarith
            exact (hδpsi_imp q _ hpsi_lt).le
          have hjump := jumpStep_trans_diff_le P b hDM (hseq_good (φ k)).2.1 (hseq_good (φ k)).2.2.1
            (Nat.succ_le_of_lt π.2.1) π.1.jumps_le_J (code (φ k)) (hcode (φ k))
            (drStateOfNode_DRInv P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1)
            q y_jump c' hδp_pos.le hproj_k
          have hnode_eq : vec (φ k) (.mass (π.extendJump q y_jump) c') =
              (jumpStepDRState P (seq (φ k)) (code (φ k)) b π.1.depth (Nat.succ_le_of_lt π.2.1)
                ((hseq_good (φ k)).2.1.blk_pos π.1.depth)
                (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1 π.1) q y_jump).binMass c' := by
            change (drStateOfNode P (seq (φ k)) (code (φ k)) b (hseq_good (φ k)).2.1
              (π.extendJump q y_jump)).binMass c' = _
            rw [drStateOfNode_extendJump]
            rfl
          rw [hnode_eq]
          exact hjump
        have hbound_eps : kappa W * (0 + ((P.S_int : ℝ) + 0) * δ_proj) ≤ ε := by
          dsimp only [δ_proj]
          have h1 : kappa W * ((P.S_int : ℝ) * (ε / (kappa W * ((P.S_int : ℝ) + 1)))) ≤
              kappa W * (((P.S_int : ℝ) + 1) * (ε / (kappa W * ((P.S_int : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hκ_pos.le
          have h2 : kappa W * (((P.S_int : ℝ) + 1) * (ε / (kappa W * ((P.S_int : ℝ) + 1)))) = ε := by
            field_simp [hκ_pos.ne', hS1_pos.ne']
          linarith
        exact hle_lim.trans hbound_eps
      exact sub_eq_zero.mp (abs_eq_zero.mp habs_zero)
  }⟩
  -- Catch #1: Lift real `DQSolution P ℝ b` to rational feasibility `DQFeasible_rat P b`
  exact (DQFeasible_rat_iff_solution P b).mpr ((DQSolution_rat_iff_real P b).mpr hsol)

theorem extract_DR_solution {W : DMC X Y}
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) (b : ℚ)
    (hinf : ∃ᶠ n in Filter.atTop,
      optAvgErr W n (exactMsgCount n (R0 W)) ≤
        Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ)))) :
    Nonempty (DQSolution P ℚ b) :=
  (DQFeasible_rat_iff_solution P b).mp (extract_DR_feasible hr hκ P b hinf)

end TreeExtractionDR5

/-! ### 6. Main Converse Theorem (`extract_DR_converse`) and Corollaries -/

section MainConverse

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- `P_eQ P + e` always lies inside the finite target grid `P.targetGrid`. -/
lemma P_eQ_add_e_mem_targetGrid (W : DMC X Y) {e : ℚ} (P : DQParams W e) :
    P_eQ P + e ∈ P.targetGrid := by
  have hmem := P_eQ_mem_targetGrid P
  unfold DQParams.targetGrid at hmem ⊢
  rw [Finset.mem_image] at hmem ⊢
  obtain ⟨k, hk_range, hk_eq⟩ := hmem
  refine ⟨k + 1, Finset.mem_range.mpr ?_, by push_cast; linarith⟩
  have hPe_le := P_e_le_max_B_Bstar W P
  rw [P_e_eq_cast_P_eQ] at hPe_le
  have hB_le_L : (P.B_minus : ℝ) ≤ W.L := P.hB_le.trans (B_finite W).2
  have hBstar_le_L : B_star W ≤ W.L := B_star_le_L W
  have he_lt1 : (e : ℝ) < 1 / 100 := by
    have := Rat.cast_lt (K := ℝ).mpr P.he_small; simpa using this
  have hν_le : (P.ν : ℝ) ≤ (e : ℝ) / 10 := by
    have := Rat.cast_le (K := ℝ).mpr P.hν_le; simpa using this
  have hPe_lt : (P_eQ P : ℝ) + (e : ℝ) < (P.C_int : ℝ) := by
    have hmax_le : max (P.B_minus : ℝ) (B_star W + 4 * (P.ν : ℝ)) ≤ W.L + 1 :=
      max_le (by linarith) (by linarith)
    linarith [P.hC_int, R0_nonneg W, Nat.cast_nonneg (α := ℝ) (Fintype.card X),
      Nat.cast_nonneg (α := ℝ) (Fintype.card Y)]
  have hPe_leQ : P_eQ P + e ≤ (P.C_int : ℚ) := by
    have hcast : ((P_eQ P + e : ℚ) : ℝ) < (P.C_int : ℝ) := by simpa using hPe_lt
    exact (Rat.cast_lt.mp hcast).le
  have hk1_le : ((k + 1 : ℕ) : ℚ) ≤ (P.C_int : ℚ) / e := by
    rw [le_div_iff₀ P.he_pos]
    have hmul : ((k + 1 : ℕ) : ℚ) * e = P_eQ P + e := by push_cast; linarith
    rw [hmul]
    exact hPe_leQ
  exact Nat.lt_succ_of_le (Nat.le_floor hk1_le)

/-- No subsequence can achieve average-error exponent `≥ P_e P + 9 * e`. -/
theorem extract_DR_not_frequently_ge_nine_e (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    ¬ (∃ᶠ n in Filter.atTop, P_e P + 9 * (e : ℝ) ≤ expAvReal W n (exactMsgCount n (R0 W))) := by
  intro hfreq
  let b : ℚ := P_eQ P + e
  have hinf : ∃ᶠ n in Filter.atTop,
      optAvgErr W n (exactMsgCount n (R0 W)) ≤
        Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) := by
    have hcomb := hfreq.and_eventually (eventually_ge_atTop 1)
    refine hcomb.mono fun n ⟨hexp, hn1⟩ => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hopt_pos : 0 < optAvgErr W n (exactMsgCount n (R0 W)) :=
      optAvgErr_exactMsgCount_pos W hκ hn1
    unfold expAvReal at hexp
    have hmul : (n : ℝ) * (P_e P + 9 * (e : ℝ)) ≤ -Real.log (optAvgErr W n (exactMsgCount n (R0 W))) := by
      have h := mul_le_mul_of_nonneg_left hexp hn_pos.le
      have hrew : (n : ℝ) * (-(1 / (n : ℝ)) * Real.log (optAvgErr W n (exactMsgCount n (R0 W)))) =
          -Real.log (optAvgErr W n (exactMsgCount n (R0 W))) := by field_simp [hn_pos.ne']
      linarith
    have hb_eq : (b : ℝ) + 8 * (e : ℝ) = P_e P + 9 * (e : ℝ) := by
      dsimp only [b]; rw [P_e_eq_cast_P_eQ]; push_cast; ring
    have hlog_le : Real.log (optAvgErr W n (exactMsgCount n (R0 W))) ≤
        -(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ)) := by
      rw [hb_eq]; linarith
    calc optAvgErr W n (exactMsgCount n (R0 W))
        = Real.exp (Real.log (optAvgErr W n (exactMsgCount n (R0 W)))) := (Real.exp_log hopt_pos).symm
      _ ≤ Real.exp (-(n : ℝ) * ((b : ℝ) + 8 * (e : ℝ))) := Real.exp_le_exp.mpr hlog_le
  have hfeas : DQFeasible_rat P b := extract_DR_feasible hr hκ P b hinf
  have hle := le_P_eQ P (P_eQ_add_e_mem_targetGrid W P) hfeas
  have he_pos := P.he_pos
  linarith

/-- Eventually `expAvReal W n (exactMsgCount n (R0 W)) ≤ P_e P + 10 * e`. -/
theorem extract_DR_expAvReal_eventually_le (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    ∀ᶠ n in Filter.atTop, expAvReal W n (exactMsgCount n (R0 W)) ≤ P_e P + 10 * (e : ℝ) := by
  have hnot := extract_DR_not_frequently_ge_nine_e W hr hκ P
  rw [Filter.not_frequently] at hnot
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  filter_upwards [hnot] with n hn
  have hlt : expAvReal W n (exactMsgCount n (R0 W)) < P_e P + 9 * (e : ℝ) := not_le.mp hn
  linarith

/-- **Main `DR` Converse Theorem (`extract_DR_converse`)**:
    For every DMC `W` with `2 ≤ r(W) < κ(W)` and every valid `DQParams W e`, eventually
    `0 < optAvgErr W n (exactMsgCount n (R0 W))` and
    `expAvReal W n (exactMsgCount n (R0 W)) ≤ P_e P + 10 * e`. -/
theorem extract_DR_converse (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    (∀ᶠ n in Filter.atTop, 0 < optAvgErr W n (exactMsgCount n (R0 W))) ∧
    (∀ᶠ n in Filter.atTop, expAvReal W n (exactMsgCount n (R0 W)) ≤ P_e P + 10 * (e : ℝ)) :=
  ⟨optAvgErr_exactMsgCount_pos_eventually W hκ, extract_DR_expAvReal_eventually_le W hr hκ P⟩

/-- `limsup` form of `extract_DR_converse`:
    `limsup_n expAvReal W n (exactMsgCount n (R0 W)) ≤ P_e P + 10 * e`. -/
theorem extract_DR_limsup_le (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e) :
    Filter.limsup (fun n => expAvReal W n (exactMsgCount n (R0 W))) Filter.atTop ≤
      P_e P + 10 * (e : ℝ) := by
  have hev_le := extract_DR_expAvReal_eventually_le W hr hκ P
  have hev_nn : ∀ᶠ n in Filter.atTop, 0 ≤ expAvReal W n (exactMsgCount n (R0 W)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold expAvReal
    have hopt_pos := optAvgErr_exactMsgCount_pos W hκ hn
    have hopt_le1 := optAvgErr_le_one W n (exactMsgCount n (R0 W)) (exactMsgCount_pos n (R0 W))
    have hlog_le0 : Real.log (optAvgErr W n (exactMsgCount n (R0 W))) ≤ 0 :=
      Real.log_nonpos hopt_pos.le hopt_le1
    have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    nlinarith
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n => expAvReal W n (exactMsgCount n (R0 W))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop hev_nn
  exact Filter.limsup_le_of_le hcob hev_le

/-- Contradiction sub-target form: it is impossible for `expAvReal` to eventually stay
    `≥ P_e P + 10 * e`. -/
theorem extract_DR_subtarget_false (W : DMC X Y)
    (hr : 2 ≤ disjointSupportCount W) (hκ : (disjointSupportCount W : ℝ) < kappa W)
    {e : ℚ} (P : DQParams W e)
    (hge : ∀ᶠ n in Filter.atTop, P_e P + 10 * (e : ℝ) ≤ expAvReal W n (exactMsgCount n (R0 W))) :
    False := by
  have hnot := extract_DR_not_frequently_ge_nine_e W hr hκ P
  have he_pos : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr P.he_pos
  apply hnot
  exact hge.frequently.mono fun n hn => by linarith

end MainConverse

end FeedbackDMC.TrackD
