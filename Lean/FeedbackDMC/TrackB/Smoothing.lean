module

public import FeedbackDMC.Analytic
public import RateChecks.ClockBudget
public import RateChecks.BoundaryLimit
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Channel Smoothing, Easy Direction, and Pairwise-Intersecting Padding (DD §§1, 4; DH Eq. (6))

Provides the operational smoothing and padding foundation for Track B (G19):
- Uniform-replacement mixing `mixUnif` and its equality with `DMC.smooth`
- Elementary analytic inequalities (`log_one_sub_le`, `thirteen_mul_sq_log_le` for RT-3,
  `one_add_twenty_log_le_sqrt` for DG §2, `smooth_L_le`)
- Easy direction via finite shared seed `Seed Y n := Fin n → Option Y` (zero measure theory):
  `optAvgErr_le_smooth`, `optAvgErr_smooth_mono`, `expAvReal_smooth_le`, `expAvReal_smooth_mono`
- DH Eq. (6) pairwise-intersecting single-step padding lemma (`pairwise_padding_step`) reusing
  `RateChecks.Boundary.common_column`, deterministic multi-step suffix padding `padPathFrom`,
  `optAvgErr_ge_pairwise_padding`, and uniform exponent upper bound
  `expAvReal_le_of_pairwiseIntersecting`
- Expurgation exponent corollary `expMaxReal_ge_expAvReal_double`.
-/

@[expose] public section

namespace FeedbackDMC.TrackB

open Finset BigOperators

/-! ### 1. Elementary Real Inequalities and `DMC.smooth` Bounds -/

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have h2 := Real.log_le_log (by norm_num) h1
  rwa [Real.log_exp] at h2

lemma log_one_sub_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  have hinv : -Real.log (1 - u) = Real.log (1 / (1 - u)) := by
    rw [one_div, Real.log_inv]
  rw [hinv]
  have hlog : Real.log (1 / (1 - u)) ≤ 1 / (1 - u) - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
  have halg : 1 / (1 - u) - 1 = u / (1 - u) := by
    field_simp [hpos.ne']
    ring
  rw [halg] at hlog
  have hle : u / (1 - u) ≤ 2 * u := by
    rw [div_le_iff₀ hpos]
    nlinarith
  exact hlog.trans hle

/-- RT-3 analytic inequality: for `0 < t ≤ 1/100`, `13 * t^2 * ln(1 / t) ≤ t`. -/
lemma thirteen_mul_sq_log_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 100) :
    13 * t ^ 2 * Real.log (1 / t) ≤ t := by
  have h100 : (100 : ℝ) ≤ 1 / t := by
    rw [le_div_iff₀ ht0]
    linarith
  have hxpos : 0 < 1 / t := one_div_pos.mpr ht0
  have he5 : (100 : ℝ) < Real.exp 5 := by
    have hbase : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.7 : ℝ) ^ (5 : ℕ) < (Real.exp 1) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ hbase (by norm_num) (by norm_num)
    have hexp5 : (Real.exp 1) ^ (5 : ℕ) = Real.exp 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp5] at hpow
    linarith [show (100 : ℝ) < (2.7 : ℝ) ^ (5 : ℕ) by norm_num]
  have hlog100 : Real.log 100 ≤ 5 := by
    have h := Real.log_le_log (by norm_num) he5.le
    rwa [Real.log_exp] at h
  have hsplit : Real.log (1 / t) = Real.log 100 + Real.log ((1 / t) / 100) := by
    rw [← Real.log_mul (by norm_num) (div_pos hxpos (by norm_num)).ne']
    congr 1; field_simp
  have hrem : Real.log ((1 / t) / 100) ≤ (1 / t) / 100 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hxpos (by norm_num))
  have hlog_le : Real.log (1 / t) ≤ (1 / t) / 13 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 13 * t ^ 2 by positivity)
  have hrhs : 13 * t ^ 2 * ((1 / t) / 13) = t := by
    field_simp [ht0.ne']
  linarith

/-- DG §2 analytic bound: `1 + 20 * ln A ≤ 21 * √A` for `10000 ≤ A`. -/
lemma one_add_twenty_log_le_sqrt {A : ℝ} (hA : 10000 ≤ A) :
    1 + 20 * Real.log A ≤ 21 * Real.sqrt A := by
  have hApos : 0 < A := by linarith
  have hspos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
  have hsge : 100 ≤ Real.sqrt A := by
    rw [show (100 : ℝ) = Real.sqrt 10000 by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hA
  have hlog_le : Real.log A ≤ Real.sqrt A := by
    have h4 : Real.log (Real.sqrt (Real.sqrt A)) ≤ Real.sqrt (Real.sqrt A) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hspos)
    have hlogA4 : Real.log A = 4 * Real.log (Real.sqrt (Real.sqrt A)) := by
      rw [Real.log_sqrt hspos.le, Real.log_sqrt hApos.le]; ring
    have hrr : 4 * Real.sqrt (Real.sqrt A) ≤ Real.sqrt A := by
      have h10 : (10 : ℝ) ≤ Real.sqrt (Real.sqrt A) := by
        rw [show (10 : ℝ) = Real.sqrt 100 by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hsge
      have hsq : Real.sqrt (Real.sqrt A) * Real.sqrt (Real.sqrt A) = Real.sqrt A :=
        Real.mul_self_sqrt hspos.le
      nlinarith
    linarith
  linarith

/-- Uniform-replacement channel `(1 - α) W + α Unif` for `α ∈ [0, 1]`. -/
noncomputable def mixUnif {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : DMC X Y where
  prob x y := (1 - α) * W.prob x y + α / (Fintype.card Y : ℝ)
  nonneg x y := by
    have h1a : 0 ≤ 1 - α := sub_nonneg.mpr h1
    have h2 : 0 ≤ W.prob x y := W.nonneg x y
    positivity
  row_sum x := by
    have hcard : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, W.row_sum x, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
    ring

lemma smooth_eq_mixUnif {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) :
    W.smooth A hA =
      mixUnif W (Real.exp (-A)) (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) := by
  rfl

lemma smooth_minPos_ge {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) :
    Real.exp (-A) / (Fintype.card Y : ℝ) ≤ (W.smooth A hA).minPos := by
  classical
  unfold DMC.minPos
  rw [Finset.le_inf'_iff]
  intro p _
  dsimp [DMC.smooth]
  have h1 : 0 ≤ 1 - Real.exp (-A) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  linarith [mul_nonneg h1 (W.nonneg p.1 p.2)]

lemma smooth_L_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) :
    (W.smooth A hA).L ≤ A + Real.log (Fintype.card Y : ℝ) := by
  have hm : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < Real.exp (-A) / (Fintype.card Y : ℝ) := div_pos (Real.exp_pos _) hm
  have hlog := Real.log_le_log hpos (smooth_minPos_ge W A hA)
  rw [Real.log_div (Real.exp_pos _).ne' hm.ne', Real.log_exp] at hlog
  unfold DMC.L
  linarith

/-! ### 2. Easy Direction: Finite Shared Seed `Option Y` Simulation -/

/-- Finite shared randomness for `n` steps: `none` keeps the real output, `some u` replaces it. -/
abbrev Seed (Y : Type*) (n : ℕ) := Fin n → Option Y

/-- Single-step seed probability: `1 - α` for `none`, `α / |Y|` for `some u`. -/
noncomputable def seedStepProb {Y : Type*} [Fintype Y] [Nonempty Y] (α : ℝ) : Option Y → ℝ
  | none => 1 - α
  | some _ => α / (Fintype.card Y : ℝ)

lemma seedStepProb_nonneg {Y : Type*} [Fintype Y] [Nonempty Y] {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (s : Option Y) : 0 ≤ seedStepProb α s := by
  cases s with
  | none => exact sub_nonneg.mpr h1
  | some _ => dsimp [seedStepProb]; positivity

lemma seedStepProb_sum_one {Y : Type*} [Fintype Y] [Nonempty Y] (α : ℝ) :
    ∑ s : Option Y, seedStepProb α s = 1 := by
  have hcard : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_option]
  dsimp [seedStepProb]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- Product distribution on `Seed Y n`. -/
noncomputable def seedDist {Y : Type*} [Fintype Y] [Nonempty Y]
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (n : ℕ) : Simplex (Seed Y n) where
  val ω := ∏ t : Fin n, seedStepProb α (ω t)
  nonneg ω := Finset.prod_nonneg (fun t _ => seedStepProb_nonneg h0 h1 (ω t))
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (s : Option Y) => seedStepProb α s)]
    simp_rw [seedStepProb_sum_one]
    simp

/-- Output replacement map: `none` passes `y` through; `some u` outputs `u`. -/
def simOut {Y : Type*} (s : Option Y) (y : Y) : Y := s.getD y

/-- Coordinatewise simulated output sequence. -/
def simSeq {Y : Type*} {n : ℕ} (ω : Seed Y n) (y : Fin n → Y) : Fin n → Y :=
  fun t => simOut (ω t) (y t)

/-- Causal seeded code running `C` on simulated outputs under shared seed `ω`. -/
def seededCode {X Y : Type*} {n M : ℕ} (C : FeedbackCode X Y n M) (ω : Seed Y n) :
    FeedbackCode X Y n M where
  enc := ⟨fun t m pref =>
    C.enc.encode t m (fun r => simOut (ω ⟨r.1, lt_trans r.2 t.2⟩) (pref r))⟩
  dec y := C.dec (simSeq ω y)

private lemma single_step_seed_pushforward {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (W : DMC X Y) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (x : X) (z : Y) :
    (∑ p : Option Y × Y, if simOut p.1 p.2 = z then seedStepProb α p.1 * W.prob x p.2 else 0) =
      (mixUnif W α h0 h1).prob x z := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have hnone : (∑ y : Y, if simOut (none : Option Y) y = z then seedStepProb α (none : Option Y) * W.prob x y else 0) =
      (1 - α) * W.prob x z := by
    change (∑ y : Y, if y = z then (1 - α) * W.prob x y else 0) = (1 - α) * W.prob x z
    simp
  have hsome : (∑ u : Y, ∑ y : Y,
        if simOut (some u) y = z then seedStepProb α (some u) * W.prob x y else 0) =
      α / (Fintype.card Y : ℝ) := by
    have hinner : ∀ u : Y,
        (∑ y : Y, if simOut (some u) y = z then seedStepProb α (some u) * W.prob x y else 0) =
        if u = z then α / (Fintype.card Y : ℝ) else 0 := by
      intro u
      change (∑ y : Y, if u = z then (α / (Fintype.card Y : ℝ)) * W.prob x y else 0) = _
      split_ifs with huz
      · rw [← Finset.mul_sum, W.row_sum x, mul_one]
      · simp
    simp_rw [hinner]
    simp
  rw [hnone, hsome]
  rfl

/-- Exact finite-sum pushforward marginalization: averaging `pathProb W (seededCode C ω).enc`
    over the shared seed `ω` produces `pathProb (mixUnif W α) C.enc` identically. -/
lemma seeded_pathProb_pushforward {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (W : DMC X Y) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {n M : ℕ} (C : FeedbackCode X Y n M) (m : Fin M) (z : Fin n → Y) :
    (∑ ω : Seed Y n, seedDist α h0 h1 n ω *
        ∑ y : Fin n → Y, if simSeq ω y = z then pathProb W (seededCode C ω).enc m y else 0) =
      pathProb (mixUnif W α h0 h1) C.enc m z := by
  let x : Fin n → X := fun t => C.enc.encode t m (prefixOf z t)
  have hlhs : (∑ ω : Seed Y n, seedDist α h0 h1 n ω *
        ∑ y : Fin n → Y, if simSeq ω y = z then pathProb W (seededCode C ω).enc m y else 0) =
      ∑ ω : Seed Y n, ∑ y : Fin n → Y,
        ∏ t : Fin n, if simOut (ω t) (y t) = z t then seedStepProb α (ω t) * W.prob (x t) (y t) else 0 := by
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hseq : simSeq ω y = z
    · have ht_eq : ∀ t : Fin n, simOut (ω t) (y t) = z t := fun t => congr_fun hseq t
      have hpath : pathProb W (seededCode C ω).enc m y = ∏ t : Fin n, W.prob (x t) (y t) := by
        unfold pathProb seededCode
        apply Finset.prod_congr rfl
        intro t _
        congr 1
        dsimp [x, prefixOf]
        congr 1
        funext r
        exact ht_eq ⟨r.1, lt_trans r.2 t.2⟩
      simp only [hseq, ↓reduceIte, ht_eq, hpath, seedDist]
      rw [← Finset.prod_mul_distrib]
    · simp only [hseq, ↓reduceIte, mul_zero]
      have hex : ∃ t : Fin n, simOut (ω t) (y t) ≠ z t := by
        by_contra hall
        push Not at hall
        exact hseq (funext hall)
      obtain ⟨t₀, ht₀⟩ := hex
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ t₀)
      simp [ht₀]
  rw [hlhs]
  let e : (Fin n → Option Y × Y) ≃ Seed Y n × (Fin n → Y) :=
    { toFun := fun f => (fun t => (f t).1, fun t => (f t).2)
      invFun := fun p t => (p.1 t, p.2 t)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpair : (∑ ω : Seed Y n, ∑ y : Fin n → Y,
        ∏ t : Fin n, if simOut (ω t) (y t) = z t then seedStepProb α (ω t) * W.prob (x t) (y t) else 0) =
      ∑ f : Fin n → Option Y × Y,
        ∏ t : Fin n, if simOut (f t).1 (f t).2 = z t then seedStepProb α (f t).1 * W.prob (x t) (f t).2 else 0 := by
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    rfl
  rw [hpair, ← Fintype.prod_sum (fun (t : Fin n) (p : Option Y × Y) =>
    if simOut p.1 p.2 = z t then seedStepProb α p.1 * W.prob (x t) p.2 else 0)]
  unfold pathProb
  apply Finset.prod_congr rfl
  intro t _
  exact single_step_seed_pushforward W h0 h1 (x t) (z t)

lemma seeded_condErr_avg {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {n M : ℕ} (C : FeedbackCode X Y n M) (m : Fin M) :
    ∑ ω : Seed Y n, seedDist α h0 h1 n ω * condErr W (seededCode C ω) m =
      condErr (mixUnif W α h0 h1) C m := by
  classical
  have hgroup : ∀ ω : Seed Y n,
      condErr W (seededCode C ω) m =
      ∑ z : Fin n → Y, if C.dec z = m then 0 else
        ∑ y : Fin n → Y, if simSeq ω y = z then pathProb W (seededCode C ω).enc m y else 0 := by
    intro ω
    unfold condErr
    have hsplit : ∀ y : Fin n → Y,
        (if (seededCode C ω).dec y = m then 0 else pathProb W (seededCode C ω).enc m y) =
        ∑ z : Fin n → Y, if simSeq ω y = z then
          (if C.dec z = m then 0 else pathProb W (seededCode C ω).enc m y) else 0 := by
      intro y
      rw [Finset.sum_ite_eq Finset.univ (simSeq ω y)]
      simp only [Finset.mem_univ, ↓reduceIte]
      rfl
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs with hdec
    · simp
    · rfl
  simp_rw [hgroup, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold condErr
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with hdec
  · simp
  · exact seeded_pathProb_pushforward W h0 h1 C m z

lemma seeded_avgErr_avg {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {n M : ℕ} (C : FeedbackCode X Y n M) :
    ∑ ω : Seed Y n, seedDist α h0 h1 n ω * avgErr W (seededCode C ω) =
      avgErr (mixUnif W α h0 h1) C := by
  unfold avgErr
  have hdiv : ∀ ω : Seed Y n,
      seedDist α h0 h1 n ω * ((∑ m : Fin M, condErr W (seededCode C ω) m) / (M : ℝ)) =
      (∑ m : Fin M, seedDist α h0 h1 n ω * condErr W (seededCode C ω) m) / (M : ℝ) := by
    intro ω
    rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [hdiv, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  exact seeded_condErr_avg W h0 h1 C m

/-- General uniform-replacement simulation inequality: `P_av^*(W) ≤ P_av^*((1-α)W + α Unif)`. -/
theorem optAvgErr_le_mixUnif {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (n M : ℕ) (hM : 0 < M) :
    optAvgErr W n M ≤ optAvgErr (mixUnif W α h0 h1) n M := by
  obtain ⟨C, hC⟩ := optAvgErr_attained (mixUnif W α h0 h1) n M hM
  rw [← hC, ← seeded_avgErr_avg W h0 h1 C]
  exact avgErr_rand_ge_det W (seedDist α h0 h1 n) (seededCode C)

/-- **Easy direction (finite blocklength)**: `optAvgErr W n M ≤ optAvgErr (W.smooth A) n M`. -/
theorem optAvgErr_le_smooth {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) (n M : ℕ) (hM : 0 < M) :
    optAvgErr W n M ≤ optAvgErr (W.smooth A hA) n M := by
  rw [smooth_eq_mixUnif W A hA]
  exact optAvgErr_le_mixUnif W _ _ n M hM

/-- **Monotonicity in smoothing parameter `A`**: larger `A` means smaller perturbation,
    hence lower optimal average error probability. -/
theorem optAvgErr_smooth_mono {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {A₁ A₂ : ℝ} (h1 : 0 ≤ A₁) (h2 : 0 < A₂) (hle : A₁ ≤ A₂)
    (n M : ℕ) (hM : 0 < M) :
    optAvgErr (W.smooth A₂ h2.le) n M ≤ optAvgErr (W.smooth A₁ h1) n M := by
  obtain ⟨hα0, hα1, hcomp⟩ := W.smooth_compose h1 h2 hle
  set α := (Real.exp (-A₁) - Real.exp (-A₂)) / (1 - Real.exp (-A₂))
  have heq : mixUnif (W.smooth A₂ h2.le) α hα0 hα1 = W.smooth A₁ h1 := by
    cases h : W.smooth A₁ h1 with
    | mk p _ _ =>
      have hprob : (mixUnif (W.smooth A₂ h2.le) α hα0 hα1).prob = p := by
        funext x y
        have hc := hcomp x y
        rw [h] at hc
        exact hc
      cases h2m : mixUnif (W.smooth A₂ h2.le) α hα0 hα1 with
      | mk p' _ _ =>
        rw [h2m] at hprob
        subst hprob
        rfl
  rw [← heq]
  exact optAvgErr_le_mixUnif (W.smooth A₂ h2.le) hα0 hα1 n M hM

lemma expAvReal_smooth_le_of_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) {n M : ℕ} (hM : 0 < M)
    (hpos : 0 < optAvgErr W n M) :
    expAvReal (W.smooth A hA) n M ≤ expAvReal W n M := by
  unfold expAvReal
  have hle := optAvgErr_le_smooth W A hA n M hM
  have hlog := Real.log_le_log hpos hle
  have hn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
  nlinarith

/-- **Easy direction (exponent)**: `expAvReal (W.smooth A) n M ≤ expAvReal W n M`. -/
theorem expAvReal_smooth_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) (A : ℝ) (hA : 0 ≤ A)
    {n M : ℕ} (hM : 2 ≤ M) :
    expAvReal (W.smooth A hA) n M ≤ expAvReal W n M :=
  expAvReal_smooth_le_of_pos W A hA (by omega)
    (optAvgErr_pos_of_pairwiseIntersecting W hpi n M hM)

/-- **Exponent monotonicity in `A`**: `A₁ ≤ A₂ → expAvReal (W.smooth A₁) ≤ expAvReal (W.smooth A₂)`. -/
theorem expAvReal_smooth_mono {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {A₁ A₂ : ℝ} (h1 : 0 ≤ A₁) (h2 : 0 < A₂) (hle : A₁ ≤ A₂)
    {n M : ℕ} (hM : 2 ≤ M) :
    expAvReal (W.smooth A₁ h1) n M ≤ expAvReal (W.smooth A₂ h2.le) n M := by
  unfold expAvReal
  have hpos : 0 < optAvgErr (W.smooth A₂ h2.le) n M :=
    optAvgErr_pos_of_pos (W.smooth A₂ h2.le) (W.smooth_isStrictlyPositive A₂ h2.le) n M hM
  have hle_err := optAvgErr_smooth_mono W h1 h2 hle n M (by omega)
  have hlog := Real.log_le_log hpos hle_err
  have hn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
  nlinarith

/-! ### 3. Descending Sort and DH Eq. (6) Pairwise-Intersecting Padding Lemma -/

/-- Descending sort permutation of a real vector `p : Fin M → ℝ`. -/
noncomputable def descPerm {M : ℕ} (p : Fin M → ℝ) : Equiv.Perm (Fin M) :=
  Fin.revPerm.trans (Tuple.sort p)

lemma descPerm_antitone {M : ℕ} (p : Fin M → ℝ) : Antitone (p ∘ descPerm p) := by
  intro i j hij
  dsimp [descPerm]
  exact Tuple.monotone_sort p (Fin.rev_le_rev.mpr hij)

/-- Unnormalized tail mass `g(p) = ∑_i p_i - max_i p_i` (0 if `M = 0`). -/
noncomputable def tailMass {M : ℕ} (p : Fin M → ℝ) : ℝ :=
  if h : 0 < M then
    (∑ i : Fin M, p i) - Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) p
  else 0

lemma tailMass_nonneg {M : ℕ} {p : Fin M → ℝ} (hp : ∀ i, 0 ≤ p i) : 0 ≤ tailMass p := by
  unfold tailMass
  split_ifs with hM
  · rw [sub_nonneg]
    exact Finset.sup'_le _ _ (fun i _ => Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i))
  · exact le_rfl

lemma mlTail_eq_tailMass {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M) (y : Fin n → Y) :
    mlTail W enc y = tailMass (fun i => pathProb W enc i y) := rfl

lemma tailMass_const_one {M : ℕ} (hM : 0 < M) :
    tailMass (fun _ : Fin M => (1 : ℝ)) = (M : ℝ) - 1 := by
  simp [tailMass, hM]

lemma tailMass_eq_sum_erase_sup {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ)
    {m0 : Fin M} (hm0 : ∀ i, p i ≤ p m0) :
    tailMass p = ∑ i ∈ Finset.univ.erase m0, p i := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩
  have hsup : Finset.univ.sup' hne p = p m0 :=
    le_antisymm (Finset.sup'_le _ _ (fun i _ => hm0 i)) (Finset.le_sup' p (Finset.mem_univ m0))
  simp only [tailMass, hM, ↓reduceDIte, hsup]
  have hsum := Finset.sum_erase_add Finset.univ p (Finset.mem_univ m0)
  linarith

/-- **DH Eq. (6) Pairwise-Intersecting Single-Step Padding Lemma**
    (reusing `RateChecks.Boundary.common_column`).
    For any pairwise-intersecting `W`, nonnegative weights `p : Fin M → ℝ`, and inputs `a : Fin M → X`,
    there exists an output `y : Y` preserving at least a `w_* / (2 |Y|)` fraction of `tailMass p`. -/
theorem pairwise_padding_step {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {M : ℕ}
    (p : Fin M → ℝ) (hp : ∀ i, 0 ≤ p i) (a : Fin M → X) :
    ∃ y : Y, (W.minPos / (2 * (Fintype.card Y : ℝ))) * tailMass p ≤
      tailMass (fun i => p i * W.prob (a i) y) := by
  classical
  by_cases hM2 : 2 ≤ M
  · have hMpos : 0 < M := by omega
    let σ : Equiv.Perm (Fin M) := descPerm p
    have hanti : Antitone (p ∘ σ) := descPerm_antitone p
    let k : ℕ := M / 2
    let hi : Fin k → Fin M := fun r => σ ⟨2 * r.1, by omega⟩
    let lo : Fin k → Fin M := fun r => σ ⟨2 * r.1 + 1, by omega⟩
    have hlo_le_hi : ∀ r : Fin k, p (lo r) ≤ p (hi r) := fun r =>
      hanti (show (⟨2 * r.1, by omega⟩ : Fin M) ≤ ⟨2 * r.1 + 1, by omega⟩ by
        simp [Fin.le_def])
    -- Step 1: `tailMass p ≤ 2 * ∑ r : Fin k, p (lo r)`.
    have htail_le : tailMass p ≤ 2 * ∑ r : Fin k, p (lo r) := by
      have hm0 : ∀ i : Fin M, p i ≤ p (σ ⟨0, hMpos⟩) := by
        intro i
        have h0 : (⟨0, hMpos⟩ : Fin M) ≤ σ.symm i := Nat.zero_le _
        have := hanti h0
        simpa [Function.comp] using this
      rw [tailMass_eq_sum_erase_sup hMpos p hm0]
      have hreidx : ∑ i ∈ Finset.univ.erase (σ ⟨0, hMpos⟩), p i =
          ∑ j ∈ Finset.univ.erase (⟨0, hMpos⟩ : Fin M), p (σ j) := by
        refine Finset.sum_nbij σ.symm ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_erase] at hi ⊢
          refine ⟨fun h => hi.1 (by rw [← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩
        · intro i₁ _ i₂ _ h; exact σ.symm.injective h
        · intro j hj
          refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
          exact fun h => hj (σ.injective h)
        · intro i _; simp
      rw [hreidx]
      -- Split `univ.erase 0` by `r = (j.1 - 1) / 2 : Fin k` (at most 2 elements per `r`).
      have hsum_split : ∑ j ∈ Finset.univ.erase (⟨0, hMpos⟩ : Fin M), p (σ j) ≤
          ∑ r : Fin k, (p (lo r) + p (lo r)) := by
        have hpart : ∑ j ∈ Finset.univ.erase (⟨0, hMpos⟩ : Fin M), p (σ j) =
            ∑ r : Fin k, ∑ j ∈ (Finset.univ.erase (⟨0, hMpos⟩ : Fin M)).filter
              (fun j : Fin M => (j.1 - 1) / 2 = r.1), p (σ j) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin M =>
            if hj : (j.1 - 1) / 2 < k then (⟨(j.1 - 1) / 2, hj⟩ : Fin k) else ⟨0, by omega⟩)]
          · apply Finset.sum_congr rfl
            intro r _
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨hj0, hval⟩
              have hjlt : (j.1 - 1) / 2 < k := by
                have hj1 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
                have hj2 : j.1 < M := j.2
                omega
              simp only [hjlt, ↓reduceDIte] at hval
              exact ⟨hj0, congrArg Fin.val hval⟩
            · rintro ⟨hj0, heq⟩
              have hjlt : (j.1 - 1) / 2 < k := by omega
              simp only [hjlt, ↓reduceDIte]
              exact ⟨hj0, Fin.ext heq⟩
          · intro _ _; exact Finset.mem_univ _
        rw [hpart]
        apply Finset.sum_le_sum
        intro r _
        let S : Finset (Fin M) := (Finset.univ.erase (⟨0, hMpos⟩ : Fin M)).filter
          (fun j : Fin M => (j.1 - 1) / 2 = r.1)
        have hS_card : S.card ≤ 2 := by
          let img : Finset (Fin M) :=
            if h2 : 2 * r.1 + 2 < M then {⟨2 * r.1 + 1, by omega⟩, ⟨2 * r.1 + 2, h2⟩}
            else {⟨2 * r.1 + 1, by omega⟩}
          have hsub : S ⊆ img := by
            intro j hj
            simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
            have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h => hj.1 (Fin.ext h))
            have hcases : j.1 = 2 * r.1 + 1 ∨ j.1 = 2 * r.1 + 2 := by omega
            dsimp [img]
            split_ifs with h2
            · rcases hcases with h | h
              · convert Finset.mem_insert_self (⟨2 * r.1 + 1, by omega⟩ : Fin M) {⟨2 * r.1 + 2, h2⟩} using 1
                exact Fin.ext h
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h))
            · rcases hcases with h | h
              · exact Finset.mem_singleton.mpr (Fin.ext h)
              · omega
          have himg_card : img.card ≤ 2 := by
            dsimp [img]; split_ifs
            · exact Finset.card_le_two
            · simp
          exact (Finset.card_le_card hsub).trans himg_card
        have hS_le : ∀ j ∈ S, p (σ j) ≤ p (lo r) := by
          intro j hj
          simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
          have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h => hj.1 (Fin.ext h))
          have hge : (⟨2 * r.1 + 1, by omega⟩ : Fin M) ≤ j := by
            simp only [Fin.le_def]; omega
          exact hanti hge
        calc ∑ j ∈ S, p (σ j)
            ≤ ∑ _j ∈ S, p (lo r) := Finset.sum_le_sum hS_le
          _ = (S.card : ℝ) * p (lo r) := by simp
          _ ≤ 2 * p (lo r) := by
              have hcardR : (S.card : ℝ) ≤ 2 := by exact_mod_cast hS_card
              exact mul_le_mul_of_nonneg_right hcardR (hp (lo r))
          _ = p (lo r) + p (lo r) := by ring
      have h2sum : ∑ r : Fin k, (p (lo r) + p (lo r)) = 2 * ∑ r : Fin k, p (lo r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      linarith
    -- Step 2: Choose a common positive output `col r : Y` for each pair `(hi r, lo r)`.
    have hcol_ex : ∀ r : Fin k, ∃ y : Y, 0 < W.prob (a (hi r)) y ∧ 0 < W.prob (a (lo r)) y :=
      fun r => hpi (a (hi r)) (a (lo r))
    choose col hcol using hcol_ex
    -- Step 3: For every `y : Y`, pairs assigned to `y` contribute at least `w_* * p(lo r)` to `tailMass`.
    have hbound : ∀ y : Y,
        ∑ r : Fin k, (if col r = y then W.minPos * p (lo r) else 0) ≤
          tailMass (fun i => p i * W.prob (a i) y) := by
      intro y
      let q : Fin M → ℝ := fun i => p i * W.prob (a i) y
      have hq_nn : ∀ i, 0 ≤ q i := fun i => mul_nonneg (hp i) (W.nonneg (a i) y)
      have hne : (Finset.univ : Finset (Fin M)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hMpos⟩⟩
      obtain ⟨mstar, _, hmstar⟩ := Finset.exists_mem_eq_sup' hne q
      have hmstar_ge : ∀ i, q i ≤ q mstar := fun i => by
        rw [← hmstar]; exact Finset.le_sup' q (Finset.mem_univ i)
      rw [tailMass_eq_sum_erase_sup hMpos q hmstar_ge]
      let pick : Fin k → Fin M := fun r => if hi r = mstar then lo r else hi r
      have hpick_ne : ∀ r : Fin k, pick r ≠ mstar := by
        intro r
        dsimp [pick]
        split_ifs with h
        · intro heq
          have hpair_eq : hi r = lo r := h.trans heq.symm
          have hidx := congrArg Fin.val (σ.injective hpair_eq)
          dsimp at hidx; omega
        · exact h
      have hpick_inj : Function.Injective pick := by
        intro r₁ r₂ heq
        have hidx : (σ.symm (pick r₁)).1 / 2 = (σ.symm (pick r₂)).1 / 2 :=
          congrArg (fun x => (σ.symm x).1 / 2) heq
        have hdiv : ∀ r : Fin k, (σ.symm (pick r)).1 / 2 = r.1 := by
          intro r
          dsimp [pick]
          split_ifs
          · simp only [lo, Equiv.symm_apply_apply]; omega
          · simp only [hi, Equiv.symm_apply_apply]; omega
        rw [hdiv r₁, hdiv r₂] at hidx
        exact Fin.ext hidx
      let Fy : Finset (Fin k) := Finset.univ.filter (fun r => col r = y)
      rw [← Finset.sum_filter]
      calc ∑ r ∈ Fy, W.minPos * p (lo r)
          ≤ ∑ r ∈ Fy, q (pick r) := by
            apply Finset.sum_le_sum
            intro r hr
            have hcy : col r = y := (Finset.mem_filter.mp hr).2
            have hwy : W.minPos ≤ W.prob (a (pick r)) y := by
              dsimp [pick]
              split_ifs
              · exact W.minPos_le (hcy ▸ (hcol r).2)
              · exact W.minPos_le (hcy ▸ (hcol r).1)
            have hpy : p (lo r) ≤ p (pick r) := by
              dsimp [pick]
              split_ifs
              · exact le_rfl
              · exact hlo_le_hi r
            dsimp [q]
            have h1 := mul_le_mul hpy hwy W.minPos_pos.le (hp (pick r))
            linarith
        _ = ∑ i ∈ Fy.image pick, q i := by
            rw [Finset.sum_image (fun r₁ _ r₂ _ h => hpick_inj h)]
        _ ≤ ∑ i ∈ Finset.univ.erase mstar, q i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
              exact Finset.mem_erase.mpr ⟨hpick_ne r, Finset.mem_univ _⟩
            · intro i _ _; exact hq_nn i
    -- Step 4: Invoke `RateChecks.Boundary.common_column` on `Type 0` via `Fintype.equivFin Y`.
    let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
    have hcard_pos : 0 < Fintype.card Y := Fintype.card_pos
    have : Nonempty (Fin (Fintype.card Y)) := ⟨⟨0, hcard_pos⟩⟩
    obtain ⟨o, ho⟩ := RateChecks.Boundary.common_column
      (ι := Fin k) (ο := Fin (Fintype.card Y))
      (w := W.minPos) (T := tailMass p)
      (p := fun r => p (lo r))
      (B := fun o => tailMass (fun i => p i * W.prob (a i) (eY.symm o)))
      (col := fun r => eY (col r))
      W.minPos_pos.le htail_le
      (fun o => by
        have hb := hbound (eY.symm o)
        convert hb using 1
        apply Finset.sum_congr rfl
        intro r _
        have hiff : eY (col r) = o ↔ col r = eY.symm o := (Equiv.eq_symm_apply eY).symm
        simp [hiff])
    refine ⟨eY.symm o, ?_⟩
    rw [Fintype.card_fin] at ho
    have hEq : (W.minPos / (2 * (Fintype.card Y : ℝ))) * tailMass p =
        W.minPos * tailMass p / (2 * (Fintype.card Y : ℝ)) := by ring
    linarith
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine ⟨y₀, ?_⟩
    have hzero : tailMass p = 0 := by
      unfold tailMass
      split_ifs with hMpos
      · have hM1 : M = 1 := by omega
        subst hM1
        have hne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ _⟩
        simp
      · rfl
    rw [hzero, mul_zero]
    exact tailMass_nonneg (fun i => mul_nonneg (hp i) (W.nonneg (a i) y₀))

/-- Deterministic multi-step padding extension from any prefix `y₀ : Fin t → Y` (`t ≤ n`),
    recursively applying `pairwise_padding_step`. -/
lemma exists_padded_path {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {n M : ℕ}
    (enc : FeedbackEncoder X Y n M) :
    ∀ (t : ℕ) (ht : t ≤ n) (y₀ : Fin t → Y),
      ∃ y : Fin n → Y,
        (∀ r : Fin t, y ⟨r.1, lt_of_lt_of_le r.2 ht⟩ = y₀ r) ∧
        (W.minPos / (2 * (Fintype.card Y : ℝ))) ^ (n - t) *
            tailMass (fun i => prefixProb W enc i t ht y₀) ≤
          mlTail W enc y := by
  intro t ht y₀
  -- Induct on remaining steps `rem = n - t`.
  suffices h : ∀ (rem t : ℕ) (ht : t + rem = n) (y₀ : Fin t → Y),
      ∃ y : Fin n → Y,
        (∀ r : Fin t, y ⟨r.1, by omega⟩ = y₀ r) ∧
        (W.minPos / (2 * (Fintype.card Y : ℝ))) ^ rem *
            tailMass (fun i => prefixProb W enc i t (by omega) y₀) ≤
          mlTail W enc y by
    simpa [Nat.add_sub_cancel' ht] using h (n - t) t (by omega) y₀
  intro rem
  induction rem with
  | zero =>
    intro t ht y₀
    have htn : t = n := by omega
    subst htn
    refine ⟨y₀, fun r => rfl, ?_⟩
    simp [mlTail_eq_tailMass, prefixProb_n_eq_pathProb]
  | succ rem ih =>
    intro t ht y₀
    have ht_lt : t < n := by omega
    let p : Fin M → ℝ := fun i => prefixProb W enc i t (by omega) y₀
    let a : Fin M → X := fun i => enc.encode ⟨t, ht_lt⟩ i y₀
    obtain ⟨y_new, hy_new⟩ := pairwise_padding_step W hpi p
      (fun i => prefixProb_nonneg W enc i t (by omega) y₀) a
    let y₁ : Fin (t + 1) → Y := snocSeq y₀ y_new
    obtain ⟨y, hy_pref, hy_tail⟩ := ih (t + 1) (by omega) y₁
    have hstep_eq : (fun i : Fin M => prefixProb W enc i (t + 1) (by omega) y₁) =
        (fun i : Fin M => p i * W.prob (a i) y_new) := by
      funext i
      unfold prefixProb
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl
        intro s _
        have h1 : y₁ s.castSucc = y₀ s := snocSeq_castSucc y₀ y_new s
        have h2 : (fun u : Fin s.castSucc.1 => y₁ ⟨u.1, lt_trans u.2 s.castSucc.2⟩) =
            (fun u : Fin s.1 => y₀ ⟨u.1, lt_trans u.2 s.2⟩) := by
          funext u; exact snocSeq_castSucc y₀ y_new ⟨u.1, lt_trans u.2 s.2⟩
        rw [h1, h2]; rfl
      · have h3 : (fun u : Fin (Fin.last t).1 => y₁ ⟨u.1, lt_trans u.2 (Fin.last t).2⟩) = y₀ := by
          funext u; exact snocSeq_castSucc y₀ y_new u
        rw [h3]
        dsimp [y₁]
        rw [snocSeq_last]
    rw [hstep_eq] at hy_tail
    refine ⟨y, fun r => ?_, ?_⟩
    · have h1 := hy_pref r.castSucc
      simpa [y₁, snocSeq_castSucc] using h1
    · have hc_nn : 0 ≤ W.minPos / (2 * (Fintype.card Y : ℝ)) := by
        have := W.minPos_pos; positivity
      have hmul := mul_le_mul_of_nonneg_left hy_new (pow_nonneg hc_nn rem)
      rw [pow_succ, mul_assoc]
      exact hmul.trans hy_tail

/-- Deterministic padding function extending any prefix `y₀ : Fin t → Y` (`t ≤ n`) to a full
    blocklength-`n` output sequence preserving DH Eq. (6). -/
noncomputable def padPathFrom {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {n M : ℕ}
    (enc : FeedbackEncoder X Y n M) (t : ℕ) (ht : t ≤ n) (y₀ : Fin t → Y) : Fin n → Y :=
  Classical.choose (exists_padded_path W hpi enc t ht y₀)

lemma padPathFrom_prefix {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {n M : ℕ}
    (enc : FeedbackEncoder X Y n M) (t : ℕ) (ht : t ≤ n) (y₀ : Fin t → Y) (r : Fin t) :
    padPathFrom W hpi enc t ht y₀ ⟨r.1, lt_of_lt_of_le r.2 ht⟩ = y₀ r :=
  (Classical.choose_spec (exists_padded_path W hpi enc t ht y₀)).1 r

lemma padPathFrom_mlTail_ge {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {n M : ℕ}
    (enc : FeedbackEncoder X Y n M) (t : ℕ) (ht : t ≤ n) (y₀ : Fin t → Y) :
    (W.minPos / (2 * (Fintype.card Y : ℝ))) ^ (n - t) *
        tailMass (fun i => prefixProb W enc i t ht y₀) ≤
      mlTail W enc (padPathFrom W hpi enc t ht y₀) :=
  (Classical.choose_spec (exists_padded_path W hpi enc t ht y₀)).2

/-- **Pairwise-intersecting average-error lower bound (DH Eq. (6) from root)**:
    `((M - 1) / M) * (w_* / (2 * |Y|))^n ≤ optAvgErr W n M`. -/
theorem optAvgErr_ge_pairwise_padding {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) (n M : ℕ) (hM : 2 ≤ M) :
    (((M : ℝ) - 1) / (M : ℝ)) * (W.minPos / (2 * (Fintype.card Y : ℝ))) ^ n ≤ optAvgErr W n M := by
  have hMpos : 0 < M := by omega
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  obtain ⟨C, hC⟩ := optAvgErr_attained W n M hMpos
  rw [← hC]
  refine le_trans ?_ (ml_decoding_le W C)
  let y_pad := padPathFrom W hpi C.enc 0 (Nat.zero_le n) Fin.elim0
  have hpad := padPathFrom_mlTail_ge W hpi C.enc 0 (Nat.zero_le n) Fin.elim0
  have hpref0 : (fun i : Fin M => prefixProb W C.enc i 0 (Nat.zero_le n) Fin.elim0) = fun _ => 1 := by
    funext i; simp [prefixProb]
  rw [hpref0, Nat.sub_zero, tailMass_const_one hMpos] at hpad
  have hsum : mlTail W C.enc y_pad ≤ ∑ y : Fin n → Y, mlTail W C.enc y :=
    Finset.single_le_sum (fun y _ => mlTail_nonneg W C.enc y) (Finset.mem_univ y_pad)
  have hge : ((M : ℝ) - 1) * (W.minPos / (2 * (Fintype.card Y : ℝ))) ^ n ≤
      ∑ y : Fin n → Y, mlTail W C.enc y := by linarith
  have hdiv := div_le_div_of_nonneg_right hge hMR.le
  linarith [show (((M : ℝ) - 1) / (M : ℝ)) * (W.minPos / (2 * (Fintype.card Y : ℝ))) ^ n =
    ((M : ℝ) - 1) * (W.minPos / (2 * (Fintype.card Y : ℝ))) ^ n / (M : ℝ) by ring]

/-- **Uniform upper bound on `expAvReal`** for pairwise-intersecting channels (DD §4):
    `expAvReal W n M ≤ W.L + ln(2 |Y|) + ln 2 / n` for `M ≥ 2, n ≥ 1`. -/
theorem expAvReal_le_of_pairwiseIntersecting {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {n M : ℕ} (hn : 0 < n) (hM : 2 ≤ M) :
    expAvReal W n M ≤ W.L + Real.log (2 * (Fintype.card Y : ℝ)) + Real.log 2 / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMR : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hmpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcpos : 0 < W.minPos / (2 * (Fintype.card Y : ℝ)) :=
    div_pos W.minPos_pos (by positivity)
  have hhalf : (1 : ℝ) / 2 ≤ ((M : ℝ) - 1) / (M : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hMpos]; linarith
  have hpad := optAvgErr_ge_pairwise_padding W hpi n M hM
  have hlb : (1 / 2 : ℝ) * (W.minPos / (2 * (Fintype.card Y : ℝ))) ^ n ≤ optAvgErr W n M :=
    le_trans (mul_le_mul_of_nonneg_right hhalf (pow_nonneg hcpos.le n)) hpad
  have hlb_pos : 0 < (1 / 2 : ℝ) * (W.minPos / (2 * (Fintype.card Y : ℝ))) ^ n := by positivity
  have hlog := Real.log_le_log hlb_pos hlb
  rw [Real.log_mul (by norm_num) (pow_pos hcpos n).ne', Real.log_pow,
    one_div, Real.log_inv, Real.log_div W.minPos_pos.ne' (by positivity)] at hlog
  unfold expAvReal DMC.L
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (1 : ℝ) / (n : ℝ) by positivity)
  have halg : -(1 / (n : ℝ)) * (-Real.log 2 + (n : ℝ) * (Real.log W.minPos - Real.log (2 * (Fintype.card Y : ℝ)))) =
      -Real.log W.minPos + Real.log (2 * (Fintype.card Y : ℝ)) + Real.log 2 / (n : ℝ) := by
    field_simp [hnR.ne']
    ring
  linarith

/-- Uniform upper bound for all smoothed channels `W.smooth A`: bounded above by
    `W.L + ln(2 |Y|) + ln 2 / n` independently of `A ≥ 0`. -/
theorem expAvReal_smooth_le_uniform {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) (A : ℝ) (hA : 0 ≤ A)
    {n M : ℕ} (hn : 0 < n) (hM : 2 ≤ M) :
    expAvReal (W.smooth A hA) n M ≤ W.L + Real.log (2 * (Fintype.card Y : ℝ)) + Real.log 2 / (n : ℝ) :=
  (expAvReal_smooth_le W hpi A hA hM).trans (expAvReal_le_of_pairwiseIntersecting W hpi hn hM)

/-! ### 4. Expurgation Exponent Corollary (DD §4) -/

/-- Exponent form of Markov expurgation:
    `expAvReal W n (2 * M) - ln 2 / n ≤ expMaxReal W n M`. -/
theorem expMaxReal_ge_expAvReal_double {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (hpos : 0 < optMaxErr W n M) :
    expAvReal W n (2 * M) - Real.log 2 / (n : ℝ) ≤ expMaxReal W n M := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp := optMaxErr_le_two_optAvgErr_double W n M hM
  have h2pos : 0 < optAvgErr W n (2 * M) := by linarith
  have hlog := Real.log_le_log hpos hexp
  rw [Real.log_mul (by norm_num) h2pos.ne'] at hlog
  unfold expAvReal expMaxReal
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (1 : ℝ) / (n : ℝ) by positivity)
  have halg : -(1 / (n : ℝ)) * (Real.log 2 + Real.log (optAvgErr W n (2 * M))) =
      -(1 / (n : ℝ)) * Real.log (optAvgErr W n (2 * M)) - Real.log 2 / (n : ℝ) := by
    field_simp [hnR.ne']
    ring
  linarith

end FeedbackDMC.TrackB
