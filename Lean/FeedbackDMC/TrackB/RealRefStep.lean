module

public import FeedbackDMC.TrackB.PricePotential
public import RateChecks.HiddenRow

/-!
# Hidden-Row Sampling, Clipped-Row Conditioning, and Finite Entropy Chain Rule (DF §§1–5)

Formalizes Lemma DF of G19 on finite probability spaces (zero measure theory):
- Input pruning `pruneDist` (`π ↦ π̃`), uniform mixing `mixUnifDist`, common columns `commonCols`,
  and exact one-step real reference updates `B_q`, `B_avg`, `B_dir` (DF §1)
- Binary entropy bound, conditional output distribution `condDist`, entropy concavity,
  and nonpositive-score conditioning bounds (DF §4)
- Perturbation, common-column Lipschitz (RT-4), smoothing, variance (`TrackA.ell_var_bound`),
  clipped row `W_hat`, and hidden-row conditional entropy inequality instantiating
  `RateChecks.Boundary.hidden_row` and `RateChecks.Boundary.selection_cost` on `{a // 0 < π̃ a}`
- All 5 DF Eq. (1) single-step drift/entropy inequalities for both ordinary (`δ = t^{12}`)
  and averaged (`δ = t^2`, RT-3) segments
- Concrete finite `CondKey X Y n j` data-processing inequality and real-output entropy
  chain rule (`entropy_pushforward_ge_joint_condKey`, DF §3 line 50).
-/

@[expose] public section

namespace FeedbackDMC.TrackB

open Finset BigOperators

/-! ### 1. Input Pruning `pruneDist`, Uniform Mixing, Common Columns, and Real References (DF §1) -/

/-- Kept mass `∑_{π(a) ≥ ξ} π(a)` after pruning inputs below threshold `ξ`. -/
noncomputable def keptMass {X : Type*} [Fintype X] (π : Simplex X) (ξ : ℝ) : ℝ := by
  classical
  exact ∑ a : X, if ξ ≤ π a then π a else 0

lemma one_sub_card_mul_le_keptMass {X : Type*} [Fintype X] (π : Simplex X) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    1 - (Fintype.card X : ℝ) * ξ ≤ keptMass π ξ := by
  classical
  have hpruned : (∑ a : X, if ξ ≤ π a then (0 : ℝ) else π a) ≤ (Fintype.card X : ℝ) * ξ := by
    calc ∑ a : X, (if ξ ≤ π a then (0 : ℝ) else π a)
        ≤ ∑ _a : X, ξ := by
          apply Finset.sum_le_sum; intro a _
          split_ifs with h
          · exact hξ
          · linarith
      _ = (Fintype.card X : ℝ) * ξ := by simp
  have hsplit : keptMass π ξ + (∑ a : X, if ξ ≤ π a then (0 : ℝ) else π a) = 1 := by
    unfold keptMass
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ a : X, (if ξ ≤ π a then π a else 0) + (if ξ ≤ π a then 0 else π a) = π a := by
      intro a; split_ifs <;> ring
    simp_rw [hterm, π.sum_eq_one]
  linarith

lemma keptMass_le_one {X : Type*} [Fintype X] (π : Simplex X) (ξ : ℝ) :
    keptMass π ξ ≤ 1 := by
  classical
  unfold keptMass
  calc ∑ a : X, (if ξ ≤ π a then π a else 0)
      ≤ ∑ a : X, π a := Finset.sum_le_sum (fun a _ => by split_ifs <;> [exact le_rfl; exact π.nonneg a])
    _ = 1 := π.sum_eq_one

/-- Pruned and renormalized input distribution `π̃` dropping all `a` with `π(a) < ξ` (DF §1). -/
noncomputable def pruneDist {X : Type*} [Fintype X] (π : Simplex X) {ξ : ℝ}
    (hξ : 0 < ξ) (hdξ : (Fintype.card X : ℝ) * ξ < 1) : Simplex X where
  val a := by
    classical
    exact if ξ ≤ π a then π a / keptMass π ξ else 0
  nonneg a := by
    classical
    have hk : 0 < keptMass π ξ := lt_of_lt_of_le (sub_pos.mpr hdξ) (one_sub_card_mul_le_keptMass π hξ.le)
    split_ifs
    · exact div_nonneg (π.nonneg a) hk.le
    · exact le_rfl
  sum_eq_one := by
    classical
    have hk : 0 < keptMass π ξ := lt_of_lt_of_le (sub_pos.mpr hdξ) (one_sub_card_mul_le_keptMass π hξ.le)
    have hterm : ∀ a : X, (if ξ ≤ π a then π a / keptMass π ξ else 0) =
        (if ξ ≤ π a then π a else 0) / keptMass π ξ := by
      intro a; split_ifs <;> simp
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hk.ne'

lemma pruneDist_pos_iff {X : Type*} [Fintype X] (π : Simplex X) {ξ : ℝ}
    (hξ : 0 < ξ) (hdξ : (Fintype.card X : ℝ) * ξ < 1) (a : X) :
    0 < pruneDist π hξ hdξ a ↔ ξ ≤ π a := by
  classical
  have hk : 0 < keptMass π ξ := lt_of_lt_of_le (sub_pos.mpr hdξ) (one_sub_card_mul_le_keptMass π hξ.le)
  dsimp [pruneDist]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => div_pos (lt_of_lt_of_le hξ h) hk⟩
  · exact ⟨fun hp => absurd hp (lt_irrefl 0), fun h' => absurd h' h⟩

lemma pruneDist_ge_self {X : Type*} [Fintype X] (π : Simplex X) {ξ : ℝ}
    (hξ : 0 < ξ) (hdξ : (Fintype.card X : ℝ) * ξ < 1) {a : X} (ha : ξ ≤ π a) :
    π a ≤ pruneDist π hξ hdξ a := by
  classical
  have hk : 0 < keptMass π ξ := lt_of_lt_of_le (sub_pos.mpr hdξ) (one_sub_card_mul_le_keptMass π hξ.le)
  dsimp [pruneDist]
  simp only [ha, ↓reduceIte]
  rw [le_div_iff₀ hk]
  exact mul_le_of_le_one_right (π.nonneg a) (keptMass_le_one π ξ)

lemma pruneDist_le_div {X : Type*} [Fintype X] (π : Simplex X) {ξ : ℝ}
    (hξ : 0 < ξ) (hdξ : (Fintype.card X : ℝ) * ξ < 1) (a : X) :
    pruneDist π hξ hdξ a ≤ π a / keptMass π ξ := by
  classical
  have hk : 0 < keptMass π ξ := lt_of_lt_of_le (sub_pos.mpr hdξ) (one_sub_card_mul_le_keptMass π hξ.le)
  dsimp [pruneDist]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (π.nonneg a) hk.le

lemma l1_pruneDist_sub {X : Type*} [Fintype X] (π : Simplex X) {ξ : ℝ}
    (hξ : 0 < ξ) (hdξ : (Fintype.card X : ℝ) * ξ < 1) :
    ∑ a : X, |pruneDist π hξ hdξ a - π a| ≤ 2 * (Fintype.card X : ℝ) * ξ := by
  classical
  have hkept_ge := one_sub_card_mul_le_keptMass π hξ.le
  have hk_pos : 0 < keptMass π ξ := lt_of_lt_of_le (sub_pos.mpr hdξ) hkept_ge
  have hterm : ∀ a : X, |pruneDist π hξ hdξ a - π a| =
      if ξ ≤ π a then pruneDist π hξ hdξ a - π a else π a := by
    intro a
    split_ifs with h
    · exact abs_of_nonneg (sub_nonneg.mpr (pruneDist_ge_self π hξ hdξ h))
    · have h0 : pruneDist π hξ hdξ a = 0 := by dsimp [pruneDist]; simp only [h, ↓reduceIte]
      rw [h0, zero_sub, abs_neg, abs_of_nonneg (π.nonneg a)]
  simp_rw [hterm]
  have hsplit : ∑ a : X, (if ξ ≤ π a then pruneDist π hξ hdξ a - π a else π a) =
      (∑ a : X, if ξ ≤ π a then pruneDist π hξ hdξ a else 0) -
      (∑ a : X, if ξ ≤ π a then π a else 0) +
      (∑ a : X, if ξ ≤ π a then 0 else π a) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
  rw [hsplit]
  have hsum1 : (∑ a : X, if ξ ≤ π a then pruneDist π hξ hdξ a else 0) = 1 := by
    rw [← (pruneDist π hξ hdξ).sum_eq_one]
    apply Finset.sum_congr rfl; intro a _
    dsimp [pruneDist]; split_ifs <;> rfl
  have hsum2 : (∑ a : X, if ξ ≤ π a then π a else 0) = keptMass π ξ := rfl
  have hsum3 : (∑ a : X, if ξ ≤ π a then (0 : ℝ) else π a) = 1 - keptMass π ξ := by
    have hadd : keptMass π ξ + (∑ a : X, if ξ ≤ π a then (0 : ℝ) else π a) = 1 := by
      unfold keptMass
      rw [← Finset.sum_add_distrib]
      have ht : ∀ a : X, (if ξ ≤ π a then π a else 0) + (if ξ ≤ π a then 0 else π a) = π a := by
        intro a; split_ifs <;> ring
      simp_rw [ht, π.sum_eq_one]
    linarith
  rw [hsum1, hsum2, hsum3]
  linarith

/-- Uniformly mixed input distribution `(1 - t) π + t Unif` used in averaged segments (DF §2). -/
noncomputable def mixUnifDist {X : Type*} [Fintype X] [Nonempty X]
    (π : Simplex X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Simplex X where
  val a := (1 - t) * π a + t / (Fintype.card X : ℝ)
  nonneg a := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hpa : 0 ≤ π a := π.nonneg a
    positivity
  sum_eq_one := by
    have hd : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, π.sum_eq_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [hd]; ring

lemma l1_mixUnifDist_sub {X : Type*} [Fintype X] [Nonempty X]
    (π : Simplex X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ a : X, |mixUnifDist π ht0 ht1 a - π a| ≤ 2 * t := by
  have hd : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ∑ a : X, |mixUnifDist π ht0 ht1 a - π a|
      = ∑ a : X, |t / (Fintype.card X : ℝ) - t * π a| := by
        apply Finset.sum_congr rfl; intro a _; dsimp [mixUnifDist]; congr 1; ring
    _ ≤ ∑ a : X, (t / (Fintype.card X : ℝ) + t * π a) := by
        apply Finset.sum_le_sum; intro a _
        calc |t / (Fintype.card X : ℝ) - t * π a|
            ≤ |t / (Fintype.card X : ℝ)| + |t * π a| := abs_sub _ _
          _ = t / (Fintype.card X : ℝ) + t * π a := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg ht0 (π.nonneg a))]
    _ = 2 * t := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, π.sum_eq_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        field_simp [hd]; ring

/-- Common positive columns `𝒞 = ⋂_a S_a` (DF §3). -/
noncomputable def commonCols {X Y : Type*} [Fintype X] [Fintype Y] (W : DMC X Y) : Finset Y := by
  classical
  exact Finset.univ.filter (fun y => ∀ a : X, 0 < W.prob a y)

lemma mem_commonCols_iff {X Y : Type*} [Fintype X] [Fintype Y] (W : DMC X Y) (y : Y) :
    y ∈ commonCols W ↔ ∀ a : X, 0 < W.prob a y := by
  classical
  simp [commonCols]

/-- DF §1 rank-reference potential `B_q = (q / n) * ln((1 / |S|) ∑_{i ∈ S} mult_i^{1/q})`. -/
noncomputable def B_q (n : ℕ) (q : ℝ) {M : ℕ} (S : Finset (Fin M)) (mult : Fin M → ℝ) : ℝ :=
  (q / (n : ℝ)) * Real.log ((∑ i ∈ S, (mult i) ^ (1 / q)) / (S.card : ℝ))

/-- DF §1 tilted empirical input distribution induced by `mult_i^{1/q}` on `S`. -/
noncomputable def rankInputDist {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ}
    (q : ℝ) (S : Finset (Fin M)) (mult : Fin M → ℝ) (a_real : Fin M → X)
    (hmult : ∀ i ∈ S, 0 ≤ mult i) (hpos : 0 < ∑ i ∈ S, (mult i) ^ (1 / q)) : Simplex X where
  val a := (∑ i ∈ S, if a_real i = a then (mult i) ^ (1 / q) else 0) /
    (∑ i ∈ S, (mult i) ^ (1 / q))
  nonneg a := div_nonneg
    (Finset.sum_nonneg (fun i hi => by
      split_ifs
      · exact Real.rpow_nonneg (hmult i hi) _
      · exact le_rfl))
    hpos.le
  sum_eq_one := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ i ∈ S, (∑ a : X, if a_real i = a then (mult i) ^ (1 / q) else 0) =
        (mult i) ^ (1 / q) := by
      intro i _; simp
    rw [Finset.sum_congr rfl hinner, div_self hpos.ne']

/-- **DF §1 line 11**: Exact one-step update identity for `B_q`:
    multiplying `mult i` by `W(y | a_real i)` increments `B_q` by `ell W π q y / n`. -/
theorem B_q_step {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} {q : ℝ} (_hq : 0 < q)
    (S : Finset (Fin M)) (hS : S.Nonempty)
    (mult : Fin M → ℝ) (a_real : Fin M → X) (y : Y)
    (hmult : ∀ i ∈ S, 0 ≤ mult i)
    (hZ : 0 < ∑ i ∈ S, (mult i) ^ (1 / q))
    (hcol : 0 < ∑ a : X, rankInputDist q S mult a_real hmult hZ a * (W.prob a y) ^ (1 / q)) :
    B_q n q S (fun i => mult i * W.prob (a_real i) y) =
      B_q n q S mult + TrackA.ell W (rankInputDist q S mult a_real hmult hZ) q y / (n : ℝ) := by
  let Z := ∑ i ∈ S, (mult i) ^ (1 / q)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hfac : ∑ i ∈ S, (mult i * W.prob (a_real i) y) ^ (1 / q) =
      Z * ∑ a : X, rankInputDist q S mult a_real hmult hZ a * (W.prob a y) ^ (1 / q) := by
    have hsplit : ∀ i ∈ S, (mult i * W.prob (a_real i) y) ^ (1 / q) =
        ∑ a : X, (if a_real i = a then (mult i) ^ (1 / q) else 0) * (W.prob a y) ^ (1 / q) := by
      intro i hi
      rw [Real.mul_rpow (hmult i hi) (W.nonneg (a_real i) y)]
      have hterm : ∀ a : X, (if a_real i = a then (mult i) ^ (1 / q) else 0) * (W.prob a y) ^ (1 / q) =
          if a_real i = a then (mult i) ^ (1 / q) * (W.prob (a_real i) y) ^ (1 / q) else 0 := by
        intro a; split_ifs with h
        · rw [h]
        · simp
      simp_rw [hterm]
      simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    dsimp [rankInputDist, Z]
    rw [← Finset.sum_mul]
    field_simp [hZ.ne']
  unfold B_q TrackA.ell
  rw [hfac, mul_div_right_comm, Real.log_mul (div_pos hZ hSpos).ne' hcol.ne']
  ring

/-- DF §1 average-reference potential `B_avg = (1 / |S|) ∑_{i ∈ S} ln(mult_i) / n`. -/
noncomputable def B_avg (n : ℕ) {M : ℕ} (S : Finset (Fin M)) (mult : Fin M → ℝ) : ℝ :=
  (∑ i ∈ S, Real.log (mult i) / (n : ℝ)) / (S.card : ℝ)

/-- DF §1 uniform empirical input distribution on `S`. -/
noncomputable def avgInputDist {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ}
    (S : Finset (Fin M)) (hS : S.Nonempty) (a_real : Fin M → X) : Simplex X where
  val a := ((S.filter (fun i => a_real i = a)).card : ℝ) / (S.card : ℝ)
  nonneg a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  sum_eq_one := by
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    rw [← Finset.sum_div]
    have hcard : (∑ a : X, ((S.filter (fun i => a_real i = a)).card : ℝ)) = (S.card : ℝ) := by
      have hnat : ∑ a : X, (S.filter (fun i => a_real i = a)).card = S.card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := a_real) (s := S) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
        exact h.symm
      exact_mod_cast hnat
    rw [hcard, div_self hSpos.ne']

/-- Exact one-step update identity for `B_avg`. -/
theorem B_avg_step {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (S : Finset (Fin M)) (hS : S.Nonempty)
    (mult : Fin M → ℝ) (a_real : Fin M → X) (y : Y)
    (hmult : ∀ i ∈ S, 0 < mult i) (hwy : ∀ i ∈ S, 0 < W.prob (a_real i) y) :
    B_avg n S (fun i => mult i * W.prob (a_real i) y) =
      B_avg n S mult + TrackA.ell_inf W (avgInputDist S hS a_real) y / (n : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  unfold B_avg
  have hsplit : ∑ i ∈ S, Real.log (mult i * W.prob (a_real i) y) / (n : ℝ) =
      (∑ i ∈ S, Real.log (mult i) / (n : ℝ)) +
      (∑ i ∈ S, Real.log (W.prob (a_real i) y)) / (n : ℝ) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.log_mul (hmult i hi).ne' (hwy i hi).ne', add_div]
  rw [hsplit, add_div]
  congr 1
  unfold TrackA.ell_inf avgInputDist
  have hgroup : ∑ i ∈ S, Real.log (W.prob (a_real i) y) =
      ∑ a : X, ((S.filter (fun i => a_real i = a)).card : ℝ) * Real.log (W.prob a y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := a_real) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro a _
    have hcongr : ∑ i ∈ S.filter (fun i => a_real i = a), Real.log (W.prob (a_real i) y) =
        ∑ _i ∈ S.filter (fun i => a_real i = a), Real.log (W.prob a y) := by
      apply Finset.sum_congr rfl
      intro i hi; rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hgroup]
  have hdiv : (∑ a : X, ((S.filter (fun i => a_real i = a)).card : ℝ) * Real.log (W.prob a y)) /
      (n : ℝ) / (S.card : ℝ) =
      (∑ a : X, (((S.filter (fun i => a_real i = a)).card : ℝ) / (S.card : ℝ)) *
        Real.log (W.prob a y)) / (n : ℝ) := by
    rw [div_right_comm, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro a _; ring
  exact hdiv

/-- DF §1 direct-reference potential `B_dir = ln(mult msg) / n`. -/
noncomputable def B_dir (n : ℕ) {M : ℕ} (mult : Fin M → ℝ) (msg : Fin M) : ℝ :=
  Real.log (mult msg) / (n : ℝ)

theorem B_dir_step {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (mult : Fin M → ℝ) (a_real : Fin M → X) (msg : Fin M) (y : Y)
    (hm : 0 < mult msg) (hw : 0 < W.prob (a_real msg) y) :
    B_dir n (fun i => mult i * W.prob (a_real i) y) msg =
      B_dir n mult msg + Real.log (W.prob (a_real msg) y) / (n : ℝ) := by
  unfold B_dir
  rw [Real.log_mul hm.ne' hw.ne', add_div]

/-- **DF §1 line 21**: Lower bound `-J ≤ ell W π q y ≤ 0` on any column allowed by a retained row. -/
lemma ell_bounds_of_retained {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {ξ q P : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hq1 : 1 ≤ q) (hqP : q ≤ P) {y : Y} (hallow : ∃ a : X, ξ ≤ π a ∧ 0 < W.prob a y) :
    -(W.L + P * Real.log (1 / ξ)) ≤ TrackA.ell W π q y ∧ TrackA.ell W π q y ≤ 0 := by
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hqinv : 0 < 1 / q := one_div_pos.mpr hqp
  obtain ⟨a₀, ha₀_pi, ha₀_w⟩ := hallow
  have hlo : ξ * W.minPos ^ (1 / q) ≤ ∑ a : X, π a * (W.prob a y) ^ (1 / q) := by
    calc ξ * W.minPos ^ (1 / q)
        ≤ π a₀ * (W.prob a₀ y) ^ (1 / q) :=
          mul_le_mul ha₀_pi (Real.rpow_le_rpow W.minPos_pos.le (W.minPos_le ha₀_w) hqinv.le)
            (Real.rpow_pos_of_pos W.minPos_pos _).le (π.nonneg a₀)
      _ ≤ ∑ a : X, π a * (W.prob a y) ^ (1 / q) :=
          Finset.single_le_sum (fun a _ => mul_nonneg (π.nonneg a) (Real.rpow_nonneg (W.nonneg a y) _))
            (Finset.mem_univ a₀)
  have hZpos : 0 < ∑ a : X, π a * (W.prob a y) ^ (1 / q) :=
    lt_of_lt_of_le (mul_pos hξ0 (Real.rpow_pos_of_pos W.minPos_pos _)) hlo
  have hhi : ∑ a : X, π a * (W.prob a y) ^ (1 / q) ≤ 1 := by
    calc ∑ a : X, π a * (W.prob a y) ^ (1 / q)
        ≤ ∑ a : X, π a * (1 : ℝ) := Finset.sum_le_sum (fun a _ =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_one (W.nonneg a y) (W.prob_le_one a y) hqinv.le) (π.nonneg a))
      _ = 1 := by simp [π.sum_eq_one]
  constructor
  · have hlog := Real.log_le_log (mul_pos hξ0 (Real.rpow_pos_of_pos W.minPos_pos _)) hlo
    rw [Real.log_mul hξ0.ne' (Real.rpow_pos_of_pos W.minPos_pos _).ne',
      Real.rpow_def_of_pos W.minPos_pos, Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hqp.le
    unfold TrackA.ell
    have hcancel : q * (Real.log ξ + Real.log W.minPos * (1 / q)) =
        -q * Real.log (1 / ξ) - W.L := by
      unfold DMC.L
      rw [one_div ξ, Real.log_inv]
      field_simp [hqp.ne']; ring
    rw [hcancel] at hmul
    have hlogξ : 0 ≤ Real.log (1 / ξ) := Real.log_nonneg ((one_le_div hξ0).mpr hξ1)
    nlinarith
  · unfold TrackA.ell
    exact mul_nonpos_of_nonneg_of_nonpos hqp.le (Real.log_nonpos hZpos.le hhi)

lemma ell_bounds_of_common {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {q : ℝ} (hq : 0 < q) {y : Y} (hy : y ∈ commonCols W) :
    -W.L ≤ TrackA.ell W π q y ∧ TrackA.ell W π q y ≤ 0 := by
  have h := TrackA.ell_bounds_of_col W π W.minPos_pos
    (fun a => W.minPos_le ((mem_commonCols_iff W y).mp hy a)) hq
  unfold DMC.L
  simpa using h

lemma ell_inf_bounds_of_common {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {y : Y} (hy : y ∈ commonCols W) :
    -W.L ≤ TrackA.ell_inf W π y ∧ TrackA.ell_inf W π y ≤ 0 := by
  unfold TrackA.ell_inf
  constructor
  · calc -W.L = ∑ a : X, π a * (-W.L) := by rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
      _ ≤ ∑ a : X, π a * Real.log (W.prob a y) := Finset.sum_le_sum (fun a _ =>
          mul_le_mul_of_nonneg_left (W.neg_L_le_log ((mem_commonCols_iff W y).mp hy a)) (π.nonneg a))
  · exact Finset.sum_nonpos (fun a _ => mul_nonpos_of_nonneg_of_nonpos (π.nonneg a) (W.log_prob_le_zero a y))

/-! ### 2. Binary Entropy, Conditional Output Distribution, Concavity, and Conditioning Bounds -/

/-- Binary entropy `h_2(δ) = -δ ln δ - (1 - δ) ln(1 - δ)`. -/
noncomputable def binEnt (δ : ℝ) : ℝ :=
  -(δ * Real.log δ + (1 - δ) * Real.log (1 - δ))

/-- On `[0, 1/3]`, `x ↦ x * ln(1/x)` is nondecreasing (since `ln 3 > 1`). -/
lemma mul_log_inv_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 3) :
    x * Real.log (1 / x) ≤ y * Real.log (1 / y) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxp
  · simp only [zero_mul]
    rcases eq_or_lt_of_le (hx0.trans hxy) with rfl | hyp
    · simp
    · exact mul_nonneg hyp.le (Real.log_nonneg ((one_le_div hyp).mpr (by linarith)))
  · have hyp : 0 < y := lt_of_lt_of_le hxp hxy
    let g : ℝ → ℝ := fun t => -t * Real.log t
    have hg_deriv : ∀ t > 0, HasDerivAt g (-Real.log t - 1) t := by
      intro t ht
      have h1 := ((hasDerivAt_id t).neg).mul (Real.hasDerivAt_log ht.ne')
      convert h1 using 1
      · funext s; rfl
      · dsimp [id]; field_simp [ht.ne']; ring
    have hlog3 : 1 < Real.log 3 := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h := Real.log_lt_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at h
    have hmono : MonotoneOn g (Set.Icc x y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
      · intro t ht
        exact (hg_deriv t (lt_of_lt_of_le hxp ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hg_deriv t (lt_of_lt_of_le hxp (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts : t ∈ Set.Icc x y := interior_subset ht
        have htp : 0 < t := lt_of_lt_of_le hxp hts.1
        rw [(hg_deriv t htp).deriv]
        have hlt : Real.log t ≤ Real.log (1 / 3) := Real.log_le_log htp (hts.2.trans hy)
        rw [one_div, Real.log_inv] at hlt
        linarith
    have hle := hmono (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
    dsimp [g] at hle
    rw [one_div, one_div, Real.log_inv, Real.log_inv]
    linarith

lemma binEnt_le_of_le {q δ : ℝ} (hq0 : 0 ≤ q) (hqδ : q ≤ δ) (hδ : δ ≤ 1 / 3) :
    binEnt q ≤ δ * Real.log (1 / δ) + δ := by
  have h1q : 0 < 1 - q := by linarith
  have hpart1 : -(q * Real.log q) ≤ δ * Real.log (1 / δ) := by
    have h := mul_log_inv_mono hq0 hqδ hδ
    rw [one_div, Real.log_inv] at h
    linarith
  have hpart2 : -((1 - q) * Real.log (1 - q)) ≤ q := by
    have h1 : -Real.log (1 - q) = Real.log (1 / (1 - q)) := by rw [one_div, Real.log_inv]
    have h2 : Real.log (1 / (1 - q)) ≤ 1 / (1 - q) - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr h1q)
    have hmul := mul_le_mul_of_nonneg_left h2 h1q.le
    have halg : (1 - q) * (1 / (1 - q) - 1) = q := by field_simp [h1q.ne']; ring
    rw [← h1] at hmul
    linarith
  unfold binEnt
  linarith

/-- Conditional output distribution `Q' = Q(· | allow)` given `∑_{y ∈ allow} Q(y) > 0`. -/
noncomputable def condDist {Y : Type*} [Fintype Y] [DecidableEq Y]
    (Q : Simplex Y) (allow : Finset Y) (hpos : 0 < ∑ y ∈ allow, Q y) : Simplex Y where
  val y := if y ∈ allow then Q y / (∑ z ∈ allow, Q z) else 0
  nonneg y := by
    split_ifs
    · exact div_nonneg (Q.nonneg y) hpos.le
    · exact le_rfl
  sum_eq_one := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
      div_self hpos.ne']

/-- **DF §4 line 65**: Conditioning entropy loss `H(Q) ≤ H(Q') + δ ln(1/δ) + δ + δ ln |Y|`. -/
theorem entropy_le_condDist {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (Q : Simplex Y) (allow : Finset Y) {δ : ℝ} (hδ : δ ≤ 1 / 3)
    (hbad : ∑ y ∈ allowᶜ, Q y ≤ δ) (hpos : 0 < ∑ y ∈ allow, Q y) :
    entropy Q ≤ entropy (condDist Q allow hpos) +
      δ * Real.log (1 / δ) + δ + δ * Real.log (Fintype.card Y : ℝ) := by
  let p_ok := ∑ y ∈ allow, Q y
  let q_bad := ∑ y ∈ allowᶜ, Q y
  have hsum1 : p_ok + q_bad = 1 := by
    dsimp [p_ok, q_bad]
    rw [Finset.sum_add_sum_compl, Q.sum_eq_one]
  have hq0 : 0 ≤ q_bad := Finset.sum_nonneg (fun y _ => Q.nonneg y)
  have hpok_le : p_ok ≤ 1 := by linarith
  -- Split `entropy Q` across `allow` and `allowᶜ`.
  have hsplit : entropy Q =
      (-∑ y ∈ allow, Q y * Real.log (Q y)) + (-∑ y ∈ allowᶜ, Q y * Real.log (Q y)) := by
    unfold entropy
    rw [← Finset.sum_add_sum_compl allow (fun y => Q y * Real.log (Q y))]
    ring
  have hp_pos : 0 < p_ok := hpos
  -- Part 1: `-∑_{y ∈ allow} Q y * log (Q y) = p_ok * entropy (condDist) - p_ok * log p_ok`.
  have hpart1 : (-∑ y ∈ allow, Q y * Real.log (Q y)) =
      p_ok * entropy (condDist Q allow hpos) - p_ok * Real.log p_ok := by
    have hterm : ∀ y ∈ allow, Q y * Real.log (Q y) =
        p_ok * (condDist Q allow hpos y * Real.log (condDist Q allow hpos y)) +
          Q y * Real.log p_ok := by
      intro y hy
      dsimp [condDist]
      simp only [hy, ↓reduceIte]
      by_cases hqy : Q y = 0
      · simp [hqy]
      · have hqp : 0 < Q y := lt_of_le_of_ne (Q.nonneg y) (Ne.symm hqy)
        change Q y * Real.log (Q y) = p_ok * (Q y / p_ok * Real.log (Q y / p_ok)) + Q y * Real.log p_ok
        rw [Real.log_div hqp.ne' hp_pos.ne']
        field_simp [hp_pos.ne']; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hcond_ent : ∑ y ∈ allow, condDist Q allow hpos y * Real.log (condDist Q allow hpos y) =
        -entropy (condDist Q allow hpos) := by
      unfold entropy
      rw [neg_neg]
      apply Finset.sum_subset (Finset.subset_univ allow)
      intro y _ hy
      dsimp [condDist]; simp [hy]
    rw [hcond_ent]
    change -(p_ok * -entropy (condDist Q allow hpos) + p_ok * Real.log p_ok) = _
    ring
  -- Part 2: `-∑_{y ∈ allowᶜ} Q y * log (Q y) ≤ q_bad * log |Y| - q_bad * log q_bad`.
  have hpart2 : (-∑ y ∈ allowᶜ, Q y * Real.log (Q y)) ≤
      q_bad * Real.log (Fintype.card Y : ℝ) - q_bad * Real.log q_bad := by
    rcases eq_or_lt_of_le hq0 with hqz | hqp
    · have hall0 : ∀ y ∈ allowᶜ, Q y = 0 := by
        intro y hy
        by_contra hne
        have hp : 0 < Q y := lt_of_le_of_ne (Q.nonneg y) (Ne.symm hne)
        have hle := Finset.single_le_sum (fun z _ => Q.nonneg z) hy
        linarith
      have hsz : ∑ y ∈ allowᶜ, Q y * Real.log (Q y) = 0 :=
        Finset.sum_eq_zero (fun y hy => by simp [hall0 y hy])
      rw [hsz, ← hqz]; simp
    · let Qbad : Simplex Y :=
        { val := fun y => if y ∈ allowᶜ then Q y / q_bad else 0
          nonneg := fun y => by split_ifs <;> [exact div_nonneg (Q.nonneg y) hqp.le; exact le_rfl]
          sum_eq_one := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
            exact div_self hqp.ne' }
      have hterm : ∀ y ∈ allowᶜ, Q y * Real.log (Q y) =
          q_bad * (Qbad y * Real.log (Qbad y)) + Q y * Real.log q_bad := by
        intro y hy
        dsimp [Qbad]; simp only [hy, ↓reduceIte]
        by_cases hqy : Q y = 0
        · simp [hqy]
        · have hqyp : 0 < Q y := lt_of_le_of_ne (Q.nonneg y) (Ne.symm hqy)
          rw [Real.log_div hqyp.ne' hqp.ne']
          field_simp [hqp.ne']; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hbad_ent : ∑ y ∈ allowᶜ, Qbad y * Real.log (Qbad y) = -entropy Qbad := by
        unfold entropy; rw [neg_neg]
        apply Finset.sum_subset (Finset.subset_univ allowᶜ)
        intro y _ hy; dsimp [Qbad]; simp [hy]
      rw [hbad_ent]
      have hle_m : entropy Qbad ≤ Real.log (Fintype.card Y : ℝ) := entropy_le_log_card Qbad
      change -(q_bad * -entropy Qbad + q_bad * Real.log q_bad) ≤ _
      nlinarith
  have hlogm_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hbin : -p_ok * Real.log p_ok - q_bad * Real.log q_bad = binEnt q_bad := by
    have hp_eq : p_ok = 1 - q_bad := by linarith
    rw [hp_eq]; unfold binEnt; ring
  have hbin_le := binEnt_le_of_le hq0 hbad hδ
  have hent_le : p_ok * entropy (condDist Q allow hpos) ≤ entropy (condDist Q allow hpos) :=
    mul_le_of_le_one_left (entropy_nonneg _) hpok_le
  nlinarith

/-- **DF §4 line 65**: Conditioning loss for any nonpositive score `f ≤ 0` bounded below by `-B`
    on `allow`: `∑ Q y f y ≤ ∑ Q' y f y + δ * B`. -/
lemma expect_le_condDist_of_nonpos {Y : Type*} [Fintype Y] [DecidableEq Y]
    (Q : Simplex Y) (allow : Finset Y) (hpos : 0 < ∑ y ∈ allow, Q y)
    {δ B : ℝ} (hB : 0 ≤ B) (hbad : ∑ y ∈ allowᶜ, Q y ≤ δ)
    {f : Y → ℝ} (hf_np : ∀ y, f y ≤ 0) (hf_lo : ∀ y ∈ allow, -B ≤ f y) :
    ∑ y : Y, Q y * f y ≤ ∑ y : Y, condDist Q allow hpos y * f y + δ * B := by
  let p_ok := ∑ y ∈ allow, Q y
  let q_bad := ∑ y ∈ allowᶜ, Q y
  have hsum1 : p_ok + q_bad = 1 := by
    dsimp [p_ok, q_bad]; rw [Finset.sum_add_sum_compl, Q.sum_eq_one]
  have hle_allow : ∑ y : Y, Q y * f y ≤ ∑ y ∈ allow, Q y * f y := by
    rw [← Finset.sum_add_sum_compl allow (fun y => Q y * f y)]
    have hcompl : ∑ y ∈ allowᶜ, Q y * f y ≤ 0 :=
      Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y) (hf_np y))
    linarith
  have hcond_eq : ∑ y ∈ allow, Q y * f y = p_ok * ∑ y : Y, condDist Q allow hpos y * f y := by
    rw [Finset.mul_sum]
    have hzero : ∑ y : Y, p_ok * (condDist Q allow hpos y * f y) =
        ∑ y ∈ allow, p_ok * (condDist Q allow hpos y * f y) := by
      symm; apply Finset.sum_subset (Finset.subset_univ allow)
      intro y _ hy; dsimp [condDist]; simp [hy]
    have hp_pos : 0 < p_ok := hpos
    rw [hzero]
    apply Finset.sum_congr rfl; intro y hy
    dsimp [condDist]; simp only [hy, ↓reduceIte]
    change Q y * f y = p_ok * (Q y / p_ok * f y)
    field_simp [hp_pos.ne']
  have hcond_lo : -B ≤ ∑ y : Y, condDist Q allow hpos y * f y := by
    calc -B = ∑ y : Y, condDist Q allow hpos y * (-B) := by
          rw [← Finset.sum_mul, (condDist Q allow hpos).sum_eq_one, one_mul]
      _ ≤ ∑ y : Y, condDist Q allow hpos y * f y := by
          apply Finset.sum_le_sum; intro y _
          by_cases hy : y ∈ allow
          · exact mul_le_mul_of_nonneg_left (hf_lo y hy) ((condDist Q allow hpos).nonneg y)
          · dsimp [condDist]; simp [hy]
  have hq0 : 0 ≤ q_bad := Finset.sum_nonneg (fun y _ => Q.nonneg y)
  nlinarith

/-- Convex mixture of simplex distributions `∑_i ν_i Qs_i`. -/
noncomputable def avgSimplex {ι Y : Type*} [Fintype ι] [Fintype Y]
    (ν : Simplex ι) (Qs : ι → Simplex Y) : Simplex Y where
  val y := ∑ i : ι, ν i * Qs i y
  nonneg y := Finset.sum_nonneg (fun i _ => mul_nonneg (ν.nonneg i) ((Qs i).nonneg y))
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (Qs _).sum_eq_one, mul_one, ν.sum_eq_one]

/-- Concavity of Shannon entropy: `∑_i ν_i H(Q_i) ≤ H(∑_i ν_i Q_i)`. -/
theorem sum_entropy_le_entropy_avg {ι Y : Type*} [Fintype ι] [Fintype Y]
    (ν : Simplex ι) (Qs : ι → Simplex Y) :
    ∑ i : ι, ν i * entropy (Qs i) ≤ entropy (avgSimplex ν Qs) := by
  let Qbar := avgSimplex ν Qs
  have hkl_nn : ∀ i : ι, 0 ≤ ν i * klDiv (Qs i) Qbar := by
    intro i
    rcases eq_or_lt_of_le (ν.nonneg i) with h0 | hpos
    · rw [← h0, zero_mul]
    · apply mul_nonneg hpos.le
      apply klDiv_nonneg (Qs i) Qbar.nonneg _ (le_of_eq Qbar.sum_eq_one)
      intro y hy
      exact lt_of_lt_of_le (mul_pos hpos hy)
        (Finset.single_le_sum (fun j _ => mul_nonneg (ν.nonneg j) ((Qs j).nonneg y)) (Finset.mem_univ i))
  have hsum_kl : ∑ i : ι, ν i * klDiv (Qs i) Qbar =
      entropy Qbar - ∑ i : ι, ν i * entropy (Qs i) := by
    have h1 : ∀ i : ι, ν i * klDiv (Qs i) Qbar =
        -(ν i * entropy (Qs i)) - ∑ y : Y, ν i * Qs i y * Real.log (Qbar y) := by
      intro i
      rcases eq_or_lt_of_le (ν.nonneg i) with h0 | hpos
      · simp [← h0]
      · unfold klDiv entropy
        rw [Finset.mul_sum]
        have hsub : -(ν i * -∑ y : Y, Qs i y * Real.log (Qs i y)) -
            ∑ y : Y, ν i * Qs i y * Real.log (Qbar y) =
            ∑ y : Y, (ν i * Qs i y * Real.log (Qs i y) - ν i * Qs i y * Real.log (Qbar y)) := by
          rw [mul_neg, neg_neg, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro y _; ring
        rw [hsub]
        apply Finset.sum_congr rfl; intro y _
        by_cases hq : Qs i y = 0
        · simp [hq]
        · have hqp : 0 < Qs i y := lt_of_le_of_ne ((Qs i).nonneg y) (Ne.symm hq)
          have hbar_p : 0 < Qbar y := lt_of_lt_of_le (mul_pos hpos hqp)
            (Finset.single_le_sum (fun j _ => mul_nonneg (ν.nonneg j) ((Qs j).nonneg y)) (Finset.mem_univ i))
          rw [Real.log_div hqp.ne' hbar_p.ne']; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    have hbar : ∑ y : Y, ∑ i : ι, ν i * Qs i y * Real.log (Qbar y) = -entropy Qbar := by
      unfold entropy; rw [neg_neg]
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.sum_mul]; rfl
    rw [hbar]; ring
  have hsum_nn : 0 ≤ ∑ i : ι, ν i * klDiv (Qs i) Qbar :=
    Finset.sum_nonneg (fun i _ => hkl_nn i)
  linarith

/-! ### 3. Perturbation, Lipschitz, Variance, Clipped Row `W_hat`, and Hidden-Row Inequality (DF §§4–5) -/

private lemma le_rpow_self_of_le_one {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : x ≤ x ^ p := by
  rcases eq_or_lt_of_le hx0 with rfl | hxp
  · rw [Real.zero_rpow hp0.ne']
  · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hxp hx1 hp1

/-- Subadditivity of `x ↦ x^{1/q}` for `q ≥ 1`. -/
lemma rpow_add_le_add_rpow {z u q : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) (hq : 1 ≤ q) :
    (z + u) ^ (1 / q) ≤ z ^ (1 / q) + u ^ (1 / q) := by
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqinv0 : 0 < 1 / q := one_div_pos.mpr hqp
  have hqinv1 : 1 / q ≤ 1 := div_le_one_of_le₀ hq hqp.le
  rcases eq_or_lt_of_le hz with rfl | hzp
  · rw [zero_add, Real.zero_rpow hqinv0.ne', zero_add]
  rcases eq_or_lt_of_le hu with rfl | hup
  · rw [add_zero, Real.zero_rpow hqinv0.ne', add_zero]
  have hs : 0 < z + u := add_pos hzp hup
  have h1 : z / (z + u) ≤ (z / (z + u)) ^ (1 / q) :=
    le_rpow_self_of_le_one (div_nonneg hzp.le hs.le) ((div_le_one hs).mpr (by linarith)) hqinv0 hqinv1
  have h2 : u / (z + u) ≤ (u / (z + u)) ^ (1 / q) :=
    le_rpow_self_of_le_one (div_nonneg hup.le hs.le) ((div_le_one hs).mpr (by linarith)) hqinv0 hqinv1
  rw [Real.div_rpow hzp.le hs.le] at h1
  rw [Real.div_rpow hup.le hs.le] at h2
  have hsum : (1 : ℝ) ≤ (z ^ (1 / q) + u ^ (1 / q)) / (z + u) ^ (1 / q) := by
    have hadd : z / (z + u) + u / (z + u) = 1 := by field_simp [hs.ne']
    rw [add_div]; linarith
  exact (one_le_div (Real.rpow_pos_of_pos hs _)).mp hsum

/-- **DF §4 lines 69–71**: Ordinary-segment rank-column perturbation bound:
    `ell^A_{π̃, q}(y) - ell_{π, q}(y) ≤ 2 P d ξ + P exp(L - A/P) / ξ`. -/
theorem ell_smooth_prune_sub_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (π : Simplex X) {A ξ q P : ℝ} (hA : 0 ≤ A) (hξ : 0 < ξ)
    (hdξ : (Fintype.card X : ℝ) * ξ ≤ 1 / 2)
    (hq1 : 1 ≤ q) (hqP : q ≤ P) {y : Y} (hallow : ∃ a : X, ξ ≤ π a ∧ 0 < W.prob a y) :
    TrackA.ell (W.smooth A hA) (pruneDist π hξ (by linarith)) q y - TrackA.ell W π q y ≤
      2 * P * (Fintype.card X : ℝ) * ξ + P * Real.exp (W.L - A / P) / ξ := by
  have hdξ_lt : (Fintype.card X : ℝ) * ξ < 1 := by linarith
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hqinv : 0 < 1 / q := one_div_pos.mpr hqp
  let Z := ∑ a : X, π a * (W.prob a y) ^ (1 / q)
  obtain ⟨a₀, ha₀_pi, ha₀_w⟩ := hallow
  have hZ_lo : ξ * Real.exp (-W.L / q) ≤ Z := by
    have hpow_eq : W.minPos ^ (1 / q) = Real.exp (-W.L / q) := by
      rw [Real.rpow_def_of_pos W.minPos_pos]; unfold DMC.L; ring_nf
    rw [← hpow_eq]
    calc ξ * W.minPos ^ (1 / q)
        ≤ π a₀ * (W.prob a₀ y) ^ (1 / q) :=
          mul_le_mul ha₀_pi (Real.rpow_le_rpow W.minPos_pos.le (W.minPos_le ha₀_w) hqinv.le)
            (Real.rpow_pos_of_pos W.minPos_pos _).le (π.nonneg a₀)
      _ ≤ Z := Finset.single_le_sum
            (fun a _ => mul_nonneg (π.nonneg a) (Real.rpow_nonneg (W.nonneg a y) _)) (Finset.mem_univ a₀)
  have hZ_pos : 0 < Z := lt_of_lt_of_le (mul_pos hξ (Real.exp_pos _)) hZ_lo
  have hkept_ge : 1 - (Fintype.card X : ℝ) * ξ ≤ keptMass π ξ :=
    one_sub_card_mul_le_keptMass π hξ.le
  have hkept_pos : 0 < keptMass π ξ := lt_of_lt_of_le (by linarith) hkept_ge
  have hm1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Y))
  -- Upper bound on smoothed partition sum `S_A = ∑ π̃ a * (W^A a y)^{1/q}`.
  let S_A := ∑ a : X, pruneDist π hξ hdξ_lt a * ((W.smooth A hA).prob a y) ^ (1 / q)
  have hSA_pos : 0 < S_A :=
    TrackA.sum_pi_rpow_pos (W.smooth A hA) (pruneDist π hξ hdξ_lt)
      (fun a => W.smooth_isStrictlyPositive A hA a y) (1 / q)
  have hSA_le : S_A ≤ (Z / (1 - (Fintype.card X : ℝ) * ξ)) * (1 + Real.exp (-A / q) / Z) := by
    have hpt : ∀ a : X, ((W.smooth A hA).prob a y) ^ (1 / q) ≤
        (W.prob a y) ^ (1 / q) + Real.exp (-A / q) := by
      intro a
      have hprob_le : (W.smooth A hA).prob a y ≤ W.prob a y + Real.exp (-A) := by
        dsimp [DMC.smooth]
        have he_div : Real.exp (-A) / (Fintype.card Y : ℝ) ≤ Real.exp (-A) :=
          div_le_self (Real.exp_pos _).le hm1
        have he_nn : 0 ≤ Real.exp (-A) * W.prob a y := mul_nonneg (Real.exp_pos _).le (W.nonneg a y)
        linarith
      calc ((W.smooth A hA).prob a y) ^ (1 / q)
          ≤ (W.prob a y + Real.exp (-A)) ^ (1 / q) :=
            Real.rpow_le_rpow ((W.smooth A hA).nonneg a y) hprob_le hqinv.le
        _ ≤ (W.prob a y) ^ (1 / q) + (Real.exp (-A)) ^ (1 / q) :=
            rpow_add_le_add_rpow (W.nonneg a y) (Real.exp_pos _).le hq1
        _ = (W.prob a y) ^ (1 / q) + Real.exp (-A / q) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 2; ring
    have h1 : S_A ≤ Z / keptMass π ξ + Real.exp (-A / q) := by
      calc S_A ≤ ∑ a : X, pruneDist π hξ hdξ_lt a * ((W.prob a y) ^ (1 / q) + Real.exp (-A / q)) :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hpt a) ((pruneDist π hξ hdξ_lt).nonneg a))
        _ = (∑ a : X, pruneDist π hξ hdξ_lt a * (W.prob a y) ^ (1 / q)) + Real.exp (-A / q) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (pruneDist π hξ hdξ_lt).sum_eq_one, one_mul]
        _ ≤ (∑ a : X, (π a / keptMass π ξ) * (W.prob a y) ^ (1 / q)) + Real.exp (-A / q) :=
            add_le_add (Finset.sum_le_sum (fun a _ =>
              mul_le_mul_of_nonneg_right (pruneDist_le_div π hξ hdξ_lt a)
                (Real.rpow_nonneg (W.nonneg a y) _))) le_rfl
        _ = Z / keptMass π ξ + Real.exp (-A / q) := by
            congr 1; dsimp [Z]; rw [Finset.sum_div]
            apply Finset.sum_congr rfl; intro a _; ring
    have h2 : Z / keptMass π ξ ≤ Z / (1 - (Fintype.card X : ℝ) * ξ) :=
      div_le_div_of_nonneg_left hZ_pos.le (by linarith) hkept_ge
    have h3 : Real.exp (-A / q) ≤ Real.exp (-A / q) / (1 - (Fintype.card X : ℝ) * ξ) := by
      have hd0 : 0 ≤ (Fintype.card X : ℝ) * ξ := by positivity
      exact le_div_self (Real.exp_pos _).le (by linarith) (by linarith)
    have h4 : Z / (1 - (Fintype.card X : ℝ) * ξ) + Real.exp (-A / q) / (1 - (Fintype.card X : ℝ) * ξ) =
        (Z / (1 - (Fintype.card X : ℝ) * ξ)) * (1 + Real.exp (-A / q) / Z) := by
      field_simp [hZ_pos.ne', (show 1 - (Fintype.card X : ℝ) * ξ ≠ 0 by linarith)]
    linarith
  have hlog := Real.log_le_log hSA_pos hSA_le
  have hden_pos : 0 < 1 - (Fintype.card X : ℝ) * ξ := by linarith
  have h1p_pos : 0 < 1 + Real.exp (-A / q) / Z := by positivity
  rw [Real.log_mul (div_pos hZ_pos hden_pos).ne' h1p_pos.ne',
    Real.log_div hZ_pos.ne' hden_pos.ne'] at hlog
  have hlog_sub : Real.log S_A - Real.log Z ≤
      -Real.log (1 - (Fintype.card X : ℝ) * ξ) + Real.exp (-A / q) / Z := by
    have hlog1p := Real.log_le_sub_one_of_pos h1p_pos
    linarith
  have hpart1 : -Real.log (1 - (Fintype.card X : ℝ) * ξ) ≤ 2 * (Fintype.card X : ℝ) * ξ := by
    have h := log_one_sub_le (show 0 ≤ (Fintype.card X : ℝ) * ξ by positivity) hdξ
    linarith
  have hpart2 : Real.exp (-A / q) / Z ≤ Real.exp (W.L - A / P) / ξ := by
    calc Real.exp (-A / q) / Z
        ≤ Real.exp (-A / q) / (ξ * Real.exp (-W.L / q)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hξ (Real.exp_pos _)) hZ_lo
      _ = Real.exp (W.L / q - A / q) / ξ := by
          rw [div_mul_eq_div_div, div_right_comm, ← Real.exp_sub]
          congr 2; ring
      _ ≤ Real.exp (W.L - A / P) / ξ := by
          apply div_le_div_of_nonneg_right _ hξ.le
          apply Real.exp_le_exp.mpr
          have h1 : W.L / q ≤ W.L := div_le_self W.L_nonneg hq1
          have h2 : A / P ≤ A / q := div_le_div_of_nonneg_left hA hqp hqP
          linarith
  have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.log S_A - Real.log Z ≤
    2 * (Fintype.card X : ℝ) * ξ + Real.exp (W.L - A / P) / ξ) hqp.le
  unfold TrackA.ell
  change q * Real.log S_A - q * Real.log Z ≤ _
  have hq_le_P1 : q * (2 * (Fintype.card X : ℝ) * ξ) ≤ 2 * P * (Fintype.card X : ℝ) * ξ := by
    have : 0 ≤ 2 * (Fintype.card X : ℝ) * ξ := by positivity
    nlinarith
  have hq_le_P2 : q * (Real.exp (W.L - A / P) / ξ) ≤ P * Real.exp (W.L - A / P) / ξ := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hqP (div_nonneg (Real.exp_pos _).le hξ.le)
  linarith

/-- **DF §4 line 73 & RT-4**: Per-column Lipschitz bound in `π` on any common positive column
    `y ∈ commonCols W` (no global positivity needed):
    `|ell W π₁ q y - ell W π₂ q y| ≤ (W.L / W.minPos) * ∑ a, |π₁ a - π₂ a|`. -/
theorem abs_ell_sub_pi_le_of_common {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (π₁ π₂ : Simplex X) {q : ℝ} (hq : 1 ≤ q) {y : Y} (hy : y ∈ commonCols W) :
    |TrackA.ell W π₁ q y - TrackA.ell W π₂ q y| ≤
      (W.L / W.minPos) * ∑ a : X, |π₁ a - π₂ a| := by
  have hcol : ∀ a : X, 0 < W.prob a y := (mem_commonCols_iff W y).mp hy
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let S₁ := ∑ a : X, π₁ a * (W.prob a y) ^ (1 / q)
  let S₂ := ∑ a : X, π₂ a * (W.prob a y) ^ (1 / q)
  have hS_lo : ∀ π : Simplex X, W.minPos ≤ ∑ a : X, π a * (W.prob a y) ^ (1 / q) := by
    intro π
    calc W.minPos = ∑ a : X, π a * W.minPos := by rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
      _ ≤ ∑ a : X, π a * (W.prob a y) ^ (1 / q) := by
          apply Finset.sum_le_sum; intro a _
          apply mul_le_mul_of_nonneg_left _ (π.nonneg a)
          have h1 : W.minPos ≤ W.prob a y := W.minPos_le (hcol a)
          have h2 : W.prob a y ≤ (W.prob a y) ^ (1 / q) :=
            le_rpow_self_of_le_one (W.nonneg a y) (W.prob_le_one a y)
              (one_div_pos.mpr hqp) (div_le_one_of_le₀ hq hqp.le)
          exact h1.trans h2
  have hS1_lo : W.minPos ≤ S₁ := hS_lo π₁
  have hS2_lo : W.minPos ≤ S₂ := hS_lo π₂
  have hlog_lip : |Real.log S₁ - Real.log S₂| ≤ (1 / W.minPos) * |S₁ - S₂| := by
    have hone : ∀ {u v : ℝ}, W.minPos ≤ u → W.minPos ≤ v →
        Real.log u - Real.log v ≤ (1 / W.minPos) * |u - v| := by
      intro u v hu hv
      have hup : 0 < u := lt_of_lt_of_le W.minPos_pos hu
      have hvp : 0 < v := lt_of_lt_of_le W.minPos_pos hv
      have h1 := Real.log_le_sub_one_of_pos (div_pos hup hvp)
      rw [Real.log_div hup.ne' hvp.ne'] at h1
      have h2 : u / v - 1 = (u - v) / v := by field_simp [hvp.ne']
      rw [h2] at h1
      have h3 : (u - v) / v ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hvp.le
      have h4 : |u - v| / v ≤ |u - v| / W.minPos :=
        div_le_div_of_nonneg_left (abs_nonneg _) W.minPos_pos hv
      linarith [show |u - v| / W.minPos = (1 / W.minPos) * |u - v| by ring]
    rw [abs_le]
    exact ⟨by have h := hone hS2_lo hS1_lo; rw [abs_sub_comm] at h; linarith, hone hS1_lo hS2_lo⟩
  have hS_diff : S₁ - S₂ = ∑ a : X, (π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1) := by
    have h1 : ∀ a : X, (π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1) =
        π₁ a * (W.prob a y) ^ (1 / q) - π₂ a * (W.prob a y) ^ (1 / q) - (π₁ a - π₂ a) := fun a => by ring
    simp_rw [h1, Finset.sum_sub_distrib, π₁.sum_eq_one, π₂.sum_eq_one, sub_self, sub_zero]; rfl
  have hterm_bd : ∀ a : X, |(W.prob a y) ^ (1 / q) - 1| ≤ W.L / q := by
    intro a
    rw [Real.rpow_def_of_pos (hcol a)]
    have hle1 : Real.exp (Real.log (W.prob a y) * (1 / q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (W.log_prob_le_zero a y) (by positivity))
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    have hexp := Real.add_one_le_exp (Real.log (W.prob a y) * (1 / q))
    have hlog_lo : -(W.L / q) ≤ Real.log (W.prob a y) * (1 / q) := by
      rw [← neg_div, mul_one_div]
      exact div_le_div_of_nonneg_right (W.neg_L_le_log (hcol a)) hqp.le
    linarith
  have hS_abs : |S₁ - S₂| ≤ (W.L / q) * ∑ a : X, |π₁ a - π₂ a| := by
    rw [hS_diff]
    calc |∑ a : X, (π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1)|
        ≤ ∑ a : X, |(π₁ a - π₂ a) * ((W.prob a y) ^ (1 / q) - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : X, |π₁ a - π₂ a| * (W.L / q) := by
          apply Finset.sum_le_sum; intro a _; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hterm_bd a) (abs_nonneg _)
      _ = (W.L / q) * ∑ a : X, |π₁ a - π₂ a| := by rw [← Finset.sum_mul, mul_comm]
  unfold TrackA.ell
  change |q * Real.log S₁ - q * Real.log S₂| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos hqp]
  have h1 := mul_le_mul_of_nonneg_left hlog_lip hqp.le
  have h2 := mul_le_mul_of_nonneg_left hS_abs (mul_nonneg hqp.le (one_div_nonneg.mpr W.minPos_pos.le))
  have hEq : q * (1 / W.minPos) * ((W.L / q) * ∑ a : X, |π₁ a - π₂ a|) =
      (W.L / W.minPos) * ∑ a : X, |π₁ a - π₂ a| := by field_simp [hqp.ne', W.minPos_pos.ne']
  linarith

/-- **DF §4 line 73**: Smoothing perturbation on any common column `y ∈ commonCols W`:
    `ell (W.smooth A) π q y - ell W π q y ≤ exp(-A) / W.minPos`. -/
lemma ell_smooth_sub_le_of_common {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (π : Simplex X) {A q : ℝ} (hA : 0 ≤ A) (hq : 0 < q)
    {y : Y} (hy : y ∈ commonCols W) :
    TrackA.ell (W.smooth A hA) π q y - TrackA.ell W π q y ≤ Real.exp (-A) / W.minPos := by
  have hcol : ∀ a : X, 0 < W.prob a y := (mem_commonCols_iff W y).mp hy
  have hqinv : 0 < 1 / q := one_div_pos.mpr hq
  have hm1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Y))
  let c := 1 + Real.exp (-A) / W.minPos
  have hc_pos : 0 < c := by have := W.minPos_pos; positivity
  have hpt : ∀ a : X, (W.smooth A hA).prob a y ≤ W.prob a y * c := by
    intro a
    dsimp [DMC.smooth, c]
    have h1 : Real.exp (-A) / (Fintype.card Y : ℝ) ≤ Real.exp (-A) :=
      div_le_self (Real.exp_pos _).le hm1
    have h2 : Real.exp (-A) ≤ W.prob a y * (Real.exp (-A) / W.minPos) := by
      have hw := W.minPos_le (hcol a)
      have hdiv : 1 ≤ W.prob a y / W.minPos := (one_le_div W.minPos_pos).mpr hw
      have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-A)).le
      linarith [show W.prob a y / W.minPos * Real.exp (-A) = W.prob a y * (Real.exp (-A) / W.minPos) by ring]
    have h3 : 0 ≤ Real.exp (-A) * W.prob a y := mul_nonneg (Real.exp_pos _).le (W.nonneg a y)
    linarith
  let S := ∑ a : X, π a * (W.prob a y) ^ (1 / q)
  let S_A := ∑ a : X, π a * ((W.smooth A hA).prob a y) ^ (1 / q)
  have hS_pos : 0 < S := TrackA.sum_pi_rpow_pos W π hcol (1 / q)
  have hSA_pos : 0 < S_A := TrackA.sum_pi_rpow_pos (W.smooth A hA) π
    (fun a => W.smooth_isStrictlyPositive A hA a y) (1 / q)
  have hSA_le : S_A ≤ S * c ^ (1 / q) := by
    calc S_A ≤ ∑ a : X, π a * (W.prob a y * c) ^ (1 / q) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ((W.smooth A hA).nonneg a y) (hpt a) hqinv.le) (π.nonneg a))
      _ = ∑ a : X, (π a * (W.prob a y) ^ (1 / q)) * c ^ (1 / q) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Real.mul_rpow (W.nonneg a y) hc_pos.le]; ring
      _ = S * c ^ (1 / q) := (Finset.sum_mul _ _ _).symm
  have hlog := Real.log_le_log hSA_pos hSA_le
  rw [Real.log_mul hS_pos.ne' (Real.rpow_pos_of_pos hc_pos _).ne',
    Real.rpow_def_of_pos hc_pos, Real.log_exp] at hlog
  unfold TrackA.ell
  change q * Real.log S_A - q * Real.log S ≤ _
  have hmul := mul_le_mul_of_nonneg_left (show Real.log S_A - Real.log S ≤ Real.log c * (1 / q) by linarith) hq.le
  have hcancel : q * (Real.log c * (1 / q)) = Real.log c := by field_simp [hq.ne']
  have hlogc : Real.log c ≤ Real.exp (-A) / W.minPos := by
    linarith [Real.log_le_sub_one_of_pos hc_pos]
  linarith

/-- **DF §4 line 75** (reusing `TrackA.ell_var_bound` on any common column `y ∈ commonCols W`!):
    `ell W π q y - ell_inf W π y ≤ W.L ^ 2 / (2 * q)`. -/
lemma ell_sub_ell_inf_le_of_common {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (π : Simplex X) {q : ℝ} (hq : 0 < q) {y : Y} (hy : y ∈ commonCols W) :
    TrackA.ell W π q y - TrackA.ell_inf W π y ≤ W.L ^ 2 / (2 * q) := by
  have h := TrackA.ell_var_bound W π W.minPos_pos
    (fun a => W.minPos_le ((mem_commonCols_iff W y).mp hy a)) hq
  have hL : Real.log (1 / W.minPos) = W.L := by rw [one_div, Real.log_inv]; rfl
  rwa [hL] at h

/-- Pointwise smoothing upper bound on positive entries:
    `ln(W^A(y | a)) - ln(W(y | a)) ≤ exp(-A) / W.minPos`. -/
lemma log_smooth_sub_log_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {A : ℝ} (hA : 0 ≤ A) {a : X} {y : Y} (hwy : 0 < W.prob a y) :
    Real.log ((W.smooth A hA).prob a y) - Real.log (W.prob a y) ≤ Real.exp (-A) / W.minPos := by
  have hm1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Y))
  have hprob : (W.smooth A hA).prob a y ≤ W.prob a y * (1 + Real.exp (-A) / W.minPos) := by
    dsimp [DMC.smooth]
    have h1 : Real.exp (-A) / (Fintype.card Y : ℝ) ≤ Real.exp (-A) :=
      div_le_self (Real.exp_pos _).le hm1
    have h2 : Real.exp (-A) ≤ W.prob a y * (Real.exp (-A) / W.minPos) := by
      have hdiv : 1 ≤ W.prob a y / W.minPos := (one_le_div W.minPos_pos).mpr (W.minPos_le hwy)
      have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-A)).le
      linarith [show W.prob a y / W.minPos * Real.exp (-A) = W.prob a y * (Real.exp (-A) / W.minPos) by ring]
    have h3 : 0 ≤ Real.exp (-A) * W.prob a y := mul_nonneg (Real.exp_pos _).le (W.nonneg a y)
    linarith
  have hc_pos : 0 < 1 + Real.exp (-A) / W.minPos := by have := W.minPos_pos; positivity
  have hlog := Real.log_le_log (W.smooth_isStrictlyPositive A hA a y) hprob
  rw [Real.log_mul hwy.ne' hc_pos.ne'] at hlog
  linarith [Real.log_le_sub_one_of_pos hc_pos]

/-- DF §5 clipped row entry `W_hat_i(y) = max(W^A_i(y), t * ξ)`. -/
noncomputable def W_hat {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) (t ξ : ℝ) (a : X) (y : Y) : ℝ :=
  max ((W.smooth A hA).prob a y) (t * ξ)

lemma W_hat_pos {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) {t ξ : ℝ} (ht : 0 < t) (hξ : 0 < ξ) (a : X) (y : Y) :
    0 < W_hat W A hA t ξ a y :=
  lt_of_lt_of_le (mul_pos ht hξ) (le_max_right _ _)

lemma W_hat_le_one {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) {t ξ : ℝ} (htξ : t * ξ ≤ 1) (a : X) (y : Y) :
    W_hat W A hA t ξ a y ≤ 1 :=
  max_le ((W.smooth A hA).prob_le_one a y) htξ

lemma log_smooth_le_log_W_hat {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) (t ξ : ℝ) (a : X) (y : Y) :
    Real.log ((W.smooth A hA).prob a y) ≤ Real.log (W_hat W A hA t ξ a y) :=
  Real.log_le_log (W.smooth_isStrictlyPositive A hA a y) (le_max_left _ _)

lemma neg_log_le_log_W_hat {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (A : ℝ) (hA : 0 ≤ A) {t ξ : ℝ} (ht : 0 < t) (hξ : 0 < ξ) (a : X) (y : Y) :
    -Real.log (1 / (t * ξ)) ≤ Real.log (W_hat W A hA t ξ a y) := by
  rw [one_div, Real.log_inv, neg_neg]
  exact Real.log_le_log (mul_pos ht hξ) (le_max_right _ _)

/-- Joint-step probability `p_go = ∑_{go a} pi_hid a`. -/
noncomputable def goProb {X : Type*} [Fintype X] (pi_hid : Simplex X) (go : X → Bool) : ℝ :=
  ∑ a : X, if go a then pi_hid a else 0

lemma goProb_nonneg {X : Type*} [Fintype X] (pi_hid : Simplex X) (go : X → Bool) :
    0 ≤ goProb pi_hid go :=
  Finset.sum_nonneg (fun a _ => by split_ifs <;> [exact pi_hid.nonneg a; exact le_rfl])

lemma goProb_le_one {X : Type*} [Fintype X] (pi_hid : Simplex X) (go : X → Bool) :
    goProb pi_hid go ≤ 1 := by
  calc goProb pi_hid go
      ≤ ∑ a : X, pi_hid a := Finset.sum_le_sum (fun a _ => by split_ifs <;> [exact le_rfl; exact pi_hid.nonneg a])
    _ = 1 := pi_hid.sum_eq_one

/-- Conditional law `ν` of hidden input `I` given `go I = true` (when `0 < goProb`). -/
noncomputable def condNu {X : Type*} [Fintype X] (pi_hid : Simplex X) (go : X → Bool)
    (hp : 0 < goProb pi_hid go) : Simplex X where
  val a := if go a then pi_hid a / goProb pi_hid go else 0
  nonneg a := by split_ifs <;> [exact div_nonneg (pi_hid.nonneg a) hp.le; exact le_rfl]
  sum_eq_one := by
    have ht : ∀ a : X, (if go a then pi_hid a / goProb pi_hid go else 0) =
        (if go a then pi_hid a else 0) / goProb pi_hid go := fun a => by split_ifs <;> simp
    simp_rw [ht, ← Finset.sum_div]
    exact div_self hp.ne'

/-- Conditional average output law `Qbar = ∑_a ν(a) Q'_a` given `go I = true`. -/
noncomputable def condQbar {X Y : Type*} [Fintype X] [Fintype Y]
    (pi_hid : Simplex X) (go : X → Bool) (Qs' : X → Simplex Y)
    (hp : 0 < goProb pi_hid go) : Simplex Y :=
  avgSimplex (condNu pi_hid go hp) Qs'

/-- **DF §5 Eq. (2) + selection cost** (instantiating `RateChecks.Boundary.hidden_row` and
    `RateChecks.Boundary.selection_cost` on the positive-support subtype `{a : X // 0 < pi_tilde a}`!). -/
theorem hidden_row_step {X Y : Type*} [Fintype X] [Fintype Y]
    (pi_tilde : Simplex X) (go : X → Bool) (Qs' : X → Simplex Y)
    (w_pos : X → Y → ℝ) (hw : ∀ a y, 0 < w_pos a y)
    (hp : 0 < goProb pi_tilde go) :
    let p_go := goProb pi_tilde go
    let Qbar := condQbar pi_tilde go Qs' hp
    ∑ a : X, (if go a then pi_tilde a else 0) *
        (entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (w_pos a y))
      ≤ p_go * (entropy Qbar + ∑ y : Y, Qbar y * Real.log (∑ a : X, pi_tilde a * w_pos a y))
        + (1 - p_go) := by
  classical
  dsimp only
  let p_go := goProb pi_tilde go
  let ν := condNu pi_tilde go hp
  let Qbar := condQbar pi_tilde go Qs' hp
  -- Restrict to positive-probability inputs `S := {a : X // 0 < pi_tilde a}` and transfer to `Type 0`.
  let S := { a : X // 0 < pi_tilde a }
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  let p_f : Fin (Fintype.card S) → ℝ := fun i => pi_tilde (eS.symm i).1
  let u_f : Fin (Fintype.card S) → ℝ := fun i => ν (eS.symm i).1
  let w_f : Fin (Fintype.card S) → Fin (Fintype.card Y) → ℝ :=
    fun i j => w_pos (eS.symm i).1 (eY.symm j)
  let v_f : Fin (Fintype.card S) → Fin (Fintype.card Y) → ℝ :=
    fun i j => Qs' (eS.symm i).1 (eY.symm j)
  let b_f : Fin (Fintype.card Y) → ℝ := fun j => ∑ a : X, pi_tilde a * w_pos a (eY.symm j)
  let c_f : Fin (Fintype.card Y) → ℝ := fun j => Qbar (eY.symm j)
  -- Helper: sums over `Fin (Fintype.card S)` equal sums over `X` when zero outside `S`.
  have hsum_S : ∀ (f : X → ℝ), (∀ a, pi_tilde a = 0 → f a = 0) →
      ∑ i : Fin (Fintype.card S), f (eS.symm i).1 = ∑ a : X, f a := by
    intro f hf0
    rw [Equiv.sum_comp eS.symm (fun s : S => f s.1)]
    have hsub : ∑ s : S, f s.1 = ∑ a ∈ Finset.univ.filter (fun a : X => 0 < pi_tilde a), f a :=
      Finset.sum_bij (fun s _ => s.1)
        (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    exact hf0 a (le_antisymm ha (pi_tilde.nonneg a))
  have hsum_Y : ∀ (f : Y → ℝ), ∑ j : Fin (Fintype.card Y), f (eY.symm j) = ∑ y : Y, f y :=
    fun f => Equiv.sum_comp eY.symm f
  have hpf_pos : ∀ i, 0 < p_f i := fun i => (eS.symm i).2
  have hwf_pos : ∀ i j, 0 < w_f i j := fun i j => hw _ _
  have huf_nn : ∀ i, 0 ≤ u_f i := fun i => ν.nonneg _
  have hvf_nn : ∀ i j, 0 ≤ v_f i j := fun i j => (Qs' _).nonneg _
  have hvf_sum : ∀ i, ∑ j : Fin (Fintype.card Y), v_f i j = 1 := fun i => by
    rw [hsum_Y (fun y => Qs' (eS.symm i).1 y)]; exact (Qs' _).sum_eq_one
  have hbf_eq : ∀ j, ∑ i : Fin (Fintype.card S), p_f i * w_f i j = b_f j := fun j =>
    hsum_S (fun a => pi_tilde a * w_pos a (eY.symm j)) (fun a ha => by simp [ha])
  have hbf_pos : ∀ j, 0 < b_f j := by
    intro j
    obtain ⟨a₀, ha₀⟩ := TrackA.simplex_exists_pos pi_tilde
    exact lt_of_lt_of_le (mul_pos ha₀ (hw a₀ (eY.symm j)))
      (Finset.single_le_sum (fun a _ => mul_nonneg (pi_tilde.nonneg a) (hw a (eY.symm j)).le)
        (Finset.mem_univ a₀))
  have hcf_eq : ∀ j, ∑ i : Fin (Fintype.card S), u_f i * v_f i j = c_f j := fun j =>
    hsum_S (fun a => ν a * Qs' a (eY.symm j)) (fun a ha => by
      have hν0 : ν a = 0 := by dsimp [ν, condNu]; split_ifs <;> simp [ha]
      simp [hν0])
  have hhr := RateChecks.Boundary.hidden_row p_f u_f w_f v_f b_f c_f
    hpf_pos hwf_pos huf_nn hvf_nn hvf_sum hbf_pos hbf_eq hcf_eq
  have huf_sum : ∑ i : Fin (Fintype.card S), u_f i = 1 := by
    rw [hsum_S (fun a => ν a) (fun a ha => by dsimp [ν, condNu]; split_ifs <;> simp [ha])]
    exact ν.sum_eq_one
  have hsel := RateChecks.Boundary.selection_cost (p := p_go) u_f p_f huf_nn huf_sum hp
    (fun i hui => by
      dsimp [u_f, p_f, ν, condNu, p_go] at hui ⊢
      split_ifs at hui ⊢ with hg
      · field_simp [hp.ne']
      · exact absurd hui (lt_irrefl 0))
  -- Rewrite LHS and RHS of `hhr` back to `X` and `Y`.
  have hlhs_eq : ∑ i : Fin (Fintype.card S), u_f i * (∑ j : Fin (Fintype.card Y),
        v_f i j * (Real.log (w_f i j) - Real.log (v_f i j))) =
      ∑ a : X, ν a * (entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (w_pos a y)) := by
    have hinner : ∀ a : X,
        (∑ y : Y, Qs' a y * (Real.log (w_pos a y) - Real.log (Qs' a y))) =
        entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (w_pos a y) := by
      intro a; unfold entropy
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    have hS' : ∑ i : Fin (Fintype.card S), u_f i * (∑ j : Fin (Fintype.card Y),
          v_f i j * (Real.log (w_f i j) - Real.log (v_f i j))) =
        ∑ i : Fin (Fintype.card S), u_f i *
          (entropy (Qs' (eS.symm i).1) + ∑ y : Y, Qs' (eS.symm i).1 y * Real.log (w_pos (eS.symm i).1 y)) := by
      apply Finset.sum_congr rfl; intro i _; congr 1
      rw [hsum_Y (fun y => Qs' (eS.symm i).1 y * (Real.log (w_pos (eS.symm i).1 y) - Real.log (Qs' (eS.symm i).1 y)))]
      exact hinner (eS.symm i).1
    rw [hS']
    exact hsum_S (fun a => ν a * (entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (w_pos a y)))
      (fun a ha => by have hν0 : ν a = 0 := by dsimp [ν, condNu]; split_ifs <;> simp [ha]
                      simp [hν0])
  have hrhs_eq : ∑ j : Fin (Fintype.card Y), c_f j * Real.log (b_f j / c_f j) =
      entropy Qbar + ∑ y : Y, Qbar y * Real.log (∑ a : X, pi_tilde a * w_pos a y) := by
    rw [hsum_Y (fun y => Qbar y * Real.log ((∑ a : X, pi_tilde a * w_pos a y) / Qbar y))]
    have ht : ∀ y : Y, Qbar y * Real.log ((∑ a : X, pi_tilde a * w_pos a y) / Qbar y) =
        Qbar y * Real.log (∑ a : X, pi_tilde a * w_pos a y) - Qbar y * Real.log (Qbar y) := by
      intro y
      by_cases hq : Qbar y = 0
      · simp [hq]
      · have hqp : 0 < Qbar y := lt_of_le_of_ne (Qbar.nonneg y) (Ne.symm hq)
        have hbp : 0 < ∑ a : X, pi_tilde a * w_pos a y := by
          obtain ⟨a₀, ha₀⟩ := TrackA.simplex_exists_pos pi_tilde
          exact lt_of_lt_of_le (mul_pos ha₀ (hw a₀ y))
            (Finset.single_le_sum (fun a _ => mul_nonneg (pi_tilde.nonneg a) (hw a y).le) (Finset.mem_univ a₀))
        rw [Real.log_div hbp.ne' hqp.ne', mul_sub]
    simp_rw [ht, Finset.sum_sub_distrib]
    unfold entropy; ring
  rw [hlhs_eq, hrhs_eq] at hhr
  have hmul := mul_le_mul_of_nonneg_left hhr hp.le
  have hlhs_mul : p_go * ∑ a : X, ν a * (entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (w_pos a y)) =
      ∑ a : X, (if go a then pi_tilde a else 0) *
        (entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (w_pos a y)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    dsimp [ν, condNu, p_go]
    split_ifs <;> [field_simp [hp.ne']; ring]
  linarith

/-- **DF §5 line 96**: Clipped-row vs true-row log comparison:
    `ln(∑ π̃_a W_hat_a(y)) - ln(∑ π_a W_a(y)) ≤ 2 d ξ + (e^{-A} + t ξ) / (ξ w_*)`. -/
theorem log_sum_What_sub_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (π : Simplex X) {A t ξ : ℝ} (hA : 0 ≤ A) (ht : 0 < t) (hξ : 0 < ξ)
    (hdξ : (Fintype.card X : ℝ) * ξ ≤ 1 / 2)
    {y : Y} (hallow : ∃ a : X, ξ ≤ π a ∧ 0 < W.prob a y) :
    Real.log (∑ a : X, pruneDist π hξ (by linarith) a * W_hat W A hA t ξ a y) -
      Real.log (∑ a : X, π a * W.prob a y) ≤
        2 * (Fintype.card X : ℝ) * ξ + (Real.exp (-A) + t * ξ) / (ξ * W.minPos) := by
  have hdξ_lt : (Fintype.card X : ℝ) * ξ < 1 := by linarith
  have hm1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Y))
  let S := ∑ a : X, π a * W.prob a y
  obtain ⟨a₀, ha₀_pi, ha₀_w⟩ := hallow
  have hS_lo : ξ * W.minPos ≤ S :=
    le_trans (mul_le_mul ha₀_pi (W.minPos_le ha₀_w) W.minPos_pos.le (π.nonneg a₀))
      (Finset.single_le_sum (fun a _ => mul_nonneg (π.nonneg a) (W.nonneg a y)) (Finset.mem_univ a₀))
  have hS_pos : 0 < S := lt_of_lt_of_le (mul_pos hξ W.minPos_pos) hS_lo
  have hkept_ge : 1 - (Fintype.card X : ℝ) * ξ ≤ keptMass π ξ :=
    one_sub_card_mul_le_keptMass π hξ.le
  have hkept_pos : 0 < keptMass π ξ := lt_of_lt_of_le (by linarith) hkept_ge
  let S_hat := ∑ a : X, pruneDist π hξ hdξ_lt a * W_hat W A hA t ξ a y
  have hShat_pos : 0 < S_hat := by
    obtain ⟨a₁, ha₁⟩ := TrackA.simplex_exists_pos (pruneDist π hξ hdξ_lt)
    exact lt_of_lt_of_le (mul_pos ha₁ (W_hat_pos W A hA ht hξ a₁ y))
      (Finset.single_le_sum (fun a _ => mul_nonneg ((pruneDist π hξ hdξ_lt).nonneg a)
        (W_hat_pos W A hA ht hξ a y).le) (Finset.mem_univ a₁))
  have hpt : ∀ a : X, W_hat W A hA t ξ a y ≤ W.prob a y + (Real.exp (-A) + t * ξ) := by
    intro a
    unfold W_hat
    apply max_le
    · dsimp [DMC.smooth]
      have h1 : Real.exp (-A) / (Fintype.card Y : ℝ) ≤ Real.exp (-A) :=
        div_le_self (Real.exp_pos _).le hm1
      have h2 : 0 ≤ Real.exp (-A) * W.prob a y := mul_nonneg (Real.exp_pos _).le (W.nonneg a y)
      linarith [mul_pos ht hξ]
    · linarith [W.nonneg a y, Real.exp_pos (-A)]
  have hShat_le : S_hat ≤ (S / (1 - (Fintype.card X : ℝ) * ξ)) * (1 + (Real.exp (-A) + t * ξ) / S) := by
    have h1 : S_hat ≤ S / keptMass π ξ + (Real.exp (-A) + t * ξ) := by
      calc S_hat ≤ ∑ a : X, pruneDist π hξ hdξ_lt a * (W.prob a y + (Real.exp (-A) + t * ξ)) :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hpt a) ((pruneDist π hξ hdξ_lt).nonneg a))
        _ = (∑ a : X, pruneDist π hξ hdξ_lt a * W.prob a y) + (Real.exp (-A) + t * ξ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (pruneDist π hξ hdξ_lt).sum_eq_one, one_mul]
        _ ≤ (∑ a : X, (π a / keptMass π ξ) * W.prob a y) + (Real.exp (-A) + t * ξ) :=
            add_le_add (Finset.sum_le_sum (fun a _ =>
              mul_le_mul_of_nonneg_right (pruneDist_le_div π hξ hdξ_lt a) (W.nonneg a y))) le_rfl
        _ = S / keptMass π ξ + (Real.exp (-A) + t * ξ) := by
            congr 1; dsimp [S]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; ring
    have h2 : S / keptMass π ξ ≤ S / (1 - (Fintype.card X : ℝ) * ξ) :=
      div_le_div_of_nonneg_left hS_pos.le (by linarith) hkept_ge
    have h3 : Real.exp (-A) + t * ξ ≤ (Real.exp (-A) + t * ξ) / (1 - (Fintype.card X : ℝ) * ξ) := by
      have hnn : 0 ≤ Real.exp (-A) + t * ξ := by positivity
      have hd0 : 0 ≤ (Fintype.card X : ℝ) * ξ := by positivity
      exact le_div_self hnn (by linarith) (by linarith)
    have h4 : S / (1 - (Fintype.card X : ℝ) * ξ) + (Real.exp (-A) + t * ξ) / (1 - (Fintype.card X : ℝ) * ξ) =
        (S / (1 - (Fintype.card X : ℝ) * ξ)) * (1 + (Real.exp (-A) + t * ξ) / S) := by
      field_simp [hS_pos.ne', (show 1 - (Fintype.card X : ℝ) * ξ ≠ 0 by linarith)]
    linarith
  have hden_pos : 0 < 1 - (Fintype.card X : ℝ) * ξ := by linarith
  have h1p_pos : 0 < 1 + (Real.exp (-A) + t * ξ) / S := by positivity
  have hlog := Real.log_le_log hShat_pos hShat_le
  rw [Real.log_mul (div_pos hS_pos hden_pos).ne' h1p_pos.ne',
    Real.log_div hS_pos.ne' hden_pos.ne'] at hlog
  have hlog1p := Real.log_le_sub_one_of_pos h1p_pos
  have hlog_sub := log_one_sub_le (show 0 ≤ (Fintype.card X : ℝ) * ξ by positivity) hdξ
  have hdiv : (Real.exp (-A) + t * ξ) / S ≤ (Real.exp (-A) + t * ξ) / (ξ * W.minPos) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hξ W.minPos_pos) hS_lo
  linarith

/-! ### 4. All 5 Unified DF Eq. (1) Single-Step Drift/Entropy Inequalities -/

/-- Helper: general non-hidden-row DF Eq. (1) template reducing step drift + entropy difference
    to pointwise score difference + conditioning + entropy conditioning. -/
private lemma df_step_nonhidden_template {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (pi_hid : Simplex X) (Q : X → Simplex Y) (allow : Finset Y)
    {δ B_lo Δ_pt : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 3) (hB : 0 ≤ B_lo) (hΔ : 0 ≤ Δ_pt)
    (l_virt : Y → ℝ) (l_real : Y → ℝ)
    (hlv_np : ∀ y, l_virt y ≤ 0)
    (hlr_lo : ∀ y ∈ allow, -B_lo ≤ l_real y)
    (hdiff : ∀ y ∈ allow, l_virt y - l_real y ≤ Δ_pt) :
    let go : X → Bool := fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ δ)
    let p_go := goProb pi_hid go
    let hcond : ∀ a, go a = true → 0 < ∑ y ∈ allow, Q a y := fun a ha => by
      have hbad : ∑ y ∈ allowᶜ, Q a y ≤ δ := of_decide_eq_true ha
      have hsum : (∑ y ∈ allow, Q a y) + (∑ y ∈ allowᶜ, Q a y) = 1 := by
        rw [Finset.sum_add_sum_compl, (Q a).sum_eq_one]
      linarith
    let Qs' : X → Simplex Y := fun a =>
      if h : go a = true then condDist (Q a) allow (hcond a h) else Simplex.uniform
    let realTerm : ℝ :=
      if hp : 0 < p_go then
        let Qbar := condQbar pi_hid go Qs' hp
        p_go * ((∑ y : Y, Qbar y * l_real y) + entropy Qbar)
      else 0
    (∑ a : X, pi_hid a * ((∑ y : Y, Q a y * l_virt y) + entropy (Q a))) - realTerm ≤
      (Δ_pt + δ * B_lo + δ * Real.log (1 / δ) + δ + δ * Real.log (Fintype.card Y : ℝ)) +
        Real.log (Fintype.card Y : ℝ) * (1 - p_go) := by
  dsimp only
  let go : X → Bool := fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ δ)
  let p_go := goProb pi_hid go
  have hcond : ∀ a, go a = true → 0 < ∑ y ∈ allow, Q a y := fun a ha => by
    have hbad : ∑ y ∈ allowᶜ, Q a y ≤ δ := of_decide_eq_true ha
    have hsum : (∑ y ∈ allow, Q a y) + (∑ y ∈ allowᶜ, Q a y) = 1 := by
      rw [Finset.sum_add_sum_compl, (Q a).sum_eq_one]
    linarith
  let Qs' : X → Simplex Y := fun a =>
    if h : go a = true then condDist (Q a) allow (hcond a h) else Simplex.uniform
  have hp_le : p_go ≤ 1 := goProb_le_one pi_hid go
  have hlogm_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hδlog_nn : 0 ≤ δ * Real.log (1 / δ) := by
    rcases eq_or_lt_of_le hδ0 with rfl | hδp
    · simp
    · exact mul_nonneg hδp.le (Real.log_nonneg ((one_le_div hδp).mpr (by linarith)))
  have herr_nn : 0 ≤ Δ_pt + δ * B_lo + δ * Real.log (1 / δ) + δ + δ * Real.log (Fintype.card Y : ℝ) :=
    by nlinarith [mul_nonneg hδ0 hB, mul_nonneg hδ0 hlogm_nn]
  -- Split LHS into `go a = true` and `go a = false`.
  have hpause : ∀ a : X, go a = false →
      (∑ y : Y, Q a y * l_virt y) + entropy (Q a) ≤ Real.log (Fintype.card Y : ℝ) := by
    intro a _
    have h1 : ∑ y : Y, Q a y * l_virt y ≤ 0 :=
      Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos ((Q a).nonneg y) (hlv_np y))
    linarith [entropy_le_log_card (Q a)]
  have hgo_step : ∀ a : X, (ha : go a = true) →
      (∑ y : Y, Q a y * l_virt y) + entropy (Q a) ≤
        (∑ y : Y, Qs' a y * l_real y) + entropy (Qs' a) +
          (Δ_pt + δ * B_lo + δ * Real.log (1 / δ) + δ + δ * Real.log (Fintype.card Y : ℝ)) := by
    intro a ha
    have hbad : ∑ y ∈ allowᶜ, Q a y ≤ δ := of_decide_eq_true ha
    have hQa'_eq : Qs' a = condDist (Q a) allow (hcond a ha) := by dsimp [Qs']; simp [ha]
    rw [hQa'_eq]
    have hent := entropy_le_condDist (Q a) allow hδ1 hbad (hcond a ha)
    have hscore : ∑ y : Y, Q a y * l_virt y ≤
        ∑ y : Y, condDist (Q a) allow (hcond a ha) y * l_real y + Δ_pt + δ * B_lo := by
      -- Since `l_virt ≤ 0`, drop `allowᶜ`, bound `l_virt ≤ l_real + Δ_pt` on `allow`, then condition.
      have h1 : ∑ y : Y, Q a y * l_virt y ≤ ∑ y ∈ allow, Q a y * l_virt y := by
        rw [← Finset.sum_add_sum_compl allow (fun y => Q a y * l_virt y)]
        have hcompl : ∑ y ∈ allowᶜ, Q a y * l_virt y ≤ 0 :=
          Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos ((Q a).nonneg y) (hlv_np y))
        linarith
      have h2 : ∑ y ∈ allow, Q a y * l_virt y ≤
          ∑ y ∈ allow, Q a y * (l_real y + Δ_pt) :=
        Finset.sum_le_sum (fun y hy => mul_le_mul_of_nonneg_left (by linarith [hdiff y hy]) ((Q a).nonneg y))
      have h3 : ∑ y ∈ allow, Q a y * (l_real y + Δ_pt) ≤
          (∑ y ∈ allow, Q a y * l_real y) + Δ_pt := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hsum_le : ∑ y ∈ allow, Q a y ≤ 1 := by
          calc ∑ y ∈ allow, Q a y ≤ ∑ y : Y, Q a y :=
                Finset.sum_le_univ_sum_of_nonneg (fun y => (Q a).nonneg y)
            _ = 1 := (Q a).sum_eq_one
        nlinarith
      have h4 : ∑ y ∈ allow, Q a y * l_real y ≤
          ∑ y : Y, condDist (Q a) allow (hcond a ha) y * l_real y + δ * B_lo := by
        -- Direct identity: `∑_{allow} Q y * l_real y = p_ok * ∑ Q' y * l_real y`.
        let p_ok := ∑ y ∈ allow, Q a y
        have hp_pos : 0 < p_ok := hcond a ha
        have hok_eq : ∑ y ∈ allow, Q a y * l_real y =
            p_ok * ∑ y : Y, condDist (Q a) allow (hcond a ha) y * l_real y := by
          rw [Finset.mul_sum]
          have hz : ∑ y : Y, p_ok * (condDist (Q a) allow (hcond a ha) y * l_real y) =
              ∑ y ∈ allow, p_ok * (condDist (Q a) allow (hcond a ha) y * l_real y) := by
            symm; apply Finset.sum_subset (Finset.subset_univ allow)
            intro y _ hy; dsimp [condDist]; simp [hy]
          rw [hz]; apply Finset.sum_congr rfl; intro y hy
          dsimp [condDist]; simp only [hy, ↓reduceIte]
          change Q a y * l_real y = p_ok * (Q a y / p_ok * l_real y)
          field_simp [hp_pos.ne']
        have hlo : -B_lo ≤ ∑ y : Y, condDist (Q a) allow (hcond a ha) y * l_real y := by
          calc -B_lo = ∑ y : Y, condDist (Q a) allow (hcond a ha) y * (-B_lo) := by
                rw [← Finset.sum_mul, (condDist (Q a) allow (hcond a ha)).sum_eq_one, one_mul]
            _ ≤ ∑ y : Y, condDist (Q a) allow (hcond a ha) y * l_real y := by
                apply Finset.sum_le_sum; intro y _
                by_cases hy : y ∈ allow
                · exact mul_le_mul_of_nonneg_left (hlr_lo y hy) ((condDist (Q a) allow (hcond a ha)).nonneg y)
                · dsimp [condDist]; simp [hy]
        have hq_bad_eq : 1 - p_ok = ∑ y ∈ allowᶜ, Q a y := by
          have := Finset.sum_add_sum_compl allow (fun y => Q a y)
          rw [(Q a).sum_eq_one] at this; linarith
        have hq0 : 0 ≤ 1 - p_ok := by
          rw [hq_bad_eq]; exact Finset.sum_nonneg (fun y _ => (Q a).nonneg y)
        rw [hok_eq]; nlinarith
      linarith
    linarith
  split_ifs with hp
  · let ν := condNu pi_hid go hp
    let Qbar := condQbar pi_hid go Qs' hp
    have hp_pos : 0 < p_go := hp
    have hconc : ∑ i : X, ν i * entropy (Qs' i) ≤ entropy Qbar := sum_entropy_le_entropy_avg ν Qs'
    have havg_score : ∑ a : X, ν a * ∑ y : Y, Qs' a y * l_real y = ∑ y : Y, Qbar y * l_real y := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      dsimp [Qbar, condQbar, avgSimplex]
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
    have hsum_all : ∑ a : X, pi_hid a * ((∑ y : Y, Q a y * l_virt y) + entropy (Q a)) ≤
        p_go * ((∑ a : X, ν a * ((∑ y : Y, Qs' a y * l_real y) + entropy (Qs' a))) +
          (Δ_pt + δ * B_lo + δ * Real.log (1 / δ) + δ + δ * Real.log (Fintype.card Y : ℝ))) +
        Real.log (Fintype.card Y : ℝ) * (1 - p_go) := by
      have hterm : ∀ a : X, pi_hid a * ((∑ y : Y, Q a y * l_virt y) + entropy (Q a)) ≤
          (if go a = true then
            pi_hid a * ((∑ y : Y, Qs' a y * l_real y) + entropy (Qs' a) +
              (Δ_pt + δ * B_lo + δ * Real.log (1 / δ) + δ + δ * Real.log (Fintype.card Y : ℝ)))
           else pi_hid a * Real.log (Fintype.card Y : ℝ)) := by
        intro a
        cases hga : go a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hpause a hga) (pi_hid.nonneg a)
        · simp only [↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hgo_step a hga) (pi_hid.nonneg a)
      refine (Finset.sum_le_sum (fun a _ => hterm a)).trans (le_of_eq ?_)
      have hsplit_rhs : ∀ a : X,
          (if go a = true then
            pi_hid a * ((∑ y : Y, Qs' a y * l_real y) + entropy (Qs' a) +
              (Δ_pt + δ * B_lo + δ * Real.log (1 / δ) + δ + δ * Real.log (Fintype.card Y : ℝ)))
           else pi_hid a * Real.log (Fintype.card Y : ℝ)) =
          p_go * (ν a * ((∑ y : Y, Qs' a y * l_real y) + entropy (Qs' a))) +
          (if go a = true then pi_hid a else 0) *
            (Δ_pt + δ * B_lo + δ * Real.log (1 / δ) + δ + δ * Real.log (Fintype.card Y : ℝ)) +
          (if go a = true then 0 else pi_hid a) * Real.log (Fintype.card Y : ℝ) := by
        intro a
        dsimp [ν, condNu]
        split_ifs with hg
        · change _ = p_go * (pi_hid a / p_go * _) + _ + _
          field_simp [hp_pos.ne']; ring
        · ring
      simp_rw [hsplit_rhs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have h1mp : (∑ a : X, if go a = true then (0 : ℝ) else pi_hid a) = 1 - p_go := by
        have htot : p_go + (∑ a : X, if go a = true then (0 : ℝ) else pi_hid a) = 1 := by
          dsimp [p_go, goProb]; rw [← Finset.sum_add_distrib]
          have h1 : ∀ a : X, (if go a = true then pi_hid a else 0) +
              (if go a = true then 0 else pi_hid a) = pi_hid a := fun a => by split_ifs <;> ring
          simp_rw [h1, pi_hid.sum_eq_one]
        linarith
      rw [h1mp]; change _ + p_go * _ + _ = _; ring
    have hnu_sum : ∑ a : X, ν a * ((∑ y : Y, Qs' a y * l_real y) + entropy (Qs' a)) ≤
        (∑ y : Y, Qbar y * l_real y) + entropy Qbar := by
      simp_rw [mul_add, Finset.sum_add_distrib, havg_score]
      linarith
    change (∑ a : X, pi_hid a * ((∑ y : Y, Q a y * l_virt y) + entropy (Q a))) -
      p_go * ((∑ y : Y, Qbar y * l_real y) + entropy Qbar) ≤ _
    nlinarith
  · -- Case `p_go = 0`: every `a` with `pi_hid a > 0` pauses (`go a = false`).
    have hp0 : p_go = 0 := le_antisymm (not_lt.mp hp) (goProb_nonneg pi_hid go)
    have hterm : ∀ a : X, pi_hid a * ((∑ y : Y, Q a y * l_virt y) + entropy (Q a)) ≤
        pi_hid a * Real.log (Fintype.card Y : ℝ) := by
      intro a
      cases hga : go a
      · exact mul_le_mul_of_nonneg_left (hpause a hga) (pi_hid.nonneg a)
      · have hpa0 : pi_hid a = 0 := by
          have hle := Finset.single_le_sum (f := fun b : X => if go b = true then pi_hid b else 0)
            (fun b _ => by split_ifs <;> [exact pi_hid.nonneg b; exact le_rfl]) (Finset.mem_univ a)
          simp only [hga, ↓reduceIte] at hle
          change pi_hid a ≤ p_go at hle
          exact le_antisymm (by linarith) (pi_hid.nonneg a)
        simp [hpa0]
    calc (∑ a : X, pi_hid a * ((∑ y : Y, Q a y * l_virt y) + entropy (Q a))) - 0
        ≤ ∑ a : X, pi_hid a * Real.log (Fintype.card Y : ℝ) := by
          rw [sub_zero]; exact Finset.sum_le_sum (fun a _ => hterm a)
      _ = Real.log (Fintype.card Y : ℝ) * (1 - p_go) := by
          rw [← Finset.sum_mul, pi_hid.sum_eq_one, hp0]; ring
      _ ≤ _ := by linarith

/-- Helper: `δ * ln(1/δ) + δ + δ * ln |Y| ≤ 3 * t` for any `0 < δ ≤ t^2` (using RT-3!). -/
private lemma ent_cond_err_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ p.t ^ 2) :
    δ * Real.log (1 / δ) + δ + δ * Real.log (Fintype.card Y : ℝ) ≤ 3 * p.t := by
  have ht2_le : p.t ^ 2 ≤ 1 / 3 := by
    have := p.t_le_inv_100; nlinarith [p.ht_pos]
  have h1 : δ * Real.log (1 / δ) ≤ p.t ^ 2 * Real.log (1 / p.t ^ 2) :=
    mul_log_inv_mono hδ0 hδ ht2_le
  have hlog2 : p.t ^ 2 * Real.log (1 / p.t ^ 2) = 2 * p.t ^ 2 * Real.log (1 / p.t) := by
    rw [one_div, one_div, Real.log_inv, Real.log_pow, Real.log_inv]; ring
  have h13 := thirteen_mul_sq_log_le p.ht_pos p.t_le_inv_100
  have hlog_nn : 0 ≤ p.t ^ 2 * Real.log (1 / p.t) :=
    mul_nonneg (sq_nonneg _) (Real.log_nonneg ((one_le_div p.ht_pos).mpr p.t_le_one))
  have hpart1 : δ * Real.log (1 / δ) ≤ p.t := by linarith
  have hpart2 : δ ≤ p.t := hδ.trans (by nlinarith [p.ht_pos, p.t_le_one])
  have hpart3 : δ * Real.log (Fintype.card Y : ℝ) ≤ p.t := by
    have hlogm_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    calc δ * Real.log (Fintype.card Y : ℝ)
        ≤ p.t ^ 2 * p.C := mul_le_mul hδ p.log_m_le_C hlogm_nn (sq_nonneg _)
      _ = (p.C * p.t) * p.t := by ring
      _ ≤ 1 * p.t := mul_le_mul_of_nonneg_right p.C_mul_t_le_one p.ht_pos.le
      _ = p.t := one_mul _
  linarith

/-- **DF Eq. (1) Case 1**: Ordinary-segment rank cloud (`δ = ξ = t^{12}`, `π_virt = pruneDist π ξ`). -/
theorem df_step_ordinary_rank_cloud {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R)
    (pi_hid π : Simplex X) (Q : X → Simplex Y) (allow : Finset Y)
    {q : ℝ} (hq1 : 1 ≤ q) (hqP : q ≤ p.P)
    (hallow : ∀ y ∈ allow, ∃ a : X, p.ξ ≤ π a ∧ 0 < W.prob a y) :
    let go : X → Bool := fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ p.ξ)
    let p_go := goProb pi_hid go
    let hcond : ∀ a, go a = true → 0 < ∑ y ∈ allow, Q a y := fun a ha => by
      have hbad : ∑ y ∈ allowᶜ, Q a y ≤ p.ξ := of_decide_eq_true ha
      have hsum : (∑ y ∈ allow, Q a y) + (∑ y ∈ allowᶜ, Q a y) = 1 := by
        rw [Finset.sum_add_sum_compl, (Q a).sum_eq_one]
      have hξ_le : p.ξ ≤ 1 / 3 := by
        unfold TrackBParams.ξ; exact (p.pow_le_t (by omega)).trans (p.t_le_inv_100.trans (by norm_num))
      linarith
    let Qs' : X → Simplex Y := fun a =>
      if h : go a = true then condDist (Q a) allow (hcond a h) else Simplex.uniform
    let realTerm : ℝ :=
      if hp : 0 < p_go then
        let Qbar := condQbar pi_hid go Qs' hp
        p_go * ((∑ y : Y, Qbar y * TrackA.ell W π q y) + entropy Qbar)
      else 0
    let π_virt := pruneDist π p.ξ_pos (by linarith [p.d_mul_ξ_le_half])
    (∑ a : X, pi_hid a * (TrackA.f_price (W.smooth p.A p.A_nonneg) π_virt (Q a) q + entropy (Q a))) -
        realTerm ≤
      50 * p.C ^ 2 * p.t + (1 + Real.log (Fintype.card Y : ℝ)) * (1 - p_go) := by
  dsimp only
  have hξ_le_t2 : p.ξ ≤ p.t ^ 2 := by
    unfold TrackBParams.ξ; exact p.pow_le_pow_of_ge (by omega)
  have hξ_le_third : p.ξ ≤ 1 / 3 := by
    have := p.t_le_inv_100; nlinarith [p.ht_pos, hξ_le_t2]
  have hξ1 : p.ξ ≤ 1 := hξ_le_third.trans (by norm_num)
  let π_virt := pruneDist π p.ξ_pos (by linarith [p.d_mul_ξ_le_half])
  have htmp := df_step_nonhidden_template pi_hid Q allow p.ξ_pos.le hξ_le_third p.J_nonneg
    (by have := p.P_pos; have := p.ξ_pos; positivity :
      0 ≤ 2 * p.P * (Fintype.card X : ℝ) * p.ξ + p.P * Real.exp (W.L - p.A / p.P) / p.ξ)
    (fun y => TrackA.ell (W.smooth p.A p.A_nonneg) π_virt q y)
    (fun y => TrackA.ell W π q y)
    (fun y => (TrackA.ell_bounds (W.smooth p.A p.A_nonneg) (W.smooth_isStrictlyPositive p.A p.A_nonneg)
      π_virt (lt_of_lt_of_le zero_lt_one hq1) y).2)
    (fun y hy => (ell_bounds_of_retained W π p.ξ_pos hξ1 hq1 hqP (hallow y hy)).1)
    (fun y hy => ell_smooth_prune_sub_le W π p.A_nonneg p.ξ_pos p.d_mul_ξ_le_half hq1 hqP (hallow y hy))
  dsimp only at htmp
  have h1 : 2 * p.P * (Fintype.card X : ℝ) * p.ξ ≤ 2 * p.C * p.t := by
    have heq : 2 * p.P * (Fintype.card X : ℝ) * p.ξ = 2 * (Fintype.card X : ℝ) * p.t ^ 4 := by
      unfold TrackBParams.P TrackBParams.ξ; field_simp [p.ht_pos.ne']
    rw [heq]
    have ht4 : p.t ^ 4 ≤ p.t := p.pow_le_t (by omega)
    nlinarith [p.d_le_C, p.ht_pos]
  have h2 := p.P_mul_exp_L_sub_A_div_P_div_ξ_le_t
  have h3 : p.ξ * p.J ≤ 20 * p.C * p.t := by
    calc p.ξ * p.J ≤ p.t ^ 12 * (20 * p.C / p.t ^ 9) := mul_le_mul_of_nonneg_left p.J_le p.ξ_pos.le
      _ = 20 * p.C * p.t ^ 3 := by field_simp [p.ht_pos.ne']
      _ ≤ 20 * p.C * p.t := by
          have ht3 : p.t ^ 3 ≤ p.t := p.pow_le_t (by omega)
          nlinarith [p.C_pos]
  have h4 := ent_cond_err_le p p.ξ_pos.le hξ_le_t2
  have h1mp : 0 ≤ 1 - goProb pi_hid (fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ p.ξ)) :=
    sub_nonneg.mpr (goProb_le_one _ _)
  have hC1 : p.C ≤ p.C ^ 2 := by nlinarith [p.C_ge_103]
  have hC_ge1 : 1 ≤ p.C ^ 2 := by nlinarith [p.C_ge_103]
  unfold TrackA.f_price
  nlinarith [p.ht_pos]

/-- **DF Eq. (1) Case 2**: Averaged-segment rank cloud (`δ = t^2`, `π_virt = mixUnifDist (pruneDist π ξ) t`,
    `allow ⊆ commonCols W`). -/
theorem df_step_averaged_rank_cloud {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R)
    (pi_hid π : Simplex X) (Q : X → Simplex Y) (allow : Finset Y)
    {q : ℝ} (hq1 : 1 ≤ q)
    (hallow : ∀ y ∈ allow, y ∈ commonCols W) :
    let go : X → Bool := fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ p.t ^ 2)
    let p_go := goProb pi_hid go
    let hcond : ∀ a, go a = true → 0 < ∑ y ∈ allow, Q a y := fun a ha => by
      have hbad : ∑ y ∈ allowᶜ, Q a y ≤ p.t ^ 2 := of_decide_eq_true ha
      have hsum : (∑ y ∈ allow, Q a y) + (∑ y ∈ allowᶜ, Q a y) = 1 := by
        rw [Finset.sum_add_sum_compl, (Q a).sum_eq_one]
      have := p.t_le_inv_100; nlinarith [p.ht_pos]
    let Qs' : X → Simplex Y := fun a =>
      if h : go a = true then condDist (Q a) allow (hcond a h) else Simplex.uniform
    let realTerm : ℝ :=
      if hp : 0 < p_go then
        let Qbar := condQbar pi_hid go Qs' hp
        p_go * ((∑ y : Y, Qbar y * TrackA.ell W π q y) + entropy Qbar)
      else 0
    let π_virt := mixUnifDist (pruneDist π p.ξ_pos (by linarith [p.d_mul_ξ_le_half])) p.ht_pos.le p.t_le_one
    (∑ a : X, pi_hid a * (TrackA.f_price (W.smooth p.A p.A_nonneg) π_virt (Q a) q + entropy (Q a))) -
        realTerm ≤
      50 * p.C ^ 2 * p.t + (1 + Real.log (Fintype.card Y : ℝ)) * (1 - p_go) := by
  dsimp only
  have ht2_le_third : p.t ^ 2 ≤ 1 / 3 := by have := p.t_le_inv_100; nlinarith [p.ht_pos]
  let π_tilde := pruneDist π p.ξ_pos (by linarith [p.d_mul_ξ_le_half])
  let π_virt := mixUnifDist π_tilde p.ht_pos.le p.t_le_one
  have hl1 : ∑ a : X, |π_virt a - π a| ≤ 2 * (Fintype.card X : ℝ) * p.ξ + 2 * p.t := by
    calc ∑ a : X, |π_virt a - π a|
        ≤ ∑ a : X, (|π_virt a - π_tilde a| + |π_tilde a - π a|) :=
          Finset.sum_le_sum (fun a _ => abs_sub_le _ _ _)
      _ = (∑ a : X, |π_virt a - π_tilde a|) + (∑ a : X, |π_tilde a - π a|) := Finset.sum_add_distrib
      _ ≤ 2 * p.t + 2 * (Fintype.card X : ℝ) * p.ξ :=
          add_le_add (l1_mixUnifDist_sub π_tilde p.ht_pos.le p.t_le_one)
            (l1_pruneDist_sub π p.ξ_pos (by linarith [p.d_mul_ξ_le_half]))
      _ = 2 * (Fintype.card X : ℝ) * p.ξ + 2 * p.t := by ring
  let Δ_pt := Real.exp (-p.A) / W.minPos + (W.L / W.minPos) * (2 * (Fintype.card X : ℝ) * p.ξ + 2 * p.t)
  have hΔ_nn : 0 ≤ Δ_pt := by
    have := W.L_nonneg; have := W.minPos_pos; have := p.ht_pos; have := p.ξ_pos; positivity
  have htmp := df_step_nonhidden_template pi_hid Q allow (sq_nonneg p.t) ht2_le_third W.L_nonneg hΔ_nn
    (fun y => TrackA.ell (W.smooth p.A p.A_nonneg) π_virt q y)
    (fun y => TrackA.ell W π q y)
    (fun y => (TrackA.ell_bounds (W.smooth p.A p.A_nonneg) (W.smooth_isStrictlyPositive p.A p.A_nonneg)
      π_virt (lt_of_lt_of_le zero_lt_one hq1) y).2)
    (fun y hy => (ell_bounds_of_common W π (lt_of_lt_of_le zero_lt_one hq1) (hallow y hy)).1)
    (fun y hy => by
      have h1 := ell_smooth_sub_le_of_common W π_virt p.A_nonneg (lt_of_lt_of_le zero_lt_one hq1) (hallow y hy)
      have h2 := (abs_le.mp (abs_ell_sub_pi_le_of_common W π_virt π hq1 (hallow y hy))).2
      have h3 := mul_le_mul_of_nonneg_left hl1 (div_nonneg W.L_nonneg W.minPos_pos.le)
      dsimp [Δ_pt]; linarith)
  dsimp only at htmp
  have h1 := p.exp_neg_A_div_minPos_le_t
  have hdξ_le : 2 * (Fintype.card X : ℝ) * p.ξ ≤ 2 * p.t := by
    unfold TrackBParams.ξ
    have h1' : (Fintype.card X : ℝ) * p.t ^ 12 ≤ (p.C * p.t) * p.t ^ 11 := by
      have := mul_le_mul_of_nonneg_right p.d_le_C (pow_nonneg p.ht_pos.le 12)
      linarith [show p.C * p.t ^ 12 = (p.C * p.t) * p.t ^ 11 by ring]
    have ht11 : p.t ^ 11 ≤ p.t := p.pow_le_t (by omega)
    nlinarith [p.C_mul_t_le_one, pow_nonneg p.ht_pos.le 11]
  have h2 : (W.L / W.minPos) * (2 * (Fintype.card X : ℝ) * p.ξ + 2 * p.t) ≤ p.C ^ 2 * p.t := by
    have hl := p.L_div_minPos_le_quarter_C_sq
    have hnn : 0 ≤ W.L / W.minPos := div_nonneg W.L_nonneg W.minPos_pos.le
    nlinarith [p.ht_pos]
  have h3 : p.t ^ 2 * W.L ≤ p.t := by
    have : p.t ^ 2 * W.L ≤ (p.C * p.t) * p.t := by
      have := mul_le_mul_of_nonneg_left p.L_le_C (sq_nonneg p.t); linarith
    nlinarith [p.C_mul_t_le_one, p.ht_pos]
  have h4 := ent_cond_err_le p (sq_nonneg p.t) le_rfl
  have h1mp : 0 ≤ 1 - goProb pi_hid (fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ p.t ^ 2)) :=
    sub_nonneg.mpr (goProb_le_one _ _)
  have hC_ge1 : 1 ≤ p.C ^ 2 := by nlinarith [p.C_ge_103]
  unfold TrackA.f_price
  nlinarith [p.ht_pos]

/-- **DF Eq. (1) Case 3**: Averaged-segment average cloud (`δ = t^2`, `q = P`,
    `π_virt = mixUnifDist π t`, `allow ⊆ commonCols W`, reusing `TrackA.ell_var_bound`!). -/
theorem df_step_averaged_avg_cloud {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R)
    (pi_hid π : Simplex X) (Q : X → Simplex Y) (allow : Finset Y)
    (hallow : ∀ y ∈ allow, y ∈ commonCols W) :
    let go : X → Bool := fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ p.t ^ 2)
    let p_go := goProb pi_hid go
    let hcond : ∀ a, go a = true → 0 < ∑ y ∈ allow, Q a y := fun a ha => by
      have hbad : ∑ y ∈ allowᶜ, Q a y ≤ p.t ^ 2 := of_decide_eq_true ha
      have hsum : (∑ y ∈ allow, Q a y) + (∑ y ∈ allowᶜ, Q a y) = 1 := by
        rw [Finset.sum_add_sum_compl, (Q a).sum_eq_one]
      have := p.t_le_inv_100; nlinarith [p.ht_pos]
    let Qs' : X → Simplex Y := fun a =>
      if h : go a = true then condDist (Q a) allow (hcond a h) else Simplex.uniform
    let realTerm : ℝ :=
      if hp : 0 < p_go then
        let Qbar := condQbar pi_hid go Qs' hp
        p_go * ((∑ y : Y, Qbar y * TrackA.ell_inf W π y) + entropy Qbar)
      else 0
    let π_virt := mixUnifDist π p.ht_pos.le p.t_le_one
    (∑ a : X, pi_hid a * (TrackA.f_price (W.smooth p.A p.A_nonneg) π_virt (Q a) p.P + entropy (Q a))) -
        realTerm ≤
      50 * p.C ^ 2 * p.t + (1 + Real.log (Fintype.card Y : ℝ)) * (1 - p_go) := by
  dsimp only
  have ht2_le_third : p.t ^ 2 ≤ 1 / 3 := by have := p.t_le_inv_100; nlinarith [p.ht_pos]
  let π_virt := mixUnifDist π p.ht_pos.le p.t_le_one
  let Δ_pt := Real.exp (-p.A) / W.minPos + (W.L / W.minPos) * (2 * p.t) + W.L ^ 2 / (2 * p.P)
  have hΔ_nn : 0 ≤ Δ_pt := by
    have := W.L_nonneg; have := W.minPos_pos; have := p.ht_pos; have := p.P_pos; positivity
  have htmp := df_step_nonhidden_template pi_hid Q allow (sq_nonneg p.t) ht2_le_third W.L_nonneg hΔ_nn
    (fun y => TrackA.ell (W.smooth p.A p.A_nonneg) π_virt p.P y)
    (fun y => TrackA.ell_inf W π y)
    (fun y => (TrackA.ell_bounds (W.smooth p.A p.A_nonneg) (W.smooth_isStrictlyPositive p.A p.A_nonneg)
      π_virt p.P_pos y).2)
    (fun y hy => (ell_inf_bounds_of_common W π (hallow y hy)).1)
    (fun y hy => by
      have h1 := ell_smooth_sub_le_of_common W π_virt p.A_nonneg p.P_pos (hallow y hy)
      have h2 := (abs_le.mp (abs_ell_sub_pi_le_of_common W π_virt π p.P_ge_one (hallow y hy))).2
      have h3 := mul_le_mul_of_nonneg_left (l1_mixUnifDist_sub π p.ht_pos.le p.t_le_one)
        (div_nonneg W.L_nonneg W.minPos_pos.le)
      have h4 := ell_sub_ell_inf_le_of_common W π p.P_pos (hallow y hy)
      dsimp [Δ_pt]; linarith)
  dsimp only at htmp
  have h1 := p.exp_neg_A_div_minPos_le_t
  have h2 : (W.L / W.minPos) * (2 * p.t) ≤ p.C ^ 2 * p.t := by
    nlinarith [p.L_div_minPos_le_quarter_C_sq, p.ht_pos]
  have h3 : W.L ^ 2 / (2 * p.P) ≤ p.C ^ 2 * p.t := by
    have hL2 : W.L ^ 2 ≤ p.C ^ 2 := pow_le_pow_left₀ W.L_nonneg p.L_le_C 2
    have hdiv : W.L ^ 2 / (2 * p.P) = W.L ^ 2 * (p.t ^ 8 / 2) := by
      unfold TrackBParams.P; field_simp [p.ht_pos.ne']
    rw [hdiv]
    have ht8 : p.t ^ 8 ≤ p.t := p.pow_le_t (by omega)
    nlinarith [sq_nonneg W.L, p.ht_pos]
  have h4 : p.t ^ 2 * W.L ≤ p.t := by
    have : p.t ^ 2 * W.L ≤ (p.C * p.t) * p.t := by
      have := mul_le_mul_of_nonneg_left p.L_le_C (sq_nonneg p.t); linarith
    nlinarith [p.C_mul_t_le_one, p.ht_pos]
  have h5 := ent_cond_err_le p (sq_nonneg p.t) le_rfl
  have h1mp : 0 ≤ 1 - goProb pi_hid (fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ p.t ^ 2)) :=
    sub_nonneg.mpr (goProb_le_one _ _)
  have hC_ge1 : 1 ≤ p.C ^ 2 := by nlinarith [p.C_ge_103]
  unfold TrackA.f_price
  nlinarith [p.ht_pos]

/-- **DF Eq. (1) Case 4**: Direct atom (both ordinary `δ = ξ` and averaged `δ = t^2`, both
    unmodified `a_virt = a_true` and modified `a_virt ≠ a_true` paying `+ W.L`). -/
theorem df_step_direct_atom {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R)
    (pi_hid : Simplex X) (Q : X → Simplex Y) (allow : Finset Y)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ p.t ^ 2)
    (a_true a_virt : X) (hallow : ∀ y ∈ allow, 0 < W.prob a_true y) :
    let go : X → Bool := fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ δ)
    let p_go := goProb pi_hid go
    let hcond : ∀ a, go a = true → 0 < ∑ y ∈ allow, Q a y := fun a ha => by
      have hbad : ∑ y ∈ allowᶜ, Q a y ≤ δ := of_decide_eq_true ha
      have hsum : (∑ y ∈ allow, Q a y) + (∑ y ∈ allowᶜ, Q a y) = 1 := by
        rw [Finset.sum_add_sum_compl, (Q a).sum_eq_one]
      have := p.t_le_inv_100; nlinarith [p.ht_pos]
    let Qs' : X → Simplex Y := fun a =>
      if h : go a = true then condDist (Q a) allow (hcond a h) else Simplex.uniform
    let realTerm : ℝ :=
      if hp : 0 < p_go then
        let Qbar := condQbar pi_hid go Qs' hp
        p_go * ((∑ y : Y, Qbar y * Real.log (W.prob a_true y)) + entropy Qbar)
      else 0
    (∑ a : X, pi_hid a * ((∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a_virt y)) +
        entropy (Q a))) - realTerm ≤
      50 * p.C ^ 2 * p.t + (1 + Real.log (Fintype.card Y : ℝ)) * (1 - p_go) +
        (if a_virt = a_true then 0 else W.L) := by
  classical
  dsimp only
  have hδ_third : δ ≤ 1 / 3 := hδ.trans (by have := p.t_le_inv_100; nlinarith [p.ht_pos])
  let Δ_pt := if a_virt = a_true then Real.exp (-p.A) / W.minPos else W.L
  have hΔ_nn : 0 ≤ Δ_pt := by
    dsimp [Δ_pt]; split_ifs
    · exact div_nonneg (Real.exp_pos _).le W.minPos_pos.le
    · exact W.L_nonneg
  have htmp := df_step_nonhidden_template pi_hid Q allow hδ0 hδ_third W.L_nonneg hΔ_nn
    (fun y => Real.log ((W.smooth p.A p.A_nonneg).prob a_virt y))
    (fun y => Real.log (W.prob a_true y))
    (fun y => (W.smooth p.A p.A_nonneg).log_prob_le_zero a_virt y)
    (fun y hy => W.neg_L_le_log (hallow y hy))
    (fun y hy => by
      dsimp [Δ_pt]
      split_ifs with heq
      · subst heq; exact log_smooth_sub_log_le W p.A_nonneg (hallow y hy)
      · have h1 := (W.smooth p.A p.A_nonneg).log_prob_le_zero a_virt y
        have h2 := W.neg_L_le_log (hallow y hy)
        linarith)
  dsimp only at htmp
  have h1 : Δ_pt ≤ p.t + (if a_virt = a_true then 0 else W.L) := by
    dsimp [Δ_pt]; split_ifs
    · linarith [p.exp_neg_A_div_minPos_le_t]
    · linarith [p.ht_pos]
  have h2 : δ * W.L ≤ p.t := by
    calc δ * W.L ≤ p.t ^ 2 * p.C := mul_le_mul hδ p.L_le_C W.L_nonneg (sq_nonneg _)
      _ = (p.C * p.t) * p.t := by ring
      _ ≤ p.t := by nlinarith [p.C_mul_t_le_one, p.ht_pos]
  have h3 := ent_cond_err_le p hδ0 hδ
  have h1mp : 0 ≤ 1 - goProb pi_hid (fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ δ)) :=
    sub_nonneg.mpr (goProb_le_one _ _)
  have hC_ge1 : 1 ≤ p.C ^ 2 := by nlinarith [p.C_ge_103]
  nlinarith [p.ht_pos]

/-- **DF Eq. (1) Case 5 (with RT-3 `δ ≤ t^2`)**: Hidden-row rank atom for BOTH ordinary (`δ = t^{12}`)
    and averaged (`δ = t^2`) segments, combining `hidden_row_step`, `log_sum_What_sub_le`,
    and `thirteen_mul_sq_log_le`. -/
theorem df_step_rank_atom {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R)
    (π : Simplex X) (Q : X → Simplex Y) (allow : Finset Y)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ p.t ^ 2)
    (hallow : ∀ y ∈ allow, ∃ a : X, p.ξ ≤ π a ∧ 0 < W.prob a y) :
    let pi_tilde := pruneDist π p.ξ_pos (by linarith [p.d_mul_ξ_le_half])
    let go : X → Bool := fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ δ)
    let p_go := goProb pi_tilde go
    let hcond : ∀ a, go a = true → 0 < ∑ y ∈ allow, Q a y := fun a ha => by
      have hbad : ∑ y ∈ allowᶜ, Q a y ≤ δ := of_decide_eq_true ha
      have hsum : (∑ y ∈ allow, Q a y) + (∑ y ∈ allowᶜ, Q a y) = 1 := by
        rw [Finset.sum_add_sum_compl, (Q a).sum_eq_one]
      have := p.t_le_inv_100; nlinarith [p.ht_pos]
    let Qs' : X → Simplex Y := fun a =>
      if h : go a = true then condDist (Q a) allow (hcond a h) else Simplex.uniform
    let realTerm : ℝ :=
      if hp : 0 < p_go then
        let Qbar := condQbar pi_tilde go Qs' hp
        p_go * ((∑ y : Y, Qbar y * TrackA.ell W π 1 y) + entropy Qbar)
      else 0
    (∑ a : X, pi_tilde a * ((∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a y)) +
        entropy (Q a))) - realTerm ≤
      50 * p.C ^ 2 * p.t + (1 + Real.log (Fintype.card Y : ℝ)) * (1 - p_go) := by
  dsimp only
  let pi_tilde := pruneDist π p.ξ_pos (by linarith [p.d_mul_ξ_le_half])
  let go : X → Bool := fun a => decide (∑ y ∈ allowᶜ, Q a y ≤ δ)
  let p_go := goProb pi_tilde go
  have hδ_third : δ ≤ 1 / 3 := hδ.trans (by have := p.t_le_inv_100; nlinarith [p.ht_pos])
  have hcond : ∀ a, go a = true → 0 < ∑ y ∈ allow, Q a y := fun a ha => by
    have hbad : ∑ y ∈ allowᶜ, Q a y ≤ δ := of_decide_eq_true ha
    have hsum : (∑ y ∈ allow, Q a y) + (∑ y ∈ allowᶜ, Q a y) = 1 := by
      rw [Finset.sum_add_sum_compl, (Q a).sum_eq_one]
    linarith
  let Qs' : X → Simplex Y := fun a =>
    if h : go a = true then condDist (Q a) allow (hcond a h) else Simplex.uniform
  have htξ_pos : 0 < p.t * p.ξ := mul_pos p.ht_pos p.ξ_pos
  have htξ_le1 : p.t * p.ξ ≤ 1 := by
    unfold TrackBParams.ξ
    have : p.t * p.t ^ 12 = p.t ^ 13 := by ring
    rw [this]; exact pow_le_one₀ p.ht_pos.le p.t_le_one
  have hB_nn : 0 ≤ Real.log (1 / (p.t * p.ξ)) := Real.log_nonneg ((one_le_div htξ_pos).mpr htξ_le1)
  have hlogm_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hp_le : p_go ≤ 1 := goProb_le_one pi_tilde go
  -- Bound RT-3 clipped-row conditioning loss `δ * ln(1 / (t ξ)) ≤ t`.
  have hRT3 : δ * Real.log (1 / (p.t * p.ξ)) ≤ p.t := by
    have hlog13 : Real.log (1 / (p.t * p.ξ)) = 13 * Real.log (1 / p.t) := by
      unfold TrackBParams.ξ
      rw [show p.t * p.t ^ 12 = p.t ^ 13 by ring, one_div, one_div, Real.log_inv,
        Real.log_pow, Real.log_inv]
      ring
    rw [hlog13]
    have h13 := thirteen_mul_sq_log_le p.ht_pos p.t_le_inv_100
    have hlog_nn : 0 ≤ Real.log (1 / p.t) := Real.log_nonneg ((one_le_div p.ht_pos).mpr p.t_le_one)
    calc δ * (13 * Real.log (1 / p.t))
        ≤ p.t ^ 2 * (13 * Real.log (1 / p.t)) := mul_le_mul_of_nonneg_right hδ (by positivity)
      _ = 13 * p.t ^ 2 * Real.log (1 / p.t) := by ring
      _ ≤ p.t := h13
  have hent_err := ent_cond_err_le p hδ0 hδ
  have hpause : ∀ a : X, go a = false →
      (∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a y)) + entropy (Q a) ≤
        Real.log (Fintype.card Y : ℝ) := by
    intro a _
    have h1 : ∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a y) ≤ 0 :=
      Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos ((Q a).nonneg y)
        ((W.smooth p.A p.A_nonneg).log_prob_le_zero a y))
    linarith [entropy_le_log_card (Q a)]
  have hgo_step : ∀ a : X, (ha : go a = true) →
      (∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a y)) + entropy (Q a) ≤
        (entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (W_hat W p.A p.A_nonneg p.t p.ξ a y)) +
          4 * p.t := by
    intro a ha
    have hbad : ∑ y ∈ allowᶜ, Q a y ≤ δ := of_decide_eq_true ha
    have hQa'_eq : Qs' a = condDist (Q a) allow (hcond a ha) := by dsimp [Qs']; simp [ha]
    rw [hQa'_eq]
    have hclip : ∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a y) ≤
        ∑ y : Y, Q a y * Real.log (W_hat W p.A p.A_nonneg p.t p.ξ a y) :=
      Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
        (log_smooth_le_log_W_hat W p.A p.A_nonneg p.t p.ξ a y) ((Q a).nonneg y))
    have hcond_w := expect_le_condDist_of_nonpos (Q a) allow (hcond a ha) hB_nn hbad
      (f := fun y => Real.log (W_hat W p.A p.A_nonneg p.t p.ξ a y))
      (fun y => Real.log_nonpos (W_hat_pos W p.A p.A_nonneg p.ht_pos p.ξ_pos a y).le
        (W_hat_le_one W p.A p.A_nonneg htξ_le1 a y))
      (fun y _ => neg_log_le_log_W_hat W p.A p.A_nonneg p.ht_pos p.ξ_pos a y)
    have hent := entropy_le_condDist (Q a) allow hδ_third hbad (hcond a ha)
    linarith
  split_ifs with hp
  · let Qbar := condQbar pi_tilde go Qs' hp
    -- Step 1: Split sum by `go a`.
    have hsum1 : ∑ a : X, pi_tilde a * ((∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a y)) +
          entropy (Q a)) ≤
        (∑ a : X, (if go a then pi_tilde a else 0) *
          (entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (W_hat W p.A p.A_nonneg p.t p.ξ a y))) +
        p_go * (4 * p.t) + Real.log (Fintype.card Y : ℝ) * (1 - p_go) := by
      have hterm : ∀ a : X, pi_tilde a * ((∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a y)) +
            entropy (Q a)) ≤
          (if go a = true then
            pi_tilde a * ((entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (W_hat W p.A p.A_nonneg p.t p.ξ a y)) + 4 * p.t)
           else pi_tilde a * Real.log (Fintype.card Y : ℝ)) := by
        intro a
        cases hga : go a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hpause a hga) (pi_tilde.nonneg a)
        · simp only [↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hgo_step a hga) (pi_tilde.nonneg a)
      refine (Finset.sum_le_sum (fun a _ => hterm a)).trans (le_of_eq ?_)
      have hsplit_rhs : ∀ a : X,
          (if go a = true then
            pi_tilde a * ((entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (W_hat W p.A p.A_nonneg p.t p.ξ a y)) + 4 * p.t)
           else pi_tilde a * Real.log (Fintype.card Y : ℝ)) =
          (if go a = true then pi_tilde a else 0) *
            (entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (W_hat W p.A p.A_nonneg p.t p.ξ a y)) +
          (if go a = true then pi_tilde a else 0) * (4 * p.t) +
          (if go a = true then 0 else pi_tilde a) * Real.log (Fintype.card Y : ℝ) := by
        intro a; split_ifs <;> ring
      simp_rw [hsplit_rhs, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1mp : (∑ a : X, if go a = true then (0 : ℝ) else pi_tilde a) = 1 - p_go := by
        have htot : p_go + (∑ a : X, if go a = true then (0 : ℝ) else pi_tilde a) = 1 := by
          dsimp [p_go, goProb]; rw [← Finset.sum_add_distrib]
          have h1 : ∀ a : X, (if go a = true then pi_tilde a else 0) +
              (if go a = true then 0 else pi_tilde a) = pi_tilde a := fun a => by split_ifs <;> ring
          simp_rw [h1, pi_tilde.sum_eq_one]
        linarith
      rw [h1mp]; change _ + p_go * (4 * p.t) + _ = _; ring
    -- Step 2: Apply `hidden_row_step`!
    have hhr : ∑ a : X, (if go a then pi_tilde a else 0) *
          (entropy (Qs' a) + ∑ y : Y, Qs' a y * Real.log (W_hat W p.A p.A_nonneg p.t p.ξ a y)) ≤
        p_go * (entropy Qbar + ∑ y : Y, Qbar y * Real.log (∑ a : X, pi_tilde a * W_hat W p.A p.A_nonneg p.t p.ξ a y)) +
          (1 - p_go) :=
      hidden_row_step pi_tilde go Qs' (W_hat W p.A p.A_nonneg p.t p.ξ)
        (W_hat_pos W p.A p.A_nonneg p.ht_pos p.ξ_pos) hp
    -- Step 3: Compare `log ∑ π̃_a W_hat_a(y)` against `ell W π 1 y = log ∑ π_a W_a(y)` on `allow`.
    have hQbar_supp : ∀ y : Y, y ∉ allow → Qbar y = 0 := by
      intro y hy
      dsimp [Qbar, condQbar, avgSimplex, condNu, Qs']
      apply Finset.sum_eq_zero; intro a _
      split_ifs with hga
      · simp [condDist, hy]
      · simp
    have hcomp : ∑ y : Y, Qbar y * Real.log (∑ a : X, pi_tilde a * W_hat W p.A p.A_nonneg p.t p.ξ a y) -
        ∑ y : Y, Qbar y * TrackA.ell W π 1 y ≤
          2 * (Fintype.card X : ℝ) * p.ξ + (Real.exp (-p.A) + p.t * p.ξ) / (p.ξ * W.minPos) := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ y : Y, (Qbar y * Real.log (∑ a : X, pi_tilde a * W_hat W p.A p.A_nonneg p.t p.ξ a y) -
              Qbar y * TrackA.ell W π 1 y)
          ≤ ∑ y : Y, Qbar y * (2 * (Fintype.card X : ℝ) * p.ξ +
              (Real.exp (-p.A) + p.t * p.ξ) / (p.ξ * W.minPos)) := by
            apply Finset.sum_le_sum; intro y _
            by_cases hy : y ∈ allow
            · have hell1 : TrackA.ell W π 1 y = Real.log (∑ a : X, π a * W.prob a y) := by
                unfold TrackA.ell; simp
              rw [hell1, ← mul_sub]
              exact mul_le_mul_of_nonneg_left
                (log_sum_What_sub_le W π p.A_nonneg p.ht_pos p.ξ_pos p.d_mul_ξ_le_half (hallow y hy))
                (Qbar.nonneg y)
            · simp [hQbar_supp y hy]
        _ = 2 * (Fintype.card X : ℝ) * p.ξ + (Real.exp (-p.A) + p.t * p.ξ) / (p.ξ * W.minPos) := by
            rw [← Finset.sum_mul, Qbar.sum_eq_one, one_mul]
    -- Step 4: Numerical cleanup of all error terms under `50 * C^2 * t`.
    have hdξ_le : 2 * (Fintype.card X : ℝ) * p.ξ ≤ 2 * p.t := by
      unfold TrackBParams.ξ
      have h1' : (Fintype.card X : ℝ) * p.t ^ 12 ≤ (p.C * p.t) * p.t ^ 11 := by
        have := mul_le_mul_of_nonneg_right p.d_le_C (pow_nonneg p.ht_pos.le 12)
        linarith [show p.C * p.t ^ 12 = (p.C * p.t) * p.t ^ 11 by ring]
      have ht11 : p.t ^ 11 ≤ p.t := p.pow_le_t (by omega)
      nlinarith [p.C_mul_t_le_one, pow_nonneg p.ht_pos.le 11]
    have hterm2 : (Real.exp (-p.A) + p.t * p.ξ) / (p.ξ * W.minPos) ≤ p.t + p.C * p.t := by
      rw [add_div]
      have ha := p.exp_neg_A_div_ξ_minPos_le_t
      have hb : p.t * p.ξ / (p.ξ * W.minPos) = p.t * (1 / W.minPos) := by
        field_simp [p.ξ_pos.ne', W.minPos_pos.ne']
      rw [hb]
      have hc := mul_le_mul_of_nonneg_left p.inv_minPos_le_C p.ht_pos.le
      linarith
    have hC1 : p.C ≤ p.C ^ 2 := by nlinarith [p.C_ge_103]
    have hC_ge1 : 1 ≤ p.C ^ 2 := by nlinarith [p.C_ge_103]
    have hp_pos : 0 < p_go := hp
    have hp_mul := mul_le_mul_of_nonneg_left hcomp hp_pos.le
    have hp_4t : p_go * (4 * p.t) ≤ 4 * p.t := mul_le_of_le_one_left (by have := p.ht_pos; positivity) hp_le
    have hp_err : p_go * (2 * (Fintype.card X : ℝ) * p.ξ + (Real.exp (-p.A) + p.t * p.ξ) / (p.ξ * W.minPos)) ≤
        3 * p.t + p.C * p.t :=
      (mul_le_of_le_one_left (by have := p.ξ_pos; have := W.minPos_pos; have := p.ht_pos; positivity) hp_le).trans
        (by linarith)
    change (∑ a : X, pi_tilde a * ((∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a y)) +
        entropy (Q a))) -
      p_go * ((∑ y : Y, Qbar y * TrackA.ell W π 1 y) + entropy Qbar) ≤
        50 * p.C ^ 2 * p.t + (1 + Real.log (Fintype.card Y : ℝ)) * (1 - p_go)
    nlinarith [p.ht_pos]
  · have hp0 : p_go = 0 := le_antisymm (not_lt.mp hp) (goProb_nonneg pi_tilde go)
    have hterm : ∀ a : X, pi_tilde a * ((∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a y)) +
          entropy (Q a)) ≤ pi_tilde a * Real.log (Fintype.card Y : ℝ) := by
      intro a
      cases hga : go a
      · exact mul_le_mul_of_nonneg_left (hpause a hga) (pi_tilde.nonneg a)
      · have hpa0 : pi_tilde a = 0 := by
          have hle := Finset.single_le_sum (f := fun b : X => if go b = true then pi_tilde b else 0)
            (fun b _ => by split_ifs <;> [exact pi_tilde.nonneg b; exact le_rfl]) (Finset.mem_univ a)
          simp only [hga, ↓reduceIte] at hle
          change pi_tilde a ≤ p_go at hle
          exact le_antisymm (by linarith) (pi_tilde.nonneg a)
        simp [hpa0]
    have hsum_le : ∑ a : X, pi_tilde a * ((∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a y)) +
          entropy (Q a)) ≤ Real.log (Fintype.card Y : ℝ) := by
      calc _ ≤ ∑ a : X, pi_tilde a * Real.log (Fintype.card Y : ℝ) := Finset.sum_le_sum (fun a _ => hterm a)
        _ = Real.log (Fintype.card Y : ℝ) := by rw [← Finset.sum_mul, pi_tilde.sum_eq_one, one_mul]
    change (∑ a : X, pi_tilde a * ((∑ y : Y, Q a y * Real.log ((W.smooth p.A p.A_nonneg).prob a y)) +
        entropy (Q a))) - 0 ≤
      50 * p.C ^ 2 * p.t + (1 + Real.log (Fintype.card Y : ℝ)) * (1 - p_go)
    rw [sub_zero, hp0, sub_zero, mul_one]
    have hnn : 0 ≤ 50 * p.C ^ 2 * p.t := by have := p.ht_pos; positivity
    linarith

/-! ### 5. Finite-Type `CondKey X Y n j` and Data-Processing Entropy Chain Rule (DF §3 line 50) -/

/-- Concrete finite conditioning key for the `j`-th real output in the coupled dual-clock process:
    either produced at virtual step `s` after discrete history `pref`, or deterministically padded
    from real prefix `ypref` (blueprint §2.2 item 3). -/
inductive CondKey (X Y : Type*) (n j : ℕ) where
  | joint (s : Fin n) (pref : Fin s.1 → X × Option Y)
  | padded (ypref : Fin j → Y)
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype (CondKey X Y n j)`. -/
def condKeyEquiv (X Y : Type*) (n j : ℕ) :
    CondKey X Y n j ≃ (Σ s : Fin n, (Fin s.1 → X × Option Y)) ⊕ (Fin j → Y) where
  toFun
    | .joint s pref => Sum.inl ⟨s, pref⟩
    | .padded ypref => Sum.inr ypref
  invFun
    | Sum.inl ⟨s, pref⟩ => .joint s pref
    | Sum.inr ypref => .padded ypref
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | _ <;> rfl

noncomputable instance instFintypeCondKey {X Y : Type*} [Fintype X] [Fintype Y] (n j : ℕ) :
    Fintype (CondKey X Y n j) := by
  classical
  exact Fintype.ofEquiv _ (condKeyEquiv X Y n j).symm

/-- Pushforward probability mass `P(U = u)` of a finite random variable `U : α → β`. -/
noncomputable def fiberMass {α β : Type*} [Fintype α] [DecidableEq β]
    (P : Simplex α) (U : α → β) (u : β) : ℝ :=
  ∑ ω : α, if U ω = u then P ω else 0

lemma fiberMass_nonneg {α β : Type*} [Fintype α] [DecidableEq β]
    (P : Simplex α) (U : α → β) (u : β) : 0 ≤ fiberMass P U u :=
  Finset.sum_nonneg (fun ω _ => by split_ifs <;> [exact P.nonneg ω; exact le_rfl])

lemma sum_fiberMass_eq_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : Simplex α) (U : α → β) : ∑ u : β, fiberMass P U u = 1 := by
  unfold fiberMass
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, P.sum_eq_one]

/-- Pushforward distribution `P ∘ U⁻¹` as a `Simplex β`. -/
noncomputable def pushforwardDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : Simplex α) (U : α → β) : Simplex β where
  val := fiberMass P U
  nonneg := fiberMass_nonneg P U
  sum_eq_one := sum_fiberMass_eq_one P U

/-- Conditional law `P(Y_out = · | U = u)` on a positive-mass fiber `0 < fiberMass P U u`. -/
noncomputable def condLaw {α β Y : Type*} [Fintype α] [DecidableEq β] [Fintype Y] [DecidableEq Y]
    (P : Simplex α) (U : α → β) (Y_out : α → Y) (u : β) (hu : 0 < fiberMass P U u) : Simplex Y where
  val y := (∑ ω : α, if U ω = u ∧ Y_out ω = y then P ω else 0) / fiberMass P U u
  nonneg y := div_nonneg
    (Finset.sum_nonneg (fun ω _ => by split_ifs <;> [exact P.nonneg ω; exact le_rfl])) hu.le
  sum_eq_one := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ ω : α, (∑ y : Y, if U ω = u ∧ Y_out ω = y then P ω else 0) =
        if U ω = u then P ω else 0 := by
      intro ω
      by_cases hU : U ω = u
      · simp [hU]
      · simp [hU]
    simp_rw [hinner]
    exact div_self hu.ne'

/-- Finite conditional Shannon entropy `H(Y_out | U)` under `P`. -/
noncomputable def condEntropy {α β Y : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype Y] [DecidableEq Y]
    (P : Simplex α) (U : α → β) (Y_out : α → Y) : ℝ :=
  ∑ u : β, if hu : 0 < fiberMass P U u then
    fiberMass P U u * entropy (condLaw P U Y_out u hu)
  else 0

lemma condEntropy_nonneg {α β Y : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype Y] [DecidableEq Y] (P : Simplex α) (U : α → β) (Y_out : α → Y) :
    0 ≤ condEntropy P U Y_out :=
  Finset.sum_nonneg (fun u _ => by
    split_ifs with hu
    · exact mul_nonneg hu.le (entropy_nonneg _)
    · exact le_rfl)

/-- **Finite Data-Processing Inequality (Conditioning Reduces Entropy)**:
    If `U = proj ∘ V`, then `H(Y_out | V) ≤ H(Y_out | U)`. -/
theorem condEntropy_ge_of_proj {α β₁ β₂ Y : Type*} [Fintype α] [Fintype β₁] [DecidableEq β₁]
    [Fintype β₂] [DecidableEq β₂] [Fintype Y] [DecidableEq Y]
    (P : Simplex α) (U : α → β₁) (V : α → β₂) (Y_out : α → Y)
    (proj : β₂ → β₁) (hproj : ∀ ω, U ω = proj (V ω)) :
    condEntropy P V Y_out ≤ condEntropy P U Y_out := by
  -- Group the sum over `v : β₂` by `u = proj v : β₁`.
  unfold condEntropy
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_le_sum
  intro u _
  let F : Finset β₂ := Finset.univ.filter (fun v => proj v = u)
  have hmass_sum : ∑ v ∈ F, fiberMass P V v = fiberMass P U u := by
    unfold fiberMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ω _
    by_cases hU : U ω = u
    · have hV : V ω ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hproj ω).symm.trans hU⟩
      simp only [hU, ↓reduceIte, Finset.sum_ite_eq, hV]
    · simp only [hU, ↓reduceIte]
      apply Finset.sum_eq_zero; intro v hv
      have hne : V ω ≠ v := by
        intro heq; apply hU; rw [hproj ω, heq]; exact (Finset.mem_filter.mp hv).2
      simp [hne]
  split_ifs with hu
  · -- Define mixture weights `ν` on `β₂` supported on `F` with positive mass.
    let ν : Simplex β₂ :=
      { val := fun v => if v ∈ F then fiberMass P V v / fiberMass P U u else 0
        nonneg := fun v => by split_ifs <;> [exact div_nonneg (fiberMass_nonneg P V v) hu.le; exact le_rfl]
        sum_eq_one := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
            hmass_sum, div_self hu.ne'] }
    let Qs : β₂ → Simplex Y := fun v =>
      if hv : 0 < fiberMass P V v then condLaw P V Y_out v hv else condLaw P U Y_out u hu
    have havg : avgSimplex ν Qs = condLaw P U Y_out u hu := by
      ext y
      change ∑ v : β₂, ν v * Qs v y = (∑ ω : α, if U ω = u ∧ Y_out ω = y then P ω else 0) / fiberMass P U u
      have hterm : ∀ v : β₂, ν v * Qs v y =
          (if v ∈ F then ∑ ω : α, if V ω = v ∧ Y_out ω = y then P ω else 0 else 0) / fiberMass P U u := by
        intro v
        dsimp [ν, Qs]
        split_ifs with hvF hv_pos
        · dsimp [condLaw]; field_simp [hv_pos.ne', hu.ne']
        · have hv0 : fiberMass P V v = 0 := le_antisymm (not_lt.mp hv_pos) (fiberMass_nonneg P V v)
          have hsub0 : ∑ ω : α, (if V ω = v ∧ Y_out ω = y then P ω else 0) = 0 := by
            apply le_antisymm
            · calc ∑ ω : α, (if V ω = v ∧ Y_out ω = y then P ω else 0)
                  ≤ ∑ ω : α, (if V ω = v then P ω else 0) :=
                    Finset.sum_le_sum (fun ω _ => by
                      by_cases h1 : V ω = v <;> by_cases h2 : Y_out ω = y <;> simp [h1, h2, P.nonneg ω])
                _ = 0 := hv0
            · exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> [exact P.nonneg ω; exact le_rfl])
          simp [hv0, hsub0]
        · simp
        · simp
      rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.sum_div]
      congr 1
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ω _
      by_cases hU : U ω = u ∧ Y_out ω = y
      · have hV : V ω ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hproj ω).symm.trans hU.1⟩
        simp only [hU.1, hU.2, and_self, and_true, Finset.sum_ite_eq, hV, ↓reduceIte]
      · simp only [hU, ↓reduceIte]
        apply Finset.sum_eq_zero; intro v hv
        have hnot : ¬ (V ω = v ∧ Y_out ω = y) := by
          rintro ⟨heq, hy⟩
          exact hU ⟨(hproj ω).trans (heq.symm ▸ (Finset.mem_filter.mp hv).2), hy⟩
        simp [hnot]
    have hconc := sum_entropy_le_entropy_avg ν Qs
    rw [havg] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hu.le
    rw [Finset.mul_sum] at hmul
    refine le_trans (le_of_eq ?_) hmul
    symm
    have hzero : ∑ v : β₂, fiberMass P U u * (ν v * entropy (Qs v)) =
        ∑ v ∈ F, fiberMass P U u * (ν v * entropy (Qs v)) := by
      symm; apply Finset.sum_subset (Finset.subset_univ F)
      intro v _ hv; dsimp [ν]; simp [hv]
    rw [hzero]
    apply Finset.sum_congr rfl; intro v hv
    dsimp [ν, Qs]
    simp only [hv, ↓reduceIte]
    split_ifs with hvp
    · field_simp [hu.ne']
    · have hv0 : fiberMass P V v = 0 := le_antisymm (not_lt.mp hvp) (fiberMass_nonneg P V v)
      simp [hv0]
  · have hu0 : fiberMass P U u = 0 := le_antisymm (not_lt.mp hu) (fiberMass_nonneg P U u)
    have hzero : ∀ v ∈ F, fiberMass P V v = 0 := by
      intro v hv
      have hle := Finset.single_le_sum (fun w _ => fiberMass_nonneg P V w) hv
      exact le_antisymm (by linarith) (fiberMass_nonneg P V v)
    have hsum0 : ∑ v ∈ F, (if hv : 0 < fiberMass P V v then
        fiberMass P V v * entropy (condLaw P V Y_out v hv) else 0) = 0 :=
      Finset.sum_eq_zero (fun v hv => by simp [hzero v hv])
    linarith

/-- One-step finite entropy chain rule: `H(U, Y_out) = H(U) + H(Y_out | U)`. -/
lemma entropy_pushforward_pair {α β Y : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype Y] [DecidableEq Y] (P : Simplex α) (U : α → β) (Y_out : α → Y) :
    entropy (pushforwardDist P (fun ω => (U ω, Y_out ω))) =
      entropy (pushforwardDist P U) + condEntropy P U Y_out := by
  unfold entropy condEntropy pushforwardDist
  rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hsum_y : ∑ y : Y, fiberMass P (fun ω => (U ω, Y_out ω)) (u, y) = fiberMass P U u := by
    unfold fiberMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ω _
    by_cases hU : U ω = u
    · simp [hU]
    · simp [hU]
  split_ifs with hu
  · have hterm : ∀ y : Y,
        fiberMass P (fun ω => (U ω, Y_out ω)) (u, y) *
          Real.log (fiberMass P (fun ω => (U ω, Y_out ω)) (u, y)) =
        fiberMass P (fun ω => (U ω, Y_out ω)) (u, y) * Real.log (fiberMass P U u) +
        fiberMass P U u * (condLaw P U Y_out u hu y * Real.log (condLaw P U Y_out u hu y)) := by
      intro y
      have hpair_eq : fiberMass P (fun ω => (U ω, Y_out ω)) (u, y) =
          ∑ ω : α, if U ω = u ∧ Y_out ω = y then P ω else 0 := by
        unfold fiberMass; apply Finset.sum_congr rfl; intro ω _; simp [Prod.mk.injEq]
      dsimp [condLaw]
      rw [← hpair_eq]
      by_cases h0 : fiberMass P (fun ω => (U ω, Y_out ω)) (u, y) = 0
      · simp [h0]
      · have hp : 0 < fiberMass P (fun ω => (U ω, Y_out ω)) (u, y) :=
          lt_of_le_of_ne (fiberMass_nonneg _ _ _) (Ne.symm h0)
        rw [Real.log_div hp.ne' hu.ne']
        field_simp [hu.ne']; ring
    dsimp only
    rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_y]
    unfold entropy
    ring
  · have hu0 : fiberMass P U u = 0 := le_antisymm (not_lt.mp hu) (fiberMass_nonneg P U u)
    have h0y : ∀ y : Y, fiberMass P (fun ω => (U ω, Y_out ω)) (u, y) = 0 := by
      intro y
      have hle := Finset.single_le_sum (f := fun z : Y => fiberMass P (fun ω => (U ω, Y_out ω)) (u, z))
        (fun z _ => fiberMass_nonneg _ _ _) (Finset.mem_univ y)
      exact le_antisymm (by linarith) (fiberMass_nonneg _ _ _)
    simp [hu0, h0y]

/-- **Exact Finite Entropy Chain Rule** on `Fin n → Y`:
    `H(Y_0, ..., Y_{n-1}) = ∑_{j : Fin n} H(Y_j | Y_0, ..., Y_{j-1})`. -/
theorem entropy_pushforward_eq_sum_condEntropy {α Y : Type*} [Fintype α] [Fintype Y] [DecidableEq Y]
    (P : Simplex α) :
    ∀ (n : ℕ) (Y_seq : α → (Fin n → Y)),
      entropy (pushforwardDist P Y_seq) =
        ∑ j : Fin n, condEntropy P (fun ω => prefixOf (Y_seq ω) j) (fun ω => Y_seq ω j)
  | 0, Y_seq => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    unfold entropy pushforwardDist
    rw [Finset.sum_eq_single Fin.elim0]
    · have h1 : fiberMass P Y_seq Fin.elim0 = 1 := by
        unfold fiberMass
        have hall : ∀ ω : α, Y_seq ω = Fin.elim0 := fun ω => funext (fun i => Fin.elim0 i)
        simp [hall, P.sum_eq_one]
      simp [h1]
    · intro y _ hy; exact absurd (funext (fun i => Fin.elim0 i)) hy
    · intro h; exact absurd (Finset.mem_univ _) h
  | n + 1, Y_seq => by
    let e : (Fin (n + 1) → Y) ≃ (Fin n → Y) × Y :=
      { toFun := fun y => (fun i => y i.castSucc, y (Fin.last n))
        invFun := fun p => snocSeq p.1 p.2
        left_inv := fun y => by
          funext i; refine Fin.lastCases ?_ ?_ i
          · exact snocSeq_last _ _
          · intro j; exact snocSeq_castSucc _ _ j
        right_inv := fun ⟨y, a⟩ => by
          ext i
          · exact snocSeq_castSucc y a i
          · exact snocSeq_last y a }
    have hent_eq : entropy (pushforwardDist P Y_seq) =
        entropy (pushforwardDist P (fun ω => (fun i : Fin n => Y_seq ω i.castSucc, Y_seq ω (Fin.last n)))) := by
      unfold entropy pushforwardDist
      congr 1
      rw [← Equiv.sum_comp e.symm]
      apply Finset.sum_congr rfl
      intro p _
      have hfm : fiberMass P Y_seq (e.symm p) =
          fiberMass P (fun ω => (fun i : Fin n => Y_seq ω i.castSucc, Y_seq ω (Fin.last n))) p := by
        unfold fiberMass
        apply Finset.sum_congr rfl; intro ω _
        have hiff : Y_seq ω = e.symm p ↔ e (Y_seq ω) = p := Equiv.eq_symm_apply e
        dsimp [e] at hiff ⊢
        simp only [hiff]
      dsimp only
      rw [hfm]
    rw [hent_eq, entropy_pushforward_pair P (fun ω (i : Fin n) => Y_seq ω i.castSucc) (fun ω => Y_seq ω (Fin.last n)),
      entropy_pushforward_eq_sum_condEntropy P n (fun ω (i : Fin n) => Y_seq ω i.castSucc),
      Fin.sum_univ_castSucc]
    rfl

/-- **DF §3 line 50 (`CondKey` Data-Processing Entropy Chain Rule)**:
    If each `W_key j : α → CondKey X Y n j` determines the real output prefix `prefixOf (Y_seq ω) j`
    via a deterministic projection `proj j`, then `∑_j H(Y_j | W_key j) ≤ H(Y^n)`. -/
theorem entropy_pushforward_ge_condKey {α X Y : Type*} [Fintype α] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {n : ℕ}
    (P : Simplex α) (Y_seq : α → (Fin n → Y))
    (W_key : (j : Fin n) → α → CondKey X Y n j.1)
    (proj : (j : Fin n) → CondKey X Y n j.1 → (Fin j.1 → Y))
    (hproj : ∀ (j : Fin n) (ω : α), prefixOf (Y_seq ω) j = proj j (W_key j ω)) :
    ∑ j : Fin n, condEntropy P (W_key j) (fun ω => Y_seq ω j) ≤
      entropy (pushforwardDist P Y_seq) := by
  rw [entropy_pushforward_eq_sum_condEntropy P n Y_seq]
  exact Finset.sum_le_sum (fun j _ =>
    condEntropy_ge_of_proj P (fun ω => prefixOf (Y_seq ω) j) (W_key j)
      (fun ω => Y_seq ω j) (proj j) (hproj j))

/-- **DF §3 line 50 (Joint-Step Form)**: Dropping nonnegative padded fibers and substituting the
    explicit conditional law `Qbar s pref` on every positive-mass `joint s pref` fiber yields
    `∑_j ∑_s ∑_pref P(W_key j = joint s pref) * H(Qbar s pref) ≤ H(P_Y)`. -/
theorem entropy_pushforward_ge_joint_condKey {α X Y : Type*} [Fintype α] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {n : ℕ}
    (P : Simplex α) (Y_seq : α → (Fin n → Y))
    (W_key : (j : Fin n) → α → CondKey X Y n j.1)
    (proj : (j : Fin n) → CondKey X Y n j.1 → (Fin j.1 → Y))
    (hproj : ∀ (j : Fin n) (ω : α), prefixOf (Y_seq ω) j = proj j (W_key j ω))
    (Qbar : (s : Fin n) → (Fin s.1 → X × Option Y) → Simplex Y)
    (hcond_law : ∀ (j : Fin n) (s : Fin n) (pref : Fin s.1 → X × Option Y)
      (hpos : 0 < fiberMass P (W_key j) (.joint s pref)),
      condLaw P (W_key j) (fun ω => Y_seq ω j) (.joint s pref) hpos = Qbar s pref) :
    ∑ j : Fin n, ∑ s : Fin n, ∑ pref : Fin s.1 → X × Option Y,
        fiberMass P (W_key j) (.joint s pref) * entropy (Qbar s pref) ≤
      entropy (pushforwardDist P Y_seq) := by
  refine le_trans ?_ (entropy_pushforward_ge_condKey P Y_seq W_key proj hproj)
  apply Finset.sum_le_sum
  intro j _
  unfold condEntropy
  rw [← Equiv.sum_comp (condKeyEquiv X Y n j.1).symm, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hpad_nn : 0 ≤ ∑ ypref : Fin j.1 → Y,
      if hu : 0 < fiberMass P (W_key j) ((condKeyEquiv X Y n j.1).symm (Sum.inr ypref)) then
        fiberMass P (W_key j) ((condKeyEquiv X Y n j.1).symm (Sum.inr ypref)) *
          entropy (condLaw P (W_key j) (fun ω => Y_seq ω j)
            ((condKeyEquiv X Y n j.1).symm (Sum.inr ypref)) hu)
      else 0 :=
    Finset.sum_nonneg (fun _ _ => by split_ifs with hu <;> [exact mul_nonneg hu.le (entropy_nonneg _); exact le_rfl])
  have hjoint_eq : ∑ s : Fin n, ∑ pref : Fin s.1 → X × Option Y,
        fiberMass P (W_key j) (.joint s pref) * entropy (Qbar s pref) =
      ∑ s : Fin n, ∑ pref : Fin s.1 → X × Option Y,
        if hu : 0 < fiberMass P (W_key j) ((condKeyEquiv X Y n j.1).symm (Sum.inl ⟨s, pref⟩)) then
          fiberMass P (W_key j) ((condKeyEquiv X Y n j.1).symm (Sum.inl ⟨s, pref⟩)) *
            entropy (condLaw P (W_key j) (fun ω => Y_seq ω j)
              ((condKeyEquiv X Y n j.1).symm (Sum.inl ⟨s, pref⟩)) hu)
        else 0 := by
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro pref _
    change fiberMass P (W_key j) (.joint s pref) * entropy (Qbar s pref) =
      if hu : 0 < fiberMass P (W_key j) (.joint s pref) then
        fiberMass P (W_key j) (.joint s pref) *
          entropy (condLaw P (W_key j) (fun ω => Y_seq ω j) (.joint s pref) hu)
      else 0
    split_ifs with hu
    · rw [hcond_law j s pref hu]
    · have h0 : fiberMass P (W_key j) (.joint s pref) = 0 :=
        le_antisymm (not_lt.mp hu) (fiberMass_nonneg _ _ _)
      simp [h0]
  linarith

end FeedbackDMC.TrackB
