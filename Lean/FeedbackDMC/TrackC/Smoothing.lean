module

public import FeedbackDMC.TrackC.SuperCritical

/-!
# Track C: Smoothing Limit for Channels with Disjoint-Support Row Pairs (`DI (1)`)

Proves `DI (1)` completely self-contained (using `ConverseR`, `ListCoding`, and majority-vote
repetition coding on two disjoint-support inputs, with zero dependency on Track A):
for any finite DMC `W` with `2 ≤ disjointSupportCount W` and EVERY rate `0 ≤ R`
(including `R = 0`, `0 < R < R₀(W)`, `R = R₀(W)`, and `R > R₀(W)`),

1. **Upper bound (`disjoint_smoothing_upper`)**: for every `A ≥ 0`,
   `limsup_n expAv (W.smooth A hA) n (M n) ≤ spherePackingExp W R`.
   For `R < R₀(W)` (including `R = 0`), `spherePackingExp W R = ⊤`; for `R ≥ R₀(W) > 0`,
   we apply `ConverseR.limsup_expAv_le_spherePacking` directly on the strictly positive channel
   `W.smooth A hA` (where `R₀(W^A) = 0 < R`, so `R' ↑ R` is taken FIRST on `W^A`) and THEN
   apply data processing `spherePackingExp_smooth_le` at `R`.
2. **Lower bound (`disjoint_smoothing_lower`)**: for every `a < spherePackingExp W R`,
   eventually for all sufficiently large `A ≥ 0`,
   `a ≤ liminf_n expMax (W.smooth A hA) n (M n)`
   via `exists_det_list_code_max` on `W.smooth A hA` + majority-vote repetition of
   `l = Nat.clog 2 k` bits (`k ≥ 2`) on two disjoint-support rows of `W`.
3. **Exact smoothing equalities & limits (`disjoint_smoothing_eq_spherePacking`,
   `smoothLimExp_eq_spherePacking`, `smoothLimSupExp_eq_spherePacking`)**.
-/

@[expose] public section

namespace FeedbackDMC.TrackC

open Finset BigOperators Filter Topology

/-! ### 1. Smoothing Limit Definitions -/

/-- Smooth reliability exponent (exact message counts, `liminf` over blocklength, `⨆` over `A ≥ 0`). -/
noncomputable def smoothLimExp {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R : ℝ) : ENNReal :=
  ⨆ (A : ℝ) (hA : 0 ≤ A), Filter.liminf (fun n => expAv (W.smooth A hA) n (exactMsgCount n R)) atTop

/-- Smooth reliability exponent (`limsup` over blocklength, `⨆` over `A ≥ 0`). -/
noncomputable def smoothLimSupExp {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R : ℝ) : ENNReal :=
  ⨆ (A : ℝ) (hA : 0 ≤ A), Filter.limsup (fun n => expAv (W.smooth A hA) n (exactMsgCount n R)) atTop

/-- Smooth max-error reliability exponent (`liminf` over blocklength, `⨆` over `A ≥ 0`). -/
noncomputable def smoothLimMaxExp {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R : ℝ) : ENNReal :=
  ⨆ (A : ℝ) (hA : 0 ≤ A), Filter.liminf (fun n => expMax (W.smooth A hA) n (exactMsgCount n R)) atTop

/-- Smooth max-error reliability exponent (`limsup` over blocklength, `⨆` over `A ≥ 0`). -/
noncomputable def smoothLimSupMaxExp {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R : ℝ) : ENNReal :=
  ⨆ (A : ℝ) (hA : 0 ≤ A), Filter.limsup (fun n => expMax (W.smooth A hA) n (exactMsgCount n R)) atTop

/-! ### 2. Upper Bound on `W.smooth A hA` (`DI §1` Upper Half) -/

/-- For `r(W) ≥ 2`, every rate `R` (including `R = 0`, `R < R₀`, `R = R₀`, `R > R₀`), and every
    `A ≥ 0`, `limsup_n expAv (W.smooth A hA) n (M n) ≤ spherePackingExp W R`.
    Notice that at `R = R₀(W)`, `R₀(W^A) = 0 < R₀(W)`, so `ConverseR` takes `R' ↑ R` on `W^A`
    BEFORE data processing `spherePackingExp_smooth_le` is applied at `R`. -/
theorem disjoint_smoothing_upper {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ}
    (M : ℕ → ℕ) (hM : ∀ᶠ n in atTop, 1 ≤ M n)
    (hM_lb : ∀ R' < R, ∀ᶠ n in atTop, R' ≤ Real.log (M n : ℝ) / (n : ℝ))
    (A : ℝ) (hA : 0 ≤ A) :
    Filter.limsup (fun n => expAv (W.smooth A hA) n (M n)) atTop ≤ spherePackingExp W R := by
  by_cases hlt : R < R0 W
  · rw [spherePackingExp_eq_top_of_lt_R0 W hlt]
    exact le_top
  · push Not at hlt
    have hR_pos : 0 < R := lt_of_lt_of_le (R0_pos_of_two_le_disjoint W hr) hlt
    have hR0_sm : R0 (W.smooth A hA) < R := by
      rw [R0_pos_eq_zero _ (W.smooth_isStrictlyPositive A hA)]
      exact hR_pos
    exact (limsup_expAv_le_spherePacking (W.smooth A hA) hR0_sm M hM hM_lb).trans
      (spherePackingExp_smooth_le W A hA R)

/-! ### 3. Majority-Vote Repetition Coding on Smoothed Channels -/

private lemma sum_testBit_pow_two_smooth : ∀ (s idx : ℕ), idx < 2 ^ s →
    (∑ k : Fin s, if Nat.testBit idx k.1 then 2 ^ k.1 else 0) = idx
  | 0, idx, h => by
    have h0 : idx = 0 := by omega
    subst h0; simp
  | s + 1, idx, h => by
    rw [Fin.sum_univ_succ]
    have hdiv : idx / 2 < 2 ^ s := by
      rw [pow_succ'] at h
      omega
    have htail : (∑ k : Fin s, if Nat.testBit idx k.succ.1 then 2 ^ k.succ.1 else 0) =
        2 * (∑ k : Fin s, if Nat.testBit (idx / 2) k.1 then 2 ^ k.1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have htb : Nat.testBit idx (k.1 + 1) = Nat.testBit (idx / 2) k.1 := by
        rw [Nat.testBit_succ]
      change (if Nat.testBit idx (k.1 + 1) then 2 ^ (k.1 + 1) else 0) = _
      rw [htb, pow_succ']
      split_ifs <;> ring
    rw [htail, sum_testBit_pow_two_smooth s (idx / 2) hdiv]
    have h0 : (if Nat.testBit idx (0 : Fin (s + 1)).1 then 2 ^ (0 : Fin (s + 1)).1 else 0) =
        idx % 2 := by
      change (if Nat.testBit idx 0 then 1 else 0) = idx % 2
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one idx with hmod | hmod <;> simp [hmod]
    rw [h0]
    omega

/-- Majority-vote bit decoder from `b` outputs against reference support `S₀`:
    outputs `true` iff strictly more than `b / 2` symbols fall outside `S₀`. -/
noncomputable def majVoteBit {Y : Type*} (S₀ : Finset Y) {b : ℕ} (z : Fin b → Y) : Bool := by
  classical
  exact decide
    ((Finset.univ.filter (fun r : Fin b => z r ∈ S₀)).card <
      (Finset.univ.filter (fun r : Fin b => z r ∉ S₀)).card)

/-- If the majority-vote decoder errs on `bit`, at least half (`b ≤ 2 * errCount`) of the `b`
    symbols fell on the wrong side of `S₀`. -/
noncomputable def isBitErr {Y : Type*} (S₀ : Finset Y) (bit : Bool) (y : Y) : Bool := by
  classical
  exact if bit then decide (y ∈ S₀) else decide (y ∉ S₀)

lemma majVoteBit_err_imp {Y : Type*} (S₀ : Finset Y) (bit : Bool) {b : ℕ} (z : Fin b → Y)
    (herr : majVoteBit S₀ z ≠ bit) :
    b ≤ 2 * (Finset.univ.filter (fun r : Fin b => isBitErr S₀ bit (z r) = true)).card := by
  classical
  let s₀ := Finset.univ.filter (fun r : Fin b => z r ∈ S₀)
  let s₁ := Finset.univ.filter (fun r : Fin b => z r ∉ S₀)
  have hdisj : Disjoint s₀ s₁ := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; exact h2 h1
  have hunion : s₀ ∪ s₁ = Finset.univ := by
    ext r; simp only [s₀, s₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact em _
  have hsum : s₀.card + s₁.card = b := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  cases bit
  · have hfilt : Finset.univ.filter (fun r : Fin b => isBitErr S₀ false (z r) = true) = s₁ := by
      ext r; simp [s₁, isBitErr]
    rw [hfilt]
    have htrue : majVoteBit S₀ z = true := by
      cases h : majVoteBit S₀ z
      · exact (herr h).elim
      · rfl
    unfold majVoteBit at htrue
    simp only [decide_eq_true_eq] at htrue
    change s₀.card < s₁.card at htrue
    omega
  · have hfilt : Finset.univ.filter (fun r : Fin b => isBitErr S₀ true (z r) = true) = s₀ := by
      ext r; simp [s₀, isBitErr]
    rw [hfilt]
    have hfalse : majVoteBit S₀ z = false := by
      cases h : majVoteBit S₀ z
      · rfl
      · exact (herr h).elim
    unfold majVoteBit at hfalse
    simp only [decide_eq_false_iff_not, not_lt] at hfalse
    change s₁.card ≤ s₀.card at hfalse
    omega

/-- Single-symbol bit error probability on `W.smooth A hA` using two disjoint-support rows `x₀, x₁`
    is at most `exp(-A)`. -/
lemma smooth_single_bit_err_le {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {x₀ x₁ : X} (hdisj : Disjoint (W.supp x₀) (W.supp x₁))
    (A : ℝ) (hA : 0 ≤ A) (bit : Bool) :
    (∑ y : Y,
      if isBitErr (W.supp x₀) bit y = true
      then (W.smooth A hA).prob (if bit then x₁ else x₀) y else 0) ≤ Real.exp (-A) := by
  classical
  have hcard_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ y : Y,
      (if isBitErr (W.supp x₀) bit y = true
       then (W.smooth A hA).prob (if bit then x₁ else x₀) y else 0) ≤
      Real.exp (-A) / (Fintype.card Y : ℝ) := by
    intro y
    cases bit
    · simp only [isBitErr, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      by_cases hy : y ∈ W.supp x₀
      · simp only [hy, not_true_eq_false, ↓reduceIte]
        positivity
      · simp only [hy, not_false_eq_true, ↓reduceIte]
        have hw0 : W.prob x₀ y = 0 := by
          rw [W.mem_supp_iff, not_lt] at hy
          exact le_antisymm hy (W.nonneg x₀ y)
        simp [DMC.smooth, hw0]
    · simp only [isBitErr, ↓reduceIte, decide_eq_true_eq]
      by_cases hy : y ∈ W.supp x₀
      · simp only [hy, ↓reduceIte]
        have hy1 : y ∉ W.supp x₁ := Finset.disjoint_left.mp hdisj hy
        have hw0 : W.prob x₁ y = 0 := by
          rw [W.mem_supp_iff, not_lt] at hy1
          exact le_antisymm hy1 (W.nonneg x₁ y)
        simp [DMC.smooth, hw0]
      · simp only [hy, ↓reduceIte]
        positivity
  calc ∑ y : Y,
        (if isBitErr (W.supp x₀) bit y = true
         then (W.smooth A hA).prob (if bit then x₁ else x₀) y else 0)
      ≤ ∑ _y : Y, (Real.exp (-A) / (Fintype.card Y : ℝ)) := Finset.sum_le_sum fun y _ => hterm y
    _ = Real.exp (-A) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hcard_ne]

/-- **Pure `Finset.sum` Chernoff bound for majority-vote repetition** (zero MeasureTheory,
    zero binomial coefficients): if each independent symbol errs with probability `≤ exp(-A)`
    (`A ≥ 0`), then the probability that at least half of `b` copies err is `≤ 2^b * exp(-A b / 2)`. -/
lemma chernoff_majority_err_le {Y : Type*} [Fintype Y]
    (P : Y → ℝ) (hP0 : ∀ y, 0 ≤ P y) (hP1 : ∑ y : Y, P y = 1)
    (bad : Y → Prop) [DecidablePred bad]
    {A : ℝ} (hA : 0 ≤ A)
    (hbad : (∑ y : Y, if bad y then P y else 0) ≤ Real.exp (-A)) (b : ℕ) :
    (∑ z : Fin b → Y,
      if b ≤ 2 * (Finset.univ.filter (fun r : Fin b => bad (z r))).card
      then ∏ r : Fin b, P (z r) else 0) ≤
      (2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2) := by
  let θ : ℝ := Real.exp A
  have hθ_pos : 0 < θ := Real.exp_pos A
  have hmgf_one : (∑ y : Y, P y * (if bad y then θ else 1)) ≤ 2 := by
    have hpt : ∀ y : Y, P y * (if bad y then θ else 1) ≤ P y + (if bad y then P y * θ else 0) := by
      intro y
      split_ifs <;> linarith [hP0 y]
    calc ∑ y : Y, P y * (if bad y then θ else 1)
        ≤ ∑ y : Y, (P y + (if bad y then P y * θ else 0)) := Finset.sum_le_sum fun y _ => hpt y
      _ = (∑ y : Y, P y) + (∑ y : Y, if bad y then P y else 0) * θ := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
      _ ≤ 1 + Real.exp (-A) * θ := by
          rw [hP1]
          linarith [mul_le_mul_of_nonneg_right hbad hθ_pos.le]
      _ = 2 := by
          dsimp only [θ]
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          norm_num
  have hmgf_b :
      (∑ z : Fin b → Y,
        (∏ r : Fin b, P (z r)) * (∏ r : Fin b, if bad (z r) then θ else 1)) ≤ (2 : ℝ) ^ b := by
    have hfac :
        (∑ z : Fin b → Y,
          (∏ r : Fin b, P (z r)) * (∏ r : Fin b, if bad (z r) then θ else 1)) =
        ∏ _r : Fin b, (∑ y : Y, P y * (if bad y then θ else 1)) := by
      have h1 : ∀ z : Fin b → Y,
          (∏ r : Fin b, P (z r)) * (∏ r : Fin b, if bad (z r) then θ else 1) =
          ∏ r : Fin b, (P (z r) * (if bad (z r) then θ else 1)) := fun z =>
        (Finset.prod_mul_distrib).symm
      simp_rw [h1]
      exact (Fintype.prod_sum (fun (_ : Fin b) (y : Y) => P y * (if bad y then θ else 1))).symm
    rw [hfac]
    have hnn : 0 ≤ ∑ y : Y, P y * (if bad y then θ else 1) :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hP0 y) (by split_ifs <;> positivity)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ hnn hmgf_one b
  have hmarkov :
      Real.exp (A * (b : ℝ) / 2) *
        (∑ z : Fin b → Y,
          if b ≤ 2 * (Finset.univ.filter (fun r : Fin b => bad (z r))).card
          then ∏ r : Fin b, P (z r) else 0) ≤ (2 : ℝ) ^ b := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun z _ => ?_).trans hmgf_b
    have hprod_nn : 0 ≤ ∏ r : Fin b, P (z r) := Finset.prod_nonneg fun r _ => hP0 (z r)
    have hθ_prod_nn : 0 ≤ ∏ r : Fin b, if bad (z r) then θ else 1 :=
      Finset.prod_nonneg fun r _ => by split_ifs <;> positivity
    split_ifs with hc
    · rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ hprod_nn
      have hprod_eq : (∏ r : Fin b, if bad (z r) then θ else 1) =
          θ ^ (Finset.univ.filter (fun r : Fin b => bad (z r))).card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [hprod_eq]
      dsimp only [θ]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hcR : (b : ℝ) ≤ 2 * ((Finset.univ.filter (fun r : Fin b => bad (z r))).card : ℝ) := by
        exact_mod_cast hc
      nlinarith
    · rw [mul_zero]
      exact mul_nonneg hprod_nn hθ_prod_nn
  have hcancel : Real.exp (-A * (b : ℝ) / 2) * Real.exp (A * (b : ℝ) / 2) = 1 := by
    rw [← Real.exp_add]
    have h0 : -A * (b : ℝ) / 2 + A * (b : ℝ) / 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-A * (b : ℝ) / 2)).le
  rw [← mul_assoc, hcancel, one_mul, mul_comm] at hmul
  exact hmul

private lemma sum_marginal_coord {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (f : ι → α → ℝ) (hsum : ∀ i, ∑ a : α, f i a = 1) (i₀ : ι) (g : α → ℝ) :
    (∑ x : ι → α, g (x i₀) * ∏ i : ι, f i (x i)) = ∑ a : α, g a * f i₀ a := by
  let h : ι → α → ℝ := fun i a => if i = i₀ then g a * f i a else f i a
  have hprod : ∀ x : ι → α, ∏ i : ι, h i (x i) = g (x i₀) * ∏ i : ι, f i (x i) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun i => h i (x i)) (Finset.mem_univ i₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (x i)) (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, h i (x i) = ∏ i ∈ Finset.univ.erase i₀, f i (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [h, hne]
    simp only [h, ↓reduceIte, hrest]
    ring
  simp_rw [← hprod]
  rw [← Fintype.prod_sum h]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ a : α, h i a) (Finset.mem_univ i₀)]
  have hrest1 : ∏ i ∈ Finset.univ.erase i₀, (∑ a : α, h i a) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simpa [h, hne] using hsum i
  rw [hrest1, mul_one]
  simp [h]

/-- Convert any non-feedback `k`-list code `(cb, ldec)` of length `n - l * b` (`l = Nat.clog 2 k`)
    into a causal feedback code of length `n` on `W.smooth A hA` using `b`-fold majority-vote
    repetition on two disjoint-support inputs `x₀, x₁` of `W`. -/
theorem exists_feedbackCode_smooth_list_rep {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {x₀ x₁ : X} (hdisj : Disjoint (W.supp x₀) (W.supp x₁))
    (A : ℝ) (hA : 0 ≤ A)
    {n M k b : ℕ} (hM : 1 ≤ M) (hlb : Nat.clog 2 k * b ≤ n)
    (cb : Fin M → Fin (n - Nat.clog 2 k * b) → X)
    (ldec : (Fin (n - Nat.clog 2 k * b) → Y) → Finset (Fin M))
    (hcard : ∀ y₁, (ldec y₁).card ≤ k) :
    ∃ C : FeedbackCode X Y n M, ∀ m : Fin M,
      condErr (W.smooth A hA) C m ≤
        listMissProb (W.smooth A hA) cb ldec m +
          (Nat.clog 2 k : ℝ) * ((2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2)) := by
  classical
  let U : DMC X Y := W.smooth A hA
  have hMpos : 0 < M := by omega
  let l : ℕ := Nat.clog 2 k
  let n₁ : ℕ := n - l * b
  have hn₁_eq : n₁ + l * b = n := Nat.sub_add_cancel hlb
  have hcard_pow : ∀ y₁ : Fin n₁ → Y, (ldec y₁).card ≤ 2 ^ l := fun y₁ =>
    (hcard y₁).trans (Nat.le_pow_clog (by norm_num) k)
  let sufBit : Fin M → (Fin n₁ → Y) → Fin l → Bool := fun m y₁ j =>
    let S := ldec y₁
    if hm : m ∈ S then
      let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      Nat.testBit (eqv ⟨m, hm⟩).1 j.1
    else false
  let sufInput : Fin M → (Fin n₁ → Y) → Fin l → X := fun m y₁ j =>
    if sufBit m y₁ j then x₁ else x₀
  have hdiv_lt : ∀ {off : ℕ}, off < l * b → off / b < l := by
    intro off hoff
    have hb_pos : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0, mul_zero] at hoff
      omega
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hmod_lt : ∀ {off : ℕ}, off < l * b → off % b < b := by
    intro off hoff
    have hb_pos : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0, mul_zero] at hoff
      omega
    exact Nat.mod_lt off hb_pos
  have hidx_lt : ∀ (j : Fin l) (r : Fin b), n₁ + j.1 * b + r.1 < n := by
    intro j r
    have h1 : (j.1 + 1) * b ≤ l * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.2)
    have h2 : j.1 * b + b = (j.1 + 1) * b := by ring
    omega
  let enc : FeedbackEncoder X Y n M :=
    { encode := fun step m pref =>
        if hlt : step.1 < n₁ then
          cb m ⟨step.1, hlt⟩
        else
          let y₁ : Fin n₁ → Y := fun i => pref ⟨i.1, by omega⟩
          let j : Fin l := ⟨(step.1 - n₁) / b, hdiv_lt (by omega)⟩
          sufInput m y₁ j }
  let dec : FeedbackDecoder Y n M := fun y =>
    let y₁ : Fin n₁ → Y := fun i => y ⟨i.1, by omega⟩
    let y_s : Fin l → Fin b → Y := fun j r => y ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩
    let S := ldec y₁
    let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let idx : ℕ := ∑ j : Fin l, if majVoteBit (W.supp x₀) (y_s j) then 2 ^ j.1 else 0
    if hidx : idx < S.card then (eqv.symm ⟨idx, hidx⟩).1 else ⟨0, hMpos⟩
  let C : FeedbackCode X Y n M := ⟨enc, dec⟩
  refine ⟨C, fun m => ?_⟩
  let splitN : (Fin n → Y) ≃ (Fin n₁ → Y) × (Fin l → Fin b → Y) :=
    { toFun := fun y =>
        (fun i => y ⟨i.1, by omega⟩, fun j r => y ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩)
      invFun := fun p step =>
        if h : step.1 < n₁ then p.1 ⟨step.1, h⟩
        else p.2 ⟨(step.1 - n₁) / b, hdiv_lt (by omega)⟩ ⟨(step.1 - n₁) % b, hmod_lt (by omega)⟩
      left_inv := fun y => by
        funext step
        dsimp only
        split_ifs with h
        · rfl
        · congr 1
          apply Fin.ext
          dsimp only
          have hdm : b * ((step.1 - n₁) / b) + (step.1 - n₁) % b = step.1 - n₁ :=
            Nat.div_add_mod (step.1 - n₁) b
          have hcomm : ((step.1 - n₁) / b) * b = b * ((step.1 - n₁) / b) := mul_comm _ _
          omega
      right_inv := fun ⟨y₁, y_s⟩ => by
        apply Prod.ext
        · funext i; simp [i.2]
        · funext j r
          have hnot : ¬ (n₁ + j.1 * b + r.1 < n₁) := by omega
          simp only [hnot, ↓reduceDIte]
          have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le r.1) r.2
          have hsub : n₁ + j.1 * b + r.1 - n₁ = r.1 + b * j.1 := by
            have : j.1 * b = b * j.1 := mul_comm _ _
            omega
          have hq : (n₁ + j.1 * b + r.1 - n₁) / b = j.1 := by
            rw [hsub, Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt r.2, zero_add]
          have hm_eq : (n₁ + j.1 * b + r.1 - n₁) % b = r.1 := by
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
          have hlt_lb : n₁ + j.1 * b + r.1 - n₁ < l * b := by
            have := hidx_lt j r; omega
          have hj_eq : (⟨(n₁ + j.1 * b + r.1 - n₁) / b, hdiv_lt hlt_lb⟩ : Fin l) = j :=
            Fin.ext hq
          have hr_eq : (⟨(n₁ + j.1 * b + r.1 - n₁) % b, hmod_lt hlt_lb⟩ : Fin b) = r :=
            Fin.ext hm_eq
          rw [hj_eq, hr_eq] }
  have hpath_fac : ∀ (y₁ : Fin n₁ → Y) (y_s : Fin l → Fin b → Y),
      pathProb U C.enc m (splitN.symm (y₁, y_s)) =
        blockProb U (cb m) y₁ *
          ∏ j : Fin l, ∏ r : Fin b, U.prob (sufInput m y₁ j) (y_s j r) := by
    intro y₁ y_s
    let y := splitN.symm (y₁, y_s)
    unfold pathProb blockProb
    let eFin : Fin n₁ ⊕ (Fin l × Fin b) ≃ Fin n :=
      { toFun := fun s => match s with
          | Sum.inl i => ⟨i.1, by omega⟩
          | Sum.inr ⟨j, r⟩ => ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩
        invFun := fun step =>
          if h : step.1 < n₁ then Sum.inl ⟨step.1, h⟩
          else Sum.inr (⟨(step.1 - n₁) / b, hdiv_lt (by omega)⟩,
                        ⟨(step.1 - n₁) % b, hmod_lt (by omega)⟩)
        left_inv := fun s => by
          cases s with
          | inl i => simp [i.2]
          | inr p =>
            rcases p with ⟨j, r⟩
            have hnot : ¬ (n₁ + j.1 * b + r.1 < n₁) := by omega
            simp only [hnot, ↓reduceDIte]
            have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le r.1) r.2
            have hsub : n₁ + j.1 * b + r.1 - n₁ = r.1 + b * j.1 := by
              have : j.1 * b = b * j.1 := mul_comm _ _
              omega
            congr 1
            apply Prod.ext
            · apply Fin.ext; dsimp only
              rw [hsub, Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt r.2, zero_add]
            · apply Fin.ext; dsimp only
              rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
        right_inv := fun step => by
          dsimp only
          split_ifs with h
          · rfl
          · apply Fin.ext; dsimp only
            have hdm : b * ((step.1 - n₁) / b) + (step.1 - n₁) % b = step.1 - n₁ :=
              Nat.div_add_mod (step.1 - n₁) b
            have hcomm : ((step.1 - n₁) / b) * b = b * ((step.1 - n₁) / b) := mul_comm _ _
            omega }
    rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type, Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hyi : splitN.symm (y₁, y_s) ⟨i.1, by omega⟩ = y₁ i := by simp [splitN, i.2]
      have henc : C.enc.encode ⟨i.1, by omega⟩ m (prefixOf (splitN.symm (y₁, y_s)) ⟨i.1, by omega⟩) =
          cb m i := by
        simp [C, enc, i.2]
      dsimp only [eFin, Equiv.coe_fn_mk]
      rw [hyi, henc]
    · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun r _ => ?_
      have hnot : ¬ (n₁ + j.1 * b + r.1 < n₁) := by omega
      have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le r.1) r.2
      have hlt_lb : n₁ + j.1 * b + r.1 - n₁ < l * b := by
        have := hidx_lt j r; omega
      have hsub : n₁ + j.1 * b + r.1 - n₁ = r.1 + b * j.1 := by
        have : j.1 * b = b * j.1 := mul_comm _ _
        omega
      have hq : (n₁ + j.1 * b + r.1 - n₁) / b = j.1 := by
        rw [hsub, Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt r.2, zero_add]
      have hm_eq : (n₁ + j.1 * b + r.1 - n₁) % b = r.1 := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
      have hyjr : splitN.symm (y₁, y_s) ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩ = y_s j r := by
        simp only [splitN, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
        have hj_eq : (⟨(n₁ + j.1 * b + r.1 - n₁) / b, hdiv_lt hlt_lb⟩ : Fin l) = j := Fin.ext hq
        have hr_eq : (⟨(n₁ + j.1 * b + r.1 - n₁) % b, hmod_lt hlt_lb⟩ : Fin b) = r := Fin.ext hm_eq
        rw [hj_eq, hr_eq]
      have henc : C.enc.encode ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩ m
          (prefixOf (splitN.symm (y₁, y_s)) ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩) = sufInput m y₁ j := by
        change (if hlt : n₁ + j.1 * b + r.1 < n₁ then cb m ⟨n₁ + j.1 * b + r.1, hlt⟩
          else sufInput m (fun i : Fin n₁ =>
              prefixOf (splitN.symm (y₁, y_s)) ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩ ⟨i.1, by dsimp; omega⟩)
            ⟨(n₁ + j.1 * b + r.1 - n₁) / b, hdiv_lt hlt_lb⟩) = sufInput m y₁ j
        simp only [hnot, ↓reduceDIte]
        have hpref : (fun i : Fin n₁ =>
            prefixOf (splitN.symm (y₁, y_s)) ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩ ⟨i.1, by dsimp; omega⟩) = y₁ := by
          funext i
          simp [prefixOf, splitN, i.2]
        have hj_eq : (⟨(n₁ + j.1 * b + r.1 - n₁) / b, hdiv_lt hlt_lb⟩ : Fin l) = j := Fin.ext hq
        rw [hpref, hj_eq]
      dsimp only [eFin, Equiv.coe_fn_mk]
      rw [hyjr, henc]
  have hbit_prob_sum : ∀ (y₁ : Fin n₁ → Y) (j : Fin l),
      (∑ z : Fin b → Y, ∏ r : Fin b, U.prob (sufInput m y₁ j) (z r)) = 1 := by
    intro y₁ j
    rw [← Fintype.prod_sum]
    simp [U.row_sum]
  have hys_sum_one : ∀ y₁ : Fin n₁ → Y,
      (∑ y_s : Fin l → Fin b → Y, ∏ j : Fin l, ∏ r : Fin b, U.prob (sufInput m y₁ j) (y_s j r)) = 1 := by
    intro y₁
    rw [← Fintype.prod_sum (fun (j : Fin l) (z : Fin b → Y) => ∏ r : Fin b, U.prob (sufInput m y₁ j) (z r))]
    simp [hbit_prob_sum]
  have hterm_y1 : ∀ y₁ : Fin n₁ → Y,
      (∑ y_s : Fin l → Fin b → Y,
        if C.dec (splitN.symm (y₁, y_s)) = m then 0
        else pathProb U C.enc m (splitN.symm (y₁, y_s))) ≤
      (if m ∈ ldec y₁ then 0 else blockProb U (cb m) y₁) +
        blockProb U (cb m) y₁ * ((l : ℝ) * ((2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2))) := by
    intro y₁
    by_cases hm : m ∈ ldec y₁
    · simp only [hm, ↓reduceIte, zero_add]
      let S := ldec y₁
      let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      let trueIdx : ℕ := (eqv ⟨m, hm⟩).1
      have htrueIdx_lt : trueIdx < 2 ^ l := lt_of_lt_of_le (eqv ⟨m, hm⟩).2 (hcard_pow y₁)
      have hind : ∀ y_s : Fin l → Fin b → Y,
          (if C.dec (splitN.symm (y₁, y_s)) = m then (0 : ℝ) else 1) ≤
            ∑ j : Fin l, if majVoteBit (W.supp x₀) (y_s j) = sufBit m y₁ j then (0 : ℝ) else 1 := by
        intro y_s
        by_cases hdec : C.dec (splitN.symm (y₁, y_s)) = m
        · simp only [hdec, ↓reduceIte]
          exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
        · simp only [hdec, ↓reduceIte]
          have hex : ∃ j : Fin l, majVoteBit (W.supp x₀) (y_s j) ≠ sufBit m y₁ j := by
            by_contra hall
            push Not at hall
            apply hdec
            change dec (splitN.symm (y₁, y_s)) = m
            dsimp only [dec]
            have hy1_eq : (fun i : Fin n₁ => splitN.symm (y₁, y_s) ⟨i.1, by omega⟩) = y₁ := by
              funext i; simp [splitN, i.2]
            have hys_eq : (fun j : Fin l => fun r : Fin b =>
                splitN.symm (y₁, y_s) ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩) = y_s := by
              have hinv := splitN.right_inv (y₁, y_s)
              exact congr_arg Prod.snd hinv
            have hys_j : ∀ j : Fin l, (fun r : Fin b =>
                splitN.symm (y₁, y_s) ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩) = y_s j := fun j =>
              congr_fun hys_eq j
            rw [hy1_eq]
            have hidx_eq : (∑ j : Fin l, if majVoteBit (W.supp x₀)
                (fun r : Fin b => splitN.symm (y₁, y_s) ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩)
                then 2 ^ j.1 else 0) = trueIdx := by
              have hcongr : ∀ j : Fin l,
                  (if majVoteBit (W.supp x₀)
                      (fun r : Fin b => splitN.symm (y₁, y_s) ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩)
                   then 2 ^ j.1 else 0) =
                  (if Nat.testBit trueIdx j.1 then 2 ^ j.1 else 0) := by
                intro j
                rw [hys_j j, hall j]
                simp [sufBit, S, eqv, trueIdx, hm]
              simp_rw [hcongr]
              exact sum_testBit_pow_two_smooth l trueIdx htrueIdx_lt
            have hlt_card : (∑ j : Fin l, if majVoteBit (W.supp x₀)
                (fun r : Fin b => splitN.symm (y₁, y_s) ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩)
                then 2 ^ j.1 else 0) < S.card := by
              rw [hidx_eq]; exact (eqv ⟨m, hm⟩).2
            simp only [S, hlt_card, ↓reduceDIte]
            have hfin : (⟨∑ j : Fin l, if majVoteBit (W.supp x₀)
                (fun r : Fin b => splitN.symm (y₁, y_s) ⟨n₁ + j.1 * b + r.1, hidx_lt j r⟩)
                then 2 ^ j.1 else 0, hlt_card⟩ : Fin S.card) = eqv ⟨m, hm⟩ := Fin.ext hidx_eq
            rw [hfin, eqv.symm_apply_apply]
          obtain ⟨j₀, hj₀⟩ := hex
          calc (1 : ℝ)
              = if majVoteBit (W.supp x₀) (y_s j₀) = sufBit m y₁ j₀ then (0 : ℝ) else 1 := by
                simp [hj₀]
            _ ≤ ∑ j : Fin l, if majVoteBit (W.supp x₀) (y_s j) = sufBit m y₁ j then (0 : ℝ) else 1 :=
                Finset.single_le_sum
                  (f := fun j : Fin l => if majVoteBit (W.supp x₀) (y_s j) = sufBit m y₁ j then (0 : ℝ) else 1)
                  (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j₀)
      have hrewrite : ∀ y_s : Fin l → Fin b → Y,
          (if C.dec (splitN.symm (y₁, y_s)) = m then 0
           else pathProb U C.enc m (splitN.symm (y₁, y_s))) =
          (if C.dec (splitN.symm (y₁, y_s)) = m then (0 : ℝ) else 1) *
            (blockProb U (cb m) y₁ *
              ∏ j : Fin l, ∏ r : Fin b, U.prob (sufInput m y₁ j) (y_s j r)) := by
        intro y_s
        rw [hpath_fac y₁ y_s]
        split_ifs <;> ring
      simp_rw [hrewrite]
      calc ∑ y_s : Fin l → Fin b → Y,
            (if C.dec (splitN.symm (y₁, y_s)) = m then (0 : ℝ) else 1) *
              (blockProb U (cb m) y₁ *
                ∏ j : Fin l, ∏ r : Fin b, U.prob (sufInput m y₁ j) (y_s j r))
          ≤ ∑ y_s : Fin l → Fin b → Y,
              (∑ j : Fin l, if majVoteBit (W.supp x₀) (y_s j) = sufBit m y₁ j then (0 : ℝ) else 1) *
                (blockProb U (cb m) y₁ *
                  ∏ j : Fin l, ∏ r : Fin b, U.prob (sufInput m y₁ j) (y_s j r)) := by
            refine Finset.sum_le_sum fun y_s _ => mul_le_mul_of_nonneg_right (hind y_s) ?_
            exact mul_nonneg (blockProb_nonneg U (cb m) y₁)
              (Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun r _ => U.nonneg _ _)
        _ = blockProb U (cb m) y₁ *
              ∑ j : Fin l, ∑ y_s : Fin l → Fin b → Y,
                (if majVoteBit (W.supp x₀) (y_s j) = sufBit m y₁ j then (0 : ℝ) else 1) *
                  ∏ j' : Fin l, ∏ r : Fin b, U.prob (sufInput m y₁ j') (y_s j' r) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y_s _ => by ring
        _ ≤ blockProb U (cb m) y₁ * ((l : ℝ) * ((2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2))) := by
            apply mul_le_mul_of_nonneg_left _ (blockProb_nonneg U (cb m) y₁)
            have hper_j : ∀ j : Fin l,
                (∑ y_s : Fin l → Fin b → Y,
                  (if majVoteBit (W.supp x₀) (y_s j) = sufBit m y₁ j then (0 : ℝ) else 1) *
                    ∏ j' : Fin l, ∏ r : Fin b, U.prob (sufInput m y₁ j') (y_s j' r)) ≤
                (2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2) := by
              intro j
              rw [sum_marginal_coord
                (fun (j' : Fin l) (z : Fin b → Y) => ∏ r : Fin b, U.prob (sufInput m y₁ j') (z r))
                (hbit_prob_sum y₁) j
                (fun z : Fin b → Y => if majVoteBit (W.supp x₀) z = sufBit m y₁ j then (0 : ℝ) else 1)]
              let bit := sufBit m y₁ j
              let bad : Y → Prop := fun y => isBitErr (W.supp x₀) bit y = true
              have hbad_le : (∑ y : Y, if bad y then U.prob (sufInput m y₁ j) y else 0) ≤
                  Real.exp (-A) :=
                smooth_single_bit_err_le W hdisj A hA bit
              have hdom :
                  (∑ z : Fin b → Y,
                    (if majVoteBit (W.supp x₀) z = bit then (0 : ℝ) else 1) *
                      ∏ r : Fin b, U.prob (sufInput m y₁ j) (z r)) ≤
                  (∑ z : Fin b → Y,
                    if b ≤ 2 * (Finset.univ.filter (fun r : Fin b => bad (z r))).card
                    then ∏ r : Fin b, U.prob (sufInput m y₁ j) (z r) else 0) := by
                refine Finset.sum_le_sum fun z _ => ?_
                have hprod_nn : 0 ≤ ∏ r : Fin b, U.prob (sufInput m y₁ j) (z r) :=
                  Finset.prod_nonneg fun r _ => U.nonneg _ _
                by_cases hmaj : majVoteBit (W.supp x₀) z = bit
                · simp only [hmaj, ↓reduceIte, zero_mul]
                  split_ifs <;> [exact hprod_nn; exact le_rfl]
                · have hge := majVoteBit_err_imp (W.supp x₀) bit z hmaj
                  simp only [hmaj, ↓reduceIte, one_mul]
                  have hge' : b ≤ 2 * (Finset.univ.filter (fun r : Fin b => bad (z r))).card := hge
                  simp [hge']
              exact hdom.trans
                (chernoff_majority_err_le (U.prob (sufInput m y₁ j)) (U.nonneg _) (U.row_sum _)
                  bad hA hbad_le b)
            calc ∑ j : Fin l, _
                ≤ ∑ _j : Fin l, ((2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2)) :=
                  Finset.sum_le_sum fun j _ => hper_j j
              _ = (l : ℝ) * ((2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2)) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · simp only [hm, ↓reduceIte]
      have h1 : (∑ y_s : Fin l → Fin b → Y,
            if C.dec (splitN.symm (y₁, y_s)) = m then 0
            else pathProb U C.enc m (splitN.symm (y₁, y_s))) ≤ blockProb U (cb m) y₁ := by
        calc ∑ y_s : Fin l → Fin b → Y,
              (if C.dec (splitN.symm (y₁, y_s)) = m then 0
               else pathProb U C.enc m (splitN.symm (y₁, y_s)))
            ≤ ∑ y_s : Fin l → Fin b → Y, pathProb U C.enc m (splitN.symm (y₁, y_s)) :=
              Finset.sum_le_sum fun y_s _ => by
                split_ifs
                · exact pathProb_nonneg U C.enc m _
                · exact le_rfl
          _ = blockProb U (cb m) y₁ *
                ∑ y_s : Fin l → Fin b → Y,
                  ∏ j : Fin l, ∏ r : Fin b, U.prob (sufInput m y₁ j) (y_s j r) := by
              simp_rw [hpath_fac]
              exact (Finset.mul_sum _ _ _).symm
          _ = blockProb U (cb m) y₁ := by rw [hys_sum_one y₁, mul_one]
      have hnn : 0 ≤ blockProb U (cb m) y₁ * ((l : ℝ) * ((2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2))) :=
        mul_nonneg (blockProb_nonneg U (cb m) y₁) (by positivity)
      linarith
  unfold condErr listMissProb
  rw [← Equiv.sum_comp splitN.symm, Fintype.sum_prod_type]
  calc ∑ y₁ : Fin n₁ → Y, ∑ y_s : Fin l → Fin b → Y,
        (if C.dec (splitN.symm (y₁, y_s)) = m then 0
         else pathProb U C.enc m (splitN.symm (y₁, y_s)))
      ≤ ∑ y₁ : Fin n₁ → Y,
          ((if m ∈ ldec y₁ then 0 else blockProb U (cb m) y₁) +
            blockProb U (cb m) y₁ * ((l : ℝ) * ((2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2)))) :=
        Finset.sum_le_sum fun y₁ _ => hterm_y1 y₁
    _ = (∑ y₁ : Fin n₁ → Y, if m ∈ ldec y₁ then 0 else blockProb U (cb m) y₁) +
          (∑ y₁ : Fin n₁ → Y, blockProb U (cb m) y₁) *
            ((l : ℝ) * ((2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2))) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∑ y₁ : Fin n₁ → Y, if m ∈ ldec y₁ then 0 else blockProb U (cb m) y₁) +
          (l : ℝ) * ((2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2)) := by
        rw [blockProb_sum_one U (cb m), one_mul]

/-- **Finite-blocklength list + majority-vote repetition upper bound on `W.smooth A hA`**. -/
theorem optMaxErr_smooth_list_rep {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) (A : ℝ) (hA : 0 ≤ A)
    {n M k b : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hlb : Nat.clog 2 k * b ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρk : ρ ≤ (k : ℝ)) :
    optMaxErr (W.smooth A hA) n M ≤
      2 * (2 * (M : ℝ)) ^ ρ *
        Real.exp (-((n - Nat.clog 2 k * b : ℕ) : ℝ) * gallagerG (W.smooth A hA) ρ) +
      (Nat.clog 2 k : ℝ) * ((2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2)) := by
  have hMpos : 0 < M := by omega
  obtain ⟨x₀, x₁, hdisj⟩ := (two_le_disjointSupportCount_iff W).mp hr
  obtain ⟨cb, ldec, hcard, hmax⟩ :=
    exists_det_list_code_max (W.smooth A hA) (n - Nat.clog 2 k * b) M k hk hM hρ0 hρk
  obtain ⟨C, hC⟩ := exists_feedbackCode_smooth_list_rep W hdisj A hA hM hlb cb ldec hcard
  refine (optMaxErr_le (W.smooth A hA) C).trans ?_
  simp only [maxErr, hMpos, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun m _ => (hC m).trans (add_le_add (hmax m) le_rfl)

/-! ### 4. Asymptotic Lower Bound & Exact Smoothing Equality (`DI (1)`) -/

/-- Asymptotic fixed-`A` lower bound on `W.smooth A hA`: for fixed `ρ > 0`, `k ≥ max(2, ⌈ρ⌉)`,
    `l = ⌈log₂ k⌉ ≥ 1`, and `γ ∈ (0, 1)`,
    `liminf_n expMax (W.smooth A hA) n (M n) ≥ min((1 - γ) G_{W^A}(ρ) - ρ R, (γ / l)(A/2 - ln 2))`. -/
theorem liminf_expMax_smooth_ge_min {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) (A : ℝ) (hA : 0 ≤ A)
    {R ρ γ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {k : ℕ} (hk2 : 2 ≤ k) (hρk : ρ ≤ (k : ℝ))
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hlim : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop ≤
      ENNReal.ofReal R) :
    min (ENNReal.ofReal ((1 - γ) * gallagerG (W.smooth A hA) ρ - ρ * R))
        (ENNReal.ofReal ((γ / (Nat.clog 2 k : ℝ)) * (A / 2 - Real.log 2))) ≤
      Filter.liminf (fun n => expMax (W.smooth A hA) n (M n)) atTop := by
  let l : ℕ := Nat.clog 2 k
  have hl_pos : 0 < l := Nat.clog_pos (by norm_num) (by omega)
  have hlR_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
  let E₁ : ℝ := (1 - γ) * gallagerG (W.smooth A hA) ρ - ρ * R
  let E₂ : ℝ := (γ / (l : ℝ)) * (A / 2 - Real.log 2)
  refine le_of_forall_lt fun a ha => ?_
  have ha1 : a < ENNReal.ofReal E₁ := lt_of_lt_of_le ha (min_le_left _ _)
  have ha2 : a < ENNReal.ofReal E₂ := lt_of_lt_of_le ha (min_le_right _ _)
  have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha1
  have hE1_pos : 0 < E₁ := by
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at ha1; exact (not_lt_zero ha1).elim
  have hE2_pos : 0 < E₂ := by
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at ha2; exact (not_lt_zero ha2).elim
  have hA_half : 0 < A / 2 - Real.log 2 := by
    have hγl : 0 < γ / (l : ℝ) := div_pos hγ0 hlR_pos
    nlinarith [show E₂ = (γ / (l : ℝ)) * (A / 2 - Real.log 2) from rfl]
  have ha1R : a.toReal < E₁ :=
    (ENNReal.ofReal_lt_ofReal_iff hE1_pos).mp (by rwa [ENNReal.ofReal_toReal ha_ne_top])
  have ha2R : a.toReal < E₂ :=
    (ENNReal.ofReal_lt_ofReal_iff hE2_pos).mp (by rwa [ENNReal.ofReal_toReal ha_ne_top])
  let t : ℝ := (a.toReal + min E₁ E₂) / 2
  have ha_lt_t : a.toReal < t := by
    dsimp only [t]; linarith [lt_min ha1R ha2R]
  have ht_lt_E1 : t < E₁ := by
    dsimp only [t]; linarith [min_le_left E₁ E₂, lt_min ha1R ha2R]
  have ht_lt_E2 : t < E₂ := by
    dsimp only [t]; linarith [min_le_right E₁ E₂, lt_min ha1R ha2R]
  have ht_pos : 0 < t := lt_of_le_of_lt ENNReal.toReal_nonneg ha_lt_t
  let δ : ℝ := min (E₁ - t) (E₂ - t)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ht_lt_E1) (sub_pos.mpr ht_lt_E2)
  have hrate_lt : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop <
      ENNReal.ofReal (R + δ / (2 * ρ)) := by
    refine lt_of_le_of_lt hlim ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by linarith [div_pos hδ_pos (by linarith : 0 < 2 * ρ)])
  have hev_rate : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ)) < ENNReal.ofReal (R + δ / (2 * ρ)) :=
    eventually_lt_of_limsup_lt hrate_lt
  let C₁ : ℝ := 2 * Real.log 2 + ρ * Real.log 2
  let C₂ : ℝ := Real.log 2 + Real.log (l : ℝ) + (A / 2 - Real.log 2)
  let N₀ : ℕ := max 1 (max (Nat.ceil (max 0 C₁ / (δ / 2)) + 1) (Nat.ceil (max 0 C₂ / δ) + 1))
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal t ≤ expMax (W.smooth A hA) n (M n) := by
    filter_upwards [hev_rate, eventually_ge_atTop N₀] with n hn_rate hn_ge
    have hn_pos : 0 < n := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hrate_real : Real.log (M n : ℝ) / (n : ℝ) ≤ R + δ / (2 * ρ) :=
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hn_rate).le
    let b : ℕ := Nat.floor (γ * (n : ℝ) / (l : ℝ))
    have hb_le : (b : ℝ) ≤ γ * (n : ℝ) / (l : ℝ) := Nat.floor_le (by positivity)
    have hb_gt : γ * (n : ℝ) / (l : ℝ) - 1 < (b : ℝ) := by
      linarith [Nat.lt_floor_add_one (γ * (n : ℝ) / (l : ℝ))]
    have hlb_R : (l : ℝ) * (b : ℝ) ≤ γ * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hb_le hlR_pos.le
      rwa [mul_div_cancel₀ _ hlR_pos.ne'] at h1
    have hlb_le : l * b ≤ n := by
      have hR_le : ((l * b : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast hR_le
    have hrem_ge : (1 - γ) * (n : ℝ) ≤ ((n - l * b : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlb_le, Nat.cast_mul]
      linarith
    have hbound := optMaxErr_smooth_list_rep W hr A hA (by omega : 1 ≤ k) (hM n) hlb_le hρ hρk
    let term1 : ℝ := 2 * (2 * (M n : ℝ)) ^ ρ *
      Real.exp (-((n - l * b : ℕ) : ℝ) * gallagerG (W.smooth A hA) ρ)
    let term2 : ℝ := (l : ℝ) * ((2 : ℝ) ^ b * Real.exp (-A * (b : ℝ) / 2))
    have hM_Rpos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by have := hM n; omega)
    have h2M_pos : (0 : ℝ) < 2 * (M n : ℝ) := by positivity
    have hterm1_pos : 0 < term1 := by positivity
    have hterm2_pos : 0 < term2 := by positivity
    have hC1_le : C₁ ≤ (δ / 2) * (n : ℝ) := by
      have h1 : C₁ ≤ max 0 C₁ := le_max_right 0 C₁
      have hnat : Nat.ceil (max 0 C₁ / (δ / 2)) ≤ n := by omega
      have h2 : max 0 C₁ / (δ / 2) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
      have h3 := (div_le_iff₀ (by linarith : 0 < δ / 2)).mp h2
      linarith
    have hC2_le : C₂ ≤ δ * (n : ℝ) := by
      have h1 : C₂ ≤ max 0 C₂ := le_max_right 0 C₂
      have hnat : Nat.ceil (max 0 C₂ / δ) ≤ n := by omega
      have h2 : max 0 C₂ / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
      have h3 := (div_le_iff₀ hδ_pos).mp h2
      linarith
    have h2t1 : 2 * term1 ≤ Real.exp (-(n : ℝ) * t) := by
      have hlog : Real.log (2 * term1) ≤ -(n : ℝ) * t := by
        dsimp only [term1]
        have hrpow_pos : (0 : ℝ) < (2 * (M n : ℝ)) ^ ρ := Real.rpow_pos_of_pos h2M_pos ρ
        rw [Real.log_mul (by norm_num) hterm1_pos.ne',
          Real.log_mul (mul_pos (by norm_num) hrpow_pos).ne' (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) hrpow_pos.ne',
          Real.log_rpow h2M_pos, Real.log_mul (by norm_num) hM_Rpos.ne', Real.log_exp]
        have hG_nn : 0 ≤ gallagerG (W.smooth A hA) ρ := gallagerG_nonneg (W.smooth A hA) hρ.le
        have hrem_G : (1 - γ) * (n : ℝ) * gallagerG (W.smooth A hA) ρ ≤
            ((n - l * b : ℕ) : ℝ) * gallagerG (W.smooth A hA) ρ :=
          mul_le_mul_of_nonneg_right hrem_ge hG_nn
        have hrate_mul : Real.log (M n : ℝ) ≤ (n : ℝ) * (R + δ / (2 * ρ)) := by
          linarith [(div_le_iff₀ hnR).mp hrate_real]
        have hρ_rate : ρ * Real.log (M n : ℝ) ≤ (n : ℝ) * (ρ * R + δ / 2) := by
          have h1 := mul_le_mul_of_nonneg_left hrate_mul hρ.le
          have h2 : ρ * ((n : ℝ) * (R + δ / (2 * ρ))) = (n : ℝ) * (ρ * R + δ / 2) := by
            field_simp [hρ.ne']
          linarith
        have hδ1 : δ ≤ E₁ - t := min_le_left _ _
        dsimp only [C₁, E₁] at hC1_le hδ1
        nlinarith
      calc 2 * term1 = Real.exp (Real.log (2 * term1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (-(n : ℝ) * t) := Real.exp_le_exp.mpr hlog
    have h2t2 : 2 * term2 ≤ Real.exp (-(n : ℝ) * t) := by
      have hlog : Real.log (2 * term2) ≤ -(n : ℝ) * t := by
        dsimp only [term2]
        have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
        rw [Real.log_mul (by norm_num) hterm2_pos.ne',
          Real.log_mul hlR_pos.ne' (mul_pos h2pow_pos (Real.exp_pos _)).ne',
          Real.log_mul h2pow_pos.ne' (Real.exp_pos _).ne',
          Real.log_pow, Real.log_exp]
        have hE2_mul : (γ / (l : ℝ)) * (n : ℝ) * (A / 2 - Real.log 2) = (n : ℝ) * E₂ := by
          dsimp only [E₂]; ring
        have hb_exp : (n : ℝ) * E₂ - (A / 2 - Real.log 2) ≤ (b : ℝ) * (A / 2 - Real.log 2) := by
          have h1 := mul_le_mul_of_nonneg_right hb_gt.le hA_half.le
          have h2 : γ * (n : ℝ) / (l : ℝ) = (γ / (l : ℝ)) * (n : ℝ) := by ring
          rw [h2] at h1
          linarith
        have hδ2 : δ ≤ E₂ - t := min_le_right _ _
        dsimp only [C₂] at hC2_le
        nlinarith
      calc 2 * term2 = Real.exp (Real.log (2 * term2)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (-(n : ℝ) * t) := Real.exp_le_exp.mpr hlog
    have hopt_le : optMaxErr (W.smooth A hA) n (M n) ≤ Real.exp (-(n : ℝ) * t) := by
      change optMaxErr (W.smooth A hA) n (M n) ≤ term1 + term2 at hbound
      linarith
    by_cases hp0 : optMaxErr (W.smooth A hA) n (M n) ≤ 0
    · simp [expMax, errorExponent, hp0]
    · have hp_pos : 0 < optMaxErr (W.smooth A hA) n (M n) := lt_of_not_ge hp0
      have hlog_le : Real.log (optMaxErr (W.smooth A hA) n (M n)) ≤ -(n : ℝ) * t := by
        have h1 := Real.log_le_log hp_pos hopt_le
        rwa [Real.log_exp] at h1
      have hdiv_ge : t ≤ -Real.log (optMaxErr (W.smooth A hA) n (M n)) / (n : ℝ) := by
        rw [le_div_iff₀ hnR]
        linarith
      unfold expMax errorExponent
      simp only [hp0, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal hdiv_ge
  have ha_lt_ofReal_t : a < ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal ha_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr ha_lt_t
  exact lt_of_lt_of_le ha_lt_ofReal_t (le_liminf_of_le (by isBoundedDefault) hev)

/-- **Smoothing lower bound for `r(W) ≥ 2` and ALL `0 ≤ R`**:
    for every `a < spherePackingExp W R`, eventually for all sufficiently large `A ≥ 0`,
    `a ≤ liminf_n expMax (W.smooth A hA) n (M n)`. -/
theorem disjoint_smoothing_lower_eventually {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Nonempty Y] (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : 0 ≤ R)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hlim : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop ≤
      ENNReal.ofReal R)
    {a : ENNReal} (ha : a < spherePackingExp W R) :
    ∀ᶠ A : ℝ in atTop, ∀ (hA : 0 ≤ A),
      a ≤ Filter.liminf (fun n => expMax (W.smooth A hA) n (M n)) atTop := by
  rw [spherePackingExp, lt_iSup_iff] at ha
  obtain ⟨ρ, hρ_lt⟩ := ha
  rw [lt_iSup_iff] at hρ_lt
  obtain ⟨hρ_nn, ha_lt⟩ := hρ_lt
  have hρ_pos : 0 < ρ := by
    rcases eq_or_lt_of_le hρ_nn with rfl | hpos
    · simp only [gallagerG_zero, zero_mul, sub_zero, ENNReal.ofReal_zero] at ha_lt
      exact (not_lt_zero ha_lt).elim
    · exact hpos
  have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha_lt
  have hpos_rhs : 0 < gallagerG W ρ - ρ * R := by
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at ha_lt
    exact (not_lt_zero ha_lt).elim
  have ha_real_lt : a.toReal < gallagerG W ρ - ρ * R :=
    (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mp (by rwa [ENNReal.ofReal_toReal ha_ne_top])
  have hG_pos : 0 < gallagerG W ρ := by
    have hρR : 0 ≤ ρ * R := mul_nonneg hρ_pos.le hR
    linarith
  let δ : ℝ := gallagerG W ρ - ρ * R - a.toReal
  have hδ_pos : 0 < δ := sub_pos.mpr ha_real_lt
  let γ : ℝ := min (1 / 2) (δ / (4 * gallagerG W ρ))
  have hγ0 : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ1 : γ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hγG : γ * gallagerG W ρ ≤ δ / 4 := by
    have h1 : γ ≤ δ / (4 * gallagerG W ρ) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hG_pos.le
    have h3 : δ / (4 * gallagerG W ρ) * gallagerG W ρ = δ / 4 := by field_simp [hG_pos.ne']
    linarith
  have htarget_lt : a.toReal < (1 - γ) * gallagerG W ρ - ρ * R := by
    dsimp only [δ] at hγG
    nlinarith
  let k : ℕ := max 2 (Nat.ceil ρ)
  have hk2 : 2 ≤ k := le_max_left 2 _
  have hρk : ρ ≤ (k : ℝ) := (Nat.le_ceil ρ).trans (Nat.cast_le.mpr (le_max_right 2 _))
  let l : ℕ := Nat.clog 2 k
  have hl_pos : 0 < l := Nat.clog_pos (by norm_num) (by omega)
  have hlR_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
  have hG_tend : Tendsto (fun A : ℝ =>
      (1 - γ) * (if hA : 0 ≤ A then gallagerG (W.smooth A hA) ρ else 0) - ρ * R)
      atTop (nhds ((1 - γ) * gallagerG W ρ - ρ * R)) :=
    ((gallagerG_smooth_tendsto W hρ_pos.le).const_mul (1 - γ)).sub_const (ρ * R)
  have hev1 : ∀ᶠ A : ℝ in atTop,
      a.toReal < (1 - γ) * (if hA : 0 ≤ A then gallagerG (W.smooth A hA) ρ else 0) - ρ * R :=
    hG_tend.eventually (lt_mem_nhds htarget_lt)
  let A_suf : ℝ := 2 * (Real.log 2 + a.toReal * (l : ℝ) / γ)
  filter_upwards [hev1, eventually_ge_atTop (max 0 A_suf)] with A hA1 hAge hA
  simp only [hA, ↓reduceDIte] at hA1
  have hA_ge_suf : A_suf ≤ A := le_trans (le_max_right 0 A_suf) hAge
  have hA2 : a.toReal ≤ (γ / (l : ℝ)) * (A / 2 - Real.log 2) := by
    have hγl_pos : 0 < γ / (l : ℝ) := div_pos hγ0 hlR_pos
    have h1 : a.toReal * (l : ℝ) / γ ≤ A / 2 - Real.log 2 := by
      dsimp only [A_suf] at hA_ge_suf; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hγl_pos.le
    have h3 : (γ / (l : ℝ)) * (a.toReal * (l : ℝ) / γ) = a.toReal := by
      field_simp [hγ0.ne', hlR_pos.ne']
    linarith
  have hmin := liminf_expMax_smooth_ge_min W hr A hA hR hρ_pos hγ0 hγ1 hk2 hρk M hM hlim
  rw [← ENNReal.ofReal_toReal ha_ne_top]
  exact (le_min (ENNReal.ofReal_le_ofReal hA1.le) (ENNReal.ofReal_le_ofReal hA2)).trans hmin

/-- Existential form of `disjoint_smoothing_lower_eventually`. -/
theorem disjoint_smoothing_lower {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : 0 ≤ R)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hlim : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop ≤
      ENNReal.ofReal R)
    {a : ENNReal} (ha : a < spherePackingExp W R) :
    ∃ (A : ℝ) (hA : 0 ≤ A),
      a ≤ Filter.liminf (fun n => expMax (W.smooth A hA) n (M n)) atTop := by
  have hev := disjoint_smoothing_lower_eventually W hr hR M hM hlim ha
  obtain ⟨A, hA0, hA⟩ := (eventually_ge_atTop (0 : ℝ) |>.and hev).exists
  exact ⟨A, hA0, hA hA0⟩

/-- **Main Smoothing Limit Theorem (`DI (1)`)**:
    For any finite DMC `W` with `2 ≤ disjointSupportCount W`, EVERY rate `0 ≤ R` (including
    `R = 0`, `0 < R < R₀(W)`, `R = R₀(W)`, and `R > R₀(W)`), and ANY message sequence `M` with
    `∀ n, 1 ≤ M n` and `log (M n) / n → R` (covering both `exactMsgCount n R` and any
    sub-exponential `M_n → ∞` when `R = 0`):
    all four smoothing suprema AND `A → ∞` limits equal `spherePackingExp W R`. -/
theorem disjoint_smoothing_eq_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Nonempty Y] (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : 0 ≤ R)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (nhds R)) :
    (⨆ (A : ℝ) (hA : 0 ≤ A), Filter.liminf (fun n => expMax (W.smooth A hA) n (M n)) atTop) =
      spherePackingExp W R ∧
    (⨆ (A : ℝ) (hA : 0 ≤ A), Filter.liminf (fun n => expAv (W.smooth A hA) n (M n)) atTop) =
      spherePackingExp W R ∧
    (⨆ (A : ℝ) (hA : 0 ≤ A), Filter.limsup (fun n => expMax (W.smooth A hA) n (M n)) atTop) =
      spherePackingExp W R ∧
    (⨆ (A : ℝ) (hA : 0 ≤ A), Filter.limsup (fun n => expAv (W.smooth A hA) n (M n)) atTop) =
      spherePackingExp W R ∧
    Tendsto (fun A : ℝ =>
      if hA : 0 ≤ A then Filter.liminf (fun n => expMax (W.smooth A hA) n (M n)) atTop else 0)
      atTop (nhds (spherePackingExp W R)) ∧
    Tendsto (fun A : ℝ =>
      if hA : 0 ≤ A then Filter.limsup (fun n => expAv (W.smooth A hA) n (M n)) atTop else 0)
      atTop (nhds (spherePackingExp W R)) := by
  have hM_lb : ∀ R' < R, ∀ᶠ n in atTop, R' ≤ Real.log (M n : ℝ) / (n : ℝ) := fun R' hR' =>
    (hM_rate.eventually (lt_mem_nhds hR')).mono fun _ h => h.le
  have hlim_E : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop ≤
      ENNReal.ofReal R := by
    have htendE : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ)))
        atTop (nhds (ENNReal.ofReal R)) := (ENNReal.continuous_ofReal.tendsto R).comp hM_rate
    rw [htendE.limsup_eq]
  have hup : ∀ (A : ℝ) (hA : 0 ≤ A),
      Filter.limsup (fun n => expAv (W.smooth A hA) n (M n)) atTop ≤ spherePackingExp W R :=
    fun A hA => disjoint_smoothing_upper W hr M (Eventually.of_forall hM) hM_lb A hA
  have hchain : ∀ (A : ℝ) (hA : 0 ≤ A),
      Filter.liminf (fun n => expMax (W.smooth A hA) n (M n)) atTop ≤
        Filter.liminf (fun n => expAv (W.smooth A hA) n (M n)) atTop ∧
      Filter.liminf (fun n => expMax (W.smooth A hA) n (M n)) atTop ≤
        Filter.limsup (fun n => expMax (W.smooth A hA) n (M n)) atTop ∧
      Filter.liminf (fun n => expAv (W.smooth A hA) n (M n)) atTop ≤
        Filter.limsup (fun n => expAv (W.smooth A hA) n (M n)) atTop ∧
      Filter.limsup (fun n => expMax (W.smooth A hA) n (M n)) atTop ≤
        Filter.limsup (fun n => expAv (W.smooth A hA) n (M n)) atTop := by
    intro A hA
    have hpt : ∀ n, expMax (W.smooth A hA) n (M n) ≤ expAv (W.smooth A hA) n (M n) := fun n =>
      expMax_le_expAv (W.smooth A hA) n (M n) (hM n)
    refine ⟨liminf_le_liminf (Eventually.of_forall hpt),
      liminf_le_limsup,
      liminf_le_limsup,
      limsup_le_limsup (Eventually.of_forall hpt)⟩
  have hsup_lo : spherePackingExp W R ≤
      ⨆ (A : ℝ) (hA : 0 ≤ A), Filter.liminf (fun n => expMax (W.smooth A hA) n (M n)) atTop := by
    refine le_of_forall_lt fun a ha => ?_
    obtain ⟨b, hab, hblt⟩ := exists_between ha
    obtain ⟨A, hA, hbA⟩ := disjoint_smoothing_lower W hr hR M hM hlim_E hblt
    exact lt_of_lt_of_le hab (hbA.trans (le_iSup₂_of_le A hA le_rfl))
  have hsup_hi :
      (⨆ (A : ℝ) (hA : 0 ≤ A), Filter.limsup (fun n => expAv (W.smooth A hA) n (M n)) atTop) ≤
      spherePackingExp W R :=
    iSup₂_le hup
  have h1 : (⨆ (A : ℝ) (hA : 0 ≤ A),
      Filter.liminf (fun n => expMax (W.smooth A hA) n (M n)) atTop) = spherePackingExp W R := by
    refine le_antisymm ?_ hsup_lo
    exact (iSup₂_mono fun A hA => (hchain A hA).1.trans (hchain A hA).2.2.1).trans hsup_hi
  have h2 : (⨆ (A : ℝ) (hA : 0 ≤ A),
      Filter.liminf (fun n => expAv (W.smooth A hA) n (M n)) atTop) = spherePackingExp W R := by
    refine le_antisymm ?_ (hsup_lo.trans (iSup₂_mono fun A hA => (hchain A hA).1))
    exact (iSup₂_mono fun A hA => (hchain A hA).2.2.1).trans hsup_hi
  have h3 : (⨆ (A : ℝ) (hA : 0 ≤ A),
      Filter.limsup (fun n => expMax (W.smooth A hA) n (M n)) atTop) = spherePackingExp W R := by
    refine le_antisymm ?_ (hsup_lo.trans (iSup₂_mono fun A hA => (hchain A hA).2.1))
    exact (iSup₂_mono fun A hA => (hchain A hA).2.2.2).trans hsup_hi
  have h4 : (⨆ (A : ℝ) (hA : 0 ≤ A),
      Filter.limsup (fun n => expAv (W.smooth A hA) n (M n)) atTop) = spherePackingExp W R := by
    refine le_antisymm hsup_hi ?_
    exact hsup_lo.trans (iSup₂_mono fun A hA => (hchain A hA).1.trans (hchain A hA).2.2.1)
  have htend_lo : Tendsto (fun A : ℝ =>
      if hA : 0 ≤ A then Filter.liminf (fun n => expMax (W.smooth A hA) n (M n)) atTop else 0)
      atTop (nhds (spherePackingExp W R)) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨b, hab, hblt⟩ := exists_between ha
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        disjoint_smoothing_lower_eventually W hr hR M hM hlim_E hblt] with A hA hbA
      simp only [hA, ↓reduceDIte]
      exact lt_of_lt_of_le hab (hbA hA)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
      simp only [hA, ↓reduceDIte]
      exact lt_of_le_of_lt (((hchain A hA).1.trans (hchain A hA).2.2.1).trans (hup A hA)) ha
  have htend_hi : Tendsto (fun A : ℝ =>
      if hA : 0 ≤ A then Filter.limsup (fun n => expAv (W.smooth A hA) n (M n)) atTop else 0)
      atTop (nhds (spherePackingExp W R)) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨b, hab, hblt⟩ := exists_between ha
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        disjoint_smoothing_lower_eventually W hr hR M hM hlim_E hblt] with A hA hbA
      simp only [hA, ↓reduceDIte]
      exact lt_of_lt_of_le hab ((hbA hA).trans ((hchain A hA).1.trans (hchain A hA).2.2.1))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
      simp only [hA, ↓reduceDIte]
      exact lt_of_le_of_lt (hup A hA) ha
  exact ⟨h1, h2, h3, h4, htend_lo, htend_hi⟩

/-- Specialization of `DI (1)` to `smoothLimExp W R = spherePackingExp W R` for all `0 ≤ R`. -/
theorem smoothLimExp_eq_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Nonempty Y] (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : 0 ≤ R) :
    smoothLimExp W R = spherePackingExp W R :=
  (disjoint_smoothing_eq_spherePacking W hr hR (fun n => exactMsgCount n R)
    (fun n => exactMsgCount_pos n R) (tendsto_log_exactMsgCount_div hR)).2.1

/-- Specialization of `DI (1)` to `smoothLimSupExp W R = spherePackingExp W R` for all `0 ≤ R`. -/
theorem smoothLimSupExp_eq_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Nonempty Y] (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : 0 ≤ R) :
    smoothLimSupExp W R = spherePackingExp W R :=
  (disjoint_smoothing_eq_spherePacking W hr hR (fun n => exactMsgCount n R)
    (fun n => exactMsgCount_pos n R) (tendsto_log_exactMsgCount_div hR)).2.2.2.1

/-- Specialization of `DI (1)` to `smoothLimMaxExp W R = spherePackingExp W R` for all `0 ≤ R`. -/
theorem smoothLimMaxExp_eq_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Nonempty Y] (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : 0 ≤ R) :
    smoothLimMaxExp W R = spherePackingExp W R :=
  (disjoint_smoothing_eq_spherePacking W hr hR (fun n => exactMsgCount n R)
    (fun n => exactMsgCount_pos n R) (tendsto_log_exactMsgCount_div hR)).1

/-- Specialization of `DI (1)` to `smoothLimSupMaxExp W R = spherePackingExp W R` for all `0 ≤ R`. -/
theorem smoothLimSupMaxExp_eq_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Nonempty Y] (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : 0 ≤ R) :
    smoothLimSupMaxExp W R = spherePackingExp W R :=
  (disjoint_smoothing_eq_spherePacking W hr hR (fun n => exactMsgCount n R)
    (fun n => exactMsgCount_pos n R) (tendsto_log_exactMsgCount_div hR)).2.2.1

end FeedbackDMC.TrackC
