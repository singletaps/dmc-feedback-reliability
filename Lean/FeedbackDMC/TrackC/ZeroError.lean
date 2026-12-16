module

public import FeedbackDMC.SupportGeom
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Track C: Zero-Error Regimes for Channels with Disjoint-Support Row Pairs (`r(W) ≥ 2`)

Implements the zero-error coding theorems for finite DMCs with `2 ≤ disjointSupportCount W`:
- Binary error-free bit transmission on a disjoint-support input pair (`encodeBit`, `decodeBits`,
  `decodeBits_eq_of_consistent`), reused in `ListCoding.lean`.
- Single-step vertex rounding on an optimal support-game input distribution `U ∈ optInputDists W`
  and finite-horizon zero-error contraction + binary suffix (`zero_error_of_steps`).
- Sub-critical zero-error coding (`zero_error_of_limsup_lt_R0`, `zero_error_of_real_limsup_lt_R0`,
  `zero_error_of_lt_R0`) for all rates strictly below `R₀(W)`.
- Non-adaptive base-`r` zero-error coding (`zero_error_pow_disjoint`) and exact critical packing
  (`zero_error_of_disjoint_eq_kappa`) when `r(W) = κ(W) ≥ 2`.
- Zero-error rate-limit witness sequences at `R = R₀(W)` (`exists_zero_error_seq_at_R0`) and
  `R = 0` (`exists_zero_error_seq_at_zero`).
-/

@[expose] public section

namespace FeedbackDMC.TrackC

open Finset BigOperators Filter Topology

/-! ### 1. Zero-Error Exponent Helpers & Binary Disjoint-Input Encoding -/

lemma optAvgErr_eq_zero_of_optMaxErr_eq_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (hM : 1 ≤ M) (h : optMaxErr W n M = 0) :
    optAvgErr W n M = 0 := by
  have hMpos : 0 < M := by omega
  exact le_antisymm ((optAvgErr_le_optMaxErr W n M hMpos).trans (le_of_eq h))
    (optAvgErr_nonneg W n M hMpos)

lemma expMax_eq_top_of_optMaxErr_eq_zero {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (h : optMaxErr W n M = 0) :
    expMax W n M = ⊤ := by
  simp [expMax, errorExponent, h]

lemma expAv_eq_top_of_optMaxErr_eq_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (hM : 1 ≤ M) (h : optMaxErr W n M = 0) :
    expAv W n M = ⊤ := by
  have havg := optAvgErr_eq_zero_of_optMaxErr_eq_zero W hM h
  simp [expAv, errorExponent, havg]

/-- Encode bit `k` of a natural number `idx` using two channel inputs `x₀` (bit 0) and `x₁` (bit 1). -/
def encodeBit {X : Type*} (x₀ x₁ : X) (idx k : ℕ) : X :=
  if Nat.testBit idx k then x₁ else x₀

/-- Decode an `s`-bit natural number from `s` channel outputs by testing membership in `W.supp x₀`. -/
noncomputable def decodeBits {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (x₀ : X) (s : ℕ) (suf : Fin s → Y) : ℕ := by
  classical
  exact ∑ k : Fin s, if suf k ∈ W.supp x₀ then 0 else 2 ^ k.1

private lemma sum_testBit_pow_two : ∀ (s idx : ℕ), idx < 2 ^ s →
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
    rw [htail, sum_testBit_pow_two s (idx / 2) hdiv]
    have h0 : (if Nat.testBit idx (0 : Fin (s + 1)).1 then 2 ^ (0 : Fin (s + 1)).1 else 0) =
        idx % 2 := by
      change (if Nat.testBit idx 0 then 1 else 0) = idx % 2
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one idx with hmod | hmod <;> simp [hmod]
    rw [h0]
    omega

/-- Exact decoding of `decodeBits` whenever `x₀, x₁` have disjoint positive supports and every
    output symbol lies in the support of the transmitted bit symbol. -/
lemma decodeBits_eq_of_consistent {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {x₀ x₁ : X} (hdisj : Disjoint (W.supp x₀) (W.supp x₁))
    {s idx : ℕ} (hidx : idx < 2 ^ s) {suf : Fin s → Y}
    (hcons : ∀ k : Fin s, suf k ∈ W.supp (encodeBit x₀ x₁ idx k.1)) :
    decodeBits W x₀ s suf = idx := by
  classical
  unfold decodeBits
  have hterm : ∀ k : Fin s,
      (if suf k ∈ W.supp x₀ then 0 else 2 ^ k.1) =
      (if Nat.testBit idx k.1 then 2 ^ k.1 else 0) := by
    intro k
    have hk := hcons k
    unfold encodeBit at hk
    cases hb : Nat.testBit idx k.1
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      simp [hk]
    · simp only [hb, ↓reduceIte] at hk ⊢
      have hnot : suf k ∉ W.supp x₀ := fun h0 => Finset.disjoint_left.mp hdisj h0 hk
      simp [hnot]
  simp_rw [hterm]
  exact sum_testBit_pow_two s idx hidx

lemma pathProb_pos_imp_mem_supp {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} {enc : FeedbackEncoder X Y n M} {m : Fin M} {y : Fin n → Y}
    (hp : 0 < pathProb W enc m y) (t : Fin n) :
    y t ∈ W.supp (enc.encode t m (prefixOf y t)) := by
  rw [W.mem_supp_iff]
  by_contra hle
  push Not at hle
  have h0 : W.prob (enc.encode t m (prefixOf y t)) (y t) = 0 := le_antisymm hle (W.nonneg _ _)
  have hprod0 : pathProb W enc m y = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ t) h0
  linarith

/-! ### 2. Single-Step Vertex Rounding and Finite-Horizon Contraction -/

/-- Integer vertex rounding of an input distribution `U` for `m` surviving messages,
    placing rounding slack on the designated vertex `x₀`. -/
noncomputable def roundCount {X : Type*} [Fintype X]
    (U : Simplex X) (x₀ : X) (m : ℕ) (x : X) : ℕ := by
  classical
  exact if x = x₀ then
    m - ∑ x' ∈ Finset.univ.erase x₀, Nat.floor ((m : ℝ) * U x')
  else
    Nat.floor ((m : ℝ) * U x)

private lemma sum_erase_floor_le {X : Type*} [Fintype X] [DecidableEq X]
    (U : Simplex X) (x₀ : X) (m : ℕ) :
    ∑ x' ∈ Finset.univ.erase x₀, Nat.floor ((m : ℝ) * U x') ≤ m := by
  have hR : ((∑ x' ∈ Finset.univ.erase x₀, Nat.floor ((m : ℝ) * U x') : ℕ) : ℝ) ≤ (m : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ x' ∈ Finset.univ.erase x₀, (Nat.floor ((m : ℝ) * U x') : ℝ)
        ≤ ∑ x' ∈ Finset.univ.erase x₀, (m : ℝ) * U x' :=
          Finset.sum_le_sum fun x' _ =>
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (U.nonneg x'))
      _ ≤ ∑ x' : X, (m : ℝ) * U x' :=
          Finset.sum_le_univ_sum_of_nonneg fun x' => mul_nonneg (Nat.cast_nonneg m) (U.nonneg x')
      _ = (m : ℝ) := by rw [← Finset.mul_sum, U.sum_eq_one, mul_one]
  exact_mod_cast hR

lemma sum_roundCount {X : Type*} [Fintype X]
    (U : Simplex X) (x₀ : X) (m : ℕ) :
    ∑ x : X, roundCount U x₀ m x = m := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (roundCount U x₀ m) (Finset.mem_univ x₀)]
  have h1 : roundCount U x₀ m x₀ = m - ∑ x' ∈ Finset.univ.erase x₀, Nat.floor ((m : ℝ) * U x') := by
    simp [roundCount]
  have h2 : ∑ x ∈ Finset.univ.erase x₀, roundCount U x₀ m x =
      ∑ x ∈ Finset.univ.erase x₀, Nat.floor ((m : ℝ) * U x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
    simp [roundCount, hne]
  rw [h1, h2]
  exact Nat.sub_add_cancel (sum_erase_floor_le U x₀ m)

lemma roundCount_le_real_ne {X : Type*} [Fintype X]
    (U : Simplex X) (x₀ : X) (m : ℕ) {x : X} (hx : x ≠ x₀) :
    (roundCount U x₀ m x : ℝ) ≤ (m : ℝ) * U x := by
  classical
  simp only [roundCount, hx, ↓reduceIte]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (U.nonneg x))

lemma roundCount_le_real_eq {X : Type*} [Fintype X]
    (U : Simplex X) (x₀ : X) (m : ℕ) :
    (roundCount U x₀ m x₀ : ℝ) ≤ (m : ℝ) * U x₀ + (Fintype.card X : ℝ) := by
  classical
  have hle := sum_erase_floor_le U x₀ m
  have hcast : (roundCount U x₀ m x₀ : ℝ) =
      (m : ℝ) - ∑ x' ∈ Finset.univ.erase x₀, (Nat.floor ((m : ℝ) * U x') : ℝ) := by
    simp only [roundCount, ↓reduceIte]
    rw [Nat.cast_sub hle, Nat.cast_sum]
  rw [hcast]
  have hm_eq : (m : ℝ) = (m : ℝ) * U x₀ + ∑ x' ∈ Finset.univ.erase x₀, (m : ℝ) * U x' := by
    calc (m : ℝ) = (m : ℝ) * ∑ x : X, U x := by rw [U.sum_eq_one, mul_one]
      _ = ∑ x : X, (m : ℝ) * U x := Finset.mul_sum _ _ _
      _ = (m : ℝ) * U x₀ + ∑ x' ∈ Finset.univ.erase x₀, (m : ℝ) * U x' :=
          (Finset.add_sum_erase Finset.univ (fun x : X => (m : ℝ) * U x) (Finset.mem_univ x₀)).symm
  have hdiff : (m : ℝ) - ∑ x' ∈ Finset.univ.erase x₀, (Nat.floor ((m : ℝ) * U x') : ℝ) =
      (m : ℝ) * U x₀ + ∑ x' ∈ Finset.univ.erase x₀, ((m : ℝ) * U x' - (Nat.floor ((m : ℝ) * U x') : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    linarith
  rw [hdiff]
  have hgap : ∑ x' ∈ Finset.univ.erase x₀, ((m : ℝ) * U x' - (Nat.floor ((m : ℝ) * U x') : ℝ)) ≤
      (Fintype.card X : ℝ) := by
    calc ∑ x' ∈ Finset.univ.erase x₀, ((m : ℝ) * U x' - (Nat.floor ((m : ℝ) * U x') : ℝ))
        ≤ ∑ _x' ∈ Finset.univ.erase x₀, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x' _ => ?_
          linarith [Nat.lt_floor_add_one ((m : ℝ) * U x')]
      _ = ((Finset.univ.erase x₀).card : ℝ) := by simp
      _ ≤ (Fintype.card X : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase x₀))
  linarith

lemma sum_supp_roundCount_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {U : Simplex X} (hU : U ∈ optInputDists W) (x₀ : X) (m : ℕ) (y : Y)
    [DecidablePred (fun x : X => y ∈ W.supp x)] :
    ((∑ x ∈ Finset.univ.filter (fun x : X => y ∈ W.supp x), roundCount U x₀ m x : ℕ) : ℝ) ≤
      (m : ℝ) / kappa W + (Fintype.card X : ℝ) := by
  rw [Nat.cast_sum]
  let A : Finset X := Finset.univ.filter (fun x : X => y ∈ W.supp x)
  have hsum_le : ∑ x ∈ A, (roundCount U x₀ m x : ℝ) ≤
      (∑ x ∈ A, (m : ℝ) * U x) + (Fintype.card X : ℝ) := by
    classical
    by_cases hx₀ : x₀ ∈ A
    · rw [← Finset.add_sum_erase A (fun x => (roundCount U x₀ m x : ℝ)) hx₀,
        ← Finset.add_sum_erase A (fun x => (m : ℝ) * U x) hx₀]
      have h1 := roundCount_le_real_eq U x₀ m
      have h2 : ∑ x ∈ A.erase x₀, (roundCount U x₀ m x : ℝ) ≤
          ∑ x ∈ A.erase x₀, (m : ℝ) * U x :=
        Finset.sum_le_sum fun x hx => roundCount_le_real_ne U x₀ m (Finset.ne_of_mem_erase hx)
      linarith
    · have hle : ∑ x ∈ A, (roundCount U x₀ m x : ℝ) ≤ ∑ x ∈ A, (m : ℝ) * U x :=
        Finset.sum_le_sum fun x hx =>
          roundCount_le_real_ne U x₀ m (fun h => hx₀ (h ▸ hx))
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
  have hcol : ∑ x ∈ A, (m : ℝ) * U x = (m : ℝ) * colLoad W U y := by
    rw [← Finset.mul_sum, colLoad_eq_sum_supp]
    congr 1
    dsimp only [A]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : y ∈ W.supp x <;> simp [h]
  have hload : (m : ℝ) * colLoad W U y ≤ (m : ℝ) / kappa W := by
    calc (m : ℝ) * colLoad W U y
        ≤ (m : ℝ) * (1 / kappa W) := mul_le_mul_of_nonneg_left (hU y) (Nat.cast_nonneg m)
      _ = (m : ℝ) / kappa W := by ring
  exact hsum_le.trans (by linarith)

/-- Deterministic partition of a surviving subset `S` across `X` with exact fiber sizes `cnt`. -/
noncomputable def assignPartition {X : Type*} [Fintype X] {M : ℕ}
    (x₀ : X) (S : Finset (Fin M)) (cnt : X → ℕ) (hcnt : ∑ x : X, cnt x = S.card) :
    Fin M → X := by
  classical
  let eqv : S ≃ Σ x : X, Fin (cnt x) := Fintype.equivOfCardEq (by simp [hcnt])
  exact fun m => if hm : m ∈ S then (eqv ⟨m, hm⟩).1 else x₀

lemma card_filter_assignPartition {X : Type*} [Fintype X] {M : ℕ}
    (x₀ : X) (S : Finset (Fin M)) (cnt : X → ℕ) (hcnt : ∑ x : X, cnt x = S.card) (x : X)
    [DecidableEq X] :
    (S.filter (fun m => assignPartition x₀ S cnt hcnt m = x)).card = cnt x := by
  classical
  let eqv : S ≃ Σ x' : X, Fin (cnt x') := Fintype.equivOfCardEq (by simp [hcnt])
  have hassign : ∀ m (hm : m ∈ S), assignPartition x₀ S cnt hcnt m = (eqv ⟨m, hm⟩).1 := by
    intro m hm
    simp only [assignPartition, hm, ↓reduceDIte]
    rfl
  rw [← Fintype.card_fin (cnt x)]
  refine Finset.card_bij (fun m hm => ?_) ?_ ?_ ?_
  · have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
    have hxeq : (eqv ⟨m, hmS⟩).1 = x := by
      have h := (Finset.mem_filter.mp hm).2
      rw [hassign m hmS] at h
      exact h
    exact ⟨(eqv ⟨m, hmS⟩).2.1, hxeq ▸ (eqv ⟨m, hmS⟩).2.2⟩
  · intro _ _; exact Finset.mem_univ _
  · intro m₁ hm₁ m₂ hm₂ heq
    have hm₁S : m₁ ∈ S := (Finset.mem_filter.mp hm₁).1
    have hm₂S : m₂ ∈ S := (Finset.mem_filter.mp hm₂).1
    have hx₁ : (eqv ⟨m₁, hm₁S⟩).1 = x := by
      have h := (Finset.mem_filter.mp hm₁).2; rw [hassign m₁ hm₁S] at h; exact h
    have hx₂ : (eqv ⟨m₂, hm₂S⟩).1 = x := by
      have h := (Finset.mem_filter.mp hm₂).2; rw [hassign m₂ hm₂S] at h; exact h
    have hval : (eqv ⟨m₁, hm₁S⟩).2.1 = (eqv ⟨m₂, hm₂S⟩).2.1 := congrArg Fin.val heq
    have hsig : eqv ⟨m₁, hm₁S⟩ = eqv ⟨m₂, hm₂S⟩ := by
      cases h1 : eqv ⟨m₁, hm₁S⟩ with | mk a₁ i₁ =>
      cases h2 : eqv ⟨m₂, hm₂S⟩ with | mk a₂ i₂ =>
      rw [h1] at hx₁ hval; rw [h2] at hx₂ hval
      subst hx₁; subst hx₂
      congr 1
      exact Fin.ext hval
    exact congrArg Subtype.val (eqv.injective hsig)
  · intro i _
    let a : S := eqv.symm ⟨x, i⟩
    refine ⟨a.1, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨a.2, ?_⟩
      rw [hassign a.1 a.2]
      have ha : eqv ⟨a.1, a.2⟩ = ⟨x, i⟩ := eqv.apply_symm_apply ⟨x, i⟩
      exact congrArg Sigma.fst ha
    · apply Fin.ext
      dsimp only
      have ha : eqv ⟨a.1, a.2⟩ = ⟨x, i⟩ := eqv.apply_symm_apply ⟨x, i⟩
      have hval : (eqv ⟨a.1, a.2⟩).2.1 = i.1 := by rw [ha]
      exact hval

lemma card_filter_supp_assignPartition {X Y : Type*} [Fintype X] [Fintype Y] {M : ℕ}
    (W : DMC X Y) (x₀ : X) (S : Finset (Fin M)) (cnt : X → ℕ) (hcnt : ∑ x : X, cnt x = S.card)
    (y : Y)
    [DecidablePred (fun m : Fin M => y ∈ W.supp (assignPartition x₀ S cnt hcnt m))]
    [DecidablePred (fun x : X => y ∈ W.supp x)] :
    (S.filter (fun m => y ∈ W.supp (assignPartition x₀ S cnt hcnt m))).card =
      ∑ x ∈ Finset.univ.filter (fun x : X => y ∈ W.supp x), cnt x := by
  let _ := Classical.decEq X
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := S.filter (fun m => y ∈ W.supp (assignPartition x₀ S cnt hcnt m)))
    (t := Finset.univ.filter (fun x : X => y ∈ W.supp x))
    (f := assignPartition x₀ S cnt hcnt)
    (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
  rw [hfib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hyx : y ∈ W.supp x := (Finset.mem_filter.mp hx).2
  have hset : (S.filter (fun m => y ∈ W.supp (assignPartition x₀ S cnt hcnt m))).filter
      (fun m => assignPartition x₀ S cnt hcnt m = x) =
      S.filter (fun m => assignPartition x₀ S cnt hcnt m = x) := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hmS, _⟩, heq⟩; exact ⟨hmS, heq⟩
    · rintro ⟨hmS, heq⟩; exact ⟨⟨hmS, heq ▸ hyx⟩, heq⟩
  rw [hset]
  exact card_filter_assignPartition x₀ S cnt hcnt x

/-- Single contraction step assignment function given the current surviving message set `S`. -/
noncomputable def contractAssign {X : Type*} [Fintype X] {M : ℕ}
    (U : Simplex X) (x₀ : X) (S : Finset (Fin M)) : Fin M → X :=
  assignPartition x₀ S (roundCount U x₀ S.card) (sum_roundCount U x₀ S.card)

/-- Recursive surviving-message set after `t` contraction steps on output history `y : Fin t → Y`. -/
noncomputable def survSet {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) (x₀ : X) (M : ℕ) :
    (t : ℕ) → (Fin t → Y) → Finset (Fin M)
  | 0, _ => Finset.univ
  | t + 1, y => by
    classical
    let S := survSet W U x₀ M t (fun i => y i.castSucc)
    exact S.filter (fun m => y (Fin.last t) ∈ W.supp (contractAssign U x₀ S m))

lemma survSet_card_bound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hκ2 : 2 ≤ kappa W) {U : Simplex X} (hU : U ∈ optInputDists W)
    (x₀ : X) (M : ℕ) :
    ∀ (t : ℕ) (y : Fin t → Y),
      ((survSet W U x₀ M t y).card : ℝ) ≤ (M : ℝ) / (kappa W) ^ t + 2 * (Fintype.card X : ℝ)
  | 0, _ => by
    simp only [survSet, Finset.card_univ, Fintype.card_fin, pow_zero, div_one]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
  | t + 1, y => by
    classical
    have hκpos : 0 < kappa W := by linarith
    let yprev : Fin t → Y := fun i => y i.castSucc
    let S := survSet W U x₀ M t yprev
    have hih : (S.card : ℝ) ≤ (M : ℝ) / (kappa W) ^ t + 2 * (Fintype.card X : ℝ) :=
      survSet_card_bound W hκ2 hU x₀ M t yprev
    have hstep1 : ((survSet W U x₀ M (t + 1) y).card : ℝ) ≤
        (S.card : ℝ) / kappa W + (Fintype.card X : ℝ) := by
      have hcard_eq : (survSet W U x₀ M (t + 1) y).card =
          ∑ x ∈ Finset.univ.filter (fun x : X => y (Fin.last t) ∈ W.supp x),
            roundCount U x₀ S.card x := by
        unfold survSet contractAssign
        dsimp only
        convert card_filter_supp_assignPartition W x₀ S (roundCount U x₀ S.card)
          (sum_roundCount U x₀ S.card) (y (Fin.last t))
      rw [hcard_eq]
      exact sum_supp_roundCount_le W hU x₀ S.card (y (Fin.last t))
    have hstep2 : (S.card : ℝ) / kappa W ≤
        ((M : ℝ) / (kappa W) ^ t + 2 * (Fintype.card X : ℝ)) / kappa W :=
      div_le_div_of_nonneg_right hih hκpos.le
    have hdiv : ((M : ℝ) / (kappa W) ^ t + 2 * (Fintype.card X : ℝ)) / kappa W =
        (M : ℝ) / (kappa W) ^ (t + 1) + (2 * (Fintype.card X : ℝ)) / kappa W := by
      rw [add_div, div_div, pow_succ]
    have hhalf : (2 * (Fintype.card X : ℝ)) / kappa W ≤ (Fintype.card X : ℝ) := by
      rw [div_le_iff₀ hκpos]
      have hX : (0 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith

/-- **Finite-horizon zero-error contraction + binary suffix theorem**:
    if `r(W) ≥ 2`, `1 ≤ M`, `t + ⌈log₂(2|X|+1)⌉ ≤ n`, and `M ≤ κ(W)^t`, then `P_max^*(n, M) = 0`. -/
theorem zero_error_of_steps {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {n M t : ℕ}
    (hM : 1 ≤ M) (ht : t + Nat.clog 2 (2 * Fintype.card X + 1) ≤ n)
    (hMt : (M : ℝ) ≤ (kappa W) ^ t) :
    optMaxErr W n M = 0 := by
  classical
  have hMpos : 0 < M := by omega
  obtain ⟨xₐ, x_b, hdisj⟩ := (two_le_disjointSupportCount_iff W).mp hr
  obtain ⟨p, hp0, hp1, _, hUmem⟩ := exists_rat_optInput W
  let U : Simplex X := Simplex.ofRat p hp0 hp1
  have hU : U ∈ optInputDists W := hUmem
  let s_suf : ℕ := Nat.clog 2 (2 * Fintype.card X + 1)
  have hκ2 : 2 ≤ kappa W := two_le_kappa_of_two_le_disjoint W hr
  have hκpos : 0 < kappa W := by linarith
  have hcard_le : ∀ y_t : Fin t → Y, (survSet W U xₐ M t y_t).card ≤ 2 * Fintype.card X + 1 := by
    intro y_t
    have hb := survSet_card_bound W hκ2 hU xₐ M t y_t
    have hdiv : (M : ℝ) / (kappa W) ^ t ≤ 1 :=
      (div_le_one (pow_pos hκpos t)).mpr hMt
    have hR : ((survSet W U xₐ M t y_t).card : ℝ) ≤ ((2 * Fintype.card X + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  have hcard_pow : ∀ y_t : Fin t → Y, (survSet W U xₐ M t y_t).card ≤ 2 ^ s_suf := fun y_t =>
    (hcard_le y_t).trans (Nat.le_pow_clog (by norm_num) (2 * Fintype.card X + 1))
  let enc : FeedbackEncoder X Y n M :=
    { encode := fun step m pref =>
        if hlt : step.1 < t then
          contractAssign U xₐ (survSet W U xₐ M step.1 pref) m
        else if hsuf : step.1 < t + s_suf then
          let y_t : Fin t → Y := fun i => pref ⟨i.1, by omega⟩
          let S := survSet W U xₐ M t y_t
          if hm : m ∈ S then
            let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
            encodeBit xₐ x_b (eqv ⟨m, hm⟩).1 (step.1 - t)
          else xₐ
        else xₐ }
  let dec : FeedbackDecoder Y n M := fun y =>
    let y_t : Fin t → Y := fun i => y ⟨i.1, by omega⟩
    let S := survSet W U xₐ M t y_t
    let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let suf : Fin s_suf → Y := fun k => y ⟨t + k.1, by omega⟩
    let idx := decodeBits W xₐ s_suf suf
    if hidx : idx < S.card then (eqv.symm ⟨idx, hidx⟩).1 else ⟨0, hMpos⟩
  let C : FeedbackCode X Y n M := ⟨enc, dec⟩
  have hcond0 : ∀ m : Fin M, condErr W C m = 0 := by
    intro m
    unfold condErr
    refine Finset.sum_eq_zero fun y _ => ?_
    rcases eq_or_lt_of_le (pathProb_nonneg W C.enc m y) with hp0 | hppos
    · rw [← hp0]; simp
    · have hsupp : ∀ step : Fin n, y step ∈ W.supp (enc.encode step m (prefixOf y step)) :=
        pathProb_pos_imp_mem_supp W hppos
      have hmem_k : ∀ (k : ℕ) (hk : k ≤ t),
          m ∈ survSet W U xₐ M k (fun i => y ⟨i.1, by omega⟩) := by
        intro k hk
        induction k with
        | zero => simp [survSet]
        | succ k ih =>
          have hk' : k < t := by omega
          have hkn : k < n := by omega
          have hmprev : m ∈ survSet W U xₐ M k (fun i => y ⟨i.1, by omega⟩) := ih (by omega)
          change m ∈ (survSet W U xₐ M k (fun i => y ⟨i.1, by omega⟩)).filter _
          rw [Finset.mem_filter]
          refine ⟨hmprev, ?_⟩
          have hst := hsupp ⟨k, hkn⟩
          simp only [enc, hk', ↓reduceDIte] at hst
          exact hst
      have hmS : m ∈ survSet W U xₐ M t (fun i => y ⟨i.1, by omega⟩) := hmem_k t le_rfl
      let y_t : Fin t → Y := fun i => y ⟨i.1, by omega⟩
      let S := survSet W U xₐ M t y_t
      let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      let suf : Fin s_suf → Y := fun k => y ⟨t + k.1, by omega⟩
      have hcons : ∀ k : Fin s_suf, suf k ∈ W.supp (encodeBit xₐ x_b (eqv ⟨m, hmS⟩).1 k.1) := by
        intro k
        have hstep_n : t + k.1 < n := by omega
        have hnotlt : ¬ (t + k.1 < t) := by omega
        have hltsuf : t + k.1 < t + s_suf := by omega
        have hst := hsupp ⟨t + k.1, hstep_n⟩
        simp only [enc, hnotlt, hltsuf, ↓reduceDIte] at hst
        have hpref_eq : (fun i : Fin t => prefixOf y ⟨t + k.1, hstep_n⟩ ⟨i.1, by dsimp; omega⟩) = y_t := rfl
        have hsub : t + k.1 - t = k.1 := Nat.add_sub_cancel_left t k.1
        rw [hpref_eq, hsub] at hst
        simp only [y_t, hmS, ↓reduceDIte] at hst
        exact hst
      have hidx_lt : (eqv ⟨m, hmS⟩).1 < 2 ^ s_suf :=
        lt_of_lt_of_le (eqv ⟨m, hmS⟩).2 (hcard_pow y_t)
      have hdec_idx : decodeBits W xₐ s_suf suf = (eqv ⟨m, hmS⟩).1 :=
        decodeBits_eq_of_consistent W hdisj hidx_lt hcons
      have hdec_eq : C.dec y = m := by
        change dec y = m
        dsimp only [dec]
        have hlt_card : decodeBits W xₐ s_suf suf < S.card := by
          rw [hdec_idx]; exact (eqv ⟨m, hmS⟩).2
        simp only [y_t, S, suf, hlt_card, ↓reduceDIte]
        have hfin : (⟨decodeBits W xₐ s_suf suf, hlt_card⟩ : Fin S.card) = eqv ⟨m, hmS⟩ :=
          Fin.ext hdec_idx
        rw [hfin, eqv.symm_apply_apply]
      simp [hdec_eq]
  have hmax0 : maxErr W C = 0 := by
    simp only [maxErr, hMpos, ↓reduceDIte]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun m _ => le_of_eq (hcond0 m)
    · have h0 := Finset.le_sup' (condErr W C) (Finset.mem_univ (⟨0, hMpos⟩ : Fin M))
      linarith [hcond0 ⟨0, hMpos⟩]
  exact le_antisymm ((optMaxErr_le W C).trans (le_of_eq hmax0)) (optMaxErr_nonneg W n M hMpos)

/-! ### 3. Sub-Critical Zero-Error Theorems (`R < R₀(W)`) -/

/-- For any message sequence `M` with `∀ n, 1 ≤ M n` and `ENNReal` rate `limsup < R₀(W)`,
    a channel with `r(W) ≥ 2` achieves exact zero error for all sufficiently large `n`. -/
theorem zero_error_of_limsup_lt_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hlim : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop <
      ENNReal.ofReal (R0 W)) :
    ∀ᶠ n in atTop, optMaxErr W n (M n) = 0 ∧ expMax W n (M n) = ⊤ ∧ expAv W n (M n) = ⊤ := by
  have hR0_pos : 0 < R0 W := R0_pos_of_two_le_disjoint W hr
  have hκ_pos : 0 < kappa W := kappa_pos W
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlim
  have hr_ne_top : r ≠ ⊤ := ne_top_of_lt hr_lt
  let R' : ℝ := r.toReal
  have hR'_lt : R' < R0 W := by
    have h1 : ENNReal.ofReal R' = r := ENNReal.ofReal_toReal hr_ne_top
    rw [← h1] at hr_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hR0_pos).mp hr_lt
  have hgap : 0 < R0 W - R' := sub_pos.mpr hR'_lt
  have hev_lt : ∀ᶠ n in atTop, ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ)) < r :=
    eventually_lt_of_limsup_lt hr_gt
  let s_suf : ℕ := Nat.clog 2 (2 * Fintype.card X + 1)
  let N₀ : ℕ := max (s_suf + 1) (Nat.ceil ((s_suf : ℝ) * R0 W / (R0 W - R')) + 1)
  filter_upwards [hev_lt, eventually_ge_atTop N₀] with n hn_lt hn_ge
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hrate_le : Real.log (M n : ℝ) / (n : ℝ) ≤ R' := by
    have h1 : ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ)) ≤ ENNReal.ofReal R' := by
      rw [ENNReal.ofReal_toReal hr_ne_top]
      exact hn_lt.le
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
  have hlog_le : Real.log (M n : ℝ) ≤ (n : ℝ) * R' := by
    have h := (div_le_iff₀ hnR).mp hrate_le
    linarith
  have hnsuf : s_suf ≤ n := by omega
  have hmul_gap : (s_suf : ℝ) * R0 W ≤ (n : ℝ) * (R0 W - R') := by
    have hceil : (s_suf : ℝ) * R0 W / (R0 W - R') ≤ (n : ℝ) := by
      have h1 : Nat.ceil ((s_suf : ℝ) * R0 W / (R0 W - R')) ≤ n := by omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    exact (div_le_iff₀ hgap).mp hceil
  have hlog_le_t : Real.log (M n : ℝ) ≤ ((n - s_suf : ℕ) : ℝ) * R0 W := by
    rw [Nat.cast_sub hnsuf]
    linarith
  have hM_le_pow : (M n : ℝ) ≤ (kappa W) ^ (n - s_suf) := by
    have hMpos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by have := hM n; omega)
    calc (M n : ℝ) = Real.exp (Real.log (M n : ℝ)) := (Real.exp_log hMpos).symm
      _ ≤ Real.exp (((n - s_suf : ℕ) : ℝ) * R0 W) := Real.exp_le_exp.mpr hlog_le_t
      _ = (Real.exp (R0 W)) ^ (n - s_suf) := Real.exp_nat_mul (R0 W) (n - s_suf)
      _ = (kappa W) ^ (n - s_suf) := by rw [R0, Real.exp_log hκ_pos]
  have hzero : optMaxErr W n (M n) = 0 :=
    zero_error_of_steps W hr (hM n) (by omega) hM_le_pow
  exact ⟨hzero, expMax_eq_top_of_optMaxErr_eq_zero W hzero,
    expAv_eq_top_of_optMaxErr_eq_zero W (hM n) hzero⟩

/-- Real-valued `limsup` variant of `zero_error_of_limsup_lt_R0`. -/
theorem zero_error_of_real_limsup_lt_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)))
    (hlim : Filter.limsup (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop < R0 W) :
    ∀ᶠ n in atTop, optMaxErr W n (M n) = 0 ∧ expMax W n (M n) = ⊤ ∧ expAv W n (M n) = ⊤ := by
  have hR0_pos : 0 < R0 W := R0_pos_of_two_le_disjoint W hr
  let R' : ℝ := max 0 ((Filter.limsup (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop + R0 W) / 2)
  have hR'_lt : R' < R0 W := max_lt hR0_pos (by linarith)
  have hlim_lt : Filter.limsup (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop < R' :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hev : ∀ᶠ n in atTop, Real.log (M n : ℝ) / (n : ℝ) < R' :=
    eventually_lt_of_limsup_lt hlim_lt hbdd
  have hlimE : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop <
      ENNReal.ofReal (R0 W) := by
    have hle : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop ≤
        ENNReal.ofReal R' := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hev] with n hn
      exact ENNReal.ofReal_le_ofReal hn.le
    exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff hR0_pos).mpr hR'_lt)
  exact zero_error_of_limsup_lt_R0 W hr M hM hlimE

/-- Specialization to `exactMsgCount n R = ⌈exp(n R)⌉` for `0 ≤ R < R₀(W)`. -/
theorem zero_error_of_lt_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < R0 W) :
    ∀ᶠ n in atTop,
      optMaxErr W n (exactMsgCount n R) = 0 ∧
      expMax W n (exactMsgCount n R) = ⊤ ∧
      expAv W n (exactMsgCount n R) = ⊤ := by
  have hM : ∀ n, 1 ≤ exactMsgCount n R := fun n => exactMsgCount_pos n R
  have hgap : 0 < R0 W - R := sub_pos.mpr hR
  have hR0_pos : 0 < R0 W := R0_pos_of_two_le_disjoint W hr
  let R' : ℝ := (R + R0 W) / 2
  have hR'_gt : R < R' := by dsimp only [R']; linarith
  have hR'_lt : R' < R0 W := by dsimp only [R']; linarith
  have hev_le : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.log (exactMsgCount n R : ℝ) / (n : ℝ)) ≤ ENNReal.ofReal R' := by
    let N₁ : ℕ := max 1 (Nat.ceil (Real.log 2 / (R' - R)) + 1)
    filter_upwards [eventually_ge_atTop N₁] with n hn
    apply ENNReal.ofReal_le_ofReal
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) :=
      Real.one_le_exp (mul_nonneg hn_pos.le hR0)
    have hM_le : (exactMsgCount n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
      have hlt : (exactMsgCount n R : ℝ) < Real.exp ((n : ℝ) * R) + 1 :=
        Nat.ceil_lt_add_one (Real.exp_pos _).le
      linarith
    have hM_pos : (0 : ℝ) < (exactMsgCount n R : ℝ) := Nat.cast_pos.mpr (exactMsgCount_pos n R)
    have hlog_le : Real.log (exactMsgCount n R : ℝ) ≤ Real.log 2 + (n : ℝ) * R := by
      have h1 := Real.log_le_log hM_pos hM_le
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      exact h1
    have hdiv_le : Real.log 2 / (n : ℝ) ≤ R' - R := by
      have hsub_pos : 0 < R' - R := sub_pos.mpr hR'_gt
      rw [div_le_iff₀ hn_pos]
      have hceil : Real.log 2 / (R' - R) ≤ (n : ℝ) := by
        have h1 : Nat.ceil (Real.log 2 / (R' - R)) ≤ n := by omega
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have h2 := (div_le_iff₀ hsub_pos).mp hceil
      linarith
    rw [div_le_iff₀ hn_pos]
    have h3 : Real.log 2 ≤ (R' - R) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hdiv_le
    linarith
  have hlim : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (exactMsgCount n R : ℝ) / (n : ℝ)))
      atTop < ENNReal.ofReal (R0 W) := by
    have hle : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (exactMsgCount n R : ℝ) / (n : ℝ)))
        atTop ≤ ENNReal.ofReal R' := limsup_le_of_le (by isBoundedDefault) hev_le
    exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff hR0_pos).mpr hR'_lt)
  exact zero_error_of_limsup_lt_R0 W hr (fun n => exactMsgCount n R) hM hlim

/-! ### 4. Exact Critical Packing (`r(W) = κ(W) ≥ 2`) -/

/-- Non-adaptive base-`r(W)` zero-error coding achieves `P_max^*(n, r(W)^n) = 0` for all `n`. -/
theorem zero_error_pow_disjoint {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n : ℕ) :
    optMaxErr W n (disjointSupportCount W ^ n) = 0 := by
  classical
  let r : ℕ := disjointSupportCount W
  have hr_pos : 0 < r := disjointSupportCount_pos W
  have hMpos : 0 < r ^ n := pow_pos hr_pos n
  obtain ⟨S, hScard, hSdisj⟩ := exists_disjointSupport_family W
  let f : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simp [r, hScard])).symm
  let e : Fin (r ^ n) ≃ (Fin n → Fin r) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])).symm
  let enc : FeedbackEncoder X Y n (r ^ n) :=
    { encode := fun t m _ => (f (e m t)).1 }
  let dec : FeedbackDecoder Y n (r ^ n) := fun y =>
    e.symm (fun t =>
      if h : ∃ a : Fin r, y t ∈ W.supp (f a).1 then Classical.choose h else ⟨0, hr_pos⟩)
  let C : FeedbackCode X Y n (r ^ n) := ⟨enc, dec⟩
  have hcond0 : ∀ m : Fin (r ^ n), condErr W C m = 0 := by
    intro m
    unfold condErr
    refine Finset.sum_eq_zero fun y _ => ?_
    rcases eq_or_lt_of_le (pathProb_nonneg W C.enc m y) with hp0 | hppos
    · rw [← hp0]; simp
    · have hsupp : ∀ t : Fin n, y t ∈ W.supp (f (e m t)).1 :=
        fun t => pathProb_pos_imp_mem_supp W hppos t
      have hdec : C.dec y = m := by
        change dec y = m
        dsimp only [dec]
        have hfun : (fun t : Fin n =>
            if h : ∃ a : Fin r, y t ∈ W.supp (f a).1 then Classical.choose h else ⟨0, hr_pos⟩) =
            e m := by
          funext t
          have hex : ∃ a : Fin r, y t ∈ W.supp (f a).1 := ⟨e m t, hsupp t⟩
          simp only [hex, ↓reduceDIte]
          by_contra hne
          have hfne : (f (Classical.choose hex)).1 ≠ (f (e m t)).1 :=
            fun h => hne (f.injective (Subtype.ext h))
          have hdj := hSdisj (f (Classical.choose hex)).1 (f (Classical.choose hex)).2
            (f (e m t)).1 (f (e m t)).2 hfne
          exact Finset.disjoint_left.mp hdj (Classical.choose_spec hex) (hsupp t)
        rw [hfun, e.symm_apply_apply]
      simp [hdec]
  have hmax0 : maxErr W C = 0 := by
    simp only [maxErr, hMpos, ↓reduceDIte]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun m _ => le_of_eq (hcond0 m)
    · have h0 := Finset.le_sup' (condErr W C) (Finset.mem_univ (⟨0, hMpos⟩ : Fin (r ^ n)))
      linarith [hcond0 ⟨0, hMpos⟩]
  exact le_antisymm ((optMaxErr_le W C).trans (le_of_eq hmax0)) (optMaxErr_nonneg W n (r ^ n) hMpos)

/-- When `r(W) = κ(W) ≥ 2`, `exactMsgCount n (R₀(W)) = r(W)^n`, giving zero error for ALL `n`. -/
theorem zero_error_of_disjoint_eq_kappa {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W)
    (heq : (disjointSupportCount W : ℝ) = kappa W) (n : ℕ) :
    optMaxErr W n (exactMsgCount n (R0 W)) = 0 := by
  have hr_pos : (0 : ℝ) < (disjointSupportCount W : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hcount : exactMsgCount n (R0 W) = disjointSupportCount W ^ n := by
    unfold exactMsgCount R0
    rw [← heq, Real.exp_nat_mul, Real.exp_log hr_pos]
    have hcast : ((disjointSupportCount W : ℝ) ^ n) = (((disjointSupportCount W ^ n : ℕ) : ℝ)) := by
      push_cast; rfl
    rw [hcast, Nat.ceil_natCast]
  rw [hcount]
  exact zero_error_pow_disjoint W n

/-! ### 5. Zero-Error Rate-Limit Witness Sequences at `R = R₀(W)` and `R = 0` -/

/-- At `R = R₀(W)`, whenever `r(W) ≥ 2`, there exists a zero-error sequence with rate `→ R₀(W)`. -/
theorem exists_zero_error_seq_at_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) :
    ∃ M : ℕ → ℕ, (∀ n, 1 ≤ M n) ∧
      Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (nhds (R0 W)) ∧
      (∀ᶠ n in atTop, optMaxErr W n (M n) = 0) := by
  let s_suf : ℕ := Nat.clog 2 (2 * Fintype.card X + 1)
  let M : ℕ → ℕ := fun n => max 1 (Nat.floor ((kappa W) ^ (n - s_suf)))
  have hκ2 : 2 ≤ kappa W := two_le_kappa_of_two_le_disjoint W hr
  have hκpos : 0 < kappa W := by linarith
  have hM1 : ∀ n, 1 ≤ M n := fun n => le_max_left _ _
  have hzero : ∀ᶠ n in atTop, optMaxErr W n (M n) = 0 := by
    filter_upwards [eventually_ge_atTop s_suf] with n hn
    have hpow_ge1 : (1 : ℝ) ≤ (kappa W) ^ (n - s_suf) := one_le_pow₀ (by linarith)
    have hfl_pos : 0 < Nat.floor ((kappa W) ^ (n - s_suf)) := Nat.floor_pos.mpr hpow_ge1
    have hfl_ge1 : 1 ≤ Nat.floor ((kappa W) ^ (n - s_suf)) := by omega
    have hMeq : M n = Nat.floor ((kappa W) ^ (n - s_suf)) := max_eq_right hfl_ge1
    have hMle : (M n : ℝ) ≤ (kappa W) ^ (n - s_suf) := by
      rw [hMeq]
      exact Nat.floor_le (pow_nonneg hκpos.le _)
    exact zero_error_of_steps W hr (hM1 n) (by omega) hMle
  have hrate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (nhds (R0 W)) := by
    have hfrac : Tendsto (fun n : ℕ => ((n - s_suf : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (s_suf : ℝ) / (n : ℝ)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (s_suf + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega : s_suf ≤ n), sub_div, div_self hn0]
    have hhi : Tendsto (fun n : ℕ => ((n - s_suf : ℕ) : ℝ) / (n : ℝ) * R0 W) atTop (nhds (R0 W)) := by
      simpa using hfrac.mul_const (R0 W)
    have hlo : Tendsto (fun n : ℕ =>
        ((n - s_suf : ℕ) : ℝ) / (n : ℝ) * R0 W - Real.log 2 / (n : ℝ)) atTop (nhds (R0 W)) := by
      simpa using hhi.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (s_suf + 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_ge2 : (2 : ℝ) ≤ (kappa W) ^ (n - s_suf) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (n - s_suf) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (kappa W) ^ (n - s_suf) := pow_le_pow_left₀ (by norm_num) hκ2 _
      have hfl_ge : (kappa W) ^ (n - s_suf) / 2 ≤ (M n : ℝ) := by
        have h1 : (kappa W) ^ (n - s_suf) - 1 ≤ (Nat.floor ((kappa W) ^ (n - s_suf)) : ℝ) := by
          linarith [Nat.lt_floor_add_one ((kappa W) ^ (n - s_suf))]
        have h2 : (Nat.floor ((kappa W) ^ (n - s_suf)) : ℝ) ≤ (M n : ℝ) := by
          exact_mod_cast le_max_right 1 (Nat.floor ((kappa W) ^ (n - s_suf)))
        linarith
      have hlog_ge : ((n - s_suf : ℕ) : ℝ) * R0 W - Real.log 2 ≤ Real.log (M n : ℝ) := by
        have hpos_half : 0 < (kappa W) ^ (n - s_suf) / 2 := by positivity
        have h1 := Real.log_le_log hpos_half hfl_ge
        rw [Real.log_div (pow_pos hκpos _).ne' (by norm_num), Real.log_pow] at h1
        exact h1
      have hdiv := div_le_div_of_nonneg_right hlog_ge hn_pos.le
      rw [sub_div, mul_div_right_comm] at hdiv
      exact hdiv
    · filter_upwards [eventually_ge_atTop (s_suf + 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_ge1 : (1 : ℝ) ≤ (kappa W) ^ (n - s_suf) := one_le_pow₀ (by linarith)
      have hfl_pos : 0 < Nat.floor ((kappa W) ^ (n - s_suf)) := Nat.floor_pos.mpr hpow_ge1
      have hfl_ge1 : 1 ≤ Nat.floor ((kappa W) ^ (n - s_suf)) := by omega
      have hMeq : M n = Nat.floor ((kappa W) ^ (n - s_suf)) := max_eq_right hfl_ge1
      have hMle : (M n : ℝ) ≤ (kappa W) ^ (n - s_suf) := by
        rw [hMeq]; exact Nat.floor_le (pow_nonneg hκpos.le _)
      have hMpos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by have := hM1 n; omega)
      have hlog_le : Real.log (M n : ℝ) ≤ ((n - s_suf : ℕ) : ℝ) * R0 W := by
        have h1 := Real.log_le_log hMpos hMle
        rw [Real.log_pow] at h1
        exact h1
      have hdiv := div_le_div_of_nonneg_right hlog_le hn_pos.le
      rwa [mul_div_right_comm] at hdiv
  exact ⟨M, hM1, hrate, hzero⟩

/-- Elementary bound `Real.log x ≤ 2 * √x` for `x > 0` (from `log √x ≤ √x - 1`). -/
private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  linarith

/-- At `R = 0`, whenever `r(W) ≥ 2`, there exists an unbounded zero-error sequence (`M n = n + 1`)
    with `log (M n) / n → 0`. -/
theorem exists_zero_error_seq_at_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) :
    ∃ M : ℕ → ℕ, (∀ n, 1 ≤ M n) ∧
      Tendsto M atTop atTop ∧
      Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      (∀ᶠ n in atTop, optMaxErr W n (M n) = 0) := by
  let M : ℕ → ℕ := fun n => n + 1
  have hM1 : ∀ n, 1 ≤ M n := fun n => Nat.succ_le_succ (Nat.zero_le n)
  have hM_inf : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hrate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => 4 / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
      have hsq : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 : (1 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast hM1 n
      exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hM_pos : (0 : ℝ) < (M n : ℝ) := by positivity
      have hle2n : (M n : ℝ) ≤ 4 * (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [M]; push_cast; linarith
      have hsq_le : Real.sqrt (M n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        calc Real.sqrt (M n : ℝ) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt hle2n
          _ = Real.sqrt 4 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (n : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlog : Real.log (M n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
        linarith [log_le_two_sqrt hM_pos, hsq_le]
      calc Real.log (M n : ℝ) / (n : ℝ)
          ≤ (4 * Real.sqrt (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hlog hn_pos.le
        _ = 4 / Real.sqrt (n : ℝ) := by
          rw [div_eq_div_iff hn_pos.ne' hsq_pos.ne']
          nlinarith [Real.mul_self_sqrt hn_pos.le]
  have hzero : ∀ᶠ n in atTop, optMaxErr W n (M n) = 0 := by
    have hR0_pos : 0 < R0 W := R0_pos_of_two_le_disjoint W hr
    have hlimE : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop <
        ENNReal.ofReal (R0 W) := by
      have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop
          (nhds 0) := by
        have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hrate
        rw [ENNReal.ofReal_zero] at hcomp
        exact hcomp
      rw [htend.limsup_eq]
      exact ENNReal.ofReal_pos.mpr hR0_pos
    filter_upwards [zero_error_of_limsup_lt_R0 W hr M hM1 hlimE] with n hn
    exact hn.1
  exact ⟨M, hM1, hM_inf, hrate, hzero⟩

end FeedbackDMC.TrackC
