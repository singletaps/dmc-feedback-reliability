module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Fourier-Motzkin Elimination, Farkas' Lemma, Rational LP Duality, and Minimax

This module proves, over any linearly ordered field `K`
(`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`):
1. Fourier-Motzkin elimination and the unconstrained and nonnegative-variable
   versions of Farkas' alternative (`farkas_unconstrained`, `farkas_alternative`,
   `farkas_mutually_exclusive`, `farkas_eq_alternative`).
2. Rational vs. real feasibility equivalence (`rat_iff_real_feasible`).
3. Linear programming weak and strong duality and optimum attainment over any
   linearly ordered field `K`, over `ℚ`, and over `ℝ` (`lp_strong_duality`,
   `lp_min_attained_rat`, `lp_min_attained_rat_real`, `lp_max_attained_rat`,
   `lp_min_le_attained_rat`).
4. Von Neumann's minimax theorem for finite zero-sum matrix games over `K`, `ℚ`,
   and `ℝ`, including uniqueness of the game value and coincidence of rational
   and real minimax values (`exists_minimax`, `exists_rat_minimax`,
   `exists_rat_minimax_real`, `exists_real_minimax`).
-/

@[expose] public section
namespace FeedbackDMC.RatLP

open Finset

universe u v

section Helpers

private lemma exists_between_fintype {K : Type*} [Field K] [LinearOrder K]
    {α β : Type*} [Fintype α] [Fintype β] (L : α → K) (U : β → K)
    (hLU : ∀ a b, L a ≤ U b) :
    ∃ x : K, (∀ a, L a ≤ x) ∧ (∀ b, x ≤ U b) := by
  classical
  by_cases hα : Nonempty α
  · have hs : (Finset.univ.image L).Nonempty := by
      rcases hα with ⟨a⟩
      exact ⟨L a, Finset.mem_image_of_mem L (Finset.mem_univ a)⟩
    refine ⟨(Finset.univ.image L).max' hs, ?_, ?_⟩
    · intro a
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem L (Finset.mem_univ a))
    · intro b
      apply Finset.max'_le
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
      exact hLU a b
  · by_cases hβ : Nonempty β
    · have ht : (Finset.univ.image U).Nonempty := by
        rcases hβ with ⟨b⟩
        exact ⟨U b, Finset.mem_image_of_mem U (Finset.mem_univ b)⟩
      refine ⟨(Finset.univ.image U).min' ht, ?_, ?_⟩
      · intro a
        exact False.elim (hα ⟨a⟩)
      · intro b
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem U (Finset.mem_univ b))
    · refine ⟨0, ?_, ?_⟩
      · intro a
        exact False.elim (hα ⟨a⟩)
      · intro b
        exact False.elim (hβ ⟨b⟩)

private lemma sum_dite_subtype {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] (f : {i : ι // p i} → M) :
    (∑ i : ι, if h : p i then f ⟨i, h⟩ else 0) = ∑ x : {i : ι // p i}, f x := by
  have hsub :
      (∑ i : ι, if h : p i then f ⟨i, h⟩ else 0) =
        ∑ i ∈ Finset.univ.filter p, if h : p i then f ⟨i, h⟩ else 0 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset p Finset.univ)
    intro i _ hi
    have hnp : ¬ p i := by
      intro hp
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
    simp [hnp]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun (x : {i : ι // p i}) _ => x.1) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro i hi
    have hp : p i := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i, hp⟩, Finset.mem_univ _, rfl⟩
  · intro x _
    simp [x.2]

end Helpers

/-! ## 1. Fourier-Motzkin Elimination & Farkas' Lemma -/

section Farkas

/-- Unconstrained-variable Farkas alternative over `Fin n`, proved by
Fourier-Motzkin elimination on `n`. -/
theorem farkas_unconstrained_fin {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} :
    ∀ {ι : Type u} [Fintype ι] (A : ι → Fin n → K) (b : ι → K),
      (∃ x : Fin n → K, ∀ i, ∑ j, A i j * x j ≤ b i) ∨
      (∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j = 0) ∧ ∑ i, y i * b i < 0) := by
  induction n with
  | zero =>
    intro ι _ A b
    classical
    by_cases hb : ∀ i : ι, 0 ≤ b i
    · left
      refine ⟨Fin.elim0, ?_⟩
      intro i
      simpa using hb i
    · right
      push Not at hb
      rcases hb with ⟨i₀, hi₀⟩
      refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs <;> norm_num
      · intro j
        exact j.elim0
      · simp [hi₀]
  | succ n ih =>
    intro ι _ A b
    classical
    let a : ι → K := fun i => A i 0
    let A' : ι → Fin n → K := fun i j => A i j.succ
    let Z := {i : ι // a i = 0}
    let P := {i : ι // 0 < a i}
    let N := {i : ι // a i < 0}
    let B : Z ⊕ (P × N) → Fin n → K
      | Sum.inl z => fun j => A' z.1 j
      | Sum.inr (p, q) => fun j => (-a q.1) * A' p.1 j + a p.1 * A' q.1 j
    let c : Z ⊕ (P × N) → K
      | Sum.inl z => b z.1
      | Sum.inr (p, q) => (-a q.1) * b p.1 + a p.1 * b q.1
    rcases ih B c with ⟨x', hx'⟩ | ⟨w, hw0, hwB, hwc⟩
    · left
      let r : ι → K := fun i => b i - ∑ j : Fin n, A' i j * x' j
      let L : N → K := fun q => (-r q.1) / (-a q.1)
      let U : P → K := fun p => r p.1 / a p.1
      have hLU : ∀ q : N, ∀ p : P, L q ≤ U p := by
        intro q p
        have hq : 0 < -a q.1 := neg_pos.mpr q.2
        have hp : 0 < a p.1 := p.2
        rw [div_le_div_iff₀ hq hp]
        have hcomb := hx' (Sum.inr (p, q))
        have hexp :
            (∑ j : Fin n, ((-a q.1) * A' p.1 j + a p.1 * A' q.1 j) * x' j) =
              (-a q.1) * (∑ j : Fin n, A' p.1 j * x' j) +
                a p.1 * (∑ j : Fin n, A' q.1 j * x' j) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        change (∑ j : Fin n, ((-a q.1) * A' p.1 j + a p.1 * A' q.1 j) * x' j) ≤
          (-a q.1) * b p.1 + a p.1 * b q.1 at hcomb
        rw [hexp] at hcomb
        dsimp only [r]
        linarith
      rcases exists_between_fintype L U hLU with ⟨x₀, hxL, hxU⟩
      refine ⟨Fin.cons x₀ x', ?_⟩
      intro i
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change a i * x₀ + ∑ j : Fin n, A' i j * x' j ≤ b i
      rcases lt_trichotomy (a i) 0 with hi | hi | hi
      · have hL := hxL ⟨i, hi⟩
        have hpos : 0 < -a i := neg_pos.mpr hi
        have hmul := (div_le_iff₀ hpos).mp hL
        dsimp only [r] at hmul
        linarith
      · have hZ := hx' (Sum.inl ⟨i, hi⟩)
        change ∑ j : Fin n, A' i j * x' j ≤ b i at hZ
        rw [hi, zero_mul, zero_add]
        exact hZ
      · have hU := hxU ⟨i, hi⟩
        have hmul := (le_div_iff₀ hi).mp hU
        dsimp only [r] at hmul
        linarith
    · right
      let y : ι → K := fun i =>
        (if h0 : a i = 0 then w (Sum.inl ⟨i, h0⟩) else 0) +
        (if hp : 0 < a i then ∑ q : N, w (Sum.inr (⟨i, hp⟩, q)) * (-a q.1) else 0) +
        (if hn : a i < 0 then ∑ p : P, w (Sum.inr (p, ⟨i, hn⟩)) * a p.1 else 0)
      have hy0 : ∀ i : ι, 0 ≤ y i := by
        intro i
        dsimp only [y]
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · split_ifs with h0
          · exact hw0 (Sum.inl ⟨i, h0⟩)
          · exact le_rfl
        · split_ifs with hp
          · exact Finset.sum_nonneg fun q _ =>
              mul_nonneg (hw0 (Sum.inr (⟨i, hp⟩, q))) (le_of_lt (neg_pos.mpr q.2))
          · exact le_rfl
        · split_ifs with hn
          · exact Finset.sum_nonneg fun p _ =>
              mul_nonneg (hw0 (Sum.inr (p, ⟨i, hn⟩))) (le_of_lt p.2)
          · exact le_rfl
      have hsum : ∀ f : ι → K,
          (∑ i : ι, y i * f i) =
            (∑ z : Z, w (Sum.inl z) * f z.1) +
            ∑ pq : P × N, w (Sum.inr pq) * ((-a pq.2.1) * f pq.1.1 + a pq.1.1 * f pq.2.1) := by
        intro f
        have hsplit :
            (∑ i : ι, y i * f i) =
              (∑ i : ι, if h0 : a i = 0 then w (Sum.inl ⟨i, h0⟩) * f i else 0) +
              (∑ i : ι, if hp : 0 < a i then
                (∑ q : N, w (Sum.inr (⟨i, hp⟩, q)) * (-a q.1)) * f i else 0) +
              (∑ i : ι, if hn : a i < 0 then
                (∑ p : P, w (Sum.inr (p, ⟨i, hn⟩)) * a p.1) * f i else 0) := by
          simp_rw [y, add_mul, Finset.sum_add_distrib, dite_mul, zero_mul]
        rw [hsplit]
        rw [sum_dite_subtype (fun i => a i = 0) (fun z => w (Sum.inl z) * f z.1)]
        rw [sum_dite_subtype (fun i => 0 < a i)
          (fun p => (∑ q : N, w (Sum.inr (p, q)) * (-a q.1)) * f p.1)]
        rw [sum_dite_subtype (fun i => a i < 0)
          (fun q => (∑ p : P, w (Sum.inr (p, q)) * a p.1) * f q.1)]
        rw [add_assoc]
        congr 1
        have hP :
            (∑ p : P, (∑ q : N, w (Sum.inr (p, q)) * (-a q.1)) * f p.1) =
              ∑ p : P, ∑ q : N, w (Sum.inr (p, q)) * ((-a q.1) * f p.1) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => mul_assoc _ _ _
        have hN :
            (∑ q : N, (∑ p : P, w (Sum.inr (p, q)) * a p.1) * f q.1) =
              ∑ p : P, ∑ q : N, w (Sum.inr (p, q)) * (a p.1 * f q.1) := by
          calc
            (∑ q : N, (∑ p : P, w (Sum.inr (p, q)) * a p.1) * f q.1)
                = ∑ q : N, ∑ p : P, w (Sum.inr (p, q)) * (a p.1 * f q.1) := by
                  refine Finset.sum_congr rfl fun q _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
            _ = ∑ p : P, ∑ q : N, w (Sum.inr (p, q)) * (a p.1 * f q.1) := Finset.sum_comm
        rw [hP, hN, ← Finset.sum_add_distrib]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← mul_add]
      refine ⟨y, hy0, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · change ∑ i : ι, y i * a i = 0
          rw [hsum a]
          have h1 : (∑ z : Z, w (Sum.inl z) * a z.1) = 0 := by
            refine Finset.sum_eq_zero fun z _ => ?_
            rw [z.2, mul_zero]
          have h2 :
              (∑ pq : P × N, w (Sum.inr pq) * ((-a pq.2.1) * a pq.1.1 + a pq.1.1 * a pq.2.1)) = 0 := by
            refine Finset.sum_eq_zero fun pq _ => ?_
            ring
          rw [h1, h2, add_zero]
        · intro k
          change ∑ i : ι, y i * A' i k = 0
          rw [hsum (fun i => A' i k)]
          have hEq :
              (∑ z : Z, w (Sum.inl z) * A' z.1 k) +
                (∑ pq : P × N, w (Sum.inr pq) *
                  ((-a pq.2.1) * A' pq.1.1 k + a pq.1.1 * A' pq.2.1 k)) =
                ∑ u : Z ⊕ (P × N), w u * B u k := by
            rw [Fintype.sum_sum_type]
          rw [hEq]
          exact hwB k
      · rw [hsum b]
        have hEq :
            (∑ z : Z, w (Sum.inl z) * b z.1) +
              (∑ pq : P × N, w (Sum.inr pq) *
                ((-a pq.2.1) * b pq.1.1 + a pq.1.1 * b pq.2.1)) =
              ∑ u : Z ⊕ (P × N), w u * c u := by
          rw [Fintype.sum_sum_type]
        rw [hEq]
        exact hwc

/-- Unconstrained-variable Farkas alternative over arbitrary finite index types. -/
theorem farkas_unconstrained {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → K) (b : ι → K) :
    (∃ x : τ → K, ∀ i, ∑ j, A i j * x j ≤ b i) ∨
    (∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j = 0) ∧ ∑ i, y i * b i < 0) := by
  let e : τ ≃ Fin (Fintype.card τ) := Fintype.equivFin τ
  rcases farkas_unconstrained_fin (fun i k => A i (e.symm k)) b with
    ⟨x, hx⟩ | ⟨y, hy0, hyA, hyb⟩
  · left
    refine ⟨fun t => x (e t), ?_⟩
    intro i
    have hEq : (∑ j : τ, A i j * x (e j)) = ∑ k : Fin (Fintype.card τ), A i (e.symm k) * x k := by
      refine Fintype.sum_equiv e _ _ ?_
      intro t
      simp
    rw [hEq]
    exact hx i
  · right
    refine ⟨y, hy0, ?_, hyb⟩
    intro j
    simpa using hyA (e j)

/-- Soundness (mutual exclusion) for the unconstrained-variable Farkas system. -/
theorem farkas_unconstrained_sound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → K) (b y : ι → K) (x : τ → K)
    (hy : ∀ i, 0 ≤ y i) (ha : ∀ j, ∑ i, y i * A i j = 0)
    (hb : ∑ i, y i * b i < 0) (hs : ∀ i, ∑ j, A i j * x j ≤ b i) : False := by
  have he : (∑ i, ∑ j, y i * A i j * x j) ≤ ∑ i, y i * b i := by
    apply Finset.sum_le_sum
    intro i _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs i) (hy i)
  have hz : (∑ i, ∑ j, y i * A i j * x j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, ha j, zero_mul]
  rw [hz] at he
  exact not_lt_of_ge he hb

/-- Mutual exclusion for the unconstrained-variable Farkas system. -/
theorem farkas_unconstrained_mutually_exclusive {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → K) (b : ι → K) :
    ¬ ((∃ x : τ → K, ∀ i, ∑ j, A i j * x j ≤ b i) ∧
       (∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j = 0) ∧ ∑ i, y i * b i < 0)) := by
  rintro ⟨⟨x, hs⟩, ⟨y, hy, ha, hb⟩⟩
  exact farkas_unconstrained_sound A b y x hy ha hb hs

/-- Nonnegative-variable Farkas soundness over any linearly ordered field `K` and
arbitrary finite index types (generalizing `RateChecks.Endpoint.farkas_sound`). -/
theorem farkas_sound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → K) (b y : ι → K) (x : τ → K)
    (hy : ∀ i, 0 ≤ y i) (hx : ∀ j, 0 ≤ x j)
    (ha : ∀ j, 0 ≤ ∑ i, y i * A i j) (hb : ∑ i, y i * b i < 0)
    (hs : ∀ i, ∑ j, A i j * x j ≤ b i) : False := by
  have he : (∑ i, ∑ j, y i * A i j * x j) ≤ ∑ i, y i * b i := by
    apply Finset.sum_le_sum
    intro i _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs i) (hy i)
  have hn : 0 ≤ ∑ i, ∑ j, y i * A i j * x j := by
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro j _
    rw [← Finset.sum_mul]
    exact mul_nonneg (ha j) (hx j)
  exact not_lt_of_ge (hn.trans he) hb

/-- Farkas' alternative (nonnegative variables) over arbitrary finite index types. -/
theorem farkas_alternative_fintype {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → K) (b : ι → K) :
    (∃ x : τ → K, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ b i) ∨
    (∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ ∑ i, y i * A i j) ∧ ∑ i, y i * b i < 0) := by
  classical
  let A_ext : ι ⊕ τ → τ → K
    | Sum.inl i => fun j => A i j
    | Sum.inr k => fun j => if j = k then -1 else 0
  let b_ext : ι ⊕ τ → K
    | Sum.inl i => b i
    | Sum.inr _ => 0
  rcases farkas_unconstrained A_ext b_ext with ⟨x, hx⟩ | ⟨y_ext, hy0, hyA, hyb⟩
  · left
    refine ⟨x, ?_, ?_⟩
    · intro k
      have hk := hx (Sum.inr k)
      change (∑ j : τ, (if j = k then (-1 : K) else 0) * x j) ≤ 0 at hk
      simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hk
      linarith
    · intro i
      exact hx (Sum.inl i)
  · right
    refine ⟨fun i => y_ext (Sum.inl i), ?_, ?_, ?_⟩
    · intro i
      exact hy0 (Sum.inl i)
    · intro j
      have hj := hyA j
      rw [Fintype.sum_sum_type] at hj
      have hsub :
          (∑ k : τ, y_ext (Sum.inr k) * A_ext (Sum.inr k) j) = -y_ext (Sum.inr j) := by
        change (∑ k : τ, y_ext (Sum.inr k) * (if j = k then (-1 : K) else 0)) = -y_ext (Sum.inr j)
        simp only [mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      rw [hsub] at hj
      have hnn : 0 ≤ y_ext (Sum.inr j) := hy0 (Sum.inr j)
      change 0 ≤ ∑ i : ι, y_ext (Sum.inl i) * A i j
      linarith
    · rw [Fintype.sum_sum_type] at hyb
      have hzero : (∑ k : τ, y_ext (Sum.inr k) * b_ext (Sum.inr k)) = 0 := by
        simp [b_ext]
      rw [hzero, add_zero] at hyb
      exact hyb

/-- Farkas' alternative over any linearly ordered field `K` (`Fin m`, `Fin n`). -/
theorem farkas_alternative {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : ℕ} (A : Fin m → Fin n → K) (b : Fin m → K) :
    (∃ x : Fin n → K, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ b i) ∨
    (∃ y : Fin m → K, (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ ∑ i, y i * A i j) ∧ ∑ i, y i * b i < 0) :=
  farkas_alternative_fintype A b

/-- Mutual exclusion of primal feasibility and Farkas infeasibility certificate
over arbitrary finite index types. -/
theorem farkas_mutually_exclusive_fintype {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → K) (b : ι → K) :
    ¬ ((∃ x : τ → K, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ b i) ∧
       (∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ ∑ i, y i * A i j) ∧ ∑ i, y i * b i < 0)) := by
  rintro ⟨⟨x, hx, hs⟩, ⟨y, hy, ha, hb⟩⟩
  exact farkas_sound A b y x hy hx ha hb hs

/-- Mutual exclusion of primal feasibility and Farkas infeasibility certificate (`Fin m`, `Fin n`). -/
theorem farkas_mutually_exclusive {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : ℕ} (A : Fin m → Fin n → K) (b : Fin m → K) :
    ¬ ((∃ x : Fin n → K, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ b i) ∧
       (∃ y : Fin m → K, (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ ∑ i, y i * A i j) ∧ ∑ i, y i * b i < 0)) :=
  farkas_mutually_exclusive_fintype A b

/-- Soundness for equality-constrained Farkas systems (`A x = b, x ≥ 0`). -/
theorem farkas_eq_sound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → K) (b y : ι → K) (x : τ → K)
    (hx : ∀ j, 0 ≤ x j) (ha : ∀ j, 0 ≤ ∑ i, y i * A i j)
    (hb : ∑ i, y i * b i < 0) (hs : ∀ i, ∑ j, A i j * x j = b i) : False := by
  have he : (∑ i, ∑ j, y i * A i j * x j) = ∑ i, y i * b i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, hs i]
  have hn : 0 ≤ ∑ i, ∑ j, y i * A i j * x j := by
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro j _
    rw [← Finset.sum_mul]
    exact mul_nonneg (ha j) (hx j)
  rw [he] at hn
  exact not_lt_of_ge hn hb

/-- Equality-constrained Farkas alternative (`A x = b, x ≥ 0` vs `yᵀ A ≥ 0, yᵀ b < 0`). -/
theorem farkas_eq_alternative_fintype {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → K) (b : ι → K) :
    (∃ x : τ → K, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j = b i) ∨
    (∃ y : ι → K, (∀ j, 0 ≤ ∑ i, y i * A i j) ∧ ∑ i, y i * b i < 0) := by
  let A_eq : ι ⊕ ι → τ → K
    | Sum.inl i => fun j => A i j
    | Sum.inr i => fun j => -A i j
  let b_eq : ι ⊕ ι → K
    | Sum.inl i => b i
    | Sum.inr i => -b i
  rcases farkas_alternative_fintype A_eq b_eq with ⟨x, hx, hs⟩ | ⟨y_eq, _, ha, hb⟩
  · left
    refine ⟨x, hx, fun i => ?_⟩
    have hle : ∑ j, A i j * x j ≤ b i := hs (Sum.inl i)
    have hge : ∑ j, (-A i j) * x j ≤ -b i := hs (Sum.inr i)
    simp only [neg_mul, Finset.sum_neg_distrib] at hge
    linarith
  · right
    refine ⟨fun i => y_eq (Sum.inl i) - y_eq (Sum.inr i), ?_, ?_⟩
    · intro j
      have hj := ha j
      rw [Fintype.sum_sum_type] at hj
      have hEq :
          (∑ i : ι, (y_eq (Sum.inl i) - y_eq (Sum.inr i)) * A i j) =
            (∑ i : ι, y_eq (Sum.inl i) * A i j) + ∑ i : ι, y_eq (Sum.inr i) * (-A i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hEq]
      exact hj
    · rw [Fintype.sum_sum_type] at hb
      have hEq :
          (∑ i : ι, (y_eq (Sum.inl i) - y_eq (Sum.inr i)) * b i) =
            (∑ i : ι, y_eq (Sum.inl i) * b i) + ∑ i : ι, y_eq (Sum.inr i) * (-b i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hEq]
      exact hb

/-- Equality-constrained Farkas alternative (`Fin m`, `Fin n`). -/
theorem farkas_eq_alternative {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : ℕ} (A : Fin m → Fin n → K) (b : Fin m → K) :
    (∃ x : Fin n → K, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j = b i) ∨
    (∃ y : Fin m → K, (∀ j, 0 ≤ ∑ i, y i * A i j) ∧ ∑ i, y i * b i < 0) :=
  farkas_eq_alternative_fintype A b

end Farkas

/-! ## 2. Rational vs. Real Feasibility Equivalence -/

section RatRealEquiv

/-- A rational linear inequality system with nonnegative variables is feasible
over `ℚ` if and only if it is feasible over `ℝ` (arbitrary finite index types). -/
theorem rat_iff_real_feasible_fintype {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → ℚ) (b : ι → ℚ) :
    (∃ x : τ → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ b i) ↔
    (∃ x : τ → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) := by
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨fun j => (x j : ℝ), fun j => Rat.cast_nonneg.mpr (hx j), fun i => ?_⟩
    have hi : ((∑ j, A i j * x j : ℚ) : ℝ) ≤ (b i : ℝ) := Rat.cast_le.mpr (hs i)
    simpa [Rat.cast_sum, Rat.cast_mul] using hi
  · rintro ⟨xR, hxR, hsR⟩
    rcases farkas_alternative_fintype A b with hQ | ⟨y, hy0, hyA, hyb⟩
    · exact hQ
    · exfalso
      apply farkas_sound (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ))
        (fun i => (y i : ℝ)) xR
      · intro i
        exact Rat.cast_nonneg.mpr (hy0 i)
      · exact hxR
      · intro j
        have hj : (0 : ℝ) ≤ ((∑ i, y i * A i j : ℚ) : ℝ) := Rat.cast_nonneg.mpr (hyA j)
        simpa [Rat.cast_sum, Rat.cast_mul] using hj
      · have hb : ((∑ i, y i * b i : ℚ) : ℝ) < (0 : ℝ) := Rat.cast_lt_zero.mpr hyb
        simpa [Rat.cast_sum, Rat.cast_mul] using hb
      · exact hsR

/-- A rational linear inequality system with nonnegative variables is feasible
over `ℚ` if and only if it is feasible over `ℝ` (`Fin m`, `Fin n`). -/
theorem rat_iff_real_feasible {m n : ℕ} (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) :
    (∃ x : Fin n → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ b i) ↔
    (∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) :=
  rat_iff_real_feasible_fintype A b

/-- Unconstrained-variable rational vs. real feasibility equivalence. -/
theorem rat_iff_real_feasible_unconstrained {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → ℚ) (b : ι → ℚ) :
    (∃ x : τ → ℚ, ∀ i, ∑ j, A i j * x j ≤ b i) ↔
    (∃ x : τ → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) := by
  constructor
  · rintro ⟨x, hs⟩
    refine ⟨fun j => (x j : ℝ), fun i => ?_⟩
    have hi : ((∑ j, A i j * x j : ℚ) : ℝ) ≤ (b i : ℝ) := Rat.cast_le.mpr (hs i)
    simpa [Rat.cast_sum, Rat.cast_mul] using hi
  · rintro ⟨xR, hsR⟩
    rcases farkas_unconstrained A b with hQ | ⟨y, hy0, hyA, hyb⟩
    · exact hQ
    · exfalso
      apply farkas_unconstrained_sound (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ))
        (fun i => (y i : ℝ)) xR
      · intro i
        exact Rat.cast_nonneg.mpr (hy0 i)
      · intro j
        have hj : ((∑ i, y i * A i j : ℚ) : ℝ) = 0 := by exact_mod_cast hyA j
        simpa [Rat.cast_sum, Rat.cast_mul] using hj
      · have hb : ((∑ i, y i * b i : ℚ) : ℝ) < (0 : ℝ) := Rat.cast_lt_zero.mpr hyb
        simpa [Rat.cast_sum, Rat.cast_mul] using hb
      · exact hsR

/-- Equality-constrained (`A x = b, x ≥ 0`) rational vs. real feasibility equivalence. -/
theorem rat_iff_real_feasible_eq {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → ℚ) (b : ι → ℚ) :
    (∃ x : τ → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j = b i) ↔
    (∃ x : τ → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, (A i j : ℝ) * x j = (b i : ℝ)) := by
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨fun j => (x j : ℝ), fun j => Rat.cast_nonneg.mpr (hx j), fun i => ?_⟩
    have hi : ((∑ j, A i j * x j : ℚ) : ℝ) = (b i : ℝ) := by exact_mod_cast hs i
    simpa [Rat.cast_sum, Rat.cast_mul] using hi
  · rintro ⟨xR, hxR, hsR⟩
    rcases farkas_eq_alternative_fintype A b with hQ | ⟨y, hyA, hyb⟩
    · exact hQ
    · exfalso
      apply farkas_eq_sound (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ))
        (fun i => (y i : ℝ)) xR hxR
      · intro j
        have hj : (0 : ℝ) ≤ ((∑ i, y i * A i j : ℚ) : ℝ) := Rat.cast_nonneg.mpr (hyA j)
        simpa [Rat.cast_sum, Rat.cast_mul] using hj
      · have hb : ((∑ i, y i * b i : ℚ) : ℝ) < (0 : ℝ) := Rat.cast_lt_zero.mpr hyb
        simpa [Rat.cast_sum, Rat.cast_mul] using hb
      · exact hsR

/-- Mixed inequality-and-equality (`x ≥ 0`, `A x ≤ b`, `C x = d`) rational vs. real
feasibility equivalence. -/
theorem rat_iff_real_feasible_mixed {ι₁ ι₂ : Type u} {τ : Type v}
    [Fintype ι₁] [Fintype ι₂] [Fintype τ]
    (A : ι₁ → τ → ℚ) (b : ι₁ → ℚ) (C : ι₂ → τ → ℚ) (d : ι₂ → ℚ) :
    (∃ x : τ → ℚ, (∀ j, 0 ≤ x j) ∧
      (∀ i, ∑ j, A i j * x j ≤ b i) ∧ (∀ k, ∑ j, C k j * x j = d k)) ↔
    (∃ x : τ → ℝ, (∀ j, 0 ≤ x j) ∧
      (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) ∧ (∀ k, ∑ j, (C k j : ℝ) * x j = (d k : ℝ))) := by
  let M : ι₁ ⊕ (ι₂ ⊕ ι₂) → τ → ℚ
    | Sum.inl i => A i
    | Sum.inr (Sum.inl k) => C k
    | Sum.inr (Sum.inr k) => fun j => -C k j
  let rhs : ι₁ ⊕ (ι₂ ⊕ ι₂) → ℚ
    | Sum.inl i => b i
    | Sum.inr (Sum.inl k) => d k
    | Sum.inr (Sum.inr k) => -d k
  have hQ :
      (∃ x : τ → ℚ, (∀ j, 0 ≤ x j) ∧
        (∀ i, ∑ j, A i j * x j ≤ b i) ∧ (∀ k, ∑ j, C k j * x j = d k)) ↔
      (∃ x : τ → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ u, ∑ j, M u j * x j ≤ rhs u) := by
    constructor
    · rintro ⟨x, hx, hA, hC⟩
      refine ⟨x, hx, ?_⟩
      rintro (i | k | k)
      · exact hA i
      · exact le_of_eq (hC k)
      · simp only [M, rhs, neg_mul, Finset.sum_neg_distrib, hC k, le_refl]
    · rintro ⟨x, hx, hM⟩
      refine ⟨x, hx, fun i => hM (Sum.inl i), fun k => ?_⟩
      have h1 : ∑ j, C k j * x j ≤ d k := hM (Sum.inr (Sum.inl k))
      have h2 : ∑ j, (-C k j) * x j ≤ -d k := hM (Sum.inr (Sum.inr k))
      simp only [neg_mul, Finset.sum_neg_distrib] at h2
      linarith
  have hR :
      (∃ x : τ → ℝ, (∀ j, 0 ≤ x j) ∧
        (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) ∧ (∀ k, ∑ j, (C k j : ℝ) * x j = (d k : ℝ))) ↔
      (∃ x : τ → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ u, ∑ j, (M u j : ℝ) * x j ≤ (rhs u : ℝ)) := by
    constructor
    · rintro ⟨x, hx, hA, hC⟩
      refine ⟨x, hx, ?_⟩
      rintro (i | k | k)
      · exact hA i
      · exact le_of_eq (hC k)
      · simp only [M, rhs, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, hC k, le_refl]
    · rintro ⟨x, hx, hM⟩
      refine ⟨x, hx, fun i => hM (Sum.inl i), fun k => ?_⟩
      have h1 : ∑ j, (C k j : ℝ) * x j ≤ (d k : ℝ) := hM (Sum.inr (Sum.inl k))
      have h2 : ∑ j, ((-C k j : ℚ) : ℝ) * x j ≤ ((-d k : ℚ) : ℝ) := hM (Sum.inr (Sum.inr k))
      simp only [Rat.cast_neg, neg_mul, Finset.sum_neg_distrib] at h2
      linarith
  rw [hQ, hR]
  exact rat_iff_real_feasible_fintype M rhs

end RatRealEquiv

/-! ## 3. Linear Programming Weak & Strong Duality and Optimum Attainment -/

section LPDuality

/-- Weak LP duality: for `min cᵀ x` s.t. `A x ≥ b, x ≥ 0` and
`max yᵀ b` s.t. `yᵀ A ≤ c, y ≥ 0`, every dual objective is `≤` every primal objective. -/
theorem lp_weak_duality_fintype {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → K) (b : ι → K) (c : τ → K) (x : τ → K) (y : ι → K)
    (hx : ∀ j, 0 ≤ x j) (hAx : ∀ i, b i ≤ ∑ j, A i j * x j)
    (hy : ∀ i, 0 ≤ y i) (hyA : ∀ j, ∑ i, y i * A i j ≤ c j) :
    ∑ i, y i * b i ≤ ∑ j, c j * x j := by
  calc
    ∑ i, y i * b i
        ≤ ∑ i, y i * (∑ j, A i j * x j) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hAx i) (hy i)
    _ = ∑ i, ∑ j, y i * A i j * x j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    _ = ∑ j, (∑ i, y i * A i j) * x j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j, c j * x j := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right (hyA j) (hx j)

/-- Weak LP duality (`Fin m`, `Fin n`). -/
theorem lp_weak_duality {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : ℕ} (A : Fin m → Fin n → K) (b : Fin m → K) (c : Fin n → K)
    (x : Fin n → K) (y : Fin m → K)
    (hx : ∀ j, 0 ≤ x j) (hAx : ∀ i, b i ≤ ∑ j, A i j * x j)
    (hy : ∀ i, 0 ≤ y i) (hyA : ∀ j, ∑ i, y i * A i j ≤ c j) :
    ∑ i, y i * b i ≤ ∑ j, c j * x j :=
  lp_weak_duality_fintype A b c x y hx hAx hy hyA

/-- Strong LP duality over any linearly ordered field `K` and arbitrary finite index types:
if both primal (`A x ≥ b, x ≥ 0`) and dual (`yᵀ A ≤ c, y ≥ 0`) are feasible, then there
exist feasible `x*, y*` with `∑ j, c j * x* j = ∑ i, y* i * b i`. -/
theorem lp_strong_duality_fintype {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type u} {τ : Type v} [Fintype ι] [Fintype τ]
    (A : ι → τ → K) (b : ι → K) (c : τ → K)
    (hP : ∃ x : τ → K, (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j, A i j * x j)
    (hD : ∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ ∀ j, ∑ i, y i * A i j ≤ c j) :
    ∃ (x : τ → K) (y : ι → K),
      (∀ j, 0 ≤ x j) ∧ (∀ i, b i ≤ ∑ j, A i j * x j) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j ≤ c j) ∧
      (∑ j, c j * x j = ∑ i, y i * b i) := by
  let M : (ι ⊕ τ) ⊕ Unit → τ ⊕ ι → K
    | Sum.inl (Sum.inl i), Sum.inl j => -A i j
    | Sum.inl (Sum.inl _), Sum.inr _ => 0
    | Sum.inl (Sum.inr _), Sum.inl _ => 0
    | Sum.inl (Sum.inr j), Sum.inr i => A i j
    | Sum.inr (), Sum.inl j => c j
    | Sum.inr (), Sum.inr i => -b i
  let rhs : (ι ⊕ τ) ⊕ Unit → K
    | Sum.inl (Sum.inl i) => -b i
    | Sum.inl (Sum.inr j) => c j
    | Sum.inr () => 0
  rcases farkas_alternative_fintype M rhs with ⟨z, hz0, hMz⟩ | ⟨w, hw0, hwM, hwrhs⟩
  · let x : τ → K := fun j => z (Sum.inl j)
    let y : ι → K := fun i => z (Sum.inr i)
    have hx0 : ∀ j, 0 ≤ x j := fun j => hz0 (Sum.inl j)
    have hy0 : ∀ i, 0 ≤ y i := fun i => hz0 (Sum.inr i)
    have hAx : ∀ i, b i ≤ ∑ j, A i j * x j := by
      intro i
      have hi := hMz (Sum.inl (Sum.inl i))
      rw [Fintype.sum_sum_type] at hi
      simp only [M, rhs, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
        Finset.sum_neg_distrib] at hi
      linarith
    have hyA : ∀ j, ∑ i, y i * A i j ≤ c j := by
      intro j
      have hj := hMz (Sum.inl (Sum.inr j))
      rw [Fintype.sum_sum_type] at hj
      simp only [M, rhs, zero_mul, Finset.sum_const_zero, zero_add] at hj
      have hcomm : (∑ i, y i * A i j) = ∑ i, A i j * y i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]
      exact hj
    have hle : ∑ j, c j * x j ≤ ∑ i, y i * b i := by
      have h0 := hMz (Sum.inr ())
      rw [Fintype.sum_sum_type] at h0
      simp only [M, rhs, neg_mul, Finset.sum_neg_distrib] at h0
      have hcomm : (∑ i, y i * b i) = ∑ i, b i * y i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]
      linarith
    have hge : ∑ i, y i * b i ≤ ∑ j, c j * x j :=
      lp_weak_duality_fintype A b c x y hx0 hAx hy0 hyA
    exact ⟨x, y, hx0, hAx, hy0, hyA, le_antisymm hle hge⟩
  · exfalso
    let u : ι → K := fun i => w (Sum.inl (Sum.inl i))
    let v : τ → K := fun j => w (Sum.inl (Sum.inr j))
    let t : K := w (Sum.inr ())
    have hu0 : ∀ i, 0 ≤ u i := fun i => hw0 (Sum.inl (Sum.inl i))
    have hv0 : ∀ j, 0 ≤ v j := fun j => hw0 (Sum.inl (Sum.inr j))
    have ht0 : 0 ≤ t := hw0 (Sum.inr ())
    have hC1 : ∀ j, ∑ i, u i * A i j ≤ t * c j := by
      intro j
      have hj := hwM (Sum.inl j)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hj
      simp only [M, Fintype.sum_unique, mul_neg, Finset.sum_neg_distrib, mul_zero,
        Finset.sum_const_zero, add_zero] at hj
      change 0 ≤ -(∑ i, u i * A i j) + t * c j at hj
      linarith
    have hC2 : ∀ i, t * b i ≤ ∑ j, A i j * v j := by
      intro i
      have hi := hwM (Sum.inr i)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hi
      simp only [M, Fintype.sum_unique, mul_neg, mul_zero, Finset.sum_const_zero, zero_add] at hi
      have hcomm : (∑ j, v j * A i j) = ∑ j, A i j * v j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      change 0 ≤ (∑ j, v j * A i j) + -(t * b i) at hi
      rw [hcomm] at hi
      linarith
    have hC3 : ∑ j, c j * v j < ∑ i, u i * b i := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hwrhs
      simp only [rhs, Fintype.sum_unique, mul_neg, Finset.sum_neg_distrib, mul_zero,
        add_zero] at hwrhs
      have hcomm : (∑ j, v j * c j) = ∑ j, c j * v j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      change -(∑ i, u i * b i) + (∑ j, v j * c j) < 0 at hwrhs
      rw [hcomm] at hwrhs
      linarith
    rcases eq_or_lt_of_le ht0 with ht | ht
    · rcases hP with ⟨x₀, hx₀, hAx₀⟩
      rcases hD with ⟨y₀, hy₀, hy₀A⟩
      have hub : ∑ i, u i * b i ≤ 0 := by
        calc
          ∑ i, u i * b i
              ≤ ∑ i, u i * (∑ j, A i j * x₀ j) := by
                apply Finset.sum_le_sum
                intro i _
                exact mul_le_mul_of_nonneg_left (hAx₀ i) (hu0 i)
          _ = ∑ j, (∑ i, u i * A i j) * x₀ j := by
                simp_rw [Finset.mul_sum, ← mul_assoc]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ j, (0 : K) * x₀ j := by
                apply Finset.sum_le_sum
                intro j _
                have h1 := hC1 j
                rw [← ht, zero_mul] at h1
                exact mul_le_mul_of_nonneg_right h1 (hx₀ j)
          _ = 0 := by simp
      have hcv : 0 ≤ ∑ j, c j * v j := by
        calc
          (0 : K) = ∑ i, y₀ i * (0 : K) := by simp
          _ ≤ ∑ i, y₀ i * (∑ j, A i j * v j) := by
                apply Finset.sum_le_sum
                intro i _
                have h2 := hC2 i
                rw [← ht, zero_mul] at h2
                exact mul_le_mul_of_nonneg_left h2 (hy₀ i)
          _ = ∑ j, (∑ i, y₀ i * A i j) * v j := by
                simp_rw [Finset.mul_sum, ← mul_assoc]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ j, c j * v j := by
                apply Finset.sum_le_sum
                intro j _
                exact mul_le_mul_of_nonneg_right (hy₀A j) (hv0 j)
      linarith
    · have hmul : t * (∑ i, u i * b i) ≤ t * (∑ j, c j * v j) := by
        calc
          t * (∑ i, u i * b i)
              = ∑ i, u i * (t * b i) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i, u i * (∑ j, A i j * v j) := by
                apply Finset.sum_le_sum
                intro i _
                exact mul_le_mul_of_nonneg_left (hC2 i) (hu0 i)
          _ = ∑ j, (∑ i, u i * A i j) * v j := by
                simp_rw [Finset.mul_sum, ← mul_assoc]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ j, (t * c j) * v j := by
                apply Finset.sum_le_sum
                intro j _
                exact mul_le_mul_of_nonneg_right (hC1 j) (hv0 j)
          _ = t * (∑ j, c j * v j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
      have hle : ∑ i, u i * b i ≤ ∑ j, c j * v j := le_of_mul_le_mul_left hmul ht
      linarith

/-- Strong LP duality (`Fin m`, `Fin n`) over any linearly ordered field `K`. -/
theorem lp_strong_duality {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : ℕ} (A : Fin m → Fin n → K) (b : Fin m → K) (c : Fin n → K)
    (hP : ∃ x : Fin n → K, (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j, A i j * x j)
    (hD : ∃ y : Fin m → K, (∀ i, 0 ≤ y i) ∧ ∀ j, ∑ i, y i * A i j ≤ c j) :
    ∃ (x : Fin n → K) (y : Fin m → K),
      (∀ j, 0 ≤ x j) ∧ (∀ i, b i ≤ ∑ j, A i j * x j) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j ≤ c j) ∧
      (∑ j, c j * x j = ∑ i, y i * b i) :=
  lp_strong_duality_fintype A b c hP hD

/-- LP optimum attainment over any linearly ordered field `K` for
`min cᵀ x` s.t. `A x ≥ b, x ≥ 0` and `max yᵀ b` s.t. `yᵀ A ≤ c, y ≥ 0`. -/
theorem lp_min_attained {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : ℕ} (A : Fin m → Fin n → K) (b : Fin m → K) (c : Fin n → K)
    (hP : ∃ x : Fin n → K, (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j, A i j * x j)
    (hD : ∃ y : Fin m → K, (∀ i, 0 ≤ y i) ∧ ∀ j, ∑ i, y i * A i j ≤ c j) :
    ∃ (x : Fin n → K) (y : Fin m → K),
      (∀ j, 0 ≤ x j) ∧ (∀ i, b i ≤ ∑ j, A i j * x j) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j ≤ c j) ∧
      (∑ j, c j * x j = ∑ i, y i * b i) ∧
      (∀ x' : Fin n → K, (∀ j, 0 ≤ x' j) → (∀ i, b i ≤ ∑ j, A i j * x' j) →
        ∑ j, c j * x j ≤ ∑ j, c j * x' j) ∧
      (∀ y' : Fin m → K, (∀ i, 0 ≤ y' i) → (∀ j, ∑ i, y' i * A i j ≤ c j) →
        ∑ i, y' i * b i ≤ ∑ i, y i * b i) := by
  rcases lp_strong_duality A b c hP hD with ⟨x, y, hx, hAx, hy, hyA, heq⟩
  refine ⟨x, y, hx, hAx, hy, hyA, heq, ?_, ?_⟩
  · intro x' hx' hAx'
    rw [heq]
    exact lp_weak_duality A b c x' y hx' hAx' hy hyA
  · intro y' hy' hy'A
    rw [← heq]
    exact lp_weak_duality A b c x y' hx hAx hy' hy'A

/-- Rational LP strong duality and optimum attainment for
`min cᵀ x` s.t. `A x ≥ b, x ≥ 0` and `max yᵀ b` s.t. `yᵀ A ≤ c, y ≥ 0`. -/
theorem lp_min_attained_rat {m n : ℕ} (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ)
    (hP : ∃ x : Fin n → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j, A i j * x j)
    (hD : ∃ y : Fin m → ℚ, (∀ i, 0 ≤ y i) ∧ ∀ j, ∑ i, y i * A i j ≤ c j) :
    ∃ (x : Fin n → ℚ) (y : Fin m → ℚ),
      (∀ j, 0 ≤ x j) ∧ (∀ i, b i ≤ ∑ j, A i j * x j) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j ≤ c j) ∧
      (∑ j, c j * x j = ∑ i, y i * b i) ∧
      (∀ x' : Fin n → ℚ, (∀ j, 0 ≤ x' j) → (∀ i, b i ≤ ∑ j, A i j * x' j) →
        ∑ j, c j * x j ≤ ∑ j, c j * x' j) ∧
      (∀ y' : Fin m → ℚ, (∀ i, 0 ≤ y' i) → (∀ j, ∑ i, y' i * A i j ≤ c j) →
        ∑ i, y' i * b i ≤ ∑ i, y i * b i) :=
  lp_min_attained A b c hP hD

/-- Rational LP optimum attainment simultaneously over `ℚ` and `ℝ`:
even assuming only real primal and dual feasibility for a rational LP,
there exist rational optimal `(x*, y*)` that attain the primal minimum over all
real feasible `x : Fin n → ℝ` and the dual maximum over all real feasible `y : Fin m → ℝ`. -/
theorem lp_min_attained_rat_real {m n : ℕ} (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ)
    (hP : ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, (b i : ℝ) ≤ ∑ j, (A i j : ℝ) * x j)
    (hD : ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ j, ∑ i, y i * (A i j : ℝ) ≤ (c j : ℝ)) :
    ∃ (x : Fin n → ℚ) (y : Fin m → ℚ),
      (∀ j, 0 ≤ x j) ∧ (∀ i, b i ≤ ∑ j, A i j * x j) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j ≤ c j) ∧
      (∑ j, c j * x j = ∑ i, y i * b i) ∧
      (∀ x' : Fin n → ℝ, (∀ j, 0 ≤ x' j) → (∀ i, (b i : ℝ) ≤ ∑ j, (A i j : ℝ) * x' j) →
        ((∑ j, c j * x j : ℚ) : ℝ) ≤ ∑ j, (c j : ℝ) * x' j) ∧
      (∀ y' : Fin m → ℝ, (∀ i, 0 ≤ y' i) → (∀ j, ∑ i, y' i * (A i j : ℝ) ≤ (c j : ℝ)) →
        ∑ i, y' i * (b i : ℝ) ≤ ((∑ i, y i * b i : ℚ) : ℝ)) := by
  have hPQ : ∃ x : Fin n → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j, A i j * x j := by
    have hPR' : ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧
        ∀ i, ∑ j, ((-A i j : ℚ) : ℝ) * x j ≤ ((-b i : ℚ) : ℝ) := by
      rcases hP with ⟨x, hx, hAx⟩
      refine ⟨x, hx, fun i => ?_⟩
      have hi := hAx i
      simp only [Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
      linarith
    rcases (rat_iff_real_feasible (fun i j => -A i j) (fun i => -b i)).mpr hPR' with ⟨x, hx, hAx⟩
    refine ⟨x, hx, fun i => ?_⟩
    have hi := hAx i
    simp only [neg_mul, Finset.sum_neg_distrib] at hi
    linarith
  have hDQ : ∃ y : Fin m → ℚ, (∀ i, 0 ≤ y i) ∧ ∀ j, ∑ i, y i * A i j ≤ c j := by
    have hDR' : ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧
        ∀ j, ∑ i, ((A i j : ℚ) : ℝ) * y i ≤ (c j : ℝ) := by
      rcases hD with ⟨y, hy, hyA⟩
      refine ⟨y, hy, fun j => ?_⟩
      have hcomm : (∑ i, (A i j : ℝ) * y i) = ∑ i, y i * (A i j : ℝ) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]
      exact hyA j
    rcases (rat_iff_real_feasible (fun j i => A i j) c).mpr hDR' with ⟨y, hy, hyA⟩
    refine ⟨y, hy, fun j => ?_⟩
    have hcomm : (∑ i, y i * A i j) = ∑ i, A i j * y i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    exact hyA j
  rcases lp_min_attained_rat A b c hPQ hDQ with ⟨x, y, hx, hAx, hy, hyA, heq, _, _⟩
  refine ⟨x, y, hx, hAx, hy, hyA, heq, ?_, ?_⟩
  · intro x' hx' hAx'
    rw [heq]
    have hyR : ∀ i, 0 ≤ (y i : ℝ) := fun i => Rat.cast_nonneg.mpr (hy i)
    have hyAR : ∀ j, ∑ i, (y i : ℝ) * (A i j : ℝ) ≤ (c j : ℝ) := by
      intro j
      have hj : ((∑ i, y i * A i j : ℚ) : ℝ) ≤ (c j : ℝ) := Rat.cast_le.mpr (hyA j)
      simpa [Rat.cast_sum, Rat.cast_mul] using hj
    have hw := lp_weak_duality (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ))
      (fun j => (c j : ℝ)) x' (fun i => (y i : ℝ)) hx' hAx' hyR hyAR
    simpa [Rat.cast_sum, Rat.cast_mul] using hw
  · intro y' hy' hy'A
    rw [← heq]
    have hxR : ∀ j, 0 ≤ (x j : ℝ) := fun j => Rat.cast_nonneg.mpr (hx j)
    have hAxR : ∀ i, (b i : ℝ) ≤ ∑ j, (A i j : ℝ) * (x j : ℝ) := by
      intro i
      have hi : (b i : ℝ) ≤ ((∑ j, A i j * x j : ℚ) : ℝ) := Rat.cast_le.mpr (hAx i)
      simpa [Rat.cast_sum, Rat.cast_mul] using hi
    have hw := lp_weak_duality (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ))
      (fun j => (c j : ℝ)) (fun j => (x j : ℝ)) y' hxR hAxR hy' hy'A
    simpa [Rat.cast_sum, Rat.cast_mul] using hw

/-- Real LP strong duality and optimum attainment. -/
theorem lp_min_attained_real {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (hP : ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j, A i j * x j)
    (hD : ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ j, ∑ i, y i * A i j ≤ c j) :
    ∃ (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∀ j, 0 ≤ x j) ∧ (∀ i, b i ≤ ∑ j, A i j * x j) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j ≤ c j) ∧
      (∑ j, c j * x j = ∑ i, y i * b i) ∧
      (∀ x' : Fin n → ℝ, (∀ j, 0 ≤ x' j) → (∀ i, b i ≤ ∑ j, A i j * x' j) →
        ∑ j, c j * x j ≤ ∑ j, c j * x' j) ∧
      (∀ y' : Fin m → ℝ, (∀ i, 0 ≤ y' i) → (∀ j, ∑ i, y' i * A i j ≤ c j) →
        ∑ i, y' i * b i ≤ ∑ i, y i * b i) :=
  lp_min_attained A b c hP hD

/-- Max-form LP strong duality (`max cᵀ x` s.t. `A x ≤ b, x ≥ 0` vs
`min yᵀ b` s.t. `yᵀ A ≥ c, y ≥ 0`) over any linearly ordered field `K`. -/
theorem lp_max_attained {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : ℕ} (A : Fin m → Fin n → K) (b : Fin m → K) (c : Fin n → K)
    (hP : ∃ x : Fin n → K, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ b i)
    (hD : ∃ y : Fin m → K, (∀ i, 0 ≤ y i) ∧ ∀ j, c j ≤ ∑ i, y i * A i j) :
    ∃ (x : Fin n → K) (y : Fin m → K),
      (∀ j, 0 ≤ x j) ∧ (∀ i, ∑ j, A i j * x j ≤ b i) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ j, c j ≤ ∑ i, y i * A i j) ∧
      (∑ j, c j * x j = ∑ i, y i * b i) ∧
      (∀ x' : Fin n → K, (∀ j, 0 ≤ x' j) → (∀ i, ∑ j, A i j * x' j ≤ b i) →
        ∑ j, c j * x' j ≤ ∑ j, c j * x j) ∧
      (∀ y' : Fin m → K, (∀ i, 0 ≤ y' i) → (∀ j, c j ≤ ∑ i, y' i * A i j) →
        ∑ i, y i * b i ≤ ∑ i, y' i * b i) := by
  have hP' : ∃ y : Fin m → K, (∀ i, 0 ≤ y i) ∧ ∀ j, c j ≤ ∑ i, A i j * y i := by
    rcases hD with ⟨y, hy, hyA⟩
    refine ⟨y, hy, fun j => ?_⟩
    have hcomm : (∑ i, A i j * y i) = ∑ i, y i * A i j :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    exact hyA j
  have hD' : ∃ x : Fin n → K, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, x j * A i j ≤ b i := by
    rcases hP with ⟨x, hx, hAx⟩
    refine ⟨x, hx, fun i => ?_⟩
    have hcomm : (∑ j, x j * A i j) = ∑ j, A i j * x j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm]
    exact hAx i
  rcases lp_min_attained (fun j i => A i j) c b hP' hD' with
    ⟨y, x, hy, hAy, hx, hxA, heq, hymin, hxmax⟩
  have hAx : ∀ i, ∑ j, A i j * x j ≤ b i := by
    intro i
    have hcomm : (∑ j, A i j * x j) = ∑ j, x j * A i j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm]
    exact hxA i
  have hyA : ∀ j, c j ≤ ∑ i, y i * A i j := by
    intro j
    have hcomm : (∑ i, y i * A i j) = ∑ i, A i j * y i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    exact hAy j
  have hobj : ∑ j, c j * x j = ∑ i, y i * b i := by
    have h1 : (∑ j, c j * x j) = ∑ j, x j * c j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h2 : (∑ i, y i * b i) = ∑ i, b i * y i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, h2, ← heq]
  refine ⟨x, y, hx, hAx, hy, hyA, hobj, ?_, ?_⟩
  · intro x' hx' hAx'
    have h1 : (∑ j, c j * x' j) = ∑ j, x' j * c j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h2 : (∑ j, c j * x j) = ∑ j, x j * c j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h1, h2]
    refine hxmax x' hx' fun i => ?_
    have hcomm : (∑ j, x' j * A i j) = ∑ j, A i j * x' j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm]
    exact hAx' i
  · intro y' hy' hy'A
    have h1 : (∑ i, y i * b i) = ∑ i, b i * y i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : (∑ i, y' i * b i) = ∑ i, b i * y' i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, h2]
    refine hymin y' hy' fun j => ?_
    have hcomm : (∑ i, A i j * y' i) = ∑ i, y' i * A i j :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    exact hy'A j

/-- Rational max-form LP strong duality (`max cᵀ x` s.t. `A x ≤ b, x ≥ 0`). -/
theorem lp_max_attained_rat {m n : ℕ} (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ)
    (hP : ∃ x : Fin n → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ b i)
    (hD : ∃ y : Fin m → ℚ, (∀ i, 0 ≤ y i) ∧ ∀ j, c j ≤ ∑ i, y i * A i j) :
    ∃ (x : Fin n → ℚ) (y : Fin m → ℚ),
      (∀ j, 0 ≤ x j) ∧ (∀ i, ∑ j, A i j * x j ≤ b i) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ j, c j ≤ ∑ i, y i * A i j) ∧
      (∑ j, c j * x j = ∑ i, y i * b i) ∧
      (∀ x' : Fin n → ℚ, (∀ j, 0 ≤ x' j) → (∀ i, ∑ j, A i j * x' j ≤ b i) →
        ∑ j, c j * x' j ≤ ∑ j, c j * x j) ∧
      (∀ y' : Fin m → ℚ, (∀ i, 0 ≤ y' i) → (∀ j, c j ≤ ∑ i, y' i * A i j) →
        ∑ i, y i * b i ≤ ∑ i, y' i * b i) :=
  lp_max_attained A b c hP hD

/-- Min-with-`≤` LP strong duality (`min cᵀ x` s.t. `A x ≤ b, x ≥ 0` vs
`max -(yᵀ b)` s.t. `yᵀ A ≥ -c, y ≥ 0`) over `ℚ`. -/
theorem lp_min_le_attained_rat {m n : ℕ} (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ)
    (hP : ∃ x : Fin n → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ b i)
    (hD : ∃ y : Fin m → ℚ, (∀ i, 0 ≤ y i) ∧ ∀ j, -c j ≤ ∑ i, y i * A i j) :
    ∃ (x : Fin n → ℚ) (y : Fin m → ℚ),
      (∀ j, 0 ≤ x j) ∧ (∀ i, ∑ j, A i j * x j ≤ b i) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ j, -c j ≤ ∑ i, y i * A i j) ∧
      (∑ j, c j * x j = -(∑ i, y i * b i)) ∧
      (∀ x' : Fin n → ℚ, (∀ j, 0 ≤ x' j) → (∀ i, ∑ j, A i j * x' j ≤ b i) →
        ∑ j, c j * x j ≤ ∑ j, c j * x' j) ∧
      (∀ y' : Fin m → ℚ, (∀ i, 0 ≤ y' i) → (∀ j, -c j ≤ ∑ i, y' i * A i j) →
        -(∑ i, y' i * b i) ≤ -(∑ i, y i * b i)) := by
  have hP' : ∃ x : Fin n → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ i, -b i ≤ ∑ j, (-A i j) * x j := by
    rcases hP with ⟨x, hx, hAx⟩
    refine ⟨x, hx, fun i => ?_⟩
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith [hAx i]
  have hD' : ∃ y : Fin m → ℚ, (∀ i, 0 ≤ y i) ∧ ∀ j, ∑ i, y i * (-A i j) ≤ c j := by
    rcases hD with ⟨y, hy, hyA⟩
    refine ⟨y, hy, fun j => ?_⟩
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith [hyA j]
  rcases lp_min_attained_rat (fun i j => -A i j) (fun i => -b i) c hP' hD' with
    ⟨x, y, hx, hAx, hy, hyA, heq, hxmin, hymax⟩
  have hAx' : ∀ i, ∑ j, A i j * x j ≤ b i := by
    intro i
    have hi := hAx i
    simp only [neg_mul, Finset.sum_neg_distrib] at hi
    linarith
  have hyA' : ∀ j, -c j ≤ ∑ i, y i * A i j := by
    intro j
    have hj := hyA j
    simp only [mul_neg, Finset.sum_neg_distrib] at hj
    linarith
  have heq' : ∑ j, c j * x j = -(∑ i, y i * b i) := by
    simpa only [mul_neg, Finset.sum_neg_distrib] using heq
  refine ⟨x, y, hx, hAx', hy, hyA', heq', ?_, ?_⟩
  · intro x' hx' hAx''
    refine hxmin x' hx' fun i => ?_
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith [hAx'' i]
  · intro y' hy' hy'A
    have hle := hymax y' hy' fun j => ?_
    · simpa only [mul_neg, Finset.sum_neg_distrib] using hle
    · simp only [mul_neg, Finset.sum_neg_distrib]
      linarith [hy'A j]

end LPDuality

/-! ## 4. Von Neumann Minimax Theorem for Finite Zero-Sum Matrix Games -/

section Minimax

/-- Weak minimax inequality for finite zero-sum matrix games over any linearly ordered field `K`:
every lower bound achieved by a column strategy `q` is `≤` every upper bound achieved by a
row strategy `p`. -/
theorem minimax_weak_duality {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (M : X → Y → K) (p : X → K) (q : Y → K) (v₁ v₂ : K)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1)
    (hpM : ∀ y, ∑ x, p x * M x y ≤ v₁)
    (hqM : ∀ x, v₂ ≤ ∑ y, M x y * q y) :
    v₂ ≤ v₁ := by
  calc
    v₂ = (∑ x, p x) * v₂ := by rw [hp1, one_mul]
    _ = ∑ x, p x * v₂ := Finset.sum_mul _ _ _
    _ ≤ ∑ x, p x * (∑ y, M x y * q y) := by
          apply Finset.sum_le_sum
          intro x _
          exact mul_le_mul_of_nonneg_left (hqM x) (hp0 x)
    _ = ∑ x, ∑ y, p x * M x y * q y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
    _ = ∑ y, (∑ x, p x * M x y) * q y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ y, v₁ * q y := by
          apply Finset.sum_le_sum
          intro y _
          exact mul_le_mul_of_nonneg_right (hpM y) (hq0 y)
    _ = v₁ * (∑ y, q y) := (Finset.mul_sum _ _ _).symm
    _ = v₁ := by rw [hq1, mul_one]

/-- Uniqueness of the minimax game value over any linearly ordered field `K`. -/
theorem minimax_value_unique {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (M : X → Y → K) (v₁ v₂ : K) (p₁ p₂ : X → K) (q₁ q₂ : Y → K)
    (hp₁0 : ∀ x, 0 ≤ p₁ x) (hp₁1 : ∑ x, p₁ x = 1)
    (hq₁0 : ∀ y, 0 ≤ q₁ y) (hq₁1 : ∑ y, q₁ y = 1)
    (hp₁M : ∀ y, ∑ x, p₁ x * M x y ≤ v₁) (hq₁M : ∀ x, v₁ ≤ ∑ y, M x y * q₁ y)
    (hp₂0 : ∀ x, 0 ≤ p₂ x) (hp₂1 : ∑ x, p₂ x = 1)
    (hq₂0 : ∀ y, 0 ≤ q₂ y) (hq₂1 : ∑ y, q₂ y = 1)
    (hp₂M : ∀ y, ∑ x, p₂ x * M x y ≤ v₂) (hq₂M : ∀ x, v₂ ≤ ∑ y, M x y * q₂ y) :
    v₁ = v₂ :=
  le_antisymm
    (minimax_weak_duality M p₂ q₁ v₂ v₁ hp₂0 hp₂1 hq₁0 hq₁1 hp₂M hq₁M)
    (minimax_weak_duality M p₁ q₂ v₁ v₂ hp₁0 hp₁1 hq₂0 hq₂1 hp₁M hq₂M)

/-- Von Neumann minimax theorem over any linearly ordered field `K` and arbitrary nonempty
finite action spaces `X, Y`. -/
theorem exists_minimax_fintype {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {X : Type u} {Y : Type v} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (M : X → Y → K) :
    ∃ (v : K) (p : X → K) (q : Y → K),
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ y, ∑ x, p x * M x y ≤ v) ∧
      (∀ x, v ≤ ∑ y, M x y * q y) := by
  classical
  let s : K := 1 + ∑ x : X, ∑ y : Y, max (-M x y) 0
  let M' : X → Y → K := fun x y => M x y + s
  have hM' : ∀ x y, 1 ≤ M' x y := by
    intro x₀ y₀
    have hnn_inner : ∀ x : X, 0 ≤ ∑ y : Y, max (-M x y) 0 := fun x =>
      Finset.sum_nonneg fun y _ => le_max_right _ _
    have hle1 : max (-M x₀ y₀) 0 ≤ ∑ y : Y, max (-M x₀ y) 0 :=
      Finset.single_le_sum (fun y _ => le_max_right (-M x₀ y) 0) (Finset.mem_univ y₀)
    have hle2 : (∑ y : Y, max (-M x₀ y) 0) ≤ ∑ x : X, ∑ y : Y, max (-M x y) 0 :=
      Finset.single_le_sum (fun x _ => hnn_inner x) (Finset.mem_univ x₀)
    have hneg : -M x₀ y₀ ≤ max (-M x₀ y₀) 0 := le_max_left _ _
    dsimp only [M', s]
    linarith
  have hP : ∃ w : Y → K, (∀ y, 0 ≤ w y) ∧ ∀ x, (1 : K) ≤ ∑ y, M' x y * w y := by
    let y₀ : Y := Classical.arbitrary Y
    refine ⟨fun y => if y = y₀ then 1 else 0, ?_, ?_⟩
    · intro y
      dsimp only
      split_ifs <;> norm_num
    · intro x
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hM' x y₀
  have hD : ∃ u : X → K, (∀ x, 0 ≤ u x) ∧ ∀ y, ∑ x, u x * M' x y ≤ (1 : K) := by
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ => ?_⟩
    simp
  rcases lp_strong_duality_fintype M' (fun _ => (1 : K)) (fun _ => (1 : K)) hP hD with
    ⟨w, u, hw0, hMw, hu0, huM, heq⟩
  simp only [one_mul, mul_one] at heq
  let S : K := ∑ y, w y
  have hS_eq : ∑ x, u x = S := heq.symm
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => hw0 y
  have hSne : S ≠ 0 := by
    intro hzero
    have hwz : ∀ y : Y, w y = 0 := by
      intro y
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => hw0 y')).mp hzero y (Finset.mem_univ y)
    let x₀ : X := Classical.arbitrary X
    have h1 := hMw x₀
    simp only [hwz, mul_zero, Finset.sum_const_zero] at h1
    linarith
  let p : X → K := fun x => u x / S
  let q : Y → K := fun y => w y / S
  let v : K := 1 / S - s
  have hp0 : ∀ x, 0 ≤ p x := fun x => div_nonneg (hu0 x) hS0
  have hq0 : ∀ y, 0 ≤ q y := fun y => div_nonneg (hw0 y) hS0
  have hp1 : ∑ x, p x = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div, hS_eq, div_self hSne]
  have hq1 : ∑ y, q y = 1 := by
    dsimp only [q]
    rw [← Finset.sum_div, div_self hSne]
  refine ⟨v, p, q, hp0, hp1, hq0, hq1, ?_, ?_⟩
  · intro y
    have h1 : ∑ x, p x * M' x y ≤ 1 / S := by
      have hsum : (∑ x, p x * M' x y) = (∑ x, u x * M' x y) / S := by
        dsimp only [p]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => div_mul_eq_mul_div _ _ _
      rw [hsum]
      exact div_le_div_of_nonneg_right (huM y) hS0
    have hshift : (∑ x, p x * M' x y) = (∑ x, p x * M x y) + s := by
      simp_rw [M', mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]
    rw [hshift] at h1
    dsimp only [v]
    linarith
  · intro x
    have h1 : 1 / S ≤ ∑ y, M' x y * q y := by
      have hsum : (∑ y, M' x y * q y) = (∑ y, M' x y * w y) / S := by
        dsimp only [q]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => (mul_div_assoc _ _ _).symm
      rw [hsum]
      exact div_le_div_of_nonneg_right (hMw x) hS0
    have hshift : (∑ y, M' x y * q y) = (∑ y, M x y * q y) + s := by
      simp_rw [M', add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hq1, mul_one]
    rw [hshift] at h1
    dsimp only [v]
    linarith

/-- Von Neumann minimax theorem over any linearly ordered field `K` (`Fin d`, `Fin m`). -/
theorem exists_minimax {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (M : Fin d → Fin m → K) :
    ∃ (v : K) (p : Fin d → K) (q : Fin m → K),
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ y, ∑ x, p x * M x y ≤ v) ∧
      (∀ x, v ≤ ∑ y, M x y * q y) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_minimax_fintype M

/-- Rational minimax theorem (`Fin d`, `Fin m`). -/
theorem exists_rat_minimax {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (M : Fin d → Fin m → ℚ) :
    ∃ (v : ℚ) (p : Fin d → ℚ) (q : Fin m → ℚ),
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ y, ∑ x, p x * M x y ≤ v) ∧
      (∀ x, v ≤ ∑ y, M x y * q y) :=
  exists_minimax hd hm M

/-- Rational minimax theorem over arbitrary nonempty finite action spaces. -/
theorem exists_rat_minimax_fintype {X : Type u} {Y : Type v}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (M : X → Y → ℚ) :
    ∃ (v : ℚ) (p : X → ℚ) (q : Y → ℚ),
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ y, ∑ x, p x * M x y ≤ v) ∧
      (∀ x, v ≤ ∑ y, M x y * q y) :=
  exists_minimax_fintype M

/-- A rational minimax saddle point `(v, p, q)` of a rational matrix game `M` is
automatically a real minimax saddle point of `M` cast to `ℝ`, and `(v : ℝ)` equals
the unique real minimax value of `M`. -/
theorem rat_minimax_real_bridge {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (M : X → Y → ℚ) (v : ℚ) (p : X → ℚ) (q : Y → ℚ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1)
    (hpM : ∀ y, ∑ x, p x * M x y ≤ v)
    (hqM : ∀ x, v ≤ ∑ y, M x y * q y) :
    (∀ x, 0 ≤ (p x : ℝ)) ∧ (∑ x, (p x : ℝ) = 1) ∧
    (∀ y, 0 ≤ (q y : ℝ)) ∧ (∑ y, (q y : ℝ) = 1) ∧
    (∀ y, ∑ x, (p x : ℝ) * (M x y : ℝ) ≤ (v : ℝ)) ∧
    (∀ x, (v : ℝ) ≤ ∑ y, (M x y : ℝ) * (q y : ℝ)) ∧
    (∀ (p' : X → ℝ) (v' : ℝ),
      (∀ x, 0 ≤ p' x) → (∑ x, p' x = 1) →
      (∀ y, ∑ x, p' x * (M x y : ℝ) ≤ v') → (v : ℝ) ≤ v') ∧
    (∀ (q' : Y → ℝ) (v' : ℝ),
      (∀ y, 0 ≤ q' y) → (∑ y, q' y = 1) →
      (∀ x, v' ≤ ∑ y, (M x y : ℝ) * q' y) → v' ≤ (v : ℝ)) := by
  have hp0R : ∀ x, 0 ≤ (p x : ℝ) := fun x => Rat.cast_nonneg.mpr (hp0 x)
  have hq0R : ∀ y, 0 ≤ (q y : ℝ) := fun y => Rat.cast_nonneg.mpr (hq0 y)
  have hp1R : ∑ x, (p x : ℝ) = 1 := by
    have h : ((∑ x, p x : ℚ) : ℝ) = 1 := by exact_mod_cast hp1
    simpa [Rat.cast_sum] using h
  have hq1R : ∑ y, (q y : ℝ) = 1 := by
    have h : ((∑ y, q y : ℚ) : ℝ) = 1 := by exact_mod_cast hq1
    simpa [Rat.cast_sum] using h
  have hpMR : ∀ y, ∑ x, (p x : ℝ) * (M x y : ℝ) ≤ (v : ℝ) := by
    intro y
    have h : ((∑ x, p x * M x y : ℚ) : ℝ) ≤ (v : ℝ) := Rat.cast_le.mpr (hpM y)
    simpa [Rat.cast_sum, Rat.cast_mul] using h
  have hqMR : ∀ x, (v : ℝ) ≤ ∑ y, (M x y : ℝ) * (q y : ℝ) := by
    intro x
    have h : (v : ℝ) ≤ ((∑ y, M x y * q y : ℚ) : ℝ) := Rat.cast_le.mpr (hqM x)
    simpa [Rat.cast_sum, Rat.cast_mul] using h
  refine ⟨hp0R, hp1R, hq0R, hq1R, hpMR, hqMR, ?_, ?_⟩
  · intro p' v' hp'0 hp'1 hp'M
    exact minimax_weak_duality (fun x y => (M x y : ℝ)) p' (fun y => (q y : ℝ)) v' (v : ℝ)
      hp'0 hp'1 hq0R hq1R hp'M hqMR
  · intro q' v' hq'0 hq'1 hq'M
    exact minimax_weak_duality (fun x y => (M x y : ℝ)) (fun x => (p x : ℝ)) q' (v : ℝ) v'
      hp0R hp1R hq'0 hq'1 hpMR hq'M

/-- Combined rational-and-real minimax theorem for a rational matrix game `M : Fin d → Fin m → ℚ`:
produces rational optimal `v, p, q` whose value `(v : ℝ)` is also the exact real minimax value. -/
theorem exists_rat_minimax_real {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (M : Fin d → Fin m → ℚ) :
    ∃ (v : ℚ) (p : Fin d → ℚ) (q : Fin m → ℚ),
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ y, ∑ x, p x * M x y ≤ v) ∧
      (∀ x, v ≤ ∑ y, M x y * q y) ∧
      (∀ y, ∑ x, (p x : ℝ) * (M x y : ℝ) ≤ (v : ℝ)) ∧
      (∀ x, (v : ℝ) ≤ ∑ y, (M x y : ℝ) * (q y : ℝ)) ∧
      (∀ (p' : Fin d → ℝ) (v' : ℝ),
        (∀ x, 0 ≤ p' x) → (∑ x, p' x = 1) →
        (∀ y, ∑ x, p' x * (M x y : ℝ) ≤ v') → (v : ℝ) ≤ v') ∧
      (∀ (q' : Fin m → ℝ) (v' : ℝ),
        (∀ y, 0 ≤ q' y) → (∑ y, q' y = 1) →
        (∀ x, v' ≤ ∑ y, (M x y : ℝ) * q' y) → v' ≤ (v : ℝ)) := by
  rcases exists_rat_minimax hd hm M with ⟨v, p, q, hp0, hp1, hq0, hq1, hpM, hqM⟩
  rcases rat_minimax_real_bridge M v p q hp0 hp1 hq0 hq1 hpM hqM with
    ⟨_, _, _, _, hpMR, hqMR, hminR, hmaxR⟩
  exact ⟨v, p, q, hp0, hp1, hq0, hq1, hpM, hqM, hpMR, hqMR, hminR, hmaxR⟩

/-- Real minimax theorem (`Fin d`, `Fin m`). -/
theorem exists_real_minimax {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (M : Fin d → Fin m → ℝ) :
    ∃ (v : ℝ) (p : Fin d → ℝ) (q : Fin m → ℝ),
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ y, ∑ x, p x * M x y ≤ v) ∧
      (∀ x, v ≤ ∑ y, M x y * q y) :=
  exists_minimax hd hm M

/-- Real minimax theorem over arbitrary nonempty finite action spaces. -/
theorem exists_real_minimax_fintype {X : Type u} {Y : Type v}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (M : X → Y → ℝ) :
    ∃ (v : ℝ) (p : X → ℝ) (q : Y → ℝ),
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ y, ∑ x, p x * M x y ≤ v) ∧
      (∀ x, v ≤ ∑ y, M x y * q y) :=
  exists_minimax_fintype M

end Minimax

end FeedbackDMC.RatLP
