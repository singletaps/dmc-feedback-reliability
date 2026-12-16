module

public import FeedbackDMC.TrackA.RecordGame
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Rate Modulus, Continuity, and Finite-Grid Computability (CX)

Formalizes the structural regularity and finite-grid approximation results of G18 Lemma CX:
1. **Capacity-`K` layer exponents** `E_layer W K hK R hR := R - v_K W K hK R hR`,
   antitonicity in `K`, lower bound by `E_game W R hR`, and monotone convergence
   `E_layer W (k + 1) _ R hR → E_game W R hR`.
2. **Rate monotonicity and modulus of continuity** (CX Eq. (2)):
   - `V_KD_mono_R` and `v_K_mono_R`: monotonicity in `R ≥ 0`.
   - `V_KD_rate_modulus` and `v_K_rate_modulus`: for `0 ≤ R₁ ≤ R₂` and `1 ≤ T`,
     `v_K(R₂) - v_K(R₁) ≤ T * (R₂ - R₁) + L^2 / (2 * T)`.
   - `v_K_rate_sqrt_bound` and `v_K_zero_sqrt_bound`: explicit `R → 0` bound
     `v_K(R) ≤ v_K(0) + R + L * √(2 * R)` used in CZ §4, plus global continuity of `v_K` and `E_layer`.
3. **Finite-grid computability** (CX §1 Eq. (1)):
   - `SimplexGrid α A` (finite rational simplex grid) and `simplex_grid_round`
     achieving `ℓ₁` error `≤ min 2 (|α| / A)`.
   - `entMod` and `abs_entropy_sub_le`: sharp `ℓ₁` continuity modulus of Shannon entropy.
   - `GridConfig`, `V_KD_grid`, and the quantitative finite-grid error theorem
     `grid_approx_error_CX`.
-/

@[expose] public section

namespace FeedbackDMC.TrackA

open Finset BigOperators Filter Topology

/-! ### 1. Capacity-`K` Layer Exponents `E_layer` -/

/-- Capacity-`K` layer exponent `E^{[K]}(W, R) = R - v_K(W, R)`. -/
noncomputable def E_layer {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) : ℝ :=
  R - v_K W K hK R hR

lemma v_K_bddAbove {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    BddAbove (Set.range (fun k : ℕ => v_K W (k + 1) (Nat.succ_pos k) R hR)) := by
  refine ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (v_K_bounds W hpos (k + 1) (Nat.succ_pos k) R hR).2

/-- Layer exponents are non-increasing in capacity `K`. -/
theorem E_layer_anti_K {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hle : K₁ ≤ K₂)
    (R : ℝ) (hR : 0 ≤ R) :
    E_layer W K₂ (hK₁.trans hle) R hR ≤ E_layer W K₁ hK₁ R hR := by
  unfold E_layer
  linarith [v_K_mono_K W hpos hK₁ hle R hR]

/-- Every capacity-`K` layer exponent upper-bounds `E_game W R hR`. -/
theorem E_game_le_E_layer {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    E_game W R hR ≤ E_layer W K hK R hR := by
  unfold E_game E_layer
  have hKeq : K = (K - 1) + 1 := by omega
  have hle : v_K W K hK R hR ≤ v_K W ((K - 1) + 1) (Nat.succ_pos (K - 1)) R hR :=
    v_K_mono_K W hpos hK (by omega) R hR
  have hsup := le_ciSup (v_K_bddAbove W hpos R hR) (K - 1)
  linarith

/-- Uniform bounds `0 ≤ E_layer W K hK R hR ≤ R + W.L`. -/
theorem E_layer_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ E_layer W K hK R hR ∧ E_layer W K hK R hR ≤ R + W.L := by
  have hb := v_K_bounds W hpos K hK R hR
  unfold E_layer
  constructor <;> linarith

/-- Uniform bounds `0 ≤ E_game W R hR ≤ R + W.L`. -/
theorem E_game_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ E_game W R hR ∧ E_game W R hR ≤ R + W.L := by
  have hle : (⨆ k : ℕ, v_K W (k + 1) (Nat.succ_pos k) R hR) ≤ R :=
    ciSup_le (fun k => (v_K_bounds W hpos (k + 1) (Nat.succ_pos k) R hR).2)
  have hge : -W.L ≤ ⨆ k : ℕ, v_K W (k + 1) (Nat.succ_pos k) R hR :=
    (v_K_bounds W hpos 1 le_rfl R hR).1.trans (le_ciSup (v_K_bddAbove W hpos R hR) 0)
  unfold E_game
  constructor <;> linarith

/-- Monotone convergence of `E_layer W (k + 1) _ R hR` down to `E_game W R hR`. -/
theorem tendsto_E_layer_E_game {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun k : ℕ => E_layer W (k + 1) (Nat.succ_pos k) R hR) atTop (𝓝 (E_game W R hR)) := by
  have hmono : Monotone (fun k : ℕ => v_K W (k + 1) (Nat.succ_pos k) R hR) :=
    fun k₁ k₂ hle => v_K_mono_K W hpos (Nat.succ_pos k₁) (Nat.add_le_add_right hle 1) R hR
  have hv : Tendsto (fun k : ℕ => v_K W (k + 1) (Nat.succ_pos k) R hR) atTop
      (𝓝 (⨆ k : ℕ, v_K W (k + 1) (Nat.succ_pos k) R hR)) :=
    tendsto_atTop_ciSup hmono (v_K_bddAbove W hpos R hR)
  exact tendsto_const_nhds.sub hv

/-! ### 2. Rate Monotonicity (`V_KD_mono_R`, `v_K_mono_R`) -/

/-- Exact coordinatewise dominance between two records of the same type. -/
private def RecordDom : Record → Record → Prop
  | .cloud x₁ r₁, .cloud x₂ r₂ => x₁ ≤ x₂ ∧ r₁ ≤ r₂
  | .atom x₁, .atom x₂ => x₁ ≤ x₂
  | _, _ => False

/-- Exact coordinatewise dominance between two states of equal length. -/
private def StateDom {K : ℕ} (s₁ s₂ : GameState K) : Prop :=
  ∃ hlen : s₁.recs.length = s₂.recs.length,
    ∀ i : Fin s₁.recs.length, RecordDom s₁.recs[i] s₂.recs[i.cast hlen]

private lemma terminalVal_le_of_dom {K : ℕ} {s₁ s₂ : GameState K} (hdom : StateDom s₁ s₂) :
    terminalVal s₁ ≤ terminalVal s₂ := by
  obtain ⟨hlen, hget⟩ := hdom
  rw [terminalVal_le_iff]
  constructor
  · intro i x₁ r₁ hi
    have hg := hget i
    rw [hi] at hg
    cases h2 : s₂.recs[i.cast hlen] with
    | cloud x₂ r₂ =>
      rw [h2] at hg; dsimp [RecordDom] at hg
      linarith [le_terminalVal_of_cloud s₂ (i.cast hlen) h2, hg.1, hg.2]
    | atom _ => rw [h2] at hg; exact False.elim hg
  · intro i j x₁ y₁ hne hi hj
    have hgi := hget i
    have hgj := hget j
    rw [hi] at hgi; rw [hj] at hgj
    cases h2i : s₂.recs[i.cast hlen] with
    | cloud _ _ => rw [h2i] at hgi; exact False.elim hgi
    | atom x₂ =>
      cases h2j : s₂.recs[j.cast hlen] with
      | cloud _ _ => rw [h2j] at hgj; exact False.elim hgj
      | atom y₂ =>
        rw [h2i] at hgi; rw [h2j] at hgj
        dsimp [RecordDom] at hgi hgj
        have hne2 : i.cast hlen ≠ j.cast hlen := fun heq => hne (fin_ext_val heq)
        exact (min_le_min hgi hgj).trans (le_terminalVal_of_atoms s₂ hne2 h2i h2j)

private lemma StateDom.matchReorg {K : ℕ} {s₁ s₂ : GameState K}
    (hdom : StateDom s₁ s₂) (reorg1 : ReorgMove K s₁) :
    ∃ reorg2 : ReorgMove K s₂, StateDom reorg1.next reorg2.next := by
  obtain ⟨hlen, hget⟩ := hdom
  let nextRecs2 : List Record :=
    List.ofFn (fun j : Fin reorg1.next.recs.length =>
      let p2 := (reorg1.parent j).cast hlen
      match reorg1.next.recs[j], s₂.recs[p2] with
      | .cloud _ _, .cloud x₂ r₂ => Record.cloud x₂ r₂
      | .atom _, .cloud x₂ _ => Record.atom x₂
      | .atom _, .atom x₂ => Record.atom x₂
      | .cloud _ _, .atom x₂ => Record.atom x₂)
  let nextSt2 : GameState K :=
    { recs := nextRecs2
      len_pos := by simpa [nextRecs2] using reorg1.next.len_pos
      len_le := by simpa [nextRecs2] using reorg1.next.len_le
      has_cloud := by
        obtain ⟨j, hj⟩ := reorg1.next.exists_cloud_idx
        have hvr := reorg1.valid j
        have hg := hget (reorg1.parent j)
        cases h1j : reorg1.next.recs[j] with
        | cloud x₁ r₁ =>
          cases hp1 : s₁.recs[reorg1.parent j] with
          | cloud x10 r10 =>
            cases hp2 : s₂.recs[(reorg1.parent j).cast hlen] with
            | cloud x₂ r₂ =>
              refine ⟨Record.cloud x₂ r₂, ?_, rfl⟩
              rw [List.mem_ofFn]; exact ⟨j, by simp [h1j, hp2]⟩
            | atom _ => simp [hp1, hp2, RecordDom] at hg
          | atom _ => simp [h1j, hp1] at hvr
        | atom _ => simp [h1j, Record.isCloud] at hj
      rate_nonneg := by
        intro x' s' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨j, hj⟩ := hmem
        dsimp only at hj
        cases h1j : reorg1.next.recs[j] <;>
          cases hp2 : s₂.recs[(reorg1.parent j).cast hlen] <;>
          simp only [h1j, hp2] at hj
        · simp only [Record.cloud.injEq] at hj
          rcases hj with ⟨_, rfl⟩
          exact s₂.rate_nonneg_of_get ((reorg1.parent j).cast hlen) hp2
        · simp at hj
        · simp at hj
        · simp at hj }
  have hlen2 : reorg1.next.recs.length = nextSt2.recs.length := by simp [nextSt2, nextRecs2]
  let reorg2 : ReorgMove K s₂ :=
    { next := nextSt2
      parent := fun j => (reorg1.parent (j.cast hlen2.symm)).cast hlen
      valid := fun j => by
        let j0 : Fin reorg1.next.recs.length := j.cast hlen2.symm
        have hvr := reorg1.valid j0
        have hg := hget (reorg1.parent j0)
        have hg2 : nextSt2.recs[j] =
            match reorg1.next.recs[j0], s₂.recs[(reorg1.parent j0).cast hlen] with
            | .cloud _ _, .cloud x₂ r₂ => Record.cloud x₂ r₂
            | .atom _, .cloud x₂ _ => Record.atom x₂
            | .atom _, .atom x₂ => Record.atom x₂
            | .cloud _ _, .atom x₂ => Record.atom x₂ := List.getElem_ofFn _
        change match nextSt2.recs[j], s₂.recs[(reorg1.parent j0).cast hlen] with
          | .cloud x' s', .cloud x s => x' = x ∧ s' = s
          | .atom x', .cloud x _ => x' = x
          | .atom x', .atom x => x' = x
          | .cloud _ _, .atom _ => False
        rw [hg2]
        cases h1j : reorg1.next.recs[j0] <;> cases hp1 : s₁.recs[reorg1.parent j0] <;>
          cases hp2 : s₂.recs[(reorg1.parent j0).cast hlen] <;>
          simp only [h1j, hp1, hp2, RecordDom, and_self] at hvr hg ⊢
      atom_inj := fun j₁ j₂ hat heq => by
        let i₁ : Fin reorg1.next.recs.length := j₁.cast hlen2.symm
        let i₂ : Fin reorg1.next.recs.length := j₂.cast hlen2.symm
        have hg := hget (reorg1.parent i₁)
        have hat2 : (s₂.recs[(reorg1.parent i₁).cast hlen]).isCloud = false := hat
        have hat1 : (s₁.recs[reorg1.parent i₁]).isCloud = false := by
          cases hp1 : s₁.recs[reorg1.parent i₁] <;>
            cases hp2 : s₂.recs[(reorg1.parent i₁).cast hlen]
          · rw [hp2] at hat2; simp [Record.isCloud] at hat2
          · rw [hp1, hp2] at hg; exact False.elim hg
          · rfl
          · rfl
        exact fin_ext_val (reorg1.atom_inj i₁ i₂ hat1 (fin_ext_val heq)) }
  refine ⟨reorg2, hlen2, ?_⟩
  intro j0
  have hvr := reorg1.valid j0
  have hg := hget (reorg1.parent j0)
  have hg2 : reorg2.next.recs[j0.cast hlen2] =
      match reorg1.next.recs[j0], s₂.recs[(reorg1.parent j0).cast hlen] with
      | .cloud _ _, .cloud x₂ r₂ => Record.cloud x₂ r₂
      | .atom _, .cloud x₂ _ => Record.atom x₂
      | .atom _, .atom x₂ => Record.atom x₂
      | .cloud _ _, .atom x₂ => Record.atom x₂ := List.getElem_ofFn _
  rw [hg2]
  cases h1j : reorg1.next.recs[j0] <;> cases hp1 : s₁.recs[reorg1.parent j0] <;>
    cases hp2 : s₂.recs[(reorg1.parent j0).cast hlen] <;>
    simp only [h1j, hp1, hp2, RecordDom] at hvr hg ⊢
  · rcases hvr with ⟨rfl, rfl⟩; exact hg
  · subst hvr; exact hg.1
  · subst hvr; exact hg

private lemma StateDom.matchUpdate {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {h : ℝ} {s₁ s₂ : GameState K} (hdom : StateDom s₁ s₂)
    (assign2 : MinAssign X s₂)
    (upd1 : UpdateMove W K h s₁ (assign2.castLen hdom.1.symm)) :
    ∃ upd2 : UpdateMove W K h s₂ assign2, upd2.Q = upd1.Q ∧ StateDom upd1.next upd2.next := by
  obtain ⟨hlen, hget⟩ := hdom
  let assign1 : MinAssign X s₁ := assign2.castLen hlen.symm
  let uRecs2 : List Record :=
    List.ofFn (fun j : Fin upd1.next.recs.length =>
      let p2 := (upd1.parent j).cast hlen
      match s₂.recs[p2] with
      | .cloud x₂ r₂ =>
          Record.cloud (x₂ + h * F_gain W (assign2.cloudDist p2) upd1.Q (upd1.spend j))
            (r₂ - h * upd1.spend j)
      | .atom x₂ =>
          Record.atom (x₂ + h * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput p2) y)))
  let uSt2 : GameState K :=
    { recs := uRecs2
      len_pos := by simpa [uRecs2] using upd1.next.len_pos
      len_le := by simpa [uRecs2] using upd1.next.len_le
      has_cloud := by
        obtain ⟨j, hj⟩ := upd1.next.exists_cloud_idx
        have hvu := upd1.valid j
        have hg := hget (upd1.parent j)
        cases h1j : upd1.next.recs[j] with
        | cloud _ _ =>
          cases hp1 : s₁.recs[upd1.parent j] with
          | cloud _ _ =>
            cases hp2 : s₂.recs[(upd1.parent j).cast hlen] with
            | cloud x₂ r₂ =>
              refine ⟨Record.cloud
                (x₂ + h * F_gain W (assign2.cloudDist ((upd1.parent j).cast hlen)) upd1.Q (upd1.spend j))
                (r₂ - h * upd1.spend j), ?_, rfl⟩
              rw [List.mem_ofFn]; exact ⟨j, by simp [hp2]⟩
            | atom _ => simp [hp1, hp2, RecordDom] at hg
          | atom _ => simp [h1j, hp1] at hvu
        | atom _ => simp [h1j, Record.isCloud] at hj
      rate_nonneg := by
        intro x' s' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨j, hj⟩ := hmem
        dsimp only at hj
        have hvu := upd1.valid j
        have hg := hget (upd1.parent j)
        cases hp2 : s₂.recs[(upd1.parent j).cast hlen] with
        | cloud x₂ r₂ =>
          simp only [hp2, Record.cloud.injEq] at hj
          rcases hj with ⟨_, rfl⟩
          cases h1j : upd1.next.recs[j] <;> cases hp1 : s₁.recs[upd1.parent j] <;>
            simp only [h1j, hp1, hp2, RecordDom] at hvu hg
          linarith [hvu.2.2.1, hg.2]
        | atom _ => simp [hp2] at hj }
  have hlen2 : upd1.next.recs.length = uSt2.recs.length := by simp [uSt2, uRecs2]
  let upd2 : UpdateMove W K h s₂ assign2 :=
    { Q := upd1.Q
      next := uSt2
      parent := fun j => (upd1.parent (j.cast hlen2.symm)).cast hlen
      spend := fun j => upd1.spend (j.cast hlen2.symm)
      valid := fun j => by
        let j0 : Fin upd1.next.recs.length := j.cast hlen2.symm
        have hvu := upd1.valid j0
        have hg := hget (upd1.parent j0)
        have hg2 : uSt2.recs[j] =
            match s₂.recs[(upd1.parent j0).cast hlen] with
            | .cloud x₂ r₂ =>
                Record.cloud (x₂ + h * F_gain W (assign2.cloudDist ((upd1.parent j0).cast hlen)) upd1.Q (upd1.spend j0))
                  (r₂ - h * upd1.spend j0)
            | .atom x₂ =>
                Record.atom (x₂ + h * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput ((upd1.parent j0).cast hlen)) y)) :=
          List.getElem_ofFn _
        change match uSt2.recs[j], s₂.recs[(upd1.parent j0).cast hlen] with
          | .cloud x' s', .cloud x s =>
              0 ≤ upd1.spend j0 ∧ upd1.spend j0 ≤ W.L ∧ h * upd1.spend j0 ≤ s ∧
              x' = x + h * F_gain W (assign2.cloudDist ((upd1.parent j0).cast hlen)) upd1.Q (upd1.spend j0) ∧
              s' = s - h * upd1.spend j0
          | .atom x', .atom x =>
              x' = x + h * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput ((upd1.parent j0).cast hlen)) y)
          | _, _ => False
        rw [hg2]
        cases hp2 : s₂.recs[(upd1.parent j0).cast hlen] with
        | cloud x₂ r₂ =>
          cases h1j : upd1.next.recs[j0] <;> cases hp1 : s₁.recs[upd1.parent j0] <;>
            simp only [h1j, hp1, hp2, RecordDom] at hvu hg
          exact ⟨hvu.1, hvu.2.1, by linarith [hvu.2.2.1, hg.2], rfl, rfl⟩
        | atom x₂ => rfl
      atom_inj := fun j₁ j₂ hat heq => by
        let i₁ : Fin upd1.next.recs.length := j₁.cast hlen2.symm
        let i₂ : Fin upd1.next.recs.length := j₂.cast hlen2.symm
        have hg := hget (upd1.parent i₁)
        have hat2 : (s₂.recs[(upd1.parent i₁).cast hlen]).isCloud = false := hat
        have hat1 : (s₁.recs[upd1.parent i₁]).isCloud = false := by
          cases hp1 : s₁.recs[upd1.parent i₁] <;>
            cases hp2 : s₂.recs[(upd1.parent i₁).cast hlen]
          · rw [hp2] at hat2; simp [Record.isCloud] at hat2
          · rw [hp1, hp2] at hg; exact False.elim hg
          · rfl
          · rfl
        exact fin_ext_val (upd1.atom_inj i₁ i₂ hat1 (fin_ext_val heq)) }
  refine ⟨upd2, rfl, hlen2, ?_⟩
  intro j0
  have hvu := upd1.valid j0
  have hg := hget (upd1.parent j0)
  have hg2 : upd2.next.recs[j0.cast hlen2] =
      match s₂.recs[(upd1.parent j0).cast hlen] with
      | .cloud x₂ r₂ =>
          Record.cloud (x₂ + h * F_gain W (assign2.cloudDist ((upd1.parent j0).cast hlen)) upd1.Q (upd1.spend j0))
            (r₂ - h * upd1.spend j0)
      | .atom x₂ =>
          Record.atom (x₂ + h * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput ((upd1.parent j0).cast hlen)) y)) :=
    List.getElem_ofFn _
  rw [hg2]
  cases h1j : upd1.next.recs[j0] with
  | cloud x₁' r₁' =>
    cases hp1 : s₁.recs[upd1.parent j0] with
    | cloud x₁ r₁ =>
      cases hp2 : s₂.recs[(upd1.parent j0).cast hlen] with
      | cloud x₂ r₂ =>
        simp only [h1j, hp1] at hvu
        simp only [hp1, hp2, RecordDom] at hg
        have hcd : assign1.cloudDist (upd1.parent j0) = assign2.cloudDist ((upd1.parent j0).cast hlen) := rfl
        rw [hcd] at hvu
        dsimp [RecordDom]
        exact ⟨by linarith [hvu.2.2.2.1, hg.1], by linarith [hvu.2.2.2.2, hg.2]⟩
      | atom _ => simp [hp1, hp2, RecordDom] at hg
    | atom _ => simp [h1j, hp1] at hvu
  | atom x₁' =>
    cases hp1 : s₁.recs[upd1.parent j0] with
    | cloud _ _ => simp [h1j, hp1] at hvu
    | atom x₁ =>
      cases hp2 : s₂.recs[(upd1.parent j0).cast hlen] with
      | cloud _ _ => simp [hp1, hp2, RecordDom] at hg
      | atom x₂ =>
        simp only [h1j, hp1] at hvu
        simp only [hp1, hp2, RecordDom] at hg
        have hai : assign1.atomInput (upd1.parent j0) = assign2.atomInput ((upd1.parent j0).cast hlen) := rfl
        rw [hai] at hvu
        dsimp [RecordDom]
        linarith

private lemma gameVal_mono_dom {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) → ∀ (s₁ s₂ : GameState K), StateDom s₁ s₂ →
      gameVal W K hs s₁ ≤ gameVal W K hs s₂
  | [], _, _, _, hdom => terminalVal_le_of_dom hdom
  | h :: hs, hnn, s₁, s₂, hdom => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have ih := gameVal_mono_dom W hpos K hs hhs
    have hbdd1 := gameVal_step_bdd W hpos K hh hhs s₁
    have hbdd2 := gameVal_step_bdd W hpos K hh hhs s₂
    unfold gameVal stepVal
    apply ciSup_le
    intro reorg1
    obtain ⟨reorg2, hdom_r⟩ := hdom.matchReorg reorg1
    refine le_trans ?_ (le_ciSup hbdd2.2.2 reorg2)
    apply le_ciInf
    intro assign2
    let assign1 : MinAssign X reorg1.next := assign2.castLen hdom_r.1.symm
    refine (ciInf_le (hbdd1.2.1 reorg1) assign1).trans ?_
    apply ciSup_le
    intro upd1
    obtain ⟨upd2, hQ, hdom_u⟩ := hdom_r.matchUpdate assign2 upd1
    have hle := le_ciSup (hbdd2.1 reorg2 assign2) upd2
    rw [hQ] at hle
    exact (add_le_add le_rfl (ih upd1.next upd2.next hdom_u)).trans hle

/-- Monotonicity of `V_KD` in the initial rate `R ≥ 0`. -/
theorem V_KD_mono_R {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K D : ℕ) (hK : 1 ≤ K)
    {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) (hle : R₁ ≤ R₂) :
    V_KD W K D hK R₁ h1 ≤ V_KD W K D hK R₂ h2 := by
  unfold V_KD
  apply gameVal_mono_dom W hpos K (List.replicate D (1 / (D : ℝ))) (replicate_nonneg D)
  refine ⟨rfl, fun i => ?_⟩
  have hi : i = ⟨0, by simp [initState]⟩ :=
    Fin.ext (by have := i.2; simp [initState] at this; omega)
  subst hi
  exact ⟨le_rfl, hle⟩

/-- Monotonicity of the inner limit `v_K` in the initial rate `R ≥ 0`. -/
theorem v_K_mono_R {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K)
    {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) (hle : R₁ ≤ R₂) :
    v_K W K hK R₁ h1 ≤ v_K W K hK R₂ h2 :=
  le_of_tendsto_of_tendsto (tendsto_V_KD_v_K W hpos K hK R₁ h1)
    (tendsto_V_KD_v_K W hpos K hK R₂ h2)
    (Eventually.of_forall (fun D => V_KD_mono_R W hpos K D hK h1 h2 hle))

/-! ### 3. Sharp Rate Modulus and Continuity in `R` (CX Eq. (2)) -/

/-- Exact rate-coupling potential relation: `x₁ - x₂ + T * max 0 (r₁ - r₂) ≤ A` on clouds,
    `x₁ - x₂ ≤ A` on atoms. Preserves `T * Δ` across clamping with zero extra `+ Δ` factor. -/
private def RecordRateClose (T A : ℝ) : Record → Record → Prop
  | .cloud x₁ r₁, .cloud x₂ r₂ => x₁ - x₂ + T * max 0 (r₁ - r₂) ≤ A
  | .atom x₁, .atom x₂ => x₁ - x₂ ≤ A
  | _, _ => False

private def StateRateClose {K : ℕ} (T A : ℝ) (s₁ s₂ : GameState K) : Prop :=
  ∃ hlen : s₁.recs.length = s₂.recs.length,
    ∀ i : Fin s₁.recs.length, RecordRateClose T A s₁.recs[i] s₂.recs[i.cast hlen]

private lemma terminalVal_le_of_rateClose {K : ℕ} {T A : ℝ} (hT : 1 ≤ T)
    {s₁ s₂ : GameState K} (hcl : StateRateClose T A s₁ s₂) :
    terminalVal s₁ ≤ terminalVal s₂ + A := by
  obtain ⟨hlen, hget⟩ := hcl
  rw [terminalVal_le_iff]
  constructor
  · intro i x₁ r₁ hi
    have hg := hget i
    rw [hi] at hg
    cases h2 : s₂.recs[i.cast hlen] with
    | cloud x₂ r₂ =>
      rw [h2] at hg; dsimp [RecordRateClose] at hg
      have hmax_nn : 0 ≤ max 0 (r₁ - r₂) := le_max_left _ _
      have hr_le : r₁ - r₂ ≤ T * max 0 (r₁ - r₂) :=
        (le_max_right 0 (r₁ - r₂)).trans (le_mul_of_one_le_left hmax_nn hT)
      linarith [le_terminalVal_of_cloud s₂ (i.cast hlen) h2]
    | atom _ => rw [h2] at hg; exact False.elim hg
  · intro i j x₁ y₁ hne hi hj
    have hgi := hget i
    have hgj := hget j
    rw [hi] at hgi; rw [hj] at hgj
    cases h2i : s₂.recs[i.cast hlen] with
    | cloud _ _ => rw [h2i] at hgi; exact False.elim hgi
    | atom x₂ =>
      cases h2j : s₂.recs[j.cast hlen] with
      | cloud _ _ => rw [h2j] at hgj; exact False.elim hgj
      | atom y₂ =>
        rw [h2i] at hgi; rw [h2j] at hgj
        dsimp [RecordRateClose] at hgi hgj
        have hne2 : i.cast hlen ≠ j.cast hlen := fun heq => hne (fin_ext_val heq)
        have hmin : min x₁ y₁ ≤ min x₂ y₂ + A := by
          rw [← min_add_add_right]
          exact min_le_min (by linarith) (by linarith)
        linarith [le_terminalVal_of_atoms s₂ hne2 h2i h2j]

private lemma StateRateClose.matchReorg {K : ℕ} {T A : ℝ} (hT : 1 ≤ T)
    {s₁ s₂ : GameState K} (hcl : StateRateClose T A s₁ s₂) (reorg1 : ReorgMove K s₁) :
    ∃ reorg2 : ReorgMove K s₂, StateRateClose T A reorg1.next reorg2.next := by
  obtain ⟨hlen, hget⟩ := hcl
  have hTp : 0 ≤ T := zero_le_one.trans hT
  let nextRecs2 : List Record :=
    List.ofFn (fun j : Fin reorg1.next.recs.length =>
      let p2 := (reorg1.parent j).cast hlen
      match reorg1.next.recs[j], s₂.recs[p2] with
      | .cloud _ _, .cloud x₂ r₂ => Record.cloud x₂ r₂
      | .atom _, .cloud x₂ _ => Record.atom x₂
      | .atom _, .atom x₂ => Record.atom x₂
      | .cloud _ _, .atom x₂ => Record.atom x₂)
  let nextSt2 : GameState K :=
    { recs := nextRecs2
      len_pos := by simpa [nextRecs2] using reorg1.next.len_pos
      len_le := by simpa [nextRecs2] using reorg1.next.len_le
      has_cloud := by
        obtain ⟨j, hj⟩ := reorg1.next.exists_cloud_idx
        have hvr := reorg1.valid j
        have hg := hget (reorg1.parent j)
        cases h1j : reorg1.next.recs[j] with
        | cloud _ _ =>
          cases hp1 : s₁.recs[reorg1.parent j] with
          | cloud _ _ =>
            cases hp2 : s₂.recs[(reorg1.parent j).cast hlen] with
            | cloud x₂ r₂ =>
              refine ⟨Record.cloud x₂ r₂, ?_, rfl⟩
              rw [List.mem_ofFn]; exact ⟨j, by simp [h1j, hp2]⟩
            | atom _ => simp [hp1, hp2, RecordRateClose] at hg
          | atom _ => simp [h1j, hp1] at hvr
        | atom _ => simp [h1j, Record.isCloud] at hj
      rate_nonneg := by
        intro x' s' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨j, hj⟩ := hmem
        dsimp only at hj
        cases h1j : reorg1.next.recs[j] <;>
          cases hp2 : s₂.recs[(reorg1.parent j).cast hlen] <;>
          simp only [h1j, hp2] at hj
        · simp only [Record.cloud.injEq] at hj
          rcases hj with ⟨_, rfl⟩
          exact s₂.rate_nonneg_of_get ((reorg1.parent j).cast hlen) hp2
        · simp at hj
        · simp at hj
        · simp at hj }
  have hlen2 : reorg1.next.recs.length = nextSt2.recs.length := by simp [nextSt2, nextRecs2]
  let reorg2 : ReorgMove K s₂ :=
    { next := nextSt2
      parent := fun j => (reorg1.parent (j.cast hlen2.symm)).cast hlen
      valid := fun j => by
        let j0 : Fin reorg1.next.recs.length := j.cast hlen2.symm
        have hvr := reorg1.valid j0
        have hg := hget (reorg1.parent j0)
        have hg2 : nextSt2.recs[j] =
            match reorg1.next.recs[j0], s₂.recs[(reorg1.parent j0).cast hlen] with
            | .cloud _ _, .cloud x₂ r₂ => Record.cloud x₂ r₂
            | .atom _, .cloud x₂ _ => Record.atom x₂
            | .atom _, .atom x₂ => Record.atom x₂
            | .cloud _ _, .atom x₂ => Record.atom x₂ := List.getElem_ofFn _
        change match nextSt2.recs[j], s₂.recs[(reorg1.parent j0).cast hlen] with
          | .cloud x' s', .cloud x s => x' = x ∧ s' = s
          | .atom x', .cloud x _ => x' = x
          | .atom x', .atom x => x' = x
          | .cloud _ _, .atom _ => False
        rw [hg2]
        cases h1j : reorg1.next.recs[j0] <;> cases hp1 : s₁.recs[reorg1.parent j0] <;>
          cases hp2 : s₂.recs[(reorg1.parent j0).cast hlen] <;>
          simp only [h1j, hp1, hp2, RecordRateClose, and_self] at hvr hg ⊢
      atom_inj := fun j₁ j₂ hat heq => by
        let i₁ : Fin reorg1.next.recs.length := j₁.cast hlen2.symm
        let i₂ : Fin reorg1.next.recs.length := j₂.cast hlen2.symm
        have hg := hget (reorg1.parent i₁)
        have hat2 : (s₂.recs[(reorg1.parent i₁).cast hlen]).isCloud = false := hat
        have hat1 : (s₁.recs[reorg1.parent i₁]).isCloud = false := by
          cases hp1 : s₁.recs[reorg1.parent i₁] <;>
            cases hp2 : s₂.recs[(reorg1.parent i₁).cast hlen]
          · rw [hp2] at hat2; simp [Record.isCloud] at hat2
          · rw [hp1, hp2] at hg; exact False.elim hg
          · rfl
          · rfl
        exact fin_ext_val (reorg1.atom_inj i₁ i₂ hat1 (fin_ext_val heq)) }
  refine ⟨reorg2, hlen2, ?_⟩
  intro j0
  have hvr := reorg1.valid j0
  have hg := hget (reorg1.parent j0)
  have hg2 : reorg2.next.recs[j0.cast hlen2] =
      match reorg1.next.recs[j0], s₂.recs[(reorg1.parent j0).cast hlen] with
      | .cloud _ _, .cloud x₂ r₂ => Record.cloud x₂ r₂
      | .atom _, .cloud x₂ _ => Record.atom x₂
      | .atom _, .atom x₂ => Record.atom x₂
      | .cloud _ _, .atom x₂ => Record.atom x₂ := List.getElem_ofFn _
  rw [hg2]
  cases h1j : reorg1.next.recs[j0] with
  | cloud x1' r1' =>
    cases hp1 : s₁.recs[reorg1.parent j0] with
    | cloud x1 r1 =>
      cases hp2 : s₂.recs[(reorg1.parent j0).cast hlen] with
      | cloud x2 r2 =>
        simp only [h1j, hp1, hp2, RecordRateClose] at hvr hg ⊢
        rcases hvr with ⟨rfl, rfl⟩; exact hg
      | atom _ => simp only [h1j, hp1, hp2, RecordRateClose] at hvr hg ⊢
    | atom _ => simp only [h1j, hp1] at hvr ⊢
  | atom x1' =>
    cases hp1 : s₁.recs[reorg1.parent j0] with
    | cloud x1 r1 =>
      cases hp2 : s₂.recs[(reorg1.parent j0).cast hlen] with
      | cloud x2 r2 =>
        simp only [h1j, hp1, hp2, RecordRateClose] at hvr hg ⊢
        subst hvr
        have hnn : 0 ≤ T * max 0 (r1 - r2) := mul_nonneg hTp (le_max_left _ _)
        linarith
      | atom _ => simp only [h1j, hp1, hp2, RecordRateClose] at hvr hg ⊢
    | atom x1 =>
      cases hp2 : s₂.recs[(reorg1.parent j0).cast hlen] with
      | cloud _ _ => simp only [h1j, hp1, hp2, RecordRateClose] at hvr hg ⊢
      | atom x2 =>
        simp only [h1j, hp1, hp2, RecordRateClose] at hvr hg ⊢
        subst hvr; exact hg

private lemma StateRateClose.matchUpdate {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ}
    {h T A : ℝ} (hh : 0 ≤ h) (hT : 1 ≤ T)
    {s₁ s₂ : GameState K} (hcl : StateRateClose T A s₁ s₂)
    (assign2 : MinAssign X s₂)
    (upd1 : UpdateMove W K h s₁ (assign2.castLen hcl.1.symm)) :
    ∃ upd2 : UpdateMove W K h s₂ assign2,
      upd2.Q = upd1.Q ∧
      StateRateClose T (A + h * (W.L ^ 2 / (2 * T))) upd1.next upd2.next := by
  obtain ⟨hlen, hget⟩ := hcl
  have hTp : 0 < T := lt_of_lt_of_le zero_lt_one hT
  let assign1 : MinAssign X s₁ := assign2.castLen hlen.symm
  let b₂ : Fin upd1.next.recs.length → ℝ := fun j =>
    match s₂.recs[(upd1.parent j).cast hlen] with
    | .cloud _ r₂ => if h = 0 then upd1.spend j else min (upd1.spend j) (r₂ / h)
    | .atom _ => 0
  have hb2_cloud : ∀ (j : Fin upd1.next.recs.length) {x₂ r₂ : ℝ},
      s₂.recs[(upd1.parent j).cast hlen] = Record.cloud x₂ r₂ →
      b₂ j = if h = 0 then upd1.spend j else min (upd1.spend j) (r₂ / h) := by
    intro j x₂ r₂ hp2
    change (match s₂.recs[(upd1.parent j).cast hlen] with
      | .cloud _ r₂ => if h = 0 then upd1.spend j else min (upd1.spend j) (r₂ / h)
      | .atom _ => 0) = _
    rw [hp2]
  let uRecs2 : List Record :=
    List.ofFn (fun j : Fin upd1.next.recs.length =>
      let p2 := (upd1.parent j).cast hlen
      match s₂.recs[p2] with
      | .cloud x₂ r₂ =>
          Record.cloud (x₂ + h * F_gain W (assign2.cloudDist p2) upd1.Q (b₂ j))
            (r₂ - h * b₂ j)
      | .atom x₂ =>
          Record.atom (x₂ + h * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput p2) y)))
  let uSt2 : GameState K :=
    { recs := uRecs2
      len_pos := by simpa [uRecs2] using upd1.next.len_pos
      len_le := by simpa [uRecs2] using upd1.next.len_le
      has_cloud := by
        obtain ⟨j, hj⟩ := upd1.next.exists_cloud_idx
        have hvu := upd1.valid j
        have hg := hget (upd1.parent j)
        cases h1j : upd1.next.recs[j] with
        | cloud _ _ =>
          cases hp1 : s₁.recs[upd1.parent j] with
          | cloud _ _ =>
            cases hp2 : s₂.recs[(upd1.parent j).cast hlen] with
            | cloud x₂ r₂ =>
              refine ⟨Record.cloud
                (x₂ + h * F_gain W (assign2.cloudDist ((upd1.parent j).cast hlen)) upd1.Q (b₂ j))
                (r₂ - h * b₂ j), ?_, rfl⟩
              rw [List.mem_ofFn]; exact ⟨j, by simp [hp2]⟩
            | atom _ => simp [hp1, hp2, RecordRateClose] at hg
          | atom _ => simp [h1j, hp1] at hvu
        | atom _ => simp [h1j, Record.isCloud] at hj
      rate_nonneg := by
        intro x' s' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨j, hj⟩ := hmem
        dsimp only at hj
        cases hp2 : s₂.recs[(upd1.parent j).cast hlen] with
        | cloud x₂ r₂ =>
          simp only [hp2, Record.cloud.injEq] at hj
          rcases hj with ⟨_, rfl⟩
          have hr2_nn : 0 ≤ r₂ := s₂.rate_nonneg_of_get _ hp2
          rw [hb2_cloud j hp2]
          rcases eq_or_lt_of_le hh with rfl | hhp
          · simp [hr2_nn]
          · simp only [hhp.ne', ↓reduceIte]
            have hle_div : min (upd1.spend j) (r₂ / h) ≤ r₂ / h := min_le_right _ _
            have hmul : h * min (upd1.spend j) (r₂ / h) ≤ r₂ := by
              have := (le_div_iff₀ hhp).mp hle_div; linarith
            linarith
        | atom _ => simp [hp2] at hj }
  have hlen2 : upd1.next.recs.length = uSt2.recs.length := by simp [uSt2, uRecs2]
  let upd2 : UpdateMove W K h s₂ assign2 :=
    { Q := upd1.Q
      next := uSt2
      parent := fun j => (upd1.parent (j.cast hlen2.symm)).cast hlen
      spend := fun j => b₂ (j.cast hlen2.symm)
      valid := fun j => by
        let j0 : Fin upd1.next.recs.length := j.cast hlen2.symm
        have hvu := upd1.valid j0
        have hg := hget (upd1.parent j0)
        have hg2 : uSt2.recs[j] =
            match s₂.recs[(upd1.parent j0).cast hlen] with
            | .cloud x₂ r₂ =>
                Record.cloud (x₂ + h * F_gain W (assign2.cloudDist ((upd1.parent j0).cast hlen)) upd1.Q (b₂ j0))
                  (r₂ - h * b₂ j0)
            | .atom x₂ =>
                Record.atom (x₂ + h * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput ((upd1.parent j0).cast hlen)) y)) :=
          List.getElem_ofFn _
        change match uSt2.recs[j], s₂.recs[(upd1.parent j0).cast hlen] with
          | .cloud x' s', .cloud x s =>
              0 ≤ b₂ j0 ∧ b₂ j0 ≤ W.L ∧ h * b₂ j0 ≤ s ∧
              x' = x + h * F_gain W (assign2.cloudDist ((upd1.parent j0).cast hlen)) upd1.Q (b₂ j0) ∧
              s' = s - h * b₂ j0
          | .atom x', .atom x =>
              x' = x + h * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput ((upd1.parent j0).cast hlen)) y)
          | _, _ => False
        rw [hg2]
        cases hp2 : s₂.recs[(upd1.parent j0).cast hlen] with
        | cloud x₂ r₂ =>
          have hr2_nn : 0 ≤ r₂ := s₂.rate_nonneg_of_get _ hp2
          have hsp1 : 0 ≤ upd1.spend j0 ∧ upd1.spend j0 ≤ W.L := by
            cases h1j : upd1.next.recs[j0] <;> cases hp1 : s₁.recs[upd1.parent j0] <;>
              simp only [h1j, hp1, hp2, RecordRateClose] at hvu hg
            exact ⟨hvu.1, hvu.2.1⟩
          rw [hb2_cloud j0 hp2]
          rcases eq_or_lt_of_le hh with rfl | hhp
          · simp [hsp1.1, hsp1.2, hr2_nn]
          · simp only [hhp.ne', ↓reduceIte]
            refine ⟨le_min hsp1.1 (div_nonneg hr2_nn hhp.le), (min_le_left _ _).trans hsp1.2,
              ?_, trivial, trivial⟩
            have hle_div : min (upd1.spend j0) (r₂ / h) ≤ r₂ / h := min_le_right _ _
            have := (le_div_iff₀ hhp).mp hle_div; linarith
        | atom x₂ => rfl
      atom_inj := fun j₁ j₂ hat heq => by
        let i₁ : Fin upd1.next.recs.length := j₁.cast hlen2.symm
        let i₂ : Fin upd1.next.recs.length := j₂.cast hlen2.symm
        have hg := hget (upd1.parent i₁)
        have hat2 : (s₂.recs[(upd1.parent i₁).cast hlen]).isCloud = false := hat
        have hat1 : (s₁.recs[upd1.parent i₁]).isCloud = false := by
          cases hp1 : s₁.recs[upd1.parent i₁] <;>
            cases hp2 : s₂.recs[(upd1.parent i₁).cast hlen]
          · rw [hp2] at hat2; simp [Record.isCloud] at hat2
          · rw [hp1, hp2] at hg; exact False.elim hg
          · rfl
          · rfl
        exact fin_ext_val (upd1.atom_inj i₁ i₂ hat1 (fin_ext_val heq)) }
  refine ⟨upd2, rfl, hlen2, ?_⟩
  intro j0
  have hvu := upd1.valid j0
  have hg := hget (upd1.parent j0)
  have hg2 : upd2.next.recs[j0.cast hlen2] =
      match s₂.recs[(upd1.parent j0).cast hlen] with
      | .cloud x₂ r₂ =>
          Record.cloud (x₂ + h * F_gain W (assign2.cloudDist ((upd1.parent j0).cast hlen)) upd1.Q (b₂ j0))
            (r₂ - h * b₂ j0)
      | .atom x₂ =>
          Record.atom (x₂ + h * ∑ y : Y, upd1.Q y * Real.log (W.prob (assign2.atomInput ((upd1.parent j0).cast hlen)) y)) :=
    List.getElem_ofFn _
  rw [hg2]
  have hquad_nn : 0 ≤ h * (W.L ^ 2 / (2 * T)) := by positivity
  cases h1j : upd1.next.recs[j0] with
  | cloud x₁' r₁' =>
    cases hp1 : s₁.recs[upd1.parent j0] with
    | cloud x₁ r₁ =>
      cases hp2 : s₂.recs[(upd1.parent j0).cast hlen] with
      | cloud x₂ r₂ =>
        simp only [h1j, hp1] at hvu
        simp only [hp1, hp2, RecordRateClose] at hg
        rcases hvu with ⟨hb1_nn, _, hhb1, hx1', hr1'⟩
        have hcd : assign1.cloudDist (upd1.parent j0) = assign2.cloudDist ((upd1.parent j0).cast hlen) := rfl
        rw [hcd] at hx1'
        set π₂ := assign2.cloudDist ((upd1.parent j0).cast hlen)
        dsimp [RecordRateClose]
        rw [hb2_cloud j0 hp2]
        rcases eq_or_lt_of_le hh with rfl | hhp
        · simp only [↓reduceIte, zero_mul, add_zero, sub_zero] at hx1' hr1' ⊢
          rw [hx1', hr1']; linarith
        · simp only [hhp.ne', ↓reduceIte]
          rcases le_total (upd1.spend j0) (r₂ / h) with hle | hlt
          · rw [min_eq_left hle, hx1', hr1']
            have h1 : x₁ + h * F_gain W π₂ upd1.Q (upd1.spend j0) -
                (x₂ + h * F_gain W π₂ upd1.Q (upd1.spend j0)) = x₁ - x₂ := by ring
            have h2 : r₁ - h * upd1.spend j0 - (r₂ - h * upd1.spend j0) = r₁ - r₂ := by ring
            rw [h1, h2]
            linarith
          · rw [min_eq_right hlt, mul_div_cancel₀ _ hhp.ne', sub_self, sub_zero, hx1', hr1']
            have hr2_nn : 0 ≤ r₂ := s₂.rate_nonneg_of_get _ hp2
            have hb2_nn : 0 ≤ r₂ / h := div_nonneg hr2_nn hhp.le
            have hmod := F_gain_modulus W hpos π₂ upd1.Q hb2_nn hlt hT
            have hmod_mul := mul_le_mul_of_nonneg_left hmod hhp.le
            have hr1'_nn : 0 ≤ r₁ - h * upd1.spend j0 := by linarith
            have hr_pos : 0 ≤ r₁ - r₂ := by
              have hmul_lt : r₂ ≤ h * upd1.spend j0 := by
                have := (div_le_iff₀ hhp).mp hlt; linarith
              linarith
            rw [max_eq_right hr1'_nn]
            rw [max_eq_right hr_pos] at hg
            have hmul_cancel : h * (T * (upd1.spend j0 - r₂ / h) + W.L ^ 2 / (2 * T)) =
                T * (h * upd1.spend j0 - r₂) + h * (W.L ^ 2 / (2 * T)) := by
              field_simp [hhp.ne', hTp.ne']
            rw [hmul_cancel] at hmod_mul
            linarith
      | atom _ => simp [hp1, hp2, RecordRateClose] at hg
    | atom _ => simp [h1j, hp1] at hvu
  | atom x₁' =>
    cases hp1 : s₁.recs[upd1.parent j0] with
    | cloud _ _ => simp [h1j, hp1] at hvu
    | atom x₁ =>
      cases hp2 : s₂.recs[(upd1.parent j0).cast hlen] with
      | cloud _ _ => simp [hp1, hp2, RecordRateClose] at hg
      | atom x₂ =>
        simp only [h1j, hp1] at hvu
        simp only [hp1, hp2, RecordRateClose] at hg
        have hai : assign1.atomInput (upd1.parent j0) = assign2.atomInput ((upd1.parent j0).cast hlen) := rfl
        rw [hai] at hvu
        dsimp [RecordRateClose]
        linarith

private lemma gameVal_rate_modulus_aux {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) →
      ∀ (A : ℝ) (s₁ s₂ : GameState K), StateRateClose T A s₁ s₂ →
        gameVal W K hs s₁ ≤ gameVal W K hs s₂ + A + hs.sum * (W.L ^ 2 / (2 * T))
  | [], _, A, s₁, s₂, hcl => by
    simp only [gameVal, List.sum_nil, zero_mul, add_zero]
    exact terminalVal_le_of_rateClose hT hcl
  | h :: hs, hnn, A, s₁, s₂, hcl => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have ih := gameVal_rate_modulus_aux W hpos K hT hs hhs
    have hbdd1 := gameVal_step_bdd W hpos K hh hhs s₁
    have hbdd2 := gameVal_step_bdd W hpos K hh hhs s₂
    unfold gameVal stepVal
    apply ciSup_le
    intro reorg1
    obtain ⟨reorg2, hcl_r⟩ := hcl.matchReorg hT reorg1
    have hsup2 := le_ciSup hbdd2.2.2 reorg2
    suffices hgoal :
        (⨅ assign1 : MinAssign X reorg1.next,
          ⨆ upd1 : UpdateMove W K h reorg1.next assign1,
            h * entropy upd1.Q + gameVal W K hs upd1.next) ≤
        (⨅ assign2 : MinAssign X reorg2.next,
          ⨆ upd2 : UpdateMove W K h reorg2.next assign2,
            h * entropy upd2.Q + gameVal W K hs upd2.next) +
          A + (h :: hs).sum * (W.L ^ 2 / (2 * T)) by
      linarith
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply le_ciInf
    intro assign2
    rw [sub_le_iff_le_add, sub_le_iff_le_add]
    let assign1 : MinAssign X reorg1.next := assign2.castLen hcl_r.1.symm
    refine (ciInf_le (hbdd1.2.1 reorg1) assign1).trans ?_
    apply ciSup_le
    intro upd1
    obtain ⟨upd2, hQ, hcl_u⟩ := hcl_r.matchUpdate hpos hh hT assign2 upd1
    have hle2 := le_ciSup (hbdd2.1 reorg2 assign2) upd2
    rw [hQ] at hle2
    have hih := ih (A + h * (W.L ^ 2 / (2 * T))) upd1.next upd2.next hcl_u
    simp only [List.sum_cons]
    linarith

/-- **CX Eq. (2) for `V_KD`**: for `0 ≤ R₁ ≤ R₂` and `T ≥ 1`,
    `V_KD(R₂) ≤ V_KD(R₁) + T * (R₂ - R₁) + L^2 / (2 * T)`. -/
theorem V_KD_rate_modulus {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K D : ℕ) (hK : 1 ≤ K)
    {R₁ R₂ T : ℝ} (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) (hle : R₁ ≤ R₂) (hT : 1 ≤ T) :
    V_KD W K D hK R₂ h2 ≤ V_KD W K D hK R₁ h1 + T * (R₂ - R₁) + W.L ^ 2 / (2 * T) := by
  unfold V_KD
  have hcl : StateRateClose T (T * (R₂ - R₁)) (initState K hK R₂ h2) (initState K hK R₁ h1) := by
    refine ⟨rfl, fun i => ?_⟩
    have hi : i = ⟨0, by simp [initState]⟩ :=
      Fin.ext (by have := i.2; simp [initState] at this; omega)
    subst hi
    change 0 - 0 + T * max 0 (R₂ - R₁) ≤ T * (R₂ - R₁)
    rw [sub_self, zero_add, max_eq_right (sub_nonneg.mpr hle)]
  have haux := gameVal_rate_modulus_aux W hpos K hT (List.replicate D (1 / (D : ℝ)))
    (replicate_nonneg D) (T * (R₂ - R₁)) _ _ hcl
  have hsum := replicate_sum_le_one D
  have hTp : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hqnn : 0 ≤ W.L ^ 2 / (2 * T) := by positivity
  nlinarith

/-- **CX Eq. (2) for `v_K`**: for `0 ≤ R₁ ≤ R₂` and `T ≥ 1`,
    `v_K(R₂) ≤ v_K(R₁) + T * (R₂ - R₁) + L^2 / (2 * T)`. -/
theorem v_K_rate_modulus {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K)
    {R₁ R₂ T : ℝ} (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) (hle : R₁ ≤ R₂) (hT : 1 ≤ T) :
    v_K W K hK R₂ h2 ≤ v_K W K hK R₁ h1 + T * (R₂ - R₁) + W.L ^ 2 / (2 * T) := by
  have ht2 := tendsto_V_KD_v_K W hpos K hK R₂ h2
  have ht1 : Tendsto (fun D : ℕ => V_KD W K D hK R₁ h1 + T * (R₂ - R₁) + W.L ^ 2 / (2 * T))
      atTop (𝓝 (v_K W K hK R₁ h1 + T * (R₂ - R₁) + W.L ^ 2 / (2 * T))) :=
    ((tendsto_V_KD_v_K W hpos K hK R₁ h1).add tendsto_const_nhds).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto ht2 ht1
    (Eventually.of_forall (fun D => V_KD_rate_modulus W hpos K D hK h1 h2 hle hT))

/-- Specialization of CX Eq. (2) at `R₁ = 0`:
    `v_K(R) ≤ v_K(0) + T * R + L^2 / (2 * T)` for all `R ≥ 0, T ≥ 1`. -/
theorem v_K_rate_modulus_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K)
    {R T : ℝ} (hR : 0 ≤ R) (hT : 1 ≤ T) :
    v_K W K hK R hR ≤ v_K W K hK 0 le_rfl + T * R + W.L ^ 2 / (2 * T) := by
  simpa using v_K_rate_modulus W hpos K hK le_rfl hR hR hT

/-- Explicit square-root rate modulus (valid unconditionally for all `0 ≤ R₁ ≤ R₂`):
    `v_K(R₂) ≤ v_K(R₁) + (R₂ - R₁) + L * √(2 * (R₂ - R₁))`. -/
theorem v_K_rate_sqrt_bound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K)
    {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) (hle : R₁ ≤ R₂) :
    v_K W K hK R₂ h2 ≤ v_K W K hK R₁ h1 + (R₂ - R₁) + W.L * Real.sqrt (2 * (R₂ - R₁)) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · set Δ := R₂ - R₁
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    have hs : 0 < Real.sqrt (2 * Δ) := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : (Real.sqrt (2 * Δ)) ^ 2 = 2 * Δ := Real.sq_sqrt (by linarith)
    by_cases hbig : 1 ≤ W.L / Real.sqrt (2 * Δ)
    · have hmod := v_K_rate_modulus W hpos K hK h1 h2 hle hbig
      have hLpos : 0 < W.L := by
        have h1' : 0 < W.L / Real.sqrt (2 * Δ) := lt_of_lt_of_le zero_lt_one hbig
        exact (div_pos_iff_of_pos_right hs).mp h1'
      have hEq : W.L / Real.sqrt (2 * Δ) * Δ + W.L ^ 2 / (2 * (W.L / Real.sqrt (2 * Δ))) =
          W.L * Real.sqrt (2 * Δ) := by
        have h1' : W.L / Real.sqrt (2 * Δ) * Δ = W.L * Real.sqrt (2 * Δ) / 2 := by
          field_simp [hs.ne']; nlinarith [hs_sq]
        have h2' : W.L ^ 2 / (2 * (W.L / Real.sqrt (2 * Δ))) = W.L * Real.sqrt (2 * Δ) / 2 := by
          field_simp [hs.ne', hLpos.ne']
        linarith
      linarith [hmod, hEq]
    · push Not at hbig
      have hmod := v_K_rate_modulus W hpos K hK h1 h2 hle le_rfl
      have hLlt : W.L < Real.sqrt (2 * Δ) := (div_lt_one hs).mp hbig
      have hLsq : W.L ^ 2 / 2 ≤ W.L * Real.sqrt (2 * Δ) := by
        have h1' : W.L ^ 2 ≤ W.L * Real.sqrt (2 * Δ) := by nlinarith [W.L_nonneg]
        linarith [mul_nonneg W.L_nonneg hs.le]
      linarith

/-- Explicit `R → 0` rate bound used in CZ §4:
    `v_K W K hK R hR ≤ v_K W K hK 0 le_rfl + R + W.L * √(2 * R)`. -/
theorem v_K_zero_sqrt_bound {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K) {R : ℝ} (hR : 0 ≤ R) :
    v_K W K hK R hR ≤ v_K W K hK 0 le_rfl + R + W.L * Real.sqrt (2 * R) := by
  simpa using v_K_rate_sqrt_bound W hpos K hK le_rfl hR hR

/-- Global two-sided modulus of `v_K` in `R ≥ 0`. -/
theorem v_K_abs_sub_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K)
    {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) :
    |v_K W K hK R₁ h1 - v_K W K hK R₂ h2| ≤ |R₁ - R₂| + W.L * Real.sqrt (2 * |R₁ - R₂|) := by
  rcases le_total R₁ R₂ with hle | hle
  · have hm := v_K_mono_R W hpos K hK h1 h2 hle
    have hu := v_K_rate_sqrt_bound W hpos K hK h1 h2 hle
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm),
      abs_sub_comm R₁ R₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · have hm := v_K_mono_R W hpos K hK h2 h1 hle
    have hu := v_K_rate_sqrt_bound W hpos K hK h2 h1 hle
    rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith

/-- Continuity of `R ↦ v_K W K hK (max R 0) _` on all of `ℝ` (hence on `[0, ∞)`). -/
theorem v_K_continuous {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K) :
    Continuous (fun R : ℝ => v_K W K hK (max R 0) (le_max_right R 0)) := by
  rw [Metric.continuous_iff]
  intro R₀ ε hε
  let δ : ℝ := min (ε / 2) ((ε / (2 * (W.L + 1))) ^ 2 / 2)
  have hL1 : 0 < W.L + 1 := by linarith [W.L_nonneg]
  have hδ : 0 < δ := by
    dsimp [δ]
    apply lt_min (by linarith)
    positivity
  refine ⟨δ, hδ, fun R hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hmax_lip : |max R 0 - max R₀ 0| ≤ |R - R₀| := by
    rcases le_total R 0 with hR | hR <;> rcases le_total R₀ 0 with h0 | h0
    · simp [max_eq_right hR, max_eq_right h0]
    · rw [max_eq_right hR, max_eq_left h0, zero_sub, abs_neg, abs_of_nonneg h0,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hR, max_eq_right h0, sub_zero, abs_of_nonneg hR,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hR, max_eq_left h0]
  have hmod := v_K_abs_sub_le W hpos K hK (le_max_right R 0) (le_max_right R₀ 0)
  have h1 : |max R 0 - max R₀ 0| < ε / 2 :=
    lt_of_le_of_lt hmax_lip (lt_of_lt_of_le hdist (min_le_left _ _))
  have h2_raw : 2 * |max R 0 - max R₀ 0| < (ε / (2 * (W.L + 1))) ^ 2 := by
    have hlt : |max R 0 - max R₀ 0| < (ε / (2 * (W.L + 1))) ^ 2 / 2 :=
      lt_of_le_of_lt hmax_lip (lt_of_lt_of_le hdist (min_le_right _ _))
    linarith
  have hsqrt : Real.sqrt (2 * |max R 0 - max R₀ 0|) < ε / (2 * (W.L + 1)) := by
    rw [Real.sqrt_lt' (by positivity)]
    exact h2_raw
  have hterm2 : W.L * Real.sqrt (2 * |max R 0 - max R₀ 0|) < ε / 2 := by
    have hmul : (W.L + 1) * Real.sqrt (2 * |max R 0 - max R₀ 0|) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsqrt hL1
      have hcancel : (W.L + 1) * (ε / (2 * (W.L + 1))) = ε / 2 := by field_simp [hL1.ne']
      linarith
    have hsnn : 0 ≤ Real.sqrt (2 * |max R 0 - max R₀ 0|) := Real.sqrt_nonneg _
    nlinarith
  linarith

/-- Continuity of `E_layer W K hK ·` on `[0, ∞)` (extended continuously via `max R 0`). -/
theorem E_layer_continuous {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (hK : 1 ≤ K) :
    Continuous (fun R : ℝ => E_layer W K hK (max R 0) (le_max_right R 0)) := by
  have hmax : Continuous (fun R : ℝ => max R (0 : ℝ)) := continuous_id.max continuous_const
  exact hmax.sub (v_K_continuous W hpos K hK)

/-! ### 4. Simplex Grid Rounding and Entropy Continuity Modulus (CX §1) -/

/-- Discrete simplex grid with denominator `A`: entries in `{0, 1/A, ..., A/A}`. -/
def SimplexGrid (α : Type*) [Fintype α] (A : ℕ) : Type _ :=
  { q : Simplex α // ∀ x : α, ∃ k : ℕ, q x = (k : ℝ) / (A : ℝ) }

lemma simplexGrid_nonempty {α : Type*} [Fintype α] [Nonempty α] {A : ℕ} (hA : 0 < A) :
    Nonempty (SimplexGrid α A) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  refine ⟨⟨Simplex.pure a₀, fun x => ?_⟩⟩
  by_cases hx : x = a₀
  · refine ⟨A, ?_⟩
    have hA' : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
    simp [Simplex.pure, hx, div_self hA']
  · exact ⟨0, by simp [Simplex.pure, hx]⟩

lemma simplexGrid_finite {α : Type*} [Fintype α] {A : ℕ} (hA : 0 < A) :
    Finite (SimplexGrid α A) := by
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  let f : SimplexGrid α A → (α → Fin (A + 1)) := fun q x =>
    ⟨Nat.floor ((A : ℝ) * q.1 x), by
      have h1 : (A : ℝ) * q.1 x ≤ (A : ℝ) := by
        have := q.1.le_one x; nlinarith
      have h2R : (Nat.floor ((A : ℝ) * q.1 x) : ℝ) ≤ (A : ℝ) :=
        (Nat.floor_le (mul_nonneg hApos.le (q.1.nonneg x))).trans h1
      have h2 : Nat.floor ((A : ℝ) * q.1 x) ≤ A := by exact_mod_cast h2R
      omega⟩
  refine Finite.of_injective f ?_
  intro q₁ q₂ heq
  apply Subtype.ext
  apply Simplex.ext
  intro x
  obtain ⟨k₁, hk₁⟩ := q₁.2 x
  obtain ⟨k₂, hk₂⟩ := q₂.2 x
  have hfx := congr_arg Fin.val (congr_fun heq x)
  dsimp [f] at hfx
  rw [hk₁, hk₂, mul_div_cancel₀ _ hApos.ne', mul_div_cancel₀ _ hApos.ne',
    Nat.floor_natCast, Nat.floor_natCast] at hfx
  rw [hk₁, hk₂, hfx]

/-- **Simplex grid rounding**: every `p : Simplex α` is approximated in `ℓ₁` by a grid point
    `q : SimplexGrid α A` within `min 2 (|α| / A)`. -/
theorem simplex_grid_round {α : Type*} [Fintype α] (p : Simplex α) {A : ℕ} (hA : 0 < A) :
    ∃ q : SimplexGrid α A, ∑ x : α, |p x - q.1 x| ≤ min 2 ((Fintype.card α : ℝ) / (A : ℝ)) := by
  classical
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  let k : α → ℕ := fun x => Nat.floor ((A : ℝ) * p x)
  have hk_le : ∀ x : α, (k x : ℝ) ≤ (A : ℝ) * p x :=
    fun x => Nat.floor_le (mul_nonneg hApos.le (p.nonneg x))
  have hk_lt : ∀ x : α, (A : ℝ) * p x < (k x : ℝ) + 1 :=
    fun x => Nat.lt_floor_add_one _
  have hsum_k_le : ∑ x : α, k x ≤ A := by
    have hR : ((∑ x : α, k x : ℕ) : ℝ) ≤ (A : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ x : α, (k x : ℝ)
          ≤ ∑ x : α, (A : ℝ) * p x := Finset.sum_le_sum (fun x _ => hk_le x)
        _ = (A : ℝ) := by rw [← Finset.mul_sum, p.sum_eq_one, mul_one]
    exact_mod_cast hR
  let rem : ℕ := A - ∑ x : α, k x
  have hrem_le : rem ≤ Fintype.card α := by
    have hR : (rem : ℝ) ≤ (Fintype.card α : ℝ) := by
      have hcast : (rem : ℝ) = (A : ℝ) - ∑ x : α, (k x : ℝ) := by
        dsimp [rem]; rw [Nat.cast_sub hsum_k_le, Nat.cast_sum]
      rw [hcast]
      have hsum_lt : ∑ x : α, (A : ℝ) * p x ≤ ∑ x : α, ((k x : ℝ) + 1) :=
        Finset.sum_le_sum (fun x _ => (hk_lt x).le)
      rw [← Finset.mul_sum, p.sum_eq_one, mul_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_lt
      linarith
    exact_mod_cast hR
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α))
    (by simpa using hrem_le)
  let m : α → ℕ := fun x => if x ∈ S then k x + 1 else k x
  have hsum_m : ∑ x : α, m x = A := by
    have h1 : ∑ x : α, m x = (∑ x : α, k x) + S.card := by
      dsimp [m]
      have hite : ∀ x : α, (if x ∈ S then k x + 1 else k x) = k x + (if x ∈ S then 1 else 0) :=
        fun x => by split_ifs <;> omega
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      simp
    rw [h1, hScard]; dsimp [rem]; omega
  let qSimp : Simplex α :=
    { val := fun x => (m x : ℝ) / (A : ℝ)
      nonneg := fun x => div_nonneg (Nat.cast_nonneg _) hApos.le
      sum_eq_one := by
        rw [← Finset.sum_div]
        have hcast : (∑ x : α, (m x : ℝ)) = (A : ℝ) := by exact_mod_cast hsum_m
        rw [hcast, div_self hApos.ne'] }
  refine ⟨⟨qSimp, fun x => ⟨m x, rfl⟩⟩, le_min ?_ ?_⟩
  · calc ∑ x : α, |p x - qSimp x|
        ≤ ∑ x : α, (p x + qSimp x) := by
          apply Finset.sum_le_sum; intro x _
          rw [abs_le]; constructor <;> linarith [p.nonneg x, qSimp.nonneg x]
      _ = 2 := by rw [Finset.sum_add_distrib, p.sum_eq_one, qSimp.sum_eq_one]; norm_num
  · calc ∑ x : α, |p x - qSimp x|
        ≤ ∑ _x : α, (1 : ℝ) / (A : ℝ) := by
          apply Finset.sum_le_sum; intro x _
          dsimp [qSimp, m]
          rw [abs_le]
          split_ifs with hx
          · push_cast
            have h1 := hk_le x
            have h2 := hk_lt x
            constructor
            · have hEq : -(1 / (A : ℝ)) + ((k x : ℝ) + 1) / (A : ℝ) = (k x : ℝ) / (A : ℝ) := by
                field_simp [hApos.ne']; ring
              have hdiv : (k x : ℝ) / (A : ℝ) ≤ p x := (div_le_iff₀' hApos).mpr h1
              linarith
            · have hdiv : p x ≤ ((k x : ℝ) + 1) / (A : ℝ) := (le_div_iff₀' hApos).mpr h2.le
              linarith [div_nonneg zero_le_one hApos.le]
          · have h1 := hk_le x
            have h2 := hk_lt x
            constructor
            · have hdiv : (k x : ℝ) / (A : ℝ) ≤ p x := (div_le_iff₀' hApos).mpr h1
              linarith [div_nonneg zero_le_one hApos.le]
            · have hdiv : p x ≤ ((k x : ℝ) + 1) / (A : ℝ) := (le_div_iff₀' hApos).mpr h2.le
              have : ((k x : ℝ) + 1) / (A : ℝ) - (k x : ℝ) / (A : ℝ) = 1 / (A : ℝ) := by
                field_simp [hApos.ne']; ring
              linarith
      _ = (Fintype.card α : ℝ) / (A : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- Entropy `ℓ₁` continuity modulus `v * ln(e * |Y| / v)` (defined as `0` for `v ≤ 0`). -/
noncomputable def entMod (Y : Type*) [Fintype Y] (v : ℝ) : ℝ :=
  if v ≤ 0 then 0 else v * Real.log (Real.exp 1 * (Fintype.card Y : ℝ) / v)

lemma entMod_nonneg (Y : Type*) [Fintype Y] [Nonempty Y] {v : ℝ} (hv : v ≤ 1) :
    0 ≤ entMod Y v := by
  unfold entMod
  split_ifs with h0
  · exact le_rfl
  · push Not at h0
    have hY : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have hge1 : 1 ≤ Real.exp 1 * (Fintype.card Y : ℝ) / v := by
      rw [one_le_div h0]
      have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    exact mul_nonneg h0.le (Real.log_nonneg hge1)

lemma entMod_mono (Y : Type*) [Fintype Y] [Nonempty Y] {v₁ v₂ : ℝ}
    (h1 : 0 ≤ v₁) (hle : v₁ ≤ v₂) (h2 : v₂ ≤ 1) :
    entMod Y v₁ ≤ entMod Y v₂ := by
  rcases eq_or_lt_of_le h1 with rfl | hv1p
  · simp only [entMod, le_rfl, ↓reduceIte]
    exact entMod_nonneg Y h2
  · have hv2p : 0 < v₂ := lt_of_lt_of_le hv1p hle
    have h1' : ¬ (v₁ ≤ 0) := not_le_of_gt hv1p
    have h2' : ¬ (v₂ ≤ 0) := not_le_of_gt hv2p
    simp only [entMod, h1', h2', ↓reduceIte]
    let g : ℝ → ℝ := fun t => t * Real.log (Real.exp 1 * (Fintype.card Y : ℝ) / t)
    have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hYge1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have hg_deriv : ∀ t > 0, HasDerivAt g (Real.log (Fintype.card Y : ℝ) - Real.log t) t := by
      intro t ht
      have hEq : g =ᶠ[𝓝 t] fun s => s * (1 + Real.log (Fintype.card Y : ℝ) - Real.log s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        dsimp [g]
        rw [Real.log_div (mul_pos (Real.exp_pos 1) hYpos).ne' hs.ne',
          Real.log_mul (Real.exp_pos 1).ne' hYpos.ne', Real.log_exp]
      have hd : HasDerivAt (fun s => s * (1 + Real.log (Fintype.card Y : ℝ) - Real.log s))
          (1 * (1 + Real.log (Fintype.card Y : ℝ) - Real.log t) + t * (0 - t⁻¹)) t := by
        have hinner : HasDerivAt (fun s => 1 + Real.log (Fintype.card Y : ℝ) - Real.log s)
            (0 - t⁻¹) t := (hasDerivAt_const t _).fun_sub (Real.hasDerivAt_log ht.ne')
        exact (hasDerivAt_id t).mul hinner
      have hd' : HasDerivAt g (1 * (1 + Real.log (Fintype.card Y : ℝ) - Real.log t) + t * (0 - t⁻¹)) t :=
        hd.congr_of_eventuallyEq hEq
      convert hd' using 1
      field_simp [ht.ne']
      ring
    have hg_mono : MonotoneOn g (Set.Icc v₁ v₂) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc v₁ v₂)
      · intro t ht
        exact (hg_deriv t (lt_of_lt_of_le hv1p ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hg_deriv t (lt_of_lt_of_le hv1p (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts := interior_subset ht
        have htp : 0 < t := lt_of_lt_of_le hv1p hts.1
        rw [(hg_deriv t htp).deriv]
        have ht_le_Y : t ≤ (Fintype.card Y : ℝ) := (hts.2.trans h2).trans hYge1
        linarith [Real.log_le_log htp ht_le_Y]
    exact hg_mono (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle

private lemma scalar_entropy_diff_le {s t : ℝ} (hs0 : 0 ≤ s) (ht1 : t ≤ 1) (hlt : s < t) :
    |(-s * Real.log s) - (-t * Real.log t)| ≤ (t - s) * Real.log (Real.exp 1 / (t - s)) := by
  set d := t - s
  have hd : 0 < d := sub_pos.mpr hlt
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  have hlog_ed : 1 ≤ Real.log (Real.exp 1 / d) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hd.ne', Real.log_exp]
    have : Real.log d ≤ 0 := Real.log_nonpos hd.le hd1
    linarith
  -- Function `φ(x) = -x * log x`, `φ(x + d) - φ(x)` is antitone in `x ∈ [0, 1 - d]`.
  let φ : ℝ → ℝ := fun x => -x * Real.log x
  let ψ : ℝ → ℝ := fun x => φ (x + d) - φ x
  have hψ_anti : AntitoneOn ψ (Set.Icc 0 (1 - d)) := by
    have hcont : ContinuousOn ψ (Set.Icc 0 (1 - d)) := by
      have hcφ : Continuous φ := by
        have : φ = fun x => -(x * Real.log x) := by funext x; dsimp [φ]; ring
        rw [this]; exact Real.continuous_mul_log.neg
      exact (hcφ.comp (continuous_id.add continuous_const)).sub hcφ |>.continuousOn
    have hφ_deriv : ∀ u > 0, HasDerivAt φ (-Real.log u - 1) u := by
      intro u hu
      have h := ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).neg
      convert h using 1
      · funext w; dsimp [φ, id]; ring
      · dsimp [id]; field_simp [hu.ne']; ring
    have hψ_deriv : ∀ x ∈ Set.Ioo 0 (1 - d),
        HasDerivAt ψ (Real.log x - Real.log (x + d)) x := by
      intro x hx
      have hxp : 0 < x := hx.1
      have hxdp : 0 < x + d := by linarith
      have hd1' : HasDerivAt φ (-Real.log x - 1) x := hφ_deriv x hxp
      have hshift : HasDerivAt (fun u : ℝ => u + d) 1 x := by
        simpa using (hasDerivAt_id x).add_const d
      have hd2' : HasDerivAt (fun u => φ (u + d)) (-Real.log (x + d) - 1) x := by
        have hcomp := (hφ_deriv (x + d) hxdp).comp x hshift
        convert hcomp using 1
        · funext u; rfl
        · ring
      have hsub := hd2'.fun_sub hd1'
      convert hsub using 1
      ring
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 - d)) hcont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hψ_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hψ_deriv x hx).deriv]
      have hlog := Real.log_le_log hx.1 (by linarith : x ≤ x + d)
      linarith
  have hs_mem : s ∈ Set.Icc (0 : ℝ) (1 - d) := ⟨hs0, by dsimp [d]; linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 - d) := ⟨le_rfl, by linarith⟩
  have h1_mem : (1 - d) ∈ Set.Icc (0 : ℝ) (1 - d) := ⟨by linarith, le_rfl⟩
  have hψ_hi : ψ s ≤ ψ 0 := hψ_anti h0_mem hs_mem hs0
  have hψ_lo : ψ (1 - d) ≤ ψ s := hψ_anti hs_mem h1_mem (by dsimp [d]; linarith)
  have hψ_s : ψ s = (-t * Real.log t) - (-s * Real.log s) := by
    dsimp [ψ, φ, d]; ring_nf
  have hψ_0 : ψ 0 = -d * Real.log d := by dsimp [ψ, φ]; simp
  have hψ_end : ψ (1 - d) = (1 - d) * Real.log (1 - d) := by
    dsimp [ψ, φ]; simp [sub_add_cancel]; ring
  have hupper : (-t * Real.log t) - (-s * Real.log s) ≤ d * Real.log (Real.exp 1 / d) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hd.ne', Real.log_exp]
    linarith
  have hlower : -((1 - d) * Real.log (1 - d)) ≤ d := by
    rcases eq_or_lt_of_le hd1 with hd_eq | hd_lt
    · rw [hd_eq]; simp
    · have h1d : 0 < 1 - d := sub_pos.mpr hd_lt
      have hlog : Real.log (1 / (1 - d)) ≤ 1 / (1 - d) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos h1d)
      rw [one_div, Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog h1d.le
      have hsimp : (1 - d) * ((1 - d)⁻¹ - 1) = d := by field_simp [h1d.ne']; ring
      linarith
  rw [abs_le]
  constructor
  · linarith
  · have hd_le : d ≤ d * Real.log (Real.exp 1 / d) := by nlinarith
    linarith

/-- **Entropy `ℓ₁` continuity modulus (CX §1)**:
    if `∑ y, |Q₁ y - Q₂ y| ≤ v ≤ 1`, then `|entropy Q₁ - entropy Q₂| ≤ entMod Y v`. -/
theorem abs_entropy_sub_le {Y : Type*} [Fintype Y] [Nonempty Y]
    (Q₁ Q₂ : Simplex Y) {v : ℝ} (hv_ge : ∑ y : Y, |Q₁ y - Q₂ y| ≤ v) (hv1 : v ≤ 1) :
    |entropy Q₁ - entropy Q₂| ≤ entMod Y v := by
  set v0 := ∑ y : Y, |Q₁ y - Q₂ y|
  have hv0_nn : 0 ≤ v0 := Finset.sum_nonneg (fun y _ => abs_nonneg _)
  have hmono := entMod_mono Y hv0_nn hv_ge hv1
  refine le_trans ?_ hmono
  rcases eq_or_lt_of_le hv0_nn with hv0_zero | hv0_pos
  · have hEq : Q₁ = Q₂ := by
      apply Simplex.ext; intro y
      have h0 : |Q₁ y - Q₂ y| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => abs_nonneg _)).mp hv0_zero.symm y (Finset.mem_univ y)
      linarith [abs_eq_zero.mp h0]
    subst hEq
    simp [entMod, hv0_zero.symm]
  · have hnot0 : ¬ (v0 ≤ 0) := not_le_of_gt hv0_pos
    simp only [entMod, hnot0, ↓reduceIte]
    have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hdiff_eq : entropy Q₁ - entropy Q₂ =
        ∑ y : Y, ((-Q₁ y * Real.log (Q₁ y)) - (-Q₂ y * Real.log (Q₂ y))) := by
      unfold entropy
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _; ring
    rw [hdiff_eq]
    have hterm : ∀ y : Y,
        |(-Q₁ y * Real.log (Q₁ y)) - (-Q₂ y * Real.log (Q₂ y))| ≤
          |Q₁ y - Q₂ y| * Real.log (Real.exp 1 * (Fintype.card Y : ℝ) / v0) +
            v0 / (Fintype.card Y : ℝ) - |Q₁ y - Q₂ y| := by
      intro y
      set d := |Q₁ y - Q₂ y|
      rcases eq_or_lt_of_le (abs_nonneg (Q₁ y - Q₂ y)) with hd0 | hdp
      · have hd_zero : d = 0 := hd0.symm
        have heq : Q₁ y = Q₂ y := sub_eq_zero.mp (abs_eq_zero.mp hd0.symm)
        rw [heq, sub_self, abs_zero, hd_zero, zero_mul, zero_add, sub_zero]
        positivity
      · have hdp' : 0 < d := hdp
        have hsc : |(-Q₁ y * Real.log (Q₁ y)) - (-Q₂ y * Real.log (Q₂ y))| ≤
            d * Real.log (Real.exp 1 / d) := by
          rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hdp)) with hlt | hgt
          · have h := scalar_entropy_diff_le (Q₁.nonneg y) (Q₂.le_one y) hlt
            have hd_eq : d = Q₂ y - Q₁ y := by
              dsimp [d]; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
            rwa [← hd_eq] at h
          · have h := scalar_entropy_diff_le (Q₂.nonneg y) (Q₁.le_one y) hgt
            have hd_eq : d = Q₁ y - Q₂ y := by
              dsimp [d]; rw [abs_of_pos (sub_pos.mpr hgt)]
            rw [abs_sub_comm] at h
            rwa [← hd_eq] at h
        have hlog : Real.log ((v0 / (Fintype.card Y : ℝ)) / d) ≤
            (v0 / (Fintype.card Y : ℝ)) / d - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (div_pos hv0_pos hYpos) hdp')
        have hlog_diff : Real.log (Real.exp 1 / d) -
            Real.log (Real.exp 1 * (Fintype.card Y : ℝ) / v0) =
            Real.log ((v0 / (Fintype.card Y : ℝ)) / d) := by
          rw [← Real.log_div (div_pos (Real.exp_pos 1) hdp').ne'
            (div_pos (mul_pos (Real.exp_pos 1) hYpos) hv0_pos).ne']
          congr 1
          field_simp [hdp'.ne', hYpos.ne', hv0_pos.ne', (Real.exp_pos 1).ne']
        have hmul := mul_le_mul_of_nonneg_left (hlog_diff.symm ▸ hlog) hdp'.le
        have hsimp : d * ((v0 / (Fintype.card Y : ℝ)) / d - 1) =
            v0 / (Fintype.card Y : ℝ) - d := by field_simp [hdp'.ne', hYpos.ne']
        linarith
    calc |∑ y : Y, ((-Q₁ y * Real.log (Q₁ y)) - (-Q₂ y * Real.log (Q₂ y)))|
        ≤ ∑ y : Y, |(-Q₁ y * Real.log (Q₁ y)) - (-Q₂ y * Real.log (Q₂ y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Y, (|Q₁ y - Q₂ y| * Real.log (Real.exp 1 * (Fintype.card Y : ℝ) / v0) +
            v0 / (Fintype.card Y : ℝ) - |Q₁ y - Q₂ y|) :=
          Finset.sum_le_sum (fun y _ => hterm y)
      _ = v0 * Real.log (Real.exp 1 * (Fintype.card Y : ℝ) / v0) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hYpos.ne']
          dsimp [v0]; ring

/-! ### 5. Finite-Grid Game and Explicit Error Bound (CX §1 Eq. (1)) -/

/-- Discretization parameters for the finite-grid Record Game (CX §1). -/
structure GridConfig (Y : Type*) [Fintype Y] where
  A : ℕ
  B : ℕ
  a : ℝ
  c : ℝ
  hA : 0 < A
  hB : Fintype.card Y ≤ B
  ha : 0 < a
  hc : 0 < c

namespace GridConfig

variable {Y : Type*} [Fintype Y]

lemma hB_pos [Nonempty Y] (cfg : GridConfig Y) : 0 < cfg.B :=
  lt_of_lt_of_le Fintype.card_pos cfg.hB

/-- Input-simplex rounding error `u = min(2, |X| / A)`. -/
noncomputable def u (X : Type*) [Fintype X] (cfg : GridConfig Y) : ℝ :=
  min 2 ((Fintype.card X : ℝ) / (cfg.A : ℝ))

/-- Output-simplex rounding error `v = min(2, |Y| / B)`. -/
noncomputable def v (cfg : GridConfig Y) : ℝ :=
  min 2 ((Fintype.card Y : ℝ) / (cfg.B : ℝ))

lemma v_le_one [Nonempty Y] (cfg : GridConfig Y) : cfg.v ≤ 1 := by
  unfold v
  refine (min_le_right _ _).trans ?_
  rw [div_le_one (Nat.cast_pos.mpr cfg.hB_pos)]
  exact_mod_cast cfg.hB

end GridConfig

/-- Round a real number down to an integer multiple of `c > 0`. -/
noncomputable def roundDown (c x : ℝ) : ℝ :=
  (Int.floor (x / c) : ℝ) * c

lemma roundDown_le {c : ℝ} (hc : 0 < c) (x : ℝ) : roundDown c x ≤ x := by
  unfold roundDown
  have h := Int.floor_le (x / c)
  have hmul := mul_le_mul_of_nonneg_right h hc.le
  rwa [div_mul_cancel₀ _ hc.ne'] at hmul

lemma sub_roundDown_le {c : ℝ} (hc : 0 < c) (x : ℝ) : x - roundDown c x ≤ c := by
  unfold roundDown
  have h := Int.lt_floor_add_one (x / c)
  have hmul := mul_lt_mul_of_pos_right h hc
  rw [div_mul_cancel₀ _ hc.ne', add_mul, one_mul] at hmul
  linarith

/-- Grid-rounded initial rate `⌈R / (h * a)⌉ * (h * a)` (equals `R` if `h ≤ 0`). -/
noncomputable def gridInitRate (h a R : ℝ) : ℝ :=
  if 0 < h then (Nat.ceil (R / (h * a)) : ℝ) * (h * a) else R

lemma gridInitRate_ge {h a R : ℝ} (ha : 0 < a) : R ≤ gridInitRate h a R := by
  unfold gridInitRate
  split_ifs with hh
  · have hha : 0 < h * a := mul_pos hh ha
    have h := Nat.le_ceil (R / (h * a))
    have hmul := mul_le_mul_of_nonneg_right h hha.le
    rwa [div_mul_cancel₀ _ hha.ne'] at hmul
  · exact le_rfl

lemma gridInitRate_le {h a R : ℝ} (hh : 0 ≤ h) (ha : 0 < a) (hR : 0 ≤ R) :
    gridInitRate h a R ≤ R + h * a := by
  unfold gridInitRate
  split_ifs with hhp
  · have hha : 0 < h * a := mul_pos hhp ha
    have h := Nat.ceil_lt_add_one (div_nonneg hR hha.le)
    have hmul := mul_lt_mul_of_pos_right h hha
    rw [add_mul, one_mul, div_mul_cancel₀ _ hha.ne'] at hmul
    exact hmul.le
  · have hh0 : h = 0 := le_antisymm (not_lt.mp hhp) hh
    simp [hh0]

/-- Finite-grid Min assignment: clouds use `SimplexGrid X A`, atoms use `X`. -/
structure GridMinAssign (X : Type*) [Fintype X] (A : ℕ) {K : ℕ} (st : GameState K) where
  cloudDist : Fin st.recs.length → SimplexGrid X A
  atomInput : Fin st.recs.length → X

namespace GridMinAssign

def toMinAssign {X : Type*} [Fintype X] {A K : ℕ} {st : GameState K}
    (g : GridMinAssign X A st) : MinAssign X st where
  cloudDist i := (g.cloudDist i).1
  atomInput := g.atomInput

def castLen {X : Type*} [Fintype X] {A K₁ K₂ : ℕ} {s₁ : GameState K₁} {s₂ : GameState K₂}
    (hlen : s₁.recs.length = s₂.recs.length) (g : GridMinAssign X A s₁) :
    GridMinAssign X A s₂ where
  cloudDist i := g.cloudDist (i.cast hlen.symm)
  atomInput i := g.atomInput (i.cast hlen.symm)

lemma nonempty {X : Type*} [Fintype X] [Nonempty X] {A K : ℕ} (hA : 0 < A)
    (st : GameState K) : Nonempty (GridMinAssign X A st) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨q₀⟩ := simplexGrid_nonempty (α := X) hA
  exact ⟨⟨fun _ => q₀, fun _ => x₀⟩⟩

lemma finite {X : Type*} [Fintype X] {A K : ℕ} (hA : 0 < A) (st : GameState K) :
    Finite (GridMinAssign X A st) := by
  have : Finite (SimplexGrid X A) := simplexGrid_finite hA
  refine Finite.of_injective (fun g : GridMinAssign X A st => (g.cloudDist, g.atomInput)) ?_
  intro g₁ g₂ heq
  cases g₁; cases g₂
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  rfl

end GridMinAssign

/-- Finite-grid Max update move: `Q ∈ SimplexGrid Y B`, spend is an integer multiple of `a`,
    and per-unit score increments are rounded down to multiples of `c`. -/
structure GridUpdateMove {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (K : ℕ) (cfg : GridConfig Y) (h : ℝ) (st : GameState K)
    (assign : GridMinAssign X cfg.A st) where
  Q : SimplexGrid Y cfg.B
  next : GameState K
  parent : Fin next.recs.length → Fin st.recs.length
  spendIdx : Fin next.recs.length → ℕ
  valid : ∀ j : Fin next.recs.length,
    let b : ℝ := (spendIdx j : ℝ) * cfg.a
    match next.recs[j], st.recs[parent j] with
    | .cloud x' s', .cloud x s =>
        b ≤ W.L ∧ h * b ≤ s ∧
        x' = x + h * roundDown cfg.c (F_gain W (assign.cloudDist (parent j)).1 Q.1 b) ∧
        s' = s - h * b
    | .atom x', .atom x =>
        x' = x + h * roundDown cfg.c
          (∑ y : Y, Q.1 y * Real.log (W.prob (assign.atomInput (parent j)) y))
    | _, _ => False
  atom_inj : ∀ j₁ j₂ : Fin next.recs.length,
    (st.recs[parent j₁]).isCloud = false → parent j₁ = parent j₂ → j₁ = j₂

namespace GridUpdateMove

noncomputable def stayZero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {K : ℕ} (cfg : GridConfig Y) (h : ℝ) (st : GameState K)
    (assign : GridMinAssign X cfg.A st) (Q : SimplexGrid Y cfg.B) :
    GridUpdateMove W K cfg h st assign :=
  let nextRecs : List Record :=
    List.ofFn (fun i : Fin st.recs.length =>
      match st.recs[i] with
      | .cloud x s =>
          Record.cloud (x + h * roundDown cfg.c (F_gain W (assign.cloudDist i).1 Q.1 0)) s
      | .atom x =>
          Record.atom (x + h * roundDown cfg.c
            (∑ y : Y, Q.1 y * Real.log (W.prob (assign.atomInput i) y))))
  let nextSt : GameState K :=
    { recs := nextRecs
      len_pos := by simpa [nextRecs] using st.len_pos
      len_le := by simpa [nextRecs] using st.len_le
      has_cloud := by
        obtain ⟨i, hi⟩ := st.exists_cloud_idx
        cases hget : st.recs[i] with
        | cloud x s =>
          refine ⟨Record.cloud (x + h * roundDown cfg.c (F_gain W (assign.cloudDist i).1 Q.1 0)) s,
            ?_, rfl⟩
          rw [List.mem_ofFn]; exact ⟨i, by simp [hget]⟩
        | atom _ => simp [hget, Record.isCloud] at hi
      rate_nonneg := by
        intro x' s' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨i, hi⟩ := hmem
        cases hget : st.recs[i] with
        | cloud x s =>
          simp only [hget, Record.cloud.injEq] at hi
          rcases hi with ⟨_, rfl⟩
          exact st.rate_nonneg_of_get i hget
        | atom _ => simp [hget] at hi }
  { Q := Q
    next := nextSt
    parent := fun j => ⟨j.1, by have := j.2; simp [nextSt, nextRecs] at this; exact this⟩
    spendIdx := fun _ => 0
    valid := fun j => by
      let i : Fin st.recs.length := ⟨j.1, by have := j.2; simp [nextSt, nextRecs] at this; exact this⟩
      have hget : nextSt.recs[j] =
          match st.recs[i] with
          | .cloud x s =>
              Record.cloud (x + h * roundDown cfg.c (F_gain W (assign.cloudDist i).1 Q.1 0)) s
          | .atom x =>
              Record.atom (x + h * roundDown cfg.c
                (∑ y : Y, Q.1 y * Real.log (W.prob (assign.atomInput i) y))) := by
        simp [nextSt, nextRecs, i]
      dsimp only
      rw [Nat.cast_zero, zero_mul]
      change match nextSt.recs[j], st.recs[i] with
        | .cloud x' s', .cloud x s =>
            (0 : ℝ) ≤ W.L ∧ h * 0 ≤ s ∧
            x' = x + h * roundDown cfg.c (F_gain W (assign.cloudDist i).1 Q.1 0) ∧ s' = s - h * 0
        | .atom x', .atom x =>
            x' = x + h * roundDown cfg.c
              (∑ y : Y, Q.1 y * Real.log (W.prob (assign.atomInput i) y))
        | _, _ => False
      rw [hget]
      cases h0 : st.recs[i] with
      | cloud x s => exact ⟨W.L_nonneg, by simpa using st.rate_nonneg_of_get i h0, rfl, by ring⟩
      | atom x => rfl
    atom_inj := fun _ _ _ heq => fin_ext_val heq }

noncomputable instance {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {K : ℕ} {cfg : GridConfig Y} {h : ℝ} {st : GameState K}
    {assign : GridMinAssign X cfg.A st} :
    Nonempty (GridUpdateMove W K cfg h st assign) := by
  obtain ⟨Q₀⟩ := simplexGrid_nonempty (α := Y) cfg.hB_pos
  exact ⟨stayZero W cfg h st assign Q₀⟩

lemma minScore_ge {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} {cfg : GridConfig Y}
    {h : ℝ} (hh : 0 ≤ h) {st : GameState K} {assign : GridMinAssign X cfg.A st}
    (u : GridUpdateMove W K cfg h st assign) :
    st.minScore - h * (W.L + cfg.c) ≤ u.next.minScore := by
  rw [GameState.le_minScore_iff]
  intro j
  have hv := u.valid j
  have hms := st.minScore_le_score (u.parent j)
  cases h1 : u.next.recs[j] with
  | cloud x' s' =>
    cases h0 : st.recs[u.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv
      have hb0 : 0 ≤ (u.spendIdx j : ℝ) * cfg.a := mul_nonneg (Nat.cast_nonneg _) cfg.ha.le
      have hF := (F_gain_bounds W hpos (assign.cloudDist (u.parent j)).1 u.Q.1 hb0).1
      have hrd := sub_roundDown_le cfg.hc (F_gain W (assign.cloudDist (u.parent j)).1 u.Q.1 ((u.spendIdx j : ℝ) * cfg.a))
      rw [h0] at hms; dsimp [Record.score] at hms ⊢
      nlinarith [hv.2.2.1]
    | atom _ => simp [h1, h0] at hv
  | atom x' =>
    cases h0 : st.recs[u.parent j] with
    | cloud _ _ => simp [h1, h0] at hv
    | atom x =>
      simp only [h1, h0] at hv
      have hlog : -W.L ≤ ∑ y : Y, u.Q.1 y * Real.log (W.prob (assign.atomInput (u.parent j)) y) := by
        calc -W.L = ∑ y : Y, u.Q.1 y * (-W.L) := by rw [← Finset.sum_mul, u.Q.1.sum_eq_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum (fun y _ =>
              mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos _ y)) (u.Q.1.nonneg y))
      have hrd := sub_roundDown_le cfg.hc
        (∑ y : Y, u.Q.1 y * Real.log (W.prob (assign.atomInput (u.parent j)) y))
      rw [h0] at hms; dsimp [Record.score] at hms ⊢
      nlinarith

lemma stateUpper_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} {cfg : GridConfig Y}
    {h : ℝ} (hh : 0 ≤ h) {st : GameState K} {assign : GridMinAssign X cfg.A st}
    (u : GridUpdateMove W K cfg h st assign) :
    u.next.stateUpper ≤ st.stateUpper := by
  rw [GameState.stateUpper_le_iff]
  intro j
  have hv := u.valid j
  have hu := st.upperVal_le_stateUpper (u.parent j)
  cases h1 : u.next.recs[j] with
  | cloud x' s' =>
    cases h0 : st.recs[u.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv
      have hb0 : 0 ≤ (u.spendIdx j : ℝ) * cfg.a := mul_nonneg (Nat.cast_nonneg _) cfg.ha.le
      have hF := (F_gain_bounds W hpos (assign.cloudDist (u.parent j)).1 u.Q.1 hb0).2
      have hrd := roundDown_le cfg.hc (F_gain W (assign.cloudDist (u.parent j)).1 u.Q.1 ((u.spendIdx j : ℝ) * cfg.a))
      rw [h0] at hu; dsimp [Record.upperVal] at hu ⊢
      nlinarith [hv.2.2.1, hv.2.2.2]
    | atom _ => simp [h1, h0] at hv
  | atom x' =>
    cases h0 : st.recs[u.parent j] with
    | cloud _ _ => simp [h1, h0] at hv
    | atom x =>
      simp only [h1, h0] at hv
      have hlog : ∑ y : Y, u.Q.1 y * Real.log (W.prob (assign.atomInput (u.parent j)) y) ≤ 0 :=
        Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (u.Q.1.nonneg y) (W.log_prob_le_zero _ y))
      have hrd := roundDown_le cfg.hc
        (∑ y : Y, u.Q.1 y * Real.log (W.prob (assign.atomInput (u.parent j)) y))
      rw [h0] at hu; dsimp [Record.upperVal] at hu ⊢
      nlinarith

end GridUpdateMove

/-- Single-step finite-grid minimax operator. -/
noncomputable def gridStepVal {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (K : ℕ) (cfg : GridConfig Y) (h : ℝ)
    (V : GameState K → ℝ) (st : GameState K) : ℝ :=
  ⨆ (reorg : ReorgMove K st),
    ⨅ (assign : GridMinAssign X cfg.A reorg.next),
      ⨆ (upd : GridUpdateMove W K cfg h reorg.next assign),
        h * entropy upd.Q.1 + V upd.next

/-- Multi-step finite-grid Record Game value. -/
noncomputable def gridGameVal {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (K : ℕ) (cfg : GridConfig Y) : List ℝ → GameState K → ℝ
  | [], st => terminalVal st
  | h :: hs, st => gridStepVal W K cfg h (gridGameVal W K cfg hs) st

/-- Uniform `D`-step finite-grid game value `V̂_{K, D}(W, R)` (CX §1). -/
noncomputable def V_KD_grid {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (K D : ℕ) (hK : 1 ≤ K) (cfg : GridConfig Y) (R : ℝ) (hR : 0 ≤ R) : ℝ :=
  let h : ℝ := 1 / (D : ℝ)
  let Rhat : ℝ := gridInitRate h cfg.a R
  gridGameVal W K cfg (List.replicate D h)
    (initState K hK Rhat (hR.trans (gridInitRate_ge cfg.ha)))

private lemma gridGameVal_bounds {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (cfg : GridConfig Y) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) → ∀ (st : GameState K),
      st.minScore - hs.sum * (W.L + cfg.c) ≤ gridGameVal W K cfg hs st ∧
      gridGameVal W K cfg hs st ≤ st.stateUpper + hs.sum * Real.log (Fintype.card Y : ℝ)
  | [], _, st => by
    simp only [gridGameVal, List.sum_nil, zero_mul, sub_zero, add_zero]
    exact ⟨minScore_le_terminalVal st, terminalVal_le_stateUpper st⟩
  | h :: hs, hnn, st => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have ih := gridGameVal_bounds W hpos K cfg hs hhs
    have hreach : ∀ (reorg : ReorgMove K st) (assign : GridMinAssign X cfg.A reorg.next)
        (upd : GridUpdateMove W K cfg h reorg.next assign),
        st.minScore - (h + hs.sum) * (W.L + cfg.c) ≤ h * entropy upd.Q.1 + gridGameVal W K cfg hs upd.next ∧
        h * entropy upd.Q.1 + gridGameVal W K cfg hs upd.next ≤
          st.stateUpper + (h + hs.sum) * Real.log (Fintype.card Y : ℝ) := by
      intro reorg assign upd
      have hmin : st.minScore - h * (W.L + cfg.c) ≤ upd.next.minScore :=
        le_trans (sub_le_sub_right reorg.minScore_le _) (upd.minScore_ge hpos hh)
      have hmax : upd.next.stateUpper ≤ st.stateUpper :=
        (upd.stateUpper_le hpos hh).trans reorg.stateUpper_le
      have hvb := ih upd.next
      have he0 := entropy_nonneg upd.Q.1
      have he1 := entropy_le_log_card upd.Q.1
      constructor <;> nlinarith
    have hbdd_u : ∀ (reorg : ReorgMove K st) (assign : GridMinAssign X cfg.A reorg.next),
        BddAbove (Set.range (fun upd : GridUpdateMove W K cfg h reorg.next assign =>
          h * entropy upd.Q.1 + gridGameVal W K cfg hs upd.next)) := fun reorg assign =>
      ⟨st.stateUpper + (h + hs.sum) * Real.log (Fintype.card Y : ℝ),
        by rintro _ ⟨u, rfl⟩; exact (hreach reorg assign u).2⟩
    have hbdd_a : ∀ (reorg : ReorgMove K st),
        BddBelow (Set.range (fun assign : GridMinAssign X cfg.A reorg.next =>
          ⨆ upd : GridUpdateMove W K cfg h reorg.next assign,
            h * entropy upd.Q.1 + gridGameVal W K cfg hs upd.next)) := by
      intro reorg
      refine ⟨st.minScore - (h + hs.sum) * (W.L + cfg.c), ?_⟩
      rintro _ ⟨assign, rfl⟩
      obtain ⟨u0⟩ := (inferInstance : Nonempty (GridUpdateMove W K cfg h reorg.next assign))
      exact (hreach reorg assign u0).1.trans (le_ciSup (hbdd_u reorg assign) u0)
    have hbdd_r : BddAbove (Set.range (fun reorg : ReorgMove K st =>
        ⨅ assign : GridMinAssign X cfg.A reorg.next,
          ⨆ upd : GridUpdateMove W K cfg h reorg.next assign,
            h * entropy upd.Q.1 + gridGameVal W K cfg hs upd.next)) := by
      refine ⟨st.stateUpper + (h + hs.sum) * Real.log (Fintype.card Y : ℝ), ?_⟩
      rintro _ ⟨reorg, rfl⟩
      obtain ⟨a0⟩ := GridMinAssign.nonempty (X := X) cfg.hA reorg.next
      exact (ciInf_le (hbdd_a reorg) a0).trans (ciSup_le (fun u => (hreach reorg a0 u).2))
    unfold gridGameVal gridStepVal
    simp only [List.sum_cons]
    have : ∀ reorg : ReorgMove K st, Nonempty (GridMinAssign X cfg.A reorg.next) :=
      fun reorg => GridMinAssign.nonempty (X := X) cfg.hA reorg.next
    constructor
    · refine le_trans ?_ (le_ciSup hbdd_r (ReorgMove.id st))
      apply le_ciInf
      intro assign
      obtain ⟨u0⟩ := (inferInstance : Nonempty (GridUpdateMove W K cfg h (ReorgMove.id st).next assign))
      exact (hreach (ReorgMove.id st) assign u0).1.trans (le_ciSup (hbdd_u (ReorgMove.id st) assign) u0)
    · apply ciSup_le; intro reorg
      obtain ⟨a0⟩ := GridMinAssign.nonempty (X := X) cfg.hA reorg.next
      exact (ciInf_le (hbdd_a reorg) a0).trans (ciSup_le (fun u => (hreach reorg a0 u).2))

private lemma gridGameVal_step_bdd {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (cfg : GridConfig Y)
    {h : ℝ} (hh : 0 ≤ h) {hs : List ℝ} (hhs : ∀ r ∈ hs, 0 ≤ r) (st : GameState K) :
    (∀ (reorg : ReorgMove K st) (assign : GridMinAssign X cfg.A reorg.next),
      BddAbove (Set.range (fun upd : GridUpdateMove W K cfg h reorg.next assign =>
        h * entropy upd.Q.1 + gridGameVal W K cfg hs upd.next))) ∧
    (∀ (reorg : ReorgMove K st),
      BddBelow (Set.range (fun assign : GridMinAssign X cfg.A reorg.next =>
        ⨆ upd : GridUpdateMove W K cfg h reorg.next assign,
          h * entropy upd.Q.1 + gridGameVal W K cfg hs upd.next))) ∧
    BddAbove (Set.range (fun reorg : ReorgMove K st =>
      ⨅ assign : GridMinAssign X cfg.A reorg.next,
        ⨆ upd : GridUpdateMove W K cfg h reorg.next assign,
          h * entropy upd.Q.1 + gridGameVal W K cfg hs upd.next)) := by
  have hreach : ∀ (reorg : ReorgMove K st) (assign : GridMinAssign X cfg.A reorg.next)
      (upd : GridUpdateMove W K cfg h reorg.next assign),
      st.minScore - (h + hs.sum) * (W.L + cfg.c) ≤ h * entropy upd.Q.1 + gridGameVal W K cfg hs upd.next ∧
      h * entropy upd.Q.1 + gridGameVal W K cfg hs upd.next ≤
        st.stateUpper + (h + hs.sum) * Real.log (Fintype.card Y : ℝ) := by
    intro reorg assign upd
    have hmin : st.minScore - h * (W.L + cfg.c) ≤ upd.next.minScore :=
      le_trans (sub_le_sub_right reorg.minScore_le _) (upd.minScore_ge hpos hh)
    have hmax : upd.next.stateUpper ≤ st.stateUpper :=
      (upd.stateUpper_le hpos hh).trans reorg.stateUpper_le
    have hvb := gridGameVal_bounds W hpos K cfg hs hhs upd.next
    have he0 := entropy_nonneg upd.Q.1
    have he1 := entropy_le_log_card upd.Q.1
    constructor <;> nlinarith
  have : ∀ reorg : ReorgMove K st, Nonempty (GridMinAssign X cfg.A reorg.next) :=
    fun reorg => GridMinAssign.nonempty cfg.hA reorg.next
  refine ⟨?_, ?_, ?_⟩
  · intro reorg assign
    exact ⟨st.stateUpper + (h + hs.sum) * Real.log (Fintype.card Y : ℝ),
      by rintro _ ⟨u, rfl⟩; exact (hreach reorg assign u).2⟩
  · intro reorg
    refine ⟨st.minScore - (h + hs.sum) * (W.L + cfg.c), ?_⟩
    rintro _ ⟨assign, rfl⟩
    obtain ⟨u0⟩ := (inferInstance : Nonempty (GridUpdateMove W K cfg h reorg.next assign))
    have hbu : BddAbove (Set.range (fun u : GridUpdateMove W K cfg h reorg.next assign =>
        h * entropy u.Q.1 + gridGameVal W K cfg hs u.next)) :=
      ⟨st.stateUpper + (h + hs.sum) * Real.log (Fintype.card Y : ℝ),
        by rintro _ ⟨u, rfl⟩; exact (hreach reorg assign u).2⟩
    exact (hreach reorg assign u0).1.trans (le_ciSup hbu u0)
  · refine ⟨st.stateUpper + (h + hs.sum) * Real.log (Fintype.card Y : ℝ), ?_⟩
    rintro _ ⟨reorg, rfl⟩
    obtain ⟨a0⟩ := GridMinAssign.nonempty (X := X) cfg.hA reorg.next
    have hba : BddBelow (Set.range (fun assign : GridMinAssign X cfg.A reorg.next =>
        ⨆ u : GridUpdateMove W K cfg h reorg.next assign,
          h * entropy u.Q.1 + gridGameVal W K cfg hs u.next)) := by
      refine ⟨st.minScore - (h + hs.sum) * (W.L + cfg.c), ?_⟩
      rintro _ ⟨assign, rfl⟩
      obtain ⟨u0⟩ := (inferInstance : Nonempty (GridUpdateMove W K cfg h reorg.next assign))
      have hbu : BddAbove (Set.range (fun u : GridUpdateMove W K cfg h reorg.next assign =>
          h * entropy u.Q.1 + gridGameVal W K cfg hs u.next)) :=
        ⟨st.stateUpper + (h + hs.sum) * Real.log (Fintype.card Y : ℝ),
          by rintro _ ⟨u, rfl⟩; exact (hreach reorg assign u).2⟩
      exact (hreach reorg assign u0).1.trans (le_ciSup hbu u0)
    exact (ciInf_le hba a0).trans (ciSup_le (fun u => (hreach reorg a0 u).2))

/-- Helper for Direction 1 of CX Eq. (1): match a continuous `UpdateMove` to a `GridUpdateMove`. -/
private lemma matchUpdate_cont_to_grid {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (cfg : GridConfig Y)
    {T h α : ℝ} (hT : 1 ≤ T) (hh : 0 ≤ h)
    {st_c st_g : GameState K} (hcl_r : StateClose α 0 st_c st_g)
    (assign_g : GridMinAssign X cfg.A st_g)
    (upd_c : UpdateMove W K h st_c (assign_g.toMinAssign.castLen hcl_r.1.symm)) :
    ∃ upd_g : GridUpdateMove W K cfg h st_g assign_g,
      StateClose (α + h * (W.L * cfg.v + T * cfg.a + W.L ^ 2 / (2 * T) + cfg.c)) 0
        upd_c.next upd_g.next ∧
      entropy upd_c.Q - entropy upd_g.Q.1 ≤ entMod Y cfg.v := by
  let assign_c : MinAssign X st_c := assign_g.toMinAssign.castLen hcl_r.1.symm
  obtain ⟨Q_g, hQ_err⟩ := simplex_grid_round upd_c.Q cfg.hB_pos
  have hQ_v : ∑ y : Y, |upd_c.Q y - Q_g.1 y| ≤ cfg.v := hQ_err
  have hent_err : |entropy upd_c.Q - entropy Q_g.1| ≤ entMod Y cfg.v :=
    abs_entropy_sub_le upd_c.Q Q_g.1 hQ_v cfg.v_le_one
  let kIdx : Fin upd_c.next.recs.length → ℕ := fun j =>
    match st_g.recs[(upd_c.parent j).cast hcl_r.1] with
    | .cloud _ _ => Nat.floor (upd_c.spend j / cfg.a)
    | .atom _ => 0
  have hk_cloud : ∀ (j : Fin upd_c.next.recs.length) {xg rg : ℝ},
      st_g.recs[(upd_c.parent j).cast hcl_r.1] = Record.cloud xg rg →
      (Nat.cast (kIdx j) : ℝ) * cfg.a ≤ upd_c.spend j ∧
        upd_c.spend j - (Nat.cast (kIdx j) : ℝ) * cfg.a ≤ cfg.a := by
    intro j xg rg hrg
    have hvu := upd_c.valid j
    have hg := hcl_r.2 (upd_c.parent j)
    have hb0 : 0 ≤ upd_c.spend j := by
      cases h1j : upd_c.next.recs[j] <;> cases hp1 : st_c.recs[upd_c.parent j] <;>
        simp only [h1j, hp1, hrg, RecordClose] at hvu hg
      exact hvu.1
    have hki : kIdx j = Nat.floor (upd_c.spend j / cfg.a) := by
      change (match st_g.recs[(upd_c.parent j).cast hcl_r.1] with
        | .cloud _ _ => Nat.floor (upd_c.spend j / cfg.a) | .atom _ => 0) = _
      rw [hrg]
    rw [hki]
    have h1 : (Nat.floor (upd_c.spend j / cfg.a) : ℝ) * cfg.a ≤ upd_c.spend j := by
      have := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hb0 cfg.ha.le)) cfg.ha.le
      rwa [div_mul_cancel₀ _ cfg.ha.ne'] at this
    have h2 : upd_c.spend j < ((Nat.floor (upd_c.spend j / cfg.a) : ℝ) + 1) * cfg.a := by
      have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (upd_c.spend j / cfg.a)) cfg.ha
      rwa [div_mul_cancel₀ _ cfg.ha.ne'] at this
    exact ⟨h1, by linarith⟩
  let fRecs_g : Fin upd_c.next.recs.length → Record := fun j =>
    let p2 := (upd_c.parent j).cast hcl_r.1
    match st_g.recs[p2] with
    | .cloud xg rg =>
        let b : ℝ := (Nat.cast (kIdx j) : ℝ) * cfg.a
        Record.cloud (xg + h * roundDown cfg.c (F_gain W (assign_g.cloudDist p2).1 Q_g.1 b))
          (rg - h * b)
    | .atom xg =>
        Record.atom (xg + h * roundDown cfg.c
          (∑ y : Y, Q_g.1 y * Real.log (W.prob (assign_g.atomInput p2) y)))
  let uRecs_g : List Record := List.ofFn fRecs_g
  let uSt_g : GameState K :=
    { recs := uRecs_g
      len_pos := by simpa [uRecs_g] using upd_c.next.len_pos
      len_le := by simpa [uRecs_g] using upd_c.next.len_le
      has_cloud := by
        obtain ⟨j, hj⟩ := upd_c.next.exists_cloud_idx
        have hvu := upd_c.valid j
        have hg := hcl_r.2 (upd_c.parent j)
        cases h1j : upd_c.next.recs[j] with
        | cloud _ _ =>
          cases hp1 : st_c.recs[upd_c.parent j] with
          | cloud _ _ =>
            cases hp2 : st_g.recs[(upd_c.parent j).cast hcl_r.1] with
            | cloud xg rg =>
              refine ⟨fRecs_g j, ?_, by dsimp only [fRecs_g]; rw [hp2]; rfl⟩
              rw [List.mem_ofFn]; exact ⟨j, rfl⟩
            | atom _ => simp [hp1, hp2, RecordClose] at hg
          | atom _ => simp [h1j, hp1] at hvu
        | atom _ => simp [h1j, Record.isCloud] at hj
      rate_nonneg := by
        intro x' s' hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨j, hj⟩ := hmem
        dsimp only [fRecs_g] at hj
        have hvu := upd_c.valid j
        have hg := hcl_r.2 (upd_c.parent j)
        cases hp2 : st_g.recs[(upd_c.parent j).cast hcl_r.1] with
        | cloud xg rg =>
          simp only [hp2, Record.cloud.injEq] at hj
          rcases hj with ⟨_, rfl⟩
          have hkl := (hk_cloud j hp2).1
          cases h1j : upd_c.next.recs[j] <;> cases hp1 : st_c.recs[upd_c.parent j] <;>
            simp only [h1j, hp1, hp2, RecordClose] at hvu hg
          have hmul : h * ((Nat.cast (kIdx j) : ℝ) * cfg.a) ≤ h * upd_c.spend j :=
            mul_le_mul_of_nonneg_left hkl hh
          linarith [hvu.2.2.1, hg.2]
        | atom _ => simp [hp2] at hj }
  have hlen_g : upd_c.next.recs.length = uSt_g.recs.length := by simp [uSt_g, uRecs_g]
  set stepScoreErr : ℝ := W.L * cfg.v + T * cfg.a + W.L ^ 2 / (2 * T) + cfg.c
  have hcl_u : StateClose (α + h * stepScoreErr) 0 upd_c.next uSt_g := by
    refine ⟨hlen_g, fun j0 => ?_⟩
    have hvu := upd_c.valid j0
    have hg := hcl_r.2 (upd_c.parent j0)
    have hg2 : uSt_g.recs[j0.cast hlen_g] = fRecs_g j0 := List.getElem_ofFn (f := fRecs_g) _
    rw [hg2]
    dsimp only [fRecs_g]
    cases h1j : upd_c.next.recs[j0] with
    | cloud xc' rc' =>
      cases hp1 : st_c.recs[upd_c.parent j0] with
      | cloud xc rc =>
        cases hp2 : st_g.recs[(upd_c.parent j0).cast hcl_r.1] with
        | cloud xg rg =>
          simp only [h1j, hp1] at hvu
          simp only [hp1, hp2, RecordClose] at hg
          rcases hvu with ⟨hb1_nn, _, _, hxc', hrc'⟩
          have hkl := hk_cloud j0 hp2
          set πg := (assign_g.cloudDist ((upd_c.parent j0).cast hcl_r.1)).1
          have hcd : assign_c.cloudDist (upd_c.parent j0) = πg := rfl
          rw [hcd] at hxc'
          set bg := (Nat.cast (kIdx j0) : ℝ) * cfg.a
          have hbg_nn : 0 ≤ bg := mul_nonneg (Nat.cast_nonneg _) cfg.ha.le
          have hQlip := (abs_le.mp (F_gain_lipschitz_in_Q W hpos πg upd_c.Q Q_g.1 hb1_nn)).2
          have hbmod := F_gain_modulus W hpos πg Q_g.1 hbg_nn hkl.1 hT
          have hrd := sub_roundDown_le cfg.hc (F_gain W πg Q_g.1 bg)
          have hQ_mul : W.L * ∑ y : Y, |upd_c.Q y - Q_g.1 y| ≤ W.L * cfg.v :=
            mul_le_mul_of_nonneg_left hQ_v W.L_nonneg
          have hT_mul : T * (upd_c.spend j0 - bg) ≤ T * cfg.a :=
            mul_le_mul_of_nonneg_left hkl.2 (zero_le_one.trans hT)
          have hFdiff : F_gain W πg upd_c.Q (upd_c.spend j0) -
              roundDown cfg.c (F_gain W πg Q_g.1 bg) ≤ stepScoreErr := by
            dsimp [stepScoreErr]; linarith
          dsimp [RecordClose]
          constructor
          · nlinarith [hxc', hg.1, mul_le_mul_of_nonneg_left hFdiff hh]
          · have hmul : h * bg ≤ h * upd_c.spend j0 := mul_le_mul_of_nonneg_left hkl.1 hh
            linarith [hrc', hg.2]
        | atom _ => simp [hp1, hp2, RecordClose] at hg
      | atom _ => simp [h1j, hp1] at hvu
    | atom xc' =>
      cases hp1 : st_c.recs[upd_c.parent j0] with
      | cloud _ _ => simp [h1j, hp1] at hvu
      | atom xc =>
        cases hp2 : st_g.recs[(upd_c.parent j0).cast hcl_r.1] with
        | cloud _ _ => simp [hp1, hp2, RecordClose] at hg
        | atom xg =>
          simp only [h1j, hp1] at hvu
          simp only [hp1, hp2, RecordClose] at hg
          set ag := assign_g.atomInput ((upd_c.parent j0).cast hcl_r.1)
          have hai : assign_c.atomInput (upd_c.parent j0) = ag := rfl
          rw [hai] at hvu
          have hlog_diff : (∑ y : Y, upd_c.Q y * Real.log (W.prob ag y)) -
              (∑ y : Y, Q_g.1 y * Real.log (W.prob ag y)) ≤ W.L * cfg.v := by
            rw [← Finset.sum_sub_distrib]
            calc ∑ y : Y, (upd_c.Q y * Real.log (W.prob ag y) - Q_g.1 y * Real.log (W.prob ag y))
                = ∑ y : Y, (upd_c.Q y - Q_g.1 y) * Real.log (W.prob ag y) := by
                  apply Finset.sum_congr rfl; intro y _; ring
              _ ≤ ∑ y : Y, |upd_c.Q y - Q_g.1 y| * W.L := by
                  apply Finset.sum_le_sum; intro y _
                  have h1 : |Real.log (W.prob ag y)| ≤ W.L :=
                    abs_le.mpr ⟨W.neg_L_le_log (hpos ag y), by linarith [W.log_prob_le_zero ag y, W.L_nonneg]⟩
                  have h2 := le_abs_self ((upd_c.Q y - Q_g.1 y) * Real.log (W.prob ag y))
                  rw [abs_mul] at h2
                  exact h2.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
              _ = W.L * ∑ y : Y, |upd_c.Q y - Q_g.1 y| := by rw [← Finset.sum_mul, mul_comm]
              _ ≤ W.L * cfg.v := mul_le_mul_of_nonneg_left hQ_v W.L_nonneg
          have hrd := sub_roundDown_le cfg.hc (∑ y : Y, Q_g.1 y * Real.log (W.prob ag y))
          have hT_nn : 0 ≤ T * cfg.a + W.L ^ 2 / (2 * T) := by
            have hTp : 0 < T := lt_of_lt_of_le zero_lt_one hT
            have ha := cfg.ha.le
            positivity
          have hdiff_le : (∑ y : Y, upd_c.Q y * Real.log (W.prob ag y)) -
              roundDown cfg.c (∑ y : Y, Q_g.1 y * Real.log (W.prob ag y)) ≤ stepScoreErr := by
            dsimp [stepScoreErr]; linarith
          dsimp [RecordClose]
          nlinarith [hvu, hg, mul_le_mul_of_nonneg_left hdiff_le hh]
  let upd_g : GridUpdateMove W K cfg h st_g assign_g :=
    { Q := Q_g
      next := uSt_g
      parent := fun j => (upd_c.parent (j.cast hlen_g.symm)).cast hcl_r.1
      spendIdx := fun j => kIdx (j.cast hlen_g.symm)
      valid := fun j => by
        let j0 : Fin upd_c.next.recs.length := j.cast hlen_g.symm
        have hvu := upd_c.valid j0
        have hg := hcl_r.2 (upd_c.parent j0)
        have hg2 : uSt_g.recs[j] = fRecs_g j0 := List.getElem_ofFn (f := fRecs_g) _
        dsimp only
        change match uSt_g.recs[j], st_g.recs[(upd_c.parent j0).cast hcl_r.1] with
          | .cloud x' s', .cloud x s =>
              (Nat.cast (kIdx j0) : ℝ) * cfg.a ≤ W.L ∧ h * ((Nat.cast (kIdx j0) : ℝ) * cfg.a) ≤ s ∧
              x' = x + h * roundDown cfg.c
                (F_gain W (assign_g.cloudDist ((upd_c.parent j0).cast hcl_r.1)).1 Q_g.1 ((Nat.cast (kIdx j0) : ℝ) * cfg.a)) ∧
              s' = s - h * ((Nat.cast (kIdx j0) : ℝ) * cfg.a)
          | .atom x', .atom x =>
              x' = x + h * roundDown cfg.c
                (∑ y : Y, Q_g.1 y * Real.log (W.prob (assign_g.atomInput ((upd_c.parent j0).cast hcl_r.1)) y))
          | _, _ => False
        rw [hg2]
        dsimp only [fRecs_g]
        cases hp2 : st_g.recs[(upd_c.parent j0).cast hcl_r.1] with
        | cloud xg rg =>
          have hkl := (hk_cloud j0 hp2).1
          cases h1j : upd_c.next.recs[j0] <;> cases hp1 : st_c.recs[upd_c.parent j0] <;>
            simp only [h1j, hp1, hp2, RecordClose] at hvu hg
          have hmul : h * ((Nat.cast (kIdx j0) : ℝ) * cfg.a) ≤ h * upd_c.spend j0 :=
            mul_le_mul_of_nonneg_left hkl hh
          exact ⟨hkl.trans hvu.2.1, by linarith [hvu.2.2.1, hg.2], rfl, rfl⟩
        | atom xg => rfl
      atom_inj := fun j₁ j₂ hat heq => by
        let i₁ : Fin upd_c.next.recs.length := j₁.cast hlen_g.symm
        let i₂ : Fin upd_c.next.recs.length := j₂.cast hlen_g.symm
        have hg := hcl_r.2 (upd_c.parent i₁)
        have hat2 : (st_g.recs[(upd_c.parent i₁).cast hcl_r.1]).isCloud = false := hat
        have hat1 : (st_c.recs[upd_c.parent i₁]).isCloud = false := by
          cases hp1 : st_c.recs[upd_c.parent i₁] <;>
            cases hp2 : st_g.recs[(upd_c.parent i₁).cast hcl_r.1]
          · rw [hp2] at hat2; simp [Record.isCloud] at hat2
          · rw [hp1, hp2] at hg; exact False.elim hg
          · rfl
          · rfl
        exact fin_ext_val (upd_c.atom_inj i₁ i₂ hat1 (fin_ext_val heq)) }
  exact ⟨upd_g, hcl_u, (abs_le.mp hent_err).2⟩

/-- Direction 1 of CX Eq. (1): continuous game value ≤ grid game value + discretization error. -/
private lemma gameVal_le_gridGameVal_aux {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (cfg : GridConfig Y)
    {T : ℝ} (hT : 1 ≤ T) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) →
      ∀ (α : ℝ), 0 ≤ α → ∀ (sc sg : GameState K), StateClose α 0 sc sg →
        gameVal W K hs sc ≤ gridGameVal W K cfg hs sg + α +
          hs.sum * (W.L * cfg.v + entMod Y cfg.v + T * cfg.a + W.L ^ 2 / (2 * T) + cfg.c)
  | [], _, α, _, sc, sg, hcl => by
    simp only [gameVal, gridGameVal, List.sum_nil, zero_mul, add_zero]
    simpa using terminalVal_le_of_close le_rfl hcl
  | h :: hs, hnn, α, hα, sc, sg, hcl => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have ih := gameVal_le_gridGameVal_aux W hpos K cfg hT hs hhs
    have hbdd_c := gameVal_step_bdd W hpos K hh hhs sc
    have hbdd_g := gridGameVal_step_bdd W hpos K cfg hh hhs sg
    have : ∀ r : ReorgMove K sg, Nonempty (GridMinAssign X cfg.A r.next) :=
      fun r => GridMinAssign.nonempty cfg.hA r.next
    set errStep : ℝ := W.L * cfg.v + entMod Y cfg.v + T * cfg.a + W.L ^ 2 / (2 * T) + cfg.c
    unfold gameVal gridGameVal stepVal gridStepVal
    apply ciSup_le
    intro reorg_c
    -- Copy reorganization from `sc` to `sg` preserving `StateClose α 0`.
    have hdom_r : ∃ reorg_g : ReorgMove K sg, StateClose α 0 reorg_c.next reorg_g.next := by
      have hsc_shift : StateDom sc (sg.shift α) := by
        obtain ⟨hlen, hget⟩ := hcl
        refine ⟨hlen.trans (sg.shift_length α).symm, fun i => ?_⟩
        have hg := hget i
        rw [sg.shift_get α]
        have hget_eq : sg.recs[(i.cast (hlen.trans (sg.shift_length α).symm)).cast (sg.shift_length α)] =
            sg.recs[i.cast hlen] := by congr 1
        rw [hget_eq]
        cases h1 : sc.recs[i] <;> cases h2 : sg.recs[i.cast hlen] <;>
          simp only [h1, h2, RecordClose, Record.shift, RecordDom] at hg ⊢
        · exact ⟨hg.1, by linarith [hg.2]⟩
        · exact hg
      obtain ⟨rg_s, hdom_s⟩ := hsc_shift.matchReorg reorg_c
      let rg : ReorgMove K sg :=
        { next := rg_s.next.shift (-α)
          parent := fun j => (rg_s.parent (j.cast (rg_s.next.shift_length (-α)))).cast (sg.shift_length α)
          valid := fun j => by
            let j0 : Fin rg_s.next.recs.length := j.cast (rg_s.next.shift_length (-α))
            have hv := rg_s.valid j0
            have h1 := rg_s.next.shift_get (-α) j
            have h2 := sg.shift_get α (rg_s.parent j0)
            change match (rg_s.next.shift (-α)).recs[j], sg.recs[(rg_s.parent j0).cast (sg.shift_length α)] with
              | .cloud x' s', .cloud x s => x' = x ∧ s' = s
              | .atom x', .cloud x _ => x' = x
              | .atom x', .atom x => x' = x
              | .cloud _ _, .atom _ => False
            rw [h1]
            cases ha : rg_s.next.recs[j0] <;> cases hb : sg.recs[(rg_s.parent j0).cast (sg.shift_length α)] <;>
              simp only [ha, h2, hb, Record.shift] at hv ⊢
            · exact ⟨by linarith [hv.1], hv.2⟩
            · linarith
            · linarith
          atom_inj := fun j₁ j₂ hat heq => by
            let i₁ : Fin rg_s.next.recs.length := j₁.cast (rg_s.next.shift_length (-α))
            let i₂ : Fin rg_s.next.recs.length := j₂.cast (rg_s.next.shift_length (-α))
            have h2 := sg.shift_get α (rg_s.parent i₁)
            have hat_s : ((sg.shift α).recs[rg_s.parent i₁]).isCloud = false := by
              rw [h2, Record.isCloud_shift]; exact hat
            exact fin_ext_val (rg_s.atom_inj i₁ i₂ hat_s (fin_ext_val heq)) }
      refine ⟨rg, hdom_s.1.trans (rg_s.next.shift_length (-α)).symm, fun j => ?_⟩
      have hd := hdom_s.2 j
      rw [rg_s.next.shift_get (-α)]
      have hget_eq : rg_s.next.recs[(j.cast (hdom_s.1.trans (rg_s.next.shift_length (-α)).symm)).cast
          (rg_s.next.shift_length (-α))] = rg_s.next.recs[j.cast hdom_s.1] := by congr 1
      rw [hget_eq]
      cases h1 : reorg_c.next.recs[j] <;> cases h2 : rg_s.next.recs[j.cast hdom_s.1] <;>
        simp only [h1, h2, RecordDom, Record.shift, RecordClose] at hd ⊢
      · exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
      · linarith
    obtain ⟨reorg_g, hcl_r⟩ := hdom_r
    have hsup_g := le_ciSup hbdd_g.2.2 reorg_g
    suffices hgoal :
        (⨅ assign_c : MinAssign X reorg_c.next,
          ⨆ upd_c : UpdateMove W K h reorg_c.next assign_c,
            h * entropy upd_c.Q + gameVal W K hs upd_c.next) ≤
        (⨅ assign_g : GridMinAssign X cfg.A reorg_g.next,
          ⨆ upd_g : GridUpdateMove W K cfg h reorg_g.next assign_g,
            h * entropy upd_g.Q.1 + gridGameVal W K cfg hs upd_g.next) +
          α + (h :: hs).sum * errStep by
      linarith
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply le_ciInf
    intro assign_g
    rw [sub_le_iff_le_add, sub_le_iff_le_add]
    let assign_c : MinAssign X reorg_c.next := assign_g.toMinAssign.castLen hcl_r.1.symm
    refine (ciInf_le (hbdd_c.2.1 reorg_c) assign_c).trans ?_
    apply ciSup_le
    intro upd_c
    obtain ⟨upd_g, hcl_u, hent_le⟩ :=
      matchUpdate_cont_to_grid W hpos K cfg hT hh hcl_r assign_g upd_c
    set stepScoreErr : ℝ := W.L * cfg.v + T * cfg.a + W.L ^ 2 / (2 * T) + cfg.c
    have hstepScore_nn : 0 ≤ stepScoreErr := by
      dsimp [stepScoreErr, GridConfig.v]
      have hv_nn : 0 ≤ cfg.v := le_min (by norm_num) (by positivity)
      have hL := W.L_nonneg
      have hTp : 0 ≤ T := zero_le_one.trans hT
      have ha := cfg.ha.le
      have hc := cfg.hc.le
      positivity
    have hih := ih (α + h * stepScoreErr) (add_nonneg hα (mul_nonneg hh hstepScore_nn))
      upd_c.next upd_g.next hcl_u
    have hle_g := le_ciSup (hbdd_g.1 reorg_g assign_g) upd_g
    have hmul_ent : h * (entropy upd_c.Q - entropy upd_g.Q.1) ≤ h * entMod Y cfg.v :=
      mul_le_mul_of_nonneg_left hent_le hh
    simp only [List.sum_cons]
    dsimp [errStep, stepScoreErr] at hih hmul_ent ⊢
    linarith

/-- Direction 2 of CX Eq. (1): grid game value ≤ continuous game value + discretization error. -/
private lemma gridGameVal_le_gameVal_aux {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K : ℕ) (cfg : GridConfig Y)
    {T : ℝ} (hT : 1 ≤ T) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) →
      ∀ (A : ℝ) (sg sc : GameState K), StateRateClose T A sg sc →
        gridGameVal W K cfg hs sg ≤ gameVal W K hs sc + A +
          hs.sum * (W.L * Real.exp W.L * cfg.u X + W.L ^ 2 / (2 * T))
  | [], _, A, sg, sc, hcl => by
    simp only [gridGameVal, gameVal, List.sum_nil, zero_mul, add_zero]
    exact terminalVal_le_of_rateClose hT hcl
  | h :: hs, hnn, A, sg, sc, hcl => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    have ih := gridGameVal_le_gameVal_aux W hpos K cfg hT hs hhs
    have hbdd_g := gridGameVal_step_bdd W hpos K cfg hh hhs sg
    have hbdd_c := gameVal_step_bdd W hpos K hh hhs sc
    have : ∀ r : ReorgMove K sg, Nonempty (GridMinAssign X cfg.A r.next) :=
      fun r => GridMinAssign.nonempty cfg.hA r.next
    set errStep : ℝ := W.L * Real.exp W.L * cfg.u X + W.L ^ 2 / (2 * T)
    unfold gridGameVal gameVal gridStepVal stepVal
    apply ciSup_le
    intro reorg_g
    obtain ⟨reorg_c, hcl_r⟩ := hcl.matchReorg hT reorg_g
    have hsup_c := le_ciSup hbdd_c.2.2 reorg_c
    suffices hgoal :
        (⨅ assign_g : GridMinAssign X cfg.A reorg_g.next,
          ⨆ upd_g : GridUpdateMove W K cfg h reorg_g.next assign_g,
            h * entropy upd_g.Q.1 + gridGameVal W K cfg hs upd_g.next) ≤
        (⨅ assign_c : MinAssign X reorg_c.next,
          ⨆ upd_c : UpdateMove W K h reorg_c.next assign_c,
            h * entropy upd_c.Q + gameVal W K hs upd_c.next) +
          A + (h :: hs).sum * errStep by
      linarith
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply le_ciInf
    intro assign_c
    rw [sub_le_iff_le_add, sub_le_iff_le_add]
    -- Round each cloud input simplex of `assign_c` to `SimplexGrid X cfg.A`.
    have hround : ∀ i : Fin reorg_g.next.recs.length,
        ∃ q : SimplexGrid X cfg.A,
          ∑ a : X, |assign_c.cloudDist (i.cast hcl_r.1) a - q.1 a| ≤ cfg.u X :=
      fun i => simplex_grid_round (assign_c.cloudDist (i.cast hcl_r.1)) cfg.hA
    choose qCloud hqCloud using hround
    let assign_g : GridMinAssign X cfg.A reorg_g.next :=
      { cloudDist := qCloud
        atomInput := fun i => assign_c.atomInput (i.cast hcl_r.1) }
    refine (ciInf_le (hbdd_g.2.1 reorg_g) assign_g).trans ?_
    apply ciSup_le
    intro upd_g
    -- Convert `upd_g` into a continuous clamped `UpdateMove` on `reorg_c.next` with the same `Q = upd_g.Q.1`.
    have hTp : 0 < T := lt_of_lt_of_le zero_lt_one hT
    let bg : Fin upd_g.next.recs.length → ℝ := fun j => (upd_g.spendIdx j : ℝ) * cfg.a
    let bc : Fin upd_g.next.recs.length → ℝ := fun j =>
      match reorg_c.next.recs[(upd_g.parent j).cast hcl_r.1] with
      | .cloud _ rc => if h = 0 then bg j else min (bg j) (rc / h)
      | .atom _ => 0
    have hbc_cloud : ∀ (j : Fin upd_g.next.recs.length) {xc rc : ℝ},
        reorg_c.next.recs[(upd_g.parent j).cast hcl_r.1] = Record.cloud xc rc →
        bc j = if h = 0 then bg j else min (bg j) (rc / h) := by
      intro j xc rc hrc
      change (match reorg_c.next.recs[(upd_g.parent j).cast hcl_r.1] with
        | .cloud _ rc => if h = 0 then bg j else min (bg j) (rc / h) | .atom _ => 0) = _
      rw [hrc]
    let uRecs_c : List Record :=
      List.ofFn (fun j : Fin upd_g.next.recs.length =>
        let p2 := (upd_g.parent j).cast hcl_r.1
        match reorg_c.next.recs[p2] with
        | .cloud xc rc =>
            Record.cloud (xc + h * F_gain W (assign_c.cloudDist p2) upd_g.Q.1 (bc j))
              (rc - h * bc j)
        | .atom xc =>
            Record.atom (xc + h * ∑ y : Y, upd_g.Q.1 y * Real.log (W.prob (assign_c.atomInput p2) y)))
    let uSt_c : GameState K :=
      { recs := uRecs_c
        len_pos := by simpa [uRecs_c] using upd_g.next.len_pos
        len_le := by simpa [uRecs_c] using upd_g.next.len_le
        has_cloud := by
          obtain ⟨j, hj⟩ := upd_g.next.exists_cloud_idx
          have hvu := upd_g.valid j
          have hg := hcl_r.2 (upd_g.parent j)
          cases h1j : upd_g.next.recs[j] with
          | cloud _ _ =>
            cases hp1 : reorg_g.next.recs[upd_g.parent j] with
            | cloud _ _ =>
              cases hp2 : reorg_c.next.recs[(upd_g.parent j).cast hcl_r.1] with
              | cloud xc rc =>
                let p2 := (upd_g.parent j).cast hcl_r.1
                refine ⟨Record.cloud
                  (xc + h * F_gain W (assign_c.cloudDist p2) upd_g.Q.1 (bc j))
                  (rc - h * bc j), ?_, rfl⟩
                rw [List.mem_ofFn]; exact ⟨j, by simp [hp2, p2]⟩
              | atom _ => simp [hp1, hp2, RecordRateClose] at hg
            | atom _ => simp [h1j, hp1] at hvu
          | atom _ => simp [h1j, Record.isCloud] at hj
        rate_nonneg := by
          intro x' s' hmem
          rw [List.mem_ofFn] at hmem
          obtain ⟨j, hj⟩ := hmem
          dsimp only at hj
          cases hp2 : reorg_c.next.recs[(upd_g.parent j).cast hcl_r.1] with
          | cloud xc rc =>
            simp only [hp2, Record.cloud.injEq] at hj
            rcases hj with ⟨_, rfl⟩
            have hrc_nn : 0 ≤ rc := reorg_c.next.rate_nonneg_of_get _ hp2
            rw [hbc_cloud j hp2]
            rcases eq_or_lt_of_le hh with rfl | hhp
            · simp [hrc_nn]
            · simp only [hhp.ne', ↓reduceIte]
              have hle_div : min (bg j) (rc / h) ≤ rc / h := min_le_right _ _
              have hmul : h * min (bg j) (rc / h) ≤ rc := by
                have := (le_div_iff₀ hhp).mp hle_div; linarith
              linarith
          | atom _ => simp [hp2] at hj }
    have hlen_c : upd_g.next.recs.length = uSt_c.recs.length := by simp [uSt_c, uRecs_c]
    let upd_c : UpdateMove W K h reorg_c.next assign_c :=
      { Q := upd_g.Q.1
        next := uSt_c
        parent := fun j => (upd_g.parent (j.cast hlen_c.symm)).cast hcl_r.1
        spend := fun j => bc (j.cast hlen_c.symm)
        valid := fun j => by
          let j0 : Fin upd_g.next.recs.length := j.cast hlen_c.symm
          have hvu := upd_g.valid j0
          have hg := hcl_r.2 (upd_g.parent j0)
          have hg2 : uSt_c.recs[j] =
              match reorg_c.next.recs[(upd_g.parent j0).cast hcl_r.1] with
              | .cloud xc rc =>
                  Record.cloud (xc + h * F_gain W (assign_c.cloudDist ((upd_g.parent j0).cast hcl_r.1)) upd_g.Q.1 (bc j0))
                    (rc - h * bc j0)
              | .atom xc =>
                  Record.atom (xc + h * ∑ y : Y, upd_g.Q.1 y * Real.log (W.prob (assign_c.atomInput ((upd_g.parent j0).cast hcl_r.1)) y)) :=
            List.getElem_ofFn _
          change match uSt_c.recs[j], reorg_c.next.recs[(upd_g.parent j0).cast hcl_r.1] with
            | .cloud x' s', .cloud x s =>
                0 ≤ bc j0 ∧ bc j0 ≤ W.L ∧ h * bc j0 ≤ s ∧
                x' = x + h * F_gain W (assign_c.cloudDist ((upd_g.parent j0).cast hcl_r.1)) upd_g.Q.1 (bc j0) ∧
                s' = s - h * bc j0
            | .atom x', .atom x =>
                x' = x + h * ∑ y : Y, upd_g.Q.1 y * Real.log (W.prob (assign_c.atomInput ((upd_g.parent j0).cast hcl_r.1)) y)
            | _, _ => False
          rw [hg2]
          cases hp2 : reorg_c.next.recs[(upd_g.parent j0).cast hcl_r.1] with
          | cloud xc rc =>
            have hrc_nn : 0 ≤ rc := reorg_c.next.rate_nonneg_of_get _ hp2
            have hbg_nn : 0 ≤ bg j0 := mul_nonneg (Nat.cast_nonneg _) cfg.ha.le
            have hbg_L : bg j0 ≤ W.L := by
              cases h1j : upd_g.next.recs[j0] <;> cases hp1 : reorg_g.next.recs[upd_g.parent j0] <;>
                simp only [h1j, hp1, hp2, RecordRateClose] at hvu hg
              exact hvu.1
            rw [hbc_cloud j0 hp2]
            rcases eq_or_lt_of_le hh with rfl | hhp
            · simp [hbg_nn, hbg_L, hrc_nn]
            · simp only [hhp.ne', ↓reduceIte]
              refine ⟨le_min hbg_nn (div_nonneg hrc_nn hhp.le), (min_le_left _ _).trans hbg_L, ?_, trivial, trivial⟩
              have hle_div : min (bg j0) (rc / h) ≤ rc / h := min_le_right _ _
              have := (le_div_iff₀ hhp).mp hle_div; linarith
          | atom xc => rfl
        atom_inj := fun j₁ j₂ hat heq => by
          let i₁ : Fin upd_g.next.recs.length := j₁.cast hlen_c.symm
          let i₂ : Fin upd_g.next.recs.length := j₂.cast hlen_c.symm
          have hg := hcl_r.2 (upd_g.parent i₁)
          have hat2 : (reorg_c.next.recs[(upd_g.parent i₁).cast hcl_r.1]).isCloud = false := hat
          have hat1 : (reorg_g.next.recs[upd_g.parent i₁]).isCloud = false := by
            cases hp1 : reorg_g.next.recs[upd_g.parent i₁] <;>
              cases hp2 : reorg_c.next.recs[(upd_g.parent i₁).cast hcl_r.1]
            · rw [hp2] at hat2; simp [Record.isCloud] at hat2
            · rw [hp1, hp2] at hg; exact False.elim hg
            · rfl
            · rfl
          exact fin_ext_val (upd_g.atom_inj i₁ i₂ hat1 (fin_ext_val heq)) }
    have herr_nn : 0 ≤ errStep := by
      dsimp [errStep]
      have hu_nn : 0 ≤ cfg.u X := le_min (by norm_num) (by positivity)
      have hL := W.L_nonneg
      positivity
    have hcl_u : StateRateClose T (A + h * errStep) upd_g.next upd_c.next := by
      refine ⟨hlen_c, fun j0 => ?_⟩
      have hvu := upd_g.valid j0
      have hg := hcl_r.2 (upd_g.parent j0)
      have hg2 : upd_c.next.recs[j0.cast hlen_c] =
          match reorg_c.next.recs[(upd_g.parent j0).cast hcl_r.1] with
          | .cloud xc rc =>
              Record.cloud (xc + h * F_gain W (assign_c.cloudDist ((upd_g.parent j0).cast hcl_r.1)) upd_g.Q.1 (bc j0))
                (rc - h * bc j0)
          | .atom xc =>
              Record.atom (xc + h * ∑ y : Y, upd_g.Q.1 y * Real.log (W.prob (assign_c.atomInput ((upd_g.parent j0).cast hcl_r.1)) y)) :=
        List.getElem_ofFn _
      rw [hg2]
      cases h1j : upd_g.next.recs[j0] with
      | cloud xg' rg' =>
        cases hp1 : reorg_g.next.recs[upd_g.parent j0] with
        | cloud xg rg =>
          cases hp2 : reorg_c.next.recs[(upd_g.parent j0).cast hcl_r.1] with
          | cloud xc rc =>
            simp only [h1j, hp1] at hvu
            simp only [hp1, hp2, RecordRateClose] at hg
            rcases hvu with ⟨_, hhbg, hxg', hrg'⟩
            have hbg_nn : 0 ≤ bg j0 := mul_nonneg (Nat.cast_nonneg _) cfg.ha.le
            set πg := (assign_g.cloudDist (upd_g.parent j0)).1
            set πc := assign_c.cloudDist ((upd_g.parent j0).cast hcl_r.1)
            have hpi_lip : F_gain W πg upd_g.Q.1 (bg j0) - F_gain W πc upd_g.Q.1 (bg j0) ≤
                W.L * Real.exp W.L * cfg.u X := by
              have h1 := (abs_le.mp (F_gain_lipschitz_in_pi W hpos πg πc upd_g.Q.1 hbg_nn)).2
              have h2 : ∑ a : X, |πg a - πc a| ≤ cfg.u X := by
                have hcomm : ∑ a : X, |πg a - πc a| = ∑ a : X, |πc a - πg a| :=
                  Finset.sum_congr rfl (fun a _ => abs_sub_comm _ _)
                rw [hcomm]
                exact hqCloud (upd_g.parent j0)
              have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg W.L_nonneg (Real.exp_pos W.L).le)
              linarith
            have hrd : roundDown cfg.c (F_gain W πg upd_g.Q.1 (bg j0)) ≤ F_gain W πg upd_g.Q.1 (bg j0) :=
              roundDown_le cfg.hc _
            dsimp [RecordRateClose]
            rw [hbc_cloud j0 hp2]
            rcases eq_or_lt_of_le hh with rfl | hhp
            · simp only [↓reduceIte, zero_mul, add_zero, sub_zero] at hxg' hrg' ⊢
              rw [hxg', hrg']; linarith
            · simp only [hhp.ne', ↓reduceIte]
              rcases le_total (bg j0) (rc / h) with hle | hlt
              · rw [min_eq_left hle, hxg', hrg']
                have hr_eq : rg - h * bg j0 - (rc - h * bg j0) = rg - rc := by ring
                rw [hr_eq]
                have hFdiff : roundDown cfg.c (F_gain W πg upd_g.Q.1 (bg j0)) -
                    F_gain W πc upd_g.Q.1 (bg j0) ≤ errStep := by
                  have hqnn : 0 ≤ W.L ^ 2 / (2 * T) := by positivity
                  dsimp [errStep]; linarith
                nlinarith [mul_le_mul_of_nonneg_left hFdiff hhp.le]
              · rw [min_eq_right hlt, mul_div_cancel₀ _ hhp.ne', sub_self, sub_zero, hxg', hrg']
                have hrc_nn : 0 ≤ rc := reorg_c.next.rate_nonneg_of_get _ hp2
                have hbc_nn : 0 ≤ rc / h := div_nonneg hrc_nn hhp.le
                have hmod := F_gain_modulus W hpos πc upd_g.Q.1 hbc_nn hlt hT
                have hFdiff : roundDown cfg.c (F_gain W πg upd_g.Q.1 (bg j0)) -
                    F_gain W πc upd_g.Q.1 (rc / h) ≤
                    W.L * Real.exp W.L * cfg.u X + T * (bg j0 - rc / h) + W.L ^ 2 / (2 * T) := by
                  linarith
                have hmul := mul_le_mul_of_nonneg_left hFdiff hhp.le
                have hrg'_nn : 0 ≤ rg - h * bg j0 := by linarith
                have hrg_rc : 0 ≤ rg - rc := by
                  have : rc ≤ h * bg j0 := by have := (div_le_iff₀ hhp).mp hlt; linarith
                  linarith
                rw [max_eq_right hrg'_nn]
                rw [max_eq_right hrg_rc] at hg
                have hEq : h * (W.L * Real.exp W.L * cfg.u X + T * (bg j0 - rc / h) + W.L ^ 2 / (2 * T)) =
                    T * (h * bg j0 - rc) + h * errStep := by
                  dsimp [errStep]; field_simp [hhp.ne', hTp.ne']; ring
                rw [hEq] at hmul
                linarith
          | atom _ => simp [hp1, hp2, RecordRateClose] at hg
        | atom _ => simp [h1j, hp1] at hvu
      | atom xg' =>
        cases hp1 : reorg_g.next.recs[upd_g.parent j0] with
        | cloud _ _ => simp [h1j, hp1] at hvu
        | atom xg =>
          cases hp2 : reorg_c.next.recs[(upd_g.parent j0).cast hcl_r.1] with
          | cloud _ _ => simp [hp1, hp2, RecordRateClose] at hg
          | atom xc =>
            simp only [h1j, hp1] at hvu
            simp only [hp1, hp2, RecordRateClose] at hg
            have hai : assign_g.atomInput (upd_g.parent j0) =
                assign_c.atomInput ((upd_g.parent j0).cast hcl_r.1) := rfl
            rw [hai] at hvu
            have hrd := roundDown_le cfg.hc
              (∑ y : Y, upd_g.Q.1 y * Real.log (W.prob (assign_c.atomInput ((upd_g.parent j0).cast hcl_r.1)) y))
            dsimp [RecordRateClose]
            nlinarith [mul_nonneg hh herr_nn]
    have hih := ih (A + h * errStep) upd_g.next upd_c.next hcl_u
    have hle_c := le_ciSup (hbdd_c.1 reorg_c assign_c) upd_c
    simp only [List.sum_cons]
    linarith

/-- **CX §1 Eq. (1) Finite-Grid Computability & Error Guarantee**:
    for every `D ≥ 1`, `T ≥ 1`, and grid config `cfg` (with `|Y| ≤ B`),
    `|V_KD(R) - V_KD_grid(R)| ≤ L e^L u + L v + v ln(e|Y|/v) + T a + L^2 / (2 T) + 2 a + c`. -/
theorem grid_approx_error_CX {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) (K D : ℕ) (hK : 1 ≤ K) (hD : 1 ≤ D)
    (cfg : GridConfig Y) (R : ℝ) (hR : 0 ≤ R) {T : ℝ} (hT : 1 ≤ T) :
    |V_KD W K D hK R hR - V_KD_grid W K D hK cfg R hR| ≤
      W.L * Real.exp W.L * cfg.u X + W.L * cfg.v + entMod Y cfg.v +
        T * cfg.a + W.L ^ 2 / (2 * T) + 2 * cfg.a + cfg.c := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  set h : ℝ := 1 / (D : ℝ)
  have hh_nn : 0 ≤ h := by positivity
  have hh_le1 : h ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hD) hDpos.le
  have hsum : (List.replicate D h).sum = 1 := by
    rw [List.sum_replicate, nsmul_eq_mul]
    exact mul_one_div_cancel hDpos.ne'
  have hR_le : R ≤ gridInitRate h cfg.a R := gridInitRate_ge cfg.ha
  have hR_ub : gridInitRate h cfg.a R ≤ R + h * cfg.a := gridInitRate_le hh_nn cfg.ha hR
  have h1 : V_KD W K D hK R hR ≤ V_KD_grid W K D hK cfg R hR +
      (W.L * cfg.v + entMod Y cfg.v + T * cfg.a + W.L ^ 2 / (2 * T) + cfg.c) := by
    unfold V_KD V_KD_grid
    have hcl : StateClose 0 0 (initState K hK R hR)
        (initState K hK (gridInitRate h cfg.a R) (hR.trans hR_le)) := by
      refine ⟨rfl, fun i => ?_⟩
      have hi : i = ⟨0, by simp [initState]⟩ :=
        Fin.ext (by have := i.2; simp [initState] at this; omega)
      subst hi
      exact ⟨by linarith, by linarith⟩
    have haux := gameVal_le_gridGameVal_aux W hpos K cfg hT (List.replicate D h)
      (replicate_nonneg D) 0 le_rfl _ _ hcl
    rw [hsum, one_mul, add_zero] at haux
    exact haux
  have h2 : V_KD_grid W K D hK cfg R hR ≤ V_KD W K D hK R hR +
      (T * cfg.a + W.L * Real.exp W.L * cfg.u X + W.L ^ 2 / (2 * T)) := by
    unfold V_KD V_KD_grid
    have hcl : StateRateClose T (T * cfg.a)
        (initState K hK (gridInitRate h cfg.a R) (hR.trans hR_le)) (initState K hK R hR) := by
      refine ⟨rfl, fun i => ?_⟩
      have hi : i = ⟨0, by simp [initState]⟩ :=
        Fin.ext (by have := i.2; simp [initState] at this; omega)
      subst hi
      change 0 - 0 + T * max 0 (gridInitRate h cfg.a R - R) ≤ T * cfg.a
      rw [sub_self, zero_add, max_eq_right (sub_nonneg.mpr hR_le)]
      have hha : h * cfg.a ≤ cfg.a := mul_le_of_le_one_left cfg.ha.le hh_le1
      exact mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hT)
    have haux := gridGameVal_le_gameVal_aux W hpos K cfg hT (List.replicate D h)
      (replicate_nonneg D) (T * cfg.a) _ _ hcl
    rw [hsum, one_mul] at haux
    linarith
  have hu_nn : 0 ≤ W.L * Real.exp W.L * cfg.u X :=
    mul_nonneg (mul_nonneg W.L_nonneg (Real.exp_pos _).le) (le_min (by norm_num) (by positivity))
  have hv_nn : 0 ≤ W.L * cfg.v :=
    mul_nonneg W.L_nonneg (le_min (by norm_num) (by positivity))
  have hent_nn : 0 ≤ entMod Y cfg.v := entMod_nonneg Y cfg.v_le_one
  have ha_nn : 0 ≤ cfg.a := cfg.ha.le
  have hc_nn : 0 ≤ cfg.c := cfg.hc.le
  rw [abs_le]
  constructor <;> linarith

end FeedbackDMC.TrackA
