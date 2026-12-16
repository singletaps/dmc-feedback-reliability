module

public import FeedbackDMC.TrackB.RealRefStep

/-!
# Coupled Dual-Clock Process, Finite-Tree Martingale, and `CondKey` Entropy Bound (DE §5, DF §§1–6, DH §2)

Formalizes the finite-space coupled dual-clock process of G19 (zero measure theory):
- Uniform large-`n` threshold bundle `LargeN` (independent of the real encoder `enc`)
- Balanced direct-atom modification (`pickSmallest`, `balancedModInput`) with `max - min ≤ 1`
  and deletion-mean logarithm bound (DG §2)
- Alive-only integer binning (`exists_alive_binning`, DH Eq. (2)) and simultaneous injective
  top-`2K` segment-end re-matching (`endSegmentRematch`, DH §2)
- Coupled finite probability space `CoupledSpace X Y n := Fin n → (X × Option Y)` with
  step-by-step deterministic simulator `SimState`, causal transition kernel `coupledStepProb`,
  early termination `TermStatus` preserving RT-2 Max `ε`-optimality, and backward-inductive
  `hasActiveCore`
- Prefix-factorized martingale `L¹` concentration via `FeedbackDMC.causal_l1_bound` (DF §6)
- Exact pause expectation `E[(1/n) ∑_{s < τ} (1 - p_s)] = E[U]`
- `CondKey` real-output entropy lower bound `E[(1/n) ∑_{s < τ} G_s H(Qbar_s)] ≤ H(P_Y) / n` (DF §3).
-/

@[expose] public section

namespace FeedbackDMC.TrackB

open Finset BigOperators

/-! ### 1. Uniform Large-`n` Parameters, Active-Core `ε`-Wrapper, and `prefixProb` Helpers -/

/-- DH §2 Eq. (2) alive-binning error `ε_n = (1 + P ln(⌈n L⌉ + 3)) / n`. -/
noncomputable def epsBin {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n : ℕ) : ℝ :=
  (1 + p.P * Real.log ((Nat.ceil ((n : ℝ) * W.L) + 3 : ℕ) : ℝ)) / (n : ℝ)

lemma epsBin_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n : ℕ) :
    0 ≤ epsBin p n := by
  unfold epsBin
  have hge1 : (1 : ℝ) ≤ ((Nat.ceil ((n : ℝ) * W.L) + 3 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.ceil ((n : ℝ) * W.L) + 3 by omega)
  have hlog : 0 ≤ Real.log ((Nat.ceil ((n : ℝ) * W.L) + 3 : ℕ) : ℝ) := Real.log_nonneg hge1
  have hP := p.P_pos
  positivity

/-- Fixed finite segment-count ceiling `N_seg = ⌊4 / t^60⌋₊` (DE §5). -/
noncomputable def Nseg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) : ℕ :=
  Nat.floor p.Nstar

/-- Maximum virtual steps per segment `H_steps = ⌊n * H⌋₊` (DE §5). -/
noncomputable def Hsteps {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) * p.H)

lemma Nseg_cast_le_Nstar {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) :
    (Nseg p : ℝ) ≤ p.Nstar :=
  Nat.floor_le p.Nstar_pos.le

lemma two_div_H_add_early_lt_Nseg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) :
    2 / p.t ^ 60 + 20 * p.C / p.t + 2 < (Nseg p : ℝ) := by
  have ht := p.ht_pos
  have ht100 := p.t_le_inv_100
  have hCt := p.C_mul_t_le_one
  have hC_le : p.C ≤ 1 / p.t := (le_div_iff₀ ht).mpr (by linarith)
  have h20 : 20 * p.C / p.t ≤ 20 / p.t ^ 2 := by
    calc 20 * p.C / p.t ≤ 20 * (1 / p.t) / p.t :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by norm_num)) ht.le
      _ = 20 / p.t ^ 2 := by field_simp [ht.ne']
  have ht58 : p.t ^ 58 ≤ (1 / 100 : ℝ) := (p.pow_le_t (b := 58) (by omega)).trans ht100
  have h20_lt : 20 / p.t ^ 2 + 3 < 2 / p.t ^ 60 := by
    have ht2 : (1 : ℝ) ≤ 1 / p.t ^ 2 :=
      (one_le_div (pow_pos ht 2)).mpr (pow_le_one₀ ht.le p.t_le_one)
    have h3 : (3 : ℝ) ≤ 3 / p.t ^ 2 := by linarith [show 3 / p.t ^ 2 = 3 * (1 / p.t ^ 2) by ring]
    have hmul : 23 / p.t ^ 2 < 2 / p.t ^ 60 := by
      rw [div_lt_div_iff₀ (pow_pos ht 2) (pow_pos ht 60)]
      have hpow : p.t ^ 60 = p.t ^ 58 * p.t ^ 2 := by ring
      rw [hpow]
      have h23 : 23 * p.t ^ 58 < 2 := by linarith
      nlinarith [pow_pos ht 2]
    linarith [show 20 / p.t ^ 2 + 3 / p.t ^ 2 = 23 / p.t ^ 2 by ring]
  have hfl := Nat.lt_floor_add_one p.Nstar
  unfold Nseg TrackBParams.Nstar at hfl ⊢
  linarith [show 4 / p.t ^ 60 = 2 / p.t ^ 60 + 2 / p.t ^ 60 by ring]

lemma Nseg_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) : 0 < Nseg p := by
  have h := two_div_H_add_early_lt_Nseg p
  have ht := p.ht_pos
  have hC := p.C_pos
  have hpos : (0 : ℝ) < (Nseg p : ℝ) := by
    have : 0 < 2 / p.t ^ 60 + 20 * p.C / p.t + 2 := by positivity
    linarith
  exact_mod_cast hpos

/-- Uniform finite-`n` hypothesis bundle for G19 (depends ONLY on `W, R, p, n, M, T`,
    never on any feedback encoder `enc`, per RT-8). -/
structure LargeN {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (R : ℝ) (p : TrackBParams W R) (n M T : ℕ) : Prop where
  hn : 0 < n
  hM2 : 2 ≤ M
  hT_ge : 2 * p.K ≤ T
  hT_le : T ≤ M
  hRn_le : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1
  hRn_close : p.P * |R - Real.log (M : ℝ) / (n : ℝ)| ≤ p.t
  hH_ge : 2 ≤ (n : ℝ) * p.H
  hbin : p.J * p.H + epsBin p n < p.σ / 4
  hT_exp : (T : ℝ) ≤ Real.exp ((n : ℝ) * (3 * p.σ / 4))
  hKL_T : 2 * (p.K : ℝ) * W.L / (T : ℝ) ≤ p.t

namespace LargeN

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}

lemma hM1 (h : LargeN W R p n M T) : 1 ≤ M := by have := h.hM2; omega
lemma hT2 (h : LargeN W R p n M T) : 2 ≤ T := by have := h.hT_ge; have := p.hK_ge; omega
lemma hT1 (h : LargeN W R p n M T) : 1 ≤ T := by have := h.hT2; omega
lemma h2K_le_M (h : LargeN W R p n M T) : 2 * p.K ≤ M := h.hT_ge.trans h.hT_le

lemma Hsteps_pos (h : LargeN W R p n M T) : 0 < Hsteps p n :=
  Nat.floor_pos.mpr (by linarith [h.hH_ge])

lemma Hsteps_ge_half (h : LargeN W R p n M T) :
    (n : ℝ) * p.H / 2 ≤ (Hsteps p n : ℝ) := by
  have h1 := Nat.lt_floor_add_one ((n : ℝ) * p.H)
  unfold Hsteps
  linarith [h.hH_ge]

lemma Hsteps_le (_h : LargeN W R p n M T) :
    (Hsteps p n : ℝ) ≤ (n : ℝ) * p.H :=
  Nat.floor_le (by have := p.H_pos; positivity)

end LargeN

/-- DE §2 active-core attainment with `ε ≤ 1` slack (`-W.L - 2 - ln |Y| ≤ terminalVal st`). -/
theorem terminalVal_attained_by_active_eps {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W : DMC X Y) {K : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (st : TrackA.GameState K)
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (hterm : -W.L - 2 - Real.log (Fintype.card Y : ℝ) ≤ TrackA.terminalVal st) :
    (∃ i ∈ activeCloudIndices (C_DD W R) st, TrackA.terminalVal st = (st.recs[i]).upperVal) ∨
    (∃ i ∈ activeAtomIndices (C_DD W R) st, ∃ j ∈ activeAtomIndices (C_DD W R) st,
      i ≠ j ∧ TrackA.terminalVal st = min (st.recs[i]).score (st.recs[j]).score) := by
  classical
  set C := C_DD W R
  have hC_ge : (W.L + 1) + 1 + Real.log (Fintype.card Y : ℝ) + R < 5 * C := by
    have hcardX : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast (Fintype.card_pos (α := X))
    have hcardY : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Y))
    have hlog : Real.log (Fintype.card Y : ℝ) ≤ (Fintype.card Y : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (Fintype.card Y : ℝ) by linarith)]
    have hinv : (1 : ℝ) ≤ 1 / W.minPos := (one_le_div W.minPos_pos).mpr W.minPos_le_one
    dsimp [C, C_DD]
    linarith [W.L_nonneg]
  have hcm_eq : ∃ i ∈ TrackA.cloudIndices st, TrackA.cloudMax st = (st.recs[i]).upperVal := by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' (TrackA.cloudIndices_nonempty st)
      (fun j : Fin st.recs.length => (st.recs[j]).upperVal)
    exact ⟨i, hi, heq⟩
  have hcases : TrackA.terminalVal st = TrackA.cloudMax st ∨
      ∃ p ∈ TrackA.atomPairs st, TrackA.terminalVal st =
        min (st.recs[p.1]).score (st.recs[p.2]).score := by
    unfold TrackA.terminalVal TrackA.secondMax
    split_ifs with hap
    · dsimp only
      rcases max_choice (TrackA.cloudMax st)
        ((TrackA.atomPairs st).sup' hap (fun p => min (st.recs[p.1]).score (st.recs[p.2]).score)) with h1 | h2
      · exact Or.inl h1
      · obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup' hap
          (fun p => min (st.recs[p.1]).score (st.recs[p.2]).score)
        exact Or.inr ⟨p, hp, h2.trans heq⟩
    · exact Or.inl rfl
  rcases hcases with hcm | ⟨p, hp, hat⟩
  · left
    obtain ⟨i, hi, hi_eq⟩ := hcm_eq
    have hact : isActive C st.recs[i] := by
      by_contra hnact
      unfold isActive at hnact; push Not at hnact
      have hcl := (Finset.mem_filter.mp hi).2
      cases hget : st.recs[i] with
      | cloud x s =>
        have hx : x < -5 * C := by simpa [hget, TrackA.Record.score] using hnact
        have hs : s ≤ R := by simpa [hget, TrackA.Record.rate] using hrate i
        have hup : (st.recs[i]).upperVal = x + s := by rw [hget]; rfl
        exact RateChecks.Boundary.active_boundary
          (A := W.L + 1) (B := Real.log (Fintype.card Y : ℝ))
          (t := Real.log (Fintype.card Y : ℝ)) (x := x + s) (s := C) (r := R)
          (by linarith [hcm, hi_eq, hup]) le_rfl (by linarith) hC_ge
      | atom _ => simp [hget, TrackA.Record.isCloud] at hcl
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hact⟩, hcm.trans hi_eq⟩
  · right
    have hp' := (Finset.mem_filter.mp hp).2
    have hact1 : isActive C st.recs[p.1] := by
      unfold isActive
      have hle : min (st.recs[p.1]).score (st.recs[p.2]).score ≤ (st.recs[p.1]).score := min_le_left _ _
      linarith [hterm, hat, hC_ge, hR]
    have hact2 : isActive C st.recs[p.2] := by
      unfold isActive
      have hle : min (st.recs[p.1]).score (st.recs[p.2]).score ≤ (st.recs[p.2]).score := min_le_right _ _
      linarith [hterm, hat, hC_ge, hR]
    exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2.1, hact1⟩,
      p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2.2, hact2⟩, hp'.1, hat⟩

lemma hasActiveCore_of_terminalVal_ge_eps {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W : DMC X Y) {K : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (st : TrackA.GameState K)
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (hterm : -W.L - 2 - Real.log (Fintype.card Y : ℝ) ≤ TrackA.terminalVal st) :
    hasActiveCore (C_DD W R) st := by
  rcases terminalVal_attained_by_active_eps W hR st hrate hterm with ⟨i, hi, _⟩ | ⟨i, hi, j, hj, hne, _⟩
  · exact Or.inl ⟨i, hi⟩
  · right
    have hsub : ({i, j} : Finset (Fin st.recs.length)) ⊆ activeAtomIndices (C_DD W R) st := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

lemma prefixProb_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) (t : ℕ) (ht : t ≤ n) (y : Fin t → Y) :
    prefixProb W enc m t ht y ≤ 1 := by
  have h := finset_prod_le_prod_nonneg Finset.univ
    (fun s : Fin t => W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 ht⟩ m (fun u => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s))
    (fun _ => 1)
    (fun _ _ => W.nonneg _ _) (fun _ _ => W.prob_le_one _ _)
  simpa [prefixProb] using h

lemma prefixProb_snoc {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) (t : ℕ) (ht : t < n) (y₀ : Fin t → Y) (y_new : Y) :
    prefixProb W enc m (t + 1) ht (snocSeq y₀ y_new) =
      prefixProb W enc m t ht.le y₀ * W.prob (enc.encode ⟨t, ht⟩ m y₀) y_new := by
  unfold prefixProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro s _
    have h1 : snocSeq y₀ y_new s.castSucc = y₀ s := snocSeq_castSucc y₀ y_new s
    have h2 : (fun u : Fin s.castSucc.1 => snocSeq y₀ y_new ⟨u.1, lt_trans u.2 s.castSucc.2⟩) =
        (fun u : Fin s.1 => y₀ ⟨u.1, lt_trans u.2 s.2⟩) := by
      funext u; exact snocSeq_castSucc y₀ y_new ⟨u.1, lt_trans u.2 s.2⟩
    rw [h1, h2]; rfl
  · have h3 : (fun u : Fin (Fin.last t).1 => snocSeq y₀ y_new ⟨u.1, lt_trans u.2 (Fin.last t).2⟩) = y₀ := by
      funext u; exact snocSeq_castSucc y₀ y_new u
    rw [h3, snocSeq_last]
    rfl

lemma prefixProb_pos_ge_minPos_pow {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) (t : ℕ) (ht : t ≤ n) (y : Fin t → Y)
    (hpos : 0 < prefixProb W enc m t ht y) :
    W.minPos ^ t ≤ prefixProb W enc m t ht y := by
  have hfac : ∀ s : Fin t, W.minPos ≤
      W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 ht⟩ m (fun u => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s) := by
    intro s
    apply W.minPos_le
    by_contra hnp
    have hz : W.prob (enc.encode ⟨s.1, lt_of_lt_of_le s.2 ht⟩ m (fun u => y ⟨u.1, lt_trans u.2 s.2⟩)) (y s) = 0 :=
      le_antisymm (not_lt.mp hnp) (W.nonneg _ _)
    have hprod0 : prefixProb W enc m t ht y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) hz
    linarith
  calc W.minPos ^ t
      = ∏ _s : Fin t, W.minPos := by simp
    _ ≤ prefixProb W enc m t ht y :=
        finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => W.minPos_pos.le) (fun s _ => hfac s)

/-- Within-segment likelihood factor `prefixProb(t₁) / prefixProb(t₀)` whenever `y₀` is a prefix of `y₁`. -/
noncomputable def segFactor {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) {t₀ t₁ : ℕ} (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ n) (y₁ : Fin t₁ → Y) : ℝ :=
  ∏ r : Fin (t₁ - t₀),
    W.prob (enc.encode ⟨t₀ + r.1, by omega⟩ m (fun u : Fin (t₀ + r.1) => y₁ ⟨u.1, by have := u.2; have := r.2; omega⟩))
      (y₁ ⟨t₀ + r.1, by omega⟩)

lemma segFactor_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) {t₀ t₁ : ℕ} (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ n) (y₁ : Fin t₁ → Y) :
    0 ≤ segFactor W enc m ht01 ht1 y₁ :=
  Finset.prod_nonneg (fun _ _ => W.nonneg _ _)

lemma segFactor_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) {t₀ t₁ : ℕ} (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ n) (y₁ : Fin t₁ → Y) :
    segFactor W enc m ht01 ht1 y₁ ≤ 1 := by
  have h := finset_prod_le_prod_nonneg Finset.univ
    (fun r : Fin (t₁ - t₀) =>
      W.prob (enc.encode ⟨t₀ + r.1, by omega⟩ m (fun u : Fin (t₀ + r.1) => y₁ ⟨u.1, by have := u.2; have := r.2; omega⟩))
        (y₁ ⟨t₀ + r.1, by omega⟩))
    (fun _ => 1)
    (fun _ _ => W.nonneg _ _) (fun _ _ => W.prob_le_one _ _)
  simpa [segFactor] using h

lemma segFactor_pos_ge_minPos_pow {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) {t₀ t₁ : ℕ} (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ n) (y₁ : Fin t₁ → Y)
    (hpos : 0 < segFactor W enc m ht01 ht1 y₁) :
    W.minPos ^ (t₁ - t₀) ≤ segFactor W enc m ht01 ht1 y₁ := by
  have hfac : ∀ r : Fin (t₁ - t₀), W.minPos ≤
      W.prob (enc.encode ⟨t₀ + r.1, by omega⟩ m (fun u : Fin (t₀ + r.1) => y₁ ⟨u.1, by have := u.2; have := r.2; omega⟩))
        (y₁ ⟨t₀ + r.1, by omega⟩) := by
    intro r
    apply W.minPos_le
    by_contra hnp
    have hz := le_antisymm (not_lt.mp hnp) (W.nonneg _ _)
    have hprod0 : segFactor W enc m ht01 ht1 y₁ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) hz
    linarith
  calc W.minPos ^ (t₁ - t₀)
      = ∏ _r : Fin (t₁ - t₀), W.minPos := by simp
    _ ≤ segFactor W enc m ht01 ht1 y₁ :=
        finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => W.minPos_pos.le) (fun r _ => hfac r)

lemma prefixProb_eq_mul_segFactor {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) {t₀ t₁ : ℕ} (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ n)
    (y₀ : Fin t₀ → Y) (y₁ : Fin t₁ → Y)
    (hpref : ∀ r : Fin t₀, y₁ ⟨r.1, lt_of_lt_of_le r.2 ht01⟩ = y₀ r) :
    prefixProb W enc m t₁ ht1 y₁ =
      prefixProb W enc m t₀ (ht01.trans ht1) y₀ * segFactor W enc m ht01 ht1 y₁ := by
  let e : Fin t₀ ⊕ Fin (t₁ - t₀) ≃ Fin t₁ :=
    { toFun := fun s => match s with
        | Sum.inl i => ⟨i.1, lt_of_lt_of_le i.2 ht01⟩
        | Sum.inr r => ⟨t₀ + r.1, by omega⟩
      invFun := fun k => if hk : k.1 < t₀ then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - t₀, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl i => simp [i.2]
        | inr r =>
          have hnot : ¬ (t₀ + r.1 < t₀) := by omega
          simp [hnot]
      right_inv := fun k => by
        by_cases hk : k.1 < t₀
        · simp [hk]
        · simp only [hk, ↓reduceDIte]; ext; dsimp; omega }
  unfold prefixProb segFactor
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  dsimp [e]
  have h1 : y₁ ⟨i.1, lt_of_lt_of_le i.2 ht01⟩ = y₀ i := hpref i
  have h2 : (fun u : Fin i.1 => y₁ ⟨u.1, lt_trans u.2 (lt_of_lt_of_le i.2 ht01)⟩) =
      (fun u : Fin i.1 => y₀ ⟨u.1, lt_trans u.2 i.2⟩) := by
    funext u; exact hpref ⟨u.1, lt_trans u.2 i.2⟩
  rw [h1, h2]

/-! ### 2. Balanced Direct-Atom Modification (DF §2 & DG §2) -/

/-- Select `min m S.card` elements of `S` with minimal values of `c`. -/
noncomputable def pickSmallest {α : Type*} [DecidableEq α] (c : α → ℕ) :
    ℕ → Finset α → Finset α
  | 0, _ => ∅
  | m + 1, S =>
    if h : S.Nonempty then
      let u := Classical.choose (Finset.exists_min_image S c h)
      insert u (pickSmallest c m (S.erase u))
    else ∅

lemma pickSmallest_subset {α : Type*} [DecidableEq α] (c : α → ℕ) :
    ∀ (m : ℕ) (S : Finset α), pickSmallest c m S ⊆ S
  | 0, _ => Finset.empty_subset _
  | m + 1, S => by
    unfold pickSmallest
    split_ifs with h
    · set u := Classical.choose (Finset.exists_min_image S c h)
      have hu : u ∈ S := (Classical.choose_spec (Finset.exists_min_image S c h)).1
      exact Finset.insert_subset hu ((pickSmallest_subset c m (S.erase u)).trans (Finset.erase_subset u S))
    · exact Finset.empty_subset _

lemma card_pickSmallest {α : Type*} [DecidableEq α] (c : α → ℕ) :
    ∀ (m : ℕ) (S : Finset α), (pickSmallest c m S).card = min m S.card
  | 0, _ => by simp [pickSmallest]
  | m + 1, S => by
    unfold pickSmallest
    split_ifs with h
    · set u := Classical.choose (Finset.exists_min_image S c h)
      have hu : u ∈ S := (Classical.choose_spec (Finset.exists_min_image S c h)).1
      have hnot : u ∉ pickSmallest c m (S.erase u) := fun hm =>
        (Finset.notMem_erase u S) (pickSmallest_subset c m (S.erase u) hm)
      rw [Finset.card_insert_of_notMem hnot, card_pickSmallest c m (S.erase u),
        Finset.card_erase_of_mem hu]
      have hpos : 0 < S.card := h.card_pos
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp

lemma pickSmallest_le_compl {α : Type*} [DecidableEq α] (c : α → ℕ) :
    ∀ (m : ℕ) (S : Finset α) {u v : α},
      u ∈ pickSmallest c m S → v ∈ S → v ∉ pickSmallest c m S → c u ≤ c v
  | 0, _, _, _, hu, _, _ => absurd hu (Finset.notMem_empty _)
  | m + 1, S, u, v, hu, hvS, hvNot => by
    unfold pickSmallest at hu hvNot
    split_ifs at hu hvNot with h
    · set u0 := Classical.choose (Finset.exists_min_image S c h)
      have hspec := Classical.choose_spec (Finset.exists_min_image S c h)
      simp only [Finset.mem_insert, not_or] at hu hvNot
      rcases hu with rfl | hu'
      · exact hspec.2 v hvS
      · exact pickSmallest_le_compl c m (S.erase u0) hu'
          (Finset.mem_erase.mpr ⟨hvNot.1, hvS⟩) hvNot.2
    · exact absurd hu (Finset.notMem_empty _)

/-- Incrementing `pickSmallest c m S` preserves `max - min ≤ 1` on `S` (DG §2 line 54). -/
lemma balanced_after_pickSmallest {α : Type*} [DecidableEq α] (c : α → ℕ) (m : ℕ) (S : Finset α)
    (hbal : ∀ x ∈ S, ∀ y ∈ S, c x ≤ c y + 1) :
    let P := pickSmallest c m S
    let c' : α → ℕ := fun x => if x ∈ P then c x + 1 else c x
    ∀ x ∈ S, ∀ y ∈ S, c' x ≤ c' y + 1 := by
  intro P c' x hx y hy
  dsimp [c']
  split_ifs with hxp hyp
  · exact Nat.add_le_add_right (hbal x hx y hy) 1
  · exact Nat.add_le_add_right (pickSmallest_le_compl c m S hxp hy hyp) 1
  · exact le_trans (hbal x hx y hy) (Nat.le_succ _)
  · exact hbal x hx y hy

/-- Deletion-mean logarithm bound (DG §2 line 54): shrinking from `S` to nonempty `T ⊆ S`
    under `max - min ≤ 1` increases the mean of `c` by at most `ln(|S| / |T|)`. -/
lemma balanced_subset_mean_le {α : Type*} [DecidableEq α] (c : α → ℕ) {S T : Finset α}
    (hsub : T ⊆ S) (hT : T.Nonempty) (hbal : ∀ x ∈ S, ∀ y ∈ S, c x ≤ c y + 1) :
    (∑ u ∈ T, (c u : ℝ)) / (T.card : ℝ) ≤
      (∑ u ∈ S, (c u : ℝ)) / (S.card : ℝ) + Real.log ((S.card : ℝ) / (T.card : ℝ)) := by
  have hS : S.Nonempty := hT.mono hsub
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hTS : (T.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image S c hS
  let m : ℝ := (c u0 : ℝ)
  let b : α → ℝ := fun u => (c u : ℝ) - m
  have hb0 : ∀ u ∈ S, 0 ≤ b u := fun u hu => by
    dsimp [b, m]; exact sub_nonneg.mpr (Nat.cast_le.mpr (hmin u hu))
  have hb1 : ∀ u ∈ S, b u ≤ 1 := fun u hu => by
    dsimp [b, m]
    have hle : (c u : ℝ) ≤ (c u0 : ℝ) + 1 := by exact_mod_cast hbal u hu u0 hu0
    linarith
  have hshift : ∀ U : Finset α, U.Nonempty →
      (∑ u ∈ U, (c u : ℝ)) / (U.card : ℝ) = m + (∑ u ∈ U, b u) / (U.card : ℝ) := by
    intro U hU
    have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
    have hsum : ∑ u ∈ U, (c u : ℝ) = (U.card : ℝ) * m + ∑ u ∈ U, b u := by
      have ht : ∀ u ∈ U, (c u : ℝ) = m + b u := fun u _ => by dsimp [b]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, add_div, mul_div_cancel_left₀ _ hUpos.ne']
  rw [hshift T hT, hshift S hS]
  set A := ∑ u ∈ T, b u
  have hA_le_S : A ≤ ∑ u ∈ S, b u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => hb0 u hu)
  have hA_le_T : A ≤ (T.card : ℝ) := by
    calc A ≤ ∑ _u ∈ T, (1 : ℝ) := Finset.sum_le_sum (fun u hu => hb1 u (hsub hu))
      _ = (T.card : ℝ) := by simp
  have hdiff : A / (T.card : ℝ) - (∑ u ∈ S, b u) / (S.card : ℝ) ≤
      ((S.card : ℝ) - (T.card : ℝ)) / (S.card : ℝ) := by
    have h1 : A / (S.card : ℝ) ≤ (∑ u ∈ S, b u) / (S.card : ℝ) :=
      div_le_div_of_nonneg_right hA_le_S hSpos.le
    have h2 : A / (T.card : ℝ) - A / (S.card : ℝ) =
        (A / (T.card : ℝ)) * (((S.card : ℝ) - (T.card : ℝ)) / (S.card : ℝ)) := by
      field_simp [hTpos.ne', hSpos.ne']
    have hAT : A / (T.card : ℝ) ≤ 1 := (div_le_one hTpos).mpr hA_le_T
    have hfrac_nn : 0 ≤ ((S.card : ℝ) - (T.card : ℝ)) / (S.card : ℝ) :=
      div_nonneg (sub_nonneg.mpr hTS) hSpos.le
    have h3 : (A / (T.card : ℝ)) * (((S.card : ℝ) - (T.card : ℝ)) / (S.card : ℝ)) ≤
        1 * (((S.card : ℝ) - (T.card : ℝ)) / (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hAT hfrac_nn
    linarith
  have hlog : ((S.card : ℝ) - (T.card : ℝ)) / (S.card : ℝ) ≤
      Real.log ((S.card : ℝ) / (T.card : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hTpos hSpos)
    have h2 : Real.log ((T.card : ℝ) / (S.card : ℝ)) = -Real.log ((S.card : ℝ) / (T.card : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    have h3 : (T.card : ℝ) / (S.card : ℝ) - 1 = -(((S.card : ℝ) - (T.card : ℝ)) / (S.card : ℝ)) := by
      field_simp [hSpos.ne']; ring
    linarith
  linarith

/-- Under `max - min ≤ 1`, every element of `S` is at most `mean(S) + 1`. -/
lemma balanced_le_mean_add_one {α : Type*} [DecidableEq α] (c : α → ℕ) {S : Finset α}
    (hbal : ∀ x ∈ S, ∀ y ∈ S, c x ≤ c y + 1) {u : α} (hu : u ∈ S) :
    (c u : ℝ) ≤ (∑ v ∈ S, (c v : ℝ)) / (S.card : ℝ) + 1 := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, hu⟩)
  have hsum : (S.card : ℝ) * (c u : ℝ) ≤ (∑ v ∈ S, (c v : ℝ)) + (S.card : ℝ) := by
    calc (S.card : ℝ) * (c u : ℝ)
        = ∑ _v ∈ S, (c u : ℝ) := by simp
      _ ≤ ∑ v ∈ S, ((c v : ℝ) + 1) := Finset.sum_le_sum (fun v hv => by exact_mod_cast hbal u hu v hv)
      _ = (∑ v ∈ S, (c v : ℝ)) + (S.card : ℝ) := by rw [Finset.sum_add_distrib]; simp
  have hdiv : ((∑ v ∈ S, (c v : ℝ)) + (S.card : ℝ)) / (S.card : ℝ) =
      (∑ v ∈ S, (c v : ℝ)) / (S.card : ℝ) + 1 := by
    rw [add_div, div_self hSpos.ne']
  rw [← hdiv, le_div_iff₀ hSpos]
  linarith

/-- Cyclic round-robin input assignment on `P : Finset α` covering every `a : X` at least `|P| / |X|` times. -/
noncomputable def balancedModInput {α X : Type*} [DecidableEq α] [Fintype X] [Nonempty X]
    (P : Finset α) (a_def : α → X) (u : α) : X :=
  if hu : u ∈ P then
    let eP : P ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe P)
    let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    eX.symm ⟨(eP ⟨u, hu⟩).1 % Fintype.card X, Nat.mod_lt _ Fintype.card_pos⟩
  else a_def u

lemma card_balancedModInput_ge {α X : Type*} [DecidableEq α] [Fintype X] [Nonempty X] [DecidableEq X]
    (P : Finset α) (a_def : α → X) (a : X) :
    P.card / Fintype.card X ≤ (P.filter (fun u => balancedModInput P a_def u = a)).card := by
  let d := Fintype.card X
  have hd : 0 < d := Fintype.card_pos
  let eP : P ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe P)
  let eX : X ≃ Fin d := Fintype.equivFin X
  let ia : ℕ := (eX a).1
  have hia : ia < d := (eX a).2
  let f : Fin (P.card / d) → α := fun q =>
    (eP.symm ⟨q.1 * d + ia, by
      have h1 : (q.1 + 1) * d ≤ (P.card / d) * d := Nat.mul_le_mul_right d q.2
      have h2 : (P.card / d) * d ≤ P.card := Nat.div_mul_le_self P.card d
      have h3 : q.1 * d + ia < (q.1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega⟩).1
  have hf_mem : ∀ q : Fin (P.card / d), f q ∈ P.filter (fun u => balancedModInput P a_def u = a) := by
    intro q
    have hqP : f q ∈ P := (eP.symm _).2
    refine Finset.mem_filter.mpr ⟨hqP, ?_⟩
    unfold balancedModInput
    simp only [hqP, ↓reduceDIte]
    have hidx : (eP ⟨f q, hqP⟩).1 = q.1 * d + ia := by
      have hsub : (⟨f q, hqP⟩ : P) = eP.symm ⟨q.1 * d + ia, _⟩ := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply]
    have hmod : (q.1 * d + ia) % d = ia := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hia]
    have hfin : (⟨(eP ⟨f q, hqP⟩).1 % d, Nat.mod_lt _ hd⟩ : Fin d) = eX a := by
      ext; exact hidx.symm ▸ hmod
    change eX.symm ⟨(eP ⟨f q, hqP⟩).1 % d, Nat.mod_lt _ hd⟩ = a
    rw [hfin, Equiv.symm_apply_apply]
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ h
    have hsub : eP.symm ⟨q₁.1 * d + ia, _⟩ = eP.symm ⟨q₂.1 * d + ia, _⟩ := Subtype.ext h
    have heq := congrArg Fin.val (eP.symm.injective hsub)
    dsimp at heq
    have hmul : q₁.1 * d = q₂.1 * d := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hmul)
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (P.card / d)))) f
    (fun q _ => hf_mem q) (fun q₁ _ q₂ _ h => hf_inj h)
  simpa using hcard

/-! ### 3. DH §2 Alive-Only Integer Binning & Segment-End Re-Matching -/

/-- Outcome of DH §2 alive-only integer binning for one rank reference. -/
structure BinResult (M : ℕ) where
  k' : ℕ
  hk'1 : 1 ≤ k'
  hk'M : k' ≤ M
  c : ℝ

/-- Helper: if at least `k` distinct messages in `Fin M` have weight `≥ v`, then `rankWeight w k ≥ v`. -/
lemma rankWeight_ge_of_card_ge {M : ℕ} (w : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {v : ℝ} {S : Finset (Fin M)} (hcard : k ≤ S.card) (hge : ∀ i ∈ S, v ≤ w i) :
    v ≤ rankWeight w k hk1 hkM := by
  let σ := descPerm w
  have hanti := descPerm_antitone w
  -- At least one element of `S` must land at sorted position `≥ k - 1`.
  have hex : ∃ i ∈ S, k - 1 ≤ (σ.symm i).1 := by
    by_contra hall
    push Not at hall
    have hsub : S.image σ.symm ⊆ Finset.univ.filter (fun r : Fin M => r.1 < k - 1) := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi⟩
    have hc1 : (S.image σ.symm).card = S.card := Finset.card_image_of_injective _ σ.symm.injective
    have hc2 : (Finset.univ.filter (fun r : Fin M => r.1 < k - 1)).card = k - 1 := by
      have hbij : (Finset.univ.filter (fun r : Fin M => r.1 < k - 1)).card =
          (Finset.univ : Finset (Fin (k - 1))).card := by
        apply Finset.card_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val (n := k - 1)) h)
        · intro j _
          exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨i, hi, hpos⟩ := hex
  have hle : (⟨k - 1, by omega⟩ : Fin M) ≤ σ.symm i := by simp only [Fin.le_def]; exact hpos
  have h1 := hanti hle
  dsimp [Function.comp] at h1
  rw [Equiv.apply_symm_apply] at h1
  exact (hge i hi).trans h1

/-- **DH §2 Eq. (2) Alive-Only Integer Binning Lemma**:
    Binning alive messages in `topSet w0 k` by `⌊-ln(mult_i)⌋` yields a bin `(k', c)`
    with `k' ≤ k`, `rankScore w1 k' ≥ rankScore w0 k + c`, `-L * u ≤ c ≤ 0`, and
    `B_q - ε_n ≤ c - q * (r - r')`. -/
theorem exists_alive_binning {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M : ℕ} (hn : 0 < n)
    {q : ℝ} (hq1 : 1 ≤ q) (hqP : q ≤ p.P)
    (w0 w1 mult : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ i ∈ topSet w0 k, 0 ≤ mult i)
    (hmult_le : ∀ i ∈ topSet w0 k, mult i ≤ 1)
    (hw1_eq : ∀ i ∈ topSet w0 k, 0 < w0 i ∧ w1 i = w0 i * mult i)
    (hmult_lo : ∀ i ∈ topSet w0 k, 0 < mult i → W.minPos ^ segSteps ≤ mult i)
    (hZpos : 0 < ∑ i ∈ topSet w0 k, (mult i) ^ (1 / q)) :
    ∃ res : BinResult M,
      res.k' ≤ k ∧
      0 < rankWeight w1 res.k' res.hk'1 res.hk'M ∧
      rankScore n w0 k hk1 hkM + res.c ≤ rankScore n w1 res.k' res.hk'1 res.hk'M ∧
      -W.L * ((segSteps : ℝ) / (n : ℝ)) ≤ res.c ∧ res.c ≤ 0 ∧
      B_q n q (topSet w0 k) mult - epsBin p n ≤
        res.c - q * (Real.log (k : ℝ) / (n : ℝ) - Real.log (res.k' : ℝ) / (n : ℝ)) := by
  classical
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hqinv : 0 < 1 / q := one_div_pos.mpr hqp
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let S := topSet w0 k
  have hScard : S.card = k := card_topSet w0 hkM
  have hSpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let Salive := S.filter (fun i => 0 < mult i)
  have hSalive_ne : Salive.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : ∑ i ∈ S, (mult i) ^ (1 / q) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hnp : ¬ (0 < mult i) := by
        intro hp
        have : i ∈ Salive := Finset.mem_filter.mpr ⟨hi, hp⟩
        rw [h] at this; exact Finset.notMem_empty i this
      have hm0 : mult i = 0 := le_antisymm (not_lt.mp hnp) (hmult_nn i hi)
      rw [hm0, Real.zero_rpow hqinv.ne']
    linarith
  let Nbins : ℕ := Nat.ceil ((n : ℝ) * W.L) + 1
  have hNbins_le : Nbins ≤ Nat.ceil ((n : ℝ) * W.L) + 3 := by omega
  have hbin_lt : ∀ i ∈ Salive, Nat.floor (-Real.log (mult i)) < Nbins := by
    intro i hi
    have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
    have hmp : 0 < mult i := (Finset.mem_filter.mp hi).2
    have hpow := hmult_lo i hiS hmp
    have hlog := Real.log_le_log (pow_pos W.minPos_pos segSteps) hpow
    rw [Real.log_pow] at hlog
    have hneg : -Real.log (mult i) ≤ (n : ℝ) * W.L := by
      have hsegR : (segSteps : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hseg_le
      have hLnn : 0 ≤ -Real.log W.minPos := W.L_nonneg
      unfold DMC.L
      nlinarith
    have hceil : (n : ℝ) * W.L ≤ (Nat.ceil ((n : ℝ) * W.L) : ℝ) := Nat.le_ceil _
    have hfl : Nat.floor (-Real.log (mult i)) ≤ Nat.ceil ((n : ℝ) * W.L) :=
      Nat.floor_le_of_le (hneg.trans hceil)
    omega
  let binOf : Fin M → Fin Nbins := fun i =>
    if h : Nat.floor (-Real.log (mult i)) < Nbins then ⟨Nat.floor (-Real.log (mult i)), h⟩
    else ⟨0, by omega⟩
  let binSet : Fin Nbins → Finset (Fin M) := fun b => Salive.filter (fun i => binOf i = b)
  let nonEmptyBins : Finset (Fin Nbins) := Finset.univ.filter (fun b => (binSet b).Nonempty)
  have hne_bins : nonEmptyBins.Nonempty := by
    obtain ⟨i0, hi0⟩ := hSalive_ne
    exact ⟨binOf i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i0, Finset.mem_filter.mpr ⟨hi0, rfl⟩⟩⟩⟩
  let minMove : (b : Fin Nbins) → (binSet b).Nonempty → ℝ := fun b hb =>
    (binSet b).inf' hb (fun i => Real.log (mult i) / (n : ℝ))
  let binWeight : Fin Nbins → ℝ := fun b =>
    if hb : (binSet b).Nonempty then
      ((binSet b).card : ℝ) * Real.exp (1 / q) * Real.exp ((n : ℝ) * minMove b hb / q)
    else 0
  -- Each bin sum is bounded by `binWeight b`.
  have hbin_sum_le : ∀ b : Fin Nbins,
      ∑ i ∈ binSet b, (mult i) ^ (1 / q) ≤ binWeight b := by
    intro b
    by_cases hb : (binSet b).Nonempty
    · dsimp [binWeight]; simp only [hb, ↓reduceDIte]
      have hterm : ∀ i ∈ binSet b,
          (mult i) ^ (1 / q) ≤ Real.exp (1 / q) * Real.exp ((n : ℝ) * minMove b hb / q) := by
        intro i hi
        have hi_al : i ∈ Salive := (Finset.mem_filter.mp hi).1
        have hi_b : binOf i = b := (Finset.mem_filter.mp hi).2
        have hmp : 0 < mult i := (Finset.mem_filter.mp hi_al).2
        have hm1 : mult i ≤ 1 := hmult_le i (Finset.mem_filter.mp hi_al).1
        obtain ⟨i_min, hi_min_mem, hi_min_eq⟩ := Finset.exists_mem_eq_inf' hb (fun j => Real.log (mult j) / (n : ℝ))
        have hi_min_al : i_min ∈ Salive := (Finset.mem_filter.mp hi_min_mem).1
        have hi_min_b : binOf i_min = b := (Finset.mem_filter.mp hi_min_mem).2
        have hfl_i : Nat.floor (-Real.log (mult i)) = b.1 := by
          have := congrArg Fin.val hi_b
          dsimp [binOf] at this
          simpa [hbin_lt i hi_al] using this
        have hfl_min : Nat.floor (-Real.log (mult i_min)) = b.1 := by
          have := congrArg Fin.val hi_min_b
          dsimp [binOf] at this
          simpa [hbin_lt i_min hi_min_al] using this
        have h1 : (b.1 : ℝ) ≤ -Real.log (mult i) := by
          rw [← hfl_i]; exact Nat.floor_le (neg_nonneg.mpr (Real.log_nonpos hmp.le hm1))
        have h2 : -Real.log (mult i_min) < (b.1 : ℝ) + 1 := by
          rw [← hfl_min]; exact Nat.lt_floor_add_one _
        have hmin_eq : minMove b hb = Real.log (mult i_min) / (n : ℝ) := hi_min_eq
        have hlog_le : Real.log (mult i) ≤ (n : ℝ) * minMove b hb + 1 := by
          rw [hmin_eq, mul_div_cancel₀ _ hnR.ne']; linarith
        rw [Real.rpow_def_of_pos hmp, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hrhs : 1 / q + (n : ℝ) * minMove b hb / q = ((n : ℝ) * minMove b hb + 1) / q := by ring
        rw [hrhs, mul_one_div]
        exact div_le_div_of_nonneg_right hlog_le hqp.le
      calc ∑ i ∈ binSet b, (mult i) ^ (1 / q)
          ≤ ∑ _i ∈ binSet b, (Real.exp (1 / q) * Real.exp ((n : ℝ) * minMove b hb / q)) :=
            Finset.sum_le_sum hterm
        _ = ((binSet b).card : ℝ) * Real.exp (1 / q) * Real.exp ((n : ℝ) * minMove b hb / q) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    · have hemp : binSet b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb
      simp [binWeight, hemp]
  -- Pick the bin maximizing `binWeight`.
  obtain ⟨bstar, hbstar_mem, hbstar_max⟩ := Finset.exists_max_image nonEmptyBins binWeight hne_bins
  have hbstar_ne : (binSet bstar).Nonempty := (Finset.mem_filter.mp hbstar_mem).2
  let k' : ℕ := (binSet bstar).card
  have hk'1 : 1 ≤ k' := hbstar_ne.card_pos
  have hk'_le_k : k' ≤ k := by
    have hsub : binSet bstar ⊆ S :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    exact (Finset.card_le_card hsub).trans hScard.le
  have hk'M : k' ≤ M := hk'_le_k.trans hkM
  let c : ℝ := minMove bstar hbstar_ne
  -- Bounds on `c`: `-W.L * (segSteps / n) ≤ c ≤ 0`.
  have hc_bounds : -W.L * ((segSteps : ℝ) / (n : ℝ)) ≤ c ∧ c ≤ 0 := by
    obtain ⟨i_min, hi_min, hc_eq⟩ := Finset.exists_mem_eq_inf' hbstar_ne (fun i => Real.log (mult i) / (n : ℝ))
    have hi_al : i_min ∈ Salive := (Finset.mem_filter.mp hi_min).1
    have hiS : i_min ∈ S := (Finset.mem_filter.mp hi_al).1
    have hmp : 0 < mult i_min := (Finset.mem_filter.mp hi_al).2
    have hm1 : mult i_min ≤ 1 := hmult_le i_min hiS
    have hc_val : c = Real.log (mult i_min) / (n : ℝ) := hc_eq
    constructor
    · rw [hc_val]
      have hlog := Real.log_le_log (pow_pos W.minPos_pos segSteps) (hmult_lo i_min hiS hmp)
      rw [Real.log_pow] at hlog
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hnR]
      unfold DMC.L; linarith
    · rw [hc_val]
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hmp.le hm1) hnR.le
  -- Real weight lower bound: every `i ∈ binSet bstar` has `w1 i ≥ rankWeight w0 k * exp(n * c) > 0`.
  have hw0_pos : 0 < rankWeight w0 k hk1 hkM := by
    have hmem : rankIdx w0 k hk1 hkM ∈ topSet w0 k := by
      unfold topSet rankIdx
      refine Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    exact (hw1_eq _ hmem).1
  have hge_bin : ∀ i ∈ binSet bstar, rankWeight w0 k hk1 hkM * Real.exp ((n : ℝ) * c) ≤ w1 i := by
    intro i hi
    have hi_al : i ∈ Salive := (Finset.mem_filter.mp hi).1
    have hiS : i ∈ S := (Finset.mem_filter.mp hi_al).1
    have hmp : 0 < mult i := (Finset.mem_filter.mp hi_al).2
    have hw0_ge : rankWeight w0 k hk1 hkM ≤ w0 i := weight_ge_rankWeight_of_mem_topSet w0 hk1 hkM hiS
    have hc_le : c ≤ Real.log (mult i) / (n : ℝ) := Finset.inf'_le _ hi
    have hmult_ge : Real.exp ((n : ℝ) * c) ≤ mult i := by
      rw [← Real.exp_log hmp]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hc_le hnR.le
      rwa [mul_div_cancel₀ _ hnR.ne'] at this
    rw [(hw1_eq i hiS).2]
    exact mul_le_mul hw0_ge hmult_ge (Real.exp_pos _).le (hw1_eq i hiS).1.le
  have hrw1_ge : rankWeight w0 k hk1 hkM * Real.exp ((n : ℝ) * c) ≤ rankWeight w1 k' hk'1 hk'M :=
    rankWeight_ge_of_card_ge w1 hk'1 hk'M le_rfl hge_bin
  have hrw1_pos : 0 < rankWeight w1 k' hk'1 hk'M :=
    lt_of_lt_of_le (mul_pos hw0_pos (Real.exp_pos _)) hrw1_ge
  have hscore_ge : rankScore n w0 k hk1 hkM + c ≤ rankScore n w1 k' hk'1 hk'M := by
    have hlog := Real.log_le_log (mul_pos hw0_pos (Real.exp_pos _)) hrw1_ge
    rw [Real.log_mul hw0_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    unfold rankScore realScore
    have hdiv := div_le_div_of_nonneg_right hlog hnR.le
    rw [add_div, mul_div_cancel_left₀ _ hnR.ne'] at hdiv
    exact hdiv
  -- Total sum bound: `∑_{i ∈ S} mult_i^{1/q} ≤ Nbins * binWeight bstar`.
  have hZ_eq_alive : ∑ i ∈ S, (mult i) ^ (1 / q) = ∑ i ∈ Salive, (mult i) ^ (1 / q) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    simp only [Finset.mem_filter, not_and, not_lt] at hnot
    have hm0 : mult i = 0 := le_antisymm (hnot hi) (hmult_nn i hi)
    rw [hm0, Real.zero_rpow hqinv.ne']
  have hZ_le : ∑ i ∈ S, (mult i) ^ (1 / q) ≤ (Nbins : ℝ) * binWeight bstar := by
    rw [hZ_eq_alive, ← Finset.sum_fiberwise_of_maps_to (g := binOf) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    calc ∑ b : Fin Nbins, ∑ i ∈ binSet b, (mult i) ^ (1 / q)
        ≤ ∑ b : Fin Nbins, binWeight b := Finset.sum_le_sum (fun b _ => hbin_sum_le b)
      _ ≤ ∑ _b : Fin Nbins, binWeight bstar := by
          apply Finset.sum_le_sum; intro b _
          by_cases hb : (binSet b).Nonempty
          · exact hbstar_max b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
          · have h0 : binWeight b = 0 := by simp [binWeight, hb]
            rw [h0]; dsimp [binWeight]; simp only [hbstar_ne, ↓reduceDIte]; positivity
      _ = (Nbins : ℝ) * binWeight bstar := by simp
  have hbw_eq : binWeight bstar = (k' : ℝ) * Real.exp (1 / q) * Real.exp ((n : ℝ) * c / q) := by
    dsimp [binWeight, k', c]; simp only [hbstar_ne, ↓reduceDIte]
  have hk'pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (show 0 < k' by omega)
  have hNbpos : (0 : ℝ) < (Nbins : ℝ) := by exact_mod_cast (show 0 < Nbins by omega)
  -- Take `(q / n) * log (· / k)` to finish Eq. (2).
  have hB_le : B_q n q S mult ≤
      c - q * (Real.log (k : ℝ) / (n : ℝ) - Real.log (k' : ℝ) / (n : ℝ)) + epsBin p n := by
    have hdiv_le : (∑ i ∈ S, (mult i) ^ (1 / q)) / (k : ℝ) ≤
        ((Nbins : ℝ) * (k' : ℝ) / (k : ℝ)) * Real.exp (1 / q) * Real.exp ((n : ℝ) * c / q) := by
      have h1 := div_le_div_of_nonneg_right hZ_le hSpos.le
      rw [hbw_eq] at h1
      linarith [show (Nbins : ℝ) * ((k' : ℝ) * Real.exp (1 / q) * Real.exp ((n : ℝ) * c / q)) / (k : ℝ) =
        ((Nbins : ℝ) * (k' : ℝ) / (k : ℝ)) * Real.exp (1 / q) * Real.exp ((n : ℝ) * c / q) by ring]
    have hlog := Real.log_le_log (div_pos hZpos hSpos) hdiv_le
    rw [Real.log_mul (mul_pos (div_pos (mul_pos hNbpos hk'pos) hSpos) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (div_pos (mul_pos hNbpos hk'pos) hSpos).ne' (Real.exp_pos _).ne',
      Real.log_div (mul_pos hNbpos hk'pos).ne' hSpos.ne',
      Real.log_mul hNbpos.ne' hk'pos.ne', Real.log_exp, Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hqp.le hnR.le)
    have hrhs_simp : (q / (n : ℝ)) *
        (Real.log (Nbins : ℝ) + Real.log (k' : ℝ) - Real.log (k : ℝ) + 1 / q + (n : ℝ) * c / q) =
        c - q * (Real.log (k : ℝ) / (n : ℝ) - Real.log (k' : ℝ) / (n : ℝ)) +
          (1 + q * Real.log (Nbins : ℝ)) / (n : ℝ) := by
      field_simp [hqp.ne', hnR.ne']; ring
    rw [hrhs_simp] at hmul
    have hlogNb : Real.log (Nbins : ℝ) ≤ Real.log ((Nat.ceil ((n : ℝ) * W.L) + 3 : ℕ) : ℝ) :=
      Real.log_le_log hNbpos (by exact_mod_cast hNbins_le)
    have hlogNb_nn : 0 ≤ Real.log ((Nat.ceil ((n : ℝ) * W.L) + 3 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nat.ceil ((n : ℝ) * W.L) + 3 by omega))
    have heps : (1 + q * Real.log (Nbins : ℝ)) / (n : ℝ) ≤ epsBin p n := by
      unfold epsBin
      apply div_le_div_of_nonneg_right _ hnR.le
      have h1 := mul_le_mul_of_nonneg_left hlogNb hqp.le
      have h2 := mul_le_mul_of_nonneg_right hqP hlogNb_nn
      linarith
    unfold B_q
    rw [hScard]
    linarith
  exact ⟨⟨k', hk'1, hk'M, c⟩, hk'_le_k, hrw1_pos, hscore_ge, hc_bounds.1, hc_bounds.2, by linarith⟩

/-- Deterministic selector for DH §2 alive binning. -/
noncomputable def chooseBinResult {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M : ℕ} (hn : 0 < n)
    {q : ℝ} (hq1 : 1 ≤ q) (hqP : q ≤ p.P)
    (w0 w1 mult : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ i ∈ topSet w0 k, 0 ≤ mult i)
    (hmult_le : ∀ i ∈ topSet w0 k, mult i ≤ 1)
    (hw1_eq : ∀ i ∈ topSet w0 k, 0 < w0 i ∧ w1 i = w0 i * mult i)
    (hmult_lo : ∀ i ∈ topSet w0 k, 0 < mult i → W.minPos ^ segSteps ≤ mult i)
    (hZpos : 0 < ∑ i ∈ topSet w0 k, (mult i) ^ (1 / q)) : BinResult M :=
  Classical.choose (exists_alive_binning p hn hq1 hqP w0 w1 mult hk1 hkM segSteps hseg_le
    hmult_nn hmult_le hw1_eq hmult_lo hZpos)

lemma chooseBinResult_spec {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M : ℕ} (hn : 0 < n)
    {q : ℝ} (hq1 : 1 ≤ q) (hqP : q ≤ p.P)
    (w0 w1 mult : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ i ∈ topSet w0 k, 0 ≤ mult i)
    (hmult_le : ∀ i ∈ topSet w0 k, mult i ≤ 1)
    (hw1_eq : ∀ i ∈ topSet w0 k, 0 < w0 i ∧ w1 i = w0 i * mult i)
    (hmult_lo : ∀ i ∈ topSet w0 k, 0 < mult i → W.minPos ^ segSteps ≤ mult i)
    (hZpos : 0 < ∑ i ∈ topSet w0 k, (mult i) ^ (1 / q)) :
    let res := chooseBinResult p hn hq1 hqP w0 w1 mult hk1 hkM segSteps hseg_le
      hmult_nn hmult_le hw1_eq hmult_lo hZpos
    res.k' ≤ k ∧
    0 < rankWeight w1 res.k' res.hk'1 res.hk'M ∧
    rankScore n w0 k hk1 hkM + res.c ≤ rankScore n w1 res.k' res.hk'1 res.hk'M ∧
    -W.L * ((segSteps : ℝ) / (n : ℝ)) ≤ res.c ∧ res.c ≤ 0 ∧
    B_q n q (topSet w0 k) mult - epsBin p n ≤
      res.c - q * (Real.log (k : ℝ) / (n : ℝ) - Real.log (res.k' : ℝ) / (n : ℝ)) :=
  Classical.choose_spec (exists_alive_binning p hn hq1 hqP w0 w1 mult hk1 hkM segSteps hseg_le
    hmult_nn hmult_le hw1_eq hmult_lo hZpos)

/-- Under `LargeN`, DH §2 Eq. (2) implies `r' ≥ 3σ/4`, `k' ≥ T ≥ 2K`, and all top-`T` messages
    are strictly alive with average score `≥ Y_{(k)} + c`. -/
lemma binResult_largeN_consequences {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    (hLN : LargeN W R p n M T) {q : ℝ} (hq1 : 1 ≤ q)
    {w0 w1 mult : Fin M → ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (hr : p.σ ≤ Real.log (k : ℝ) / (n : ℝ))
    (hB : -p.J * p.H ≤ B_q n q (topSet w0 k) mult)
    (res : BinResult M)
    (hk'_le : res.k' ≤ k)
    (hrw_pos : 0 < rankWeight w1 res.k' res.hk'1 res.hk'M)
    (hscore : rankScore n w0 k hk1 hkM + res.c ≤ rankScore n w1 res.k' res.hk'1 res.hk'M)
    (hc0 : res.c ≤ 0)
    (hEq2 : B_q n q (topSet w0 k) mult - epsBin p n ≤
      res.c - q * (Real.log (k : ℝ) / (n : ℝ) - Real.log (res.k' : ℝ) / (n : ℝ))) :
    3 * p.σ / 4 ≤ Real.log (res.k' : ℝ) / (n : ℝ) ∧
    T ≤ res.k' ∧
    2 * p.K ≤ res.k' ∧
    (∀ i ∈ topSet w1 T, 0 < w1 i) ∧
    rankScore n w0 k hk1 hkM + res.c ≤ avgTopScore n w1 T ∧
    (∀ i ∈ topSet w1 (2 * p.K), 0 < w1 i ∧ rankScore n w0 k hk1 hkM + res.c ≤ realScore n w1 i) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hLN.hn
  have hk'pos : (0 : ℝ) < (res.k' : ℝ) := by exact_mod_cast (show 0 < res.k' by have := res.hk'1; omega)
  have hΔ_nn : 0 ≤ Real.log (k : ℝ) / (n : ℝ) - Real.log (res.k' : ℝ) / (n : ℝ) := by
    have h1 : Real.log (res.k' : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log hk'pos (by exact_mod_cast hk'_le)
    have h2 := div_le_div_of_nonneg_right h1 hnR.le
    linarith
  have hqΔ : q * (Real.log (k : ℝ) / (n : ℝ) - Real.log (res.k' : ℝ) / (n : ℝ)) ≤ p.J * p.H + epsBin p n := by
    linarith
  have hΔ_le : Real.log (k : ℝ) / (n : ℝ) - Real.log (res.k' : ℝ) / (n : ℝ) ≤ p.J * p.H + epsBin p n := by
    have h1 : 1 * (Real.log (k : ℝ) / (n : ℝ) - Real.log (res.k' : ℝ) / (n : ℝ)) ≤
        q * (Real.log (k : ℝ) / (n : ℝ) - Real.log (res.k' : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hq1 hΔ_nn
    linarith
  have hr' : 3 * p.σ / 4 ≤ Real.log (res.k' : ℝ) / (n : ℝ) := by linarith [hLN.hbin]
  have hT_le_k' : T ≤ res.k' := by
    have hlog_ge : (n : ℝ) * (3 * p.σ / 4) ≤ Real.log (res.k' : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hr' hnR.le
      rwa [mul_div_cancel₀ _ hnR.ne'] at h1
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log hk'pos] at hexp
    have hTR : (T : ℝ) ≤ (res.k' : ℝ) := hLN.hT_exp.trans hexp
    exact_mod_cast hTR
  have h2K_le_k' : 2 * p.K ≤ res.k' := hLN.hT_ge.trans hT_le_k'
  have htop_le : ∀ {m : ℕ} (hm1 : 1 ≤ m) (hmk' : m ≤ res.k') (i : Fin M),
      i ∈ topSet w1 m → 0 < w1 i ∧ rankScore n w0 k hk1 hkM + res.c ≤ realScore n w1 i := by
    intro m hm1 hmk' i hi
    have hge_rw : rankWeight w1 res.k' res.hk'1 res.hk'M ≤ w1 i :=
      (rankWeight_anti w1 hm1 hmk' res.hk'M).trans
        (weight_ge_rankWeight_of_mem_topSet w1 hm1 (hmk'.trans res.hk'M) hi)
    have hipos : 0 < w1 i := lt_of_lt_of_le hrw_pos hge_rw
    have hsc : rankScore n w1 res.k' res.hk'1 res.hk'M ≤ realScore n w1 i := by
      unfold rankScore realScore
      exact div_le_div_of_nonneg_right (Real.log_le_log hrw_pos hge_rw) hnR.le
    exact ⟨hipos, hscore.trans hsc⟩
  have havg_ge : rankScore n w0 k hk1 hkM + res.c ≤ avgTopScore n w1 T := by
    unfold avgTopScore
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hLN.hT1
    rw [le_div_iff₀ hTpos]
    calc (rankScore n w0 k hk1 hkM + res.c) * (T : ℝ)
        = ∑ _i ∈ topSet w1 T, (rankScore n w0 k hk1 hkM + res.c) := by
          rw [Finset.sum_const, card_topSet w1 hLN.hT_le, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ topSet w1 T, realScore n w1 i :=
          Finset.sum_le_sum (fun i hi => (htop_le hLN.hT1 hT_le_k' i hi).2)
  exact ⟨hr', hT_le_k', h2K_le_k',
    fun i hi => (htop_le hLN.hT1 hT_le_k' i hi).1,
    havg_ge,
    fun i hi => htop_le (by have := p.K_pos; omega) h2K_le_k' i hi⟩

/-- Top-`k` sum optimality: for any subset `S` of cardinality `k ≤ M` whose weights are positive,
    `∑_{i ∈ S} realScore n w i ≤ ∑_{i ∈ topSet w k} realScore n w i`. -/
lemma sum_realScore_le_topSet {n M k : ℕ} (w : Fin M → ℝ) (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (S : Finset (Fin M)) (hScard : S.card = k) (hSpos : ∀ i ∈ S, 0 < w i) :
    ∑ i ∈ S, realScore n w i ≤ ∑ i ∈ topSet w k, realScore n w i := by
  classical
  have hSmin : ∃ i0 ∈ S, ∀ j ∈ S, w i0 ≤ w j :=
    Finset.exists_min_image S w (Finset.card_pos.mp (by omega))
  obtain ⟨i0, hi0, hi0_min⟩ := hSmin
  have hrw_pos : 0 < rankWeight w k hk1 hkM :=
    lt_of_lt_of_le (hSpos i0 hi0) (rankWeight_ge_of_card_ge w hk1 hkM hScard.symm.le hi0_min)
  let A := S ∩ topSet w k
  let B := S \ topSet w k
  let C := topSet w k \ S
  have hBcard : B.card = C.card := by
    have h1 := Finset.card_sdiff_add_card_inter S (topSet w k)
    have h2 := Finset.card_sdiff_add_card_inter (topSet w k) S
    rw [Finset.inter_comm] at h2
    have htcard : (topSet w k).card = k := card_topSet w hkM
    dsimp [B, C]
    omega
  have hS_split : ∑ i ∈ S, realScore n w i = (∑ i ∈ B, realScore n w i) + ∑ i ∈ A, realScore n w i := by
    have hdisj : Disjoint B A := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    rw [← Finset.sum_union hdisj]
    congr 1; exact (Finset.sdiff_union_inter S (topSet w k)).symm
  have hT_split : ∑ i ∈ topSet w k, realScore n w i =
      (∑ i ∈ C, realScore n w i) + ∑ i ∈ A, realScore n w i := by
    have hdisj : Disjoint C A := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
    rw [← Finset.sum_union hdisj]
    congr 1; dsimp [C, A]; rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter (topSet w k) S).symm
  have hB_le : ∀ i ∈ B, realScore n w i ≤ rankScore n w k hk1 hkM := by
    intro i hi
    have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
    have hiNot : i ∉ topSet w k := (Finset.mem_sdiff.mp hi).2
    have hpos_ge : k ≤ ((descPerm w).symm i).1 := by
      by_contra hlt
      push Not at hlt
      apply hiNot
      unfold topSet
      refine Finset.mem_image.mpr ⟨(descPerm w).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Equiv.apply_symm_apply _ _⟩
    have hw_le : w i ≤ rankWeight w k hk1 hkM := by
      have h1 := descPerm_antitone w (show (⟨k - 1, by omega⟩ : Fin M) ≤ (descPerm w).symm i by
        simp only [Fin.le_def]; omega)
      simpa [Function.comp, rankWeight, rankIdx] using h1
    unfold rankScore realScore
    exact div_le_div_of_nonneg_right (Real.log_le_log (hSpos i hiS) hw_le) (Nat.cast_nonneg n)
  have hC_ge : ∀ i ∈ C, rankScore n w k hk1 hkM ≤ realScore n w i := by
    intro i hi
    have hiT : i ∈ topSet w k := (Finset.mem_sdiff.mp hi).1
    have hw_ge : rankWeight w k hk1 hkM ≤ w i := weight_ge_rankWeight_of_mem_topSet w hk1 hkM hiT
    unfold rankScore realScore
    exact div_le_div_of_nonneg_right (Real.log_le_log hrw_pos hw_ge) (Nat.cast_nonneg n)
  have hBC : ∑ i ∈ B, realScore n w i ≤ ∑ i ∈ C, realScore n w i := by
    calc ∑ i ∈ B, realScore n w i
        ≤ ∑ _i ∈ B, rankScore n w k hk1 hkM := Finset.sum_le_sum hB_le
      _ = (B.card : ℝ) * rankScore n w k hk1 hkM := by simp
      _ = (C.card : ℝ) * rankScore n w k hk1 hkM := by rw [hBcard]
      _ = ∑ _i ∈ C, rankScore n w k hk1 hkM := by simp
      _ ≤ ∑ i ∈ C, realScore n w i := Finset.sum_le_sum hC_ge
  linarith

/-- DH §4 bullet 1 helper: if all `i ∈ topSet w0 T` remain strictly alive in `w1 = w0 * mult`,
    then all `topSet w1 T` are strictly alive and `avgTopScore w1 T ≥ avgTopScore w0 T + B_avg`. -/
lemma avgTopScore_ge_add_B_avg {n M T : ℕ} (hT1 : 1 ≤ T) (hTM : T ≤ M)
    (w0 w1 mult : Fin M → ℝ)
    (hw0_pos : ∀ i ∈ topSet w0 T, 0 < w0 i)
    (hmult_pos : ∀ i ∈ topSet w0 T, 0 < mult i)
    (hw1_eq : ∀ i ∈ topSet w0 T, w1 i = w0 i * mult i) :
    (∀ i ∈ topSet w1 T, 0 < w1 i) ∧
    avgTopScore n w0 T + B_avg n (topSet w0 T) mult ≤ avgTopScore n w1 T := by
  have hSpos : ∀ i ∈ topSet w0 T, 0 < w1 i := fun i hi => by
    rw [hw1_eq i hi]; exact mul_pos (hw0_pos i hi) (hmult_pos i hi)
  have hScard : (topSet w0 T).card = T := card_topSet w0 hTM
  obtain ⟨i0, hi0, hi0_min⟩ := Finset.exists_min_image (topSet w0 T) w1
    (Finset.card_pos.mp (by omega))
  have hrw_pos : 0 < rankWeight w1 T hT1 hTM :=
    lt_of_lt_of_le (hSpos i0 hi0) (rankWeight_ge_of_card_ge w1 hT1 hTM hScard.symm.le hi0_min)
  refine ⟨fun i hi => lt_of_lt_of_le hrw_pos (weight_ge_rankWeight_of_mem_topSet w1 hT1 hTM hi), ?_⟩
  have hsum := sum_realScore_le_topSet (n := n) w1 hT1 hTM (topSet w0 T) hScard hSpos
  have hdecomp : ∑ i ∈ topSet w0 T, realScore n w1 i =
      (∑ i ∈ topSet w0 T, realScore n w0 i) + ∑ i ∈ topSet w0 T, Real.log (mult i) / (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    unfold realScore
    rw [hw1_eq i hi, Real.log_mul (hw0_pos i hi).ne' (hmult_pos i hi).ne', add_div]
  unfold avgTopScore B_avg
  rw [hScard]
  have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg T)
  rw [hdecomp, add_div] at hdiv
  exact hdiv

/-- DH §4 bullet 4 helper: if `2K ≤ T ≤ M` and every `i ∈ topSet w T` has `W.minPos^n ≤ w i ≤ 1`,
    then `avgTopScore n w T - 2 * K * W.L / T ≤ realScore n w i` for every `i ∈ topSet w (2 * K)`. -/
lemma realScore_top2K_ge_avgTopScore_sub {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M T K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) (h2KT : 2 * K ≤ T) (hTM : T ≤ M)
    (w : Fin M → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_le1 : ∀ i, w i ≤ 1)
    (hw_lo : ∀ i ∈ topSet w T, W.minPos ^ n ≤ w i) :
    ∀ i ∈ topSet w (2 * K),
      avgTopScore n w T - 2 * (K : ℝ) * W.L / (T : ℝ) ≤ realScore n w i := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have h2K1 : 1 ≤ 2 * K := by omega
  have h2KM : 2 * K ≤ M := h2KT.trans hTM
  have h2K_mem : rankIdx w (2 * K) h2K1 h2KM ∈ topSet w T := by
    unfold topSet rankIdx
    refine Finset.mem_image.mpr ⟨⟨2 * K - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  have hrw_lo : W.minPos ^ n ≤ rankWeight w (2 * K) h2K1 h2KM := hw_lo _ h2K_mem
  have hrw_pos : 0 < rankWeight w (2 * K) h2K1 h2KM :=
    lt_of_lt_of_le (pow_pos W.minPos_pos n) hrw_lo
  have hsc2K_lo : -W.L ≤ rankScore n w (2 * K) h2K1 h2KM := by
    have hlog := Real.log_le_log (pow_pos W.minPos_pos n) hrw_lo
    rw [Real.log_pow] at hlog
    unfold rankScore realScore DMC.L
    have hdiv := div_le_div_of_nonneg_right hlog hnR.le
    rw [mul_div_cancel_left₀ _ hnR.ne'] at hdiv
    unfold rankWeight at hdiv
    linarith
  -- Split `topSet w T` into ranks `< 2K - 1` (at most `2K` elements, score `≤ 0`) and ranks `≥ 2K - 1` (`≤ Y_{(2K)}`).
  let A : Finset (Fin M) := (Finset.univ.filter (fun r : Fin M => r.1 < 2 * K - 1)).image (descPerm w)
  let B : Finset (Fin M) := (Finset.univ.filter (fun r : Fin M => 2 * K - 1 ≤ r.1 ∧ r.1 < T)).image (descPerm w)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp hxB
    have h1 := (Finset.mem_filter.mp hr₁).2
    have h2 := (Finset.mem_filter.mp hr₂).2
    have hr_eq : r₁ = r₂ := (descPerm w).injective heq.symm
    subst hr_eq; omega
  have hAB_union : A ∪ B = topSet w T := by
    ext x; simp only [A, B, topSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact ⟨r, by omega, rfl⟩
      · exact ⟨r, hr.2, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      by_cases hlt : r.1 < 2 * K - 1
      · exact Or.inl ⟨r, hlt, rfl⟩
      · exact Or.inr ⟨r, ⟨by omega, hr⟩, rfl⟩
  have hAcard : A.card = 2 * K - 1 := card_topSet w (by omega)
  have hBcard : B.card = T - (2 * K - 1) := by
    have hu := Finset.card_union_of_disjoint hAB_disj
    rw [hAB_union, card_topSet w hTM, hAcard] at hu
    omega
  have hsumA : ∑ j ∈ A, realScore n w j ≤ 0 :=
    Finset.sum_nonpos (fun j _ => realScore_le_zero hw_nn hw_le1 j)
  have hsumB : ∑ j ∈ B, realScore n w j ≤ (B.card : ℝ) * rankScore n w (2 * K) h2K1 h2KM := by
    calc ∑ j ∈ B, realScore n w j
        ≤ ∑ _j ∈ B, rankScore n w (2 * K) h2K1 h2KM := by
          apply Finset.sum_le_sum; intro j hj
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
          have hr_ge : 2 * K - 1 ≤ r.1 := (Finset.mem_filter.mp hr).2.1
          have hr_lt : r.1 < T := (Finset.mem_filter.mp hr).2.2
          have hj_mem : descPerm w r ∈ topSet w T :=
            Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩, rfl⟩
          have hj_pos : 0 < w (descPerm w r) := lt_of_lt_of_le (pow_pos W.minPos_pos n) (hw_lo _ hj_mem)
          have hw_le : w (descPerm w r) ≤ rankWeight w (2 * K) h2K1 h2KM :=
            descPerm_antitone w (show (⟨2 * K - 1, by omega⟩ : Fin M) ≤ r by simp only [Fin.le_def]; exact hr_ge)
          unfold rankScore realScore
          exact div_le_div_of_nonneg_right (Real.log_le_log hj_pos hw_le) hnR.le
      _ = (B.card : ℝ) * rankScore n w (2 * K) h2K1 h2KM := by simp
  have havg_le : avgTopScore n w T - 2 * (K : ℝ) * W.L / (T : ℝ) ≤ rankScore n w (2 * K) h2K1 h2KM := by
    unfold avgTopScore
    rw [← hAB_union, Finset.sum_union hAB_disj]
    have hBcast : (B.card : ℝ) = (T : ℝ) - ((2 * K - 1 : ℕ) : ℝ) := by
      rw [hBcard, Nat.cast_sub (by omega)]
    have h2K_cast : ((2 * K - 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
      have : (2 * K - 1 : ℕ) ≤ 2 * K := Nat.sub_le _ _
      exact_mod_cast this
    have hsc_np : rankScore n w (2 * K) h2K1 h2KM ≤ 0 := realScore_le_zero hw_nn hw_le1 _
    have htot : (∑ j ∈ A, realScore n w j) + (∑ j ∈ B, realScore n w j) ≤
        (T : ℝ) * rankScore n w (2 * K) h2K1 h2KM + 2 * (K : ℝ) * W.L := by
      have h1 : -(((2 * K - 1 : ℕ) : ℝ) * rankScore n w (2 * K) h2K1 h2KM) ≤ 2 * (K : ℝ) * W.L := by
        nlinarith [W.L_nonneg]
      rw [hBcast] at hsumB
      linarith
    have hdiv := div_le_div_of_nonneg_right htot hTpos.le
    have hrhs : ((T : ℝ) * rankScore n w (2 * K) h2K1 h2KM + 2 * (K : ℝ) * W.L) / (T : ℝ) =
        rankScore n w (2 * K) h2K1 h2KM + 2 * (K : ℝ) * W.L / (T : ℝ) := by
      rw [add_div, mul_div_cancel_left₀ _ hTpos.ne']
    linarith
  intro i hi
  have hi_ge : rankWeight w (2 * K) h2K1 h2KM ≤ w i :=
    weight_ge_rankWeight_of_mem_topSet w h2K1 h2KM hi
  have hsc_ge : rankScore n w (2 * K) h2K1 h2KM ≤ realScore n w i := by
    unfold rankScore realScore
    exact div_le_div_of_nonneg_right (Real.log_le_log hrw_pos hi_ge) hnR.le
  exact havg_le.trans hsc_ge

/-! ### 4. Segment-End Re-Matching (`endSegmentRematch`, DH §2) and `MaxStrategy` Execution -/

/-- Bundled fixed context for one coupled dual-clock experiment at blocklength `n` and encoder `enc`. -/
structure CoupledCtx (X Y : Type*) [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] where
  W : DMC X Y
  hpi : W.PairwiseIntersecting
  R : ℝ
  p : TrackBParams W R
  n : ℕ
  M : ℕ
  T : ℕ
  hLN : LargeN W R p n M T
  enc : FeedbackEncoder X Y n M
  strat0 : TrackA.MaxStrategy (W.smooth p.A p.A_nonneg) p.K
    (List.replicate n (1 / (n : ℝ))) (TrackA.initState p.K p.K_pos R p.hR)
  hstrat0 : ∀ minStrat,
    TrackA.V_KD (W.smooth p.A p.A_nonneg) p.K n p.K_pos R p.hR - 1 / (n : ℝ) ≤
      TrackA.realizedPayoff strat0 minStrat

/-- Real likelihood vector at real clock `j ≤ n` along output prefix `yPref`. -/
noncomputable def realWeights {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (j : ℕ) (hj : j ≤ ctx.n) (yPref : Fin j → Y) : Fin ctx.M → ℝ :=
  fun m => prefixProb ctx.W ctx.enc m j hj yPref

/-- Survival invariant required at segment end to execute DH §2 re-matching. -/
def SegEndSurvival {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ}
    (st0 st1 : TrackA.GameState p.K) (w0 w1 mult : Fin M → ℝ)
    (b0 : BinnedMatch p n M T st0 w0) (anc : Fin st1.recs.length → Fin st0.recs.length) : Prop :=
  ∀ i ∈ activeIndices p.C st1,
    match st0.recs[anc i], b0.binned.ref (anc i) with
    | .cloud _ _, .cloud (.rank k hk1 hkM) =>
        let q := b0.priceOf (b0.slotOf (anc i))
        0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / q) ∧
        -p.J * p.H ≤ B_q n q (topSet w0 k) mult
    | .cloud _ _, .cloud .avg =>
        ∀ m ∈ topSet w0 T, 0 < w1 m
    | .atom _, .atom (.rank k hk1 hkM) =>
        0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / (1 : ℝ)) ∧
        -p.J * p.H ≤ B_q n 1 (topSet w0 k) mult
    | .atom _, .atom (.direct msg) =>
        0 < w1 msg
    | _, _ => False

/-- Per-record DH §2 segment-end binning outcome for active descendants of rank references. -/
noncomputable def segEndBinOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    (hLN : LargeN W R p n M T)
    {st0 st1 : TrackA.GameState p.K} {w0 w1 mult : Fin M → ℝ}
    {b0 : BinnedMatch p n M T st0 w0} {anc : Fin st1.recs.length → Fin st0.recs.length}
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ m, 0 ≤ mult m) (hmult_le : ∀ m, mult m ≤ 1)
    (hw1_eq : ∀ m, w1 m = w0 m * mult m)
    (hmult_lo : ∀ m, 0 < mult m → W.minPos ^ segSteps ≤ mult m)
    (hanc_score : ∀ i, (st1.recs[i]).score ≤ (st0.recs[anc i]).score)
    (hsurv : SegEndSurvival p st0 st1 w0 w1 mult b0 anc)
    (i : Fin st1.recs.length) : Option (BinResult M) :=
  letI := Classical.dec
  if hi : i ∈ activeIndices p.C st1 then
    match hgu : st0.recs[anc i], hru : b0.binned.ref (anc i) with
    | .cloud _ _, .cloud (.rank k hk1 hkM) =>
      have hu_act : anc i ∈ activeIndices p.C st0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (hanc_score i)⟩
      have hvu := b0.binned.valid (anc i) hu_act
      have hsi := hsurv i hi
      have hvu' : 0 < rankWeight w0 k hk1 hkM ∧ p.σ ≤ Real.log (k : ℝ) / (n : ℝ) := by
        simpa [hgu, hru] using hvu
      have hsi' : 0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / b0.priceOf (b0.slotOf (anc i))) ∧
          -p.J * p.H ≤ B_q n (b0.priceOf (b0.slotOf (anc i))) (topSet w0 k) mult := by
        simpa [hgu, hru] using hsi
      have hpb := b0.price_bounds (b0.slotOf (anc i))
      some (chooseBinResult p hLN.hn hpb.1 hpb.2 w0 w1 mult hk1 hkM segSteps hseg_le
        (fun m _ => hmult_nn m) (fun m _ => hmult_le m)
        (fun m hm => ⟨lt_of_lt_of_le hvu'.1 (weight_ge_rankWeight_of_mem_topSet w0 hk1 hkM hm), hw1_eq m⟩)
        (fun m _ hp => hmult_lo m hp) hsi'.1)
    | .atom _, .atom (.rank k hk1 hkM) =>
      have hu_act : anc i ∈ activeIndices p.C st0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (hanc_score i)⟩
      have hvu := b0.binned.valid (anc i) hu_act
      have hsi := hsurv i hi
      have hvu' : 0 < rankWeight w0 k hk1 hkM ∧ p.σ ≤ Real.log (k : ℝ) / (n : ℝ) := by
        simpa [hgu, hru] using hvu
      have hsi' : 0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / (1 : ℝ)) ∧
          -p.J * p.H ≤ B_q n 1 (topSet w0 k) mult := by
        simpa [hgu, hru] using hsi
      some (chooseBinResult p hLN.hn le_rfl p.P_ge_one w0 w1 mult hk1 hkM segSteps hseg_le
        (fun m _ => hmult_nn m) (fun m _ => hmult_le m)
        (fun m hm => ⟨lt_of_lt_of_le hvu'.1 (weight_ge_rankWeight_of_mem_topSet w0 hk1 hkM hm), hw1_eq m⟩)
        (fun m _ hp => hmult_lo m hp) hsi'.1)
    | _, _ => none
  else none

lemma segEndBinOf_cloud_rank_spec {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    (hLN : LargeN W R p n M T)
    {st0 st1 : TrackA.GameState p.K} {w0 w1 mult : Fin M → ℝ}
    {b0 : BinnedMatch p n M T st0 w0} {anc : Fin st1.recs.length → Fin st0.recs.length}
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ m, 0 ≤ mult m) (hmult_le : ∀ m, mult m ≤ 1)
    (hw1_eq : ∀ m, w1 m = w0 m * mult m)
    (hmult_lo : ∀ m, 0 < mult m → W.minPos ^ segSteps ≤ mult m)
    (hanc_score : ∀ i, (st1.recs[i]).score ≤ (st0.recs[anc i]).score)
    (hsurv : SegEndSurvival p st0 st1 w0 w1 mult b0 anc)
    {i : Fin st1.recs.length} (hi : i ∈ activeIndices p.C st1)
    {x s : ℝ} {k : ℕ} {hk1 : 1 ≤ k} {hkM : k ≤ M}
    (hgu : st0.recs[anc i] = .cloud x s)
    (hru : b0.binned.ref (anc i) = .cloud (.rank k hk1 hkM)) :
    let q := b0.priceOf (b0.slotOf (anc i))
    ∃ res : BinResult M,
      segEndBinOf hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv i = some res ∧
      res.k' ≤ k ∧
      0 < rankWeight w1 res.k' res.hk'1 res.hk'M ∧
      rankScore n w0 k hk1 hkM + res.c ≤ rankScore n w1 res.k' res.hk'1 res.hk'M ∧
      -W.L * ((segSteps : ℝ) / (n : ℝ)) ≤ res.c ∧ res.c ≤ 0 ∧
      B_q n q (topSet w0 k) mult - epsBin p n ≤
        res.c - q * (Real.log (k : ℝ) / (n : ℝ) - Real.log (res.k' : ℝ) / (n : ℝ)) ∧
      3 * p.σ / 4 ≤ Real.log (res.k' : ℝ) / (n : ℝ) ∧
      T ≤ res.k' ∧ 2 * p.K ≤ res.k' ∧
      (∀ m ∈ topSet w1 T, 0 < w1 m) ∧
      rankScore n w0 k hk1 hkM + res.c ≤ avgTopScore n w1 T ∧
      (∀ m ∈ topSet w1 (2 * p.K), 0 < w1 m ∧ rankScore n w0 k hk1 hkM + res.c ≤ realScore n w1 m) := by
  classical
  dsimp only
  have hu_act : anc i ∈ activeIndices p.C st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (hanc_score i)⟩
  have hvu := b0.binned.valid (anc i) hu_act
  have hsi := hsurv i hi
  simp only [hgu, hru] at hvu hsi
  have hpb := b0.price_bounds (b0.slotOf (anc i))
  have heq : segEndBinOf hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv i =
      some (chooseBinResult p hLN.hn hpb.1 hpb.2 w0 w1 mult hk1 hkM segSteps hseg_le
        (fun m _ => hmult_nn m) (fun m _ => hmult_le m)
        (fun m hm => ⟨lt_of_lt_of_le hvu.1 (weight_ge_rankWeight_of_mem_topSet w0 hk1 hkM hm), hw1_eq m⟩)
        (fun m _ hp => hmult_lo m hp) hsi.1) := by
    unfold segEndBinOf
    simp only [hi, ↓reduceDIte]
    split
    · rename_i x' s' k' hk1' hkM' h1 h2
      have hkeq : k' = k := by
        have hrr : RecordRef.cloud (CloudRef.rank k' hk1' hkM') = RecordRef.cloud (CloudRef.rank k hk1 hkM) :=
          h2.symm.trans hru
        cases hrr; rfl
      subst hkeq; rfl
    · rename_i x' k' hk1' hkM' h1 _
      exact absurd (hgu.symm.trans h1) (by simp)
    · rename_i hne1 _
      exact False.elim (hne1 x s k hk1 hkM hgu hru)
  have hsp := chooseBinResult_spec p hLN.hn hpb.1 hpb.2 w0 w1 mult hk1 hkM segSteps hseg_le
    (fun m _ => hmult_nn m) (fun m _ => hmult_le m)
    (fun m hm => ⟨lt_of_lt_of_le hvu.1 (weight_ge_rankWeight_of_mem_topSet w0 hk1 hkM hm), hw1_eq m⟩)
    (fun m _ hp => hmult_lo m hp) hsi.1
  have hcons := binResult_largeN_consequences hLN hpb.1 hk1 hkM hvu.2 hsi.2 _
    hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2
  exact ⟨_, heq, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2,
    hcons.1, hcons.2.1, hcons.2.2.1, hcons.2.2.2.1, hcons.2.2.2.2.1, hcons.2.2.2.2.2⟩

lemma segEndBinOf_atom_rank_spec {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    (hLN : LargeN W R p n M T)
    {st0 st1 : TrackA.GameState p.K} {w0 w1 mult : Fin M → ℝ}
    {b0 : BinnedMatch p n M T st0 w0} {anc : Fin st1.recs.length → Fin st0.recs.length}
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ m, 0 ≤ mult m) (hmult_le : ∀ m, mult m ≤ 1)
    (hw1_eq : ∀ m, w1 m = w0 m * mult m)
    (hmult_lo : ∀ m, 0 < mult m → W.minPos ^ segSteps ≤ mult m)
    (hanc_score : ∀ i, (st1.recs[i]).score ≤ (st0.recs[anc i]).score)
    (hsurv : SegEndSurvival p st0 st1 w0 w1 mult b0 anc)
    {i : Fin st1.recs.length} (hi : i ∈ activeIndices p.C st1)
    {x : ℝ} {k : ℕ} {hk1 : 1 ≤ k} {hkM : k ≤ M}
    (hgu : st0.recs[anc i] = .atom x)
    (hru : b0.binned.ref (anc i) = .atom (.rank k hk1 hkM)) :
    ∃ res : BinResult M,
      segEndBinOf hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv i = some res ∧
      res.k' ≤ k ∧
      0 < rankWeight w1 res.k' res.hk'1 res.hk'M ∧
      rankScore n w0 k hk1 hkM + res.c ≤ rankScore n w1 res.k' res.hk'1 res.hk'M ∧
      -W.L * ((segSteps : ℝ) / (n : ℝ)) ≤ res.c ∧ res.c ≤ 0 ∧
      B_q n 1 (topSet w0 k) mult - epsBin p n ≤
        res.c - 1 * (Real.log (k : ℝ) / (n : ℝ) - Real.log (res.k' : ℝ) / (n : ℝ)) ∧
      3 * p.σ / 4 ≤ Real.log (res.k' : ℝ) / (n : ℝ) ∧
      T ≤ res.k' ∧ 2 * p.K ≤ res.k' ∧
      (∀ m ∈ topSet w1 T, 0 < w1 m) ∧
      rankScore n w0 k hk1 hkM + res.c ≤ avgTopScore n w1 T ∧
      (∀ m ∈ topSet w1 (2 * p.K), 0 < w1 m ∧ rankScore n w0 k hk1 hkM + res.c ≤ realScore n w1 m) := by
  classical
  have hu_act : anc i ∈ activeIndices p.C st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (hanc_score i)⟩
  have hvu := b0.binned.valid (anc i) hu_act
  have hsi := hsurv i hi
  simp only [hgu, hru] at hvu hsi
  have heq : segEndBinOf hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv i =
      some (chooseBinResult p hLN.hn le_rfl p.P_ge_one w0 w1 mult hk1 hkM segSteps hseg_le
        (fun m _ => hmult_nn m) (fun m _ => hmult_le m)
        (fun m hm => ⟨lt_of_lt_of_le hvu.1 (weight_ge_rankWeight_of_mem_topSet w0 hk1 hkM hm), hw1_eq m⟩)
        (fun m _ hp => hmult_lo m hp) hsi.1) := by
    unfold segEndBinOf
    simp only [hi, ↓reduceDIte]
    split
    · rename_i x' s' k' hk1' hkM' h1 _
      exact absurd (hgu.symm.trans h1) (by simp)
    · rename_i x' k' hk1' hkM' h1 h2
      have hkeq : k' = k := by
        have hrr : RecordRef.atom (AtomRef.rank k' hk1' hkM') = RecordRef.atom (AtomRef.rank k hk1 hkM) :=
          h2.symm.trans hru
        cases hrr; rfl
      subst hkeq; rfl
    · rename_i _ hne2
      exact False.elim (hne2 x k hk1 hkM hgu hru)
  have hsp := chooseBinResult_spec p hLN.hn le_rfl p.P_ge_one w0 w1 mult hk1 hkM segSteps hseg_le
    (fun m _ => hmult_nn m) (fun m _ => hmult_le m)
    (fun m hm => ⟨lt_of_lt_of_le hvu.1 (weight_ge_rankWeight_of_mem_topSet w0 hk1 hkM hm), hw1_eq m⟩)
    (fun m _ hp => hmult_lo m hp) hsi.1
  have hcons := binResult_largeN_consequences hLN le_rfl hk1 hkM hvu.2 hsi.2 _
    hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2
  exact ⟨_, heq, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2,
    hcons.1, hcons.2.1, hcons.2.2.1, hcons.2.2.2.1, hcons.2.2.2.2.1, hcons.2.2.2.2.2⟩

lemma segEndBinOf_cloud_avg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    (hLN : LargeN W R p n M T)
    {st0 st1 : TrackA.GameState p.K} {w0 w1 mult : Fin M → ℝ}
    {b0 : BinnedMatch p n M T st0 w0} {anc : Fin st1.recs.length → Fin st0.recs.length}
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ m, 0 ≤ mult m) (hmult_le : ∀ m, mult m ≤ 1)
    (hw1_eq : ∀ m, w1 m = w0 m * mult m)
    (hmult_lo : ∀ m, 0 < mult m → W.minPos ^ segSteps ≤ mult m)
    (hanc_score : ∀ i, (st1.recs[i]).score ≤ (st0.recs[anc i]).score)
    (hsurv : SegEndSurvival p st0 st1 w0 w1 mult b0 anc)
    {i : Fin st1.recs.length} (hi : i ∈ activeIndices p.C st1)
    {x s : ℝ} (hgu : st0.recs[anc i] = .cloud x s)
    (hru : b0.binned.ref (anc i) = .cloud .avg) :
    segEndBinOf hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv i = none := by
  unfold segEndBinOf
  simp only [hi, ↓reduceDIte]
  split
  · rename_i h2; exact absurd (hru.symm.trans h2) (by simp)
  · rename_i h1 _; exact absurd (hgu.symm.trans h1) (by simp)
  · rfl

/-- Predicate identifying active atoms at segment end that need a fresh direct message from `topSet w1 (2K)`. -/
noncomputable def needsFreshDirect {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    (hLN : LargeN W R p n M T)
    {st0 st1 : TrackA.GameState p.K} {w0 w1 mult : Fin M → ℝ}
    {b0 : BinnedMatch p n M T st0 w0} {anc : Fin st1.recs.length → Fin st0.recs.length}
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ m, 0 ≤ mult m) (hmult_le : ∀ m, mult m ≤ 1)
    (hw1_eq : ∀ m, w1 m = w0 m * mult m)
    (hmult_lo : ∀ m, 0 < mult m → W.minPos ^ segSteps ≤ mult m)
    (hanc_score : ∀ i, (st1.recs[i]).score ≤ (st0.recs[anc i]).score)
    (hsurv : SegEndSurvival p st0 st1 w0 w1 mult b0 anc)
    (i : Fin st1.recs.length) : Prop :=
  i ∈ activeAtomIndices p.C st1 ∧
  match st0.recs[anc i], b0.binned.ref (anc i) with
  | .cloud _ _, .cloud .avg => True
  | .cloud _ _, .cloud (.rank _ _ _) =>
      match segEndBinOf hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv i with
      | some res => Real.log (res.k' : ℝ) / (n : ℝ) < p.σ
      | none => False
  | .atom _, .atom (.rank _ _ _) =>
      match segEndBinOf hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv i with
      | some res => Real.log (res.k' : ℝ) / (n : ℝ) < p.σ
      | none => False
  | _, _ => False

/-- Specification predicate for a DH §2 segment-end re-matching `m1`. -/
def EndRematchSpec {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    (hLN : LargeN W R p n M T)
    {st0 st1 : TrackA.GameState p.K} {w0 w1 mult : Fin M → ℝ}
    {b0 : BinnedMatch p n M T st0 w0} {anc : Fin st1.recs.length → Fin st0.recs.length}
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ m, 0 ≤ mult m) (hmult_le : ∀ m, mult m ≤ 1)
    (hw1_eq : ∀ m, w1 m = w0 m * mult m)
    (hmult_lo : ∀ m, 0 < mult m → W.minPos ^ segSteps ≤ mult m)
    (hanc_score : ∀ i, (st1.recs[i]).score ≤ (st0.recs[anc i]).score)
    (hsurv : SegEndSurvival p st0 st1 w0 w1 mult b0 anc)
    (m1 : MatchState p n M T st1 w1) : Prop :=
  ∀ i ∈ activeIndices p.C st1,
    let binOf := segEndBinOf hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv
    match st1.recs[i], st0.recs[anc i], b0.binned.ref (anc i) with
    | .cloud _ _, .cloud _ _, .cloud (.rank _ _ _) =>
        ∃ res : BinResult M, binOf i = some res ∧
          m1.ref i = (if p.σ ≤ Real.log (res.k' : ℝ) / (n : ℝ) then .cloud (.rank res.k' res.hk'1 res.hk'M)
                      else .cloud .avg)
    | .cloud _ _, .cloud _ _, .cloud .avg =>
        m1.ref i = .cloud .avg
    | .atom _, .cloud _ _, .cloud (.rank _ _ _) =>
        ∃ res : BinResult M, binOf i = some res ∧
          ((p.σ ≤ Real.log (res.k' : ℝ) / (n : ℝ) ∧ m1.ref i = .atom (.rank res.k' res.hk'1 res.hk'M)) ∨
           (Real.log (res.k' : ℝ) / (n : ℝ) < p.σ ∧ ∃ msg ∈ topSet w1 (2 * p.K), m1.ref i = .atom (.direct msg)))
    | .atom _, .cloud _ _, .cloud .avg =>
        ∃ msg ∈ topSet w1 (2 * p.K), m1.ref i = .atom (.direct msg)
    | .atom _, .atom _, .atom (.rank _ _ _) =>
        ∃ res : BinResult M, binOf i = some res ∧
          ((p.σ ≤ Real.log (res.k' : ℝ) / (n : ℝ) ∧ m1.ref i = .atom (.rank res.k' res.hk'1 res.hk'M)) ∨
           (Real.log (res.k' : ℝ) / (n : ℝ) < p.σ ∧ ∃ msg ∈ topSet w1 (2 * p.K), m1.ref i = .atom (.direct msg)))
    | .atom _, .atom _, .atom (.direct msg) =>
        m1.ref i = .atom (.direct msg)
    | _, _, _ => True

/-- **DH §2 Simultaneous Segment-End Re-Matching (Existence + Full Specification)**:
    Constructs a valid `MatchState` on `st1` satisfying `EndRematchSpec`. -/
theorem exists_endSegmentRematch {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    (hLN : LargeN W R p n M T)
    {st0 st1 : TrackA.GameState p.K} {w0 w1 mult : Fin M → ℝ}
    {b0 : BinnedMatch p n M T st0 w0} {anc : Fin st1.recs.length → Fin st0.recs.length}
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ m, 0 ≤ mult m) (hmult_le : ∀ m, mult m ≤ 1)
    (hw1_eq : ∀ m, w1 m = w0 m * mult m)
    (hmult_lo : ∀ m, 0 < mult m → W.minPos ^ segSteps ≤ mult m)
    (hanc_score : ∀ i, (st1.recs[i]).score ≤ (st0.recs[anc i]).score)
    (hanc_cloud : ∀ i, (st1.recs[i]).isCloud = true → (st0.recs[anc i]).isCloud = true)
    (hanc_atom_inj : ∀ i₁ i₂, (st0.recs[anc i₁]).isCloud = false → anc i₁ = anc i₂ → i₁ = i₂)
    (hsurv : SegEndSurvival p st0 st1 w0 w1 mult b0 anc) :
    ∃ m1 : MatchState p n M T st1 w1,
      EndRematchSpec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv m1 := by
  classical
  let binOf := segEndBinOf hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv
  let keptDir : Finset (Fin st1.recs.length) :=
    (activeAtomIndices p.C st1).filter (fun i =>
      match st0.recs[anc i], b0.binned.ref (anc i) with
      | .atom _, .atom (.direct _) => true
      | _, _ => false)
  let keptMsg : Fin st1.recs.length → Option (Fin M) := fun i =>
    if i ∈ keptDir then
      match b0.binned.ref (anc i) with
      | .atom (.direct msg) => some msg
      | _ => none
    else none
  let usedMsgs : Finset (Fin M) := keptDir.biUnion (fun i =>
    match keptMsg i with | some msg => {msg} | none => ∅)
  let freshSet : Finset (Fin st1.recs.length) :=
    Finset.univ.filter (fun i => needsFreshDirect hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv i)
  let avail : Finset (Fin M) := topSet w1 (2 * p.K) \ usedMsgs
  have hused_card : usedMsgs.card ≤ keptDir.card := by
    calc usedMsgs.card
        ≤ ∑ i ∈ keptDir, (match keptMsg i with | some msg => ({msg} : Finset (Fin M)) | none => ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ keptDir, 1 := by
          apply Finset.sum_le_sum; intro i _; cases keptMsg i <;> simp
      _ = keptDir.card := by simp
  have hdisj_kf : Disjoint keptDir freshSet := by
    rw [Finset.disjoint_left]; intro i hk hf
    have hk' := (Finset.mem_filter.mp hk).2
    have hf' := (Finset.mem_filter.mp hf).2
    dsimp [needsFreshDirect] at hf'
    cases hgu : st0.recs[anc i] <;> cases hru : b0.binned.ref (anc i) <;> simp [hgu, hru] at hk' hf'
    rename_i aref
    cases aref <;> simp at hk' hf'
  have hkf_card : keptDir.card + freshSet.card ≤ p.K := by
    have hu : (keptDir ∪ freshSet).card ≤ (Finset.univ : Finset (Fin st1.recs.length)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj_kf, Finset.card_univ, Fintype.card_fin] at hu
    exact hu.trans st1.len_le
  have havail_ge : freshSet.card ≤ avail.card := by
    have h1 : (topSet w1 (2 * p.K)).card - usedMsgs.card ≤ avail.card := Finset.le_card_sdiff _ _
    rw [card_topSet w1 hLN.h2K_le_M] at h1
    omega
  let eF : freshSet ≃ Fin freshSet.card := Fintype.equivFinOfCardEq (Fintype.card_coe freshSet)
  let eA : avail ≃ Fin avail.card := Fintype.equivFinOfCardEq (Fintype.card_coe avail)
  let freshMsg : (i : Fin st1.recs.length) → i ∈ freshSet → Fin M := fun i hi =>
    (eA.symm ⟨(eF ⟨i, hi⟩).1, lt_of_lt_of_le (eF ⟨i, hi⟩).2 havail_ge⟩).1
  have hfresh_mem_avail : ∀ i (hi : i ∈ freshSet), freshMsg i hi ∈ avail := fun i hi => (eA.symm _).2
  have hfresh_inj : ∀ i₁ (hi₁ : i₁ ∈ freshSet) i₂ (hi₂ : i₂ ∈ freshSet),
      freshMsg i₁ hi₁ = freshMsg i₂ hi₂ → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hsub : eA.symm ⟨(eF ⟨i₁, hi₁⟩).1, _⟩ = eA.symm ⟨(eF ⟨i₂, hi₂⟩).1, _⟩ := Subtype.ext heq
    have hval := congrArg Fin.val (eA.symm.injective hsub)
    have hfeq : eF ⟨i₁, hi₁⟩ = eF ⟨i₂, hi₂⟩ := Fin.ext hval
    exact congrArg Subtype.val (eF.injective hfeq)
  let refFun : Fin st1.recs.length → RecordRef M := fun i =>
    if _hi : i ∈ activeIndices p.C st1 then
      match st1.recs[i] with
      | .cloud _ _ =>
        match binOf i with
        | some res =>
          if p.σ ≤ Real.log (res.k' : ℝ) / (n : ℝ) then .cloud (.rank res.k' res.hk'1 res.hk'M)
          else .cloud .avg
        | none => .cloud .avg
      | .atom _ =>
        if hf : i ∈ freshSet then .atom (.direct (freshMsg i hf))
        else match st0.recs[anc i], b0.binned.ref (anc i) with
          | .atom _, .atom (.direct msg) => .atom (.direct msg)
          | _, _ =>
            match binOf i with
            | some res => .atom (.rank res.k' res.hk'1 res.hk'M)
            | none => .atom (.direct ⟨0, hLN.hM1⟩)
    else .cloud .avg
  have hanc_act : ∀ i ∈ activeIndices p.C st1, anc i ∈ activeIndices p.C st0 := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (hanc_score i)⟩
  have havg_top_pos : ∀ i (hi : i ∈ activeIndices p.C st1),
      (∃ x s, st0.recs[anc i] = .cloud x s) → b0.binned.ref (anc i) = .cloud .avg →
      (∀ m ∈ topSet w1 T, 0 < w1 m) ∧ (∀ m ∈ topSet w1 (2 * p.K), 0 < w1 m) := by
    intro i hi ⟨x, s, hgu⟩ hru
    have hsi := hsurv i hi
    simp only [hgu, hru] at hsi
    have hScard : (topSet w0 T).card = T := card_topSet w0 hLN.hT_le
    obtain ⟨m0, hm0, hm0_min⟩ := Finset.exists_min_image (topSet w0 T) w1
      (Finset.card_pos.mp (by have := hLN.hT1; omega))
    have hrwT : 0 < rankWeight w1 T hLN.hT1 hLN.hT_le :=
      lt_of_lt_of_le (hsi m0 hm0) (rankWeight_ge_of_card_ge w1 hLN.hT1 hLN.hT_le hScard.symm.le hm0_min)
    have hrw2K : 0 < rankWeight w1 (2 * p.K) (by have := p.K_pos; omega) hLN.h2K_le_M :=
      lt_of_lt_of_le hrwT (rankWeight_anti w1 (by have := p.K_pos; omega) hLN.hT_ge hLN.hT_le)
    exact ⟨fun m hm => lt_of_lt_of_le hrwT (weight_ge_rankWeight_of_mem_topSet w1 hLN.hT1 hLN.hT_le hm),
      fun m hm => lt_of_lt_of_le hrw2K (weight_ge_rankWeight_of_mem_topSet w1 (by have := p.K_pos; omega) hLN.h2K_le_M hm)⟩
  let m1 : MatchState p n M T st1 w1 :=
    { ref := refFun
      valid := fun i hi => by
        have hu_act := hanc_act i hi
        have hvu := b0.binned.valid (anc i) hu_act
        have hsi := hsurv i hi
        cases hg1 : st1.recs[i] with
        | cloud x' s' =>
          have hcl0 : (st0.recs[anc i]).isCloud = true := hanc_cloud i (by rw [hg1]; rfl)
          cases hgu : st0.recs[anc i] with
          | atom _ => simp [hgu, TrackA.Record.isCloud] at hcl0
          | cloud x s =>
            cases hru : b0.binned.ref (anc i) with
            | atom _ => simp [hgu, hru] at hvu
            | cloud cref =>
              cases cref with
              | avg =>
                have hbn : binOf i = none := segEndBinOf_cloud_avg hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
                have href : refFun i = .cloud .avg := by dsimp only [refFun]; simp only [hi, ↓reduceDIte, hg1, hbn]
                rw [href]
                exact ⟨hLN.hT1, hLN.hT_le, (havg_top_pos i hi ⟨x, s, hgu⟩ hru).1⟩
              | rank k hk1 hkM =>
                obtain ⟨res, hbn, _, hrw, _, _, _, _, _, _, _, htopT, _, _⟩ :=
                  segEndBinOf_cloud_rank_spec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
                have href : refFun i = if p.σ ≤ Real.log (res.k' : ℝ) / (n : ℝ) then .cloud (.rank res.k' res.hk'1 res.hk'M) else .cloud .avg := by
                  dsimp only [refFun, binOf]; simp only [hi, ↓reduceDIte, hg1, hbn]
                rw [href]
                split_ifs with hsig
                · exact ⟨hrw, hsig⟩
                · exact ⟨hLN.hT1, hLN.hT_le, htopT⟩
        | atom x' =>
          have hi_at : i ∈ activeAtomIndices p.C st1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg1]; rfl, (Finset.mem_filter.mp hi).2⟩
          by_cases hf : i ∈ freshSet
          · have href : refFun i = .atom (.direct (freshMsg i hf)) := by
              dsimp only [refFun]; simp only [hi, ↓reduceDIte, hg1, hf]
            rw [href]
            have hmem2K : freshMsg i hf ∈ topSet w1 (2 * p.K) :=
              (Finset.mem_sdiff.mp (hfresh_mem_avail i hf)).1
            have hnf2 := ((Finset.mem_filter.mp hf).2 : needsFreshDirect hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv i).2
            cases hgu : st0.recs[anc i] with
            | cloud x s =>
              cases hru : b0.binned.ref (anc i) with
              | atom _ => simp [hgu, hru] at hnf2
              | cloud cref =>
                cases cref with
                | avg => exact (havg_top_pos i hi ⟨x, s, hgu⟩ hru).2 _ hmem2K
                | rank k hk1 hkM =>
                  obtain ⟨res, _, _, _, _, _, _, _, _, _, _, _, _, htop2K⟩ :=
                    segEndBinOf_cloud_rank_spec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
                  exact (htop2K _ hmem2K).1
            | atom x =>
              cases hru : b0.binned.ref (anc i) with
              | cloud _ => simp [hgu, hru] at hnf2
              | atom aref =>
                cases aref with
                | direct _ => simp [hgu, hru] at hnf2
                | rank k hk1 hkM =>
                  obtain ⟨res, _, _, _, _, _, _, _, _, _, _, _, _, htop2K⟩ :=
                    segEndBinOf_atom_rank_spec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
                  exact (htop2K _ hmem2K).1
          · cases hgu : st0.recs[anc i] with
            | cloud x s =>
              cases hru : b0.binned.ref (anc i) with
              | atom _ => simp [hgu, hru] at hvu
              | cloud cref =>
                cases cref with
                | avg =>
                  exfalso; apply hf
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_at, by simp [hgu, hru]⟩
                | rank k hk1 hkM =>
                  obtain ⟨res, hbn, _, hrw, _, _, _, _, _, _, _, _, _, _⟩ :=
                    segEndBinOf_cloud_rank_spec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
                  have hsig : p.σ ≤ Real.log (res.k' : ℝ) / (n : ℝ) := by
                    by_contra hlt; push Not at hlt
                    apply hf
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_at, by simp [hgu, hru, hbn, hlt]⟩
                  have href : refFun i = .atom (.rank res.k' res.hk'1 res.hk'M) := by
                    dsimp only [refFun, binOf]; simp only [hi, ↓reduceDIte, hg1, hf, hgu, hru, hbn]
                  rw [href]
                  exact ⟨hrw, hsig⟩
            | atom x =>
              cases hru : b0.binned.ref (anc i) with
              | cloud _ => simp [hgu, hru] at hvu
              | atom aref =>
                cases aref with
                | direct msg =>
                  have href : refFun i = .atom (.direct msg) := by
                    dsimp only [refFun]; simp only [hi, ↓reduceDIte, hg1, hf, hgu, hru]
                  rw [href]; simpa [hgu, hru] using hsi
                | rank k hk1 hkM =>
                  obtain ⟨res, hbn, _, hrw, _, _, _, _, _, _, _, _, _, _⟩ :=
                    segEndBinOf_atom_rank_spec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
                  have hsig : p.σ ≤ Real.log (res.k' : ℝ) / (n : ℝ) := by
                    by_contra hlt; push Not at hlt
                    apply hf
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_at, by simp [hgu, hru, hbn, hlt]⟩
                  have href : refFun i = .atom (.rank res.k' res.hk'1 res.hk'M) := by
                    dsimp only [refFun, binOf]; simp only [hi, ↓reduceDIte, hg1, hf, hgu, hru, hbn]
                  rw [href]
                  exact ⟨hrw, hsig⟩
      direct_inj := fun i₁ i₂ hi₁ hi₂ m₁ m₂ hr₁ hr₂ hm => by
        subst hm
        have hclassify : ∀ i (hi : i ∈ activeIndices p.C st1),
            refFun i = .atom (.direct m₁) →
            (∃ hf : i ∈ freshSet, freshMsg i hf = m₁) ∨
            (i ∈ keptDir ∧ keptMsg i = some m₁ ∧ (st0.recs[anc i]).isCloud = false ∧
              b0.binned.ref (anc i) = .atom (.direct m₁)) := by
          intro i hi hr
          have hu_act := hanc_act i hi
          have hvu := b0.binned.valid (anc i) hu_act
          dsimp only [refFun] at hr; simp only [hi, ↓reduceDIte] at hr
          cases hg1 : st1.recs[i] with
          | cloud _ _ =>
            simp only [hg1] at hr
            cases hbi : binOf i with
            | none => simp [hbi] at hr
            | some res => simp only [hbi] at hr; split_ifs at hr
          | atom x' =>
            simp only [hg1] at hr
            have hi_at : i ∈ activeAtomIndices p.C st1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg1]; rfl, (Finset.mem_filter.mp hi).2⟩
            by_cases hf : i ∈ freshSet
            · simp only [hf, ↓reduceDIte, RecordRef.atom.injEq, AtomRef.direct.injEq] at hr
              exact Or.inl ⟨hf, hr⟩
            · simp only [hf, ↓reduceDIte] at hr
              cases hgu : st0.recs[anc i] with
              | cloud x s =>
                cases hru : b0.binned.ref (anc i) with
                | atom _ => simp [hgu, hru] at hvu
                | cloud cref =>
                  cases cref with
                  | avg =>
                    exfalso; apply hf
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_at, by simp [hgu, hru]⟩
                  | rank k hk1 hkM =>
                    obtain ⟨res, hbn, _⟩ :=
                      segEndBinOf_cloud_rank_spec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
                    change binOf i = some res at hbn
                    simp [hgu, hru, hbn] at hr
              | atom x =>
                cases hru : b0.binned.ref (anc i) with
                | cloud _ => simp [hgu, hru] at hvu
                | atom aref =>
                  cases aref with
                  | direct msg =>
                    simp only [hgu, hru, RecordRef.atom.injEq, AtomRef.direct.injEq] at hr
                    subst hr
                    have hkd : i ∈ keptDir := Finset.mem_filter.mpr ⟨hi_at, by simp [hgu, hru]⟩
                    have hkm : keptMsg i = some msg := by dsimp [keptMsg]; simp [hkd, hru]
                    exact Or.inr ⟨hkd, hkm, rfl, rfl⟩
                  | rank k hk1 hkM =>
                    obtain ⟨res, hbn, _⟩ :=
                      segEndBinOf_atom_rank_spec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
                    change binOf i = some res at hbn
                    simp [hgu, hru, hbn] at hr
        rcases hclassify i₁ hi₁ hr₁ with ⟨hf₁, hm₁⟩ | ⟨hk₁, hkm₁, hat₁, hru₁⟩
        · rcases hclassify i₂ hi₂ hr₂ with ⟨hf₂, hm₂⟩ | ⟨hk₂, hkm₂, _, _⟩
          · exact hfresh_inj i₁ hf₁ i₂ hf₂ (hm₁.trans hm₂.symm)
          · exfalso
            have hnot_used : freshMsg i₁ hf₁ ∉ usedMsgs :=
              (Finset.mem_sdiff.mp (hfresh_mem_avail i₁ hf₁)).2
            apply hnot_used
            rw [hm₁]
            refine Finset.mem_biUnion.mpr ⟨i₂, hk₂, ?_⟩
            simp [hkm₂]
        · rcases hclassify i₂ hi₂ hr₂ with ⟨hf₂, hm₂⟩ | ⟨_, _, _, hru₂⟩
          · exfalso
            have hnot_used : freshMsg i₂ hf₂ ∉ usedMsgs :=
              (Finset.mem_sdiff.mp (hfresh_mem_avail i₂ hf₂)).2
            apply hnot_used
            rw [hm₂]
            refine Finset.mem_biUnion.mpr ⟨i₁, hk₁, ?_⟩
            simp [hkm₁]
          · have hanc_eq : anc i₁ = anc i₂ :=
              b0.binned.direct_inj (anc i₁) (anc i₂) (hanc_act i₁ hi₁) (hanc_act i₂ hi₂) m₁ m₁ hru₁ hru₂ rfl
            exact hanc_atom_inj i₁ i₂ hat₁ hanc_eq }
  refine ⟨m1, fun i hi => ?_⟩
  have hu_act := hanc_act i hi
  have hvu := b0.binned.valid (anc i) hu_act
  cases hg1 : st1.recs[i] with
  | cloud x' s' =>
    have hcl0 : (st0.recs[anc i]).isCloud = true := hanc_cloud i (by rw [hg1]; rfl)
    cases hgu : st0.recs[anc i] with
    | atom _ => trivial
    | cloud x s =>
      cases hru : b0.binned.ref (anc i) with
      | atom _ => trivial
      | cloud cref =>
        cases cref with
        | avg =>
          have hbn : binOf i = none := segEndBinOf_cloud_avg hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
          dsimp only [m1, refFun]; simp only [hi, ↓reduceDIte, hg1, hbn]
        | rank k hk1 hkM =>
          obtain ⟨res, hbn, _⟩ :=
            segEndBinOf_cloud_rank_spec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
          refine ⟨res, hbn, ?_⟩
          dsimp only [m1, refFun, binOf]; simp only [hi, ↓reduceDIte, hg1, hbn]
  | atom x' =>
    have hi_at : i ∈ activeAtomIndices p.C st1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg1]; rfl, (Finset.mem_filter.mp hi).2⟩
    cases hgu : st0.recs[anc i] with
    | cloud x s =>
      cases hru : b0.binned.ref (anc i) with
      | atom _ => trivial
      | cloud cref =>
        cases cref with
        | avg =>
          have hf : i ∈ freshSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_at, by simp [hgu, hru]⟩
          refine ⟨freshMsg i hf, (Finset.mem_sdiff.mp (hfresh_mem_avail i hf)).1, ?_⟩
          dsimp only [m1, refFun]; simp only [hi, ↓reduceDIte, hg1, hf]
        | rank k hk1 hkM =>
          obtain ⟨res, hbn, _⟩ :=
            segEndBinOf_cloud_rank_spec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
          refine ⟨res, hbn, ?_⟩
          by_cases hsig : p.σ ≤ Real.log (res.k' : ℝ) / (n : ℝ)
          · left; refine ⟨hsig, ?_⟩
            have hnf : i ∉ freshSet := by
              intro hf; have h2 := (Finset.mem_filter.mp hf).2.2
              simp only [hgu, hru, hbn] at h2; linarith
            dsimp only [m1, refFun, binOf]; simp only [hi, ↓reduceDIte, hg1, hnf, hgu, hru, hbn]
          · right
            have hlt : Real.log (res.k' : ℝ) / (n : ℝ) < p.σ := not_le.mp hsig
            have hf : i ∈ freshSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_at, by simp [hgu, hru, hbn, hlt]⟩
            refine ⟨hlt, freshMsg i hf, (Finset.mem_sdiff.mp (hfresh_mem_avail i hf)).1, ?_⟩
            dsimp only [m1, refFun]; simp only [hi, ↓reduceDIte, hg1, hf]
    | atom x =>
      cases hru : b0.binned.ref (anc i) with
      | cloud _ => trivial
      | atom aref =>
        cases aref with
        | direct msg =>
          have hnf : i ∉ freshSet := by
            intro hf; have h2 := (Finset.mem_filter.mp hf).2.2; simp [hgu, hru] at h2
          dsimp only [m1, refFun]; simp only [hi, ↓reduceDIte, hg1, hnf, hgu, hru]
        | rank k hk1 hkM =>
          obtain ⟨res, hbn, _⟩ :=
            segEndBinOf_atom_rank_spec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv hi hgu hru
          refine ⟨res, hbn, ?_⟩
          by_cases hsig : p.σ ≤ Real.log (res.k' : ℝ) / (n : ℝ)
          · left; refine ⟨hsig, ?_⟩
            have hnf : i ∉ freshSet := by
              intro hf; have h2 := (Finset.mem_filter.mp hf).2.2
              simp only [hgu, hru, hbn] at h2; linarith
            dsimp only [m1, refFun, binOf]; simp only [hi, ↓reduceDIte, hg1, hnf, hgu, hru, hbn]
          · right
            have hlt : Real.log (res.k' : ℝ) / (n : ℝ) < p.σ := not_le.mp hsig
            have hf : i ∈ freshSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_at, by simp [hgu, hru, hbn, hlt]⟩
            refine ⟨hlt, freshMsg i hf, (Finset.mem_sdiff.mp (hfresh_mem_avail i hf)).1, ?_⟩
            dsimp only [m1, refFun]; simp only [hi, ↓reduceDIte, hg1, hf]

/-- Deterministic DH §2 segment-end re-matching chosen from `exists_endSegmentRematch`. -/
noncomputable def endSegmentRematch {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    (hLN : LargeN W R p n M T)
    {st0 st1 : TrackA.GameState p.K} {w0 w1 mult : Fin M → ℝ}
    {b0 : BinnedMatch p n M T st0 w0} {anc : Fin st1.recs.length → Fin st0.recs.length}
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ m, 0 ≤ mult m) (hmult_le : ∀ m, mult m ≤ 1)
    (hw1_eq : ∀ m, w1 m = w0 m * mult m)
    (hmult_lo : ∀ m, 0 < mult m → W.minPos ^ segSteps ≤ mult m)
    (hanc_score : ∀ i, (st1.recs[i]).score ≤ (st0.recs[anc i]).score)
    (hanc_cloud : ∀ i, (st1.recs[i]).isCloud = true → (st0.recs[anc i]).isCloud = true)
    (hanc_atom_inj : ∀ i₁ i₂, (st0.recs[anc i₁]).isCloud = false → anc i₁ = anc i₂ → i₁ = i₂)
    (hsurv : SegEndSurvival p st0 st1 w0 w1 mult b0 anc) :
    MatchState p n M T st1 w1 :=
  Classical.choose (exists_endSegmentRematch hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo
    hanc_score hanc_cloud hanc_atom_inj hsurv)

theorem endSegmentRematch_spec {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    (hLN : LargeN W R p n M T)
    {st0 st1 : TrackA.GameState p.K} {w0 w1 mult : Fin M → ℝ}
    {b0 : BinnedMatch p n M T st0 w0} {anc : Fin st1.recs.length → Fin st0.recs.length}
    (segSteps : ℕ) (hseg_le : segSteps ≤ n)
    (hmult_nn : ∀ m, 0 ≤ mult m) (hmult_le : ∀ m, mult m ≤ 1)
    (hw1_eq : ∀ m, w1 m = w0 m * mult m)
    (hmult_lo : ∀ m, 0 < mult m → W.minPos ^ segSteps ≤ mult m)
    (hanc_score : ∀ i, (st1.recs[i]).score ≤ (st0.recs[anc i]).score)
    (hanc_cloud : ∀ i, (st1.recs[i]).isCloud = true → (st0.recs[anc i]).isCloud = true)
    (hanc_atom_inj : ∀ i₁ i₂, (st0.recs[anc i₁]).isCloud = false → anc i₁ = anc i₂ → i₁ = i₂)
    (hsurv : SegEndSurvival p st0 st1 w0 w1 mult b0 anc) :
    EndRematchSpec hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo hanc_score hsurv
      (endSegmentRematch hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo
        hanc_score hanc_cloud hanc_atom_inj hsurv) :=
  Classical.choose_spec (exists_endSegmentRematch hLN segSteps hseg_le hmult_nn hmult_le hw1_eq hmult_lo
    hanc_score hanc_cloud hanc_atom_inj hsurv)

/-! ### 5. `MaxStrategy` Step Unpacking & Pathwise `MinStrategy` Realization -/

/-- Constant pure `MinStrategy` witnessing `Nonempty (MinStrategy ...)` for off-path branches. -/
noncomputable def minStrategyConst {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} (a₀ : X) :
    ∀ (hs : List ℝ) (st : TrackA.GameState K), TrackA.MinStrategy W K hs st
  | [], _ => .nil
  | _ :: hs, _ => .cons (fun r => TrackA.MinAssign.const a₀ r.next)
      (fun _ u => minStrategyConst a₀ hs u.next)

/-- Cast a `MaxStrategy` across a definitional/propositional step-list equality. -/
def maxStrategyCast {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {hs₁ hs₂ : List ℝ} (heq : hs₁ = hs₂) {st : TrackA.GameState K}
    (strat : TrackA.MaxStrategy W K hs₁ st) : TrackA.MaxStrategy W K hs₂ st :=
  heq ▸ strat

lemma exists_minStrategy_cast {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {hs₁ hs₂ : List ℝ} (heq : hs₁ = hs₂) {st : TrackA.GameState K}
    (strat : TrackA.MaxStrategy W K hs₁ st) (minStrat : TrackA.MinStrategy W K hs₂ st) :
    ∃ minStrat' : TrackA.MinStrategy W K hs₁ st,
      TrackA.realizedPayoff strat minStrat' = TrackA.realizedPayoff (maxStrategyCast heq strat) minStrat := by
  subst heq; exact ⟨minStrat, rfl⟩

/-- Unpack a cons-step `MaxStrategy`. -/
def maxStrategyConsUnpack {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {h : ℝ} {hs' : List ℝ} {st : TrackA.GameState K} :
    TrackA.MaxStrategy W K (h :: hs') st →
    Σ' (reorg : TrackA.ReorgMove K st)
       (upd : (assign : TrackA.MinAssign X reorg.next) → TrackA.UpdateMove W K h reorg.next assign),
       (assign : TrackA.MinAssign X reorg.next) →
         TrackA.MaxStrategy W K hs' (upd assign).next
  | .cons reorg upd next => ⟨reorg, upd, next⟩

private lemma playGame_cons_congr {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {h : ℝ} {hs' : List ℝ} {st : TrackA.GameState K}
    (reorg : TrackA.ReorgMove K st)
    (upd : (assign : TrackA.MinAssign X reorg.next) → TrackA.UpdateMove W K h reorg.next assign)
    (next : (assign : TrackA.MinAssign X reorg.next) → TrackA.MaxStrategy W K hs' (upd assign).next)
    (a₁ a₂ : TrackA.MinAssign X reorg.next) (ha : a₁ = a₂)
    (m₁ : TrackA.MinStrategy W K hs' (upd a₁).next) (m₂ : TrackA.MinStrategy W K hs' (upd a₂).next)
    (hm : HEq m₁ m₂) :
    h * entropy (upd a₁).Q + TrackA.realizedPayoff (next a₁) m₁ =
      h * entropy (upd a₂).Q + TrackA.realizedPayoff (next a₂) m₂ := by
  subst ha; cases hm; rfl

private lemma exists_minStrategy_of_consUnpack {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {h : ℝ} {hs' : List ℝ} {st : TrackA.GameState K}
    (strat : TrackA.MaxStrategy W K (h :: hs') st)
    (assign : TrackA.MinAssign X (maxStrategyConsUnpack strat).1.next)
    (tailMin : TrackA.MinStrategy W K hs' ((maxStrategyConsUnpack strat).2.1 assign).next) :
    ∃ minStrat : TrackA.MinStrategy W K (h :: hs') st,
      TrackA.realizedPayoff strat minStrat =
        h * entropy ((maxStrategyConsUnpack strat).2.1 assign).Q +
          TrackA.realizedPayoff ((maxStrategyConsUnpack strat).2.2 assign) tailMin := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty X›
  cases strat with
  | cons reorg upd next =>
    dsimp only [maxStrategyConsUnpack] at assign tailMin ⊢
    let assignFn : (r : TrackA.ReorgMove K st) → TrackA.MinAssign X r.next :=
      fun r => if hr : r = reorg then hr ▸ assign else TrackA.MinAssign.const a₀ r.next
    let nextFn : (r : TrackA.ReorgMove K st) → (u : TrackA.UpdateMove W K h r.next (assignFn r)) →
        TrackA.MinStrategy W K hs' u.next :=
      fun _ u => if hn : u.next = (upd assign).next then hn ▸ tailMin
                 else minStrategyConst a₀ hs' u.next
    refine ⟨.cons assignFn nextFn, ?_⟩
    have ha : assignFn reorg = assign := by dsimp [assignFn]; simp
    have hm : HEq (nextFn reorg (upd (assignFn reorg))) tailMin := by
      have hgen : ∀ (a₁ : TrackA.MinAssign X reorg.next) (h : a₁ = assign),
          HEq (if hn : (upd a₁).next = (upd assign).next then hn ▸ tailMin
               else minStrategyConst (W := W) a₀ hs' (upd a₁).next) tailMin := by
        intro a₁ h; subst h; simp
      exact hgen (assignFn reorg) ha
    exact playGame_cons_congr reorg upd next (assignFn reorg) assign ha _ tailMin hm

lemma replicate_step_eq {n s : ℕ} (hs : s < n) (h : ℝ) :
    List.replicate (n - s) h = h :: List.replicate (n - (s + 1)) h := by
  rw [show n - s = (n - (s + 1)) + 1 by omega, List.replicate_succ]

/-- Unpack one step of `MaxStrategy W K (List.replicate (n - s) h) st` when `s < n`. -/
def maxStrategyUncons {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K n s : ℕ} (hs : s < n) {h : ℝ} {st : TrackA.GameState K}
    (strat : TrackA.MaxStrategy W K (List.replicate (n - s) h) st) :
    Σ' (reorg : TrackA.ReorgMove K st)
       (upd : (assign : TrackA.MinAssign X reorg.next) → TrackA.UpdateMove W K h reorg.next assign),
       (assign : TrackA.MinAssign X reorg.next) →
         TrackA.MaxStrategy W K (List.replicate (n - (s + 1)) h) (upd assign).next :=
  maxStrategyConsUnpack (maxStrategyCast (replicate_step_eq hs h) strat)

/-- Lift a tail `MinStrategy` after a chosen `assign` back across one `maxStrategyUncons` step. -/
lemma exists_minStrategy_of_uncons {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    {W : DMC X Y} {K n s : ℕ} (hs : s < n) {h : ℝ} {st : TrackA.GameState K}
    (strat : TrackA.MaxStrategy W K (List.replicate (n - s) h) st)
    (assign : TrackA.MinAssign X (maxStrategyUncons hs strat).1.next)
    (tailMin : TrackA.MinStrategy W K (List.replicate (n - (s + 1)) h)
      ((maxStrategyUncons hs strat).2.1 assign).next) :
    ∃ minStrat : TrackA.MinStrategy W K (List.replicate (n - s) h) st,
      TrackA.realizedPayoff strat minStrat =
        h * entropy ((maxStrategyUncons hs strat).2.1 assign).Q +
          TrackA.realizedPayoff ((maxStrategyUncons hs strat).2.2 assign) tailMin := by
  obtain ⟨mCast, hmCast⟩ :=
    exists_minStrategy_of_consUnpack (maxStrategyCast (replicate_step_eq hs h) strat) assign tailMin
  obtain ⟨minStrat, hpay⟩ := exists_minStrategy_cast (replicate_step_eq hs h) strat mCast
  exact ⟨minStrat, hpay.trans hmCast⟩

/-! ### 6. Coupled Dual-Clock Space, `SegData`, `StepInfo`, and Deterministic Simulator -/

/-- Finite coupled dual-clock trajectory space `Ω_n = Fin n → (X × Option Y)`. -/
abbrev CoupledSpace (X Y : Type*) (n : ℕ) := Fin n → (X × Option Y)

/-- Genealogy monotonicity lemmas across `ReorgMove` and `UpdateMove`. -/
lemma reorg_score_eq {K : ℕ} {st : TrackA.GameState K} (reorg : TrackA.ReorgMove K st)
    (j : Fin reorg.next.recs.length) :
    (reorg.next.recs[j]).score = (st.recs[reorg.parent j]).score := by
  have hv := reorg.valid j
  cases h1 : reorg.next.recs[j] <;> cases h0 : st.recs[reorg.parent j] <;>
    simp_all [TrackA.Record.score]

lemma reorg_rate_le {K : ℕ} {st : TrackA.GameState K} (reorg : TrackA.ReorgMove K st)
    (j : Fin reorg.next.recs.length) :
    (reorg.next.recs[j]).rate ≤ (st.recs[reorg.parent j]).rate := by
  have hv := reorg.valid j
  cases h1 : reorg.next.recs[j] <;> cases h0 : st.recs[reorg.parent j]
  · simp only [h1, h0] at hv; rcases hv with ⟨_, rfl⟩; exact le_rfl
  · simp [h1, h0] at hv
  · simpa [TrackA.Record.rate] using st.rate_nonneg_of_get (reorg.parent j) h0
  · exact le_rfl

lemma reorg_upperVal_le {K : ℕ} {st : TrackA.GameState K} (reorg : TrackA.ReorgMove K st)
    (j : Fin reorg.next.recs.length) :
    (reorg.next.recs[j]).upperVal ≤ (st.recs[reorg.parent j]).upperVal := by
  have hv := reorg.valid j
  cases h1 : reorg.next.recs[j] <;> cases h0 : st.recs[reorg.parent j]
  · simp only [h1, h0] at hv; rcases hv with ⟨rfl, rfl⟩; exact le_rfl
  · simp [h1, h0] at hv
  · simp only [h1, h0] at hv; subst hv
    have hs := st.rate_nonneg_of_get (reorg.parent j) h0
    dsimp [TrackA.Record.upperVal]; linarith
  · simp only [h1, h0] at hv; subst hv; exact le_rfl

lemma reorg_isCloud {K : ℕ} {st : TrackA.GameState K} (reorg : TrackA.ReorgMove K st)
    (j : Fin reorg.next.recs.length) (hc : (reorg.next.recs[j]).isCloud = true) :
    (st.recs[reorg.parent j]).isCloud = true := by
  have hv := reorg.valid j
  cases h1 : reorg.next.recs[j] <;> cases h0 : st.recs[reorg.parent j] <;>
    simp_all [TrackA.Record.isCloud]

lemma update_score_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {st : TrackA.GameState K} {assign : TrackA.MinAssign X st}
    (upd : TrackA.UpdateMove W K h st assign) (j : Fin upd.next.recs.length) :
    (upd.next.recs[j]).score ≤ (st.recs[upd.parent j]).score := by
  have hv := upd.valid j
  cases h1 : upd.next.recs[j] <;> cases h0 : st.recs[upd.parent j]
  · simp only [h1, h0] at hv
    have hF := (TrackA.F_gain_bounds W hpos (assign.cloudDist (upd.parent j)) upd.Q hv.1).2
    dsimp [TrackA.Record.score]; nlinarith [hv.2.2.2.1]
  · simp [h1, h0] at hv
  · simp [h1, h0] at hv
  · simp only [h1, h0] at hv
    have hlog : ∑ y : Y, upd.Q y * Real.log (W.prob (assign.atomInput (upd.parent j)) y) ≤ 0 :=
      Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (upd.Q.nonneg y) (W.log_prob_le_zero _ y))
    dsimp [TrackA.Record.score]; nlinarith

lemma update_rate_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {st : TrackA.GameState K} {assign : TrackA.MinAssign X st}
    (upd : TrackA.UpdateMove W K h st assign) (j : Fin upd.next.recs.length) :
    (upd.next.recs[j]).rate ≤ (st.recs[upd.parent j]).rate := by
  have hv := upd.valid j
  cases h1 : upd.next.recs[j] <;> cases h0 : st.recs[upd.parent j]
  · simp only [h1, h0] at hv; dsimp [TrackA.Record.rate]; nlinarith [hv.1, hv.2.2.2.2]
  · simp [h1, h0] at hv
  · simp [h1, h0] at hv
  · exact le_rfl

lemma update_upperVal_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {st : TrackA.GameState K} {assign : TrackA.MinAssign X st}
    (upd : TrackA.UpdateMove W K h st assign) (j : Fin upd.next.recs.length) :
    (upd.next.recs[j]).upperVal ≤ (st.recs[upd.parent j]).upperVal := by
  have hsc := update_score_le hpos hh upd j
  have hrt := update_rate_le hh upd j
  cases h1 : upd.next.recs[j] <;> cases h0 : st.recs[upd.parent j] <;>
    simp_all [TrackA.Record.score, TrackA.Record.rate, TrackA.Record.upperVal] <;> linarith

lemma update_isCloud_iff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {h : ℝ} {st : TrackA.GameState K} {assign : TrackA.MinAssign X st}
    (upd : TrackA.UpdateMove W K h st assign) (j : Fin upd.next.recs.length) :
    (upd.next.recs[j]).isCloud = (st.recs[upd.parent j]).isCloud := by
  have hv := upd.valid j
  cases h1 : upd.next.recs[j] <;> cases h0 : st.recs[upd.parent j] <;>
    simp_all [TrackA.Record.isCloud]

lemma peakCloudScore_le_of_anc {K : ℕ} {C : ℝ} {st0 st1 : TrackA.GameState K}
    (anc : Fin st1.recs.length → Fin st0.recs.length)
    (hanc_score : ∀ i, (st1.recs[i]).score ≤ (st0.recs[anc i]).score)
    (hanc_cloud : ∀ i, (st1.recs[i]).isCloud = true → (st0.recs[anc i]).isCloud = true)
    (hne1 : (activeCloudIndices C st1).Nonempty) :
    ∃ hne0 : (activeCloudIndices C st0).Nonempty,
      peakCloudScore C st1 hne1 ≤ peakCloudScore C st0 hne0 := by
  classical
  have ⟨i, hi⟩ := hne1
  have hu : anc i ∈ activeCloudIndices C st0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hanc_cloud i (isCloud_of_mem_activeCloudIndices hi)⟩, ?_⟩
    exact ((Finset.mem_filter.mp hi).2).trans (hanc_score i)
  refine ⟨⟨anc i, hu⟩, ?_⟩
  unfold peakCloudScore
  apply Finset.sup'_le
  intro j hj
  have hju : anc j ∈ activeCloudIndices C st0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hanc_cloud j (isCloud_of_mem_activeCloudIndices hj)⟩, ?_⟩
    exact ((Finset.mem_filter.mp hj).2).trans (hanc_score j)
  exact (hanc_score j).trans (Finset.le_sup' (fun k : Fin st0.recs.length => (st0.recs[k]).score) hju)

/-- Segment-start binning wrapper: applies `reassignAvgToRank` then `exists_binRankRefs`. -/
noncomputable def initSegBinned {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {j0 : ℕ} (hj0 : j0 ≤ ctx.n) (yPref0 : Fin j0 → Y)
    {st0 : TrackA.GameState ctx.p.K}
    (hrate0 : ∀ i : Fin st0.recs.length, (st0.recs[i]).rate ≤ ctx.R)
    (m0_raw : MatchState ctx.p ctx.n ctx.M ctx.T st0 (realWeights ctx j0 hj0 yPref0))
    (hD0 : m0_raw.maxCost ≤ 10 * ctx.p.C) :
    BinnedMatch ctx.p ctx.n ctx.M ctx.T st0 (realWeights ctx j0 hj0 yPref0) :=
  let m0_re := m0_raw.reassignAvgToRank hD0
    (fun m => prefixProb_nonneg ctx.W ctx.enc m j0 hj0 yPref0)
    (fun m => prefixProb_le_one ctx.W ctx.enc m j0 hj0 yPref0)
  Classical.choose (exists_binRankRefs ctx.p ctx.hLN.hn hrate0 ctx.hLN.hRn_le m0_re)

lemma initSegBinned_spec {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {j0 : ℕ} (hj0 : j0 ≤ ctx.n) (yPref0 : Fin j0 → Y)
    {st0 : TrackA.GameState ctx.p.K}
    (hrate0 : ∀ i : Fin st0.recs.length, (st0.recs[i]).rate ≤ ctx.R)
    (m0_raw : MatchState ctx.p ctx.n ctx.M ctx.T st0 (realWeights ctx j0 hj0 yPref0))
    (hD0 : m0_raw.maxCost ≤ 10 * ctx.p.C) :
    let b0 := initSegBinned ctx hj0 yPref0 hrate0 m0_raw hD0
    b0.binned.maxCost ≤ m0_raw.maxCost + ctx.p.P * ctx.p.w ∧
    (b0.binned.isAveragedSeg →
      ∀ hne : (activeCloudIndices ctx.p.C st0).Nonempty,
      ∀ i ∈ activeCloudIndices ctx.p.C st0,
        peakCloudScore ctx.p.C st0 hne - ctx.p.t ≤ (st0.recs[i]).score →
        (st0.recs[i]).rate < ctx.p.s0) := by
  dsimp only [initSegBinned]
  set m0_re := m0_raw.reassignAvgToRank hD0
    (fun m => prefixProb_nonneg ctx.W ctx.enc m j0 hj0 yPref0)
    (fun m => prefixProb_le_one ctx.W ctx.enc m j0 hj0 yPref0)
  have hsp := Classical.choose_spec (exists_binRankRefs ctx.p ctx.hLN.hn hrate0 ctx.hLN.hRn_le m0_re)
  have hre := m0_raw.reassignAvgToRank_cost_le hD0
    (fun m => prefixProb_nonneg ctx.W ctx.enc m j0 hj0 yPref0)
    (fun m => prefixProb_le_one ctx.W ctx.enc m j0 hj0 yPref0)
  refine ⟨by linarith [hsp.1, hre], fun havg hne i hi hnear => ?_⟩
  exact m0_raw.reassignAvgToRank_peak_small hD0
    (fun m => prefixProb_nonneg ctx.W ctx.enc m j0 hj0 yPref0)
    (fun m => prefixProb_le_one ctx.W ctx.enc m j0 hj0 yPref0)
    (hsp.2.mp havg) hne hi hnear

/-- Whether static slot `slot` currently has an active descendant in `st` via `anc`. -/
def slotIsActive {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    {st0 st : TrackA.GameState p.K} {w0 : Fin M → ℝ}
    (b0 : BinnedMatch p n M T st0 w0) (anc : Fin st.recs.length → Fin st0.recs.length)
    (slot : RefSlot R p.w p.K) : Prop :=
  ∃ i ∈ activeIndices p.C st, b0.slotOf (anc i) = slot

/-- Whether static slot `slot` is a rank reference (rank cloud or rank atom). -/
def slotIsRankSlot {R w : ℝ} {K : ℕ} : RefSlot R w K → Prop
  | .rankCloud _ _ => True
  | .rankAtom => True
  | _ => False

/-- Classification of `b0.slotOf u` for any active segment-start index `u`. -/
lemma binned_slot_classify {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    {st0 : TrackA.GameState p.K} {w0 : Fin M → ℝ}
    (b0 : BinnedMatch p n M T st0 w0) {u : Fin st0.recs.length}
    (hu : u ∈ activeIndices p.C st0) :
    (match st0.recs[u], b0.binned.ref u with
      | .cloud _ _, .cloud (.rank _ _ _) => ∃ bs br, b0.slotOf u = .rankCloud bs br
      | .cloud _ _, .cloud .avg => b0.slotOf u = .avgCloud
      | .atom _, .atom (.rank _ _ _) => b0.slotOf u = .rankAtom
      | .atom _, .atom (.direct _) => b0.slotOf u = .direct ⟨u.1, lt_of_lt_of_le u.2 st0.len_le⟩
      | _, _ => False) := by
  have hv := b0.binned.valid u hu
  have hu_split := (activeIndices_split p.C st0 u).mp hu
  cases hg : st0.recs[u] with
  | cloud x s =>
    have hu_cl : u ∈ activeCloudIndices p.C st0 := by
      rcases hu_split with h | h
      · exact h
      · have := isAtom_of_mem_activeAtomIndices h; simp [hg, TrackA.Record.isCloud] at this
    cases hr : b0.binned.ref u with
    | atom _ => simp [hg, hr] at hv
    | cloud cref =>
      cases cref with
      | rank k hk1 hkM => exact (b0.rankCloud_bin_spec u hu_cl x s k hk1 hkM hg hr).1
      | avg => exact b0.avgCloud_slot u ⟨hu_cl, hr⟩
  | atom x =>
    have hu_at : u ∈ activeAtomIndices p.C st0 := by
      rcases hu_split with h | h
      · have := isCloud_of_mem_activeCloudIndices h; simp [hg, TrackA.Record.isCloud] at this
      · exact h
    cases hr : b0.binned.ref u with
    | cloud _ => simp [hg, hr] at hv
    | atom aref =>
      cases aref with
      | rank k hk1 hkM => exact b0.rankAtom_slot u ⟨hu_at, k, hk1, hkM, hr⟩
      | direct msg => exact b0.directAtom_slot u ⟨hu_at, msg, hr⟩

/-- Single-step coupled transition kernel on `X × Option Y`. -/
noncomputable def coupledStepProbOf {X Y : Type*} [Fintype X] [Fintype Y]
    (piHid : Simplex X) (go : X → Bool) (Qs' : X → Simplex Y) (e : X × Option Y) : ℝ :=
  match e.2 with
  | some y => if go e.1 then piHid e.1 * Qs' e.1 y else 0
  | none => if go e.1 then 0 else piHid e.1

lemma coupledStepProbOf_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (piHid : Simplex X) (go : X → Bool) (Qs' : X → Simplex Y) (e : X × Option Y) :
    0 ≤ coupledStepProbOf piHid go Qs' e := by
  rcases e with ⟨a, oy⟩
  cases oy with
  | none =>
    dsimp [coupledStepProbOf]; split_ifs <;> [exact le_rfl; exact piHid.nonneg a]
  | some y =>
    dsimp [coupledStepProbOf]; split_ifs <;> [exact mul_nonneg (piHid.nonneg a) ((Qs' a).nonneg y); exact le_rfl]

lemma coupledStepProbOf_sum_one {X Y : Type*} [Fintype X] [Fintype Y]
    (piHid : Simplex X) (go : X → Bool) (Qs' : X → Simplex Y) :
    ∑ e : X × Option Y, coupledStepProbOf piHid go Qs' e = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : X, (∑ oy : Option Y, coupledStepProbOf piHid go Qs' (a, oy)) = piHid a := by
    intro a
    rw [Fintype.sum_option]
    dsimp [coupledStepProbOf]
    by_cases hga : go a = true
    · simp only [hga, ↓reduceIte, zero_add, ← Finset.mul_sum, (Qs' a).sum_eq_one, mul_one]
    · simp [hga]
  simp_rw [hinner, piHid.sum_eq_one]

/-- Active segment-start direct-atom ancestors still having an active atom descendant in `st`. -/
noncomputable def activeDirectAncs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    {st0 st : TrackA.GameState p.K} {w0 : Fin M → ℝ}
    (b0 : BinnedMatch p n M T st0 w0) (anc : Fin st.recs.length → Fin st0.recs.length) :
    Finset (Fin st0.recs.length) := by
  classical
  exact ((activeAtomIndices p.C st).image anc).filter (fun u =>
    match st0.recs[u], b0.binned.ref u with
    | .atom _, .atom (.direct _) => true
    | _, _ => false)

/-- All active segment-local state and invariants for a running coupled segment. -/
structure SegData {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : ℕ) (hs : s ≤ ctx.n)
    (st : TrackA.GameState ctx.p.K) (j : ℕ) (hj : j ≤ s) (yPref : Fin j → Y) where
  segIdx : ℕ
  hsegIdx : segIdx < Nseg ctx.p
  s0 : ℕ
  hs0 : s0 ≤ s
  hsegStep_lt : s - s0 < Hsteps ctx.p ctx.n
  j0 : ℕ
  hj0_le : j0 ≤ j
  hj0_s0 : j0 ≤ s0
  yPref0 : Fin j0 → Y
  hyPref0 : ∀ r : Fin j0, yPref ⟨r.1, lt_of_lt_of_le r.2 hj0_le⟩ = yPref0 r
  hseg_real_le : j - j0 ≤ s - s0
  st0 : TrackA.GameState ctx.p.K
  hrate0 : ∀ i : Fin st0.recs.length, (st0.recs[i]).rate ≤ ctx.R
  m0_raw : MatchState ctx.p ctx.n ctx.M ctx.T st0 (realWeights ctx j0 (hj0_le.trans (hj.trans hs)) yPref0)
  hD0 : m0_raw.maxCost ≤ 10 * ctx.p.C
  b0 : BinnedMatch ctx.p ctx.n ctx.M ctx.T st0 (realWeights ctx j0 (hj0_le.trans (hj.trans hs)) yPref0)
  hb0_cost : b0.binned.maxCost ≤ m0_raw.maxCost + ctx.p.P * ctx.p.w
  hpeak0_small : b0.binned.isAveragedSeg →
    ∀ hne : (activeCloudIndices ctx.p.C st0).Nonempty,
    ∀ i ∈ activeCloudIndices ctx.p.C st0,
      peakCloudScore ctx.p.C st0 hne - ctx.p.t ≤ (st0.recs[i]).score →
      (st0.recs[i]).rate < ctx.p.s0
  anc : Fin st.recs.length → Fin st0.recs.length
  hanc_score : ∀ i, (st.recs[i]).score ≤ (st0.recs[anc i]).score
  hanc_rate : ∀ i, (st.recs[i]).rate ≤ (st0.recs[anc i]).rate
  hanc_cloud : ∀ i, (st.recs[i]).isCloud = true → (st0.recs[anc i]).isCloud = true
  hanc_atom_inj : ∀ i₁ i₂, (st0.recs[anc i₁]).isCloud = false → anc i₁ = anc i₂ → i₁ = i₂
  cumZ0 : ℝ
  segVirtScore : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ
  segRealScore : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ
  segDisc : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ
  segDrift : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ
  segZ : ℝ
  hsegZ_le : segZ ≤ (((s - s0 : ℕ) : ℝ) / (ctx.n : ℝ)) * Real.log (Fintype.card Y : ℝ)
  segOneSubPGo : ℝ
  hsegOneSubPGo_nn : 0 ≤ segOneSubPGo
  hslot_eq : ∀ slot, slotIsActive b0 anc slot →
    segVirtScore slot + segZ - segRealScore slot = segDrift slot + segDisc slot
  hanc_virt : ∀ i ∈ activeIndices ctx.p.C st,
    match st.recs[i], st0.recs[anc i], b0.binned.ref (anc i) with
    | .cloud x' s', .cloud x0 s0_r, .cloud (.rank _ _ _) =>
        x' - x0 - b0.priceOf (b0.slotOf (anc i)) * (s0_r - s') ≤ segVirtScore (b0.slotOf (anc i))
    | .cloud x' s', .cloud x0 s0_r, .cloud .avg =>
        x' - x0 - ctx.p.P * (s0_r - s') ≤ segVirtScore .avgCloud
    | .atom x', .atom x0, .atom (.rank _ _ _) =>
        x' - x0 ≤ segVirtScore .rankAtom
    | .atom x', .atom x0, .atom (.direct _) =>
        x' - x0 ≤ segVirtScore (b0.slotOf (anc i))
    | _, _, _ => True
  hslot_surv : ∀ i ∈ activeIndices ctx.p.C st,
    let w0 := realWeights ctx j0 (hj0_le.trans (hj.trans hs)) yPref0
    let w1 := realWeights ctx j (hj.trans hs) yPref
    let mult := fun m => segFactor ctx.W ctx.enc m hj0_le (hj.trans hs) yPref
    match st0.recs[anc i], b0.binned.ref (anc i) with
    | .cloud _ _, .cloud (.rank k _ _) =>
        let q := b0.priceOf (b0.slotOf (anc i))
        0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / q) ∧
        segRealScore (b0.slotOf (anc i)) = B_q ctx.n q (topSet w0 k) mult ∧
        -ctx.p.J * (((s - s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ segRealScore (b0.slotOf (anc i))
    | .cloud _ _, .cloud .avg =>
        (∀ m ∈ topSet w0 ctx.T, 0 < w1 m) ∧
        segRealScore .avgCloud = B_avg ctx.n (topSet w0 ctx.T) mult ∧
        -ctx.W.L * (((s - s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ segRealScore .avgCloud
    | .atom _, .atom (.rank k _ _) =>
        0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / (1 : ℝ)) ∧
        segRealScore .rankAtom = B_q ctx.n 1 (topSet w0 k) mult ∧
        -ctx.p.J * (((s - s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ segRealScore .rankAtom
    | .atom _, .atom (.direct msg) =>
        0 < w1 msg ∧
        segRealScore (b0.slotOf (anc i)) = B_dir ctx.n mult msg
    | _, _ => False
  dirStartCard : ℕ
  hdirStartCard_le : dirStartCard ≤ ctx.p.K
  dirAlive : Finset (Fin st0.recs.length)
  hdirAlive_eq : dirAlive = activeDirectAncs b0 anc
  hdirAlive_card_le : dirAlive.card ≤ dirStartCard
  modCount : Fin st0.recs.length → ℕ
  hdir_bal : ∀ u ∈ dirAlive, ∀ v ∈ dirAlive, modCount u ≤ modCount v + 1
  hdir_mean : ∀ _hne : dirAlive.Nonempty,
    (∑ u ∈ dirAlive, (modCount u : ℝ)) / (dirAlive.card : ℝ) ≤
      ctx.p.t * ((s - s0 : ℕ) : ℝ) + Real.log ((dirStartCard : ℝ) / (dirAlive.card : ℝ))
  hdrift_le : ∀ slot,
    segDrift slot ≤
      50 * ctx.p.C ^ 2 * ctx.p.t * (((s - s0 : ℕ) : ℝ) / (ctx.n : ℝ)) +
      (1 + Real.log (Fintype.card Y : ℝ)) * segOneSubPGo +
      (match slot with
       | .direct idx => if h : idx.1 < st0.recs.length then ctx.W.L * ((modCount ⟨idx.1, h⟩ : ℝ) / (ctx.n : ℝ)) else 0
       | _ => 0)
  fullCount : ℕ
  dropCount : ℕ
  emptyCount : ℕ
  hsegIdx_eq : segIdx = fullCount + dropCount + emptyCount
  hfull_steps : fullCount * Hsteps ctx.p ctx.n ≤ s0
  hdrop_peak : ∀ hne : (activeCloudIndices ctx.p.C st0).Nonempty,
    (dropCount : ℝ) * (ctx.p.t / 4) ≤ -peakCloudScore ctx.p.C st0 hne
  hdrop_le : (dropCount : ℝ) * (ctx.p.t / 4) ≤ 5 * ctx.p.C
  hempty_le : emptyCount ≤ 1
  hempty_clouds : emptyCount = 1 → activeCloudIndices ctx.p.C st0 = ∅
  havg_peak_ok : b0.binned.isAveragedSeg →
    ∃ hne0 : (activeCloudIndices ctx.p.C st0).Nonempty,
    ∃ hne : (activeCloudIndices ctx.p.C st).Nonempty,
      peakCloudScore ctx.p.C st0 hne0 - ctx.p.t / 4 ≤ peakCloudScore ctx.p.C st hne

/-- Phase of the coupled dual-clock simulator at step `s ≤ n`. -/
inductive SimPhase {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : ℕ) (hs : s ≤ ctx.n)
    (st : TrackA.GameState ctx.p.K) (j : ℕ) (hj : j ≤ s) (yPref : Fin j → Y) where
  | running (hs_lt : s < ctx.n) (seg : SegData ctx s hs st j hj yPref)
  | finishedNormal (hs_eq : s = ctx.n)
      (m : MatchState ctx.p ctx.n ctx.M ctx.T st (realWeights ctx j (hj.trans hs) yPref))
  | finishedEarly
      (st_t : TrackA.GameState ctx.p.K)
      (m : MatchState ctx.p ctx.n ctx.M ctx.T st_t (realWeights ctx j (hj.trans hs) yPref))
      (hD : 10 * ctx.p.C ≤ m.maxCost)
      (hcore_imp : hasActiveCore ctx.p.C st → hasActiveCore ctx.p.C st_t)

/-- Complete deterministic simulator state at virtual step `s ≤ n`. -/
structure SimState {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : ℕ) (hs : s ≤ ctx.n) where
  st : TrackA.GameState ctx.p.K
  hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ ctx.R
  hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ ctx.R
  strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
    (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st
  j : ℕ
  hj : j ≤ s
  yPref : Fin j → Y
  phase : SimPhase ctx s hs st j hj yPref
  cumVirtEnt : ℝ
  hcumVirtEnt_le : cumVirtEnt ≤ ((s : ℝ) / (ctx.n : ℝ)) * Real.log (Fintype.card Y : ℝ)
  cumRealEnt : ℝ
  cumZ : ℝ
  uncountedVirtEnt : ℝ
  huncounted_le : uncountedVirtEnt ≤ ((s : ℝ) / (ctx.n : ℝ)) * Real.log (Fintype.card Y : ℝ)
  huncounted_zero_run : ∀ hs_lt seg, phase = .running hs_lt seg → uncountedVirtEnt = 0
  huncounted_zero_norm : ∀ hs_eq m, phase = .finishedNormal hs_eq m → uncountedVirtEnt = 0
  hvirt_split : cumVirtEnt = cumRealEnt + cumZ + uncountedVirtEnt
  hcumZ_seg : ∀ hs_lt seg, phase = .running hs_lt seg → cumZ = seg.cumZ0 + seg.segZ
  cumPause : ℕ
  hcumPause_run : ∀ hs_lt seg, phase = .running hs_lt seg → j + cumPause = s
  hcumPause_norm : ∀ hs_eq m, phase = .finishedNormal hs_eq m → j + cumPause = s
  cumOneSubPGo : ℝ
  completedSegs : ℕ
  hcompletedSegs : completedSegs ≤ Nseg ctx.p
  hcompletedSegs_run : ∀ hs_lt seg, phase = .running hs_lt seg → completedSegs = seg.segIdx
  completedSteps : ℕ
  hcompletedSteps : completedSteps ≤ s
  hcompletedSteps_run : ∀ hs_lt seg, phase = .running hs_lt seg → completedSteps = seg.s0
  completedOneSubPGo : ℝ
  hcompletedOneSubPGo_le : completedOneSubPGo ≤ cumOneSubPGo
  hcompletedOneSubPGo_run : ∀ hs_lt seg, phase = .running hs_lt seg →
    completedOneSubPGo + seg.segOneSubPGo = cumOneSubPGo
  cumSegErr : ℝ

lemma SimPhase.running_inj {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {st : TrackA.GameState ctx.p.K}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {hs1 hs2 : s < ctx.n} {seg1 seg2 : SegData ctx s hs st j hj yPref}
    (h : (SimPhase.running hs1 seg1 : SimPhase ctx s hs st j hj yPref) = .running hs2 seg2) :
    seg1 = seg2 := by
  cases h; rfl

lemma SimPhase.finishedEarly_ne_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {st : TrackA.GameState ctx.p.K}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {st_t : TrackA.GameState ctx.p.K}
    {m : MatchState ctx.p ctx.n ctx.M ctx.T st_t (realWeights ctx j (hj.trans hs) yPref)}
    {hD : 10 * ctx.p.C ≤ m.maxCost} {hcore : hasActiveCore ctx.p.C st → hasActiveCore ctx.p.C st_t}
    {hs_lt : s < ctx.n} {seg : SegData ctx s hs st j hj yPref}
    (h : (SimPhase.finishedEarly st_t m hD hcore : SimPhase ctx s hs st j hj yPref) = .running hs_lt seg) :
    False := nomatch h

lemma SimPhase.finishedEarly_ne_finishedNormal {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {st : TrackA.GameState ctx.p.K}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {st_t : TrackA.GameState ctx.p.K}
    {m : MatchState ctx.p ctx.n ctx.M ctx.T st_t (realWeights ctx j (hj.trans hs) yPref)}
    {hD : 10 * ctx.p.C ≤ m.maxCost} {hcore : hasActiveCore ctx.p.C st → hasActiveCore ctx.p.C st_t}
    {hs_eq : s = ctx.n} {m2 : MatchState ctx.p ctx.n ctx.M ctx.T st (realWeights ctx j (hj.trans hs) yPref)}
    (h : (SimPhase.finishedEarly st_t m hD hcore : SimPhase ctx s hs st j hj yPref) = .finishedNormal hs_eq m2) :
    False := nomatch h

lemma SimPhase.finishedNormal_ne_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {st : TrackA.GameState ctx.p.K}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {hs_eq : s = ctx.n} {m : MatchState ctx.p ctx.n ctx.M ctx.T st (realWeights ctx j (hj.trans hs) yPref)}
    {hs_lt : s < ctx.n} {seg : SegData ctx s hs st j hj yPref}
    (h : (SimPhase.finishedNormal hs_eq m : SimPhase ctx s hs st j hj yPref) = .running hs_lt seg) :
    False := nomatch h

lemma SimPhase.running_ne_finishedNormal {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {st : TrackA.GameState ctx.p.K}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {hs_lt : s < ctx.n} {seg : SegData ctx s hs st j hj yPref}
    {hs_eq : s = ctx.n} {m : MatchState ctx.p ctx.n ctx.M ctx.T st (realWeights ctx j (hj.trans hs) yPref)}
    (h : (SimPhase.running hs_lt seg : SimPhase ctx s hs st j hj yPref) = .finishedNormal hs_eq m) :
    False := nomatch h

/-- Segment-boundary potential `D_boundary + Z_boundary` used for DH §5 telescoping. -/
noncomputable def boundaryPot {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (sim : SimState ctx s hs) : ℝ :=
  match sim.phase with
  | .running _ seg => seg.m0_raw.maxCost + seg.cumZ0
  | .finishedNormal _ m => m.maxCost + sim.cumZ
  | .finishedEarly _ m _ _ => m.maxCost + sim.cumZ

lemma SimState.completedSegs_eq_of_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} (sim : SimState ctx s hs)
    {hs_lt : s < ctx.n} {seg : SegData ctx s hs sim.st sim.j sim.hj sim.yPref}
    (hph : sim.phase = .running hs_lt seg) :
    sim.completedSegs = seg.segIdx :=
  sim.hcompletedSegs_run hs_lt seg hph

section
open Classical

/-- Canonical rank `(k, hk1, hkM)` attached to an active `rankCloud` or `rankAtom` slot in `st_mid`. -/
noncomputable def activeRankOfSlot {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n}
    {st : TrackA.GameState ctx.p.K} {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    {st_mid : TrackA.GameState ctx.p.K}
    (anc_mid : Fin st_mid.recs.length → Fin seg.st0.recs.length)
    (slot : RefSlot ctx.R ctx.p.w ctx.p.K) : Option { k : ℕ // 1 ≤ k ∧ k ≤ ctx.M } :=
  if hact : slotIsActive seg.b0 anc_mid slot then
    let i := Classical.choose hact
    match seg.b0.binned.ref (anc_mid i) with
    | .cloud (.rank k hk1 hkM) => some ⟨k, hk1, hkM⟩
    | .atom (.rank k hk1 hkM) => some ⟨k, hk1, hkM⟩
    | _ => none
  else none

end

lemma activeRankOfSlot_cloud_eq {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n}
    {st : TrackA.GameState ctx.p.K} {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    {st_mid : TrackA.GameState ctx.p.K}
    (anc_mid : Fin st_mid.recs.length → Fin seg.st0.recs.length)
    (hanc_sc : ∀ i, (st_mid.recs[i]).score ≤ (seg.st0.recs[anc_mid i]).score)
    {i : Fin st_mid.recs.length} (hi : i ∈ activeIndices ctx.p.C st_mid)
    {x0 s0_r : ℝ} {k : ℕ} {hk1 : 1 ≤ k} {hkM : k ≤ ctx.M}
    (hgu : seg.st0.recs[anc_mid i] = .cloud x0 s0_r)
    (hru : seg.b0.binned.ref (anc_mid i) = .cloud (.rank k hk1 hkM)) :
    activeRankOfSlot seg anc_mid (seg.b0.slotOf (anc_mid i)) = some ⟨k, hk1, hkM⟩ := by
  classical
  have hact : slotIsActive seg.b0 anc_mid (seg.b0.slotOf (anc_mid i)) := ⟨i, hi, rfl⟩
  unfold activeRankOfSlot
  simp only [hact, ↓reduceDIte]
  set i0 := Classical.choose hact
  have hi0 : i0 ∈ activeIndices ctx.p.C st_mid := (Classical.choose_spec hact).1
  have hslot_eq : seg.b0.slotOf (anc_mid i0) = seg.b0.slotOf (anc_mid i) := (Classical.choose_spec hact).2
  have hu : anc_mid i ∈ activeIndices ctx.p.C seg.st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (hanc_sc i)⟩
  have hu0 : anc_mid i0 ∈ activeIndices ctx.p.C seg.st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi0).2).trans (hanc_sc i0)⟩
  have hcl_u : anc_mid i ∈ activeCloudIndices ctx.p.C seg.st0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hu).2⟩
    change (seg.st0.recs[anc_mid i]).isCloud = true; rw [hgu]; rfl
  obtain ⟨bs, br, hbsbr⟩ := (seg.b0.rankCloud_bin_spec (anc_mid i) hcl_u x0 s0_r k hk1 hkM hgu hru).1
  have hcl0 := binned_slot_classify seg.b0 hu0
  have hv0 := seg.b0.binned.valid (anc_mid i0) hu0
  cases hg0 : seg.st0.recs[anc_mid i0] with
  | cloud x0' s0' =>
    cases hr0 : seg.b0.binned.ref (anc_mid i0) with
    | atom _ => simp [hg0, hr0] at hv0
    | cloud c0 =>
      cases c0 with
      | avg =>
        simp only [hg0, hr0] at hcl0
        rw [hcl0, hbsbr] at hslot_eq; cases hslot_eq
      | rank k0 hk1₀ hkM₀ =>
        have hcl_u0 : anc_mid i0 ∈ activeCloudIndices ctx.p.C seg.st0 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hu0).2⟩
          change (seg.st0.recs[anc_mid i0]).isCloud = true; rw [hg0]; rfl
        have hk_eq : k0 = k := seg.b0.rankCloud_same_rank (anc_mid i0) (anc_mid i) hcl_u0 hcl_u
          k0 hk1₀ hkM₀ k hk1 hkM hr0 hru hslot_eq
        simp only [Option.some.injEq, Subtype.mk.injEq]
        exact hk_eq
  | atom x0' =>
    cases hr0 : seg.b0.binned.ref (anc_mid i0) with
    | cloud _ => simp [hg0, hr0] at hv0
    | atom a0 =>
      cases a0 with
      | rank _ _ _ =>
        simp only [hg0, hr0] at hcl0
        rw [hcl0, hbsbr] at hslot_eq; cases hslot_eq
      | direct _ =>
        simp only [hg0, hr0] at hcl0
        rw [hcl0, hbsbr] at hslot_eq; cases hslot_eq

lemma activeRankOfSlot_atom_eq {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n}
    {st : TrackA.GameState ctx.p.K} {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    {st_mid : TrackA.GameState ctx.p.K}
    (anc_mid : Fin st_mid.recs.length → Fin seg.st0.recs.length)
    (hanc_sc : ∀ i, (st_mid.recs[i]).score ≤ (seg.st0.recs[anc_mid i]).score)
    {i : Fin st_mid.recs.length} (hi : i ∈ activeIndices ctx.p.C st_mid)
    {x0 : ℝ} {k : ℕ} {hk1 : 1 ≤ k} {hkM : k ≤ ctx.M}
    (hgu : seg.st0.recs[anc_mid i] = .atom x0)
    (hru : seg.b0.binned.ref (anc_mid i) = .atom (.rank k hk1 hkM)) :
    activeRankOfSlot seg anc_mid .rankAtom = some ⟨k, hk1, hkM⟩ := by
  classical
  have hu : anc_mid i ∈ activeIndices ctx.p.C seg.st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (hanc_sc i)⟩
  have hu_at : anc_mid i ∈ activeAtomIndices ctx.p.C seg.st0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hu).2⟩
    change (seg.st0.recs[anc_mid i]).isCloud = false; rw [hgu]; rfl
  have hslot_i : seg.b0.slotOf (anc_mid i) = .rankAtom :=
    seg.b0.rankAtom_slot (anc_mid i) ⟨hu_at, k, hk1, hkM, hru⟩
  have hact : slotIsActive seg.b0 anc_mid .rankAtom := ⟨i, hi, hslot_i⟩
  unfold activeRankOfSlot
  simp only [hact, ↓reduceDIte]
  set i0 := Classical.choose hact
  have hi0 : i0 ∈ activeIndices ctx.p.C st_mid := (Classical.choose_spec hact).1
  have hslot0 : seg.b0.slotOf (anc_mid i0) = .rankAtom := (Classical.choose_spec hact).2
  have hu0 : anc_mid i0 ∈ activeIndices ctx.p.C seg.st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi0).2).trans (hanc_sc i0)⟩
  have hcl0 := binned_slot_classify seg.b0 hu0
  have hv0 := seg.b0.binned.valid (anc_mid i0) hu0
  cases hg0 : seg.st0.recs[anc_mid i0] with
  | cloud x0' s0' =>
    cases hr0 : seg.b0.binned.ref (anc_mid i0) with
    | atom _ => simp [hg0, hr0] at hv0
    | cloud c0 =>
      cases c0 with
      | avg => simp only [hg0, hr0] at hcl0; rw [hcl0] at hslot0; cases hslot0
      | rank _ _ _ => simp only [hg0, hr0] at hcl0; obtain ⟨_, _, h⟩ := hcl0; rw [h] at hslot0; cases hslot0
  | atom x0' =>
    cases hr0 : seg.b0.binned.ref (anc_mid i0) with
    | cloud _ => simp [hg0, hr0] at hv0
    | atom a0 =>
      cases a0 with
      | direct _ => simp only [hg0, hr0] at hcl0; rw [hcl0] at hslot0; cases hslot0
      | rank k0 hk1₀ hkM₀ =>
        have hu0_at : anc_mid i0 ∈ activeAtomIndices ctx.p.C seg.st0 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hu0).2⟩
          change (seg.st0.recs[anc_mid i0]).isCloud = false; rw [hg0]; rfl
        have hk_eq : k0 = k := seg.b0.rankAtom_same_rank (anc_mid i0) (anc_mid i) hu0_at hu_at
          k0 hk1₀ hkM₀ k hk1 hkM hr0 hru
        simp only [Option.some.injEq, Subtype.mk.injEq]
        exact hk_eq

/-- Bundled one-step evaluation data for a running coupled step `s < n`.
    Shared single source of truth for `stepSimState`, `coupledStepProb`, `PauseBudget`, and `SegmentComparison`. -/
structure StepInfo {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K} {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) where
  reorg : TrackA.ReorgMove ctx.p.K st
  updFn : (assign : TrackA.MinAssign X reorg.next) →
    TrackA.UpdateMove (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K (1 / (ctx.n : ℝ)) reorg.next assign
  nextStratFn : (assign : TrackA.MinAssign X reorg.next) →
    TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - (s + 1)) (1 / (ctx.n : ℝ))) (updFn assign).next
  ancMid : Fin reorg.next.recs.length → Fin seg.st0.recs.length
  dirAncNow : Finset (Fin seg.st0.recs.length)
  aTrue : Fin seg.st0.recs.length → X
  modSet : Finset (Fin seg.st0.recs.length)
  aVirt : Fin seg.st0.recs.length → X
  piSlot : RefSlot ctx.R ctx.p.w ctx.p.K → Simplex X
  piTildeSlot : RefSlot ctx.R ctx.p.w ctx.p.K → Simplex X
  piVirtSlot : RefSlot ctx.R ctx.p.w ctx.p.K → Simplex X
  piHid : Simplex X
  assignOf : X → TrackA.MinAssign X reorg.next
  QOf : X → Simplex Y
  allow : Finset Y
  δ : ℝ
  go : X → Bool
  pGo : ℝ
  Qs' : X → Simplex Y
  Qbar : Simplex Y
  stepProb : X × Option Y → ℝ
  isJoint : X × Option Y → Bool
  lVirt : RefSlot ctx.R ctx.p.w ctx.p.K → X → ℝ
  lReal : RefSlot ctx.R ctx.p.w ctx.p.K → Y → ℝ
  stepZ : X × Option Y → ℝ
  stepX : RefSlot ctx.R ctx.p.w ctx.p.K → X × Option Y → ℝ
  stepMu : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ

/-- Active `reorg` parent inherits activity in `st`. -/
lemma reorg_parent_mem_activeIndices {K : ℕ} {C : ℝ} {st : TrackA.GameState K}
    (reorg : TrackA.ReorgMove K st) {i : Fin reorg.next.recs.length}
    (hi : i ∈ activeIndices C reorg.next) :
    reorg.parent i ∈ activeIndices C st := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have h1 : -5 * C ≤ (reorg.next.recs[i]).score := (Finset.mem_filter.mp hi).2
  rwa [reorg_score_eq] at h1

/-- Active `update` parent inherits activity in `st`. -/
lemma update_parent_mem_activeIndices {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} {C h : ℝ} (hh : 0 ≤ h)
    {st : TrackA.GameState K} {assign : TrackA.MinAssign X st}
    (upd : TrackA.UpdateMove W K h st assign) {i : Fin upd.next.recs.length}
    (hi : i ∈ activeIndices C upd.next) :
    upd.parent i ∈ activeIndices C st := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact ((Finset.mem_filter.mp hi).2).trans (update_score_le hpos hh upd i)

/-- Active `rankCloud` slot survival witness in `st_mid`. -/
lemma slot_rankCloud_surv {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n}
    {st : TrackA.GameState ctx.p.K} {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (reorg : TrackA.ReorgMove ctx.p.K st)
    (bs : Fin (Nat.floor (ctx.R / ctx.p.w) + 1)) (br : Fin (Nat.floor ((ctx.R + 1) / ctx.p.w) + 1))
    (hact : slotIsActive seg.b0 (fun i => seg.anc (reorg.parent i)) (.rankCloud bs br)) :
    let ancMid := fun i => seg.anc (reorg.parent i)
    let w0 := realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0
    let mult := fun m => segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref
    let q := seg.b0.priceOf (.rankCloud bs br)
    ∃ k hk1 hkM,
      activeRankOfSlot seg ancMid (.rankCloud bs br) = some ⟨k, hk1, hkM⟩ ∧
      0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / q) := by
  classical
  dsimp only
  obtain ⟨i, hi, hslot⟩ := hact
  have hp : reorg.parent i ∈ activeIndices ctx.p.C st := reorg_parent_mem_activeIndices reorg hi
  have hu : seg.anc (reorg.parent i) ∈ activeIndices ctx.p.C seg.st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hp).2).trans (seg.hanc_score _)⟩
  have hcl := binned_slot_classify seg.b0 hu
  have hsurv := seg.hslot_surv (reorg.parent i) hp
  cases hg : seg.st0.recs[seg.anc (reorg.parent i)] with
  | cloud x0 s0_r =>
    cases hr : seg.b0.binned.ref (seg.anc (reorg.parent i)) with
    | atom _ => simp [hg, hr] at hsurv
    | cloud c =>
      cases c with
      | avg => simp only [hg, hr] at hcl; rw [hcl] at hslot; cases hslot
      | rank k hk1 hkM =>
        simp only [hg, hr] at hsurv
        have hark := activeRankOfSlot_cloud_eq seg (fun l => seg.anc (reorg.parent l))
          (fun l => by rw [reorg_score_eq]; exact seg.hanc_score (reorg.parent l)) hi hg hr
        rw [hslot] at hark hsurv
        exact ⟨k, hk1, hkM, hark, hsurv.1⟩
  | atom x0 =>
    cases hr : seg.b0.binned.ref (seg.anc (reorg.parent i)) with
    | cloud _ => simp [hg, hr] at hsurv
    | atom a =>
      cases a with
      | rank _ _ _ => simp only [hg, hr] at hcl; rw [hcl] at hslot; cases hslot
      | direct _ => simp only [hg, hr] at hcl; rw [hcl] at hslot; cases hslot

/-- Active `rankAtom` slot survival witness in `st_mid`. -/
lemma slot_rankAtom_surv {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n}
    {st : TrackA.GameState ctx.p.K} {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (reorg : TrackA.ReorgMove ctx.p.K st)
    (hact : slotIsActive seg.b0 (fun i => seg.anc (reorg.parent i)) .rankAtom) :
    let ancMid := fun i => seg.anc (reorg.parent i)
    let w0 := realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0
    let mult := fun m => segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref
    ∃ k hk1 hkM,
      activeRankOfSlot seg ancMid .rankAtom = some ⟨k, hk1, hkM⟩ ∧
      0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / (1 : ℝ)) := by
  classical
  dsimp only
  obtain ⟨i, hi, hslot⟩ := hact
  have hp : reorg.parent i ∈ activeIndices ctx.p.C st := reorg_parent_mem_activeIndices reorg hi
  have hu : seg.anc (reorg.parent i) ∈ activeIndices ctx.p.C seg.st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hp).2).trans (seg.hanc_score _)⟩
  have hcl := binned_slot_classify seg.b0 hu
  have hsurv := seg.hslot_surv (reorg.parent i) hp
  cases hg : seg.st0.recs[seg.anc (reorg.parent i)] with
  | cloud x0 s0_r =>
    cases hr : seg.b0.binned.ref (seg.anc (reorg.parent i)) with
    | atom _ => simp [hg, hr] at hsurv
    | cloud c =>
      cases c with
      | avg => simp only [hg, hr] at hcl; rw [hcl] at hslot; cases hslot
      | rank _ _ _ => simp only [hg, hr] at hcl; obtain ⟨_, _, h⟩ := hcl; rw [h] at hslot; cases hslot
  | atom x0 =>
    cases hr : seg.b0.binned.ref (seg.anc (reorg.parent i)) with
    | cloud _ => simp [hg, hr] at hsurv
    | atom a =>
      cases a with
      | direct _ => simp only [hg, hr] at hcl; rw [hcl] at hslot; cases hslot
      | rank k hk1 hkM =>
        simp only [hg, hr] at hsurv
        have hark := activeRankOfSlot_atom_eq seg (fun l => seg.anc (reorg.parent l))
          (fun l => by rw [reorg_score_eq]; exact seg.hanc_score (reorg.parent l)) hi hg hr
        exact ⟨k, hk1, hkM, hark, hsurv.1⟩

section
open Classical

/-- Exact single-step evaluation of a running coupled step `s < n` (in transparent term mode). -/
noncomputable def evalStep {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) :
    StepInfo ctx hs_lt seg :=
  let unp := maxStrategyUncons hs_lt strat
  let reorg := unp.1
  let updFn := unp.2.1
  let nextStratFn := unp.2.2
  let ancMid : Fin reorg.next.recs.length → Fin seg.st0.recs.length := fun i => seg.anc (reorg.parent i)
  let w0 := realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0
  let mult : Fin ctx.M → ℝ := fun m => segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref
  let aReal : Fin ctx.M → X := fun m => ctx.enc.encode ⟨j, lt_of_le_of_lt hj hs_lt⟩ m yPref
  let a₀ : X := Classical.choice ‹Nonempty X›
  let dirAncNow : Finset (Fin seg.st0.recs.length) := activeDirectAncs seg.b0 ancMid
  let aTrue : Fin seg.st0.recs.length → X := fun u =>
    match seg.b0.binned.ref u with
    | .atom (.direct msg) => aReal msg
    | _ => a₀
  let modSize : ℕ :=
    Fintype.card X * Nat.floor (ctx.p.t * (dirAncNow.card : ℝ) / (Fintype.card X : ℝ))
  let modSet : Finset (Fin seg.st0.recs.length) :=
    if seg.b0.binned.isAveragedSeg then ∅ else pickSmallest seg.modCount modSize dirAncNow
  let aVirt : Fin seg.st0.recs.length → X :=
    if seg.b0.binned.isAveragedSeg then aTrue else balancedModInput modSet aTrue
  let piSlot : RefSlot ctx.R ctx.p.w ctx.p.K → Simplex X := fun slot =>
    match slot with
    | .rankCloud bs br =>
      if hact : slotIsActive seg.b0 ancMid (.rankCloud bs br) then
        let hex := slot_rankCloud_surv seg reorg bs br hact
        let k := Classical.choose hex
        let hk := Classical.choose_spec hex
        let hk1 := Classical.choose hk
        let hrest := Classical.choose_spec hk
        let hkM := Classical.choose hrest
        let hpos := (Classical.choose_spec hrest).2
        rankInputDist (seg.b0.priceOf (.rankCloud bs br)) (topSet w0 k) mult aReal
          (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hpos
      else Simplex.uniform
    | .avgCloud =>
      avgInputDist (topSet w0 ctx.T)
        (Finset.card_pos.mp (by rw [card_topSet w0 ctx.hLN.hT_le]; exact ctx.hLN.hT1)) aReal
    | .rankAtom =>
      if hact : slotIsActive seg.b0 ancMid .rankAtom then
        let hex := slot_rankAtom_surv seg reorg hact
        let k := Classical.choose hex
        let hk := Classical.choose_spec hex
        let hk1 := Classical.choose hk
        let hrest := Classical.choose_spec hk
        let hkM := Classical.choose hrest
        let hpos := (Classical.choose_spec hrest).2
        rankInputDist 1 (topSet w0 k) mult aReal
          (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hpos
      else Simplex.uniform
    | .direct _ => Simplex.uniform
  let piTildeSlot : RefSlot ctx.R ctx.p.w ctx.p.K → Simplex X := fun slot =>
    pruneDist (piSlot slot) ctx.p.ξ_pos (by linarith [ctx.p.d_mul_ξ_le_half])
  let piVirtSlot : RefSlot ctx.R ctx.p.w ctx.p.K → Simplex X := fun slot =>
    match slot with
    | .rankCloud _ _ =>
      if seg.b0.binned.isAveragedSeg then
        mixUnifDist (piTildeSlot slot) ctx.p.ht_pos.le ctx.p.t_le_one
      else piTildeSlot slot
    | .avgCloud =>
      mixUnifDist (piSlot .avgCloud) ctx.p.ht_pos.le ctx.p.t_le_one
    | _ => piTildeSlot slot
  let piHid : Simplex X :=
    if slotIsActive seg.b0 ancMid .rankAtom then piTildeSlot .rankAtom else Simplex.uniform
  let assignOf : X → TrackA.MinAssign X reorg.next := fun a =>
    { cloudDist := fun i =>
        if i ∈ activeIndices ctx.p.C reorg.next then piVirtSlot (seg.b0.slotOf (ancMid i))
        else Simplex.uniform
      atomInput := fun i =>
        if i ∈ activeIndices ctx.p.C reorg.next then
          match seg.st0.recs[ancMid i], seg.b0.binned.ref (ancMid i) with
          | .cloud _ _, .cloud (.rank _ _ _) =>
              Classical.choose (TrackA.simplex_exists_pos (piTildeSlot (seg.b0.slotOf (ancMid i))))
          | .atom _, .atom (.rank _ _ _) => a
          | .atom _, .atom (.direct _) => aVirt (ancMid i)
          | _, _ => a₀
        else a₀ }
  let QOf : X → Simplex Y := fun a => (updFn (assignOf a)).Q
  let allow : Finset Y :=
    if seg.b0.binned.isAveragedSeg then commonCols ctx.W
    else Finset.univ.filter (fun y =>
      (∀ slot : RefSlot ctx.R ctx.p.w ctx.p.K,
        slotIsRankSlot slot → slotIsActive seg.b0 ancMid slot →
        ∃ a' : X, ctx.p.ξ ≤ piSlot slot a' ∧ 0 < ctx.W.prob a' y) ∧
      (∀ u ∈ dirAncNow, 0 < ctx.W.prob (aTrue u) y))
  let δ : ℝ := if seg.b0.binned.isAveragedSeg then ctx.p.t ^ 2 else ctx.p.ξ
  let go : X → Bool := fun a => decide (∑ y ∈ allowᶜ, QOf a y ≤ δ)
  let pGo : ℝ := goProb piHid go
  let hcond : ∀ a, go a = true → 0 < ∑ y ∈ allow, QOf a y := fun a ha => by
    have hδ_le_t2 : δ ≤ ctx.p.t ^ 2 := by
      dsimp [δ]; split_ifs
      · exact le_rfl
      · unfold TrackBParams.ξ; exact ctx.p.pow_le_pow_of_ge (by omega)
    have hbad : ∑ y ∈ allowᶜ, QOf a y ≤ δ := of_decide_eq_true ha
    have hsum : (∑ y ∈ allow, QOf a y) + (∑ y ∈ allowᶜ, QOf a y) = 1 := by
      rw [Finset.sum_add_sum_compl, (QOf a).sum_eq_one]
    have ht100 := ctx.p.t_le_inv_100
    nlinarith [ctx.p.ht_pos, hδ_le_t2]
  let Qs' : X → Simplex Y := fun a =>
    if h : go a = true then condDist (QOf a) allow (hcond a h) else Simplex.uniform
  let Qbar : Simplex Y :=
    if hp : 0 < pGo then condQbar piHid go Qs' hp else Simplex.uniform
  let stepProb : X × Option Y → ℝ := coupledStepProbOf piHid go Qs'
  let isJoint : X × Option Y → Bool := fun e =>
    match e.2 with
    | some y => decide (go e.1 = true ∧ y ∈ allow)
    | none => false
  let lVirt : RefSlot ctx.R ctx.p.w ctx.p.K → X → ℝ := fun slot a =>
    if slotIsActive seg.b0 ancMid slot then
      match slot with
      | .rankCloud _ _ =>
          TrackA.f_price (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) (piVirtSlot slot) (QOf a) (seg.b0.priceOf slot)
      | .avgCloud =>
          TrackA.f_price (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) (piVirtSlot .avgCloud) (QOf a) ctx.p.P
      | .rankAtom =>
          ∑ y : Y, QOf a y * Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob a y)
      | .direct idx =>
          if h : idx.1 < seg.st0.recs.length then
            ∑ y : Y, QOf a y * Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (aVirt ⟨idx.1, h⟩) y)
          else 0
    else 0
  let lReal : RefSlot ctx.R ctx.p.w ctx.p.K → Y → ℝ := fun slot y =>
    if slotIsActive seg.b0 ancMid slot then
      match slot with
      | .rankCloud _ _ => TrackA.ell ctx.W (piSlot slot) (seg.b0.priceOf slot) y
      | .avgCloud => TrackA.ell_inf ctx.W (piSlot .avgCloud) y
      | .rankAtom => TrackA.ell ctx.W (piSlot .rankAtom) 1 y
      | .direct idx =>
          if h : idx.1 < seg.st0.recs.length then Real.log (ctx.W.prob (aTrue ⟨idx.1, h⟩) y) else 0
    else 0
  let stepZ : X × Option Y → ℝ := fun e =>
    entropy (QOf e.1) - (if isJoint e then entropy Qbar else 0)
  let stepX : RefSlot ctx.R ctx.p.w ctx.p.K → X × Option Y → ℝ := fun slot e =>
    if slotIsActive seg.b0 ancMid slot then
      lVirt slot e.1 + entropy (QOf e.1) -
        (match e.2 with | some y => if isJoint e then lReal slot y + entropy Qbar else 0 | none => 0)
    else 0
  let stepMu : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ := fun slot =>
    ∑ e : X × Option Y, stepProb e * stepX slot e
  { reorg := reorg
    updFn := updFn
    nextStratFn := nextStratFn
    ancMid := ancMid
    dirAncNow := dirAncNow
    aTrue := aTrue
    modSet := modSet
    aVirt := aVirt
    piSlot := piSlot
    piTildeSlot := piTildeSlot
    piVirtSlot := piVirtSlot
    piHid := piHid
    assignOf := assignOf
    QOf := QOf
    allow := allow
    δ := δ
    go := go
    pGo := pGo
    Qs' := Qs'
    Qbar := Qbar
    stepProb := stepProb
    isJoint := isJoint
    lVirt := lVirt
    lReal := lReal
    stepZ := stepZ
    stepX := stepX
    stepMu := stepMu }

end

/-! #### Properties of `evalStep` (DF Eq. (1) and Uniform Step Bounds) -/

/-- Conditional expectation of `f e.1 - (if isJoint then g y else 0)` under `coupledStepProbOf`. -/
lemma expect_coupledStep_split {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (piHid : Simplex X) (QOf : X → Simplex Y) (allow : Finset Y) {δ : ℝ} (hδ1 : δ ≤ 1 / 3)
    (f : X → ℝ) (g : Y → ℝ) :
    let go : X → Bool := fun a => decide (∑ y ∈ allowᶜ, QOf a y ≤ δ)
    let pGo := goProb piHid go
    let hcond : ∀ a, go a = true → 0 < ∑ y ∈ allow, QOf a y := fun a ha => by
      have hbad : ∑ y ∈ allowᶜ, QOf a y ≤ δ := of_decide_eq_true ha
      have hsum : (∑ y ∈ allow, QOf a y) + (∑ y ∈ allowᶜ, QOf a y) = 1 := by
        rw [Finset.sum_add_sum_compl, (QOf a).sum_eq_one]
      linarith
    let Qs' : X → Simplex Y := fun a =>
      if h : go a = true then condDist (QOf a) allow (hcond a h) else Simplex.uniform
    let isJoint : X × Option Y → Bool := fun e =>
      match e.2 with | some y => decide (go e.1 = true ∧ y ∈ allow) | none => false
    ∑ e : X × Option Y, coupledStepProbOf piHid go Qs' e *
        (f e.1 - match e.2 with | some y => if isJoint e then g y else 0 | none => 0) =
      (∑ a : X, piHid a * f a) -
      (if hp : 0 < pGo then pGo * ∑ y : Y, condQbar piHid go Qs' hp y * g y else 0) := by
  dsimp only
  let go : X → Bool := fun a => decide (∑ y ∈ allowᶜ, QOf a y ≤ δ)
  let pGo := goProb piHid go
  have hcond : ∀ a, go a = true → 0 < ∑ y ∈ allow, QOf a y := fun a ha => by
    have hbad : ∑ y ∈ allowᶜ, QOf a y ≤ δ := of_decide_eq_true ha
    have hsum : (∑ y ∈ allow, QOf a y) + (∑ y ∈ allowᶜ, QOf a y) = 1 := by
      rw [Finset.sum_add_sum_compl, (QOf a).sum_eq_one]
    linarith
  let Qs' : X → Simplex Y := fun a =>
    if h : go a = true then condDist (QOf a) allow (hcond a h) else Simplex.uniform
  let isJoint : X × Option Y → Bool := fun e =>
    match e.2 with | some y => decide (go e.1 = true ∧ y ∈ allow) | none => false
  change (∑ e : X × Option Y, coupledStepProbOf piHid go Qs' e *
      (f e.1 - match e.2 with | some y => if isJoint e then g y else 0 | none => 0)) =
    (∑ a : X, piHid a * f a) -
      if hp : 0 < pGo then pGo * ∑ y : Y, condQbar piHid go Qs' hp y * g y else 0
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_option]
    unfold coupledStepProbOf; dsimp only
    by_cases hga : go a = true
    · simp only [hga, ↓reduceIte, zero_mul, zero_add]
      have h1 : ∑ y : Y, piHid a * Qs' a y * f a = (piHid a * f a) * ∑ y : Y, Qs' a y := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
      rw [h1, (Qs' a).sum_eq_one, mul_one]
    · simp only [hga, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ a : X,
        (∑ oy : Option Y, coupledStepProbOf piHid go Qs' (a, oy) *
          (match oy with | some y => if isJoint (a, oy) then g y else 0 | none => 0)) =
        (if go a = true then piHid a else 0) * ∑ y : Y, Qs' a y * g y := by
      intro a
      rw [Fintype.sum_option]
      unfold coupledStepProbOf; dsimp only [isJoint]
      by_cases hga : go a = true
      · simp only [hga, ↓reduceIte, mul_zero, zero_add, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        by_cases hy : y ∈ allow
        · simp only [hy, and_self, decide_true, ↓reduceIte]; ring
        · have hq0 : Qs' a y = 0 := by
            dsimp only [Qs']; simp only [hga, ↓reduceDIte, condDist, hy, ↓reduceIte]
          simp only [hy, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, hq0, mul_zero, zero_mul]
      · simp only [hga, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner]
    split_ifs with hp
    · have hswap : pGo * ∑ y : Y, condQbar piHid go Qs' hp y * g y =
          ∑ a : X, (if go a = true then piHid a else 0) * ∑ y : Y, Qs' a y * g y := by
        rw [Finset.mul_sum]
        have hterm : ∀ y : Y, pGo * (condQbar piHid go Qs' hp y * g y) =
            ∑ a : X, (if go a = true then piHid a else 0) * (Qs' a y * g y) := by
          intro y
          dsimp [condQbar, avgSimplex, condNu]
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          split_ifs with hga
          · have hpp : pGo ≠ 0 := hp.ne'
            change pGo * (piHid a / pGo * Qs' a y * g y) = piHid a * (Qs' a y * g y)
            field_simp [hpp]
          · ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
      exact hswap.symm
    · have hp0 : pGo = 0 := le_antisymm (not_lt.mp hp) (goProb_nonneg piHid go)
      apply Finset.sum_eq_zero; intro a _
      split_ifs with hga
      · have hpa0 : piHid a = 0 := by
          have hle := Finset.single_le_sum (f := fun b : X => if go b = true then piHid b else 0)
            (fun b _ => by split_ifs <;> [exact piHid.nonneg b; exact le_rfl]) (Finset.mem_univ a)
          simp only [hga, ↓reduceIte] at hle
          change piHid a ≤ pGo at hle
          exact le_antisymm (by linarith) (piHid.nonneg a)
        simp [hpa0]
      · simp

lemma evalStep_stepProb_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y) :
    0 ≤ (evalStep ctx hs_lt strat seg).stepProb e := by
  dsimp only [evalStep]
  exact coupledStepProbOf_nonneg _ _ _ e

lemma evalStep_stepProb_sum_one {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) :
    ∑ e : X × Option Y, (evalStep ctx hs_lt strat seg).stepProb e = 1 := by
  dsimp only [evalStep]
  exact coupledStepProbOf_sum_one _ _ _

lemma evalStep_piSlot_rankCloud {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    {i : Fin (evalStep ctx hs_lt strat seg).reorg.next.recs.length}
    (hi : i ∈ activeIndices ctx.p.C (evalStep ctx hs_lt strat seg).reorg.next)
    {x0 s0_r : ℝ} {k : ℕ} {hk1 : 1 ≤ k} {hkM : k ≤ ctx.M}
    (hgu : seg.st0.recs[(evalStep ctx hs_lt strat seg).ancMid i] = .cloud x0 s0_r)
    (hru : seg.b0.binned.ref ((evalStep ctx hs_lt strat seg).ancMid i) = .cloud (.rank k hk1 hkM))
    (hpos : 0 < ∑ m ∈ topSet (realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0) k,
      (segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) ^
        (1 / seg.b0.priceOf (seg.b0.slotOf ((evalStep ctx hs_lt strat seg).ancMid i)))) :
    (evalStep ctx hs_lt strat seg).piSlot (seg.b0.slotOf ((evalStep ctx hs_lt strat seg).ancMid i)) =
      rankInputDist (seg.b0.priceOf (seg.b0.slotOf ((evalStep ctx hs_lt strat seg).ancMid i)))
        (topSet (realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0) k)
        (fun m => segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref)
        (fun m => ctx.enc.encode ⟨j, lt_of_le_of_lt hj hs_lt⟩ m yPref)
        (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hpos := by
  classical
  let info := evalStep ctx hs_lt strat seg
  have hu : info.ancMid i ∈ activeIndices ctx.p.C seg.st0 := by
    have hp : info.reorg.parent i ∈ activeIndices ctx.p.C st :=
      reorg_parent_mem_activeIndices info.reorg hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact ((Finset.mem_filter.mp hp).2).trans (seg.hanc_score (info.reorg.parent i))
  have hcl := binned_slot_classify seg.b0 hu
  dsimp only [info] at hcl
  simp only [hgu, hru] at hcl
  obtain ⟨bs, br, hslot⟩ := hcl
  have hact : slotIsActive seg.b0 info.ancMid (.rankCloud bs br) := ⟨i, hi, hslot⟩
  have hark := activeRankOfSlot_cloud_eq seg info.ancMid
    (fun l => by rw [reorg_score_eq]; exact seg.hanc_score (info.reorg.parent l)) hi hgu hru
  rw [hslot] at hark
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (slot_rankCloud_surv seg info.reorg bs br hact)))
  have hkeq : Classical.choose (slot_rankCloud_surv seg info.reorg bs br hact) = k := by
    have heq := hspec.1.symm.trans hark
    simp only [Option.some.injEq, Subtype.mk.injEq] at heq
    exact heq
  have hact' : slotIsActive seg.b0 (fun l => seg.anc ((maxStrategyUncons hs_lt strat).fst.parent l))
      (.rankCloud bs br) := hact
  ext a
  have hpi : info.piSlot (.rankCloud bs br) =
      rankInputDist (seg.b0.priceOf (.rankCloud bs br))
        (topSet (realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0)
          (Classical.choose (slot_rankCloud_surv seg info.reorg bs br hact)))
        (fun m => segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref)
        (fun m => ctx.enc.encode ⟨j, lt_of_le_of_lt hj hs_lt⟩ m yPref)
        (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hspec.2 := by
    dsimp only [info, evalStep]; simp only [hact', ↓reduceDIte]
  have h1 : (info.piSlot (seg.b0.slotOf (info.ancMid i))) a = (info.piSlot (.rankCloud bs br)) a := by
    rw [hslot]
  rw [h1, hpi]
  dsimp [rankInputDist]
  rw [hkeq, hslot]

lemma evalStep_piSlot_rankAtom {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    {i : Fin (evalStep ctx hs_lt strat seg).reorg.next.recs.length}
    (hi : i ∈ activeIndices ctx.p.C (evalStep ctx hs_lt strat seg).reorg.next)
    {x0 : ℝ} {k : ℕ} {hk1 : 1 ≤ k} {hkM : k ≤ ctx.M}
    (hgu : seg.st0.recs[(evalStep ctx hs_lt strat seg).ancMid i] = .atom x0)
    (hru : seg.b0.binned.ref ((evalStep ctx hs_lt strat seg).ancMid i) = .atom (.rank k hk1 hkM))
    (hpos : 0 < ∑ m ∈ topSet (realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0) k,
      (segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) ^ (1 / (1 : ℝ))) :
    (evalStep ctx hs_lt strat seg).piSlot .rankAtom =
      rankInputDist 1
        (topSet (realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0) k)
        (fun m => segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref)
        (fun m => ctx.enc.encode ⟨j, lt_of_le_of_lt hj hs_lt⟩ m yPref)
        (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hpos := by
  classical
  let info := evalStep ctx hs_lt strat seg
  have hu : info.ancMid i ∈ activeIndices ctx.p.C seg.st0 := by
    have hp : info.reorg.parent i ∈ activeIndices ctx.p.C st :=
      reorg_parent_mem_activeIndices info.reorg hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact ((Finset.mem_filter.mp hp).2).trans (seg.hanc_score (info.reorg.parent i))
  have hcl := binned_slot_classify seg.b0 hu
  dsimp only [info] at hcl
  simp only [hgu, hru] at hcl
  have hact : slotIsActive seg.b0 info.ancMid .rankAtom := ⟨i, hi, hcl⟩
  have hark := activeRankOfSlot_atom_eq seg info.ancMid
    (fun l => by rw [reorg_score_eq]; exact seg.hanc_score (info.reorg.parent l)) hi hgu hru
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (slot_rankAtom_surv seg info.reorg hact)))
  have hkeq : Classical.choose (slot_rankAtom_surv seg info.reorg hact) = k := by
    have heq := hspec.1.symm.trans hark
    simp only [Option.some.injEq, Subtype.mk.injEq] at heq
    exact heq
  have hact' : slotIsActive seg.b0 (fun l => seg.anc ((maxStrategyUncons hs_lt strat).fst.parent l))
      .rankAtom := hact
  ext a
  have hpi : info.piSlot .rankAtom =
      rankInputDist 1
        (topSet (realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0)
          (Classical.choose (slot_rankAtom_surv seg info.reorg hact)))
        (fun m => segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref)
        (fun m => ctx.enc.encode ⟨j, lt_of_le_of_lt hj hs_lt⟩ m yPref)
        (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hspec.2 := by
    dsimp only [info, evalStep]; simp only [hact', ↓reduceDIte]
  rw [hpi]
  dsimp [rankInputDist]
  rw [hkeq]

/-- Helper: every allowed output `y ∈ info.allow` admits a retained input for any active rank slot. -/
lemma evalStep_allow_rank {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    {slot : RefSlot ctx.R ctx.p.w ctx.p.K} (hrk : slotIsRankSlot slot)
    (hact : slotIsActive seg.b0 (evalStep ctx hs_lt strat seg).ancMid slot)
    {y : Y} (hy : y ∈ (evalStep ctx hs_lt strat seg).allow) :
    ∃ a' : X, ctx.p.ξ ≤ (evalStep ctx hs_lt strat seg).piSlot slot a' ∧ 0 < ctx.W.prob a' y := by
  classical
  dsimp only [evalStep] at hy hact ⊢
  by_cases havg : seg.b0.binned.isAveragedSeg
  · simp only [havg, ↓reduceIte] at hy
    obtain ⟨a', ha'⟩ := TrackA.simplex_exists_pos
      (pruneDist ((evalStep ctx hs_lt strat seg).piSlot slot) ctx.p.ξ_pos (by linarith [ctx.p.d_mul_ξ_le_half]))
    have hξ : ctx.p.ξ ≤ (evalStep ctx hs_lt strat seg).piSlot slot a' :=
      (pruneDist_pos_iff _ _ _ a').mp ha'
    exact ⟨a', hξ, (mem_commonCols_iff ctx.W y).mp hy a'⟩
  · simp only [havg, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hy.1 slot hrk hact

/-- Helper: every allowed output `y ∈ info.allow` is strictly positive under every active direct atom's true input. -/
lemma evalStep_allow_direct {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    {u : Fin seg.st0.recs.length} (hu : u ∈ (evalStep ctx hs_lt strat seg).dirAncNow)
    {y : Y} (hy : y ∈ (evalStep ctx hs_lt strat seg).allow) :
    0 < ctx.W.prob ((evalStep ctx hs_lt strat seg).aTrue u) y := by
  classical
  dsimp only [evalStep] at hy hu ⊢
  by_cases havg : seg.b0.binned.isAveragedSeg
  · simp only [havg, ↓reduceIte] at hy
    exact (mem_commonCols_iff ctx.W y).mp hy _
  · simp only [havg, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hy.2 u hu

/-- **DF Eq. (1) unified step-drift bound** on `evalStep`: invokes all 5 `df_step_*` theorems! -/
theorem evalStep_stepMu_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    (slot : RefSlot ctx.R ctx.p.w ctx.p.K) :
    let info := evalStep ctx hs_lt strat seg
    info.stepMu slot ≤
      50 * ctx.p.C ^ 2 * ctx.p.t +
      (1 + Real.log (Fintype.card Y : ℝ)) * (1 - info.pGo) +
      (match slot with
       | .direct idx => if h : idx.1 < seg.st0.recs.length then
           if (⟨idx.1, h⟩ : Fin seg.st0.recs.length) ∈ info.modSet then ctx.W.L else 0 else 0
       | _ => 0) := by
  classical
  dsimp only
  set info := evalStep ctx hs_lt strat seg
  change info.stepMu slot ≤ 50 * ctx.p.C ^ 2 * ctx.p.t +
      (1 + Real.log (Fintype.card Y : ℝ)) * (1 - info.pGo) +
      match slot with
      | .direct idx => if h : idx.1 < seg.st0.recs.length then
          if (⟨idx.1, h⟩ : Fin seg.st0.recs.length) ∈ info.modSet then ctx.W.L else 0 else 0
      | _ => 0
  have h1mp : 0 ≤ 1 - info.pGo := sub_nonneg.mpr (goProb_le_one _ _)
  have hlogm_nn : 0 ≤ Real.log (Fintype.card Y : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hbase_nn : 0 ≤ 50 * ctx.p.C ^ 2 * ctx.p.t +
      (1 + Real.log (Fintype.card Y : ℝ)) * (1 - info.pGo) := by
    have := ctx.p.ht_pos; have := ctx.p.C_pos; positivity
  have hmod_nn : 0 ≤ (match slot with
      | .direct idx => if h : idx.1 < seg.st0.recs.length then
          if (⟨idx.1, h⟩ : Fin seg.st0.recs.length) ∈ info.modSet then ctx.W.L else 0 else 0
      | _ => 0) := by
    cases slot with
    | direct idx => dsimp only; split_ifs <;> [exact ctx.W.L_nonneg; exact le_rfl; exact le_rfl]
    | _ => exact le_rfl
  by_cases hact : slotIsActive seg.b0 info.ancMid slot
  · have hact' : slotIsActive seg.b0 (fun i => seg.anc ((maxStrategyUncons hs_lt strat).fst.parent i)) slot := hact
    have hδ0 : 0 ≤ info.δ := by
      dsimp only [info, evalStep]; split_ifs <;> [exact sq_nonneg _; exact ctx.p.ξ_pos.le]
    have hδ_le_t2 : info.δ ≤ ctx.p.t ^ 2 := by
      dsimp only [info, evalStep]; split_ifs
      · exact le_rfl
      · unfold TrackBParams.ξ; exact ctx.p.pow_le_pow_of_ge (by omega)
    have hδ_third : info.δ ≤ 1 / 3 := hδ_le_t2.trans (by have := ctx.p.t_le_inv_100; nlinarith [ctx.p.ht_pos])
    have hpGo_def : info.pGo =
        goProb info.piHid (fun a => decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ)) := rfl
    have hcond_d : ∀ a, decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ) = true →
        0 < ∑ y ∈ info.allow, info.QOf a y := fun a ha => by
      have hbad : ∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ := of_decide_eq_true ha
      have hsum : (∑ y ∈ info.allow, info.QOf a y) + (∑ y ∈ info.allowᶜ, info.QOf a y) = 1 := by
        rw [Finset.sum_add_sum_compl, (info.QOf a).sum_eq_one]
      linarith
    have hmu_eq : info.stepMu slot =
        (∑ a : X, info.piHid a * (info.lVirt slot a + entropy (info.QOf a))) -
        (if hp : 0 < goProb info.piHid (fun a => decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ)) then
          goProb info.piHid (fun a => decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ)) *
            ((∑ y : Y, condQbar info.piHid (fun a => decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ))
                (fun a => if h : decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ) = true then
                  condDist (info.QOf a) info.allow (hcond_d a h) else Simplex.uniform) hp y *
                info.lReal slot y) +
              entropy (condQbar info.piHid (fun a => decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ))
                (fun a => if h : decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ) = true then
                  condDist (info.QOf a) info.allow (hcond_d a h) else Simplex.uniform) hp))
         else 0) := by
      have hsp := expect_coupledStep_split info.piHid info.QOf info.allow hδ_third
        (fun a => info.lVirt slot a + entropy (info.QOf a))
        (fun y => info.lReal slot y + entropy info.Qbar)
      dsimp only at hsp
      have h1 : info.stepMu slot =
          ∑ e : X × Option Y, coupledStepProbOf info.piHid info.go info.Qs' e *
            ((info.lVirt slot e.1 + entropy (info.QOf e.1)) -
              match e.2 with | some y => if info.isJoint e then info.lReal slot y + entropy info.Qbar else 0 | none => 0) := by
        dsimp only [info, evalStep]; apply Finset.sum_congr rfl; intro e _; simp only [hact', ↓reduceIte]
      have h1' : info.stepMu slot =
          (∑ a : X, info.piHid a * (info.lVirt slot a + entropy (info.QOf a))) -
          (if hp : 0 < goProb info.piHid (fun a => decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ)) then
            goProb info.piHid (fun a => decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ)) *
              ∑ y : Y, condQbar info.piHid (fun a => decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ))
                (fun a => if h : decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ) = true then
                  condDist (info.QOf a) info.allow (hcond_d a h) else Simplex.uniform) hp y *
                (info.lReal slot y + entropy info.Qbar)
           else 0) := h1.trans hsp
      rw [h1']
      congr 1
      split_ifs with hp
      · congr 1
        have hQb : info.Qbar =
            condQbar info.piHid (fun a => decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ))
              (fun a => if h : decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ) = true then
                condDist (info.QOf a) info.allow (hcond_d a h) else Simplex.uniform) hp := by
          have hp' : 0 < info.pGo := hp
          change (if h : 0 < info.pGo then condQbar info.piHid info.go info.Qs' h else Simplex.uniform) = _
          simp only [hp', ↓reduceDIte]
          rfl
        rw [hQb]
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (condQbar _ _ _ hp).sum_eq_one, one_mul]
      · rfl
    rw [hmu_eq, hpGo_def]
    cases slot with
    | rankCloud bs br =>
      have hpb := seg.b0.price_bounds (.rankCloud bs br)
      have hlv : ∀ a, info.lVirt (.rankCloud bs br) a =
          TrackA.f_price (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) (info.piVirtSlot (.rankCloud bs br))
            (info.QOf a) (seg.b0.priceOf (.rankCloud bs br)) := fun a => by
        dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
      have hlr : ∀ y, info.lReal (.rankCloud bs br) y =
          TrackA.ell ctx.W (info.piSlot (.rankCloud bs br)) (seg.b0.priceOf (.rankCloud bs br)) y := fun y => by
        dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
      simp_rw [hlv, hlr]
      by_cases havg : seg.b0.binned.isAveragedSeg
      · have hallow_c : ∀ y ∈ info.allow, y ∈ commonCols ctx.W := fun y hy => by
          dsimp only [info, evalStep] at hy; simpa only [havg, ↓reduceIte] using hy
        have hδ_eq : info.δ = ctx.p.t ^ 2 := by
          dsimp only [info, evalStep]; simp only [havg, ↓reduceIte]
        have hpiv : info.piVirtSlot (.rankCloud bs br) =
            mixUnifDist (pruneDist (info.piSlot (.rankCloud bs br)) ctx.p.ξ_pos
              (by linarith [ctx.p.d_mul_ξ_le_half])) ctx.p.ht_pos.le ctx.p.t_le_one := by
          dsimp only [info, evalStep]; simp only [havg, ↓reduceIte]
        rw [hpiv]
        refine le_trans ?_ (le_of_eq (add_zero _).symm)
        generalize hd : info.δ = d at hcond_d ⊢
        have hdeq : d = ctx.p.t ^ 2 := hd.symm.trans hδ_eq
        subst hdeq
        exact df_step_averaged_rank_cloud ctx.p info.piHid (info.piSlot (.rankCloud bs br))
          info.QOf info.allow hpb.1 hallow_c
      · have hallow_r : ∀ y ∈ info.allow,
            ∃ a' : X, ctx.p.ξ ≤ info.piSlot (.rankCloud bs br) a' ∧ 0 < ctx.W.prob a' y :=
          fun y hy => evalStep_allow_rank ctx hs_lt strat seg (slot := .rankCloud bs br) trivial hact hy
        have hδ_eq : info.δ = ctx.p.ξ := by
          dsimp only [info, evalStep]; simp only [havg, ↓reduceIte]
        have hpiv : info.piVirtSlot (.rankCloud bs br) =
            pruneDist (info.piSlot (.rankCloud bs br)) ctx.p.ξ_pos (by linarith [ctx.p.d_mul_ξ_le_half]) := by
          dsimp only [info, evalStep]; simp only [havg, ↓reduceIte]
        rw [hpiv]
        refine le_trans ?_ (le_of_eq (add_zero _).symm)
        generalize hd : info.δ = d at hcond_d ⊢
        have hdeq : d = ctx.p.ξ := hd.symm.trans hδ_eq
        subst hdeq
        exact df_step_ordinary_rank_cloud ctx.p info.piHid (info.piSlot (.rankCloud bs br))
          info.QOf info.allow hpb.1 hpb.2 hallow_r
    | avgCloud =>
      have havg : seg.b0.binned.isAveragedSeg := by
        obtain ⟨i, hi, hslot⟩ := hact
        have hp := reorg_parent_mem_activeIndices info.reorg hi
        have hu : info.ancMid i ∈ activeIndices ctx.p.C seg.st0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hp).2).trans (seg.hanc_score (info.reorg.parent i))⟩
        have hcl := binned_slot_classify seg.b0 hu
        have hvu := seg.b0.binned.valid (info.ancMid i) hu
        cases hg : seg.st0.recs[info.ancMid i] with
        | cloud x0 s0_r =>
          cases hr : seg.b0.binned.ref (info.ancMid i) with
          | atom _ => simp [hg, hr] at hvu
          | cloud c =>
            cases c with
            | avg =>
              have hu_cl : info.ancMid i ∈ activeCloudIndices ctx.p.C seg.st0 := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hu).2⟩
                change (seg.st0.recs[info.ancMid i]).isCloud = true; rw [hg]; rfl
              exact ⟨info.ancMid i, hu_cl, hr⟩
            | rank _ _ _ => simp only [hg, hr] at hcl; obtain ⟨_, _, h⟩ := hcl; rw [h] at hslot; cases hslot
        | atom x0 =>
          cases hr : seg.b0.binned.ref (info.ancMid i) with
          | cloud _ => simp [hg, hr] at hvu
          | atom a => cases a <;> simp only [hg, hr] at hcl <;> (rw [hcl] at hslot; cases hslot)
      have hallow_c : ∀ y ∈ info.allow, y ∈ commonCols ctx.W := fun y hy => by
        dsimp only [info, evalStep] at hy; simpa only [havg, ↓reduceIte] using hy
      have hδ_eq : info.δ = ctx.p.t ^ 2 := by
        dsimp only [info, evalStep]; simp only [havg, ↓reduceIte]
      have hlv : ∀ a, info.lVirt .avgCloud a =
          TrackA.f_price (ctx.W.smooth ctx.p.A ctx.p.A_nonneg)
            (mixUnifDist (info.piSlot .avgCloud) ctx.p.ht_pos.le ctx.p.t_le_one) (info.QOf a) ctx.p.P := fun a => by
        dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
      have hlr : ∀ y, info.lReal .avgCloud y = TrackA.ell_inf ctx.W (info.piSlot .avgCloud) y := fun y => by
        dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
      simp_rw [hlv, hlr]
      rw [add_zero]
      generalize hd : info.δ = d at hcond_d ⊢
      have hdeq : d = ctx.p.t ^ 2 := hd.symm.trans hδ_eq
      subst hdeq
      exact df_step_averaged_avg_cloud ctx.p info.piHid (info.piSlot .avgCloud) info.QOf info.allow hallow_c
    | rankAtom =>
      have hallow_r : ∀ y ∈ info.allow,
          ∃ a' : X, ctx.p.ξ ≤ info.piSlot .rankAtom a' ∧ 0 < ctx.W.prob a' y :=
        fun y hy => evalStep_allow_rank ctx hs_lt strat seg (slot := .rankAtom) trivial hact hy
      have hpiHid : info.piHid = pruneDist (info.piSlot .rankAtom) ctx.p.ξ_pos (by linarith [ctx.p.d_mul_ξ_le_half]) := by
        dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
      have hlv : ∀ a, info.lVirt .rankAtom a =
          ∑ y : Y, info.QOf a y * Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob a y) := fun a => by
        dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
      have hlr : ∀ y, info.lReal .rankAtom y = TrackA.ell ctx.W (info.piSlot .rankAtom) 1 y := fun y => by
        dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
      simp_rw [hlv, hlr]
      rw [add_zero]
      generalize hpe : info.piHid = π
      have hpeq : π = pruneDist (info.piSlot .rankAtom) ctx.p.ξ_pos (by linarith [ctx.p.d_mul_ξ_le_half]) :=
        hpe.symm.trans hpiHid
      subst hpeq
      exact df_step_rank_atom ctx.p (info.piSlot .rankAtom) info.QOf info.allow hδ0 hδ_le_t2 hallow_r
    | direct idx =>
      have ⟨i, hi, hslot⟩ := hact
      have hp := reorg_parent_mem_activeIndices info.reorg hi
      have hu : info.ancMid i ∈ activeIndices ctx.p.C seg.st0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hp).2).trans (seg.hanc_score (info.reorg.parent i))⟩
      have hcl := binned_slot_classify seg.b0 hu
      have hvu := seg.b0.binned.valid (info.ancMid i) hu
      have hu_dir : ∃ hlt : idx.1 < seg.st0.recs.length,
          info.ancMid i = ⟨idx.1, hlt⟩ ∧ ⟨idx.1, hlt⟩ ∈ info.dirAncNow := by
        cases hg : seg.st0.recs[info.ancMid i] with
        | cloud x0 s0_r =>
          cases hr : seg.b0.binned.ref (info.ancMid i) with
          | atom _ => simp [hg, hr] at hvu
          | cloud c =>
            cases c with
            | avg => simp only [hg, hr] at hcl; rw [hcl] at hslot; cases hslot
            | rank _ _ _ => simp only [hg, hr] at hcl; obtain ⟨_, _, h⟩ := hcl; rw [h] at hslot; cases hslot
        | atom x0 =>
          cases hr : seg.b0.binned.ref (info.ancMid i) with
          | cloud _ => simp [hg, hr] at hvu
          | atom a =>
            cases a with
            | rank _ _ _ => simp only [hg, hr] at hcl; rw [hcl] at hslot; cases hslot
            | direct msg =>
              simp only [hg, hr] at hcl
              rw [hcl] at hslot
              have hval : (info.ancMid i).1 = idx.1 := by cases hslot; rfl
              have hlt : idx.1 < seg.st0.recs.length := hval ▸ (info.ancMid i).2
              have heq : info.ancMid i = ⟨idx.1, hlt⟩ := Fin.ext hval
              refine ⟨hlt, heq, ?_⟩
              have hi_at : i ∈ activeAtomIndices ctx.p.C info.reorg.next := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hi).2⟩
                by_contra hnc
                have hcl_i : (info.reorg.next.recs[i]).isCloud = true := by
                  cases hc : (info.reorg.next.recs[i]).isCloud <;> simp_all
                have hcl_p := reorg_isCloud info.reorg i hcl_i
                have hcl_0 := seg.hanc_cloud (info.reorg.parent i) hcl_p
                change (seg.st0.recs[info.ancMid i]).isCloud = true at hcl_0
                simp [hg, TrackA.Record.isCloud] at hcl_0
              refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, hi_at, heq⟩, ?_⟩
              simp [← heq, hg, hr]
      obtain ⟨hlt, _, hu_mem⟩ := hu_dir
      let u : Fin seg.st0.recs.length := ⟨idx.1, hlt⟩
      have hallow_d : ∀ y ∈ info.allow, 0 < ctx.W.prob (info.aTrue u) y :=
        fun y hy => evalStep_allow_direct ctx hs_lt strat seg hu_mem hy
      have hlv : ∀ a, info.lVirt (.direct idx) a =
          ∑ y : Y, info.QOf a y * Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt u) y) := fun a => by
        dsimp only [info, evalStep]; simp only [hact', ↓reduceIte, hlt, ↓reduceDIte]; rfl
      have hlr : ∀ y, info.lReal (.direct idx) y = Real.log (ctx.W.prob (info.aTrue u) y) := fun y => by
        dsimp only [info, evalStep]; simp only [hact', ↓reduceIte, hlt, ↓reduceDIte]; rfl
      simp_rw [hlv, hlr]
      have hdf := df_step_direct_atom ctx.p info.piHid info.QOf info.allow hδ0 hδ_le_t2
        (info.aTrue u) (info.aVirt u) hallow_d
      dsimp only at hdf
      have hmod_le : (if info.aVirt u = info.aTrue u then 0 else ctx.W.L) ≤
          if u ∈ info.modSet then ctx.W.L else 0 := by
        by_cases hm : u ∈ info.modSet
        · simp only [hm, ↓reduceIte]; split_ifs <;> [exact ctx.W.L_nonneg; exact le_rfl]
        · have heq : info.aVirt u = info.aTrue u := by
            dsimp only [info, evalStep] at hm ⊢
            split_ifs with havg
            · rfl
            · simp only [havg, ↓reduceIte] at hm
              unfold balancedModInput; simp only [hm, ↓reduceDIte]
          simp [heq, hm]
      simp only [hlt, ↓reduceDIte]
      exact hdf.trans (add_le_add le_rfl hmod_le)
  · have hact' : ¬ slotIsActive seg.b0 (fun i => seg.anc ((maxStrategyUncons hs_lt strat).fst.parent i)) slot := hact
    have hmu0 : info.stepMu slot = 0 := by
      dsimp only [info, evalStep]
      apply Finset.sum_eq_zero; intro e _; simp only [hact', ↓reduceIte, mul_zero]
    rw [hmu0]; linarith

/-- Uniform per-step bound `|stepX slot e| ≤ A + J + 3 C` (for `causal_l1_bound`). -/
theorem evalStep_abs_stepX_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref)
    (slot : RefSlot ctx.R ctx.p.w ctx.p.K) (e : X × Option Y) :
    |(evalStep ctx hs_lt strat seg).stepX slot e| ≤ ctx.p.A + ctx.p.J + 3 * ctx.p.C := by
  classical
  set info := evalStep ctx hs_lt strat seg
  have hB_nn : 0 ≤ ctx.p.A + ctx.p.J + 3 * ctx.p.C := by
    have := ctx.p.A_pos; have := ctx.p.J_nonneg; have := ctx.p.C_pos; positivity
  by_cases hact : slotIsActive seg.b0 info.ancMid slot
  · have hact' : slotIsActive seg.b0 (fun i => seg.anc ((maxStrategyUncons hs_lt strat).fst.parent i)) slot := hact
    have hWsm_L : (ctx.W.smooth ctx.p.A ctx.p.A_nonneg).L ≤ ctx.p.A + ctx.p.C :=
      (smooth_L_le ctx.W ctx.p.A ctx.p.A_nonneg).trans (by linarith [ctx.p.log_m_le_C])
    have hlv_bd : |info.lVirt slot e.1| ≤ ctx.p.A + ctx.p.C := by
      have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
      cases slot with
      | rankCloud bs br =>
        have hpb := seg.b0.price_bounds (.rankCloud bs br)
        have hEq : info.lVirt (.rankCloud bs br) e.1 =
            TrackA.f_price (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) (info.piVirtSlot (.rankCloud bs br))
              (info.QOf e.1) (seg.b0.priceOf (.rankCloud bs br)) := by
          dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
        rw [hEq]
        have hfb := TrackA.f_price_bounds (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) hpos_sm
          (info.piVirtSlot (.rankCloud bs br)) (info.QOf e.1) (lt_of_lt_of_le zero_lt_one hpb.1)
        rw [abs_le]; constructor <;> linarith
      | avgCloud =>
        have hEq : info.lVirt .avgCloud e.1 =
            TrackA.f_price (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) (info.piVirtSlot .avgCloud)
              (info.QOf e.1) ctx.p.P := by
          dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
        rw [hEq]
        have hfb := TrackA.f_price_bounds (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) hpos_sm
          (info.piVirtSlot .avgCloud) (info.QOf e.1) ctx.p.P_pos
        rw [abs_le]; constructor <;> linarith
      | rankAtom =>
        have hEq : info.lVirt .rankAtom e.1 =
            ∑ y : Y, info.QOf e.1 y * Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob e.1 y) := by
          dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
        rw [hEq, abs_le]
        constructor
        · calc -(ctx.p.A + ctx.p.C)
              ≤ -(ctx.W.smooth ctx.p.A ctx.p.A_nonneg).L := by linarith
            _ = ∑ y : Y, info.QOf e.1 y * (-(ctx.W.smooth ctx.p.A ctx.p.A_nonneg).L) := by
                rw [← Finset.sum_mul, (info.QOf e.1).sum_eq_one, one_mul]
            _ ≤ ∑ y : Y, info.QOf e.1 y * Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob e.1 y) :=
                Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
                  ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).neg_L_le_log (hpos_sm e.1 y)) ((info.QOf e.1).nonneg y))
        · have hnp : ∑ y : Y, info.QOf e.1 y * Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob e.1 y) ≤ 0 :=
            Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos ((info.QOf e.1).nonneg y)
              ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).log_prob_le_zero e.1 y))
          linarith [ctx.p.A_pos, ctx.p.C_pos]
      | direct idx =>
        have hEq : info.lVirt (.direct idx) e.1 =
            if h : idx.1 < seg.st0.recs.length then
              ∑ y : Y, info.QOf e.1 y * Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt ⟨idx.1, h⟩) y)
            else 0 := by
          dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
        rw [hEq]; split_ifs with hlt
        · rw [abs_le]; constructor
          · calc -(ctx.p.A + ctx.p.C)
                ≤ -(ctx.W.smooth ctx.p.A ctx.p.A_nonneg).L := by linarith
              _ = ∑ y : Y, info.QOf e.1 y * (-(ctx.W.smooth ctx.p.A ctx.p.A_nonneg).L) := by
                  rw [← Finset.sum_mul, (info.QOf e.1).sum_eq_one, one_mul]
              _ ≤ _ := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
                    ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).neg_L_le_log (hpos_sm _ y)) ((info.QOf e.1).nonneg y))
          · have hnp : ∑ y : Y, info.QOf e.1 y *
                Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt ⟨idx.1, hlt⟩) y) ≤ 0 :=
              Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos ((info.QOf e.1).nonneg y)
                ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).log_prob_le_zero (info.aVirt ⟨idx.1, hlt⟩) y))
            linarith [ctx.p.A_pos, ctx.p.C_pos]
        · rw [abs_zero]; linarith [ctx.p.A_pos, ctx.p.C_pos]
    have hL_le_J : ctx.W.L ≤ ctx.p.J := by
      unfold TrackBParams.J TrackBParams.ξ
      have h1 : 1 ≤ 1 / ctx.p.t ^ 12 :=
        (one_le_div (pow_pos ctx.p.ht_pos 12)).mpr (pow_le_one₀ ctx.p.ht_pos.le ctx.p.t_le_one)
      linarith [mul_nonneg ctx.p.P_pos.le (Real.log_nonneg h1)]
    have hξ_le1 : ctx.p.ξ ≤ 1 := by
      unfold TrackBParams.ξ; exact pow_le_one₀ ctx.p.ht_pos.le ctx.p.t_le_one
    have hlr_bd : ∀ y, info.isJoint (e.1, some y) = true → |info.lReal slot y| ≤ ctx.p.J := by
      intro y hjy
      have hy : y ∈ info.allow := (of_decide_eq_true hjy).2
      cases slot with
      | rankCloud bs br =>
        have hpb := seg.b0.price_bounds (.rankCloud bs br)
        have hEq : info.lReal (.rankCloud bs br) y =
            TrackA.ell ctx.W (info.piSlot (.rankCloud bs br)) (seg.b0.priceOf (.rankCloud bs br)) y := by
          dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
        rw [hEq]
        have hb := ell_bounds_of_retained ctx.W (info.piSlot (.rankCloud bs br)) ctx.p.ξ_pos hξ_le1
          hpb.1 hpb.2 (evalStep_allow_rank ctx hs_lt strat seg (slot := .rankCloud bs br) trivial hact hy)
        rw [abs_le]; exact ⟨hb.1, hb.2.trans ctx.p.J_nonneg⟩
      | avgCloud =>
        have havg : seg.b0.binned.isAveragedSeg := by
          obtain ⟨i, hi, hslot⟩ := hact
          have hp := reorg_parent_mem_activeIndices info.reorg hi
          have hu : info.ancMid i ∈ activeIndices ctx.p.C seg.st0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hp).2).trans (seg.hanc_score _)⟩
          have hcl := binned_slot_classify seg.b0 hu
          have hvu := seg.b0.binned.valid (info.ancMid i) hu
          cases hg : seg.st0.recs[info.ancMid i] with
          | cloud _ _ =>
            cases hr : seg.b0.binned.ref (info.ancMid i) with
            | atom _ => simp [hg, hr] at hvu
            | cloud c =>
              cases c with
              | avg =>
                have hu_cl : info.ancMid i ∈ activeCloudIndices ctx.p.C seg.st0 := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hu).2⟩
                  change (seg.st0.recs[info.ancMid i]).isCloud = true; rw [hg]; rfl
                exact ⟨info.ancMid i, hu_cl, hr⟩
              | rank _ _ _ => simp only [hg, hr] at hcl; obtain ⟨_, _, h⟩ := hcl; rw [h] at hslot; cases hslot
          | atom _ =>
            cases hr : seg.b0.binned.ref (info.ancMid i) with
            | cloud _ => simp [hg, hr] at hvu
            | atom a => cases a <;> simp only [hg, hr] at hcl <;> (rw [hcl] at hslot; cases hslot)
        have hyc : y ∈ commonCols ctx.W := by
          dsimp only [info, evalStep] at hy; simpa only [havg, ↓reduceIte] using hy
        have hEq : info.lReal .avgCloud y = TrackA.ell_inf ctx.W (info.piSlot .avgCloud) y := by
          dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
        rw [hEq]
        have hb := ell_inf_bounds_of_common ctx.W (info.piSlot .avgCloud) hyc
        rw [abs_le]; exact ⟨by linarith, hb.2.trans ctx.p.J_nonneg⟩
      | rankAtom =>
        have hEq : info.lReal .rankAtom y = TrackA.ell ctx.W (info.piSlot .rankAtom) 1 y := by
          dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
        rw [hEq]
        have hb := ell_bounds_of_retained ctx.W (info.piSlot .rankAtom) ctx.p.ξ_pos hξ_le1
          le_rfl ctx.p.P_ge_one (evalStep_allow_rank ctx hs_lt strat seg (slot := .rankAtom) trivial hact hy)
        rw [abs_le]; exact ⟨hb.1, hb.2.trans ctx.p.J_nonneg⟩
      | direct idx =>
        have ⟨i, hi, hslot⟩ := hact
        have hp := reorg_parent_mem_activeIndices info.reorg hi
        have hu : info.ancMid i ∈ activeIndices ctx.p.C seg.st0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hp).2).trans (seg.hanc_score _)⟩
        have hcl := binned_slot_classify seg.b0 hu
        have hvu := seg.b0.binned.valid (info.ancMid i) hu
        have hu_mem : ∃ hlt : idx.1 < seg.st0.recs.length, ⟨idx.1, hlt⟩ ∈ info.dirAncNow := by
          cases hg : seg.st0.recs[info.ancMid i] with
          | cloud _ _ =>
            cases hr : seg.b0.binned.ref (info.ancMid i) with
            | atom _ => simp [hg, hr] at hvu
            | cloud c =>
              cases c with
              | avg => simp only [hg, hr] at hcl; rw [hcl] at hslot; cases hslot
              | rank _ _ _ => simp only [hg, hr] at hcl; obtain ⟨_, _, h⟩ := hcl; rw [h] at hslot; cases hslot
          | atom _ =>
            cases hr : seg.b0.binned.ref (info.ancMid i) with
            | cloud _ => simp [hg, hr] at hvu
            | atom a =>
              cases a with
              | rank _ _ _ => simp only [hg, hr] at hcl; rw [hcl] at hslot; cases hslot
              | direct msg =>
                simp only [hg, hr] at hcl; rw [hcl] at hslot
                have hval : (info.ancMid i).1 = idx.1 := by cases hslot; rfl
                have hlt : idx.1 < seg.st0.recs.length := hval ▸ (info.ancMid i).2
                have heq : info.ancMid i = ⟨idx.1, hlt⟩ := Fin.ext hval
                have hi_at : i ∈ activeAtomIndices ctx.p.C info.reorg.next := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hi).2⟩
                  by_contra hnc
                  have hcl_i : (info.reorg.next.recs[i]).isCloud = true := by
                    cases hc : (info.reorg.next.recs[i]).isCloud <;> simp_all
                  have hcl_0 := seg.hanc_cloud (info.reorg.parent i) (reorg_isCloud info.reorg i hcl_i)
                  change (seg.st0.recs[info.ancMid i]).isCloud = true at hcl_0
                  simp [hg, TrackA.Record.isCloud] at hcl_0
                exact ⟨hlt, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, hi_at, heq⟩, by simp [← heq, hg, hr]⟩⟩
        obtain ⟨hlt, hum⟩ := hu_mem
        have hEq : info.lReal (.direct idx) y = Real.log (ctx.W.prob (info.aTrue ⟨idx.1, hlt⟩) y) := by
          dsimp only [info, evalStep]; simp only [hact', ↓reduceIte, hlt, ↓reduceDIte]
        rw [hEq, abs_le]
        have hwpos := evalStep_allow_direct ctx hs_lt strat seg hum hy
        exact ⟨by linarith [ctx.W.neg_L_le_log hwpos], (ctx.W.log_prob_le_zero _ y).trans ctx.p.J_nonneg⟩
    have hH1 : |entropy (info.QOf e.1)| ≤ ctx.p.C := by
      rw [abs_of_nonneg (entropy_nonneg _)]; exact (entropy_le_log_card _).trans ctx.p.log_m_le_C
    have hH2 : |entropy info.Qbar| ≤ ctx.p.C := by
      rw [abs_of_nonneg (entropy_nonneg _)]; exact (entropy_le_log_card _).trans ctx.p.log_m_le_C
    have hsx : info.stepX slot e =
        info.lVirt slot e.1 + entropy (info.QOf e.1) -
          (match e.2 with | some y => if info.isJoint e then info.lReal slot y + entropy info.Qbar else 0 | none => 0) := by
      dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
    rw [hsx]
    rcases e with ⟨a, oy⟩
    cases oy with
    | none =>
      simp only [sub_zero]
      exact (abs_add_le _ _).trans (by linarith [ctx.p.J_nonneg, ctx.p.C_pos])
    | some y =>
      cases hjy : info.isJoint (a, some y)
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
        exact (abs_add_le _ _).trans (by linarith [ctx.p.J_nonneg, ctx.p.C_pos])
      · simp only [↓reduceIte]
        have h1 := abs_sub (info.lVirt slot a + entropy (info.QOf a)) (info.lReal slot y + entropy info.Qbar)
        have h2 := abs_add_le (info.lVirt slot a) (entropy (info.QOf a))
        have h3 := abs_add_le (info.lReal slot y) (entropy info.Qbar)
        have h4 := hlr_bd y hjy
        linarith
  · have hact' : ¬ slotIsActive seg.b0 (fun i => seg.anc ((maxStrategyUncons hs_lt strat).fst.parent i)) slot := hact
    have h0 : info.stepX slot e = 0 := by
      dsimp only [info, evalStep]; simp only [hact', ↓reduceIte]
    rw [h0, abs_zero]; exact hB_nn

/-! ### 6b. Segment Post-Step (`SegPost`), Simulator Transitions, and Coupled Law -/

lemma segFactor_self {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) {t : ℕ} (ht : t ≤ n) (y : Fin t → Y) :
    segFactor W enc m (le_refl t) ht y = 1 := by
  unfold segFactor
  simp

lemma segFactor_snoc {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M)
    (m : Fin M) {t₀ t : ℕ} (ht0 : t₀ ≤ t) (ht1 : t + 1 ≤ n)
    (y₀ : Fin t → Y) (y_new : Y) :
    segFactor W enc m (ht0.trans (Nat.le_succ t)) ht1 (snocSeq y₀ y_new) =
      segFactor W enc m ht0 (Nat.le_of_succ_le ht1) y₀ *
        W.prob (enc.encode ⟨t, ht1⟩ m y₀) y_new := by
  unfold segFactor
  have hsub : t + 1 - t₀ = (t - t₀) + 1 := by omega
  let e : Fin (t + 1 - t₀) ≃ Fin ((t - t₀) + 1) := finCongr hsub
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl; intro r _
    dsimp [e]
    have h1 : snocSeq y₀ y_new ⟨t₀ + r.1, by omega⟩ = y₀ ⟨t₀ + r.1, by omega⟩ :=
      snocSeq_castSucc y₀ y_new ⟨t₀ + r.1, by omega⟩
    have h2 : (fun u : Fin (t₀ + r.1) => snocSeq y₀ y_new ⟨u.1, by have := u.2; have := r.2; omega⟩) =
        (fun u : Fin (t₀ + r.1) => y₀ ⟨u.1, by have := u.2; have := r.2; omega⟩) := by
      funext u; exact snocSeq_castSucc y₀ y_new ⟨u.1, by have := u.2; have := r.2; omega⟩
    rw [h1, h2]
  · dsimp [e]
    have hlast : t₀ + (t - t₀) = t := by omega
    have h1 : snocSeq y₀ y_new ⟨t₀ + (t - t₀), by omega⟩ = y_new := by
      have heq : (⟨t₀ + (t - t₀), by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext hlast
      rw [heq, snocSeq_last]
    have h2 : enc.encode ⟨t₀ + (t - t₀), by omega⟩ m
        (fun u : Fin (t₀ + (t - t₀)) => snocSeq y₀ y_new ⟨u.1, by have := u.2; omega⟩) =
        enc.encode ⟨t, ht1⟩ m y₀ := by
      have hcast : ∀ (k : ℕ) (hk : k < n) (hk_eq : k = t)
          (p : Fin k → Y) (hp : ∀ u : Fin k, p u = y₀ ⟨u.1, hk_eq ▸ u.2⟩),
          enc.encode ⟨k, hk⟩ m p = enc.encode ⟨t, ht1⟩ m y₀ := by
        intro k hk hk_eq p hp
        subst hk_eq
        congr 1; funext u; exact hp u
      exact hcast (t₀ + (t - t₀)) (by omega) hlast _ (fun u => snocSeq_castSucc y₀ y_new ⟨u.1, by have := u.2; omega⟩)
    rw [h1, h2]

lemma B_q_const_one {n M : ℕ} {q : ℝ} (S : Finset (Fin M)) (hS : S.Nonempty) :
    B_q n q S (fun _ => 1) = 0 := by
  unfold B_q
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  simp [div_self hSpos.ne']

lemma B_avg_const_one {n M : ℕ} (S : Finset (Fin M)) :
    B_avg n S (fun _ => 1) = 0 := by
  unfold B_avg; simp

lemma B_dir_const_one {n M : ℕ} (msg : Fin M) :
    B_dir n (fun _ => 1) msg = 0 := by
  unfold B_dir; simp

/-- Next real-clock counter after step outcome `e` with joint-step indicator `isJoint`. -/
def nextJOf {X Y : Type*} (isJoint : X × Option Y → Bool) (j : ℕ) (e : X × Option Y) : ℕ :=
  match e.2 with
  | some _ => if isJoint e = true then j + 1 else j
  | none => j

lemma nextJOf_ge {X Y : Type*} (isJoint : X × Option Y → Bool) (j : ℕ) (e : X × Option Y) :
    j ≤ nextJOf isJoint j e := by
  rcases e with ⟨a, oy⟩
  cases oy with
  | none => exact le_rfl
  | some y => unfold nextJOf; dsimp only; split_ifs <;> omega

lemma nextJOf_le_succ {X Y : Type*} (isJoint : X × Option Y → Bool) (j : ℕ) (e : X × Option Y) :
    nextJOf isJoint j e ≤ j + 1 := by
  rcases e with ⟨a, oy⟩
  cases oy with
  | none => unfold nextJOf; dsimp only; omega
  | some y => unfold nextJOf; dsimp only; split_ifs <;> omega

/-- Next real output prefix after step outcome `e` with joint-step indicator `isJoint`. -/
def nextYPrefOf {X Y : Type*} (isJoint : X × Option Y → Bool) {j : ℕ}
    (yPref : Fin j → Y) (e : X × Option Y) : Fin (nextJOf isJoint j e) → Y :=
  match e with
  | (a, some y) =>
    if h : isJoint (a, some y) = true then
      (snocSeq yPref y) ∘ Fin.cast (by simp [nextJOf, h])
    else
      yPref ∘ Fin.cast (by simp [nextJOf, h])
  | (_, none) => yPref

lemma nextYPrefOf_prefix {X Y : Type*} (isJoint : X × Option Y → Bool) {j : ℕ}
    (yPref : Fin j → Y) (e : X × Option Y) (r : Fin j) :
    nextYPrefOf isJoint yPref e ⟨r.1, lt_of_lt_of_le r.2 (nextJOf_ge isJoint j e)⟩ = yPref r := by
  rcases e with ⟨a, oy⟩
  cases oy with
  | none => rfl
  | some y =>
    dsimp only [nextYPrefOf]
    split_ifs with h
    · exact snocSeq_castSucc yPref y r
    · rfl

lemma nextYPrefOf_snoc_last {X Y : Type*} (isJoint : X × Option Y → Bool) {j : ℕ}
    (yPref : Fin j → Y) (e : X × Option Y) (y : Y)
    (hy : e.2 = some y) (hji : isJoint e = true) (hlt : j < nextJOf isJoint j e) :
    nextYPrefOf isJoint yPref e ⟨j, hlt⟩ = y := by
  rcases e with ⟨a, oy⟩; dsimp only at hy; subst hy
  unfold nextYPrefOf; simp only [hji, ↓reduceDIte, Function.comp_apply]
  exact snocSeq_last yPref y

lemma prefixProb_cast_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M) (m : Fin M)
    {j₁ j₂ : ℕ} (hj : j₁ = j₂) (h1 : j₁ ≤ n) (h2 : j₂ ≤ n)
    (y₁ : Fin j₁ → Y) (y₂ : Fin j₂ → Y) (hy : ∀ r : Fin j₁, y₁ r = y₂ (r.cast hj)) :
    prefixProb W enc m j₁ h1 y₁ = prefixProb W enc m j₂ h2 y₂ := by
  subst hj
  have : y₁ = y₂ := funext hy
  subst this; rfl

lemma segFactor_cast_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M) (m : Fin M)
    {j0 j₁ j₂ : ℕ} (hj : j₁ = j₂) (h01 : j0 ≤ j₁) (h02 : j0 ≤ j₂)
    (h1 : j₁ ≤ n) (h2 : j₂ ≤ n)
    (y₁ : Fin j₁ → Y) (y₂ : Fin j₂ → Y) (hy : ∀ r : Fin j₁, y₁ r = y₂ (r.cast hj)) :
    segFactor W enc m h01 h1 y₁ = segFactor W enc m h02 h2 y₂ := by
  subst hj
  have : y₁ = y₂ := funext hy
  subst this; rfl

lemma segFactor_nextYPref_of_joint {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M) (m : Fin M)
    (isJoint : X × Option Y → Bool) {j0 j : ℕ} (hj0 : j0 ≤ j) (hj_lt : j < n)
    (yPref : Fin j → Y) (a : X) (y : Y) (hji : isJoint (a, some y) = true) :
    segFactor W enc m (hj0.trans (nextJOf_ge isJoint j (a, some y)))
      ((nextJOf_le_succ isJoint j (a, some y)).trans hj_lt)
      (nextYPrefOf isJoint yPref (a, some y)) =
    segFactor W enc m hj0 hj_lt.le yPref * W.prob (enc.encode ⟨j, hj_lt⟩ m yPref) y := by
  have hj_eq : nextJOf isJoint j (a, some y) = j + 1 := by simp [nextJOf, hji]
  have hcast := segFactor_cast_eq W enc m hj_eq
    (hj0.trans (nextJOf_ge isJoint j (a, some y))) (hj0.trans (Nat.le_succ j))
    ((nextJOf_le_succ isJoint j (a, some y)).trans hj_lt) hj_lt
    (nextYPrefOf isJoint yPref (a, some y)) (snocSeq yPref y)
    (fun r => by unfold nextYPrefOf; simp only [hji, ↓reduceDIte, Function.comp_apply])
  exact hcast.trans (segFactor_snoc W enc m hj0 hj_lt yPref y)

lemma segFactor_nextYPref_of_not_joint {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (enc : FeedbackEncoder X Y n M) (m : Fin M)
    (isJoint : X × Option Y → Bool) {j0 j : ℕ} (hj0 : j0 ≤ j) (hj_lt : j < n)
    (yPref : Fin j → Y) (e : X × Option Y) (hji : isJoint e ≠ true) :
    segFactor W enc m (hj0.trans (nextJOf_ge isJoint j e))
      ((nextJOf_le_succ isJoint j e).trans hj_lt)
      (nextYPrefOf isJoint yPref e) =
    segFactor W enc m hj0 hj_lt.le yPref := by
  rcases e with ⟨a, oy⟩
  cases oy with
  | none => rfl
  | some y =>
    have hj_eq : nextJOf isJoint j (a, some y) = j := by simp [nextJOf, hji]
    exact segFactor_cast_eq W enc m hj_eq
      (hj0.trans (nextJOf_ge isJoint j (a, some y))) hj0
      ((nextJOf_le_succ isJoint j (a, some y)).trans hj_lt) hj_lt.le
      (nextYPrefOf isJoint yPref (a, some y)) yPref
      (fun r => by dsimp only [nextYPrefOf]; simp only [hji, Bool.false_eq_true, ↓reduceDIte, Function.comp_apply])

lemma realWeights_nextYPref_of_joint {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (isJoint : X × Option Y → Bool) {j : ℕ} (hj_lt : j < ctx.n)
    (yPref : Fin j → Y) (a : X) (y : Y) (hji : isJoint (a, some y) = true) (m : Fin ctx.M) :
    realWeights ctx (nextJOf isJoint j (a, some y))
      ((nextJOf_le_succ isJoint j (a, some y)).trans hj_lt)
      (nextYPrefOf isJoint yPref (a, some y)) m =
    realWeights ctx j hj_lt.le yPref m * ctx.W.prob (ctx.enc.encode ⟨j, hj_lt⟩ m yPref) y := by
  unfold realWeights
  have hj_eq : nextJOf isJoint j (a, some y) = j + 1 := by simp [nextJOf, hji]
  have hcast := prefixProb_cast_eq ctx.W ctx.enc m hj_eq
    ((nextJOf_le_succ isJoint j (a, some y)).trans hj_lt) hj_lt
    (nextYPrefOf isJoint yPref (a, some y)) (snocSeq yPref y)
    (fun r => by unfold nextYPrefOf; simp only [hji, ↓reduceDIte, Function.comp_apply])
  exact hcast.trans (prefixProb_snoc ctx.W ctx.enc m j hj_lt yPref y)

lemma realWeights_nextYPref_of_not_joint {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (isJoint : X × Option Y → Bool) {j : ℕ} (hj_lt : j < ctx.n)
    (yPref : Fin j → Y) (e : X × Option Y) (hji : isJoint e ≠ true) (m : Fin ctx.M) :
    realWeights ctx (nextJOf isJoint j e)
      ((nextJOf_le_succ isJoint j e).trans hj_lt)
      (nextYPrefOf isJoint yPref e) m =
    realWeights ctx j hj_lt.le yPref m := by
  unfold realWeights
  rcases e with ⟨a, oy⟩
  cases oy with
  | none => rfl
  | some y =>
    have hj_eq : nextJOf isJoint j (a, some y) = j := by simp [nextJOf, hji]
    exact prefixProb_cast_eq ctx.W ctx.enc m hj_eq
      ((nextJOf_le_succ isJoint j (a, some y)).trans hj_lt) hj_lt.le
      (nextYPrefOf isJoint yPref (a, some y)) yPref
      (fun r => by dsimp only [nextYPrefOf]; simp only [hji, Bool.false_eq_true, ↓reduceDIte, Function.comp_apply])

/-- Post-step segment state after applying one coupled outcome `e` inside a running segment
    (before deciding whether to end the segment). Used directly by `SegmentComparison.lean` (DH §§1–5). -/
structure SegPost {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y) where
  info : StepInfo ctx hs_lt seg
  hinfo : info = evalStep ctx hs_lt strat seg
  upd : TrackA.UpdateMove (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K (1 / (ctx.n : ℝ))
    info.reorg.next (info.assignOf e.1)
  hupd : upd = info.updFn (info.assignOf e.1)
  st' : TrackA.GameState ctx.p.K
  hst' : st' = upd.next
  hrate' : ∀ i : Fin st'.recs.length, (st'.recs[i]).rate ≤ ctx.R
  hupper' : ∀ i : Fin st'.recs.length, (st'.recs[i]).upperVal ≤ ctx.R
  strat' : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
    (List.replicate (ctx.n - (s + 1)) (1 / (ctx.n : ℝ))) st'
  j' : ℕ
  hj' : j' ≤ s + 1
  hj_le_j' : j ≤ j'
  hj'_eq : j' = nextJOf info.isJoint j e
  yPref' : Fin j' → Y
  hyPref_prev : ∀ r : Fin j, yPref' ⟨r.1, lt_of_lt_of_le r.2 hj_le_j'⟩ = yPref r
  hyPref0' : ∀ r : Fin seg.j0, yPref' ⟨r.1, lt_of_lt_of_le r.2 (seg.hj0_le.trans hj_le_j')⟩ = seg.yPref0 r
  hseg_real_le' : j' - seg.j0 ≤ (s + 1) - seg.s0
  anc' : Fin st'.recs.length → Fin seg.st0.recs.length
  hanc_score' : ∀ i, (st'.recs[i]).score ≤ (seg.st0.recs[anc' i]).score
  hanc_rate' : ∀ i, (st'.recs[i]).rate ≤ (seg.st0.recs[anc' i]).rate
  hanc_cloud' : ∀ i, (st'.recs[i]).isCloud = true → (seg.st0.recs[anc' i]).isCloud = true
  hanc_atom_inj' : ∀ i₁ i₂, (seg.st0.recs[anc' i₁]).isCloud = false → anc' i₁ = anc' i₂ → i₁ = i₂
  segVirtScore' : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ
  segRealScore' : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ
  segDisc' : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ
  hsegDisc'_eq : ∀ slot, segDisc' slot = seg.segDisc slot + (1 / (ctx.n : ℝ)) * (info.stepX slot e - info.stepMu slot)
  segDrift' : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ
  segZ' : ℝ
  hsegZ'_eq : segZ' = seg.segZ + (1 / (ctx.n : ℝ)) * info.stepZ e
  hsegZ'_le : segZ' ≤ ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) * Real.log (Fintype.card Y : ℝ)
  segOneSubPGo' : ℝ
  hsegOneSubPGo'_eq : segOneSubPGo' = seg.segOneSubPGo + (1 / (ctx.n : ℝ)) * (1 - info.pGo)
  hsegOneSubPGo'_nn : 0 ≤ segOneSubPGo'
  hslot_eq' : ∀ slot, slotIsActive seg.b0 anc' slot →
    segVirtScore' slot + segZ' - segRealScore' slot = segDrift' slot + segDisc' slot
  hanc_virt' : ∀ i ∈ activeIndices ctx.p.C st',
    match st'.recs[i], seg.st0.recs[anc' i], seg.b0.binned.ref (anc' i) with
    | .cloud x' s', .cloud x0 s0_r, .cloud (.rank _ _ _) =>
        x' - x0 - seg.b0.priceOf (seg.b0.slotOf (anc' i)) * (s0_r - s') ≤
          segVirtScore' (seg.b0.slotOf (anc' i))
    | .cloud x' s', .cloud x0 s0_r, .cloud .avg =>
        x' - x0 - ctx.p.P * (s0_r - s') ≤ segVirtScore' .avgCloud
    | .atom x', .atom x0, .atom (.rank _ _ _) =>
        x' - x0 ≤ segVirtScore' .rankAtom
    | .atom x', .atom x0, .atom (.direct _) =>
        x' - x0 ≤ segVirtScore' (seg.b0.slotOf (anc' i))
    | _, _, _ => True
  hslot_surv' : ∀ i ∈ activeIndices ctx.p.C st',
    let w0 := realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0
    let w1 := realWeights ctx j' (hj'.trans hs_lt) yPref'
    let mult := fun m => segFactor ctx.W ctx.enc m (seg.hj0_le.trans hj_le_j') (hj'.trans hs_lt) yPref'
    match seg.st0.recs[anc' i], seg.b0.binned.ref (anc' i) with
    | .cloud _ _, .cloud (.rank k _ _) =>
        let q := seg.b0.priceOf (seg.b0.slotOf (anc' i))
        0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / q) ∧
        segRealScore' (seg.b0.slotOf (anc' i)) = B_q ctx.n q (topSet w0 k) mult ∧
        -ctx.p.J * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ segRealScore' (seg.b0.slotOf (anc' i))
    | .cloud _ _, .cloud .avg =>
        (∀ m ∈ topSet w0 ctx.T, 0 < w1 m) ∧
        segRealScore' .avgCloud = B_avg ctx.n (topSet w0 ctx.T) mult ∧
        -ctx.W.L * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ segRealScore' .avgCloud
    | .atom _, .atom (.rank k _ _) =>
        0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / (1 : ℝ)) ∧
        segRealScore' .rankAtom = B_q ctx.n 1 (topSet w0 k) mult ∧
        -ctx.p.J * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ segRealScore' .rankAtom
    | .atom _, .atom (.direct msg) =>
        0 < w1 msg ∧
        segRealScore' (seg.b0.slotOf (anc' i)) = B_dir ctx.n mult msg
    | _, _ => False
  dirAlive' : Finset (Fin seg.st0.recs.length)
  hdirAlive'_eq : dirAlive' = activeDirectAncs seg.b0 anc'
  hdirAlive'_sub : dirAlive' ⊆ info.dirAncNow
  hdirAncNow_sub : info.dirAncNow ⊆ seg.dirAlive
  hdirAlive'_card_le : dirAlive'.card ≤ seg.dirStartCard
  modCount' : Fin seg.st0.recs.length → ℕ
  hmodCount'_eq : ∀ u, modCount' u = seg.modCount u + if u ∈ info.modSet then 1 else 0
  hdir_bal' : ∀ u ∈ dirAlive', ∀ v ∈ dirAlive', modCount' u ≤ modCount' v + 1
  hdir_mean' : ∀ _hne : dirAlive'.Nonempty,
    (∑ u ∈ dirAlive', (modCount' u : ℝ)) / (dirAlive'.card : ℝ) ≤
      ctx.p.t * (((s + 1) - seg.s0 : ℕ) : ℝ) + Real.log ((seg.dirStartCard : ℝ) / (dirAlive'.card : ℝ))
  hdrift_le' : ∀ slot,
    segDrift' slot ≤
      50 * ctx.p.C ^ 2 * ctx.p.t * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) +
      (1 + Real.log (Fintype.card Y : ℝ)) * segOneSubPGo' +
      (match slot with
       | .direct idx => if h : idx.1 < seg.st0.recs.length then
           ctx.W.L * ((modCount' ⟨idx.1, h⟩ : ℝ) / (ctx.n : ℝ)) else 0
       | _ => 0)
  segErr : ℝ
  hsegErr_eq : segErr = ∑ slot : RefSlot ctx.R ctx.p.w ctx.p.K, |segDisc' slot|

open Classical in
lemma stepSegPost_hanc_virt {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y) :
    let info := evalStep ctx hs_lt strat seg
    let upd := info.updFn (info.assignOf e.1)
    let st' := upd.next
    let anc' : Fin st'.recs.length → Fin seg.st0.recs.length := fun i => info.ancMid (upd.parent i)
    let segVirtScore' : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ := fun slot =>
      if slotIsActive seg.b0 info.ancMid slot then
        seg.segVirtScore slot + (1 / (ctx.n : ℝ)) * info.lVirt slot e.1
      else seg.segVirtScore slot
    ∀ i ∈ activeIndices ctx.p.C st',
      match st'.recs[i], seg.st0.recs[anc' i], seg.b0.binned.ref (anc' i) with
      | .cloud x' s', .cloud x0 s0_r, .cloud (.rank _ _ _) =>
          x' - x0 - seg.b0.priceOf (seg.b0.slotOf (anc' i)) * (s0_r - s') ≤
            segVirtScore' (seg.b0.slotOf (anc' i))
      | .cloud x' s', .cloud x0 s0_r, .cloud .avg =>
          x' - x0 - ctx.p.P * (s0_r - s') ≤ segVirtScore' .avgCloud
      | .atom x', .atom x0, .atom (.rank _ _ _) =>
          x' - x0 ≤ segVirtScore' .rankAtom
      | .atom x', .atom x0, .atom (.direct _) =>
          x' - x0 ≤ segVirtScore' (seg.b0.slotOf (anc' i))
      | _, _, _ => True := by
  intro info upd st' anc' segVirtScore' i hi
  have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
  have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
  have hanc_score' : ∀ k, (st'.recs[k]).score ≤ (seg.st0.recs[anc' k]).score := fun k =>
    (update_score_le hpos_sm hh_nn upd k).trans
      (by rw [reorg_score_eq]; exact seg.hanc_score (info.reorg.parent (upd.parent k)))
  have hanc_cloud' : ∀ k, (st'.recs[k]).isCloud = true → (seg.st0.recs[anc' k]).isCloud = true := fun k hc =>
    seg.hanc_cloud _ (reorg_isCloud info.reorg (upd.parent k) ((update_isCloud_iff upd k).symm.trans hc))
  have hmid_act : upd.parent i ∈ activeIndices ctx.p.C info.reorg.next :=
    update_parent_mem_activeIndices hpos_sm hh_nn upd hi
  have hprev_act : info.reorg.parent (upd.parent i) ∈ activeIndices ctx.p.C st :=
    reorg_parent_mem_activeIndices info.reorg hmid_act
  have hu_act : anc' i ∈ activeIndices ctx.p.C seg.st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (hanc_score' i)⟩
  have hprev_virt :
      match st.recs[info.reorg.parent (upd.parent i)], seg.st0.recs[anc' i], seg.b0.binned.ref (anc' i) with
      | .cloud x' s', .cloud x0 s0_r, .cloud (.rank _ _ _) =>
          x' - x0 - seg.b0.priceOf (seg.b0.slotOf (anc' i)) * (s0_r - s') ≤
            seg.segVirtScore (seg.b0.slotOf (anc' i))
      | .cloud x' s', .cloud x0 s0_r, .cloud .avg =>
          x' - x0 - ctx.p.P * (s0_r - s') ≤ seg.segVirtScore .avgCloud
      | .atom x', .atom x0, .atom (.rank _ _ _) =>
          x' - x0 ≤ seg.segVirtScore .rankAtom
      | .atom x', .atom x0, .atom (.direct _) =>
          x' - x0 ≤ seg.segVirtScore (seg.b0.slotOf (anc' i))
      | _, _, _ => True :=
    seg.hanc_virt (info.reorg.parent (upd.parent i)) hprev_act
  have hvu := upd.valid i
  have hvr := info.reorg.valid (upd.parent i)
  have hcl := binned_slot_classify seg.b0 hu_act
  cases hgi : st'.recs[i] with
  | cloud x' s' =>
    have hgi' : upd.next.recs[i] = .cloud x' s' := hgi
    cases hgm : info.reorg.next.recs[upd.parent i] with
    | atom _ => simp [hgi', hgm] at hvu
    | cloud xm sm =>
      cases hgp : st.recs[info.reorg.parent (upd.parent i)] with
      | atom _ => simp [hgm, hgp] at hvr
      | cloud xp sp =>
        simp only [hgm, hgp] at hvr; rcases hvr with ⟨rfl, rfl⟩
        simp only [hgi', hgm] at hvu
        cases hgu : seg.st0.recs[anc' i] with
        | atom _ =>
          have hc := hanc_cloud' i (by rw [hgi]; rfl)
          simp [hgu, TrackA.Record.isCloud] at hc
        | cloud x0 s0_r =>
          cases hru : seg.b0.binned.ref (anc' i) with
          | atom _ => trivial
          | cloud cref =>
            cases cref with
            | rank k hk1 hkM =>
              simp only [hgp, hgu, hru] at hprev_virt
              simp only [hgu, hru] at hcl
              obtain ⟨bs, br, hslot⟩ := hcl
              have hact_mid : slotIsActive seg.b0 info.ancMid (seg.b0.slotOf (anc' i)) := ⟨upd.parent i, hmid_act, rfl⟩
              have hpb := seg.b0.price_bounds (seg.b0.slotOf (anc' i))
              have hcd : (info.assignOf e.1).cloudDist (upd.parent i) =
                  info.piVirtSlot (seg.b0.slotOf (anc' i)) := by
                change (if upd.parent i ∈ activeIndices ctx.p.C info.reorg.next then
                    info.piVirtSlot (seg.b0.slotOf (info.ancMid (upd.parent i))) else Simplex.uniform) = _
                simp only [hmid_act, ↓reduceIte]; rfl
              have hlv : info.lVirt (seg.b0.slotOf (anc' i)) e.1 =
                  TrackA.f_price (ctx.W.smooth ctx.p.A ctx.p.A_nonneg)
                    (info.piVirtSlot (seg.b0.slotOf (anc' i))) (info.QOf e.1)
                    (seg.b0.priceOf (seg.b0.slotOf (anc' i))) := by
                rw [hslot]
                change (if slotIsActive seg.b0 info.ancMid (.rankCloud bs br) then
                    TrackA.f_price (ctx.W.smooth ctx.p.A ctx.p.A_nonneg)
                      (info.piVirtSlot (.rankCloud bs br)) (info.QOf e.1) (seg.b0.priceOf (.rankCloud bs br))
                  else 0) = _
                have hact_bs : slotIsActive seg.b0 info.ancMid (.rankCloud bs br) := hslot ▸ hact_mid
                simp only [hact_bs, ↓reduceIte]
              have hQ : upd.Q = info.QOf e.1 := rfl
              have hfg := TrackA.F_gain_test (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) hpos_sm
                (info.piVirtSlot (seg.b0.slotOf (anc' i))) (info.QOf e.1) hpb.1 hvu.1
              dsimp only [segVirtScore']; simp only [hact_mid, ↓reduceIte]
              rw [hcd, hQ] at hvu
              have hmul := mul_le_mul_of_nonneg_left hfg hh_nn
              rw [mul_sub] at hmul
              rw [hlv, hvu.2.2.2.1, hvu.2.2.2.2]
              linarith [show (1 / (ctx.n : ℝ)) * (seg.b0.priceOf (seg.b0.slotOf (anc' i)) * upd.spend i) =
                seg.b0.priceOf (seg.b0.slotOf (anc' i)) * ((1 / (ctx.n : ℝ)) * upd.spend i) by ring]
            | avg =>
              simp only [hgp, hgu, hru] at hprev_virt
              simp only [hgu, hru] at hcl
              have hact_mid : slotIsActive seg.b0 info.ancMid .avgCloud := ⟨upd.parent i, hmid_act, hcl⟩
              have hcd : (info.assignOf e.1).cloudDist (upd.parent i) = info.piVirtSlot .avgCloud := by
                change (if upd.parent i ∈ activeIndices ctx.p.C info.reorg.next then
                    info.piVirtSlot (seg.b0.slotOf (info.ancMid (upd.parent i))) else Simplex.uniform) = _
                simp only [hmid_act, ↓reduceIte]; exact congrArg info.piVirtSlot hcl
              have hlv : info.lVirt .avgCloud e.1 =
                  TrackA.f_price (ctx.W.smooth ctx.p.A ctx.p.A_nonneg)
                    (info.piVirtSlot .avgCloud) (info.QOf e.1) ctx.p.P := by
                change (if slotIsActive seg.b0 info.ancMid .avgCloud then
                    TrackA.f_price (ctx.W.smooth ctx.p.A ctx.p.A_nonneg)
                      (info.piVirtSlot .avgCloud) (info.QOf e.1) ctx.p.P
                  else 0) = _
                simp only [hact_mid, ↓reduceIte]
              have hQ : upd.Q = info.QOf e.1 := rfl
              have hfg := TrackA.F_gain_test (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) hpos_sm
                (info.piVirtSlot .avgCloud) (info.QOf e.1) ctx.p.P_ge_one hvu.1
              dsimp only [segVirtScore']; simp only [hact_mid, ↓reduceIte]
              rw [hcd, hQ] at hvu
              have hmul := mul_le_mul_of_nonneg_left hfg hh_nn
              rw [mul_sub] at hmul
              rw [hlv, hvu.2.2.2.1, hvu.2.2.2.2]
              linarith [show (1 / (ctx.n : ℝ)) * (ctx.p.P * upd.spend i) =
                ctx.p.P * ((1 / (ctx.n : ℝ)) * upd.spend i) by ring]
  | atom x' =>
    have hgi' : upd.next.recs[i] = .atom x' := hgi
    cases hgm : info.reorg.next.recs[upd.parent i] with
    | cloud _ _ => simp [hgi', hgm] at hvu
    | atom xm =>
      simp only [hgi', hgm] at hvu
      cases hgu : seg.st0.recs[anc' i] with
      | cloud _ _ => trivial
      | atom x0 =>
        cases hgp : st.recs[info.reorg.parent (upd.parent i)] with
        | cloud _ _ =>
          have hc : (seg.st0.recs[anc' i]).isCloud = true :=
            seg.hanc_cloud (info.reorg.parent (upd.parent i)) (by rw [hgp]; rfl)
          simp [hgu, TrackA.Record.isCloud] at hc
        | atom xp =>
          simp only [hgm, hgp] at hvr; subst hvr
          cases hru : seg.b0.binned.ref (anc' i) with
          | cloud _ => trivial
          | atom aref =>
            cases aref with
            | rank k hk1 hkM =>
              simp only [hgp, hgu, hru] at hprev_virt
              simp only [hgu, hru] at hcl
              have hact_mid : slotIsActive seg.b0 info.ancMid .rankAtom := ⟨upd.parent i, hmid_act, hcl⟩
              have hai : (info.assignOf e.1).atomInput (upd.parent i) = e.1 := by
                change (if upd.parent i ∈ activeIndices ctx.p.C info.reorg.next then
                    match seg.st0.recs[info.ancMid (upd.parent i)], seg.b0.binned.ref (info.ancMid (upd.parent i)) with
                    | .cloud _ _, .cloud (.rank _ _ _) =>
                        Classical.choose (TrackA.simplex_exists_pos (info.piTildeSlot (seg.b0.slotOf (info.ancMid (upd.parent i)))))
                    | .atom _, .atom (.rank _ _ _) => e.1
                    | .atom _, .atom (.direct _) => info.aVirt (info.ancMid (upd.parent i))
                    | _, _ => Classical.choice ‹Nonempty X›
                  else Classical.choice ‹Nonempty X›) = e.1
                simp only [hmid_act, ↓reduceIte]
                change (match seg.st0.recs[anc' i], seg.b0.binned.ref (anc' i) with
                  | .cloud _ _, .cloud (.rank _ _ _) => _
                  | .atom _, .atom (.rank _ _ _) => e.1
                  | .atom _, .atom (.direct _) => info.aVirt (anc' i)
                  | _, _ => Classical.choice ‹Nonempty X›) = e.1
                rw [hgu, hru]
              have hlv : info.lVirt .rankAtom e.1 =
                  ∑ y : Y, info.QOf e.1 y * Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob e.1 y) := by
                change (if slotIsActive seg.b0 info.ancMid .rankAtom then
                    ∑ y : Y, info.QOf e.1 y * Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob e.1 y)
                  else 0) = _
                simp only [hact_mid, ↓reduceIte]
              have hQ : upd.Q = info.QOf e.1 := rfl
              dsimp only [segVirtScore']; simp only [hact_mid, ↓reduceIte]
              rw [hai, hQ] at hvu; rw [hlv]; linarith
            | direct msg =>
              simp only [hgp, hgu, hru] at hprev_virt
              simp only [hgu, hru] at hcl
              have hact_mid : slotIsActive seg.b0 info.ancMid (seg.b0.slotOf (anc' i)) := ⟨upd.parent i, hmid_act, rfl⟩
              have hai : (info.assignOf e.1).atomInput (upd.parent i) = info.aVirt (anc' i) := by
                change (if upd.parent i ∈ activeIndices ctx.p.C info.reorg.next then
                    match seg.st0.recs[info.ancMid (upd.parent i)], seg.b0.binned.ref (info.ancMid (upd.parent i)) with
                    | .cloud _ _, .cloud (.rank _ _ _) =>
                        Classical.choose (TrackA.simplex_exists_pos (info.piTildeSlot (seg.b0.slotOf (info.ancMid (upd.parent i)))))
                    | .atom _, .atom (.rank _ _ _) => e.1
                    | .atom _, .atom (.direct _) => info.aVirt (info.ancMid (upd.parent i))
                    | _, _ => Classical.choice ‹Nonempty X›
                  else Classical.choice ‹Nonempty X›) = info.aVirt (anc' i)
                simp only [hmid_act, ↓reduceIte]
                change (match seg.st0.recs[anc' i], seg.b0.binned.ref (anc' i) with
                  | .cloud _ _, .cloud (.rank _ _ _) => _
                  | .atom _, .atom (.rank _ _ _) => e.1
                  | .atom _, .atom (.direct _) => info.aVirt (anc' i)
                  | _, _ => Classical.choice ‹Nonempty X›) = info.aVirt (anc' i)
                rw [hgu, hru]
              have hlt : (anc' i).1 < seg.st0.recs.length := (anc' i).2
              have hlv : info.lVirt (seg.b0.slotOf (anc' i)) e.1 =
                  ∑ y : Y, info.QOf e.1 y *
                    Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt (anc' i)) y) := by
                rw [hcl]
                have hact_d : slotIsActive seg.b0 info.ancMid (.direct ⟨(anc' i).1, lt_of_lt_of_le (anc' i).2 seg.st0.len_le⟩) :=
                  hcl ▸ hact_mid
                change (if slotIsActive seg.b0 info.ancMid (.direct ⟨(anc' i).1, lt_of_lt_of_le (anc' i).2 seg.st0.len_le⟩) then
                    if h : (anc' i).1 < seg.st0.recs.length then
                      ∑ y : Y, info.QOf e.1 y * Real.log ((ctx.W.smooth ctx.p.A ctx.p.A_nonneg).prob (info.aVirt ⟨(anc' i).1, h⟩) y)
                    else 0
                  else 0) = _
                simp only [hact_d, hlt, ↓reduceIte, ↓reduceDIte]
              have hQ : upd.Q = info.QOf e.1 := rfl
              dsimp only [segVirtScore']; simp only [hact_mid, ↓reduceIte]
              rw [hai, hQ] at hvu; rw [hlv]; linarith

open Classical in
lemma stepSegPost_hslot_surv {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y) :
    let info := evalStep ctx hs_lt strat seg
    let upd := info.updFn (info.assignOf e.1)
    let st' := upd.next
    let j' := nextJOf info.isJoint j e
    let hj' : j' ≤ s + 1 := (nextJOf_le_succ info.isJoint j e).trans (Nat.add_le_add_right hj 1)
    let hj_le_j' : j ≤ j' := nextJOf_ge info.isJoint j e
    let yPref' := nextYPrefOf info.isJoint yPref e
    let anc' : Fin st'.recs.length → Fin seg.st0.recs.length := fun i => info.ancMid (upd.parent i)
    let segRealScore' : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ := fun slot =>
      if slotIsActive seg.b0 info.ancMid slot then
        seg.segRealScore slot +
          (match e.2 with | some y => if info.isJoint e then (1 / (ctx.n : ℝ)) * info.lReal slot y else 0 | none => 0)
      else seg.segRealScore slot
    ∀ i ∈ activeIndices ctx.p.C st',
      let w0 := realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0
      let w1 := realWeights ctx j' (hj'.trans hs_lt) yPref'
      let mult := fun m => segFactor ctx.W ctx.enc m (seg.hj0_le.trans hj_le_j') (hj'.trans hs_lt) yPref'
      match seg.st0.recs[anc' i], seg.b0.binned.ref (anc' i) with
      | .cloud _ _, .cloud (.rank k _ _) =>
          let q := seg.b0.priceOf (seg.b0.slotOf (anc' i))
          0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / q) ∧
          segRealScore' (seg.b0.slotOf (anc' i)) = B_q ctx.n q (topSet w0 k) mult ∧
          -ctx.p.J * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ segRealScore' (seg.b0.slotOf (anc' i))
      | .cloud _ _, .cloud .avg =>
          (∀ m ∈ topSet w0 ctx.T, 0 < w1 m) ∧
          segRealScore' .avgCloud = B_avg ctx.n (topSet w0 ctx.T) mult ∧
          -ctx.W.L * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ segRealScore' .avgCloud
      | .atom _, .atom (.rank k _ _) =>
          0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / (1 : ℝ)) ∧
          segRealScore' .rankAtom = B_q ctx.n 1 (topSet w0 k) mult ∧
          -ctx.p.J * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ segRealScore' .rankAtom
      | .atom _, .atom (.direct msg) =>
          0 < w1 msg ∧
          segRealScore' (seg.b0.slotOf (anc' i)) = B_dir ctx.n mult msg
      | _, _ => False := by
  intro info upd st' j' hj' hj_le_j' yPref' anc' segRealScore' i hi w0 w1 mult1
  have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
  have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
  have hanc_score' : ∀ k, (st'.recs[k]).score ≤ (seg.st0.recs[anc' k]).score := fun k =>
    (update_score_le hpos_sm hh_nn upd k).trans
      (by rw [reorg_score_eq]; exact seg.hanc_score (info.reorg.parent (upd.parent k)))
  have hstep_sub : (((s + 1) - seg.s0 : ℕ) : ℝ) = ((s - seg.s0 : ℕ) : ℝ) + 1 := by
    have : (s + 1) - seg.s0 = (s - seg.s0) + 1 := by have := seg.hs0; omega
    rw [this, Nat.cast_add, Nat.cast_one]
  have hmid_act : upd.parent i ∈ activeIndices ctx.p.C info.reorg.next :=
    update_parent_mem_activeIndices hpos_sm hh_nn upd hi
  have hprev_act : info.reorg.parent (upd.parent i) ∈ activeIndices ctx.p.C st :=
    reorg_parent_mem_activeIndices info.reorg hmid_act
  have hu_act : anc' i ∈ activeIndices ctx.p.C seg.st0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (hanc_score' i)⟩
  have hps :
      let w0 := realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0
      let w1 := realWeights ctx j (hj.trans hs) yPref
      let mult := fun m => segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref
      match seg.st0.recs[anc' i], seg.b0.binned.ref (anc' i) with
      | .cloud _ _, .cloud (.rank k _ _) =>
          let q := seg.b0.priceOf (seg.b0.slotOf (anc' i))
          0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / q) ∧
          seg.segRealScore (seg.b0.slotOf (anc' i)) = B_q ctx.n q (topSet w0 k) mult ∧
          -ctx.p.J * (((s - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ seg.segRealScore (seg.b0.slotOf (anc' i))
      | .cloud _ _, .cloud .avg =>
          (∀ m ∈ topSet w0 ctx.T, 0 < w1 m) ∧
          seg.segRealScore .avgCloud = B_avg ctx.n (topSet w0 ctx.T) mult ∧
          -ctx.W.L * (((s - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ seg.segRealScore .avgCloud
      | .atom _, .atom (.rank k _ _) =>
          0 < ∑ m ∈ topSet w0 k, (mult m) ^ (1 / (1 : ℝ)) ∧
          seg.segRealScore .rankAtom = B_q ctx.n 1 (topSet w0 k) mult ∧
          -ctx.p.J * (((s - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ seg.segRealScore .rankAtom
      | .atom _, .atom (.direct msg) =>
          0 < w1 msg ∧
          seg.segRealScore (seg.b0.slotOf (anc' i)) = B_dir ctx.n mult msg
      | _, _ => False :=
    seg.hslot_surv (info.reorg.parent (upd.parent i)) hprev_act
  have hcl := binned_slot_classify seg.b0 hu_act
  have hvu := seg.b0.binned.valid (anc' i) hu_act
  have hj_lt_n : j < ctx.n := lt_of_le_of_lt hj hs_lt
  have hdiv_step : ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) =
      (((s - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) + 1 / (ctx.n : ℝ) := by rw [hstep_sub, add_div]
  have hξ1 : ctx.p.ξ ≤ 1 := by unfold TrackBParams.ξ; exact pow_le_one₀ ctx.p.ht_pos.le ctx.p.t_le_one
  set mult0 : Fin ctx.M → ℝ := fun m => segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref
  set aReal : Fin ctx.M → X := fun m => ctx.enc.encode ⟨j, hj_lt_n⟩ m yPref
  cases hgu : seg.st0.recs[anc' i] with
  | cloud x0 s0_r =>
    cases hru : seg.b0.binned.ref (anc' i) with
    | atom _ => simp [hgu, hru] at hps
    | cloud cref =>
      cases cref with
      | rank k hk1 hkM =>
        simp only [hgu, hru] at hps hcl
        obtain ⟨bs, br, hslot⟩ := hcl
        set q := seg.b0.priceOf (seg.b0.slotOf (anc' i))
        have hpb := seg.b0.price_bounds (seg.b0.slotOf (anc' i))
        have hact_mid : slotIsActive seg.b0 info.ancMid (seg.b0.slotOf (anc' i)) := ⟨upd.parent i, hmid_act, rfl⟩
        have hS : (topSet w0 k).Nonempty := Finset.card_pos.mp (by rw [card_topSet w0 hkM]; omega)
        have hnj_none : ∀ a : X, info.isJoint (a, none) ≠ true := fun a => by
          change (match (none : Option Y) with
            | some y => decide (info.go a = true ∧ y ∈ info.allow) | none => false) ≠ true
          simp
        rcases e with ⟨a, oy⟩
        cases oy with
        | none =>
          have hm_eq : mult1 = mult0 := funext (fun m => segFactor_nextYPref_of_not_joint ctx.W ctx.enc m
            info.isJoint seg.hj0_le hj_lt_n yPref (a, none) (hnj_none a))
          have hrs_eq : segRealScore' (seg.b0.slotOf (anc' i)) = seg.segRealScore (seg.b0.slotOf (anc' i)) := by
            dsimp only [segRealScore']; simp only [hact_mid, ↓reduceIte, add_zero]
          rw [hm_eq, hrs_eq]
          refine ⟨hps.1, hps.2.1, ?_⟩
          have hJ0 := ctx.p.J_nonneg; rw [hdiv_step]; nlinarith [hps.2.2, hh_nn]
        | some y =>
          by_cases hji : info.isJoint (a, some y) = true
          · have hy : y ∈ info.allow := (of_decide_eq_true hji).2
            have hm_eq : mult1 = fun m => mult0 m * ctx.W.prob (aReal m) y :=
              funext (fun m => segFactor_nextYPref_of_joint ctx.W ctx.enc m info.isJoint seg.hj0_le hj_lt_n yPref a y hji)
            have hpi_eq := evalStep_piSlot_rankCloud ctx hs_lt strat seg hmid_act hgu hru hps.1
            have hret := evalStep_allow_rank ctx hs_lt strat seg (slot := .rankCloud bs br) trivial (hslot ▸ hact_mid) hy
            rw [← hslot, hpi_eq] at hret
            obtain ⟨a', ha'ξ, ha'w⟩ := hret
            have hcol_pos : 0 < ∑ a : X, rankInputDist q (topSet w0 k) mult0 aReal
                (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hps.1 a *
                (ctx.W.prob a y) ^ (1 / q) :=
              lt_of_lt_of_le (mul_pos (lt_of_lt_of_le ctx.p.ξ_pos ha'ξ) (Real.rpow_pos_of_pos ha'w _))
                (Finset.single_le_sum (fun b _ => mul_nonneg (Simplex.nonneg _ b)
                  (Real.rpow_nonneg (ctx.W.nonneg b y) _)) (Finset.mem_univ a'))
            have hsum_pos : 0 < ∑ m ∈ topSet w0 k, (mult1 m) ^ (1 / q) := by
              rw [hm_eq]
              have hZ := hps.1
              have hfac : ∑ m ∈ topSet w0 k, (mult0 m * ctx.W.prob (aReal m) y) ^ (1 / q) =
                  (∑ m ∈ topSet w0 k, (mult0 m) ^ (1 / q)) *
                    ∑ b : X, rankInputDist q (topSet w0 k) mult0 aReal
                      (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hZ b *
                      (ctx.W.prob b y) ^ (1 / q) := by
                have hsp : ∀ m ∈ topSet w0 k, (mult0 m * ctx.W.prob (aReal m) y) ^ (1 / q) =
                    ∑ b : X, (if aReal m = b then (mult0 m) ^ (1 / q) else 0) * (ctx.W.prob b y) ^ (1 / q) := by
                  intro m _
                  rw [Real.mul_rpow (segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref)
                    (ctx.W.nonneg (aReal m) y)]
                  have ht : ∀ b : X, (if aReal m = b then (mult0 m) ^ (1 / q) else 0) * (ctx.W.prob b y) ^ (1 / q) =
                      if aReal m = b then (mult0 m) ^ (1 / q) * (ctx.W.prob (aReal m) y) ^ (1 / q) else 0 := by
                    intro b; split_ifs with h <;> [rw [h]; simp]
                  simp_rw [ht]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
                rw [Finset.sum_congr rfl hsp, Finset.sum_comm, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro b _
                dsimp [rankInputDist]; rw [← Finset.sum_mul]
                have hZ' : (∑ m ∈ topSet w0 k, mult0 m ^ (1 / q)) ≠ 0 := hZ.ne'
                field_simp [hZ']
              rw [hfac]; exact mul_pos hZ hcol_pos
            have hstep_B := B_q_step ctx.W (n := ctx.n) (lt_of_lt_of_le zero_lt_one hpb.1)
              (topSet w0 k) hS mult0 aReal y
              (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hps.1 hcol_pos
            have hlr : info.lReal (seg.b0.slotOf (anc' i)) y =
                TrackA.ell ctx.W (info.piSlot (seg.b0.slotOf (anc' i))) q y := by
              dsimp only [q]
              rw [hslot]
              have hact_bs : slotIsActive seg.b0 info.ancMid (.rankCloud bs br) := hslot ▸ hact_mid
              change (if slotIsActive seg.b0 info.ancMid (.rankCloud bs br) then
                  TrackA.ell ctx.W (info.piSlot (.rankCloud bs br)) (seg.b0.priceOf (.rankCloud bs br)) y else 0) = _
              simp only [hact_bs, ↓reduceIte]
            have hrs_eq : segRealScore' (seg.b0.slotOf (anc' i)) = B_q ctx.n q (topSet w0 k) mult1 := by
              dsimp only [segRealScore']; simp only [hact_mid, hji, ↓reduceIte]
              rw [hps.2.1, hlr, hpi_eq, hm_eq, hstep_B]; ring
            have hell_lo := (ell_bounds_of_retained ctx.W _ ctx.p.ξ_pos hξ1 hpb.1 hpb.2 ⟨a', ha'ξ, ha'w⟩).1
            have hell_lo' : -ctx.p.J ≤ info.lReal (seg.b0.slotOf (anc' i)) y := by
              rw [hlr, hpi_eq]; exact hell_lo
            refine ⟨hsum_pos, hrs_eq, ?_⟩
            dsimp only [segRealScore']; simp only [hact_mid, hji, ↓reduceIte]
            rw [hdiv_step]; nlinarith [hps.2.2, hh_nn, hell_lo']
          · have hm_eq : mult1 = mult0 := funext (fun m => segFactor_nextYPref_of_not_joint ctx.W ctx.enc m
              info.isJoint seg.hj0_le hj_lt_n yPref (a, some y) hji)
            have hrs_eq : segRealScore' (seg.b0.slotOf (anc' i)) = seg.segRealScore (seg.b0.slotOf (anc' i)) := by
              dsimp only [segRealScore']; simp only [hact_mid, hji, Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [hm_eq, hrs_eq]
            refine ⟨hps.1, hps.2.1, ?_⟩
            have hJ0 := ctx.p.J_nonneg; rw [hdiv_step]; nlinarith [hps.2.2, hh_nn]
      | avg =>
        simp only [hgu, hru] at hps hcl
        have havg : seg.b0.binned.isAveragedSeg := by
          have hu_cl : anc' i ∈ activeCloudIndices ctx.p.C seg.st0 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hu_act).2⟩
            change (seg.st0.recs[anc' i]).isCloud = true; rw [hgu]; rfl
          exact ⟨anc' i, hu_cl, hru⟩
        have hact_mid : slotIsActive seg.b0 info.ancMid .avgCloud := ⟨upd.parent i, hmid_act, hcl⟩
        have hS : (topSet w0 ctx.T).Nonempty :=
          Finset.card_pos.mp (by rw [card_topSet w0 ctx.hLN.hT_le]; exact ctx.hLN.hT1)
        have hnj_none : ∀ a : X, info.isJoint (a, none) ≠ true := fun a => by
          change (match (none : Option Y) with
            | some y => decide (info.go a = true ∧ y ∈ info.allow) | none => false) ≠ true
          simp
        have hmult0_pos : ∀ m ∈ topSet w0 ctx.T, 0 < mult0 m := fun m hm => by
          have h1 := hps.1 m hm
          have hfac := prefixProb_eq_mul_segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) seg.yPref0 yPref seg.hyPref0
          change 0 < prefixProb ctx.W ctx.enc m j (hj.trans hs) yPref at h1
          rw [hfac] at h1
          by_contra hnp
          have hz : mult0 m = 0 := le_antisymm (not_lt.mp hnp) (segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref)
          change segFactor ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref = 0 at hz
          rw [hz, mul_zero] at h1; linarith
        rcases e with ⟨a, oy⟩
        cases oy with
        | none =>
          have hm_eq : mult1 = mult0 := funext (fun m => segFactor_nextYPref_of_not_joint ctx.W ctx.enc m
            info.isJoint seg.hj0_le hj_lt_n yPref (a, none) (hnj_none a))
          have hw_eq : ∀ m, realWeights ctx j' (hj'.trans hs_lt) yPref' m = realWeights ctx j (hj.trans hs) yPref m :=
            fun m => realWeights_nextYPref_of_not_joint ctx info.isJoint hj_lt_n yPref (a, none) (hnj_none a) m
          have hrs_eq : segRealScore' .avgCloud = seg.segRealScore .avgCloud := by
            dsimp only [segRealScore']; simp only [hact_mid, ↓reduceIte, add_zero]
          refine ⟨fun m hm => by dsimp only [w1]; rw [hw_eq m]; exact hps.1 m hm, by rw [hrs_eq, hm_eq]; exact hps.2.1, ?_⟩
          rw [hrs_eq, hdiv_step]; nlinarith [hps.2.2, ctx.W.L_nonneg, hh_nn]
        | some y =>
          by_cases hji : info.isJoint (a, some y) = true
          · have hy : y ∈ info.allow := (of_decide_eq_true hji).2
            have hyc : y ∈ commonCols ctx.W := by
              have hallow_eq : info.allow = commonCols ctx.W := by
                change (if seg.b0.binned.isAveragedSeg then commonCols ctx.W else _) = commonCols ctx.W
                simp only [havg, ↓reduceIte]
              rwa [hallow_eq] at hy
            have hwy : ∀ m ∈ topSet w0 ctx.T, 0 < ctx.W.prob (aReal m) y :=
              fun m _ => (mem_commonCols_iff ctx.W y).mp hyc (aReal m)
            have hm_eq : mult1 = fun m => mult0 m * ctx.W.prob (aReal m) y :=
              funext (fun m => segFactor_nextYPref_of_joint ctx.W ctx.enc m info.isJoint seg.hj0_le hj_lt_n yPref a y hji)
            have hw_eq : ∀ m, realWeights ctx j' (hj'.trans hs_lt) yPref' m =
                realWeights ctx j (hj.trans hs) yPref m * ctx.W.prob (aReal m) y :=
              fun m => realWeights_nextYPref_of_joint ctx info.isJoint hj_lt_n yPref a y hji m
            have hstep_B := B_avg_step ctx.W (n := ctx.n) (topSet w0 ctx.T) hS mult0 aReal y hmult0_pos hwy
            have hlr : info.lReal .avgCloud y = TrackA.ell_inf ctx.W (avgInputDist (topSet w0 ctx.T) hS aReal) y := by
              change (if slotIsActive seg.b0 info.ancMid .avgCloud then
                  TrackA.ell_inf ctx.W (avgInputDist (topSet w0 ctx.T) _ aReal) y else 0) = _
              simp only [hact_mid, ↓reduceIte]
            have hrs_eq : segRealScore' .avgCloud = B_avg ctx.n (topSet w0 ctx.T) mult1 := by
              dsimp only [segRealScore']; simp only [hact_mid, hji, ↓reduceIte]
              rw [hps.2.1, hlr, hm_eq, hstep_B]; ring
            have hell_lo := (ell_inf_bounds_of_common ctx.W (avgInputDist (topSet w0 ctx.T) hS aReal) hyc).1
            refine ⟨fun m hm => by dsimp only [w1]; rw [hw_eq m]; exact mul_pos (hps.1 m hm) (hwy m hm), hrs_eq, ?_⟩
            dsimp only [segRealScore']; simp only [hact_mid, hji, ↓reduceIte]
            rw [hlr, hdiv_step]; nlinarith [hps.2.2, hh_nn, hell_lo]
          · have hm_eq : mult1 = mult0 := funext (fun m => segFactor_nextYPref_of_not_joint ctx.W ctx.enc m
              info.isJoint seg.hj0_le hj_lt_n yPref (a, some y) hji)
            have hw_eq : ∀ m, realWeights ctx j' (hj'.trans hs_lt) yPref' m = realWeights ctx j (hj.trans hs) yPref m :=
              fun m => realWeights_nextYPref_of_not_joint ctx info.isJoint hj_lt_n yPref (a, some y) hji m
            have hrs_eq : segRealScore' .avgCloud = seg.segRealScore .avgCloud := by
              dsimp only [segRealScore']; simp only [hact_mid, hji, Bool.false_eq_true, ↓reduceIte, add_zero]
            refine ⟨fun m hm => by dsimp only [w1]; rw [hw_eq m]; exact hps.1 m hm, by rw [hrs_eq, hm_eq]; exact hps.2.1, ?_⟩
            rw [hrs_eq, hdiv_step]; nlinarith [hps.2.2, ctx.W.L_nonneg, hh_nn]
  | atom x0 =>
    cases hru : seg.b0.binned.ref (anc' i) with
    | cloud _ => simp [hgu, hru] at hps
    | atom aref =>
      cases aref with
      | rank k hk1 hkM =>
        simp only [hgu, hru] at hps hcl
        have hact_mid : slotIsActive seg.b0 info.ancMid .rankAtom := ⟨upd.parent i, hmid_act, hcl⟩
        have hS : (topSet w0 k).Nonempty := Finset.card_pos.mp (by rw [card_topSet w0 hkM]; omega)
        have hnj_none : ∀ a : X, info.isJoint (a, none) ≠ true := fun a => by
          change (match (none : Option Y) with
            | some y => decide (info.go a = true ∧ y ∈ info.allow) | none => false) ≠ true
          simp
        rcases e with ⟨a, oy⟩
        cases oy with
        | none =>
          have hm_eq : mult1 = mult0 := funext (fun m => segFactor_nextYPref_of_not_joint ctx.W ctx.enc m
            info.isJoint seg.hj0_le hj_lt_n yPref (a, none) (hnj_none a))
          have hrs_eq : segRealScore' .rankAtom = seg.segRealScore .rankAtom := by
            dsimp only [segRealScore']; simp only [hact_mid, ↓reduceIte, add_zero]
          rw [hm_eq, hrs_eq]
          refine ⟨hps.1, hps.2.1, ?_⟩
          have hJ0 := ctx.p.J_nonneg; rw [hdiv_step]; nlinarith [hps.2.2, hh_nn]
        | some y =>
          by_cases hji : info.isJoint (a, some y) = true
          · have hy : y ∈ info.allow := (of_decide_eq_true hji).2
            have hm_eq : mult1 = fun m => mult0 m * ctx.W.prob (aReal m) y :=
              funext (fun m => segFactor_nextYPref_of_joint ctx.W ctx.enc m info.isJoint seg.hj0_le hj_lt_n yPref a y hji)
            have hpi_eq := evalStep_piSlot_rankAtom ctx hs_lt strat seg hmid_act hgu hru hps.1
            have hret := evalStep_allow_rank ctx hs_lt strat seg (slot := .rankAtom) trivial hact_mid hy
            rw [hpi_eq] at hret
            obtain ⟨a', ha'ξ, ha'w⟩ := hret
            have hcol_pos : 0 < ∑ b : X, rankInputDist 1 (topSet w0 k) mult0 aReal
                (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hps.1 b *
                (ctx.W.prob b y) ^ (1 / (1 : ℝ)) :=
              lt_of_lt_of_le (mul_pos (lt_of_lt_of_le ctx.p.ξ_pos ha'ξ) (Real.rpow_pos_of_pos ha'w _))
                (Finset.single_le_sum (fun b _ => mul_nonneg (Simplex.nonneg _ b)
                  (Real.rpow_nonneg (ctx.W.nonneg b y) _)) (Finset.mem_univ a'))
            have hsum_pos : 0 < ∑ m ∈ topSet w0 k, (mult1 m) ^ (1 / (1 : ℝ)) := by
              rw [hm_eq]
              have hZ := hps.1
              have hfac : ∑ m ∈ topSet w0 k, (mult0 m * ctx.W.prob (aReal m) y) ^ (1 / (1 : ℝ)) =
                  (∑ m ∈ topSet w0 k, (mult0 m) ^ (1 / (1 : ℝ))) *
                    ∑ b : X, rankInputDist 1 (topSet w0 k) mult0 aReal
                      (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hZ b *
                      (ctx.W.prob b y) ^ (1 / (1 : ℝ)) := by
                have hsp : ∀ m ∈ topSet w0 k, (mult0 m * ctx.W.prob (aReal m) y) ^ (1 / (1 : ℝ)) =
                    ∑ b : X, (if aReal m = b then (mult0 m) ^ (1 / (1 : ℝ)) else 0) * (ctx.W.prob b y) ^ (1 / (1 : ℝ)) := by
                  intro m _
                  rw [Real.mul_rpow (segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref)
                    (ctx.W.nonneg (aReal m) y)]
                  have ht : ∀ b : X, (if aReal m = b then (mult0 m) ^ (1 / (1 : ℝ)) else 0) * (ctx.W.prob b y) ^ (1 / (1 : ℝ)) =
                      if aReal m = b then (mult0 m) ^ (1 / (1 : ℝ)) * (ctx.W.prob (aReal m) y) ^ (1 / (1 : ℝ)) else 0 := by
                    intro b; split_ifs with h <;> [rw [h]; simp]
                  simp_rw [ht]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
                rw [Finset.sum_congr rfl hsp, Finset.sum_comm, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro b _
                dsimp [rankInputDist]; rw [← Finset.sum_mul]
                have hZ' : (∑ m ∈ topSet w0 k, mult0 m ^ (1 : ℝ)) ≠ 0 := by simpa only [div_one] using hZ.ne'
                field_simp [hZ']
              rw [hfac]; exact mul_pos hZ hcol_pos
            have hstep_B := B_q_step ctx.W (n := ctx.n) zero_lt_one (topSet w0 k) hS mult0 aReal y
              (fun m _ => segFactor_nonneg ctx.W ctx.enc m seg.hj0_le (hj.trans hs) yPref) hps.1 hcol_pos
            have hlr : info.lReal .rankAtom y = TrackA.ell ctx.W (info.piSlot .rankAtom) 1 y := by
              change (if slotIsActive seg.b0 info.ancMid .rankAtom then
                  TrackA.ell ctx.W (info.piSlot .rankAtom) 1 y else 0) = _
              simp only [hact_mid, ↓reduceIte]
            have hrs_eq : segRealScore' .rankAtom = B_q ctx.n 1 (topSet w0 k) mult1 := by
              dsimp only [segRealScore']; simp only [hact_mid, hji, ↓reduceIte]
              rw [hps.2.1, hlr, hpi_eq, hm_eq, hstep_B]; ring
            have hell_lo := (ell_bounds_of_retained ctx.W _ ctx.p.ξ_pos hξ1 le_rfl ctx.p.P_ge_one ⟨a', ha'ξ, ha'w⟩).1
            have hell_lo' : -ctx.p.J ≤ info.lReal .rankAtom y := by rw [hlr, hpi_eq]; exact hell_lo
            refine ⟨hsum_pos, hrs_eq, ?_⟩
            dsimp only [segRealScore']; simp only [hact_mid, hji, ↓reduceIte]
            rw [hdiv_step]; nlinarith [hps.2.2, hh_nn, hell_lo']
          · have hm_eq : mult1 = mult0 := funext (fun m => segFactor_nextYPref_of_not_joint ctx.W ctx.enc m
              info.isJoint seg.hj0_le hj_lt_n yPref (a, some y) hji)
            have hrs_eq : segRealScore' .rankAtom = seg.segRealScore .rankAtom := by
              dsimp only [segRealScore']; simp only [hact_mid, hji, Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [hm_eq, hrs_eq]
            refine ⟨hps.1, hps.2.1, ?_⟩
            have hJ0 := ctx.p.J_nonneg; rw [hdiv_step]; nlinarith [hps.2.2, hh_nn]
      | direct msg =>
        simp only [hgu, hru] at hps hcl
        have hact_mid : slotIsActive seg.b0 info.ancMid (seg.b0.slotOf (anc' i)) := ⟨upd.parent i, hmid_act, rfl⟩
        have hlt : (anc' i).1 < seg.st0.recs.length := (anc' i).2
        have hu_dir : anc' i ∈ info.dirAncNow := by
          have hmid_at : upd.parent i ∈ activeAtomIndices ctx.p.C info.reorg.next := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hmid_act).2⟩
            cases hc : (info.reorg.next.recs[upd.parent i]).isCloud
            · rfl
            · have hcc : (seg.st0.recs[anc' i]).isCloud = true :=
                seg.hanc_cloud (info.reorg.parent (upd.parent i)) (reorg_isCloud info.reorg (upd.parent i) hc)
              rw [hgu] at hcc; cases hcc
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨upd.parent i, hmid_at, rfl⟩, by simp [hgu, hru]⟩
        have hnj_none : ∀ a : X, info.isJoint (a, none) ≠ true := fun a => by
          change (match (none : Option Y) with
            | some y => decide (info.go a = true ∧ y ∈ info.allow) | none => false) ≠ true
          simp
        have hmult0_pos : 0 < mult0 msg := by
          have h1 := hps.1
          have hfac := prefixProb_eq_mul_segFactor ctx.W ctx.enc msg seg.hj0_le (hj.trans hs) seg.yPref0 yPref seg.hyPref0
          change 0 < prefixProb ctx.W ctx.enc msg j (hj.trans hs) yPref at h1
          rw [hfac] at h1
          by_contra hnp
          have hz : mult0 msg = 0 := le_antisymm (not_lt.mp hnp)
            (segFactor_nonneg ctx.W ctx.enc msg seg.hj0_le (hj.trans hs) yPref)
          change segFactor ctx.W ctx.enc msg seg.hj0_le (hj.trans hs) yPref = 0 at hz
          rw [hz, mul_zero] at h1; linarith
        have haTrue_eq : info.aTrue (anc' i) = aReal msg := by
          change (match seg.b0.binned.ref (anc' i) with
            | .atom (.direct msg') => aReal msg' | _ => Classical.choice ‹Nonempty X›) = aReal msg
          rw [hru]
        rcases e with ⟨a, oy⟩
        cases oy with
        | none =>
          have hm_eq : mult1 = mult0 := funext (fun m => segFactor_nextYPref_of_not_joint ctx.W ctx.enc m
            info.isJoint seg.hj0_le hj_lt_n yPref (a, none) (hnj_none a))
          have hw_eq := realWeights_nextYPref_of_not_joint ctx info.isJoint hj_lt_n yPref (a, none)
            (hnj_none a) msg
          have hrs_eq : segRealScore' (seg.b0.slotOf (anc' i)) = seg.segRealScore (seg.b0.slotOf (anc' i)) := by
            dsimp only [segRealScore']; simp only [hact_mid, ↓reduceIte, add_zero]
          exact ⟨by dsimp only [w1]; rw [hw_eq]; exact hps.1, by rw [hrs_eq, hm_eq]; exact hps.2⟩
        | some y =>
          by_cases hji : info.isJoint (a, some y) = true
          · have hy : y ∈ info.allow := (of_decide_eq_true hji).2
            have hwy : 0 < ctx.W.prob (aReal msg) y := by
              rw [← haTrue_eq]; exact evalStep_allow_direct ctx hs_lt strat seg hu_dir hy
            have hm_eq : mult1 = fun m => mult0 m * ctx.W.prob (aReal m) y :=
              funext (fun m => segFactor_nextYPref_of_joint ctx.W ctx.enc m info.isJoint seg.hj0_le hj_lt_n yPref a y hji)
            have hw_eq := realWeights_nextYPref_of_joint ctx info.isJoint hj_lt_n yPref a y hji msg
            have hstep_B := B_dir_step ctx.W (n := ctx.n) mult0 aReal msg y hmult0_pos hwy
            have hlr : info.lReal (seg.b0.slotOf (anc' i)) y = Real.log (ctx.W.prob (aReal msg) y) := by
              rw [hcl, ← haTrue_eq]
              have hact_d : slotIsActive seg.b0 info.ancMid (.direct ⟨(anc' i).1, lt_of_lt_of_le (anc' i).2 seg.st0.len_le⟩) :=
                hcl ▸ hact_mid
              change (if slotIsActive seg.b0 info.ancMid (.direct ⟨(anc' i).1, lt_of_lt_of_le (anc' i).2 seg.st0.len_le⟩) then
                  if h : (anc' i).1 < seg.st0.recs.length then
                    Real.log (ctx.W.prob (info.aTrue ⟨(anc' i).1, h⟩) y)
                  else 0
                else 0) = _
              simp only [hact_d, hlt, ↓reduceIte, ↓reduceDIte]
            refine ⟨by dsimp only [w1]; rw [hw_eq]; exact mul_pos hps.1 hwy, ?_⟩
            dsimp only [segRealScore']; simp only [hact_mid, hji, ↓reduceIte]
            rw [hps.2, hlr, hm_eq, hstep_B]; ring
          · have hm_eq : mult1 = mult0 := funext (fun m => segFactor_nextYPref_of_not_joint ctx.W ctx.enc m
              info.isJoint seg.hj0_le hj_lt_n yPref (a, some y) hji)
            have hw_eq := realWeights_nextYPref_of_not_joint ctx info.isJoint hj_lt_n yPref (a, some y) hji msg
            have hrs_eq : segRealScore' (seg.b0.slotOf (anc' i)) = seg.segRealScore (seg.b0.slotOf (anc' i)) := by
              dsimp only [segRealScore']; simp only [hact_mid, hji, Bool.false_eq_true, ↓reduceIte, add_zero]
            exact ⟨by dsimp only [w1]; rw [hw_eq]; exact hps.1, by rw [hrs_eq, hm_eq]; exact hps.2⟩

open Classical in
lemma stepSegPost_hdir_mean {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y) :
    let info := evalStep ctx hs_lt strat seg
    let upd := info.updFn (info.assignOf e.1)
    let st' := upd.next
    let anc' : Fin st'.recs.length → Fin seg.st0.recs.length := fun i => info.ancMid (upd.parent i)
    let dirAlive' := activeDirectAncs seg.b0 anc'
    let modCount' : Fin seg.st0.recs.length → ℕ := fun u => seg.modCount u + if u ∈ info.modSet then 1 else 0
    dirAlive' ⊆ info.dirAncNow ∧
    info.dirAncNow ⊆ seg.dirAlive ∧
    (∀ u ∈ dirAlive', ∀ v ∈ dirAlive', modCount' u ≤ modCount' v + 1) ∧
    (∀ _hne : dirAlive'.Nonempty,
      (∑ u ∈ dirAlive', (modCount' u : ℝ)) / (dirAlive'.card : ℝ) ≤
        ctx.p.t * (((s + 1) - seg.s0 : ℕ) : ℝ) + Real.log ((seg.dirStartCard : ℝ) / (dirAlive'.card : ℝ))) := by
  intro info upd st' anc' dirAlive' modCount'
  have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
  have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
  have hstep_sub : (((s + 1) - seg.s0 : ℕ) : ℝ) = ((s - seg.s0 : ℕ) : ℝ) + 1 := by
    have : (s + 1) - seg.s0 = (s - seg.s0) + 1 := by have := seg.hs0; omega
    rw [this, Nat.cast_add, Nat.cast_one]
  have hdirAncNow_sub : info.dirAncNow ⊆ seg.dirAlive := by
    intro u hu
    rw [seg.hdirAlive_eq]
    have hmf := Finset.mem_filter.mp hu
    obtain ⟨i, hi_at, rfl⟩ := Finset.mem_image.mp hmf.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨info.reorg.parent i, ?_, rfl⟩, hmf.2⟩
    have hp_act := reorg_parent_mem_activeIndices info.reorg ((activeIndices_split ctx.p.C _ i).mpr (Or.inr hi_at))
    have hu_at : (seg.st0.recs[info.ancMid i]).isCloud = false := by
      have hmf2 := hmf.2
      cases hg : seg.st0.recs[seg.anc ((maxStrategyUncons hs_lt strat).fst.parent i)] with
      | atom _ => exact congrArg TrackA.Record.isCloud hg
      | cloud _ _ => simp [hg] at hmf2
    have hp_at : (st.recs[info.reorg.parent i]).isCloud = false := by
      cases hc : (st.recs[info.reorg.parent i]).isCloud
      · rfl
      · have h1 : (seg.st0.recs[info.ancMid i]).isCloud = true := seg.hanc_cloud _ hc
        rw [h1] at hu_at; cases hu_at
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_at, (Finset.mem_filter.mp hp_act).2⟩
  have hdirAlive'_sub : dirAlive' ⊆ info.dirAncNow := by
    intro u hu
    have hmf := Finset.mem_filter.mp hu
    obtain ⟨i, hi_at, rfl⟩ := Finset.mem_image.mp hmf.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨upd.parent i, ?_, rfl⟩, hmf.2⟩
    have hp_act := update_parent_mem_activeIndices hpos_sm hh_nn upd ((activeIndices_split ctx.p.C _ i).mpr (Or.inr hi_at))
    have hp_at : (info.reorg.next.recs[upd.parent i]).isCloud = false := by
      rw [← update_isCloud_iff upd i]; exact isAtom_of_mem_activeAtomIndices hi_at
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_at, (Finset.mem_filter.mp hp_act).2⟩
  have hmodSet_def : info.modSet =
      if seg.b0.binned.isAveragedSeg then ∅
      else pickSmallest seg.modCount
        (Fintype.card X * Nat.floor (ctx.p.t * (info.dirAncNow.card : ℝ) / (Fintype.card X : ℝ)))
        info.dirAncNow := rfl
  have hmodSet_sub : info.modSet ⊆ info.dirAncNow := by
    rw [hmodSet_def]
    split_ifs
    · exact Finset.empty_subset _
    · exact pickSmallest_subset _ _ _
  have hbal_now : ∀ u ∈ info.dirAncNow, ∀ v ∈ info.dirAncNow, modCount' u ≤ modCount' v + 1 := by
    have hbal0 : ∀ u ∈ info.dirAncNow, ∀ v ∈ info.dirAncNow, seg.modCount u ≤ seg.modCount v + 1 :=
      fun u hu v hv => seg.hdir_bal u (hdirAncNow_sub hu) v (hdirAncNow_sub hv)
    by_cases havg : seg.b0.binned.isAveragedSeg
    · have hem : info.modSet = ∅ := by rw [hmodSet_def]; simp only [havg, ↓reduceIte]
      intro u hu v hv
      simp only [modCount', hem, Finset.notMem_empty, ↓reduceIte, add_zero]
      exact hbal0 u hu v hv
    · have hm_eq : info.modSet = pickSmallest seg.modCount
          (Fintype.card X * Nat.floor (ctx.p.t * (info.dirAncNow.card : ℝ) / (Fintype.card X : ℝ)))
          info.dirAncNow := by
        rw [hmodSet_def]; simp only [havg, ↓reduceIte]
      intro u hu v hv
      have h := balanced_after_pickSmallest seg.modCount
        (Fintype.card X * Nat.floor (ctx.p.t * (info.dirAncNow.card : ℝ) / (Fintype.card X : ℝ)))
        info.dirAncNow hbal0 u hu v hv
      dsimp only [modCount'] at h ⊢
      rw [hm_eq]; split_ifs at h ⊢ <;> omega
  refine ⟨hdirAlive'_sub, hdirAncNow_sub, fun u hu v hv => hbal_now u (hdirAlive'_sub hu) v (hdirAlive'_sub hv), ?_⟩
  intro hne'
  have hne_now : info.dirAncNow.Nonempty := hne'.mono hdirAlive'_sub
  have hne_old : seg.dirAlive.Nonempty := hne_now.mono hdirAncNow_sub
  have h1 := balanced_subset_mean_le seg.modCount hdirAncNow_sub hne_now seg.hdir_bal
  have h2 : (∑ u ∈ info.dirAncNow, (modCount' u : ℝ)) / (info.dirAncNow.card : ℝ) ≤
      (∑ u ∈ info.dirAncNow, (seg.modCount u : ℝ)) / (info.dirAncNow.card : ℝ) + ctx.p.t := by
    have hcard_pos : (0 : ℝ) < (info.dirAncNow.card : ℝ) := Nat.cast_pos.mpr hne_now.card_pos
    have hsum_eq : ∑ u ∈ info.dirAncNow, (modCount' u : ℝ) =
        (∑ u ∈ info.dirAncNow, (seg.modCount u : ℝ)) + (info.modSet.card : ℝ) := by
      simp_rw [modCount', Nat.cast_add, Finset.sum_add_distrib]
      congr 1
      have hfilt : info.dirAncNow.filter (fun u => u ∈ info.modSet) = info.modSet := by
        ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hm => hmodSet_sub hm
      have : ∑ u ∈ info.dirAncNow, ((if u ∈ info.modSet then (1 : ℕ) else 0 : ℕ) : ℝ) =
          ∑ u ∈ info.dirAncNow, if u ∈ info.modSet then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro u _; split_ifs <;> simp
      rw [this, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hfilt, nsmul_eq_mul, mul_one]
    have hmod_le : (info.modSet.card : ℝ) ≤ ctx.p.t * (info.dirAncNow.card : ℝ) := by
      by_cases havg : seg.b0.binned.isAveragedSeg
      · have hem : info.modSet = ∅ := by rw [hmodSet_def]; simp only [havg, ↓reduceIte]
        rw [hem, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg ctx.p.ht_pos.le hcard_pos.le
      · have hm_eq : info.modSet = pickSmallest seg.modCount
            (Fintype.card X * Nat.floor (ctx.p.t * (info.dirAncNow.card : ℝ) / (Fintype.card X : ℝ)))
            info.dirAncNow := by
          rw [hmodSet_def]; simp only [havg, ↓reduceIte]
        rw [hm_eq]
        have hcle : (pickSmallest seg.modCount
            (Fintype.card X * Nat.floor (ctx.p.t * (info.dirAncNow.card : ℝ) / (Fintype.card X : ℝ)))
            info.dirAncNow).card ≤
            Fintype.card X * Nat.floor (ctx.p.t * (info.dirAncNow.card : ℝ) / (Fintype.card X : ℝ)) := by
          rw [card_pickSmallest]; exact min_le_left _ _
        have hd_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hfl : (Nat.floor (ctx.p.t * (info.dirAncNow.card : ℝ) / (Fintype.card X : ℝ)) : ℝ) ≤
            ctx.p.t * (info.dirAncNow.card : ℝ) / (Fintype.card X : ℝ) :=
          Nat.floor_le (by have := ctx.p.ht_pos; positivity)
        calc ((pickSmallest _ _ _).card : ℝ)
            ≤ (Fintype.card X : ℝ) * (Nat.floor (ctx.p.t * (info.dirAncNow.card : ℝ) / (Fintype.card X : ℝ)) : ℝ) := by
              exact_mod_cast hcle
          _ ≤ (Fintype.card X : ℝ) * (ctx.p.t * (info.dirAncNow.card : ℝ) / (Fintype.card X : ℝ)) :=
              mul_le_mul_of_nonneg_left hfl hd_pos.le
          _ = ctx.p.t * (info.dirAncNow.card : ℝ) := by field_simp [hd_pos.ne']
    rw [hsum_eq, add_div]
    exact add_le_add le_rfl ((div_le_iff₀ hcard_pos).mpr (by linarith))
  have h3 := balanced_subset_mean_le modCount' hdirAlive'_sub hne' hbal_now
  have h0 := seg.hdir_mean hne_old
  have hc1 : (0 : ℝ) < (dirAlive'.card : ℝ) := Nat.cast_pos.mpr hne'.card_pos
  have hc2 : (0 : ℝ) < (info.dirAncNow.card : ℝ) := Nat.cast_pos.mpr hne_now.card_pos
  have hc3 : (0 : ℝ) < (seg.dirAlive.card : ℝ) := Nat.cast_pos.mpr hne_old.card_pos
  have hc4 : (0 : ℝ) < (seg.dirStartCard : ℝ) :=
    lt_of_lt_of_le hc3 (by exact_mod_cast seg.hdirAlive_card_le)
  have hlog_tel : Real.log ((seg.dirStartCard : ℝ) / (seg.dirAlive.card : ℝ)) +
      Real.log ((seg.dirAlive.card : ℝ) / (info.dirAncNow.card : ℝ)) +
      Real.log ((info.dirAncNow.card : ℝ) / (dirAlive'.card : ℝ)) =
      Real.log ((seg.dirStartCard : ℝ) / (dirAlive'.card : ℝ)) := by
    rw [← Real.log_mul (div_pos hc4 hc3).ne' (div_pos hc3 hc2).ne',
      ← Real.log_mul (mul_pos (div_pos hc4 hc3) (div_pos hc3 hc2)).ne' (div_pos hc2 hc1).ne']
    congr 1
    rw [div_mul_div_cancel₀ hc3.ne', div_mul_div_cancel₀ hc2.ne']
  rw [hstep_sub]; linarith

open Classical in
lemma stepSegPost_hdrift_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) :
    let info := evalStep ctx hs_lt strat seg
    let segDrift' : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ := fun slot =>
      seg.segDrift slot + (1 / (ctx.n : ℝ)) * info.stepMu slot
    let segOneSubPGo' : ℝ := seg.segOneSubPGo + (1 / (ctx.n : ℝ)) * (1 - info.pGo)
    let modCount' : Fin seg.st0.recs.length → ℕ := fun u =>
      seg.modCount u + if u ∈ info.modSet then 1 else 0
    ∀ slot,
      segDrift' slot ≤
        50 * ctx.p.C ^ 2 * ctx.p.t * ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) +
        (1 + Real.log (Fintype.card Y : ℝ)) * segOneSubPGo' +
        (match slot with
         | .direct idx => if h : idx.1 < seg.st0.recs.length then
             ctx.W.L * ((modCount' ⟨idx.1, h⟩ : ℝ) / (ctx.n : ℝ)) else 0
         | _ => 0) := by
  intro info segDrift' segOneSubPGo' modCount' slot
  have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
  have hstep_sub : (((s + 1) - seg.s0 : ℕ) : ℝ) = ((s - seg.s0 : ℕ) : ℝ) + 1 := by
    have : (s + 1) - seg.s0 = (s - seg.s0) + 1 := by have := seg.hs0; omega
    rw [this, Nat.cast_add, Nat.cast_one]
  have h0 := seg.hdrift_le slot
  have hstep := evalStep_stepMu_le ctx hs_lt strat seg slot
  dsimp only at hstep
  have hdiv_step : ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) =
      (((s - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) + 1 / (ctx.n : ℝ) := by rw [hstep_sub, add_div]
  dsimp only [segDrift', segOneSubPGo']
  rw [hdiv_step]
  cases slot with
  | direct idx =>
    dsimp only at h0 hstep ⊢
    by_cases hlt : idx.1 < seg.st0.recs.length
    · simp only [hlt, ↓reduceDIte] at h0 hstep ⊢
      have hstep' : info.stepMu (.direct idx) ≤
          50 * ctx.p.C ^ 2 * ctx.p.t +
          (1 + Real.log (Fintype.card Y : ℝ)) * (1 - info.pGo) +
          if (⟨idx.1, hlt⟩ : Fin seg.st0.recs.length) ∈ info.modSet then ctx.W.L else 0 := hstep
      have hmul := mul_le_mul_of_nonneg_left hstep' hh_nn
      have hmc : ((modCount' ⟨idx.1, hlt⟩ : ℝ) / (ctx.n : ℝ)) =
          ((seg.modCount ⟨idx.1, hlt⟩ : ℝ) / (ctx.n : ℝ)) +
          (if (⟨idx.1, hlt⟩ : Fin seg.st0.recs.length) ∈ info.modSet then (1 : ℝ) / (ctx.n : ℝ) else 0) := by
        dsimp only [modCount']
        split_ifs <;> simp [add_div]
      rw [hmc]
      by_cases hm : (⟨idx.1, hlt⟩ : Fin seg.st0.recs.length) ∈ info.modSet
      · simp only [hm, ↓reduceIte] at hmul ⊢; linarith
      · simp only [hm, ↓reduceIte] at hmul ⊢; linarith
    · simp only [hlt, ↓reduceDIte] at h0 hstep ⊢
      have hstep' : info.stepMu (.direct idx) ≤
          50 * ctx.p.C ^ 2 * ctx.p.t +
          (1 + Real.log (Fintype.card Y : ℝ)) * (1 - info.pGo) + 0 := hstep
      have hmul := mul_le_mul_of_nonneg_left hstep' hh_nn
      linarith
  | rankCloud bs br =>
    dsimp only at h0 hstep ⊢
    have hstep' : info.stepMu (.rankCloud bs br) ≤
        50 * ctx.p.C ^ 2 * ctx.p.t + (1 + Real.log (Fintype.card Y : ℝ)) * (1 - info.pGo) + 0 := hstep
    have hmul := mul_le_mul_of_nonneg_left hstep' hh_nn
    linarith
  | avgCloud =>
    dsimp only at h0 hstep ⊢
    have hstep' : info.stepMu .avgCloud ≤
        50 * ctx.p.C ^ 2 * ctx.p.t + (1 + Real.log (Fintype.card Y : ℝ)) * (1 - info.pGo) + 0 := hstep
    have hmul := mul_le_mul_of_nonneg_left hstep' hh_nn
    linarith
  | rankAtom =>
    dsimp only at h0 hstep ⊢
    have hstep' : info.stepMu .rankAtom ≤
        50 * ctx.p.C ^ 2 * ctx.p.t + (1 + Real.log (Fintype.card Y : ℝ)) * (1 - info.pGo) + 0 := hstep
    have hmul := mul_le_mul_of_nonneg_left hstep' hh_nn
    linarith

open Classical in
/-- Advance a running segment by one coupled outcome `e` to form `SegPost`. -/
noncomputable def stepSegPost {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} {hs : s ≤ ctx.n} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ ctx.R)
    (hupper : ∀ i : Fin st.recs.length, (st.recs[i]).upperVal ≤ ctx.R)
    (strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st)
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs st j hj yPref) (e : X × Option Y) :
    SegPost ctx hs_lt strat seg e := by
  let info := evalStep ctx hs_lt strat seg
  let upd := info.updFn (info.assignOf e.1)
  let st' := upd.next
  let strat' := info.nextStratFn (info.assignOf e.1)
  let j' := nextJOf info.isJoint j e
  have hj' : j' ≤ s + 1 := (nextJOf_le_succ info.isJoint j e).trans (Nat.add_le_add_right hj 1)
  have hj_le_j' : j ≤ j' := nextJOf_ge info.isJoint j e
  let yPref' := nextYPrefOf info.isJoint yPref e
  let anc' : Fin st'.recs.length → Fin seg.st0.recs.length := fun i => info.ancMid (upd.parent i)
  have hh_nn : (0 : ℝ) ≤ 1 / (ctx.n : ℝ) := by positivity
  have hpos_sm := ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg
  have hrate' : ∀ i : Fin st'.recs.length, (st'.recs[i]).rate ≤ ctx.R := fun i =>
    (update_rate_le hh_nn upd i).trans ((reorg_rate_le info.reorg (upd.parent i)).trans (hrate _))
  have hupper' : ∀ i : Fin st'.recs.length, (st'.recs[i]).upperVal ≤ ctx.R := fun i =>
    (update_upperVal_le hpos_sm hh_nn upd i).trans
      ((reorg_upperVal_le info.reorg (upd.parent i)).trans (hupper _))
  have hanc_score' : ∀ i, (st'.recs[i]).score ≤ (seg.st0.recs[anc' i]).score := fun i =>
    (update_score_le hpos_sm hh_nn upd i).trans
      (by rw [reorg_score_eq]; exact seg.hanc_score (info.reorg.parent (upd.parent i)))
  have hanc_rate' : ∀ i, (st'.recs[i]).rate ≤ (seg.st0.recs[anc' i]).rate := fun i =>
    (update_rate_le hh_nn upd i).trans
      ((reorg_rate_le info.reorg (upd.parent i)).trans (seg.hanc_rate _))
  have hanc_cloud' : ∀ i, (st'.recs[i]).isCloud = true → (seg.st0.recs[anc' i]).isCloud = true := fun i hc =>
    seg.hanc_cloud _ (reorg_isCloud info.reorg (upd.parent i) ((update_isCloud_iff upd i).symm.trans hc))
  have hanc_atom_inj' : ∀ i₁ i₂, (seg.st0.recs[anc' i₁]).isCloud = false → anc' i₁ = anc' i₂ → i₁ = i₂ := by
    intro i₁ i₂ hat0 heq
    have hp_at : (st.recs[info.reorg.parent (upd.parent i₁)]).isCloud = false := by
      cases hc : (st.recs[info.reorg.parent (upd.parent i₁)]).isCloud
      · rfl
      · have h1 : (seg.st0.recs[anc' i₁]).isCloud = true := seg.hanc_cloud _ hc
        rw [h1] at hat0; cases hat0
    have hmid_at : (info.reorg.next.recs[upd.parent i₁]).isCloud = false := by
      cases hc : (info.reorg.next.recs[upd.parent i₁]).isCloud
      · rfl
      · have := reorg_isCloud info.reorg (upd.parent i₁) hc; rw [this] at hp_at; cases hp_at
    have h1 := seg.hanc_atom_inj _ _ hat0 heq
    have h2 := info.reorg.atom_inj _ _ hp_at h1
    exact upd.atom_inj _ _ hmid_at h2
  have hstep_sub : (((s + 1) - seg.s0 : ℕ) : ℝ) = ((s - seg.s0 : ℕ) : ℝ) + 1 := by
    have : (s + 1) - seg.s0 = (s - seg.s0) + 1 := by have := seg.hs0; omega
    rw [this, Nat.cast_add, Nat.cast_one]
  let segVirtScore' : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ := fun slot =>
    if slotIsActive seg.b0 info.ancMid slot then
      seg.segVirtScore slot + (1 / (ctx.n : ℝ)) * info.lVirt slot e.1
    else seg.segVirtScore slot
  let segRealScore' : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ := fun slot =>
    if slotIsActive seg.b0 info.ancMid slot then
      seg.segRealScore slot +
        (match e.2 with | some y => if info.isJoint e then (1 / (ctx.n : ℝ)) * info.lReal slot y else 0 | none => 0)
    else seg.segRealScore slot
  let segZ' : ℝ := seg.segZ + (1 / (ctx.n : ℝ)) * info.stepZ e
  let segDrift' : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ := fun slot =>
    seg.segDrift slot + (1 / (ctx.n : ℝ)) * info.stepMu slot
  let segDisc' : RefSlot ctx.R ctx.p.w ctx.p.K → ℝ := fun slot =>
    seg.segDisc slot + (1 / (ctx.n : ℝ)) * (info.stepX slot e - info.stepMu slot)
  let segOneSubPGo' : ℝ := seg.segOneSubPGo + (1 / (ctx.n : ℝ)) * (1 - info.pGo)
  let modCount' : Fin seg.st0.recs.length → ℕ := fun u =>
    seg.modCount u + if u ∈ info.modSet then 1 else 0
  let dirAlive' := activeDirectAncs seg.b0 anc'
  have hancMid_act : ∀ slot, slotIsActive seg.b0 anc' slot → slotIsActive seg.b0 info.ancMid slot := by
    rintro slot ⟨i, hi, hslot⟩
    exact ⟨upd.parent i, update_parent_mem_activeIndices hpos_sm hh_nn upd hi, hslot⟩
  have hancPrev_act : ∀ slot, slotIsActive seg.b0 info.ancMid slot → slotIsActive seg.b0 seg.anc slot := by
    rintro slot ⟨i, hi, hslot⟩
    exact ⟨info.reorg.parent i, reorg_parent_mem_activeIndices info.reorg hi, hslot⟩
  obtain ⟨hdirAlive'_sub, hdirAncNow_sub, hdir_bal', hdir_mean'⟩ :=
    stepSegPost_hdir_mean ctx hs_lt strat seg e
  have hsegZ'_le : segZ' ≤ ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) * Real.log (Fintype.card Y : ℝ) := by
    have hstepZ_le : info.stepZ e ≤ Real.log (Fintype.card Y : ℝ) := by
      change entropy (info.QOf e.1) - (if info.isJoint e = true then entropy info.Qbar else 0) ≤
        Real.log (Fintype.card Y : ℝ)
      have h1 := entropy_le_log_card (info.QOf e.1)
      have h2 : 0 ≤ if info.isJoint e = true then entropy info.Qbar else 0 := by
        split_ifs <;> [exact entropy_nonneg _; exact le_rfl]
      linarith
    have hdiv : ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) =
        (((s - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) + 1 / (ctx.n : ℝ) := by
      rw [hstep_sub, add_div]
    rw [hdiv, add_mul]
    have hmul := mul_le_mul_of_nonneg_left hstepZ_le hh_nn
    linarith [seg.hsegZ_le]
  have hslot_eq' : ∀ slot, slotIsActive seg.b0 anc' slot →
      segVirtScore' slot + segZ' - segRealScore' slot = segDrift' slot + segDisc' slot := by
    intro slot hact'
    have hact_mid := hancMid_act slot hact'
    have hact_prev := hancPrev_act slot hact_mid
    have h0 := seg.hslot_eq slot hact_prev
    have hsx : info.stepX slot e =
        info.lVirt slot e.1 + info.stepZ e -
          (match e.2 with | some y => if info.isJoint e = true then info.lReal slot y else 0 | none => 0) := by
      change (if slotIsActive seg.b0 info.ancMid slot then
          info.lVirt slot e.1 + entropy (info.QOf e.1) -
            (match e.2 with | some y => if info.isJoint e = true then info.lReal slot y + entropy info.Qbar else 0 | none => 0)
        else 0) =
        info.lVirt slot e.1 + (entropy (info.QOf e.1) - (if info.isJoint e = true then entropy info.Qbar else 0)) -
          (match e.2 with | some y => if info.isJoint e = true then info.lReal slot y else 0 | none => 0)
      simp only [hact_mid, ↓reduceIte]
      rcases e with ⟨a, oy⟩
      cases oy with
      | none =>
        have hnj : info.isJoint (a, none) ≠ true := by
          change (match (none : Option Y) with
            | some y => decide (info.go a = true ∧ y ∈ info.allow) | none => false) ≠ true
          simp
        simp only [hnj, Bool.false_eq_true, ↓reduceIte, sub_zero]
      | some y => split_ifs <;> ring
    have hm_dist : (match e.2 with
        | some y => if info.isJoint e = true then (1 / (ctx.n : ℝ)) * info.lReal slot y else 0
        | none => 0) =
      (1 / (ctx.n : ℝ)) * (match e.2 with
        | some y => if info.isJoint e = true then info.lReal slot y else 0
        | none => 0) := by
      cases e.2 with
      | none => simp
      | some y => split_ifs <;> ring
    dsimp only [segVirtScore', segRealScore', segZ', segDrift', segDisc']
    simp only [hact_mid, ↓reduceIte]
    rw [hsx, hm_dist]; linarith
  exact
    { info := info
      hinfo := rfl
      upd := upd
      hupd := rfl
      st' := st'
      hst' := rfl
      hrate' := hrate'
      hupper' := hupper'
      strat' := strat'
      j' := j'
      hj' := hj'
      hj_le_j' := hj_le_j'
      hj'_eq := rfl
      yPref' := yPref'
      hyPref_prev := fun r => nextYPrefOf_prefix info.isJoint yPref e r
      hyPref0' := fun r => by
        have h1 := nextYPrefOf_prefix info.isJoint yPref e ⟨r.1, lt_of_lt_of_le r.2 seg.hj0_le⟩
        exact h1.trans (seg.hyPref0 r)
      hseg_real_le' := by
        have := seg.hseg_real_le; have := seg.hs0; have := seg.hj0_le
        have := nextJOf_le_succ info.isJoint j e; omega
      anc' := anc'
      hanc_score' := hanc_score'
      hanc_rate' := hanc_rate'
      hanc_cloud' := hanc_cloud'
      hanc_atom_inj' := hanc_atom_inj'
      segVirtScore' := segVirtScore'
      segRealScore' := segRealScore'
      segDisc' := segDisc'
      hsegDisc'_eq := fun _ => rfl
      segDrift' := segDrift'
      segZ' := segZ'
      hsegZ'_eq := rfl
      hsegZ'_le := hsegZ'_le
      segOneSubPGo' := segOneSubPGo'
      hsegOneSubPGo'_eq := rfl
      hsegOneSubPGo'_nn := add_nonneg seg.hsegOneSubPGo_nn (mul_nonneg hh_nn (sub_nonneg.mpr (goProb_le_one _ _)))
      hslot_eq' := hslot_eq'
      hanc_virt' := stepSegPost_hanc_virt ctx hs_lt strat seg e
      hslot_surv' := stepSegPost_hslot_surv ctx hs_lt strat seg e
      dirAlive' := dirAlive'
      hdirAlive'_eq := rfl
      hdirAlive'_sub := hdirAlive'_sub
      hdirAncNow_sub := hdirAncNow_sub
      hdirAlive'_card_le := (Finset.card_le_card (hdirAlive'_sub.trans hdirAncNow_sub)).trans seg.hdirAlive_card_le
      modCount' := modCount'
      hmodCount'_eq := fun _ => rfl
      hdir_bal' := hdir_bal'
      hdir_mean' := hdir_mean'
      hdrift_le' := stepSegPost_hdrift_le ctx hs_lt strat seg
      segErr := ∑ slot : RefSlot ctx.R ctx.p.w ctx.p.K, |segDisc' slot|
      hsegErr_eq := rfl }

/-- Helper: `SegEndSurvival` holds automatically for every `SegPost`. -/
lemma segPost_survival {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {hs_lt : s < ctx.n}
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {seg : SegData ctx s hs st j hj yPref} {e : X × Option Y}
    (post : SegPost ctx hs_lt strat seg e) :
    SegEndSurvival ctx.p seg.st0 post.st'
      (realWeights ctx seg.j0 (seg.hj0_le.trans (hj.trans hs)) seg.yPref0)
      (realWeights ctx post.j' (post.hj'.trans hs_lt) post.yPref')
      (fun m => segFactor ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt) post.yPref')
      seg.b0 post.anc' := by
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  have hlen_le_H : ((((s + 1) - seg.s0 : ℕ) : ℝ) / (ctx.n : ℝ)) ≤ ctx.p.H := by
    have h1 : (s + 1) - seg.s0 ≤ Hsteps ctx.p ctx.n := by have := seg.hs0; have := seg.hsegStep_lt; omega
    have h2 : (((s + 1) - seg.s0 : ℕ) : ℝ) ≤ (ctx.n : ℝ) * ctx.p.H :=
      (Nat.cast_le.mpr h1).trans ctx.hLN.Hsteps_le
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  intro i hi
  have hps := post.hslot_surv' i hi
  cases hgu : seg.st0.recs[post.anc' i] with
  | cloud _ _ =>
    cases hru : seg.b0.binned.ref (post.anc' i) with
    | atom _ => simp [hgu, hru] at hps
    | cloud cref =>
      cases cref with
      | rank k hk1 hkM =>
        simp only [hgu, hru] at hps ⊢
        refine ⟨hps.1, ?_⟩
        have hJ := ctx.p.J_nonneg
        rw [← hps.2.1]; nlinarith [hps.2.2, hlen_le_H]
      | avg => simp only [hgu, hru] at hps ⊢; exact hps.1
  | atom _ =>
    cases hru : seg.b0.binned.ref (post.anc' i) with
    | cloud _ => simp [hgu, hru] at hps
    | atom aref =>
      cases aref with
      | rank k hk1 hkM =>
        simp only [hgu, hru] at hps ⊢
        refine ⟨hps.1, ?_⟩
        have hJ := ctx.p.J_nonneg
        rw [← hps.2.1]; nlinarith [hps.2.2, hlen_le_H]
      | direct msg => simp only [hgu, hru] at hps ⊢; exact hps.1

/-- End-of-segment DH §2 re-matching attached to a `SegPost`. -/
noncomputable def SegPost.endRematch {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {hs_lt : s < ctx.n}
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {seg : SegData ctx s hs st j hj yPref} {e : X × Option Y}
    (post : SegPost ctx hs_lt strat seg e) :
    MatchState ctx.p ctx.n ctx.M ctx.T post.st'
      (realWeights ctx post.j' (post.hj'.trans hs_lt) post.yPref') :=
  endSegmentRematch ctx.hLN (post.j' - seg.j0)
    (by have := post.hj'; omega)
    (fun m => segFactor_nonneg ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt) post.yPref')
    (fun m => segFactor_le_one ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt) post.yPref')
    (fun m => prefixProb_eq_mul_segFactor ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt)
      seg.yPref0 post.yPref' post.hyPref0')
    (fun m hm => segFactor_pos_ge_minPos_pow ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j')
      (post.hj'.trans hs_lt) post.yPref' hm)
    post.hanc_score' post.hanc_cloud' post.hanc_atom_inj' (segPost_survival post)

theorem SegPost.endRematch_spec {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {hs_lt : s < ctx.n}
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {seg : SegData ctx s hs st j hj yPref} {e : X × Option Y}
    (post : SegPost ctx hs_lt strat seg e) :
    EndRematchSpec ctx.hLN (post.j' - seg.j0) (by have := post.hj'; omega)
      (fun m => segFactor_nonneg ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt) post.yPref')
      (fun m => segFactor_le_one ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt) post.yPref')
      (fun m => prefixProb_eq_mul_segFactor ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j') (post.hj'.trans hs_lt)
        seg.yPref0 post.yPref' post.hyPref0')
      (fun m hm => segFactor_pos_ge_minPos_pow ctx.W ctx.enc m (seg.hj0_le.trans post.hj_le_j')
        (post.hj'.trans hs_lt) post.yPref' hm)
      post.hanc_score' (segPost_survival post) post.endRematch :=
  endSegmentRematch_spec ctx.hLN (post.j' - seg.j0) (by have := post.hj'; omega) _ _ _ _ _ _ _ _

/-- DE §5 segment-end trigger predicate. -/
def segShouldEnd {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {ctx : CoupledCtx X Y} {s : ℕ} {hs : s ≤ ctx.n} {hs_lt : s < ctx.n}
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    {seg : SegData ctx s hs st j hj yPref} {e : X × Option Y}
    (post : SegPost ctx hs_lt strat seg e) : Prop :=
  s + 1 = ctx.n ∨
  (s + 1) - seg.s0 = Hsteps ctx.p ctx.n ∨
  (seg.b0.binned.isAveragedSeg ∧
    (activeCloudIndices ctx.p.C post.st' = ∅ ∨
      ∃ hne0 : (activeCloudIndices ctx.p.C seg.st0).Nonempty,
      ∃ hne' : (activeCloudIndices ctx.p.C post.st').Nonempty,
        peakCloudScore ctx.p.C post.st' hne' < peakCloudScore ctx.p.C seg.st0 hne0 - ctx.p.t / 4))

/-- Construct a fresh `SegData` at segment boundary `(s0, j0, yPref0, st0, m0_raw)`. -/
noncomputable def startFreshSegData {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s0 : ℕ) (hs0 : s0 ≤ ctx.n)
    (st0 : TrackA.GameState ctx.p.K)
    (hrate0 : ∀ i : Fin st0.recs.length, (st0.recs[i]).rate ≤ ctx.R)
    (j0 : ℕ) (hj0 : j0 ≤ s0) (yPref0 : Fin j0 → Y)
    (m0_raw : MatchState ctx.p ctx.n ctx.M ctx.T st0 (realWeights ctx j0 (hj0.trans hs0) yPref0))
    (hD0 : m0_raw.maxCost ≤ 10 * ctx.p.C)
    (cumZ0 : ℝ) (fullCount dropCount emptyCount : ℕ)
    (hfull_steps : fullCount * Hsteps ctx.p ctx.n ≤ s0)
    (hdrop_peak : ∀ hne : (activeCloudIndices ctx.p.C st0).Nonempty,
      (dropCount : ℝ) * (ctx.p.t / 4) ≤ -peakCloudScore ctx.p.C st0 hne)
    (hdrop_le : (dropCount : ℝ) * (ctx.p.t / 4) ≤ 5 * ctx.p.C)
    (hempty_le : emptyCount ≤ 1)
    (hempty_clouds : emptyCount = 1 → activeCloudIndices ctx.p.C st0 = ∅) :
    SegData ctx s0 hs0 st0 j0 hj0 yPref0 := by
  classical
  let b0 := initSegBinned ctx (hj0.trans hs0) yPref0 hrate0 m0_raw hD0
  have hb0_sp := initSegBinned_spec ctx (hj0.trans hs0) yPref0 hrate0 m0_raw hD0
  have hsegIdx : fullCount + dropCount + emptyCount < Nseg ctx.p := by
    have hH_half := ctx.hLN.Hsteps_ge_half
    have hH_pos : (0 : ℝ) < (Hsteps ctx.p ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.Hsteps_pos
    have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
    have hfull_le : (fullCount : ℝ) ≤ 2 / ctx.p.t ^ 60 := by
      have h1 : (fullCount : ℝ) * (Hsteps ctx.p ctx.n : ℝ) ≤ (ctx.n : ℝ) := by
        have : fullCount * Hsteps ctx.p ctx.n ≤ ctx.n := hfull_steps.trans hs0
        exact_mod_cast this
      have h2 : (fullCount : ℝ) * ((ctx.n : ℝ) * ctx.p.H / 2) ≤ (ctx.n : ℝ) :=
        (mul_le_mul_of_nonneg_left hH_half (Nat.cast_nonneg _)).trans h1
      have ht60 : 0 < ctx.p.t ^ 60 := pow_pos ctx.p.ht_pos 60
      unfold TrackBParams.H at h2
      rw [le_div_iff₀ ht60]
      nlinarith
    have hdrop_le' : (dropCount : ℝ) ≤ 20 * ctx.p.C / ctx.p.t := by
      rw [le_div_iff₀ ctx.p.ht_pos]; linarith
    have hempty_le' : (emptyCount : ℝ) ≤ 1 := by exact_mod_cast hempty_le
    have hlt := two_div_H_add_early_lt_Nseg ctx.p
    have hcast : ((fullCount + dropCount + emptyCount : ℕ) : ℝ) < (Nseg ctx.p : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  let dirAlive0 := activeDirectAncs b0 id
  have hdir_card : dirAlive0.card ≤ ctx.p.K :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact st0.len_le)
  exact
    { segIdx := fullCount + dropCount + emptyCount
      hsegIdx := hsegIdx
      s0 := s0
      hs0 := le_rfl
      hsegStep_lt := by simpa using ctx.hLN.Hsteps_pos
      j0 := j0
      hj0_le := le_rfl
      hj0_s0 := hj0
      yPref0 := yPref0
      hyPref0 := fun _ => rfl
      hseg_real_le := by simp
      st0 := st0
      hrate0 := hrate0
      m0_raw := m0_raw
      hD0 := hD0
      b0 := b0
      hb0_cost := hb0_sp.1
      hpeak0_small := hb0_sp.2
      anc := id
      hanc_score := fun _ => le_rfl
      hanc_rate := fun _ => le_rfl
      hanc_cloud := fun _ h => h
      hanc_atom_inj := fun _ _ _ h => h
      cumZ0 := cumZ0
      segVirtScore := fun _ => 0
      segRealScore := fun _ => 0
      segDisc := fun _ => 0
      segDrift := fun _ => 0
      segZ := 0
      hsegZ_le := by simp
      segOneSubPGo := 0
      hsegOneSubPGo_nn := le_rfl
      hslot_eq := fun _ _ => by ring
      hanc_virt := fun i _ => by
        dsimp only [id]
        cases hgi : st0.recs[i] <;> cases hri : b0.binned.ref i <;>
          try trivial
        · rename_i cref; cases cref <;> simp
        · rename_i aref; cases aref <;> simp
      hslot_surv := fun i hi => by
        dsimp only [id]
        have hvu := b0.binned.valid i hi
        have hcl := binned_slot_classify b0 hi
        simp only [segFactor_self, Nat.sub_self, Nat.cast_zero, zero_div, mul_zero]
        cases hgi : st0.recs[i] with
        | cloud x s =>
          cases hri : b0.binned.ref i with
          | atom _ => simp [hgi, hri] at hvu
          | cloud cref =>
            cases cref with
            | rank k hk1 hkM =>
              have hS : (topSet (realWeights ctx j0 (hj0.trans hs0) yPref0) k).Nonempty :=
                Finset.card_pos.mp (by rw [card_topSet _ hkM]; omega)
              refine ⟨by simp [hS.card_pos], (B_q_const_one _ hS).symm, le_rfl⟩
            | avg =>
              simp only [hgi, hri] at hvu
              exact ⟨hvu.2.2, (B_avg_const_one _).symm, le_rfl⟩
        | atom x =>
          cases hri : b0.binned.ref i with
          | cloud _ => simp [hgi, hri] at hvu
          | atom aref =>
            cases aref with
            | rank k hk1 hkM =>
              have hS : (topSet (realWeights ctx j0 (hj0.trans hs0) yPref0) k).Nonempty :=
                Finset.card_pos.mp (by rw [card_topSet _ hkM]; omega)
              refine ⟨by simp [hS.card_pos], (B_q_const_one _ hS).symm, le_rfl⟩
            | direct msg =>
              simp only [hgi, hri] at hvu
              exact ⟨hvu, (B_dir_const_one msg).symm⟩
      dirStartCard := dirAlive0.card
      hdirStartCard_le := hdir_card
      dirAlive := dirAlive0
      hdirAlive_eq := rfl
      hdirAlive_card_le := le_rfl
      modCount := fun _ => 0
      hdir_bal := fun _ _ _ _ => by omega
      hdir_mean := fun hne => by
        have hpos : (0 : ℝ) < (dirAlive0.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
        simp [div_self hpos.ne']
      hdrift_le := fun slot => by
        cases slot with
        | direct idx => dsimp only; split_ifs <;> simp
        | _ => simp
      fullCount := fullCount
      dropCount := dropCount
      emptyCount := emptyCount
      hsegIdx_eq := rfl
      hfull_steps := hfull_steps
      hdrop_peak := hdrop_peak
      hdrop_le := hdrop_le
      hempty_le := hempty_le
      hempty_clouds := hempty_clouds
      havg_peak_ok := fun havg => by
        obtain ⟨u, hu, _⟩ := havg
        exact ⟨⟨u, hu⟩, ⟨u, hu⟩, by linarith [ctx.p.ht_pos]⟩ }

/-- Initial simulator state at `s = 0`. -/
noncomputable def initSimState {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) : SimState ctx 0 (Nat.zero_le ctx.n) := by
  let st0 := TrackA.initState ctx.p.K ctx.p.K_pos ctx.R ctx.p.hR
  have hrate0 : ∀ i : Fin st0.recs.length, (st0.recs[i]).rate ≤ ctx.R := fun i => by
    have h0 : i = ⟨0, by simp [st0, TrackA.initState]⟩ := Fin.ext (by
      have := i.2; simp [st0, TrackA.initState] at this; omega)
    subst h0; exact le_rfl
  have hupper0 : ∀ i : Fin st0.recs.length, (st0.recs[i]).upperVal ≤ ctx.R := fun i => by
    have h0 : i = ⟨0, by simp [st0, TrackA.initState]⟩ := Fin.ext (by
      have := i.2; simp [st0, TrackA.initState] at this; omega)
    subst h0; simp [st0, TrackA.initState, TrackA.Record.upperVal]
  have hw0 : realWeights ctx 0 (Nat.zero_le ctx.n) Fin.elim0 = fun _ => 1 := by
    funext m; simp [realWeights, prefixProb]
  let m0_raw : MatchState ctx.p ctx.n ctx.M ctx.T st0 (realWeights ctx 0 (Nat.zero_le ctx.n) Fin.elim0) :=
    hw0 ▸ initMatchState ctx.p ctx.hLN.hM1 ctx.hLN.hT1 ctx.hLN.hT_le
  have hD0 : m0_raw.maxCost ≤ 10 * ctx.p.C := by
    have h1 : m0_raw.maxCost = (initMatchState ctx.p ctx.hLN.hM1 ctx.hLN.hT1 ctx.hLN.hT_le (n := ctx.n)).maxCost := by
      have hgen : ∀ (w' : Fin ctx.M → ℝ) (h : w' = fun _ => 1),
          (h ▸ initMatchState ctx.p ctx.hLN.hM1 ctx.hLN.hT1 ctx.hLN.hT_le (n := ctx.n) :
            MatchState ctx.p ctx.n ctx.M ctx.T st0 w').maxCost =
          (initMatchState ctx.p ctx.hLN.hM1 ctx.hLN.hT1 ctx.hLN.hT_le (n := ctx.n)).maxCost := by
        intro w' h; subst h; rfl
      exact hgen _ hw0
    rw [h1]
    have h2 := initMatchState_cost_le ctx.p ctx.hLN.hM1 ctx.hLN.hT1 ctx.hLN.hT_le (n := ctx.n)
    have h3 := ctx.hLN.hRn_close
    have ht1 := ctx.p.t_le_one
    have hC103 := ctx.p.C_ge_103
    linarith
  let seg0 := startFreshSegData ctx 0 (Nat.zero_le ctx.n) st0 hrate0 0 le_rfl Fin.elim0
    m0_raw hD0 0 0 0 0 (by simp)
    (fun hne => by
      have h0 : peakCloudScore ctx.p.C st0 hne = 0 := by
        unfold peakCloudScore
        apply le_antisymm
        · apply Finset.sup'_le; intro i _
          have hi0 : i = ⟨0, by simp [st0, TrackA.initState]⟩ := Fin.ext (by
            have := i.2; simp [st0, TrackA.initState] at this; omega)
          subst hi0; simp [st0, TrackA.initState, TrackA.Record.score]
        · obtain ⟨i, hi⟩ := hne
          have hi0 : i = ⟨0, by simp [st0, TrackA.initState]⟩ := Fin.ext (by
            have := i.2; simp [st0, TrackA.initState] at this; omega)
          subst hi0
          exact Finset.le_sup' (fun j : Fin st0.recs.length => (st0.recs[j]).score) hi
      simp [h0])
    (by simp [ctx.p.C_pos.le]) (by omega) (by omega)
  exact
    { st := st0
      hrate := hrate0
      hupper := hupper0
      strat := ctx.strat0
      j := 0
      hj := le_rfl
      yPref := Fin.elim0
      phase := .running ctx.hLN.hn seg0
      cumVirtEnt := 0
      hcumVirtEnt_le := by simp
      cumRealEnt := 0
      cumZ := 0
      uncountedVirtEnt := 0
      huncounted_le := by simp
      huncounted_zero_run := fun _ _ _ => rfl
      huncounted_zero_norm := fun _ _ h => nomatch h
      hvirt_split := by ring
      hcumZ_seg := fun _ _ h => by cases h; simp [seg0, startFreshSegData]
      cumPause := 0
      hcumPause_run := fun _ _ _ => rfl
      hcumPause_norm := fun _ _ h => nomatch h
      cumOneSubPGo := 0
      completedSegs := 0
      hcompletedSegs := Nat.zero_le _
      hcompletedSegs_run := fun _ _ h => by cases h; rfl
      completedSteps := 0
      hcompletedSteps := le_rfl
      hcompletedSteps_run := fun _ _ h => by cases h; rfl
      completedOneSubPGo := 0
      hcompletedOneSubPGo_le := le_rfl
      hcompletedOneSubPGo_run := fun _ _ h => by cases h; simp [seg0, startFreshSegData]
      cumSegErr := 0 }

/-- Fresh `SegData` started at `s + 1` after a non-final, non-early segment end. -/
noncomputable def mkNewSeg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs_lt.le st j hj yPref)
    {e : X × Option Y} (post : SegPost ctx hs_lt strat seg e)
    (cumZ' : ℝ)
    (hend : segShouldEnd post) (hlast : s + 1 ≠ ctx.n)
    (hbig : ¬ 10 * ctx.p.C ≤ post.endRematch.maxCost) :
    SegData ctx (s + 1) hs_lt post.st' post.j' post.hj' post.yPref' := by
  classical
  have hD0' : post.endRematch.maxCost ≤ 10 * ctx.p.C := le_of_not_ge hbig
  have hdrop_peak_mono : ∀ hne : (activeCloudIndices ctx.p.C post.st').Nonempty,
      (seg.dropCount : ℝ) * (ctx.p.t / 4) ≤ -peakCloudScore ctx.p.C post.st' hne := by
    intro hne
    obtain ⟨hne0, hle⟩ := peakCloudScore_le_of_anc post.anc' post.hanc_score' post.hanc_cloud' hne
    linarith [seg.hdrop_peak hne0]
  have hempty_mono : seg.emptyCount = 1 → activeCloudIndices ctx.p.C post.st' = ∅ := by
    intro h1
    have hem0 := seg.hempty_clouds h1
    ext i; simp only [Finset.notMem_empty, iff_false]
    intro hi
    obtain ⟨hne0, _⟩ := peakCloudScore_le_of_anc post.anc' post.hanc_score' post.hanc_cloud' ⟨i, hi⟩
    rw [hem0] at hne0; exact Finset.not_nonempty_empty hne0
  exact
    if hfull : (s + 1) - seg.s0 = Hsteps ctx.p ctx.n then
      startFreshSegData ctx (s + 1) hs_lt post.st' post.hrate' post.j' post.hj' post.yPref'
        post.endRematch hD0' cumZ' (seg.fullCount + 1) seg.dropCount seg.emptyCount
        (by have := seg.hfull_steps; have := seg.hs0; rw [Nat.add_mul, one_mul]; omega)
        hdrop_peak_mono seg.hdrop_le seg.hempty_le hempty_mono
    else if hemp : seg.b0.binned.isAveragedSeg ∧ activeCloudIndices ctx.p.C post.st' = ∅ then
      startFreshSegData ctx (s + 1) hs_lt post.st' post.hrate' post.j' post.hj' post.yPref'
        post.endRematch hD0' cumZ' seg.fullCount seg.dropCount (seg.emptyCount + 1)
        (seg.hfull_steps.trans (seg.hs0.trans (Nat.le_succ s)))
        hdrop_peak_mono seg.hdrop_le
        (by
          have hne0 := (seg.havg_peak_ok hemp.1).1
          have hne1 : seg.emptyCount ≠ 1 := fun h1 => by
            rw [seg.hempty_clouds h1] at hne0; exact Finset.not_nonempty_empty hne0
          have := seg.hempty_le; omega)
        (fun _ => hemp.2)
    else
      have hdrop_trig : ∃ hne0 : (activeCloudIndices ctx.p.C seg.st0).Nonempty,
          ∃ hne' : (activeCloudIndices ctx.p.C post.st').Nonempty,
            peakCloudScore ctx.p.C post.st' hne' < peakCloudScore ctx.p.C seg.st0 hne0 - ctx.p.t / 4 := by
        rcases hend with h | h | ⟨havg, h1 | h2⟩
        · exact absurd h hlast
        · exact absurd h hfull
        · exact absurd ⟨havg, h1⟩ hemp
        · exact h2
      startFreshSegData ctx (s + 1) hs_lt post.st' post.hrate' post.j' post.hj' post.yPref'
        post.endRematch hD0' cumZ' seg.fullCount (seg.dropCount + 1) seg.emptyCount
        (seg.hfull_steps.trans (seg.hs0.trans (Nat.le_succ s)))
        (fun hne => by
          obtain ⟨hne0, hne', hlt⟩ := hdrop_trig
          have heq : peakCloudScore ctx.p.C post.st' hne = peakCloudScore ctx.p.C post.st' hne' := rfl
          rw [heq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith [seg.hdrop_peak hne0])
        (by
          obtain ⟨hne0, hne', hlt⟩ := hdrop_trig
          have hsc : -5 * ctx.p.C ≤ peakCloudScore ctx.p.C post.st' hne' := by
            obtain ⟨i0, hi0⟩ := show ∃ i, i ∈ activeCloudIndices ctx.p.C post.st' from hne'
            exact ((Finset.mem_filter.mp hi0).2).trans (score_le_peakCloudScore ctx.p.C post.st' hne' hi0)
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith [seg.hdrop_peak hne0])
        seg.hempty_le hempty_mono

lemma mkNewSeg_segIdx {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs_lt.le st j hj yPref)
    {e : X × Option Y} (post : SegPost ctx hs_lt strat seg e)
    (cumZ' : ℝ) (hend : segShouldEnd post) (hlast : s + 1 ≠ ctx.n)
    (hbig : ¬ 10 * ctx.p.C ≤ post.endRematch.maxCost) :
    (mkNewSeg ctx hs_lt seg post cumZ' hend hlast hbig).segIdx = seg.segIdx + 1 := by
  unfold mkNewSeg; split_ifs <;> simp only [startFreshSegData, seg.hsegIdx_eq] <;> omega

lemma mkNewSeg_s0 {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs_lt.le st j hj yPref)
    {e : X × Option Y} (post : SegPost ctx hs_lt strat seg e)
    (cumZ' : ℝ) (hend : segShouldEnd post) (hlast : s + 1 ≠ ctx.n)
    (hbig : ¬ 10 * ctx.p.C ≤ post.endRematch.maxCost) :
    (mkNewSeg ctx hs_lt seg post cumZ' hend hlast hbig).s0 = s + 1 := by
  unfold mkNewSeg; split_ifs <;> rfl

lemma mkNewSeg_m0_raw_maxCost {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs_lt.le st j hj yPref)
    {e : X × Option Y} (post : SegPost ctx hs_lt strat seg e)
    (cumZ' : ℝ) (hend : segShouldEnd post) (hlast : s + 1 ≠ ctx.n)
    (hbig : ¬ 10 * ctx.p.C ≤ post.endRematch.maxCost) :
    (mkNewSeg ctx hs_lt seg post cumZ' hend hlast hbig).m0_raw.maxCost = post.endRematch.maxCost := by
  classical
  have hdite : ∀ {P : Prop} [Decidable P]
      {a : P → SegData ctx (s + 1) hs_lt post.st' post.j' post.hj' post.yPref'}
      {b : ¬ P → SegData ctx (s + 1) hs_lt post.st' post.j' post.hj' post.yPref'}
      {c : ℝ},
      (∀ h, (a h).m0_raw.maxCost = c) → (∀ h, (b h).m0_raw.maxCost = c) →
      (if h : P then a h else b h).m0_raw.maxCost = c := by
    intro P _ a b c ha hb
    by_cases hP : P
    · have heq : (if h : P then a h else b h) = a hP := by simp only [hP, ↓reduceDIte]
      rw [heq]; exact ha hP
    · have heq : (if h : P then a h else b h) = b hP := by simp only [hP, ↓reduceDIte]
      rw [heq]; exact hb hP
  unfold mkNewSeg
  exact hdite (fun _ => rfl) (fun _ => hdite (fun _ => rfl) (fun _ => rfl))

lemma mkNewSeg_cumZ0 {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs_lt.le st j hj yPref)
    {e : X × Option Y} (post : SegPost ctx hs_lt strat seg e)
    (cumZ' : ℝ) (hend : segShouldEnd post) (hlast : s + 1 ≠ ctx.n)
    (hbig : ¬ 10 * ctx.p.C ≤ post.endRematch.maxCost) :
    (mkNewSeg ctx hs_lt seg post cumZ' hend hlast hbig).cumZ0 = cumZ' := by
  unfold mkNewSeg; split_ifs <;> rfl

lemma mkNewSeg_segZ {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs_lt.le st j hj yPref)
    {e : X × Option Y} (post : SegPost ctx hs_lt strat seg e)
    (cumZ' : ℝ) (hend : segShouldEnd post) (hlast : s + 1 ≠ ctx.n)
    (hbig : ¬ 10 * ctx.p.C ≤ post.endRematch.maxCost) :
    (mkNewSeg ctx hs_lt seg post cumZ' hend hlast hbig).segZ = 0 := by
  unfold mkNewSeg; split_ifs <;> rfl

lemma mkNewSeg_segOneSubPGo {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs_lt.le st j hj yPref)
    {e : X × Option Y} (post : SegPost ctx hs_lt strat seg e)
    (cumZ' : ℝ) (hend : segShouldEnd post) (hlast : s + 1 ≠ ctx.n)
    (hbig : ¬ 10 * ctx.p.C ≤ post.endRematch.maxCost) :
    (mkNewSeg ctx hs_lt seg post cumZ' hend hlast hbig).segOneSubPGo = 0 := by
  unfold mkNewSeg; split_ifs <;> rfl

lemma mkNewSeg_segDisc {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs_lt.le st j hj yPref)
    {e : X × Option Y} (post : SegPost ctx hs_lt strat seg e)
    (cumZ' : ℝ) (hend : segShouldEnd post) (hlast : s + 1 ≠ ctx.n)
    (hbig : ¬ 10 * ctx.p.C ≤ post.endRematch.maxCost)
    (slot : RefSlot ctx.R ctx.p.w ctx.p.K) :
    (mkNewSeg ctx hs_lt seg post cumZ' hend hlast hbig).segDisc slot = 0 := by
  unfold mkNewSeg; split_ifs <;> rfl

/-- Continuation `SegData` at `s + 1` when `¬ segShouldEnd post`. -/
noncomputable def mkContSeg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    {st : TrackA.GameState ctx.p.K}
    {strat : TrackA.MaxStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) st}
    {j : ℕ} {hj : j ≤ s} {yPref : Fin j → Y}
    (seg : SegData ctx s hs_lt.le st j hj yPref)
    {e : X × Option Y} (post : SegPost ctx hs_lt strat seg e)
    (hend : ¬ segShouldEnd post) :
    SegData ctx (s + 1) hs_lt post.st' post.j' post.hj' post.yPref' :=
  { segIdx := seg.segIdx
    hsegIdx := seg.hsegIdx
    s0 := seg.s0
    hs0 := seg.hs0.trans (Nat.le_succ s)
    hsegStep_lt := by
      have hne : (s + 1) - seg.s0 ≠ Hsteps ctx.p ctx.n := fun h => hend (Or.inr (Or.inl h))
      have := seg.hs0; have := seg.hsegStep_lt; omega
    j0 := seg.j0
    hj0_le := seg.hj0_le.trans post.hj_le_j'
    hj0_s0 := seg.hj0_s0
    yPref0 := seg.yPref0
    hyPref0 := post.hyPref0'
    hseg_real_le := post.hseg_real_le'
    st0 := seg.st0
    hrate0 := seg.hrate0
    m0_raw := seg.m0_raw
    hD0 := seg.hD0
    b0 := seg.b0
    hb0_cost := seg.hb0_cost
    hpeak0_small := seg.hpeak0_small
    anc := post.anc'
    hanc_score := post.hanc_score'
    hanc_rate := post.hanc_rate'
    hanc_cloud := post.hanc_cloud'
    hanc_atom_inj := post.hanc_atom_inj'
    cumZ0 := seg.cumZ0
    segVirtScore := post.segVirtScore'
    segRealScore := post.segRealScore'
    segDisc := post.segDisc'
    segDrift := post.segDrift'
    segZ := post.segZ'
    hsegZ_le := post.hsegZ'_le
    segOneSubPGo := post.segOneSubPGo'
    hsegOneSubPGo_nn := post.hsegOneSubPGo'_nn
    hslot_eq := post.hslot_eq'
    hanc_virt := post.hanc_virt'
    hslot_surv := post.hslot_surv'
    dirStartCard := seg.dirStartCard
    hdirStartCard_le := seg.hdirStartCard_le
    dirAlive := post.dirAlive'
    hdirAlive_eq := post.hdirAlive'_eq
    hdirAlive_card_le := post.hdirAlive'_card_le
    modCount := post.modCount'
    hdir_bal := post.hdir_bal'
    hdir_mean := post.hdir_mean'
    hdrift_le := post.hdrift_le'
    fullCount := seg.fullCount
    dropCount := seg.dropCount
    emptyCount := seg.emptyCount
    hsegIdx_eq := seg.hsegIdx_eq
    hfull_steps := seg.hfull_steps
    hdrop_peak := seg.hdrop_peak
    hdrop_le := seg.hdrop_le
    hempty_le := seg.hempty_le
    hempty_clouds := seg.hempty_clouds
    havg_peak_ok := fun havg => by
      have hne0 := (seg.havg_peak_ok havg).1
      have hne' : (activeCloudIndices ctx.p.C post.st').Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (fun hem => hend (Or.inr (Or.inr ⟨havg, Or.inl hem⟩)))
      refine ⟨hne0, hne', ?_⟩
      by_contra hlt; push Not at hlt
      exact hend (Or.inr (Or.inr ⟨havg, Or.inr ⟨hne0, hne', hlt⟩⟩)) }

/-- One-step deterministic transition in the `.finishedEarly` phase (RT-2 continuation). -/
noncomputable def stepSimStateEarly {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    (sim : SimState ctx s hs_lt.le)
    (st_t : TrackA.GameState ctx.p.K)
    (m : MatchState ctx.p ctx.n ctx.M ctx.T st_t (realWeights ctx sim.j (sim.hj.trans hs_lt.le) sim.yPref))
    (hD : 10 * ctx.p.C ≤ m.maxCost)
    (hcore_imp : hasActiveCore ctx.p.C sim.st → hasActiveCore ctx.p.C st_t) :
    SimState ctx (s + 1) hs_lt :=
  let a₀ : X := Classical.choice ‹Nonempty X›
  let un := maxStrategyUncons hs_lt sim.strat
  let assign := TrackA.MinAssign.const a₀ un.1.next
  let upd := un.2.1 assign
  let st' := upd.next
  let strat' := un.2.2 assign
  { st := st'
    hrate := fun i =>
      (update_rate_le (by positivity) upd i).trans ((reorg_rate_le un.1 (upd.parent i)).trans (sim.hrate _))
    hupper := fun i =>
      (update_upperVal_le (ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg) (by positivity) upd i).trans
        ((reorg_upperVal_le un.1 (upd.parent i)).trans (sim.hupper _))
    strat := strat'
    j := sim.j
    hj := sim.hj.trans (Nat.le_succ s)
    yPref := sim.yPref
    phase := .finishedEarly st_t m hD (fun hc =>
      hcore_imp (hasActiveCore_of_reorg ctx.p.C un.1
        (hasActiveCore_of_update (ctx.W.smooth_isStrictlyPositive ctx.p.A ctx.p.A_nonneg) ctx.p.C (by positivity) upd hc)))
    cumVirtEnt := sim.cumVirtEnt + (1 / (ctx.n : ℝ)) * entropy upd.Q
    hcumVirtEnt_le := by
      have hstep_frac : (((s + 1 : ℕ) : ℝ) / (ctx.n : ℝ)) = ((s : ℝ) / (ctx.n : ℝ)) + 1 / (ctx.n : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
      rw [hstep_frac, add_mul]
      exact add_le_add sim.hcumVirtEnt_le (mul_le_mul_of_nonneg_left (entropy_le_log_card upd.Q) (by positivity))
    cumRealEnt := sim.cumRealEnt
    cumZ := sim.cumZ
    uncountedVirtEnt := sim.uncountedVirtEnt + (1 / (ctx.n : ℝ)) * entropy upd.Q
    huncounted_le := by
      have hstep_frac : (((s + 1 : ℕ) : ℝ) / (ctx.n : ℝ)) = ((s : ℝ) / (ctx.n : ℝ)) + 1 / (ctx.n : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
      rw [hstep_frac, add_mul]
      exact add_le_add sim.huncounted_le (mul_le_mul_of_nonneg_left (entropy_le_log_card upd.Q) (by positivity))
    huncounted_zero_run := fun _ _ h => False.elim (SimPhase.finishedEarly_ne_running h)
    huncounted_zero_norm := fun _ _ h => False.elim (SimPhase.finishedEarly_ne_finishedNormal h)
    hvirt_split := by linarith [sim.hvirt_split]
    hcumZ_seg := fun _ _ h => False.elim (SimPhase.finishedEarly_ne_running h)
    cumPause := sim.cumPause
    hcumPause_run := fun _ _ h => False.elim (SimPhase.finishedEarly_ne_running h)
    hcumPause_norm := fun _ _ h => False.elim (SimPhase.finishedEarly_ne_finishedNormal h)
    cumOneSubPGo := sim.cumOneSubPGo
    completedSegs := sim.completedSegs
    hcompletedSegs := sim.hcompletedSegs
    hcompletedSegs_run := fun _ _ h => False.elim (SimPhase.finishedEarly_ne_running h)
    completedSteps := sim.completedSteps
    hcompletedSteps := sim.hcompletedSteps.trans (Nat.le_succ s)
    hcompletedSteps_run := fun _ _ h => False.elim (SimPhase.finishedEarly_ne_running h)
    completedOneSubPGo := sim.completedOneSubPGo
    hcompletedOneSubPGo_le := sim.hcompletedOneSubPGo_le
    hcompletedOneSubPGo_run := fun _ _ h => False.elim (SimPhase.finishedEarly_ne_running h)
    cumSegErr := sim.cumSegErr }

open Classical in
/-- One-step deterministic transition in the `.running` phase, parameterized by an abstract `post : SegPost`. -/
noncomputable def stepSimStateRunningOfPost {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    (sim : SimState ctx s hs_lt.le) (e : X × Option Y)
    {hs_lt' : s < ctx.n} (seg : SegData ctx s hs_lt.le sim.st sim.j sim.hj sim.yPref)
    (hph : sim.phase = .running hs_lt' seg)
    (post : SegPost ctx hs_lt sim.strat seg e) :
    SimState ctx (s + 1) hs_lt :=
  let cumVirtEnt' := sim.cumVirtEnt + (1 / (ctx.n : ℝ)) * entropy (post.info.QOf e.1)
  let cumRealEnt' := sim.cumRealEnt +
    if post.info.isJoint e = true then (1 / (ctx.n : ℝ)) * entropy post.info.Qbar else 0
  let cumZ' := sim.cumZ + (1 / (ctx.n : ℝ)) * post.info.stepZ e
  let cumPause' := sim.cumPause + if post.info.isJoint e = true then 0 else 1
  let cumOneSubPGo' := sim.cumOneSubPGo + (1 / (ctx.n : ℝ)) * (1 - post.info.pGo)
  let nextPhase : SimPhase ctx (s + 1) hs_lt post.st' post.j' post.hj' post.yPref' :=
    if hend : segShouldEnd post then
      if hlast : s + 1 = ctx.n then
        .finishedNormal hlast post.endRematch
      else if hbig : 10 * ctx.p.C ≤ post.endRematch.maxCost then
        .finishedEarly post.st' post.endRematch hbig id
      else
        .running (Nat.lt_of_le_of_ne hs_lt hlast)
          (mkNewSeg ctx hs_lt seg post cumZ' hend hlast hbig)
    else
      .running (Nat.lt_of_le_of_ne hs_lt (fun h => hend (Or.inl h)))
        (mkContSeg ctx hs_lt seg post hend)
  { st := post.st'
    hrate := post.hrate'
    hupper := post.hupper'
    strat := post.strat'
    j := post.j'
    hj := post.hj'
    yPref := post.yPref'
    phase := nextPhase
    cumVirtEnt := cumVirtEnt'
    hcumVirtEnt_le := by
      have hstep_frac : (((s + 1 : ℕ) : ℝ) / (ctx.n : ℝ)) = ((s : ℝ) / (ctx.n : ℝ)) + 1 / (ctx.n : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
      dsimp only [cumVirtEnt']
      rw [hstep_frac, add_mul]
      exact add_le_add sim.hcumVirtEnt_le
        (mul_le_mul_of_nonneg_left (entropy_le_log_card _) (by positivity))
    cumRealEnt := cumRealEnt'
    cumZ := cumZ'
    uncountedVirtEnt := 0
    huncounted_le := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
    huncounted_zero_run := fun _ _ _ => rfl
    huncounted_zero_norm := fun _ _ _ => rfl
    hvirt_split := by
      have hunc0 : sim.uncountedVirtEnt = 0 := sim.huncounted_zero_run hs_lt' seg hph
      have hsz : post.info.stepZ e =
          entropy (post.info.QOf e.1) - (if post.info.isJoint e = true then entropy post.info.Qbar else 0) := by
        rw [post.hinfo]; rfl
      dsimp only [cumVirtEnt', cumRealEnt', cumZ']
      rw [hsz]
      split_ifs <;> linarith [sim.hvirt_split, hunc0]
    hcumZ_seg := fun _ seg1 h => by
      have hcumZ_eq : sim.cumZ = seg.cumZ0 + seg.segZ := sim.hcumZ_seg hs_lt' seg hph
      have hcumZ'_seg : cumZ' = seg.cumZ0 + post.segZ' := by
        dsimp only [cumZ']; rw [post.hsegZ'_eq, hcumZ_eq]; ring
      dsimp only [nextPhase] at h
      by_cases hend : segShouldEnd post
      · simp only [hend, ↓reduceDIte] at h
        by_cases hlast : s + 1 = ctx.n
        · simp only [hlast, ↓reduceDIte] at h; exact False.elim (SimPhase.finishedNormal_ne_running h)
        · simp only [hlast, ↓reduceDIte] at h
          by_cases hbig : 10 * ctx.p.C ≤ post.endRematch.maxCost
          · simp only [hbig, ↓reduceDIte] at h; exact False.elim (SimPhase.finishedEarly_ne_running h)
          · simp only [hbig, ↓reduceDIte] at h
            cases SimPhase.running_inj h
            rw [mkNewSeg_cumZ0, mkNewSeg_segZ, add_zero]
      · simp only [hend, ↓reduceDIte] at h
        cases SimPhase.running_inj h
        exact hcumZ'_seg
    cumPause := cumPause'
    hcumPause_run := fun _ _ _ => by
      have hpause_eq : sim.j + sim.cumPause = s := sim.hcumPause_run hs_lt' seg hph
      rw [post.hj'_eq]
      dsimp only [cumPause', nextJOf]
      cases he2 : e.2 with
      | none =>
        have he_eq : e = (e.1, none) := Prod.ext rfl he2
        have hnj : post.info.isJoint e = false := by rw [post.hinfo, he_eq]; rfl
        simp only [hnj, Bool.false_eq_true, ↓reduceIte]; omega
      | some y => dsimp only; split_ifs <;> omega
    hcumPause_norm := fun _ _ _ => by
      have hpause_eq : sim.j + sim.cumPause = s := sim.hcumPause_run hs_lt' seg hph
      rw [post.hj'_eq]
      dsimp only [cumPause', nextJOf]
      cases he2 : e.2 with
      | none =>
        have he_eq : e = (e.1, none) := Prod.ext rfl he2
        have hnj : post.info.isJoint e = false := by rw [post.hinfo, he_eq]; rfl
        simp only [hnj, Bool.false_eq_true, ↓reduceIte]; omega
      | some y => dsimp only; split_ifs <;> omega
    cumOneSubPGo := cumOneSubPGo'
    completedSegs := if segShouldEnd post then seg.segIdx + 1 else sim.completedSegs
    hcompletedSegs := by
      split_ifs
      · exact seg.hsegIdx
      · exact sim.hcompletedSegs
    hcompletedSegs_run := fun _ seg1 h => by
      have hcseg_eq : sim.completedSegs = seg.segIdx := sim.hcompletedSegs_run hs_lt' seg hph
      dsimp only [nextPhase] at h
      by_cases hend : segShouldEnd post
      · simp only [hend, ↓reduceDIte] at h
        by_cases hlast : s + 1 = ctx.n
        · simp only [hlast, ↓reduceDIte] at h; exact False.elim (SimPhase.finishedNormal_ne_running h)
        · simp only [hlast, ↓reduceDIte] at h
          by_cases hbig : 10 * ctx.p.C ≤ post.endRematch.maxCost
          · simp only [hbig, ↓reduceDIte] at h; exact False.elim (SimPhase.finishedEarly_ne_running h)
          · simp only [hbig, ↓reduceDIte] at h
            cases SimPhase.running_inj h
            simp only [hend, ↓reduceIte]
            exact (mkNewSeg_segIdx ctx hs_lt seg post cumZ' hend hlast hbig).symm
      · simp only [hend, ↓reduceDIte] at h
        cases SimPhase.running_inj h
        simp only [hend, ↓reduceIte]
        exact hcseg_eq
    completedSteps := if segShouldEnd post then s + 1 else sim.completedSteps
    hcompletedSteps := by
      split_ifs
      · exact le_rfl
      · exact sim.hcompletedSteps.trans (Nat.le_succ s)
    hcompletedSteps_run := fun _ seg1 h => by
      have hcstep_eq : sim.completedSteps = seg.s0 := sim.hcompletedSteps_run hs_lt' seg hph
      dsimp only [nextPhase] at h
      by_cases hend : segShouldEnd post
      · simp only [hend, ↓reduceDIte] at h
        by_cases hlast : s + 1 = ctx.n
        · simp only [hlast, ↓reduceDIte] at h; exact False.elim (SimPhase.finishedNormal_ne_running h)
        · simp only [hlast, ↓reduceDIte] at h
          by_cases hbig : 10 * ctx.p.C ≤ post.endRematch.maxCost
          · simp only [hbig, ↓reduceDIte] at h; exact False.elim (SimPhase.finishedEarly_ne_running h)
          · simp only [hbig, ↓reduceDIte] at h
            cases SimPhase.running_inj h
            simp only [hend, ↓reduceIte]
            exact (mkNewSeg_s0 ctx hs_lt seg post cumZ' hend hlast hbig).symm
      · simp only [hend, ↓reduceDIte] at h
        cases SimPhase.running_inj h
        simp only [hend, ↓reduceIte]
        exact hcstep_eq
    completedOneSubPGo := if segShouldEnd post then cumOneSubPGo' else sim.completedOneSubPGo
    hcompletedOneSubPGo_le := by
      have hcpgo_eq : sim.completedOneSubPGo + seg.segOneSubPGo = sim.cumOneSubPGo :=
        sim.hcompletedOneSubPGo_run hs_lt' seg hph
      have hcpgo'_sum : sim.completedOneSubPGo + post.segOneSubPGo' = cumOneSubPGo' := by
        dsimp only [cumOneSubPGo']; rw [post.hsegOneSubPGo'_eq]; linarith
      split_ifs
      · exact le_rfl
      · rw [← hcpgo'_sum]; exact le_add_of_nonneg_right post.hsegOneSubPGo'_nn
    hcompletedOneSubPGo_run := fun _ seg1 h => by
      have hcpgo_eq : sim.completedOneSubPGo + seg.segOneSubPGo = sim.cumOneSubPGo :=
        sim.hcompletedOneSubPGo_run hs_lt' seg hph
      have hcpgo'_sum : sim.completedOneSubPGo + post.segOneSubPGo' = cumOneSubPGo' := by
        dsimp only [cumOneSubPGo']; rw [post.hsegOneSubPGo'_eq]; linarith
      dsimp only [nextPhase] at h
      by_cases hend : segShouldEnd post
      · simp only [hend, ↓reduceDIte] at h
        by_cases hlast : s + 1 = ctx.n
        · simp only [hlast, ↓reduceDIte] at h; exact False.elim (SimPhase.finishedNormal_ne_running h)
        · simp only [hlast, ↓reduceDIte] at h
          by_cases hbig : 10 * ctx.p.C ≤ post.endRematch.maxCost
          · simp only [hbig, ↓reduceDIte] at h; exact False.elim (SimPhase.finishedEarly_ne_running h)
          · simp only [hbig, ↓reduceDIte] at h
            cases SimPhase.running_inj h
            simp only [hend, ↓reduceIte]
            rw [mkNewSeg_segOneSubPGo, add_zero]
      · simp only [hend, ↓reduceDIte] at h
        cases SimPhase.running_inj h
        simp only [hend, ↓reduceIte]
        exact hcpgo'_sum
    cumSegErr := if segShouldEnd post then sim.cumSegErr + post.segErr else sim.cumSegErr }

/-- One-step deterministic transition in the `.running` phase. -/
noncomputable def stepSimStateRunning {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    (sim : SimState ctx s hs_lt.le) (e : X × Option Y)
    {hs_lt' : s < ctx.n} (seg : SegData ctx s hs_lt.le sim.st sim.j sim.hj sim.yPref)
    (hph : sim.phase = .running hs_lt' seg) :
    SimState ctx (s + 1) hs_lt :=
  stepSimStateRunningOfPost ctx hs_lt sim e seg hph
    (stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg e)

lemma stepSimStateRunningOfPost_phase_end_disc {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    (sim : SimState ctx s hs_lt.le) (e : X × Option Y)
    {hs_lt' : s < ctx.n} (seg : SegData ctx s hs_lt.le sim.st sim.j sim.hj sim.yPref)
    (hph : sim.phase = .running hs_lt' seg)
    (post : SegPost ctx hs_lt sim.strat seg e)
    (hend : segShouldEnd post)
    {hs_lt1 : s + 1 < ctx.n}
    {seg1 : SegData ctx (s + 1) hs_lt (stepSimStateRunningOfPost ctx hs_lt sim e seg hph post).st
      (stepSimStateRunningOfPost ctx hs_lt sim e seg hph post).j
      (stepSimStateRunningOfPost ctx hs_lt sim e seg hph post).hj
      (stepSimStateRunningOfPost ctx hs_lt sim e seg hph post).yPref}
    (hph1 : (stepSimStateRunningOfPost ctx hs_lt sim e seg hph post).phase = .running hs_lt1 seg1)
    (slot : RefSlot ctx.R ctx.p.w ctx.p.K) :
    seg1.segIdx = seg.segIdx + 1 ∧ seg1.segDisc slot = 0 := by
  classical
  dsimp only [stepSimStateRunningOfPost] at hph1
  simp only [hend, ↓reduceDIte] at hph1
  by_cases hlast : s + 1 = ctx.n
  · simp only [hlast, ↓reduceDIte] at hph1
    exact False.elim (SimPhase.finishedNormal_ne_running hph1)
  · simp only [hlast, ↓reduceDIte] at hph1
    by_cases hbig : 10 * ctx.p.C ≤ post.endRematch.maxCost
    · simp only [hbig, ↓reduceDIte] at hph1
      exact False.elim (SimPhase.finishedEarly_ne_running hph1)
    · simp only [hbig, ↓reduceDIte] at hph1
      have hseg : mkNewSeg ctx hs_lt seg post (sim.cumZ + (1 / (ctx.n : ℝ)) * post.info.stepZ e) hend hlast hbig = seg1 :=
        SimPhase.running_inj hph1
      rw [← hseg]
      exact ⟨mkNewSeg_segIdx ctx hs_lt seg post _ hend hlast hbig,
        mkNewSeg_segDisc ctx hs_lt seg post _ hend hlast hbig slot⟩

lemma stepSimStateRunningOfPost_phase_cont_disc {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    (sim : SimState ctx s hs_lt.le) (e : X × Option Y)
    {hs_lt' : s < ctx.n} (seg : SegData ctx s hs_lt.le sim.st sim.j sim.hj sim.yPref)
    (hph : sim.phase = .running hs_lt' seg)
    (post : SegPost ctx hs_lt sim.strat seg e)
    (hend : ¬ segShouldEnd post)
    {hs_lt1 : s + 1 < ctx.n}
    {seg1 : SegData ctx (s + 1) hs_lt (stepSimStateRunningOfPost ctx hs_lt sim e seg hph post).st
      (stepSimStateRunningOfPost ctx hs_lt sim e seg hph post).j
      (stepSimStateRunningOfPost ctx hs_lt sim e seg hph post).hj
      (stepSimStateRunningOfPost ctx hs_lt sim e seg hph post).yPref}
    (hph1 : (stepSimStateRunningOfPost ctx hs_lt sim e seg hph post).phase = .running hs_lt1 seg1)
    (slot : RefSlot ctx.R ctx.p.w ctx.p.K) :
    seg1.segIdx = seg.segIdx ∧ seg1.segDisc slot = post.segDisc' slot := by
  classical
  dsimp only [stepSimStateRunningOfPost] at hph1
  simp only [hend, ↓reduceDIte] at hph1
  have hseg : mkContSeg ctx hs_lt seg post hend = seg1 := SimPhase.running_inj hph1
  rw [← hseg]
  exact ⟨rfl, rfl⟩

/-- One-step deterministic transition of `SimState` under outcome `e : X × Option Y`. -/
noncomputable def stepSimState {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    (sim : SimState ctx s hs_lt.le) (e : X × Option Y) :
    SimState ctx (s + 1) hs_lt :=
  match hph : sim.phase with
  | .finishedNormal hs_eq _ => False.elim (Nat.ne_of_lt hs_lt hs_eq)
  | .finishedEarly st_t m hD hcore_imp => stepSimStateEarly ctx hs_lt sim st_t m hD hcore_imp
  | .running _ seg => stepSimStateRunning ctx hs_lt sim e seg hph

lemma stepSimState_eq_early {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    (sim : SimState ctx s hs_lt.le) (e : X × Option Y)
    {st_t : TrackA.GameState ctx.p.K}
    {m : MatchState ctx.p ctx.n ctx.M ctx.T st_t (realWeights ctx sim.j (sim.hj.trans hs_lt.le) sim.yPref)}
    {hD : 10 * ctx.p.C ≤ m.maxCost}
    {hcore_imp : hasActiveCore ctx.p.C sim.st → hasActiveCore ctx.p.C st_t}
    (hph : sim.phase = .finishedEarly st_t m hD hcore_imp) :
    stepSimState ctx hs_lt sim e = stepSimStateEarly ctx hs_lt sim st_t m hD hcore_imp := by
  unfold stepSimState
  split
  · next hs_eq _ _ => exact False.elim (Nat.ne_of_lt hs_lt hs_eq)
  · next st_t' m' hD' hcore' heq =>
    have h := hph.symm.trans heq
    cases h
    rfl
  · next hs_lt' seg' heq =>
    exact False.elim (SimPhase.finishedEarly_ne_running (hph.symm.trans heq))

lemma stepSimState_eq_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) {s : ℕ} (hs_lt : s < ctx.n)
    (sim : SimState ctx s hs_lt.le) (e : X × Option Y)
    {hs_lt' : s < ctx.n} {seg : SegData ctx s hs_lt.le sim.st sim.j sim.hj sim.yPref}
    (hph : sim.phase = .running hs_lt' seg) :
    stepSimState ctx hs_lt sim e = stepSimStateRunning ctx hs_lt sim e seg hph := by
  unfold stepSimState
  split
  · next hs_eq _ _ => exact False.elim (Nat.ne_of_lt hs_lt hs_eq)
  · next st_t' m' hD' hcore' heq =>
    exact False.elim (SimPhase.finishedEarly_ne_running (heq.symm.trans hph))
  · next hs_lt'' seg'' heq =>
    have hseg := SimPhase.running_inj (hph.symm.trans heq)
    subst hseg
    rfl

/-- Execute the coupled dual-clock simulator on a prefix `pref : Fin s → X × Option Y` (`s ≤ n`). -/
noncomputable def runPrefix {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) :
    (s : ℕ) → (hs : s ≤ ctx.n) → (Fin s → X × Option Y) → SimState ctx s hs
  | 0, _, _ => initSimState ctx
  | s + 1, hs, pref =>
      stepSimState ctx (Nat.lt_of_succ_le hs)
        (runPrefix ctx s (Nat.le_of_succ_le hs) (fun i => pref i.castSucc))
        (pref (Fin.last s))

/-- Final coupled simulator state at `s = n`. -/
noncomputable def finalState {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    SimState ctx ctx.n le_rfl :=
  runPrefix ctx ctx.n le_rfl ω

/-- Causal single-step transition kernel on `CoupledSpace X Y ctx.n`. -/
noncomputable def coupledStepProb {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y) : ℝ :=
  let sim := runPrefix ctx s.1 s.2.le pref
  match sim.phase with
  | .running hs_lt seg => (evalStep ctx hs_lt sim.strat seg).stepProb e
  | .finishedNormal hs_eq _ => False.elim (Nat.ne_of_lt s.2 hs_eq)
  | .finishedEarly _ _ _ _ => if e = (Classical.choice ‹Nonempty X›, none) then 1 else 0

lemma coupledStepProb_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y) :
    0 ≤ coupledStepProb ctx s pref e := by
  dsimp only [coupledStepProb]
  cases hph : (runPrefix ctx s.1 s.2.le pref).phase with
  | running hs_lt seg => dsimp only; exact evalStep_stepProb_nonneg ctx hs_lt _ seg e
  | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt s.2 hs_eq)
  | finishedEarly _ _ _ _ => dsimp only; split_ifs <;> norm_num

lemma coupledStepProb_sum_one {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) :
    ∑ e : X × Option Y, coupledStepProb ctx s pref e = 1 := by
  dsimp only [coupledStepProb]
  cases hph : (runPrefix ctx s.1 s.2.le pref).phase with
  | running hs_lt seg => dsimp only; exact evalStep_stepProb_sum_one ctx hs_lt _ seg
  | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt s.2 hs_eq)
  | finishedEarly _ _ _ _ => dsimp only; simp

/-- Joint probability law on the finite coupled trajectory space `CoupledSpace X Y ctx.n`. -/
noncomputable def coupledDist {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) : Simplex (CoupledSpace X Y ctx.n) where
  val := causalProb (coupledStepProb ctx)
  nonneg := causalProb_nonneg (coupledStepProb_nonneg ctx)
  sum_eq_one := causalProb_sum_one ctx.n (coupledStepProb ctx) (coupledStepProb_sum_one ctx)

/-! ### 7. Pathwise `MinStrategy` Realization, Active Core, and Positive `mlTail` -/

private lemma exists_minStrategy_heq {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {hs : List ℝ} {st₁ st₂ : TrackA.GameState K}
    {s₁ : TrackA.MaxStrategy W K hs st₁} {s₂ : TrackA.MaxStrategy W K hs st₂}
    (hst : st₁ = st₂) (hs_eq : HEq s₁ s₂)
    (m₁ : TrackA.MinStrategy W K hs st₁) :
    ∃ m₂ : TrackA.MinStrategy W K hs st₂,
      TrackA.realizedPayoff s₂ m₂ = TrackA.realizedPayoff s₁ m₁ := by
  subst hst; cases eq_of_heq hs_eq; exact ⟨m₁, rfl⟩

lemma simState_exists_minStrategy {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    ∀ (k s : ℕ) (hsk : s + k = ctx.n),
      let hs : s ≤ ctx.n := by omega
      let sim := runPrefix ctx s hs (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)
      ∃ minStrat : TrackA.MinStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
          (List.replicate (ctx.n - s) (1 / (ctx.n : ℝ))) sim.st,
        TrackA.realizedPayoff sim.strat minStrat =
          ((finalState ctx ω).cumVirtEnt - sim.cumVirtEnt) + TrackA.terminalVal (finalState ctx ω).st
  | 0, s, hsk => by
    have hsn : s = ctx.n := by omega
    subst hsn
    dsimp only
    have hsim : runPrefix ctx ctx.n le_rfl (fun u => ω ⟨u.1, u.2⟩) = finalState ctx ω := rfl
    rw [hsim, sub_self, zero_add]
    have hnil : List.replicate (ctx.n - ctx.n) (1 / (ctx.n : ℝ)) = [] := by simp
    have hex := exists_minStrategy_cast hnil (finalState ctx ω).strat .nil
    obtain ⟨m', hm'⟩ := hex
    refine ⟨m', hm'.trans ?_⟩
    cases hst : maxStrategyCast hnil (finalState ctx ω).strat
    rfl
  | k + 1, s, hsk => by
    have hs_lt : s < ctx.n := by omega
    have hs1 : s + 1 ≤ ctx.n := hs_lt
    let pref_s : Fin s → X × Option Y := fun u => ω ⟨u.1, lt_trans u.2 hs_lt⟩
    let pref_s1 : Fin (s + 1) → X × Option Y := fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hs1⟩
    let sim := runPrefix ctx s hs_lt.le pref_s
    obtain ⟨tailMin, htail⟩ := simState_exists_minStrategy ctx ω k (s + 1) (by omega)
    dsimp only at htail ⊢
    change ∃ minStrat, TrackA.realizedPayoff sim.strat minStrat =
      ((finalState ctx ω).cumVirtEnt - sim.cumVirtEnt) + TrackA.terminalVal (finalState ctx ω).st
    change TrackA.MinStrategy (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K
      (List.replicate (ctx.n - (s + 1)) (1 / (ctx.n : ℝ))) (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).st at tailMin
    change TrackA.realizedPayoff (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).strat tailMin =
      ((finalState ctx ω).cumVirtEnt - (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).cumVirtEnt) +
        TrackA.terminalVal (finalState ctx ω).st at htail
    cases hph : sim.phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hs_lt hs_eq)
    | finishedEarly st_t m hD hcore_imp =>
      let a₀ : X := Classical.choice ‹Nonempty X›
      let assign := TrackA.MinAssign.const a₀ (maxStrategyUncons hs_lt sim.strat).1.next
      have hstep := stepSimState_eq_early ctx hs_lt sim (ω ⟨s, hs_lt⟩) hph
      have hst1 : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).st =
          ((maxStrategyUncons hs_lt sim.strat).2.1 assign).next := by
        rw [hstep]; rfl
      have hstrat1 : HEq (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).strat
          ((maxStrategyUncons hs_lt sim.strat).2.2 assign) := by
        rw [hstep]; exact HEq.rfl
      have hcv1 : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).cumVirtEnt =
          sim.cumVirtEnt + (1 / (ctx.n : ℝ)) * entropy ((maxStrategyUncons hs_lt sim.strat).2.1 assign).Q := by
        rw [hstep]; rfl
      obtain ⟨tm, htm⟩ := exists_minStrategy_heq hst1 hstrat1 tailMin
      rw [htail] at htm
      obtain ⟨minStrat, hpay⟩ := exists_minStrategy_of_uncons hs_lt sim.strat assign tm
      refine ⟨minStrat, ?_⟩
      rw [hpay, htm, hcv1]; ring
    | running hs_lt' seg =>
      let info := evalStep ctx hs_lt sim.strat seg
      let assign := info.assignOf (ω ⟨s, hs_lt⟩).1
      have hstep := stepSimState_eq_running ctx hs_lt sim (ω ⟨s, hs_lt⟩) hph
      have hst1 : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).st =
          ((maxStrategyUncons hs_lt sim.strat).2.1 assign).next := by
        rw [hstep]; rfl
      have hstrat1 : HEq (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).strat
          ((maxStrategyUncons hs_lt sim.strat).2.2 assign) := by
        rw [hstep]; exact HEq.rfl
      have hcv1 : (stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩)).cumVirtEnt =
          sim.cumVirtEnt + (1 / (ctx.n : ℝ)) * entropy ((maxStrategyUncons hs_lt sim.strat).2.1 assign).Q := by
        rw [hstep]; rfl
      obtain ⟨tm, htm⟩ := exists_minStrategy_heq hst1 hstrat1 tailMin
      rw [htail] at htm
      obtain ⟨minStrat, hpay⟩ := exists_minStrategy_of_uncons hs_lt sim.strat assign tm
      refine ⟨minStrat, ?_⟩
      rw [hpay, htm, hcv1]; ring

/-- Pathwise Record-Game lower bound for every coupled trajectory `ω` (RT-2 holds even after `τ`). -/
theorem finalState_realizedPayoff_ge {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    TrackA.V_KD (ctx.W.smooth ctx.p.A ctx.p.A_nonneg) ctx.p.K ctx.n ctx.p.K_pos ctx.R ctx.p.hR - 1 / (ctx.n : ℝ) ≤
      (finalState ctx ω).cumVirtEnt + TrackA.terminalVal (finalState ctx ω).st := by
  obtain ⟨minStrat, hpay⟩ := simState_exists_minStrategy ctx ω ctx.n 0 (Nat.zero_add ctx.n)
  dsimp only [runPrefix, initSimState] at minStrat hpay
  rw [sub_zero] at hpay
  have h0 := ctx.hstrat0 minStrat
  linarith

/-- Pathwise DE §2 active-core invariant at `s = n` for every coupled trajectory `ω`. -/
theorem finalState_hasActiveCore {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    hasActiveCore ctx.p.C (finalState ctx ω).st := by
  have h1 := finalState_realizedPayoff_ge ctx ω
  have hV := V_KD_smooth_ge_neg_L_sub_one ctx.W ctx.hpi (n := ctx.n) ctx.p.log_two_le_A ctx.p.hK_ge ctx.p.hR
  have hcv := (finalState ctx ω).hcumVirtEnt_le
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  have hdiv1 : ((ctx.n : ℝ) / (ctx.n : ℝ)) = 1 := div_self hn_pos.ne'
  rw [hdiv1, one_mul] at hcv
  have hinv_le : 1 / (ctx.n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ctx.hLN.hn) hn_pos.le
  have hterm : -ctx.W.L - 2 - Real.log (Fintype.card Y : ℝ) ≤ TrackA.terminalVal (finalState ctx ω).st := by
    linarith
  have hatt := terminalVal_attained_by_active_eps ctx.W ctx.p.hR (finalState ctx ω).st
    (finalState ctx ω).hrate hterm
  rcases hatt with ⟨i, hi, _⟩ | ⟨i, hi, j, hj, hne, _⟩
  · exact Or.inl ⟨i, hi⟩
  · right
    have hsub : ({i, j} : Finset (Fin (finalState ctx ω).st.recs.length)) ⊆
        activeAtomIndices ctx.p.C (finalState ctx ω).st := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({i, j} : Finset _).card := (Finset.card_pair hne).symm
      _ ≤ (activeAtomIndices ctx.p.C (finalState ctx ω).st).card := Finset.card_le_card hsub

/-- Real blocklength-`n` output sequence associated to coupled trajectory `ω`:
    extends `(finalState ctx ω).yPref` deterministically via DH Eq. (6) `padPathFrom`. -/
noncomputable def realOutSeq {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) : Fin ctx.n → Y :=
  let sim := finalState ctx ω
  padPathFrom ctx.W ctx.hpi ctx.enc sim.j sim.hj sim.yPref

/-- Elementary lower bound: any two distinct messages give `min (w m₁) (w m₂) ≤ tailMass w`. -/
lemma tailMass_ge_min_two {M : ℕ} {w : Fin M → ℝ} (hnn : ∀ m, 0 ≤ w m)
    {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) :
    min (w m₁) (w m₂) ≤ tailMass w := by
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 m₁)
  unfold tailMass
  simp only [hM, ↓reduceDIte]
  have hmax_ex : ∃ mstar : Fin M, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨m₁⟩) w = w mstar := by
    obtain ⟨mstar, _, hm⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨m₁⟩) w
    exact ⟨mstar, hm⟩
  obtain ⟨mstar, hmstar⟩ := hmax_ex
  rw [hmstar]
  have hpick : ∃ m : Fin M, m ≠ mstar ∧ min (w m₁) (w m₂) ≤ w m := by
    by_cases h1 : m₁ = mstar
    · exact ⟨m₂, fun h2 => hne (h1.trans h2.symm), min_le_right _ _⟩
    · exact ⟨m₁, h1, min_le_left _ _⟩
  obtain ⟨m, hm_ne, hmin_le⟩ := hpick
  have hsub : ({m, mstar} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_ge : w m + w mstar ≤ ∑ i : Fin M, w i := by
    calc w m + w mstar = ∑ i ∈ ({m, mstar} : Finset (Fin M)), w i := by rw [Finset.sum_pair hm_ne]
      _ ≤ ∑ i : Fin M, w i := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i)
  linarith

/-- Any `MatchState` on a state with `hasActiveCore` guarantees `0 < tailMass w`. -/
lemma tailMass_pos_of_matchState_core {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
    (hn : 0 < n) (hT2 : 2 ≤ T) (hTM : T ≤ M)
    {st : TrackA.GameState p.K} {w : Fin M → ℝ}
    (hnn : ∀ m, 0 ≤ w m)
    (m : MatchState p n M T st w) (hcore : hasActiveCore p.C st) :
    0 < tailMass w := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrank_pos : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M),
      0 < rankWeight w k hk1 hkM → p.σ ≤ Real.log (k : ℝ) / (n : ℝ) → 0 < tailMass w := by
    intro k hk1 hkM hrw hsig
    have hk2 : 2 ≤ k := by
      have hlog_pos : 0 < Real.log (k : ℝ) := by
        have h1 : 0 < Real.log (k : ℝ) / (n : ℝ) := lt_of_lt_of_le p.σ_pos hsig
        exact (div_pos_iff_of_pos_right hn_pos).mp h1
      have hk_gt1 : (1 : ℝ) < (k : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg k)).mp hlog_pos
      have : 1 < k := by exact_mod_cast hk_gt1
      omega
    have hne : descPerm w ⟨0, by omega⟩ ≠ descPerm w ⟨1, by omega⟩ := fun h => by
      have := (descPerm w).injective h; simp at this
    have h0 : rankWeight w k hk1 hkM ≤ w (descPerm w ⟨0, by omega⟩) :=
      descPerm_antitone w (show (⟨0, by omega⟩ : Fin M) ≤ ⟨k - 1, by omega⟩ by simp [Fin.le_def])
    have h1 : rankWeight w k hk1 hkM ≤ w (descPerm w ⟨1, by omega⟩) :=
      descPerm_antitone w (show (⟨1, by omega⟩ : Fin M) ≤ ⟨k - 1, by omega⟩ by simp [Fin.le_def]; omega)
    exact lt_of_lt_of_le hrw ((le_min h0 h1).trans (tailMass_ge_min_two hnn hne))
  rcases hcore with ⟨i, hi_cl⟩ | hcard
  · have hi_act : i ∈ activeIndices p.C st := (activeIndices_split p.C st i).mpr (Or.inl hi_cl)
    have hvi := m.valid i hi_act
    cases hgi : st.recs[i] with
    | atom _ => have := isCloud_of_mem_activeCloudIndices hi_cl; simp [hgi, TrackA.Record.isCloud] at this
    | cloud _ _ =>
      cases hri : m.ref i with
      | atom _ => simp [hgi, hri] at hvi
      | cloud cref =>
        cases cref with
        | rank k hk1 hkM => simp only [hgi, hri] at hvi; exact hrank_pos k hk1 hkM hvi.1 hvi.2
        | avg =>
          simp only [hgi, hri] at hvi
          have hne : descPerm w ⟨0, by omega⟩ ≠ descPerm w ⟨1, by omega⟩ := fun h => by
            have := (descPerm w).injective h; simp at this
          have h0 : descPerm w ⟨0, by omega⟩ ∈ topSet w T :=
            Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
          have h1 : descPerm w ⟨1, by omega⟩ ∈ topSet w T :=
            Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
          exact lt_of_lt_of_le (lt_min (hvi.2.2 _ h0) (hvi.2.2 _ h1)) (tailMass_ge_min_two hnn hne)
  · obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (activeAtomIndices p.C st).card)
    have ha₁ : i₁ ∈ activeIndices p.C st := (activeIndices_split p.C st i₁).mpr (Or.inr hi₁)
    have ha₂ : i₂ ∈ activeIndices p.C st := (activeIndices_split p.C st i₂).mpr (Or.inr hi₂)
    have hv₁ := m.valid i₁ ha₁
    have hv₂ := m.valid i₂ ha₂
    cases hg₁ : st.recs[i₁] with
    | cloud _ _ => have := isAtom_of_mem_activeAtomIndices hi₁; simp [hg₁, TrackA.Record.isCloud] at this
    | atom _ =>
      cases hg₂ : st.recs[i₂] with
      | cloud _ _ => have := isAtom_of_mem_activeAtomIndices hi₂; simp [hg₂, TrackA.Record.isCloud] at this
      | atom _ =>
        cases hr₁ : m.ref i₁ with
        | cloud _ => simp [hg₁, hr₁] at hv₁
        | atom a₁ =>
          cases a₁ with
          | rank k hk1 hkM => simp only [hg₁, hr₁] at hv₁; exact hrank_pos k hk1 hkM hv₁.1 hv₁.2
          | direct msg₁ =>
            cases hr₂ : m.ref i₂ with
            | cloud _ => simp [hg₂, hr₂] at hv₂
            | atom a₂ =>
              cases a₂ with
              | rank k hk1 hkM => simp only [hg₂, hr₂] at hv₂; exact hrank_pos k hk1 hkM hv₂.1 hv₂.2
              | direct msg₂ =>
                simp only [hg₁, hr₁] at hv₁; simp only [hg₂, hr₂] at hv₂
                have hmne : msg₁ ≠ msg₂ := fun heq => hne (m.direct_inj i₁ i₂ ha₁ ha₂ msg₁ msg₂ hr₁ hr₂ heq)
                exact lt_of_lt_of_le (lt_min hv₁ hv₂) (tailMass_ge_min_two hnn hmne)

/-- Every coupled trajectory `ω` produces a strictly positive `mlTail` at `realOutSeq ctx ω`
    (guaranteeing support safety for the Gibbs variational inequality in DH §7). -/
theorem finalState_mlTail_pos {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    0 < mlTail ctx.W ctx.enc (realOutSeq ctx ω) := by
  let sim := finalState ctx ω
  have hcore := finalState_hasActiveCore ctx ω
  have hpad := padPathFrom_mlTail_ge ctx.W ctx.hpi ctx.enc sim.j sim.hj sim.yPref
  have hc_pos : 0 < (ctx.W.minPos / (2 * (Fintype.card Y : ℝ))) ^ (ctx.n - sim.j) := by
    have := ctx.W.minPos_pos; have : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have htail_pos : 0 < tailMass (realWeights ctx sim.j sim.hj sim.yPref) := by
    cases hph : sim.phase with
    | running hs_lt _ => exact False.elim (Nat.lt_irrefl ctx.n hs_lt)
    | finishedNormal _ m =>
      exact tailMass_pos_of_matchState_core ctx.hLN.hn ctx.hLN.hT2 ctx.hLN.hT_le
        (fun msg => prefixProb_nonneg ctx.W ctx.enc msg sim.j sim.hj sim.yPref) m hcore
    | finishedEarly st_t m _ hcore_imp =>
      exact tailMass_pos_of_matchState_core ctx.hLN.hn ctx.hLN.hT2 ctx.hLN.hT_le
        (fun msg => prefixProb_nonneg ctx.W ctx.enc msg sim.j sim.hj sim.yPref) m (hcore_imp hcore)
  exact lt_of_lt_of_le (mul_pos hc_pos htail_pos) hpad

/-! ### 8. Prefix-Factorized Martingale `L¹` Error Bound & Exact Pause Expectation -/

/-- Causal martingale difference for segment `r` and static reference slot `slot` at step `s`. -/
noncomputable def stepD {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K)
    (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y) : ℝ :=
  let sim := runPrefix ctx s.1 s.2.le pref
  match sim.phase with
  | .running hs_lt seg =>
      if seg.segIdx = r.1 then
        (evalStep ctx hs_lt sim.strat seg).stepX slot e -
        (evalStep ctx hs_lt sim.strat seg).stepMu slot
      else 0
  | _ => 0

lemma stepD_mean_zero {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K)
    (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) :
    ∑ e : X × Option Y, coupledStepProb ctx s pref e * stepD ctx r slot s pref e = 0 := by
  dsimp only [coupledStepProb, stepD]
  cases hph : (runPrefix ctx s.1 s.2.le pref).phase with
  | running hs_lt seg =>
    dsimp only
    split_ifs
    · set info := evalStep ctx hs_lt (runPrefix ctx s.1 s.2.le pref).strat seg
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h1 : ∑ e : X × Option Y, info.stepProb e = 1 := evalStep_stepProb_sum_one ctx hs_lt _ seg
      have h2 : ∑ e : X × Option Y, info.stepProb e * info.stepX slot e = info.stepMu slot := rfl
      rw [h1, h2, one_mul, sub_self]
    · simp
  | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt s.2 hs_eq)
  | finishedEarly _ _ _ _ => dsimp only; simp

lemma abs_stepD_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K)
    (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y) :
    |stepD ctx r slot s pref e| ≤ 2 * (ctx.p.A + ctx.p.J + 3 * ctx.p.C) := by
  have hB_nn : 0 ≤ ctx.p.A + ctx.p.J + 3 * ctx.p.C := by
    have := ctx.p.A_pos; have := ctx.p.J_nonneg; have := ctx.p.C_pos; positivity
  dsimp only [stepD]
  cases hph : (runPrefix ctx s.1 s.2.le pref).phase with
  | running hs_lt seg =>
    dsimp only
    split_ifs
    · set info := evalStep ctx hs_lt (runPrefix ctx s.1 s.2.le pref).strat seg
      have hX : ∀ e', |info.stepX slot e'| ≤ ctx.p.A + ctx.p.J + 3 * ctx.p.C :=
        fun e' => evalStep_abs_stepX_le ctx hs_lt (runPrefix ctx s.1 s.2.le pref).strat seg slot e'
      have hMu : |info.stepMu slot| ≤ ctx.p.A + ctx.p.J + 3 * ctx.p.C := by
        change |∑ e' : X × Option Y, info.stepProb e' * info.stepX slot e'| ≤ _
        calc |∑ e' : X × Option Y, info.stepProb e' * info.stepX slot e'|
            ≤ ∑ e' : X × Option Y, |info.stepProb e' * info.stepX slot e'| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ e' : X × Option Y, info.stepProb e' * (ctx.p.A + ctx.p.J + 3 * ctx.p.C) := by
              apply Finset.sum_le_sum; intro e' _
              rw [abs_mul, abs_of_nonneg (evalStep_stepProb_nonneg ctx hs_lt _ seg e')]
              exact mul_le_mul_of_nonneg_left (hX e') (evalStep_stepProb_nonneg ctx hs_lt _ seg e')
          _ = ctx.p.A + ctx.p.J + 3 * ctx.p.C := by
              rw [← Finset.sum_mul, evalStep_stepProb_sum_one ctx hs_lt _ seg, one_mul]
      exact (abs_sub _ _).trans (by linarith [hX e, hMu])
    · rw [abs_zero]; linarith
  | finishedNormal _ _ => rw [abs_zero]; linarith
  | finishedEarly _ _ _ _ => rw [abs_zero]; linarith

/-- Segment-`r` martingale error sum across all static slots `RefSlot R w K`. -/
noncomputable def eSeg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) (r : Fin (Nseg ctx.p)) : ℝ :=
  ∑ slot : RefSlot ctx.R ctx.p.w ctx.p.K,
    |∑ s : Fin ctx.n, stepD ctx r slot s (trajPref ω s) (ω s)| / (ctx.n : ℝ)

/-- **DF §6 / `causal_l1_bound`**: Expected total martingale error across all segments and slots. -/
theorem expected_sum_eSeg_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) :
    ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * (∑ r : Fin (Nseg ctx.p), eSeg ctx ω r) ≤
      (Nseg ctx.p : ℝ) * (Fintype.card (RefSlot ctx.R ctx.p.w ctx.p.K) : ℝ) *
        (2 * (ctx.p.A + ctx.p.J + 3 * ctx.p.C)) / Real.sqrt (ctx.n : ℝ) := by
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  have hB_nn : 0 ≤ 2 * (ctx.p.A + ctx.p.J + 3 * ctx.p.C) := by
    have := ctx.p.A_pos; have := ctx.p.J_nonneg; have := ctx.p.C_pos; positivity
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hper_r : ∀ r : Fin (Nseg ctx.p),
      ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * eSeg ctx ω r ≤
        (Fintype.card (RefSlot ctx.R ctx.p.w ctx.p.K) : ℝ) *
          (2 * (ctx.p.A + ctx.p.J + 3 * ctx.p.C)) / Real.sqrt (ctx.n : ℝ) := by
    intro r
    unfold eSeg
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hper_slot : ∀ slot : RefSlot ctx.R ctx.p.w ctx.p.K,
        ∑ ω : CoupledSpace X Y ctx.n,
            coupledDist ctx ω * (|∑ s : Fin ctx.n, stepD ctx r slot s (trajPref ω s) (ω s)| / (ctx.n : ℝ)) ≤
          2 * (ctx.p.A + ctx.p.J + 3 * ctx.p.C) / Real.sqrt (ctx.n : ℝ) := by
      intro slot
      have hl1 := causal_l1_bound (coupledStepProb ctx) (coupledStepProb_nonneg ctx)
        (coupledStepProb_sum_one ctx) (stepD ctx r slot) (stepD_mean_zero ctx r slot)
        hB_nn (abs_stepD_le ctx r slot)
      have hpull : ∑ ω : CoupledSpace X Y ctx.n,
            coupledDist ctx ω * (|∑ s : Fin ctx.n, stepD ctx r slot s (trajPref ω s) (ω s)| / (ctx.n : ℝ)) =
          (∑ ω : CoupledSpace X Y ctx.n,
            causalProb (coupledStepProb ctx) ω * |∑ s : Fin ctx.n, stepD ctx r slot s (trajPref ω s) (ω s)|) / (ctx.n : ℝ) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro ω _; dsimp [coupledDist]; ring
      rw [hpull]
      calc _ ≤ (2 * (ctx.p.A + ctx.p.J + 3 * ctx.p.C) * Real.sqrt (ctx.n : ℝ)) / (ctx.n : ℝ) :=
            div_le_div_of_nonneg_right hl1 hn_pos.le
        _ = 2 * (ctx.p.A + ctx.p.J + 3 * ctx.p.C) / Real.sqrt (ctx.n : ℝ) := by
            have hrt : Real.sqrt (ctx.n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            rw [div_eq_div_iff hn_pos.ne' hrt, mul_assoc, Real.mul_self_sqrt hn_pos.le]
    calc _ ≤ ∑ _slot : RefSlot ctx.R ctx.p.w ctx.p.K,
            2 * (ctx.p.A + ctx.p.J + 3 * ctx.p.C) / Real.sqrt (ctx.n : ℝ) :=
          Finset.sum_le_sum (fun slot _ => hper_slot slot)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ ≤ ∑ _r : Fin (Nseg ctx.p),
          (Fintype.card (RefSlot ctx.R ctx.p.w ctx.p.K) : ℝ) *
            (2 * (ctx.p.A + ctx.p.J + 3 * ctx.p.C)) / Real.sqrt (ctx.n : ℝ) :=
        Finset.sum_le_sum (fun r _ => hper_r r)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Monotonicity of `completedSegs` along `runPrefix`. -/
lemma runPrefix_completedSegs_mono {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    ∀ (s₁ s₂ : ℕ) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ ctx.n),
      (runPrefix ctx s₁ (h12.trans h2) (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 (h12.trans h2)⟩)).completedSegs ≤
        (runPrefix ctx s₂ h2 (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 h2⟩)).completedSegs := by
  intro s₁ s₂ h12 h2
  induction h12 with
  | refl => exact le_rfl
  | @step m h1m ih =>
    refine (ih (Nat.le_of_succ_le h2)).trans ?_
    set sim := runPrefix ctx m (Nat.le_of_succ_le h2) (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 (Nat.le_of_succ_le h2)⟩)
    change sim.completedSegs ≤ (stepSimState ctx (Nat.lt_of_succ_le h2) sim (ω ⟨m, h2⟩)).completedSegs
    cases hph : sim.phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt (Nat.lt_of_succ_le h2) hs_eq)
    | finishedEarly _ _ _ _ =>
      rw [stepSimState_eq_early ctx (Nat.lt_of_succ_le h2) sim (ω ⟨m, h2⟩) hph]
      exact le_rfl
    | running _ seg =>
      rw [stepSimState_eq_running ctx (Nat.lt_of_succ_le h2) sim (ω ⟨m, h2⟩) hph]
      dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]
      have hc := sim.completedSegs_eq_of_running hph
      split_ifs <;> omega

lemma stepD_eq_of_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K)
    (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y)
    {hs_lt : s.1 < ctx.n}
    {seg : SegData ctx s.1 s.2.le (runPrefix ctx s.1 s.2.le pref).st
      (runPrefix ctx s.1 s.2.le pref).j (runPrefix ctx s.1 s.2.le pref).hj
      (runPrefix ctx s.1 s.2.le pref).yPref}
    (hph : (runPrefix ctx s.1 s.2.le pref).phase = .running hs_lt seg) :
    stepD ctx r slot s pref e =
      if seg.segIdx = r.1 then
        (evalStep ctx hs_lt (runPrefix ctx s.1 s.2.le pref).strat seg).stepX slot e -
        (evalStep ctx hs_lt (runPrefix ctx s.1 s.2.le pref).strat seg).stepMu slot
      else 0 := by
  unfold stepD; dsimp only; rw [hph]

lemma stepD_eq_zero_of_finishedEarly {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K)
    (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y)
    {st_t : TrackA.GameState ctx.p.K}
    {m : MatchState ctx.p ctx.n ctx.M ctx.T st_t
      (realWeights ctx (runPrefix ctx s.1 s.2.le pref).j
        ((runPrefix ctx s.1 s.2.le pref).hj.trans s.2.le) (runPrefix ctx s.1 s.2.le pref).yPref)}
    {hD : 10 * ctx.p.C ≤ m.maxCost}
    {hcore : hasActiveCore ctx.p.C (runPrefix ctx s.1 s.2.le pref).st → hasActiveCore ctx.p.C st_t}
    (hph : (runPrefix ctx s.1 s.2.le pref).phase = .finishedEarly st_t m hD hcore) :
    stepD ctx r slot s pref e = 0 := by
  unfold stepD; dsimp only; rw [hph]

/-- Pathwise identity linking `cumSegErr` and `segDisc` at prefix `s` to prefix sums of `stepD`. -/
lemma runPrefix_cumSegErr_inv {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    ∀ (s : ℕ) (hs : s ≤ ctx.n),
      let sim := runPrefix ctx s hs (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)
      sim.cumSegErr =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (Nseg ctx.p) => r.1 < sim.completedSegs),
          ∑ slot : RefSlot ctx.R ctx.p.w ctx.p.K,
            |∑ u : Fin s, stepD ctx r slot ⟨u.1, lt_of_lt_of_le u.2 hs⟩
                (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)| / (ctx.n : ℝ) ∧
      (∀ (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K),
        sim.completedSegs < r.1 →
          ∑ u : Fin s, stepD ctx r slot ⟨u.1, lt_of_lt_of_le u.2 hs⟩
            (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) = 0) ∧
      (∀ hs_lt seg, sim.phase = .running hs_lt seg →
         ∀ slot : RefSlot ctx.R ctx.p.w ctx.p.K,
           seg.segDisc slot =
             (∑ u : Fin s, stepD ctx ⟨seg.segIdx, seg.hsegIdx⟩ slot ⟨u.1, lt_of_lt_of_le u.2 hs⟩
                (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)) / (ctx.n : ℝ))
  | 0, _ => by
    refine ⟨by simp [runPrefix, initSimState], fun _ _ _ => by simp, ?_⟩
    intro hs_lt seg hph slot
    dsimp only [runPrefix, initSimState] at hph
    cases hph; simp [startFreshSegData]
  | s + 1, hs => by
    classical
    have hs_lt : s < ctx.n := hs
    obtain ⟨ih_err, ih_gt, ih_disc⟩ := runPrefix_cumSegErr_inv ctx ω s hs_lt.le
    set sim := runPrefix ctx s hs_lt.le (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hs_lt.le⟩)
    have hstepD_lt : ∀ (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K),
        r.1 < sim.completedSegs →
        stepD ctx r slot ⟨s, hs_lt⟩ (trajPref ω ⟨s, hs_lt⟩) (ω ⟨s, hs_lt⟩) = 0 := by
      intro r slot hr
      cases hph : sim.phase with
      | running _ seg =>
        have hc : sim.completedSegs = seg.segIdx := sim.completedSegs_eq_of_running hph
        have hne : seg.segIdx ≠ r.1 := by omega
        rw [stepD_eq_of_running ctx r slot ⟨s, hs_lt⟩ (trajPref ω ⟨s, hs_lt⟩) (ω ⟨s, hs_lt⟩) hph]
        simp [hne]
      | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hs_lt hs_eq)
      | finishedEarly _ _ _ _ =>
        exact stepD_eq_zero_of_finishedEarly ctx r slot ⟨s, hs_lt⟩ (trajPref ω ⟨s, hs_lt⟩) (ω ⟨s, hs_lt⟩) hph
    have hstepD_gt : ∀ (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K),
        sim.completedSegs < r.1 →
        stepD ctx r slot ⟨s, hs_lt⟩ (trajPref ω ⟨s, hs_lt⟩) (ω ⟨s, hs_lt⟩) = 0 := by
      intro r slot hr
      cases hph : sim.phase with
      | running _ seg =>
        have hc : sim.completedSegs = seg.segIdx := sim.completedSegs_eq_of_running hph
        have hne : seg.segIdx ≠ r.1 := by omega
        rw [stepD_eq_of_running ctx r slot ⟨s, hs_lt⟩ (trajPref ω ⟨s, hs_lt⟩) (ω ⟨s, hs_lt⟩) hph]
        simp [hne]
      | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hs_lt hs_eq)
      | finishedEarly _ _ _ _ =>
        exact stepD_eq_zero_of_finishedEarly ctx r slot ⟨s, hs_lt⟩ (trajPref ω ⟨s, hs_lt⟩) (ω ⟨s, hs_lt⟩) hph
    have hsum_cast : ∀ (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K),
        (∑ u : Fin (s + 1), stepD ctx r slot ⟨u.1, lt_of_lt_of_le u.2 hs⟩
            (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)) =
        (∑ u : Fin s, stepD ctx r slot ⟨u.1, lt_of_lt_of_le u.2 hs_lt.le⟩
            (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs_lt.le⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs_lt.le⟩)) +
        stepD ctx r slot ⟨s, hs_lt⟩ (trajPref ω ⟨s, hs_lt⟩) (ω ⟨s, hs_lt⟩) := fun r slot =>
      Fin.sum_univ_castSucc _
    have hrun : runPrefix ctx (s + 1) hs (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) =
        stepSimState ctx hs_lt sim (ω ⟨s, hs_lt⟩) := rfl
    dsimp only; rw [hrun]
    cases hph : sim.phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hs_lt hs_eq)
    | finishedEarly _ _ _ _ =>
      rw [stepSimState_eq_early ctx hs_lt sim (ω ⟨s, hs_lt⟩) hph]
      refine ⟨?_, ?_, fun _ _ h => False.elim (SimPhase.finishedEarly_ne_running h)⟩
      · change sim.cumSegErr = _
        rw [ih_err]
        apply Finset.sum_congr rfl; intro r hr
        have hlt := (Finset.mem_filter.mp hr).2
        apply Finset.sum_congr rfl; intro slot _
        rw [hsum_cast, hstepD_lt r slot hlt, add_zero]
      · intro r slot hr
        rw [hsum_cast, ih_gt r slot hr, hstepD_gt r slot hr, add_zero]
    | running hs_lt' seg =>
      rw [stepSimState_eq_running ctx hs_lt sim (ω ⟨s, hs_lt⟩) hph]
      have hc : sim.completedSegs = seg.segIdx := sim.completedSegs_eq_of_running hph
      have hdisc : ∀ slot, seg.segDisc slot =
          (∑ u : Fin s, stepD ctx ⟨seg.segIdx, seg.hsegIdx⟩ slot ⟨u.1, lt_of_lt_of_le u.2 hs_lt.le⟩
              (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs_lt.le⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs_lt.le⟩)) / (ctx.n : ℝ) :=
        ih_disc hs_lt' seg hph
      have hstepD_cur : ∀ slot,
          stepD ctx ⟨seg.segIdx, seg.hsegIdx⟩ slot ⟨s, hs_lt⟩ (trajPref ω ⟨s, hs_lt⟩) (ω ⟨s, hs_lt⟩) =
          (evalStep ctx hs_lt sim.strat seg).stepX slot (ω ⟨s, hs_lt⟩) -
            (evalStep ctx hs_lt sim.strat seg).stepMu slot := by
        intro slot
        rw [stepD_eq_of_running ctx ⟨seg.segIdx, seg.hsegIdx⟩ slot ⟨s, hs_lt⟩ (trajPref ω ⟨s, hs_lt⟩) (ω ⟨s, hs_lt⟩) hph]
        simp only [↓reduceIte]; rfl
      have hdisc_post : ∀ slot,
          (stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩)).segDisc' slot =
          (∑ u : Fin (s + 1), stepD ctx ⟨seg.segIdx, seg.hsegIdx⟩ slot ⟨u.1, lt_of_lt_of_le u.2 hs⟩
              (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)) / (ctx.n : ℝ) := by
        intro slot
        rw [(stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩)).hsegDisc'_eq,
          (stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩)).hinfo,
          hdisc slot, hsum_cast, hstepD_cur slot]
        ring
      have herr_post : (stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩)).segErr =
          ∑ slot : RefSlot ctx.R ctx.p.w ctx.p.K,
            |∑ u : Fin (s + 1), stepD ctx ⟨seg.segIdx, seg.hsegIdx⟩ slot ⟨u.1, lt_of_lt_of_le u.2 hs⟩
                (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)| / (ctx.n : ℝ) := by
        rw [(stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩)).hsegErr_eq]
        have hna : |(ctx.n : ℝ)| = (ctx.n : ℝ) := abs_of_pos (Nat.cast_pos.mpr ctx.hLN.hn)
        apply Finset.sum_congr rfl; intro slot _
        rw [hdisc_post slot, abs_div, hna]
      have hfilt_succ : Finset.univ.filter (fun r : Fin (Nseg ctx.p) => r.1 < seg.segIdx + 1) =
          insert ⟨seg.segIdx, seg.hsegIdx⟩ (Finset.univ.filter (fun r : Fin (Nseg ctx.p) => r.1 < sim.completedSegs)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, hc]
        omega
      have hnot_mem : (⟨seg.segIdx, seg.hsegIdx⟩ : Fin (Nseg ctx.p)) ∉
          Finset.univ.filter (fun r : Fin (Nseg ctx.p) => r.1 < sim.completedSegs) := by
        simp [hc]
      have herr_add : sim.cumSegErr + (stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩)).segErr =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (Nseg ctx.p) => r.1 < seg.segIdx + 1),
            ∑ slot : RefSlot ctx.R ctx.p.w ctx.p.K,
              |∑ u : Fin (s + 1), stepD ctx r slot ⟨u.1, lt_of_lt_of_le u.2 hs⟩
                  (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)| / (ctx.n : ℝ) := by
        rw [hfilt_succ, Finset.sum_insert hnot_mem, ih_err, herr_post, add_comm]
        congr 1
        apply Finset.sum_congr rfl; intro r hr
        have hlt := (Finset.mem_filter.mp hr).2
        apply Finset.sum_congr rfl; intro slot _
        rw [hsum_cast, hstepD_lt r slot hlt, add_zero]
      have hgt_succ : ∀ (r : Fin (Nseg ctx.p)) (slot : RefSlot ctx.R ctx.p.w ctx.p.K),
          seg.segIdx + 1 < r.1 →
          ∑ u : Fin (s + 1), stepD ctx r slot ⟨u.1, lt_of_lt_of_le u.2 hs⟩
            (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) = 0 := by
        intro r slot hr
        have hr' : sim.completedSegs < r.1 := by omega
        rw [hsum_cast, ih_gt r slot hr', hstepD_gt r slot hr', add_zero]
      by_cases hend : segShouldEnd (stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩))
      · have hcs : (stepSimStateRunning ctx hs_lt sim (ω ⟨s, hs_lt⟩) seg hph).completedSegs = seg.segIdx + 1 := by
          dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
        have hce : (stepSimStateRunning ctx hs_lt sim (ω ⟨s, hs_lt⟩) seg hph).cumSegErr =
            sim.cumSegErr + (stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩)).segErr := by
          dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [hcs, hce]; exact herr_add
        · rw [hcs]; exact hgt_succ
        · intro hs_lt1 seg1 hph1 slot
          obtain ⟨hidx_eq, hdisc_eq⟩ := stepSimStateRunningOfPost_phase_end_disc ctx hs_lt sim (ω ⟨s, hs_lt⟩) seg hph
            (stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩)) hend hph1 slot
          have hns_lt : seg.segIdx + 1 < Nseg ctx.p := hidx_eq ▸ seg1.hsegIdx
          have hzero_new : ∑ u : Fin (s + 1), stepD ctx ⟨seg.segIdx + 1, hns_lt⟩ slot ⟨u.1, lt_of_lt_of_le u.2 hs⟩
              (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) = 0 := by
            have hr' : sim.completedSegs < seg.segIdx + 1 := by omega
            rw [hsum_cast, ih_gt ⟨seg.segIdx + 1, hns_lt⟩ slot hr',
              hstepD_gt ⟨seg.segIdx + 1, hns_lt⟩ slot hr', add_zero]
          have hidx : (⟨seg1.segIdx, seg1.hsegIdx⟩ : Fin (Nseg ctx.p)) = ⟨seg.segIdx + 1, hns_lt⟩ :=
            Fin.ext hidx_eq
          rw [hdisc_eq, hidx, hzero_new, zero_div]
      · have hcs : (stepSimStateRunning ctx hs_lt sim (ω ⟨s, hs_lt⟩) seg hph).completedSegs = sim.completedSegs := by
          dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
        have hce : (stepSimStateRunning ctx hs_lt sim (ω ⟨s, hs_lt⟩) seg hph).cumSegErr = sim.cumSegErr := by
          dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]; simp only [hend, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [hcs, hce, ih_err]
          apply Finset.sum_congr rfl; intro r hr
          have hlt := (Finset.mem_filter.mp hr).2
          apply Finset.sum_congr rfl; intro slot _
          rw [hsum_cast, hstepD_lt r slot hlt, add_zero]
        · rw [hcs]
          intro r slot hr
          rw [hsum_cast, ih_gt r slot hr, hstepD_gt r slot hr, add_zero]
        · intro hs_lt1 seg1 hph1 slot
          obtain ⟨hidx_eq, hdisc_eq⟩ := stepSimStateRunningOfPost_phase_cont_disc ctx hs_lt sim (ω ⟨s, hs_lt⟩) seg hph
            (stepSegPost ctx hs_lt sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs_lt⟩)) hend hph1 slot
          have hidx : (⟨seg1.segIdx, seg1.hsegIdx⟩ : Fin (Nseg ctx.p)) = ⟨seg.segIdx, seg.hsegIdx⟩ :=
            Fin.ext hidx_eq
          rw [hdisc_eq, hidx]
          exact hdisc_post slot

/-- Pathwise bound `(finalState ctx ω).cumSegErr ≤ ∑ r, eSeg ctx ω r`. -/
theorem finalState_cumSegErr_le_sum_eSeg {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    (finalState ctx ω).cumSegErr ≤ ∑ r : Fin (Nseg ctx.p), eSeg ctx ω r := by
  have hinv := (runPrefix_cumSegErr_inv ctx ω ctx.n le_rfl).1
  change (finalState ctx ω).cumSegErr =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (Nseg ctx.p) => r.1 < (finalState ctx ω).completedSegs),
        eSeg ctx ω r at hinv
  rw [hinv]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun r _ _ => Finset.sum_nonneg (fun slot _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))

/-- Expected total segment martingale error `E[cumSegErr] ≤ N_seg * |RefSlot| * 2(A + J + 3C) / √n`. -/
theorem expected_cumSegErr_le {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) :
    ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * (finalState ctx ω).cumSegErr ≤
      (Nseg ctx.p : ℝ) * (Fintype.card (RefSlot ctx.R ctx.p.w ctx.p.K) : ℝ) *
        (2 * (ctx.p.A + ctx.p.J + 3 * ctx.p.C)) / Real.sqrt (ctx.n : ℝ) :=
  (Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
    (finalState_cumSegErr_le_sum_eSeg ctx ω) ((coupledDist ctx).nonneg ω))).trans
    (expected_sum_eSeg_le ctx)

/-- Per-step conditional pause probability `(1 - p_s) / n` (0 after early termination). -/
noncomputable def stepOneSubPGo {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) : ℝ :=
  let sim := runPrefix ctx s.1 s.2.le pref
  match sim.phase with
  | .running hs_lt seg => (1 / (ctx.n : ℝ)) * (1 - (evalStep ctx hs_lt sim.strat seg).pGo)
  | _ => 0

/-- Per-step realized pause indicator `1_{pause} / n` (0 after early termination). -/
noncomputable def stepIsPause {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y) : ℝ :=
  let sim := runPrefix ctx s.1 s.2.le pref
  match sim.phase with
  | .running hs_lt seg => if (evalStep ctx hs_lt sim.strat seg).isJoint e = true then 0 else 1 / (ctx.n : ℝ)
  | _ => 0

lemma stepOneSubPGo_eq_of_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y)
    {hs_lt : s.1 < ctx.n}
    {seg : SegData ctx s.1 s.2.le (runPrefix ctx s.1 s.2.le pref).st
      (runPrefix ctx s.1 s.2.le pref).j (runPrefix ctx s.1 s.2.le pref).hj
      (runPrefix ctx s.1 s.2.le pref).yPref}
    (hph : (runPrefix ctx s.1 s.2.le pref).phase = .running hs_lt seg) :
    stepOneSubPGo ctx s pref = (1 / (ctx.n : ℝ)) * (1 - (evalStep ctx hs_lt (runPrefix ctx s.1 s.2.le pref).strat seg).pGo) := by
  unfold stepOneSubPGo; dsimp only; rw [hph]

lemma stepOneSubPGo_eq_zero_of_finishedEarly {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y)
    {st_t : TrackA.GameState ctx.p.K}
    {m : MatchState ctx.p ctx.n ctx.M ctx.T st_t
      (realWeights ctx (runPrefix ctx s.1 s.2.le pref).j
        ((runPrefix ctx s.1 s.2.le pref).hj.trans s.2.le) (runPrefix ctx s.1 s.2.le pref).yPref)}
    {hD : 10 * ctx.p.C ≤ m.maxCost}
    {hcore : hasActiveCore ctx.p.C (runPrefix ctx s.1 s.2.le pref).st → hasActiveCore ctx.p.C st_t}
    (hph : (runPrefix ctx s.1 s.2.le pref).phase = .finishedEarly st_t m hD hcore) :
    stepOneSubPGo ctx s pref = 0 := by
  unfold stepOneSubPGo; dsimp only; rw [hph]

lemma stepIsPause_eq_of_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y)
    {hs_lt : s.1 < ctx.n}
    {seg : SegData ctx s.1 s.2.le (runPrefix ctx s.1 s.2.le pref).st
      (runPrefix ctx s.1 s.2.le pref).j (runPrefix ctx s.1 s.2.le pref).hj
      (runPrefix ctx s.1 s.2.le pref).yPref}
    (hph : (runPrefix ctx s.1 s.2.le pref).phase = .running hs_lt seg) :
    stepIsPause ctx s pref e =
      if (evalStep ctx hs_lt (runPrefix ctx s.1 s.2.le pref).strat seg).isJoint e = true then 0 else 1 / (ctx.n : ℝ) := by
  unfold stepIsPause; dsimp only; rw [hph]

lemma stepIsPause_eq_zero_of_finishedEarly {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y)
    {st_t : TrackA.GameState ctx.p.K}
    {m : MatchState ctx.p ctx.n ctx.M ctx.T st_t
      (realWeights ctx (runPrefix ctx s.1 s.2.le pref).j
        ((runPrefix ctx s.1 s.2.le pref).hj.trans s.2.le) (runPrefix ctx s.1 s.2.le pref).yPref)}
    {hD : 10 * ctx.p.C ≤ m.maxCost}
    {hcore : hasActiveCore ctx.p.C (runPrefix ctx s.1 s.2.le pref).st → hasActiveCore ctx.p.C st_t}
    (hph : (runPrefix ctx s.1 s.2.le pref).phase = .finishedEarly st_t m hD hcore) :
    stepIsPause ctx s pref e = 0 := by
  unfold stepIsPause; dsimp only; rw [hph]

lemma runPrefix_cumOneSubPGo_eq {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    ∀ (s : ℕ) (hs : s ≤ ctx.n),
      (runPrefix ctx s hs (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)).cumOneSubPGo =
        ∑ u : Fin s, stepOneSubPGo ctx ⟨u.1, lt_of_lt_of_le u.2 hs⟩
          (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)
  | 0, _ => by simp [runPrefix, initSimState]
  | s + 1, hs => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← runPrefix_cumOneSubPGo_eq ctx ω s (Nat.le_of_succ_le hs)]
    set sim := runPrefix ctx s (Nat.le_of_succ_le hs) (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 (Nat.le_of_succ_le hs)⟩)
    change (stepSimState ctx hs sim (ω ⟨s, hs⟩)).cumOneSubPGo =
      sim.cumOneSubPGo + stepOneSubPGo ctx ⟨s, hs⟩ (trajPref ω ⟨s, hs⟩)
    cases hph : sim.phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hs hs_eq)
    | finishedEarly _ _ _ _ =>
      rw [stepOneSubPGo_eq_zero_of_finishedEarly ctx ⟨s, hs⟩ (trajPref ω ⟨s, hs⟩) hph,
        stepSimState_eq_early ctx hs sim (ω ⟨s, hs⟩) hph]
      simp [stepSimStateEarly]
    | running _ seg =>
      rw [stepOneSubPGo_eq_of_running ctx ⟨s, hs⟩ (trajPref ω ⟨s, hs⟩) hph,
        stepSimState_eq_running ctx hs sim (ω ⟨s, hs⟩) hph]
      dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]
      rw [(stepSegPost ctx hs sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs⟩)).hinfo]
      rfl

lemma runPrefix_cumPause_div_eq {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    ∀ (s : ℕ) (hs : s ≤ ctx.n),
      ((runPrefix ctx s hs (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)).cumPause : ℝ) / (ctx.n : ℝ) =
        ∑ u : Fin s, stepIsPause ctx ⟨u.1, lt_of_lt_of_le u.2 hs⟩
          (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)
  | 0, _ => by simp [runPrefix, initSimState]
  | s + 1, hs => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← runPrefix_cumPause_div_eq ctx ω s (Nat.le_of_succ_le hs)]
    set sim := runPrefix ctx s (Nat.le_of_succ_le hs) (trajPref ω ⟨s, hs⟩)
    change ((stepSimState ctx hs sim (ω ⟨s, hs⟩)).cumPause : ℝ) / (ctx.n : ℝ) =
      (sim.cumPause : ℝ) / (ctx.n : ℝ) + stepIsPause ctx ⟨s, hs⟩ (trajPref ω ⟨s, hs⟩) (ω ⟨s, hs⟩)
    cases hph : sim.phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hs hs_eq)
    | finishedEarly _ _ _ _ =>
      rw [stepIsPause_eq_zero_of_finishedEarly ctx ⟨s, hs⟩ (trajPref ω ⟨s, hs⟩) (ω ⟨s, hs⟩) hph,
        stepSimState_eq_early ctx hs sim (ω ⟨s, hs⟩) hph]
      simp [stepSimStateEarly]
    | running _ seg =>
      rw [stepIsPause_eq_of_running ctx ⟨s, hs⟩ (trajPref ω ⟨s, hs⟩) (ω ⟨s, hs⟩) hph,
        stepSimState_eq_running ctx hs sim (ω ⟨s, hs⟩) hph]
      dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]
      rw [(stepSegPost ctx hs sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs⟩)).hinfo]
      set b := (evalStep ctx hs sim.strat seg).isJoint (ω ⟨s, hs⟩)
      change ((sim.cumPause + if b = true then 0 else 1 : ℕ) : ℝ) / (ctx.n : ℝ) =
        (sim.cumPause : ℝ) / (ctx.n : ℝ) + if b = true then 0 else 1 / (ctx.n : ℝ)
      cases b <;> simp [add_div]

lemma stepIsPause_expect_eq {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) :
    ∑ e : X × Option Y, coupledStepProb ctx s pref e * stepIsPause ctx s pref e =
      stepOneSubPGo ctx s pref := by
  dsimp only [coupledStepProb, stepIsPause, stepOneSubPGo]
  cases hph : (runPrefix ctx s.1 s.2.le pref).phase with
  | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt s.2 hs_eq)
  | finishedEarly _ _ _ _ => simp
  | running hs_lt seg =>
    set info := evalStep ctx hs_lt (runPrefix ctx s.1 s.2.le pref).strat seg
    have hδ_le_t2 : info.δ ≤ ctx.p.t ^ 2 := by
      dsimp only [info, evalStep]; split_ifs
      · exact le_rfl
      · unfold TrackBParams.ξ; exact ctx.p.pow_le_pow_of_ge (by omega)
    have hδ_third : info.δ ≤ 1 / 3 := hδ_le_t2.trans (by have := ctx.p.t_le_inv_100; nlinarith [ctx.p.ht_pos])
    have hsp := expect_coupledStep_split info.piHid info.QOf info.allow hδ_third
      (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    dsimp only at hsp
    have hsum1 : ∑ a : X, info.piHid a * (1 : ℝ) = 1 := by simp [info.piHid.sum_eq_one]
    have hsub_eq : (∑ e : X × Option Y, info.stepProb e *
        (if info.isJoint e = true then (0 : ℝ) else 1)) = 1 - info.pGo := by
      have hrew : ∀ e : X × Option Y,
          (if info.isJoint e = true then (0 : ℝ) else 1) =
          1 - match e.2 with | some _ => if info.isJoint e = true then 1 else 0 | none => 0 := by
        intro e; rcases e with ⟨a, oy⟩; cases oy with
        | none => have hnj : info.isJoint (a, none) ≠ true := by dsimp [info, evalStep]; simp
                  simp [hnj]
        | some y => split_ifs <;> ring
      simp_rw [hrew]
      change ∑ e : X × Option Y, coupledStepProbOf info.piHid info.go info.Qs' e * _ = _
      have hsp' : (∑ e : X × Option Y, coupledStepProbOf info.piHid info.go info.Qs' e *
          (1 - match e.2 with | some _ => if info.isJoint e = true then 1 else 0 | none => 0)) =
          1 - (if _hp : 0 < info.pGo then info.pGo * 1 else 0) := by
        refine hsp.trans ?_
        rw [hsum1]; congr 1
        by_cases hp : 0 < info.pGo
        · have hp' : 0 < goProb info.piHid (fun a => decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ)) := hp
          simp only [hp, hp', ↓reduceDIte]
          change info.pGo * _ = info.pGo * 1
          congr 1; simp [(condQbar _ _ _ hp').sum_eq_one]
        · have hp' : ¬ (0 < goProb info.piHid (fun a => decide (∑ y ∈ info.allowᶜ, info.QOf a y ≤ info.δ))) := hp
          simp only [hp, hp', ↓reduceDIte]
      rw [hsp']
      split_ifs with hp
      · ring
      · have hp0 : info.pGo = 0 := le_antisymm (not_lt.mp hp) (goProb_nonneg _ _)
        linarith
    have hscale : (∑ e : X × Option Y, info.stepProb e *
        if info.isJoint e = true then (0 : ℝ) else 1 / (ctx.n : ℝ)) =
        (1 / (ctx.n : ℝ)) * ∑ e : X × Option Y, info.stepProb e *
          if info.isJoint e = true then (0 : ℝ) else 1 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
    rw [hscale, hsub_eq]

/-- Exact pause expectation identity: `E[(1/n) ∑_{s < τ} (1 - p_s)] = E[cumPause / n]`. -/
theorem expected_cumOneSubPGo_eq_pauseFrac {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) :
    ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * (finalState ctx ω).cumOneSubPGo =
      ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * (((finalState ctx ω).cumPause : ℝ) / (ctx.n : ℝ)) := by
  have hL : ∀ ω, (finalState ctx ω).cumOneSubPGo = ∑ s : Fin ctx.n, stepOneSubPGo ctx s (trajPref ω s) :=
    fun ω => runPrefix_cumOneSubPGo_eq ctx ω ctx.n le_rfl
  have hR : ∀ ω, ((finalState ctx ω).cumPause : ℝ) / (ctx.n : ℝ) =
      ∑ s : Fin ctx.n, stepIsPause ctx s (trajPref ω s) (ω s) :=
    fun ω => runPrefix_cumPause_div_eq ctx ω ctx.n le_rfl
  simp_rw [hL, hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  symm; rw [Finset.sum_comm]; symm
  apply Finset.sum_congr rfl; intro s _
  have h1 := causal_expect_prefix (coupledStepProb ctx) (coupledStepProb_sum_one ctx) s.1 s.2.le
    (fun pref => stepOneSubPGo ctx s pref)
  have h2 := causal_expect_prefix (coupledStepProb ctx) (coupledStepProb_sum_one ctx) (s.1 + 1) s.2
    (fun p => stepIsPause ctx s (fun u => p u.castSucc) (p (Fin.last s.1)))
  change ∑ ω, causalProb (coupledStepProb ctx) ω * stepOneSubPGo ctx s (trajPref ω s) =
    ∑ ω, causalProb (coupledStepProb ctx) ω * stepIsPause ctx s (trajPref ω s) (ω s)
  rw [show (∑ ω, causalProb (coupledStepProb ctx) ω * stepOneSubPGo ctx s (trajPref ω s)) =
      ∑ p : Fin s.1 → X × Option Y,
        causalProb (fun u : Fin s.1 => coupledStepProb ctx ⟨u.1, lt_of_lt_of_le u.2 s.2.le⟩) p *
          stepOneSubPGo ctx s p from h1]
  rw [show (∑ ω, causalProb (coupledStepProb ctx) ω * stepIsPause ctx s (trajPref ω s) (ω s)) =
      ∑ p : Fin (s.1 + 1) → X × Option Y,
        causalProb (fun u : Fin (s.1 + 1) => coupledStepProb ctx ⟨u.1, lt_of_lt_of_le u.2 s.2⟩) p *
          stepIsPause ctx s (fun u => p u.castSucc) (p (Fin.last s.1)) from h2]
  let e : (Fin (s.1 + 1) → X × Option Y) ≃ (Fin s.1 → X × Option Y) × (X × Option Y) :=
    { toFun := fun p => (fun u => p u.castSucc, p (Fin.last s.1))
      invFun := fun q => snocSeq q.1 q.2
      left_inv := fun p => by
        funext i; refine Fin.lastCases ?_ ?_ i
        · exact snocSeq_last _ _
        · intro u; exact snocSeq_castSucc _ _ u
      right_inv := fun ⟨p, a⟩ =>
        Prod.ext (funext (snocSeq_castSucc p a)) (snocSeq_last p a) }
  symm
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  dsimp only [e, Equiv.coe_fn_symm_mk]
  apply Finset.sum_congr rfl; intro p _
  have hterm : ∀ a : X × Option Y,
      causalProb (fun u : Fin (s.1 + 1) => coupledStepProb ctx ⟨u.1, lt_of_lt_of_le u.2 s.2⟩) (snocSeq p a) *
        stepIsPause ctx s (fun u => snocSeq p a u.castSucc) (snocSeq p a (Fin.last s.1)) =
      causalProb (fun u : Fin s.1 => coupledStepProb ctx ⟨u.1, lt_of_lt_of_le u.2 s.2.le⟩) p *
        (coupledStepProb ctx s p a * stepIsPause ctx s p a) := by
    intro a
    have hcp : causalProb (fun u : Fin (s.1 + 1) => coupledStepProb ctx ⟨u.1, lt_of_lt_of_le u.2 s.2⟩) (snocSeq p a) =
        causalProb (fun u : Fin s.1 => coupledStepProb ctx ⟨u.1, lt_of_lt_of_le u.2 s.2.le⟩) p *
          coupledStepProb ctx s p a := by
      unfold causalProb; rw [Fin.prod_univ_castSucc]; congr 1
      · apply Finset.prod_congr rfl; intro u _
        have h1' : snocSeq p a u.castSucc = p u := snocSeq_castSucc p a u
        have h2' : trajPref (snocSeq p a) u.castSucc = trajPref p u := by
          funext v; exact snocSeq_castSucc p a ⟨v.1, lt_trans v.2 u.2⟩
        rw [h1', h2']; rfl
      · have h3' : trajPref (snocSeq p a) (Fin.last s.1) = p := by
          funext v; exact snocSeq_castSucc p a v
        rw [h3', snocSeq_last]; rfl
    have hp1 : (fun u : Fin s.1 => snocSeq p a u.castSucc) = p := funext (snocSeq_castSucc p a)
    rw [hcp, hp1, snocSeq_last]; ring
  simp_rw [hterm, ← Finset.mul_sum, stepIsPause_expect_eq ctx s p]

/-! ### 9. `CondKey` Data-Processing Entropy Lower Bound (`expected_cumRealEnt_le_entropy`) -/

/-- Whether virtual step `s` with prefix `pref` and outcome `e` is a real-clock joint step. -/
noncomputable def stepIsJointAt {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y) : Bool :=
  let sim := runPrefix ctx s.1 s.2.le pref
  match sim.phase with
  | .running hs_lt seg => (evalStep ctx hs_lt sim.strat seg).isJoint e
  | _ => false

/-- Conditional output distribution `Qbar` at virtual step `s` after prefix `pref`. -/
noncomputable def QbarAt {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) : Simplex Y :=
  let sim := runPrefix ctx s.1 s.2.le pref
  match sim.phase with
  | .running hs_lt seg => (evalStep ctx hs_lt sim.strat seg).Qbar
  | _ => Simplex.uniform

lemma stepIsJointAt_eq_of_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y)
    {hs_lt : s.1 < ctx.n}
    {seg : SegData ctx s.1 s.2.le (runPrefix ctx s.1 s.2.le pref).st
      (runPrefix ctx s.1 s.2.le pref).j (runPrefix ctx s.1 s.2.le pref).hj
      (runPrefix ctx s.1 s.2.le pref).yPref}
    (hph : (runPrefix ctx s.1 s.2.le pref).phase = .running hs_lt seg) :
    stepIsJointAt ctx s pref e = (evalStep ctx hs_lt (runPrefix ctx s.1 s.2.le pref).strat seg).isJoint e := by
  unfold stepIsJointAt; dsimp only; rw [hph]

lemma stepIsJointAt_eq_false_of_finishedEarly {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y) (e : X × Option Y)
    {st_t : TrackA.GameState ctx.p.K}
    {m : MatchState ctx.p ctx.n ctx.M ctx.T st_t
      (realWeights ctx (runPrefix ctx s.1 s.2.le pref).j
        ((runPrefix ctx s.1 s.2.le pref).hj.trans s.2.le) (runPrefix ctx s.1 s.2.le pref).yPref)}
    {hD : 10 * ctx.p.C ≤ m.maxCost}
    {hcore : hasActiveCore ctx.p.C (runPrefix ctx s.1 s.2.le pref).st → hasActiveCore ctx.p.C st_t}
    (hph : (runPrefix ctx s.1 s.2.le pref).phase = .finishedEarly st_t m hD hcore) :
    stepIsJointAt ctx s pref e = false := by
  unfold stepIsJointAt; dsimp only; rw [hph]

lemma QbarAt_eq_of_running {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (s : Fin ctx.n) (pref : Fin s.1 → X × Option Y)
    {hs_lt : s.1 < ctx.n}
    {seg : SegData ctx s.1 s.2.le (runPrefix ctx s.1 s.2.le pref).st
      (runPrefix ctx s.1 s.2.le pref).j (runPrefix ctx s.1 s.2.le pref).hj
      (runPrefix ctx s.1 s.2.le pref).yPref}
    (hph : (runPrefix ctx s.1 s.2.le pref).phase = .running hs_lt seg) :
    QbarAt ctx s pref = (evalStep ctx hs_lt (runPrefix ctx s.1 s.2.le pref).strat seg).Qbar := by
  unfold QbarAt; dsimp only; rw [hph]

lemma runPrefix_j_step {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) (s : Fin ctx.n) :
    (runPrefix ctx (s.1 + 1) s.2 (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 s.2⟩)).j =
      (runPrefix ctx s.1 s.2.le (trajPref ω s)).j +
        if stepIsJointAt ctx s (trajPref ω s) (ω s) = true then 1 else 0 := by
  set sim := runPrefix ctx s.1 s.2.le (trajPref ω s)
  change (stepSimState ctx s.2 sim (ω s)).j = sim.j + if stepIsJointAt ctx s (trajPref ω s) (ω s) = true then 1 else 0
  cases hph : sim.phase with
  | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt s.2 hs_eq)
  | finishedEarly _ _ _ _ =>
    rw [stepIsJointAt_eq_false_of_finishedEarly ctx s (trajPref ω s) (ω s) hph,
      stepSimState_eq_early ctx s.2 sim (ω s) hph]
    simp [stepSimStateEarly]
  | running hs_lt' seg =>
    rw [stepIsJointAt_eq_of_running ctx s (trajPref ω s) (ω s) hph,
      stepSimState_eq_running ctx s.2 sim (ω s) hph]
    dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]
    rw [(stepSegPost ctx s.2 sim.hrate sim.hupper sim.strat seg (ω s)).hj'_eq,
      (stepSegPost ctx s.2 sim.hrate sim.hupper sim.strat seg (ω s)).hinfo]
    have hev : evalStep ctx s.2 sim.strat seg =
        evalStep ctx hs_lt' (runPrefix ctx s.1 s.2.le (trajPref ω s)).strat seg := rfl
    rw [hev]
    rcases hω : ω s with ⟨a, oy⟩
    cases oy with
    | none =>
      have hnj : (evalStep ctx hs_lt' (runPrefix ctx s.1 s.2.le (trajPref ω s)).strat seg).isJoint (a, none) = false := rfl
      unfold nextJOf; dsimp only; simp [hnj]
    | some y => unfold nextJOf; dsimp only; split_ifs <;> rfl

lemma runPrefix_j_mono {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    ∀ (s₁ s₂ : ℕ) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ ctx.n),
      (runPrefix ctx s₁ (h12.trans h2) (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 (h12.trans h2)⟩)).j ≤
        (runPrefix ctx s₂ h2 (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 h2⟩)).j := by
  intro s₁ s₂ h12 h2
  induction h12 with
  | refl => exact le_rfl
  | @step m h1m ih =>
    have hstep := runPrefix_j_step ctx ω ⟨m, h2⟩
    have hih := ih (Nat.le_of_succ_le h2)
    have hle : (runPrefix ctx m (Nat.le_of_succ_le h2) (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 (Nat.le_of_succ_le h2)⟩)).j ≤
        (runPrefix ctx (m + 1) h2 (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 h2⟩)).j := by
      have hs : (runPrefix ctx (m + 1) h2 (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 h2⟩)).j =
          (runPrefix ctx m (Nat.le_of_succ_le h2) (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 (Nat.le_of_succ_le h2)⟩)).j +
            if stepIsJointAt ctx ⟨m, h2⟩ (trajPref ω ⟨m, h2⟩) (ω ⟨m, h2⟩) = true then 1 else 0 := hstep
      omega
    exact hih.trans hle

lemma runPrefix_yPref_prefix {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    ∀ (s₁ s₂ : ℕ) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ ctx.n)
      (r : Fin (runPrefix ctx s₁ (h12.trans h2) (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 (h12.trans h2)⟩)).j),
      (runPrefix ctx s₂ h2 (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 h2⟩)).yPref
          ⟨r.1, lt_of_lt_of_le r.2 (runPrefix_j_mono ctx ω s₁ s₂ h12 h2)⟩ =
        (runPrefix ctx s₁ (h12.trans h2) (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 (h12.trans h2)⟩)).yPref r := by
  intro s₁ s₂ h12 h2
  induction h12 with
  | refl => intro r; rfl
  | @step m h1m ih =>
    intro r
    have h1 := ih (Nat.le_of_succ_le h2) r
    set sim := runPrefix ctx m (Nat.le_of_succ_le h2) (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 (Nat.le_of_succ_le h2)⟩)
    have hstep_pref : ∀ (r' : Fin sim.j),
        (stepSimState ctx h2 sim (ω ⟨m, h2⟩)).yPref
            ⟨r'.1, lt_of_lt_of_le r'.2 (runPrefix_j_mono ctx ω m (m + 1) (Nat.le_succ m) h2)⟩ =
          sim.yPref r' := by
      intro r'
      have hlt' : r'.1 < (stepSimState ctx h2 sim (ω ⟨m, h2⟩)).j :=
        lt_of_lt_of_le r'.2 (runPrefix_j_mono ctx ω m (m + 1) (Nat.le_succ m) h2)
      change (stepSimState ctx h2 sim (ω ⟨m, h2⟩)).yPref ⟨r'.1, hlt'⟩ = sim.yPref r'
      cases hph : sim.phase with
      | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt h2 hs_eq)
      | finishedEarly _ _ _ _ =>
        revert hlt'
        rw [stepSimState_eq_early ctx h2 sim (ω ⟨m, h2⟩) hph]
        intro _; rfl
      | running _ seg =>
        revert hlt'
        rw [stepSimState_eq_running ctx h2 sim (ω ⟨m, h2⟩) hph]
        intro _
        exact (stepSegPost ctx h2 sim.hrate sim.hupper sim.strat seg (ω ⟨m, h2⟩)).hyPref_prev r'
    exact (hstep_pref ⟨r.1, lt_of_lt_of_le r.2 (runPrefix_j_mono ctx ω s₁ m h1m (Nat.le_of_succ_le h2))⟩).trans h1

lemma realOutSeq_eq_runPrefix_yPref {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    {s : ℕ} (hs : s ≤ ctx.n)
    (r : Fin (runPrefix ctx s hs (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)).j) :
    realOutSeq ctx ω ⟨r.1, lt_of_lt_of_le r.2 ((runPrefix ctx s hs _).hj.trans hs)⟩ =
      (runPrefix ctx s hs (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)).yPref r := by
  have hpad := padPathFrom_prefix ctx.W ctx.hpi ctx.enc (finalState ctx ω).j (finalState ctx ω).hj
    (finalState ctx ω).yPref ⟨r.1, lt_of_lt_of_le r.2 (runPrefix_j_mono ctx ω s ctx.n hs le_rfl)⟩
  have hpre := runPrefix_yPref_prefix ctx ω s ctx.n hs le_rfl r
  exact hpad.trans hpre

lemma realOutSeq_at_joint_step {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) (s : Fin ctx.n)
    (hji : stepIsJointAt ctx s (trajPref ω s) (ω s) = true) (y : Y) (hy : (ω s).2 = some y) :
    let sim := runPrefix ctx s.1 s.2.le (trajPref ω s)
    realOutSeq ctx ω ⟨sim.j, lt_of_le_of_lt sim.hj s.2⟩ = y := by
  dsimp only
  set sim := runPrefix ctx s.1 s.2.le (trajPref ω s)
  have hj1 : (runPrefix ctx (s.1 + 1) s.2 (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 s.2⟩)).j = sim.j + 1 := by
    rw [runPrefix_j_step ctx ω s]; simp [sim, hji]
  have hrun : runPrefix ctx (s.1 + 1) s.2 (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 s.2⟩) =
      stepSimState ctx s.2 sim (ω s) := rfl
  have hlt1 : sim.j < (stepSimState ctx s.2 sim (ω s)).j := by rw [← hrun]; omega
  have hr : realOutSeq ctx ω ⟨sim.j, lt_of_le_of_lt sim.hj s.2⟩ =
      (stepSimState ctx s.2 sim (ω s)).yPref ⟨sim.j, hlt1⟩ :=
    realOutSeq_eq_runPrefix_yPref ctx ω s.2 ⟨sim.j, hlt1⟩
  rw [hr]; clear hr hrun
  cases hph : sim.phase with
  | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt s.2 hs_eq)
  | finishedEarly _ _ _ _ =>
    rw [stepIsJointAt_eq_false_of_finishedEarly ctx s (trajPref ω s) (ω s) hph] at hji
    simp at hji
  | running _ seg =>
    have hji' : (evalStep ctx s.2 sim.strat seg).isJoint (ω s) = true := by
      rwa [stepIsJointAt_eq_of_running ctx s (trajPref ω s) (ω s) hph] at hji
    revert hlt1
    rw [stepSimState_eq_running ctx s.2 sim (ω s) hph]
    intro hlt1
    exact nextYPrefOf_snoc_last (evalStep ctx s.2 sim.strat seg).isJoint sim.yPref (ω s) y hy hji' hlt1

lemma runPrefix_cumRealEnt_eq {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n) :
    ∀ (s : ℕ) (hs : s ≤ ctx.n),
      (runPrefix ctx s hs (fun u => ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩)).cumRealEnt =
        (∑ u : Fin s, if stepIsJointAt ctx ⟨u.1, lt_of_lt_of_le u.2 hs⟩
            (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) (ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩) = true
          then entropy (QbarAt ctx ⟨u.1, lt_of_lt_of_le u.2 hs⟩ (trajPref ω ⟨u.1, lt_of_lt_of_le u.2 hs⟩))
          else 0) / (ctx.n : ℝ)
  | 0, _ => by simp [runPrefix, initSimState]
  | s + 1, hs => by
    rw [Fin.sum_univ_castSucc, add_div]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← runPrefix_cumRealEnt_eq ctx ω s (Nat.le_of_succ_le hs)]
    set sim := runPrefix ctx s (Nat.le_of_succ_le hs) (trajPref ω ⟨s, hs⟩)
    change (stepSimState ctx hs sim (ω ⟨s, hs⟩)).cumRealEnt =
      sim.cumRealEnt + (if stepIsJointAt ctx ⟨s, hs⟩ (trajPref ω ⟨s, hs⟩) (ω ⟨s, hs⟩) = true
        then entropy (QbarAt ctx ⟨s, hs⟩ (trajPref ω ⟨s, hs⟩)) else 0) / (ctx.n : ℝ)
    cases hph : sim.phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt hs hs_eq)
    | finishedEarly _ _ _ _ =>
      rw [stepIsJointAt_eq_false_of_finishedEarly ctx ⟨s, hs⟩ (trajPref ω ⟨s, hs⟩) (ω ⟨s, hs⟩) hph,
        stepSimState_eq_early ctx hs sim (ω ⟨s, hs⟩) hph]
      simp [stepSimStateEarly]
    | running _ seg =>
      rw [stepIsJointAt_eq_of_running ctx ⟨s, hs⟩ (trajPref ω ⟨s, hs⟩) (ω ⟨s, hs⟩) hph,
        QbarAt_eq_of_running ctx ⟨s, hs⟩ (trajPref ω ⟨s, hs⟩) hph,
        stepSimState_eq_running ctx hs sim (ω ⟨s, hs⟩) hph]
      dsimp only [stepSimStateRunning, stepSimStateRunningOfPost]
      rw [(stepSegPost ctx hs sim.hrate sim.hupper sim.strat seg (ω ⟨s, hs⟩)).hinfo]
      set b := (evalStep ctx hs sim.strat seg).isJoint (ω ⟨s, hs⟩)
      set H := entropy (evalStep ctx hs sim.strat seg).Qbar
      change sim.cumRealEnt + (if b = true then (1 / (ctx.n : ℝ)) * H else 0) =
        sim.cumRealEnt + (if b = true then H else 0) / (ctx.n : ℝ)
      cases b
      · simp
      · simp [div_eq_mul_inv, mul_comm]

lemma joint_step_unique {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (ω : CoupledSpace X Y ctx.n)
    {s₁ s₂ : Fin ctx.n}
    (h1 : stepIsJointAt ctx s₁ (trajPref ω s₁) (ω s₁) = true)
    (h2 : stepIsJointAt ctx s₂ (trajPref ω s₂) (ω s₂) = true)
    (hj : (runPrefix ctx s₁.1 s₁.2.le (trajPref ω s₁)).j =
          (runPrefix ctx s₂.1 s₂.2.le (trajPref ω s₂)).j) :
    s₁ = s₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep := runPrefix_j_step ctx ω s₁
    have hmono := runPrefix_j_mono ctx ω (s₁.1 + 1) s₂.1 hlt s₂.2.le
    rw [h1] at hstep; simp only [↓reduceIte] at hstep
    unfold trajPref at hstep hj; omega
  · have hstep := runPrefix_j_step ctx ω s₂
    have hmono := runPrefix_j_mono ctx ω (s₂.1 + 1) s₁.1 hgt s₁.2.le
    rw [h2] at hstep; simp only [↓reduceIte] at hstep
    unfold trajPref at hstep hj; omega

section
open Classical

/-- Concrete `CondKey X Y ctx.n j.1` for the `j`-th real output in the coupled dual-clock process. -/
noncomputable def condKeyOf {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (j : Fin ctx.n) (ω : CoupledSpace X Y ctx.n) : CondKey X Y ctx.n j.1 :=
  if h : ∃ s : Fin ctx.n,
      (runPrefix ctx s.1 s.2.le (trajPref ω s)).j = j.1 ∧
      stepIsJointAt ctx s (trajPref ω s) (ω s) = true then
    let s := Classical.choose h
    .joint s (trajPref ω s)
  else
    .padded (prefixOf (realOutSeq ctx ω) j)

/-- Deterministic projection recovering `prefixOf (realOutSeq ctx ω) j` from `condKeyOf ctx j ω`. -/
noncomputable def condKeyProj {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (j : Fin ctx.n) : CondKey X Y ctx.n j.1 → (Fin j.1 → Y)
  | .joint s pref =>
      let sim := runPrefix ctx s.1 s.2.le pref
      if h : sim.j = j.1 then sim.yPref ∘ Fin.cast h.symm
      else fun _ => Classical.choice ‹Nonempty Y›
  | .padded ypref => ypref

end

lemma condKeyOf_eq_joint_iff {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (j s : Fin ctx.n) (pref : Fin s.1 → X × Option Y)
    (ω : CoupledSpace X Y ctx.n) :
    condKeyOf ctx j ω = .joint s pref ↔
      trajPref ω s = pref ∧
      (runPrefix ctx s.1 s.2.le pref).j = j.1 ∧
      stepIsJointAt ctx s pref (ω s) = true := by
  classical
  constructor
  · intro h
    unfold condKeyOf at h
    by_cases hex : ∃ s' : Fin ctx.n,
        (runPrefix ctx s'.1 s'.2.le (trajPref ω s')).j = j.1 ∧
        stepIsJointAt ctx s' (trajPref ω s') (ω s') = true
    · simp only [hex, ↓reduceDIte] at h
      have hs₀ := Classical.choose_spec hex
      revert hs₀
      generalize Classical.choose hex = s₀ at h
      intro hs₀
      cases h
      exact ⟨rfl, hs₀.1, hs₀.2⟩
    · simp only [hex, ↓reduceDIte] at h
      cases h
  · rintro ⟨hpref, hj, hji⟩
    have hex : ∃ s' : Fin ctx.n,
        (runPrefix ctx s'.1 s'.2.le (trajPref ω s')).j = j.1 ∧
        stepIsJointAt ctx s' (trajPref ω s') (ω s') = true :=
      ⟨s, hpref.symm ▸ hj, hpref.symm ▸ hji⟩
    unfold condKeyOf
    simp only [hex, ↓reduceDIte]
    have hsp := Classical.choose_spec hex
    have hseq : Classical.choose hex = s :=
      joint_step_unique ctx ω hsp.2 (hpref.symm ▸ hji) (hsp.1.trans (hpref.symm ▸ hj).symm)
    have hcongr : ∀ {s₁ s₂ : Fin ctx.n}, s₁ = s₂ →
        (CondKey.joint s₁ (trajPref ω s₁) : CondKey X Y ctx.n j.1) = CondKey.joint s₂ (trajPref ω s₂) := by
      rintro s₁ _ rfl; rfl
    exact (hcongr hseq).trans (by rw [hpref])

lemma condKeyProj_spec {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) (j : Fin ctx.n) (ω : CoupledSpace X Y ctx.n) :
    prefixOf (realOutSeq ctx ω) j = condKeyProj ctx j (condKeyOf ctx j ω) := by
  classical
  unfold condKeyOf
  split_ifs with hex
  · set s := Classical.choose hex
    have hs := Classical.choose_spec hex
    dsimp only [condKeyProj]
    split_ifs with h
    · funext r
      exact realOutSeq_eq_runPrefix_yPref ctx ω s.2.le (r.cast h.symm)
    · exact absurd hs.1 h
  · rfl

/-- **DF §3 line 50 (`CondKey` Data-Processing Entropy Lower Bound)**:
    `E[(1/n) ∑_{s < τ} G_s H(Qbar_s)] ≤ H(P_Y) / n`. -/
theorem expected_cumRealEnt_le_entropy {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (ctx : CoupledCtx X Y) :
    ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * (finalState ctx ω).cumRealEnt ≤
      entropy (pushforwardDist (coupledDist ctx) (realOutSeq ctx)) / (ctx.n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (ctx.n : ℝ) := Nat.cast_pos.mpr ctx.hLN.hn
  -- Step 1: Verify the conditional law `condLaw = QbarAt s pref` on every positive-mass `joint s pref` fiber.
  have hcond_law : ∀ (j s : Fin ctx.n) (pref : Fin s.1 → X × Option Y)
      (hpos : 0 < fiberMass (coupledDist ctx) (condKeyOf ctx j) (.joint s pref)),
      condLaw (coupledDist ctx) (condKeyOf ctx j) (fun ω => realOutSeq ctx ω j) (.joint s pref) hpos =
        QbarAt ctx s pref := by
    intro j s pref hpos
    -- Extract a witness `ω₀` in the positive-mass fiber.
    have hex_w : ∃ ω₀ : CoupledSpace X Y ctx.n,
        condKeyOf ctx j ω₀ = .joint s pref ∧ 0 < coupledDist ctx ω₀ := by
      by_contra hall; push Not at hall
      have hz : fiberMass (coupledDist ctx) (condKeyOf ctx j) (.joint s pref) = 0 := by
        unfold fiberMass
        apply Finset.sum_eq_zero; intro ω _
        split_ifs with h
        · exact le_antisymm (hall ω h) ((coupledDist ctx).nonneg ω)
        · rfl
      linarith
    obtain ⟨ω₀, hω₀_key, hω₀_pos⟩ := hex_w
    have hω₀ := (condKeyOf_eq_joint_iff ctx j s pref ω₀).mp hω₀_key
    set sim := runPrefix ctx s.1 s.2.le pref
    have hj_eq : sim.j = j.1 := hω₀.2.1
    cases hph : sim.phase with
    | finishedNormal hs_eq _ => exact False.elim (Nat.ne_of_lt s.2 hs_eq)
    | finishedEarly _ _ _ _ =>
      have := hω₀.2.2; dsimp only [stepIsJointAt] at this; rw [hph] at this; simp at this
    | running hs_lt seg =>
      set info := evalStep ctx hs_lt sim.strat seg
      have hji_iff : ∀ e, stepIsJointAt ctx s pref e = true ↔ info.isJoint e = true := by
        intro e; dsimp only [stepIsJointAt]; rw [hph]
      have hQbar_eq : QbarAt ctx s pref = info.Qbar := by dsimp only [QbarAt]; rw [hph]
      -- Prefix probability mass `P(trajPref ω s = pref)`.
      let prefMass := causalProb (fun u : Fin s.1 => coupledStepProb ctx ⟨u.1, lt_of_lt_of_le u.2 s.2.le⟩) pref
      -- Helper to evaluate `∑ ω, causalProb ω * g (trajPref ω s) (ω s)` using `causal_expect_prefix`.
      have heval_step : ∀ (g : (X × Option Y) → ℝ),
          (∑ ω : CoupledSpace X Y ctx.n,
            if trajPref ω s = pref then coupledDist ctx ω * g (ω s) else 0) =
          prefMass * ∑ e : X × Option Y, info.stepProb e * g e := by
        intro g
        have h1 := causal_expect_prefix (coupledStepProb ctx) (coupledStepProb_sum_one ctx) (s.1 + 1) s.2
          (fun p => if (fun u : Fin s.1 => p u.castSucc) = pref then g (p (Fin.last s.1)) else 0)
        have hlhs : (∑ ω : CoupledSpace X Y ctx.n,
            if trajPref ω s = pref then coupledDist ctx ω * g (ω s) else 0) =
            ∑ ω : CoupledSpace X Y ctx.n, causalProb (coupledStepProb ctx) ω *
              (if trajPref ω s = pref then g (ω s) else 0) := by
          apply Finset.sum_congr rfl; intro ω _; split_ifs <;> simp [coupledDist]
        rw [hlhs]
        change ∑ ω, causalProb (coupledStepProb ctx) ω *
            (if (fun u : Fin s.1 => (fun v : Fin (s.1 + 1) => ω ⟨v.1, lt_of_lt_of_le v.2 s.2⟩) u.castSucc) = pref
             then g ((fun v : Fin (s.1 + 1) => ω ⟨v.1, lt_of_lt_of_le v.2 s.2⟩) (Fin.last s.1)) else 0) = _
        rw [h1]
        let eqv : (Fin (s.1 + 1) → X × Option Y) ≃ (Fin s.1 → X × Option Y) × (X × Option Y) :=
          { toFun := fun p => (fun u => p u.castSucc, p (Fin.last s.1))
            invFun := fun q => snocSeq q.1 q.2
            left_inv := fun p => by
              funext i; refine Fin.lastCases ?_ ?_ i
              · exact snocSeq_last _ _
              · intro u; exact snocSeq_castSucc _ _ u
            right_inv := fun ⟨p, a⟩ =>
              Prod.ext (funext (snocSeq_castSucc p a)) (snocSeq_last p a) }
        rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
        dsimp only [eqv, Equiv.coe_fn_symm_mk]
        rw [Finset.sum_eq_single pref]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e _
          have hp1 : (fun u : Fin s.1 => snocSeq pref e u.castSucc) = pref := funext (snocSeq_castSucc pref e)
          have hcp : causalProb (fun u : Fin (s.1 + 1) => coupledStepProb ctx ⟨u.1, lt_of_lt_of_le u.2 s.2⟩)
              (snocSeq pref e) = prefMass * coupledStepProb ctx s pref e := by
            unfold causalProb; rw [Fin.prod_univ_castSucc]; congr 1
            · apply Finset.prod_congr rfl; intro u _
              have h1' : snocSeq pref e u.castSucc = pref u := snocSeq_castSucc pref e u
              have h2' : trajPref (snocSeq pref e) u.castSucc = trajPref pref u := by
                funext v; exact snocSeq_castSucc pref e ⟨v.1, lt_trans v.2 u.2⟩
              rw [h1', h2']; rfl
            · have h3' : trajPref (snocSeq pref e) (Fin.last s.1) = pref := by
                funext v; exact snocSeq_castSucc pref e v
              rw [h3', snocSeq_last]; rfl
          have hsp_eq : coupledStepProb ctx s pref e = info.stepProb e := by
            dsimp only [coupledStepProb]; rw [hph]
          simp only [hp1, snocSeq_last, ↓reduceIte, hcp, hsp_eq]; ring
        · intro p _ hne
          apply Finset.sum_eq_zero; intro e _
          have hp1 : (fun u : Fin s.1 => snocSeq p e u.castSucc) = p := funext (snocSeq_castSucc p e)
          simp only [hp1, hne, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ pref) h
      -- Compute fiber mass `fiberMass = prefMass * info.pGo`.
      have hfm_eq : fiberMass (coupledDist ctx) (condKeyOf ctx j) (.joint s pref) = prefMass * info.pGo := by
        have hrew : fiberMass (coupledDist ctx) (condKeyOf ctx j) (.joint s pref) =
            ∑ ω : CoupledSpace X Y ctx.n,
              if trajPref ω s = pref then coupledDist ctx ω * (if info.isJoint (ω s) = true then 1 else 0) else 0 := by
          unfold fiberMass
          apply Finset.sum_congr rfl; intro ω _
          by_cases hkey : condKeyOf ctx j ω = .joint s pref
          · have hiff := (condKeyOf_eq_joint_iff ctx j s pref ω).mp hkey
            have hjt := (hji_iff _).mp hiff.2.2
            simp only [hkey, hiff.1, hjt, ↓reduceIte, mul_one]
          · by_cases hpr : trajPref ω s = pref
            · have hnj : info.isJoint (ω s) ≠ true := fun hj_t =>
                hkey ((condKeyOf_eq_joint_iff ctx j s pref ω).mpr ⟨hpr, hj_eq, (hji_iff _).mpr hj_t⟩)
              simp only [hkey, hpr, hnj, Bool.false_eq_true, ↓reduceIte, mul_zero]
            · simp only [hkey, hpr, ↓reduceIte]
        rw [hrew, heval_step (fun e => if info.isJoint e = true then 1 else 0)]
        congr 1
        rw [Fintype.sum_prod_type]
        have hinner : ∀ a : X, (∑ oy : Option Y, info.stepProb (a, oy) *
            (if info.isJoint (a, oy) = true then (1 : ℝ) else 0)) =
            if info.go a = true then info.piHid a else 0 := by
          intro a
          rw [Fintype.sum_option]
          have hnj : info.isJoint (a, none) ≠ true := by
            change (match (none : Option Y) with
              | some y => decide (info.go a = true ∧ y ∈ info.allow) | none => false) ≠ true
            simp
          simp only [hnj, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
          by_cases hga : info.go a = true
          · simp only [hga, ↓reduceIte]
            have hsum_y : ∑ y : Y, info.stepProb (a, some y) *
                (if info.isJoint (a, some y) = true then (1 : ℝ) else 0) =
                info.piHid a * ∑ y : Y, info.Qs' a y := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
              change coupledStepProbOf info.piHid info.go info.Qs' (a, some y) * _ = _
              unfold coupledStepProbOf; dsimp only
              simp only [hga, ↓reduceIte]
              by_cases hy : y ∈ info.allow
              · have hjt : info.isJoint (a, some y) = true := by
                  change decide (info.go a = true ∧ y ∈ info.allow) = true
                  exact decide_eq_true ⟨hga, hy⟩
                simp only [hjt, ↓reduceIte, mul_one]
              · have hq0 : info.Qs' a y = 0 := by
                  change (if h : info.go a = true then condDist (info.QOf a) info.allow _ else Simplex.uniform) y = 0
                  simp only [hga, ↓reduceDIte, condDist, hy, ↓reduceIte]
                rw [hq0]; ring
            rw [hsum_y, (info.Qs' a).sum_eq_one, mul_one]
          · simp only [hga, Bool.false_eq_true, ↓reduceIte]
            apply Finset.sum_eq_zero; intro y _
            change coupledStepProbOf info.piHid info.go info.Qs' (a, some y) * _ = 0
            unfold coupledStepProbOf; dsimp only; simp only [hga, Bool.false_eq_true, ↓reduceIte, zero_mul]
        simp_rw [hinner]; rfl
      have hpm_nn : 0 ≤ prefMass :=
        causalProb_nonneg (n := s.1) (fun u p e => coupledStepProb_nonneg ctx ⟨u.1, lt_of_lt_of_le u.2 s.2.le⟩ p e) pref
      have hpGo_pos : 0 < info.pGo := by
        have hp_nn : 0 ≤ info.pGo := goProb_nonneg _ _
        rw [hfm_eq] at hpos
        by_contra hnp
        have hz : info.pGo = 0 := le_antisymm (not_lt.mp hnp) hp_nn
        rw [hz, mul_zero] at hpos; linarith
      have hpGo_pos' : 0 < goProb info.piHid info.go := hpGo_pos
      have hpm_pos : 0 < prefMass := by
        rw [hfm_eq] at hpos
        by_contra hnp
        have hz : prefMass = 0 := le_antisymm (not_lt.mp hnp) hpm_nn
        rw [hz, zero_mul] at hpos; linarith
      have hQb_def : info.Qbar = condQbar info.piHid info.go info.Qs' hpGo_pos' := by
        change (if hp : 0 < info.pGo then condQbar info.piHid info.go info.Qs' hp else Simplex.uniform) = _
        simp only [hpGo_pos, ↓reduceDIte]
      ext y
      rw [hQbar_eq, hQb_def]
      dsimp only [condLaw]
      rw [hfm_eq]
      -- Compute numerator `∑ ω, if key = joint s pref ∧ realOutSeq ω j = y then P ω else 0 = prefMass * info.pGo * condQbar y`.
      have hnum_eq : (∑ ω : CoupledSpace X Y ctx.n,
          if condKeyOf ctx j ω = .joint s pref ∧ realOutSeq ctx ω j = y then coupledDist ctx ω else 0) =
          prefMass * (info.pGo * condQbar info.piHid info.go info.Qs' hpGo_pos' y) := by
        have hrew : (∑ ω : CoupledSpace X Y ctx.n,
            if condKeyOf ctx j ω = .joint s pref ∧ realOutSeq ctx ω j = y then coupledDist ctx ω else 0) =
            ∑ ω : CoupledSpace X Y ctx.n,
              if trajPref ω s = pref then
                coupledDist ctx ω * (if info.isJoint (ω s) = true ∧ (ω s).2 = some y then 1 else 0)
              else 0 := by
          apply Finset.sum_congr rfl; intro ω _
          by_cases hpr : trajPref ω s = pref
          · simp only [hpr, ↓reduceIte]
            by_cases hjt : info.isJoint (ω s) = true
            · have hkey : condKeyOf ctx j ω = .joint s pref :=
                (condKeyOf_eq_joint_iff ctx j s pref ω).mpr ⟨hpr, hj_eq, (hji_iff _).mpr hjt⟩
              rcases hωs : ω s with ⟨a, oy⟩
              cases oy with
              | none =>
                rw [hωs] at hjt
                change (match (none : Option Y) with
                  | some y' => decide (info.go a = true ∧ y' ∈ info.allow) | none => false) = true at hjt
                simp at hjt
              | some y' =>
                have hro := realOutSeq_at_joint_step ctx ω s (hpr.symm ▸ (hji_iff _).mpr hjt) y' (by rw [hωs])
                dsimp only at hro
                have hjeq' : (⟨(runPrefix ctx s.1 s.2.le (trajPref ω s)).j,
                    lt_of_le_of_lt (runPrefix ctx s.1 s.2.le (trajPref ω s)).hj s.2⟩ : Fin ctx.n) = j :=
                  Fin.ext (by rw [hpr]; exact hj_eq)
                rw [hjeq'] at hro
                by_cases hy' : y' = y
                · subst hy'
                  rw [hωs] at hjt
                  simp only [hkey, hro, hjt, and_self, ↓reduceIte, mul_one]
                · have hne1 : ¬ (condKeyOf ctx j ω = .joint s pref ∧ realOutSeq ctx ω j = y) :=
                    fun h => hy' (hro.symm.trans h.2)
                  have hne2 : ¬ (info.isJoint (a, some y') = true ∧ some y' = some y) :=
                    fun h => hy' (Option.some.inj h.2)
                  simp only [hne1, hne2, ↓reduceIte, mul_zero]
            · have hnk : condKeyOf ctx j ω ≠ .joint s pref := fun hk =>
                hjt ((hji_iff _).mp ((condKeyOf_eq_joint_iff ctx j s pref ω).mp hk).2.2)
              simp only [hnk, hjt, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero]
          · have hnk : ¬ (condKeyOf ctx j ω = .joint s pref ∧ realOutSeq ctx ω j = y) :=
              fun h => hpr ((condKeyOf_eq_joint_iff ctx j s pref ω).mp h.1).1
            simp only [hpr, hnk, ↓reduceIte]
        rw [hrew, heval_step (fun e => if info.isJoint e = true ∧ e.2 = some y then 1 else 0)]
        congr 1
        rw [Fintype.sum_prod_type]
        have hinner : ∀ a : X, (∑ oy : Option Y, info.stepProb (a, oy) *
            (if info.isJoint (a, oy) = true ∧ oy = some y then (1 : ℝ) else 0)) =
            (if info.go a = true then info.piHid a * info.Qs' a y else 0) := by
          intro a
          rw [Fintype.sum_option]
          simp only [reduceCtorEq, and_false, ↓reduceIte, mul_zero, zero_add]
          rw [Finset.sum_eq_single y]
          · change coupledStepProbOf info.piHid info.go info.Qs' (a, some y) * _ = _
            unfold coupledStepProbOf; dsimp only
            by_cases hga : info.go a = true
            · simp only [hga, ↓reduceIte]
              by_cases hy : y ∈ info.allow
              · have hjt : info.isJoint (a, some y) = true := by
                  change decide (info.go a = true ∧ y ∈ info.allow) = true
                  exact decide_eq_true ⟨hga, hy⟩
                simp only [hjt, and_self, ↓reduceIte, mul_one]
              · have hq0 : info.Qs' a y = 0 := by
                  change (if h : info.go a = true then condDist (info.QOf a) info.allow _ else Simplex.uniform) y = 0
                  simp only [hga, ↓reduceDIte, condDist, hy, ↓reduceIte]
                rw [hq0]; ring
            · simp only [hga, Bool.false_eq_true, ↓reduceIte, zero_mul]
          · intro y' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        simp_rw [hinner]
        dsimp only [condQbar, avgSimplex, condNu]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        split_ifs with hga
        · change info.piHid a * info.Qs' a y = info.pGo * (info.piHid a / info.pGo * info.Qs' a y)
          field_simp [hpGo_pos.ne']
        · ring
      rw [hnum_eq]
      field_simp [hpm_pos.ne', hpGo_pos.ne']
  -- Step 2: Apply `entropy_pushforward_ge_joint_condKey`.
  have hdp := entropy_pushforward_ge_joint_condKey (coupledDist ctx) (realOutSeq ctx)
    (condKeyOf ctx) (condKeyProj ctx) (condKeyProj_spec ctx) (QbarAt ctx) hcond_law
  -- Step 3: Identify the triple sum with `n * E[cumRealEnt]`.
  have hlhs_eq : (∑ j : Fin ctx.n, ∑ s : Fin ctx.n, ∑ pref : Fin s.1 → X × Option Y,
      fiberMass (coupledDist ctx) (condKeyOf ctx j) (.joint s pref) * entropy (QbarAt ctx s pref)) =
      (ctx.n : ℝ) * ∑ ω : CoupledSpace X Y ctx.n, coupledDist ctx ω * (finalState ctx ω).cumRealEnt := by
    have hpull : ∀ (j s : Fin ctx.n) (pref : Fin s.1 → X × Option Y),
        fiberMass (coupledDist ctx) (condKeyOf ctx j) (.joint s pref) * entropy (QbarAt ctx s pref) =
        ∑ ω : CoupledSpace X Y ctx.n,
          if condKeyOf ctx j ω = .joint s pref then coupledDist ctx ω * entropy (QbarAt ctx s pref) else 0 := by
      intro j s pref; unfold fiberMass; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
    simp_rw [hpull]
    -- Swap `ω` to the outermost sum.
    have hswap1 : ∀ (j : Fin ctx.n),
        (∑ s : Fin ctx.n, ∑ pref : Fin s.1 → X × Option Y, ∑ ω : CoupledSpace X Y ctx.n,
          if condKeyOf ctx j ω = .joint s pref then coupledDist ctx ω * entropy (QbarAt ctx s pref) else 0) =
        ∑ ω : CoupledSpace X Y ctx.n, ∑ s : Fin ctx.n, ∑ pref : Fin s.1 → X × Option Y,
          if condKeyOf ctx j ω = .joint s pref then coupledDist ctx ω * entropy (QbarAt ctx s pref) else 0 := by
      intro j
      trans (∑ s : Fin ctx.n, ∑ ω : CoupledSpace X Y ctx.n, ∑ pref : Fin s.1 → X × Option Y,
        if condKeyOf ctx j ω = .joint s pref then coupledDist ctx ω * entropy (QbarAt ctx s pref) else 0)
      · apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm
      · exact Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ω _
    have hcre : (finalState ctx ω).cumRealEnt =
        (∑ s : Fin ctx.n, if stepIsJointAt ctx s (trajPref ω s) (ω s) = true
          then entropy (QbarAt ctx s (trajPref ω s)) else 0) / (ctx.n : ℝ) :=
      runPrefix_cumRealEnt_eq ctx ω ctx.n le_rfl
    rw [hcre]
    have hmul_div : (ctx.n : ℝ) * (coupledDist ctx ω *
        ((∑ s : Fin ctx.n, if stepIsJointAt ctx s (trajPref ω s) (ω s) = true
            then entropy (QbarAt ctx s (trajPref ω s)) else 0) / (ctx.n : ℝ))) =
        ∑ s : Fin ctx.n, if stepIsJointAt ctx s (trajPref ω s) (ω s) = true
          then coupledDist ctx ω * entropy (QbarAt ctx s (trajPref ω s)) else 0 := by
      rw [← mul_assoc, mul_comm (ctx.n : ℝ), mul_assoc, mul_div_cancel₀ _ hn_pos.ne', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _; split_ifs <;> ring
    rw [hmul_div]
    -- Collapse `∑ j, ∑ s, ∑ pref` to `∑ s` via `condKeyOf_eq_joint_iff`.
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    have hpref_sum : ∀ j : Fin ctx.n,
        (∑ pref : Fin s.1 → X × Option Y,
          if condKeyOf ctx j ω = .joint s pref then coupledDist ctx ω * entropy (QbarAt ctx s pref) else 0) =
        if (runPrefix ctx s.1 s.2.le (trajPref ω s)).j = j.1 ∧ stepIsJointAt ctx s (trajPref ω s) (ω s) = true
        then coupledDist ctx ω * entropy (QbarAt ctx s (trajPref ω s)) else 0 := by
      intro j
      rw [Finset.sum_eq_single (trajPref ω s)]
      · by_cases h : (runPrefix ctx s.1 s.2.le (trajPref ω s)).j = j.1 ∧
            stepIsJointAt ctx s (trajPref ω s) (ω s) = true
        · have hk := (condKeyOf_eq_joint_iff ctx j s (trajPref ω s) ω).mpr ⟨rfl, h.1, h.2⟩
          simp only [hk, h.1, h.2, and_self, ↓reduceIte]
        · have hnk : condKeyOf ctx j ω ≠ .joint s (trajPref ω s) :=
            fun hk => h ((condKeyOf_eq_joint_iff ctx j s (trajPref ω s) ω).mp hk).2
          simp only [hnk, h, ↓reduceIte]
      · intro pref _ hne
        have hnk : condKeyOf ctx j ω ≠ .joint s pref :=
          fun hk => hne ((condKeyOf_eq_joint_iff ctx j s pref ω).mp hk).1.symm
        simp only [hnk, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpref_sum]
    let j_s : Fin ctx.n := ⟨(runPrefix ctx s.1 s.2.le (trajPref ω s)).j,
      lt_of_le_of_lt (runPrefix ctx s.1 s.2.le (trajPref ω s)).hj s.2⟩
    rw [Finset.sum_eq_single j_s]
    · simp [j_s]
    · intro j _ hne
      have hv : (runPrefix ctx s.1 s.2.le (trajPref ω s)).j ≠ j.1 := fun h => hne (Fin.ext h.symm)
      simp [hv]
    · intro h; exact absurd (Finset.mem_univ j_s) h
  rw [hlhs_eq] at hdp
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

end FeedbackDMC.TrackB
