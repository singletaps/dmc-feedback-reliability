module

public import FeedbackDMC.TrackC.SuperCritical
public import RateChecks.BoundaryLimit

/-!
# Track C: Sublinear Delayed Feedback (`DI §4`) and Channel Perturbation Stability (`DI §5`)

Formalizes:
1. **Delayed-feedback operational model (`§1`)**: `delayedPathProb`, `delayedCondErr`,
   `delayedAvgErr`, `delayedMaxErr`, `optDelayedAvgErr`, `optDelayedMaxErr`, `delayedExpAv`,
   `delayedExpMax`, embedding into zero-delay feedback (`delayedExp ≤ stdExp`), and deletion
   monotonicity `optDelayedMaxErr_mono_M`.
2. **Super-critical delayed feedback (`DI §4`, `§2`)**: for `2 ≤ disjointSupportCount W`,
   `R0 W < R`, `∀ n, 1 ≤ ℓ n`, and `(ℓ n : ℝ) / n → 0`:
   `delayedExpAv W n (exactMsgCount n R) (ℓ n) → spherePackingExp W R` and same for `delayedExpMax`,
   via `exists_det_list_code_max` on `b = n - ℓ n - Nat.clog 2 k` steps + `ℓ n` idle waiting steps
   + `Nat.clog 2 k`-bit disjoint-support suffix.
3. **Sub-critical delayed zero-error coding (`DI §4`, `§3`)**: for `2 ≤ disjointSupportCount W`,
   `0 ≤ R < R0 W`, `∀ n, 1 ≤ ℓ n`, and `(ℓ n : ℝ) / n → 0`:
   `∀ᶠ n, optDelayedMaxErr W n (exactMsgCount n R) (ℓ n) = 0`, via `k_n = ℓ n` round-robin
   interleaved zero-error subcodes of length `⌊n / ℓ n⌋`.
4. **Channel perturbation upper stability (`DI §5`, `§4`)**: reusing `RateChecks.Boundary.row_lower`,
   if `Δ = max_{x, y} |U.prob x y - W.prob x y| < W.minPos`, then
   `(1 - Δ / W.minPos) ^ n * optAvgErr W n M ≤ optAvgErr U n M`,
   `expAv U n M ≤ expAv W n M + ENNReal.ofReal (-Real.log (1 - Δ / W.minPos))`, and
   `expAvReal U n M ≤ expAvReal W n M - Real.log (1 - Δ / W.minPos)` (in particular for `r(W) = 1`,
   `2 ≤ M`, where `disjointSupportCount U = 1` and `0 < optAvgErr W n M` hold automatically).
-/

@[expose] public section

namespace FeedbackDMC.TrackC

open Finset BigOperators Filter Topology

/-! ### 1. Delayed-Feedback Error Probabilities & Optimal Exponents -/

/-- Delayed causal output prefix visible at step `t` under feedback delay `ℓ`. -/
def delayedPrefixOf {Y : Type*} {n ℓ : ℕ} (y : Fin n → Y) (t : Fin n) : Fin (t.1 + 1 - ℓ) → Y :=
  fun s => y ⟨s.1, by omega⟩

/-- Path probability `P_enc(y^n | m)` for an `ℓ`-delayed feedback encoder. -/
noncomputable def delayedPathProb {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (enc : DelayedFeedbackEncoder X Y n M ℓ)
    (m : Fin M) (y : Fin n → Y) : ℝ :=
  ∏ t : Fin n, W.prob (enc.encode t m (delayedPrefixOf y t)) (y t)

/-- Conditional error probability for an `ℓ`-delayed feedback code. -/
noncomputable def delayedCondErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (C : DelayedFeedbackCode X Y n M ℓ) (m : Fin M) : ℝ :=
  ∑ y : Fin n → Y, if C.dec y = m then 0 else delayedPathProb W C.enc m y

/-- Uniform-prior average error probability for an `ℓ`-delayed feedback code. -/
noncomputable def delayedAvgErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (C : DelayedFeedbackCode X Y n M ℓ) : ℝ :=
  (∑ m : Fin M, delayedCondErr W C m) / (M : ℝ)

/-- Maximum conditional error probability for an `ℓ`-delayed feedback code. -/
noncomputable def delayedMaxErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (C : DelayedFeedbackCode X Y n M ℓ) : ℝ :=
  if h : 0 < M then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (delayedCondErr W C)
  else 0

noncomputable instance instFintypeDelayedFeedbackEncoder {X Y : Type*} [Fintype X] [Fintype Y]
    {n M ℓ : ℕ} : Fintype (DelayedFeedbackEncoder X Y n M ℓ) := by
  classical
  exact Fintype.ofEquiv ((t : Fin n) → Fin M → (Fin (t.1 + 1 - ℓ) → Y) → X)
    { toFun := DelayedFeedbackEncoder.mk
      invFun := DelayedFeedbackEncoder.encode
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable instance instFintypeDelayedFeedbackCode {X Y : Type*} [Fintype X] [Fintype Y]
    {n M ℓ : ℕ} : Fintype (DelayedFeedbackCode X Y n M ℓ) := by
  classical
  exact Fintype.ofEquiv (DelayedFeedbackEncoder X Y n M ℓ × FeedbackDecoder Y n M)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun c => (c.enc, c.dec)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma delayedFeedbackCode_nonempty {X Y : Type*} [Nonempty X] {n M ℓ : ℕ} (hM : 0 < M) :
    Nonempty (DelayedFeedbackCode X Y n M ℓ) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨⟨⟨fun _ _ _ => x₀⟩, fun _ => ⟨0, hM⟩⟩⟩

/-- Optimal deterministic average error probability under `ℓ`-delayed feedback. -/
noncomputable def optDelayedAvgErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) : ℝ :=
  sInf (Set.range (delayedAvgErr W (n := n) (M := M) (ℓ := ℓ)))

/-- Optimal deterministic maximum error probability under `ℓ`-delayed feedback. -/
noncomputable def optDelayedMaxErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) : ℝ :=
  sInf (Set.range (delayedMaxErr W (n := n) (M := M) (ℓ := ℓ)))

/-- Optimal `ENNReal` average-error exponent under `ℓ`-delayed feedback. -/
noncomputable def delayedExpAv {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) : ENNReal :=
  errorExponent n (optDelayedAvgErr W n M ℓ)

/-- Optimal `ENNReal` max-error exponent under `ℓ`-delayed feedback. -/
noncomputable def delayedExpMax {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) : ENNReal :=
  errorExponent n (optDelayedMaxErr W n M ℓ)

lemma delayedPathProb_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (enc : DelayedFeedbackEncoder X Y n M ℓ)
    (m : Fin M) (y : Fin n → Y) : 0 ≤ delayedPathProb W enc m y :=
  Finset.prod_nonneg fun _ _ => W.nonneg _ _

lemma delayedCondErr_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (C : DelayedFeedbackCode X Y n M ℓ) (m : Fin M) :
    0 ≤ delayedCondErr W C m :=
  Finset.sum_nonneg fun y _ => by split_ifs <;> [exact le_rfl; exact delayedPathProb_nonneg W C.enc m y]

lemma delayedAvgErr_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (C : DelayedFeedbackCode X Y n M ℓ) :
    0 ≤ delayedAvgErr W C :=
  div_nonneg (Finset.sum_nonneg fun m _ => delayedCondErr_nonneg W C m) (Nat.cast_nonneg M)

lemma delayedCondErr_le_delayedMaxErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (C : DelayedFeedbackCode X Y n M ℓ) (m : Fin M) :
    delayedCondErr W C m ≤ delayedMaxErr W C := by
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 m
  simp only [delayedMaxErr, hM, ↓reduceDIte]
  exact Finset.le_sup' (delayedCondErr W C) (Finset.mem_univ m)

lemma delayedAvgErr_le_delayedMaxErr {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (C : DelayedFeedbackCode X Y n M ℓ) :
    delayedAvgErr W C ≤ delayedMaxErr W C := by
  by_cases hM : M = 0
  · subst hM; simp [delayedAvgErr, delayedMaxErr]
  · have hpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    rw [delayedAvgErr, div_le_iff₀ hpos]
    calc ∑ m : Fin M, delayedCondErr W C m
        ≤ ∑ _m : Fin M, delayedMaxErr W C :=
          Finset.sum_le_sum fun m _ => delayedCondErr_le_delayedMaxErr W C m
      _ = delayedMaxErr W C * (M : ℝ) := by simp [mul_comm]

lemma delayedMaxErr_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (C : DelayedFeedbackCode X Y n M ℓ) :
    0 ≤ delayedMaxErr W C :=
  (delayedAvgErr_nonneg W C).trans (delayedAvgErr_le_delayedMaxErr W C)

lemma optDelayedAvgErr_le {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (C : DelayedFeedbackCode X Y n M ℓ) :
    optDelayedAvgErr W n M ℓ ≤ delayedAvgErr W C :=
  csInf_le ⟨0, by rintro _ ⟨C', rfl⟩; exact delayedAvgErr_nonneg W C'⟩ ⟨C, rfl⟩

lemma optDelayedMaxErr_le {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M ℓ : ℕ} (C : DelayedFeedbackCode X Y n M ℓ) :
    optDelayedMaxErr W n M ℓ ≤ delayedMaxErr W C :=
  csInf_le ⟨0, by rintro _ ⟨C', rfl⟩; exact delayedMaxErr_nonneg W C'⟩ ⟨C, rfl⟩

lemma optDelayedAvgErr_attained {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) (hM : 0 < M) :
    ∃ C : DelayedFeedbackCode X Y n M ℓ, delayedAvgErr W C = optDelayedAvgErr W n M ℓ := by
  classical
  have : Nonempty (DelayedFeedbackCode X Y n M ℓ) := delayedFeedbackCode_nonempty hM
  obtain ⟨C, _, hC⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (delayedAvgErr W (n := n) (M := M) (ℓ := ℓ))
  refine ⟨C, le_antisymm ?_ (optDelayedAvgErr_le W C)⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨C', rfl⟩
  rw [← hC]
  exact Finset.inf'_le (delayedAvgErr W (n := n) (M := M) (ℓ := ℓ)) (Finset.mem_univ C')

lemma optDelayedMaxErr_attained {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) (hM : 0 < M) :
    ∃ C : DelayedFeedbackCode X Y n M ℓ, delayedMaxErr W C = optDelayedMaxErr W n M ℓ := by
  classical
  have : Nonempty (DelayedFeedbackCode X Y n M ℓ) := delayedFeedbackCode_nonempty hM
  obtain ⟨C, _, hC⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (delayedMaxErr W (n := n) (M := M) (ℓ := ℓ))
  refine ⟨C, le_antisymm ?_ (optDelayedMaxErr_le W C)⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨C', rfl⟩
  rw [← hC]
  exact Finset.inf'_le (delayedMaxErr W (n := n) (M := M) (ℓ := ℓ)) (Finset.mem_univ C')

lemma optDelayedAvgErr_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) (hM : 0 < M) : 0 ≤ optDelayedAvgErr W n M ℓ := by
  obtain ⟨C, hC⟩ := optDelayedAvgErr_attained W n M ℓ hM
  rw [← hC]; exact delayedAvgErr_nonneg W C

lemma optDelayedMaxErr_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) (hM : 0 < M) : 0 ≤ optDelayedMaxErr W n M ℓ := by
  obtain ⟨C, hC⟩ := optDelayedMaxErr_attained W n M ℓ hM
  rw [← hC]; exact delayedMaxErr_nonneg W C

lemma optDelayedAvgErr_le_optDelayedMaxErr {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) (hM : 0 < M) :
    optDelayedAvgErr W n M ℓ ≤ optDelayedMaxErr W n M ℓ := by
  obtain ⟨C, hC⟩ := optDelayedMaxErr_attained W n M ℓ hM
  rw [← hC]
  exact (optDelayedAvgErr_le W C).trans (delayedAvgErr_le_delayedMaxErr W C)

lemma errorExponent_antitone (n : ℕ) {p₁ p₂ : ℝ} (hle : p₁ ≤ p₂) :
    errorExponent n p₂ ≤ errorExponent n p₁ := by
  unfold errorExponent
  by_cases h2 : p₂ ≤ 0
  · have h1 : p₁ ≤ 0 := hle.trans h2
    simp [h1, h2]
  · by_cases h1 : p₁ ≤ 0
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      have h1pos : 0 < p₁ := lt_of_not_ge h1
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log h1pos hle)) (Nat.cast_nonneg n)

lemma delayedExpMax_le_delayedExpAv {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) (hM : 0 < M) :
    delayedExpMax W n M ℓ ≤ delayedExpAv W n M ℓ :=
  errorExponent_antitone n (optDelayedAvgErr_le_optDelayedMaxErr W n M ℓ hM)

lemma optAvgErr_le_optDelayedAvgErr {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) (hM : 0 < M) (hℓ : 1 ≤ ℓ) :
    optAvgErr W n M ≤ optDelayedAvgErr W n M ℓ := by
  obtain ⟨C, hC⟩ := optDelayedAvgErr_attained W n M ℓ hM
  rw [← hC]
  have heq : avgErr W (C.toFeedbackCode hℓ) = delayedAvgErr W C := rfl
  rw [← heq]
  exact optAvgErr_le W (C.toFeedbackCode hℓ)

lemma optMaxErr_le_optDelayedMaxErr {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) (hM : 0 < M) (hℓ : 1 ≤ ℓ) :
    optMaxErr W n M ≤ optDelayedMaxErr W n M ℓ := by
  obtain ⟨C, hC⟩ := optDelayedMaxErr_attained W n M ℓ hM
  rw [← hC]
  have heq : maxErr W (C.toFeedbackCode hℓ) = delayedMaxErr W C := rfl
  rw [← heq]
  exact optMaxErr_le W (C.toFeedbackCode hℓ)

lemma delayedExpAv_le_expAv {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) (hM : 0 < M) (hℓ : 1 ≤ ℓ) :
    delayedExpAv W n M ℓ ≤ expAv W n M :=
  errorExponent_antitone n (optAvgErr_le_optDelayedAvgErr W n M ℓ hM hℓ)

lemma delayedExpMax_le_expMax {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n M ℓ : ℕ) (hM : 0 < M) (hℓ : 1 ≤ ℓ) :
    delayedExpMax W n M ℓ ≤ expMax W n M :=
  errorExponent_antitone n (optMaxErr_le_optDelayedMaxErr W n M ℓ hM hℓ)

/-- Restrict an `ℓ`-delayed feedback code on `M₂` messages to `M₁` messages via `f : Fin M₁ ↪ Fin M₂`. -/
noncomputable def restrictDelayedCode {X Y : Type*} {n M₁ M₂ ℓ : ℕ}
    (hM₁ : 0 < M₁) (f : Fin M₁ ↪ Fin M₂) (C : DelayedFeedbackCode X Y n M₂ ℓ) :
    DelayedFeedbackCode X Y n M₁ ℓ where
  enc := ⟨fun t m pref => C.enc.encode t (f m) pref⟩
  dec := fun y =>
    letI := Classical.dec
    if h : ∃ m : Fin M₁, f m = C.dec y then Classical.choose h else ⟨0, hM₁⟩

lemma delayedCondErr_restrict_le {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {n M₁ M₂ ℓ : ℕ} (hM₁ : 0 < M₁) (f : Fin M₁ ↪ Fin M₂)
    (C : DelayedFeedbackCode X Y n M₂ ℓ) (m : Fin M₁) :
    delayedCondErr W (restrictDelayedCode hM₁ f C) m ≤ delayedCondErr W C (f m) := by
  classical
  unfold delayedCondErr
  refine Finset.sum_le_sum fun y _ => ?_
  have hpath : delayedPathProb W (restrictDelayedCode hM₁ f C).enc m y = delayedPathProb W C.enc (f m) y := rfl
  rw [hpath]
  by_cases h2 : C.dec y = f m
  · have h1 : (restrictDelayedCode hM₁ f C).dec y = m := by
      dsimp [restrictDelayedCode]
      have hex : ∃ m' : Fin M₁, f m' = C.dec y := ⟨m, h2.symm⟩
      simp only [hex, ↓reduceDIte]
      exact f.injective ((Classical.choose_spec hex).trans h2)
    simp [h1, h2]
  · split_ifs
    · exact delayedPathProb_nonneg W C.enc (f m) y
    · exact le_rfl

/-- Deletion monotonicity for optimal delayed maximum error probability. -/
lemma optDelayedMaxErr_mono_M {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M₁ M₂ ℓ : ℕ} (hM₁ : 0 < M₁) (hle : M₁ ≤ M₂) :
    optDelayedMaxErr W n M₁ ℓ ≤ optDelayedMaxErr W n M₂ ℓ := by
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ hle
  obtain ⟨C, hC⟩ := optDelayedMaxErr_attained W n M₂ ℓ hM₂
  rw [← hC]
  let f : Fin M₁ ↪ Fin M₂ := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  refine (optDelayedMaxErr_le W (restrictDelayedCode hM₁ f C)).trans ?_
  simp only [delayedMaxErr, hM₁, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun m _ =>
    (delayedCondErr_restrict_le W hM₁ f C m).trans (delayedCondErr_le_delayedMaxErr W C (f m))

/-! ### 2. Super-Critical Sublinear Delayed Feedback (`DI §4`, `r(W) ≥ 2`, `R > R₀(W)`) -/

/-- Convert a non-feedback `k`-list code of length `b = n - ℓ - ⌈log₂ k⌉` into an `ℓ`-delayed
    feedback code of length `n` by inserting `ℓ` idle waiting steps before the `⌈log₂ k⌉`-bit
    disjoint-support suffix. -/
theorem exists_delayedFeedbackCode_of_listCode {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {x₀ x₁ : X} (hdisj : Disjoint (W.supp x₀) (W.supp x₁))
    {n M k ℓ : ℕ} (hM : 1 ≤ M) (hn : ℓ + Nat.clog 2 k ≤ n)
    (cb : Fin M → Fin (n - ℓ - Nat.clog 2 k) → X)
    (ldec : (Fin (n - ℓ - Nat.clog 2 k) → Y) → Finset (Fin M))
    (hcard : ∀ y, (ldec y).card ≤ k) :
    ∃ C : DelayedFeedbackCode X Y n M ℓ,
      ∀ m : Fin M, delayedCondErr W C m ≤ listMissProb W cb ldec m := by
  classical
  have hMpos : 0 < M := by omega
  let l : ℕ := Nat.clog 2 k
  let b : ℕ := n - ℓ - l
  have hbl : b + ℓ + l = n := by omega
  have hcard_pow : ∀ y_b : Fin b → Y, (ldec y_b).card ≤ 2 ^ l := fun y_b =>
    (hcard y_b).trans (Nat.le_pow_clog (by norm_num) k)
  let sufInput : Fin M → (Fin b → Y) → Fin l → X := fun m y_b j =>
    let S := ldec y_b
    if hm : m ∈ S then
      let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      encodeBit x₀ x₁ (eqv ⟨m, hm⟩).1 j.1
    else x₀
  let enc : DelayedFeedbackEncoder X Y n M ℓ :=
    { encode := fun step m pref =>
        if hlt : step.1 < b then
          cb m ⟨step.1, hlt⟩
        else if _hwait : step.1 < b + ℓ then
          x₀
        else
          let y_b : Fin b → Y := fun i => pref ⟨i.1, by omega⟩
          sufInput m y_b ⟨step.1 - (b + ℓ), by omega⟩ }
  let dec : FeedbackDecoder Y n M := fun y =>
    let y_b : Fin b → Y := fun i => y ⟨i.1, by omega⟩
    let y_s : Fin l → Y := fun j => y ⟨b + ℓ + j.1, by omega⟩
    let S := ldec y_b
    let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let idx := decodeBits W x₀ l y_s
    if hidx : idx < S.card then (eqv.symm ⟨idx, hidx⟩).1 else ⟨0, hMpos⟩
  let C : DelayedFeedbackCode X Y n M ℓ := ⟨enc, dec⟩
  refine ⟨C, fun m => ?_⟩
  let splitN : (Fin n → Y) ≃ (Fin b → Y) × ((Fin ℓ → Y) × (Fin l → Y)) :=
    { toFun := fun y =>
        (fun i => y ⟨i.1, by omega⟩,
         (fun p => y ⟨b + p.1, by omega⟩, fun j => y ⟨b + ℓ + j.1, by omega⟩))
      invFun := fun q step =>
        if h1 : step.1 < b then q.1 ⟨step.1, h1⟩
        else if h2 : step.1 < b + ℓ then q.2.1 ⟨step.1 - b, by omega⟩
        else q.2.2 ⟨step.1 - (b + ℓ), by omega⟩
      left_inv := fun y => by
        funext step
        dsimp only
        split_ifs with h1 h2
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨y_b, y_pad, y_s⟩ => by
        apply Prod.ext
        · funext i; simp [i.2]
        · apply Prod.ext
          · funext p
            have h1 : ¬ (b + p.1 < b) := by omega
            have h2 : b + p.1 < b + ℓ := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · funext j
            have h1 : ¬ (b + ℓ + j.1 < b) := by omega
            have h2 : ¬ (b + ℓ + j.1 < b + ℓ) := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega) }
  have hpath_fac : ∀ (y_b : Fin b → Y) (y_pad : Fin ℓ → Y) (y_s : Fin l → Y),
      delayedPathProb W C.enc m (splitN.symm (y_b, (y_pad, y_s))) =
        blockProb W (cb m) y_b *
          ((∏ p : Fin ℓ, W.prob x₀ (y_pad p)) * ∏ j : Fin l, W.prob (sufInput m y_b j) (y_s j)) := by
    intro y_b y_pad y_s
    unfold delayedPathProb blockProb
    let eFin : Fin b ⊕ (Fin ℓ ⊕ Fin l) ≃ Fin n :=
      { toFun := fun s => match s with
          | Sum.inl i => ⟨i.1, by omega⟩
          | Sum.inr (Sum.inl p) => ⟨b + p.1, by omega⟩
          | Sum.inr (Sum.inr j) => ⟨b + ℓ + j.1, by omega⟩
        invFun := fun step =>
          if h1 : step.1 < b then Sum.inl ⟨step.1, h1⟩
          else if h2 : step.1 < b + ℓ then Sum.inr (Sum.inl ⟨step.1 - b, by omega⟩)
          else Sum.inr (Sum.inr ⟨step.1 - (b + ℓ), by omega⟩)
        left_inv := fun s => by
          cases s with
          | inl i => simp [i.2]
          | inr s' =>
            cases s' with
            | inl p =>
              have h1 : ¬ (b + p.1 < b) := by omega
              have h2 : b + p.1 < b + ℓ := by omega
              simp only [h1, h2, ↓reduceDIte]
              congr 2; exact Fin.ext (by dsimp; omega)
            | inr j =>
              have h1 : ¬ (b + ℓ + j.1 < b) := by omega
              have h2 : ¬ (b + ℓ + j.1 < b + ℓ) := by omega
              simp only [h1, h2, ↓reduceDIte]
              congr 2; exact Fin.ext (by dsimp; omega)
        right_inv := fun step => by
          dsimp only
          split_ifs with h1 h2
          · rfl
          · exact Fin.ext (by dsimp; omega)
          · exact Fin.ext (by dsimp; omega) }
    rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hyi : splitN.symm (y_b, (y_pad, y_s)) ⟨i.1, by omega⟩ = y_b i := by simp [splitN, i.2]
      have henc : C.enc.encode ⟨i.1, by omega⟩ m
          (delayedPrefixOf (splitN.symm (y_b, (y_pad, y_s))) ⟨i.1, by omega⟩) = cb m i := by
        simp [C, enc, i.2]
      dsimp only [eFin, Equiv.coe_fn_mk]
      rw [hyi, henc]
    · congr 1
      · refine Finset.prod_congr rfl fun p _ => ?_
        have h1 : ¬ (b + p.1 < b) := by omega
        have h2 : b + p.1 < b + ℓ := by omega
        have hyp : splitN.symm (y_b, (y_pad, y_s)) ⟨b + p.1, by omega⟩ = y_pad p := by
          simp only [splitN, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        have henc : C.enc.encode ⟨b + p.1, by omega⟩ m
            (delayedPrefixOf (splitN.symm (y_b, (y_pad, y_s))) ⟨b + p.1, by omega⟩) = x₀ := by
          simp [C, enc, h1, h2]
        dsimp only [eFin, Equiv.coe_fn_mk]
        rw [hyp, henc]
      · refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : ¬ (b + ℓ + j.1 < b) := by omega
        have h2 : ¬ (b + ℓ + j.1 < b + ℓ) := by omega
        have hyj : splitN.symm (y_b, (y_pad, y_s)) ⟨b + ℓ + j.1, by omega⟩ = y_s j := by
          simp only [splitN, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        have henc : C.enc.encode ⟨b + ℓ + j.1, by omega⟩ m
            (delayedPrefixOf (splitN.symm (y_b, (y_pad, y_s))) ⟨b + ℓ + j.1, by omega⟩) =
            sufInput m y_b j := by
          change (if hlt : b + ℓ + j.1 < b then cb m ⟨b + ℓ + j.1, hlt⟩
            else if _hwait : b + ℓ + j.1 < b + ℓ then x₀
            else sufInput m (fun i : Fin b =>
                delayedPrefixOf (ℓ := ℓ) (splitN.symm (y_b, (y_pad, y_s))) ⟨b + ℓ + j.1, by omega⟩
                  ⟨i.1, by dsimp; omega⟩)
              ⟨b + ℓ + j.1 - (b + ℓ), by omega⟩) = sufInput m y_b j
          simp only [h1, h2, ↓reduceDIte]
          have hpref : (fun i : Fin b =>
              delayedPrefixOf (ℓ := ℓ) (splitN.symm (y_b, (y_pad, y_s))) ⟨b + ℓ + j.1, by omega⟩
                ⟨i.1, by dsimp; omega⟩) = y_b := by
            funext i
            simp [delayedPrefixOf, splitN, i.2]
          have hsub : (⟨b + ℓ + j.1 - (b + ℓ), by omega⟩ : Fin l) = j := Fin.ext (by dsimp; omega)
          rw [hpref, hsub]
        dsimp only [eFin, Equiv.coe_fn_mk]
        rw [hyj, henc]
  unfold delayedCondErr listMissProb
  rw [← Equiv.sum_comp splitN.symm, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun y_b _ => ?_
  by_cases hm : m ∈ ldec y_b
  · simp only [hm, ↓reduceIte]
    have hzero : ∀ q : (Fin ℓ → Y) × (Fin l → Y),
        (if C.dec (splitN.symm (y_b, q)) = m then 0
         else delayedPathProb W C.enc m (splitN.symm (y_b, q))) = 0 := by
      rintro ⟨y_pad, y_s⟩
      let S := ldec y_b
      let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      by_cases hpos : 0 < ∏ j : Fin l, W.prob (sufInput m y_b j) (y_s j)
      · have hcons : ∀ j : Fin l, y_s j ∈ W.supp (encodeBit x₀ x₁ (eqv ⟨m, hm⟩).1 j.1) := by
          intro j
          rw [W.mem_supp_iff]
          have hj_pos : 0 < W.prob (sufInput m y_b j) (y_s j) := by
            by_contra hle; push Not at hle
            have h0 : W.prob (sufInput m y_b j) (y_s j) = 0 := le_antisymm hle (W.nonneg _ _)
            have hp0 : ∏ j' : Fin l, W.prob (sufInput m y_b j') (y_s j') = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) h0
            linarith
          have hsuf_eq : sufInput m y_b j = encodeBit x₀ x₁ (eqv ⟨m, hm⟩).1 j.1 := by
            simp only [sufInput, S, eqv, hm, ↓reduceDIte]
          rwa [hsuf_eq] at hj_pos
        have hidx_lt : (eqv ⟨m, hm⟩).1 < 2 ^ l :=
          lt_of_lt_of_le (eqv ⟨m, hm⟩).2 (hcard_pow y_b)
        have hdec_idx : decodeBits W x₀ l y_s = (eqv ⟨m, hm⟩).1 :=
          decodeBits_eq_of_consistent W hdisj hidx_lt hcons
        have hdec_eq : C.dec (splitN.symm (y_b, (y_pad, y_s))) = m := by
          change dec (splitN.symm (y_b, (y_pad, y_s))) = m
          dsimp only [dec]
          have hyb_eq : (fun i : Fin b => splitN.symm (y_b, (y_pad, y_s)) ⟨i.1, by omega⟩) = y_b := by
            funext i; simp [splitN, i.2]
          have hys_eq : (fun j : Fin l => splitN.symm (y_b, (y_pad, y_s)) ⟨b + ℓ + j.1, by omega⟩) = y_s := by
            funext j
            have h1 : ¬ (b + ℓ + j.1 < b) := by omega
            have h2 : ¬ (b + ℓ + j.1 < b + ℓ) := by omega
            simp only [splitN, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [hyb_eq, hys_eq]
          have hlt_card : decodeBits W x₀ l y_s < S.card := by
            rw [hdec_idx]; exact (eqv ⟨m, hm⟩).2
          simp only [S, hlt_card, ↓reduceDIte]
          have hfin : (⟨decodeBits W x₀ l y_s, hlt_card⟩ : Fin S.card) = eqv ⟨m, hm⟩ :=
            Fin.ext hdec_idx
          rw [hfin, eqv.symm_apply_apply]
        simp [hdec_eq]
      · have hprod0 : ∏ j : Fin l, W.prob (sufInput m y_b j) (y_s j) = 0 :=
          le_antisymm (not_lt.mp hpos) (Finset.prod_nonneg fun j _ => W.nonneg _ _)
        rw [hpath_fac y_b y_pad y_s, hprod0, mul_zero, mul_zero]
        simp
    rw [Finset.sum_eq_zero fun q _ => hzero q]
  · simp only [hm, ↓reduceIte]
    calc ∑ q : (Fin ℓ → Y) × (Fin l → Y),
          (if C.dec (splitN.symm (y_b, q)) = m then 0
           else delayedPathProb W C.enc m (splitN.symm (y_b, q)))
        ≤ ∑ q : (Fin ℓ → Y) × (Fin l → Y), delayedPathProb W C.enc m (splitN.symm (y_b, q)) :=
          Finset.sum_le_sum fun q _ => by
            split_ifs
            · exact delayedPathProb_nonneg W C.enc m _
            · exact le_rfl
      _ = ∑ y_pad : Fin ℓ → Y, ∑ y_s : Fin l → Y,
            blockProb W (cb m) y_b *
              ((∏ p : Fin ℓ, W.prob x₀ (y_pad p)) * ∏ j : Fin l, W.prob (sufInput m y_b j) (y_s j)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y_pad _ => Finset.sum_congr rfl fun y_s _ => ?_
          exact hpath_fac y_b y_pad y_s
      _ = blockProb W (cb m) y_b *
            ((∑ y_pad : Fin ℓ → Y, ∏ p : Fin ℓ, W.prob x₀ (y_pad p)) *
             (∑ y_s : Fin l → Y, ∏ j : Fin l, W.prob (sufInput m y_b j) (y_s j))) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = blockProb W (cb m) y_b := by
          have hpad1 : (∑ y_pad : Fin ℓ → Y, ∏ p : Fin ℓ, W.prob x₀ (y_pad p)) = 1 := by
            rw [← Fintype.prod_sum]; simp [W.row_sum]
          have hsuf1 : (∑ y_s : Fin l → Y, ∏ j : Fin l, W.prob (sufInput m y_b j) (y_s j)) = 1 := by
            rw [← Fintype.prod_sum]; simp [W.row_sum]
          rw [hpad1, hsuf1, mul_one, mul_one]

/-- Finite-blocklength delayed list-plus-suffix upper bound (`r(W) ≥ 2`). -/
theorem optDelayedMaxErr_le_list_suffix {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W)
    {n M k ℓ : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hn : ℓ + Nat.clog 2 k ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρk : ρ ≤ (k : ℝ)) :
    optDelayedMaxErr W n M ℓ ≤
      2 * (2 * (M : ℝ)) ^ ρ * Real.exp (-((n - ℓ - Nat.clog 2 k : ℕ) : ℝ) * gallagerG W ρ) := by
  have hMpos : 0 < M := by omega
  obtain ⟨x₀, x₁, hdisj⟩ := (two_le_disjointSupportCount_iff W).mp hr
  obtain ⟨cb, ldec, hcard, hmax⟩ :=
    exists_det_list_code_max W (n - ℓ - Nat.clog 2 k) M k hk hM hρ0 hρk
  obtain ⟨C, hC⟩ := exists_delayedFeedbackCode_of_listCode W hdisj hM hn cb ldec hcard
  refine (optDelayedMaxErr_le W C).trans ?_
  simp only [delayedMaxErr, hMpos, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun m _ => (hC m).trans (hmax m)

/-- **Super-critical delayed feedback limit (`DI §4`, general rate-convergent `M`)**:
    for `r(W) ≥ 2`, `R > R₀(W)`, `1 ≤ ℓ n`, `(ℓ n : ℝ) / n → 0`, both `delayedExpAv` and
    `delayedExpMax` converge to `spherePackingExp W R`. -/
theorem delayed_superCritical_tendsto_of_rate {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : R0 W < R)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hM_rate : Tendsto (fun n : ℕ => Real.log (M n : ℝ) / (n : ℝ)) atTop (nhds R))
    (ℓ : ℕ → ℕ) (hℓ1 : ∀ n, 1 ≤ ℓ n)
    (hℓ_lim : Tendsto (fun n : ℕ => (ℓ n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n => delayedExpAv W n (M n) (ℓ n)) atTop (nhds (spherePackingExp W R)) ∧
    Tendsto (fun n => delayedExpMax W n (M n) (ℓ n)) atTop (nhds (spherePackingExp W R)) := by
  have hstd := (superCritical_tendsto W hr hR M hM hM_rate).1
  have hlow : ∀ a < spherePackingExp W R, ∀ᶠ n in atTop, a < delayedExpMax W n (M n) (ℓ n) := by
    intro a ha
    obtain ⟨b, hab, hblt⟩ := exists_between ha
    rw [spherePackingExp, lt_iSup_iff] at hblt
    obtain ⟨ρ, hρ_lt⟩ := hblt
    rw [lt_iSup_iff] at hρ_lt
    obtain ⟨hρ_nn, hb_lt⟩ := hρ_lt
    have hρ_pos : 0 < ρ := by
      rcases eq_or_lt_of_le hρ_nn with rfl | hpos
      · simp only [gallagerG_zero, zero_mul, sub_zero, ENNReal.ofReal_zero] at hb_lt
        exact (not_lt_zero hb_lt).elim
      · exact hpos
    have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hb_lt
    have hpos_rhs : 0 < gallagerG W ρ - ρ * R := by
      by_contra hle; push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hb_lt
      exact (not_lt_zero hb_lt).elim
    have hb_real_lt : b.toReal < gallagerG W ρ - ρ * R :=
      (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mp (by rwa [ENNReal.ofReal_toReal hb_ne_top])
    let δ : ℝ := gallagerG W ρ - ρ * R - b.toReal
    have hδ_pos : 0 < δ := sub_pos.mpr hb_real_lt
    let k : ℕ := max 2 (Nat.ceil ρ)
    have hk1 : 1 ≤ k := le_trans (by norm_num) (le_max_left 2 _)
    have hρk : ρ ≤ (k : ℝ) := (Nat.le_ceil ρ).trans (Nat.cast_le.mpr (le_max_right 2 _))
    let l : ℕ := Nat.clog 2 k
    have hfrac0 : Tendsto (fun n : ℕ => ((ℓ n : ℝ) + (l : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
      have hl0 : Tendsto (fun n : ℕ => (l : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [add_div] using hℓ_lim.add hl0
    have hG_nn : 0 ≤ gallagerG W ρ := gallagerG_nonneg W hρ_pos.le
    have hG_frac0 : Tendsto (fun n : ℕ => ((ℓ n : ℝ) + (l : ℝ)) / (n : ℝ) * gallagerG W ρ)
        atTop (nhds 0) := by
      simpa using hfrac0.mul_const (gallagerG W ρ)
    have hconst0 : Tendsto (fun n : ℕ => (Real.log 2 + ρ * Real.log 2) / (n : ℝ))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have hev1 : ∀ᶠ n in atTop, ((ℓ n : ℝ) + (l : ℝ)) / (n : ℝ) < 1 :=
      hfrac0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hev2 : ∀ᶠ n in atTop, ((ℓ n : ℝ) + (l : ℝ)) / (n : ℝ) * gallagerG W ρ < δ / 3 :=
      hG_frac0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3))
    have hev3 : ∀ᶠ n in atTop, Real.log (M n : ℝ) / (n : ℝ) < R + δ / (3 * ρ) :=
      hM_rate.eventually (gt_mem_nhds (by linarith [div_pos hδ_pos (by linarith : 0 < 3 * ρ)]))
    have hev4 : ∀ᶠ n : ℕ in atTop, (Real.log 2 + ρ * Real.log 2) / (n : ℝ) < δ / 3 :=
      hconst0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3))
    filter_upwards [eventually_ge_atTop 1, hev1, hev2, hev3, hev4] with n hn1 h1 h2 h3 h4
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hln : ℓ n + l ≤ n := by
      have hR_lt : ((ℓ n + l : ℕ) : ℝ) < (n : ℝ) := by
        push_cast
        have := (div_lt_one hnR).mp h1
        exact this
      exact_mod_cast hR_lt.le
    have hbound := optDelayedMaxErr_le_list_suffix W hr hk1 (hM n) hln hρ_pos hρk
    have hb_le : b ≤ delayedExpMax W n (M n) (ℓ n) := by
      by_cases hp0 : optDelayedMaxErr W n (M n) (ℓ n) ≤ 0
      · simp [delayedExpMax, errorExponent, hp0]
      · have hp_pos : 0 < optDelayedMaxErr W n (M n) (ℓ n) := lt_of_not_ge hp0
        have hM_Rpos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by have := hM n; omega)
        have h2M_pos : (0 : ℝ) < 2 * (M n : ℝ) := by positivity
        have hrpow_pos : (0 : ℝ) < (2 * (M n : ℝ)) ^ ρ := Real.rpow_pos_of_pos h2M_pos ρ
        have hlog_le : Real.log (optDelayedMaxErr W n (M n) (ℓ n)) ≤
            Real.log 2 + ρ * (Real.log 2 + Real.log (M n : ℝ)) -
              ((n - ℓ n - l : ℕ) : ℝ) * gallagerG W ρ := by
          have hlog1 := Real.log_le_log hp_pos hbound
          rw [Real.log_mul (mul_pos (by norm_num) hrpow_pos).ne' (Real.exp_pos _).ne',
            Real.log_mul (by norm_num) hrpow_pos.ne',
            Real.log_rpow h2M_pos, Real.log_mul (by norm_num) hM_Rpos.ne', Real.log_exp] at hlog1
          linarith
        have hsub : ((n - ℓ n - l : ℕ) : ℝ) = (n : ℝ) - ((ℓ n : ℝ) + (l : ℝ)) := by
          have h1' : ℓ n ≤ n := by omega
          have h2' : l ≤ n - ℓ n := by omega
          rw [Nat.cast_sub h2', Nat.cast_sub h1']
          ring
        rw [hsub] at hlog_le
        have hneg_div : b.toReal ≤ -Real.log (optDelayedMaxErr W n (M n) (ℓ n)) / (n : ℝ) := by
          rw [le_div_iff₀ hnR]
          have hrate_mul : Real.log (M n : ℝ) ≤ (n : ℝ) * (R + δ / (3 * ρ)) := by
            linarith [(div_lt_iff₀ hnR).mp h3]
          have hρ_rate : ρ * Real.log (M n : ℝ) ≤ (n : ℝ) * (ρ * R + δ / 3) := by
            have h' := mul_le_mul_of_nonneg_left hrate_mul hρ_pos.le
            have h'' : ρ * ((n : ℝ) * (R + δ / (3 * ρ))) = (n : ℝ) * (ρ * R + δ / 3) := by
              field_simp [hρ_pos.ne']
            linarith
          have hG_mul : ((ℓ n : ℝ) + (l : ℝ)) * gallagerG W ρ ≤ (n : ℝ) * (δ / 3) := by
            have h' : ((ℓ n : ℝ) + (l : ℝ)) * gallagerG W ρ / (n : ℝ) ≤ δ / 3 := by
              rw [div_mul_eq_mul_div] at h2; exact h2.le
            linarith [(div_le_iff₀ hnR).mp h']
          have hC_mul : Real.log 2 + ρ * Real.log 2 ≤ (n : ℝ) * (δ / 3) := by
            linarith [(div_lt_iff₀ hnR).mp h4]
          dsimp only [δ] at hρ_rate hG_mul hC_mul
          nlinarith
        rw [← ENNReal.ofReal_toReal hb_ne_top]
        unfold delayedExpMax errorExponent
        simp only [hp0, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal hneg_div
    exact lt_of_lt_of_le hab hb_le
  have hup : ∀ a > spherePackingExp W R, ∀ᶠ n in atTop, delayedExpAv W n (M n) (ℓ n) < a := by
    intro a ha
    filter_upwards [hstd.eventually (gt_mem_nhds ha)] with n hn
    exact lt_of_le_of_lt (delayedExpAv_le_expAv W n (M n) (ℓ n) (hM n) (hℓ1 n)) hn
  have htend_av : Tendsto (fun n => delayedExpAv W n (M n) (ℓ n)) atTop (nhds (spherePackingExp W R)) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => hup a ha⟩
    filter_upwards [hlow a ha] with n hn
    exact lt_of_lt_of_le hn (delayedExpMax_le_delayedExpAv W n (M n) (ℓ n) (hM n))
  have htend_max : Tendsto (fun n => delayedExpMax W n (M n) (ℓ n)) atTop (nhds (spherePackingExp W R)) := by
    rw [tendsto_order]
    refine ⟨fun a ha => hlow a ha, fun a ha => ?_⟩
    filter_upwards [hup a ha] with n hn
    exact lt_of_le_of_lt (delayedExpMax_le_delayedExpAv W n (M n) (ℓ n) (hM n)) hn
  exact ⟨htend_av, htend_max⟩

/-- **Super-critical delayed feedback limit for `exactMsgCount n R = ⌈exp(n R)⌉` (`DI §4`)**. -/
theorem delayed_superCritical_tendsto {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : R0 W < R)
    (ℓ : ℕ → ℕ) (hℓ1 : ∀ n, 1 ≤ ℓ n)
    (hℓ_lim : Tendsto (fun n : ℕ => (ℓ n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n => delayedExpAv W n (exactMsgCount n R) (ℓ n)) atTop (nhds (spherePackingExp W R)) ∧
    Tendsto (fun n => delayedExpMax W n (exactMsgCount n R) (ℓ n)) atTop (nhds (spherePackingExp W R)) :=
  delayed_superCritical_tendsto_of_rate W hr hR (fun n => exactMsgCount n R)
    (fun n => exactMsgCount_pos n R) (tendsto_log_exactMsgCount_div ((R0_nonneg W).trans hR.le))
    ℓ hℓ1 hℓ_lim

/-! ### 3. Round-Robin Interleaved Delayed Zero-Error Coding (`DI §4`, `r(W) ≥ 2`, `R < R₀(W)`) -/

/-- **Round-robin `k`-way interleaving of zero-error subcodes**:
    if a standard zero-delay zero-error feedback code of length `L` exists for `m` messages,
    then interleaving `k` independent copies at period `k` yields a `k`-delayed zero-error
    feedback code of length `n ≥ k * L` for `m ^ k` messages. -/
theorem optDelayedMaxErr_interleaved_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n k L m : ℕ} (hk : 1 ≤ k) (hkl : k * L ≤ n) (hm : 1 ≤ m)
    (hzero : optMaxErr W L m = 0) :
    optDelayedMaxErr W n (m ^ k) k = 0 := by
  classical
  obtain ⟨x_pad⟩ := ‹Nonempty X›
  have hm_pos : 0 < m := by omega
  have hk_pos : 0 < k := by omega
  have hmk_pos : 0 < m ^ k := pow_pos hm_pos k
  obtain ⟨C₀, hC₀⟩ := optMaxErr_attained W L m hm_pos
  rw [hzero] at hC₀
  have hC₀_cond : ∀ u : Fin m, condErr W C₀ u = 0 := by
    intro u
    exact le_antisymm ((condErr_le_maxErr W C₀ u).trans (le_of_eq hC₀)) (condErr_nonneg W C₀ u)
  have hC₀_exact : ∀ (u : Fin m) (y : Fin L → Y), 0 < pathProb W C₀.enc u y → C₀.dec y = u := by
    intro u y hp
    by_contra hne
    have hterm : (if C₀.dec y = u then 0 else pathProb W C₀.enc u y) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => by
        split_ifs
        · exact le_rfl
        · exact pathProb_nonneg W C₀.enc u y').mp (hC₀_cond u) y (Finset.mem_univ y)
    simp only [hne, ↓reduceIte] at hterm
    linarith
  have hcard : Fintype.card (Fin k → Fin m) = m ^ k := by simp
  let msgEquiv : Fin (m ^ k) ≃ (Fin k → Fin m) := (Fintype.equivFinOfCardEq hcard).symm
  have hslot_lt : ∀ (r : Fin L) (c : Fin k), r.1 * k + c.1 < n := by
    intro r c
    have h1 : (r.1 + 1) * k ≤ L * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt r.2)
    have h2 : r.1 * k + k = (r.1 + 1) * k := by ring
    have h3 : L * k = k * L := mul_comm L k
    omega
  have hdiv_lt : ∀ {t : ℕ}, t < k * L → t / k < L := fun ht =>
    Nat.div_lt_of_lt_mul ht
  have hprev_lt : ∀ (t : ℕ) (s : Fin (t / k)), s.1 * k + t % k < t + 1 - k := by
    intro t s
    have hdm : k * (t / k) + t % k = t := Nat.div_add_mod t k
    have hs1 : (s.1 + 1) * k ≤ (t / k) * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt s.2)
    have hc1 : s.1 * k + k = (s.1 + 1) * k := by ring
    have hc2 : (t / k) * k = k * (t / k) := mul_comm _ _
    omega
  let enc : DelayedFeedbackEncoder X Y n (m ^ k) k :=
    { encode := fun step msg pref =>
        if h : step.1 < k * L then
          let r : Fin L := ⟨step.1 / k, hdiv_lt h⟩
          let c : Fin k := ⟨step.1 % k, Nat.mod_lt step.1 hk_pos⟩
          let subPref : Fin r.1 → Y := fun s => pref ⟨s.1 * k + c.1, hprev_lt step.1 s⟩
          C₀.enc.encode r (msgEquiv msg c) subPref
        else x_pad }
  let dec : FeedbackDecoder Y n (m ^ k) := fun y =>
    msgEquiv.symm fun c : Fin k => C₀.dec (fun r : Fin L => y ⟨r.1 * k + c.1, hslot_lt r c⟩)
  let C : DelayedFeedbackCode X Y n (m ^ k) k := ⟨enc, dec⟩
  have hcond0 : ∀ msg : Fin (m ^ k), delayedCondErr W C msg = 0 := by
    intro msg
    unfold delayedCondErr
    refine Finset.sum_eq_zero fun y _ => ?_
    rcases eq_or_lt_of_le (delayedPathProb_nonneg W C.enc msg y) with hp0 | hppos
    · rw [← hp0]; simp
    · have hstep_pos : ∀ step : Fin n,
          0 < W.prob (C.enc.encode step msg (delayedPrefixOf y step)) (y step) := by
        intro step
        by_contra hle; push Not at hle
        have h0 : W.prob (C.enc.encode step msg (delayedPrefixOf y step)) (y step) = 0 :=
          le_antisymm hle (W.nonneg _ _)
        have hp_zero : delayedPathProb W C.enc msg y = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ step) h0
        linarith
      have hdec_c : ∀ c : Fin k,
          C₀.dec (fun r : Fin L => y ⟨r.1 * k + c.1, hslot_lt r c⟩) = msgEquiv msg c := by
        intro c
        let y_c : Fin L → Y := fun r => y ⟨r.1 * k + c.1, hslot_lt r c⟩
        apply hC₀_exact (msgEquiv msg c) y_c
        unfold pathProb
        refine Finset.prod_pos fun r _ => ?_
        let step : Fin n := ⟨r.1 * k + c.1, hslot_lt r c⟩
        have hlt_kl : step.1 < k * L := by
          have h1 : (r.1 + 1) * k ≤ L * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt r.2)
          have h2 : r.1 * k + k = (r.1 + 1) * k := by ring
          have h3 : L * k = k * L := mul_comm L k
          dsimp only [step]; omega
        have hrew : r.1 * k + c.1 = c.1 + k * r.1 := by ring
        have hq : step.1 / k = r.1 := by
          dsimp only [step]
          rw [hrew, Nat.add_mul_div_left _ _ hk_pos, Nat.div_eq_of_lt c.2, zero_add]
        have hmod : step.1 % k = c.1 := by
          dsimp only [step]
          rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
        have henc_eq : C.enc.encode step msg (delayedPrefixOf y step) =
            C₀.enc.encode r (msgEquiv msg c) (prefixOf y_c r) := by
          change (if h : step.1 < k * L then
            C₀.enc.encode ⟨step.1 / k, hdiv_lt h⟩ (msgEquiv msg ⟨step.1 % k, Nat.mod_lt step.1 hk_pos⟩)
              (fun s => delayedPrefixOf y step ⟨s.1 * k + step.1 % k, hprev_lt step.1 s⟩)
            else x_pad) = _
          simp only [hlt_kl, ↓reduceDIte]
          have hr_eq : (⟨step.1 / k, hdiv_lt hlt_kl⟩ : Fin L) = r := Fin.ext hq
          have hc_eq : (⟨step.1 % k, Nat.mod_lt step.1 hk_pos⟩ : Fin k) = c := Fin.ext hmod
          have hcongr_enc : ∀ (r₁ r₂ : Fin L) (c₁ c₂ : Fin k) (p₁ : Fin r₁.1 → Y) (p₂ : Fin r₂.1 → Y)
              (hrr : r₁ = r₂) (hcc : c₁ = c₂),
              (∀ s : Fin r₁.1, p₁ s = p₂ ⟨s.1, by rw [← hrr]; exact s.2⟩) →
              C₀.enc.encode r₁ (msgEquiv msg c₁) p₁ = C₀.enc.encode r₂ (msgEquiv msg c₂) p₂ := by
            rintro r₁ _ c₁ _ p₁ p₂ rfl rfl hp
            congr 1
            funext s
            exact hp s
          refine hcongr_enc _ _ _ _ _ _ hr_eq hc_eq fun s => ?_
          dsimp only [delayedPrefixOf, prefixOf, y_c]
          congr 1; apply Fin.ext; dsimp only; rw [hmod]
        have hpos_step := hstep_pos step
        rw [henc_eq] at hpos_step
        exact hpos_step
      have hdec_eq : C.dec y = msg := by
        change msgEquiv.symm (fun c : Fin k => C₀.dec (fun r : Fin L => y ⟨r.1 * k + c.1, hslot_lt r c⟩)) = msg
        simp_rw [hdec_c]
        exact msgEquiv.symm_apply_apply msg
      simp [hdec_eq]
  have hmax0 : delayedMaxErr W C = 0 := by
    simp only [delayedMaxErr, hmk_pos, ↓reduceDIte]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun msg _ => le_of_eq (hcond0 msg)
    · have h0 := Finset.le_sup' (delayedCondErr W C) (Finset.mem_univ (⟨0, hmk_pos⟩ : Fin (m ^ k)))
      linarith [hcond0 ⟨0, hmk_pos⟩]
  exact le_antisymm ((optDelayedMaxErr_le W C).trans (le_of_eq hmax0))
    (optDelayedMaxErr_nonneg W n (m ^ k) k hmk_pos)

/-- **Sub-critical delayed zero-error theorem (`DI §4`)**:
    for `2 ≤ disjointSupportCount W`, `0 ≤ R < R₀(W)`, `∀ n, 1 ≤ ℓ n`, and `(ℓ n : ℝ) / n → 0`,
    exact zero error holds for all sufficiently large blocklengths `n` at message count
    `exactMsgCount n R = ⌈exp(n R)⌉`. -/
theorem delayed_zero_error_of_lt_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < R0 W)
    (ℓ : ℕ → ℕ) (hℓ1 : ∀ n, 1 ≤ ℓ n)
    (hℓ_lim : Tendsto (fun n : ℕ => (ℓ n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    ∀ᶠ n in atTop, optDelayedMaxErr W n (exactMsgCount n R) (ℓ n) = 0 := by
  have hL_tend : Tendsto (fun n : ℕ => n / ℓ n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    have hpos : (0 : ℝ) < 1 / ((B + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hℓ_lim.eventually (gt_mem_nhds hpos))
    refine ⟨max 1 N, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
    have hnN : N ≤ n := le_trans (le_max_right 1 N) hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hB1 : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    have hlt := hN n hnN
    have hmul : (ℓ n : ℝ) * ((B + 1 : ℕ) : ℝ) < (n : ℝ) := by
      have h1 := (div_lt_div_iff₀ hnR hB1).mp hlt
      linarith
    have hnat : ℓ n * (B + 1) < n := by exact_mod_cast hmul
    have hble : B * ℓ n ≤ n := by
      have : B * ℓ n ≤ ℓ n * (B + 1) := by nlinarith
      omega
    exact (Nat.le_div_iff_mul_le (hℓ1 n)).mpr hble
  have hfill_tend : Tendsto (fun n : ℕ => ((ℓ n * (n / ℓ n) : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have hlo : Tendsto (fun n : ℕ => (1 : ℝ) - (ℓ n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hℓ_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hdm : ℓ n * (n / ℓ n) + n % ℓ n = n := Nat.div_add_mod n (ℓ n)
      have hmod : n % ℓ n < ℓ n := Nat.mod_lt n (hℓ1 n)
      have hR_ge : (n : ℝ) - (ℓ n : ℝ) ≤ ((ℓ n * (n / ℓ n) : ℕ) : ℝ) := by
        have hdmR : ((ℓ n * (n / ℓ n) : ℕ) : ℝ) + (n % ℓ n : ℝ) = (n : ℝ) := by exact_mod_cast hdm
        have hmodR : (n % ℓ n : ℝ) < (ℓ n : ℝ) := by exact_mod_cast hmod
        linarith
      rw [le_div_iff₀ hnR, sub_mul, one_mul, div_mul_cancel₀ _ hnR.ne']
      exact hR_ge
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hle : ℓ n * (n / ℓ n) ≤ n := Nat.mul_div_le n (ℓ n)
      rw [div_le_one hnR]
      exact_mod_cast hle
  let R' : ℝ := (R + R0 W) / 2
  have hR'_gt : R < R' := by dsimp only [R']; linarith
  have hR'_lt : R' < R0 W := by dsimp only [R']; linarith
  have hR'_nn : 0 ≤ R' := by linarith
  have hev_sub : ∀ᶠ n in atTop, optMaxErr W (n / ℓ n) (exactMsgCount (n / ℓ n) R') = 0 :=
    (hL_tend.eventually (zero_error_of_lt_R0 W hr hR'_nn hR'_lt)).mono fun _ h => h.1
  have hrate_tend : Tendsto (fun n : ℕ => ((ℓ n * (n / ℓ n) : ℕ) : ℝ) / (n : ℝ) * R') atTop (nhds R') := by
    simpa using hfill_tend.mul_const R'
  have hev_rate : ∀ᶠ n in atTop, (R + R') / 2 < ((ℓ n * (n / ℓ n) : ℕ) : ℝ) / (n : ℝ) * R' :=
    hrate_tend.eventually (lt_mem_nhds (by linarith))
  have hgap : 0 < (R' - R) / 2 := by linarith
  let N_log : ℕ := max 1 (Nat.ceil (Real.log 2 / ((R' - R) / 2)) + 1)
  filter_upwards [eventually_ge_atTop N_log, hev_sub, hev_rate] with n hn_ge hsub hrate
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hM_le_pow : exactMsgCount n R ≤ (exactMsgCount (n / ℓ n) R') ^ (ℓ n) := by
    have hlog2 : Real.log 2 ≤ (n : ℝ) * ((R' - R) / 2) := by
      have hnat : Nat.ceil (Real.log 2 / ((R' - R) / 2)) ≤ n := by omega
      have hceil : Real.log 2 / ((R' - R) / 2) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
      have h1 := (div_le_iff₀ hgap).mp hceil
      linarith
    have hrate_mul : (n : ℝ) * ((R + R') / 2) ≤ ((ℓ n * (n / ℓ n) : ℕ) : ℝ) * R' := by
      have h1 : ((ℓ n * (n / ℓ n) : ℕ) : ℝ) * R' / (n : ℝ) ≥ (R + R') / 2 := by
        rw [div_mul_eq_mul_div] at hrate; exact hrate.le
      linarith [(le_div_iff₀ hnR).mp h1]
    have hexp_arg : (n : ℝ) * R + Real.log 2 ≤ ((ℓ n * (n / ℓ n) : ℕ) : ℝ) * R' := by linarith
    have hexp1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (mul_nonneg hnR.le hR0)
    have hceil_le : (exactMsgCount n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
      dsimp only [exactMsgCount]
      linarith [Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le]
    have hR_le : (exactMsgCount n R : ℝ) ≤ (((exactMsgCount (n / ℓ n) R') ^ (ℓ n) : ℕ) : ℝ) := by
      calc (exactMsgCount n R : ℝ)
          ≤ 2 * Real.exp ((n : ℝ) * R) := hceil_le
        _ = Real.exp ((n : ℝ) * R + Real.log 2) := by
            rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm]
        _ ≤ Real.exp (((ℓ n * (n / ℓ n) : ℕ) : ℝ) * R') := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp (((n / ℓ n : ℕ) : ℝ) * R')) ^ (ℓ n) := by
            rw [Nat.cast_mul, mul_assoc, Real.exp_nat_mul]
        _ ≤ ((exactMsgCount (n / ℓ n) R' : ℝ)) ^ (ℓ n) :=
            pow_le_pow_left₀ (Real.exp_pos _).le (Nat.le_ceil _) (ℓ n)
        _ = (((exactMsgCount (n / ℓ n) R') ^ (ℓ n) : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hR_le
  have hzero_big : optDelayedMaxErr W n ((exactMsgCount (n / ℓ n) R') ^ (ℓ n)) (ℓ n) = 0 :=
    optDelayedMaxErr_interleaved_zero W (hℓ1 n) (Nat.mul_div_le n (ℓ n))
      (exactMsgCount_pos (n / ℓ n) R') hsub
  have hle0 : optDelayedMaxErr W n (exactMsgCount n R) (ℓ n) ≤ 0 :=
    (optDelayedMaxErr_mono_M W (exactMsgCount_pos n R) hM_le_pow).trans (le_of_eq hzero_big)
  exact le_antisymm hle0 (optDelayedMaxErr_nonneg W n (exactMsgCount n R) (ℓ n) (exactMsgCount_pos n R))

/-- Exponent form of `delayed_zero_error_of_lt_R0`. -/
theorem delayed_zero_error_exp_eq_top_of_lt_R0 {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < R0 W)
    (ℓ : ℕ → ℕ) (hℓ1 : ∀ n, 1 ≤ ℓ n)
    (hℓ_lim : Tendsto (fun n : ℕ => (ℓ n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    ∀ᶠ n in atTop,
      delayedExpMax W n (exactMsgCount n R) (ℓ n) = ⊤ ∧
      delayedExpAv W n (exactMsgCount n R) (ℓ n) = ⊤ := by
  filter_upwards [delayed_zero_error_of_lt_R0 W hr hR0 hR ℓ hℓ1 hℓ_lim] with n h0
  have havg0 : optDelayedAvgErr W n (exactMsgCount n R) (ℓ n) = 0 :=
    le_antisymm ((optDelayedAvgErr_le_optDelayedMaxErr W n (exactMsgCount n R) (ℓ n)
      (exactMsgCount_pos n R)).trans (le_of_eq h0))
      (optDelayedAvgErr_nonneg W n (exactMsgCount n R) (ℓ n) (exactMsgCount_pos n R))
  exact ⟨by simp [delayedExpMax, errorExponent, h0], by simp [delayedExpAv, errorExponent, havg0]⟩

/-! ### 4. Channel Perturbation Stability (`DI §5`, reusing `RateChecks.Boundary.row_lower`) -/

/-- Entrywise `L^∞` channel distance `Δ(U, W) = max_{x, y} |U(y | x) - W(y | x)|`. -/
noncomputable def channelDist {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) : ℝ :=
  Finset.univ.sup'
    (by
      obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨y, _⟩ := W.supp_nonempty x
      exact ⟨(x, y), Finset.mem_univ _⟩)
    (fun p : X × Y => |U.prob p.1 p.2 - W.prob p.1 p.2|)

lemma abs_prob_sub_le_channelDist {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) (x : X) (y : Y) :
    |U.prob x y - W.prob x y| ≤ channelDist U W :=
  Finset.le_sup' (fun p : X × Y => |U.prob p.1 p.2 - W.prob p.1 p.2|) (Finset.mem_univ (x, y))

lemma channelDist_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) : 0 ≤ channelDist U W := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, _⟩ := W.supp_nonempty x
  exact (abs_nonneg _).trans (abs_prob_sub_le_channelDist U W x y)

/-- Pointwise multiplicative domination `(1 - Δ / W.minPos) * W(y | x) ≤ U(y | x)`,
    reusing `RateChecks.Boundary.row_lower`. -/
lemma prob_ge_mul_of_perturbation {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ x y, |U.prob x y - W.prob x y| ≤ Δ) (x : X) (y : Y) :
    (1 - Δ / W.minPos) * W.prob x y ≤ U.prob x y := by
  by_cases hpos : 0 < W.prob x y
  · have hd : W.prob x y - U.prob x y ≤ Δ := by
      linarith [(abs_le.mp (hΔ x y)).1]
    exact RateChecks.Boundary.row_lower W.minPos_pos (W.minPos_le hpos) hd hΔ0
  · have hw0 : W.prob x y = 0 := le_antisymm (not_lt.mp hpos) (W.nonneg x y)
    rw [hw0, mul_zero]
    exact U.nonneg x y

lemma supp_subset_of_perturbation {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ_lt : Δ < W.minPos)
    (hΔ : ∀ x y, |U.prob x y - W.prob x y| ≤ Δ) (x : X) :
    W.supp x ⊆ U.supp x := by
  intro y hy
  rw [W.mem_supp_iff] at hy
  rw [U.mem_supp_iff]
  have hc : 0 < 1 - Δ / W.minPos := sub_pos.mpr ((div_lt_one W.minPos_pos).mpr hΔ_lt)
  exact lt_of_lt_of_le (mul_pos hc hy) (prob_ge_mul_of_perturbation U W hΔ0 hΔ x y)

lemma pairwiseIntersecting_of_perturbation {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) (hpi : W.PairwiseIntersecting)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ_lt : Δ < W.minPos)
    (hΔ : ∀ x y, |U.prob x y - W.prob x y| ≤ Δ) :
    U.PairwiseIntersecting := by
  intro x x'
  obtain ⟨y, hy1, hy2⟩ := hpi x x'
  have hsub1 := supp_subset_of_perturbation U W hΔ0 hΔ_lt hΔ x ((W.mem_supp_iff x y).mpr hy1)
  have hsub2 := supp_subset_of_perturbation U W hΔ0 hΔ_lt hΔ x' ((W.mem_supp_iff x' y).mpr hy2)
  exact ⟨y, (U.mem_supp_iff x y).mp hsub1, (U.mem_supp_iff x' y).mp hsub2⟩

private lemma prod_le_prod_nn_delay {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

lemma pathProb_ge_pow_mul_of_perturbation {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ_lt : Δ < W.minPos)
    (hΔ : ∀ x y, |U.prob x y - W.prob x y| ≤ Δ)
    {n M : ℕ} (enc : FeedbackEncoder X Y n M) (m : Fin M) (y : Fin n → Y) :
    (1 - Δ / W.minPos) ^ n * pathProb W enc m y ≤ pathProb U enc m y := by
  have hc_nn : 0 ≤ 1 - Δ / W.minPos :=
    sub_nonneg.mpr ((div_le_one W.minPos_pos).mpr hΔ_lt.le)
  unfold pathProb
  have hconst : (1 - Δ / W.minPos) ^ n = ∏ _t : Fin n, (1 - Δ / W.minPos) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hconst, ← Finset.prod_mul_distrib]
  exact prod_le_prod_nn_delay Finset.univ _ _
    (fun t _ => mul_nonneg hc_nn (W.nonneg _ _))
    (fun t _ => prob_ge_mul_of_perturbation U W hΔ0 hΔ _ _)

lemma avgErr_ge_pow_mul_of_perturbation {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ_lt : Δ < W.minPos)
    (hΔ : ∀ x y, |U.prob x y - W.prob x y| ≤ Δ)
    {n M : ℕ} (C : FeedbackCode X Y n M) :
    (1 - Δ / W.minPos) ^ n * avgErr W C ≤ avgErr U C := by
  have hc_nn : 0 ≤ 1 - Δ / W.minPos :=
    sub_nonneg.mpr ((div_le_one W.minPos_pos).mpr hΔ_lt.le)
  have hcond : ∀ m : Fin M, (1 - Δ / W.minPos) ^ n * condErr W C m ≤ condErr U C m := by
    intro m
    unfold condErr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · rw [mul_zero]
    · exact pathProb_ge_pow_mul_of_perturbation U W hΔ0 hΔ_lt hΔ C.enc m y
  unfold avgErr
  rw [mul_div_assoc', Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => hcond m) (Nat.cast_nonneg M)

lemma maxErr_ge_pow_mul_of_perturbation {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ_lt : Δ < W.minPos)
    (hΔ : ∀ x y, |U.prob x y - W.prob x y| ≤ Δ)
    {n M : ℕ} (C : FeedbackCode X Y n M) :
    (1 - Δ / W.minPos) ^ n * maxErr W C ≤ maxErr U C := by
  have hc_nn : 0 ≤ 1 - Δ / W.minPos :=
    sub_nonneg.mpr ((div_le_one W.minPos_pos).mpr hΔ_lt.le)
  have hcond : ∀ m : Fin M, (1 - Δ / W.minPos) ^ n * condErr W C m ≤ condErr U C m := by
    intro m
    unfold condErr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · rw [mul_zero]
    · exact pathProb_ge_pow_mul_of_perturbation U W hΔ0 hΔ_lt hΔ C.enc m y
  unfold maxErr
  split_ifs with hM
  · obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) (condErr W C)
    rw [hm₀]
    exact (hcond m₀).trans (Finset.le_sup' (condErr U C) (Finset.mem_univ m₀))
  · rw [mul_zero]

private lemma feedbackCode_isEmpty_of_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (n : ℕ) : IsEmpty (FeedbackCode X Y n 0) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, _⟩ := W.supp_nonempty x
  exact ⟨fun C => Fin.elim0 (C.dec fun _ => y)⟩

/-- **Channel perturbation upper bound (`DI §5` upper half, general `Δ < W.minPos`)**:
    for EVERY `n M : ℕ`,
    - `(1 - Δ / W.minPos) ^ n * optAvgErr W n M ≤ optAvgErr U n M`,
    - `(1 - Δ / W.minPos) ^ n * optMaxErr W n M ≤ optMaxErr U n M`,
    - `expAv U n M ≤ expAv W n M + ENNReal.ofReal (-Real.log (1 - Δ / W.minPos))`,
    - and whenever `0 < optAvgErr W n M`,
      `expAvReal U n M ≤ expAvReal W n M - Real.log (1 - Δ / W.minPos)`. -/
theorem channel_perturbation_upper_of_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ_lt : Δ < W.minPos)
    (hΔ : ∀ x y, |U.prob x y - W.prob x y| ≤ Δ) :
    (∀ n M : ℕ, (1 - Δ / W.minPos) ^ n * optAvgErr W n M ≤ optAvgErr U n M) ∧
    (∀ n M : ℕ, (1 - Δ / W.minPos) ^ n * optMaxErr W n M ≤ optMaxErr U n M) ∧
    (∀ n M : ℕ, expAv U n M ≤ expAv W n M + ENNReal.ofReal (-Real.log (1 - Δ / W.minPos))) ∧
    (∀ n M : ℕ, 0 < optAvgErr W n M →
      expAvReal U n M ≤ expAvReal W n M - Real.log (1 - Δ / W.minPos)) := by
  have hc_pos : 0 < 1 - Δ / W.minPos := sub_pos.mpr ((div_lt_one W.minPos_pos).mpr hΔ_lt)
  have hc_le1 : 1 - Δ / W.minPos ≤ 1 := sub_le_self 1 (div_nonneg hΔ0 W.minPos_pos.le)
  have hlogc_le0 : Real.log (1 - Δ / W.minPos) ≤ 0 := Real.log_nonpos hc_pos.le hc_le1
  have havg : ∀ n M : ℕ, (1 - Δ / W.minPos) ^ n * optAvgErr W n M ≤ optAvgErr U n M := by
    intro n M
    by_cases hM : 0 < M
    · obtain ⟨C, hC⟩ := optAvgErr_attained U n M hM
      rw [← hC]
      exact (mul_le_mul_of_nonneg_left (optAvgErr_le W C) (pow_nonneg hc_pos.le n)).trans
        (avgErr_ge_pow_mul_of_perturbation U W hΔ0 hΔ_lt hΔ C)
    · have hM0 : M = 0 := by omega
      subst hM0
      have : IsEmpty (FeedbackCode X Y n 0) := feedbackCode_isEmpty_of_zero W n
      simp [optAvgErr, Set.range_eq_empty]
  have hmax : ∀ n M : ℕ, (1 - Δ / W.minPos) ^ n * optMaxErr W n M ≤ optMaxErr U n M := by
    intro n M
    by_cases hM : 0 < M
    · obtain ⟨C, hC⟩ := optMaxErr_attained U n M hM
      rw [← hC]
      exact (mul_le_mul_of_nonneg_left (optMaxErr_le W C) (pow_nonneg hc_pos.le n)).trans
        (maxErr_ge_pow_mul_of_perturbation U W hΔ0 hΔ_lt hΔ C)
    · have hM0 : M = 0 := by omega
      subst hM0
      have : IsEmpty (FeedbackCode X Y n 0) := feedbackCode_isEmpty_of_zero W n
      simp [optMaxErr, Set.range_eq_empty]
  have hreal : ∀ n M : ℕ, 0 < optAvgErr W n M →
      expAvReal U n M ≤ expAvReal W n M - Real.log (1 - Δ / W.minPos) := by
    intro n M hposW
    by_cases hn : n = 0
    · subst hn
      simp only [expAvReal, Nat.cast_zero, div_zero, neg_zero, zero_mul, zero_sub]
      linarith
    · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hpow_pos : 0 < (1 - Δ / W.minPos) ^ n := pow_pos hc_pos n
      have hmul_pos : 0 < (1 - Δ / W.minPos) ^ n * optAvgErr W n M := mul_pos hpow_pos hposW
      have hlog := Real.log_le_log hmul_pos (havg n M)
      rw [Real.log_mul hpow_pos.ne' hposW.ne', Real.log_pow] at hlog
      unfold expAvReal
      have h1 := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (by positivity : 0 ≤ 1 / (n : ℝ))
      have hsimpl : (1 / (n : ℝ)) * -((n : ℝ) * Real.log (1 - Δ / W.minPos) + Real.log (optAvgErr W n M)) =
          -(1 / (n : ℝ)) * Real.log (optAvgErr W n M) - Real.log (1 - Δ / W.minPos) := by
        field_simp [hnR.ne']
        ring
      linarith
  have henn : ∀ n M : ℕ,
      expAv U n M ≤ expAv W n M + ENNReal.ofReal (-Real.log (1 - Δ / W.minPos)) := by
    intro n M
    by_cases hW0 : optAvgErr W n M ≤ 0
    · simp [expAv, errorExponent, hW0]
    · have hposW : 0 < optAvgErr W n M := lt_of_not_ge hW0
      have hposU : 0 < optAvgErr U n M :=
        lt_of_lt_of_le (mul_pos (pow_pos hc_pos n) hposW) (havg n M)
      rw [expAv_eq_ofReal U hposU, expAv_eq_ofReal W hposW]
      have hR := hreal n M hposW
      have hadd := ENNReal.ofReal_le_ofReal hR
      have hsub_eq : expAvReal W n M - Real.log (1 - Δ / W.minPos) =
          expAvReal W n M + (-Real.log (1 - Δ / W.minPos)) := by ring
      rw [hsub_eq] at hadd
      exact hadd.trans (ENNReal.ofReal_add_le)
  exact ⟨havg, hmax, henn, hreal⟩

/-- **Channel perturbation upper bound (`DI §5` upper half, in terms of `channelDist U W`)**. -/
theorem channel_perturbation_upper {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) (hΔ_lt : channelDist U W < W.minPos) :
    (∀ n M : ℕ, (1 - channelDist U W / W.minPos) ^ n * optAvgErr W n M ≤ optAvgErr U n M) ∧
    (∀ n M : ℕ, (1 - channelDist U W / W.minPos) ^ n * optMaxErr W n M ≤ optMaxErr U n M) ∧
    (∀ n M : ℕ, expAv U n M ≤ expAv W n M + ENNReal.ofReal (-Real.log (1 - channelDist U W / W.minPos))) ∧
    (∀ n M : ℕ, 0 < optAvgErr W n M →
      expAvReal U n M ≤ expAvReal W n M - Real.log (1 - channelDist U W / W.minPos)) :=
  channel_perturbation_upper_of_le U W (channelDist_nonneg U W) hΔ_lt
    (abs_prob_sub_le_channelDist U W)

/-- **`DI §5` specialization for `r(W) = 1` (`disjointSupportCount W = 1`)**:
    any channel `U` within `channelDist U W < W.minPos` also satisfies `disjointSupportCount U = 1`,
    and for every `n : ℕ` and `2 ≤ M`,
    `expAvReal U n M ≤ expAvReal W n M - Real.log (1 - channelDist U W / W.minPos)`. -/
theorem channel_perturbation_upper_of_r_eq_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (U W : DMC X Y) (hr : disjointSupportCount W = 1) (hΔ_lt : channelDist U W < W.minPos) :
    disjointSupportCount U = 1 ∧
    (∀ n M : ℕ, 2 ≤ M →
      expAvReal U n M ≤ expAvReal W n M - Real.log (1 - channelDist U W / W.minPos)) := by
  have hpiW : W.PairwiseIntersecting :=
    (disjointSupportCount_eq_one_iff_pairwiseIntersecting W).mp hr
  have hpiU : U.PairwiseIntersecting :=
    pairwiseIntersecting_of_perturbation U W hpiW (channelDist_nonneg U W) hΔ_lt
      (abs_prob_sub_le_channelDist U W)
  refine ⟨(disjointSupportCount_eq_one_iff_pairwiseIntersecting U).mpr hpiU, fun n M hM => ?_⟩
  exact (channel_perturbation_upper U W hΔ_lt).2.2.2 n M
    (optAvgErr_pos_of_pairwiseIntersecting W hpiW n M hM)

end FeedbackDMC.TrackC
