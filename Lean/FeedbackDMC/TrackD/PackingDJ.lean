module

public import FeedbackDMC.TrackD.LimitPricesCS

/-!
# Zero-Error Feedback Packing `A_j`, Limit Ratio `α`, and Endpoint Bounds `B_Y`, `B_*` (DJ §2–3)

Formalizes the integer zero-error packing recursion and endpoint divergence values from `DJ` §2–3:
1. One-step integer packing operator `zeroErrStep W b` with exact linear-programming sandwich
   `κ * b - |X| ≤ zeroErrStep W b ≤ κ * b`, `zeroErrStep W 1 = disjointSupportCount W`,
   and `disjointSupportCount W * b ≤ zeroErrStep W b`.
2. Maximum zero-error feedback message count `zeroErrMaxMsg W j` (`A_j`), proved finite
   (`≤ ⌊κ^j⌋`), attained by a deterministic zero-error feedback code, and satisfying
   `A_0 = 1`, `A_1 = r(W)`, `A_{j+1} = zeroErrStep W (A_j)`, `r(W)^j ≤ A_j ≤ κ^j`,
   and super-multiplicativity `A_{j₁} * A_{j₂} ≤ A_{j₁ + j₂}`.
3. Normalized limit `alphaPack W := liminf (A_j / κ^j)` with monotone convergence
   `A_j / κ^j → alphaPack W`, explicit finite-level sandwich
   `A_j / κ^j - |X| / ((κ - 1) κ^j) ≤ alphaPack W ≤ A_j / κ^j`, and strict interior bounds
   `0 < alphaPack W < 1` whenever `2 ≤ disjointSupportCount W < kappa W`.
4. Endpoint max-min divergence values `B_Y W` (on `Π × 𝒬`) and `B_star W` (on `Π_* × 𝒬`),
   saddle-point attainment, `B_Y W = lim_{ρ → ∞} (G_W(ρ) - ρ R₀) ≤ E_sp(W, R₀)`, and
   `0 ≤ B_Y W ≤ B_star W ≤ W.L`.
-/

@[expose] public section

namespace FeedbackDMC.TrackD

open Finset BigOperators Filter Topology

/-! ### 1. Zero-Error Feedback Code Characterization & One-Step Packing Operator `T(b)` -/

/-- A length-`j` feedback encoder separates `M` messages with zero error iff no output sequence
    has strictly positive path probability under two distinct messages. -/
def IsZeroErrEncoder {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {j M : ℕ} (enc : FeedbackEncoder X Y j M) : Prop :=
  ∀ (y : Fin j → Y) (m₁ m₂ : Fin M),
    0 < pathProb W enc m₁ y → 0 < pathProb W enc m₂ y → m₁ = m₂

lemma optMaxErr_eq_zero_iff_exists_zeroErrEncoder {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j M : ℕ) (hM : 0 < M) :
    optMaxErr W j M = 0 ↔ ∃ enc : FeedbackEncoder X Y j M, IsZeroErrEncoder W enc := by
  classical
  constructor
  · intro hopt
    obtain ⟨C, hC⟩ := optMaxErr_attained W j M hM
    rw [hopt] at hC
    refine ⟨C.enc, fun y m₁ m₂ hp₁ hp₂ => ?_⟩
    have hcond0 : ∀ m : Fin M, condErr W C m = 0 := fun m =>
      le_antisymm ((condErr_le_maxErr W C m).trans (le_of_eq hC)) (condErr_nonneg W C m)
    have hdec : ∀ m : Fin M, 0 < pathProb W C.enc m y → C.dec y = m := by
      intro m hpm
      have hterm0 : (if C.dec y = m then 0 else pathProb W C.enc m y) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => by
          split_ifs <;> [exact le_rfl; exact pathProb_nonneg W C.enc m y'])).mp (hcond0 m) y
          (Finset.mem_univ y)
      by_contra hne
      simp only [hne, ↓reduceIte] at hterm0
      linarith
    exact (hdec m₁ hp₁).symm.trans (hdec m₂ hp₂)
  · rintro ⟨enc, henc⟩
    let dec : FeedbackDecoder Y j M := fun y =>
      if h : ∃ m : Fin M, 0 < pathProb W enc m y then Classical.choose h else ⟨0, hM⟩
    let C : FeedbackCode X Y j M := ⟨enc, dec⟩
    have hmax0 : maxErr W C = 0 := by
      apply le_antisymm _ (maxErr_nonneg W C)
      simp only [maxErr, hM, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun m _ => ?_
      unfold condErr
      refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
      by_cases hpm : 0 < pathProb W enc m y
      · have hex : ∃ m' : Fin M, 0 < pathProb W enc m' y := ⟨m, hpm⟩
        have hdeq : C.dec y = m := by
          dsimp only [C, dec]
          simp only [hex, ↓reduceDIte]
          exact henc y (Classical.choose hex) m (Classical.choose_spec hex) hpm
        simp [hdeq]
      · have hp0 : pathProb W enc m y = 0 :=
          le_antisymm (not_lt.mp hpm) (pathProb_nonneg W enc m y)
        simp [C, hp0]
    exact le_antisymm ((optMaxErr_le W C).trans (le_of_eq hmax0)) (optMaxErr_nonneg W j M hM)

lemma zeroErrEncoder_mono_M {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {j M₁ M₂ : ℕ} (hle : M₁ ≤ M₂)
    {enc : FeedbackEncoder X Y j M₂} (henc : IsZeroErrEncoder W enc) :
    IsZeroErrEncoder W (⟨fun t m pref => enc.encode t (Fin.castLE hle m) pref⟩ :
      FeedbackEncoder X Y j M₁) := by
  intro y m₁ m₂ hp₁ hp₂
  have h1 : pathProb W enc (Fin.castLE hle m₁) y =
      pathProb W ⟨fun t m pref => enc.encode t (Fin.castLE hle m) pref⟩ m₁ y := rfl
  have h2 : pathProb W enc (Fin.castLE hle m₂) y =
      pathProb W ⟨fun t m pref => enc.encode t (Fin.castLE hle m) pref⟩ m₂ y := rfl
  rw [← h1] at hp₁
  rw [← h2] at hp₂
  exact Fin.castLE_injective hle (henc y _ _ hp₁ hp₂)

/-- One-step integer packing operator (`DJ` §2):
    `T(b) = max { ∑_x n_x : n : X → ℕ, ∀ y, ∑_{x : y ∈ S_x} n_x ≤ b }`. -/
noncomputable def zeroErrStep {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (b : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun n : X → Fin (b + 1) =>
    ∀ y : Y, (∑ x : X, if 0 < W.prob x y then (n x : ℕ) else 0) ≤ b)).sup
    (fun n => ∑ x : X, (n x : ℕ))

lemma zeroErrStep_attained {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (b : ℕ) :
    ∃ n : X → ℕ,
      (∀ y : Y, (∑ x : X, if 0 < W.prob x y then n x else 0) ≤ b) ∧
      ∑ x : X, n x = zeroErrStep W b := by
  classical
  let F : Finset (X → Fin (b + 1)) := Finset.univ.filter (fun n : X → Fin (b + 1) =>
    ∀ y : Y, (∑ x : X, if 0 < W.prob x y then (n x : ℕ) else 0) ≤ b)
  have hne : F.Nonempty := by
    refine ⟨fun _ => ⟨0, Nat.succ_pos b⟩, ?_⟩
    simp [F]
  obtain ⟨n₀, hn₀_mem, hn₀_sup⟩ := Finset.exists_mem_eq_sup F hne (fun n => ∑ x : X, (n x : ℕ))
  refine ⟨fun x => (n₀ x : ℕ), (Finset.mem_filter.mp hn₀_mem).2, ?_⟩
  simpa [zeroErrStep, F] using hn₀_sup.symm

lemma sum_le_zeroErrStep {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (b : ℕ) (n : X → ℕ)
    (hcol : ∀ y : Y, (∑ x : X, if 0 < W.prob x y then n x else 0) ≤ b) :
    ∑ x : X, n x ≤ zeroErrStep W b := by
  classical
  have hle_b : ∀ x : X, n x < b + 1 := by
    intro x
    obtain ⟨y, hy⟩ := W.supp_nonempty x
    have hWp : 0 < W.prob x y := (W.mem_supp_iff x y).mp hy
    have hsingle : n x ≤ ∑ x' : X, if 0 < W.prob x' y then n x' else 0 := by
      have h := Finset.single_le_sum (f := fun x' : X => if 0 < W.prob x' y then n x' else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      simpa [hWp] using h
    exact Nat.lt_succ_of_le (hsingle.trans (hcol y))
  let nFin : X → Fin (b + 1) := fun x => ⟨n x, hle_b x⟩
  have hmem : nFin ∈ Finset.univ.filter (fun m : X → Fin (b + 1) =>
      ∀ y : Y, (∑ x : X, if 0 < W.prob x y then (m x : ℕ) else 0) ≤ b) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hcol⟩
  simpa [zeroErrStep, nFin] using Finset.le_sup (f := fun m : X → Fin (b + 1) => ∑ x : X, (m x : ℕ)) hmem

lemma zeroErrStep_zero {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) : zeroErrStep W 0 = 0 := by
  obtain ⟨n, hcol, hsum⟩ := zeroErrStep_attained W 0
  rw [← hsum]
  refine Finset.sum_eq_zero fun x _ => ?_
  obtain ⟨y, hy⟩ := W.supp_nonempty x
  have hWp : 0 < W.prob x y := (W.mem_supp_iff x y).mp hy
  have hsingle : n x ≤ ∑ x' : X, if 0 < W.prob x' y then n x' else 0 := by
    have h := Finset.single_le_sum (f := fun x' : X => if 0 < W.prob x' y then n x' else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    simpa [hWp] using h
  exact Nat.eq_zero_of_le_zero (hsingle.trans (hcol y))

lemma zeroErrStep_mono {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂) :
    zeroErrStep W b₁ ≤ zeroErrStep W b₂ := by
  obtain ⟨n, hcol, hsum⟩ := zeroErrStep_attained W b₁
  rw [← hsum]
  exact sum_le_zeroErrStep W b₂ n fun y => (hcol y).trans hle

lemma zeroErrStep_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) : zeroErrStep W 1 = disjointSupportCount W := by
  classical
  apply le_antisymm
  · obtain ⟨n, hcol, hsum⟩ := zeroErrStep_attained W 1
    have hle1 : ∀ x : X, n x ≤ 1 := by
      intro x
      obtain ⟨y, hy⟩ := W.supp_nonempty x
      have hWp : 0 < W.prob x y := (W.mem_supp_iff x y).mp hy
      have hsingle : n x ≤ ∑ x' : X, if 0 < W.prob x' y then n x' else 0 := by
        have h := Finset.single_le_sum (f := fun x' : X => if 0 < W.prob x' y then n x' else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        simpa [hWp] using h
      exact hsingle.trans (hcol y)
    let S : Finset X := Finset.univ.filter (fun x => n x = 1)
    have hcard : ∑ x : X, n x = S.card := by
      have h1 : ∀ x : X, n x = if n x = 1 then 1 else 0 := fun x => by
        have := hle1 x; split_ifs <;> omega
      calc ∑ x : X, n x = ∑ x : X, if n x = 1 then 1 else 0 := Finset.sum_congr rfl fun x _ => h1 x
        _ = S.card := by simp [S]
    rw [← hsum, hcard]
    refine card_le_disjointSupportCount W S ?_
    intro x₁ hx₁ x₂ hx₂ hne
    rw [disjoint_supp_iff_not_common]
    rintro ⟨y, hp₁, hp₂⟩
    have hn1 : n x₁ = 1 := (Finset.mem_filter.mp hx₁).2
    have hn2 : n x₂ = 1 := (Finset.mem_filter.mp hx₂).2
    have hpair : (if 0 < W.prob x₁ y then n x₁ else 0) + (if 0 < W.prob x₂ y then n x₂ else 0) ≤
        ∑ x : X, if 0 < W.prob x y then n x else 0 := by
      rw [← Finset.sum_pair (f := fun x : X => if 0 < W.prob x y then n x else 0) hne]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    simp only [hp₁, hp₂, ↓reduceIte, hn1, hn2] at hpair
    have := hcol y
    omega
  · obtain ⟨S, hScard, hSdisj⟩ := exists_disjointSupport_family W
    rw [← hScard]
    let n : X → ℕ := fun x => if x ∈ S then 1 else 0
    have hsum : ∑ x : X, n x = S.card := by
      dsimp only [n]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [← hsum]
    refine sum_le_zeroErrStep W 1 n fun y => ?_
    by_cases hex : ∃ x₀ ∈ S, 0 < W.prob x₀ y
    · obtain ⟨x₀, hx₀S, hx₀p⟩ := hex
      have huniq : ∀ x : X, x ≠ x₀ → (if 0 < W.prob x y then n x else 0) = 0 := by
        intro x hne
        by_cases hxS : x ∈ S
        · have hdisj := hSdisj x hxS x₀ hx₀S hne
          have hnot : ¬ (0 < W.prob x y) := fun hp =>
            Finset.disjoint_left.mp hdisj ((W.mem_supp_iff x y).mpr hp) ((W.mem_supp_iff x₀ y).mpr hx₀p)
          simp [hnot]
        · simp [n, hxS]
      rw [Finset.sum_eq_single x₀ (fun x _ hne => huniq x hne) (fun h => (h (Finset.mem_univ x₀)).elim)]
      simp [n, hx₀S, hx₀p]
    · push Not at hex
      have hz : (∑ x : X, if 0 < W.prob x y then n x else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxS : x ∈ S
        · have hnot : ¬ (0 < W.prob x y) := not_lt.mpr (hex x hxS)
          simp [hnot]
        · simp [n, hxS]
      omega

lemma disjointSupportCount_mul_le_zeroErrStep {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (b : ℕ) :
    disjointSupportCount W * b ≤ zeroErrStep W b := by
  classical
  obtain ⟨S, hScard, hSdisj⟩ := exists_disjointSupport_family W
  rw [← hScard]
  let n : X → ℕ := fun x => if x ∈ S then b else 0
  have hsum : ∑ x : X, n x = S.card * b := by
    dsimp only [n]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  rw [← hsum]
  refine sum_le_zeroErrStep W b n fun y => ?_
  by_cases hex : ∃ x₀ ∈ S, 0 < W.prob x₀ y
  · obtain ⟨x₀, hx₀S, hx₀p⟩ := hex
    have huniq : ∀ x : X, x ≠ x₀ → (if 0 < W.prob x y then n x else 0) = 0 := by
      intro x hne
      by_cases hxS : x ∈ S
      · have hdisj := hSdisj x hxS x₀ hx₀S hne
        have hnot : ¬ (0 < W.prob x y) := fun hp =>
          Finset.disjoint_left.mp hdisj ((W.mem_supp_iff x y).mpr hp) ((W.mem_supp_iff x₀ y).mpr hx₀p)
        simp [hnot]
      · simp [n, hxS]
    rw [Finset.sum_eq_single x₀ (fun x _ hne => huniq x hne) (fun h => (h (Finset.mem_univ x₀)).elim)]
    simp [n, hx₀S, hx₀p]
  · push Not at hex
    have hz : (∑ x : X, if 0 < W.prob x y then n x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxS : x ∈ S
      · have hnot : ¬ (0 < W.prob x y) := not_lt.mpr (hex x hxS)
        simp [hnot]
      · simp [n, hxS]
    omega

/-- Upper LP relaxation bound `T(b) ≤ κ * b`. -/
lemma zeroErrStep_le_mul_kappa {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (b : ℕ) :
    (zeroErrStep W b : ℝ) ≤ kappa W * (b : ℝ) := by
  classical
  obtain ⟨n, hcol, hsum⟩ := zeroErrStep_attained W b
  obtain ⟨Q, hQ⟩ := optOutputDists_nonempty W
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hcast : (zeroErrStep W b : ℝ) = ∑ x : X, (n x : ℝ) := by exact_mod_cast hsum.symm
  rw [hcast]
  have h1 : (∑ x : X, (n x : ℝ)) * (1 / kappa W) ≤ (b : ℝ) := by
    calc (∑ x : X, (n x : ℝ)) * (1 / kappa W)
        = ∑ x : X, (n x : ℝ) * (1 / kappa W) := Finset.sum_mul _ _ _
      _ ≤ ∑ x : X, (n x : ℝ) * rowSuppMass W Q x :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hQ x) (Nat.cast_nonneg _)
      _ = ∑ y : Y, colLoad W (fun x => (n x : ℝ)) y * Q y :=
          sum_mul_rowSuppMass_eq_sum_colLoad_mul W (fun x => (n x : ℝ)) Q
      _ ≤ ∑ y : Y, (b : ℝ) * Q y := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (Q.nonneg y)
          unfold colLoad
          have hcolR : ((∑ x : X, if 0 < W.prob x y then n x else 0 : ℕ) : ℝ) ≤ (b : ℝ) :=
            Nat.cast_le.mpr (hcol y)
          simpa [Nat.cast_sum, apply_ite Nat.cast] using hcolR
      _ = (b : ℝ) := by rw [← Finset.mul_sum, Q.sum_eq_one, mul_one]
  have hmul := mul_le_mul_of_nonneg_left h1 hκ_pos.le
  have hL : kappa W * ((∑ x : X, (n x : ℝ)) * (1 / kappa W)) = ∑ x : X, (n x : ℝ) := by
    field_simp [hκ_pos.ne']
  linarith

/-- Lower floor-rounding bound `κ * b - |X| ≤ T(b)`. -/
lemma kappa_mul_sub_card_le_zeroErrStep {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (b : ℕ) :
    kappa W * (b : ℝ) - (Fintype.card X : ℝ) ≤ (zeroErrStep W b : ℝ) := by
  classical
  obtain ⟨U, hU⟩ := optInputDists_nonempty W
  have hκ_pos : 0 < kappa W := kappa_pos W
  let n : X → ℕ := fun x => Nat.floor (kappa W * (b : ℝ) * U x)
  have hcol : ∀ y : Y, (∑ x : X, if 0 < W.prob x y then n x else 0) ≤ b := by
    intro y
    have hR : ((∑ x : X, if 0 < W.prob x y then n x else 0 : ℕ) : ℝ) ≤ (b : ℝ) := by
      have hrewrite : ((∑ x : X, if 0 < W.prob x y then n x else 0 : ℕ) : ℝ) =
          ∑ x : X, if 0 < W.prob x y then (n x : ℝ) else 0 := by
        simp [Nat.cast_sum, apply_ite Nat.cast]
      rw [hrewrite]
      calc (∑ x : X, if 0 < W.prob x y then (n x : ℝ) else 0)
          ≤ ∑ x : X, if 0 < W.prob x y then kappa W * (b : ℝ) * U x else 0 := by
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs
            · exact Nat.floor_le (mul_nonneg (mul_nonneg hκ_pos.le (Nat.cast_nonneg b)) (U.nonneg x))
            · exact le_rfl
        _ = kappa W * (b : ℝ) * colLoad W U y := by
            unfold colLoad
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
        _ ≤ kappa W * (b : ℝ) * (1 / kappa W) :=
            mul_le_mul_of_nonneg_left (hU y) (mul_nonneg hκ_pos.le (Nat.cast_nonneg b))
        _ = (b : ℝ) := by field_simp [hκ_pos.ne']
    exact_mod_cast hR
  have hle := sum_le_zeroErrStep W b n hcol
  have hleR : (∑ x : X, (n x : ℝ)) ≤ (zeroErrStep W b : ℝ) := by exact_mod_cast hle
  have hfloor : ∀ x : X, kappa W * (b : ℝ) * U x - 1 ≤ (n x : ℝ) := fun x => by
    have h := Nat.lt_floor_add_one (kappa W * (b : ℝ) * U x)
    linarith
  have hsum_lb : kappa W * (b : ℝ) - (Fintype.card X : ℝ) ≤ ∑ x : X, (n x : ℝ) := by
    calc kappa W * (b : ℝ) - (Fintype.card X : ℝ)
        = ∑ x : X, (kappa W * (b : ℝ) * U x - 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, U.sum_eq_one, mul_one,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ ≤ ∑ x : X, (n x : ℝ) := Finset.sum_le_sum fun x _ => hfloor x
  exact hsum_lb.trans hleR

/-! ### 2. Maximum Zero-Error Message Count `zeroErrMaxMsg W j` (`A_j`) & Exact Recursion -/

private lemma exists_zeroErrEncoder_iff_iter {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∀ (j M : ℕ),
      (∃ enc : FeedbackEncoder X Y j M, IsZeroErrEncoder W enc) ↔
      M ≤ (zeroErrStep W)^[j] 1
  | 0, M => by
    simp only [Function.iterate_zero, id_eq]
    constructor
    · rintro ⟨enc, henc⟩
      by_contra hgt
      push Not at hgt
      let m0 : Fin M := ⟨0, by omega⟩
      let m1 : Fin M := ⟨1, by omega⟩
      have h0 : 0 < pathProb W enc m0 Fin.elim0 := by simp [pathProb]
      have h1 : 0 < pathProb W enc m1 Fin.elim0 := by simp [pathProb]
      have heq := henc Fin.elim0 m0 m1 h0 h1
      exact absurd (congr_arg Fin.val heq) (by norm_num)
    · intro hle
      obtain ⟨x₀⟩ := ‹Nonempty X›
      refine ⟨⟨fun t _ _ => Fin.elim0 t⟩, fun _ m₁ m₂ _ _ => ?_⟩
      ext; omega
  | j + 1, M => by
    classical
    rw [Function.iterate_succ_apply']
    let Aj : ℕ := (zeroErrStep W)^[j] 1
    constructor
    · rintro ⟨enc, henc⟩
      let n : X → ℕ := fun x => (Finset.univ.filter (fun m : Fin M => enc.encode 0 m Fin.elim0 = x)).card
      have hsum_n : ∑ x : X, n x = M := by
        have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin M)))
          (t := (Finset.univ : Finset X)) (f := fun m => enc.encode 0 m Fin.elim0)
          (fun _ _ => Finset.mem_univ _)
        simpa [n] using h.symm
      rw [← hsum_n]
      refine sum_le_zeroErrStep W Aj n fun y₀ => ?_
      let Sy : Finset (Fin M) := Finset.univ.filter (fun m => 0 < W.prob (enc.encode 0 m Fin.elim0) y₀)
      have hcard_Sy : Sy.card = ∑ x : X, if 0 < W.prob x y₀ then n x else 0 := by
        have hfib := Finset.card_eq_sum_card_fiberwise (s := Sy)
          (t := (Finset.univ : Finset X)) (f := fun m => enc.encode 0 m Fin.elim0)
          (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hWp
        · congr 1
          ext m
          simp only [Sy, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, hx⟩; exact hx
          · intro hx; exact ⟨hx.symm ▸ hWp, hx⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro m hm heq
          have hpos : 0 < W.prob (enc.encode 0 m Fin.elim0) y₀ := (Finset.mem_filter.mp hm).2
          rw [heq] at hpos
          exact hWp hpos
      rw [← hcard_Sy]
      let e : Fin Sy.card ≃ Sy := (Fintype.equivFinOfCardEq (by simp)).symm
      let enc' : FeedbackEncoder X Y j Sy.card :=
        ⟨fun t i pref => enc.encode t.succ (e i).1 (consSeq y₀ pref)⟩
      have henc' : IsZeroErrEncoder W enc' := by
        intro yt i₁ i₂ hp₁ hp₂
        have hprob_eq : ∀ i : Fin Sy.card,
            pathProb W enc (e i).1 (consSeq y₀ yt) =
              W.prob (enc.encode 0 (e i).1 Fin.elim0) y₀ * pathProb W enc' i yt := by
          intro i
          unfold pathProb
          rw [Fin.prod_univ_succ]
          congr 1
          · congr 2
            funext s; exact Fin.elim0 s
          · refine Finset.prod_congr rfl fun s _ => ?_
            have hpref : prefixOf (consSeq y₀ yt) s.succ = consSeq y₀ (prefixOf yt s) := by
              funext u
              refine Fin.cases ?_ ?_ u
              · simp [prefixOf, consSeq]
              · intro u'
                exact Fin.cons_succ (α := fun _ => Y) y₀ yt ⟨u'.1, lt_trans u'.2 s.2⟩
            rw [hpref]
            rfl
        have hstep0_1 : 0 < W.prob (enc.encode 0 (e i₁).1 Fin.elim0) y₀ := (Finset.mem_filter.mp (e i₁).2).2
        have hstep0_2 : 0 < W.prob (enc.encode 0 (e i₂).1 Fin.elim0) y₀ := (Finset.mem_filter.mp (e i₂).2).2
        have hp1_full : 0 < pathProb W enc (e i₁).1 (consSeq y₀ yt) := by
          rw [hprob_eq i₁]; exact mul_pos hstep0_1 hp₁
        have hp2_full : 0 < pathProb W enc (e i₂).1 (consSeq y₀ yt) := by
          rw [hprob_eq i₂]; exact mul_pos hstep0_2 hp₂
        exact e.injective (Subtype.ext (henc (consSeq y₀ yt) (e i₁).1 (e i₂).1 hp1_full hp2_full))
      exact (exists_zeroErrEncoder_iff_iter W j Sy.card).mp ⟨enc', henc'⟩
    · intro hMle
      obtain ⟨n, hcol, hsum⟩ := zeroErrStep_attained W Aj
      let Mtop : ℕ := zeroErrStep W Aj
      have hcard_sigma : Fintype.card (Σ x : X, Fin (n x)) = Mtop := by
        simp [Fintype.card_sigma, hsum, Mtop]
      let eqM : Fin Mtop ≃ (Σ x : X, Fin (n x)) := (Fintype.equivFinOfCardEq hcard_sigma).symm
      let xOf : Fin Mtop → X := fun m => (eqM m).1
      have hfib_card : ∀ x : X, (Finset.univ.filter (fun m : Fin Mtop => xOf m = x)).card = n x := by
        intro x
        symm
        have hbij : (Finset.univ : Finset (Fin (n x))).card =
            (Finset.univ.filter (fun m : Fin Mtop => xOf m = x)).card := by
          refine Finset.card_bij (fun (k : Fin (n x)) _ => eqM.symm ⟨x, k⟩) ?_ ?_ ?_
          · intro k _
            simp [xOf]
          · intro k₁ _ k₂ _ heq
            have h := eqM.symm.injective heq
            exact eq_of_heq (Sigma.mk.inj h).2
          · intro m hm
            have hx : (eqM m).1 = x := (Finset.mem_filter.mp hm).2
            cases hmk : eqM m with | mk x' k =>
            simp only [hmk] at hx
            subst hx
            refine ⟨k, Finset.mem_univ k, ?_⟩
            rw [← hmk, Equiv.symm_apply_apply]
        simpa using hbij
      let Sy : Y → Finset (Fin Mtop) := fun y₀ =>
        Finset.univ.filter (fun m : Fin Mtop => 0 < W.prob (xOf m) y₀)
      have hSy_le : ∀ y₀ : Y, (Sy y₀).card ≤ Aj := by
        intro y₀
        have hcard_Sy : (Sy y₀).card = ∑ x : X, if 0 < W.prob x y₀ then n x else 0 := by
          have hfib := Finset.card_eq_sum_card_fiberwise (s := Sy y₀)
            (t := (Finset.univ : Finset X)) (f := xOf) (fun _ _ => Finset.mem_univ _)
          rw [hfib]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs with hWp
          · rw [← hfib_card x]
            congr 1; ext m
            simp only [Sy, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, hx⟩; exact hx
            · intro hx; exact ⟨hx.symm ▸ hWp, hx⟩
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro m hm heq
            have hpos : 0 < W.prob (xOf m) y₀ := (Finset.mem_filter.mp hm).2
            rw [heq] at hpos
            exact hWp hpos
        rw [hcard_Sy]
        exact hcol y₀
      have hsub_ex : ∀ y₀ : Y, ∃ enc : FeedbackEncoder X Y j (Sy y₀).card, IsZeroErrEncoder W enc :=
        fun y₀ => (exists_zeroErrEncoder_iff_iter W j (Sy y₀).card).mpr (hSy_le y₀)
      choose encSub hencSub using hsub_ex
      let eqSy : ∀ y₀ : Y, Sy y₀ ≃ Fin (Sy y₀).card := fun y₀ => Fintype.equivFinOfCardEq (by simp)
      obtain ⟨x₀⟩ := ‹Nonempty X›
      let encTop : FeedbackEncoder X Y (j + 1) Mtop :=
        ⟨fun t =>
          Fin.cases (motive := fun t : Fin (j + 1) => Fin Mtop → (Fin t.1 → Y) → X)
            (fun m _ => xOf m)
            (fun t' m pref =>
              let y₀ : Y := pref ⟨0, Nat.succ_pos t'.1⟩
              if hm : m ∈ Sy y₀ then
                (encSub y₀).encode t' (eqSy y₀ ⟨m, hm⟩) (fun s => pref s.succ)
              else x₀)
            t⟩
      have hencTop : IsZeroErrEncoder W encTop := by
        intro y m₁ m₂ hp₁ hp₂
        let y₀ : Y := y 0
        let yt : Fin j → Y := fun s => y s.succ
        have hstep0 : ∀ m : Fin Mtop, 0 < pathProb W encTop m y → m ∈ Sy y₀ := by
          intro m hpm
          unfold pathProb at hpm
          rw [Fin.prod_univ_succ] at hpm
          have hfirst : W.prob (encTop.encode 0 m (prefixOf y 0)) (y 0) = W.prob (xOf m) y₀ := rfl
          rw [hfirst] at hpm
          have hrest_nn : 0 ≤ ∏ s : Fin j, W.prob (encTop.encode s.succ m (prefixOf y s.succ)) (y s.succ) :=
            Finset.prod_nonneg fun _ _ => W.nonneg _ _
          have hpos : 0 < W.prob (xOf m) y₀ := pos_of_mul_pos_left hpm hrest_nn
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpos⟩
        have hm₁ : m₁ ∈ Sy y₀ := hstep0 m₁ hp₁
        have hm₂ : m₂ ∈ Sy y₀ := hstep0 m₂ hp₂
        have htail_pos : ∀ (m : Fin Mtop) (hm : m ∈ Sy y₀),
            0 < pathProb W encTop m y → 0 < pathProb W (encSub y₀) (eqSy y₀ ⟨m, hm⟩) yt := by
          intro m hm hpm
          unfold pathProb at hpm
          rw [Fin.prod_univ_succ] at hpm
          have hprod_eq : (∏ s : Fin j, W.prob (encTop.encode s.succ m (prefixOf y s.succ)) (y s.succ)) =
              pathProb W (encSub y₀) (eqSy y₀ ⟨m, hm⟩) yt := by
            unfold pathProb
            refine Finset.prod_congr rfl fun s _ => ?_
            have h0 : prefixOf y s.succ ⟨0, Nat.succ_pos s.1⟩ = y₀ := rfl
            have hs : (fun u : Fin s.1 => prefixOf y s.succ u.succ) = prefixOf yt s := rfl
            dsimp only [encTop]
            simp only [Fin.cases_succ, h0, hm, ↓reduceDIte, hs]
            rfl
          rw [hprod_eq] at hpm
          exact pos_of_mul_pos_right hpm (W.nonneg _ _)
        have heq_sub := hencSub y₀ yt (eqSy y₀ ⟨m₁, hm₁⟩) (eqSy y₀ ⟨m₂, hm₂⟩)
          (htail_pos m₁ hm₁ hp₁) (htail_pos m₂ hm₂ hp₂)
        exact congr_arg Subtype.val ((eqSy y₀).injective heq_sub)
      exact ⟨⟨fun t m pref => encTop.encode t (Fin.castLE hMle m) pref⟩,
        zeroErrEncoder_mono_M W hMle hencTop⟩

/-- Maximum number `A_j` of messages transmissible with zero error over `j` feedback uses. -/
noncomputable def zeroErrMaxMsg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) : ℕ :=
  sSup { M : ℕ | 0 < M ∧ optMaxErr W j M = 0 }

lemma zeroErrMaxMsg_eq_iter {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) :
    zeroErrMaxMsg W j = (zeroErrStep W)^[j] 1 := by
  have h1_le : ∀ k : ℕ, 1 ≤ (zeroErrStep W)^[k] 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hr : 1 ≤ disjointSupportCount W := one_le_disjointSupportCount W
      have hmul := disjointSupportCount_mul_le_zeroErrStep W ((zeroErrStep W)^[k] 1)
      nlinarith
  have hpos_top : 0 < (zeroErrStep W)^[j] 1 := lt_of_lt_of_le Nat.zero_lt_one (h1_le j)
  have hset : { M : ℕ | 0 < M ∧ optMaxErr W j M = 0 } = { M : ℕ | 0 < M ∧ M ≤ (zeroErrStep W)^[j] 1 } := by
    ext M
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hM, hopt⟩
      exact ⟨hM, (exists_zeroErrEncoder_iff_iter W j M).mp
        ((optMaxErr_eq_zero_iff_exists_zeroErrEncoder W j M hM).mp hopt)⟩
    · rintro ⟨hM, hle⟩
      exact ⟨hM, (optMaxErr_eq_zero_iff_exists_zeroErrEncoder W j M hM).mpr
        ((exists_zeroErrEncoder_iff_iter W j M).mpr hle)⟩
  unfold zeroErrMaxMsg
  rw [hset]
  apply le_antisymm
  · refine csSup_le ⟨(zeroErrStep W)^[j] 1, hpos_top, le_rfl⟩ ?_
    rintro M ⟨_, hle⟩
    exact hle
  · exact le_csSup ⟨(zeroErrStep W)^[j] 1, fun _ h => h.2⟩ ⟨hpos_top, le_rfl⟩

lemma zeroErrMaxMsg_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : zeroErrMaxMsg W 0 = 1 := by
  rw [zeroErrMaxMsg_eq_iter]; rfl

lemma zeroErrMaxMsg_succ {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) :
    zeroErrMaxMsg W (j + 1) = zeroErrStep W (zeroErrMaxMsg W j) := by
  rw [zeroErrMaxMsg_eq_iter, zeroErrMaxMsg_eq_iter, Function.iterate_succ_apply']

lemma zeroErrMaxMsg_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : zeroErrMaxMsg W 1 = disjointSupportCount W := by
  rw [zeroErrMaxMsg_succ, zeroErrMaxMsg_zero, zeroErrStep_one]

lemma disjointSupportCount_pow_le_zeroErrMaxMsg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) :
    (disjointSupportCount W) ^ j ≤ zeroErrMaxMsg W j := by
  induction j with
  | zero => rw [pow_zero, zeroErrMaxMsg_zero]
  | succ j ih =>
    rw [pow_succ', zeroErrMaxMsg_succ]
    exact (Nat.mul_le_mul_left _ ih).trans (disjointSupportCount_mul_le_zeroErrStep W _)

lemma zeroErrMaxMsg_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) : 0 < zeroErrMaxMsg W j :=
  lt_of_lt_of_le (pow_pos (disjointSupportCount_pos W) j)
    (disjointSupportCount_pow_le_zeroErrMaxMsg W j)

lemma zeroErrMaxMsg_attained {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) : optMaxErr W j (zeroErrMaxMsg W j) = 0 := by
  rw [optMaxErr_eq_zero_iff_exists_zeroErrEncoder W j _ (zeroErrMaxMsg_pos W j),
    exists_zeroErrEncoder_iff_iter, zeroErrMaxMsg_eq_iter]

lemma exists_zeroErr_feedbackCode {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) :
    ∃ C : FeedbackCode X Y j (zeroErrMaxMsg W j), maxErr W C = 0 := by
  obtain ⟨C, hC⟩ := optMaxErr_attained W j (zeroErrMaxMsg W j) (zeroErrMaxMsg_pos W j)
  exact ⟨C, hC.trans (zeroErrMaxMsg_attained W j)⟩

lemma le_zeroErrMaxMsg_of_optMaxErr_eq_zero {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {j M : ℕ} (hM : 0 < M) (hopt : optMaxErr W j M = 0) :
    M ≤ zeroErrMaxMsg W j := by
  rw [zeroErrMaxMsg_eq_iter]
  exact (exists_zeroErrEncoder_iff_iter W j M).mp
    ((optMaxErr_eq_zero_iff_exists_zeroErrEncoder W j M hM).mp hopt)

lemma zeroErrMaxMsg_le_kappa_pow {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) :
    (zeroErrMaxMsg W j : ℝ) ≤ (kappa W) ^ j := by
  induction j with
  | zero => simp [zeroErrMaxMsg_zero]
  | succ j ih =>
    rw [zeroErrMaxMsg_succ, pow_succ']
    exact (zeroErrStep_le_mul_kappa W _).trans
      (mul_le_mul_of_nonneg_left ih (kappa_pos W).le)

lemma zeroErrMaxMsg_le_floor_kappa_pow {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) :
    zeroErrMaxMsg W j ≤ Nat.floor ((kappa W) ^ j) :=
  Nat.le_floor (zeroErrMaxMsg_le_kappa_pow W j)

/-- Super-multiplicativity `A_{j₁} * A_{j₂} ≤ A_{j₁ + j₂}`. -/
lemma zeroErrMaxMsg_supermul {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j₁ j₂ : ℕ) :
    zeroErrMaxMsg W j₁ * zeroErrMaxMsg W j₂ ≤ zeroErrMaxMsg W (j₁ + j₂) := by
  classical
  induction j₁ with
  | zero => simp [zeroErrMaxMsg_zero]
  | succ j₁ ih =>
    rw [Nat.succ_add, zeroErrMaxMsg_succ, zeroErrMaxMsg_succ]
    obtain ⟨n, hcol, hsum⟩ := zeroErrStep_attained W (zeroErrMaxMsg W j₁)
    rw [← hsum, Finset.sum_mul]
    refine sum_le_zeroErrStep W (zeroErrMaxMsg W (j₁ + j₂)) (fun x => n x * zeroErrMaxMsg W j₂) ?_
    intro y
    have hrew : (∑ x : X, if 0 < W.prob x y then n x * zeroErrMaxMsg W j₂ else 0) =
        (∑ x : X, if 0 < W.prob x y then n x else 0) * zeroErrMaxMsg W j₂ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hrew]
    exact (Nat.mul_le_mul_right _ (hcol y)).trans ih

/-! ### 3. Normalized Packing Ratio `A_j / κ^j` and Limit `alphaPack W` (`DJ` §2) -/

/-- Normalized zero-error packing ratio `A_j / κ^j`. -/
noncomputable def normZeroErr {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) : ℝ :=
  (zeroErrMaxMsg W j : ℝ) / (kappa W) ^ j

lemma normZeroErr_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) : 0 ≤ normZeroErr W j :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (kappa_pos W).le j)

lemma normZeroErr_le_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) : normZeroErr W j ≤ 1 :=
  (div_le_one (pow_pos (kappa_pos W) j)).mpr (zeroErrMaxMsg_le_kappa_pow W j)

lemma normZeroErr_succ_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) : normZeroErr W (j + 1) ≤ normZeroErr W j := by
  unfold normZeroErr
  have hκ : 0 < kappa W := kappa_pos W
  have hpow : 0 < (kappa W) ^ j := pow_pos hκ j
  rw [zeroErrMaxMsg_succ, pow_succ', div_le_div_iff₀ (mul_pos hκ hpow) hpow]
  have hle := zeroErrStep_le_mul_kappa W (zeroErrMaxMsg W j)
  nlinarith

lemma normZeroErr_antitone {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : Antitone (normZeroErr W) :=
  antitone_nat_of_succ_le (normZeroErr_succ_le W)

lemma normZeroErr_step_lb {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) :
    normZeroErr W j - (Fintype.card X : ℝ) / (kappa W) ^ (j + 1) ≤ normZeroErr W (j + 1) := by
  unfold normZeroErr
  have hκ : 0 < kappa W := kappa_pos W
  have hpow : 0 < (kappa W) ^ (j + 1) := pow_pos hκ (j + 1)
  have hstep := kappa_mul_sub_card_le_zeroErrStep W (zeroErrMaxMsg W j)
  rw [← zeroErrMaxMsg_succ] at hstep
  have hdiv := div_le_div_of_nonneg_right hstep hpow.le
  rw [sub_div] at hdiv
  have hcancel : kappa W * (zeroErrMaxMsg W j : ℝ) / (kappa W) ^ (j + 1) =
      (zeroErrMaxMsg W j : ℝ) / (kappa W) ^ j := by
    rw [pow_succ']
    field_simp [hκ.ne', (pow_pos hκ j).ne']
  linarith

/-- Explicit geometric tail bound (`DJ` §2): for `1 < κ` and `j ≤ k`,
    `A_j / κ^j - |X| / ((κ - 1) * κ^j) ≤ A_k / κ^k`. -/
lemma normZeroErr_tail_lb {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hκ : 1 < kappa W) {j k : ℕ} (hjk : j ≤ k) :
    normZeroErr W j - (Fintype.card X : ℝ) / ((kappa W - 1) * (kappa W) ^ j) ≤ normZeroErr W k := by
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ_sub : 0 < kappa W - 1 := sub_pos.mpr hκ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  suffices h : normZeroErr W j -
      (Fintype.card X : ℝ) / ((kappa W - 1) * (kappa W) ^ j) * (1 - 1 / (kappa W) ^ m) ≤
      normZeroErr W (j + m) by
    have hsub_nn : 0 ≤ (Fintype.card X : ℝ) / ((kappa W - 1) * (kappa W) ^ j) * (1 / (kappa W) ^ m) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hκ_sub.le (pow_nonneg hκ_pos.le j)))
        (div_nonneg zero_le_one (pow_nonneg hκ_pos.le m))
    linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc]
    have hstep := normZeroErr_step_lb W (j + m)
    have hgeom :
        (Fintype.card X : ℝ) / ((kappa W - 1) * (kappa W) ^ j) * (1 - 1 / (kappa W) ^ m) +
        (Fintype.card X : ℝ) / (kappa W) ^ (j + m + 1) =
        (Fintype.card X : ℝ) / ((kappa W - 1) * (kappa W) ^ j) * (1 - 1 / (kappa W) ^ (m + 1)) := by
      have hpow_add : (kappa W) ^ (j + m + 1) = (kappa W) ^ j * (kappa W) ^ m * kappa W := by
        rw [pow_succ, pow_add]
      have hpow_m1 : (kappa W) ^ (m + 1) = (kappa W) ^ m * kappa W := pow_succ _ _
      rw [hpow_add, hpow_m1]
      have h1 : (kappa W) ^ j ≠ 0 := (pow_pos hκ_pos j).ne'
      have h2 : (kappa W) ^ m ≠ 0 := (pow_pos hκ_pos m).ne'
      field_simp [hκ_sub.ne', hκ_pos.ne', h1, h2]
      ring
    have ih' := ih (Nat.le_add_right j m)
    linarith

/-- Normalized zero-error packing limit `α = lim_{j → ∞} A_j / κ^j`. -/
noncomputable def alphaPack {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : ℝ :=
  Filter.liminf (fun j : ℕ => (zeroErrMaxMsg W j : ℝ) / (kappa W) ^ j) Filter.atTop

lemma alphaPack_eq_iInf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    alphaPack W = ⨅ j : ℕ, (zeroErrMaxMsg W j : ℝ) / (kappa W) ^ j := by
  have hbdd : BddBelow (Set.range (normZeroErr W)) := ⟨0, by rintro _ ⟨j, rfl⟩; exact normZeroErr_nonneg W j⟩
  have htend : Tendsto (normZeroErr W) atTop (nhds (⨅ j : ℕ, normZeroErr W j)) :=
    tendsto_atTop_ciInf (normZeroErr_antitone W) hbdd
  exact htend.liminf_eq

/-- Convergence `A_j / κ^j → alphaPack W`. -/
theorem tendsto_alphaPack {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    Tendsto (fun j : ℕ => (zeroErrMaxMsg W j : ℝ) / (kappa W) ^ j) atTop (nhds (alphaPack W)) := by
  rw [alphaPack_eq_iInf]
  have hbdd : BddBelow (Set.range (normZeroErr W)) := ⟨0, by rintro _ ⟨j, rfl⟩; exact normZeroErr_nonneg W j⟩
  exact tendsto_atTop_ciInf (normZeroErr_antitone W) hbdd

lemma alphaPack_le_normZeroErr {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (j : ℕ) :
    alphaPack W ≤ (zeroErrMaxMsg W j : ℝ) / (kappa W) ^ j := by
  rw [alphaPack_eq_iInf]
  have hbdd : BddBelow (Set.range (normZeroErr W)) := ⟨0, by rintro _ ⟨k, rfl⟩; exact normZeroErr_nonneg W k⟩
  exact ciInf_le hbdd j

lemma alphaPack_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 0 ≤ alphaPack W :=
  ge_of_tendsto (tendsto_alphaPack W) (Eventually.of_forall fun j => normZeroErr_nonneg W j)

/-- Explicit finite-level lower bound (`DJ` §2):
    `A_j / κ^j - |X| / ((κ - 1) * κ^j) ≤ alphaPack W`. -/
theorem alphaPack_ge_sub_tail {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hκ : 1 < kappa W) (j : ℕ) :
    (zeroErrMaxMsg W j : ℝ) / (kappa W) ^ j -
      (Fintype.card X : ℝ) / ((kappa W - 1) * (kappa W) ^ j) ≤ alphaPack W := by
  refine ge_of_tendsto (tendsto_alphaPack W) ?_
  filter_upwards [eventually_ge_atTop j] with k hjk
  exact normZeroErr_tail_lb W hκ hjk

/-- `alphaPack W ≤ r(W) / κ(W)`. -/
lemma alphaPack_le_disjoint_div_kappa {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    alphaPack W ≤ (disjointSupportCount W : ℝ) / kappa W := by
  have h := alphaPack_le_normZeroErr W 1
  rwa [zeroErrMaxMsg_one, pow_one] at h

/-- Strict positivity `0 < alphaPack W` whenever `2 ≤ disjointSupportCount W`. -/
theorem alphaPack_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) :
    0 < alphaPack W := by
  have hκ2 : 2 ≤ kappa W := two_le_kappa_of_two_le_disjoint W hr
  have hκ1 : 1 < kappa W := by linarith
  have hκ_pos : 0 < kappa W := kappa_pos W
  have hκ_sub : 0 < kappa W - 1 := by linarith
  let j : ℕ := Nat.floor ((Fintype.card X : ℝ) / (kappa W - 1)) + 1
  have hj_gt : (Fintype.card X : ℝ) / (kappa W - 1) < (2 : ℝ) ^ j := by
    have h1 : (Fintype.card X : ℝ) / (kappa W - 1) < (j : ℝ) := by
      simpa [j] using Nat.lt_floor_add_one ((Fintype.card X : ℝ) / (kappa W - 1))
    have h2 : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
    linarith
  have hAj_ge : (2 : ℝ) ^ j ≤ (zeroErrMaxMsg W j : ℝ) := by
    have h1 : 2 ^ j ≤ (disjointSupportCount W) ^ j := Nat.pow_le_pow_left hr j
    have h2 := h1.trans (disjointSupportCount_pow_le_zeroErrMaxMsg W j)
    exact_mod_cast h2
  have htail := alphaPack_ge_sub_tail W hκ1 j
  have hpow_pos : 0 < (kappa W) ^ j := pow_pos hκ_pos j
  have hrew : (zeroErrMaxMsg W j : ℝ) / (kappa W) ^ j -
      (Fintype.card X : ℝ) / ((kappa W - 1) * (kappa W) ^ j) =
      ((zeroErrMaxMsg W j : ℝ) - (Fintype.card X : ℝ) / (kappa W - 1)) / (kappa W) ^ j := by
    field_simp [hκ_sub.ne', hpow_pos.ne']
  rw [hrew] at htail
  exact lt_of_lt_of_le (div_pos (by linarith) hpow_pos) htail

/-- Strict upper bound `alphaPack W < 1` whenever `disjointSupportCount W < kappa W`. -/
theorem alphaPack_lt_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hκ : (disjointSupportCount W : ℝ) < kappa W) :
    alphaPack W < 1 :=
  lt_of_le_of_lt (alphaPack_le_disjoint_div_kappa W) ((div_lt_one (kappa_pos W)).mpr hκ)

/-! ### 4. Endpoint Max-Min Divergence Values `B_Y` and `B_star` (`DJ` §1 & `CS` §1–4) -/

/-- Minimum tilted divergence over `𝒬`: `D_*(U) = inf_{Q ∈ 𝒬} d(U, Q)`. -/
noncomputable def D_star {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) : ℝ :=
  sInf ((fun Q : Simplex Y => divCost W U Q) '' optOutputDists W)

/-- Full-simplex endpoint value `B_Y = sup_{U ∈ Π} inf_{Q ∈ 𝒬} d(U, Q)`. -/
noncomputable def B_Y {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : ℝ :=
  sSup (D_star W '' optInputDists W)

/-- Core-balanced endpoint value `B_* = sup_{U ∈ Π_*} inf_{Q ∈ 𝒬} d(U, Q)`. -/
noncomputable def B_star {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : ℝ :=
  sSup (D_star W '' coreBalancedInputs W)

lemma D_star_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) : 0 ≤ D_star W U := by
  apply le_csInf ((optOutputDists_nonempty W).image _)
  rintro _ ⟨Q, hQ, rfl⟩
  exact divCost_nonneg W U hQ

lemma D_star_le_divCost {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) {Q : Simplex Y} (hQ : Q ∈ optOutputDists W) :
    D_star W U ≤ divCost W U Q := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨Q', hQ', rfl⟩; exact divCost_nonneg W U hQ'⟩
  · exact ⟨Q, hQ, rfl⟩

lemma D_star_le_L {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) : D_star W U ≤ W.L := by
  obtain ⟨Q, hQ⟩ := optOutputDists_nonempty W
  exact (D_star_le_divCost W U hQ).trans (divCost_le_L W U hQ)

lemma le_D_star {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (U : Simplex X) {c : ℝ} (hc : ∀ Q ∈ optOutputDists W, c ≤ divCost W U Q) :
    c ≤ D_star W U := by
  apply le_csInf ((optOutputDists_nonempty W).image _)
  rintro _ ⟨Q, hQ, rfl⟩
  exact hc Q hQ

private lemma sup_D_star_saddle {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {A : Finset Y} (hA : activeOptimalOutputs W ⊆ A) :
    let val := sSup (D_star W '' inputPolytope W A)
    ∃ (U₀ : Simplex X) (Q₀ : Simplex Y),
      U₀ ∈ inputPolytope W A ∧ Q₀ ∈ optOutputDists W ∧
      (∀ Q ∈ optOutputDists W, val ≤ divCost W U₀ Q) ∧
      (∀ U ∈ inputPolytope W A, divCost W U Q₀ ≤ val) := by
  dsimp only
  obtain ⟨U₀, Q₀, hU₀, hQ₀, hminQ, hmaxU⟩ := divCost_saddle_point W hA
  have hPA_ne : (inputPolytope W A).Nonempty := ⟨U₀, hU₀⟩
  have hbdd : BddAbove (D_star W '' inputPolytope W A) :=
    ⟨W.L, by rintro _ ⟨U, _, rfl⟩; exact D_star_le_L W U⟩
  have hval_eq : sSup (D_star W '' inputPolytope W A) = divCost W U₀ Q₀ := by
    apply le_antisymm
    · apply csSup_le (hPA_ne.image _)
      rintro _ ⟨U, hU, rfl⟩
      exact (D_star_le_divCost W U hQ₀).trans (hmaxU U hU)
    · exact (le_D_star W U₀ hminQ).trans (le_csSup hbdd ⟨U₀, hU₀, rfl⟩)
  rw [hval_eq]
  exact ⟨U₀, Q₀, hU₀, hQ₀, hminQ, hmaxU⟩

/-- Saddle-point attainment for `B_Y W` on `Π × 𝒬`. -/
theorem B_Y_saddle {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ (U₀ : Simplex X) (Q₀ : Simplex Y),
      U₀ ∈ optInputDists W ∧ Q₀ ∈ optOutputDists W ∧
      (∀ Q ∈ optOutputDists W, B_Y W ≤ divCost W U₀ Q) ∧
      (∀ U ∈ optInputDists W, divCost W U Q₀ ≤ B_Y W) := by
  have h := sup_D_star_saddle W (A := Finset.univ) (Finset.subset_univ _)
  rwa [inputPolytope_univ] at h

/-- Saddle-point attainment for `B_star W` on `Π_* × 𝒬`. -/
theorem B_star_saddle {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ (U₀ : Simplex X) (Q₀ : Simplex Y),
      U₀ ∈ coreBalancedInputs W ∧ Q₀ ∈ optOutputDists W ∧
      (∀ Q ∈ optOutputDists W, B_star W ≤ divCost W U₀ Q) ∧
      (∀ U ∈ coreBalancedInputs W, divCost W U Q₀ ≤ B_star W) := by
  have h := sup_D_star_saddle W (A := activeOptimalOutputs W) subset_rfl
  rwa [inputPolytope_activeOptimalOutputs] at h

lemma exists_optOutput_le_B_star {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ Q₀ ∈ optOutputDists W, ∀ U ∈ coreBalancedInputs W, divCost W U Q₀ ≤ B_star W := by
  obtain ⟨_, Q₀, _, hQ₀, _, hmaxU⟩ := B_star_saddle W
  exact ⟨Q₀, hQ₀, hmaxU⟩

lemma exists_coreBalanced_ge_B_star {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    ∃ U₀ ∈ coreBalancedInputs W, ∀ Q ∈ optOutputDists W, B_star W ≤ divCost W U₀ Q := by
  obtain ⟨U₀, _, hU₀, _, hminQ, _⟩ := B_star_saddle W
  exact ⟨U₀, hU₀, hminQ⟩

lemma B_Y_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 0 ≤ B_Y W := by
  obtain ⟨U₀, Q₀, _, hQ₀, _, hmaxU⟩ := B_Y_saddle W
  obtain ⟨U₁, hU₁⟩ := optInputDists_nonempty W
  exact (divCost_nonneg W U₁ hQ₀).trans (hmaxU U₁ hU₁)

lemma B_Y_le_B_star {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : B_Y W ≤ B_star W := by
  have hbdd : BddAbove (D_star W '' coreBalancedInputs W) :=
    ⟨W.L, by rintro _ ⟨U, _, rfl⟩; exact D_star_le_L W U⟩
  exact csSup_le_csSup hbdd ((optInputDists_nonempty W).image _)
    (Set.image_mono (optInputDists_subset_coreBalancedInputs W))

lemma B_star_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : 0 ≤ B_star W :=
  (B_Y_nonneg W).trans (B_Y_le_B_star W)

lemma B_star_le_L {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : B_star W ≤ W.L := by
  obtain ⟨U₀, Q₀, _, hQ₀, hminQ, _⟩ := B_star_saddle W
  exact (hminQ Q₀ hQ₀).trans (divCost_le_L W U₀ hQ₀)

/-- `CS` §1 / `DJ` §1 inequality: `B_Y W ≤ E_sp(W, R₀)`. -/
theorem B_Y_le_spherePackingReal {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) : B_Y W ≤ spherePackingReal W (R0 W) := by
  obtain ⟨Q₀, hQ₀, hQ₀_le⟩ := exists_optOutput_divCost_le_B W
  obtain ⟨U₀, _, hU₀, _, hminQ, _⟩ := B_Y_saddle W
  exact (hminQ Q₀ hQ₀).trans (hQ₀_le U₀ hU₀)

/-- **CS (3) exact limit formula**: `G_W(ρ) - ρ * R₀(W) → B_Y(W)` as `ρ → ∞`. -/
theorem tendsto_gallager_sub_mul_R0_B_Y {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) :
    Tendsto (fun ρ : ℝ => gallagerG W ρ - ρ * R0 W) atTop (nhds (B_Y W)) := by
  let f : ℝ → ℝ := fun ρ => gallagerG W ρ - ρ * R0 W
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop f := by
    refine ⟨W.L, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    exact gallagerG_sub_mul_R0_le_L W hρ
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop f := by
    refine ⟨R0 W - Real.log (W.activeOutputs.card : ℝ), ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    have hb := (gallagerG_bounds W hρ).1
    dsimp only [f]; linarith
  have hle_liminf : B_Y W ≤ Filter.liminf f atTop := by
    obtain ⟨Q₀, hQ₀, hQ₀_le⟩ := exists_optOutput_divCost_le_liminf W
    obtain ⟨U₀, _, hU₀, _, hminQ, _⟩ := B_Y_saddle W
    exact (hminQ Q₀ hQ₀).trans (hQ₀_le U₀ hU₀)
  have hlimsup_le : Filter.limsup f atTop ≤ B_Y W := by
    obtain ⟨U₁, hU₁, hU₁_ge⟩ := exists_optInput_limsup_le_divCost W
    obtain ⟨_, Q₁, _, hQ₁, _, hmaxU⟩ := B_Y_saddle W
    exact (hU₁_ge Q₁ hQ₁).trans (hmaxU U₁ hU₁)
  have hinf_le_sup : Filter.liminf f atTop ≤ Filter.limsup f atTop :=
    Filter.liminf_le_limsup hbdd_le hbdd_ge
  have hinf_eq : Filter.liminf f atTop = B_Y W := le_antisymm (hinf_le_sup.trans hlimsup_le) hle_liminf
  have hsup_eq : Filter.limsup f atTop = B_Y W := le_antisymm hlimsup_le (hle_liminf.trans hinf_le_sup)
  exact tendsto_of_liminf_eq_limsup hinf_eq hsup_eq hbdd_le hbdd_ge

end FeedbackDMC.TrackD
