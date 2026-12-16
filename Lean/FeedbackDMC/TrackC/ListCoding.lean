module

public import FeedbackDMC.TrackC.ZeroError
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Track C: Finite-Blocklength Non-Feedback `k`-List Coding & Feedback Suffix Achievability

Provides:
1. Pure finite-sum non-feedback `k`-list coding (`exists_det_list_code`, `exists_det_list_code_max`)
   with zero MeasureTheory dependencies (reused by Track C `SuperCritical`/`Smoothing` and Track D).
2. 1-round feedback list-plus-suffix achievability (`optMaxErr_le_list_suffix`) on any DMC with
   `2 ≤ disjointSupportCount W`.
3. Zero-error converse bound (`optAvgErr_pos_of_gt_kappa_pow`): `(kappa W)^n < M → 0 < optAvgErr`.
4. Asymptotic sphere-packing achievability (`liminf_expMax_ge_spherePacking` in `ENNReal`, plus
   real-valued `expMaxReal` corollaries).
-/

@[expose] public section

namespace FeedbackDMC.TrackC

open Finset BigOperators Filter Topology

/-! ### 1. Non-Feedback Block Likelihoods, List-Miss Probability, and Top-`k` ML List -/

/-- Non-feedback blocklength-`b` channel likelihood `W^b(y | c)`. -/
noncomputable def blockProb {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {b : ℕ} (c : Fin b → X) (y : Fin b → Y) : ℝ :=
  ∏ t : Fin b, W.prob (c t) (y t)

lemma blockProb_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {b : ℕ} (c : Fin b → X) (y : Fin b → Y) :
    0 ≤ blockProb W c y :=
  Finset.prod_nonneg fun _ _ => W.nonneg _ _

lemma blockProb_sum_one {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {b : ℕ} (c : Fin b → X) :
    ∑ y : Fin b → Y, blockProb W c y = 1 := by
  unfold blockProb
  rw [← Fintype.prod_sum]
  simp [W.row_sum]

/-- List-miss probability for message `m` under non-feedback codebook `cb` and list decoder `ldec`. -/
noncomputable def listMissProb {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {b M : ℕ} (cb : Fin M → Fin b → X)
    (ldec : (Fin b → Y) → Finset (Fin M)) (m : Fin M) : ℝ := by
  classical
  exact ∑ y : Fin b → Y, if m ∈ ldec y then 0 else blockProb W (cb m) y

/-- Uniform-average list-miss probability of `(cb, ldec)`. -/
noncomputable def avgListMissProb {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {b M : ℕ} (cb : Fin M → Fin b → X)
    (ldec : (Fin b → Y) → Finset (Fin M)) : ℝ :=
  (∑ m : Fin M, listMissProb W cb ldec m) / (M : ℝ)

lemma listMissProb_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {b M : ℕ} (cb : Fin M → Fin b → X)
    (ldec : (Fin b → Y) → Finset (Fin M)) (m : Fin M) :
    0 ≤ listMissProb W cb ldec m := by
  classical
  unfold listMissProb
  exact Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact le_rfl
    · exact blockProb_nonneg W (cb m) y

lemma avgListMissProb_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {b M : ℕ} (cb : Fin M → Fin b → X)
    (ldec : (Fin b → Y) → Finset (Fin M)) :
    0 ≤ avgListMissProb W cb ldec :=
  div_nonneg (Finset.sum_nonneg fun m _ => listMissProb_nonneg W cb ldec m) (Nat.cast_nonneg M)

/-- Greedy deterministic top-`k` subset maximizing a real score `f : Fin M → ℝ`. -/
noncomputable def topK {M : ℕ} (f : Fin M → ℝ) : ℕ → Finset (Fin M)
  | 0 => ∅
  | k + 1 => by
    classical
    let prev := topK f k
    exact if h : (Finset.univ \ prev).Nonempty then
      insert (Classical.choose (Finset.exists_max_image (Finset.univ \ prev) f h)) prev
    else prev

lemma topK_card {M : ℕ} (f : Fin M → ℝ) :
    ∀ k : ℕ, (topK f k).card = min k M
  | 0 => by simp [topK]
  | k + 1 => by
    classical
    have ih := topK_card f k
    unfold topK
    dsimp only
    split_ifs with h
    · have hmem : Classical.choose (Finset.exists_max_image (Finset.univ \ topK f k) f h) ∈
          Finset.univ \ topK f k :=
        (Classical.choose_spec (Finset.exists_max_image (Finset.univ \ topK f k) f h)).1
      have hnot : Classical.choose (Finset.exists_max_image (Finset.univ \ topK f k) f h) ∉
          topK f k := (Finset.mem_sdiff.mp hmem).2
      have hlt : (topK f k).card < M := by
        have hpos : 0 < (Finset.univ \ topK f k).card := h.card_pos
        have hsub : (topK f k) ⊆ Finset.univ := Finset.subset_univ _
        have hcs : (Finset.univ \ topK f k).card = M - (topK f k).card := by
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
        omega
      rw [Finset.card_insert_of_notMem hnot, ih]
      omega
    · have hempty : Finset.univ \ topK f k = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hge : M ≤ (topK f k).card := by
        have hsub : (Finset.univ : Finset (Fin M)) ⊆ topK f k :=
          Finset.sdiff_eq_empty_iff_subset.mp hempty
        simpa using Finset.card_le_card hsub
      rw [ih] at hge ⊢
      omega

lemma topK_card_le {M : ℕ} (f : Fin M → ℝ) (k : ℕ) : (topK f k).card ≤ k := by
  rw [topK_card]; exact min_le_left k M

lemma le_of_mem_topK_of_notMem_topK {M : ℕ} (f : Fin M → ℝ) :
    ∀ (k : ℕ) {a b : Fin M}, a ∈ topK f k → b ∉ topK f k → f b ≤ f a
  | 0, _, _, ha, _ => (Finset.notMem_empty _ ha).elim
  | k + 1, a, b, ha, hb => by
    classical
    unfold topK at ha hb
    dsimp only at ha hb
    split_ifs at ha hb with h
    · set aStar := Classical.choose (Finset.exists_max_image (Finset.univ \ topK f k) f h)
      have haStar := Classical.choose_spec (Finset.exists_max_image (Finset.univ \ topK f k) f h)
      have hb_not_prev : b ∉ topK f k := fun hmem => hb (Finset.mem_insert_of_mem hmem)
      rcases Finset.mem_insert.mp ha with rfl | ha_prev
      · exact haStar.2 b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_not_prev⟩)
      · exact le_of_mem_topK_of_notMem_topK f k ha_prev hb_not_prev
    · exact le_of_mem_topK_of_notMem_topK f k ha hb

/-! ### 2. Pure Finite-Sum Random `k`-List Coding Theorem -/

private lemma nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : k.factorial * n.choose k = n.descFactorial k :=
    (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
  have h3 : 1 ≤ k.factorial := Nat.factorial_pos k
  calc n.choose k = 1 * n.choose k := (one_mul _).symm
    _ ≤ k.factorial * n.choose k := Nat.mul_le_mul_right _ h3
    _ = n.descFactorial k := h1
    _ ≤ n ^ k := h2

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Reusable finite-blocklength non-feedback `k`-list coding theorem (average list-miss)**:
    for any finite DMC `W`, blocklength `b`, `1 ≤ M`, `1 ≤ k`, and `0 < ρ ≤ k`, there exists
    a deterministic non-feedback codebook `cb` and list decoder `ldec` of list size `≤ k`
    with average list-miss probability `≤ M^ρ * exp(-b * G_W(ρ))`. -/
theorem exists_det_list_code {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (b M k : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρk : ρ ≤ (k : ℝ)) :
    ∃ (cb : Fin M → Fin b → X) (ldec : (Fin b → Y) → Finset (Fin M)),
      (∀ y, (ldec y).card ≤ k) ∧
      avgListMissProb W cb ldec ≤ (M : ℝ) ^ ρ * Real.exp (-(b : ℝ) * gallagerG W ρ) := by
  classical
  by_cases hMk : M ≤ k
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨fun _ _ => x₀, fun _ => Finset.univ, fun _ => by simpa using hMk, ?_⟩
    have h0 : avgListMissProb W (fun (_ : Fin M) (_ : Fin b) => x₀)
        (fun (_ : Fin b → Y) => (Finset.univ : Finset (Fin M))) = 0 := by
      unfold avgListMissProb listMissProb
      simp
    rw [h0]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) ρ) (Real.exp_pos _).le
  · have hkltM : k < M := Nat.lt_of_not_ge hMk
    have hMpos : 0 < M := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_pos : 0 < 1 + ρ := by linarith
    let α : ℝ := 1 / (1 + ρ)
    have hα_pos : 0 < α := div_pos one_pos hp_pos
    obtain ⟨π, hπZ⟩ := gallagerZ_attained W hρ0.le
    let μ₁ : (Fin b → X) → ℝ := fun c => ∏ t : Fin b, π (c t)
    have hμ₁_nn : ∀ c, 0 ≤ μ₁ c := fun c => Finset.prod_nonneg fun t _ => π.nonneg (c t)
    have hμ₁_sum : ∑ c : Fin b → X, μ₁ c = 1 := by
      dsimp only [μ₁]
      rw [← Fintype.prod_sum]
      simp [π.sum_eq_one]
    let μ : (Fin M → Fin b → X) → ℝ := fun cb => ∏ m : Fin M, μ₁ (cb m)
    have hμ_nn : ∀ cb, 0 ≤ μ cb := fun cb => Finset.prod_nonneg fun m _ => hμ₁_nn (cb m)
    have hμ_sum : ∑ cb : Fin M → Fin b → X, μ cb = 1 := by
      dsimp only [μ]
      rw [← Fintype.prod_sum]
      simp [hμ₁_sum]
    let Eα : (Fin b → Y) → ℝ := fun y => ∑ c : Fin b → X, μ₁ c * (blockProb W c y) ^ α
    have hEα_nn : ∀ y, 0 ≤ Eα y := fun y =>
      Finset.sum_nonneg fun c _ => mul_nonneg (hμ₁_nn c) (Real.rpow_nonneg (blockProb_nonneg W c y) α)
    have hEα_prod : ∀ y : Fin b → Y,
        Eα y = ∏ t : Fin b, ∑ x : X, π x * (W.prob x (y t)) ^ α := by
      intro y
      dsimp only [Eα, μ₁, blockProb]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [finset_prod_rpow _ _ _ (fun t _ => W.nonneg (c t) (y t)), ← Finset.prod_mul_distrib]
    have hsum_Eα : ∑ y : Fin b → Y, (Eα y) ^ (1 + ρ) = (gallagerZ W ρ) ^ b := by
      have hterm : ∀ y : Fin b → Y,
          (Eα y) ^ (1 + ρ) = ∏ t : Fin b, (∑ x : X, π x * (W.prob x (y t)) ^ α) ^ (1 + ρ) := by
        intro y
        rw [hEα_prod y, finset_prod_rpow]
        intro t _
        exact Finset.sum_nonneg fun x _ =>
          mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x (y t)) α)
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin b) (y : Y) => (∑ x : X, π x * (W.prob x y) ^ α) ^ (1 + ρ))]
      have hfac : (∑ y : Y, (∑ x : X, π x * (W.prob x y) ^ α) ^ (1 + ρ)) = gallagerZ W ρ := hπZ
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hfac]
    let topKDec : (Fin M → Fin b → X) → (Fin b → Y) → Finset (Fin M) :=
      fun cb y => topK (fun j => blockProb W (cb j) y) k
    have hmsg_exp : ∀ m : Fin M,
        ∑ cb : Fin M → Fin b → X, μ cb * listMissProb W cb (topKDec cb) m ≤
          (M : ℝ) ^ ρ * (gallagerZ W ρ) ^ b := by
      intro m
      unfold listMissProb
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [← hsum_Eα, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      let splitCb : (Fin M → Fin b → X) ≃ (Fin b → X) × ({ j : Fin M // j ≠ m } → Fin b → X) :=
        { toFun := fun cb => (cb m, fun j => cb j.1)
          invFun := fun p j => if h : j = m then p.1 else p.2 ⟨j, h⟩
          left_inv := fun cb => by
            funext j; dsimp only; split_ifs with h
            · subst h; rfl
            · rfl
          right_inv := fun ⟨c, cb'⟩ => by
            apply Prod.ext
            · simp
            · funext j; simp [j.2] }
      let μ' : ({ j : Fin M // j ≠ m } → Fin b → X) → ℝ :=
        fun cb' => ∏ j : { j : Fin M // j ≠ m }, μ₁ (cb' j)
      have hμ'_nn : ∀ cb', 0 ≤ μ' cb' := fun cb' => Finset.prod_nonneg fun j _ => hμ₁_nn (cb' j)
      have hμ'_sum : ∑ cb' : { j : Fin M // j ≠ m } → Fin b → X, μ' cb' = 1 := by
        dsimp only [μ']
        rw [← Fintype.prod_sum]
        simp [hμ₁_sum]
      have hμ_split : ∀ (c : Fin b → X) (cb' : { j : Fin M // j ≠ m } → Fin b → X),
          μ (splitCb.symm (c, cb')) = μ₁ c * μ' cb' := by
        intro c cb'
        dsimp only [μ, μ', splitCb, Equiv.coe_fn_symm_mk]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
        simp only [↓reduceDIte]
        congr 1
        refine Finset.prod_bij (fun j hj => (⟨j, Finset.ne_of_mem_erase hj⟩ : { j : Fin M // j ≠ m }))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by
            have hne : j ≠ m := Finset.ne_of_mem_erase hj
            simp [hne])
      rw [← Equiv.sum_comp splitCb.symm, Fintype.sum_prod_type]
      have hinner : ∀ c : Fin b → X,
          (∑ cb' : { j : Fin M // j ≠ m } → Fin b → X,
            μ (splitCb.symm (c, cb')) *
              (if m ∈ topKDec (splitCb.symm (c, cb')) y then 0
               else blockProb W (splitCb.symm (c, cb') m) y)) ≤
          μ₁ c * ((M : ℝ) ^ ρ * (blockProb W c y) ^ α * (Eα y) ^ ρ) := by
        intro c
        set P : ℝ := blockProb W c y
        have hP_nn : 0 ≤ P := blockProb_nonneg W c y
        have hcb_m : ∀ cb', splitCb.symm (c, cb') m = c := fun _ => by simp [splitCb]
        simp_rw [hμ_split, hcb_m, mul_assoc, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hμ₁_nn c)
        rcases eq_or_lt_of_le hP_nn with hP0 | hPpos
        · have hzero : ∑ cb' : { j : Fin M // j ≠ m } → Fin b → X,
              μ' cb' * (if m ∈ topKDec (splitCb.symm (c, cb')) y then 0 else P) = 0 := by
            refine Finset.sum_eq_zero fun cb' _ => ?_
            rw [← hP0]; simp
          rw [hzero]
          exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) ρ)
            (mul_nonneg (Real.rpow_nonneg hP_nn α) (Real.rpow_nonneg (hEα_nn y) ρ))
        · let subs : Finset (Finset { j : Fin M // j ≠ m }) := Finset.univ.powersetCard k
          let Sfun : ({ j : Fin M // j ≠ m } → Fin b → X) → ℝ := fun cb' =>
            ∑ J ∈ subs, ∏ j ∈ J, (blockProb W (cb' j) y / P) ^ α
          have hS_nn : ∀ cb', 0 ≤ Sfun cb' := fun cb' =>
            Finset.sum_nonneg fun J _ => Finset.prod_nonneg fun j _ =>
              Real.rpow_nonneg (div_nonneg (blockProb_nonneg W (cb' j) y) hPpos.le) α
          have hpt : ∀ cb',
              (if m ∈ topKDec (splitCb.symm (c, cb')) y then 0 else P) ≤
                P * (Sfun cb') ^ (ρ / (k : ℝ)) := by
            intro cb'
            split_ifs with hm
            · exact mul_nonneg hPpos.le (Real.rpow_nonneg (hS_nn cb') _)
            · suffices h1 : (1 : ℝ) ≤ (Sfun cb') ^ (ρ / (k : ℝ)) by nlinarith
              suffices hS1 : (1 : ℝ) ≤ Sfun cb' by
                have h := Real.rpow_le_rpow zero_le_one hS1 (div_nonneg hρ0.le hkpos.le)
                simpa using h
              let L := topKDec (splitCb.symm (c, cb')) y
              let J₀ : Finset { j : Fin M // j ≠ m } := L.subtype (fun j => j ≠ m)
              have hJ₀_mem : J₀ ∈ subs := by
                rw [Finset.mem_powersetCard]
                refine ⟨Finset.subset_univ _, ?_⟩
                have hcard_eq : J₀.card = L.card := by
                  dsimp only [J₀]
                  rw [Finset.card_subtype]
                  congr 1
                  ext j
                  simp only [Finset.mem_filter, and_iff_left_iff_imp]
                  intro hj hjm
                  exact hm (hjm ▸ hj)
                rw [hcard_eq]
                dsimp only [L, topKDec]
                rw [topK_card, min_eq_left hkltM.le]
              have hprod1 : (1 : ℝ) ≤ ∏ j ∈ J₀, (blockProb W (cb' j) y / P) ^ α := by
                have h1 : (1 : ℝ) = ∏ _j ∈ J₀, (1 : ℝ) := by simp
                rw [h1]
                refine prod_le_prod_of_nonneg J₀ (fun _ => (1 : ℝ)) _ (fun _ _ => zero_le_one) fun j hj => ?_
                have hjL : j.1 ∈ L := (Finset.mem_subtype.mp hj)
                have hgeP : P ≤ blockProb W (cb' j) y := by
                  have hle := le_of_mem_topK_of_notMem_topK
                    (fun i => blockProb W (splitCb.symm (c, cb') i) y) k hjL hm
                  have heq_j : splitCb.symm (c, cb') j.1 = cb' j := by simp [splitCb, j.2]
                  rw [hcb_m cb', heq_j] at hle
                  exact hle
                have hdiv1 : 1 ≤ blockProb W (cb' j) y / P := (one_le_div hPpos).mpr hgeP
                simpa using Real.rpow_le_rpow zero_le_one hdiv1 hα_pos.le
              exact hprod1.trans (Finset.single_le_sum
                (f := fun J => ∏ j ∈ J, (blockProb W (cb' j) y / P) ^ α)
                (fun J _ => Finset.prod_nonneg fun j _ =>
                  Real.rpow_nonneg (div_nonneg (blockProb_nonneg W (cb' j) y) hPpos.le) α) hJ₀_mem)
          have hstep1 : (∑ cb', μ' cb' * (if m ∈ topKDec (splitCb.symm (c, cb')) y then 0 else P)) ≤
              P * ∑ cb', μ' cb' * (Sfun cb') ^ (ρ / (k : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun cb' _ => ?_
            have h1 := mul_le_mul_of_nonneg_left (hpt cb') (hμ'_nn cb')
            linarith
          have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (ρ / (k : ℝ))) :=
            Real.concaveOn_rpow (div_nonneg hρ0.le hkpos.le) ((div_le_one hkpos).mpr hρk)
          have hjensen : ∑ cb', μ' cb' * (Sfun cb') ^ (ρ / (k : ℝ)) ≤
              (∑ cb', μ' cb' * Sfun cb') ^ (ρ / (k : ℝ)) := by
            have hj := hconc.le_map_sum (t := Finset.univ) (w := μ') (p := Sfun)
              (fun cb' _ => hμ'_nn cb') hμ'_sum (fun cb' _ => Set.mem_Ici.mpr (hS_nn cb'))
            simpa [smul_eq_mul] using hj
          have hsumS : ∑ cb', μ' cb' * Sfun cb' =
              (subs.card : ℝ) * (Eα y / P ^ α) ^ k := by
            dsimp only [Sfun]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            have htermJ : ∀ J ∈ subs,
                (∑ cb' : { j : Fin M // j ≠ m } → Fin b → X,
                  μ' cb' * ∏ j ∈ J, (blockProb W (cb' j) y / P) ^ α) =
                (Eα y / P ^ α) ^ k := by
              intro J hJ
              have hJcard : J.card = k := (Finset.mem_powersetCard.mp hJ).2
              have hprod_eq : ∀ cb' : { j : Fin M // j ≠ m } → Fin b → X,
                  μ' cb' * (∏ j ∈ J, (blockProb W (cb' j) y / P) ^ α) =
                  ∏ j : { j : Fin M // j ≠ m },
                    (μ₁ (cb' j) * if j ∈ J then (blockProb W (cb' j) y / P) ^ α else 1) := by
                intro cb'
                dsimp only [μ']
                rw [Finset.prod_mul_distrib]
                congr 1
                rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
                congr 1
                ext j; simp
              simp_rw [hprod_eq]
              rw [← Fintype.prod_sum (fun (j : { j : Fin M // j ≠ m }) (c' : Fin b → X) =>
                μ₁ c' * if j ∈ J then (blockProb W c' y / P) ^ α else 1)]
              have hfac : ∀ j : { j : Fin M // j ≠ m },
                  (∑ c' : Fin b → X,
                    μ₁ c' * if j ∈ J then (blockProb W c' y / P) ^ α else 1) =
                  if j ∈ J then Eα y / P ^ α else 1 := by
                intro j
                by_cases hj : j ∈ J
                · simp only [hj, ↓reduceIte]
                  dsimp only [Eα]
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun c' _ => ?_
                  rw [Real.div_rpow (blockProb_nonneg W c' y) hPpos.le, mul_div_assoc]
                · simp only [hj, ↓reduceIte, mul_one]
                  exact hμ₁_sum
              simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
              have hfilt : (Finset.univ.filter (fun j : { j : Fin M // j ≠ m } => j ∈ J)) = J := by
                ext j; simp
              rw [hfilt, hJcard]
            rw [Finset.sum_congr rfl htermJ, Finset.sum_const, nsmul_eq_mul]
          have hcard_le : (subs.card : ℝ) ≤ (M : ℝ) ^ k := by
            have hcard_sub : subs.card = (M - 1).choose k := by
              dsimp only [subs]
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_subtype_compl,
                Fintype.card_fin, Fintype.card_unique]
            rw [hcard_sub]
            have hnat : (M - 1).choose k ≤ M ^ k :=
              (nat_choose_le_pow (M - 1) k).trans (Nat.pow_le_pow_left (Nat.sub_le M 1) k)
            exact_mod_cast hnat
          have hsumS_le : ∑ cb', μ' cb' * Sfun cb' ≤ ((M : ℝ) * (Eα y / P ^ α)) ^ k := by
            rw [hsumS, mul_pow]
            exact mul_le_mul_of_nonneg_right hcard_le
              (pow_nonneg (div_nonneg (hEα_nn y) (Real.rpow_pos_of_pos hPpos α).le) k)
          have hbase_nn : 0 ≤ (M : ℝ) * (Eα y / P ^ α) :=
            mul_nonneg (Nat.cast_nonneg M) (div_nonneg (hEα_nn y) (Real.rpow_pos_of_pos hPpos α).le)
          have hsumS_nn : 0 ≤ ∑ cb', μ' cb' * Sfun cb' :=
            Finset.sum_nonneg fun cb' _ => mul_nonneg (hμ'_nn cb') (hS_nn cb')
          have hpow_le : (∑ cb', μ' cb' * Sfun cb') ^ (ρ / (k : ℝ)) ≤
              ((M : ℝ) * (Eα y / P ^ α)) ^ ρ := by
            have h1 := Real.rpow_le_rpow hsumS_nn hsumS_le (div_nonneg hρ0.le hkpos.le)
            rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn,
              mul_div_cancel₀ ρ hkpos.ne'] at h1
            exact h1
          have hcomb : P * ((M : ℝ) * (Eα y / P ^ α)) ^ ρ = (M : ℝ) ^ ρ * P ^ α * (Eα y) ^ ρ := by
            rw [Real.mul_rpow (Nat.cast_nonneg M) (div_nonneg (hEα_nn y) (Real.rpow_pos_of_pos hPpos α).le),
              Real.div_rpow (hEα_nn y) (Real.rpow_pos_of_pos hPpos α).le,
              ← Real.rpow_mul hPpos.le]
            have hPeq : P / P ^ (α * ρ) = P ^ α := by
              have h1 : P = P ^ (1 : ℝ) := (Real.rpow_one P).symm
              conv_lhs => arg 1; rw [h1]
              rw [← Real.rpow_sub hPpos]
              congr 1
              dsimp only [α]
              field_simp [hp_pos.ne']
              ring
            calc P * ((M : ℝ) ^ ρ * ((Eα y) ^ ρ / P ^ (α * ρ)))
                = (M : ℝ) ^ ρ * (P / P ^ (α * ρ)) * (Eα y) ^ ρ := by ring
              _ = (M : ℝ) ^ ρ * P ^ α * (Eα y) ^ ρ := by rw [hPeq]
          calc ∑ cb', μ' cb' * (if m ∈ topKDec (splitCb.symm (c, cb')) y then 0 else P)
              ≤ P * ∑ cb', μ' cb' * (Sfun cb') ^ (ρ / (k : ℝ)) := hstep1
            _ ≤ P * (∑ cb', μ' cb' * Sfun cb') ^ (ρ / (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hjensen hPpos.le
            _ ≤ P * ((M : ℝ) * (Eα y / P ^ α)) ^ ρ :=
                mul_le_mul_of_nonneg_left hpow_le hPpos.le
            _ = (M : ℝ) ^ ρ * (P ^ α * (Eα y) ^ ρ) := by rw [hcomb]; ring
      calc ∑ c : Fin b → X, ∑ cb' : { j : Fin M // j ≠ m } → Fin b → X,
            μ (splitCb.symm (c, cb')) *
              (if m ∈ topKDec (splitCb.symm (c, cb')) y then 0
               else blockProb W (splitCb.symm (c, cb') m) y)
          ≤ ∑ c : Fin b → X, μ₁ c * ((M : ℝ) ^ ρ * (blockProb W c y) ^ α * (Eα y) ^ ρ) :=
            Finset.sum_le_sum fun c _ => hinner c
        _ = (M : ℝ) ^ ρ * (Eα y * (Eα y) ^ ρ) := by
            dsimp only [Eα]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
        _ = (M : ℝ) ^ ρ * (Eα y) ^ (1 + ρ) := by
            congr 1
            rcases eq_or_lt_of_le (hEα_nn y) with hE0 | hEpos
            · rw [← hE0, zero_mul, Real.zero_rpow hp_pos.ne']
            · rw [Real.rpow_add hEpos, Real.rpow_one]
    have havg_exp : ∑ cb : Fin M → Fin b → X, μ cb * avgListMissProb W cb (topKDec cb) ≤
        (M : ℝ) ^ ρ * (gallagerZ W ρ) ^ b := by
      have hM_Rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      have hrewrite : (∑ cb : Fin M → Fin b → X, μ cb * avgListMissProb W cb (topKDec cb)) =
          (∑ m : Fin M, ∑ cb : Fin M → Fin b → X, μ cb * listMissProb W cb (topKDec cb) m) / (M : ℝ) := by
        unfold avgListMissProb
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
        congr 1
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hrewrite, div_le_iff₀ hM_Rpos]
      calc ∑ m : Fin M, ∑ cb : Fin M → Fin b → X, μ cb * listMissProb W cb (topKDec cb) m
          ≤ ∑ _m : Fin M, (M : ℝ) ^ ρ * (gallagerZ W ρ) ^ b :=
            Finset.sum_le_sum fun m _ => hmsg_exp m
        _ = (M : ℝ) ^ ρ * (gallagerZ W ρ) ^ b * (M : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have : Nonempty (Fin M → Fin b → X) := by
      obtain ⟨x₀⟩ := ‹Nonempty X›
      exact ⟨fun _ _ => x₀⟩
    obtain ⟨cbStar, _, hcbStar_min⟩ :=
      Finset.exists_min_image Finset.univ (fun cb : Fin M → Fin b → X => avgListMissProb W cb (topKDec cb))
        Finset.univ_nonempty
    have hdet_le : avgListMissProb W cbStar (topKDec cbStar) ≤ (M : ℝ) ^ ρ * (gallagerZ W ρ) ^ b := by
      calc avgListMissProb W cbStar (topKDec cbStar)
          = (∑ cb : Fin M → Fin b → X, μ cb) * avgListMissProb W cbStar (topKDec cbStar) := by
            rw [hμ_sum, one_mul]
        _ = ∑ cb : Fin M → Fin b → X, μ cb * avgListMissProb W cbStar (topKDec cbStar) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ cb : Fin M → Fin b → X, μ cb * avgListMissProb W cb (topKDec cb) :=
            Finset.sum_le_sum fun cb _ =>
              mul_le_mul_of_nonneg_left (hcbStar_min cb (Finset.mem_univ cb)) (hμ_nn cb)
        _ ≤ (M : ℝ) ^ ρ * (gallagerZ W ρ) ^ b := havg_exp
    have hexp_eq : (gallagerZ W ρ) ^ b = Real.exp (-(b : ℝ) * gallagerG W ρ) := by
      unfold gallagerG
      have hZpos : 0 < gallagerZ W ρ := gallagerZ_pos W hρ0.le
      rw [neg_mul, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hZpos]
    rw [hexp_eq] at hdet_le
    exact ⟨cbStar, topKDec cbStar, fun y => topK_card_le _ k, hdet_le⟩

/-- **Max-message (expurgated) non-feedback `k`-list coding theorem**:
    via virtual doubling (`2 * M` messages, keeping the best `M`), EVERY message `m` satisfies
    `listMissProb W cb ldec m ≤ 2 * (2 * M)^ρ * exp(-b * G_W(ρ))`. -/
theorem exists_det_list_code_max {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (b M k : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρk : ρ ≤ (k : ℝ)) :
    ∃ (cb : Fin M → Fin b → X) (ldec : (Fin b → Y) → Finset (Fin M)),
      (∀ y, (ldec y).card ≤ k) ∧
      ∀ m : Fin M, listMissProb W cb ldec m ≤
        2 * (2 * (M : ℝ)) ^ ρ * Real.exp (-(b : ℝ) * gallagerG W ρ) := by
  classical
  have h2M : 1 ≤ 2 * M := by omega
  obtain ⟨cb₂, ldec₂, hcard₂, havg₂⟩ := exists_det_list_code W b (2 * M) k hk h2M hρ0 hρk
  let p := avgListMissProb W cb₂ ldec₂
  let good : Finset (Fin (2 * M)) := Finset.univ.filter (fun m => listMissProb W cb₂ ldec₂ m ≤ 2 * p)
  have hgood_card : M ≤ good.card := by
    by_contra hlt
    push Not at hlt
    let bad : Finset (Fin (2 * M)) := Finset.univ.filter (fun m => ¬ (listMissProb W cb₂ ldec₂ m ≤ 2 * p))
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; exact h2 h1
    have hunion : good ∪ bad = Finset.univ := by
      ext m
      simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    have hsum_card : good.card + bad.card = 2 * M := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hbad_gt : M < bad.card := by omega
    have hbad_ne : bad.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_bad : (bad.card : ℝ) * (2 * p) < ∑ m ∈ bad, listMissProb W cb₂ ldec₂ m := by
      calc (bad.card : ℝ) * (2 * p)
          = ∑ _m ∈ bad, (2 * p) := by simp
        _ < ∑ m ∈ bad, listMissProb W cb₂ ldec₂ m :=
            Finset.sum_lt_sum_of_nonempty hbad_ne fun m hm => by
              have := (Finset.mem_filter.mp hm).2; linarith
    have htot_ge : ∑ m ∈ bad, listMissProb W cb₂ ldec₂ m ≤ ∑ m : Fin (2 * M), listMissProb W cb₂ ldec₂ m :=
      Finset.sum_le_univ_sum_of_nonneg fun m => listMissProb_nonneg W cb₂ ldec₂ m
    have htot_eq : ∑ m : Fin (2 * M), listMissProb W cb₂ ldec₂ m = ((2 * M : ℕ) : ℝ) * p := by
      have hpos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [p, avgListMissProb]
      rw [mul_div_cancel₀ _ hpos.ne']
    have hp_nn : 0 ≤ p := avgListMissProb_nonneg W cb₂ ldec₂
    have hbad_ge : ((2 * M : ℕ) : ℝ) * p ≤ (bad.card : ℝ) * (2 * p) := by
      have h1 : (M : ℝ) ≤ (bad.card : ℝ) := Nat.cast_le.mpr (le_of_lt hbad_gt)
      push_cast; nlinarith
    linarith
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgood_card
  let e : Fin M ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let f : Fin M ↪ Fin (2 * M) := ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let cb : Fin M → Fin b → X := fun m => cb₂ (f m)
  let ldec : (Fin b → Y) → Finset (Fin M) := fun y => Finset.univ.filter (fun m => f m ∈ ldec₂ y)
  refine ⟨cb, ldec, ?_, ?_⟩
  · intro y
    have hsub_img : (ldec y).image f ⊆ ldec₂ y := by
      intro j hj
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hm).2
    calc (ldec y).card = ((ldec y).image f).card := (Finset.card_image_of_injective _ f.injective).symm
      _ ≤ (ldec₂ y).card := Finset.card_le_card hsub_img
      _ ≤ k := hcard₂ y
  · intro m
    have hEq : listMissProb W cb ldec m = listMissProb W cb₂ ldec₂ (f m) := by
      unfold listMissProb
      refine Finset.sum_congr rfl fun y _ => ?_
      have hiff : m ∈ ldec y ↔ f m ∈ ldec₂ y := by simp [ldec]
      simp [cb, hiff]
    rw [hEq]
    have hfm : f m ∈ good := hSsub (e m).2
    have hle1 : listMissProb W cb₂ ldec₂ (f m) ≤ 2 * p := (Finset.mem_filter.mp hfm).2
    have h2M_cast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; rfl
    rw [h2M_cast] at havg₂
    have hle2 : 2 * p ≤ 2 * ((2 * (M : ℝ)) ^ ρ * Real.exp (-(b : ℝ) * gallagerG W ρ)) :=
      mul_le_mul_of_nonneg_left havg₂ (by norm_num)
    linarith

/-! ### 3. Feedback List-Plus-Suffix Achievability (`r(W) ≥ 2`) -/

/-- Convert any non-feedback `k`-list code `(cb, ldec)` of length `b = n - ⌈log₂ k⌉` into a
    causal feedback code of length `n` using a 1-round feedback binary suffix on two disjoint
    inputs `x₀, x₁`, dominating each message's error by its list-miss probability. -/
theorem exists_feedbackCode_of_listCode {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) {x₀ x₁ : X} (hdisj : Disjoint (W.supp x₀) (W.supp x₁))
    {n M k : ℕ} (hM : 1 ≤ M) (hn : Nat.clog 2 k ≤ n)
    (cb : Fin M → Fin (n - Nat.clog 2 k) → X)
    (ldec : (Fin (n - Nat.clog 2 k) → Y) → Finset (Fin M))
    (hcard : ∀ y, (ldec y).card ≤ k) :
    ∃ C : FeedbackCode X Y n M, ∀ m : Fin M, condErr W C m ≤ listMissProb W cb ldec m := by
  classical
  have hMpos : 0 < M := by omega
  let l : ℕ := Nat.clog 2 k
  let b : ℕ := n - l
  have hbl : b + l = n := Nat.sub_add_cancel hn
  have hcard_pow : ∀ y_b : Fin b → Y, (ldec y_b).card ≤ 2 ^ l := fun y_b =>
    (hcard y_b).trans (Nat.le_pow_clog (by norm_num) k)
  let sufInput : Fin M → (Fin b → Y) → Fin l → X := fun m y_b j =>
    let S := ldec y_b
    if hm : m ∈ S then
      let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      encodeBit x₀ x₁ (eqv ⟨m, hm⟩).1 j.1
    else x₀
  let enc : FeedbackEncoder X Y n M :=
    { encode := fun step m pref =>
        if hlt : step.1 < b then
          cb m ⟨step.1, hlt⟩
        else
          let y_b : Fin b → Y := fun i => pref ⟨i.1, by omega⟩
          sufInput m y_b ⟨step.1 - b, by omega⟩ }
  let dec : FeedbackDecoder Y n M := fun y =>
    let y_b : Fin b → Y := fun i => y ⟨i.1, by omega⟩
    let y_s : Fin l → Y := fun j => y ⟨b + j.1, by omega⟩
    let S := ldec y_b
    let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let idx := decodeBits W x₀ l y_s
    if hidx : idx < S.card then (eqv.symm ⟨idx, hidx⟩).1 else ⟨0, hMpos⟩
  let C : FeedbackCode X Y n M := ⟨enc, dec⟩
  refine ⟨C, fun m => ?_⟩
  let splitN : (Fin n → Y) ≃ (Fin b → Y) × (Fin l → Y) :=
    { toFun := fun y => (fun i => y ⟨i.1, by omega⟩, fun j => y ⟨b + j.1, by omega⟩)
      invFun := fun p step => if h : step.1 < b then p.1 ⟨step.1, h⟩ else p.2 ⟨step.1 - b, by omega⟩
      left_inv := fun y => by
        funext step
        dsimp only
        split_ifs with h
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨y_b, y_s⟩ => by
        apply Prod.ext
        · funext i; simp [i.2]
        · funext i
          have hnot : ¬ (b + i.1 < b) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega) }
  have hpath_fac : ∀ (y_b : Fin b → Y) (y_s : Fin l → Y),
      pathProb W C.enc m (splitN.symm (y_b, y_s)) =
        blockProb W (cb m) y_b * ∏ j : Fin l, W.prob (sufInput m y_b j) (y_s j) := by
    intro y_b y_s
    let y := splitN.symm (y_b, y_s)
    unfold pathProb blockProb
    have hsplit : (∏ step : Fin n, W.prob (C.enc.encode step m (prefixOf y step)) (y step)) =
        (∏ i : Fin b, W.prob (C.enc.encode ⟨i.1, by omega⟩ m (prefixOf y ⟨i.1, by omega⟩)) (y ⟨i.1, by omega⟩)) *
        (∏ j : Fin l, W.prob (C.enc.encode ⟨b + j.1, by omega⟩ m (prefixOf y ⟨b + j.1, by omega⟩)) (y ⟨b + j.1, by omega⟩)) := by
      let eFin : Fin b ⊕ Fin l ≃ Fin n :=
        { toFun := fun s => match s with
            | Sum.inl i => ⟨i.1, by omega⟩
            | Sum.inr j => ⟨b + j.1, by omega⟩
          invFun := fun t => if h : t.1 < b then Sum.inl ⟨t.1, h⟩ else Sum.inr ⟨t.1 - b, by omega⟩
          left_inv := fun s => by
            cases s with
            | inl i => simp [i.2]
            | inr j =>
              have hnot : ¬ (b + j.1 < b) := by omega
              simp only [hnot, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
          right_inv := fun t => by
            dsimp only
            split_ifs with h
            · rfl
            · exact Fin.ext (by dsimp; omega) }
      rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
      rfl
    rw [hsplit]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hyi : y ⟨i.1, by omega⟩ = y_b i := by simp [y, splitN, i.2]
      have henc : C.enc.encode ⟨i.1, by omega⟩ m (prefixOf y ⟨i.1, by omega⟩) = cb m i := by
        simp [C, enc, i.2]
      rw [hyi, henc]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hnot : ¬ (b + j.1 < b) := by omega
      have hyj : y ⟨b + j.1, by omega⟩ = y_s j := by
        simp only [y, splitN, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      have henc : C.enc.encode ⟨b + j.1, by omega⟩ m (prefixOf y ⟨b + j.1, by omega⟩) =
          sufInput m y_b j := by
        change (if hlt : b + j.1 < b then cb m ⟨b + j.1, hlt⟩
          else sufInput m (fun i : Fin b => prefixOf y ⟨b + j.1, by omega⟩ ⟨i.1, by dsimp; omega⟩)
            ⟨b + j.1 - b, by omega⟩) = sufInput m y_b j
        simp only [hnot, ↓reduceDIte]
        have hpref : (fun i : Fin b => prefixOf y ⟨b + j.1, by omega⟩ ⟨i.1, by dsimp; omega⟩) = y_b := by
          funext i
          simp [prefixOf, y, splitN, i.2]
        have hsub : (⟨b + j.1 - b, by omega⟩ : Fin l) = j := Fin.ext (by dsimp; omega)
        rw [hpref, hsub]
      rw [hyj, henc]
  unfold condErr listMissProb
  rw [← Equiv.sum_comp splitN.symm, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun y_b _ => ?_
  by_cases hm : m ∈ ldec y_b
  · simp only [hm, ↓reduceIte]
    have hzero : ∀ y_s : Fin l → Y,
        (if C.dec (splitN.symm (y_b, y_s)) = m then 0
         else pathProb W C.enc m (splitN.symm (y_b, y_s))) = 0 := by
      intro y_s
      let S := ldec y_b
      let eqv : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      by_cases hpos : 0 < ∏ j : Fin l, W.prob (sufInput m y_b j) (y_s j)
      · have hcons : ∀ j : Fin l, y_s j ∈ W.supp (encodeBit x₀ x₁ (eqv ⟨m, hm⟩).1 j.1) := by
          intro j
          rw [W.mem_supp_iff]
          have hj_pos : 0 < W.prob (sufInput m y_b j) (y_s j) := by
            by_contra hle
            push Not at hle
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
        have hdec_eq : C.dec (splitN.symm (y_b, y_s)) = m := by
          change dec (splitN.symm (y_b, y_s)) = m
          dsimp only [dec]
          have hyb_eq : (fun i : Fin b => splitN.symm (y_b, y_s) ⟨i.1, by omega⟩) = y_b := by
            funext i; simp [splitN, i.2]
          have hys_eq : (fun j : Fin l => splitN.symm (y_b, y_s) ⟨b + j.1, by omega⟩) = y_s := by
            funext j
            have hnot : ¬ (b + j.1 < b) := by omega
            simp only [splitN, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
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
        rw [hpath_fac y_b y_s, hprod0, mul_zero]
        simp
    rw [Finset.sum_eq_zero fun y_s _ => hzero y_s]
  · simp only [hm, ↓reduceIte]
    calc ∑ y_s : Fin l → Y,
          (if C.dec (splitN.symm (y_b, y_s)) = m then 0
           else pathProb W C.enc m (splitN.symm (y_b, y_s)))
        ≤ ∑ y_s : Fin l → Y, pathProb W C.enc m (splitN.symm (y_b, y_s)) :=
          Finset.sum_le_sum fun y_s _ => by
            split_ifs
            · exact pathProb_nonneg W C.enc m _
            · exact le_rfl
      _ = ∑ y_s : Fin l → Y,
            blockProb W (cb m) y_b * ∏ j : Fin l, W.prob (sufInput m y_b j) (y_s j) := by
          simp_rw [hpath_fac]
      _ = blockProb W (cb m) y_b * ∑ y_s : Fin l → Y, ∏ j : Fin l, W.prob (sufInput m y_b j) (y_s j) :=
          (Finset.mul_sum _ _ _).symm
      _ = blockProb W (cb m) y_b := by
          rw [← Fintype.prod_sum]
          simp [W.row_sum]

/-- **Feedback list-plus-suffix finite-blocklength achievability (`optMaxErr_le_list_suffix`)**:
    if `r(W) ≥ 2`, `1 ≤ k`, `1 ≤ M`, `l = Nat.clog 2 k ≤ n`, `b = n - l`, and `0 < ρ ≤ k`,
    then `optMaxErr W n M ≤ 2 * (2 * M)^ρ * exp(-b * G_W(ρ))`. -/
theorem optMaxErr_le_list_suffix {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W)
    {n M k : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hn : Nat.clog 2 k ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρk : ρ ≤ (k : ℝ)) :
    optMaxErr W n M ≤
      2 * (2 * (M : ℝ)) ^ ρ * Real.exp (-((n - Nat.clog 2 k : ℕ) : ℝ) * gallagerG W ρ) := by
  have hMpos : 0 < M := by omega
  obtain ⟨x₀, x₁, hdisj⟩ := (two_le_disjointSupportCount_iff W).mp hr
  obtain ⟨cb, ldec, hcard, hmax⟩ := exists_det_list_code_max W (n - Nat.clog 2 k) M k hk hM hρ0 hρk
  obtain ⟨C, hC⟩ := exists_feedbackCode_of_listCode W hdisj hM hn cb ldec hcard
  refine (optMaxErr_le W C).trans ?_
  simp only [maxErr, hMpos, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun m _ => (hC m).trans (hmax m)

/-! ### 4. Zero-Error Support Converse (`M > κ(W)^n → optAvgErr > 0`) -/

private lemma sum_Q_on_pos_pathProb_ge {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (Q : Simplex Y) (c : ℝ) (hc0 : 0 ≤ c)
    (hQ : ∀ x : X, c ≤ rowSuppMass W Q x) :
    ∀ (n : ℕ) (pol : (t : Fin n) → (Fin t.1 → Y) → X),
      c ^ n ≤ ∑ y : Fin n → Y,
        if 0 < ∏ t : Fin n, W.prob (pol t (prefixOf y t)) (y t) then ∏ t : Fin n, Q (y t) else 0
  | 0, _ => by
    rw [pow_zero, Finset.sum_eq_single Fin.elim0]
    · simp
    · intro y _ hy; exact absurd (funext fun i => Fin.elim0 i) hy
    · intro h; exact absurd (Finset.mem_univ _) h
  | n + 1, pol => by
    let e : (Fin (n + 1) → Y) ≃ (Fin n → Y) × Y :=
      { toFun := fun y => (fun i => y i.castSucc, y (Fin.last n))
        invFun := fun p => snocSeq p.1 p.2
        left_inv := fun y => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · exact snocSeq_last _ _
          · intro j; exact snocSeq_castSucc _ _ j
        right_inv := fun ⟨y, a⟩ => by
          ext i
          · exact snocSeq_castSucc y a i
          · exact snocSeq_last y a }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hstep : ∀ y : Fin n → Y,
        (if 0 < ∏ s : Fin n, W.prob (pol s.castSucc (prefixOf y s)) (y s)
         then (∏ s : Fin n, Q (y s)) * c else 0) ≤
        ∑ a : Y,
          if 0 < ∏ t : Fin (n + 1), W.prob (pol t (prefixOf (snocSeq y a) t)) (snocSeq y a t)
          then ∏ t : Fin (n + 1), Q (snocSeq y a t) else 0 := by
      intro y
      have hfac_W : ∀ a : Y,
          (∏ t : Fin (n + 1), W.prob (pol t (prefixOf (snocSeq y a) t)) (snocSeq y a t)) =
          (∏ s : Fin n, W.prob (pol s.castSucc (prefixOf y s)) (y s)) *
            W.prob (pol (Fin.last n) y) a := by
        intro a
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun s _ => ?_
          have h1 : snocSeq y a s.castSucc = y s := snocSeq_castSucc y a s
          have h2 : prefixOf (snocSeq y a) s.castSucc = prefixOf y s := by
            funext u; exact snocSeq_castSucc y a ⟨u.1, lt_trans u.2 s.2⟩
          rw [h1, h2]
        · have h3 : prefixOf (snocSeq y a) (Fin.last n) = y := by
            funext u; exact snocSeq_castSucc y a u
          rw [h3, snocSeq_last]
      have hfac_Q : ∀ a : Y,
          (∏ t : Fin (n + 1), Q (snocSeq y a t)) = (∏ s : Fin n, Q (y s)) * Q a := by
        intro a
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun s _ => by rw [snocSeq_castSucc]
        · rw [snocSeq_last]
      split_ifs with hprev
      · have hQ_sum : (∏ s : Fin n, Q (y s)) * rowSuppMass W Q (pol (Fin.last n) y) =
            ∑ a : Y,
              if 0 < ∏ t : Fin (n + 1), W.prob (pol t (prefixOf (snocSeq y a) t)) (snocSeq y a t)
              then ∏ t : Fin (n + 1), Q (snocSeq y a t) else 0 := by
          rw [rowSuppMass_eq_sum_ite, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hfac_W a, hfac_Q a]
          have hiff : 0 < (∏ s : Fin n, W.prob (pol s.castSucc (prefixOf y s)) (y s)) *
              W.prob (pol (Fin.last n) y) a ↔ 0 < W.prob (pol (Fin.last n) y) a := by
            constructor
            · intro h
              by_contra hle
              push Not at hle
              have h0 : W.prob (pol (Fin.last n) y) a = 0 := le_antisymm hle (W.nonneg _ _)
              rw [h0, mul_zero] at h
              exact lt_irrefl 0 h
            · intro h; exact mul_pos hprev h
          by_cases ha : 0 < W.prob (pol (Fin.last n) y) a
          · simp [ha, hiff.mpr ha]
          · have hnot : ¬ (0 < (∏ s : Fin n, W.prob (pol s.castSucc (prefixOf y s)) (y s)) *
                W.prob (pol (Fin.last n) y) a) := mt hiff.mp ha
            simp [ha, hnot]
        rw [← hQ_sum]
        exact mul_le_mul_of_nonneg_left (hQ _) (Finset.prod_nonneg fun s _ => Q.nonneg (y s))
      · exact Finset.sum_nonneg fun a _ => by
          split_ifs
          · exact Finset.prod_nonneg fun t _ => Q.nonneg _
          · exact le_rfl
    have hih := sum_Q_on_pos_pathProb_ge W Q c hc0 hQ n (fun s => pol s.castSucc)
    have hmul := mul_le_mul_of_nonneg_right hih hc0
    rw [← pow_succ, Finset.sum_mul] at hmul
    refine hmul.trans (Finset.sum_le_sum fun y _ => ?_)
    have hite : (if 0 < ∏ s : Fin n, W.prob (pol s.castSucc (prefixOf y s)) (y s)
        then ∏ s : Fin n, Q (y s) else 0) * c =
        if 0 < ∏ s : Fin n, W.prob (pol s.castSucc (prefixOf y s)) (y s)
        then (∏ s : Fin n, Q (y s)) * c else 0 := by
      split_ifs <;> ring
    rw [hite]
    exact hstep y

/-- If `M > κ(W)^n`, no zero-error feedback code exists (`optAvgErr W n M > 0`). -/
theorem optAvgErr_pos_of_gt_kappa_pow {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) {n M : ℕ} (hgt : (kappa W) ^ n < (M : ℝ)) :
    0 < optAvgErr W n M := by
  have hMpos : 0 < M := by
    by_contra h0
    have hMeq : M = 0 := by omega
    subst hMeq
    have hpos : 0 < (kappa W) ^ n := pow_pos (kappa_pos W) n
    simp only [Nat.cast_zero] at hgt
    linarith
  by_contra hle
  push Not at hle
  have hzero : optAvgErr W n M = 0 := le_antisymm hle (optAvgErr_nonneg W n M hMpos)
  obtain ⟨C, hC⟩ := optAvgErr_attained W n M hMpos
  rw [hzero] at hC
  have hcond0 : ∀ m : Fin M, condErr W C m = 0 := by
    have hsum0 : ∑ m : Fin M, condErr W C m = 0 := by
      unfold avgErr at hC
      have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
      exact (div_eq_zero_iff.mp hC).resolve_right hMR
    intro m
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => condErr_nonneg W C i).mp hsum0 m (Finset.mem_univ m)
  have hdec_exact : ∀ (m : Fin M) (y : Fin n → Y), 0 < pathProb W C.enc m y → C.dec y = m := by
    intro m y hp
    by_contra hne
    have hterm : (if C.dec y = m then 0 else pathProb W C.enc m y) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => by
        split_ifs
        · exact le_rfl
        · exact pathProb_nonneg W C.enc m y').mp (hcond0 m) y (Finset.mem_univ y)
    simp only [hne, ↓reduceIte] at hterm
    linarith
  obtain ⟨Q, hQ⟩ := optOutputDists_nonempty W
  have hκpos : 0 < kappa W := kappa_pos W
  have h1 : (M : ℝ) * (1 / kappa W) ^ n ≤ 1 := by
    have hsum_m : (M : ℝ) * (1 / kappa W) ^ n ≤
        ∑ m : Fin M, ∑ y : Fin n → Y,
          if 0 < pathProb W C.enc m y then ∏ t : Fin n, Q (y t) else 0 := by
      calc (M : ℝ) * (1 / kappa W) ^ n
          = ∑ _m : Fin M, (1 / kappa W) ^ n := by simp
        _ ≤ ∑ m : Fin M, ∑ y : Fin n → Y,
              if 0 < pathProb W C.enc m y then ∏ t : Fin n, Q (y t) else 0 :=
            Finset.sum_le_sum fun m _ =>
              sum_Q_on_pos_pathProb_ge W Q (1 / kappa W) (by positivity) hQ n (fun t => C.enc.encode t m)
    refine hsum_m.trans ?_
    rw [Finset.sum_comm]
    calc ∑ y : Fin n → Y, ∑ m : Fin M, (if 0 < pathProb W C.enc m y then ∏ t : Fin n, Q (y t) else 0)
        ≤ ∑ y : Fin n → Y, ∏ t : Fin n, Q (y t) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hsingle : ∀ m : Fin M, m ≠ C.dec y →
              (if 0 < pathProb W C.enc m y then ∏ t : Fin n, Q (y t) else 0) = 0 := by
            intro m hne
            have hnot : ¬ (0 < pathProb W C.enc m y) := fun hp => hne (hdec_exact m y hp).symm
            simp [hnot]
          rw [Finset.sum_eq_single (C.dec y) (fun m _ hne => hsingle m hne)
            (fun h => (h (Finset.mem_univ _)).elim)]
          split_ifs
          · exact le_rfl
          · exact Finset.prod_nonneg fun t _ => Q.nonneg (y t)
      _ = 1 := by
          rw [← Fintype.prod_sum]
          simp [Q.sum_eq_one]
  have hpow : (1 / kappa W) ^ n = 1 / (kappa W) ^ n := by rw [one_div, inv_pow, one_div]
  rw [hpow, mul_one_div, div_le_one (pow_pos hκpos n)] at h1
  linarith

/-! ### 5. Asymptotic Sphere-Packing Achievability (`r(W) ≥ 2`) -/

/-- **Asymptotic `ENNReal` achievability**: if `r(W) ≥ 2`, `∀ n, 1 ≤ M n`, and
    `limsup (ofReal (log (M n) / n)) ≤ ofReal R`, then
    `∀ a < spherePackingExp W R, ∀ᶠ n, a ≤ expMax W n (M n)`. -/
theorem eventually_expMax_ge_of_lt_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR0 : 0 ≤ R)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hlim : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop ≤
      ENNReal.ofReal R)
    {a : ENNReal} (ha : a < spherePackingExp W R) :
    ∀ᶠ n in atTop, a ≤ expMax W n (M n) := by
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
  have ha_real_lt : a.toReal < gallagerG W ρ - ρ * R := by
    have h1 : ENNReal.ofReal a.toReal < ENNReal.ofReal (gallagerG W ρ - ρ * R) := by
      rwa [ENNReal.ofReal_toReal ha_ne_top]
    have hpos_rhs : 0 < gallagerG W ρ - ρ * R := by
      by_contra hle
      push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at ha_lt
      exact (not_lt_zero ha_lt).elim
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mp h1
  let δ : ℝ := (gallagerG W ρ - ρ * R - a.toReal) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let k : ℕ := max 2 (Nat.ceil ρ)
  have hk1 : 1 ≤ k := le_trans (by norm_num) (le_max_left 2 _)
  have hρk : ρ ≤ (k : ℝ) := (Nat.le_ceil ρ).trans (Nat.cast_le.mpr (le_max_right 2 _))
  let l : ℕ := Nat.clog 2 k
  let Cconst : ℝ := Real.log 2 + ρ * Real.log 2 + (l : ℝ) * gallagerG W ρ
  have hrate_lt : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop <
      ENNReal.ofReal (R + δ / (2 * ρ)) := by
    refine lt_of_le_of_lt hlim ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [div_pos hδ_pos (by linarith : 0 < 2 * ρ)])
  have hev_rate : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ)) < ENNReal.ofReal (R + δ / (2 * ρ)) :=
    eventually_lt_of_limsup_lt hrate_lt
  let N₀ : ℕ := max (l + 1) (Nat.ceil (max 0 Cconst / (δ / 2)) + 1)
  filter_upwards [hev_rate, eventually_ge_atTop N₀] with n hn_rate hn_ge
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hln : l ≤ n := by omega
  have hrate_real : Real.log (M n : ℝ) / (n : ℝ) ≤ R + δ / (2 * ρ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hn_rate |>.le
  have hC_div : Cconst / (n : ℝ) ≤ δ / 2 := by
    have h1 : Cconst ≤ max 0 Cconst := le_max_right 0 Cconst
    have h2 : max 0 Cconst / (δ / 2) ≤ (n : ℝ) := by
      have hnat : Nat.ceil (max 0 Cconst / (δ / 2)) ≤ n := by omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
    have h3 : max 0 Cconst ≤ (n : ℝ) * (δ / 2) := (div_le_iff₀ (by linarith : 0 < δ / 2)).mp h2
    rw [div_le_iff₀ hnR]
    linarith
  have hbound := optMaxErr_le_list_suffix W hr hk1 (hM n) hln hρ_pos hρk
  by_cases hp0 : optMaxErr W n (M n) ≤ 0
  · simp [expMax, errorExponent, hp0]
  · have hp_pos : 0 < optMaxErr W n (M n) := lt_of_not_ge hp0
    have hM_Rpos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by have := hM n; omega)
    have hlog_le : Real.log (optMaxErr W n (M n)) ≤
        Real.log 2 + ρ * (Real.log 2 + Real.log (M n : ℝ)) - ((n - l : ℕ) : ℝ) * gallagerG W ρ := by
      have h1 := Real.log_le_log hp_pos hbound
      have h2M_pos : (0 : ℝ) < 2 * (M n : ℝ) := by positivity
      have hrpow_pos : (0 : ℝ) < (2 * (M n : ℝ)) ^ ρ := Real.rpow_pos_of_pos h2M_pos ρ
      rw [Real.log_mul (mul_pos (by norm_num) hrpow_pos).ne' (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) hrpow_pos.ne',
        Real.log_rpow h2M_pos, Real.log_mul (by norm_num) hM_Rpos.ne', Real.log_exp] at h1
      linarith
    have hneg_div : a.toReal ≤ -Real.log (optMaxErr W n (M n)) / (n : ℝ) := by
      rw [le_div_iff₀ hnR]
      have hsub : ((n - l : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) := Nat.cast_sub hln
      rw [hsub] at hlog_le
      have hrate_mul : Real.log (M n : ℝ) ≤ (n : ℝ) * (R + δ / (2 * ρ)) := by
        linarith [(div_le_iff₀ hnR).mp hrate_real]
      have hρ_rate : ρ * Real.log (M n : ℝ) ≤ (n : ℝ) * (ρ * R + δ / 2) := by
        have h1 := mul_le_mul_of_nonneg_left hrate_mul hρ_pos.le
        have h2 : ρ * ((n : ℝ) * (R + δ / (2 * ρ))) = (n : ℝ) * (ρ * R + δ / 2) := by
          field_simp [hρ_pos.ne']
        linarith
      have hC_mul : Cconst ≤ (δ / 2) * (n : ℝ) := (div_le_iff₀ hnR).mp hC_div
      dsimp only [Cconst, δ] at hC_mul hρ_rate ⊢
      nlinarith
    rw [← ENNReal.ofReal_toReal ha_ne_top]
    unfold expMax errorExponent
    simp only [hp0, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal hneg_div

/-- **Asymptotic `ENNReal` `liminf` achievability**:
    `spherePackingExp W R ≤ liminf_n (expMax W n (M n))`. -/
theorem liminf_expMax_ge_spherePacking {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR0 : 0 ≤ R)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hlim : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop ≤
      ENNReal.ofReal R) :
    spherePackingExp W R ≤ Filter.liminf (fun n : ℕ => expMax W n (M n)) atTop := by
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨b, hab, hblt⟩ := exists_between ha
  have hev := eventually_expMax_ge_of_lt_spherePacking W hr hR0 M hM hlim hblt
  exact lt_of_lt_of_le hab (le_liminf_of_le (by isBoundedDefault) hev)

/-- Real-valued `expMaxReal` achievability disjunction: for every `t < spherePackingReal W R`,
    eventually either `optMaxErr W n (M n) = 0` or `t ≤ expMaxReal W n (M n)`. -/
theorem eventually_zero_err_or_expMaxReal_ge {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : R0 W ≤ R)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hlim : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop ≤
      ENNReal.ofReal R)
    {t : ℝ} (ht : t < spherePackingReal W R) :
    ∀ᶠ n in atTop, optMaxErr W n (M n) = 0 ∨ t ≤ expMaxReal W n (M n) := by
  have hR0 : 0 ≤ R := (R0_nonneg W).trans hR
  by_cases ht_nonpos : t ≤ 0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hMpos : 0 < M n := by have := hM n; omega
    rcases eq_or_lt_of_le (optMaxErr_nonneg W n (M n) hMpos) with h0 | hpos
    · exact Or.inl h0.symm
    · right
      have hlog : Real.log (optMaxErr W n (M n)) ≤ 0 :=
        Real.log_nonpos hpos.le (optMaxErr_le_one W n (M n) hMpos)
      have hn0 : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
      unfold expMaxReal
      nlinarith
  · have ht_pos : 0 < t := lt_of_not_ge ht_nonpos
    have ha : ENNReal.ofReal t < spherePackingExp W R := by
      rw [spherePackingExp_eq_ofReal_of_ge_R0 W hR]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht_pos ht)).mpr ht
    filter_upwards [eventually_expMax_ge_of_lt_spherePacking W hr hR0 M hM hlim ha] with n hn
    have hMpos : 0 < M n := by have := hM n; omega
    rcases eq_or_lt_of_le (optMaxErr_nonneg W n (M n) hMpos) with h0 | hpos
    · exact Or.inl h0.symm
    · right
      rw [expMax_eq_ofReal W hpos] at hn
      have hnn : 0 ≤ expMaxReal W n (M n) := by
        unfold expMaxReal
        have hlog : Real.log (optMaxErr W n (M n)) ≤ 0 :=
          Real.log_nonpos hpos.le (optMaxErr_le_one W n (M n) hMpos)
        have hn0 : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
        nlinarith
      exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hn

/-- Real-valued `expMaxReal` achievability whenever `optMaxErr W n (M n) > 0` eventually. -/
theorem eventually_expMaxReal_ge_of_pos {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : R0 W ≤ R)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (hlim : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (M n : ℝ) / (n : ℝ))) atTop ≤
      ENNReal.ofReal R)
    (hpos : ∀ᶠ n in atTop, 0 < optMaxErr W n (M n))
    {t : ℝ} (ht : t < spherePackingReal W R) :
    ∀ᶠ n in atTop, t ≤ expMaxReal W n (M n) := by
  filter_upwards [eventually_zero_err_or_expMaxReal_ge W hr hR M hM hlim ht, hpos] with n hn hp
  rcases hn with h0 | hge
  · linarith
  · exact hge

/-- Specialization of real-valued achievability to `exactMsgCount n R` for `R > R₀(W)`. -/
theorem eventually_expMaxReal_ge_exactMsgCount {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (hr : 2 ≤ disjointSupportCount W) {R : ℝ} (hR : R0 W < R)
    {t : ℝ} (ht : t < spherePackingReal W R) :
    ∀ᶠ n in atTop, t ≤ expMaxReal W n (exactMsgCount n R) := by
  have hR0 : 0 ≤ R := (R0_nonneg W).trans hR.le
  have hM : ∀ n, 1 ≤ exactMsgCount n R := fun n => exactMsgCount_pos n R
  have hlim : Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log (exactMsgCount n R : ℝ) / (n : ℝ)))
      atTop ≤ ENNReal.ofReal R := by
    have htend : Tendsto (fun n : ℕ => Real.log (exactMsgCount n R : ℝ) / (n : ℝ)) atTop (nhds R) := by
      have hhi : Tendsto (fun n : ℕ => R + Real.log 2 / (n : ℝ)) atTop (nhds R) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : Real.exp ((n : ℝ) * R) ≤ (exactMsgCount n R : ℝ) := Nat.le_ceil _
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rw [Real.log_exp] at h2
        rw [le_div_iff₀ hnR]
        linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hexp1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) :=
          Real.one_le_exp (mul_nonneg hnR.le hR0)
        have h1 : (exactMsgCount n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
          dsimp only [exactMsgCount]
          linarith [Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le]
        have hMpos : (0 : ℝ) < (exactMsgCount n R : ℝ) := Nat.cast_pos.mpr (exactMsgCount_pos n R)
        have h2 := Real.log_le_log hMpos h1
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
        rw [div_le_iff₀ hnR, add_mul, div_mul_cancel₀ _ hnR.ne']
        linarith
    have htendE : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.log (exactMsgCount n R : ℝ) / (n : ℝ)))
        atTop (nhds (ENNReal.ofReal R)) := (ENNReal.continuous_ofReal.tendsto R).comp htend
    rw [htendE.limsup_eq]
  have hpos : ∀ᶠ n in atTop, 0 < optMaxErr W n (exactMsgCount n R) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : (kappa W) ^ n < (exactMsgCount n R : ℝ) := by
      have h1 : (kappa W) ^ n = Real.exp ((n : ℝ) * R0 W) := by
        rw [Real.exp_nat_mul, R0, Real.exp_log (kappa_pos W)]
      have h2 : Real.exp ((n : ℝ) * R0 W) < Real.exp ((n : ℝ) * R) :=
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hR hnR)
      exact lt_of_lt_of_le (h1 ▸ h2) (Nat.le_ceil _)
    exact lt_of_lt_of_le (optAvgErr_pos_of_gt_kappa_pow W hgt)
      (optAvgErr_le_optMaxErr W n (exactMsgCount n R) (exactMsgCount_pos n R))
  exact eventually_expMaxReal_ge_of_pos W hr hR.le (fun n => exactMsgCount n R) hM hlim hpos ht

end FeedbackDMC.TrackC
