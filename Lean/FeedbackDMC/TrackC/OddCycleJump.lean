module

public import FeedbackDMC.SupportGeom
public import FeedbackDMC.TrackC.ZeroError
public import RateChecks.EndpointJump
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Track C: Duplicated Odd-Cycle Strict Jump at the Critical Rate (`CR`)

Formalizes the duplicated odd-cycle channel family `oddCycleDMC d hd h5 ε hε0 hε1`
(`2 * d` inputs, `d + 1` outputs, for odd `d ≥ 5` and `0 < ε < 1`), reusing all 15 lemmas
from `RateChecks/EndpointJump.lean`:
1. Exact support parameters: `disjointSupportCount = (d - 1) / 2 ≥ 2`, `kappa = d / 2`,
   `R0 = log (d / 2)`, and `Q none = 0` for all `Q ∈ optOutputDists`.
2. Closed-form Gallager function `G_W(ρ) = ρ * log(κ + a_ρ t_ρ)` and critical sphere-packing
   limit `spherePackingReal W (R0 W) = (-log ε) / (d / 2)` via 2-term convexity +
   `RateChecks.Scale.stationary_value` + `RateChecks.Scale.sphere_cap` (zero calculus).
3. Ordinary-row zero-error feedback code of size `RateChecks.Scale.cycleCount d h` via
   `RateChecks.Scale.odd_split`.
4. Two-class switching code at `M_n = exactMsgCount n (R0 W)` achieving `optMaxErr ≤ ε^(n - 4)`
   for all `n ≥ 5` via `five_cycle_count`, `seven_or_larger`, `spare_step`, `cycle_suffix`.
5. Matching converse `optAvgErr ≥ (min(ε/2, 1-ε) / (2 d)) * ε^(n - 1)` for all `n ≥ 1`.
6. Exact critical jump `expAvReal, expMaxReal → -log ε > (-log ε) / (d / 2) = spherePackingReal W (R0 W)`
   via `endpoint_exponents` and `jump_strict`, instantiated explicitly at `d = 5, ε = 1 / 32`
   (`Real.log 4 < Real.log 32`).
-/

@[expose] public section

namespace FeedbackDMC.TrackC

open Finset BigOperators Filter Topology

/-! ### 1. Cyclic Edge Indexing and Channel Construction -/

/-- Counterclockwise incident edge `(i - 1) mod d` of vertex `i` on the `d`-cycle. -/
def leftEdge (d : ℕ) (hd0 : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.1 + d - 1) % d, Nat.mod_lt _ hd0⟩

/-- Clockwise incident vertex `(e + 1) mod d` of edge `e` on the `d`-cycle. -/
def rightEdge (d : ℕ) (hd0 : 0 < d) (e : Fin d) : Fin d :=
  ⟨(e.1 + 1) % d, Nat.mod_lt _ hd0⟩

lemma leftEdge_rightEdge {d : ℕ} (hd0 : 0 < d) (e : Fin d) :
    leftEdge d hd0 (rightEdge d hd0 e) = e := by
  apply Fin.ext
  dsimp only [leftEdge, rightEdge]
  by_cases h : e.1 + 1 < d
  · rw [Nat.mod_eq_of_lt h]
    have h1 : e.1 + 1 + d - 1 = e.1 + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt e.2]
  · have he : e.1 + 1 = d := by omega
    rw [he, Nat.mod_self]
    have h1 : 0 + d - 1 = e.1 := by omega
    rw [h1, Nat.mod_eq_of_lt e.2]

lemma rightEdge_leftEdge {d : ℕ} (hd0 : 0 < d) (i : Fin d) :
    rightEdge d hd0 (leftEdge d hd0 i) = i := by
  apply Fin.ext
  dsimp only [leftEdge, rightEdge]
  by_cases h : i.1 = 0
  · rw [h]
    have h1 : 0 + d - 1 = d - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
    have h2 : d - 1 + 1 = d := by omega
    rw [h2, Nat.mod_self]
  · have h1 : i.1 + d - 1 = (i.1 - 1) + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < d)]
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt i.2]

lemma leftEdge_ne_self {d : ℕ} (h2 : 2 ≤ d) (i : Fin d) :
    leftEdge d (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [leftEdge] at hv
  by_cases h0 : i.1 = 0
  · rw [h0] at hv
    have h1 : 0 + d - 1 = d - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : d - 1 < d)] at hv
    omega
  · have h1 : i.1 + d - 1 = (i.1 - 1) + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < d)] at hv
    omega

lemma rightEdge_ne_self {d : ℕ} (h2 : 2 ≤ d) (e : Fin d) :
    rightEdge d (by omega) e ≠ e := by
  intro h
  have := congrArg (leftEdge d (by omega)) h
  rw [leftEdge_rightEdge] at this
  exact leftEdge_ne_self h2 e this.symm

lemma edge_cover_iff {d : ℕ} (hd0 : 0 < d) (i e : Fin d) :
    (e = i ∨ e = leftEdge d hd0 i) ↔ (i = e ∨ i = rightEdge d hd0 e) := by
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (rightEdge_leftEdge hd0 i).symm
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (leftEdge_rightEdge hd0 e).symm

/-- Cyclic rotation equivalence `e ↦ rightEdge e` on `Fin d`. -/
def rightEdgeEquiv (d : ℕ) (hd0 : 0 < d) : Fin d ≃ Fin d where
  toFun := rightEdge d hd0
  invFun := leftEdge d hd0
  left_inv := leftEdge_rightEdge hd0
  right_inv := rightEdge_leftEdge hd0

private lemma sum_two_edges {d : ℕ} (h2 : 2 ≤ d) (i : Fin d) (c : ℝ) :
    ∑ e : Fin d, (if e = i ∨ e = leftEdge d (by omega) i then c else 0) = 2 * c := by
  have hne : i ≠ leftEdge d (by omega) i := (leftEdge_ne_self h2 i).symm
  have hfilt : Finset.univ.filter (fun e : Fin d => e = i ∨ e = leftEdge d (by omega) i) =
      {i, leftEdge d (by omega) i} := by
    ext e
    simp [Finset.mem_insert, Finset.mem_singleton]
  rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
  ring

/-- **Duplicated odd-cycle channel `W_{d, ε}`** for odd `d ≥ 5` and `0 < ε < 1`:
    - `2 * d` inputs `Bool × Fin d` (`false` = ordinary row, `true` = duplicated extra row)
    - `d + 1` outputs `Option (Fin d)` (`some e` = ring edge `e`, `none` = extra symbol `z`). -/
noncomputable def oddCycleDMC (d : ℕ) (_hd : Odd d) (h5 : 5 ≤ d)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    DMC (Bool × Fin d) (Option (Fin d)) where
  prob x y :=
    match x.1, y with
    | false, none => 0
    | false, some e => if e = x.2 ∨ e = leftEdge d (by omega) x.2 then 1 / 2 else 0
    | true, none => 1 - ε
    | true, some e => if e = x.2 ∨ e = leftEdge d (by omega) x.2 then ε / 2 else 0
  nonneg x y := by
    cases x with | mk b i =>
    cases b <;> cases y <;> dsimp only
    · exact le_rfl
    · split_ifs <;> norm_num
    · linarith
    · split_ifs <;> linarith
  row_sum x := by
    cases x with | mk b i =>
    rw [Fintype.sum_option]
    cases b <;> dsimp only
    · rw [zero_add, sum_two_edges (by omega : 2 ≤ d) i (1 / 2)]
      ring
    · rw [sum_two_edges (by omega : 2 ≤ d) i (ε / 2)]
      ring

/-! ### 2. Support Parameters (`r = (d - 1)/2`, `κ = d / 2`, `R₀ = log(d / 2)`, `Q none = 0`) -/

lemma oddCycleDMC_mem_supp_some {d : ℕ} (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : Bool × Fin d) (e : Fin d) :
    some e ∈ (oddCycleDMC d hd h5 ε hε0 hε1).supp x ↔
      e = x.2 ∨ e = leftEdge d (by omega) x.2 := by
  rw [DMC.mem_supp_iff]
  cases x with | mk b i =>
  cases b <;> dsimp only [oddCycleDMC]
  · split_ifs with h <;> simp [h]
  · split_ifs with h
    · simp [h, div_pos hε0 (by norm_num : (0 : ℝ) < 2)]
    · simp [h]

lemma oddCycleDMC_mem_supp_none {d : ℕ} (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : Bool × Fin d) :
    none ∈ (oddCycleDMC d hd h5 ε hε0 hε1).supp x ↔ x.1 = true := by
  rw [DMC.mem_supp_iff]
  cases x with | mk b i =>
  cases b <;> dsimp only [oddCycleDMC]
  · simp
  · simp [sub_pos.mpr hε1]

theorem oddCycleDMC_disjointSupportCount {d : ℕ} (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    disjointSupportCount (oddCycleDMC d hd h5 ε hε0 hε1) = (d - 1) / 2 := by
  classical
  let W := oddCycleDMC d hd h5 ε hε0 hε1
  let j : ℕ := (d - 1) / 2
  have hd_eq : d = 2 * j + 1 := by
    obtain ⟨m, rfl⟩ := hd
    omega
  apply le_antisymm
  · obtain ⟨T, hTcard, hTdisj⟩ := exists_disjointSupport_family W
    rw [← hTcard]
    let edgeSupp : (Bool × Fin d) → Finset (Fin d) :=
      fun x => {x.2, leftEdge d (by omega) x.2}
    have hcard_each : ∀ x : Bool × Fin d, (edgeSupp x).card = 2 := fun x =>
      Finset.card_pair (leftEdge_ne_self (by omega) x.2).symm
    have hdisj_edge : ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → Disjoint (edgeSupp x) (edgeSupp x') := by
      intro x hx x' hx' hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 : some e ∈ W.supp x := by
        rw [oddCycleDMC_mem_supp_some]
        simpa [edgeSupp] using he1
      have h2 : some e ∈ W.supp x' := by
        rw [oddCycleDMC_mem_supp_some]
        simpa [edgeSupp] using he2
      exact Finset.disjoint_left.mp (hTdisj x hx x' hx' hne) h1 h2
    have hbi : (T.biUnion edgeSupp).card = 2 * T.card := by
      rw [Finset.card_biUnion (fun x hx x' hx' hne => hdisj_edge x hx x' hx' hne)]
      simp [hcard_each, mul_comm]
    have hle_d : (T.biUnion edgeSupp).card ≤ d := by
      simpa using Finset.card_le_univ (T.biUnion edgeSupp)
    omega
  · let f : Fin j → Bool × Fin d := fun k => (false, ⟨2 * k.1, by omega⟩)
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ h
      have hv := congrArg (fun p : Bool × Fin d => p.2.1) h
      dsimp only [f] at hv
      exact Fin.ext (by omega)
    let S : Finset (Bool × Fin d) := Finset.univ.image f
    have hScard : S.card = j := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hSdisj : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (W.supp x) (W.supp x') := by
      intro x hx x' hx' hne
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hx'
      have hk_ne : k₁.1 ≠ k₂.1 := fun h => hne (by congr 1; exact Fin.ext h)
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      cases y with
      | none =>
        have hfalse := (oddCycleDMC_mem_supp_none hd h5 hε0 hε1 (f k₁)).mp hy1
        simp [f] at hfalse
      | some e =>
        have h1 := (oddCycleDMC_mem_supp_some hd h5 hε0 hε1 (f k₁) e).mp hy1
        have h2 := (oddCycleDMC_mem_supp_some hd h5 hε0 hε1 (f k₂) e).mp hy2
        have hval : ∀ k : Fin j,
            (e = (f k).2 ∨ e = leftEdge d (by omega) (f k).2) →
            e.1 = 2 * k.1 ∨ (k.1 = 0 ∧ e.1 = 2 * j) ∨ (0 < k.1 ∧ e.1 = 2 * k.1 - 1) := by
          intro k hk
          rcases hk with rfl | rfl
          · exact Or.inl rfl
          · right
            dsimp only [leftEdge, f]
            by_cases hk0 : k.1 = 0
            · left
              refine ⟨hk0, ?_⟩
              rw [hk0]
              have h1' : 2 * 0 + d - 1 = 2 * j := by omega
              rw [h1', Nat.mod_eq_of_lt (by omega : 2 * j < d)]
            · right
              refine ⟨by omega, ?_⟩
              have h1' : 2 * k.1 + d - 1 = (2 * k.1 - 1) + d := by omega
              rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 * k.1 - 1 < d)]
        have hv1 := hval k₁ h1
        have hv2 := hval k₂ h2
        omega
    change j ≤ disjointSupportCount W
    rw [← hScard]
    exact card_le_disjointSupportCount W S hSdisj

lemma oddCycleDMC_two_le_disjoint {d : ℕ} (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 ≤ disjointSupportCount (oddCycleDMC d hd h5 ε hε0 hε1) := by
  rw [oddCycleDMC_disjointSupportCount]
  omega

theorem oddCycleDMC_invKappaQ {d : ℕ} [Nonempty (Fin d)] (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    invKappaQ (oddCycleDMC d hd h5 ε hε0 hε1) = 2 / (d : ℚ) := by
  classical
  let W := oddCycleDMC d hd h5 ε hε0 hε1
  have hd_posQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  let p : Bool × Fin d → ℚ := fun x => if x.1 then 0 else 1 / (d : ℚ)
  let q : Option (Fin d) → ℚ := fun y => match y with | none => 0 | some _ => 1 / (d : ℚ)
  have hp0 : ∀ x, 0 ≤ p x := fun x => by dsimp only [p]; split_ifs <;> positivity
  have hp1 : ∑ x : Bool × Fin d, p x = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [p, hd_posQ.ne']
  have hq0 : ∀ y, 0 ≤ q y := fun y => by cases y <;> dsimp only [q] <;> positivity
  have hq1 : ∑ y : Option (Fin d), q y = 1 := by
    rw [Fintype.sum_option]
    simp [q, hd_posQ.ne']
  have hpM : ∀ y : Option (Fin d), ∑ x : Bool × Fin d, p x * suppMatQ W x y ≤ 2 / (d : ℚ) := by
    intro y
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : ∑ i : Fin d, p (true, i) * suppMatQ W (true, i) y = 0 := by
      simp [p]
    rw [htrue, zero_add]
    cases y with
    | none =>
      have hfalse : ∑ i : Fin d, p (false, i) * suppMatQ W (false, i) none = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : ¬ (0 < W.prob (false, i) none) := by simp [W, oddCycleDMC]
        simp [suppMatQ, hnot]
      rw [hfalse]
      positivity
    | some e =>
      have hterm : ∀ i : Fin d,
          p (false, i) * suppMatQ W (false, i) (some e) =
          if i = e ∨ i = rightEdge d (by omega) e then 1 / (d : ℚ) else 0 := by
        intro i
        have hiff : 0 < W.prob (false, i) (some e) ↔ i = e ∨ i = rightEdge d (by omega) e := by
          rw [← W.mem_supp_iff, oddCycleDMC_mem_supp_some, edge_cover_iff]
        unfold suppMatQ
        dsimp only [p]
        by_cases hi : i = e ∨ i = rightEdge d (by omega) e
        · simp [hi, hiff.mpr hi]
        · have hnot : ¬ (0 < W.prob (false, i) (some e)) := mt hiff.mp hi
          simp [hi, hnot]
      simp_rw [hterm]
      have hne : e ≠ rightEdge d (by omega) e := (rightEdge_ne_self (by omega) e).symm
      have hfilt : Finset.univ.filter (fun i : Fin d => i = e ∨ i = rightEdge d (by omega) e) =
          {e, rightEdge d (by omega) e} := by
        ext i; simp [Finset.mem_insert, Finset.mem_singleton]
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
      ring_nf; exact le_rfl
  have hqM : ∀ x : Bool × Fin d, 2 / (d : ℚ) ≤ ∑ y : Option (Fin d), suppMatQ W x y * q y := by
    intro x
    rw [Fintype.sum_option]
    have hnone : suppMatQ W x none * q none = 0 := by simp [q]
    rw [hnone, zero_add]
    have hterm : ∀ e : Fin d,
        suppMatQ W x (some e) * q (some e) =
        if e = x.2 ∨ e = leftEdge d (by omega) x.2 then 1 / (d : ℚ) else 0 := by
      intro e
      have hiff : 0 < W.prob x (some e) ↔ e = x.2 ∨ e = leftEdge d (by omega) x.2 := by
        rw [← W.mem_supp_iff, oddCycleDMC_mem_supp_some]
      unfold suppMatQ
      dsimp only [q]
      by_cases he : e = x.2 ∨ e = leftEdge d (by omega) x.2
      · simp [he, hiff.mpr he]
      · have hnot : ¬ (0 < W.prob x (some e)) := mt hiff.mp he
        simp [he, hnot]
    simp_rw [hterm]
    have hne : x.2 ≠ leftEdge d (by omega) x.2 := (leftEdge_ne_self (by omega) x.2).symm
    have hfilt : Finset.univ.filter (fun e : Fin d => e = x.2 ∨ e = leftEdge d (by omega) x.2) =
        {x.2, leftEdge d (by omega) x.2} := by
      ext e; simp [Finset.mem_insert, Finset.mem_singleton]
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
    ring_nf; exact le_rfl
  exact invKappaQ_eq_of_saddle W (2 / (d : ℚ)) p q hp0 hp1 hq0 hq1 hpM hqM

theorem oddCycleDMC_kappa {d : ℕ} [Nonempty (Fin d)] (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    kappa (oddCycleDMC d hd h5 ε hε0 hε1) = (d : ℝ) / 2 := by
  unfold kappa kappaQ
  rw [oddCycleDMC_invKappaQ hd h5 hε0 hε1, inv_div]
  push_cast
  rfl

theorem oddCycleDMC_R0 {d : ℕ} [Nonempty (Fin d)] (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    R0 (oddCycleDMC d hd h5 ε hε0 hε1) = Real.log ((d : ℝ) / 2) := by
  unfold R0
  rw [oddCycleDMC_kappa hd h5 hε0 hε1]

theorem oddCycleDMC_optOutput_none_eq_zero {d : ℕ} [Nonempty (Fin d)] (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Q : Simplex (Option (Fin d))}
    (hQ : Q ∈ optOutputDists (oddCycleDMC d hd h5 ε hε0 hε1)) :
    Q none = 0 := by
  classical
  let W := oddCycleDMC d hd h5 ε hε0 hε1
  have hκ : kappa W = (d : ℝ) / 2 := oddCycleDMC_kappa hd h5 hε0 hε1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrow : ∀ i : Fin d, 2 / (d : ℝ) ≤ Q (some i) + Q (some (leftEdge d (by omega) i)) := by
    intro i
    have h1 := hQ (false, i)
    rw [hκ, one_div_div] at h1
    have hsupp : W.supp (false, i) = {some i, some (leftEdge d (by omega) i)} := by
      ext y
      cases y with
      | none =>
        have hnot : none ∉ W.supp (false, i) := by
          rw [oddCycleDMC_mem_supp_none]; simp
        simp [hnot]
      | some e =>
        rw [oddCycleDMC_mem_supp_some]
        simp [Finset.mem_insert, Finset.mem_singleton]
    have hne : (some i : Option (Fin d)) ≠ some (leftEdge d (by omega) i) := fun h =>
      (leftEdge_ne_self (by omega) i).symm (Option.some.inj h)
    unfold rowSuppMass at h1
    rw [hsupp, Finset.sum_pair hne] at h1
    exact h1
  have hsum_le : (2 : ℝ) ≤ 2 * ∑ e : Fin d, Q (some e) := by
    have hsum1 : ∑ i : Fin d, (2 / (d : ℝ)) ≤
        ∑ i : Fin d, (Q (some i) + Q (some (leftEdge d (by omega) i))) :=
      Finset.sum_le_sum fun i _ => hrow i
    have hlhs : ∑ _i : Fin d, (2 / (d : ℝ)) = 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hd_pos.ne']
    have hrhs : ∑ i : Fin d, (Q (some i) + Q (some (leftEdge d (by omega) i))) =
        2 * ∑ e : Fin d, Q (some e) := by
      rw [Finset.sum_add_distrib]
      have hrot : ∑ i : Fin d, Q (some (leftEdge d (by omega) i)) = ∑ e : Fin d, Q (some e) :=
        Equiv.sum_comp (rightEdgeEquiv d (by omega)).symm (fun e => Q (some e))
      rw [hrot]; ring
    linarith
  have htot : Q none + ∑ e : Fin d, Q (some e) = 1 := by
    have h := Q.sum_eq_one
    rwa [Fintype.sum_option] at h
  linarith [Q.nonneg none]

/-! ### 3. Closed-Form Gallager Function and `E_sp(W, R₀) = (-log ε) / (d / 2)` (Zero Calculus) -/

private lemma oddCycleDMC_obj_ge {d : ℕ} (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ρ : ℝ} (hρ : 0 < ρ)
    (π : Simplex (Bool × Fin d)) :
    let κ : ℝ := (d : ℝ) / 2
    let a : ℝ := 1 - ε ^ (1 / (1 + ρ))
    let b : ℝ := 1 - ε
    let t : ℝ := (a / b) ^ (1 / ρ)
    (κ + a * t) ^ (-ρ) ≤ gallagerObj (oddCycleDMC d hd h5 ε hε0 hε1) ρ π := by
  dsimp only
  let W := oddCycleDMC d hd h5 ε hε0 hε1
  let κ : ℝ := (d : ℝ) / 2
  let p : ℝ := 1 + ρ
  let α : ℝ := 1 / p
  let a : ℝ := 1 - ε ^ α
  let b : ℝ := 1 - ε
  let t : ℝ := (a / b) ^ (1 / ρ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hp_ge1 : 1 ≤ p := by dsimp only [p]; linarith
  have hα_pos : 0 < α := div_pos one_pos hp_pos
  have hα_lt1 : α < 1 := (div_lt_one hp_pos).mpr (by dsimp only [p]; linarith)
  have hεα_lt1 : ε ^ α < 1 := Real.rpow_lt_one hε0.le hε1 hα_pos
  have hε_lt_εα : ε < ε ^ α := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 hα_lt1
  have ha_pos : 0 < a := sub_pos.mpr hεα_lt1
  have hb_pos : 0 < b := sub_pos.mpr hε1
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos ha_pos hb_pos) _
  have hκat_pos : 0 < κ + a * t := by positivity
  let u : ℝ := ∑ i : Fin d, π (true, i)
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun i _ => π.nonneg (true, i)
  have hsum_false : ∑ i : Fin d, π (false, i) = 1 - u := by
    have h1 := π.sum_eq_one
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at h1
    linarith
  have hu1 : u ≤ 1 := by
    have hf0 : 0 ≤ ∑ i : Fin d, π (false, i) := Finset.sum_nonneg fun i _ => π.nonneg (false, i)
    linarith
  let m : Fin d → ℝ := fun e => ∑ x : Bool × Fin d, π x * (W.prob x (some e)) ^ α
  have hm_nn : ∀ e : Fin d, 0 ≤ m e := fun e =>
    Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (Real.rpow_nonneg (W.nonneg x (some e)) α)
  have hnone_term : (∑ x : Bool × Fin d, π x * (W.prob x none) ^ α) ^ p = b * u ^ p := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse0 : ∑ i : Fin d, π (false, i) * (W.prob (false, i) none) ^ α = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      change π (false, i) * (0 : ℝ) ^ α = 0
      rw [Real.zero_rpow hα_pos.ne', mul_zero]
    rw [hfalse0, add_zero]
    have htrue : ∑ i : Fin d, π (true, i) * (W.prob (true, i) none) ^ α = u * b ^ α := by
      change ∑ i : Fin d, π (true, i) * b ^ α = u * b ^ α
      rw [← Finset.sum_mul]
    rw [htrue, Real.mul_rpow hu0 (Real.rpow_nonneg hb_pos.le α),
      ← Real.rpow_mul hb_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one, mul_comm]
  have hm_sum : ∑ e : Fin d, m e = 2 * (1 / 2 : ℝ) ^ α * (1 - a * u) := by
    dsimp only [m]
    rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse_e : ∀ i : Fin d,
        ∑ e : Fin d, π (false, i) * (W.prob (false, i) (some e)) ^ α =
        π (false, i) * (2 * (1 / 2 : ℝ) ^ α) := by
      intro i
      rw [← Finset.mul_sum]
      congr 1
      have hpt : ∀ e : Fin d, (W.prob (false, i) (some e)) ^ α =
          if e = i ∨ e = leftEdge d (by omega) i then (1 / 2 : ℝ) ^ α else 0 := by
        intro e
        change (if e = i ∨ e = leftEdge d (by omega) i then (1 / 2 : ℝ) else 0) ^ α = _
        split_ifs
        · rfl
        · exact Real.zero_rpow hα_pos.ne'
      simp_rw [hpt]
      exact sum_two_edges (by omega : 2 ≤ d) i _
    have htrue_e : ∀ i : Fin d,
        ∑ e : Fin d, π (true, i) * (W.prob (true, i) (some e)) ^ α =
        π (true, i) * (2 * (ε / 2 : ℝ) ^ α) := by
      intro i
      rw [← Finset.mul_sum]
      congr 1
      have hpt : ∀ e : Fin d, (W.prob (true, i) (some e)) ^ α =
          if e = i ∨ e = leftEdge d (by omega) i then (ε / 2 : ℝ) ^ α else 0 := by
        intro e
        change (if e = i ∨ e = leftEdge d (by omega) i then (ε / 2 : ℝ) else 0) ^ α = _
        split_ifs
        · rfl
        · exact Real.zero_rpow hα_pos.ne'
      simp_rw [hpt]
      exact sum_two_edges (by omega : 2 ≤ d) i _
    simp_rw [hfalse_e, htrue_e, ← Finset.sum_mul, hsum_false]
    have hε2 : (ε / 2 : ℝ) ^ α = ε ^ α * (1 / 2 : ℝ) ^ α := by
      rw [div_eq_mul_one_div, Real.mul_rpow hε0.le (by norm_num)]
    rw [hε2]
    dsimp only [a]
    ring
  have hedges_ge : κ ^ (-ρ) * (1 - a * u) ^ p ≤ ∑ e : Fin d, (m e) ^ p := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ => z ^ p) := convexOn_rpow hp_ge1
    have hj := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin d => (1 : ℝ) / (d : ℝ)) (p := m)
      (fun _ _ => by positivity)
      (by simp [hd_pos.ne'])
      (fun e _ => Set.mem_Ici.mpr (hm_nn e))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hmul_d : (d : ℝ) * (((1 : ℝ) / (d : ℝ)) * ∑ e : Fin d, m e) ^ p ≤ ∑ e : Fin d, (m e) ^ p := by
      have h1 := mul_le_mul_of_nonneg_left hj hd_pos.le
      have h2 : (d : ℝ) * ((1 / (d : ℝ)) * ∑ e : Fin d, (m e) ^ p) = ∑ e : Fin d, (m e) ^ p := by
        field_simp [hd_pos.ne']
      linarith
    have h1au_nn : 0 ≤ 1 - a * u := by
      have ha1 : a ≤ 1 := by dsimp only [a]; linarith [Real.rpow_nonneg hε0.le α]
      nlinarith
    have hsimp : (d : ℝ) * (((1 : ℝ) / (d : ℝ)) * (2 * (1 / 2 : ℝ) ^ α * (1 - a * u))) ^ p =
        κ ^ (-ρ) * (1 - a * u) ^ p := by
      have hrew : ((1 : ℝ) / (d : ℝ)) * (2 * (1 / 2 : ℝ) ^ α * (1 - a * u)) =
          ((1 / κ) * (1 / 2 : ℝ) ^ α) * (1 - a * u) := by
        dsimp only [κ]; field_simp [hd_pos.ne']
      rw [hrew,
        Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) α)) h1au_nn,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (by norm_num) α),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div_mul_cancel hp_pos.ne',
        Real.rpow_one]
      have hκp : (1 / κ) ^ p = κ ^ (-ρ) / κ := by
        rw [one_div, Real.inv_rpow hκ_pos.le, ← Real.rpow_neg hκ_pos.le]
        dsimp only [p]
        have h1 : -(1 + ρ) = -ρ - 1 := by ring
        rw [h1, Real.rpow_sub hκ_pos, Real.rpow_one]
      rw [hκp]
      dsimp only [κ]
      field_simp [hd_pos.ne']
    rw [hm_sum, hsimp] at hmul_d
    exact hmul_d
  have hobj_ge : κ ^ (-ρ) * ((1 - a * u) ^ p + b * κ ^ ρ * u ^ p) ≤ gallagerObj W ρ π := by
    unfold gallagerObj
    rw [Fintype.sum_option, hnone_term]
    have hκinv : κ ^ (-ρ) * (b * κ ^ ρ * u ^ p) = b * u ^ p := by
      have h1 : κ ^ (-ρ) * κ ^ ρ = 1 := by
        rw [← Real.rpow_add hκ_pos, neg_add_cancel, Real.rpow_zero]
      calc κ ^ (-ρ) * (b * κ ^ ρ * u ^ p) = b * (κ ^ (-ρ) * κ ^ ρ) * u ^ p := by ring
        _ = b * u ^ p := by rw [h1, mul_one]
    linarith [hedges_ge]
  -- 2-term convexity lower bound (zero calculus!)
  let w₁ : ℝ := κ / (κ + a * t)
  let w₂ : ℝ := (a * t) / (κ + a * t)
  have hw₁_pos : 0 < w₁ := div_pos hκ_pos hκat_pos
  have hw₂_pos : 0 < w₂ := div_pos (mul_pos ha_pos ht_pos) hκat_pos
  have hw12 : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]; rw [← add_div, div_self hκat_pos.ne']
  have h1au_nn : 0 ≤ 1 - a * u := by
    have ha1 : a ≤ 1 := by dsimp only [a]; linarith [Real.rpow_nonneg hε0.le α]
    nlinarith
  have hconv2 := (convexOn_rpow hp_ge1).2
    (Set.mem_Ici.mpr (div_nonneg h1au_nn hw₁_pos.le))
    (Set.mem_Ici.mpr (div_nonneg (mul_nonneg ha_pos.le hu0) hw₂_pos.le))
    hw₁_pos.le hw₂_pos.le hw12
  have hcomb : w₁ * ((1 - a * u) / w₁) + w₂ * ((a * u) / w₂) = 1 := by
    rw [mul_div_cancel₀ _ hw₁_pos.ne', mul_div_cancel₀ _ hw₂_pos.ne']; ring
  simp only [smul_eq_mul, hcomb, Real.one_rpow] at hconv2
  have hterm1 : w₁ * ((1 - a * u) / w₁) ^ p = (κ + a * t) ^ ρ * κ ^ (-ρ) * (1 - a * u) ^ p := by
    rw [Real.div_rpow h1au_nn hw₁_pos.le]
    have hwp : w₁ ^ p = w₁ * w₁ ^ ρ := by
      dsimp only [p]; rw [Real.rpow_add hw₁_pos, Real.rpow_one]
    rw [hwp]
    have hdiv : w₁ * ((1 - a * u) ^ p / (w₁ * w₁ ^ ρ)) = (1 - a * u) ^ p / w₁ ^ ρ := by
      field_simp [hw₁_pos.ne', (Real.rpow_pos_of_pos hw₁_pos ρ).ne']
    rw [hdiv]
    dsimp only [w₁]
    rw [Real.div_rpow hκ_pos.le hκat_pos.le, Real.rpow_neg hκ_pos.le]
    field_simp [(Real.rpow_pos_of_pos hκ_pos ρ).ne', (Real.rpow_pos_of_pos hκat_pos ρ).ne']
  have hterm2 : w₂ * ((a * u) / w₂) ^ p = (κ + a * t) ^ ρ * κ ^ (-ρ) * (b * κ ^ ρ * u ^ p) := by
    rw [Real.div_rpow (mul_nonneg ha_pos.le hu0) hw₂_pos.le]
    have hwp : w₂ ^ p = w₂ * w₂ ^ ρ := by
      dsimp only [p]; rw [Real.rpow_add hw₂_pos, Real.rpow_one]
    rw [hwp]
    have hdiv : w₂ * ((a * u) ^ p / (w₂ * w₂ ^ ρ)) = (a * u) ^ p / w₂ ^ ρ := by
      field_simp [hw₂_pos.ne', (Real.rpow_pos_of_pos hw₂_pos ρ).ne']
    rw [hdiv]
    have htrho : t ^ ρ = a / b := by
      dsimp only [t]
      rw [← Real.rpow_mul (div_nonneg ha_pos.le hb_pos.le), one_div_mul_cancel hρ.ne', Real.rpow_one]
    have hap : (a * u) ^ p = a * a ^ ρ * u ^ p := by
      rw [Real.mul_rpow ha_pos.le hu0]
      dsimp only [p]; rw [Real.rpow_add ha_pos, Real.rpow_one]
    have hw2rho : w₂ ^ ρ = a ^ ρ * t ^ ρ / (κ + a * t) ^ ρ := by
      dsimp only [w₂]
      rw [Real.div_rpow (mul_nonneg ha_pos.le ht_pos.le) hκat_pos.le,
        Real.mul_rpow ha_pos.le ht_pos.le]
    have hκinv : κ ^ (-ρ) * κ ^ ρ = 1 := by
      rw [← Real.rpow_add hκ_pos, neg_add_cancel, Real.rpow_zero]
    rw [hap, hw2rho, htrho]
    have haρ_ne : a ^ ρ ≠ 0 := (Real.rpow_pos_of_pos ha_pos ρ).ne'
    have hκatρ_ne : (κ + a * t) ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hκat_pos ρ).ne'
    have hlhs : a * a ^ ρ * u ^ p / (a ^ ρ * (a / b) / (κ + a * t) ^ ρ) =
        (κ + a * t) ^ ρ * (b * u ^ p) := by
      field_simp [ha_pos.ne', hb_pos.ne', haρ_ne, hκatρ_ne]
    rw [hlhs]
    calc (κ + a * t) ^ ρ * (b * u ^ p)
        = (κ + a * t) ^ ρ * (κ ^ (-ρ) * κ ^ ρ) * (b * u ^ p) := by rw [hκinv, mul_one]
      _ = (κ + a * t) ^ ρ * κ ^ (-ρ) * (b * κ ^ ρ * u ^ p) := by ring
  rw [hterm1, hterm2, ← mul_add] at hconv2
  have hmain : (κ + a * t) ^ (-ρ) ≤ κ ^ (-ρ) * ((1 - a * u) ^ p + b * κ ^ ρ * u ^ p) := by
    have hpos_fac : 0 < (κ + a * t) ^ ρ := Real.rpow_pos_of_pos hκat_pos ρ
    rw [Real.rpow_neg hκat_pos.le, inv_le_iff_one_le_mul₀ hpos_fac]
    linarith
  exact hmain.trans hobj_ge

/-- Closed-form `gallagerZ` for `oddCycleDMC` at every `ρ > 0` (via `RateChecks.Scale.stationary_value`). -/
theorem oddCycleDMC_gallagerZ {d : ℕ} (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    let κ : ℝ := (d : ℝ) / 2
    let a : ℝ := 1 - ε ^ (1 / (1 + ρ))
    let b : ℝ := 1 - ε
    let t : ℝ := (a / b) ^ (1 / ρ)
    gallagerZ (oddCycleDMC d hd h5 ε hε0 hε1) ρ = (κ + a * t) ^ (-ρ) := by
  dsimp only
  let W := oddCycleDMC d hd h5 ε hε0 hε1
  have : Nonempty (Bool × Fin d) := ⟨(false, ⟨0, by omega⟩)⟩
  let κ : ℝ := (d : ℝ) / 2
  let p : ℝ := 1 + ρ
  let α : ℝ := 1 / p
  let a : ℝ := 1 - ε ^ α
  let b : ℝ := 1 - ε
  let t : ℝ := (a / b) ^ (1 / ρ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hα_pos : 0 < α := div_pos one_pos hp_pos
  have hα_lt1 : α < 1 := (div_lt_one hp_pos).mpr (by dsimp only [p]; linarith)
  have hεα_lt1 : ε ^ α < 1 := Real.rpow_lt_one hε0.le hε1 hα_pos
  have hε_lt_εα : ε < ε ^ α := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 hα_lt1
  have ha_pos : 0 < a := sub_pos.mpr hεα_lt1
  have hb_pos : 0 < b := sub_pos.mpr hε1
  have hab_lt1 : a / b < 1 := (div_lt_one hb_pos).mpr (by dsimp only [a, b]; linarith)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos ha_pos hb_pos) _
  have ht_lt1 : t < 1 := Real.rpow_lt_one (div_nonneg ha_pos.le hb_pos.le) hab_lt1 (by positivity)
  have hκat_pos : 0 < κ + a * t := by positivity
  apply le_antisymm
  · let uStar : ℝ := t / (κ + a * t)
    have huStar_pos : 0 < uStar := div_pos ht_pos hκat_pos
    have huStar_le1 : uStar ≤ 1 := by
      dsimp only [uStar]
      rw [div_le_one hκat_pos]
      have hκ_ge2 : 2 ≤ κ := by
        dsimp only [κ]
        have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
        linarith
      nlinarith
    let πStar : Simplex (Bool × Fin d) :=
      { val := fun x => if x.1 then uStar / (d : ℝ) else (1 - uStar) / (d : ℝ)
        nonneg := fun x => by
          split_ifs
          · exact div_nonneg huStar_pos.le hd_pos.le
          · exact div_nonneg (by linarith) hd_pos.le
        sum_eq_one := by
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          simp
          field_simp [hd_pos.ne']
          ring }
    refine (gallagerZ_le W ρ πStar).trans (le_of_eq ?_)
    unfold gallagerObj
    rw [Fintype.sum_option]
    have hnone : (∑ x : Bool × Fin d, πStar x * (W.prob x none) ^ α) ^ p = b * uStar ^ p := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hf0 : ∑ i : Fin d, πStar (false, i) * (W.prob (false, i) none) ^ α = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        change πStar (false, i) * (0 : ℝ) ^ α = 0
        rw [Real.zero_rpow hα_pos.ne', mul_zero]
      rw [hf0, add_zero]
      have ht_sum : ∑ i : Fin d, πStar (true, i) * (W.prob (true, i) none) ^ α = uStar * b ^ α := by
        change ∑ _i : Fin d, (uStar / (d : ℝ)) * b ^ α = uStar * b ^ α
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hd_pos.ne']
      rw [ht_sum, Real.mul_rpow huStar_pos.le (Real.rpow_nonneg hb_pos.le α),
        ← Real.rpow_mul hb_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one, mul_comm]
    have hedge : ∀ e : Fin d,
        (∑ x : Bool × Fin d, πStar x * (W.prob x (some e)) ^ α) ^ p =
        κ ^ (-ρ) * (1 - a * uStar) ^ p / (d : ℝ) := by
      intro e
      have hinner : ∑ x : Bool × Fin d, πStar x * (W.prob x (some e)) ^ α =
          (1 / κ) * (1 / 2 : ℝ) ^ α * (1 - a * uStar) := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have hne : e ≠ rightEdge d (by omega) e := (rightEdge_ne_self (by omega) e).symm
        have hfilt : Finset.univ.filter (fun i : Fin d => i = e ∨ i = rightEdge d (by omega) e) =
            {e, rightEdge d (by omega) e} := by
          ext i; simp [Finset.mem_insert, Finset.mem_singleton]
        have hf_sum : ∑ i : Fin d, πStar (false, i) * (W.prob (false, i) (some e)) ^ α =
            2 * ((1 - uStar) / (d : ℝ)) * (1 / 2 : ℝ) ^ α := by
          have hpt : ∀ i : Fin d, πStar (false, i) * (W.prob (false, i) (some e)) ^ α =
              if i = e ∨ i = rightEdge d (by omega) e then
                ((1 - uStar) / (d : ℝ)) * (1 / 2 : ℝ) ^ α else 0 := by
            intro i
            have hiff := edge_cover_iff (by omega : 0 < d) i e
            change ((1 - uStar) / (d : ℝ)) *
              (if e = i ∨ e = leftEdge d (by omega) i then (1 / 2 : ℝ) else 0) ^ α = _
            by_cases hi : i = e ∨ i = rightEdge d (by omega) e
            · have he : e = i ∨ e = leftEdge d (by omega) i := hiff.mpr hi
              simp [hi, he]
            · have he : ¬ (e = i ∨ e = leftEdge d (by omega) i) := mt hiff.mp hi
              simp [hi, he, Real.zero_rpow hα_pos.ne']
          simp_rw [hpt]
          rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]; ring
        have ht_sum : ∑ i : Fin d, πStar (true, i) * (W.prob (true, i) (some e)) ^ α =
            2 * (uStar / (d : ℝ)) * (ε / 2 : ℝ) ^ α := by
          have hpt : ∀ i : Fin d, πStar (true, i) * (W.prob (true, i) (some e)) ^ α =
              if i = e ∨ i = rightEdge d (by omega) e then
                (uStar / (d : ℝ)) * (ε / 2 : ℝ) ^ α else 0 := by
            intro i
            have hiff := edge_cover_iff (by omega : 0 < d) i e
            change (uStar / (d : ℝ)) *
              (if e = i ∨ e = leftEdge d (by omega) i then (ε / 2 : ℝ) else 0) ^ α = _
            by_cases hi : i = e ∨ i = rightEdge d (by omega) e
            · have he : e = i ∨ e = leftEdge d (by omega) i := hiff.mpr hi
              simp [hi, he]
            · have he : ¬ (e = i ∨ e = leftEdge d (by omega) i) := mt hiff.mp hi
              simp [hi, he, Real.zero_rpow hα_pos.ne']
          simp_rw [hpt]
          rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]; ring
        rw [hf_sum, ht_sum]
        have hε2 : (ε / 2 : ℝ) ^ α = ε ^ α * (1 / 2 : ℝ) ^ α := by
          rw [div_eq_mul_one_div, Real.mul_rpow hε0.le (by norm_num)]
        rw [hε2]
        dsimp only [κ, a]
        field_simp [hd_pos.ne']
        ring
      rw [hinner]
      have h1au : 1 - a * uStar = κ / (κ + a * t) := by
        dsimp only [uStar]; field_simp [hκat_pos.ne']; ring
      have h1au_pos : 0 < 1 - a * uStar := by rw [h1au]; positivity
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) α)) h1au_pos.le,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (by norm_num) α),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div_mul_cancel hp_pos.ne',
        Real.rpow_one]
      have hκp : (1 / κ) ^ p = κ ^ (-ρ) / κ := by
        rw [one_div, Real.inv_rpow hκ_pos.le, ← Real.rpow_neg hκ_pos.le]
        dsimp only [p]
        have h1 : -(1 + ρ) = -ρ - 1 := by ring
        rw [h1, Real.rpow_sub hκ_pos, Real.rpow_one]
      rw [hκp]
      dsimp only [κ]
      field_simp [hd_pos.ne']
    change (∑ x : Bool × Fin d, πStar x * (W.prob x none) ^ α) ^ p +
      ∑ e : Fin d, (∑ x : Bool × Fin d, πStar x * (W.prob x (some e)) ^ α) ^ p = _
    rw [hnone]
    simp_rw [hedge]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hd_pos.ne']
    have h1au : 1 - a * uStar = κ / (κ + a * t) := by
      dsimp only [uStar]; field_simp [hκat_pos.ne']; ring
    have h1au_pos : 0 < 1 - a * uStar := by rw [h1au]; positivity
    have hκu : κ * uStar = t * (1 - a * uStar) := by
      rw [h1au]; dsimp only [uStar]; field_simp [hκat_pos.ne']
    have hstat_eq : a * (1 - a * uStar) ^ ρ = b * (κ * uStar) ^ ρ := by
      rw [hκu, Real.mul_rpow ht_pos.le h1au_pos.le]
      have htrho : t ^ ρ = a / b := by
        dsimp only [t]
        rw [← Real.rpow_mul (div_nonneg ha_pos.le hb_pos.le), one_div_mul_cancel hρ.ne', Real.rpow_one]
      rw [htrho]
      field_simp [hb_pos.ne']
    have hstat := RateChecks.Scale.stationary_value (u := uStar) hstat_eq
    have hκinv : κ ^ (-ρ) * κ ^ ρ = 1 := by
      rw [← Real.rpow_add hκ_pos, neg_add_cancel, Real.rpow_zero]
    have hsplit1 : (1 - a * uStar) ^ p = (1 - a * uStar) * (1 - a * uStar) ^ ρ := by
      dsimp only [p]; rw [Real.rpow_add h1au_pos, Real.rpow_one]
    have hsplit2 : b * uStar ^ p = κ ^ (-ρ) * (b * uStar * (κ * uStar) ^ ρ) := by
      have hu_p : uStar ^ p = uStar * uStar ^ ρ := by
        dsimp only [p]; rw [Real.rpow_add huStar_pos, Real.rpow_one]
      rw [hu_p, Real.mul_rpow hκ_pos.le huStar_pos.le]
      calc b * (uStar * uStar ^ ρ)
          = (κ ^ (-ρ) * κ ^ ρ) * (b * (uStar * uStar ^ ρ)) := by rw [hκinv, one_mul]
        _ = κ ^ (-ρ) * (b * uStar * (κ ^ ρ * uStar ^ ρ)) := by ring
    calc b * uStar ^ p + κ ^ (-ρ) * (1 - a * uStar) ^ p
        = κ ^ (-ρ) * ((1 - a * uStar) * (1 - a * uStar) ^ ρ + b * uStar * (κ * uStar) ^ ρ) := by
          rw [hsplit1, hsplit2]; ring
      _ = κ ^ (-ρ) * (1 - a * uStar) ^ ρ := by rw [hstat]
      _ = κ ^ (-ρ) * (κ / (κ + a * t)) ^ ρ := by rw [h1au]
      _ = (κ + a * t) ^ (-ρ) := by
          rw [Real.div_rpow hκ_pos.le hκat_pos.le, Real.rpow_neg hκat_pos.le]
          calc κ ^ (-ρ) * (κ ^ ρ / (κ + a * t) ^ ρ)
              = (κ ^ (-ρ) * κ ^ ρ) / (κ + a * t) ^ ρ := by ring
            _ = ((κ + a * t) ^ ρ)⁻¹ := by rw [hκinv, one_div]
  · exact le_gallagerZ W ρ fun π => oddCycleDMC_obj_ge hd h5 hε0 hε1 hρ π

/-- Closed-form `gallagerG` for `oddCycleDMC` at every `ρ > 0`. -/
theorem oddCycleDMC_gallagerG {d : ℕ} (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    let κ : ℝ := (d : ℝ) / 2
    let a : ℝ := 1 - ε ^ (1 / (1 + ρ))
    let b : ℝ := 1 - ε
    let t : ℝ := (a / b) ^ (1 / ρ)
    gallagerG (oddCycleDMC d hd h5 ε hε0 hε1) ρ = ρ * Real.log (κ + a * t) := by
  dsimp only
  unfold gallagerG
  rw [oddCycleDMC_gallagerZ hd h5 hε0 hε1 hρ]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < 1 / (1 + ρ) := div_pos one_pos (by linarith)
  have ha_pos : 0 < 1 - ε ^ (1 / (1 + ρ)) := sub_pos.mpr (Real.rpow_lt_one hε0.le hε1 hα_pos)
  have hb_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have ht_pos : 0 < ((1 - ε ^ (1 / (1 + ρ))) / (1 - ε)) ^ (1 / ρ) :=
    Real.rpow_pos_of_pos (div_pos ha_pos hb_pos) _
  have hpos : 0 < (d : ℝ) / 2 + (1 - ε ^ (1 / (1 + ρ))) *
      ((1 - ε ^ (1 / (1 + ρ))) / (1 - ε)) ^ (1 / ρ) := by positivity
  rw [Real.log_rpow hpos]
  ring

private lemma log_div_tendsto_zero :
    Tendsto (fun ρ : ℝ => Real.log ρ / ρ) atTop (nhds 0) := by
  have hhi : Tendsto (fun ρ : ℝ => 2 / Real.sqrt ρ) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
    exact div_nonneg (Real.log_nonneg hρ) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
    have hρ_pos : 0 < ρ := by linarith
    have hsq_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
    have hlog_le : Real.log ρ ≤ 2 * Real.sqrt ρ := by
      have h1 : Real.log (Real.sqrt ρ) ≤ Real.sqrt ρ - 1 := Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log ρ = 2 * Real.log (Real.sqrt ρ) := by rw [Real.log_sqrt hρ_pos.le]; ring
      linarith
    calc Real.log ρ / ρ ≤ (2 * Real.sqrt ρ) / ρ := div_le_div_of_nonneg_right hlog_le hρ_pos.le
      _ = 2 / Real.sqrt ρ := by
        rw [div_eq_div_iff hρ_pos.ne' hsq_pos.ne']
        nlinarith [Real.mul_self_sqrt hρ_pos.le]

/-- Exact critical sphere-packing exponent `E_sp(W, R₀) = (-log ε) / (d / 2)` for `oddCycleDMC`. -/
theorem oddCycleDMC_spherePackingExp_R0 {d : ℕ} [Nonempty (Fin d)] (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    spherePackingExp (oddCycleDMC d hd h5 ε hε0 hε1) (R0 (oddCycleDMC d hd h5 ε hε0 hε1)) =
      ENNReal.ofReal ((-Real.log ε) / ((d : ℝ) / 2)) := by
  let W := oddCycleDMC d hd h5 ε hε0 hε1
  let κ : ℝ := (d : ℝ) / 2
  let D : ℝ := -Real.log ε
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
    linarith
  have hD_pos : 0 < D := neg_pos.mpr (Real.log_neg hε0 hε1)
  have hR0 : R0 W = Real.log κ := oddCycleDMC_R0 hd h5 hε0 hε1
  have hdiff_eq : ∀ ρ : ℝ, 0 < ρ →
      gallagerG W ρ - ρ * R0 W =
      ρ * Real.log (1 + (1 - ε ^ (1 / (1 + ρ))) *
        ((1 - ε ^ (1 / (1 + ρ))) / (1 - ε)) ^ (1 / ρ) / κ) := by
    intro ρ hρ
    rw [oddCycleDMC_gallagerG hd h5 hε0 hε1 hρ, hR0]
    have hα_pos : 0 < 1 / (1 + ρ) := div_pos one_pos (by linarith)
    have ha_pos : 0 < 1 - ε ^ (1 / (1 + ρ)) := sub_pos.mpr (Real.rpow_lt_one hε0.le hε1 hα_pos)
    have hb_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have ht_pos : 0 < ((1 - ε ^ (1 / (1 + ρ))) / (1 - ε)) ^ (1 / ρ) :=
      Real.rpow_pos_of_pos (div_pos ha_pos hb_pos) _
    have hpos : 0 < κ + (1 - ε ^ (1 / (1 + ρ))) *
        ((1 - ε ^ (1 / (1 + ρ))) / (1 - ε)) ^ (1 / ρ) := by positivity
    rw [← mul_sub, ← Real.log_div hpos.ne' hκ_pos.ne', add_div, div_self hκ_pos.ne']
  apply le_antisymm
  · refine iSup₂_le fun ρ hρ => ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · simp only [gallagerG_zero, zero_mul, sub_zero]
      exact div_nonneg hD_pos.le hκ_pos.le
    · rw [hdiff_eq ρ hρ_pos]
      have hα_pos : 0 < 1 / (1 + ρ) := div_pos one_pos (by linarith)
      have hα_lt1 : 1 / (1 + ρ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have ha_pos : 0 < 1 - ε ^ (1 / (1 + ρ)) := sub_pos.mpr (Real.rpow_lt_one hε0.le hε1 hα_pos)
      have hb_pos : 0 < 1 - ε := sub_pos.mpr hε1
      have hε_lt : ε < ε ^ (1 / (1 + ρ)) := by
        simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 hα_lt1
      have hab_lt1 : (1 - ε ^ (1 / (1 + ρ))) / (1 - ε) < 1 := (div_lt_one hb_pos).mpr (by linarith)
      have ht_nn : 0 ≤ ((1 - ε ^ (1 / (1 + ρ))) / (1 - ε)) ^ (1 / ρ) :=
        Real.rpow_nonneg (div_nonneg ha_pos.le hb_pos.le) _
      have ht_le1 : ((1 - ε ^ (1 / (1 + ρ))) / (1 - ε)) ^ (1 / ρ) ≤ 1 :=
        Real.rpow_le_one (div_nonneg ha_pos.le hb_pos.le) hab_lt1.le (by positivity)
      have hρa_le : ρ * (1 - ε ^ (1 / (1 + ρ))) ≤ D := by
        have h1 : ε ^ (1 / (1 + ρ)) = Real.exp (-(D / (1 + ρ))) := by
          rw [Real.rpow_def_of_pos hε0]
          congr 1; dsimp only [D]; ring
        have hexp := Real.add_one_le_exp (-(D / (1 + ρ)))
        have ha_le : 1 - ε ^ (1 / (1 + ρ)) ≤ D / (1 + ρ) := by linarith
        have h2 : ρ * (1 - ε ^ (1 / (1 + ρ))) ≤ ρ * (D / (1 + ρ)) :=
          mul_le_mul_of_nonneg_left ha_le hρ_pos.le
        have h3 : ρ * (D / (1 + ρ)) ≤ D := by
          rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1 + ρ)]
          nlinarith
        linarith
      exact RateChecks.Scale.sphere_cap hρ_pos.le hκ_pos ht_nn ht_le1 ha_pos.le hρa_le
  · -- Lower bound via limit as ρ → ∞ (zero calculus, elementary exp/log squeeze)
    let aFun : ℝ → ℝ := fun ρ => 1 - ε ^ (1 / (1 + ρ))
    let tFun : ℝ → ℝ := fun ρ => (aFun ρ / (1 - ε)) ^ (1 / ρ)
    let uFun : ℝ → ℝ := fun ρ => aFun ρ * tFun ρ / κ
    have hρa_tendsto : Tendsto (fun ρ : ℝ => ρ * aFun ρ) atTop (nhds D) := by
      have hhi : Tendsto (fun ρ : ℝ => ρ / (1 + ρ) * D) atTop (nhds D) := by
        have hfrac : Tendsto (fun ρ : ℝ => ρ / (1 + ρ)) atTop (nhds 1) := by
          have h1 : Tendsto (fun ρ : ℝ => (1 : ℝ) / (1 / ρ + 1)) atTop (nhds 1) := by
            have h0 : Tendsto (fun ρ : ℝ => (1 : ℝ) / ρ + 1) atTop (nhds (0 + 1)) :=
              (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
            have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div h0 (by norm_num)
            simp only [zero_add, div_one] at hdiv
            exact hdiv
          refine h1.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
          field_simp [hρ.ne', (by linarith : (1 : ℝ) + ρ ≠ 0)]
        simpa using hfrac.mul_const D
      have hlo : Tendsto (fun ρ : ℝ => (ρ / (1 + ρ) * D) / (1 + D / (1 + ρ))) atTop (nhds D) := by
        have hden : Tendsto (fun ρ : ℝ => 1 + D / (1 + ρ)) atTop (nhds 1) := by
          have h1p : Tendsto (fun ρ : ℝ => 1 + ρ) atTop atTop :=
            tendsto_atTop_add_const_left atTop 1 tendsto_id
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1p)
        have hdiv := hhi.div hden one_ne_zero
        rw [div_one] at hdiv
        exact hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
        have h1ρ : 0 < 1 + ρ := by linarith
        set x : ℝ := D / (1 + ρ)
        have hx : 0 < x := div_pos hD_pos h1ρ
        have ha_eq : aFun ρ = 1 - Real.exp (-x) := by
          dsimp only [aFun, x, D]
          rw [Real.rpow_def_of_pos hε0]
          congr 2; ring
        have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        have hinv : Real.exp (-x) ≤ 1 / (1 + x) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by linarith) hexp
        have hlb : x / (1 + x) ≤ aFun ρ := by
          rw [ha_eq]
          have h1 : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp [(by linarith : 1 + x ≠ 0)]; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlb hρ.le
        have heq : ρ * (x / (1 + x)) = (ρ / (1 + ρ) * D) / (1 + D / (1 + ρ)) := by
          dsimp only [x]; field_simp [h1ρ.ne', (by linarith : 1 + D / (1 + ρ) ≠ 0)]
        linarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
        have h1ρ : 0 < 1 + ρ := by linarith
        set x : ℝ := D / (1 + ρ)
        have ha_eq : aFun ρ = 1 - Real.exp (-x) := by
          dsimp only [aFun, x, D]
          rw [Real.rpow_def_of_pos hε0]
          congr 2; ring
        have hub : aFun ρ ≤ x := by
          rw [ha_eq]; linarith [Real.add_one_le_exp (-x)]
        have hmul := mul_le_mul_of_nonneg_left hub hρ.le
        have heq : ρ * x = ρ / (1 + ρ) * D := by dsimp only [x]; ring
        linarith
    have ht_tendsto : Tendsto tFun atTop (nhds 1) := by
      have hlog_t : Tendsto (fun ρ : ℝ => Real.log (tFun ρ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun ρ : ℝ => Real.log (ρ * aFun ρ) / ρ) atTop (nhds 0) := by
          have hlog : Tendsto (fun ρ : ℝ => Real.log (ρ * aFun ρ)) atTop (nhds (Real.log D)) :=
            (Real.continuousAt_log hD_pos.ne').tendsto.comp hρa_tendsto
          exact hlog.div_atTop tendsto_id
        have h2 : Tendsto (fun ρ : ℝ => Real.log (1 - ε) / ρ) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hcomb : Tendsto (fun ρ : ℝ =>
            Real.log (ρ * aFun ρ) / ρ - Real.log ρ / ρ - Real.log (1 - ε) / ρ) atTop (nhds 0) := by
          simpa using (h1.sub log_div_tendsto_zero).sub h2
        refine hcomb.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
        have hα_pos : 0 < 1 / (1 + ρ) := div_pos one_pos (by linarith)
        have ha_pos : 0 < aFun ρ := sub_pos.mpr (Real.rpow_lt_one hε0.le hε1 hα_pos)
        have hb_pos : 0 < 1 - ε := sub_pos.mpr hε1
        dsimp only [tFun]
        rw [Real.log_rpow (div_pos ha_pos hb_pos), Real.log_div ha_pos.ne' hb_pos.ne',
          Real.log_mul hρ.ne' ha_pos.ne']
        field_simp [hρ.ne']
        ring
      have hexp := (Real.continuous_exp.tendsto 0).comp hlog_t
      rw [Real.exp_zero] at hexp
      refine hexp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      have hα_pos : 0 < 1 / (1 + ρ) := div_pos one_pos (by linarith)
      have ha_pos : 0 < aFun ρ := sub_pos.mpr (Real.rpow_lt_one hε0.le hε1 hα_pos)
      have hb_pos : 0 < 1 - ε := sub_pos.mpr hε1
      exact Real.exp_log (Real.rpow_pos_of_pos (div_pos ha_pos hb_pos) _)
    have hρu_tendsto : Tendsto (fun ρ : ℝ => ρ * uFun ρ) atTop (nhds (D / κ)) := by
      have h1 : Tendsto (fun ρ : ℝ => (ρ * aFun ρ) * tFun ρ / κ) atTop (nhds (D * 1 / κ)) :=
        (hρa_tendsto.mul ht_tendsto).div_const κ
      rw [mul_one] at h1
      refine h1.congr fun ρ => ?_
      dsimp only [uFun]; ring
    have hu_tendsto : Tendsto uFun atTop (nhds 0) := by
      have h1 := hρu_tendsto.div_atTop tendsto_id
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      change ρ * uFun ρ / ρ = uFun ρ
      field_simp [hρ.ne']
    have hlim_real : Tendsto (fun ρ : ℝ => gallagerG W ρ - ρ * R0 W) atTop (nhds (D / κ)) := by
      have hlo : Tendsto (fun ρ : ℝ => (ρ * uFun ρ) / (1 + uFun ρ)) atTop (nhds (D / κ)) := by
        have hden : Tendsto (fun ρ : ℝ => 1 + uFun ρ) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.add hu_tendsto
        have hdiv := hρu_tendsto.div hden one_ne_zero
        rw [div_one] at hdiv
        exact hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hρu_tendsto ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
        rw [hdiff_eq ρ hρ]
        have hα_pos : 0 < 1 / (1 + ρ) := div_pos one_pos (by linarith)
        have ha_pos : 0 < aFun ρ := sub_pos.mpr (Real.rpow_lt_one hε0.le hε1 hα_pos)
        have hb_pos : 0 < 1 - ε := sub_pos.mpr hε1
        have ht_pos : 0 < tFun ρ := Real.rpow_pos_of_pos (div_pos ha_pos hb_pos) _
        have hu_pos : 0 < uFun ρ := div_pos (mul_pos ha_pos ht_pos) hκ_pos
        have h1 : uFun ρ / (1 + uFun ρ) ≤ Real.log (1 + uFun ρ) := by
          have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + uFun ρ)
          have hrew : 1 - (1 + uFun ρ)⁻¹ = uFun ρ / (1 + uFun ρ) := by
            field_simp [(by linarith : 1 + uFun ρ ≠ 0)]; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 hρ.le
        rw [← mul_div_assoc] at hmul
        exact hmul
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
        rw [hdiff_eq ρ hρ]
        have hα_pos : 0 < 1 / (1 + ρ) := div_pos one_pos (by linarith)
        have ha_pos : 0 < aFun ρ := sub_pos.mpr (Real.rpow_lt_one hε0.le hε1 hα_pos)
        have hb_pos : 0 < 1 - ε := sub_pos.mpr hε1
        have ht_pos : 0 < tFun ρ := Real.rpow_pos_of_pos (div_pos ha_pos hb_pos) _
        have hu_pos : 0 < uFun ρ := div_pos (mul_pos ha_pos ht_pos) hκ_pos
        have h1 : Real.log (1 + uFun ρ) ≤ uFun ρ := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + uFun ρ)]
        exact mul_le_mul_of_nonneg_left h1 hρ.le
    have hlimE : Tendsto (fun ρ : ℝ => ENNReal.ofReal (gallagerG W ρ - ρ * R0 W))
        atTop (nhds (ENNReal.ofReal (D / κ))) :=
      (ENNReal.continuous_ofReal.tendsto (D / κ)).comp hlim_real
    refine le_of_tendsto hlimE ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    exact le_spherePackingExp W (R0 W) hρ

theorem oddCycleDMC_spherePackingReal_R0 {d : ℕ} [Nonempty (Fin d)] (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    spherePackingReal (oddCycleDMC d hd h5 ε hε0 hε1) (R0 (oddCycleDMC d hd h5 ε hε0 hε1)) =
      (-Real.log ε) / ((d : ℝ) / 2) := by
  unfold spherePackingReal
  rw [oddCycleDMC_spherePackingExp_R0 hd h5 hε0 hε1]
  have hD : 0 ≤ -Real.log ε := (neg_pos.mpr (Real.log_neg hε0 hε1)).le
  have hκ : 0 < (d : ℝ) / 2 := by
    have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
    linarith
  exact ENNReal.toReal_ofReal (div_nonneg hD hκ.le)

/-! ### 4. Ordinary-Row Zero-Error Code of Size `RateChecks.Scale.cycleCount d h` -/

lemma cycleCount_pos {d : ℕ} (h5 : 5 ≤ d) : ∀ h : ℕ, 0 < RateChecks.Scale.cycleCount d h
  | 0 => by simp [RateChecks.Scale.cycleCount]
  | h + 1 => by
    have ih := cycleCount_pos h5 h
    rw [RateChecks.Scale.cycleCount]
    have hge2 : 2 ≤ d * RateChecks.Scale.cycleCount d h := by nlinarith
    omega

lemma cycleCount_le_kappa_pow (d : ℕ) :
    ∀ h : ℕ, (RateChecks.Scale.cycleCount d h : ℝ) ≤ ((d : ℝ) / 2) ^ h
  | 0 => by simp [RateChecks.Scale.cycleCount]
  | h + 1 => by
    have ih := cycleCount_le_kappa_pow d h
    have hdiv : (RateChecks.Scale.cycleCount d (h + 1) : ℝ) ≤
        ((d : ℝ) / 2) * (RateChecks.Scale.cycleCount d h : ℝ) := by
      rw [RateChecks.Scale.cycleCount]
      have hnat : 2 * (d * RateChecks.Scale.cycleCount d h / 2) ≤ d * RateChecks.Scale.cycleCount d h :=
        Nat.mul_div_le _ 2
      have hR : (2 : ℝ) * ((d * RateChecks.Scale.cycleCount d h / 2 : ℕ) : ℝ) ≤
          (d : ℝ) * (RateChecks.Scale.cycleCount d h : ℝ) := by exact_mod_cast hnat
      linarith
    rw [pow_succ']
    exact hdiv.trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- Ordinary-row support relation on `Fin d` / `Option (Fin d)`. -/
def ordinarySupp (d : ℕ) (hd0 : 0 < d) (i : Fin d) (y : Option (Fin d)) : Prop :=
  y = some i ∨ y = some (leftEdge d hd0 i)

def oddSplitCount (d s : ℕ) (i : Fin d) : ℕ :=
  s / 2 + if s % 2 = 1 ∧ i.1 % 2 = 0 ∧ i.1 < d - 1 then 1 else 0

lemma sum_oddSplitCount {d : ℕ} (hd : Odd d) (h5 : 5 ≤ d) (s : ℕ) :
    ∑ i : Fin d, oddSplitCount d s i = d * s / 2 := by
  let j : ℕ := (d - 1) / 2
  have hd_eq : d = 2 * j + 1 := by
    obtain ⟨m, rfl⟩ := hd; omega
  unfold oddSplitCount
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcnt : (∑ i : Fin d, if s % 2 = 1 ∧ i.1 % 2 = 0 ∧ i.1 < d - 1 then 1 else 0) = j * (s % 2) := by
    by_cases hs : s % 2 = 1
    · have hfilt : (∑ i : Fin d, if s % 2 = 1 ∧ i.1 % 2 = 0 ∧ i.1 < d - 1 then 1 else 0) =
          (Finset.univ.filter (fun i : Fin d => i.1 % 2 = 0 ∧ i.1 < d - 1)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by simp [hs]
      rw [hfilt, hs, mul_one]
      have hbij : (Finset.univ.filter (fun i : Fin d => i.1 % 2 = 0 ∧ i.1 < d - 1)).card = j := by
        rw [← Fintype.card_fin j]
        refine Finset.card_bij (fun i hi => ⟨i.1 / 2, ?_⟩) ?_ ?_ ?_
        · have := (Finset.mem_filter.mp hi).2; omega
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨2 * k.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      exact hbij
    · have hs0 : s % 2 = 0 := by omega
      simp [hs0]
  rw [hcnt, hd_eq, RateChecks.Scale.odd_split j s]

lemma pair_oddSplitCount_le {d : ℕ} (h5 : 5 ≤ d) (s : ℕ) (e : Fin d) :
    oddSplitCount d s e + oddSplitCount d s (rightEdge d (by omega) e) ≤ s := by
  have hval : (rightEdge d (by omega) e).1 = (e.1 + 1) % d := rfl
  dsimp only [oddSplitCount]
  rw [hval]
  by_cases he : e.1 < d - 1
  · have hmod : (e.1 + 1) % d = e.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    split_ifs <;> omega
  · have hlast : e.1 = d - 1 := by omega
    rw [hlast]
    split_ifs <;> omega

/-- Equiv splitting `Fin (cycleCount d (h + 1))` into per-vertex blocks of size `oddSplitCount`. -/
noncomputable def ordinaryEqv (d : ℕ) (hd : Odd d) (h5 : 5 ≤ d) (h : ℕ) :
    Fin (RateChecks.Scale.cycleCount d (h + 1)) ≃
      Σ i : Fin d, Fin (oddSplitCount d (RateChecks.Scale.cycleCount d h) i) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_fin, sum_oddSplitCount hd h5, RateChecks.Scale.cycleCount])

/-- Surviving messages of `ordinaryEqv` on ring edge `e`. -/
noncomputable def ordinarySurv (d : ℕ) (hd : Odd d) (h5 : 5 ≤ d) (h : ℕ) (e : Fin d) :
    Finset (Fin (RateChecks.Scale.cycleCount d (h + 1))) := by
  classical
  exact Finset.univ.filter (fun m =>
    (ordinaryEqv d hd h5 h m).1 = e ∨
    (ordinaryEqv d hd h5 h m).1 = rightEdge d (by omega) e)

lemma ordinarySurv_card_le (d : ℕ) (hd : Odd d) (h5 : 5 ≤ d) (h : ℕ) (e : Fin d) :
    (ordinarySurv d hd h5 h e).card ≤ RateChecks.Scale.cycleCount d h := by
  classical
  let s : ℕ := RateChecks.Scale.cycleCount d h
  let eqv := ordinaryEqv d hd h5 h
  let S₁ := Finset.univ.filter (fun m : Fin (RateChecks.Scale.cycleCount d (h + 1)) => (eqv m).1 = e)
  let S₂ := Finset.univ.filter (fun m : Fin (RateChecks.Scale.cycleCount d (h + 1)) =>
    (eqv m).1 = rightEdge d (by omega) e)
  have hcard_fib : ∀ v : Fin d,
      (Finset.univ.filter (fun m : Fin (RateChecks.Scale.cycleCount d (h + 1)) => (eqv m).1 = v)).card =
      oddSplitCount d s v := by
    intro v
    rw [← Fintype.card_fin (oddSplitCount d s v)]
    refine Finset.card_bij (fun m hm => ⟨(eqv m).2.1, ?_⟩) ?_ ?_ ?_
    · have hv : (eqv m).1 = v := (Finset.mem_filter.mp hm).2
      exact hv ▸ (eqv m).2.2
    · intro _ _; exact Finset.mem_univ _
    · intro m₁ hm₁ m₂ hm₂ heq
      have hv₁ : (eqv m₁).1 = v := (Finset.mem_filter.mp hm₁).2
      have hv₂ : (eqv m₂).1 = v := (Finset.mem_filter.mp hm₂).2
      have hval : (eqv m₁).2.1 = (eqv m₂).2.1 := congrArg Fin.val heq
      apply eqv.injective
      cases h1 : eqv m₁ with | mk a₁ i₁ =>
      cases h2 : eqv m₂ with | mk a₂ i₂ =>
      rw [h1] at hv₁ hval; rw [h2] at hv₂ hval
      subst hv₁; subst hv₂; congr 1; exact Fin.ext hval
    · intro k _
      refine ⟨eqv.symm ⟨v, k⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp⟩
      · apply Fin.ext
        change (eqv (eqv.symm ⟨v, k⟩)).2.1 = k.1
        rw [eqv.apply_symm_apply]
  have hunion : ordinarySurv d hd h5 h e = S₁ ∪ S₂ := by
    ext m; simp [ordinarySurv, eqv, S₁, S₂]
  calc (ordinarySurv d hd h5 h e).card = (S₁ ∪ S₂).card := by rw [hunion]
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ = oddSplitCount d s e + oddSplitCount d s (rightEdge d (by omega) e) := by
        rw [hcard_fib e, hcard_fib (rightEdge d (by omega) e)]
    _ ≤ s := pair_oddSplitCount_le h5 s e

/-- Embedding of `ordinarySurv` into `Fin (cycleCount d h)`. -/
noncomputable def ordinaryEmb (d : ℕ) (hd : Odd d) (h5 : 5 ≤ d) (h : ℕ) (e : Fin d) :
    ordinarySurv d hd h5 h e ↪ Fin (RateChecks.Scale.cycleCount d h) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (ordinarySurv d hd h5 h e))).toEmbedding.trans
    (Fin.castLEEmb (ordinarySurv_card_le d hd h5 h e))

/-- Recursive ordinary-row zero-error feedback code of blocklength `h` for `cycleCount d h` messages. -/
noncomputable def ordinaryZeroErrorCode (d : ℕ) (hd : Odd d) (h5 : 5 ≤ d) :
    (h : ℕ) → FeedbackCode (Bool × Fin d) (Option (Fin d)) h (RateChecks.Scale.cycleCount d h)
  | 0 =>
    { enc := ⟨fun t => Fin.elim0 t⟩
      dec := fun _ => ⟨0, cycleCount_pos h5 0⟩ }
  | h + 1 => by
    classical
    let sub := ordinaryZeroErrorCode d hd h5 h
    exact
      { enc := ⟨fun t =>
          Fin.cases (motive := fun t : Fin (h + 1) =>
              Fin (RateChecks.Scale.cycleCount d (h + 1)) → (Fin t.1 → Option (Fin d)) → Bool × Fin d)
            (fun m _ => (false, (ordinaryEqv d hd h5 h m).1))
            (fun t' m pref =>
              match pref ⟨0, Nat.succ_pos t'.1⟩ with
              | none => (false, ⟨0, by omega⟩)
              | some e =>
                if hm : m ∈ ordinarySurv d hd h5 h e then
                  sub.enc.encode t' (ordinaryEmb d hd h5 h e ⟨m, hm⟩) (fun u => pref u.succ)
                else (false, ⟨0, by omega⟩))
            t⟩
        dec := fun y =>
          match y 0 with
          | none => ⟨0, cycleCount_pos h5 (h + 1)⟩
          | some e =>
            let m' := sub.dec (fun t' => y t'.succ)
            if hex : ∃ a : ordinarySurv d hd h5 h e, ordinaryEmb d hd h5 h e a = m' then
              (Classical.choose hex).1
            else ⟨0, cycleCount_pos h5 (h + 1)⟩ }

lemma ordinaryZeroErrorCode_fst_false (d : ℕ) (hd : Odd d) (h5 : 5 ≤ d) :
    ∀ (h : ℕ) (t : Fin h) (m : Fin (RateChecks.Scale.cycleCount d h))
      (pref : Fin t.1 → Option (Fin d)),
      ((ordinaryZeroErrorCode d hd h5 h).enc.encode t m pref).1 = false
  | 0, t, _ => fun _ => Fin.elim0 t
  | h + 1, t, m => by
    refine Fin.cases (motive := fun t : Fin (h + 1) =>
      ∀ pref : Fin t.1 → Option (Fin d),
        ((ordinaryZeroErrorCode d hd h5 (h + 1)).enc.encode t m pref).1 = false) ?_ ?_ t
    · intro _; rfl
    · intro t' pref
      dsimp only [ordinaryZeroErrorCode, Fin.cases_succ]
      cases pref ⟨0, Nat.succ_pos t'.1⟩ with
      | none => rfl
      | some e =>
        dsimp only
        split_ifs
        · exact ordinaryZeroErrorCode_fst_false d hd h5 h t' _ _
        · rfl

lemma ordinaryZeroErrorCode_dec_eq (d : ℕ) (hd : Odd d) (h5 : 5 ≤ d) :
    ∀ (h : ℕ) (m : Fin (RateChecks.Scale.cycleCount d h)) (y : Fin h → Option (Fin d)),
      (∀ t : Fin h, ordinarySupp d (by omega)
        ((ordinaryZeroErrorCode d hd h5 h).enc.encode t m (prefixOf y t)).2 (y t)) →
      (ordinaryZeroErrorCode d hd h5 h).dec y = m
  | 0, m, y, _ => by
    apply Fin.ext
    have h0 : RateChecks.Scale.cycleCount d 0 = 1 := rfl
    have hm : m.1 < 1 := h0 ▸ m.2
    have hdec : ((ordinaryZeroErrorCode d hd h5 0).dec y).1 = 0 := rfl
    omega
  | h + 1, m, y, hcons => by
    classical
    have h0 := hcons 0
    dsimp only [ordinaryZeroErrorCode, Fin.cases_zero] at h0
    have hy0_some : ∃ e : Fin d, y 0 = some e ∧
        ((ordinaryEqv d hd h5 h m).1 = e ∨
         (ordinaryEqv d hd h5 h m).1 = rightEdge d (by omega) e) := by
      rcases h0 with h0 | h0
      · exact ⟨(ordinaryEqv d hd h5 h m).1, h0, Or.inl rfl⟩
      · exact ⟨leftEdge d (by omega) (ordinaryEqv d hd h5 h m).1, h0,
          Or.inr (rightEdge_leftEdge (by omega) _).symm⟩
    obtain ⟨e, hy0, hm_cov⟩ := hy0_some
    have hm_surv : m ∈ ordinarySurv d hd h5 h e := by
      unfold ordinarySurv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_cov⟩
    have hsub_cons : ∀ t' : Fin h,
        ordinarySupp d (by omega)
          ((ordinaryZeroErrorCode d hd h5 h).enc.encode t'
            (ordinaryEmb d hd h5 h e ⟨m, hm_surv⟩)
            (prefixOf (fun u => y u.succ) t')).2
          (y t'.succ) := by
      intro t'
      have ht := hcons t'.succ
      dsimp only [ordinaryZeroErrorCode, Fin.cases_succ] at ht
      have hp0 : prefixOf y t'.succ ⟨0, Nat.succ_pos t'.1⟩ = some e := by
        change y 0 = some e; exact hy0
      rw [hp0] at ht
      dsimp only at ht
      simp only [hm_surv, ↓reduceDIte] at ht
      exact ht
    have hih := ordinaryZeroErrorCode_dec_eq d hd h5 h
      (ordinaryEmb d hd h5 h e ⟨m, hm_surv⟩) (fun u => y u.succ) hsub_cons
    change (match y 0 with
      | none => ⟨0, cycleCount_pos h5 (h + 1)⟩
      | some e' =>
        let m' := (ordinaryZeroErrorCode d hd h5 h).dec (fun t' => y t'.succ)
        if hex : ∃ a : ordinarySurv d hd h5 h e', ordinaryEmb d hd h5 h e' a = m' then
          (Classical.choose hex).1
        else ⟨0, cycleCount_pos h5 (h + 1)⟩) = m
    rw [hy0]
    dsimp only
    rw [hih]
    have hex : ∃ a : ordinarySurv d hd h5 h e,
        ordinaryEmb d hd h5 h e a = ordinaryEmb d hd h5 h e ⟨m, hm_surv⟩ :=
      ⟨⟨m, hm_surv⟩, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg Subtype.val ((ordinaryEmb d hd h5 h e).injective (Classical.choose_spec hex))

/-! ### 5. Two-Class Switching Code at `R = R₀`: `optMaxErr ≤ ε^(n - 4)` (`n ≥ 5`) -/

private def evenSplitCount (d m : ℕ) (i : Fin d) : ℕ :=
  m / d + if i.1 < m % d then 1 else 0

private lemma sum_evenSplitCount {d : ℕ} (hd0 : 0 < d) (m : ℕ) :
    ∑ i : Fin d, evenSplitCount d m i = m := by
  unfold evenSplitCount
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmod : (∑ i : Fin d, if i.1 < m % d then 1 else 0) = m % d := by
    have hlt : m % d < d := Nat.mod_lt m hd0
    have hfilt : (Finset.univ.filter (fun i : Fin d => i.1 < m % d)).card = m % d := by
      conv_rhs => rw [← Fintype.card_fin (m % d)]
      refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
        (fun k _ => ⟨⟨k.1, lt_trans k.2 hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩,
          Fin.ext rfl⟩)
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, hfilt]
  rw [hmod]
  exact Nat.div_add_mod m d

private lemma pair_evenSplitCount_le {d : ℕ} (hd0 : 0 < d) (m : ℕ) (e : Fin d) :
    ((evenSplitCount d m e + evenSplitCount d m (rightEdge d hd0 e) : ℕ) : ℝ) ≤
      (m : ℝ) / ((d : ℝ) / 2) + 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have h1 : evenSplitCount d m e ≤ m / d + 1 := by
    unfold evenSplitCount; split_ifs <;> omega
  have h2 : evenSplitCount d m (rightEdge d hd0 e) ≤ m / d + 1 := by
    unfold evenSplitCount; split_ifs <;> omega
  have hnat : evenSplitCount d m e + evenSplitCount d m (rightEdge d hd0 e) ≤ 2 * (m / d) + 2 := by
    omega
  have hdiv : (d : ℝ) * ((m / d : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.mul_div_le m d
  have hR : ((evenSplitCount d m e + evenSplitCount d m (rightEdge d hd0 e) : ℕ) : ℝ) ≤
      2 * ((m / d : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
  have h2div : 2 * ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / ((d : ℝ) / 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) / 2)]
    linarith
  linarith

/-- Extra-message balanced assignment to `Fin d`. -/
private noncomputable def extraAssign {d M : ℕ} (hd0 : 0 < d) (S : Finset (Fin M)) :
    Fin M → Fin d :=
  assignPartition ⟨0, hd0⟩ S (evenSplitCount d S.card) (sum_evenSplitCount hd0 S.card)

/-- Surviving extra messages after `t` edge-only steps. -/
private noncomputable def extraSurv {d : ℕ} (M : ℕ) (hd0 : 0 < d) (A : ℕ) :
    (t : ℕ) → (Fin t → Option (Fin d)) → Finset (Fin M)
  | 0, _ => Finset.univ.filter (fun m : Fin M => A ≤ m.1)
  | t + 1, y => by
    classical
    let S := extraSurv M hd0 A t (fun i => y i.castSucc)
    exact match y (Fin.last t) with
      | none => S
      | some e => S.filter (fun m => extraAssign hd0 S m = e ∨
          extraAssign hd0 S m = rightEdge d hd0 e)

private lemma extraSurv_step_card {d : ℕ} (M : ℕ) (h5 : 5 ≤ d) (A t : ℕ)
    (y : Fin (t + 1) → Option (Fin d)) {e : Fin d} (he : y (Fin.last t) = some e) :
    ((extraSurv M (by omega) A (t + 1) y).card : ℝ) ≤
      ((extraSurv M (by omega) A t (fun i => y i.castSucc)).card : ℝ) / ((d : ℝ) / 2) + 2 := by
  classical
  let S := extraSurv M (by omega : 0 < d) A t (fun i => y i.castSucc)
  have hcard_eq : (extraSurv M (by omega) A (t + 1) y).card ≤
      evenSplitCount d S.card e + evenSplitCount d S.card (rightEdge d (by omega) e) := by
    have hmatch : extraSurv M (by omega) A (t + 1) y =
        S.filter (fun m => extraAssign (by omega) S m = e ∨
          extraAssign (by omega) S m = rightEdge d (by omega) e) := by
      unfold extraSurv
      dsimp only
      rw [he]
    rw [hmatch]
    let S₁ := S.filter (fun m => extraAssign (by omega) S m = e)
    let S₂ := S.filter (fun m => extraAssign (by omega) S m = rightEdge d (by omega) e)
    have hunion : S.filter (fun m => extraAssign (by omega) S m = e ∨
        extraAssign (by omega) S m = rightEdge d (by omega) e) = S₁ ∪ S₂ := by
      ext m; simp [S₁, S₂, and_or_left]
    rw [hunion]
    calc (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ = evenSplitCount d S.card e + evenSplitCount d S.card (rightEdge d (by omega) e) := by
          unfold S₁ S₂ extraAssign
          rw [card_filter_assignPartition, card_filter_assignPartition]
  have hcast : ((extraSurv M (by omega) A (t + 1) y).card : ℝ) ≤
      ((evenSplitCount d S.card e + evenSplitCount d S.card (rightEdge d (by omega) e) : ℕ) : ℝ) := by
    exact_mod_cast hcard_eq
  exact hcast.trans (pair_evenSplitCount_le (by omega) S.card e)

private lemma sum_no_none_eq_eps_pow {d M n : ℕ} (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (enc : FeedbackEncoder (Bool × Fin d) (Option (Fin d)) n M) (m : Fin M) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∀ (s : Fin k) (pref : Fin s.1 → Option (Fin d)),
        (∀ u : Fin s.1, pref u ≠ none) →
        (enc.encode ⟨s.1, lt_of_lt_of_le s.2 hk⟩ m pref).1 = true) →
      (∑ y : Fin k → Option (Fin d),
        if ∀ s : Fin k, y s ≠ none then
          prefixProb (oddCycleDMC d hd h5 ε hε0 hε1) enc m k hk y else 0) = ε ^ k
  | 0, _, _ => by
    rw [pow_zero, Finset.sum_eq_single Fin.elim0]
    · simp [prefixProb]
    · intro y _ hy; exact absurd (funext fun i => Fin.elim0 i) hy
    · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, hk, htrue => by
    let W := oddCycleDMC d hd h5 ε hε0 hε1
    let e : (Fin (k + 1) → Option (Fin d)) ≃ (Fin k → Option (Fin d)) × Option (Fin d) :=
      { toFun := fun y => (fun i => y i.castSucc, y (Fin.last k))
        invFun := fun p => snocSeq p.1 p.2
        left_inv := fun y => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · exact snocSeq_last _ _
          · intro j; exact snocSeq_castSucc _ _ j
        right_inv := fun ⟨y, a⟩ => by
          apply Prod.ext
          · funext i; exact snocSeq_castSucc y a i
          · exact snocSeq_last y a }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    dsimp only [e, Equiv.coe_fn_symm_mk]
    have hstep : ∀ y : Fin k → Option (Fin d),
        (∑ a : Option (Fin d),
          if ∀ s : Fin (k + 1), snocSeq y a s ≠ none then
            prefixProb W enc m (k + 1) hk (snocSeq y a) else 0) =
        (if ∀ s : Fin k, y s ≠ none then prefixProb W enc m k (Nat.le_of_succ_le hk) y else 0) * ε := by
      intro y
      by_cases hy : ∀ s : Fin k, y s ≠ none
      · rw [ite_eq_left hy]
        rw [Fintype.sum_option]
        have hnone : (if ∀ s : Fin (k + 1), snocSeq y none s ≠ none then
            prefixProb W enc m (k + 1) hk (snocSeq y none) else 0) = 0 := by
          have hnot : ¬ (∀ s : Fin (k + 1), snocSeq y none s ≠ none) := by
            intro h; exact h (Fin.last k) (snocSeq_last y none)
          exact ite_eq_right hnot
        rw [hnone, zero_add]
        have hx_true : (enc.encode ⟨k, hk⟩ m y).1 = true :=
          htrue (Fin.last k) y hy
        have hfac : ∀ e' : Fin d,
            (if ∀ s : Fin (k + 1), snocSeq y (some e') s ≠ none then
              prefixProb W enc m (k + 1) hk (snocSeq y (some e')) else 0) =
            prefixProb W enc m k (Nat.le_of_succ_le hk) y *
              W.prob (enc.encode ⟨k, hk⟩ m y) (some e') := by
          intro e'
          have hall : ∀ s : Fin (k + 1), snocSeq y (some e') s ≠ none := by
            intro s
            refine Fin.lastCases ?_ ?_ s
            · rw [snocSeq_last]; exact Option.some_ne_none e'
            · intro j; rw [snocSeq_castSucc]; exact hy j
          rw [ite_eq_left hall]
          unfold prefixProb
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun s _ => ?_
            have h1 : snocSeq y (some e') s.castSucc = y s := snocSeq_castSucc y (some e') s
            have h2 : (fun u : Fin s.castSucc.1 => snocSeq y (some e') ⟨u.1, lt_trans u.2 s.castSucc.2⟩) =
                (fun u : Fin s.1 => y ⟨u.1, lt_trans u.2 s.2⟩) := by
              funext u; exact snocSeq_castSucc y (some e') ⟨u.1, lt_trans u.2 s.2⟩
            rw [h1, h2]; rfl
          · have h3 : (fun u : Fin (Fin.last k).1 => snocSeq y (some e') ⟨u.1, lt_trans u.2 (Fin.last k).2⟩) = y := by
              funext u; exact snocSeq_castSucc y (some e') u
            rw [h3, snocSeq_last]; rfl
        simp_rw [hfac, ← Finset.mul_sum]
        congr 1
        have hrow := W.row_sum (enc.encode ⟨k, hk⟩ m y)
        rw [Fintype.sum_option] at hrow
        have hw_none : W.prob (enc.encode ⟨k, hk⟩ m y) none = 1 - ε := by
          cases hx : enc.encode ⟨k, hk⟩ m y with | mk b i =>
          rw [hx] at hx_true; dsimp only at hx_true; subst hx_true
          rfl
        linarith
      · rw [ite_eq_right hy, zero_mul]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hnot : ¬ (∀ s : Fin (k + 1), snocSeq y a s ≠ none) := by
          intro h; apply hy; intro s
          have := h s.castSucc; rwa [snocSeq_castSucc] at this
        exact ite_eq_right hnot
    have hsum_eq : (∑ y : Fin k → Option (Fin d), ∑ a : Option (Fin d),
        if ∀ s : Fin (k + 1), snocSeq y a s ≠ none then
          prefixProb W enc m (k + 1) hk (snocSeq y a) else 0) =
        (∑ y : Fin k → Option (Fin d),
          (if ∀ s : Fin k, y s ≠ none then prefixProb W enc m k (Nat.le_of_succ_le hk) y else 0) * ε) :=
      Finset.sum_congr rfl fun y _ => hstep y
    rw [hsum_eq, ← Finset.sum_mul, pow_succ]
    congr 1
    exact sum_no_none_eq_eps_pow hd h5 hε0 hε1 enc m k (Nat.le_of_succ_le hk)
      (fun s pref hpref => htrue s.castSucc pref hpref)

/-- **Two-class switching achievability at `R = R₀`**: for every `n ≥ 5`,
    `optMaxErr W n (exactMsgCount n (R0 W)) ≤ ε ^ (n - 4)`. -/
theorem oddCycleDMC_optMaxErr_le {d : ℕ} [Nonempty (Fin d)] (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ} (hn5 : 5 ≤ n) :
    optMaxErr (oddCycleDMC d hd h5 ε hε0 hε1) n
      (exactMsgCount n (R0 (oddCycleDMC d hd h5 ε hε0 hε1))) ≤ ε ^ (n - 4) := by
  classical
  let W := oddCycleDMC d hd h5 ε hε0 hε1
  let κ : ℝ := (d : ℝ) / 2
  have hκ_ge : (5 : ℝ) / 2 ≤ κ := by
    dsimp only [κ]; have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
    linarith
  have hκ_pos : 0 < κ := by linarith
  have hR0 : R0 W = Real.log κ := oddCycleDMC_R0 hd h5 hε0 hε1
  let M : ℕ := exactMsgCount n (R0 W)
  have hMpos : 0 < M := exactMsgCount_pos n (R0 W)
  let A : ℕ := RateChecks.Scale.cycleCount d n
  have hexp_eq : Real.exp ((n : ℝ) * R0 W) = κ ^ n := by
    rw [hR0, Real.exp_nat_mul, Real.exp_log hκ_pos]
  have hA_le_M : A ≤ M := by
    have h1 : (A : ℝ) ≤ κ ^ n := cycleCount_le_kappa_pow d n
    have h2 : κ ^ n ≤ (M : ℝ) := by
      rw [← hexp_eq]; exact Nat.le_ceil _
    exact_mod_cast (h1.trans h2)
  let c : ℝ := if d = 5 then 56 / 75 else 1 - 1 / ((d : ℝ) - 2)
  have hd_odd_mod : d % 2 = 1 := Nat.odd_iff.mp hd
  have hA_ge_c : c * κ ^ n ≤ (A : ℝ) := by
    rcases (show d = 5 ∨ 7 ≤ d by omega) with rfl | hd7
    · dsimp only [c, κ, A]
      simp only [↓reduceIte, Nat.cast_ofNat]
      exact RateChecks.Scale.five_cycle_count n
    · have hne5 : d ≠ 5 := by omega
      dsimp only [c, κ, A]
      simp only [hne5, ↓reduceIte]
      exact RateChecks.Scale.seven_or_larger d n hd7 rfl
  have hM_lt : (M : ℝ) < κ ^ n + 1 := by
    dsimp only [M, exactMsgCount]
    rw [hexp_eq]
    exact Nat.ceil_lt_add_one (pow_nonneg hκ_pos.le n)
  have hsurv_bound : ∀ (t : ℕ), t ≤ n - 4 → ∀ (y : Fin t → Option (Fin d)),
      (∀ s : Fin t, y s ≠ none) →
      ((extraSurv M (by omega : 0 < d) A t y).card : ℝ) ≤ (1 - c) * κ ^ (n - t) + 13 / 3 := by
    intro t
    induction t with
    | zero =>
      intro _ y _
      have hcard0 : (extraSurv M (by omega : 0 < d) A 0 y).card = M - A := by
        change (Finset.univ.filter (fun m : Fin M => A ≤ m.1)).card = M - A
        rw [← Fintype.card_fin (M - A)]
        refine Finset.card_bij (fun m hm => ⟨m.1 - A, by have := (Finset.mem_filter.mp hm).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun m₁ hm₁ m₂ hm₂ h => by
            have h1 := (Finset.mem_filter.mp hm₁).2
            have h2 := (Finset.mem_filter.mp hm₂).2
            have hv := congrArg Fin.val h
            dsimp only at hv
            exact Fin.ext (by omega))
          (fun k _ => ⟨⟨A + k.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      have hsub : ((M - A : ℕ) : ℝ) = (M : ℝ) - (A : ℝ) := Nat.cast_sub hA_le_M
      have h0 : ((extraSurv M (by omega : 0 < d) A 0 y).card : ℝ) = (M : ℝ) - (A : ℝ) := by
        rw [← hsub]; exact_mod_cast hcard0
      rw [Nat.sub_zero, h0]
      linarith
    | succ t ih =>
      intro ht y hno
      have hno_prev : ∀ s : Fin t, y s.castSucc ≠ none := fun s => hno s.castSucc
      have hih := ih (by omega) (fun i => y i.castSucc) hno_prev
      have hlast_ne : y (Fin.last t) ≠ none := hno (Fin.last t)
      obtain ⟨e, he⟩ : ∃ e : Fin d, y (Fin.last t) = some e := by
        cases h : y (Fin.last t) with
        | none => exact (hlast_ne h).elim
        | some e => exact ⟨e, rfl⟩
      have hstep := extraSurv_step_card M h5 A t y he
      have hpow_eq : κ ^ (n - t) = κ ^ (n - (t + 1)) * κ := by
        have hsub : n - t = (n - (t + 1)) + 1 := by omega
        rw [hsub, pow_succ]
      rw [hpow_eq] at hih
      exact RateChecks.Scale.spare_step hκ_ge hih hstep
  have hsurv_le_cycle : ∀ (t : ℕ) (ht : t < n - 4) (y : Fin t → Option (Fin d)),
      (∀ s : Fin t, y s ≠ none) →
      (extraSurv M (by omega : 0 < d) A t y).card ≤ RateChecks.Scale.cycleCount d (n - (t + 1)) := by
    intro t ht y hno
    have hb := hsurv_bound t (by omega) y hno
    have hsuf := RateChecks.Scale.cycle_suffix d (n - (t + 1)) h5 hd_odd_mod (by omega : 4 ≤ n - (t + 1))
      (k := κ) rfl (c := c) rfl
    have hsub : n - (t + 1) + 1 = n - t := by omega
    rw [hsub] at hsuf
    exact_mod_cast (hb.trans hsuf)
  -- Helper: first index `< k` where a prefix equals `none`
  let firstNone : ∀ {k : ℕ}, (Fin k → Option (Fin d)) → Option (Fin k) := fun {k} v =>
    let S := Finset.univ.filter (fun s : Fin k => v s = none)
    if h : S.Nonempty then some (S.min' h) else none
  let embAt : (τ : Fin (n - 4)) → (y_τ : Fin τ.1 → Option (Fin d)) →
      (extraSurv M (by omega : 0 < d) A τ.1 y_τ) → Fin (RateChecks.Scale.cycleCount d (n - (τ.1 + 1))) :=
    fun τ y_τ a =>
      if hle : (extraSurv M (by omega : 0 < d) A τ.1 y_τ).card ≤ RateChecks.Scale.cycleCount d (n - (τ.1 + 1)) then
        Fin.castLE hle ((Fintype.equivFinOfCardEq (Fintype.card_coe _)) a)
      else ⟨0, cycleCount_pos h5 _⟩
  let ordCode := ordinaryZeroErrorCode d hd h5 n
  let enc : FeedbackEncoder (Bool × Fin d) (Option (Fin d)) n M :=
    { encode := fun step m pref =>
        if hmA : m.1 < A then
          ordCode.enc.encode step ⟨m.1, hmA⟩ pref
        else
          match firstNone pref with
          | none =>
            if step.1 < n - 4 then
              (true, extraAssign (by omega : 0 < d) (extraSurv M (by omega) A step.1 pref) m)
            else
              (false, ⟨0, by omega⟩)
          | some τ =>
            if hτ : τ.1 < n - 4 then
              let y_τ : Fin τ.1 → Option (Fin d) := fun s => pref ⟨s.1, lt_trans s.2 τ.2⟩
              let S := extraSurv M (by omega : 0 < d) A τ.1 y_τ
              if hmS : m ∈ S then
                (ordinaryZeroErrorCode d hd h5 (n - (τ.1 + 1))).enc.encode
                  ⟨step.1 - (τ.1 + 1), by omega⟩
                  (embAt ⟨τ.1, hτ⟩ y_τ ⟨m, hmS⟩)
                  (fun u => pref ⟨τ.1 + 1 + u.1, by
                    have hu : u.1 < step.1 - (τ.1 + 1) := u.2
                    omega⟩)
              else (false, ⟨0, by omega⟩)
            else (false, ⟨0, by omega⟩) }
  let dec : FeedbackDecoder (Option (Fin d)) n M := fun y =>
    let pref4 : Fin (n - 4) → Option (Fin d) := fun s => y ⟨s.1, by omega⟩
    match firstNone pref4 with
    | none => ⟨(ordCode.dec y).1, lt_of_lt_of_le (ordCode.dec y).2 hA_le_M⟩
    | some τ =>
      let y_τ : Fin τ.1 → Option (Fin d) := fun s => y ⟨s.1, by omega⟩
      let S := extraSurv M (by omega : 0 < d) A τ.1 y_τ
      let m' := (ordinaryZeroErrorCode d hd h5 (n - (τ.1 + 1))).dec
        (fun u => y ⟨τ.1 + 1 + u.1, by omega⟩)
      if hex : ∃ a : S, embAt τ y_τ a = m' then (Classical.choose hex).1
      else ⟨0, hMpos⟩
  let C : FeedbackCode (Bool × Fin d) (Option (Fin d)) n M := ⟨enc, dec⟩
  have hcond_le : ∀ m : Fin M, condErr W C m ≤ ε ^ (n - 4) := by
    intro m
    by_cases hmA : m.1 < A
    · -- Ordinary message: zero error
      have h0 : condErr W C m = 0 := by
        unfold condErr
        refine Finset.sum_eq_zero fun y _ => ?_
        rcases eq_or_lt_of_le (pathProb_nonneg W C.enc m y) with hp0 | hppos
        · rw [← hp0]; simp
        · have hsupp := pathProb_pos_imp_mem_supp W hppos
          have hno_none : ∀ step : Fin n, y step ≠ none := by
            intro step hnone
            have hs := hsupp step
            rw [hnone, oddCycleDMC_mem_supp_none] at hs
            have hf : (C.enc.encode step m (prefixOf y step)).1 = false := by
              simp only [C, enc, hmA, ↓reduceDIte]
              exact ordinaryZeroErrorCode_fst_false d hd h5 n step ⟨m.1, hmA⟩ _
            rw [hf] at hs; exact Bool.false_ne_true hs
          have hfn : firstNone (fun s : Fin (n - 4) => y ⟨s.1, by omega⟩) = none := by
            dsimp only [firstNone]
            have hemp : ¬ (Finset.univ.filter (fun s : Fin (n - 4) => y ⟨s.1, by omega⟩ = none)).Nonempty := by
              rintro ⟨s, hs⟩
              exact hno_none ⟨s.1, by omega⟩ (Finset.mem_filter.mp hs).2
            simp [hemp]
          have hord_cons : ∀ step : Fin n, ordinarySupp d (by omega)
              (ordCode.enc.encode step ⟨m.1, hmA⟩ (prefixOf y step)).2 (y step) := by
            intro step
            have hs := hsupp step
            simp only [C, enc, hmA, ↓reduceDIte] at hs
            cases hy : y step with
            | none => exact (hno_none step hy).elim
            | some e =>
              rw [hy, oddCycleDMC_mem_supp_some] at hs
              rcases hs with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
          have hord_dec := ordinaryZeroErrorCode_dec_eq d hd h5 n ⟨m.1, hmA⟩ y hord_cons
          have hdec_eq : C.dec y = m := by
            change dec y = m
            dsimp only [dec]
            rw [hfn]
            dsimp only
            apply Fin.ext
            simpa using congrArg Fin.val hord_dec
          simp [hdec_eq]
      rw [h0]
      exact pow_nonneg hε0.le _
    · -- Extra message: errors only if no `none` occurs in first `n - 4` steps
      have hdom : condErr W C m ≤
          ∑ y : Fin n → Option (Fin d),
            if ∀ s : Fin (n - 4), y ⟨s.1, by omega⟩ ≠ none then pathProb W C.enc m y else 0 := by
        unfold condErr
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hno4 : ∀ s : Fin (n - 4), y ⟨s.1, by omega⟩ ≠ none
        · rw [ite_eq_left hno4]
          rcases Classical.em (C.dec y = m) with hdec | hdec
          · rw [ite_eq_left hdec]; exact pathProb_nonneg W C.enc m y
          · rw [ite_eq_right hdec]
        · rw [ite_eq_right hno4]
          rcases eq_or_lt_of_le (pathProb_nonneg W C.enc m y) with hp0 | hppos
          · rw [← hp0]; simp
          · suffices hdec_eq : C.dec y = m by simp [hdec_eq]
            have hsupp := pathProb_pos_imp_mem_supp W hppos
            let pref4 : Fin (n - 4) → Option (Fin d) := fun s => y ⟨s.1, by omega⟩
            let S4 := Finset.univ.filter (fun s : Fin (n - 4) => pref4 s = none)
            have hS4_ne : S4.Nonempty := by
              push Not at hno4
              obtain ⟨s, hs⟩ := hno4
              exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
            let τ : Fin (n - 4) := S4.min' hS4_ne
            have hτ_none : y ⟨τ.1, by omega⟩ = none := (Finset.mem_filter.mp (Finset.min'_mem S4 hS4_ne)).2
            have hτ_min : ∀ s : Fin τ.1, y ⟨s.1, by omega⟩ ≠ none := by
              intro s hs
              have hmem : (⟨s.1, lt_trans s.2 τ.2⟩ : Fin (n - 4)) ∈ S4 :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
              have hle := Finset.min'_le S4 _ hmem
              have : τ.1 ≤ s.1 := hle
              omega
            have hfn4 : firstNone pref4 = some τ := by
              dsimp only [firstNone]
              split_ifs with hne
              · rfl
              · exact (hne hS4_ne).elim
            have hfn_before : ∀ (k : ℕ) (hk : k ≤ τ.1),
                firstNone (fun s : Fin k => y ⟨s.1, by omega⟩) = none := by
              intro k hk
              dsimp only [firstNone]
              have hemp : ¬ (Finset.univ.filter (fun s : Fin k => y ⟨s.1, by omega⟩ = none)).Nonempty := by
                rintro ⟨s, hs⟩
                exact hτ_min ⟨s.1, lt_of_lt_of_le s.2 hk⟩ (Finset.mem_filter.mp hs).2
              simp [hemp]
            have hfn_after : ∀ (step : Fin n) (hgt : τ.1 < step.1),
                firstNone (prefixOf y step) = some ⟨τ.1, hgt⟩ := by
              intro step hgt
              dsimp only [firstNone]
              let Sp := Finset.univ.filter (fun s : Fin step.1 => prefixOf y step s = none)
              have hmem_τ : (⟨τ.1, hgt⟩ : Fin step.1) ∈ Sp :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_none⟩
              have hSp_ne : Sp.Nonempty := ⟨⟨τ.1, hgt⟩, hmem_τ⟩
              simp only [Sp, hSp_ne, ↓reduceDIte]
              congr 1
              apply le_antisymm
              · exact Finset.min'_le Sp _ hmem_τ
              · apply Finset.le_min'
                intro s hs
                by_contra hlt
                push Not at hlt
                exact hτ_min ⟨s.1, hlt⟩ (Finset.mem_filter.mp hs).2
            -- By induction up to `τ`, `m ∈ extraSurv M τ y_τ`
            have hm_surv_k : ∀ (k : ℕ) (hk : k ≤ τ.1),
                m ∈ extraSurv M (by omega : 0 < d) A k (fun s => y ⟨s.1, by omega⟩) := by
              intro k hk
              induction k with
              | zero =>
                change m ∈ Finset.univ.filter (fun m' : Fin M => A ≤ m'.1)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, by omega⟩
              | succ k ih =>
                have hm_prev := ih (by omega)
                have hne_k : y ⟨k, by omega⟩ ≠ none := hτ_min ⟨k, by omega⟩
                obtain ⟨e, he⟩ : ∃ e : Fin d, y ⟨k, by omega⟩ = some e := by
                  cases h : y ⟨k, by omega⟩ with
                  | none => exact (hne_k h).elim
                  | some e => exact ⟨e, rfl⟩
                have hs := hsupp ⟨k, by omega⟩
                have hfn_k : firstNone (prefixOf y ⟨k, by omega⟩) = none := hfn_before k (by omega)
                have hklt : k < n - 4 := by omega
                simp only [C, enc, hmA, ↓reduceDIte] at hs
                rw [hfn_k] at hs
                simp only [hklt, ↓reduceIte] at hs
                rw [he, oddCycleDMC_mem_supp_some, edge_cover_iff] at hs
                unfold extraSurv
                dsimp only
                change m ∈ (match y ⟨k, by omega⟩ with
                  | none => extraSurv M (by omega) A k (fun i => y ⟨i.1, by omega⟩)
                  | some e' => (extraSurv M (by omega) A k (fun i => y ⟨i.1, by omega⟩)).filter
                      (fun m' => extraAssign (by omega) (extraSurv M (by omega) A k (fun i => y ⟨i.1, by omega⟩)) m' = e' ∨
                        extraAssign (by omega) (extraSurv M (by omega) A k (fun i => y ⟨i.1, by omega⟩)) m' =
                          rightEdge d (by omega) e'))
                rw [he]
                exact Finset.mem_filter.mpr ⟨hm_prev, hs⟩
            let y_τ : Fin τ.1 → Option (Fin d) := fun s => y ⟨s.1, by omega⟩
            have hmS : m ∈ extraSurv M (by omega : 0 < d) A τ.1 y_τ := hm_surv_k τ.1 le_rfl
            have hle_cyc : (extraSurv M (by omega : 0 < d) A τ.1 y_τ).card ≤
                RateChecks.Scale.cycleCount d (n - (τ.1 + 1)) :=
              hsurv_le_cycle τ.1 τ.2 y_τ hτ_min
            have hsuf_cons : ∀ u : Fin (n - (τ.1 + 1)),
                ordinarySupp d (by omega)
                  ((ordinaryZeroErrorCode d hd h5 (n - (τ.1 + 1))).enc.encode u
                    (embAt τ y_τ ⟨m, hmS⟩)
                    (prefixOf (fun v => y ⟨τ.1 + 1 + v.1, by omega⟩) u)).2
                  (y ⟨τ.1 + 1 + u.1, by omega⟩) := by
              intro u
              let step : Fin n := ⟨τ.1 + 1 + u.1, by omega⟩
              have hs := hsupp step
              have hgt : τ.1 < step.1 := by dsimp only [step]; omega
              simp only [C, enc, hmA, ↓reduceDIte] at hs
              rw [hfn_after step hgt] at hs
              have hτlt : τ.1 < n - 4 := τ.2
              simp only [hτlt, ↓reduceDIte] at hs
              have hyτ_eq : (fun s : Fin τ.1 => prefixOf y step ⟨s.1, lt_trans s.2 hgt⟩) = y_τ := rfl
              rw [hyτ_eq] at hs
              simp only [hmS, ↓reduceDIte] at hs
              have hstep_sub : (⟨step.1 - (τ.1 + 1), by dsimp only [step]; omega⟩ : Fin (n - (τ.1 + 1))) = u :=
                Fin.ext (by dsimp only [step]; omega)
              have hcast_enc : (ordinaryZeroErrorCode d hd h5 (n - (τ.1 + 1))).enc.encode
                  ⟨step.1 - (τ.1 + 1), by dsimp only [step]; omega⟩
                  (embAt ⟨τ.1, hτlt⟩ y_τ ⟨m, hmS⟩)
                  (fun v => prefixOf y step ⟨τ.1 + 1 + v.1, by
                    have hv : v.1 < step.1 - (τ.1 + 1) := v.2
                    dsimp only [step] at hv ⊢; omega⟩) =
                  (ordinaryZeroErrorCode d hd h5 (n - (τ.1 + 1))).enc.encode u
                  (embAt τ y_τ ⟨m, hmS⟩)
                  (prefixOf (fun v => y ⟨τ.1 + 1 + v.1, by omega⟩) u) := by
                have hgen : ∀ (t₁ t₂ : Fin (n - (τ.1 + 1))) (ht : t₁ = t₂)
                    (p₁ : Fin t₁.1 → Option (Fin d)) (p₂ : Fin t₂.1 → Option (Fin d)),
                    (∀ (i : ℕ) (h1 : i < t₁.1) (h2 : i < t₂.1), p₁ ⟨i, h1⟩ = p₂ ⟨i, h2⟩) →
                    (ordinaryZeroErrorCode d hd h5 (n - (τ.1 + 1))).enc.encode t₁ (embAt τ y_τ ⟨m, hmS⟩) p₁ =
                    (ordinaryZeroErrorCode d hd h5 (n - (τ.1 + 1))).enc.encode t₂ (embAt τ y_τ ⟨m, hmS⟩) p₂ := by
                  rintro t₁ _ rfl p₁ p₂ hp
                  congr 1; funext v; exact hp v.1 v.2 v.2
                exact hgen _ u hstep_sub _ _ (fun i h1 h2 => rfl)
              cases hyu : y step with
              | none =>
                rw [hyu, oddCycleDMC_mem_supp_none] at hs
                rw [hcast_enc] at hs
                have hf_false : ((ordinaryZeroErrorCode d hd h5 (n - (τ.1 + 1))).enc.encode u
                    (embAt τ y_τ ⟨m, hmS⟩)
                    (prefixOf (fun v => y ⟨τ.1 + 1 + v.1, by omega⟩) u)).1 = false :=
                  ordinaryZeroErrorCode_fst_false d hd h5 (n - (τ.1 + 1)) _ _ _
                rw [hf_false] at hs
                exact (Bool.false_ne_true hs).elim
              | some e =>
                rw [hyu, oddCycleDMC_mem_supp_some] at hs
                rw [hcast_enc] at hs
                rcases hs with h1 | h1
                · exact Or.inl (congrArg Option.some h1)
                · exact Or.inr (congrArg Option.some h1)
            have hsuf_dec := ordinaryZeroErrorCode_dec_eq d hd h5 (n - (τ.1 + 1))
              (embAt τ y_τ ⟨m, hmS⟩) (fun v => y ⟨τ.1 + 1 + v.1, by omega⟩) hsuf_cons
            change dec y = m
            dsimp only [dec]
            rw [hfn4]
            dsimp only
            rw [hsuf_dec]
            have hex : ∃ a : extraSurv M (by omega) A τ.1 y_τ, embAt τ y_τ a = embAt τ y_τ ⟨m, hmS⟩ :=
              ⟨⟨m, hmS⟩, rfl⟩
            split_ifs with h'
            · have hinj : ∀ a₁ a₂ : extraSurv M (by omega) A τ.1 y_τ,
                  embAt τ y_τ a₁ = embAt τ y_τ a₂ → a₁ = a₂ := by
                intro a₁ a₂ h
                dsimp only [embAt] at h
                simp only [hle_cyc, ↓reduceDIte] at h
                exact (Fintype.equivFinOfCardEq (Fintype.card_coe _)).injective (Fin.castLE_injective hle_cyc h)
              exact congrArg Subtype.val (hinj _ _ (Classical.choose_spec h'))
            · exact (h' hex).elim
      -- Marginalize the last `n - (n - 4)` steps, then evaluate the prefix no-none probability = ε^(n - 4)
      refine hdom.trans (le_of_eq ?_)
      let r4 : ℕ := n - (n - 4)
      let split4 : (Fin n → Option (Fin d)) ≃ (Fin (n - 4) → Option (Fin d)) × (Fin r4 → Option (Fin d)) :=
        { toFun := fun y => (fun i => y ⟨i.1, by omega⟩, fun j => y ⟨n - 4 + j.1, by dsimp only [r4] at j; omega⟩)
          invFun := fun p step => if h : step.1 < n - 4 then p.1 ⟨step.1, h⟩
            else p.2 ⟨step.1 - (n - 4), by dsimp only [r4]; omega⟩
          left_inv := fun y => by
            funext step; dsimp only; split_ifs with h
            · rfl
            · congr 1; exact Fin.ext (by dsimp; omega)
          right_inv := fun ⟨y₁, y₂⟩ => by
            apply Prod.ext
            · funext i; simp [i.2]
            · funext i
              have hnot : ¬ (n - 4 + i.1 < n - 4) := by omega
              simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega) }
      rw [← Equiv.sum_comp split4.symm, Fintype.sum_prod_type]
      have hmarg : ∀ y₁ : Fin (n - 4) → Option (Fin d),
          (∑ y₂ : Fin r4 → Option (Fin d),
            if ∀ s : Fin (n - 4), split4.symm (y₁, y₂) ⟨s.1, by omega⟩ ≠ none then
              pathProb W C.enc m (split4.symm (y₁, y₂)) else 0) =
          if ∀ s : Fin (n - 4), y₁ s ≠ none then prefixProb W C.enc m (n - 4) (by omega) y₁ else 0 := by
        intro y₁
        have hcond_eq : ∀ y₂ : Fin r4 → Option (Fin d),
            (∀ s : Fin (n - 4), split4.symm (y₁, y₂) ⟨s.1, by omega⟩ ≠ none) ↔
            (∀ s : Fin (n - 4), y₁ s ≠ none) := by
          intro y₂; simp [split4]
        by_cases hy₁ : ∀ s : Fin (n - 4), y₁ s ≠ none
        · rw [ite_eq_left hy₁]
          have hite_eq : ∀ y₂ : Fin r4 → Option (Fin d),
              (if ∀ s : Fin (n - 4), split4.symm (y₁, y₂) ⟨s.1, by omega⟩ ≠ none then
                pathProb W C.enc m (split4.symm (y₁, y₂)) else 0) =
              pathProb W C.enc m (split4.symm (y₁, y₂)) := fun y₂ =>
            ite_eq_left ((hcond_eq y₂).mpr hy₁)
          simp_rw [hite_eq]
          have hfac : ∀ y₂ : Fin r4 → Option (Fin d),
              pathProb W C.enc m (split4.symm (y₁, y₂)) =
              prefixProb W C.enc m (n - 4) (by omega) y₁ *
                ∏ j : Fin r4, W.prob
                  (C.enc.encode ⟨(n - 4) + j.1, by dsimp only [r4] at j; omega⟩ m (fun u : Fin ((n - 4) + j.1) =>
                    if hu : u.1 < n - 4 then y₁ ⟨u.1, hu⟩ else y₂ ⟨u.1 - (n - 4), by dsimp only [r4] at j ⊢; omega⟩))
                  (y₂ j) := by
            intro y₂
            let y := split4.symm (y₁, y₂)
            let eFin : Fin (n - 4) ⊕ Fin r4 ≃ Fin n :=
              { toFun := fun s => match s with
                  | Sum.inl i => ⟨i.1, by omega⟩
                  | Sum.inr j => ⟨n - 4 + j.1, by dsimp only [r4] at j; omega⟩
                invFun := fun t => if h : t.1 < n - 4 then Sum.inl ⟨t.1, h⟩
                  else Sum.inr ⟨t.1 - (n - 4), by dsimp only [r4]; omega⟩
                left_inv := fun s => by
                  cases s with
                  | inl i => simp [i.2]
                  | inr j =>
                    have hnot : ¬ (n - 4 + j.1 < n - 4) := by omega
                    simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
                right_inv := fun t => by
                  dsimp only; split_ifs with h
                  · rfl
                  · exact Fin.ext (by dsimp; omega) }
            unfold pathProb prefixProb
            rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
            congr 1
            · refine Finset.prod_congr rfl fun i _ => ?_
              have hyi : y ⟨i.1, by omega⟩ = y₁ i := by simp [y, split4, i.2]
              have hpref : prefixOf y ⟨i.1, by omega⟩ = fun u => y₁ ⟨u.1, lt_trans u.2 i.2⟩ := by
                funext u; simp [prefixOf, y, split4, lt_trans u.2 i.2]
              change W.prob (C.enc.encode ⟨i.1, by omega⟩ m (prefixOf y ⟨i.1, by omega⟩)) (y ⟨i.1, by omega⟩) = _
              rw [hyi, hpref]
            · refine Finset.prod_congr rfl fun j _ => ?_
              have hnot : ¬ (n - 4 + j.1 < n - 4) := by omega
              have hyj : y ⟨n - 4 + j.1, by dsimp only [r4] at j; omega⟩ = y₂ j := by
                simp only [y, split4, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
              have hpref : prefixOf y ⟨n - 4 + j.1, by dsimp only [r4] at j; omega⟩ =
                  (fun u : Fin ((n - 4) + j.1) =>
                    if hu : u.1 < n - 4 then y₁ ⟨u.1, hu⟩ else y₂ ⟨u.1 - (n - 4), by dsimp only [r4] at j ⊢; omega⟩) := by
                funext u; rfl
              change W.prob (C.enc.encode ⟨n - 4 + j.1, by dsimp only [r4] at j; omega⟩ m
                (prefixOf y ⟨n - 4 + j.1, by dsimp only [r4] at j; omega⟩))
                (y ⟨n - 4 + j.1, by dsimp only [r4] at j; omega⟩) = _
              rw [hyj, hpref]
          simp_rw [hfac, ← Finset.mul_sum]
          have hsuf1 := causal_suffix_sum_one (fun _ => W.prob) (fun _ => W.row_sum)
            (fun t => C.enc.encode t m) (n - 4) (by omega) y₁
          rw [hsuf1, mul_one]
        · rw [ite_eq_right hy₁]
          refine Finset.sum_eq_zero fun y₂ _ => ?_
          exact ite_eq_right (fun h => hy₁ ((hcond_eq y₂).mp h))
      simp_rw [hmarg]
      refine sum_no_none_eq_eps_pow hd h5 hε0 hε1 C.enc m (n - 4) (by omega) ?_
      intro s pref hpref
      have hfn : firstNone pref = none := by
        dsimp only [firstNone]
        have hemp : ¬ (Finset.univ.filter (fun u : Fin s.1 => pref u = none)).Nonempty := by
          rintro ⟨u, hu⟩; exact hpref u (Finset.mem_filter.mp hu).2
        simp [hemp]
      simp only [C, enc, hmA, ↓reduceDIte]
      rw [hfn]
      simp [s.2]
  refine (optMaxErr_le W C).trans ?_
  simp only [maxErr, hMpos, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun m _ => hcond_le m

/-! ### 6. Matching Converse: `optAvgErr ≥ (min(ε/2, 1-ε) / (2 d)) * ε^(n - 1)` (`n ≥ 1`) -/

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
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

/-- **Matching converse at `R = R₀`**: for every `n ≥ 1`,
    `(min (ε / 2) (1 - ε) / (2 * d)) * ε^(n - 1) ≤ optAvgErr W n (exactMsgCount n (R0 W))`. -/
theorem oddCycleDMC_optAvgErr_ge {d : ℕ} [Nonempty (Fin d)] (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ} (hn1 : 1 ≤ n) :
    (min (ε / 2) (1 - ε) / (2 * (d : ℝ))) * ε ^ (n - 1) ≤
      optAvgErr (oddCycleDMC d hd h5 ε hε0 hε1) n
        (exactMsgCount n (R0 (oddCycleDMC d hd h5 ε hε0 hε1))) := by
  classical
  let W := oddCycleDMC d hd h5 ε hε0 hε1
  let κ : ℝ := (d : ℝ) / 2
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  let M : ℕ := exactMsgCount n (R0 W)
  have hMpos : 0 < M := exactMsgCount_pos n (R0 W)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  let w₀ : ℝ := min (ε / 2) (1 - ε)
  have hw₀_pos : 0 < w₀ := lt_min (by linarith) (by linarith)
  have hw₀_le : ∀ x y, 0 < W.prob x y → w₀ ≤ W.prob x y := by
    intro x y hpos
    cases x with | mk b i =>
    cases b <;> cases y
    · simp [W, oddCycleDMC] at hpos
    · dsimp only [W, oddCycleDMC] at hpos ⊢
      split_ifs at hpos ⊢
      · exact (min_le_left _ _).trans (by linarith)
      · exact (lt_irrefl 0 hpos).elim
    · exact min_le_right _ _
    · dsimp only [W, oddCycleDMC] at hpos ⊢
      split_ifs at hpos ⊢
      · exact min_le_left _ _
      · exact (lt_irrefl 0 hpos).elim
  let V : DMC (Bool × Fin d) (Option (Fin d)) :=
    { prob := fun x y => W.prob (false, x.2) y
      nonneg := fun x y => W.nonneg (false, x.2) y
      row_sum := fun x => W.row_sum (false, x.2) }
  let Q : Option (Fin d) → ℝ := fun y => match y with | none => 0 | some _ => 1 / (d : ℝ)
  have hQ_nn : ∀ y, 0 ≤ Q y := fun y => by cases y <;> dsimp only [Q] <;> positivity
  have hQ_sum : ∑ y : Option (Fin d), Q y = 1 := by
    rw [Fintype.sum_option]; simp [Q, hd_pos.ne']
  have hεV_le_W : ∀ x y, ε * V.prob x y ≤ W.prob x y := by
    intro x y
    cases x with | mk b i =>
    cases b <;> cases y <;> dsimp only [V, W, oddCycleDMC]
    · simp
    · split_ifs <;> linarith
    · linarith
    · split_ifs <;> linarith
  have hV_le_κQ : ∀ x y, V.prob x y ≤ κ * Q y := by
    intro x y
    cases x with | mk b i =>
    cases y <;> dsimp only [V, W, oddCycleDMC, Q, κ]
    · simp
    · have hκQ : ((d : ℝ) / 2) * (1 / (d : ℝ)) = 1 / 2 := by field_simp [hd_pos.ne']
      rw [hκQ]
      split_ifs <;> norm_num
  obtain ⟨C, hC⟩ := optAvgErr_attained W n M hMpos
  rw [← hC]
  let n' : ℕ := n - 1
  have hn_eq : n' + 1 = n := Nat.sub_add_cancel hn1
  let splitLast : (Fin n → Option (Fin d)) ≃ (Fin n' → Option (Fin d)) × Option (Fin d) :=
    { toFun := fun y => (fun i => y ⟨i.1, by omega⟩, y ⟨n', by omega⟩)
      invFun := fun p t => if h : t.1 < n' then p.1 ⟨t.1, h⟩ else p.2
      left_inv := fun y => by
        funext t; dsimp only; split_ifs with h
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨y', a⟩ => by
        apply Prod.ext
        · funext i; simp [i.2]
        · simp }
  let lastErr : Fin M → (Fin n' → Option (Fin d)) → ℝ := fun m y' =>
    ∑ a : Option (Fin d),
      if C.dec (splitLast.symm (y', a)) = m then 0
      else W.prob (C.enc.encode ⟨n', by omega⟩ m y') a
  have hlastErr_nn : ∀ m y', 0 ≤ lastErr m y' := fun m y' =>
    Finset.sum_nonneg fun a _ => by split_ifs <;> [exact le_rfl; exact W.nonneg _ _]
  have hcond_split : ∀ m : Fin M,
      condErr W C m = ∑ y' : Fin n' → Option (Fin d),
        prefixProb W C.enc m n' (by omega) y' * lastErr m y' := by
    intro m
    unfold condErr
    rw [← Equiv.sum_comp splitLast.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y' _ => ?_
    dsimp only [lastErr]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpath : pathProb W C.enc m (splitLast.symm (y', a)) =
        prefixProb W C.enc m n' (by omega) y' * W.prob (C.enc.encode ⟨n', by omega⟩ m y') a := by
      let y := splitLast.symm (y', a)
      let eLast : Fin (n' + 1) ≃ Fin n := finCongr hn_eq
      unfold pathProb prefixProb
      rw [← Equiv.prod_comp eLast, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun s _ => ?_
        have hidx : eLast s.castSucc = ⟨s.1, lt_of_lt_of_le s.2 (by omega)⟩ := Fin.ext rfl
        change W.prob (C.enc.encode (eLast s.castSucc) m (prefixOf y (eLast s.castSucc)))
          (y (eLast s.castSucc)) = _
        rw [hidx]
        have hys : y ⟨s.1, lt_of_lt_of_le s.2 (by omega)⟩ = y' s := by simp [y, splitLast, s.2]
        have hpref : prefixOf y ⟨s.1, lt_of_lt_of_le s.2 (by omega)⟩ =
            fun u => y' ⟨u.1, lt_trans u.2 s.2⟩ := by
          funext u; simp [prefixOf, y, splitLast, lt_trans u.2 s.2]
        rw [hys, hpref]
      · have hidx : eLast (Fin.last n') = ⟨n', by omega⟩ := Fin.ext rfl
        change W.prob (C.enc.encode (eLast (Fin.last n')) m (prefixOf y (eLast (Fin.last n'))))
          (y (eLast (Fin.last n'))) = _
        rw [hidx]
        have hya : y ⟨n', by omega⟩ = a := by simp [y, splitLast]
        have hpref : prefixOf y ⟨n', by omega⟩ = y' := by
          funext u; simp [prefixOf, y, splitLast, u.2]
        rw [hya, hpref]
    rw [hpath]
    split_ifs <;> ring
  have hpref_W_ge : ∀ (m : Fin M) (y' : Fin n' → Option (Fin d)),
      ε ^ n' * prefixProb V C.enc m n' (by omega) y' ≤ prefixProb W C.enc m n' (by omega) y' := by
    intro m y'
    unfold prefixProb
    have hpow : ε ^ n' = ∏ _s : Fin n', ε := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    exact prod_le_prod_nn Finset.univ _ _ (fun s _ => mul_nonneg hε0.le (V.nonneg _ _))
      (fun s _ => hεV_le_W _ _)
  have hpref_V_le : ∀ (m : Fin M) (y' : Fin n' → Option (Fin d)),
      prefixProb V C.enc m n' (by omega) y' ≤ κ ^ n' * ∏ s : Fin n', Q (y' s) := by
    intro m y'
    unfold prefixProb
    have hpow : κ ^ n' = ∏ _s : Fin n', κ := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    exact prod_le_prod_nn Finset.univ _ _ (fun s _ => V.nonneg _ _) (fun s _ => hV_le_κQ _ _)
  let G : (Fin n' → Option (Fin d)) → Finset (Fin M) :=
    fun y' => Finset.univ.filter (fun m : Fin M => lastErr m y' < w₀ / 2)
  have hG_card : ∀ y' : Fin n' → Option (Fin d), (G y').card ≤ (d - 1) / 2 := by
    intro y'
    let encLast : Fin M → Bool × Fin d := fun m => C.enc.encode ⟨n', by omega⟩ m y'
    have hdisj : ∀ m₁ ∈ G y', ∀ m₂ ∈ G y', m₁ ≠ m₂ →
        Disjoint (W.supp (encLast m₁)) (W.supp (encLast m₂)) := by
      intro m₁ hm₁ m₂ hm₂ hne
      rw [disjoint_supp_iff_not_common]
      rintro ⟨a, ha1, ha2⟩
      have h1 : lastErr m₁ y' < w₀ / 2 := (Finset.mem_filter.mp hm₁).2
      have h2 : lastErr m₂ y' < w₀ / 2 := (Finset.mem_filter.mp hm₂).2
      by_cases hdec : C.dec (splitLast.symm (y', a)) = m₁
      · have hne2 : C.dec (splitLast.symm (y', a)) ≠ m₂ := fun h => hne (hdec.symm.trans h)
        have hge : w₀ ≤ lastErr m₂ y' := by
          refine (hw₀_le _ _ ha2).trans ?_
          have hsingle := Finset.single_le_sum
            (f := fun a' => if C.dec (splitLast.symm (y', a')) = m₂ then 0 else W.prob (encLast m₂) a')
            (fun a' _ => by split_ifs <;> [exact le_rfl; exact W.nonneg _ _]) (Finset.mem_univ a)
          simp only [hne2, ↓reduceIte] at hsingle
          exact hsingle
        linarith
      · have hge : w₀ ≤ lastErr m₁ y' := by
          refine (hw₀_le _ _ ha1).trans ?_
          have hsingle := Finset.single_le_sum
            (f := fun a' => if C.dec (splitLast.symm (y', a')) = m₁ then 0 else W.prob (encLast m₁) a')
            (fun a' _ => by split_ifs <;> [exact le_rfl; exact W.nonneg _ _]) (Finset.mem_univ a)
          simp only [hdec, ↓reduceIte] at hsingle
          exact hsingle
        linarith
    have hinj : Set.InjOn encLast (G y') := by
      intro m₁ hm₁ m₂ hm₂ heq
      by_contra hne
      exact ne_of_disjoint_supp W (hdisj m₁ hm₁ m₂ hm₂ hne) heq
    have himg_disj : ∀ x₁ ∈ (G y').image encLast, ∀ x₂ ∈ (G y').image encLast, x₁ ≠ x₂ →
        Disjoint (W.supp x₁) (W.supp x₂) := by
      intro x₁ hx₁ x₂ hx₂ hne
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hx₂
      exact hdisj m₁ hm₁ m₂ hm₂ (fun h => hne (by rw [h]))
    calc (G y').card = ((G y').image encLast).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ disjointSupportCount W := card_le_disjointSupportCount W _ himg_disj
      _ = (d - 1) / 2 := oddCycleDMC_disjointSupportCount hd h5 hε0 hε1
  have hsum_V_one : ∀ m : Fin M,
      ∑ y' : Fin n' → Option (Fin d), prefixProb V C.enc m n' (by omega) y' = 1 := by
    intro m
    exact causal_kernel_sum_one n' (fun _ => V.prob) (fun _ => V.row_sum)
      (fun s pref => C.enc.encode ⟨s.1, lt_of_lt_of_le s.2 (by omega)⟩ m pref)
  have hsum_good_le : (∑ y' : Fin n' → Option (Fin d),
      ∑ m ∈ G y', prefixProb V C.enc m n' (by omega) y') ≤
      (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n' := by
    calc ∑ y' : Fin n' → Option (Fin d), ∑ m ∈ G y', prefixProb V C.enc m n' (by omega) y'
        ≤ ∑ y' : Fin n' → Option (Fin d), ∑ _m ∈ G y', (κ ^ n' * ∏ s : Fin n', Q (y' s)) :=
          Finset.sum_le_sum fun y' _ => Finset.sum_le_sum fun m _ => hpref_V_le m y'
      _ = ∑ y' : Fin n' → Option (Fin d), ((G y').card : ℝ) * (κ ^ n' * ∏ s : Fin n', Q (y' s)) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y' : Fin n' → Option (Fin d),
            (((d - 1) / 2 : ℕ) : ℝ) * (κ ^ n' * ∏ s : Fin n', Q (y' s)) := by
          refine Finset.sum_le_sum fun y' _ =>
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hG_card y'))
              (mul_nonneg (pow_nonneg hκ_pos.le n') (Finset.prod_nonneg fun s _ => hQ_nn (y' s)))
      _ = (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n' * ∑ y' : Fin n' → Option (Fin d), ∏ s : Fin n', Q (y' s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => by ring
      _ = (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n' := by
          rw [← Fintype.prod_sum]
          simp [hQ_sum]
  have hsum_err_ge : ε ^ n' * (w₀ / 2) * ((M : ℝ) - (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n') ≤
      ∑ m : Fin M, condErr W C m := by
    simp_rw [hcond_split]
    rw [Finset.sum_comm]
    have hstep1 : ∑ y' : Fin n' → Option (Fin d), ∑ m : Fin M,
        ε ^ n' * prefixProb V C.enc m n' (by omega) y' * lastErr m y' ≤
        ∑ y' : Fin n' → Option (Fin d), ∑ m : Fin M,
        prefixProb W C.enc m n' (by omega) y' * lastErr m y' :=
      Finset.sum_le_sum fun y' _ => Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_right (hpref_W_ge m y') (hlastErr_nn m y')
    have hstep2 : ∑ y' : Fin n' → Option (Fin d), ∑ m ∈ Finset.univ \ G y',
        ε ^ n' * (w₀ / 2) * prefixProb V C.enc m n' (by omega) y' ≤
        ∑ y' : Fin n' → Option (Fin d), ∑ m : Fin M,
        ε ^ n' * prefixProb V C.enc m n' (by omega) y' * lastErr m y' := by
      refine Finset.sum_le_sum fun y' _ => ?_
      calc ∑ m ∈ Finset.univ \ G y', ε ^ n' * (w₀ / 2) * prefixProb V C.enc m n' (by omega) y'
          ≤ ∑ m ∈ Finset.univ \ G y', ε ^ n' * prefixProb V C.enc m n' (by omega) y' * lastErr m y' := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hnot : m ∉ G y' := (Finset.mem_sdiff.mp hm).2
            have hge : w₀ / 2 ≤ lastErr m y' := by
              dsimp only [G] at hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
              exact hnot
            have hnn : 0 ≤ ε ^ n' * prefixProb V C.enc m n' (by omega) y' :=
              mul_nonneg (pow_nonneg hε0.le n') (prefixProb_nonneg V C.enc m n' _ y')
            have hmul := mul_le_mul_of_nonneg_left hge hnn
            linarith
        _ ≤ ∑ m : Fin M, ε ^ n' * prefixProb V C.enc m n' (by omega) y' * lastErr m y' :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ =>
              mul_nonneg (mul_nonneg (pow_nonneg hε0.le n') (prefixProb_nonneg V C.enc m n' _ y'))
                (hlastErr_nn m y')
    have hstep3 : (∑ y' : Fin n' → Option (Fin d), ∑ m ∈ Finset.univ \ G y',
        ε ^ n' * (w₀ / 2) * prefixProb V C.enc m n' (by omega) y') =
        ε ^ n' * (w₀ / 2) * ((M : ℝ) -
          ∑ y' : Fin n' → Option (Fin d), ∑ m ∈ G y', prefixProb V C.enc m n' (by omega) y') := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have hdiff : ∀ y' : Fin n' → Option (Fin d),
          (∑ m ∈ Finset.univ \ G y', prefixProb V C.enc m n' (by omega) y') =
          (∑ m : Fin M, prefixProb V C.enc m n' (by omega) y') -
          (∑ m ∈ G y', prefixProb V C.enc m n' (by omega) y') := by
        intro y'
        have h := Finset.sum_sdiff (f := fun m : Fin M => prefixProb V C.enc m n' (by omega) y')
          (Finset.subset_univ (G y'))
        linarith
      simp_rw [hdiff, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp [hsum_V_one]
    have hstep4 : ε ^ n' * (w₀ / 2) * ((M : ℝ) - (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n') ≤
        ε ^ n' * (w₀ / 2) * ((M : ℝ) -
          ∑ y' : Fin n' → Option (Fin d), ∑ m ∈ G y', prefixProb V C.enc m n' (by omega) y') :=
      mul_le_mul_of_nonneg_left (by linarith [hsum_good_le]) (by positivity)
    linarith
  have hM_ge_pow : κ ^ n ≤ (M : ℝ) := by
    have hR0 : R0 W = Real.log κ := oddCycleDMC_R0 hd h5 hε0 hε1
    have h1 : Real.exp ((n : ℝ) * R0 W) = κ ^ n := by
      rw [hR0, Real.exp_nat_mul, Real.exp_log hκ_pos]
    rw [← h1]
    exact Nat.le_ceil _
  have hratio : (1 : ℝ) / (d : ℝ) ≤ 1 - (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n' / (M : ℝ) := by
    have hd_odd : 2 * ((d - 1) / 2) = d - 1 := by
      obtain ⟨m, rfl⟩ := hd; omega
    have hr_cast : (((d - 1) / 2 : ℕ) : ℝ) = ((d : ℝ) - 1) / 2 := by
      have h1 : (2 : ℝ) * (((d - 1) / 2 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        have h2 : ((2 * ((d - 1) / 2) : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd_odd
        rw [Nat.cast_sub (by omega : 1 ≤ d)] at h2
        push_cast at h2 ⊢
        exact h2
      linarith
    have hle_div : (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n' / (M : ℝ) ≤ (((d - 1) / 2 : ℕ) : ℝ) / κ := by
      rw [div_le_div_iff₀ hMR_pos hκ_pos]
      have hpow_n : κ ^ n' * κ = κ ^ n := by rw [← pow_succ, hn_eq]
      calc (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n' * κ
          = (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n := by rw [mul_assoc, hpow_n]
        _ ≤ (((d - 1) / 2 : ℕ) : ℝ) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_ge_pow (Nat.cast_nonneg _)
    have hsimp : (((d - 1) / 2 : ℕ) : ℝ) / κ = ((d : ℝ) - 1) / (d : ℝ) := by
      rw [hr_cast]; dsimp only [κ]; field_simp [hd_pos.ne']
    have h1sub : 1 - ((d : ℝ) - 1) / (d : ℝ) = 1 / (d : ℝ) := by
      field_simp [hd_pos.ne']; ring
    linarith
  unfold avgErr
  have hdiv := div_le_div_of_nonneg_right hsum_err_ge hMR_pos.le
  have hlhs_eq : ε ^ n' * (w₀ / 2) * ((M : ℝ) - (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n') / (M : ℝ) =
      ε ^ n' * (w₀ / 2) * (1 - (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n' / (M : ℝ)) := by
    field_simp [hMR_pos.ne']
  have hfinal : (w₀ / (2 * (d : ℝ))) * ε ^ n' ≤
      ε ^ n' * (w₀ / 2) * (1 - (((d - 1) / 2 : ℕ) : ℝ) * κ ^ n' / (M : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hratio (show 0 ≤ ε ^ n' * (w₀ / 2) by positivity)
    have h2 : ε ^ n' * (w₀ / 2) * (1 / (d : ℝ)) = (w₀ / (2 * (d : ℝ))) * ε ^ n' := by ring
    linarith
  linarith

/-! ### 7. Exact Critical Jump Assembly & Explicit `d = 5, ε = 1 / 32` Instantiation -/

/-- **Exact critical jump theorem (`CR`)**: for every odd `d ≥ 5` and `0 < ε < 1`,
    both `expAvReal` and `expMaxReal` (and `ENNReal` `expAv`, `expMax`) at `M_n = ⌈exp(n R₀)⌉`
    converge to `-log ε`, which is strictly greater than the right-limit `spherePackingReal W (R0 W) = (-log ε) / (d / 2)`. -/
theorem oddCycleDMC_critical_jump {d : ℕ} [Nonempty (Fin d)] (hd : Odd d) (h5 : 5 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let W := oddCycleDMC d hd h5 ε hε0 hε1
    Tendsto (fun n : ℕ => expAvReal W n (exactMsgCount n (R0 W))) atTop (nhds (-Real.log ε)) ∧
    Tendsto (fun n : ℕ => expMaxReal W n (exactMsgCount n (R0 W))) atTop (nhds (-Real.log ε)) ∧
    Tendsto (fun n : ℕ => expAv W n (exactMsgCount n (R0 W))) atTop (nhds (ENNReal.ofReal (-Real.log ε))) ∧
    Tendsto (fun n : ℕ => expMax W n (exactMsgCount n (R0 W))) atTop (nhds (ENNReal.ofReal (-Real.log ε))) ∧
    spherePackingReal W (R0 W) = (-Real.log ε) / ((d : ℝ) / 2) ∧
    spherePackingReal W (R0 W) < -Real.log ε := by
  let W := oddCycleDMC d hd h5 ε hε0 hε1
  let D : ℝ := -Real.log ε
  have hD_pos : 0 < D := neg_pos.mpr (Real.log_neg hε0 hε1)
  let c₀ : ℝ := min (ε / 2) (1 - ε) / (2 * (d : ℝ))
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    exact div_pos (lt_min (by linarith) (by linarith)) (by positivity)
  have hbounds : ∀ n : ℕ, 5 ≤ n →
      ((n - 4 : ℕ) : ℝ) / (n : ℝ) * D ≤ expMaxReal W n (exactMsgCount n (R0 W)) ∧
      expMaxReal W n (exactMsgCount n (R0 W)) ≤ expAvReal W n (exactMsgCount n (R0 W)) ∧
      expAvReal W n (exactMsgCount n (R0 W)) ≤
        ((n - 1 : ℕ) : ℝ) / (n : ℝ) * D - Real.log c₀ / (n : ℝ) := by
    intro n hn5
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMpos : 0 < exactMsgCount n (R0 W) := exactMsgCount_pos n (R0 W)
    have hl := oddCycleDMC_optAvgErr_ge hd h5 hε0 hε1 (by omega : 1 ≤ n)
    have hm := optAvgErr_le_optMaxErr W n (exactMsgCount n (R0 W)) hMpos
    have hu := oddCycleDMC_optMaxErr_le hd h5 hε0 hε1 hn5
    have hpos_avg : 0 < optAvgErr W n (exactMsgCount n (R0 W)) :=
      lt_of_lt_of_le (mul_pos hc₀_pos (pow_pos hε0 _)) hl
    have hexp := RateChecks.Scale.endpoint_exponents (n - 1) (n - 4) hε0 hc₀_pos hl hm hu
    refine ⟨?_, expMaxReal_le_expAvReal W hMpos hpos_avg, ?_⟩
    · have h1 := div_le_div_of_nonneg_right hexp.1 hn_pos.le
      unfold expMaxReal
      have hrew1 : ((n - 4 : ℕ) : ℝ) * D / (n : ℝ) = ((n - 4 : ℕ) : ℝ) / (n : ℝ) * D := by ring
      have hrew2 : -Real.log (optMaxErr W n (exactMsgCount n (R0 W))) / (n : ℝ) =
          -(1 / (n : ℝ)) * Real.log (optMaxErr W n (exactMsgCount n (R0 W))) := by ring
      linarith
    · have h1 := div_le_div_of_nonneg_right hexp.2 hn_pos.le
      unfold expAvReal
      have hrew1 : (((n - 1 : ℕ) : ℝ) * D - Real.log c₀) / (n : ℝ) =
          ((n - 1 : ℕ) : ℝ) / (n : ℝ) * D - Real.log c₀ / (n : ℝ) := by ring
      have hrew2 : -Real.log (optAvgErr W n (exactMsgCount n (R0 W))) / (n : ℝ) =
          -(1 / (n : ℝ)) * Real.log (optAvgErr W n (exactMsgCount n (R0 W))) := by ring
      linarith
  have hsub_tendsto : ∀ k : ℕ, Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    intro k
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : k ≤ n), sub_div, div_self hn0]
  have hlo : Tendsto (fun n : ℕ => ((n - 4 : ℕ) : ℝ) / (n : ℝ) * D) atTop (nhds D) := by
    simpa using (hsub_tendsto 4).mul_const D
  have hhi : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ) * D - Real.log c₀ / (n : ℝ))
      atTop (nhds D) := by
    simpa using ((hsub_tendsto 1).mul_const D).sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have htend_av : Tendsto (fun n : ℕ => expAvReal W n (exactMsgCount n (R0 W))) atTop (nhds D) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (by filter_upwards [eventually_ge_atTop 5] with n hn; exact (hbounds n hn).1.trans (hbounds n hn).2.1)
      (by filter_upwards [eventually_ge_atTop 5] with n hn; exact (hbounds n hn).2.2)
  have htend_max : Tendsto (fun n : ℕ => expMaxReal W n (exactMsgCount n (R0 W))) atTop (nhds D) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (by filter_upwards [eventually_ge_atTop 5] with n hn; exact (hbounds n hn).1)
      (by filter_upwards [eventually_ge_atTop 5] with n hn; exact (hbounds n hn).2.1.trans (hbounds n hn).2.2)
  have htend_avE : Tendsto (fun n : ℕ => expAv W n (exactMsgCount n (R0 W))) atTop (nhds (ENNReal.ofReal D)) := by
    refine ((ENNReal.continuous_ofReal.tendsto D).comp htend_av).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hl := oddCycleDMC_optAvgErr_ge hd h5 hε0 hε1 hn
    have hpos : 0 < optAvgErr W n (exactMsgCount n (R0 W)) :=
      lt_of_lt_of_le (mul_pos hc₀_pos (pow_pos hε0 _)) hl
    exact (expAv_eq_ofReal W hpos).symm
  have htend_maxE : Tendsto (fun n : ℕ => expMax W n (exactMsgCount n (R0 W))) atTop (nhds (ENNReal.ofReal D)) := by
    refine ((ENNReal.continuous_ofReal.tendsto D).comp htend_max).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hl := oddCycleDMC_optAvgErr_ge hd h5 hε0 hε1 hn
    have hpos_avg : 0 < optAvgErr W n (exactMsgCount n (R0 W)) :=
      lt_of_lt_of_le (mul_pos hc₀_pos (pow_pos hε0 _)) hl
    have hpos_max : 0 < optMaxErr W n (exactMsgCount n (R0 W)) :=
      lt_of_lt_of_le hpos_avg (optAvgErr_le_optMaxErr W n _ (exactMsgCount_pos n (R0 W)))
    exact (expMax_eq_ofReal W hpos_max).symm
  have hsp : spherePackingReal W (R0 W) = D / ((d : ℝ) / 2) :=
    oddCycleDMC_spherePackingReal_R0 hd h5 hε0 hε1
  have hstrict : spherePackingReal W (R0 W) < D := by
    rw [hsp]
    have hκ_gt1 : (1 : ℝ) < (d : ℝ) / 2 := by
      have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
      linarith
    exact RateChecks.Scale.jump_strict hD_pos hκ_gt1
  exact ⟨htend_av, htend_max, htend_avE, htend_maxE, hsp, hstrict⟩

/-- Explicit duplicated 5-cycle instance with `d = 5, ε = 1 / 32`. -/
noncomputable def oddCycleFive : DMC (Bool × Fin 5) (Option (Fin 5)) :=
  oddCycleDMC 5 ⟨2, rfl⟩ (by norm_num) (1 / 32) (by norm_num) (by norm_num)

/-- Concrete `d = 5, ε = 1 / 32` critical jump:
    `R₀ = log(5/2)`, exact critical exponent `log 32`, right limit `log 4`, `log 4 < log 32`. -/
theorem oddCycleFive_jump :
    disjointSupportCount oddCycleFive = 2 ∧
    kappa oddCycleFive = 5 / 2 ∧
    R0 oddCycleFive = Real.log (5 / 2) ∧
    spherePackingReal oddCycleFive (R0 oddCycleFive) = Real.log 4 ∧
    Tendsto (fun n : ℕ => expAvReal oddCycleFive n (exactMsgCount n (R0 oddCycleFive)))
      atTop (nhds (Real.log 32)) ∧
    Tendsto (fun n : ℕ => expMaxReal oddCycleFive n (exactMsgCount n (R0 oddCycleFive)))
      atTop (nhds (Real.log 32)) ∧
    Real.log 4 < Real.log 32 := by
  have hjump := oddCycleDMC_critical_jump (d := 5) ⟨2, rfl⟩ (by norm_num)
    (ε := (1 / 32 : ℝ)) (by norm_num) (by norm_num)
  have hlog32 : -Real.log (1 / 32 : ℝ) = Real.log 32 := by
    rw [one_div, Real.log_inv, neg_neg]
  have hlog4 : Real.log 32 / ((5 : ℝ) / 2) = Real.log 4 := by
    have h32 : (32 : ℝ) = 2 ^ (5 : ℕ) := by norm_num
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h32, h4, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hr : disjointSupportCount oddCycleFive = 2 := by
    simpa [oddCycleFive] using
      oddCycleDMC_disjointSupportCount (d := 5) ⟨2, rfl⟩ (by norm_num) (ε := (1 / 32 : ℝ))
        (by norm_num) (by norm_num)
  have hκ : kappa oddCycleFive = 5 / 2 := by
    simpa [oddCycleFive] using
      oddCycleDMC_kappa (d := 5) ⟨2, rfl⟩ (by norm_num) (ε := (1 / 32 : ℝ))
        (by norm_num) (by norm_num)
  have hR0 : R0 oddCycleFive = Real.log (5 / 2) := by
    simpa [oddCycleFive] using
      oddCycleDMC_R0 (d := 5) ⟨2, rfl⟩ (by norm_num) (ε := (1 / 32 : ℝ))
        (by norm_num) (by norm_num)
  have hsp : spherePackingReal oddCycleFive (R0 oddCycleFive) = Real.log 4 := by
    have h := hjump.2.2.2.2.1
    change spherePackingReal oddCycleFive (R0 oddCycleFive) =
      -Real.log (1 / 32 : ℝ) / ((5 : ℝ) / 2) at h
    rw [h, hlog32, hlog4]
  have hav : Tendsto (fun n : ℕ => expAvReal oddCycleFive n (exactMsgCount n (R0 oddCycleFive)))
      atTop (nhds (Real.log 32)) := by
    rw [← hlog32]; exact hjump.1
  have hmax : Tendsto (fun n : ℕ => expMaxReal oddCycleFive n (exactMsgCount n (R0 oddCycleFive)))
      atTop (nhds (Real.log 32)) := by
    rw [← hlog32]; exact hjump.2.1
  have hlt : Real.log 4 < Real.log 32 := by
    have h := hjump.2.2.2.2.2
    change spherePackingReal oddCycleFive (R0 oddCycleFive) < -Real.log (1 / 32 : ℝ) at h
    rw [hsp, hlog32] at h
    exact h
  exact ⟨hr, hκ, hR0, hsp, hav, hmax, hlt⟩

end FeedbackDMC.TrackC
