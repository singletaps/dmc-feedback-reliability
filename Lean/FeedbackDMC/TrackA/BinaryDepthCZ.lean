module

public import FeedbackDMC.TrackA.LayersCY
public import RateChecks.RecordDepth

/-!
# Binary Channels Need Arbitrarily Many Layers (CZ)

Formalizes G18 Theorem CZ: for EVERY capacity cutoff `K ≥ 3`, constructs an explicit
strictly positive `2 × 2` asymmetric binary DMC `czChannel K hK : DMC (Fin 2) (Fin 2)`
for which `E^{[K]}(R)` strictly exceeds `E^{[K+1]}(R) ≥ E_W(R)` by at least `Δ / 2 > 0`
on the explicit positive-length low-rate interval `[0, min(Δ / 4, Δ^2 / (32 L^2))]`:
1. `czChannel`, `czChannel_isStrictlyPositive`, `czChannel_L_eq`, `Delta_cz`, `Delta_cz_pos`,
   `R_max_cz`, `R_max_cz_pos`.
2. Chernoff curve `czC`, symmetrized envelope `czCMax`, tent approximation
   (`abs_czC_sub_tent_le_log2`), strict concavity, peak localization in `(1/K, 1/(K-1))`,
   grid-gap bound `H_j ≤ B - Δ` (CZ Eq. (2)), and `C(t) = c(t)` on `[0, 1/2]`.
3. Fixed-message game evaluation: `B_msg W (K - 1) = B` (via closed-form penalized
   log-sum-exp potential `U_pen` + weighted AM-GM + `lse_taylor_upper`) and
   `B_msg W K ≤ H_j` (via 1D IVT separation `binary_kl_pair_feasible` replacing
   Hahn-Banach + two-phase switching strategy).
4. Main separation theorem `binary_arbitrary_depth_CZ` combining CY §2, CX Eq. (2),
   and `RateChecks.Records.depth_rate`.
-/

@[expose] public section

namespace FeedbackDMC.TrackA

open Finset BigOperators Filter Topology

/-! ### 1. Explicit `2 × 2` Asymmetric Binary Channel Family (CZ §1) -/

/-- Parameter `N(K) = 100 * (K - 1)^2` for the CZ binary channel family. -/
def czN (K : ℕ) : ℕ := 100 * (K - 1) ^ 2

/-- Parameter `A(K) = (K - 1) - 1 / 2` for the CZ binary channel family. -/
noncomputable def czA (K : ℕ) : ℝ := ((K - 1 : ℕ) : ℝ) - 1 / 2

/-- Explicit `P(0) = 2^{-N A}` entry of `czChannel K`. -/
noncomputable def czP0 (K : ℕ) : ℝ := (2 : ℝ) ^ (-(czN K : ℝ) * czA K)

/-- Explicit `Q(1) = 2^{-N}` entry of `czChannel K`. -/
noncomputable def czQ1 (K : ℕ) : ℝ := (2 : ℝ) ^ (-(czN K : ℝ))

/-- Explicit separation gap `Δ(K) = (N / (m * (2 m + 1)) - 2) * ln 2` (CZ §1). -/
noncomputable def Delta_cz (K : ℕ) : ℝ :=
  ((czN K : ℝ) * RateChecks.Records.gap ((K - 1 : ℕ) : ℝ) - 2) * Real.log 2

/-- Explicit positive-length rate interval upper endpoint `min(Δ/4, Δ^2 / (32 L^2))` (CZ Eq. (1)). -/
noncomputable def R_max_cz (K : ℕ) : ℝ :=
  min (Delta_cz K / 4) (Delta_cz K ^ 2 / (32 * ((czN K : ℝ) * czA K * Real.log 2) ^ 2))

lemma cz_params_order {K : ℕ} (hK : 3 ≤ K) :
    0 < czP0 K ∧ czP0 K < czQ1 K ∧ czQ1 K < 1 / 2 := by
  have hm : (2 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ K - 1 by omega)
  have hN : (400 : ℝ) ≤ (czN K : ℝ) := by
    unfold czN
    have hNat : 400 ≤ 100 * (K - 1) ^ 2 := by
      have hmN : 2 ≤ K - 1 := by omega
      nlinarith
    exact_mod_cast hNat
  have hA : (3 / 2 : ℝ) ≤ czA K := by unfold czA; linarith
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_, ?_⟩
  · unfold czP0 czQ1
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by nlinarith)
  · unfold czQ1
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [hhalf]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)

/-- Explicit strictly positive `2 × 2` asymmetric binary DMC for capacity `K ≥ 3` (CZ §1):
    row `0` is `P = (2^{-NA}, 1 - 2^{-NA})`, row `1` is `Q = (1 - 2^{-N}, 2^{-N})`. -/
noncomputable def czChannel (K : ℕ) (hK : 3 ≤ K) : DMC (Fin 2) (Fin 2) where
  prob x y :=
    if x = 0 then (if y = 0 then czP0 K else 1 - czP0 K)
    else (if y = 0 then 1 - czQ1 K else czQ1 K)
  nonneg x y := by
    have ⟨hp0, hpq, hq1⟩ := cz_params_order hK
    split_ifs <;> linarith
  row_sum x := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [Fin.sum_univ_two]
    by_cases hx : x = 0 <;> simp only [hx, ↓reduceIte, h10] <;> ring

lemma czChannel_isStrictlyPositive (K : ℕ) (hK : 3 ≤ K) :
    (czChannel K hK).IsStrictlyPositive := by
  intro x y
  have ⟨hp0, hpq, hq1⟩ := cz_params_order hK
  dsimp [czChannel]
  split_ifs <;> linarith

lemma czChannel_prob_00 (K : ℕ) (hK : 3 ≤ K) : (czChannel K hK).prob 0 0 = czP0 K := by
  simp [czChannel]

lemma czChannel_prob_01 (K : ℕ) (hK : 3 ≤ K) : (czChannel K hK).prob 0 1 = 1 - czP0 K := by
  simp [czChannel]

lemma czChannel_prob_10 (K : ℕ) (hK : 3 ≤ K) : (czChannel K hK).prob 1 0 = 1 - czQ1 K := by
  simp [czChannel]

lemma czChannel_prob_11 (K : ℕ) (hK : 3 ≤ K) : (czChannel K hK).prob 1 1 = czQ1 K := by
  simp [czChannel]

lemma czChannel_minPos_eq (K : ℕ) (hK : 3 ≤ K) : (czChannel K hK).minPos = czP0 K := by
  have ⟨hp0, hpq, hq1⟩ := cz_params_order hK
  apply le_antisymm
  · rw [← czChannel_prob_00 K hK]
    exact (czChannel K hK).minPos_le (czChannel_isStrictlyPositive K hK 0 0)
  · classical
    unfold DMC.minPos
    rw [Finset.le_inf'_iff]
    intro p _
    rcases p with ⟨x, y⟩
    dsimp only [czChannel]
    split_ifs <;> linarith

/-- Exact log-floor `L = N A ln 2 > 0` for `czChannel K hK`. -/
theorem czChannel_L_eq (K : ℕ) (hK : 3 ≤ K) :
    (czChannel K hK).L = (czN K : ℝ) * czA K * Real.log 2 := by
  unfold DMC.L
  rw [czChannel_minPos_eq K hK, czP0, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  ring

lemma czChannel_L_pos (K : ℕ) (hK : 3 ≤ K) : 0 < (czChannel K hK).L := by
  rw [czChannel_L_eq K hK]
  have hN : (0 : ℝ) < (czN K : ℝ) := by
    unfold czN
    have : 0 < 100 * (K - 1) ^ 2 := by
      have hm : 2 ≤ K - 1 := by omega
      positivity
    exact_mod_cast this
  have hA : 0 < czA K := by
    unfold czA
    have hm : (2 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ K - 1 by omega)
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Positivity of `Delta_cz K` for every `K ≥ 3` (via `RateChecks.Records.depth_positive`). -/
theorem Delta_cz_pos (K : ℕ) (hK : 3 ≤ K) : 0 < Delta_cz K := by
  unfold Delta_cz czN
  have hm : (2 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ K - 1 by omega)
  have hpos := RateChecks.Records.depth_positive hm
  have hcast : ((100 * (K - 1) ^ 2 : ℕ) : ℝ) = 100 * ((K - 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  rw [hcast]
  exact mul_pos hpos (Real.log_pos (by norm_num))

/-- Positivity of the explicit separation interval endpoint `R_max_cz K` for every `K ≥ 3`. -/
theorem R_max_cz_pos (K : ℕ) (hK : 3 ≤ K) : 0 < R_max_cz K := by
  unfold R_max_cz
  have hΔ := Delta_cz_pos K hK
  have hL : 0 < (czN K : ℝ) * czA K * Real.log 2 := by
    rw [← czChannel_L_eq K hK]; exact czChannel_L_pos K hK
  exact lt_min (by positivity) (by positivity)

/-! ### 2. Chernoff Curve `czC`, Tent Bound, Strict Concavity, and Symmetry (CZ §2) -/

/-- Chernoff sum `S(t) = P_0^t Q_0^{1-t} + P_1^t Q_1^{1-t}` for `czChannel K`. -/
noncomputable def czS (K : ℕ) (t : ℝ) : ℝ :=
  czP0 K ^ t * (1 - czQ1 K) ^ (1 - t) + (1 - czP0 K) ^ t * czQ1 K ^ (1 - t)

/-- Chernoff curve `c(t) = -ln S(t)` for `czChannel K`. -/
noncomputable def czC (K : ℕ) (t : ℝ) : ℝ := -Real.log (czS K t)

/-- Symmetrized Chernoff curve `C(t) = max(c(t), c(1 - t))`. -/
noncomputable def czCMax (K : ℕ) (t : ℝ) : ℝ := max (czC K t) (czC K (1 - t))

lemma czS_pos {K : ℕ} (hK : 3 ≤ K) (t : ℝ) : 0 < czS K t := by
  have ⟨hp0, hpq, hq1⟩ := cz_params_order hK
  unfold czS
  have h1 : 0 < czP0 K ^ t * (1 - czQ1 K) ^ (1 - t) :=
    mul_pos (Real.rpow_pos_of_pos hp0 t) (Real.rpow_pos_of_pos (by linarith) (1 - t))
  have h2 : 0 < (1 - czP0 K) ^ t * czQ1 K ^ (1 - t) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) t) (Real.rpow_pos_of_pos (by linarith) (1 - t))
  linarith

lemma czC_zero {K : ℕ} : czC K 0 = 0 := by
  unfold czC czS; simp

lemma czC_one {K : ℕ} : czC K 1 = 0 := by
  unfold czC czS; simp

/-- Tent approximation: `|czC K t - N * ln 2 * tent (K - 1) t| ≤ ln 2` for `t ∈ [0, 1]`. -/
lemma abs_czC_sub_tent_le_log2 {K : ℕ} (hK : 3 ≤ K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |czC K t - (czN K : ℝ) * Real.log 2 * RateChecks.Records.tent ((K - 1 : ℕ) : ℝ) t| ≤ Real.log 2 := by
  have ⟨hp0, hpq, hq1⟩ := cz_params_order hK
  have hN_nn : (0 : ℝ) ≤ (czN K : ℝ) := Nat.cast_nonneg _
  have hq0_lo : (1 / 2 : ℝ) ≤ 1 - czQ1 K := by linarith
  have hq0_hi : 1 - czQ1 K ≤ 1 := by linarith
  have hp1_lo : (1 / 2 : ℝ) ≤ 1 - czP0 K := by linarith
  have hp1_hi : 1 - czP0 K ≤ 1 := by linarith
  have hfac0_lo : (1 / 2 : ℝ) ≤ (1 - czQ1 K) ^ (1 - t) := by
    have h1 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - t) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (by linarith [ht.1] : 1 - t ≤ 1)
    exact h1.trans (Real.rpow_le_rpow (by norm_num) hq0_lo (by linarith [ht.2]))
  have hfac0_hi : (1 - czQ1 K) ^ (1 - t) ≤ 1 :=
    Real.rpow_le_one (by linarith) hq0_hi (by linarith [ht.2])
  have hfac1_lo : (1 / 2 : ℝ) ≤ (1 - czP0 K) ^ t := by
    have h1 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) ht.2
    exact h1.trans (Real.rpow_le_rpow (by norm_num) hp1_lo ht.1)
  have hfac1_hi : (1 - czP0 K) ^ t ≤ 1 :=
    Real.rpow_le_one (by linarith) hp1_hi ht.1
  set M := max (czP0 K ^ t) (czQ1 K ^ (1 - t))
  have hP0t_pos : 0 < czP0 K ^ t := Real.rpow_pos_of_pos hp0 t
  have hQ1t_pos : 0 < czQ1 K ^ (1 - t) := Real.rpow_pos_of_pos (by linarith) (1 - t)
  have hM_pos : 0 < M := lt_of_lt_of_le hP0t_pos (le_max_left _ _)
  have hS_lo : (1 / 2 : ℝ) * M ≤ czS K t := by
    unfold czS
    have h0 : (1 / 2 : ℝ) * czP0 K ^ t ≤ czP0 K ^ t * (1 - czQ1 K) ^ (1 - t) := by nlinarith
    have h1 : (1 / 2 : ℝ) * czQ1 K ^ (1 - t) ≤ (1 - czP0 K) ^ t * czQ1 K ^ (1 - t) := by nlinarith
    have hnn0 : 0 ≤ czP0 K ^ t * (1 - czQ1 K) ^ (1 - t) := by positivity
    have hnn1 : 0 ≤ (1 - czP0 K) ^ t * czQ1 K ^ (1 - t) := by positivity
    dsimp [M]
    rcases le_total (czP0 K ^ t) (czQ1 K ^ (1 - t)) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith
  have hS_hi : czS K t ≤ 2 * M := by
    unfold czS
    have h0 : czP0 K ^ t * (1 - czQ1 K) ^ (1 - t) ≤ czP0 K ^ t := by nlinarith
    have h1 : (1 - czP0 K) ^ t * czQ1 K ^ (1 - t) ≤ czQ1 K ^ (1 - t) := by nlinarith
    have hm0 : czP0 K ^ t ≤ M := le_max_left _ _
    have hm1 : czQ1 K ^ (1 - t) ≤ M := le_max_right _ _
    linarith
  have hM_eq : M = (2 : ℝ) ^ (-(czN K : ℝ) * RateChecks.Records.tent ((K - 1 : ℕ) : ℝ) t) := by
    have h1 : czP0 K ^ t = (2 : ℝ) ^ (-(czN K : ℝ) * (czA K * t)) := by
      unfold czP0; rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h2 : czQ1 K ^ (1 - t) = (2 : ℝ) ^ (-(czN K : ℝ) * (1 - t)) := by
      unfold czQ1; rw [← Real.rpow_mul (by norm_num)]
    dsimp [M]
    rw [h1, h2]
    unfold RateChecks.Records.tent czA
    rcases le_total ((((K - 1 : ℕ) : ℝ) - 1 / 2) * t) (1 - t) with hle | hle
    · rw [min_eq_left hle, max_eq_left]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    · rw [min_eq_right hle, max_eq_right]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hlogM : Real.log M = -(czN K : ℝ) * Real.log 2 * RateChecks.Records.tent ((K - 1 : ℕ) : ℝ) t := by
    rw [hM_eq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]; ring
  have hlog_lo := Real.log_le_log (by positivity : 0 < (1 / 2 : ℝ) * M) hS_lo
  have hlog_hi := Real.log_le_log (czS_pos hK t) hS_hi
  rw [Real.log_mul (by norm_num) hM_pos.ne', one_div, Real.log_inv] at hlog_lo
  rw [Real.log_mul (by norm_num) hM_pos.ne'] at hlog_hi
  unfold czC
  rw [abs_le]
  constructor <;> linarith

/-- Explicit first derivative of `czC K`. -/
noncomputable def czC_deriv (K : ℕ) (t : ℝ) : ℝ :=
  let α₀ := Real.log (czP0 K / (1 - czQ1 K))
  let α₁ := Real.log ((1 - czP0 K) / czQ1 K)
  let T₀ := czP0 K ^ t * (1 - czQ1 K) ^ (1 - t)
  let T₁ := (1 - czP0 K) ^ t * czQ1 K ^ (1 - t);
  -(α₀ * T₀ + α₁ * T₁) / (T₀ + T₁)

lemma czC_hasDerivAt {K : ℕ} (hK : 3 ≤ K) (t : ℝ) :
    HasDerivAt (czC K) (czC_deriv K t) t := by
  have ⟨hp0, hpq, hq1⟩ := cz_params_order hK
  have hq0p : 0 < 1 - czQ1 K := by linarith
  have hp1p : 0 < 1 - czP0 K := by linarith
  have hq1p : 0 < czQ1 K := by linarith
  set α₀ := Real.log (czP0 K / (1 - czQ1 K))
  set α₁ := Real.log ((1 - czP0 K) / czQ1 K)
  have hT0_eq : ∀ s : ℝ, czP0 K ^ s * (1 - czQ1 K) ^ (1 - s) = (1 - czQ1 K) * Real.exp (s * α₀) := by
    intro s
    dsimp [α₀]
    rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hq0p, Real.log_div hp0.ne' hq0p.ne']
    have hmul : (1 - czQ1 K) * Real.exp (s * (Real.log (czP0 K) - Real.log (1 - czQ1 K))) =
        Real.exp (Real.log (1 - czQ1 K)) * Real.exp (s * (Real.log (czP0 K) - Real.log (1 - czQ1 K))) := by
      rw [Real.exp_log hq0p]
    rw [hmul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hT1_eq : ∀ s : ℝ, (1 - czP0 K) ^ s * czQ1 K ^ (1 - s) = czQ1 K * Real.exp (s * α₁) := by
    intro s
    dsimp [α₁]
    rw [Real.rpow_def_of_pos hp1p, Real.rpow_def_of_pos hq1p, Real.log_div hp1p.ne' hq1p.ne']
    have hmul : czQ1 K * Real.exp (s * (Real.log (1 - czP0 K) - Real.log (czQ1 K))) =
        Real.exp (Real.log (czQ1 K)) * Real.exp (s * (Real.log (1 - czP0 K) - Real.log (czQ1 K))) := by
      rw [Real.exp_log hq1p]
    rw [hmul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hS_d : HasDerivAt (czS K)
      (α₀ * (czP0 K ^ t * (1 - czQ1 K) ^ (1 - t)) + α₁ * ((1 - czP0 K) ^ t * czQ1 K ^ (1 - t))) t := by
    have hd0 : HasDerivAt (fun s => (1 - czQ1 K) * Real.exp (s * α₀))
        ((1 - czQ1 K) * (Real.exp (t * α₀) * α₀)) t := by
      have hlin : HasDerivAt (fun s => s * α₀) α₀ t := by simpa using (hasDerivAt_id t).mul_const α₀
      exact hlin.exp.const_mul (1 - czQ1 K)
    have hd1 : HasDerivAt (fun s => czQ1 K * Real.exp (s * α₁))
        (czQ1 K * (Real.exp (t * α₁) * α₁)) t := by
      have hlin : HasDerivAt (fun s => s * α₁) α₁ t := by simpa using (hasDerivAt_id t).mul_const α₁
      exact hlin.exp.const_mul (czQ1 K)
    have hsum := hd0.fun_add hd1
    convert hsum using 1
    · funext s; unfold czS; rw [hT0_eq s, hT1_eq s]
    · rw [hT0_eq t, hT1_eq t]; ring
  have hlog := (hS_d.log (czS_pos hK t).ne').neg
  convert hlog using 1
  · funext y; rfl
  · unfold czC_deriv czS; ring

lemma czC_deriv_strictAnti {K : ℕ} (hK : 3 ≤ K) : StrictAnti (czC_deriv K) := by
  have ⟨hp0, hpq, hq1⟩ := cz_params_order hK
  have hq0p : 0 < 1 - czQ1 K := by linarith
  have hp1p : 0 < 1 - czP0 K := by linarith
  have hq1p : 0 < czQ1 K := by linarith
  set α₀ := Real.log (czP0 K / (1 - czQ1 K))
  set α₁ := Real.log ((1 - czP0 K) / czQ1 K)
  have hα_ne : α₀ ≠ α₁ := by
    have h0 : α₀ < 0 := Real.log_neg (div_pos hp0 hq0p) ((div_lt_one hq0p).mpr (by linarith))
    have h1 : 0 < α₁ := Real.log_pos ((one_lt_div hq1p).mpr (by linarith))
    linarith
  have hd2 : ∀ t : ℝ,
      let T₀ := czP0 K ^ t * (1 - czQ1 K) ^ (1 - t)
      let T₁ := (1 - czP0 K) ^ t * czQ1 K ^ (1 - t)
      HasDerivAt (czC_deriv K) (-(T₀ * T₁ * (α₀ - α₁) ^ 2) / (T₀ + T₁) ^ 2) t := by
    intro t
    have hT0_eq : ∀ s : ℝ, czP0 K ^ s * (1 - czQ1 K) ^ (1 - s) = (1 - czQ1 K) * Real.exp (s * α₀) := by
      intro s
      dsimp [α₀]
      rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hq0p, Real.log_div hp0.ne' hq0p.ne']
      have hmul : (1 - czQ1 K) * Real.exp (s * (Real.log (czP0 K) - Real.log (1 - czQ1 K))) =
          Real.exp (Real.log (1 - czQ1 K)) * Real.exp (s * (Real.log (czP0 K) - Real.log (1 - czQ1 K))) := by
        rw [Real.exp_log hq0p]
      rw [hmul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hT1_eq : ∀ s : ℝ, (1 - czP0 K) ^ s * czQ1 K ^ (1 - s) = czQ1 K * Real.exp (s * α₁) := by
      intro s
      dsimp [α₁]
      rw [Real.rpow_def_of_pos hp1p, Real.rpow_def_of_pos hq1p, Real.log_div hp1p.ne' hq1p.ne']
      have hmul : czQ1 K * Real.exp (s * (Real.log (1 - czP0 K) - Real.log (czQ1 K))) =
          Real.exp (Real.log (czQ1 K)) * Real.exp (s * (Real.log (1 - czP0 K) - Real.log (czQ1 K))) := by
        rw [Real.exp_log hq1p]
      rw [hmul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hdT0 : HasDerivAt (fun s => (1 - czQ1 K) * Real.exp (s * α₀))
        (α₀ * ((1 - czQ1 K) * Real.exp (t * α₀))) t := by
      have hlin : HasDerivAt (fun s => s * α₀) α₀ t := by simpa using (hasDerivAt_id t).mul_const α₀
      have h := hlin.exp.const_mul (1 - czQ1 K)
      refine h.congr_deriv ?_; ring
    have hdT1 : HasDerivAt (fun s => czQ1 K * Real.exp (s * α₁))
        (α₁ * (czQ1 K * Real.exp (t * α₁))) t := by
      have hlin : HasDerivAt (fun s => s * α₁) α₁ t := by simpa using (hasDerivAt_id t).mul_const α₁
      have h := hlin.exp.const_mul (czQ1 K)
      refine h.congr_deriv ?_; ring
    have hdNum : HasDerivAt (fun s => -(α₀ * ((1 - czQ1 K) * Real.exp (s * α₀)) +
        α₁ * (czQ1 K * Real.exp (s * α₁))))
        (-(α₀ * (α₀ * ((1 - czQ1 K) * Real.exp (t * α₀))) +
          α₁ * (α₁ * (czQ1 K * Real.exp (t * α₁))))) t :=
      ((hdT0.const_mul α₀).fun_add (hdT1.const_mul α₁)).neg
    have hdDen : HasDerivAt (fun s => (1 - czQ1 K) * Real.exp (s * α₀) + czQ1 K * Real.exp (s * α₁))
        (α₀ * ((1 - czQ1 K) * Real.exp (t * α₀)) + α₁ * (czQ1 K * Real.exp (t * α₁))) t :=
      hdT0.fun_add hdT1
    have hden_pos : 0 < (1 - czQ1 K) * Real.exp (t * α₀) + czQ1 K * Real.exp (t * α₁) := by
      rw [← hT0_eq t, ← hT1_eq t]; exact czS_pos hK t
    have hq := hdNum.div hdDen hden_pos.ne'
    convert hq using 1
    · funext s
      unfold czC_deriv
      change -(α₀ * (czP0 K ^ s * (1 - czQ1 K) ^ (1 - s)) + α₁ * ((1 - czP0 K) ^ s * czQ1 K ^ (1 - s))) /
          (czP0 K ^ s * (1 - czQ1 K) ^ (1 - s) + (1 - czP0 K) ^ s * czQ1 K ^ (1 - s)) = _
      rw [hT0_eq s, hT1_eq s]; rfl
    · rw [hT0_eq t, hT1_eq t]; ring
  apply strictAnti_of_deriv_neg
  intro t
  rw [(hd2 t).deriv]
  have hT0 : 0 < czP0 K ^ t * (1 - czQ1 K) ^ (1 - t) :=
    mul_pos (Real.rpow_pos_of_pos hp0 t) (Real.rpow_pos_of_pos hq0p (1 - t))
  have hT1 : 0 < (1 - czP0 K) ^ t * czQ1 K ^ (1 - t) :=
    mul_pos (Real.rpow_pos_of_pos hp1p t) (Real.rpow_pos_of_pos hq1p (1 - t))
  have hsq : 0 < (α₀ - α₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hα_ne)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (mul_pos hT0 hT1) hsq))
    (sq_pos_of_pos (add_pos hT0 hT1))

lemma czC_tangent_le {K : ℕ} (hK : 3 ≤ K) (t₀ t : ℝ) :
    czC K t ≤ czC K t₀ + czC_deriv K t₀ * (t - t₀) := by
  let g : ℝ → ℝ := fun s => czC K s - czC K t₀ - czC_deriv K t₀ * (s - t₀)
  have hg_d : ∀ s, HasDerivAt g (czC_deriv K s - czC_deriv K t₀) s := by
    intro s
    have h1 := (czC_hasDerivAt hK s).sub_const (czC K t₀)
    have h2 : HasDerivAt (fun u => czC_deriv K t₀ * (u - t₀)) (czC_deriv K t₀) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (czC_deriv K t₀)
    exact h1.fun_sub h2
  have hanti := czC_deriv_strictAnti hK
  rcases le_total t₀ t with hle | hle
  · have hdec : AntitoneOn g (Set.Icc t₀ t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t)
      · exact (continuous_iff_continuousAt.mpr (fun s => (hg_d s).continuousAt)).continuousOn
      · exact fun s _ => (hg_d s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hg_d s).deriv]
        have hs1 : t₀ ≤ s := (interior_subset hs).1
        linarith [hanti.antitone hs1]
    have h := hdec (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    dsimp [g] at h; linarith
  · have hinc : MonotoneOn g (Set.Icc t t₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t t₀)
      · exact (continuous_iff_continuousAt.mpr (fun s => (hg_d s).continuousAt)).continuousOn
      · exact fun s _ => (hg_d s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hg_d s).deriv]
        have hs2 : s ≤ t₀ := (interior_subset hs).2
        linarith [hanti.antitone hs2]
    have h := hinc (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    dsimp [g] at h; linarith

/-- Helper for CZ §2 symmetry: `(e^{2x} - e^{-2x}) > 4 x` for all `x > 0`. -/
private lemma exp_sub_neg_gt_four_mul {x : ℝ} (hx : 0 < x) :
    4 * x < Real.exp (2 * x) - Real.exp (-(2 * x)) := by
  let f : ℝ → ℝ := fun s => Real.exp (2 * s) - Real.exp (-(2 * s)) - 4 * s
  have hf_d : ∀ s, HasDerivAt f (2 * (Real.exp s - Real.exp (-s)) ^ 2) s := by
    intro s
    have h1 : HasDerivAt (fun u => Real.exp (2 * u)) (Real.exp (2 * s) * 2) s := by
      have hlin : HasDerivAt (fun u => 2 * u) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      exact hlin.exp
    have h2 : HasDerivAt (fun u => Real.exp (-(2 * u))) (Real.exp (-(2 * s)) * (-2)) s := by
      have hi : HasDerivAt (fun u => -(2 * u)) (-2) s := by
        have hlin : HasDerivAt (fun u => (-2 : ℝ) * u) (-2) s := by
          simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
        convert hlin using 1; funext u; ring
      exact hi.exp
    have h3 : HasDerivAt (fun u => 4 * u) 4 s := by simpa using (hasDerivAt_id s).const_mul 4
    have hsub := (h1.fun_sub h2).fun_sub h3
    convert hsub using 1
    have he1 : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(2 * s)) = Real.exp (-s) * Real.exp (-s) := by rw [← Real.exp_add]; congr 1; ring
    have he0 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [he1, he2]; nlinarith [he0]
  have hf_inc : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr (fun s => (hf_d s).continuousAt)).continuousOn
    · intro s hs
      have hsp : 0 < s := by simpa [interior_Ici] using hs
      rw [(hf_d s).deriv]
      have hne : Real.exp s - Real.exp (-s) ≠ 0 := by
        have hlt : Real.exp (-s) < Real.exp s := Real.exp_lt_exp.mpr (by linarith)
        linarith
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero hne)
  have hgt := hf_inc (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  dsimp [f] at hgt
  simp only [mul_zero, neg_zero, Real.exp_zero, sub_self] at hgt
  linarith

/-- CZ §2 symmetry: `czCMax K t = czC K t` for all `t ∈ [0, 1/2]`. -/
lemma czCMax_eq_czC_on_half {K : ℕ} (hK : 3 ≤ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    czCMax K t = czC K t := by
  have ⟨hp0, hpq, hq1⟩ := cz_params_order hK
  have hq0p : 0 < 1 - czQ1 K := by linarith
  have hp1p : 0 < 1 - czP0 K := by linarith
  have hq1p : 0 < czQ1 K := by linarith
  unfold czCMax
  rw [max_eq_left_iff]
  unfold czC
  rw [neg_le_neg_iff]
  apply Real.log_le_log (czS_pos hK t)
  -- Set `σ = 1/2 - t ∈ [0, 1/2]`. Need `czS K (1/2 - σ) ≤ czS K (1/2 + σ)`.
  set σ := 1 / 2 - t
  have hσ0 : 0 ≤ σ := by dsimp [σ]; linarith
  have hσ1 : σ ≤ 1 / 2 := by dsimp [σ]; linarith
  rcases eq_or_lt_of_le hσ0 with hσz | hσp
  · have ht_half : t = 1 / 2 := by dsimp [σ] at hσz; linarith
    rw [ht_half]; norm_num
  · let u : ℝ := Real.log ((1 - czQ1 K) / czP0 K)
    let v : ℝ := Real.log ((1 - czP0 K) / czQ1 K)
    have hv_pos : 0 < v := Real.log_pos ((one_lt_div hq1p).mpr (by linarith))
    have huv : v < u := by
      apply Real.log_lt_log (div_pos hp1p hq1p)
      rw [div_lt_div_iff₀ hq1p hp0]
      nlinarith
    have hu_pos : 0 < u := lt_trans hv_pos huv
    let p : ℝ := Real.sqrt (czP0 K * (1 - czQ1 K))
    let q : ℝ := Real.sqrt ((1 - czP0 K) * czQ1 K)
    have hp_pos : 0 < p := Real.sqrt_pos.mpr (mul_pos hp0 hq0p)
    have hq_pos : 0 < q := Real.sqrt_pos.mpr (mul_pos hp1p hq1p)
    let sh : ℝ → ℝ := fun x => Real.exp x - Real.exp (-x)
    have hsh_pos : ∀ x > 0, 0 < sh x := fun x hx => by
      dsimp [sh]; linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]
    have hdiff_id : ∀ s : ℝ, czS K (1 / 2 - s) - czS K (1 / 2 + s) = p * sh (u * s) - q * sh (v * s) := by
      intro s
      have hr1 : ∀ {a b : ℝ}, 0 < a → 0 < b →
          a ^ (1 / 2 - s) * b ^ (1 / 2 + s) = Real.sqrt (a * b) * Real.exp (s * Real.log (b / a)) := by
        intro a b ha hb
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb,
          Real.rpow_def_of_pos (mul_pos ha hb), Real.log_mul ha.ne' hb.ne',
          Real.log_div hb.ne' ha.ne', ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have hA1 := hr1 hp0 hq0p
      have hA2 : czP0 K ^ (1 / 2 + s) * (1 - czQ1 K) ^ (1 / 2 - s) =
          p * Real.exp (-(u * s)) := by
        have h := hr1 (a := czP0 K) (b := 1 - czQ1 K) hp0 hq0p
        have h' : czP0 K ^ (1 / 2 - (-s)) * (1 - czQ1 K) ^ (1 / 2 + (-s)) =
            Real.sqrt (czP0 K * (1 - czQ1 K)) * Real.exp ((-s) * Real.log ((1 - czQ1 K) / czP0 K)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hq0p,
            Real.rpow_def_of_pos (mul_pos hp0 hq0p), Real.log_mul hp0.ne' hq0p.ne',
            Real.log_div hq0p.ne' hp0.ne', ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        have hs1 : 1 / 2 - (-s) = 1 / 2 + s := by ring
        have hs2 : 1 / 2 + (-s) = 1 / 2 - s := by ring
        rw [hs1, hs2] at h'
        rw [h']; dsimp [p, u]; congr 2; ring
      have hB1 : (1 - czP0 K) ^ (1 / 2 - s) * czQ1 K ^ (1 / 2 + s) =
          q * Real.exp (-(v * s)) := by
        have h := hr1 hp1p hq1p
        rw [h]; dsimp [q, v]
        rw [show Real.log (czQ1 K / (1 - czP0 K)) = -Real.log ((1 - czP0 K) / czQ1 K) by
          rw [← Real.log_inv, inv_div]]
        congr 2; ring
      have hB2 : (1 - czP0 K) ^ (1 / 2 + s) * czQ1 K ^ (1 / 2 - s) =
          q * Real.exp (v * s) := by
        have h' : (1 - czP0 K) ^ (1 / 2 - (-s)) * czQ1 K ^ (1 / 2 + (-s)) =
            Real.sqrt ((1 - czP0 K) * czQ1 K) * Real.exp ((-s) * Real.log (czQ1 K / (1 - czP0 K))) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp1p, Real.rpow_def_of_pos hq1p,
            Real.rpow_def_of_pos (mul_pos hp1p hq1p), Real.log_mul hp1p.ne' hq1p.ne',
            Real.log_div hq1p.ne' hp1p.ne', ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        have hs1 : 1 / 2 - (-s) = 1 / 2 + s := by ring
        have hs2 : 1 / 2 + (-s) = 1 / 2 - s := by ring
        rw [hs1, hs2] at h'
        rw [h']; dsimp [q, v]
        rw [show Real.log (czQ1 K / (1 - czP0 K)) = -Real.log ((1 - czP0 K) / czQ1 K) by
          rw [← Real.log_inv, inv_div]]
        congr 2; ring
      unfold czS
      have h1sub1 : 1 - (1 / 2 - s) = 1 / 2 + s := by ring
      have h1sub2 : 1 - (1 / 2 + s) = 1 / 2 - s := by ring
      rw [h1sub1, h1sub2, hA1, hA2, hB1, hB2]
      dsimp [p, q, u, v, sh]
      rw [mul_comm s (Real.log ((1 - czQ1 K) / czP0 K))]
      ring
    have hat_half : p * sh (u * (1 / 2)) = q * sh (v * (1 / 2)) := by
      have h := hdiff_id (1 / 2)
      have h0 : czS K (1 / 2 - 1 / 2) = 1 := by unfold czS; norm_num
      have h1 : czS K (1 / 2 + 1 / 2) = 1 := by unfold czS; norm_num
      linarith
    -- Prove `x ↦ x * ch x / sh x` is strictly increasing on `(0, ∞)`.
    let ch : ℝ → ℝ := fun x => Real.exp x + Real.exp (-x)
    let ψ : ℝ → ℝ := fun x => x * ch x / sh x
    have hψ_mono : StrictMonoOn ψ (Set.Ioi 0) := by
      have hψ_d : ∀ x > 0, HasDerivAt ψ ((Real.exp (2 * x) - Real.exp (-(2 * x)) - 4 * x) / (sh x) ^ 2) x := by
        intro x hx
        have hsh_d : HasDerivAt sh (ch x) x := by
          have h1 := Real.hasDerivAt_exp x
          have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-x)) x := by
            simpa using (hasDerivAt_neg x).exp
          have h := h1.fun_sub h2
          convert h using 1; dsimp [ch]; ring
        have hch_d : HasDerivAt ch (sh x) x := by
          have h1 := Real.hasDerivAt_exp x
          have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-x)) x := by
            simpa using (hasDerivAt_neg x).exp
          have h := h1.fun_add h2
          refine h.congr_deriv ?_; dsimp [sh]; ring
        have hnum_d : HasDerivAt (fun s => s * ch s) (1 * ch x + x * sh x) x :=
          (hasDerivAt_id x).mul hch_d
        have hq := hnum_d.div hsh_d (hsh_pos x hx).ne'
        convert hq using 1
        dsimp [sh, ch]
        have he1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
        have he0 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [he1, he2]
        congr 1; nlinarith [he0]
      apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
      · exact fun x hx => (hψ_d x hx).continuousAt.continuousWithinAt
      · intro x hx
        have hxp : 0 < x := by simpa [interior_Ioi] using hx
        rw [(hψ_d x hxp).deriv]
        exact div_pos (sub_pos.mpr (exp_sub_neg_gt_four_mul hxp)) (sq_pos_of_pos (hsh_pos x hxp))
    -- Hence `s ↦ sh (u * s) / sh (v * s)` is monotone on `[σ, 1/2]`.
    let r : ℝ → ℝ := fun s => sh (u * s) / sh (v * s)
    have hr_mono : MonotoneOn r (Set.Icc σ (1 / 2)) := by
      have hr_d : ∀ s > 0, HasDerivAt r
          ((u * ch (u * s) * sh (v * s) - v * sh (u * s) * ch (v * s)) / (sh (v * s)) ^ 2) s := by
        intro s hs
        have hsh_d : ∀ a : ℝ, HasDerivAt (fun w => sh (a * w)) (a * ch (a * s)) s := by
          intro a
          have h1 : HasDerivAt (fun w => Real.exp (a * w)) (Real.exp (a * s) * a) s := by
            have hlin : HasDerivAt (fun w => a * w) a s := by simpa using (hasDerivAt_id s).const_mul a
            exact hlin.exp
          have h2 : HasDerivAt (fun w => Real.exp (-(a * w))) (Real.exp (-(a * s)) * (-a)) s := by
            have hi : HasDerivAt (fun w => -(a * w)) (-a) s := by
              have hlin : HasDerivAt (fun w => (-a) * w) (-a) s := by
                simpa using (hasDerivAt_id s).const_mul (-a)
              convert hlin using 1; funext w; ring
            exact hi.exp
          have h := h1.fun_sub h2
          refine h.congr_deriv ?_; dsimp [ch]; ring
        have hq := (hsh_d u).div (hsh_d v) (hsh_pos (v * s) (mul_pos hv_pos hs)).ne'
        convert hq using 1; ring
      apply monotoneOn_of_deriv_nonneg (convex_Icc σ (1 / 2))
      · exact fun s hs => (hr_d s (lt_of_lt_of_le hσp hs.1)).continuousAt.continuousWithinAt
      · exact fun s hs => (hr_d s (lt_of_lt_of_le hσp (interior_subset hs).1)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsp : 0 < s := lt_of_lt_of_le hσp (interior_subset hs).1
        rw [(hr_d s hsp).deriv]
        apply div_nonneg _ (sq_nonneg _)
        have hψ_lt := hψ_mono (mul_pos hv_pos hsp) (mul_pos hu_pos hsp) (mul_lt_mul_of_pos_right huv hsp)
        dsimp [ψ] at hψ_lt
        have hsu := hsh_pos (u * s) (mul_pos hu_pos hsp)
        have hsv := hsh_pos (v * s) (mul_pos hv_pos hsp)
        rw [div_lt_div_iff₀ hsv hsu] at hψ_lt
        nlinarith
    have hratio : sh (u * σ) / sh (v * σ) ≤ sh (u * (1 / 2)) / sh (v * (1 / 2)) :=
      hr_mono (Set.left_mem_Icc.mpr hσ1) (Set.right_mem_Icc.mpr hσ1) hσ1
    have hmul : sh (u * σ) * sh (v * (1 / 2)) ≤ sh (u * (1 / 2)) * sh (v * σ) :=
      (div_le_div_iff₀ (hsh_pos _ (mul_pos hv_pos hσp)) (hsh_pos _ (mul_pos hv_pos (by norm_num)))).mp hratio
    have hle0 : p * sh (u * σ) - q * sh (v * σ) ≤ 0 := by
      have hsv_half : 0 < sh (v * (1 / 2)) := hsh_pos _ (mul_pos hv_pos (by norm_num))
      have h1 : p * sh (u * σ) * sh (v * (1 / 2)) ≤ p * sh (u * (1 / 2)) * sh (v * σ) := by
        nlinarith [hp_pos]
      rw [hat_half] at h1
      nlinarith [hsv_half]
    have h1 : 1 / 2 - σ = t := by dsimp [σ]; ring
    have h2 : 1 / 2 + σ = 1 - t := by dsimp [σ]; ring
    have hd := hdiff_id σ
    rw [h1, h2] at hd
    linarith

/-- Grid maximum `H_j = max_{0 ≤ i ≤ K} c(i / K)` for `j = K = m + 1`. -/
noncomputable def czH (K : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin (K + 1))).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.succ_pos K⟩⟩)
    (fun i => czC K ((i.1 : ℝ) / (K : ℝ)))

/-- Peak existence, localization, `H_j ≤ B - Δ`, and global tangent line for `czCMax` (CZ §2–§3). -/
lemma cz_curve_summary {K : ℕ} (hK : 3 ≤ K) :
    ∃ a : ℝ, 1 / (K : ℝ) < a ∧ a < 1 / ((K - 1 : ℕ) : ℝ) ∧
      czC_deriv K a = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, czC K t ≤ czC K a) ∧
      czH K ≤ czC K a - Delta_cz K ∧
      0 < czC_deriv K (1 / (K : ℝ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        czCMax K t ≤ czH K + czC_deriv K (1 / (K : ℝ)) * (t - 1 / (K : ℝ))) := by
  have hm_nat : 2 ≤ K - 1 := by omega
  have hm : (2 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hm_nat
  have hKeq : ((K : ℝ)) = ((K - 1 : ℕ) : ℝ) + 1 := by
    have : K = (K - 1) + 1 := by omega
    conv_lhs => rw [this]
    push_cast; ring
  have hcont : ContinuousOn (czC K) (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr (fun t => (czC_hasDerivAt hK t).continuousAt)).continuousOn
  obtain ⟨a, ha_mem, ha_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcont
  let a₀ : ℝ := 2 / (2 * ((K - 1 : ℕ) : ℝ) + 1)
  have ha₀_in := RateChecks.Records.peak_inside hm
  have ha₀_mem : a₀ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp [a₀]; positivity, ?_⟩
    have h1 : 1 / ((K - 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [ha₀_in.2]
  have ha₀_tent : RateChecks.Records.tent ((K - 1 : ℕ) : ℝ) a₀ =
      RateChecks.Records.peak ((K - 1 : ℕ) : ℝ) := RateChecks.Records.peak_exact hm
  have hc_a₀ : (czN K : ℝ) * Real.log 2 * RateChecks.Records.peak ((K - 1 : ℕ) : ℝ) - Real.log 2 ≤
      czC K a₀ := by
    have h := (abs_le.mp (abs_czC_sub_tent_le_log2 hK ha₀_mem)).1
    rw [ha₀_tent] at h; linarith
  have hc_a_ge : (czN K : ℝ) * Real.log 2 * RateChecks.Records.peak ((K - 1 : ℕ) : ℝ) - Real.log 2 ≤
      czC K a := hc_a₀.trans (ha_max ha₀_mem)
  have hout_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      RateChecks.Records.tent ((K - 1 : ℕ) : ℝ) t ≤
        RateChecks.Records.peak ((K - 1 : ℕ) : ℝ) - RateChecks.Records.gap ((K - 1 : ℕ) : ℝ) →
      czC K t ≤ czC K a - Delta_cz K := by
    intro t ht htent
    have h1 := (abs_le.mp (abs_czC_sub_tent_le_log2 hK ht)).2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hN_nn : (0 : ℝ) ≤ (czN K : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left htent (mul_nonneg hN_nn hlog2.le)
    unfold Delta_cz
    linarith
  have hΔpos := Delta_cz_pos K hK
  have ha_gt : 1 / (K : ℝ) < a := by
    by_contra hle
    push Not at hle
    rw [hKeq] at hle
    have h1 := hout_le a ha_mem (RateChecks.Records.depth_left hm hle)
    linarith
  have ha_lt : a < 1 / ((K - 1 : ℕ) : ℝ) := by
    by_contra hge
    push Not at hge
    have h1 := hout_le a ha_mem (RateChecks.Records.depth_right hm hge)
    linarith
  have ha_lt_half : a < 1 / 2 := by
    have h1 : 1 / ((K - 1 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm
    linarith
  have ha_gt_zero : 0 < a := lt_trans (by positivity) ha_gt
  have ha_lt_one : a < 1 := by linarith
  have hda : czC_deriv K a = 0 :=
    (ha_max.isLocalMax (Icc_mem_nhds ha_gt_zero ha_lt_one)).hasDerivAt_eq_zero (czC_hasDerivAt hK a)
  have hH_le : czH K ≤ czC K a - Delta_cz K := by
    unfold czH
    rw [Finset.sup'_le_iff]
    intro i _
    have hi_mem : (i.1 : ℝ) / (K : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity : (0 : ℝ) < (K : ℝ))]
      have : i.1 ≤ K := Nat.lt_succ_iff.mp i.2
      exact_mod_cast this
    have hgrid := RateChecks.Records.depth_grid hm_nat i.1
    rw [← hKeq] at hgrid
    exact hout_le _ hi_mem hgrid
  have hs_pos : 0 < czC_deriv K (1 / (K : ℝ)) := by
    have h := czC_deriv_strictAnti hK ha_gt
    linarith
  have hc_p_le_H : czC K (1 / (K : ℝ)) ≤ czH K := by
    unfold czH
    have h := Finset.le_sup' (f := fun i : Fin (K + 1) => czC K ((i.1 : ℝ) / (K : ℝ)))
      (Finset.mem_univ (⟨1, by omega⟩ : Fin (K + 1)))
    have hval : ((⟨1, by omega⟩ : Fin (K + 1)).1 : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by simp
    rwa [hval] at h
  have htan_all : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      czCMax K t ≤ czH K + czC_deriv K (1 / (K : ℝ)) * (t - 1 / (K : ℝ)) := by
    intro t ht
    rcases le_total t (1 / 2) with hhalf | hhalf
    · rw [czCMax_eq_czC_on_half hK ht.1 hhalf]
      linarith [czC_tangent_le hK (1 / (K : ℝ)) t]
    · have h1t_mem : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hmax_le : czCMax K t ≤ czC K a := max_le (ha_max ht) (ha_max h1t_mem)
      have ha_tan := czC_tangent_le hK (1 / (K : ℝ)) a
      have hta : a ≤ t := le_trans ha_lt_half.le hhalf
      have hmul : czC_deriv K (1 / (K : ℝ)) * (a - 1 / (K : ℝ)) ≤
          czC_deriv K (1 / (K : ℝ)) * (t - 1 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
      linarith
  exact ⟨a, ha_gt, ha_lt, hda, fun t ht => ha_max ht, hH_le, hs_pos, htan_all⟩

/-! ### 3. Exact Fixed-Message Exponent `B_msg W (K - 1) = B` (CZ §3 Part 1) -/

/-- Weighted log-AM-GM inequality with strictness when `A ≠ B` (zero extra Mathlib imports). -/
private lemma weighted_log_am_gm {a A B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hA : 0 < A) (hB : 0 < B) :
    a * Real.log A + (1 - a) * Real.log B ≤ Real.log (a * A + (1 - a) * B) := by
  have hS : 0 < a * A + (1 - a) * B := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hA hS)) ha0.le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hB hS)) (by linarith : 0 ≤ 1 - a)
  rw [Real.log_div hA.ne' hS.ne'] at h1
  rw [Real.log_div hB.ne' hS.ne'] at h2
  have hrhs : a * (A / (a * A + (1 - a) * B) - 1) + (1 - a) * (B / (a * A + (1 - a) * B) - 1) = 0 := by
    field_simp [hS.ne']; ring
  linarith

private lemma weighted_log_am_gm_strict {a A B : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B) :
    a * Real.log A + (1 - a) * Real.log B < Real.log (a * A + (1 - a) * B) := by
  have hS : 0 < a * A + (1 - a) * B := by nlinarith
  have hdiv_ne : A / (a * A + (1 - a) * B) ≠ 1 := by
    intro h
    have hEq := (div_eq_one_iff_eq hS.ne').mp h
    have : (1 - a) * (A - B) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact hne (sub_eq_zero.mp h2)
  have h1 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hA hS) hdiv_ne) ha0
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hB hS)) (by linarith : 0 ≤ 1 - a)
  rw [Real.log_div hA.ne' hS.ne'] at h1
  rw [Real.log_div hB.ne' hS.ne'] at h2
  have hrhs : a * (A / (a * A + (1 - a) * B) - 1) + (1 - a) * (B / (a * A + (1 - a) * B) - 1) = 0 := by
    field_simp [hS.ne']; ring
  linarith

/-- Penalized log-sum-exp functional `g_pen(a, γ, i, u, z) = a u + γ ln ∑_k exp((z_k - u 1_{k=i}) / γ)`. -/
private noncomputable def gPen {m : ℕ} (a γ : ℝ) (i : Fin m) (u : ℝ) (z : Fin m → ℝ) : ℝ :=
  a * u + γ * Real.log (∑ k : Fin m, Real.exp ((z k - if k = i then u else 0) / γ))

private noncomputable def UPenTerm {m : ℕ} (a γ : ℝ) (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  let Ei := Real.exp (z i / γ)
  let Ri := ∑ k ∈ Finset.univ.erase i, Real.exp (z k / γ)
  open Classical in
  if a * (Ri + Ei) < Ei then
    a * z i + (1 - a) * γ * Real.log Ri - γ * (a * Real.log a + (1 - a) * Real.log (1 - a))
  else γ * Real.log (Ri + Ei)

/-- Closed-form minimum `U_pen(z) = min_{i, u ≥ 0} gPen a γ i u z` (CZ §3). -/
private noncomputable def UPen {m : ℕ} (hm : 2 ≤ m) (a γ : ℝ) (z : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩⟩)
    (UPenTerm a γ z)

private lemma UPen_le_gPen {m : ℕ} (hm : 2 ≤ m) {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hγ : 0 < γ)
    (i : Fin m) {u : ℝ} (hu : 0 ≤ u) (z : Fin m → ℝ) :
    UPen hm a γ z ≤ gPen a γ i u z := by
  let Ei := Real.exp (z i / γ)
  let Ri := ∑ k ∈ Finset.univ.erase i, Real.exp (z k / γ)
  have hEi : 0 < Ei := Real.exp_pos _
  have hRi_ne : (Finset.univ.erase i : Finset (Fin m)).Nonempty := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      rw [hi0]; simp [Fin.ext_iff]
    · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ _⟩⟩
  have hRi : 0 < Ri := Finset.sum_pos (fun k _ => Real.exp_pos _) hRi_ne
  have hsum_split : (∑ k : Fin m, Real.exp ((z k - if k = i then u else 0) / γ)) =
      Ri + Ei * Real.exp (-u / γ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : (∑ k ∈ Finset.univ.erase i, Real.exp ((z k - if k = i then u else 0) / γ)) = Ri := by
      apply Finset.sum_congr rfl; intro k hk
      simp [Finset.ne_of_mem_erase hk]
    rw [hrest, add_comm]
    congr 1
    dsimp only [Ei]
    simp only [↓reduceIte]
    rw [← Real.exp_add]
    congr 1; ring
  have hle_inf : UPen hm a γ z ≤ UPenTerm a γ z i :=
    Finset.inf'_le (UPenTerm a γ z) (Finset.mem_univ i)
  refine hle_inf.trans ?_
  unfold UPenTerm gPen
  rw [hsum_split]
  set x := Real.exp (-u / γ)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_le1 : x ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le)
  have hlogx : Real.log x = -u / γ := Real.log_exp _
  dsimp only
  split_ifs with hcond
  · -- Weighted AM-GM on `A = Ei * x / a` and `B = Ri / (1 - a)`.
    have hA : 0 < Ei * x / a := div_pos (mul_pos hEi hx_pos) ha0
    have hB : 0 < Ri / (1 - a) := div_pos hRi (by linarith)
    have ham := weighted_log_am_gm ha0 ha1 hA hB
    have hcomb : a * (Ei * x / a) + (1 - a) * (Ri / (1 - a)) = Ri + Ei * x := by
      field_simp [ha0.ne', (by linarith : 1 - a ≠ 0)]; ring
    rw [hcomb, Real.log_div (mul_pos hEi hx_pos).ne' ha0.ne',
      Real.log_mul hEi.ne' hx_pos.ne', Real.log_exp, hlogx,
      Real.log_div hRi.ne' (by linarith : 1 - a ≠ 0)] at ham
    have hmul := mul_le_mul_of_nonneg_left ham hγ.le
    have hEq1 : γ * (a * (z i / γ + -u / γ - Real.log a) + (1 - a) * (Real.log Ri - Real.log (1 - a))) =
        a * z i - a * u + (1 - a) * γ * Real.log Ri - γ * (a * Real.log a + (1 - a) * Real.log (1 - a)) := by
      field_simp [hγ.ne']; ring
    linarith
  · -- `Ei ≤ a * (Ri + Ei)`: use `w = Ei / (Ri + Ei) ≤ a` and `x^a ≤ x^w ≤ (1 - w) + w * x`.
    push Not at hcond
    have hZ : 0 < Ri + Ei := add_pos hRi hEi
    let w := Ei / (Ri + Ei)
    have hw0 : 0 < w := div_pos hEi hZ
    have hw1 : w < 1 := (div_lt_one hZ).mpr (by linarith)
    have hwa : w ≤ a := (div_le_iff₀ hZ).mpr (by linarith)
    have ham := weighted_log_am_gm hw0 hw1 hx_pos one_pos
    have hcomb : w * x + (1 - w) * 1 = (Ri + Ei * x) / (Ri + Ei) := by
      dsimp [w]; field_simp [hZ.ne']; ring
    rw [hcomb, Real.log_one, mul_zero, add_zero, hlogx,
      Real.log_div (add_pos hRi (mul_pos hEi hx_pos)).ne' hZ.ne'] at ham
    have hwa_mul : a * (-u / γ) ≤ w * (-u / γ) :=
      mul_le_mul_of_nonpos_right hwa (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le)
    have hmul := mul_le_mul_of_nonneg_left (hwa_mul.trans ham) hγ.le
    have hcancel : γ * (a * (-u / γ)) = -(a * u) := by field_simp [hγ.ne']
    linarith

private lemma exists_opt_deduction {m : ℕ} (hm : 2 ≤ m) {a γ : ℝ} (ha0 : 0 < a) (hma : (m : ℝ) * a < 1)
    (hγ : 0 < γ) (z : Fin m → ℝ) :
    ∃ (i₀ : Fin m) (u₀ : ℝ), 0 < u₀ ∧ UPen hm a γ z = gPen a γ i₀ u₀ z ∧
      let d : Fin m → ℝ := fun k => z k - if k = i₀ then u₀ else 0
      let Z := ∑ k : Fin m, Real.exp (d k / γ)
      Real.exp (d i₀ / γ) / Z = a ∧
      (∑ k ∈ Finset.univ.erase i₀, Real.exp (d k / γ) / Z) = 1 - a := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ha1 : a < 1 := by nlinarith
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩⟩
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne (UPenTerm a γ z)
  have hi₀_U : UPen hm a γ z = UPenTerm a γ z i₀ := hi₀_eq
  -- Show `UPen z < γ * log Z_tot` by evaluating at `i_max` maximizing `exp(z i / γ)`.
  let Ztot := ∑ k : Fin m, Real.exp (z k / γ)
  have hZtot : 0 < Ztot := Finset.sum_pos (fun k _ => Real.exp_pos _) hne
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ (fun k : Fin m => Real.exp (z k / γ)) hne
  have hEmax_ge : Ztot ≤ (m : ℝ) * Real.exp (z imax / γ) := by
    calc Ztot = ∑ k : Fin m, Real.exp (z k / γ) := rfl
      _ ≤ ∑ _k : Fin m, Real.exp (z imax / γ) := Finset.sum_le_sum (fun k _ => himax k (Finset.mem_univ k))
      _ = (m : ℝ) * Real.exp (z imax / γ) := by simp
  have hsplit : ∀ i : Fin m, (∑ k ∈ Finset.univ.erase i, Real.exp (z k / γ)) + Real.exp (z i / γ) = Ztot :=
    fun i => by
      rw [add_comm]
      exact Finset.add_sum_erase (s := (Finset.univ : Finset (Fin m)))
        (f := fun k => Real.exp (z k / γ)) (Finset.mem_univ i)
  have hR_pos : ∀ i : Fin m, 0 < ∑ k ∈ Finset.univ.erase i, Real.exp (z k / γ) := by
    intro i
    have hne_e : (Finset.univ.erase i : Finset (Fin m)).Nonempty := by
      by_cases hi : i = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩; rw [hi]; simp [Fin.ext_iff]
      · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩⟩
    exact Finset.sum_pos (fun k _ => Real.exp_pos _) hne_e
  have hmax_cond : a * ((∑ k ∈ Finset.univ.erase imax, Real.exp (z k / γ)) + Real.exp (z imax / γ)) <
      Real.exp (z imax / γ) := by
    rw [hsplit imax]
    have hEm : 0 < Real.exp (z imax / γ) := Real.exp_pos _
    have h1 : a * Ztot ≤ (m : ℝ) * a * Real.exp (z imax / γ) := by nlinarith [ha0.le]
    nlinarith
  have hUPen_lt : UPen hm a γ z < γ * Real.log Ztot := by
    have hle : UPen hm a γ z ≤ UPenTerm a γ z imax := Finset.inf'_le (UPenTerm a γ z) (Finset.mem_univ imax)
    have hfmax : UPenTerm a γ z imax < γ * Real.log Ztot := by
      unfold UPenTerm
      dsimp only
      simp only [hmax_cond, ↓reduceIte]
      set Em := Real.exp (z imax / γ)
      set Rm := ∑ k ∈ Finset.univ.erase imax, Real.exp (z k / γ)
      have hRm : 0 < Rm := hR_pos imax
      have hEm : 0 < Em := Real.exp_pos _
      have hne_AB : Em / a ≠ Rm / (1 - a) := by
        intro hEq
        have hcross : Em * (1 - a) = Rm * a := by
          have := (div_eq_div_iff ha0.ne' (by linarith : 1 - a ≠ 0)).mp hEq; linarith
        linarith
      have hstr := weighted_log_am_gm_strict ha0 ha1 (div_pos hEm ha0) (div_pos hRm (by linarith)) hne_AB
      have hcomb : a * (Em / a) + (1 - a) * (Rm / (1 - a)) = Ztot := by
        have hsp := hsplit imax
        field_simp [ha0.ne', (by linarith : 1 - a ≠ 0)]
        linarith
      rw [hcomb, Real.log_div hEm.ne' ha0.ne', Real.log_exp,
        Real.log_div hRm.ne' (by linarith : 1 - a ≠ 0)] at hstr
      have hmul := mul_lt_mul_of_pos_left hstr hγ
      have hEq1 : γ * (a * (z imax / γ - Real.log a) + (1 - a) * (Real.log Rm - Real.log (1 - a))) =
          a * z imax + (1 - a) * γ * Real.log Rm - γ * (a * Real.log a + (1 - a) * Real.log (1 - a)) := by
        field_simp [hγ.ne']; ring
      linarith
    exact lt_of_le_of_lt hle hfmax
  -- Therefore `i₀` MUST satisfy `a * (Ri₀ + Ei₀) < Ei₀`!
  set Ei₀ := Real.exp (z i₀ / γ)
  set Ri₀ := ∑ k ∈ Finset.univ.erase i₀, Real.exp (z k / γ)
  have hRi₀ : 0 < Ri₀ := hR_pos i₀
  have hEi₀ : 0 < Ei₀ := Real.exp_pos _
  have hi₀_cond : a * (Ri₀ + Ei₀) < Ei₀ := by
    by_contra hnot
    have hval : UPen hm a γ z = γ * Real.log Ztot := by
      rw [hi₀_U]; unfold UPenTerm; dsimp only
      split_ifs with h
      · exact absurd h hnot
      · rw [hsplit i₀]
    linarith
  let u₀ : ℝ := γ * Real.log ((1 - a) * Ei₀ / (a * Ri₀))
  have hratio_gt1 : 1 < (1 - a) * Ei₀ / (a * Ri₀) := by
    rw [one_lt_div (mul_pos ha0 hRi₀)]; linarith
  have hu₀_pos : 0 < u₀ := mul_pos hγ (Real.log_pos hratio_gt1)
  have hexp_u₀ : Ei₀ * Real.exp (-u₀ / γ) = a / (1 - a) * Ri₀ := by
    dsimp [u₀]
    have hneg : -(γ * Real.log ((1 - a) * Ei₀ / (a * Ri₀))) / γ =
        -Real.log ((1 - a) * Ei₀ / (a * Ri₀)) := by field_simp [hγ.ne']
    rw [hneg, Real.exp_neg, Real.exp_log (div_pos (mul_pos (by linarith) hEi₀) (mul_pos ha0 hRi₀))]
    field_simp [ha0.ne', (by linarith : 1 - a ≠ 0), hEi₀.ne', hRi₀.ne']
  have hZ_d : (∑ k : Fin m, Real.exp ((z k - if k = i₀ then u₀ else 0) / γ)) = Ri₀ / (1 - a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : (∑ k ∈ Finset.univ.erase i₀, Real.exp ((z k - if k = i₀ then u₀ else 0) / γ)) = Ri₀ := by
      apply Finset.sum_congr rfl; intro k hk; simp [Finset.ne_of_mem_erase hk]
    rw [hrest]
    have hi_term : Real.exp ((z i₀ - if i₀ = i₀ then u₀ else 0) / γ) = Ei₀ * Real.exp (-u₀ / γ) := by
      dsimp only [Ei₀]; simp only [↓reduceIte]; rw [← Real.exp_add]; congr 1; ring
    rw [hi_term, hexp_u₀]
    field_simp [(by linarith : 1 - a ≠ 0)]; ring
  refine ⟨i₀, u₀, hu₀_pos, ?_, ?_, ?_⟩
  · rw [hi₀_U]; unfold UPenTerm; dsimp only
    split_ifs with h
    · unfold gPen
      rw [hZ_d]
      dsimp [u₀]
      rw [Real.log_div (mul_pos (by linarith) hEi₀).ne' (mul_pos ha0 hRi₀).ne',
        Real.log_mul (by linarith : 1 - a ≠ 0) hEi₀.ne',
        Real.log_mul ha0.ne' hRi₀.ne', Real.log_exp,
        Real.log_div hRi₀.ne' (by linarith : 1 - a ≠ 0)]
      field_simp [hγ.ne']
      ring
    · exact absurd hi₀_cond h
  · dsimp only
    rw [hZ_d]
    have hi_term : Real.exp ((z i₀ - if i₀ = i₀ then u₀ else 0) / γ) = a / (1 - a) * Ri₀ := by
      rw [← hexp_u₀]; dsimp only [Ei₀]; simp only [↓reduceIte]; rw [← Real.exp_add]; congr 1; ring
    rw [hi_term]
    field_simp [hRi₀.ne', (by linarith : 1 - a ≠ 0)]
  · dsimp only
    rw [← Finset.sum_div, hZ_d]
    have hrest : (∑ k ∈ Finset.univ.erase i₀, Real.exp ((z k - if k = i₀ then u₀ else 0) / γ)) = Ri₀ := by
      apply Finset.sum_congr rfl; intro k hk; simp [Finset.ne_of_mem_erase hk]
    rw [hrest]
    field_simp [hRi₀.ne', (by linarith : 1 - a ≠ 0)]

private lemma msgSecondMax_le_UPen {m : ℕ} (hm : 2 ≤ m) {a γ : ℝ} (ha0 : 0 < a) (hma : (m : ℝ) * a < 1)
    (hγ : 0 < γ) (z : Fin m → ℝ) :
    msgSecondMax m z ≤ UPen hm a γ z := by
  obtain ⟨i₀, u₀, hu₀, hEq, _, _⟩ := exists_opt_deduction hm ha0 hma hγ z
  rw [hEq, msgSecondMax_le_iff hm]
  intro j₁ j₂ hne
  have hex : ∃ j : Fin m, j ≠ i₀ ∧ min (z j₁) (z j₂) ≤ z j := by
    by_cases h1 : j₁ = i₀
    · exact ⟨j₂, fun h2 => hne (h1.trans h2.symm), min_le_right _ _⟩
    · exact ⟨j₁, h1, min_le_left _ _⟩
  obtain ⟨j, hjne, hmin⟩ := hex
  have hle_sum : Real.exp (z j / γ) ≤
      ∑ k : Fin m, Real.exp ((z k - if k = i₀ then u₀ else 0) / γ) := by
    have hterm : Real.exp (z j / γ) = Real.exp ((z j - if j = i₀ then u₀ else 0) / γ) := by
      simp [hjne]
    rw [hterm]
    exact Finset.single_le_sum (f := fun k : Fin m => Real.exp ((z k - if k = i₀ then u₀ else 0) / γ))
      (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ j)
  have hlog := Real.log_le_log (Real.exp_pos _) hle_sum
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hγ.le
  rw [mul_div_cancel₀ _ hγ.ne'] at hmul
  unfold gPen
  nlinarith [mul_pos ha0 hu₀]

/-- **CZ §3 Part 1**: for `W = czChannel K hK` (`m = K - 1`), `B_msg W (K - 1) = czC K a`. -/
lemma B_msg_cz_eq_peak {K : ℕ} (hK : 3 ≤ K) {a : ℝ}
    (ha_gt : 1 / (K : ℝ) < a) (ha_lt : a < 1 / ((K - 1 : ℕ) : ℝ)) (hda : czC_deriv K a = 0) :
    B_msg (czChannel K hK) (K - 1) = czC K a := by
  set W := czChannel K hK
  have hpos := czChannel_isStrictlyPositive K hK
  set m := K - 1
  have hm : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have ha0 : 0 < a := lt_trans (by positivity) ha_gt
  have hma : (m : ℝ) * a < 1 := by
    have := (lt_div_iff₀ hmR).mp ha_lt; linarith
  have ha1 : a < 1 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have ⟨hp0, hpq, hq1⟩ := cz_params_order hK
  have hq0p : 0 < 1 - czQ1 K := by linarith
  have hp1p : 0 < 1 - czP0 K := by linarith
  have hq1p : 0 < czQ1 K := by linarith
  have hB_nn : 0 ≤ czC K a := by
    have htan := czC_tangent_le hK a 0
    rw [czC_zero, hda, zero_mul, add_zero] at htan
    exact htan
  -- Part A: `B_msg W m ≤ czC K a` via two-message Chernoff protection (`A_msg W m D ≥ -czC K a`).
  have hle_B : B_msg W m ≤ czC K a := by
    -- Existence of `Q` with `klDiv Q (W.prob x₁) ≤ czC K a` and `klDiv Q (W.prob x₂) ≤ czC K a`.
    have hpair : ∀ x₁ x₂ : Fin 2, ∃ Q : Simplex (Fin 2),
        klDiv Q (W.prob x₁) ≤ czC K a ∧ klDiv Q (W.prob x₂) ≤ czC K a := by
      intro x₁ x₂
      by_cases heq : x₁ = x₂
      · subst heq
        refine ⟨⟨W.prob x₁, W.nonneg x₁, W.row_sum x₁⟩, ?_, ?_⟩
        · have h0 : klDiv ⟨W.prob x₁, W.nonneg x₁, W.row_sum x₁⟩ (W.prob x₁) = 0 := by
            unfold klDiv
            apply Finset.sum_eq_zero; intro y _
            simp
          linarith
        · have h0 : klDiv ⟨W.prob x₁, W.nonneg x₁, W.row_sum x₁⟩ (W.prob x₁) = 0 := by
            unfold klDiv
            apply Finset.sum_eq_zero; intro y _
            simp
          linarith
      · -- Normalized geometric mean at `a`: both KL divergences equal `czC K a` since `czC_deriv K a = 0`.
        let T0 := czP0 K ^ a * (1 - czQ1 K) ^ (1 - a)
        let T1 := (1 - czP0 K) ^ a * czQ1 K ^ (1 - a)
        have hT0 : 0 < T0 := mul_pos (Real.rpow_pos_of_pos hp0 a) (Real.rpow_pos_of_pos hq0p (1 - a))
        have hT1 : 0 < T1 := mul_pos (Real.rpow_pos_of_pos hp1p a) (Real.rpow_pos_of_pos hq1p (1 - a))
        have hS : czS K a = T0 + T1 := rfl
        have hSpos : 0 < T0 + T1 := add_pos hT0 hT1
        let Qm : Simplex (Fin 2) :=
          { val := fun y => if y = 0 then T0 / (T0 + T1) else T1 / (T0 + T1)
            nonneg := fun y => by split_ifs <;> positivity
            sum_eq_one := by rw [Fin.sum_univ_two]; simp; rw [← add_div, div_self hSpos.ne'] }
        have hda_num : Real.log (czP0 K / (1 - czQ1 K)) * T0 +
            Real.log ((1 - czP0 K) / czQ1 K) * T1 = 0 := by
          unfold czC_deriv at hda
          have h := (div_eq_zero_iff.mp hda).resolve_right hSpos.ne'
          linarith
        have hkl0 : klDiv Qm (W.prob 0) = czC K a := by
          unfold klDiv czC
          rw [Fin.sum_univ_two, czChannel_prob_00 K hK, czChannel_prob_01 K hK, hS]
          have hQm0 : Qm 0 = T0 / (T0 + T1) := rfl
          have hQm1 : Qm 1 = T1 / (T0 + T1) := rfl
          rw [hQm0, hQm1]
          have hlog0 : Real.log (T0 / (T0 + T1) / czP0 K) =
              -(1 - a) * Real.log (czP0 K / (1 - czQ1 K)) - Real.log (T0 + T1) := by
            rw [Real.log_div (div_pos hT0 hSpos).ne' hp0.ne', Real.log_div hT0.ne' hSpos.ne',
              Real.log_div hp0.ne' hq0p.ne']
            dsimp [T0]
            rw [Real.log_mul (Real.rpow_pos_of_pos hp0 a).ne' (Real.rpow_pos_of_pos hq0p (1 - a)).ne',
              Real.log_rpow hp0, Real.log_rpow hq0p]
            ring
          have hlog1 : Real.log (T1 / (T0 + T1) / (1 - czP0 K)) =
              -(1 - a) * Real.log ((1 - czP0 K) / czQ1 K) - Real.log (T0 + T1) := by
            rw [Real.log_div (div_pos hT1 hSpos).ne' hp1p.ne', Real.log_div hT1.ne' hSpos.ne',
              Real.log_div hp1p.ne' hq1p.ne']
            dsimp [T1]
            rw [Real.log_mul (Real.rpow_pos_of_pos hp1p a).ne' (Real.rpow_pos_of_pos hq1p (1 - a)).ne',
              Real.log_rpow hp1p, Real.log_rpow hq1p]
            ring
          rw [hlog0, hlog1]
          field_simp [hSpos.ne']
          nlinarith [hda_num]
        have hkl1 : klDiv Qm (W.prob 1) = czC K a := by
          unfold klDiv czC
          rw [Fin.sum_univ_two, czChannel_prob_10 K hK, czChannel_prob_11 K hK, hS]
          have hQm0 : Qm 0 = T0 / (T0 + T1) := rfl
          have hQm1 : Qm 1 = T1 / (T0 + T1) := rfl
          rw [hQm0, hQm1]
          have hlog0 : Real.log (T0 / (T0 + T1) / (1 - czQ1 K)) =
              a * Real.log (czP0 K / (1 - czQ1 K)) - Real.log (T0 + T1) := by
            rw [Real.log_div (div_pos hT0 hSpos).ne' hq0p.ne', Real.log_div hT0.ne' hSpos.ne',
              Real.log_div hp0.ne' hq0p.ne']
            dsimp [T0]
            rw [Real.log_mul (Real.rpow_pos_of_pos hp0 a).ne' (Real.rpow_pos_of_pos hq0p (1 - a)).ne',
              Real.log_rpow hp0, Real.log_rpow hq0p]
            ring
          have hlog1 : Real.log (T1 / (T0 + T1) / czQ1 K) =
              a * Real.log ((1 - czP0 K) / czQ1 K) - Real.log (T0 + T1) := by
            rw [Real.log_div (div_pos hT1 hSpos).ne' hq1p.ne', Real.log_div hT1.ne' hSpos.ne',
              Real.log_div hp1p.ne' hq1p.ne']
            dsimp [T1]
            rw [Real.log_mul (Real.rpow_pos_of_pos hp1p a).ne' (Real.rpow_pos_of_pos hq1p (1 - a)).ne',
              Real.log_rpow hp1p, Real.log_rpow hq1p]
            ring
          rw [hlog0, hlog1]
          field_simp [hSpos.ne']
          nlinarith [hda_num]
        refine ⟨Qm, ?_, ?_⟩
        · fin_cases x₁ <;> [exact le_of_eq hkl0; exact le_of_eq hkl1]
        · fin_cases x₂ <;> [exact le_of_eq hkl0; exact le_of_eq hkl1]
    have hiter : ∀ (h : ℝ), 0 ≤ h → ∀ (r : ℕ) (z : Fin m → ℝ),
        min (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) - (r : ℝ) * h * czC K a ≤
          (S_msg W m h)^[r] (msgSecondMax m) z := by
      intro h hh r
      induction r with
      | zero =>
        intro z
        simp only [Nat.cast_zero, zero_mul, sub_zero, Function.iterate_zero_apply]
        exact le_msgSecondMax hm z (by simp [Fin.ext_iff])
      | succ r ih =>
        intro z
        rw [Function.iterate_succ_apply']
        have hbdd := S_msg_step_bdd W hpos hh (S_msg_iter_lip W hpos hh (msgSecondMax_lip hm) r) z
        unfold S_msg
        apply le_ciInf
        intro act
        obtain ⟨Q, hQ0, hQ1⟩ := hpair (act ⟨0, by omega⟩) (act ⟨1, by omega⟩)
        refine le_trans ?_ (le_ciSup (hbdd.1 act) Q)
        let z' : Fin m → ℝ := fun i => z i + h * ∑ y : Fin 2, Q y * Real.log (W.prob (act i) y)
        have hih := ih z'
        have h0 : -czC K a ≤ entropy Q + ∑ y : Fin 2, Q y * Real.log (W.prob (act ⟨0, by omega⟩) y) := by
          rw [klDiv_eq_sub_entropy Q (fun y => hpos _ y)] at hQ0; linarith
        have h1 : -czC K a ≤ entropy Q + ∑ y : Fin 2, Q y * Real.log (W.prob (act ⟨1, by omega⟩) y) := by
          rw [klDiv_eq_sub_entropy Q (fun y => hpos _ y)] at hQ1; linarith
        have hmin : min (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) - h * czC K a ≤
            h * entropy Q + min (z' ⟨0, by omega⟩) (z' ⟨1, by omega⟩) := by
          rw [add_min]
          apply le_min
          · dsimp [z']; nlinarith [min_le_left (z ⟨0, by omega⟩) (z ⟨1, by omega⟩)]
          · dsimp [z']; nlinarith [min_le_right (z ⟨0, by omega⟩) (z ⟨1, by omega⟩)]
        push_cast
        linarith
    have ht := tendsto_A_msg_neg_B_msg W hpos hm
    have hge : -czC K a ≤ -B_msg W m := by
      apply ge_of_tendsto ht
      rw [Filter.eventually_atTop]
      refine ⟨1, fun D hD => ?_⟩
      have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      have h := hiter (1 / (D : ℝ)) (by positivity) D (fun _ => 0)
      rw [min_self, zero_sub, mul_one_div_cancel hDpos.ne', one_mul] at h
      exact h
    linarith
  -- Part B: `czC K a ≤ B_msg W m` via closed-form `UPen` potential.
  have hge_B : czC K a ≤ B_msg W m := by
    have hiter : ∀ (h γ : ℝ), 0 ≤ h → 0 < γ → ∀ (r : ℕ) (z : Fin m → ℝ),
        (S_msg W m h)^[r] (msgSecondMax m) z ≤
          UPen hm a γ z - (r : ℝ) * h * czC K a + (r : ℝ) * ((h * W.L) ^ 2 / (2 * γ)) := by
      intro h γ hh hγ r
      induction r with
      | zero =>
        intro z
        simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, Function.iterate_zero_apply]
        exact msgSecondMax_le_UPen hm ha0 hma hγ z
      | succ r ih =>
        intro z
        rw [Function.iterate_succ_apply']
        have hbdd := S_msg_step_bdd W hpos hh (S_msg_iter_lip W hpos hh (msgSecondMax_lip hm) r) z
        obtain ⟨i₀, u₀, hu₀, hUeq, hw_i0, hw_rest⟩ := exists_opt_deduction hm ha0 hma hγ z
        let act : Fin m → Fin 2 := fun k => if k = i₀ then 0 else 1
        unfold S_msg
        have : Nonempty (Simplex (Fin 2)) := ⟨Simplex.uniform⟩
        refine (ciInf_le hbdd.2 act).trans ?_
        apply ciSup_le
        intro Q
        let t : Fin m → ℝ := fun k => h * ∑ y : Fin 2, Q y * Real.log (W.prob (act k) y)
        let z' : Fin m → ℝ := fun k => z k + t k
        have ht_bd : ∀ k : Fin m, |t k| ≤ h * W.L := by
          intro k; dsimp [t]
          rw [abs_mul, abs_of_nonneg hh]
          apply mul_le_mul_of_nonneg_left _ hh
          rw [abs_le]
          constructor
          · calc -W.L = ∑ y : Fin 2, Q y * (-W.L) := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]
              _ ≤ _ := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (W.neg_L_le_log (hpos _ y)) (Q.nonneg y))
          · exact (Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (Q.nonneg y) (W.log_prob_le_zero _ y))).trans W.L_nonneg
        have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
        let d : Fin m → ℝ := fun k => z k - if k = i₀ then u₀ else 0
        have hlse := lse_taylor_upper γ hγ d t ht_bd
        dsimp only at hlse
        have hUg : UPen hm a γ z' ≤ gPen a γ i₀ u₀ z' := UPen_le_gPen hm ha0 ha1 hγ i₀ hu₀.le z'
        have hshift_sum : (∑ k : Fin m, Real.exp ((z' k - if k = i₀ then u₀ else 0) / γ)) =
            ∑ k : Fin m, Real.exp ((d k + t k) / γ) := by
          apply Finset.sum_congr rfl; intro k _; congr 1; dsimp [z', d]; ring
        have hlin : ∑ k : Fin m, Real.exp (d k / γ) / (∑ j : Fin m, Real.exp (d j / γ)) * t k =
            h * ∑ y : Fin 2, Q y * (a * Real.log (W.prob 0 y) + (1 - a) * Real.log (W.prob 1 y)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have ht_i0 : t i₀ = h * ∑ y : Fin 2, Q y * Real.log (W.prob 0 y) := by simp [t, act]
          have ht_rest : ∀ k ∈ Finset.univ.erase i₀,
              t k = h * ∑ y : Fin 2, Q y * Real.log (W.prob 1 y) := by
            intro k hk; simp [t, act, Finset.ne_of_mem_erase hk]
          have hsum_r : (∑ k ∈ Finset.univ.erase i₀,
              Real.exp (d k / γ) / (∑ j : Fin m, Real.exp (d j / γ)) * t k) =
              (1 - a) * (h * ∑ y : Fin 2, Q y * Real.log (W.prob 1 y)) := by
            calc ∑ k ∈ Finset.univ.erase i₀,
                  Real.exp (d k / γ) / (∑ j : Fin m, Real.exp (d j / γ)) * t k
                = ∑ k ∈ Finset.univ.erase i₀,
                  Real.exp (d k / γ) / (∑ j : Fin m, Real.exp (d j / γ)) *
                    (h * ∑ y : Fin 2, Q y * Real.log (W.prob 1 y)) :=
                  Finset.sum_congr rfl (fun k hk => by rw [ht_rest k hk])
              _ = (∑ k ∈ Finset.univ.erase i₀,
                  Real.exp (d k / γ) / (∑ j : Fin m, Real.exp (d j / γ))) *
                    (h * ∑ y : Fin 2, Q y * Real.log (W.prob 1 y)) := (Finset.sum_mul _ _ _).symm
              _ = (1 - a) * (h * ∑ y : Fin 2, Q y * Real.log (W.prob 1 y)) := by rw [hw_rest]
          rw [hw_i0, ht_i0, hsum_r]
          simp_rw [Fin.sum_univ_two]
          ring
        have hgibbs : entropy Q + ∑ y : Fin 2, Q y * (a * Real.log (W.prob 0 y) + (1 - a) * Real.log (W.prob 1 y)) ≤
            -czC K a := by
          have hg := gibbs_variational_le (fun y : Fin 2 => a * Real.log (W.prob 0 y) + (1 - a) * Real.log (W.prob 1 y)) Q
          have hsum_exp : (∑ y : Fin 2, Real.exp (a * Real.log (W.prob 0 y) + (1 - a) * Real.log (W.prob 1 y))) =
              czS K a := by
            rw [Fin.sum_univ_two, czChannel_prob_00 K hK, czChannel_prob_01 K hK,
              czChannel_prob_10 K hK, czChannel_prob_11 K hK]
            unfold czS
            rw [Real.exp_add, Real.exp_add, mul_comm a, mul_comm (1 - a), mul_comm a, mul_comm (1 - a),
              ← Real.rpow_def_of_pos hp0, ← Real.rpow_def_of_pos hq0p,
              ← Real.rpow_def_of_pos hp1p, ← Real.rpow_def_of_pos hq1p]
          rw [hsum_exp] at hg
          unfold czC; linarith
        have hih := ih z'
        have hUstep : h * entropy Q + UPen hm a γ z' ≤ UPen hm a γ z - h * czC K a + (h * W.L) ^ 2 / (2 * γ) := by
          have hg_step : gPen a γ i₀ u₀ z' ≤ gPen a γ i₀ u₀ z +
              h * ∑ y : Fin 2, Q y * (a * Real.log (W.prob 0 y) + (1 - a) * Real.log (W.prob 1 y)) +
              (h * W.L) ^ 2 / (2 * γ) := by
            unfold gPen
            rw [hshift_sum]
            linarith [hlse, hlin]
          have hmul_g := mul_le_mul_of_nonneg_left hgibbs hh
          linarith
        push_cast
        linarith
    have ht := tendsto_A_msg_neg_B_msg W hpos hm
    have hUPen0 : ∀ γ > 0, UPen hm a γ (fun _ => 0) ≤ γ * Real.log (m : ℝ) := by
      intro γ hγ
      have h := UPen_le_gPen hm ha0 ha1 hγ ⟨0, hm_pos⟩ le_rfl (fun _ => 0)
      unfold gPen at h
      simp only [mul_zero, zero_add, sub_self, ite_self, zero_div, Real.exp_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      exact h
    have herr_t : Tendsto (fun D : ℕ =>
        -czC K a + (Real.log (m : ℝ) + W.L ^ 2 / 2) * (1 / Real.sqrt (D : ℝ))) atTop (𝓝 (-czC K a)) := by
      have h1 : Tendsto (fun D : ℕ => 1 / Real.sqrt (D : ℝ)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun D : ℕ => Real.sqrt (D : ℝ)) atTop atTop :=
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr
            (fun D => by dsimp only [Function.comp_apply]; exact (Real.sqrt_eq_rpow _).symm)
        exact tendsto_const_nhds.div_atTop hsq
      simpa using tendsto_const_nhds.add (h1.const_mul (Real.log (m : ℝ) + W.L ^ 2 / 2))
    have hle : -B_msg W m ≤ -czC K a := by
      refine le_of_tendsto_of_tendsto ht herr_t ?_
      rw [Filter.EventuallyLE, Filter.eventually_atTop]
      refine ⟨1, fun D hD => ?_⟩
      have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      have hs : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
      have hsq : (Real.sqrt (D : ℝ)) ^ 2 = (D : ℝ) := Real.sq_sqrt hDpos.le
      let γ := 1 / Real.sqrt (D : ℝ)
      have hγ : 0 < γ := one_div_pos.mpr hs
      have h := hiter (1 / (D : ℝ)) γ (by positivity) hγ D (fun _ => 0)
      have h0 := hUPen0 γ hγ
      have hD1 : (D : ℝ) * (1 / (D : ℝ)) = 1 := mul_one_div_cancel hDpos.ne'
      have hD2 : (D : ℝ) * ((1 / (D : ℝ) * W.L) ^ 2 / (2 * γ)) = W.L ^ 2 / 2 * (1 / Real.sqrt (D : ℝ)) := by
        dsimp [γ]; field_simp [hDpos.ne', hs.ne']; nlinarith [hsq]
      unfold A_msg
      rw [hD1, one_mul, hD2] at h
      dsimp [γ] at h0
      linarith
    linarith
  exact le_antisymm hle_B hge_B

/-! ### 4. Upper Bound `B_msg W K ≤ czH K` via 1D IVT Separation (CZ §3 Part 2) -/

/-- **1D IVT replacement for Hahn-Banach separation** (Blueprint Red-Team Finding #5):
    for any pair of inputs `(x₁, x₂)` of `czChannel K hK`, there exists `Q ∈ Δ(Fin 2)` with
    `D(Q ‖ W_{x₁}) ≤ H_j + (1 - 1/K) s` and `D(Q ‖ W_{x₂}) ≤ H_j - (1/K) s`. -/
private lemma binary_kl_pair_feasible {K : ℕ} (hK : 3 ≤ K) {s : ℝ} (hs : 0 < s)
    (htan : ∀ t ∈ Set.Icc (0 : ℝ) 1, czCMax K t ≤ czH K + s * (t - 1 / (K : ℝ)))
    (x₁ x₂ : Fin 2) :
    ∃ Q : Simplex (Fin 2),
      klDiv Q ((czChannel K hK).prob x₁) ≤ czH K + (1 - 1 / (K : ℝ)) * s ∧
      klDiv Q ((czChannel K hK).prob x₂) ≤ czH K - (1 / (K : ℝ)) * s := by
  set W := czChannel K hK
  have hpos := czChannel_isStrictlyPositive K hK
  set p : ℝ := 1 / (K : ℝ)
  have hH_sub_ps_nn : 0 ≤ czH K - p * s := by
    have h0 := htan 0 ⟨le_rfl, zero_le_one⟩
    have hc0 : 0 ≤ czCMax K 0 := by unfold czCMax; rw [czC_zero]; exact le_max_left _ _
    dsimp [p] at *; linarith
  by_cases hfast : klDiv ⟨W.prob x₂, W.nonneg x₂, W.row_sum x₂⟩ (W.prob x₁) ≤ czH K + (1 - p) * s
  · refine ⟨⟨W.prob x₂, W.nonneg x₂, W.row_sum x₂⟩, hfast, ?_⟩
    have h0 : klDiv ⟨W.prob x₂, W.nonneg x₂, W.row_sum x₂⟩ (W.prob x₂) = 0 := by
      unfold klDiv; apply Finset.sum_eq_zero; intro y _; simp
    linarith
  · push Not at hfast
    -- Note `x₁ ≠ x₂` since `x₁ = x₂` would give `klDiv = 0 ≤ czH K + (1 - p) * s`.
    have hne : x₁ ≠ x₂ := by
      intro heq; subst heq
      have h0 : klDiv ⟨W.prob x₁, W.nonneg x₁, W.row_sum x₁⟩ (W.prob x₁) = 0 := by
        unfold klDiv; apply Finset.sum_eq_zero; intro y _; simp
      linarith
    -- Tilted geometric family `Q_t(y) = W(y|x₁)^t W(y|x₂)^(1-t) / Z(t)` for `t ∈ [0, 1]`.
    let Z : ℝ → ℝ := fun t => ∑ y : Fin 2, W.prob x₁ y ^ t * W.prob x₂ y ^ (1 - t)
    have hZ_pos : ∀ t, 0 < Z t := fun t =>
      Finset.sum_pos (fun y _ => mul_pos (Real.rpow_pos_of_pos (hpos x₁ y) t)
        (Real.rpow_pos_of_pos (hpos x₂ y) (1 - t))) Finset.univ_nonempty
    let Qt : ℝ → Simplex (Fin 2) := fun t =>
      { val := fun y => W.prob x₁ y ^ t * W.prob x₂ y ^ (1 - t) / Z t
        nonneg := fun y => div_nonneg (mul_nonneg (Real.rpow_nonneg (W.nonneg x₁ y) t)
          (Real.rpow_nonneg (W.nonneg x₂ y) (1 - t))) (hZ_pos t).le
        sum_eq_one := by rw [← Finset.sum_div, div_self (hZ_pos t).ne'] }
    let ψ : ℝ → ℝ := fun t => klDiv (Qt t) (W.prob x₁) - klDiv (Qt t) (W.prob x₂)
    have hQt_cont : ∀ y : Fin 2, Continuous (fun t : ℝ => (Qt t) y) := by
      intro y
      have hnum : ∀ z : Fin 2, Continuous (fun t : ℝ => W.prob x₁ z ^ t * W.prob x₂ z ^ (1 - t)) :=
        fun z => (continuous_const.rpow continuous_id (fun _ => Or.inl (hpos x₁ z).ne')).mul
          (continuous_const.rpow (continuous_const.sub continuous_id) (fun _ => Or.inl (hpos x₂ z).ne'))
      have hZ_cont : Continuous Z := by
        have hEq : Z = fun t => W.prob x₁ 0 ^ t * W.prob x₂ 0 ^ (1 - t) +
            W.prob x₁ 1 ^ t * W.prob x₂ 1 ^ (1 - t) := by funext t; unfold Z; rw [Fin.sum_univ_two]
        rw [hEq]; exact (hnum 0).add (hnum 1)
      exact (hnum y).div hZ_cont (fun t => (hZ_pos t).ne')
    have hψ_cont : Continuous ψ := by
      have hkl_cont : ∀ x : Fin 2, Continuous (fun t : ℝ => klDiv (Qt t) (W.prob x)) := by
        intro x
        have hEq : (fun t : ℝ => klDiv (Qt t) (W.prob x)) = fun t =>
            (Qt t) 0 * Real.log ((Qt t) 0 / W.prob x 0) +
            (Qt t) 1 * Real.log ((Qt t) 1 / W.prob x 1) := by
          funext t; unfold klDiv; rw [Fin.sum_univ_two]
        rw [hEq]
        have hterm : ∀ y : Fin 2, Continuous (fun t : ℝ => (Qt t) y * Real.log ((Qt t) y / W.prob x y)) := by
          intro y
          refine (hQt_cont y).mul (((hQt_cont y).div_const (W.prob x y)).log (fun t => ?_))
          exact (div_pos (div_pos (mul_pos (Real.rpow_pos_of_pos (hpos x₁ y) t)
            (Real.rpow_pos_of_pos (hpos x₂ y) (1 - t))) (hZ_pos t)) (hpos x y)).ne'
        exact (hterm 0).add (hterm 1)
      exact (hkl_cont x₁).sub (hkl_cont x₂)
    have hQ0_eq : Qt 0 = ⟨W.prob x₂, W.nonneg x₂, W.row_sum x₂⟩ := by
      apply Simplex.ext; intro y
      have hZ0 : Z 0 = 1 := by
        dsimp [Z]; simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]; exact W.row_sum x₂
      simp [Qt, hZ0]
    have hQ1_eq : Qt 1 = ⟨W.prob x₁, W.nonneg x₁, W.row_sum x₁⟩ := by
      apply Simplex.ext; intro y
      have hZ1 : Z 1 = 1 := by
        dsimp [Z]; simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]; exact W.row_sum x₁
      simp [Qt, hZ1]
    have hψ0 : s < ψ 0 := by
      dsimp [ψ]; rw [hQ0_eq]
      have h0 : klDiv ⟨W.prob x₂, W.nonneg x₂, W.row_sum x₂⟩ (W.prob x₂) = 0 := by
        unfold klDiv; apply Finset.sum_eq_zero; intro y _; simp
      rw [h0, sub_zero]; linarith
    have hψ1 : ψ 1 ≤ 0 := by
      dsimp [ψ]; rw [hQ1_eq]
      have h0 : klDiv ⟨W.prob x₁, W.nonneg x₁, W.row_sum x₁⟩ (W.prob x₁) = 0 := by
        unfold klDiv; apply Finset.sum_eq_zero; intro y _; simp
      have hnn : 0 ≤ klDiv ⟨W.prob x₁, W.nonneg x₁, W.row_sum x₁⟩ (W.prob x₂) :=
        klDiv_nonneg _ (W.nonneg x₂) (fun y _ => hpos x₂ y) (le_of_eq (W.row_sum x₂))
      linarith
    have hs_mem : s ∈ Set.Icc (ψ 1) (ψ 0) := ⟨by linarith, hψ0.le⟩
    obtain ⟨t, ht_mem, hψt⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont.continuousOn hs_mem
    -- Compute `t * D(Qt t ‖ W_{x₁}) + (1 - t) * D(Qt t ‖ W_{x₂}) = -log (Z t) ≤ czCMax K t`.
    have hcombo : t * klDiv (Qt t) (W.prob x₁) + (1 - t) * klDiv (Qt t) (W.prob x₂) = -Real.log (Z t) := by
      unfold klDiv
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ y : Fin 2,
          t * ((Qt t) y * Real.log ((Qt t) y / W.prob x₁ y)) +
            (1 - t) * ((Qt t) y * Real.log ((Qt t) y / W.prob x₂ y)) =
          (Qt t) y * (-Real.log (Z t)) := by
        intro y
        have hqpos : 0 < (Qt t) y := div_pos (mul_pos (Real.rpow_pos_of_pos (hpos x₁ y) t)
          (Real.rpow_pos_of_pos (hpos x₂ y) (1 - t))) (hZ_pos t)
        rw [Real.log_div hqpos.ne' (hpos x₁ y).ne', Real.log_div hqpos.ne' (hpos x₂ y).ne']
        have hlogq : Real.log ((Qt t) y) = t * Real.log (W.prob x₁ y) + (1 - t) * Real.log (W.prob x₂ y) -
            Real.log (Z t) := by
          dsimp [Qt]
          rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos (hpos x₁ y) t)
            (Real.rpow_pos_of_pos (hpos x₂ y) (1 - t))).ne' (hZ_pos t).ne',
            Real.log_mul (Real.rpow_pos_of_pos (hpos x₁ y) t).ne' (Real.rpow_pos_of_pos (hpos x₂ y) (1 - t)).ne',
            Real.log_rpow (hpos x₁ y), Real.log_rpow (hpos x₂ y)]
        rw [hlogq]; ring
      simp_rw [hterm, ← Finset.sum_mul, (Qt t).sum_eq_one, one_mul]
    have hZ_le : -Real.log (Z t) ≤ czCMax K t := by
      unfold czCMax czC
      fin_cases x₁ <;> fin_cases x₂
      · exact absurd rfl hne
      · have hZeq : Z t = czS K t := by
          unfold Z czS
          rw [Fin.sum_univ_two]
          change W.prob 0 0 ^ t * W.prob 1 0 ^ (1 - t) + W.prob 0 1 ^ t * W.prob 1 1 ^ (1 - t) = _
          rw [czChannel_prob_00 K hK, czChannel_prob_01 K hK,
            czChannel_prob_10 K hK, czChannel_prob_11 K hK]
        rw [hZeq]; exact le_max_left _ _
      · have hZeq : Z t = czS K (1 - t) := by
          unfold Z czS
          rw [Fin.sum_univ_two]
          change W.prob 1 0 ^ t * W.prob 0 0 ^ (1 - t) + W.prob 1 1 ^ t * W.prob 0 1 ^ (1 - t) = _
          rw [czChannel_prob_00 K hK, czChannel_prob_01 K hK,
            czChannel_prob_10 K hK, czChannel_prob_11 K hK]
          have h1 : 1 - (1 - t) = t := by ring
          rw [h1]; ring
        rw [hZeq]; exact le_max_right _ _
      · exact absurd rfl hne
    have htan_t := htan t ht_mem
    dsimp [ψ] at hψt
    have hD1 : klDiv (Qt t) (W.prob x₁) - (1 - t) * s = -Real.log (Z t) := by
      rw [← hcombo, ← hψt]; ring
    have hD2 : klDiv (Qt t) (W.prob x₂) + t * s = -Real.log (Z t) := by
      rw [← hcombo, ← hψt]; ring
    refine ⟨Qt t, ?_, ?_⟩
    · linarith
    · linarith

/-- Equal-weight geometric mean output distribution achieves average KL `≤ czH K` (CZ §3). -/
private lemma equal_geom_mean_kl_le {K : ℕ} (hK : 3 ≤ K) (act : Fin K → Fin 2) :
    ∃ Q : Simplex (Fin 2),
      (1 / (K : ℝ)) * ∑ k : Fin K, klDiv Q ((czChannel K hK).prob (act k)) ≤ czH K := by
  classical
  set W := czChannel K hK
  have hpos := czChannel_isStrictlyPositive K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  let c0 : ℕ := (Finset.univ.filter (fun k : Fin K => act k = 0)).card
  have hc0_le : c0 ≤ K := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun k : Fin K => act k = 0))
  let t : ℝ := (c0 : ℝ) / (K : ℝ)
  have h1t : 1 - t = ((K - c0 : ℕ) : ℝ) / (K : ℝ) := by
    dsimp [t]; rw [Nat.cast_sub hc0_le]; field_simp [hKpos.ne']
  have hsum_log : ∀ y : Fin 2,
      (1 / (K : ℝ)) * ∑ k : Fin K, Real.log (W.prob (act k) y) =
        t * Real.log (W.prob 0 y) + (1 - t) * Real.log (W.prob 1 y) := by
    intro y
    let S0 := Finset.univ.filter (fun k : Fin K => act k = 0)
    let S1 := Finset.univ.filter (fun k : Fin K => act k ≠ 0)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro k hk0 hk1
      exact (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp hk0).2
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext k; simp [S0, S1, em]
    have hS1_card : S1.card = K - c0 := by
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
      dsimp [c0, S0] at *; omega
    rw [← hunion, Finset.sum_union hdisj]
    have hsum0 : ∑ k ∈ S0, Real.log (W.prob (act k) y) = (c0 : ℝ) * Real.log (W.prob 0 y) := by
      have h : ∑ k ∈ S0, Real.log (W.prob (act k) y) = ∑ _k ∈ S0, Real.log (W.prob 0 y) :=
        Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2])
      rw [h, Finset.sum_const, nsmul_eq_mul]
    have hsum1 : ∑ k ∈ S1, Real.log (W.prob (act k) y) = ((K - c0 : ℕ) : ℝ) * Real.log (W.prob 1 y) := by
      have h : ∑ k ∈ S1, Real.log (W.prob (act k) y) = ∑ _k ∈ S1, Real.log (W.prob 1 y) :=
        Finset.sum_congr rfl (fun k hk => by
          have hne := (Finset.mem_filter.mp hk).2
          have h1 : act k = 1 := Fin.ext (by
            have hlt := (act k).2
            have hne0 : (act k).1 ≠ 0 := fun h0 => hne (Fin.ext h0)
            change (act k).1 = 1
            omega)
          rw [h1])
      rw [h, Finset.sum_const, nsmul_eq_mul, hS1_card]
    rw [hsum0, hsum1, h1t]
    dsimp [t]; ring
  obtain ⟨Q, hQ⟩ := gibbs_variational_attained (fun y : Fin 2 => t * Real.log (W.prob 0 y) + (1 - t) * Real.log (W.prob 1 y))
  have hsum_exp : ∑ y : Fin 2, Real.exp (t * Real.log (W.prob 0 y) + (1 - t) * Real.log (W.prob 1 y)) =
      czS K t := by
    have ⟨hp0, hpq, hq1⟩ := cz_params_order hK
    rw [Fin.sum_univ_two, czChannel_prob_00 K hK, czChannel_prob_01 K hK,
      czChannel_prob_10 K hK, czChannel_prob_11 K hK]
    unfold czS
    rw [Real.exp_add, Real.exp_add, mul_comm t, mul_comm (1 - t), mul_comm t, mul_comm (1 - t),
      ← Real.rpow_def_of_pos hp0, ← Real.rpow_def_of_pos (by linarith : 0 < 1 - czQ1 K),
      ← Real.rpow_def_of_pos (by linarith : 0 < 1 - czP0 K), ← Real.rpow_def_of_pos (by linarith : 0 < czQ1 K)]
  refine ⟨Q, ?_⟩
  have havg_kl : (1 / (K : ℝ)) * ∑ k : Fin K, klDiv Q (W.prob (act k)) = czC K t := by
    have hkl_k : ∀ k : Fin K, klDiv Q (W.prob (act k)) = -entropy Q - ∑ y : Fin 2, Q y * Real.log (W.prob (act k) y) :=
      fun k => klDiv_eq_sub_entropy Q (fun y => hpos (act k) y)
    simp_rw [hkl_k, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, ← mul_assoc, one_div_mul_cancel hKpos.ne', one_mul]
    have hcomm : (1 / (K : ℝ)) * ∑ k : Fin K, ∑ y : Fin 2, Q y * Real.log (W.prob (act k) y) =
        ∑ y : Fin 2, Q y * (t * Real.log (W.prob 0 y) + (1 - t) * Real.log (W.prob 1 y)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.mul_sum, ← hsum_log y]; ring
    rw [hcomm]
    unfold czC
    rw [← hsum_exp, ← hQ]
    ring
  rw [havg_kl]
  unfold czH
  have hle := Finset.le_sup' (f := fun i : Fin (K + 1) => czC K ((i.1 : ℝ) / (K : ℝ)))
    (Finset.mem_univ (⟨c0, Nat.lt_succ_of_le hc0_le⟩ : Fin (K + 1)))
  exact hle

/-- **CZ §3 Part 2**: for `W = czChannel K hK`, `B_msg W K ≤ czH K` via two-phase switching. -/
lemma B_msg_cz_le_H {K : ℕ} (hK : 3 ≤ K) {s : ℝ} (hs : 0 < s)
    (htan : ∀ t ∈ Set.Icc (0 : ℝ) 1, czCMax K t ≤ czH K + s * (t - 1 / (K : ℝ))) :
    B_msg (czChannel K hK) K ≤ czH K := by
  set W := czChannel K hK
  have hpos := czChannel_isStrictlyPositive K hK
  have hK2 : 2 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  set p : ℝ := 1 / (K : ℝ)
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one hKpos]
    have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hH_nn : 0 ≤ czH K := by
    unfold czH
    have h0 := Finset.le_sup' (f := fun i : Fin (K + 1) => czC K ((i.1 : ℝ) / (K : ℝ)))
      (Finset.mem_univ (⟨0, Nat.succ_pos K⟩ : Fin (K + 1)))
    have hval : czC K (((⟨0, Nat.succ_pos K⟩ : Fin (K + 1)).1 : ℝ) / (K : ℝ)) = 0 := by
      simp [czC_zero]
    rwa [hval] at h0
  -- Phase 2: pair-protection lower bound for any `i ≠ k` in `Fin K`.
  have hphase2 : ∀ (h : ℝ), 0 ≤ h → ∀ (r : ℕ) (y : Fin K → ℝ) (i k : Fin K), i ≠ k →
      min (y i - (r : ℝ) * h * (czH K + (1 - p) * s)) (y k - (r : ℝ) * h * (czH K - p * s)) ≤
        (S_msg W K h)^[r] (msgSecondMax K) y := by
    intro h hh r
    induction r with
    | zero =>
      intro y i k hne
      simp only [Nat.cast_zero, zero_mul, sub_zero, Function.iterate_zero_apply]
      exact le_msgSecondMax hK2 y hne
    | succ r ih =>
      intro y i k hne
      rw [Function.iterate_succ_apply']
      have hbdd := S_msg_step_bdd W hpos hh (S_msg_iter_lip W hpos hh (msgSecondMax_lip hK2) r) y
      unfold S_msg
      apply le_ciInf
      intro act
      obtain ⟨Q, hQi, hQk⟩ := binary_kl_pair_feasible hK hs htan (act i) (act k)
      refine le_trans ?_ (le_ciSup (hbdd.1 act) Q)
      let y' : Fin K → ℝ := fun l => y l + h * ∑ u : Fin 2, Q u * Real.log (W.prob (act l) u)
      have hih := ih y' i k hne
      have hi_step : -h * (czH K + (1 - p) * s) ≤
          h * (entropy Q + ∑ u : Fin 2, Q u * Real.log (W.prob (act i) u)) := by
        rw [klDiv_eq_sub_entropy Q (fun u => hpos _ u)] at hQi
        nlinarith
      have hk_step : -h * (czH K - p * s) ≤
          h * (entropy Q + ∑ u : Fin 2, Q u * Real.log (W.prob (act k) u)) := by
        rw [klDiv_eq_sub_entropy Q (fun u => hpos _ u)] at hQk
        nlinarith
      have hmin_step : min (y i - ((r + 1 : ℕ) : ℝ) * h * (czH K + (1 - p) * s))
          (y k - ((r + 1 : ℕ) : ℝ) * h * (czH K - p * s)) ≤
          h * entropy Q + min (y' i - (r : ℝ) * h * (czH K + (1 - p) * s))
            (y' k - (r : ℝ) * h * (czH K - p * s)) := by
        rw [add_min]
        apply le_min
        · dsimp [y']; push_cast; linarith [min_le_left
            (y i - ((r : ℝ) + 1) * h * (czH K + (1 - p) * s))
            (y k - ((r : ℝ) + 1) * h * (czH K - p * s))]
        · dsimp [y']; push_cast; linarith [min_le_right
            (y i - ((r : ℝ) + 1) * h * (czH K + (1 - p) * s))
            (y k - ((r : ℝ) + 1) * h * (czH K - p * s))]
      linarith
  -- Phase 1: switching lower bound induction on remaining steps `r`.
  have hphase1 : ∀ (h : ℝ), 0 ≤ h →
      let δ := h * (czH K + (1 - p) * s)
      ∀ (r : ℕ) (y : Fin K → ℝ),
        let avg := p * ∑ l : Fin K, y l
        (∀ l : Fin K, y l - avg ≤ (1 - p) * (r : ℝ) * h * s + δ) →
        avg - (r : ℝ) * h * czH K - (p / (1 - p)) * δ ≤
          (S_msg W K h)^[r] (msgSecondMax K) y := by
    intro h hh δ r
    have hδ_nn : 0 ≤ δ := mul_nonneg hh (by nlinarith)
    have hcoeff_nn : 0 ≤ (p / (1 - p)) * δ := mul_nonneg (div_nonneg (by positivity) h1p_pos.le) hδ_nn
    induction r with
    | zero =>
      intro y avg hinv
      -- At `r = 0`, some `i` has `y i ≥ avg`; switch immediately via Phase 2!
      have hex_i : ∃ i : Fin K, avg ≤ y i := by
        by_contra hall
        push Not at hall
        have hsum_lt : ∑ l : Fin K, y l < ∑ _l : Fin K, avg :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun l _ => hall l)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
        dsimp [avg, p] at hsum_lt
        have hcancel : (K : ℝ) * (1 / (K : ℝ) * ∑ l : Fin K, y l) = ∑ l : Fin K, y l := by
          field_simp [hKpos.ne']
        linarith
      obtain ⟨i, hi_ge⟩ := hex_i
      have hi_le : y i - avg ≤ δ := by simpa using hinv i
      have hsum_rest : ∑ k ∈ Finset.univ.erase i, (y k - avg) = -(y i - avg) := by
        have htot : ∑ l : Fin K, (y l - avg) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [avg, p]; field_simp [hKpos.ne']; ring
        have hsp := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin K))) (f := fun l => y l - avg)
          (Finset.mem_univ i)
        linarith
      have hne_er : (Finset.univ.erase i : Finset (Fin K)).Nonempty := by
        by_cases hi0 : i = ⟨0, by omega⟩
        · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩; rw [hi0]; simp [Fin.ext_iff]
        · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ _⟩⟩
      have hcard_er : ((Finset.univ.erase i : Finset (Fin K)).card : ℝ) = (K : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      have hex_k : ∃ k ∈ Finset.univ.erase i, -(p / (1 - p)) * δ ≤ y k - avg := by
        by_contra hall
        push Not at hall
        have hsum_lt : ∑ k ∈ Finset.univ.erase i, (y k - avg) <
            ∑ _k ∈ Finset.univ.erase i, (-(p / (1 - p)) * δ) :=
          Finset.sum_lt_sum_of_nonempty hne_er (fun k hk => hall k hk)
        rw [Finset.sum_const, nsmul_eq_mul, hcard_er, hsum_rest] at hsum_lt
        have hEq : ((K : ℝ) - 1) * (-(p / (1 - p)) * δ) = -δ := by
          dsimp [p]; field_simp [hKpos.ne', hKm1_pos.ne']
        linarith
      obtain ⟨k, hk_mem, hk_ge⟩ := hex_k
      have hne : i ≠ k := (Finset.ne_of_mem_erase hk_mem).symm
      have hp2 := hphase2 h hh 0 y i k hne
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hp2 ⊢
      exact le_trans (le_min (by linarith) (by linarith)) hp2
    | succ r ih =>
      intro y avg hinv
      by_cases htrig : ∃ i : Fin K, (1 - p) * ((r + 1 : ℕ) : ℝ) * h * s ≤ y i - avg
      · -- Triggered: switch to Phase 2 on `(i, k)`!
        obtain ⟨i, hi_ge⟩ := htrig
        have hi_le : y i - avg ≤ (1 - p) * ((r + 1 : ℕ) : ℝ) * h * s + δ := hinv i
        have hsum_rest : ∑ k ∈ Finset.univ.erase i, (y k - avg) = -(y i - avg) := by
          have htot : ∑ l : Fin K, (y l - avg) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [avg, p]; field_simp [hKpos.ne']; ring
          have hsp := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin K))) (f := fun l => y l - avg)
            (Finset.mem_univ i)
          linarith
        have hne_er : (Finset.univ.erase i : Finset (Fin K)).Nonempty := by
          by_cases hi0 : i = ⟨0, by omega⟩
          · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩; rw [hi0]; simp [Fin.ext_iff]
          · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ _⟩⟩
        have hcard_er : ((Finset.univ.erase i : Finset (Fin K)).card : ℝ) = (K : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        have hex_k : ∃ k ∈ Finset.univ.erase i,
            -p * ((r + 1 : ℕ) : ℝ) * h * s - (p / (1 - p)) * δ ≤ y k - avg := by
          by_contra hall
          push Not at hall
          have hsum_lt : ∑ k ∈ Finset.univ.erase i, (y k - avg) <
              ∑ _k ∈ Finset.univ.erase i, (-p * ((r + 1 : ℕ) : ℝ) * h * s - (p / (1 - p)) * δ) :=
            Finset.sum_lt_sum_of_nonempty hne_er (fun k hk => hall k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hcard_er, hsum_rest] at hsum_lt
          have hEq : ((K : ℝ) - 1) * (-p * ((r + 1 : ℕ) : ℝ) * h * s - (p / (1 - p)) * δ) =
              -((1 - p) * ((r + 1 : ℕ) : ℝ) * h * s + δ) := by
            dsimp [p]; field_simp [hKpos.ne', hKm1_pos.ne']; ring
          linarith
        obtain ⟨k, hk_mem, hk_ge⟩ := hex_k
        have hne : i ≠ k := (Finset.ne_of_mem_erase hk_mem).symm
        have hp2 := hphase2 h hh (r + 1) y i k hne
        exact le_trans (le_min (by linarith) (by linarith)) hp2
      · -- Not yet triggered: take equal-weight geometric mean `Q` and step to `r`.
        push Not at htrig
        rw [Function.iterate_succ_apply']
        have hbdd := S_msg_step_bdd W hpos hh (S_msg_iter_lip W hpos hh (msgSecondMax_lip hK2) r) y
        unfold S_msg
        apply le_ciInf
        intro act
        obtain ⟨Q, hQ⟩ := equal_geom_mean_kl_le hK act
        refine le_trans ?_ (le_ciSup (hbdd.1 act) Q)
        let y' : Fin K → ℝ := fun l => y l + h * ∑ u : Fin 2, Q u * Real.log (W.prob (act l) u)
        let avg' : ℝ := p * ∑ l : Fin K, y' l
        have havg_eq : h * entropy Q + avg' = avg - h * (p * ∑ l : Fin K, klDiv Q (W.prob (act l))) := by
          have hkl_l : ∀ l : Fin K, klDiv Q (W.prob (act l)) =
              -entropy Q - ∑ u : Fin 2, Q u * Real.log (W.prob (act l) u) :=
            fun l => klDiv_eq_sub_entropy Q (fun u => hpos (act l) u)
          dsimp [avg', avg, y', p]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hkl_l, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKpos.ne']; ring
        have hinv' : ∀ l : Fin K, y' l - avg' ≤ (1 - p) * (r : ℝ) * h * s + δ := by
          intro l
          have hkl_nn : 0 ≤ klDiv Q (W.prob (act l)) :=
            klDiv_nonneg Q (W.nonneg _) (fun u _ => hpos _ u) (le_of_eq (W.row_sum _))
          have hl_eq : h * entropy Q + y' l = y l - h * klDiv Q (W.prob (act l)) := by
            have hkl_l := klDiv_eq_sub_entropy Q (fun u => hpos (act l) u)
            dsimp [y']; rw [hkl_l]; ring
          have hstep_diff : (y' l - avg') - (y l - avg) ≤ h * czH K := by
            have h1 : y' l - avg' = (h * entropy Q + y' l) - (h * entropy Q + avg') := by ring
            rw [h1, hl_eq, havg_eq]
            have hmul1 : h * (p * ∑ j : Fin K, klDiv Q (W.prob (act j))) ≤ h * czH K :=
              mul_le_mul_of_nonneg_left hQ hh
            have hmul2 : 0 ≤ h * klDiv Q (W.prob (act l)) := mul_nonneg hh hkl_nn
            linarith
          have hlt_l := htrig l
          dsimp [δ]
          push_cast at hlt_l
          linarith
        have hih := ih y' hinv'
        have hmul_Q : h * (p * ∑ l : Fin K, klDiv Q (W.prob (act l))) ≤ h * czH K :=
          mul_le_mul_of_nonneg_left hQ hh
        push_cast
        linarith
  have ht := tendsto_A_msg_neg_B_msg W hpos hK2
  have herr_t : Tendsto (fun D : ℕ =>
      -czH K - (p / (1 - p)) * ((1 / (D : ℝ)) * (czH K + (1 - p) * s))) atTop (𝓝 (-czH K)) := by
    have h1 : Tendsto (fun D : ℕ => 1 / (D : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun D : ℕ => (p / (1 - p)) * ((1 / (D : ℝ)) * (czH K + (1 - p) * s)))
        atTop (𝓝 0) := by
      simpa using (h1.mul_const (czH K + (1 - p) * s)).const_mul (p / (1 - p))
    simpa using tendsto_const_nhds.sub h2
  have hge : -czH K ≤ -B_msg W K := by
    refine le_of_tendsto_of_tendsto herr_t ht ?_
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    refine ⟨1, fun D hD => ?_⟩
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have h := hphase1 (1 / (D : ℝ)) (by positivity) D (fun _ => 0) (fun _ => by
      simp only [Finset.sum_const_zero, mul_zero, sub_zero]
      have h1 : 0 ≤ (1 - p) * (D : ℝ) * (1 / (D : ℝ)) * s := by positivity
      have h2 : 0 ≤ (1 / (D : ℝ)) * (czH K + (1 - p) * s) := by positivity
      linarith)
    simp only [Finset.sum_const_zero, mul_zero, zero_sub] at h
    rw [mul_one_div_cancel hDpos.ne', one_mul] at h
    exact h
  linarith

/-! ### 5. Main Binary Arbitrary-Depth Separation Theorem (CZ §1 & §4) -/

/-- **Theorem CZ (Quantitative Form)**: for EVERY `K ≥ 3`, letting `W := czChannel K hK`,
    on the explicit positive-length interval `[0, R_max_cz K]`,
    `E^{[K]}(W, R) ≥ E^{[K+1]}(W, R) + Delta_cz K / 2`. -/
theorem binary_depth_separation_explicit (K : ℕ) (hK : 3 ≤ K) {R : ℝ}
    (hR : 0 ≤ R) (hR_le : R ≤ R_max_cz K) :
    E_layer (czChannel K hK) K (by omega) R hR ≥
      E_layer (czChannel K hK) (K + 1) (by omega) R hR + Delta_cz K / 2 := by
  set W := czChannel K hK
  have hpos := czChannel_isStrictlyPositive K hK
  have hL_eq := czChannel_L_eq K hK
  have hL_pos := czChannel_L_pos K hK
  have hΔ_pos := Delta_cz_pos K hK
  obtain ⟨a, ha_gt, ha_lt, hda, _, hH_le, hs_pos, htan⟩ := cz_curve_summary hK
  have hBm : B_msg W (K - 1) = czC K a := B_msg_cz_eq_peak hK ha_gt ha_lt hda
  have hBj : B_msg W K ≤ czH K := B_msg_cz_le_H hK hs_pos htan
  have hgap : Delta_cz K ≤ B_msg W (K - 1) - B_msg W K := by linarith
  -- Zero-rate identities from CY §2 (`v_K(0) = -B_{K-1}` and `v_{K+1}(0) = -B_K`).
  have hvK0 : v_K W K (by omega) 0 le_rfl = -B_msg W (K - 1) := by
    have h := v_K_zero_eq_neg_B_msg W hpos (m := K - 1) (by omega)
    have hKeq : K = (K - 1) + 1 := by omega
    have hcast : ∀ (n : ℕ) (hn : 1 ≤ n) (heq : n = (K - 1) + 1),
        v_K W n hn 0 le_rfl = v_K W ((K - 1) + 1) (Nat.succ_pos (K - 1)) 0 le_rfl := by
      intro n hn heq; subst heq; rfl
    rw [hcast K (by omega) hKeq, h]
  have hvK10 : v_K W (K + 1) (by omega) 0 le_rfl = -B_msg W K :=
    v_K_zero_eq_neg_B_msg W hpos (m := K) (by omega)
  -- Rate bounds from CX §2 (`v_K(R) ≤ -B_{K-1} + R + L √(2 R)` and `v_{K+1}(R) ≥ -B_K`).
  have hu : v_K W K (by omega) R hR ≤ -B_msg W (K - 1) + R + W.L * Real.sqrt (2 * R) := by
    have h := v_K_zero_sqrt_bound W hpos K (by omega) hR
    rwa [hvK0] at h
  have hv : -B_msg W K ≤ v_K W (K + 1) (by omega) R hR := by
    have h := v_K_mono_R W hpos (K + 1) (by omega) le_rfl hR hR
    rwa [hvK10] at h
  have hR_rad : R ≤ Delta_cz K ^ 2 / (32 * W.L ^ 2) := by
    rw [hL_eq]
    exact hR_le.trans (min_le_right _ _)
  have hR_lin : R ≤ Delta_cz K / 4 := hR_le.trans (min_le_left _ _)
  have hsep := RateChecks.Records.depth_rate hL_pos hΔ_pos hR_rad hR_lin hgap hu hv
  unfold E_layer
  linarith

/-- **Main Theorem CZ (`binary_arbitrary_depth_CZ`)**:
    For EVERY `K ≥ 3`, letting `W := czChannel K hK` (a strictly positive `2 × 2` binary DMC),
    there exist `R_max > 0` and `Δ > 0` such that for ALL `R ∈ Set.Icc 0 R_max`,
    `E^{[K]}(W, R) ≥ E^{[K+1]}(W, R) + Δ / 2` (and hence strictly
    `E^{[K]}(W, R) > E^{[K+1]}(W, R) ≥ E_game W R hR`). -/
theorem binary_arbitrary_depth_CZ (K : ℕ) (hK : 3 ≤ K) :
    let W := czChannel K hK
    W.IsStrictlyPositive ∧
    ∃ (R_max Δ : ℝ), 0 < R_max ∧ 0 < Δ ∧
      ∀ (R : ℝ) (hR : 0 ≤ R), R ≤ R_max →
        E_layer W K (by omega) R hR ≥ E_layer W (K + 1) (by omega) R hR + Δ / 2 ∧
        E_layer W (K + 1) (by omega) R hR < E_layer W K (by omega) R hR ∧
        E_game W R hR ≤ E_layer W (K + 1) (by omega) R hR := by
  refine ⟨czChannel_isStrictlyPositive K hK, R_max_cz K, Delta_cz K,
    R_max_cz_pos K hK, Delta_cz_pos K hK, ?_⟩
  intro R hR hRle
  have hsep := binary_depth_separation_explicit K hK hR hRle
  have hΔ := Delta_cz_pos K hK
  have hgame := E_game_le_E_layer (czChannel K hK) (czChannel_isStrictlyPositive K hK)
    (K + 1) (by omega) R hR
  exact ⟨hsep, by linarith, hgame⟩

end FeedbackDMC.TrackA
