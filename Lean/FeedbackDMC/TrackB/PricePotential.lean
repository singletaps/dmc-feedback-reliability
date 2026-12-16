module

public import FeedbackDMC.TrackB.Smoothing
public import FeedbackDMC.TrackA.RecordGame
public import RateChecks.BoundaryLimit
public import RateChecks.ClockBudget

/-!
# Survival Records, Auxiliary Price Potential, and Two Matching Regimes (DE §§1–5)

Formalizes Lemma DE of G19:
- Channel/rate constant `C_DD`, parameter bundle `TrackBParams`, and all quantitative
  parameter inequalities (`J ≤ 20 C t^{-9}`, `JH < σ/4`, `16 C / P < s₀/2`, `P₀ s₀ < t/4`, etc.)
- Auxiliary `C^1` convex price `psiDE`, slope `psiDE'`, quadratic Taylor upper/lower bounds,
  size bonus `aBonus`, and global `P₀`-capped potential `globalZStar` with monotonicity
- DE §2 root lower bound `V_KD (W.smooth A) K n R ≥ -W.L - 1` for `K ≥ 3` via explicit
  3-record `MaxStrategy` and `TrackA.V_KD_lower_of_strategy`, plus the active-record
  invariant (`hasActiveCore`, reusing `RateChecks.Boundary.active_boundary`)
- DE §§3–5 static finite reference index `RefSlot R w K`, ranked real-tree scores,
  `MatchState`, 4-case cost table, initial matching bound `D_start ≤ 2t + P|R - R_n|`,
  average-to-rank reassignment (reusing `RateChecks.Boundary.small_quantity` and
  `RateChecks.Boundary.rank_reassignment`), and `(s, r)`-binning into `RefSlot R w K`.
-/

@[expose] public section

namespace FeedbackDMC.TrackB

open Finset BigOperators

/-! ### 1. DE/DD Parameters and `C_DD` Arithmetic Lemmas -/

/-- Master channel-and-rate constant `C = 100 + d + m + R + L + 1/w_*` (DD line 17). -/
noncomputable def C_DD {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) : ℝ :=
  100 + (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) + R + W.L + 1 / W.minPos

/-- Parameter bundle for G19 (DD §1, DE §1): `0 < t ≤ 1/C`, `A ≥ t^{-240}`, `3 ≤ K ≤ A^{20}`. -/
structure TrackBParams {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DMC X Y) (R : ℝ) where
  hR : 0 ≤ R
  t : ℝ
  A : ℝ
  K : ℕ
  ht_pos : 0 < t
  ht_le : t ≤ 1 / C_DD W R
  hA_ge : 1 / t ^ 240 ≤ A
  hK_ge : 3 ≤ K
  hK_le : (K : ℝ) ≤ A ^ 20

namespace TrackBParams

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
  {W : DMC X Y} {R : ℝ}

noncomputable def C (_p : TrackBParams W R) : ℝ := C_DD W R
noncomputable def P (p : TrackBParams W R) : ℝ := 1 / p.t ^ 8
noncomputable def σ (p : TrackBParams W R) : ℝ := p.t ^ 10
noncomputable def H (p : TrackBParams W R) : ℝ := p.t ^ 60
noncomputable def w (p : TrackBParams W R) : ℝ := p.t ^ 80
noncomputable def ξ (p : TrackBParams W R) : ℝ := p.t ^ 12
noncomputable def P0 (p : TrackBParams W R) : ℝ := 1 / p.t ^ 4
noncomputable def s0 (p : TrackBParams W R) : ℝ := p.t ^ 6
noncomputable def J (p : TrackBParams W R) : ℝ := W.L + p.P * Real.log (1 / p.ξ)
noncomputable def Nstar (p : TrackBParams W R) : ℝ := 4 / p.t ^ 60

lemma cardX_ge_one (_p : TrackBParams W R) : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := X))

lemma cardY_ge_one [Nonempty Y] (_p : TrackBParams W R) : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := Y))

lemma inv_minPos_ge_one (_p : TrackBParams W R) : (1 : ℝ) ≤ 1 / W.minPos :=
  (one_le_div W.minPos_pos).mpr W.minPos_le_one

lemma C_ge_103 [Nonempty Y] (p : TrackBParams W R) : (103 : ℝ) ≤ p.C := by
  unfold C C_DD
  linarith [p.cardX_ge_one, p.cardY_ge_one, p.hR, W.L_nonneg, p.inv_minPos_ge_one]

lemma C_pos [Nonempty Y] (p : TrackBParams W R) : 0 < p.C := by linarith [p.C_ge_103]
lemma d_le_C [Nonempty Y] (p : TrackBParams W R) : (Fintype.card X : ℝ) ≤ p.C := by
  unfold C C_DD; linarith [p.cardY_ge_one, p.hR, W.L_nonneg, p.inv_minPos_ge_one]
lemma m_le_C [Nonempty Y] (p : TrackBParams W R) : (Fintype.card Y : ℝ) ≤ p.C := by
  unfold C C_DD; linarith [p.cardX_ge_one, p.hR, W.L_nonneg, p.inv_minPos_ge_one]
lemma R_le_C [Nonempty Y] (p : TrackBParams W R) : R ≤ p.C := by
  unfold C C_DD; linarith [p.cardX_ge_one, p.cardY_ge_one, W.L_nonneg, p.inv_minPos_ge_one]
lemma L_le_C [Nonempty Y] (p : TrackBParams W R) : W.L ≤ p.C := by
  unfold C C_DD; linarith [p.cardX_ge_one, p.cardY_ge_one, p.hR, p.inv_minPos_ge_one]
lemma inv_minPos_le_C [Nonempty Y] (p : TrackBParams W R) : 1 / W.minPos ≤ p.C := by
  unfold C C_DD; linarith [p.cardX_ge_one, p.cardY_ge_one, p.hR, W.L_nonneg]

lemma log_m_le_m [Nonempty Y] (p : TrackBParams W R) : Real.log (Fintype.card Y : ℝ) ≤ (Fintype.card Y : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by linarith [p.cardY_ge_one]
  linarith [Real.log_le_sub_one_of_pos hpos]

lemma log_m_le_C [Nonempty Y] (p : TrackBParams W R) : Real.log (Fintype.card Y : ℝ) ≤ p.C :=
  p.log_m_le_m.trans p.m_le_C

lemma C_mul_t_le_one [Nonempty Y] (p : TrackBParams W R) : p.C * p.t ≤ 1 := by
  have h := p.ht_le
  change p.t ≤ 1 / p.C at h
  rw [le_div_iff₀ p.C_pos] at h
  linarith

lemma t_le_inv_103 [Nonempty Y] (p : TrackBParams W R) : p.t ≤ 1 / 103 := by
  have h1 : 1 / p.C ≤ 1 / 103 := one_div_le_one_div_of_le (by norm_num) p.C_ge_103
  exact p.ht_le.trans h1

lemma t_le_inv_100 [Nonempty Y] (p : TrackBParams W R) : p.t ≤ 1 / 100 := p.t_le_inv_103.trans (by norm_num)
lemma t_lt_one [Nonempty Y] (p : TrackBParams W R) : p.t < 1 := lt_of_le_of_lt p.t_le_inv_103 (by norm_num)
lemma t_le_one [Nonempty Y] (p : TrackBParams W R) : p.t ≤ 1 := p.t_lt_one.le

lemma pow_le_pow_of_ge [Nonempty Y] (p : TrackBParams W R) {a b : ℕ} (h : a ≤ b) : p.t ^ b ≤ p.t ^ a :=
  pow_le_pow_of_le_one p.ht_pos.le p.t_le_one h

lemma pow_le_t [Nonempty Y] (p : TrackBParams W R) {b : ℕ} (h : 1 ≤ b) : p.t ^ b ≤ p.t := by
  simpa using p.pow_le_pow_of_ge h

lemma P_pos (p : TrackBParams W R) : 0 < p.P := by unfold P; have := p.ht_pos; positivity
lemma σ_pos (p : TrackBParams W R) : 0 < p.σ := by unfold σ; have := p.ht_pos; positivity
lemma H_pos (p : TrackBParams W R) : 0 < p.H := by unfold H; have := p.ht_pos; positivity
lemma w_pos (p : TrackBParams W R) : 0 < p.w := by unfold w; have := p.ht_pos; positivity
lemma ξ_pos (p : TrackBParams W R) : 0 < p.ξ := by unfold ξ; have := p.ht_pos; positivity
lemma P0_pos (p : TrackBParams W R) : 0 < p.P0 := by unfold P0; have := p.ht_pos; positivity
lemma s0_pos (p : TrackBParams W R) : 0 < p.s0 := by unfold s0; have := p.ht_pos; positivity
lemma Nstar_pos (p : TrackBParams W R) : 0 < p.Nstar := by unfold Nstar; have := p.ht_pos; positivity

lemma P_ge_one [Nonempty Y] (p : TrackBParams W R) : 1 ≤ p.P := by
  unfold P
  rw [one_le_div (pow_pos p.ht_pos 8)]
  exact pow_le_one₀ p.ht_pos.le p.t_le_one

lemma P0_ge_one [Nonempty Y] (p : TrackBParams W R) : 1 ≤ p.P0 := by
  unfold P0
  rw [one_le_div (pow_pos p.ht_pos 4)]
  exact pow_le_one₀ p.ht_pos.le p.t_le_one

lemma P0_le_P [Nonempty Y] (p : TrackBParams W R) : p.P0 ≤ p.P := by
  unfold P0 P
  exact one_div_le_one_div_of_le (pow_pos p.ht_pos 8) (p.pow_le_pow_of_ge (by omega))

lemma A_ge_10000 [Nonempty Y] (p : TrackBParams W R) : (10000 : ℝ) ≤ p.A := by
  have h1 : p.t ^ 240 ≤ p.t ^ 2 := p.pow_le_pow_of_ge (by omega)
  have h2 : p.t ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ p.ht_pos.le p.t_le_inv_100 2
  have h3 : (10000 : ℝ) ≤ 1 / p.t ^ 240 := by
    rw [le_div_iff₀ (pow_pos p.ht_pos 240)]
    have : p.t ^ 240 ≤ 1 / 10000 := by linarith [show (1 / 100 : ℝ) ^ 2 = 1 / 10000 by norm_num]
    linarith
  exact h3.trans p.hA_ge

lemma A_pos [Nonempty Y] (p : TrackBParams W R) : 0 < p.A := by linarith [p.A_ge_10000]
lemma A_nonneg [Nonempty Y] (p : TrackBParams W R) : 0 ≤ p.A := p.A_pos.le
lemma log_two_le_A [Nonempty Y] (p : TrackBParams W R) : Real.log 2 ≤ p.A :=
  log_two_le_one.trans (by linarith [p.A_ge_10000])

lemma K_pos (p : TrackBParams W R) : 1 ≤ p.K := by have := p.hK_ge; omega

lemma d_mul_ξ_le_half [Nonempty Y] (p : TrackBParams W R) : (Fintype.card X : ℝ) * p.ξ ≤ 1 / 2 := by
  unfold ξ
  have h1 : (Fintype.card X : ℝ) * p.t ^ 12 ≤ p.C * p.t * p.t ^ 11 := by
    have hmul := mul_le_mul_of_nonneg_right p.d_le_C (pow_nonneg p.ht_pos.le 12)
    linarith [show p.C * p.t ^ 12 = p.C * p.t * p.t ^ 11 by ring]
  have h2 : p.t ^ 11 ≤ p.t := p.pow_le_t (by omega)
  have h3 : p.C * p.t * p.t ^ 11 ≤ 1 * (1 / 100) :=
    mul_le_mul p.C_mul_t_le_one (h2.trans p.t_le_inv_100) (pow_nonneg p.ht_pos.le 11) zero_le_one
  linarith

lemma three_P_σ_le_C [Nonempty Y] (p : TrackBParams W R) : 3 * p.P * p.σ ≤ p.C := by
  have heq : 3 * p.P * p.σ = 3 * p.t ^ 2 := by
    unfold P σ; field_simp [p.ht_pos.ne']
  rw [heq]
  have h1 : p.t ^ 2 ≤ 1 := pow_le_one₀ p.ht_pos.le p.t_le_one
  linarith [p.C_ge_103]

lemma sixteen_C_div_P_lt_half_s0 [Nonempty Y] (p : TrackBParams W R) : 16 * p.C / p.P < p.s0 / 2 := by
  have heq : 16 * p.C / p.P = 16 * p.C * p.t ^ 8 := by
    unfold P; field_simp [p.ht_pos.ne']
  rw [heq]
  unfold s0
  have h1 : 16 * p.C * p.t ^ 8 = (16 * (p.C * p.t) * p.t) * p.t ^ 6 := by ring
  rw [h1]
  have h2 : 16 * (p.C * p.t) * p.t ≤ 16 * 1 * (1 / 103) := by
    have := p.C_mul_t_le_one
    have := p.t_le_inv_103
    have hct_nn : 0 ≤ p.C * p.t := mul_nonneg p.C_pos.le p.ht_pos.le
    nlinarith
  have hlt : 16 * (p.C * p.t) * p.t < 1 / 2 := by linarith
  have ht6 : 0 < p.t ^ 6 := pow_pos p.ht_pos 6
  nlinarith

lemma P0_mul_s0_lt_quarter_t [Nonempty Y] (p : TrackBParams W R) : p.P0 * p.s0 < p.t / 4 := by
  have heq : p.P0 * p.s0 = p.t ^ 2 := by
    unfold P0 s0; field_simp [p.ht_pos.ne']
  rw [heq]
  have h := p.t_le_inv_100
  nlinarith [p.ht_pos]

lemma P_div_σ_mul_w (p : TrackBParams W R) : (p.P / p.σ) * p.w = p.t ^ 62 := by
  unfold P σ w
  field_simp [p.ht_pos.ne']

lemma Nstar_mul_P_mul_w (p : TrackBParams W R) : p.Nstar * p.P * p.w = 4 * p.t ^ 12 := by
  unfold Nstar P w
  field_simp [p.ht_pos.ne']

lemma J_nonneg [Nonempty Y] (p : TrackBParams W R) : 0 ≤ p.J := by
  unfold J ξ
  have h1 : 1 ≤ 1 / p.t ^ 12 := (one_le_div (pow_pos p.ht_pos 12)).mpr (pow_le_one₀ p.ht_pos.le p.t_le_one)
  have hlog : 0 ≤ Real.log (1 / p.t ^ 12) := Real.log_nonneg h1
  linarith [W.L_nonneg, mul_nonneg p.P_pos.le hlog]

lemma J_le [Nonempty Y] (p : TrackBParams W R) : p.J ≤ 20 * p.C / p.t ^ 9 := by
  unfold J P ξ
  have hlog : Real.log (1 / p.t ^ 12) = 12 * Real.log (1 / p.t) := by
    rw [one_div, one_div, Real.log_inv, Real.log_pow, Real.log_inv]; ring
  rw [hlog]
  have h13 := thirteen_mul_sq_log_le p.ht_pos p.t_le_inv_100
  have hlog_le : Real.log (1 / p.t) ≤ 1 / (13 * p.t) := by
    rw [le_div_iff₀ (by have := p.ht_pos; positivity : 0 < 13 * p.t)]
    have ht_pos := p.ht_pos
    nlinarith
  have hterm : 1 / p.t ^ 8 * (12 * Real.log (1 / p.t)) ≤ 1 / p.t ^ 9 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 1 / p.t ^ 8 * 12 by have := p.ht_pos; positivity)
    have hsimp : 1 / p.t ^ 8 * 12 * (1 / (13 * p.t)) = (12 / 13 : ℝ) * (1 / p.t ^ 9) := by
      field_simp [p.ht_pos.ne']
    have h9 : 0 < 1 / p.t ^ 9 := by have := p.ht_pos; positivity
    linarith
  have hL : W.L ≤ p.C / p.t ^ 9 := by
    have h1 : 1 ≤ 1 / p.t ^ 9 := (one_le_div (pow_pos p.ht_pos 9)).mpr (pow_le_one₀ p.ht_pos.le p.t_le_one)
    calc W.L ≤ p.C := p.L_le_C
      _ = p.C * 1 := (mul_one _).symm
      _ ≤ p.C * (1 / p.t ^ 9) := mul_le_mul_of_nonneg_left h1 p.C_pos.le
      _ = p.C / p.t ^ 9 := by ring
  have h1C : 1 / p.t ^ 9 ≤ p.C / p.t ^ 9 :=
    div_le_div_of_nonneg_right (by linarith [p.C_ge_103]) (pow_nonneg p.ht_pos.le 9)
  have hpos9 : 0 ≤ p.C / p.t ^ 9 := div_nonneg p.C_pos.le (pow_nonneg p.ht_pos.le 9)
  have h20 : 20 * p.C / p.t ^ 9 = 20 * (p.C / p.t ^ 9) := by ring
  linarith

lemma J_mul_H_lt [Nonempty Y] (p : TrackBParams W R) : p.J * p.H < p.σ / 4 := by
  have hJ := p.J_le
  have h1 : p.J * p.H ≤ (20 * p.C / p.t ^ 9) * p.t ^ 60 :=
    mul_le_mul_of_nonneg_right hJ p.H_pos.le
  have heq : (20 * p.C / p.t ^ 9) * p.t ^ 60 = 20 * (p.C * p.t) * p.t ^ 40 * p.t ^ 10 := by
    field_simp [p.ht_pos.ne']
  rw [heq] at h1
  have ht40 : p.t ^ 40 ≤ p.t := p.pow_le_t (by omega)
  have hcoeff : 20 * (p.C * p.t) * p.t ^ 40 ≤ 20 * 1 * (1 / 100) := by
    have hct_nn : 0 ≤ p.C * p.t := mul_nonneg p.C_pos.le p.ht_pos.le
    have h2 : p.t ^ 40 ≤ 1 / 100 := ht40.trans p.t_le_inv_100
    nlinarith [p.C_mul_t_le_one]
  unfold σ
  have ht10 : 0 < p.t ^ 10 := pow_pos p.ht_pos 10
  nlinarith

lemma exp_neg_A_le_t_pow_240 (p : TrackBParams W R) : Real.exp (-p.A) ≤ p.t ^ 240 := by
  have h1 : p.A ≤ Real.exp p.A := by linarith [Real.add_one_le_exp p.A]
  have h2 : 1 / p.t ^ 240 ≤ Real.exp p.A := p.hA_ge.trans h1
  rw [Real.exp_neg, inv_eq_one_div]
  have h3 := one_div_le_one_div_of_le (one_div_pos.mpr (pow_pos p.ht_pos 240)) h2
  rwa [one_div_one_div] at h3

lemma exp_neg_A_div_minPos_le_t [Nonempty Y] (p : TrackBParams W R) : Real.exp (-p.A) / W.minPos ≤ p.t := by
  have h1 : Real.exp (-p.A) / W.minPos = Real.exp (-p.A) * (1 / W.minPos) := by ring
  rw [h1]
  have h2 : Real.exp (-p.A) * (1 / W.minPos) ≤ p.t ^ 240 * p.C :=
    mul_le_mul p.exp_neg_A_le_t_pow_240 p.inv_minPos_le_C
      (one_div_nonneg.mpr W.minPos_pos.le) (pow_nonneg p.ht_pos.le 240)
  have h3 : p.t ^ 240 * p.C = (p.C * p.t) * p.t ^ 239 := by ring
  rw [h3] at h2
  have h4 : p.t ^ 239 ≤ p.t := p.pow_le_t (by omega)
  nlinarith [p.C_mul_t_le_one, pow_nonneg p.ht_pos.le 239, p.ht_pos]

lemma exp_neg_A_div_ξ_minPos_le_t [Nonempty Y] (p : TrackBParams W R) : Real.exp (-p.A) / (p.ξ * W.minPos) ≤ p.t := by
  have h1 : Real.exp (-p.A) / (p.ξ * W.minPos) = Real.exp (-p.A) / p.ξ * (1 / W.minPos) := by ring
  rw [h1]
  have h2 : Real.exp (-p.A) / p.ξ ≤ p.t ^ 228 := by
    unfold ξ
    rw [div_le_iff₀ (pow_pos p.ht_pos 12)]
    have heq : p.t ^ 228 * p.t ^ 12 = p.t ^ 240 := by ring
    rw [heq]
    exact p.exp_neg_A_le_t_pow_240
  have h3 : Real.exp (-p.A) / p.ξ * (1 / W.minPos) ≤ p.t ^ 228 * p.C :=
    mul_le_mul h2 p.inv_minPos_le_C (one_div_nonneg.mpr W.minPos_pos.le) (pow_nonneg p.ht_pos.le 228)
  have h4 : p.t ^ 228 * p.C = (p.C * p.t) * p.t ^ 227 := by ring
  rw [h4] at h3
  have h5 : p.t ^ 227 ≤ p.t := p.pow_le_t (by omega)
  nlinarith [p.C_mul_t_le_one, pow_nonneg p.ht_pos.le 227, p.ht_pos]

lemma P_mul_exp_L_sub_A_div_P_div_ξ_le_t [Nonempty Y] (p : TrackBParams W R) :
    p.P * Real.exp (W.L - p.A / p.P) / p.ξ ≤ p.t := by
  have ht := p.ht_pos
  have hAP : 1 / p.t ^ 232 ≤ p.A / p.P := by
    unfold P
    rw [show p.A / (1 / p.t ^ 8) = p.A * p.t ^ 8 by field_simp [ht.ne']]
    have hmul := mul_le_mul_of_nonneg_right p.hA_ge (pow_nonneg ht.le 8)
    have hsimp : 1 / p.t ^ 240 * p.t ^ 8 = 1 / p.t ^ 232 := by field_simp [ht.ne']
    linarith
  have hL_le : W.L ≤ 1 / p.t := by
    have h1 := p.L_le_C
    rw [le_div_iff₀ ht]
    nlinarith [p.C_mul_t_le_one, ht]
  have hhalf_gap : 1 / (2 * p.t ^ 232) ≤ p.A / p.P - W.L := by
    have h2 : 1 / p.t ≤ 1 / (2 * p.t ^ 232) := by
      rw [one_div_le_one_div ht (by positivity)]
      have h231 : p.t ^ 231 ≤ 1 / 100 := (p.pow_le_t (by omega)).trans p.t_le_inv_100
      have hpow : 2 * p.t ^ 232 = (2 * p.t ^ 231) * p.t := by ring
      rw [hpow]
      nlinarith [ht]
    have hsum : 1 / (2 * p.t ^ 232) + 1 / (2 * p.t ^ 232) = 1 / p.t ^ 232 := by ring
    linarith
  have hexp : Real.exp (W.L - p.A / p.P) ≤ 2 * p.t ^ 232 := by
    have hpos_gap : 0 < 1 / (2 * p.t ^ 232) := by positivity
    have hle_exp : 1 / (2 * p.t ^ 232) ≤ Real.exp (p.A / p.P - W.L) :=
      hhalf_gap.trans (by linarith [Real.add_one_le_exp (p.A / p.P - W.L)])
    have hinv := one_div_le_one_div_of_le hpos_gap hle_exp
    rw [one_div_one_div, one_div, ← Real.exp_neg, neg_sub] at hinv
    exact hinv
  have hmul : p.P * Real.exp (W.L - p.A / p.P) / p.ξ ≤ p.P * (2 * p.t ^ 232) / p.ξ := by
    apply div_le_div_of_nonneg_right _ p.ξ_pos.le
    exact mul_le_mul_of_nonneg_left hexp p.P_pos.le
  have hsimp : p.P * (2 * p.t ^ 232) / p.ξ = 2 * p.t ^ 211 * p.t := by
    unfold P ξ; field_simp [ht.ne']
  rw [hsimp] at hmul
  have h211 : 2 * p.t ^ 211 ≤ 1 := by
    have := (p.pow_le_t (b := 211) (by omega)).trans p.t_le_inv_100
    linarith
  nlinarith [ht]

lemma log_two_le_A_div_P0 [Nonempty Y] (p : TrackBParams W R) : Real.log 2 ≤ p.A / p.P0 := by
  have ht := p.ht_pos
  have h1 : 1 / p.t ^ 236 ≤ p.A / p.P0 := by
    unfold P0
    rw [show p.A / (1 / p.t ^ 4) = p.A * p.t ^ 4 by field_simp [ht.ne']]
    have hmul := mul_le_mul_of_nonneg_right p.hA_ge (pow_nonneg ht.le 4)
    have hsimp : 1 / p.t ^ 240 * p.t ^ 4 = 1 / p.t ^ 236 := by field_simp [ht.ne']
    linarith
  have h2 : (1 : ℝ) ≤ 1 / p.t ^ 236 :=
    (one_le_div (pow_pos ht 236)).mpr (pow_le_one₀ ht.le p.t_le_one)
  exact log_two_le_one.trans (h2.trans h1)

lemma L_div_minPos_le_quarter_C_sq [Nonempty Y] (p : TrackBParams W R) : W.L / W.minPos ≤ p.C ^ 2 / 4 := by
  have hsum : W.L + 1 / W.minPos ≤ p.C := by
    unfold C C_DD
    linarith [p.cardX_ge_one, p.cardY_ge_one, p.hR]
  have hprod : W.L * (1 / W.minPos) ≤ ((W.L + 1 / W.minPos) / 2) ^ 2 := by
    nlinarith [sq_nonneg (W.L - 1 / W.minPos)]
  have hsq : ((W.L + 1 / W.minPos) / 2) ^ 2 ≤ (p.C / 2) ^ 2 := by
    have hnn : 0 ≤ (W.L + 1 / W.minPos) / 2 := by linarith [W.L_nonneg, p.inv_minPos_ge_one]
    exact pow_le_pow_left₀ hnn (by linarith) 2
  have hEq : W.L / W.minPos = W.L * (1 / W.minPos) := by ring
  nlinarith

end TrackBParams

/-! ### 2. DE §1 Auxiliary Price `psiDE`, Slope `psiDE'`, Size Bonus `aBonus`, and `globalZStar` -/

/-- Three-piece `C^1` convex auxiliary price function `ψ(u)` of DE §1. -/
noncomputable def psiDE (P σ u : ℝ) : ℝ :=
  if u ≤ 0 then u
  else if u ≤ σ then u + (P - 1) * u ^ 2 / (2 * σ)
  else P * u - (P - 1) * σ / 2

/-- Derivative `ψ'(u)` of `psiDE`. -/
noncomputable def psiDE' (P σ u : ℝ) : ℝ :=
  if u ≤ 0 then 1
  else if u ≤ σ then 1 + (P - 1) * u / σ
  else P

lemma psiDE'_bounds {P σ : ℝ} (hP : 1 ≤ P) (hσ : 0 < σ) (u : ℝ) :
    1 ≤ psiDE' P σ u ∧ psiDE' P σ u ≤ P := by
  unfold psiDE'
  split_ifs with h1 h2
  · exact ⟨le_rfl, hP⟩
  · push Not at h1
    constructor
    · have : 0 ≤ (P - 1) * u / σ := div_nonneg (mul_nonneg (by linarith) h1.le) hσ.le
      linarith
    · have : (P - 1) * u / σ ≤ P - 1 := by
        rw [div_le_iff₀ hσ]; nlinarith
      linarith
  · exact ⟨hP, le_rfl⟩

lemma psiDE'_eq_clamped {P σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    psiDE' P σ u = 1 + (P - 1) * max 0 (min u σ) / σ := by
  unfold psiDE'
  split_ifs with h1 h2
  · have : max 0 (min u σ) = 0 := max_eq_left (min_le_of_left_le h1)
    rw [this]; ring
  · push Not at h1
    have : max 0 (min u σ) = u := by rw [min_eq_left h2, max_eq_right h1.le]
    rw [this]
  · push Not at h2
    have : max 0 (min u σ) = σ := by rw [min_eq_right h2.le, max_eq_right hσ.le]
    rw [this]; field_simp [hσ.ne']; ring

lemma psiDE'_mono {P σ : ℝ} (hP : 1 ≤ P) (hσ : 0 < σ) : Monotone (psiDE' P σ) := by
  intro u v huv
  rw [psiDE'_eq_clamped hσ u, psiDE'_eq_clamped hσ v]
  have hc : max 0 (min u σ) ≤ max 0 (min v σ) := max_le_max_left 0 (min_le_min_right σ huv)
  have hmul : (P - 1) * max 0 (min u σ) / σ ≤ (P - 1) * max 0 (min v σ) / σ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith)) hσ.le
  linarith

lemma psiDE'_lipschitz {P σ : ℝ} (hP : 1 ≤ P) (hσ : 0 < σ) (u v : ℝ) :
    |psiDE' P σ u - psiDE' P σ v| ≤ (P / σ) * |u - v| := by
  rw [psiDE'_eq_clamped hσ u, psiDE'_eq_clamped hσ v]
  have hdiff : (1 + (P - 1) * max 0 (min u σ) / σ) - (1 + (P - 1) * max 0 (min v σ) / σ) =
      ((P - 1) / σ) * (max 0 (min u σ) - max 0 (min v σ)) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (by linarith) hσ.le)]
  have hclamp : |max 0 (min u σ) - max 0 (min v σ)| ≤ |u - v| := by
    have h1 : |min u σ - min v σ| ≤ |u - v| := abs_min_sub_min_le_max u σ v σ |> fun h => by
      simpa using h
    have h2 : |max 0 (min u σ) - max 0 (min v σ)| ≤ |min u σ - min v σ| := by
      have := abs_max_sub_max_le_max (0 : ℝ) (min u σ) 0 (min v σ)
      simpa using this
    exact h2.trans h1
  have hcoeff : (P - 1) / σ ≤ P / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
  calc (P - 1) / σ * |max 0 (min u σ) - max 0 (min v σ)|
      ≤ (P - 1) / σ * |u - v| := mul_le_mul_of_nonneg_left hclamp (div_nonneg (by linarith) hσ.le)
    _ ≤ (P / σ) * |u - v| := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)

/-- `psiDE` is everywhere differentiable with derivative `psiDE'`. -/
lemma psiDE_hasDerivAt {P σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    HasDerivAt (psiDE P σ) (psiDE' P σ u) u := by
  let f1 : ℝ → ℝ := fun x => x
  let f2 : ℝ → ℝ := fun x => x + (P - 1) * x ^ 2 / (2 * σ)
  let f3 : ℝ → ℝ := fun x => P * x - (P - 1) * σ / 2
  have hf1 : ∀ x, HasDerivAt f1 1 x := fun x => hasDerivAt_id x
  have hf2 : ∀ x, HasDerivAt f2 (1 + (P - 1) * x / σ) x := by
    intro x
    have h1 := (hasDerivAt_id x).fun_add
      (((hasDerivAt_pow 2 x).const_mul (P - 1)).div_const (2 * σ))
    convert h1 using 1
    · funext i; rfl
    · field_simp [hσ.ne']; norm_num; ring
  have hf3 : ∀ x, HasDerivAt f3 P x := by
    intro x
    have h1 := ((hasDerivAt_id x).const_mul P).sub_const ((P - 1) * σ / 2)
    convert h1 using 1
    · funext i; rfl
    · ring
  have hlt0 : ∀ x, x < 0 → psiDE P σ x = f1 x := fun x hx => by simp [psiDE, f1, hx.le]
  have hmid : ∀ x, 0 ≤ x → x ≤ σ → psiDE P σ x = f2 x := by
    intro x h0 h1
    by_cases hz : x = 0
    · subst hz; simp [psiDE, f2]
    · have hgt : ¬ x ≤ 0 := not_le.mpr (lt_of_le_of_ne h0 (Ne.symm hz))
      simp [psiDE, f2, hgt, h1]
  have hgeσ : ∀ x, σ ≤ x → psiDE P σ x = f3 x := by
    intro x hx
    by_cases hσx : x = σ
    · rw [hσx]
      have hgt : ¬ σ ≤ 0 := not_le.mpr hσ
      simp only [psiDE, f3, hgt, le_rfl, ↓reduceIte]
      field_simp [hσ.ne']; ring
    · have hgt0 : ¬ x ≤ 0 := not_le.mpr (lt_of_lt_of_le hσ hx)
      have hgtσ : ¬ x ≤ σ := not_le.mpr (lt_of_le_of_ne hx (Ne.symm hσx))
      simp [psiDE, f3, hgt0, hgtσ]
  rcases lt_trichotomy u 0 with hu0 | hu0 | hu0
  · have hnhds : Set.Iio (0 : ℝ) ∈ nhds u := Iio_mem_nhds hu0
    have heq : psiDE P σ =ᶠ[nhds u] f1 := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Iio 0, hnhds, fun x hx => hlt0 x hx⟩
    have hval : psiDE' P σ u = 1 := by simp [psiDE', hu0.le]
    rw [hval]; exact (hf1 u).congr_of_eventuallyEq heq
  · rw [hu0]
    have hval : psiDE' P σ 0 = 1 := by simp [psiDE']
    rw [hval]
    have hL : HasDerivWithinAt (psiDE P σ) 1 (Set.Iic 0) 0 := by
      refine (hf1 0).hasDerivWithinAt.congr (fun x hx => ?_) (by simp [psiDE, f1])
      simp [psiDE, f1, show x ≤ 0 from hx]
    have hR : HasDerivWithinAt (psiDE P σ) 1 (Set.Ici 0) 0 := by
      have h2' : HasDerivWithinAt f2 1 (Set.Ici 0) 0 := by
        simpa using (hf2 0).hasDerivWithinAt
      have hev : psiDE P σ =ᶠ[nhdsWithin 0 (Set.Ici 0)] f2 := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Icc 0 σ, ?_, fun x hx => hmid x hx.1 hx.2⟩
        exact Icc_mem_nhdsGE hσ
      exact h2'.congr_of_eventuallyEq hev (by simp [psiDE, f2])
    have hunion : HasDerivWithinAt (psiDE P σ) 1 (Set.Iic 0 ∪ Set.Ici 0) 0 := hL.union hR
    rw [Set.Iic_union_Ici] at hunion
    exact hunion.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy u σ with huσ | huσ | huσ
    · have hnhds : Set.Ioo (0 : ℝ) σ ∈ nhds u := Ioo_mem_nhds hu0 huσ
      have heq : psiDE P σ =ᶠ[nhds u] f2 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioo 0 σ, hnhds, fun x hx => hmid x hx.1.le hx.2.le⟩
      have hval : psiDE' P σ u = 1 + (P - 1) * u / σ := by
        simp [psiDE', not_le.mpr hu0, huσ.le]
      rw [hval]; exact (hf2 u).congr_of_eventuallyEq heq
    · rw [huσ]
      have hval : psiDE' P σ σ = P := by
        simp only [psiDE', not_le.mpr hσ, le_rfl, ↓reduceIte]
        field_simp [hσ.ne']; ring
      rw [hval]
      have hL : HasDerivWithinAt (psiDE P σ) P (Set.Iic σ) σ := by
        have h2' : HasDerivWithinAt f2 P (Set.Iic σ) σ := by
          have h : HasDerivWithinAt f2 (1 + (P - 1) * σ / σ) (Set.Iic σ) σ := (hf2 σ).hasDerivWithinAt
          convert h using 1; field_simp [hσ.ne']; ring
        have hev : psiDE P σ =ᶠ[nhdsWithin σ (Set.Iic σ)] f2 := by
          refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Icc 0 σ, ?_, fun x hx => hmid x hx.1 hx.2⟩
          exact Icc_mem_nhdsLE hσ
        exact h2'.congr_of_eventuallyEq hev (hmid σ hσ.le le_rfl)
      have hR : HasDerivWithinAt (psiDE P σ) P (Set.Ici σ) σ :=
        (hf3 σ).hasDerivWithinAt.congr (fun x hx => hgeσ x hx) (hgeσ σ le_rfl)
      have hunion : HasDerivWithinAt (psiDE P σ) P (Set.Iic σ ∪ Set.Ici σ) σ := hL.union hR
      rw [Set.Iic_union_Ici] at hunion
      exact hunion.hasDerivAt Filter.univ_mem
    · have hnhds : Set.Ioi σ ∈ nhds u := Ioi_mem_nhds huσ
      have heq : psiDE P σ =ᶠ[nhds u] f3 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioi σ, hnhds, fun x hx => hgeσ x (le_of_lt hx)⟩
      have hval : psiDE' P σ u = P := by
        simp [psiDE', not_le.mpr hu0, not_le.mpr huσ]
      rw [hval]; exact (hf3 u).congr_of_eventuallyEq heq

lemma psiDE_mono {P σ : ℝ} (hP : 1 ≤ P) (hσ : 0 < σ) : Monotone (psiDE P σ) := by
  apply monotone_of_deriv_nonneg
  · exact fun u => (psiDE_hasDerivAt hσ u).differentiableAt
  · intro u
    rw [(psiDE_hasDerivAt hσ u).deriv]
    linarith [(psiDE'_bounds hP hσ u).1]

lemma psiDE_sub_ge_sub {P σ u v : ℝ} (hP : 1 ≤ P) (hσ : 0 < σ) (huv : u ≤ v) :
    v - u ≤ psiDE P σ v - psiDE P σ u := by
  let g : ℝ → ℝ := fun x => psiDE P σ x - x
  have hgd : ∀ x, HasDerivAt g (psiDE' P σ x - 1) x := fun x =>
    (psiDE_hasDerivAt hσ x).fun_sub (hasDerivAt_id x)
  have hg : Monotone g := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hgd x).differentiableAt
    · intro x
      rw [(hgd x).deriv]
      linarith [(psiDE'_bounds hP hσ x).1]
  have h := hg huv
  dsimp [g] at h; linarith

lemma psiDE_sub_le_P_mul_sub {P σ u v : ℝ} (hP : 1 ≤ P) (hσ : 0 < σ) (huv : u ≤ v) :
    psiDE P σ v - psiDE P σ u ≤ P * (v - u) := by
  let g : ℝ → ℝ := fun x => P * x - psiDE P σ x
  have hgd : ∀ x, HasDerivAt g (P - psiDE' P σ x) x := by
    intro x
    have h1 := ((hasDerivAt_id x).const_mul P).fun_sub (psiDE_hasDerivAt (P := P) hσ x)
    convert h1 using 1
    · funext i; rfl
    · ring
  have hg : Monotone g := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hgd x).differentiableAt
    · intro x
      rw [(hgd x).deriv]
      linarith [(psiDE'_bounds hP hσ x).2]
  have h := hg huv
  dsimp [g] at h; linarith

lemma psiDE_ge_linear {P σ : ℝ} (hP : 1 ≤ P) (hσ : 0 < σ) (u : ℝ) :
    u ≤ psiDE P σ u := by
  unfold psiDE
  split_ifs with h1 h2
  · exact le_rfl
  · push Not at h1
    have : 0 ≤ (P - 1) * u ^ 2 / (2 * σ) := div_nonneg (mul_nonneg (by linarith) (sq_nonneg u)) (by positivity)
    linarith
  · push Not at h2
    nlinarith

lemma psiDE_ge_P {P σ : ℝ} (hP : 1 ≤ P) (hσ : 0 < σ) (u : ℝ) :
    P * u - P * σ ≤ psiDE P σ u := by
  unfold psiDE
  split_ifs with h1 h2
  · nlinarith
  · push Not at h1
    have hsq : 0 ≤ (P - 1) * (u - σ) ^ 2 / (2 * σ) :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
    have halg : u + (P - 1) * u ^ 2 / (2 * σ) - (P * u - P * σ) =
        (P - 1) * (u - σ) ^ 2 / (2 * σ) + (P + 1) * σ / 2 := by
      field_simp [hσ.ne']; ring
    linarith [show 0 ≤ (P + 1) * σ / 2 by positivity]
  · nlinarith

/-- DH §2 line 30: when `r' ≤ σ`, `P * s' - 3 * P * σ ≤ psiDE P σ (s' - r')`. -/
lemma psiDE_ge_P_sub_3Pσ {P σ s' r' : ℝ} (hP : 1 ≤ P) (hσ : 0 < σ) (hr : r' ≤ σ) :
    P * s' - 3 * P * σ ≤ psiDE P σ (s' - r') := by
  have h := psiDE_ge_P hP hσ (s' - r')
  nlinarith

/-- **Quadratic `C^1` Taylor upper bound** for `psiDE` (used in DH §3):
    `psiDE P σ (u + δ) ≤ psiDE P σ u + psiDE' P σ u * δ + (P / (2 * σ)) * δ^2` for ALL `δ : ℝ`. -/
theorem psiDE_taylor_upper {P σ : ℝ} (hP : 1 ≤ P) (hσ : 0 < σ) (u δ : ℝ) :
    psiDE P σ (u + δ) ≤ psiDE P σ u + psiDE' P σ u * δ + (P / (2 * σ)) * δ ^ 2 := by
  let g : ℝ → ℝ := fun d =>
    psiDE P σ (u + d) - psiDE P σ u - psiDE' P σ u * d - (P / (2 * σ)) * d ^ 2
  have hg_deriv : ∀ d : ℝ,
      HasDerivAt g (psiDE' P σ (u + d) - psiDE' P σ u - (P / σ) * d) d := by
    intro d
    have h1 : HasDerivAt (fun x => psiDE P σ (u + x)) (psiDE' P σ (u + d)) d := by
      have ha : HasDerivAt (fun x => u + x) 1 d := by simpa using (hasDerivAt_id d).const_add u
      have hc := (psiDE_hasDerivAt (P := P) hσ (u + d)).comp d ha
      convert hc using 1
      · funext x; rfl
      · ring
    have h2 : HasDerivAt (fun x => psiDE' P σ u * x) (psiDE' P σ u) d := by
      simpa using (hasDerivAt_id d).const_mul (psiDE' P σ u)
    have h3 : HasDerivAt (fun x => (P / (2 * σ)) * x ^ 2) ((P / σ) * d) d := by
      have h := (hasDerivAt_pow 2 d).const_mul (P / (2 * σ))
      convert h using 1
      field_simp [hσ.ne']; norm_num; ring
    exact ((h1.sub_const _).fun_sub h2).fun_sub h3
  have hg0 : g 0 = 0 := by simp [g]
  rcases le_total 0 δ with hδ | hδ
  · have hanti : AntitoneOn g (Set.Icc 0 δ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 δ)
      · exact (continuous_iff_continuousAt.mpr (fun d => (hg_deriv d).continuousAt)).continuousOn
      · exact fun d _ => (hg_deriv d).differentiableAt.differentiableWithinAt
      · intro d hd
        rw [(hg_deriv d).deriv]
        have hd0 : 0 ≤ d := (interior_subset hd).1
        have hlip := psiDE'_lipschitz hP hσ (u + d) u
        have hsub : |u + d - u| = d := by rw [add_sub_cancel_left, abs_of_nonneg hd0]
        rw [hsub] at hlip
        linarith [(abs_le.mp hlip).2]
    have h := hanti (Set.left_mem_Icc.mpr hδ) (Set.right_mem_Icc.mpr hδ) hδ
    dsimp [g] at h; linarith
  · have hmono : MonotoneOn g (Set.Icc δ 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc δ 0)
      · exact (continuous_iff_continuousAt.mpr (fun d => (hg_deriv d).continuousAt)).continuousOn
      · exact fun d _ => (hg_deriv d).differentiableAt.differentiableWithinAt
      · intro d hd
        rw [(hg_deriv d).deriv]
        have hd0 : d ≤ 0 := (interior_subset hd).2
        have hlip := psiDE'_lipschitz hP hσ (u + d) u
        have hsub : |u + d - u| = -d := by rw [add_sub_cancel_left, abs_of_nonpos hd0]
        rw [hsub] at hlip
        linarith [(abs_le.mp hlip).1]
    have h := hmono (Set.left_mem_Icc.mpr hδ) (Set.right_mem_Icc.mpr hδ) hδ
    dsimp [g] at h; linarith

/-- DE §1 size bonus `a(s)`: `0` for `s ≤ s₀/2`, `2t` for `s ≥ s₀`, linear in between. -/
noncomputable def aBonus (t s0 s : ℝ) : ℝ :=
  if s ≤ s0 / 2 then 0
  else if s ≤ s0 then 2 * t * (2 * s / s0 - 1)
  else 2 * t

lemma aBonus_nonneg {t s0 : ℝ} (ht : 0 ≤ t) (hs0 : 0 < s0) (s : ℝ) :
    0 ≤ aBonus t s0 s := by
  unfold aBonus
  split_ifs with h1 h2
  · exact le_rfl
  · push Not at h1
    have : 1 ≤ 2 * s / s0 := by rw [one_le_div hs0]; linarith
    nlinarith
  · linarith

lemma aBonus_le {t s0 : ℝ} (ht : 0 ≤ t) (hs0 : 0 < s0) (s : ℝ) :
    aBonus t s0 s ≤ 2 * t := by
  unfold aBonus
  split_ifs with h1 h2
  · linarith
  · have : 2 * s / s0 ≤ 2 := by rw [div_le_iff₀ hs0]; linarith
    nlinarith
  · exact le_rfl

lemma aBonus_eq_zero {t s0 s : ℝ} (h : s ≤ s0 / 2) : aBonus t s0 s = 0 := by
  simp [aBonus, h]

lemma aBonus_eq_two_t {t s0 s : ℝ} (hs0 : 0 < s0) (h : s0 ≤ s) : aBonus t s0 s = 2 * t := by
  unfold aBonus
  split_ifs with h1 h2
  · linarith
  · have hEq : s = s0 := le_antisymm h2 h
    subst hEq; field_simp [hs0.ne']; ring
  · rfl

lemma aBonus_mono {t s0 : ℝ} (ht : 0 ≤ t) (hs0 : 0 < s0) : Monotone (aBonus t s0) := by
  intro s₁ s₂ hle
  unfold aBonus
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · push Not at h2
    have : 1 ≤ 2 * s₂ / s0 := by rw [one_le_div hs0]; linarith
    nlinarith
  · linarith
  · linarith
  · have hdiv : 2 * s₁ / s0 ≤ 2 * s₂ / s0 := div_le_div_of_nonneg_right (by linarith) hs0.le
    nlinarith
  · have : 2 * s₁ / s0 ≤ 2 := by rw [div_le_iff₀ hs0]; linarith
    nlinarith
  · linarith
  · linarith
  · exact le_rfl

/-- `P₀`-capped active-cloud potential contribution `x + min(P₀ s, t/4)` (DG §3). -/
noncomputable def cappedCloudVal (P0 t x s : ℝ) : ℝ :=
  x + min (P0 * s) (t / 4)

/-- Global cross-segment potential `Z_* = max({-5C} ∪ {x + min(P₀ s, t/4) | active cloud (x,s)})`. -/
noncomputable def globalZStar {K : ℕ} (C P0 t : ℝ) (st : TrackA.GameState K) : ℝ := by
  classical
  let activeClouds := (TrackA.cloudIndices st).filter (fun i => -5 * C ≤ (st.recs[i]).score)
  exact if h : activeClouds.Nonempty then
    max (-5 * C) (activeClouds.sup' h (fun i => cappedCloudVal P0 t (st.recs[i]).score (st.recs[i]).rate))
  else -5 * C

lemma neg_five_C_le_globalZStar {K : ℕ} (C P0 t : ℝ) (st : TrackA.GameState K) :
    -5 * C ≤ globalZStar C P0 t st := by
  classical
  unfold globalZStar
  dsimp only
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma cappedCloudVal_le_globalZStar {K : ℕ} (C P0 t : ℝ) (st : TrackA.GameState K)
    (i : Fin st.recs.length) {x s : ℝ} (hi : st.recs[i] = TrackA.Record.cloud x s)
    (hact : -5 * C ≤ x) :
    cappedCloudVal P0 t x s ≤ globalZStar C P0 t st := by
  classical
  let activeClouds := (TrackA.cloudIndices st).filter (fun j => -5 * C ≤ (st.recs[j]).score)
  have hmem : i ∈ activeClouds := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, ?_⟩
    · change (st.recs[i]).isCloud = true; rw [hi]; rfl
    · change -5 * C ≤ (st.recs[i]).score; rw [hi]; exact hact
  have hne : activeClouds.Nonempty := ⟨i, hmem⟩
  unfold globalZStar
  simp only [activeClouds, hne, ↓reduceDIte]
  refine le_trans ?_ (le_max_right _ _)
  have hle := Finset.le_sup' (f := fun j : Fin st.recs.length =>
    cappedCloudVal P0 t (st.recs[j]).score (st.recs[j]).rate) hmem
  have hval : cappedCloudVal P0 t (st.recs[i]).score (st.recs[i]).rate = cappedCloudVal P0 t x s := by
    rw [hi]; rfl
  rwa [hval] at hle

lemma globalZStar_le_iff {K : ℕ} (C P0 t V : ℝ) (st : TrackA.GameState K) :
    globalZStar C P0 t st ≤ V ↔
      -5 * C ≤ V ∧
      ∀ (i : Fin st.recs.length) (x s : ℝ),
        st.recs[i] = TrackA.Record.cloud x s → -5 * C ≤ x → cappedCloudVal P0 t x s ≤ V := by
  classical
  constructor
  · intro h
    refine ⟨(neg_five_C_le_globalZStar C P0 t st).trans h, fun i x s hi hact =>
      (cappedCloudVal_le_globalZStar C P0 t st i hi hact).trans h⟩
  · rintro ⟨h5, hall⟩
    unfold globalZStar
    dsimp only
    split_ifs with hne
    · refine max_le h5 ?_
      rw [Finset.sup'_le_iff]
      intro i hi
      have hfilt := Finset.mem_filter.mp hi
      have hcl := (Finset.mem_filter.mp hfilt.1).2
      cases hget : st.recs[i] with
      | cloud x s =>
        have hact : -5 * C ≤ x := by simpa [hget, TrackA.Record.score] using hfilt.2
        simpa [hget, TrackA.Record.score, TrackA.Record.rate] using hall i x s hget hact
      | atom _ => simp [hget, TrackA.Record.isCloud] at hcl
    · exact h5

lemma globalZStar_initState_le {K : ℕ} (hK : 1 ≤ K) {C P0 t R : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hR : 0 ≤ R) :
    globalZStar C P0 t (TrackA.initState K hK R hR) ≤ t / 4 := by
  rw [globalZStar_le_iff]
  refine ⟨by linarith, ?_⟩
  intro i x s hi _
  let z0 : Fin (TrackA.initState K hK R hR).recs.length := ⟨0, by simp [TrackA.initState]⟩
  have h0 : i = z0 := Fin.ext (by
    have := i.2; simp [TrackA.initState] at this; omega)
  subst h0
  have hget : (TrackA.initState K hK R hR).recs[z0] = TrackA.Record.cloud 0 R := rfl
  rw [hget, TrackA.Record.cloud.injEq] at hi
  rcases hi with ⟨rfl, rfl⟩
  unfold cappedCloudVal
  linarith [min_le_right (P0 * R) (t / 4)]

lemma globalZStar_reorg_le {K : ℕ} (C P0 t : ℝ) {st : TrackA.GameState K}
    (reorg : TrackA.ReorgMove K st) :
    globalZStar C P0 t reorg.next ≤ globalZStar C P0 t st := by
  rw [globalZStar_le_iff]
  refine ⟨neg_five_C_le_globalZStar C P0 t st, ?_⟩
  intro j x' s' hj hact
  have hv := reorg.valid j
  cases hp : st.recs[reorg.parent j] with
  | cloud x s =>
    simp only [hj, hp] at hv
    rcases hv with ⟨rfl, rfl⟩
    exact cappedCloudVal_le_globalZStar C P0 t st (reorg.parent j) hp hact
  | atom _ => simp [hj, hp] at hv

lemma globalZStar_update_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} {C P0 t h : ℝ}
    (hP0 : 0 ≤ P0) (hh : 0 ≤ h) {st : TrackA.GameState K} {assign : TrackA.MinAssign X st}
    (upd : TrackA.UpdateMove W K h st assign) :
    globalZStar C P0 t upd.next ≤ globalZStar C P0 t st := by
  rw [globalZStar_le_iff]
  refine ⟨neg_five_C_le_globalZStar C P0 t st, ?_⟩
  intro j x' s' hj hact
  have hv := upd.valid j
  cases hp : st.recs[upd.parent j] with
  | cloud x s =>
    simp only [hj, hp] at hv
    rcases hv with ⟨hsp0, _, _, hx', hs'⟩
    have hF := (TrackA.F_gain_bounds W hpos (assign.cloudDist (upd.parent j)) upd.Q hsp0).2
    have hx_le : x' ≤ x := by nlinarith
    have hs_le : s' ≤ s := by nlinarith
    have hact_p : -5 * C ≤ x := hact.trans hx_le
    have hcap : cappedCloudVal P0 t x' s' ≤ cappedCloudVal P0 t x s := by
      unfold cappedCloudVal
      have hm : min (P0 * s') (t / 4) ≤ min (P0 * s) (t / 4) :=
        min_le_min_right (t / 4) (mul_le_mul_of_nonneg_left hs_le hP0)
      linarith
    exact hcap.trans (cappedCloudVal_le_globalZStar C P0 t st (upd.parent j) hp hact_p)
  | atom _ => simp [hj, hp] at hv

/-! ### 3. DE §2 Root Lower Bound `V_KD (W^A) K n R ≥ -W.L - 1` (`K ≥ 3`) & Active-Record Invariant -/

lemma smooth_prob_common_log_ge {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) {A : ℝ} (hA : Real.log 2 ≤ A) {a : X} {y : Y} (hwy : 0 < W.prob a y) :
    -W.L - 1 ≤ Real.log ((W.smooth A (le_trans (Real.log_nonneg (by norm_num)) hA)).prob a y) := by
  have hA0 : 0 ≤ A := le_trans (Real.log_nonneg (by norm_num)) hA
  have hexp_le : Real.exp (-A) ≤ 1 / 2 := by
    have h : Real.exp (-A) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hA)
    rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num), ← one_div] at h
    exact h
  have hprob_ge : (1 / 2 : ℝ) * W.minPos ≤ (W.smooth A hA0).prob a y := by
    dsimp [DMC.smooth]
    have hm : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hterm : 0 ≤ Real.exp (-A) / (Fintype.card Y : ℝ) := by positivity
    have h1 : 1 / 2 ≤ 1 - Real.exp (-A) := by linarith
    have h2 : W.minPos ≤ W.prob a y := W.minPos_le hwy
    nlinarith [W.minPos_pos]
  have hlog := Real.log_le_log (by have := W.minPos_pos; positivity) hprob_ge
  rw [Real.log_mul (by norm_num) W.minPos_pos.ne', one_div, Real.log_inv] at hlog
  unfold DMC.L
  linarith [log_two_le_one]

/-- Three-record state `[cloud xc sc, atom x1, atom x2]` for the DE §2 root strategy. -/
private def threeRecState (K : ℕ) (hK : 3 ≤ K) (xc sc x1 x2 : ℝ) (hsc : 0 ≤ sc) :
    TrackA.GameState K where
  recs := [TrackA.Record.cloud xc sc, TrackA.Record.atom x1, TrackA.Record.atom x2]
  len_pos := by simp
  len_le := by simpa using hK
  has_cloud := ⟨TrackA.Record.cloud xc sc, by simp, rfl⟩
  rate_nonneg := by
    intro x s hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, TrackA.Record.cloud.injEq,
      reduceCtorEq] at hm
    rcases hm with ⟨_, rfl⟩
    exact hsc

/-- Initial reorganization from `[cloud 0 R]` to `[cloud 0 R, atom 0, atom 0]`. -/
private def initToThreeReorg (K : ℕ) (hK : 3 ≤ K) (R : ℝ) (hR : 0 ≤ R) :
    TrackA.ReorgMove K (TrackA.initState K (by omega) R hR) where
  next := threeRecState K hK 0 R 0 0 hR
  parent _ := ⟨0, by simp [TrackA.initState]⟩
  valid j := by
    fin_cases j <;> simp [threeRecState, TrackA.initState]
  atom_inj j₁ _ hat _ := by
    simp [TrackA.initState, TrackA.Record.isCloud] at hat

/-- Single-step update move on `threeRecState` choosing a common positive output `y₀` for the two atoms. -/
private noncomputable def threeRecUpdateMove {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {A : ℝ} (hA0 : 0 ≤ A)
    (K : ℕ) (hK : 3 ≤ K) (h xc sc x1 x2 : ℝ) (hsc : 0 ≤ sc)
    (assign : TrackA.MinAssign X (threeRecState K hK xc sc x1 x2 hsc)) :
    TrackA.UpdateMove (W.smooth A hA0) K h (threeRecState K hK xc sc x1 x2 hsc) assign :=
  let a1 := assign.atomInput ⟨1, by simp [threeRecState]⟩
  let a2 := assign.atomInput ⟨2, by simp [threeRecState]⟩
  let y0 := Classical.choose (hpi a1 a2)
  let Q := Simplex.pure y0
  let xc' := xc + h * TrackA.F_gain (W.smooth A hA0)
    (assign.cloudDist ⟨0, by simp [threeRecState]⟩) Q 0
  let x1' := x1 + h * ∑ y : Y, Q y * Real.log ((W.smooth A hA0).prob a1 y)
  let x2' := x2 + h * ∑ y : Y, Q y * Real.log ((W.smooth A hA0).prob a2 y)
  { Q := Q
    next := threeRecState K hK xc' sc x1' x2' hsc
    parent := fun j => ⟨j.1, by simpa [threeRecState] using j.2⟩
    spend := fun _ => 0
    valid := fun j => by
      fin_cases j
      · simp [threeRecState, xc', (W.smooth A hA0).L_nonneg, hsc]
      · simp [threeRecState, x1', a1]
      · simp [threeRecState, x2', a2]
    atom_inj := fun _ _ _ heq => TrackA.fin_ext_val heq }

/-- Recursive 3-record `MaxStrategy` keeping `[cloud, atom x1, atom x2]` and choosing a common
    positive output for the two atoms' inputs at every step. -/
private noncomputable def threeRecStrategy {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {A : ℝ} (hA0 : 0 ≤ A)
    (K : ℕ) (hK : 3 ≤ K) :
    ∀ (hs : List ℝ) (xc sc x1 x2 : ℝ) (hsc : 0 ≤ sc),
      TrackA.MaxStrategy (W.smooth A hA0) K hs (threeRecState K hK xc sc x1 x2 hsc)
  | [], _, _, _, _, _ => .nil
  | h :: hs, xc, sc, x1, x2, hsc =>
    .cons (TrackA.ReorgMove.id (threeRecState K hK xc sc x1 x2 hsc))
      (fun assign => threeRecUpdateMove W hpi hA0 K hK h xc sc x1 x2 hsc assign)
      (fun assign =>
        let a1 := assign.atomInput ⟨1, by simp [TrackA.ReorgMove.id, threeRecState]⟩
        let a2 := assign.atomInput ⟨2, by simp [TrackA.ReorgMove.id, threeRecState]⟩
        let y0 := Classical.choose (hpi a1 a2)
        let Q := Simplex.pure y0
        let xc' := xc + h * TrackA.F_gain (W.smooth A hA0)
          (assign.cloudDist ⟨0, by simp [TrackA.ReorgMove.id, threeRecState]⟩) Q 0
        let x1' := x1 + h * ∑ y : Y, Q y * Real.log ((W.smooth A hA0).prob a1 y)
        let x2' := x2 + h * ∑ y : Y, Q y * Real.log ((W.smooth A hA0).prob a2 y)
        threeRecStrategy W hpi hA0 K hK hs xc' sc x1' x2' hsc)

private lemma threeRecStrategy_payoff_ge {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting) {A : ℝ} (hA : Real.log 2 ≤ A)
    (K : ℕ) (hK : 3 ≤ K) :
    ∀ (hs : List ℝ), (∀ h ∈ hs, 0 ≤ h) →
      ∀ (xc sc x1 x2 : ℝ) (hsc : 0 ≤ sc)
        (minStrat : TrackA.MinStrategy (W.smooth A (le_trans (Real.log_nonneg (by norm_num)) hA))
          K hs (threeRecState K hK xc sc x1 x2 hsc)),
      min x1 x2 - hs.sum * (W.L + 1) ≤
        TrackA.realizedPayoff
          (threeRecStrategy W hpi (le_trans (Real.log_nonneg (by norm_num)) hA) K hK hs xc sc x1 x2 hsc)
          minStrat
  | [], _, xc, sc, x1, x2, hsc, minStrat => by
    cases minStrat
    simp only [TrackA.realizedPayoff, List.sum_nil, zero_mul, sub_zero]
    exact TrackA.le_terminalVal_of_atoms (threeRecState K hK xc sc x1 x2 hsc)
      (i := ⟨1, by simp [threeRecState]⟩) (j := ⟨2, by simp [threeRecState]⟩)
      (by intro h; exact absurd (congrArg Fin.val h) (by norm_num)) rfl rfl
  | h :: hs, hnn, xc, sc, x1, x2, hsc, minStrat => by
    have hh : 0 ≤ h := hnn h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn r (List.mem_cons_of_mem h hr)
    cases minStrat with
    | cons assign nextMin =>
      let st := threeRecState K hK xc sc x1 x2 hsc
      let a : TrackA.MinAssign X st := assign (TrackA.ReorgMove.id st)
      let a1 := a.atomInput ⟨1, by simp [st, threeRecState]⟩
      let a2 := a.atomInput ⟨2, by simp [st, threeRecState]⟩
      let y0 := Classical.choose (hpi a1 a2)
      have hy0 := Classical.choose_spec (hpi a1 a2)
      let hA0 : 0 ≤ A := le_trans (Real.log_nonneg (by norm_num)) hA
      let upd := threeRecUpdateMove W hpi hA0 K hK h xc sc x1 x2 hsc a
      let xc' := xc + h * TrackA.F_gain (W.smooth A hA0) (a.cloudDist ⟨0, by simp [st, threeRecState]⟩) (Simplex.pure y0) 0
      let x1' := x1 + h * ∑ y : Y, Simplex.pure y0 y * Real.log ((W.smooth A hA0).prob a1 y)
      let x2' := x2 + h * ∑ y : Y, Simplex.pure y0 y * Real.log ((W.smooth A hA0).prob a2 y)
      have hlog1 : ∑ y : Y, Simplex.pure y0 y * Real.log ((W.smooth A hA0).prob a1 y) =
          Real.log ((W.smooth A hA0).prob a1 y0) := by
        rw [Finset.sum_eq_single y0]
        · simp [Simplex.pure]
        · intro y _ hy; simp [Simplex.pure, hy]
        · intro hm; exact absurd (Finset.mem_univ y0) hm
      have hlog2 : ∑ y : Y, Simplex.pure y0 y * Real.log ((W.smooth A hA0).prob a2 y) =
          Real.log ((W.smooth A hA0).prob a2 y0) := by
        rw [Finset.sum_eq_single y0]
        · simp [Simplex.pure]
        · intro y _ hy; simp [Simplex.pure, hy]
        · intro hm; exact absurd (Finset.mem_univ y0) hm
      have hb1 : -W.L - 1 ≤ Real.log ((W.smooth A hA0).prob a1 y0) :=
        smooth_prob_common_log_ge W hA hy0.1
      have hb2 : -W.L - 1 ≤ Real.log ((W.smooth A hA0).prob a2 y0) :=
        smooth_prob_common_log_ge W hA hy0.2
      have hih : min x1' x2' - hs.sum * (W.L + 1) ≤
          TrackA.realizedPayoff (threeRecStrategy W hpi hA0 K hK hs xc' sc x1' x2' hsc)
            (nextMin (TrackA.ReorgMove.id st) upd) :=
        threeRecStrategy_payoff_ge W hpi hA K hK hs hhs xc' sc x1' x2' hsc
          (nextMin (TrackA.ReorgMove.id st) upd)
      have hplay : TrackA.realizedPayoff (threeRecStrategy W hpi hA0 K hK (h :: hs) xc sc x1 x2 hsc)
            (.cons assign nextMin) =
          h * entropy (Simplex.pure y0) +
            TrackA.realizedPayoff (threeRecStrategy W hpi hA0 K hK hs xc' sc x1' x2' hsc)
              (nextMin (TrackA.ReorgMove.id st) upd) := rfl
      have hent : 0 ≤ entropy (Simplex.pure y0) := entropy_nonneg _
      have hmin_step : min x1 x2 - h * (W.L + 1) ≤ min x1' x2' := by
        dsimp [x1', x2']; rw [hlog1, hlog2]
        apply le_min
        · have := min_le_left x1 x2; nlinarith
        · have := min_le_right x1 x2; nlinarith
      rw [hplay, List.sum_cons]
      nlinarith

/-- **DE §2 Root Value Lower Bound (`K ≥ 3`)**:
    For any pairwise-intersecting `W`, `A ≥ ln 2`, `K ≥ 3`, and `R ≥ 0`,
    `-W.L - 1 ≤ V_KD (W.smooth A) K n R`. -/
theorem V_KD_smooth_ge_neg_L_sub_one {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpi : W.PairwiseIntersecting)
    {A : ℝ} (hA : Real.log 2 ≤ A) {K n : ℕ} (hK : 3 ≤ K) {R : ℝ} (hR : 0 ≤ R) :
    -W.L - 1 ≤
      TrackA.V_KD (W.smooth A (le_trans (Real.log_nonneg (by norm_num)) hA)) K n (by omega) R hR := by
  classical
  have hA0 : 0 ≤ A := le_trans (Real.log_nonneg (by norm_num)) hA
  have hpos := W.smooth_isStrictlyPositive A hA0
  cases n with
  | zero =>
    unfold TrackA.V_KD
    simp only [List.replicate_zero, TrackA.gameVal, TrackA.terminalVal_initState]
    linarith [W.L_nonneg]
  | succ m =>
    let h : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    let hs : List ℝ := List.replicate m h
    have hrep : List.replicate (m + 1) h = h :: hs := rfl
    have hnn_all : ∀ r ∈ h :: hs, 0 ≤ r := TrackA.replicate_nonneg (m + 1)
    have hh : 0 ≤ h := hnn_all h List.mem_cons_self
    have hhs : ∀ r ∈ hs, 0 ≤ r := fun r hr => hnn_all r (List.mem_cons_of_mem h hr)
    let reorg0 := initToThreeReorg K hK R hR
    let strat0 : TrackA.MaxStrategy (W.smooth A hA0) K (List.replicate (m + 1) h)
        (TrackA.initState K (by omega) R hR) :=
      .cons reorg0
        (fun assign => threeRecUpdateMove W hpi hA0 K hK h 0 R 0 0 hR assign)
        (fun assign =>
          let a1 := assign.atomInput ⟨1, by simp [reorg0, initToThreeReorg, threeRecState]⟩
          let a2 := assign.atomInput ⟨2, by simp [reorg0, initToThreeReorg, threeRecState]⟩
          let y0 := Classical.choose (hpi a1 a2)
          let Q := Simplex.pure y0
          let xc' := 0 + h * TrackA.F_gain (W.smooth A hA0)
            (assign.cloudDist ⟨0, by simp [reorg0, initToThreeReorg, threeRecState]⟩) Q 0
          let x1' := 0 + h * ∑ y : Y, Q y * Real.log ((W.smooth A hA0).prob a1 y)
          let x2' := 0 + h * ∑ y : Y, Q y * Real.log ((W.smooth A hA0).prob a2 y)
          threeRecStrategy W hpi hA0 K hK hs xc' R x1' x2' hR)
    apply TrackA.V_KD_lower_of_strategy (W.smooth A hA0) hpos K (m + 1) (by omega) R hR strat0
    intro minStrat
    cases minStrat with
    | cons assign nextMin =>
      let a : TrackA.MinAssign X (threeRecState K hK 0 R 0 0 hR) := assign reorg0
      let a1 := a.atomInput ⟨1, by simp [threeRecState]⟩
      let a2 := a.atomInput ⟨2, by simp [threeRecState]⟩
      let y0 := Classical.choose (hpi a1 a2)
      have hy0 := Classical.choose_spec (hpi a1 a2)
      let upd0 := threeRecUpdateMove W hpi hA0 K hK h 0 R 0 0 hR a
      let xc' := 0 + h * TrackA.F_gain (W.smooth A hA0) (a.cloudDist ⟨0, by simp [threeRecState]⟩) (Simplex.pure y0) 0
      let x1' := 0 + h * ∑ y : Y, Simplex.pure y0 y * Real.log ((W.smooth A hA0).prob a1 y)
      let x2' := 0 + h * ∑ y : Y, Simplex.pure y0 y * Real.log ((W.smooth A hA0).prob a2 y)
      have hlog1 : ∑ y : Y, Simplex.pure y0 y * Real.log ((W.smooth A hA0).prob a1 y) =
          Real.log ((W.smooth A hA0).prob a1 y0) := by
        rw [Finset.sum_eq_single y0]
        · simp [Simplex.pure]
        · intro y _ hy; simp [Simplex.pure, hy]
        · intro hm; exact absurd (Finset.mem_univ y0) hm
      have hlog2 : ∑ y : Y, Simplex.pure y0 y * Real.log ((W.smooth A hA0).prob a2 y) =
          Real.log ((W.smooth A hA0).prob a2 y0) := by
        rw [Finset.sum_eq_single y0]
        · simp [Simplex.pure]
        · intro y _ hy; simp [Simplex.pure, hy]
        · intro hm; exact absurd (Finset.mem_univ y0) hm
      have hb1 := smooth_prob_common_log_ge W hA hy0.1
      have hb2 := smooth_prob_common_log_ge W hA hy0.2
      have hih : min x1' x2' - hs.sum * (W.L + 1) ≤
          TrackA.realizedPayoff (threeRecStrategy W hpi hA0 K hK hs xc' R x1' x2' hR)
            (nextMin reorg0 upd0) :=
        threeRecStrategy_payoff_ge W hpi hA K hK hs hhs xc' R x1' x2' hR (nextMin reorg0 upd0)
      have hplay : TrackA.realizedPayoff strat0 (.cons assign nextMin) =
          h * entropy (Simplex.pure y0) +
            TrackA.realizedPayoff (threeRecStrategy W hpi hA0 K hK hs xc' R x1' x2' hR)
              (nextMin reorg0 upd0) := rfl
      have hent : 0 ≤ entropy (Simplex.pure y0) := entropy_nonneg _
      have hsum_le : h + hs.sum ≤ 1 := by
        have h1 := TrackA.replicate_sum_le_one (m + 1)
        rw [hrep, List.sum_cons] at h1
        exact h1
      have hmin_step : -h * (W.L + 1) ≤ min x1' x2' := by
        dsimp [x1', x2']; rw [hlog1, hlog2]
        apply le_min <;> nlinarith
      rw [hplay]
      nlinarith [W.L_nonneg]

/-! ### 4. Active Records and DE §2 Invariant -/

/-- A record is active if its log-score is at least `-5C` (DE §2 line 29). -/
def isActive (C : ℝ) (r : TrackA.Record) : Prop := -5 * C ≤ r.score

/-- Finset of active record indices in `st`. -/
noncomputable def activeIndices {K : ℕ} (C : ℝ) (st : TrackA.GameState K) :
    Finset (Fin st.recs.length) := by
  classical
  exact Finset.univ.filter (fun i => isActive C st.recs[i])

/-- Finset of active cloud indices in `st`. -/
noncomputable def activeCloudIndices {K : ℕ} (C : ℝ) (st : TrackA.GameState K) :
    Finset (Fin st.recs.length) := by
  classical
  exact (TrackA.cloudIndices st).filter (fun i => isActive C st.recs[i])

/-- Finset of active atom indices in `st`. -/
noncomputable def activeAtomIndices {K : ℕ} (C : ℝ) (st : TrackA.GameState K) :
    Finset (Fin st.recs.length) := by
  classical
  exact Finset.univ.filter (fun i => (st.recs[i]).isCloud = false ∧ isActive C st.recs[i])

/-- DE §2 active-core invariant: at least 1 active cloud OR at least 2 active atoms. -/
def hasActiveCore {K : ℕ} (C : ℝ) (st : TrackA.GameState K) : Prop :=
  (activeCloudIndices C st).Nonempty ∨ 2 ≤ (activeAtomIndices C st).card

lemma activeIndices_nonempty_of_core {K : ℕ} {C : ℝ} {st : TrackA.GameState K}
    (hcore : hasActiveCore C st) : (activeIndices C st).Nonempty := by
  classical
  rcases hcore with ⟨i, hi⟩ | hcard
  · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩⟩
  · have hpos : 0 < (activeAtomIndices C st).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩⟩

/-- Peak active cloud score `M = max_{active cloud} x`. -/
noncomputable def peakCloudScore {K : ℕ} (C : ℝ) (st : TrackA.GameState K)
    (h : (activeCloudIndices C st).Nonempty) : ℝ :=
  (activeCloudIndices C st).sup' h (fun i => (st.recs[i]).score)

lemma score_le_peakCloudScore {K : ℕ} (C : ℝ) (st : TrackA.GameState K)
    (h : (activeCloudIndices C st).Nonempty) {i : Fin st.recs.length}
    (hi : i ∈ activeCloudIndices C st) :
    (st.recs[i]).score ≤ peakCloudScore C st h :=
  Finset.le_sup' (fun j : Fin st.recs.length => (st.recs[j]).score) hi

lemma activeIndices_split {K : ℕ} (C : ℝ) (st : TrackA.GameState K) (i : Fin st.recs.length) :
    i ∈ activeIndices C st ↔ i ∈ activeCloudIndices C st ∨ i ∈ activeAtomIndices C st := by
  classical
  simp only [activeIndices, activeCloudIndices, activeAtomIndices, TrackA.cloudIndices,
    Finset.mem_filter, Finset.mem_univ, true_and]
  cases (st.recs[i]).isCloud <;> simp

/-- DE §2: If `terminalVal st ≥ -W.L - 1 - log |Y|` and all cloud rates are `≤ R`,
    then `terminalVal st` is attained by an active cloud or a pair of distinct active atoms
    (reusing `RateChecks.Boundary.active_boundary`), hence `hasActiveCore C st` holds. -/
theorem terminalVal_attained_by_active {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W : DMC X Y) {K : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (st : TrackA.GameState K)
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (hterm : -W.L - 1 - Real.log (Fintype.card Y : ℝ) ≤ TrackA.terminalVal st) :
    (∃ i ∈ activeCloudIndices (C_DD W R) st, TrackA.terminalVal st = (st.recs[i]).upperVal) ∨
    (∃ i ∈ activeAtomIndices (C_DD W R) st, ∃ j ∈ activeAtomIndices (C_DD W R) st,
      i ≠ j ∧ TrackA.terminalVal st = min (st.recs[i]).score (st.recs[j]).score) := by
  classical
  set C := C_DD W R
  have hC_ge : W.L + 1 + Real.log (Fintype.card Y : ℝ) + R < 5 * C := by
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
  -- Determine whether `terminalVal st` equals `cloudMax st` or `secondMax st`.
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
          (A := W.L) (B := Real.log (Fintype.card Y : ℝ))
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

lemma hasActiveCore_of_terminalVal_ge {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W : DMC X Y) {K : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (st : TrackA.GameState K)
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (hterm : -W.L - 1 - Real.log (Fintype.card Y : ℝ) ≤ TrackA.terminalVal st) :
    hasActiveCore (C_DD W R) st := by
  rcases terminalVal_attained_by_active W hR st hrate hterm with ⟨i, hi, _⟩ | ⟨i, hi, j, hj, hne, _⟩
  · exact Or.inl ⟨i, hi⟩
  · right
    have hsub : ({i, j} : Finset (Fin st.recs.length)) ⊆ activeAtomIndices (C_DD W R) st := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    have hcard : ({i, j} : Finset (Fin st.recs.length)).card = 2 := Finset.card_pair hne
    exact hcard ▸ Finset.card_le_card hsub

/-- Backwards persistence of `hasActiveCore` across a `ReorgMove`. -/
lemma hasActiveCore_of_reorg {K : ℕ} (C : ℝ) {st : TrackA.GameState K}
    (reorg : TrackA.ReorgMove K st) (hnext : hasActiveCore C reorg.next) :
    hasActiveCore C st := by
  classical
  rcases hnext with ⟨j, hj⟩ | hcard
  · left
    have hfilt := Finset.mem_filter.mp hj
    have hcl := (Finset.mem_filter.mp hfilt.1).2
    have hv := reorg.valid j
    cases h1 : reorg.next.recs[j] with
    | cloud x' s' =>
      cases h0 : st.recs[reorg.parent j] with
      | cloud x s =>
        simp only [h1, h0] at hv
        rcases hv with ⟨rfl, rfl⟩
        refine ⟨reorg.parent j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
        · change (st.recs[reorg.parent j]).isCloud = true; rw [h0]; rfl
        · simpa [isActive, h1, h0, TrackA.Record.score] using hfilt.2
      | atom _ => simp [h1, h0] at hv
    | atom _ => simp [h1, TrackA.Record.isCloud] at hcl
  · obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (activeAtomIndices C reorg.next).card)
    have hf1 := (Finset.mem_filter.mp hj₁).2
    have hf2 := (Finset.mem_filter.mp hj₂).2
    have hv1 := reorg.valid j₁
    have hv2 := reorg.valid j₂
    cases hp1 : st.recs[reorg.parent j₁] with
    | cloud x₁ s₁ =>
      left
      cases h1 : reorg.next.recs[j₁] with
      | cloud _ _ => simp [h1, TrackA.Record.isCloud] at hf1
      | atom x₁' =>
        simp only [h1, hp1] at hv1; subst hv1
        refine ⟨reorg.parent j₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
        · change (st.recs[reorg.parent j₁]).isCloud = true; rw [hp1]; rfl
        · simpa [isActive, h1, hp1, TrackA.Record.score] using hf1.2
    | atom x₁ =>
      cases hp2 : st.recs[reorg.parent j₂] with
      | cloud x₂ s₂ =>
        left
        cases h2 : reorg.next.recs[j₂] with
        | cloud _ _ => simp [h2, TrackA.Record.isCloud] at hf2
        | atom x₂' =>
          simp only [h2, hp2] at hv2; subst hv2
          refine ⟨reorg.parent j₂, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
          · change (st.recs[reorg.parent j₂]).isCloud = true; rw [hp2]; rfl
          · simpa [isActive, h2, hp2, TrackA.Record.score] using hf2.2
      | atom x₂ =>
        right
        have hpne : reorg.parent j₁ ≠ reorg.parent j₂ := by
          intro heq
          have hat1 : (st.recs[reorg.parent j₁]).isCloud = false := by rw [hp1]; rfl
          exact hne (reorg.atom_inj j₁ j₂ hat1 heq)
        have hm1 : reorg.parent j₁ ∈ activeAtomIndices C st := by
          cases h1 : reorg.next.recs[j₁] with
          | cloud _ _ => simp [h1, TrackA.Record.isCloud] at hf1
          | atom x₁' =>
            simp only [h1, hp1] at hv1; subst hv1
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · change (st.recs[reorg.parent j₁]).isCloud = false; rw [hp1]; rfl
            · simpa [isActive, h1, hp1, TrackA.Record.score] using hf1.2
        have hm2 : reorg.parent j₂ ∈ activeAtomIndices C st := by
          cases h2 : reorg.next.recs[j₂] with
          | cloud _ _ => simp [h2, TrackA.Record.isCloud] at hf2
          | atom x₂' =>
            simp only [h2, hp2] at hv2; subst hv2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · change (st.recs[reorg.parent j₂]).isCloud = false; rw [hp2]; rfl
            · simpa [isActive, h2, hp2, TrackA.Record.score] using hf2.2
        have hsub : ({reorg.parent j₁, reorg.parent j₂} : Finset _) ⊆ activeAtomIndices C st := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        exact (Finset.card_pair hpne) ▸ Finset.card_le_card hsub

/-- Backwards persistence of `hasActiveCore` across an `UpdateMove`. -/
lemma hasActiveCore_of_update {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} (hpos : W.IsStrictlyPositive) {K : ℕ} (C : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {st : TrackA.GameState K} {assign : TrackA.MinAssign X st}
    (upd : TrackA.UpdateMove W K h st assign) (hnext : hasActiveCore C upd.next) :
    hasActiveCore C st := by
  classical
  rcases hnext with ⟨j, hj⟩ | hcard
  · left
    have hfilt := Finset.mem_filter.mp hj
    have hcl := (Finset.mem_filter.mp hfilt.1).2
    have hv := upd.valid j
    cases h1 : upd.next.recs[j] with
    | cloud x' s' =>
      cases h0 : st.recs[upd.parent j] with
      | cloud x s =>
        simp only [h1, h0] at hv
        have hF := (TrackA.F_gain_bounds W hpos (assign.cloudDist (upd.parent j)) upd.Q hv.1).2
        have hact' : -5 * C ≤ x' := by simpa [isActive, h1, TrackA.Record.score] using hfilt.2
        have hact : -5 * C ≤ x := by nlinarith [hv.2.2.2.1]
        refine ⟨upd.parent j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
        · change (st.recs[upd.parent j]).isCloud = true; rw [h0]; rfl
        · simpa [isActive, h0, TrackA.Record.score] using hact
      | atom _ => simp [h1, h0] at hv
    | atom _ => simp [h1, TrackA.Record.isCloud] at hcl
  · right
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (activeAtomIndices C upd.next).card)
    have hpar_atom : ∀ j ∈ activeAtomIndices C upd.next, upd.parent j ∈ activeAtomIndices C st := by
      intro j hj
      have hf := (Finset.mem_filter.mp hj).2
      have hv := upd.valid j
      cases h1 : upd.next.recs[j] with
      | cloud _ _ => simp [h1, TrackA.Record.isCloud] at hf
      | atom x' =>
        cases h0 : st.recs[upd.parent j] with
        | cloud _ _ => simp [h1, h0] at hv
        | atom x =>
          simp only [h1, h0] at hv
          have hlog : ∑ y : Y, upd.Q y * Real.log (W.prob (assign.atomInput (upd.parent j)) y) ≤ 0 :=
            Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (upd.Q.nonneg y) (W.log_prob_le_zero _ y))
          have hact' : -5 * C ≤ x' := by simpa [isActive, h1, TrackA.Record.score] using hf.2
          have hact : -5 * C ≤ x := by nlinarith
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · change (st.recs[upd.parent j]).isCloud = false; rw [h0]; rfl
          · simpa [isActive, h0, TrackA.Record.score] using hact
    have hm1 := hpar_atom j₁ hj₁
    have hm2 := hpar_atom j₂ hj₂
    have hpne : upd.parent j₁ ≠ upd.parent j₂ := by
      intro heq
      have hat1 : (st.recs[upd.parent j₁]).isCloud = false := (Finset.mem_filter.mp hm1).2.1
      exact hne (upd.atom_inj j₁ j₂ hat1 heq)
    have hsub : ({upd.parent j₁, upd.parent j₂} : Finset _) ⊆ activeAtomIndices C st := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    exact (Finset.card_pair hpne) ▸ Finset.card_le_card hsub

/-- Cloud rates remain bounded by `R` across `ReorgMove`. -/
lemma rate_le_of_reorg {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {st : TrackA.GameState K}
    (hr : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R) (reorg : TrackA.ReorgMove K st) :
    ∀ j : Fin reorg.next.recs.length, (reorg.next.recs[j]).rate ≤ R := by
  intro j
  have hv := reorg.valid j
  cases h1 : reorg.next.recs[j] with
  | cloud x' s' =>
    cases h0 : st.recs[reorg.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv; rcases hv with ⟨rfl, rfl⟩
      simpa [h0, TrackA.Record.rate] using hr (reorg.parent j)
    | atom _ => simp [h1, h0] at hv
  | atom _ => simpa [TrackA.Record.rate] using hR

/-- Cloud rates remain bounded by `R` across `UpdateMove`. -/
lemma rate_le_of_update {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DMC X Y} {K : ℕ} {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h)
    {st : TrackA.GameState K} {assign : TrackA.MinAssign X st}
    (hr : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R) (upd : TrackA.UpdateMove W K h st assign) :
    ∀ j : Fin upd.next.recs.length, (upd.next.recs[j]).rate ≤ R := by
  intro j
  have hv := upd.valid j
  cases h1 : upd.next.recs[j] with
  | cloud x' s' =>
    cases h0 : st.recs[upd.parent j] with
    | cloud x s =>
      simp only [h1, h0] at hv
      have hs : s ≤ R := by simpa [h0, TrackA.Record.rate] using hr (upd.parent j)
      dsimp [TrackA.Record.rate]; nlinarith [hv.1, hv.2.2.2.2]
    | atom _ => simp [h1, h0] at hv
  | atom _ => simpa [TrackA.Record.rate] using hR

lemma isCloud_of_mem_activeCloudIndices {K : ℕ} {C : ℝ} {st : TrackA.GameState K}
    {i : Fin st.recs.length} (hi : i ∈ activeCloudIndices C st) :
    (st.recs[i]).isCloud = true := by
  classical
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2

lemma isAtom_of_mem_activeAtomIndices {K : ℕ} {C : ℝ} {st : TrackA.GameState K}
    {i : Fin st.recs.length} (hi : i ∈ activeAtomIndices C st) :
    (st.recs[i]).isCloud = false := by
  classical
  exact (Finset.mem_filter.mp hi).2.1

/-! ### 5. Static Finite Reference Slots `RefSlot R w K` (DE §5) -/

/-- Static history-independent finite reference slot index (DE §5 & DF §6). -/
inductive RefSlot (R w : ℝ) (K : ℕ) where
  | rankCloud (bs : Fin (Nat.floor (R / w) + 1)) (br : Fin (Nat.floor ((R + 1) / w) + 1))
  | avgCloud
  | rankAtom
  | direct (idx : Fin K)

noncomputable instance instDecidableEqRefSlot (R w : ℝ) (K : ℕ) : DecidableEq (RefSlot R w K) :=
  Classical.decEq _

/-- Explicit equivalence witnessing `Fintype (RefSlot R w K)` and its exact cardinality. -/
noncomputable def refSlotEquiv (R w : ℝ) (K : ℕ) :
    RefSlot R w K ≃
      (Fin (Nat.floor (R / w) + 1) × Fin (Nat.floor ((R + 1) / w) + 1)) ⊕ Unit ⊕ Unit ⊕ Fin K where
  toFun
    | .rankCloud bs br => Sum.inl (bs, br)
    | .avgCloud => Sum.inr (Sum.inl ())
    | .rankAtom => Sum.inr (Sum.inr (Sum.inl ()))
    | .direct idx => Sum.inr (Sum.inr (Sum.inr idx))
  invFun
    | Sum.inl (bs, br) => .rankCloud bs br
    | Sum.inr (Sum.inl ()) => .avgCloud
    | Sum.inr (Sum.inr (Sum.inl ())) => .rankAtom
    | Sum.inr (Sum.inr (Sum.inr idx)) => .direct idx
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨⟩ | ⟨⟩ | _ <;> rfl

noncomputable instance instFintypeRefSlot (R w : ℝ) (K : ℕ) : Fintype (RefSlot R w K) :=
  Fintype.ofEquiv _ (refSlotEquiv R w K).symm

lemma card_refSlot (R w : ℝ) (K : ℕ) :
    Fintype.card (RefSlot R w K) =
      (Nat.floor (R / w) + 1) * (Nat.floor ((R + 1) / w) + 1) + 2 + K := by
  rw [Fintype.card_congr (refSlotEquiv R w K)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  omega

/-- DE §5 line 61: number of rank-cloud bins is at most `4 C^2 t^{-160}`. -/
lemma rankCloud_bins_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) :
    (((Nat.floor (R / p.w) + 1) * (Nat.floor ((R + 1) / p.w) + 1) : ℕ) : ℝ) ≤
      4 * p.C ^ 2 / p.t ^ 160 := by
  have hw : 0 < p.w := p.w_pos
  have hC : 0 < p.C := p.C_pos
  have hw1 : p.w ≤ 1 := by unfold TrackBParams.w; exact pow_le_one₀ p.ht_pos.le p.t_le_one
  have h1 : (Nat.floor (R / p.w) : ℝ) + 1 ≤ 2 * p.C / p.w := by
    have hfl : (Nat.floor (R / p.w) : ℝ) ≤ R / p.w := Nat.floor_le (div_nonneg p.hR hw.le)
    have hRle : R + p.w ≤ 2 * p.C := by linarith [p.R_le_C, p.C_ge_103]
    have hdiv : R / p.w + 1 = (R + p.w) / p.w := by field_simp [hw.ne']
    linarith [div_le_div_of_nonneg_right hRle hw.le]
  have h2 : (Nat.floor ((R + 1) / p.w) : ℝ) + 1 ≤ 2 * p.C / p.w := by
    have hfl : (Nat.floor ((R + 1) / p.w) : ℝ) ≤ (R + 1) / p.w :=
      Nat.floor_le (div_nonneg (by linarith [p.hR]) hw.le)
    have hRle : R + 1 + p.w ≤ 2 * p.C := by linarith [p.R_le_C, p.C_ge_103]
    have hdiv : (R + 1) / p.w + 1 = (R + 1 + p.w) / p.w := by field_simp [hw.ne']
    linarith [div_le_div_of_nonneg_right hRle hw.le]
  push_cast
  have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
  have heq : (2 * p.C / p.w) * (2 * p.C / p.w) = 4 * p.C ^ 2 / p.t ^ 160 := by
    unfold TrackBParams.w; field_simp [p.ht_pos.ne']; norm_num
  linarith

lemma card_refSlot_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) :
    (Fintype.card (RefSlot R p.w p.K) : ℝ) ≤ 4 * p.C ^ 2 / p.t ^ 160 + 2 + (p.K : ℝ) := by
  rw [card_refSlot]
  have h := rankCloud_bins_le p
  push_cast at h ⊢
  linarith

/-! ### 6. Ranked Real-Tree Scores, `MatchState`, Cost Table, and DE §§3–5 Lemmas -/

/-- Normalized real score `Y_i = ln(w_i) / n` (valid for alive messages `w_i > 0`). -/
noncomputable def realScore (n : ℕ) {M : ℕ} (w : Fin M → ℝ) (i : Fin M) : ℝ :=
  Real.log (w i) / (n : ℝ)

/-- 1-indexed `k`-th highest message index under descending sort of `w`. -/
noncomputable def rankIdx {M : ℕ} (w : Fin M → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) : Fin M :=
  descPerm w ⟨k - 1, by omega⟩

/-- Likelihood of the `k`-th highest message. -/
noncomputable def rankWeight {M : ℕ} (w : Fin M → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) : ℝ :=
  w (rankIdx w k hk1 hkM)

/-- Normalized score `Y_{(k)}` of the `k`-th highest message. -/
noncomputable def rankScore (n : ℕ) {M : ℕ} (w : Fin M → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) : ℝ :=
  realScore n w (rankIdx w k hk1 hkM)

/-- Finset of the top `k` messages under descending sort of `w`. -/
noncomputable def topSet {M : ℕ} (w : Fin M → ℝ) (k : ℕ) : Finset (Fin M) :=
  (Finset.univ.filter (fun r : Fin M => r.1 < k)).image (descPerm w)

lemma card_topSet {M : ℕ} (w : Fin M → ℝ) {k : ℕ} (hk : k ≤ M) :
    (topSet w k).card = k := by
  unfold topSet
  rw [Finset.card_image_of_injective _ (descPerm w).injective]
  have hbij : (Finset.univ.filter (fun r : Fin M => r.1 < k)).card = (Finset.univ : Finset (Fin k)).card := by
    apply Finset.card_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h; exact Fin.ext (congrArg (Fin.val (n := k)) h)
    · intro j _
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

lemma rankWeight_anti {M : ℕ} (w : Fin M → ℝ) {k₁ k₂ : ℕ}
    (h1 : 1 ≤ k₁) (h2 : k₁ ≤ k₂) (hM : k₂ ≤ M) :
    rankWeight w k₂ (by omega) hM ≤ rankWeight w k₁ h1 (by omega) := by
  unfold rankWeight rankIdx
  exact descPerm_antitone w (show (⟨k₁ - 1, by omega⟩ : Fin M) ≤ ⟨k₂ - 1, by omega⟩ by
    simp only [Fin.le_def]; omega)

lemma rankScore_anti {n M : ℕ} (w : Fin M → ℝ) {k₁ k₂ : ℕ}
    (h1 : 1 ≤ k₁) (h2 : k₁ ≤ k₂) (hM : k₂ ≤ M)
    (hpos2 : 0 < rankWeight w k₂ (by omega) hM) :
    rankScore n w k₂ (by omega) hM ≤ rankScore n w k₁ h1 (by omega) := by
  unfold rankScore realScore
  exact div_le_div_of_nonneg_right
    (Real.log_le_log hpos2 (rankWeight_anti w h1 h2 hM)) (Nat.cast_nonneg n)

lemma weight_ge_rankWeight_of_mem_topSet {M : ℕ} (w : Fin M → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k ≤ M) {i : Fin M} (hi : i ∈ topSet w k) :
    rankWeight w k hk1 hkM ≤ w i := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
  have hrlt : r.1 < k := (Finset.mem_filter.mp hr).2
  unfold rankWeight rankIdx
  exact descPerm_antitone w (show r ≤ ⟨k - 1, by omega⟩ by simp only [Fin.le_def]; omega)

/-- Average real score `\bar Y` of the top `T` messages (DE §3). -/
noncomputable def avgTopScore (n : ℕ) {M : ℕ} (w : Fin M → ℝ) (T : ℕ) : ℝ :=
  (∑ i ∈ topSet w T, realScore n w i) / (T : ℝ)

lemma realScore_le_zero {n M : ℕ} {w : Fin M → ℝ} (hnn : ∀ i, 0 ≤ w i) (hle : ∀ i, w i ≤ 1)
    (i : Fin M) : realScore n w i ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (hnn i) (hle i)) (Nat.cast_nonneg n)

lemma avgTopScore_le_zero {n M T : ℕ} {w : Fin M → ℝ}
    (hnn : ∀ i, 0 ≤ w i) (hle : ∀ i, w i ≤ 1) :
    avgTopScore n w T ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (Finset.sum_nonpos (fun i _ => realScore_le_zero hnn hle i))
    (Nat.cast_nonneg T)

/-- Real reference attached to a cloud record. -/
inductive CloudRef (M : ℕ) where
  | rank (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M)
  | avg
  deriving DecidableEq

/-- Real reference attached to an atom record. -/
inductive AtomRef (M : ℕ) where
  | rank (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M)
  | direct (msg : Fin M)
  deriving DecidableEq

/-- Reference union type for active game records. -/
inductive RecordRef (M : ℕ) where
  | cloud (ref : CloudRef M)
  | atom (ref : AtomRef M)
  deriving DecidableEq

/-- DE §3 cost table for the 4 matching categories. -/
noncomputable def rankCloudCost {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n : ℕ) {M : ℕ} (w : Fin M → ℝ)
    (x s : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) : ℝ :=
  x + aBonus p.t p.s0 s + psiDE p.P p.σ (s - Real.log (k : ℝ) / (n : ℝ)) - rankScore n w k hk1 hkM

noncomputable def avgCloudCost {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n T : ℕ) {M : ℕ} (w : Fin M → ℝ)
    (x s : ℝ) : ℝ :=
  x + aBonus p.t p.s0 s + p.P * s - 3 * p.P * p.σ - avgTopScore n w T

noncomputable def rankAtomCost {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n : ℕ) {M : ℕ} (w : Fin M → ℝ)
    (x : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) : ℝ :=
  x - 6 * p.t - Real.log (k : ℝ) / (n : ℝ) - rankScore n w k hk1 hkM

noncomputable def directAtomCost {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n : ℕ) {M : ℕ} (w : Fin M → ℝ)
    (x : ℝ) (msg : Fin M) : ℝ :=
  x - 6 * p.t - 2 * p.σ - realScore n w msg

/-- Valid matching state at a segment boundary (DE §3). -/
structure MatchState {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n M T : ℕ)
    (st : TrackA.GameState p.K) (w : Fin M → ℝ) where
  ref : Fin st.recs.length → RecordRef M
  valid : ∀ i : Fin st.recs.length, i ∈ activeIndices p.C st →
    match st.recs[i], ref i with
    | .cloud _ _, .cloud (.rank k hk1 hkM) =>
        0 < rankWeight w k hk1 hkM ∧ p.σ ≤ Real.log (k : ℝ) / (n : ℝ)
    | .cloud _ _, .cloud .avg =>
        1 ≤ T ∧ T ≤ M ∧ ∀ m ∈ topSet w T, 0 < w m
    | .atom _, .atom (.rank k hk1 hkM) =>
        0 < rankWeight w k hk1 hkM ∧ p.σ ≤ Real.log (k : ℝ) / (n : ℝ)
    | .atom _, .atom (.direct msg) =>
        0 < w msg
    | _, _ => False
  direct_inj : ∀ i₁ i₂ : Fin st.recs.length,
    i₁ ∈ activeIndices p.C st → i₂ ∈ activeIndices p.C st →
    ∀ m₁ m₂ : Fin M, ref i₁ = .atom (.direct m₁) → ref i₂ = .atom (.direct m₂) →
    m₁ = m₂ → i₁ = i₂

namespace MatchState

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {W : DMC X Y} {R : ℝ} {p : TrackBParams W R} {n M T : ℕ}
  {st : TrackA.GameState p.K} {w : Fin M → ℝ}

/-- Per-record matching cost according to DE §3 table. -/
noncomputable def cost (m : MatchState p n M T st w) (i : Fin st.recs.length) : ℝ :=
  match st.recs[i], m.ref i with
  | .cloud x s, .cloud (.rank k hk1 hkM) => rankCloudCost p n w x s k hk1 hkM
  | .cloud x s, .cloud .avg => avgCloudCost p n T w x s
  | .atom x, .atom (.rank k hk1 hkM) => rankAtomCost p n w x k hk1 hkM
  | .atom x, .atom (.direct msg) => directAtomCost p n w x msg
  | _, _ => 0

/-- Maximum matching cost `D` across all active records (0 if no active records). -/
noncomputable def maxCost (m : MatchState p n M T st w) : ℝ :=
  if h : (activeIndices p.C st).Nonempty then
    (activeIndices p.C st).sup' h (fun i => m.cost i)
  else 0

lemma cost_le_maxCost (m : MatchState p n M T st w) {i : Fin st.recs.length}
    (hi : i ∈ activeIndices p.C st) : m.cost i ≤ m.maxCost := by
  have hne : (activeIndices p.C st).Nonempty := ⟨i, hi⟩
  unfold maxCost
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j => m.cost j) hi

lemma maxCost_le_iff (m : MatchState p n M T st w) (hne : (activeIndices p.C st).Nonempty) (D : ℝ) :
    m.maxCost ≤ D ↔ ∀ i ∈ activeIndices p.C st, m.cost i ≤ D := by
  unfold maxCost
  simp only [hne, ↓reduceDIte, Finset.sup'_le_iff]

def isAvgCloud (m : MatchState p n M T st w) (i : Fin st.recs.length) : Prop :=
  i ∈ activeCloudIndices p.C st ∧ m.ref i = .cloud .avg

def isRankCloud (m : MatchState p n M T st w) (i : Fin st.recs.length) : Prop :=
  i ∈ activeCloudIndices p.C st ∧ ∃ k hk1 hkM, m.ref i = .cloud (.rank k hk1 hkM)

def isRankAtom (m : MatchState p n M T st w) (i : Fin st.recs.length) : Prop :=
  i ∈ activeAtomIndices p.C st ∧ ∃ k hk1 hkM, m.ref i = .atom (.rank k hk1 hkM)

def isDirectAtom (m : MatchState p n M T st w) (i : Fin st.recs.length) : Prop :=
  i ∈ activeAtomIndices p.C st ∧ ∃ msg, m.ref i = .atom (.direct msg)

/-- Segment classification (DE §4): averaged iff at least one active cloud uses `.avg`. -/
def isAveragedSeg (m : MatchState p n M T st w) : Prop :=
  ∃ i : Fin st.recs.length, m.isAvgCloud i

def isOrdinarySeg (m : MatchState p n M T st w) : Prop :=
  ¬ m.isAveragedSeg

/-- DE §3 line 46: Any valid matching on a state with `hasActiveCore` guarantees at least
    two distinct alive real messages (provided `2 ≤ T` and `0 < n`). -/
theorem exists_two_alive (m : MatchState p n M T st w) (hcore : hasActiveCore p.C st)
    (_hn : 0 < n) (hT2 : 2 ≤ T) :
    ∃ i₁ i₂ : Fin M, i₁ ≠ i₂ ∧ 0 < w i₁ ∧ 0 < w i₂ := by
  classical
  have hrank_two : ∀ k hk1 hkM, 0 < rankWeight w k hk1 hkM → p.σ ≤ Real.log (k : ℝ) / (n : ℝ) →
      ∃ i₁ i₂ : Fin M, i₁ ≠ i₂ ∧ 0 < w i₁ ∧ 0 < w i₂ := by
    intro k hk1 hkM hpos hsig
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_eq : k = 1 := by omega
      subst hk_eq
      simp only [Nat.cast_one, Real.log_one, zero_div] at hsig
      linarith [p.σ_pos]
    have hcard : (topSet w k).card = k := card_topSet w hkM
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (topSet w k).card)
    exact ⟨i₁, i₂, hne,
      lt_of_lt_of_le hpos (weight_ge_rankWeight_of_mem_topSet w hk1 hkM hi₁),
      lt_of_lt_of_le hpos (weight_ge_rankWeight_of_mem_topSet w hk1 hkM hi₂)⟩
  rcases hcore with ⟨i, hi⟩ | hcard
  · have hi_act : i ∈ activeIndices p.C st := (activeIndices_split p.C st i).mpr (Or.inl hi)
    have hv := m.valid i hi_act
    have hcl := isCloud_of_mem_activeCloudIndices hi
    cases hget : st.recs[i] with
    | cloud x s =>
      cases href : m.ref i with
      | cloud cref =>
        cases cref with
        | rank k hk1 hkM =>
          simp only [hget, href] at hv
          exact hrank_two k hk1 hkM hv.1 hv.2
        | avg =>
          simp only [hget, href] at hv
          have hcardT : (topSet w T).card = T := card_topSet w hv.2.1
          obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (topSet w T).card)
          exact ⟨i₁, i₂, hne, hv.2.2 i₁ hi₁, hv.2.2 i₂ hi₂⟩
      | atom _ => simp [hget, href] at hv
    | atom _ => simp [hget, TrackA.Record.isCloud] at hcl
  · obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (activeAtomIndices p.C st).card)
    have ha1 : i₁ ∈ activeIndices p.C st := (activeIndices_split p.C st i₁).mpr (Or.inr hi₁)
    have ha2 : i₂ ∈ activeIndices p.C st := (activeIndices_split p.C st i₂).mpr (Or.inr hi₂)
    have hv1 := m.valid i₁ ha1
    have hv2 := m.valid i₂ ha2
    have hcl1 := isAtom_of_mem_activeAtomIndices hi₁
    have hcl2 := isAtom_of_mem_activeAtomIndices hi₂
    cases hget1 : st.recs[i₁] with
    | cloud _ _ => simp [hget1, TrackA.Record.isCloud] at hcl1
    | atom x₁ =>
      cases href1 : m.ref i₁ with
      | cloud _ => simp [hget1, href1] at hv1
      | atom aref1 =>
        cases aref1 with
        | rank k hk1 hkM =>
          simp only [hget1, href1] at hv1
          exact hrank_two k hk1 hkM hv1.1 hv1.2
        | direct m₁ =>
          simp only [hget1, href1] at hv1
          cases hget2 : st.recs[i₂] with
          | cloud _ _ => simp [hget2, TrackA.Record.isCloud] at hcl2
          | atom x₂ =>
            cases href2 : m.ref i₂ with
            | cloud _ => simp [hget2, href2] at hv2
            | atom aref2 =>
              cases aref2 with
              | rank k hk1 hkM =>
                simp only [hget2, href2] at hv2
                exact hrank_two k hk1 hkM hv2.1 hv2.2
              | direct m₂ =>
                simp only [hget2, href2] at hv2
                have hmne : m₁ ≠ m₂ := fun heq =>
                  hne (m.direct_inj i₁ i₂ ha1 ha2 m₁ m₂ href1 href2 heq)
                exact ⟨m₁, m₂, hmne, hv1, hv2⟩

/-- **DE §4 lines 52–53** (reusing `RateChecks.Boundary.small_quantity`):
    When `D ≤ 10 C`, every active cloud matched to `.avg` has `s ≤ 16 C / P < s₀ / 2`
    and `aBonus(s) = 0`. -/
theorem avg_cloud_small_rate (m : MatchState p n M T st w)
    (hD : m.maxCost ≤ 10 * p.C)
    (hwnn : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    {i : Fin st.recs.length} (hi : m.isAvgCloud i)
    {x s : ℝ} (hget : st.recs[i] = TrackA.Record.cloud x s) :
    s ≤ 16 * p.C / p.P ∧ s < p.s0 / 2 ∧ aBonus p.t p.s0 s = 0 := by
  classical
  have hi_act : i ∈ activeIndices p.C st := (activeIndices_split p.C st i).mpr (Or.inl hi.1)
  have hcost : m.cost i ≤ 10 * p.C := (m.cost_le_maxCost hi_act).trans hD
  have hcost_eq : m.cost i = avgCloudCost p n T w x s := by
    unfold cost; rw [hget, hi.2]
  rw [hcost_eq] at hcost
  unfold avgCloudCost at hcost
  have hx : x ≥ -5 * p.C := by
    have ha := (Finset.mem_filter.mp hi.1).2
    simpa [isActive, hget, TrackA.Record.score] using ha
  have hs_le : s ≤ 16 * p.C / p.P :=
    RateChecks.Boundary.small_quantity p.P_pos hx
      (avgTopScore_le_zero hwnn hw1) hcost
      (aBonus_nonneg p.ht_pos.le p.s0_pos s) p.three_P_σ_le_C
  have hs_lt : s < p.s0 / 2 := lt_of_le_of_lt hs_le p.sixteen_C_div_P_lt_half_s0
  exact ⟨hs_le, hs_lt, aBonus_eq_zero hs_lt.le⟩

/-- **DE §4 lines 55–57** (reusing `RateChecks.Boundary.rank_reassignment`):
    If some near-peak active cloud has `s_* ≥ s₀`, reassign all `.avg` clouds to its rank
    without increasing `D`; otherwise keep `m` unchanged. In the resulting state, if the segment
    is still averaged, EVERY active cloud with `x ≥ M - t` satisfies `s < s₀`. -/
noncomputable def reassignAvgToRank (m : MatchState p n M T st w)
    (hD : m.maxCost ≤ 10 * p.C)
    (hwnn : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    MatchState p n M T st w := by
  classical
  by_cases hne : (activeCloudIndices p.C st).Nonempty
  · by_cases hex : ∃ i ∈ activeCloudIndices p.C st,
        peakCloudScore p.C st hne - p.t ≤ (st.recs[i]).score ∧ p.s0 ≤ (st.recs[i]).rate
    · set istar := Classical.choose hex
      have histar : istar ∈ activeCloudIndices p.C st ∧
          peakCloudScore p.C st hne - p.t ≤ (st.recs[istar]).score ∧
          p.s0 ≤ (st.recs[istar]).rate := Classical.choose_spec hex
      have histar_act : istar ∈ activeIndices p.C st :=
        (activeIndices_split p.C st istar).mpr (Or.inl histar.1)
      have hnot_avg : m.ref istar ≠ .cloud .avg := by
        intro havg
        have hcl := isCloud_of_mem_activeCloudIndices histar.1
        cases hget : st.recs[istar] with
        | cloud x s =>
          have hsmall := m.avg_cloud_small_rate hD hwnn hw1 ⟨histar.1, havg⟩ hget
          have hs_ge : p.s0 ≤ s := by simpa [hget, TrackA.Record.rate] using histar.2.2
          linarith [p.s0_pos, hsmall.2.1]
        | atom _ => simp [hget, TrackA.Record.isCloud] at hcl
      exact
        { ref := fun i => if m.ref i = .cloud .avg then m.ref istar else m.ref i
          valid := fun i hi => by
            split_ifs with havg
            · have hv := m.valid i hi
              have hvs := m.valid istar histar_act
              cases hgi : st.recs[i] with
              | cloud x s =>
                cases hgs : st.recs[istar] with
                | cloud xs ss =>
                  cases hrs : m.ref istar with
                  | cloud cref =>
                    cases cref with
                    | rank k hk1 hkM => simpa [hgs, hrs] using hvs
                    | avg => exact absurd hrs hnot_avg
                  | atom _ => simp [hgs, hrs] at hvs
                | atom _ =>
                  have hcl := isCloud_of_mem_activeCloudIndices histar.1
                  simp [hgs, TrackA.Record.isCloud] at hcl
              | atom _ => simp [hgi, havg] at hv
            · exact m.valid i hi
          direct_inj := fun i₁ i₂ hi₁ hi₂ m₁ m₂ hr₁ hr₂ hm => by
            have hnot_atom : ∀ msg, m.ref istar ≠ .atom (.direct msg) := by
              intro msg hEq
              have hvs := m.valid istar histar_act
              have hcl := isCloud_of_mem_activeCloudIndices histar.1
              cases hgs : st.recs[istar] with
              | cloud _ _ => simp [hgs, hEq] at hvs
              | atom _ => simp [hgs, TrackA.Record.isCloud] at hcl
            have h1 : m.ref i₁ = .atom (.direct m₁) := by
              by_cases ha : m.ref i₁ = .cloud .avg
              · simp only [ha, ↓reduceIte] at hr₁; exact absurd hr₁ (hnot_atom m₁)
              · simpa only [ha, ↓reduceIte] using hr₁
            have h2 : m.ref i₂ = .atom (.direct m₂) := by
              by_cases ha : m.ref i₂ = .cloud .avg
              · simp only [ha, ↓reduceIte] at hr₂; exact absurd hr₂ (hnot_atom m₂)
              · simpa only [ha, ↓reduceIte] using hr₂
            exact m.direct_inj i₁ i₂ hi₁ hi₂ m₁ m₂ h1 h2 hm }
    · exact m
  · exact m

theorem reassignAvgToRank_cost_le (m : MatchState p n M T st w)
    (hD : m.maxCost ≤ 10 * p.C)
    (hwnn : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    (m.reassignAvgToRank hD hwnn hw1).maxCost ≤ m.maxCost := by
  classical
  by_cases hne : (activeCloudIndices p.C st).Nonempty
  · by_cases hex : ∃ i ∈ activeCloudIndices p.C st,
        peakCloudScore p.C st hne - p.t ≤ (st.recs[i]).score ∧ p.s0 ≤ (st.recs[i]).rate
    · have hne_act : (activeIndices p.C st).Nonempty :=
        activeIndices_nonempty_of_core (Or.inl hne)
      rw [maxCost_le_iff _ hne_act]
      intro i hi
      set istar := Classical.choose hex
      have histar : istar ∈ activeCloudIndices p.C st ∧
          peakCloudScore p.C st hne - p.t ≤ (st.recs[istar]).score ∧
          p.s0 ≤ (st.recs[istar]).rate := Classical.choose_spec hex
      have histar_act : istar ∈ activeIndices p.C st :=
        (activeIndices_split p.C st istar).mpr (Or.inl histar.1)
      have hre_ref : (m.reassignAvgToRank hD hwnn hw1).ref i =
          if m.ref i = .cloud .avg then m.ref istar else m.ref i := by
        unfold reassignAvgToRank
        simp only [hne, hex, ↓reduceDIte]
        rfl
      by_cases havg : m.ref i = .cloud .avg
      · have hvi := m.valid i hi
        cases hgi : st.recs[i] with
        | atom _ => simp [hgi, havg] at hvi
        | cloud x s =>
          have hi_cl : i ∈ activeCloudIndices p.C st := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, ?_⟩
            · change (st.recs[i]).isCloud = true; rw [hgi]; rfl
            · exact (Finset.mem_filter.mp hi).2
          have hsmall := m.avg_cloud_small_rate hD hwnn hw1 ⟨hi_cl, havg⟩ hgi
          have hcl_s := isCloud_of_mem_activeCloudIndices histar.1
          cases hgs : st.recs[istar] with
          | atom _ => simp [hgs, TrackA.Record.isCloud] at hcl_s
          | cloud xs ss =>
            have hvs := m.valid istar histar_act
            cases hrs : m.ref istar with
            | atom _ => simp [hgs, hrs] at hvs
            | cloud cref =>
              cases cref with
              | avg =>
                have hsm_s := m.avg_cloud_small_rate hD hwnn hw1 ⟨histar.1, hrs⟩ hgs
                have hss : p.s0 ≤ ss := by simpa [hgs, TrackA.Record.rate] using histar.2.2
                linarith [p.s0_pos, hsm_s.2.1]
              | rank k hk1 hkM =>
                have hcost_i : (m.reassignAvgToRank hD hwnn hw1).cost i =
                    rankCloudCost p n w x s k hk1 hkM := by
                  unfold cost; rw [hre_ref]; simp only [havg, ↓reduceIte, hgi, hrs]
                have hcost_s : m.cost istar = rankCloudCost p n w xs ss k hk1 hkM := by
                  unfold cost; rw [hgs, hrs]
                rw [hcost_i]
                refine le_trans ?_ (hcost_s ▸ m.cost_le_maxCost histar_act)
                unfold rankCloudCost
                have hx_le : x ≤ xs + p.t := by
                  have h1 : x ≤ peakCloudScore p.C st hne := by
                    simpa [hgi, TrackA.Record.score] using score_le_peakCloudScore p.C st hne hi_cl
                  have h2 : peakCloudScore p.C st hne - p.t ≤ xs := by
                    simpa [hgs, TrackA.Record.score] using histar.2.1
                  linarith
                have hss : p.s0 ≤ ss := by simpa [hgs, TrackA.Record.rate] using histar.2.2
                have hs_le_ss : s ≤ ss := by linarith [hsmall.2.1, p.s0_pos]
                have hpsi : psiDE p.P p.σ (s - Real.log (k : ℝ) / (n : ℝ)) ≤
                    psiDE p.P p.σ (ss - Real.log (k : ℝ) / (n : ℝ)) :=
                  psiDE_mono p.P_ge_one p.σ_pos (by linarith)
                rw [hsmall.2.2, aBonus_eq_two_t p.s0_pos hss, add_zero]
                exact RateChecks.Boundary.rank_reassignment hx_le hpsi p.ht_pos.le
      · have hcost_eq : (m.reassignAvgToRank hD hwnn hw1).cost i = m.cost i := by
          unfold cost; rw [hre_ref]; simp only [havg, ↓reduceIte]
        rw [hcost_eq]
        exact m.cost_le_maxCost hi
    · unfold reassignAvgToRank; simp only [hne, hex, ↓reduceDIte]; exact le_rfl
  · unfold reassignAvgToRank; simp only [hne, ↓reduceDIte]; exact le_rfl

/-- **DE §4 line 57**: If `reassignAvgToRank` remains an averaged segment, then EVERY active
    cloud with `x ≥ M - t` has `s < s₀` (including rank-matched clouds!). -/
theorem reassignAvgToRank_peak_small (m : MatchState p n M T st w)
    (hD : m.maxCost ≤ 10 * p.C)
    (hwnn : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (havg : (m.reassignAvgToRank hD hwnn hw1).isAveragedSeg)
    (hne : (activeCloudIndices p.C st).Nonempty)
    {i : Fin st.recs.length} (hi : i ∈ activeCloudIndices p.C st)
    (hnear : peakCloudScore p.C st hne - p.t ≤ (st.recs[i]).score) :
    (st.recs[i]).rate < p.s0 := by
  classical
  by_contra hge
  push Not at hge
  have hex : ∃ j ∈ activeCloudIndices p.C st,
      peakCloudScore p.C st hne - p.t ≤ (st.recs[j]).score ∧ p.s0 ≤ (st.recs[j]).rate :=
    ⟨i, hi, hnear, hge⟩
  set istar := Classical.choose hex
  have histar : istar ∈ activeCloudIndices p.C st ∧
      peakCloudScore p.C st hne - p.t ≤ (st.recs[istar]).score ∧
      p.s0 ≤ (st.recs[istar]).rate := Classical.choose_spec hex
  obtain ⟨j, _, hj_avg⟩ := havg
  have hre_ref : (m.reassignAvgToRank hD hwnn hw1).ref j =
      if m.ref j = .cloud .avg then m.ref istar else m.ref j := by
    unfold reassignAvgToRank
    simp only [hne, hex, ↓reduceDIte]
    rfl
  rw [hre_ref] at hj_avg
  split_ifs at hj_avg with hja
  · have hcl := isCloud_of_mem_activeCloudIndices histar.1
    cases hgs : st.recs[istar] with
    | atom _ => simp [hgs, TrackA.Record.isCloud] at hcl
    | cloud xs ss =>
      have hsm := m.avg_cloud_small_rate hD hwnn hw1 ⟨histar.1, hj_avg⟩ hgs
      have hss : p.s0 ≤ ss := by simpa [hgs, TrackA.Record.rate] using histar.2.2
      linarith [p.s0_pos, hsm.2.1]
  · exact hja hj_avg

end MatchState

/-! ### 7. Initial Matching Construction & Bound (DE §3 line 44) -/

/-- Initial matching at `[cloud 0 R]` with all weights `w ≡ 1` (DE §3 line 44):
    uses full rank `k = M` when `ln M / n ≥ σ`, and `.avg` otherwise. -/
noncomputable def initMatchState {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ}
    (hM : 1 ≤ M) (hT1 : 1 ≤ T) (hTM : T ≤ M) :
    MatchState p n M T (TrackA.initState p.K p.K_pos R p.hR) (fun _ : Fin M => (1 : ℝ)) where
  ref _ := if p.σ ≤ Real.log (M : ℝ) / (n : ℝ) then .cloud (.rank M hM le_rfl) else .cloud .avg
  valid i _ := by
    have h0 : i = ⟨0, by simp [TrackA.initState]⟩ := Fin.ext (by
      have := i.2; simp [TrackA.initState] at this; omega)
    subst h0
    split_ifs with hsig
    · exact ⟨by simp [rankWeight], hsig⟩
    · exact ⟨hT1, hTM, fun _ _ => zero_lt_one⟩
  direct_inj _ _ _ _ _ _ hr _ _ := by
    split_ifs at hr

/-- **DE §3 line 44**: `D_start ≤ 2 t + P |R - ln M / n|`. -/
theorem initMatchState_cost_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ}
    (hM : 1 ≤ M) (hT1 : 1 ≤ T) (hTM : T ≤ M) :
    (initMatchState p hM hT1 hTM (n := n)).maxCost ≤
      2 * p.t + p.P * |R - Real.log (M : ℝ) / (n : ℝ)| := by
  classical
  have hact0 : (⟨0, by simp [TrackA.initState]⟩ : Fin (TrackA.initState p.K p.K_pos R p.hR).recs.length) ∈
      activeIndices p.C (TrackA.initState p.K p.K_pos R p.hR) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change -5 * p.C ≤ (0 : ℝ)
    linarith [p.C_pos]
  rw [MatchState.maxCost_le_iff _ ⟨_, hact0⟩]
  intro i _
  have h0 : i = ⟨0, by simp [TrackA.initState]⟩ := Fin.ext (by
    have := i.2; simp [TrackA.initState] at this; omega)
  subst h0
  have ha : aBonus p.t p.s0 R ≤ 2 * p.t := aBonus_le p.ht_pos.le p.s0_pos R
  have hzero_rank : rankScore n (fun _ : Fin M => (1 : ℝ)) M hM le_rfl = 0 := by
    simp [rankScore, realScore]
  have hzero_avg : avgTopScore n (fun _ : Fin M => (1 : ℝ)) T = 0 := by
    simp [avgTopScore, realScore]
  unfold MatchState.cost initMatchState
  dsimp only
  change (match TrackA.Record.cloud 0 R,
      (if p.σ ≤ Real.log (M : ℝ) / (n : ℝ) then RecordRef.cloud (CloudRef.rank M hM le_rfl)
       else RecordRef.cloud CloudRef.avg) with
    | .cloud x s, .cloud (.rank k hk1 hkM) => rankCloudCost p n (fun _ => 1) x s k hk1 hkM
    | .cloud x s, .cloud .avg => avgCloudCost p n T (fun _ => 1) x s
    | .atom x, .atom (.rank k hk1 hkM) => rankAtomCost p n (fun _ => 1) x k hk1 hkM
    | .atom x, .atom (.direct msg) => directAtomCost p n (fun _ => 1) x msg
    | _, _ => 0) ≤ _
  split_ifs with hsig
  · dsimp only
    unfold rankCloudCost
    rw [hzero_rank]
    have hpsi_le : psiDE p.P p.σ (R - Real.log (M : ℝ) / (n : ℝ)) ≤
        p.P * |R - Real.log (M : ℝ) / (n : ℝ)| := by
      set u := R - Real.log (M : ℝ) / (n : ℝ)
      rcases le_total u 0 with hu | hu
      · have h1 : psiDE p.P p.σ u = u := by simp [psiDE, hu]
        rw [h1]
        have hnn : 0 ≤ p.P * |u| := mul_nonneg p.P_pos.le (abs_nonneg u)
        linarith
      · have h0psi : psiDE p.P p.σ 0 = 0 := by simp [psiDE]
        have hlip := psiDE_sub_le_P_mul_sub p.P_ge_one p.σ_pos hu
        rw [h0psi, sub_zero, sub_zero] at hlip
        rw [abs_of_nonneg hu]
        exact hlip
    linarith
  · push Not at hsig
    dsimp only
    unfold avgCloudCost
    rw [hzero_avg]
    have habs : R - Real.log (M : ℝ) / (n : ℝ) ≤ |R - Real.log (M : ℝ) / (n : ℝ)| := le_abs_self _
    have hmul := mul_le_mul_of_nonneg_left habs p.P_pos.le
    nlinarith [p.P_pos, p.σ_pos]

/-! ### 8. DE §5 `(s, r)`-Binning into `RefSlot R w K` -/

/-- Result of DE §5 segment-start binning: a binned matching `binned`, static slot assignment
    `slotOf`, common reference price `priceOf`, and all DE §5 quantitative guarantees. -/
structure BinnedMatch {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) (n M T : ℕ)
    (st : TrackA.GameState p.K) (w : Fin M → ℝ) where
  binned : MatchState p n M T st w
  slotOf : Fin st.recs.length → RefSlot R p.w p.K
  priceOf : RefSlot R p.w p.K → ℝ
  price_bounds : ∀ slot, 1 ≤ priceOf slot ∧ priceOf slot ≤ p.P
  price_avgCloud : priceOf .avgCloud = p.P
  price_rankAtom : priceOf .rankAtom = 1
  rankCloud_bin_spec : ∀ i ∈ activeCloudIndices p.C st,
    ∀ x s k hk1 hkM, st.recs[i] = .cloud x s → binned.ref i = .cloud (.rank k hk1 hkM) →
    (∃ bs br, slotOf i = .rankCloud bs br) ∧
    |psiDE' p.P p.σ (s - Real.log (k : ℝ) / (n : ℝ)) - priceOf (slotOf i)| ≤ p.t ^ 62
  rankCloud_same_rank : ∀ i₁ i₂ : Fin st.recs.length,
    i₁ ∈ activeCloudIndices p.C st → i₂ ∈ activeCloudIndices p.C st →
    ∀ k₁ hk1₁ hkM₁ k₂ hk1₂ hkM₂,
    binned.ref i₁ = .cloud (.rank k₁ hk1₁ hkM₁) →
    binned.ref i₂ = .cloud (.rank k₂ hk1₂ hkM₂) →
    slotOf i₁ = slotOf i₂ → k₁ = k₂
  avgCloud_slot : ∀ i, binned.isAvgCloud i → slotOf i = .avgCloud
  rankAtom_slot : ∀ i, binned.isRankAtom i → slotOf i = .rankAtom
  rankAtom_same_rank : ∀ i₁ i₂ : Fin st.recs.length,
    i₁ ∈ activeAtomIndices p.C st → i₂ ∈ activeAtomIndices p.C st →
    ∀ k₁ hk1₁ hkM₁ k₂ hk1₂ hkM₂,
    binned.ref i₁ = .atom (.rank k₁ hk1₁ hkM₁) →
    binned.ref i₂ = .atom (.rank k₂ hk1₂ hkM₂) → k₁ = k₂
  directAtom_slot : ∀ i, binned.isDirectAtom i → slotOf i = .direct ⟨i.1, lt_of_lt_of_le i.2 st.len_le⟩

private noncomputable def binSOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {st : TrackA.GameState p.K}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (i : Fin st.recs.length) : Fin (Nat.floor (R / p.w) + 1) :=
  ⟨Nat.floor ((st.recs[i]).rate / p.w),
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (hrate i) p.w_pos.le))⟩

private noncomputable def binROf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M : ℕ} (_hn : 0 < n)
    (hRn : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) : Fin (Nat.floor ((R + 1) / p.w) + 1) :=
  have hr_le : Real.log (k : ℝ) / (n : ℝ) ≤ R + 1 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
    exact (div_le_div_of_nonneg_right (Real.log_le_log hk_pos hk_le) (Nat.cast_nonneg n)).trans hRn
  ⟨Nat.floor ((Real.log (k : ℝ) / (n : ℝ)) / p.w),
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hr_le p.w_pos.le))⟩

private noncomputable def origSlotOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ} (hn : 0 < n)
    {st : TrackA.GameState p.K} {w : Fin M → ℝ}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (hRn : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1)
    (m : MatchState p n M T st w) (i : Fin st.recs.length) : RefSlot R p.w p.K := by
  classical
  exact if i ∈ activeIndices p.C st then
    match st.recs[i], m.ref i with
    | .cloud _ _, .cloud (.rank k hk1 hkM) => .rankCloud (binSOf p hrate i) (binROf p hn hRn k hk1 hkM)
    | .cloud _ _, .cloud .avg => .avgCloud
    | .atom _, .atom (.rank _ _ _) => .rankAtom
    | .atom _, .atom (.direct _) => .direct ⟨i.1, lt_of_lt_of_le i.2 st.len_le⟩
    | _, _ => .direct ⟨i.1, lt_of_lt_of_le i.2 st.len_le⟩
  else .direct ⟨i.1, lt_of_lt_of_le i.2 st.len_le⟩

private def origRankOf {M : ℕ} : RecordRef M → ℕ
  | .cloud (.rank k _ _) => k
  | .atom (.rank k _ _) => k
  | _ => 1

private noncomputable def atomKeyScore {M : ℕ} (n : ℕ) (w : Fin M → ℝ) : RecordRef M → ℝ
  | .atom (.rank k hk1 hkM) => Real.log (k : ℝ) / (n : ℝ) + rankScore n w k hk1 hkM
  | _ => 0

private noncomputable def binMembersOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ} (hn : 0 < n)
    {st : TrackA.GameState p.K} {w : Fin M → ℝ}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (hRn : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1)
    (m : MatchState p n M T st w)
    (bs : Fin (Nat.floor (R / p.w) + 1)) (br : Fin (Nat.floor ((R + 1) / p.w) + 1)) :
    Finset (Fin st.recs.length) := by
  classical
  exact (activeCloudIndices p.C st).filter (fun i => origSlotOf p hn hrate hRn m i = .rankCloud bs br)

private noncomputable def binRepOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ} (hn : 0 < n)
    {st : TrackA.GameState p.K} {w : Fin M → ℝ}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (hRn : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1)
    (m : MatchState p n M T st w)
    (bs : Fin (Nat.floor (R / p.w) + 1)) (br : Fin (Nat.floor ((R + 1) / p.w) + 1)) :
    Option (Fin st.recs.length) := by
  classical
  exact if h : (binMembersOf p hn hrate hRn m bs br).Nonempty then
    some (Classical.choose (Finset.exists_min_image (binMembersOf p hn hrate hRn m bs br)
      (fun i => origRankOf (m.ref i)) h))
  else none

private noncomputable def rankAtomMembersOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ}
    {st : TrackA.GameState p.K} {w : Fin M → ℝ} (m : MatchState p n M T st w) :
    Finset (Fin st.recs.length) := by
  classical
  exact (activeAtomIndices p.C st).filter (fun i =>
    match m.ref i with | .atom (.rank _ _ _) => true | _ => false)

private noncomputable def rankAtomRepOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ}
    {st : TrackA.GameState p.K} {w : Fin M → ℝ} (m : MatchState p n M T st w) :
    Option (Fin st.recs.length) := by
  classical
  exact if h : (rankAtomMembersOf p m).Nonempty then
    some (Classical.choose (Finset.exists_max_image (rankAtomMembersOf p m)
      (fun i => atomKeyScore n w (m.ref i)) h))
  else none

private lemma binRepOf_spec {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ} (hn : 0 < n)
    {st : TrackA.GameState p.K} {w : Fin M → ℝ}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (hRn : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1)
    (m : MatchState p n M T st w)
    {bs : Fin (Nat.floor (R / p.w) + 1)} {br : Fin (Nat.floor ((R + 1) / p.w) + 1)}
    (hne : (binMembersOf p hn hrate hRn m bs br).Nonempty) :
    ∃ i0 : Fin st.recs.length,
      binRepOf p hn hrate hRn m bs br = some i0 ∧
      i0 ∈ binMembersOf p hn hrate hRn m bs br ∧
      (∀ j ∈ binMembersOf p hn hrate hRn m bs br, origRankOf (m.ref i0) ≤ origRankOf (m.ref j)) ∧
      ∃ k0 hk1 hkM, m.ref i0 = .cloud (.rank k0 hk1 hkM) ∧
        0 < rankWeight w k0 hk1 hkM ∧ p.σ ≤ Real.log (k0 : ℝ) / (n : ℝ) ∧
        binSOf p hrate i0 = bs ∧ binROf p hn hRn k0 hk1 hkM = br := by
  classical
  set i0 := Classical.choose (Finset.exists_min_image (binMembersOf p hn hrate hRn m bs br)
    (fun i => origRankOf (m.ref i)) hne)
  have hspec := Classical.choose_spec (Finset.exists_min_image (binMembersOf p hn hrate hRn m bs br)
    (fun i => origRankOf (m.ref i)) hne)
  have hi0_mem : i0 ∈ binMembersOf p hn hrate hRn m bs br := hspec.1
  have hi0_min : ∀ j ∈ binMembersOf p hn hrate hRn m bs br, origRankOf (m.ref i0) ≤ origRankOf (m.ref j) :=
    hspec.2
  have hrep_eq : binRepOf p hn hrate hRn m bs br = some i0 := by
    unfold binRepOf; simp only [hne, ↓reduceDIte]; rfl
  have hfilt := Finset.mem_filter.mp hi0_mem
  have hi0_cl : i0 ∈ activeCloudIndices p.C st := hfilt.1
  have hi0_slot : origSlotOf p hn hrate hRn m i0 = .rankCloud bs br := hfilt.2
  have hi0_act : i0 ∈ activeIndices p.C st := (activeIndices_split p.C st i0).mpr (Or.inl hi0_cl)
  have hcl0 := isCloud_of_mem_activeCloudIndices hi0_cl
  have hv0 := m.valid i0 hi0_act
  cases hg0 : st.recs[i0] with
  | atom _ => simp [hg0, TrackA.Record.isCloud] at hcl0
  | cloud x0 s0 =>
    cases hr0 : m.ref i0 with
    | atom _ => simp [hg0, hr0] at hv0
    | cloud c0 =>
      cases c0 with
      | avg =>
        unfold origSlotOf at hi0_slot
        simp only [hi0_act, ↓reduceIte, hg0, hr0] at hi0_slot
        cases hi0_slot
      | rank k0 hk1 hkM =>
        simp only [hg0, hr0] at hv0
        unfold origSlotOf at hi0_slot
        simp only [hi0_act, ↓reduceIte, hg0, hr0, RefSlot.rankCloud.injEq] at hi0_slot
        exact ⟨i0, hrep_eq, hi0_mem, hi0_min, k0, hk1, hkM, hr0, hv0.1, hv0.2, hi0_slot.1, hi0_slot.2⟩

private lemma rankAtomRepOf_spec {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ}
    {st : TrackA.GameState p.K} {w : Fin M → ℝ} (m : MatchState p n M T st w)
    (hne : (rankAtomMembersOf p m).Nonempty) :
    ∃ i0 : Fin st.recs.length,
      rankAtomRepOf p m = some i0 ∧
      i0 ∈ rankAtomMembersOf p m ∧
      (∀ j ∈ rankAtomMembersOf p m, atomKeyScore n w (m.ref j) ≤ atomKeyScore n w (m.ref i0)) ∧
      ∃ k0 hk1 hkM, m.ref i0 = .atom (.rank k0 hk1 hkM) ∧
        0 < rankWeight w k0 hk1 hkM ∧ p.σ ≤ Real.log (k0 : ℝ) / (n : ℝ) := by
  classical
  set i0 := Classical.choose (Finset.exists_max_image (rankAtomMembersOf p m)
    (fun i => atomKeyScore n w (m.ref i)) hne)
  have hspec := Classical.choose_spec (Finset.exists_max_image (rankAtomMembersOf p m)
    (fun i => atomKeyScore n w (m.ref i)) hne)
  have hrep_eq : rankAtomRepOf p m = some i0 := by
    unfold rankAtomRepOf; simp only [hne, ↓reduceDIte]; rfl
  have hfilt := Finset.mem_filter.mp hspec.1
  have hi0_at : i0 ∈ activeAtomIndices p.C st := hfilt.1
  have hi0_act : i0 ∈ activeIndices p.C st := (activeIndices_split p.C st i0).mpr (Or.inr hi0_at)
  have hcl0 := isAtom_of_mem_activeAtomIndices hi0_at
  have hv0 := m.valid i0 hi0_act
  have hflag : match m.ref i0 with | .atom (.rank _ _ _) => true = true | _ => false = true := hfilt.2
  cases hg0 : st.recs[i0] with
  | cloud _ _ => simp [hg0, TrackA.Record.isCloud] at hcl0
  | atom x0 =>
    cases hr0 : m.ref i0 with
    | cloud _ => simp [hr0] at hflag
    | atom a0 =>
      cases a0 with
      | direct _ => simp [hr0] at hflag
      | rank k0 hk1 hkM =>
        simp only [hg0, hr0] at hv0
        exact ⟨i0, hrep_eq, hspec.1, hspec.2, k0, hk1, hkM, hr0, hv0.1, hv0.2⟩

private noncomputable def binnedRefOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ} (hn : 0 < n)
    {st : TrackA.GameState p.K} {w : Fin M → ℝ}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (hRn : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1)
    (m : MatchState p n M T st w) (i : Fin st.recs.length) : RecordRef M :=
  match origSlotOf p hn hrate hRn m i with
  | .rankCloud bs br =>
    match binRepOf p hn hrate hRn m bs br with
    | some i0 => m.ref i0
    | none => m.ref i
  | .rankAtom =>
    match rankAtomRepOf p m with
    | some i0 => m.ref i0
    | none => m.ref i
  | .avgCloud => m.ref i
  | .direct _ => m.ref i

private noncomputable def binnedPriceOf {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ} (hn : 0 < n)
    {st : TrackA.GameState p.K} {w : Fin M → ℝ}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (hRn : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1)
    (m : MatchState p n M T st w) : RefSlot R p.w p.K → ℝ
  | .rankCloud bs br =>
    match binRepOf p hn hrate hRn m bs br with
    | some i0 => psiDE' p.P p.σ ((st.recs[i0]).rate - Real.log (origRankOf (m.ref i0) : ℝ) / (n : ℝ))
    | none => 1
  | .avgCloud => p.P
  | .rankAtom => 1
  | .direct _ => 1

/-- **DE §5 lines 61–65**: `(s, r)`-binning of rank clouds and unification of rank atoms
    into the static finite index `RefSlot R w K`, increasing `D` by at most `P * w`. -/
theorem exists_binRankRefs {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {W : DMC X Y} {R : ℝ} (p : TrackBParams W R) {n M T : ℕ} (hn : 0 < n)
    {st : TrackA.GameState p.K} {w : Fin M → ℝ}
    (hrate : ∀ i : Fin st.recs.length, (st.recs[i]).rate ≤ R)
    (hRn : Real.log (M : ℝ) / (n : ℝ) ≤ R + 1)
    (m : MatchState p n M T st w) :
    ∃ b : BinnedMatch p n M T st w,
      b.binned.maxCost ≤ m.maxCost + p.P * p.w ∧
      (b.binned.isAveragedSeg ↔ m.isAveragedSeg) := by
  classical
  have hw_pos : 0 < p.w := p.w_pos
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Clean characterization of `origSlotOf` and `binnedRefOf` on active indices.
  have hbin_valid : ∀ i : Fin st.recs.length, i ∈ activeIndices p.C st →
      match st.recs[i], binnedRefOf p hn hrate hRn m i with
      | .cloud _ _, .cloud (.rank k hk1 hkM) =>
          0 < rankWeight w k hk1 hkM ∧ p.σ ≤ Real.log (k : ℝ) / (n : ℝ)
      | .cloud _ _, .cloud .avg =>
          1 ≤ T ∧ T ≤ M ∧ ∀ m ∈ topSet w T, 0 < w m
      | .atom _, .atom (.rank k hk1 hkM) =>
          0 < rankWeight w k hk1 hkM ∧ p.σ ≤ Real.log (k : ℝ) / (n : ℝ)
      | .atom _, .atom (.direct msg) => 0 < w msg
      | _, _ => False := by
    intro i hi
    have hv := m.valid i hi
    cases hg : st.recs[i] with
    | cloud x s =>
      cases hr : m.ref i with
      | atom _ => simp [hg, hr] at hv
      | cloud c =>
        cases c with
        | avg =>
          have hs : origSlotOf p hn hrate hRn m i = .avgCloud := by
            unfold origSlotOf; simp only [hi, ↓reduceIte, hg, hr]
          have hb : binnedRefOf p hn hrate hRn m i = .cloud .avg := by
            unfold binnedRefOf; rw [hs]; exact hr
          rw [hb]; simpa [hg, hr] using hv
        | rank k hk1 hkM =>
          let bs := binSOf p hrate i
          let br := binROf p hn hRn k hk1 hkM
          have hs : origSlotOf p hn hrate hRn m i = .rankCloud bs br := by
            unfold origSlotOf; simp only [hi, ↓reduceIte, hg, hr]; rfl
          have hi_cl : i ∈ activeCloudIndices p.C st := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, (Finset.mem_filter.mp hi).2⟩
            change (st.recs[i]).isCloud = true; rw [hg]; rfl
          have hmem : i ∈ binMembersOf p hn hrate hRn m bs br := by
            unfold binMembersOf; exact Finset.mem_filter.mpr ⟨hi_cl, hs⟩
          obtain ⟨i0, hrep, _, _, k0, hk1₀, hkM₀, hr0, hpos0, hsig0, _, _⟩ :=
            binRepOf_spec p hn hrate hRn m ⟨i, hmem⟩
          have hb : binnedRefOf p hn hrate hRn m i = .cloud (.rank k0 hk1₀ hkM₀) := by
            simp only [binnedRefOf, hs, hrep, hr0]
          rw [hb]; exact ⟨hpos0, hsig0⟩
    | atom x =>
      cases hr : m.ref i with
      | cloud _ => simp [hg, hr] at hv
      | atom a =>
        cases a with
        | direct msg =>
          have hs : origSlotOf p hn hrate hRn m i = .direct ⟨i.1, lt_of_lt_of_le i.2 st.len_le⟩ := by
            unfold origSlotOf; simp only [hi, ↓reduceIte, hg, hr]
          have hb : binnedRefOf p hn hrate hRn m i = .atom (.direct msg) := by
            simp only [binnedRefOf, hs, hr]
          rw [hb]; simpa [hg, hr] using hv
        | rank k hk1 hkM =>
          have hs : origSlotOf p hn hrate hRn m i = .rankAtom := by
            unfold origSlotOf; simp only [hi, ↓reduceIte, hg, hr]
          have hi_at : i ∈ activeAtomIndices p.C st := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, (Finset.mem_filter.mp hi).2⟩
            change (st.recs[i]).isCloud = false; rw [hg]; rfl
          have hmem : i ∈ rankAtomMembersOf p m := by
            unfold rankAtomMembersOf; exact Finset.mem_filter.mpr ⟨hi_at, by simp [hr]⟩
          obtain ⟨i0, hrep, _, _, k0, hk1₀, hkM₀, hr0, hpos0, hsig0⟩ := rankAtomRepOf_spec p m ⟨i, hmem⟩
          have hb : binnedRefOf p hn hrate hRn m i = .atom (.rank k0 hk1₀ hkM₀) := by
            simp only [binnedRefOf, hs, hrep, hr0]
          rw [hb]; exact ⟨hpos0, hsig0⟩
  have hdirect_orig : ∀ i : Fin st.recs.length, i ∈ activeIndices p.C st →
      ∀ msg : Fin M, binnedRefOf p hn hrate hRn m i = .atom (.direct msg) →
        m.ref i = .atom (.direct msg) := by
    intro i hi msg hb
    have hv := m.valid i hi
    cases hg : st.recs[i] with
    | cloud _ _ =>
      have hbv := hbin_valid i hi
      rw [hg, hb] at hbv; exact False.elim hbv
    | atom _ =>
      cases hr : m.ref i with
      | cloud _ => simp [hg, hr] at hv
      | atom a =>
        cases a with
        | direct msg' =>
          have hs : origSlotOf p hn hrate hRn m i = .direct ⟨i.1, lt_of_lt_of_le i.2 st.len_le⟩ := by
            unfold origSlotOf; simp only [hi, ↓reduceIte, hg, hr]
          simp only [binnedRefOf, hs, hr] at hb; exact hb
        | rank _ _ _ =>
          have hs : origSlotOf p hn hrate hRn m i = .rankAtom := by
            unfold origSlotOf; simp only [hi, ↓reduceIte, hg, hr]
          have hi_at : i ∈ activeAtomIndices p.C st := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, (Finset.mem_filter.mp hi).2⟩
            change (st.recs[i]).isCloud = false; rw [hg]; rfl
          have hmem : i ∈ rankAtomMembersOf p m := by
            unfold rankAtomMembersOf; exact Finset.mem_filter.mpr ⟨hi_at, by simp [hr]⟩
          obtain ⟨i0, hrep, _, _, k0, hk1₀, hkM₀, hr0, _, _⟩ := rankAtomRepOf_spec p m ⟨i, hmem⟩
          simp only [binnedRefOf, hs, hrep, hr0] at hb
          cases hb
  let binned : MatchState p n M T st w :=
    { ref := binnedRefOf p hn hrate hRn m
      valid := hbin_valid
      direct_inj := fun i₁ i₂ hi₁ hi₂ m₁ m₂ hr₁ hr₂ hm =>
        m.direct_inj i₁ i₂ hi₁ hi₂ m₁ m₂
          (hdirect_orig i₁ hi₁ m₁ hr₁) (hdirect_orig i₂ hi₂ m₂ hr₂) hm }
  -- Helper: `binned` preserves avg-cloud status pointwise.
  have havg_point : ∀ i ∈ activeCloudIndices p.C st,
      binned.ref i = .cloud .avg ↔ m.ref i = .cloud .avg := by
    intro i hi_cl
    have hi : i ∈ activeIndices p.C st := (activeIndices_split p.C st i).mpr (Or.inl hi_cl)
    have hcl := isCloud_of_mem_activeCloudIndices hi_cl
    have hv := m.valid i hi
    cases hg : st.recs[i] with
    | atom _ => simp [hg, TrackA.Record.isCloud] at hcl
    | cloud _ _ =>
      cases hr : m.ref i with
      | atom _ => simp [hg, hr] at hv
      | cloud c =>
        cases c with
        | avg =>
          have hs : origSlotOf p hn hrate hRn m i = .avgCloud := by
            unfold origSlotOf; simp only [hi, ↓reduceIte, hg, hr]
          simp only [binned, binnedRefOf, hs, hr]
        | rank k hk1 hkM =>
          let bs := binSOf p hrate i
          let br := binROf p hn hRn k hk1 hkM
          have hs : origSlotOf p hn hrate hRn m i = .rankCloud bs br := by
            unfold origSlotOf; simp only [hi, ↓reduceIte, hg, hr]; rfl
          have hmem : i ∈ binMembersOf p hn hrate hRn m bs br := by
            unfold binMembersOf; exact Finset.mem_filter.mpr ⟨hi_cl, hs⟩
          obtain ⟨i0, hrep, _, _, k0, hk1₀, hkM₀, hr0, _, _, _, _⟩ :=
            binRepOf_spec p hn hrate hRn m ⟨i, hmem⟩
          simp only [binned, binnedRefOf, hs, hrep, hr0]
          simp
  -- Build `BinnedMatch`.
  refine ⟨{
    binned := binned
    slotOf := origSlotOf p hn hrate hRn m
    priceOf := binnedPriceOf p hn hrate hRn m
    price_bounds := fun slot => by
      cases slot with
      | rankCloud bs br =>
        dsimp [binnedPriceOf]
        cases binRepOf p hn hrate hRn m bs br with
        | none => exact ⟨le_rfl, p.P_ge_one⟩
        | some i0 => exact psiDE'_bounds p.P_ge_one p.σ_pos _
      | avgCloud => exact ⟨p.P_ge_one, le_rfl⟩
      | rankAtom => exact ⟨le_rfl, p.P_ge_one⟩
      | direct _ => exact ⟨le_rfl, p.P_ge_one⟩
    price_avgCloud := rfl
    price_rankAtom := rfl
    rankCloud_bin_spec := fun i hi x s k hk1 hkM hget href_b => by
      have hi_act : i ∈ activeIndices p.C st := (activeIndices_split p.C st i).mpr (Or.inl hi)
      have hvi := m.valid i hi_act
      cases href : m.ref i with
      | atom _ => simp [hget, href] at hvi
      | cloud cref =>
        cases cref with
        | avg =>
          have h1 := (havg_point i hi).mpr href
          rw [h1] at href_b; cases href_b
        | rank ko hko1 hkoM =>
          let bs := binSOf p hrate i
          let br := binROf p hn hRn ko hko1 hkoM
          have hslot : origSlotOf p hn hrate hRn m i = .rankCloud bs br := by
            unfold origSlotOf; simp only [hi_act, ↓reduceIte, hget, href]; rfl
          refine ⟨⟨bs, br, hslot⟩, ?_⟩
          have hmem : i ∈ binMembersOf p hn hrate hRn m bs br := by
            unfold binMembersOf; exact Finset.mem_filter.mpr ⟨hi, hslot⟩
          obtain ⟨i0, hrep, _, _, k0, hk1₀, hkM₀, hr0, _, _, hbs0, _⟩ :=
            binRepOf_spec p hn hrate hRn m ⟨i, hmem⟩
          have hnr : binned.ref i = .cloud (.rank k0 hk1₀ hkM₀) := by
            simp only [binned, binnedRefOf, hslot, hrep, hr0]
          rw [hnr] at href_b
          have hk_eq : k = k0 := by cases href_b; rfl
          subst hk_eq
          have hprice : binnedPriceOf p hn hrate hRn m (origSlotOf p hn hrate hRn m i) =
              psiDE' p.P p.σ ((st.recs[i0]).rate - Real.log (k : ℝ) / (n : ℝ)) := by
            simp only [binnedPriceOf, hslot, hrep, hr0, origRankOf]
          rw [hprice]
          have hlip := psiDE'_lipschitz p.P_ge_one p.σ_pos
            (s - Real.log (k : ℝ) / (n : ℝ)) ((st.recs[i0]).rate - Real.log (k : ℝ) / (n : ℝ))
          have hsub : (s - Real.log (k : ℝ) / (n : ℝ)) - ((st.recs[i0]).rate - Real.log (k : ℝ) / (n : ℝ)) =
              s - (st.recs[i0]).rate := by ring
          rw [hsub] at hlip
          have hfl_eq : Nat.floor ((st.recs[i0]).rate / p.w) = Nat.floor (s / p.w) := by
            have := congrArg Fin.val hbs0
            simpa [binSOf, bs, hget, TrackA.Record.rate] using this
          have hs_nn : 0 ≤ s := st.rate_nonneg_of_get i hget
          have hs0_nn : 0 ≤ (st.recs[i0]).rate := st.rate_nonneg_idx i0
          have hdiff_le : |s - (st.recs[i0]).rate| ≤ p.w := by
            have h1 : (Nat.floor (s / p.w) : ℝ) ≤ s / p.w := Nat.floor_le (div_nonneg hs_nn hw_pos.le)
            have h2 := Nat.lt_floor_add_one (s / p.w)
            have h3 : (Nat.floor ((st.recs[i0]).rate / p.w) : ℝ) ≤ (st.recs[i0]).rate / p.w :=
              Nat.floor_le (div_nonneg hs0_nn hw_pos.le)
            have h4 := Nat.lt_floor_add_one ((st.recs[i0]).rate / p.w)
            rw [hfl_eq] at h3 h4
            have hdiv : |s / p.w - (st.recs[i0]).rate / p.w| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith
            rw [← sub_div, abs_div, abs_of_pos hw_pos, div_le_one hw_pos] at hdiv
            exact hdiv
          have hmul := mul_le_mul_of_nonneg_left hdiff_le (div_nonneg p.P_pos.le p.σ_pos.le)
          linarith [p.P_div_σ_mul_w]
    rankCloud_same_rank := fun i₁ i₂ hi₁ hi₂ k₁ hk1₁ hkM₁ k₂ hk1₂ hkM₂ hr₁ hr₂ hslot_eq => by
      have hslot1 : ∃ bs br, origSlotOf p hn hrate hRn m i₁ = .rankCloud bs br := by
        have ha₁ : i₁ ∈ activeIndices p.C st := (activeIndices_split p.C st i₁).mpr (Or.inl hi₁)
        have hcl₁ := isCloud_of_mem_activeCloudIndices hi₁
        have hv₁ := m.valid i₁ ha₁
        cases hg₁ : st.recs[i₁] with
        | atom _ => simp [hg₁, TrackA.Record.isCloud] at hcl₁
        | cloud _ _ =>
          cases hm₁ : m.ref i₁ with
          | atom _ => simp [hg₁, hm₁] at hv₁
          | cloud c₁ =>
            cases c₁ with
            | avg =>
              rw [(havg_point i₁ hi₁).mpr hm₁] at hr₁
              cases hr₁
            | rank ko hko1 hkoM =>
              refine ⟨binSOf p hrate i₁, binROf p hn hRn ko hko1 hkoM, ?_⟩
              unfold origSlotOf; simp only [ha₁, ↓reduceIte, hg₁, hm₁]
      obtain ⟨bs, br, hs₁⟩ := hslot1
      have hs₂ : origSlotOf p hn hrate hRn m i₂ = .rankCloud bs br := hslot_eq.symm.trans hs₁
      have hmem₁ : i₁ ∈ binMembersOf p hn hrate hRn m bs br := by
        unfold binMembersOf; exact Finset.mem_filter.mpr ⟨hi₁, hs₁⟩
      obtain ⟨i0, hrep, _, _, k0, hk1₀, hkM₀, hr0, _, _, _, _⟩ :=
        binRepOf_spec p hn hrate hRn m ⟨i₁, hmem₁⟩
      have hb₁ : binned.ref i₁ = m.ref i0 := by
        simp only [binned, binnedRefOf, hs₁, hrep]
      have hb₂ : binned.ref i₂ = m.ref i0 := by
        simp only [binned, binnedRefOf, hs₂, hrep]
      have hsame : RecordRef.cloud (CloudRef.rank k₁ hk1₁ hkM₁) = RecordRef.cloud (CloudRef.rank k₂ hk1₂ hkM₂) :=
        hr₁.symm.trans (hb₁.trans (hb₂.symm.trans hr₂))
      cases hsame; rfl
    avgCloud_slot := fun i hi => by
      have ha : i ∈ activeIndices p.C st := (activeIndices_split p.C st i).mpr (Or.inl hi.1)
      have hcl := isCloud_of_mem_activeCloudIndices hi.1
      have hm_avg : m.ref i = .cloud .avg := (havg_point i hi.1).mp hi.2
      cases hg : st.recs[i] with
      | atom _ => simp [hg, TrackA.Record.isCloud] at hcl
      | cloud _ _ => unfold origSlotOf; simp only [ha, ↓reduceIte, hg, hm_avg]
    rankAtom_slot := fun i hi => by
      have ha : i ∈ activeIndices p.C st := (activeIndices_split p.C st i).mpr (Or.inr hi.1)
      have hcl := isAtom_of_mem_activeAtomIndices hi.1
      have hv := m.valid i ha
      cases hg : st.recs[i] with
      | cloud _ _ => simp [hg, TrackA.Record.isCloud] at hcl
      | atom _ =>
        cases hm : m.ref i with
        | cloud _ => simp [hg, hm] at hv
        | atom a =>
          cases a with
          | rank _ _ _ => unfold origSlotOf; simp only [ha, ↓reduceIte, hg, hm]
          | direct msg =>
            have hs : origSlotOf p hn hrate hRn m i = .direct ⟨i.1, lt_of_lt_of_le i.2 st.len_le⟩ := by
              unfold origSlotOf; simp only [ha, ↓reduceIte, hg, hm]
            have hb : binned.ref i = .atom (.direct msg) := by
              simp only [binned, binnedRefOf, hs, hm]
            obtain ⟨_, _, _, hr⟩ := hi.2
            rw [hb] at hr; cases hr
    rankAtom_same_rank := fun i₁ i₂ hi₁ hi₂ k₁ hk1₁ hkM₁ k₂ hk1₂ hkM₂ hr₁ hr₂ => by
      have hslot : ∀ i (hi : i ∈ activeAtomIndices p.C st) k hk1 hkM,
          binned.ref i = .atom (.rank k hk1 hkM) → origSlotOf p hn hrate hRn m i = .rankAtom := by
        intro i hi k hk1 hkM hr
        have ha : i ∈ activeIndices p.C st := (activeIndices_split p.C st i).mpr (Or.inr hi)
        have hcl := isAtom_of_mem_activeAtomIndices hi
        have hv := m.valid i ha
        cases hg : st.recs[i] with
        | cloud _ _ => simp [hg, TrackA.Record.isCloud] at hcl
        | atom _ =>
          cases hm : m.ref i with
          | cloud _ => simp [hg, hm] at hv
          | atom a =>
            cases a with
            | rank _ _ _ => unfold origSlotOf; simp only [ha, ↓reduceIte, hg, hm]
            | direct msg =>
              have hs : origSlotOf p hn hrate hRn m i = .direct ⟨i.1, lt_of_lt_of_le i.2 st.len_le⟩ := by
                unfold origSlotOf; simp only [ha, ↓reduceIte, hg, hm]
              have hb : binned.ref i = .atom (.direct msg) := by
                simp only [binned, binnedRefOf, hs, hm]
              rw [hb] at hr; cases hr
      have hs₁ := hslot i₁ hi₁ k₁ hk1₁ hkM₁ hr₁
      have hs₂ := hslot i₂ hi₂ k₂ hk1₂ hkM₂ hr₂
      have hmem₁ : i₁ ∈ rankAtomMembersOf p m := by
        have ha₁ : i₁ ∈ activeIndices p.C st := (activeIndices_split p.C st i₁).mpr (Or.inr hi₁)
        have hcl₁ := isAtom_of_mem_activeAtomIndices hi₁
        have hv₁ := m.valid i₁ ha₁
        unfold rankAtomMembersOf
        refine Finset.mem_filter.mpr ⟨hi₁, ?_⟩
        cases hg₁ : st.recs[i₁] with
        | cloud _ _ => simp [hg₁, TrackA.Record.isCloud] at hcl₁
        | atom _ =>
          cases hm₁ : m.ref i₁ with
          | cloud _ => simp [hg₁, hm₁] at hv₁
          | atom a₁ =>
            cases a₁ with
            | rank _ _ _ => rfl
            | direct _ =>
              unfold origSlotOf at hs₁; simp only [ha₁, ↓reduceIte, hg₁, hm₁] at hs₁
              cases hs₁
      obtain ⟨i0, hrep, _, _, _, _, _, _, _, _⟩ := rankAtomRepOf_spec p m ⟨i₁, hmem₁⟩
      have hb₁ : binned.ref i₁ = m.ref i0 := by
        simp only [binned, binnedRefOf, hs₁, hrep]
      have hb₂ : binned.ref i₂ = m.ref i0 := by
        simp only [binned, binnedRefOf, hs₂, hrep]
      have hsame : RecordRef.atom (AtomRef.rank k₁ hk1₁ hkM₁) = RecordRef.atom (AtomRef.rank k₂ hk1₂ hkM₂) :=
        hr₁.symm.trans (hb₁.trans (hb₂.symm.trans hr₂))
      cases hsame; rfl
    directAtom_slot := fun i hi => by
      have ha : i ∈ activeIndices p.C st := (activeIndices_split p.C st i).mpr (Or.inr hi.1)
      have hcl := isAtom_of_mem_activeAtomIndices hi.1
      obtain ⟨msg, hmsg⟩ := hi.2
      have hm_dir : m.ref i = .atom (.direct msg) := hdirect_orig i ha msg hmsg
      cases hg : st.recs[i] with
      | cloud _ _ => simp [hg, TrackA.Record.isCloud] at hcl
      | atom _ => unfold origSlotOf; simp only [ha, ↓reduceIte, hg, hm_dir]
  }, ?_, ?_⟩
  -- Bound `binned.maxCost ≤ m.maxCost + p.P * p.w`.
  · by_cases hne : (activeIndices p.C st).Nonempty
    · rw [MatchState.maxCost_le_iff _ hne]
      intro i hi
      have hvi := m.valid i hi
      have hm_le := m.cost_le_maxCost hi
      cases hget : st.recs[i] with
      | cloud x s =>
        cases href : m.ref i with
        | atom _ => simp [hget, href] at hvi
        | cloud cref =>
          cases cref with
          | avg =>
            have hs : origSlotOf p hn hrate hRn m i = .avgCloud := by
              unfold origSlotOf; simp only [hi, ↓reduceIte, hget, href]
            have href_eq : binned.ref i = m.ref i := by simp only [binned, binnedRefOf, hs]
            have hcost_eq : binned.cost i = m.cost i := by unfold MatchState.cost; rw [href_eq]
            rw [hcost_eq]; linarith [mul_nonneg p.P_pos.le hw_pos.le]
          | rank k hk1 hkM =>
            let bs := binSOf p hrate i
            let br := binROf p hn hRn k hk1 hkM
            have hi_cl : i ∈ activeCloudIndices p.C st := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, (Finset.mem_filter.mp hi).2⟩
              change (st.recs[i]).isCloud = true; rw [hget]; rfl
            have hslot : origSlotOf p hn hrate hRn m i = .rankCloud bs br := by
              unfold origSlotOf; simp only [hi, ↓reduceIte, hget, href]; rfl
            have hmem : i ∈ binMembersOf p hn hrate hRn m bs br := by
              unfold binMembersOf; exact Finset.mem_filter.mpr ⟨hi_cl, hslot⟩
            obtain ⟨i0, hrep, _, hi0_min, k0, hk1₀, hkM₀, hr0, _, _, _, hbr0⟩ :=
              binRepOf_spec p hn hrate hRn m ⟨i, hmem⟩
            have hk0_le_k : k0 ≤ k := by simpa [origRankOf, hr0, href] using hi0_min i hmem
            have hcost_b : binned.cost i = rankCloudCost p n w x s k0 hk1₀ hkM₀ := by
              unfold MatchState.cost
              have hnr : binned.ref i = .cloud (.rank k0 hk1₀ hkM₀) := by
                simp only [binned, binnedRefOf, hslot, hrep, hr0]
              rw [hget, hnr]
            have hcost_m : m.cost i = rankCloudCost p n w x s k hk1 hkM := by
              unfold MatchState.cost; rw [hget, href]
            rw [hcost_b]
            rw [hcost_m] at hm_le
            unfold rankCloudCost at hm_le ⊢
            simp only [hget, href] at hvi
            have hsc_ge : rankScore n w k hk1 hkM ≤ rankScore n w k0 hk1₀ hkM₀ :=
              rankScore_anti w hk1₀ hk0_le_k hkM hvi.1
            set r := Real.log (k : ℝ) / (n : ℝ)
            set r0 := Real.log (k0 : ℝ) / (n : ℝ)
            have hr0_le_r : r0 ≤ r := by
              have hk0_pos : (0 : ℝ) < (k0 : ℝ) := by exact_mod_cast (show 0 < k0 by omega)
              exact div_le_div_of_nonneg_right
                (Real.log_le_log hk0_pos (by exact_mod_cast hk0_le_k)) hnR.le
            have hr0_nn : 0 ≤ r0 := div_nonneg (Real.log_nonneg (by exact_mod_cast hk1₀)) hnR.le
            have hfl_eq : Nat.floor (r0 / p.w) = Nat.floor (r / p.w) := by
              have := congrArg Fin.val hbr0
              simpa [binROf, br, r, r0] using this
            have hr_diff : r - r0 ≤ p.w := by
              have h1 : (Nat.floor (r0 / p.w) : ℝ) ≤ r0 / p.w := Nat.floor_le (div_nonneg hr0_nn hw_pos.le)
              have h2 := Nat.lt_floor_add_one (r / p.w)
              rw [hfl_eq] at h1
              have hdiv : (r - r0) / p.w ≤ 1 := by rw [sub_div]; linarith
              exact (div_le_one hw_pos).mp hdiv
            have hpsi_diff : psiDE p.P p.σ (s - r0) - psiDE p.P p.σ (s - r) ≤ p.P * p.w := by
              have h1 := psiDE_sub_le_P_mul_sub p.P_ge_one p.σ_pos (u := s - r) (v := s - r0) (by linarith)
              have h2 : p.P * (s - r0 - (s - r)) ≤ p.P * p.w :=
                mul_le_mul_of_nonneg_left (by linarith) p.P_pos.le
              linarith
            linarith
      | atom x =>
        cases href : m.ref i with
        | cloud _ => simp [hget, href] at hvi
        | atom aref =>
          cases aref with
          | direct msg =>
            have hs : origSlotOf p hn hrate hRn m i = .direct ⟨i.1, lt_of_lt_of_le i.2 st.len_le⟩ := by
              unfold origSlotOf; simp only [hi, ↓reduceIte, hget, href]
            have href_eq : binned.ref i = m.ref i := by simp only [binned, binnedRefOf, hs]
            have hcost_eq : binned.cost i = m.cost i := by unfold MatchState.cost; rw [href_eq]
            rw [hcost_eq]; linarith [mul_nonneg p.P_pos.le hw_pos.le]
          | rank k hk1 hkM =>
            have hi_at : i ∈ activeAtomIndices p.C st := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, (Finset.mem_filter.mp hi).2⟩
              change (st.recs[i]).isCloud = false; rw [hget]; rfl
            have hslot : origSlotOf p hn hrate hRn m i = .rankAtom := by
              unfold origSlotOf; simp only [hi, ↓reduceIte, hget, href]
            have hmem : i ∈ rankAtomMembersOf p m := by
              unfold rankAtomMembersOf; exact Finset.mem_filter.mpr ⟨hi_at, by simp [href]⟩
            obtain ⟨i0, hrep, _, hi0_max, k0, hk1₀, hkM₀, hr0, _, _⟩ := rankAtomRepOf_spec p m ⟨i, hmem⟩
            have hcost_b : binned.cost i = rankAtomCost p n w x k0 hk1₀ hkM₀ := by
              unfold MatchState.cost
              have hnr : binned.ref i = .atom (.rank k0 hk1₀ hkM₀) := by
                simp only [binned, binnedRefOf, hslot, hrep, hr0]
              rw [hget, hnr]
            have hcost_m : m.cost i = rankAtomCost p n w x k hk1 hkM := by
              unfold MatchState.cost; rw [hget, href]
            rw [hcost_b]
            rw [hcost_m] at hm_le
            unfold rankAtomCost at hm_le ⊢
            have hsc_le : Real.log (k : ℝ) / (n : ℝ) + rankScore n w k hk1 hkM ≤
                Real.log (k0 : ℝ) / (n : ℝ) + rankScore n w k0 hk1₀ hkM₀ := by
              simpa [atomKeyScore, hr0, href] using hi0_max i hmem
            linarith [mul_nonneg p.P_pos.le hw_pos.le]
    · unfold MatchState.maxCost
      simp only [hne, ↓reduceDIte]
      linarith [mul_nonneg p.P_pos.le hw_pos.le]
  -- Equivalence `binned.isAveragedSeg ↔ m.isAveragedSeg`.
  · constructor
    · rintro ⟨i, hi_cl, hi_avg⟩; exact ⟨i, hi_cl, (havg_point i hi_cl).mp hi_avg⟩
    · rintro ⟨i, hi_cl, hi_avg⟩; exact ⟨i, hi_cl, (havg_point i hi_cl).mpr hi_avg⟩

end FeedbackDMC.TrackB
