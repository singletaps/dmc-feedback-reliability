module

public import RateChecks.Correction

/-! # Finite moments and the general off-diagonal bound -/

@[expose] public section
noncomputable section

namespace RateChecks

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
variable {p : I → ℝ} {a : ℝ} {k : I}

def third (p : I → ℝ) (a : ℝ) := ∑ i, (p i - a)^3

omit [DecidableEq I] in
lemma square_sum (h : ∑ i, p i = 1) (b : ℝ) :
    ∑ i, (b - p i)^2 = moment p - 2*b + Fintype.card I * b^2 := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, h]
  unfold moment
  ring

omit [DecidableEq I] in
lemma square_center (h : ∑ i, p i = 1) (ha : Fintype.card I * a = 1) :
    ∑ i, (p i - a)^2 = moment p - a := by
  simp_rw [show ∀ x : ℝ, (x-a)^2 = (a-x)^2 from fun x => by ring, square_sum h]
  linarith only [congrArg (· * a) ha]

omit [DecidableEq I] in
lemma moment_ge (h : ∑ i, p i = 1) (ha : Fintype.card I * a = 1) :
    a ≤ moment p := by
  rw [← sub_nonneg, ← square_center h ha]
  exact sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] in
lemma moment_id (h : ∑ i, p i = 1) (ha : Fintype.card I * a = 1) :
    moment p - 2 * (∑ i, p i ^ 3) + (moment p)^2 =
    a*(1-a)+(1-4*a)*(moment p-a)-2*third p a+(moment p-a)^2 := by
  have he (i : I) : (p i-a)^3 = p i^3 - (3*a)*(p i)^2 + (3*a^2)*p i - a^3 := by ring
  unfold third moment
  simp_rw [he, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, h]
  linarith only [congrArg (· * a^2) ha]

omit [DecidableEq I] in
lemma third_le (h : ∑ i, p i = 1) (hk : ∀ i, p i ≤ p k)
    (ha : Fintype.card I * a = 1) :
    third p a ≤ (p k-a)*(moment p-a) := by
  rw [← square_center h ha, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith [hk i]) (sq_nonneg _)

private lemma cubic_bound {x b Q : ℝ} (hx : 0 ≤ x) (hb : b ≤ Q) (hQ : 0 < Q) :
    x * (max (b-x) 0)^2 ≤ 4/27 * Q * b^2 := by
  rcases le_total (b-x) 0 with h | h
  · rw [max_eq_right h]; simp; positivity
  rw [max_eq_left h]
  linarith only [mul_nonneg (show 0 ≤ 4*b-3*x by linarith) (sq_nonneg (b-3*x)),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg b)]

theorem cost_bound (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (hk : ∀ i, p i ≤ p k) (ha : Fintype.card I * a = 1) (ha0 : 0 < a)
    (hK : 2 ≤ Fintype.card I) :
    loss p ≤ (4/27 * Fintype.card I * (Fintype.card I - 2 : ℝ)) *
      (moment p)^2 * (moment p - a) := by
  have hQ := ha0.trans_le (moment_ge h ha)
  have hK' : 2 ≤ (Fintype.card I : ℝ) := by exact_mod_cast hK
  let c := ((Fintype.card I : ℝ)-2) * (4/27 * moment p)
  have step (i : I) : (∑ j, p j * bad p i j ^ 2) ≤ c * (moment p - p i)^2 := by
    by_cases hik : i = k
    · subst i
      have hc : 0 ≤ c := mul_nonneg (by linarith) (by positivity)
      simp only [(bad_max hp h hk _).2, zero_pow (by decide : 2 ≠ 0), mul_zero, sum_const_zero]
      exact mul_nonneg hc (sq_nonneg _)
    let S := (univ.erase i).erase k
    have hki : k ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hik, mem_univ _⟩
    have hc : (S.card:ℝ) = (Fintype.card I:ℝ) - 2 := by
      unfold S
      rw [card_erase_of_mem hki, card_erase_of_mem (mem_univ i), card_univ,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    have hl := sum_le_card_nsmul S (fun j => p j * bad p i j ^ 2)
      (4/27 * moment p * (moment p - p i)^2) (by
        intro j hj
        have hn : i ≠ j := Ne.symm (mem_erase.mp (mem_erase.mp hj).2).1
        simp only [bad, hn, ite_false]
        exact cubic_bound (hp j) (sub_le_self _ (hp i)) hQ)
    rw [nsmul_eq_mul, hc] at hl
    unfold S at hl
    simp only [sum_erase_eq_sub hki, sum_erase_eq_sub (mem_univ i),
      (show bad p i i = 0 by simp [bad]), (bad_max hp h hk i).1,
      zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hl
    exact hl.trans_eq (by unfold c; ring)
  have hs := sum_le_sum (s := univ) fun i _ => step i
  rw [← mul_sum, square_sum h] at hs
  have he : moment p - 2*moment p + Fintype.card I * (moment p)^2 =
      Fintype.card I * moment p * (moment p-a) := by
    linarith only [congrArg (· * moment p) ha]
  rw [he] at hs
  exact hs.trans_eq (by unfold c; ring)

end RateChecks
