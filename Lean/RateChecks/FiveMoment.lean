module

public import RateChecks.FiveScalar

/-! # Five labels. The cap, skewness and pair bounds -/

@[expose] public section
namespace RateChecks

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
variable {p : I → ℝ} {k : I}

omit [DecidableEq I] in
lemma five_cap (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (hu : ∀ i, p i ≤ 8/25) : moment p ≤ 31/100 := by
  by_cases hmid : ∃ i, 1/25 ≤ p i ∧ p i ≤ 1/4
  · obtain ⟨i, hl, hr⟩ := hmid
    have hh := single_le_sum (f := fun j => p j * (8/25 - p j))
      (fun j _ => mul_nonneg (hp j) (sub_nonneg.mpr (hu j))) (mem_univ i)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h, ← sq] at hh
    unfold moment
    linarith only [hh, mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ 7/25 - p i by linarith)]
  let S := univ.filter fun i => 1/4 < p i
  have hs : (S.card:ℝ) < 4 := by
    by_cases hne : S.Nonempty
    · have hL := sum_lt_sum_of_nonempty (s := S) (f := fun _ => (1:ℝ)/4) (g := p)
        hne (fun i hi => (mem_filter.mp hi).2)
      have hR := sum_le_sum_of_subset_of_nonneg (f := p) (subset_univ S)
        (fun i _ _ => hp i)
      rw [sum_const, nsmul_eq_mul] at hL
      linarith
    · simp [not_nonempty_iff_eq_empty.mp hne]
  have hnat : S.card < 4 := by exact_mod_cast hs
  have hreal : (S.card:ℝ) ≤ 3 := by exact_mod_cast (show S.card ≤ 3 by omega)
  have he (i : I) : p i^2 ≤ 1/25*p i + (8/25 * (8/25-1/25)) *
      (if 1/4 < p i then 1 else 0) := by
    split
    next hbig => nlinarith [hu i, hp i]
    next hsmall =>
      have hn : p i < 1/25 :=
        lt_of_not_ge fun hge => hmid ⟨i,hge,le_of_not_gt hsmall⟩
      nlinarith [hp i]
  have hb := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h, ← sum_filter, sum_const,
    nsmul_eq_mul] at hb
  unfold S at hreal
  unfold moment
  linarith only [hb,hreal]

lemma five_sq (h : ∑ i, p i = 1) (hK : Fintype.card I = 5) (k : I) :
    5/4 * (p k-1/5)^2 ≤ moment p-1/5 := by
  have hc : (Fintype.card I:ℝ)*(1/5) = 1 := by norm_num [hK]
  have hh := sum_mul_sq_le_sq_mul_sq (univ.erase k) (fun i => p i - 1/5)
    (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_erase_eq_sub (mem_univ k), square_center h hc,
    sum_sub_distrib, h, sum_const, card_univ, hK, nsmul_eq_mul] at hh
  push_cast at hh
  linarith only [hh]

lemma five_third (h : ∑ i, p i = 1) (hK : Fintype.card I = 5)
    (hk : ∀ i, p i ≤ p k) :
    third p (1/5) ≤ 3/4 * (p k-1/5) * (moment p-1/5) := by
  let u := p k-1/5
  let z := fun i => p i-1/5
  have hc : (Fintype.card I:ℝ)*(1/5) = 1 := by norm_num [hK]
  have hsq : (∑ i, z i^2) = moment p-1/5 := square_center h hc
  have hz : ∑ i, z i = 0 := by
    unfold z
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h, hc, sub_self]
  have hu : 0 ≤ u := by
    have hb := sum_le_card_nsmul univ p (p k) (fun i _ => hk i)
    rw [h, card_univ, hK, nsmul_eq_mul] at hb
    push_cast at hb
    unfold u
    linarith
  have hf (i : I) : z i^3 ≤ (u/2)*z i^2 + (7*u^2/16)*z i + u^3/16 := by
    have hle : z i ≤ u := by unfold z u; linarith [hk i]
    linarith only [mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg (z i+u/4))]
  have hl := sum_le_sum (s := univ) fun i _ => hf i
  simp only [sum_add_distrib, ← mul_sum, hsq, hz, sum_const, card_univ, hK,
    nsmul_eq_mul] at hl
  push_cast at hl
  have hh := mul_le_mul_of_nonneg_left (five_sq h hK k) hu
  change (∑ i, z i^3) ≤ 3/4 * u * (moment p-1/5)
  unfold u at *
  linarith only [hl,hh]

omit [DecidableEq I] in
lemma off_diagonal (h : ∑ i, p i = 1) (hK : Fintype.card I = 5) :
    ∑ i, ∑ j, (p i + p j - 2/5)^2 =
      6*(moment p-1/5) + ∑ i, (p i + p i - 2/5)^2 := by
  let z := fun i => p i-1/5
  have hc : (Fintype.card I:ℝ)*(1/5) = 1 := by norm_num [hK]
  have hs : (∑ i, z i^2) = moment p-1/5 := square_center h hc
  have hz : ∑ i, z i = 0 := by
    unfold z
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h, hc, sub_self]
  have he (i j : I) : (p i+p j-2/5)^2 = z i^2 + (2*z i)*z j + z j^2 := by
    unfold z
    ring
  have hf (i : I) : (p i+p i-2/5)^2 = 4*z i^2 := by unfold z; ring
  simp_rw [hf, he, sum_add_distrib, ← mul_sum, hz, sum_const, card_univ,
    nsmul_eq_mul, hs, hK, mul_zero, sum_const_zero]
  simp only [← mul_sum, hs]
  push_cast
  ring

end RateChecks
