module

public import RateChecks.Projection

/-! # Cost of the diagonal correction -/

@[expose] public section

namespace RateChecks

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
variable {p : I → ℝ} {M : I → I → ℝ} {k : I}

omit [Fintype I] [DecidableEq I] in
lemma sq_weight (hp : ∀ i, 0 ≤ p i) (v : I → ℝ) (S : Finset I) :
    (∑ j ∈ S, p j * v j)^2 ≤ (∑ j ∈ S, p j) * ∑ j ∈ S, p j * v j ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun j => Real.sqrt (p j))
    (fun j => Real.sqrt (p j) * v j)
  simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hp _)] using h

omit [DecidableEq I] in
lemma q_le (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) (hk : ∀ i, p i ≤ p k) :
    moment p ≤ p k := by
  unfold moment
  calc
    _ ≤ ∑ i, p i * p k := sum_le_sum fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hk i) (hp i)
    _ = _ := by rw [← sum_mul, h, one_mul]

lemma bad_max (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) (hk : ∀ i, p i ≤ p k) (i : I) :
    bad p i k = 0 ∧ bad p k i = 0 := by
  have hq := q_le hp h hk
  simp [bad, max_eq_right (show moment p - p i - p k ≤ 0 by linarith [hp i]),
    max_eq_right (show moment p - p k - p i ≤ 0 by linarith [hp i])]

lemma correction (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) (hk : ∀ i, p i ≤ p k) :
    (∑ i, ∑ j, p i * p j * adj p i j ^ 2) ≤ (1-p k) * loss p := by
  rw [loss, mul_sum]
  apply sum_le_sum
  intro i _
  have hpk : p k ≤ 1 := by
    simpa only [h] using single_le_sum (f := p) (fun x _ => hp x) (mem_univ k)
  by_cases hi : p i = 0
  · simp only [hi, zero_mul, sum_const_zero]
    exact mul_nonneg (sub_nonneg.mpr hpk)
      (sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _))
  have he (j : I) : p i * p j * adj p i j ^ 2 =
      (if i = j then (∑ l, p l * bad p i l)^2 else 0) +
        p i * (p j * bad p i j ^ 2) := by
    by_cases hh : i = j
    · subst j
      have hii : bad p i i = 0 := by simp [bad]
      simp only [adj, ite_true, hii, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      field_simp
    · simp [adj, hh, mul_assoc]
  simp_rw [he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  by_cases hik : i = k
  · subst i
    simp [(bad_max hp h hk _).2]
  have hki : k ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hik, mem_univ _⟩
  have hsq := sq_weight hp (bad p i) ((univ.erase i).erase k)
  simp only [sum_erase_eq_sub hki, sum_erase_eq_sub (mem_univ i), h,
    (show bad p i i = 0 by simp [bad]), (bad_max hp h hk i).1, mul_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero] at hsq
  linarith only [hsq]

theorem projection_bound (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (hk : ∀ i, p i ≤ p k) (hg : Gap M) :
    moment p - 2 * (∑ i, p i ^ 3) + (moment p)^2 - (1-p k) * loss p ≤
      ∑ j, p j * column p M j := by
  have he := dual hp h hg
  simp_rw [mul_sub, sum_sub_distrib, centered_energy h] at he
  exact le_trans (sub_le_sub_left (correction hp h hk) _) he

lemma two_columns (hp : ∀ i, 0 ≤ p i) (hg : Gap M) {i j : I} (hne : i ≠ j)
    {v : ℝ} (hv : 0 ≤ v) (hi : 2*v ≤ p i) (hj : 2*v ≤ p j) :
    ∃ l, v ≤ column p M l := by
  have aux (x : I) (hx : 1 ≤ |M i x - M j x|) : v ≤ column p M x := by
    let b := ∑ k, p k * M k x
    let f := fun k => p k * (M k x - b)^2
    have hh : ({i,j} : Finset I) ⊆ univ := subset_univ _
    have hl := sum_le_sum_of_subset_of_nonneg (f := f) hh
      (fun k _ _ => mul_nonneg (hp k) (sq_nonneg _))
    rw [sum_pair hne] at hl
    have hsq : 1 ≤ (M i x-M j x)^2 := by
      simpa using pow_le_pow_left₀ zero_le_one hx 2
    apply le_trans _ hl
    unfold f
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (M i x-b)),
      mul_le_mul_of_nonneg_right hj (sq_nonneg (M j x-b)),
      mul_nonneg hv (sq_nonneg (M i x+M j x-2*b)), mul_le_mul_of_nonneg_left hsq hv]
  by_cases h : 1 ≤ M i i - M j i
  · exact ⟨i, aux i (h.trans (le_abs_self _))⟩
  · exact ⟨j, aux j ((show 1 ≤ -(M i j-M j j) by
      linarith [hg i j hne, hg j i hne.symm]).trans (neg_le_abs _))⟩

end RateChecks
