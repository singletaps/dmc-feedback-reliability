module

public import RateChecks.Main

/-!
# A variance certificate using a reference level

After subtracting the reference level, a row has maximum at least
one, sum at most one, and a unit gap. The two scalar tests on the
weights are separate from the matrix calculation.
-/

@[expose] public section
namespace RateChecks

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
variable {p w c : I → ℝ} {M : I → I → ℝ} {t : ℝ}

private lemma ref_row (hg : Gap M) (hb : ∀ i, 1 ≤ M i i)
    (hs : ∀ i, ∑ j, M i j ≤ 1) (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i j, i ≠ j → ∑ k, w k * p k ≤ w i + Fintype.card I * (w j * p j))
    (i : I) :
    ∑ j, w j * p j * (M i j - if i = j then 1 else 0) ≤ w i * (M i i - 1) := by
  let u := ∑ k, w k * p k
  let K : ℝ := Fintype.card I
  have hk : 0 < K := by
    have : Nonempty I := ⟨i⟩
    unfold K
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let d := max 0 ((u-w i)/K)
  have hd : 0 ≤ d := le_max_left ..
  have hk' : u-K*d ≤ w i := by
    have hz := (div_le_iff₀ hk).mp (show (u-w i)/K ≤ d from le_max_right ..)
    linarith
  let y := fun j => M i j - if i = j then (1:ℝ) else 0
  have hy : ∑ j, y j ≤ 0 := by
    simp only [y, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
    exact sub_nonpos.mpr (hs i)
  have h (j) : w j * p j * y j ≤
      (w j * p j - d) * (M i i - 1) + d * y j := by
    by_cases he : i = j
    · subst j; simp [y]; linarith
    have hd' : d ≤ w j * p j := by
      refine max_le (mul_nonneg (hw j) (hp j)) ((div_le_iff₀ hk).mpr ?_)
      unfold u K
      linarith only [hr i j he]
    have hle : y j ≤ M i i - 1 := by
      simp [y, he]
      linarith only [hg i j he]
    linarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hd')]
  have hu := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul] at hu
  refine hu.trans ?_
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hd hy)).trans
    (mul_le_mul_of_nonneg_right hk' (sub_nonneg.mpr (hb i)))

omit [DecidableEq I] in
private lemma ref_column (h : ∑ i, p i = 1) (hp : ∀ i, 0 ≤ p i)
    (j : I) (hc : 0 < c j) (hv : column p M j < t) :
    2 * p j * (M j j - ∑ i, p i * M i j) < t / c j + c j * (p j * (1-p j)) := by
  classical
  let m := ∑ i, p i * M i j
  let y := fun i => M i j - m
  have hy : ∑ i, p i * y i = 0 := by
    simp only [y, mul_sub, sum_sub_distrib, ← sum_mul, h, one_mul, m, sub_self]
  have hz (i) : 0 ≤ p i * (y i)^2 + (2*c j*p j) * (p i * y i) +
      p i * (c j*p j)^2 +
      (if i = j then p j*((c j)^2-2*c j*y j-2*(c j)^2*p j) else 0) := by
    by_cases he : i = j
    · subst i
      rw [ite_eq_left rfl]
      linarith only [mul_nonneg (hp j) (sq_nonneg (y j + c j*p j - c j))]
    · rw [ite_eq_right he]
      linarith only [mul_nonneg (hp i) (sq_nonneg (y i + c j*p j))]
  have hsum := sum_nonneg (s := univ) fun i _ => hz i
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq', mem_univ, ite_true,
    hy, h] at hsum
  change ∑ i, p i * (y i)^2 < t at hv
  change 2 * p j * y j < _
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hc]
  linarith only [hsum, hv]

omit [DecidableEq I] in
theorem reference_variance (hg : Gap M) (hb : ∀ i, 1 ≤ M i i)
    (hs : ∀ i, ∑ j, M i j ≤ 1) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (hw : ∀ i, 0 ≤ w i) (he : ∃ i, 0 < w i) (hc : ∀ i, 0 < c i)
    (hr : ∀ i j, i ≠ j → ∑ k, w k * p k ≤ w i + Fintype.card I * (w j * p j))
    (hv : 0 ≤ ∑ j, w j * ((2-c j)*(p j*(1-p j)) - t / c j)) :
    ∃ j, t ≤ column p M j := by
  classical
  by_contra! hlt
  have hy := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (ref_row hg hb hs hp hw hr i) (hp i)
  have hid (i j : I) :
      p i * (w j * p j * (M i j - if i = j then 1 else 0)) =
      w j * p j * (p i * M i j) - (if i = j then w j * p j * p j else 0) := by
    split
    · subst i; ring
    · ring
  simp_rw [mul_sum, hid] at hy
  rw [sum_comm] at hy
  simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true] at hy
  obtain ⟨i,hi⟩ := he
  have hz : (∑ j, w j * (2*p j*(M j j - ∑ k, p k * M k j))) <
      ∑ j, w j * (t/c j + c j * (p j*(1-p j))) :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
      (ref_column h hp j (hc j) (hlt j)).le (hw j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (ref_column h hp i (hc i) (hlt i)) hi⟩

  rw [← sub_neg, ← sum_sub_distrib] at hz
  rw [← sub_nonneg] at hy
  have ha := add_nonneg hv (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hy)
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib] at ha
  apply hz.not_ge
  convert ha using 1
  apply sum_congr rfl
  intro j _
  ring

end RateChecks
