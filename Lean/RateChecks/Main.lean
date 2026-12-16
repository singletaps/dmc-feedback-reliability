module

public import RateChecks.FiveMoment
public import RateChecks.Large

/-!
# Variance obstruction to concentration for K ≥ 5

In each row i the diagonal coordinate has a unit gap. If all label
probabilities are at most 2(K-1)/K², or one of them equals this cutoff,
some column variance is at least (K-1)/K². Zero probabilities are allowed.
-/

@[expose] public section
namespace RateChecks

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
variable {p : I → ℝ} {M : I → I → ℝ} {k : I}

lemma five_loss (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) (hK : Fintype.card I = 5)
    (hk : ∀ i, p i ≤ p k) (hcap : p k ≤ 8/25) :
    (1-p k) * loss p ≤ (3/10+moment p-3*p k/2)*(moment p-1/5) := by
  have ha : (Fintype.card I : ℝ)*(1/5) = 1 := by norm_num [hK]
  have hq := moment_ge h ha
  have ht := hq.trans (q_le hp h hk)
  have hb := five_cap hp h fun i => (hk i).trans hcap
  let c := 3/10+moment p-3*p k/2
  let f := fun i j => p j * bad p i j ^ 2
  let g := fun i j => (p i+p j-2/5)^2
  have hj (i j : I) : 3*(1-p k)*(f i j + f j i) +
      (if i = j then c*g i i else 0) ≤ c*g i j := by
    by_cases hij : i = j
    · subst j; simp [f, bad]
    simp only [hij, Ne.symm hij, ite_false, add_zero, f, bad, g]
    have hL := five_scalar ht hcap hq hb (five_sq h hK k) (add_nonneg (hp i) (hp j))
    rw [show moment p - p i - p j = moment p - (p i+p j) by ring,
      show moment p - p j - p i = moment p - (p i+p j) by ring]
    unfold c
    linarith only [hL]
  have hz := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hj i j
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true] at hz
  rw [sum_comm (f := fun i j => f j i)] at hz
  have hh : (∑ i, ∑ j, g i j) = 6*(moment p-1/5) + ∑ i, g i i := off_diagonal h hK
  rw [hh] at hz
  change (1-p k) * (∑ i, ∑ j, f i j) ≤ c*(moment p-1/5)
  linarith only [hz]

lemma five (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) (hK : Fintype.card I = 5)
    (hk : ∀ i, p i ≤ p k) (hcap : p k ≤ 8/25) :
    4/25 ≤ moment p - 2 * (∑ i, p i^3) + (moment p)^2 - (1-p k) * loss p := by
  have ha : (Fintype.card I:ℝ)*(1/5) = 1 := by norm_num [hK]
  rw [moment_id h ha]
  linarith only [five_loss hp h hK hk hcap, five_third h hK hk]

omit [DecidableEq I] in
lemma reach {v : ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (hv : v ≤ ∑ i, p i * column p M i) : ∃ j, v ≤ column p M j := by
  by_contra! hlt
  have hpos : ∃ i, 0 < p i := by
    by_contra! he
    have hh := sum_nonpos (s := univ) (f := p) fun i _ => he i
    linarith
  obtain ⟨i,hi⟩ := hpos
  have hs : (∑ j, p j * column p M j) < ∑ j, p j * v :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hlt j).le (hp j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hlt i) hi⟩
  rw [← sum_mul,h,one_mul] at hs
  exact hs.not_ge hv

noncomputable def target (K : ℕ) : ℝ := ((K:ℝ)-1)/(K:ℝ)^2

omit [DecidableEq I] in
theorem variance_lower (hK : 5 ≤ Fintype.card I)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) (hg : Gap M)
    (hw : (∀ i, p i ≤ 2*target (Fintype.card I)) ∨
      ∃ i, p i = 2*target (Fintype.card I)) :
    ∃ j, target (Fintype.card I) ≤ column p M j := by
  classical
  have hn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k, _, hk⟩ := exists_max_image univ p univ_nonempty
  have hmax (i : I) := hk i (mem_univ i)
  have hKr : 5 ≤ (Fintype.card I:ℝ) := by exact_mod_cast hK
  have hKp : 0 < (Fintype.card I:ℝ) := by linarith
  let a := (1:ℝ) / Fintype.card I
  have ha : Fintype.card I * a = 1 := by unfold a; field_simp
  have he : target (Fintype.card I) = a * (1-a) := by
    unfold target a
    field_simp
  by_cases ht : p k ≤ 2*target (Fintype.card I)
  · apply reach hp h
    refine le_trans ?_ (projection_bound hp h hmax hg)
    rcases hK.eq_or_lt with h5 | h6
    · rw [← h5] at ht ⊢
      norm_num [target] at ht ⊢
      exact five hp h h5.symm hmax ht
    · rw [he] at ht ⊢
      exact large hp h hmax ha (by unfold a; positivity) h6 (by linarith only [ht])
  · rcases hw with hw | ⟨i, hi⟩
    · exact False.elim (ht (hw k))
    have hne : k ≠ i := fun heq => ht ((congrArg p heq).trans hi).le
    have hpos : 0 ≤ target (Fintype.card I) :=
      div_nonneg (by linarith) (sq_nonneg _)
    exact two_columns hp hg hne hpos (le_of_not_ge ht) hi.ge

end RateChecks
