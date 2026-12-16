module

public import RateChecks.RankKernel

/-!
# Comparing different numbers of feedback steps

The operator contracts are deliberately explicit. The propagation lemma
allows the two terminal functions to have unrelated state types.
-/

@[expose] public section
namespace RateChecks.Scale

open Finset Real

variable {c e h k l r t a b x y d n m j q s u v p w : ℝ}

theorem coordinate_fenchel (hu : 0 < u) (hv : 0 ≤ v) (hn : 0 < n) (hq : 0 < q)
    (hd : q/n*(v*log (v/u)-v+u) ≤ d) :
    v*x-d ≤ u*(q/n)*(exp (n*x/q)-1) := by
  have he : x/(q/n) = n*x/q := by field_simp
  rw [← he]
  rcases eq_or_lt_of_le hv with hz | hz
  · rw [← hz] at hd ⊢
    simp only [zero_mul,sub_zero,zero_add] at hd ⊢
    linarith only [hd,mul_pos (mul_pos hu (div_pos hq hn)) (exp_pos (x/(q/n)))]
  · linarith only [SecondOrder.fenchel_coordinate hu hz (div_pos hq hn) x,hd]

theorem coordinate_aggregate {ι : Type} [Fintype ι] (p w D f : ι → ℝ)
    (hn : 0 < n) (hq : 0 < q) (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, q/n*(w i*log (w i/p i)-w i+p i) ≤ D i)
    (hs : ∑ i, p i*exp (n*(f i-a)/q) = ∑ i, p i) :
    ∑ i, (w i*f i-D i) ≤ (∑ i, w i)*a := by
  have h₁ := sum_le_sum (s := univ) fun i _ =>
    coordinate_fenchel (x := f i-a) (hp i) (hw i) hn hq (hd i)
  have he : ∀ i, p i*(q/n)*(exp (n*(f i-a)/q)-1) =
      (p i*exp (n*(f i-a)/q)-p i)*(q/n) := by intro i; ring
  have hv : ∀ i, w i*(f i-a)-D i = w i*f i-D i-w i*a := by intro i; ring
  simp_rw [he,hv] at h₁
  rw [sum_sub_distrib,← sum_mul,← sum_mul,sum_sub_distrib,sum_sub_distrib,hs,
    sub_self,zero_mul] at h₁
  rw [sum_sub_distrib]
  exact sub_nonpos.mp h₁

theorem weighted_displacement (hd : v-u ≤ d) (hp : 0 ≤ p)
    (ha : w ≤ p*v) : w ≤ p*u+p*d := by
  linarith only [ha,mul_le_mul_of_nonneg_left hd hp]

theorem split_endpoints {α β : Type} [Nonempty β] (f A : α → ℝ) (g B : β → ℝ)
    (h : ∀ i j, f i-g j ≤ c+A i-B j)
    (hk : ∀ j, k ≤ g j-B j) (he : ∀ d > k, ∃ j, g j-B j < d) :
    (∀ i, f i ≤ c+k+A i) ∧ (∀ j, k+B j ≤ g j) := by
  constructor
  · intro i
    by_contra! hh
    obtain ⟨j,hj⟩ := he (f i-A i-c) (by linarith)
    linarith only [hj,h i j]
  · intro j
    linarith only [hk j]

theorem block_compare {α β : Type} [Nonempty β]
    (T : (α → ℝ) → ℝ) (U : (β → ℝ) → ℝ)
    (f A : α → ℝ) (g B : β → ℝ)
    (hf : ∀ t : ℝ, (∀ i, f i ≤ t+A i) → T f ≤ t+T A)
    (hg : ∀ t : ℝ, (∀ i, t+B i ≤ g i) → t+U B ≤ U g)
    (h : ∀ i j, f i-g j ≤ c+A i-B j)
    (hk : ∀ j, k ≤ g j-B j) (he : ∀ d > k, ∃ j, g j-B j < d)
    (hu : T A ≤ U B+e) :
    T f-U g ≤ c+e := by
  obtain ⟨h₁,h₂⟩ := split_endpoints f A g B h hk he
  linarith only [hf _ h₁,hg _ h₂,hu]

theorem rounding_cost (hb : |b-d| ≤ t) (hc : |h| ≤ c)
    (ha : x ≤ b*h+r) (hy : d*h ≤ y) : x-y ≤ t*c+r := by
  have h₀ : (b-d)*h ≤ t*c := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul hb hc (abs_nonneg _) ((abs_nonneg _).trans hb)
  linarith

theorem iterate_cost (F : ℕ → ℝ) (h₀ : F 0 ≤ c)
    (hs : ∀ i, F (i+1) ≤ F i+e) (k : ℕ) : F k ≤ c+k*e := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    push_cast
    linarith only [ih,hs k]

end RateChecks.Scale
