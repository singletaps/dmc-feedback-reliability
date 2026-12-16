module

public import RateChecks.RecordLayers

/-!
# Short-interval charging for intersecting row supports

Each contribution depends on the spectrum of one ancestor, not on the
number of descendants. Counts of repeated intervals are kept explicit.
-/

@[expose] public section
namespace RateChecks.Boundary

open Real Finset

variable {a b V S h x y z q u v r s t C T M P X Y J L d m w f g : ℝ}

theorem common_column {ι ο : Type} [Fintype ι] [Fintype ο] [Nonempty ο]
    [DecidableEq ο] (p : ι → ℝ) (B : ο → ℝ) (col : ι → ο)
    (hp : 0 ≤ w) (ht : T ≤ 2*∑ i, p i)
    (hb : ∀ o, ∑ i, (if col i = o then w*p i else 0) ≤ B o)
    :
    ∃ o, w*T/(2*Fintype.card ο) ≤ B o := by
  classical
  have hs := sum_le_sum (s := univ) fun o _ => hb o
  rw [sum_comm] at hs
  simp only [sum_ite_eq,mem_univ,ite_true] at hs
  rw [← mul_sum] at hs
  obtain ⟨o,_,hbest⟩ := exists_max_image univ B univ_nonempty
  have hv := sum_le_sum (s := univ) (fun y hy => hbest y hy)
  rw [sum_const,card_univ,nsmul_eq_mul] at hv
  refine ⟨o,?_⟩
  have hn : 0 < Fintype.card ο := Fintype.card_pos
  rw [div_le_iff₀ (by positivity)]
  linarith only [hs,hv,mul_le_mul_of_nonneg_left ht hp]

theorem rank_reassignment (hx : x ≤ X+t) (hf : f ≤ g) (ht : 0 ≤ t) :
    x+f-y ≤ X+2*t+g-y := by
  linarith

theorem small_quantity (hp : 0 < P) (hc : x ≥ -5*C) (hy : y ≤ 0)
    (hs : x+a+P*s-3*P*t-y ≤ 10*C) (ha : 0 ≤ a)
    (ht : 3*P*t ≤ C) : s ≤ 16*C/P := by
  rw [le_div_iff₀ hp]
  linarith

theorem target_in_band (hm : M-t/4 ≤ u)
    (ha : u ≤ x+min y (t/4)) :
    M-t/2 ≤ x := by
  linarith only [hm,ha,min_le_right y (t/4)]

theorem capped_drop (hx : X+P*S ≤ x+P*s-a)
    (hs : P*s ≤ t/4) (hb : x+min (P*s) (t/4) ≤ V)
    (hu : u ≤ X+min (P*S) (t/4)) : u ≤ V-a := by
  rw [min_eq_left hs] at hb
  linarith only [hx,hb,hu,min_le_left (P*S) (t/4)]

theorem charge_intervals (f d : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, f (i+1)+d i ≤ f i) :
    f n+∑ i ∈ range n, d i ≤ f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [h n (by omega),ih (fun i hi => h i (by omega))]

theorem charge_by_departure {ι β : Type} [Fintype ι] [Fintype β]
    (cost : ι → β → ℝ) (pop denominator : β → ℝ) (rank : ι → ℝ)
    (hc : ∀ i j, 0 ≤ cost i j) (hr : ∀ i, 0 < rank i)
    (hu : ∀ i, ∑ j, cost i j ≤ T)
    (hv : ∀ i j, 0 < cost i j → rank i ≤ denominator j)
    (hx : ∀ j, pop j ≤ (∑ i, cost i j)/denominator j) :
    ∑ j, pop j ≤ ∑ i, T/rank i := by
  apply le_trans (sum_le_sum (s := univ) (fun j _ => hx j))
  have hdiv (j) : (∑ i, cost i j)/denominator j = ∑ i, cost i j/denominator j := by
    simp only [div_eq_mul_inv,sum_mul]
  simp_rw [hdiv]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  apply le_trans _ (div_le_div_of_nonneg_right (hu i) (hr i).le)
  rw [show (∑ j, cost i j)/rank i = ∑ j, cost i j/rank i by
    simp only [div_eq_mul_inv,sum_mul]]
  apply sum_le_sum
  intro j _
  rcases eq_or_lt_of_le (hc i j) with hz | hz
  · simp only [← hz,zero_div,le_refl]
  exact div_le_div_of_nonneg_left hz.le (hr i) (hv i j hz)

theorem escaped_bill (h₁ : t ≤ u+v) (h₂ : z ≤ x+M) (h₃ : y ≤ z+t) :
    y ≤ x+M+u+v := by
  linarith

theorem large_spend (hb : d+(L+m)*u ≤ b) (hx : x ≤ 0)
    (hf : f ≤ d-b) (hc : -L*u ≤ q) (hz : z ≤ m*u) :
    x+f-q+z ≤ 0 := by
  linarith

theorem small_spend (h₁ : x-q*b+z ≤ y+a) (h₂ : y-w ≤ s-q*d)
    (h₃ : f ≤ q*(d-b)+v) :
    x+f-s+z ≤ a+w+v := by
  linarith

theorem newborn_cost (ht : 0 ≤ t) (hh : r ≤ 3*t) (hm : z ≤ t) (hs : -d ≤ f)
    (hx : X ≤ x) :
    X-6*t-(d-r)-Y+z ≤ x+f-Y := by
  linarith

end RateChecks.Boundary
