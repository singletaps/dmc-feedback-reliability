module

public import RateChecks.PriceBlocks
public import RateChecks.TwoCliques

/-!
# Energy accounting for a finite allocation tree

The linear drift is a hypothesis. The bound carries old withdrawals
through all later steps along each realized history.
-/

@[expose] public section
namespace RateChecks.Endpoint

open Finset

variable {ι : Type} [Fintype ι]
variable {x y h b s d t e a k C u v r z g w l p q m : ℝ}

theorem trunc_square (x y : ℝ) :
    (max (x+y) 0)^2 ≤ (max x 0)^2 + 2*max x 0*y + y^2 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    rcases le_total 0 (x+y) with hq | hq
    · rw [max_eq_left hq]
      exact le_of_eq (by ring)
    · rw [max_eq_right hq]
      nlinarith [sq_nonneg (x+y)]
  · rw [max_eq_right hx]
    rcases le_total 0 (x+y) with hq | hq
    · rw [max_eq_left hq]
      nlinarith [mul_nonneg (neg_nonneg.mpr hx) hq]
    · rw [max_eq_right hq]
      nlinarith [sq_nonneg y]

theorem ordinary_energy (f X Y : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hy : ∀ i, |Y i| ≤ C) (hh : 0 ≤ h) (hs : ∑ i, f i ≤ s)
    (hd : ∑ i, f i*max (X i) 0*Y i ≤ 4*C*s*v) :
    (∑ i, f i*(max (X i+h*Y i) 0)^2) ≤
      (∑ i, f i*(max (X i) 0)^2) + 8*C*s*h*v + C^2*s*h^2 := by
  have he (i) : f i*(max (X i+h*Y i) 0)^2 ≤
      f i*(max (X i) 0)^2 + 2*h*(f i*max (X i) 0*Y i) + h^2*C^2*f i := by
    have ht : (Y i)^2 ≤ C^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg (Y i)) (hy i) 2
    linarith only [mul_le_mul_of_nonneg_left (trunc_square (X i) (h*Y i)) (hf i),
      mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg h) (hf i))]
  have hsum := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  linarith only [hsum,mul_le_mul_of_nonneg_left hd hh,
    mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg h) (sq_nonneg C))]

theorem combine_jump (hu : 0 ≤ u) (hq : q ≤ 1-r)
    (hl : l = 1-u*r) (hs : 0 ≤ s)
    (he : l*t = s*((1-u)*p+u*(1-r))) :
    s*((1-u)*p+u*q) ≤ l*t ∧ (1-u)+u*(1-r) = l := by
  refine ⟨?_,by rw [hl]; ring⟩
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq hu)) hs

theorem jump_factor (hl : 0 < l) (hu : 0 ≤ u) (he : u ≤ 1)
    (hr' : r ≤ 1) (hk : 1 ≤ k)
    (h₁ : p ≤ k) (h₂ : l = 1-u*r) :
    ((1-u)/l)*p + u*(1-r)/l ≤ k := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_left hk (mul_nonneg hu (sub_nonneg.mpr hr')),
    congrArg (fun z => k*z) h₂]

theorem withdrawal_step (hv : 0 ≤ v) (hk : 1 ≤ k)
    (he : g+w ≤ k*x) : g+(v+w) ≤ k*(x+v) := by
  linarith only [he,mul_le_mul_of_nonneg_right hk hv]

theorem energy_trace (F : ℕ → ℝ) (L : ℕ → ℕ) (n : ℕ)
    (hk : 1 ≤ k) (hd : 0 ≤ d) (hf : F 0 = 0)
    (hs : ∀ i < n, (L (i+1) = L i ∧ F (i+1) ≤ F i+d) ∨
      (L (i+1) = L i+1 ∧ F (i+1) ≤ k*F i)) :
    F n ≤ k^(L n)*n*d := by
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    have hi := ih (fun i h => hs i (by omega))
    rcases hs n (by omega) with ⟨hn,h⟩ | ⟨hn,h⟩
    · rw [hn]
      push_cast
      linarith only [hi,h,mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n := L n)) hd]
    · rw [hn,pow_succ]
      have hkp : 0 ≤ k := by linarith
      push_cast
      linarith only [h,mul_le_mul_of_nonneg_left hi (show 0 ≤ k by linarith),
        mul_nonneg (show 0 ≤ k^(L n)*k by positivity) hd]

theorem exit_mass (f X : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (he : 0 < e)
    (hx : ∀ i, e ≤ X i) (hs : ∑ i, f i*(X i)^2 ≤ u*e^2) :
    ∑ i, f i ≤ u := by
  apply le_of_mul_le_mul_right _ (show 0 < e^2 by positivity)
  rw [sum_mul]
  exact le_trans (sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le (hx i) 2) (hf i))) hs

end RateChecks.Endpoint
