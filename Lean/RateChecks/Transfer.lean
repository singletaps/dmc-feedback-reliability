module

public import RateChecks.ScaleBudget

/-!
# Auxiliary comparisons for CO, CP and CQ

Only the indicated scalar and finite-sum steps are formalized here.
The coding strategies and the changes of probability measure are inputs.
-/

@[expose] public section
namespace RateChecks.Scale

open Finset Filter Topology Real

variable {x y p q d k w a b c s t u v e m h r L n T B R : ℝ}

theorem remove_peak (hp : 1 ≤ p*x) (hv : p*v ≤ 1/2) :
    1/2 ≤ p*(x-v) := by
  linarith

theorem atom_transfer (hb : 2*b ≤ t) (hd : d ≤ -t)
    (hu : a ≤ 2*b+d-t) (ht : 0 < t) :
    a < 0 := by
  linarith

theorem moment_charge (hd : 0 < d) (s x : ℝ) :
    s*x-d*x^2 ≤ s^2/(4*d) :=
  by simpa only [sq_abs,mul_comm x s] using mass_payment hd (le_refl |s|) x

theorem small_merge {ι : Type} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (he : ∀ i, p i ≤ e) (hn : ∑ i, p i ≤ 1) (he' : 0 ≤ e) :
    ∑ i, (p i)^2 ≤ e := by
  calc
    _ ≤ ∑ i, e*p i := sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (he i) (hp i)
    _ = e*∑ i, p i := (mul_sum _ _ _).symm
    _ ≤ e := by simpa using mul_le_mul_of_nonneg_left hn he'

theorem transfer_price (hx : x ≤ y+d) (hy : a ≤ x) (hb : y ≤ b+e) :
    a-b ≤ d+e := by
  linarith

theorem transfer_exponent (hx : a ≤ b+d) :
    R-b-(R-a) ≤ d := by
  linarith

theorem transfer_limit {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y))
    (hs : ∀ᶠ j in atTop, g j-f j ≤ d) :
    y-x ≤ d :=
  le_of_tendsto (hg.sub hf) hs

theorem prefix_scale (hy : 0 ≤ y) (hh : x ≤ a*y+(1-a)*L) (ha : a ≤ 1) :
    x-y ≤ (1-a)*L := by
  linarith only [hh,mul_nonneg (sub_nonneg.mpr ha) hy]

theorem stop_prior (ht : t ≤ a+s) (hr : k ≤ m) (hk : 0 < k) :
    exp (x-a-s)/m ≤ exp (x-t)/k := by
  have hm : 0 < m := hk.trans_le hr
  rw [div_le_div_iff₀ hm hk]
  exact mul_le_mul (exp_le_exp.mpr (by linarith)) hr hk.le (exp_pos _).le

theorem stop_mass (hk : r/k < 1) (h : c = (1-r/k)/4)
    (hu : 1-c ≤ u) (hb : b ≤ r/k) :
    0 < c ∧ 3*c ≤ u-b := by
  constructor <;> linarith

theorem stop_cost (he : 0 ≤ e) (hj : h ≤ n) :
    exp (-n*(B+4*e)) ≤ exp (-(n-h)*B-3*e*n)*exp (-h*(B+e)) := by
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hj he]

end RateChecks.Scale
