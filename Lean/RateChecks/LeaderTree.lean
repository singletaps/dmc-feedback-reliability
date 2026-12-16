module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The stopped tree comparison for the two-pool upper bound

The input is one inequality for the sum over a branching node and one
for each type of terminal. The two terminal costs remain alternatives.
-/

@[expose] public section
namespace RateChecks.Leader

open Finset Real

variable {Y : Type} [Fintype Y]
variable {B D L T f e w z x y a b c d l k : ℝ}

noncomputable def budget (B D T : ℝ) (n : ℕ) := max (n*B) (n*D+T)

theorem carry_budget (n : ℕ) (ht : 0 ≤ T) :
    D+budget B D T n ≤ budget B D T (n+1) := by
  unfold budget
  push_cast
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [add_max]
  apply max_le
  · rcases le_total D B with hd | hd
    · exact le_trans (by linarith only [hd]) (le_max_left _ _)
    · exact le_trans (by linarith only [ht,mul_le_mul_of_nonneg_left hd hn])
        (le_max_right _ _)
  · exact le_trans (by linarith only) (le_max_right _ _)

/-- The log score supplied to a node has already reserved any unspent
one-time entry cost. L is common, T is the extra charge only for full depth. -/
inductive Tree (Y : Type) [Fintype Y] (B D L T : ℝ) : ℕ → ℝ → ℝ → Prop
  | stop (n : ℕ) (f e : ℝ) (h : exp (f-n*B-L) ≤ e) : Tree Y B D L T n f e
  | full (f e : ℝ) (h : exp (f-T-L) ≤ e) : Tree Y B D L T 0 f e
  | branch (n : ℕ) (f e : ℝ) (g r : Y → ℝ)
      (h₁ : exp (f-D) ≤ ∑ i, exp (g i))
      (h₂ : ∑ i, r i ≤ e)
      (children : ∀ i, Tree Y B D L T n (g i) (r i)) :
      Tree Y B D L T (n+1) f e

theorem tree_bound {n : ℕ} (ht : 0 ≤ T) (tr : Tree Y B D L T n f e) :
    exp (f-budget B D T n-L) ≤ e := by
  induction tr with
  | stop n f e h =>
    have hb : n*B ≤ budget B D T n := le_max_left _ _
    exact le_trans (exp_le_exp.mpr (by linarith only [hb])) h
  | full f e h =>
    have hb : T ≤ budget B D T 0 := by simp [budget]
    exact le_trans (exp_le_exp.mpr (by linarith only [hb])) h
  | branch n f e g r h₁ h₂ children ih =>
    calc
      _ ≤ exp ((f-D)+(-budget B D T n-L)) :=
        exp_le_exp.mpr (by linarith only [carry_budget (B := B) (D := D) n ht])
      _ = exp (f-D)*exp (-budget B D T n-L) := exp_add _ _
      _ ≤ (∑ i, exp (g i))*exp (-budget B D T n-L) :=
        mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
      _ ≤ ∑ i, r i := by
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        rw [← exp_add]
        exact le_trans (exp_le_exp.mpr (by linarith only)) (ih i)
      _ ≤ e := h₂

theorem switch_no_loss (hg : x-L-k*l ≤ a)
    (ho : b ≤ x-w*(x-y)+k*l) (hd : L+2*k*l ≤ w*(x-y)) : b ≤ a := by
  linarith

theorem switch_stop (hw : 0 ≤ w) (hxy : y ≤ x) (hd : x-y ≤ d)
    (ho : b ≤ x-w*(x-y)+k*l) : b-d-k*l ≤ min x y := by
  rw [min_eq_right hxy]
  linarith only [hd,ho,mul_nonneg hw (sub_nonneg.mpr hxy)]

theorem entry_cost (ha : a ≤ x+z*l) (hb : x-L-k*l ≤ b) :
    a-(L+(z+k)*l) ≤ b := by
  linarith

theorem endpoint_charge (hk : k = (1-w)*z) :
    (k-1)*a+w*(L+z*(l+a)) = (z-1)*a+w*(L+z*l) := by
  rw [hk]
  ring

/-- The first order minimum condition plus the exact quadratic remainder
control a downward increment, even at a clipped endpoint. -/
theorem clipped_increment {p r δ : ℝ} (ht : 0 < T)
    (h : 0 ≤ (x-d+T*(p-w))*(r-p)) :
    p*x+(w-p)*d+T/2*(p-w)^2+p*δ-δ^2/(2*T) ≤
      r*(x+δ)+(w-r)*d+T/2*(r-w)^2 := by
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 2*T)]
  linarith only [mul_nonneg ht.le h,sq_nonneg (T*(r-p)+δ)]

end RateChecks.Leader
