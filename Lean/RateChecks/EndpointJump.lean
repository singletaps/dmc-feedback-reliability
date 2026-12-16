module

public import RateChecks.Transfer

/-!
# Endpoint of a duplicated cycle channel

The integer recursion and real-valued bounds are separate. The code tree
interpretation, support game and analytic limits are in CR.
-/

@[expose] public section
namespace RateChecks.Scale

open Real

variable {u v k c d e h x y z a b p q w H t : ℝ}

/-- Maximum number of messages for the ordinary odd cycle. -/
def cycleCount (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => D*cycleCount D n/2

theorem odd_split (j s : ℕ) :
    (2*j+1)*s/2 = (2*j+1)*(s/2)+j*(s%2) := by
  have h : (2*j+1)*s =
      2*((2*j+1)*(s/2)+j*(s%2))+s%2 := by
    conv => lhs; rhs; rw [← Nat.div_add_mod s 2]
    ring
  omega

theorem cycle_rounding (D n : ℕ) :
    (D : ℝ)/2*(cycleCount D n : ℝ)-1/2 ≤ cycleCount D (n+1) := by
  have h : D*cycleCount D n ≤ 2*cycleCount D (n+1)+1 := by
    rw [cycleCount]
    omega
  have h' : (D : ℝ)*cycleCount D n ≤ 2*(cycleCount D (n+1) : ℝ)+1 := by
    exact_mod_cast h
  linarith

/-- A tail correction allows a direct induction without infinite sums. -/
theorem count_tail (D j : ℕ) (hk : k = (D : ℝ)/2) (hk' : 1 < k)
    (hb : c*k^j+1/(2*(k-1)) ≤ cycleCount D j) :
    ∀ n ≥ j, c*k^n+1/(2*(k-1)) ≤ cycleCount D n := by
  have hp : 0 < k := by linarith
  have hs : k*(1/(2*(k-1))) = 1/(2*(k-1))+1/2 := by
    have hn : k-1 ≠ 0 := by linarith
    field_simp
    ring
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hb
  | succ n _ ih =>
    have hr := cycle_rounding D n
    rw [← hk] at hr
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ih hp.le,hs,hr]

theorem five_cycle_count (n : ℕ) :
    56/75*(5/2 : ℝ)^n ≤ cycleCount 5 n := by
  by_cases hn : 2 ≤ n
  · have ht := count_tail 5 2 (k := 5/2) (c := 56/75)
      (by norm_num) (by norm_num) (by norm_num [cycleCount]) n hn
    linarith
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> norm_num [cycleCount]

theorem seven_or_larger (D n : ℕ) (hd : 7 ≤ D) (hk : k = (D : ℝ)/2) :
    (1-1/((D : ℝ)-2))*k^n ≤ cycleCount D n := by
  have hd' : (7 : ℝ) ≤ D := by exact_mod_cast hd
  have ht : 1 < k := by linarith
  have hs : 2*(k-1) = (D : ℝ)-2 := by linarith
  have hc := count_tail D 0 hk ht (c := 1-1/((D : ℝ)-2))
    (by rw [pow_zero,cycleCount,hs]; push_cast; linarith) n (Nat.zero_le _)
  have hp : 0 < k-1 := by linarith
  exact le_trans (le_add_of_nonneg_right (by positivity)) hc

theorem large_slack (hd : 7 ≤ d) :
    1/5 ≤ (d-6)/(d-2) := by
  rw [le_div_iff₀ (by linarith : 0 < d-2)]
  linarith

theorem suffix_space (hk : 0 < k) (n : ℕ)
    (hs : 13/3 ≤ k^(n+1)*(c*(1+1/k)-1)) :
    (1-c)*k^(n+1)+13/3 ≤ c*k^n := by
  rw [pow_succ] at hs ⊢
  field_simp at hs
  linarith only [hs]

theorem gap_five (n : ℕ) (hn : 5 ≤ n) :
    13/3 ≤ (5/2 : ℝ)^n*(56/75*(1+1/(5/2 : ℝ))-1) := by
  have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 5/2 by norm_num) hn
  linarith only [h]

theorem gap_seven (n : ℕ) (hn : 5 ≤ n) (hd : 7 ≤ d) :
    13/3 ≤ (d/2)^n*((1-1/(d-2))*(1+1/(d/2))-1) := by
  have h₁ : 0 < d := by linarith
  have h₂ : 0 < d-2 := by linarith
  have h₃ : (1-1/(d-2))*(1+1/(d/2))-1 = (d-6)/(d-2)/d := by
    field_simp
    ring
  rw [h₃]
  have h₄ : 0 ≤ (d-6)/(d-2)/d := by
    exact div_nonneg (by linarith only [large_slack hd]) h₁.le
  have h₅ := pow_le_pow_right₀ (show 1 ≤ d/2 by linarith) hn
  have h₆ : (7 : ℝ)^4 ≤ d^4 := by gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_right h₅ h₄)
  rw [← mul_div_assoc,le_div_iff₀ h₁]
  linarith only [mul_le_mul_of_nonneg_left (large_slack hd) (show 0 ≤ d^5 by positivity),
    mul_le_mul_of_nonneg_right h₆ h₁.le,h₁]

theorem cycle_suffix (D n : ℕ) (hd : 5 ≤ D) (ho : D%2 = 1) (hn : 4 ≤ n)
    (hk : k = (D : ℝ)/2)
    (hc : c = if D = 5 then 56/75 else 1-1/((D : ℝ)-2)) :
    (1-c)*k^(n+1)+13/3 ≤ cycleCount D n := by
  have hd' : (5 : ℝ) ≤ D := by exact_mod_cast hd
  have hp : 0 < k := by linarith
  rcases (show D = 5 ∨ 7 ≤ D by omega) with h | h
  · subst D
    rw [ite_eq_left rfl] at hc
    subst c k
    simp only [Nat.cast_ofNat]
    exact (suffix_space (by norm_num : (0 : ℝ) < 5/2) n
      (gap_five _ (by omega))).trans (five_cycle_count n)
  · rw [ite_eq_right (by omega)] at hc
    subst c
    have h' : (7 : ℝ) ≤ D := by exact_mod_cast h
    apply le_trans _ (seven_or_larger D n h hk)
    apply suffix_space hp
    rw [hk]
    exact gap_seven _ (by omega) h'

theorem spare_step (hk : 5/2 ≤ k)
    (hs : x ≤ (1-c)*(H*k)+13/3) (hn : y ≤ x/k+2) :
    y ≤ (1-c)*H+13/3 := by
  have hp : 0 < k := by linarith
  rw [← sub_le_iff_le_add, le_div_iff₀ hp] at hn
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [hs,hn,hk]

theorem stationary_value (hs : a*x = b*y) :
    (1-a*u)*x+b*u*y = x := by
  linarith only [congrArg (fun t => u*t) hs]

theorem sphere_cap (hr : 0 ≤ p) (hk : 0 < k) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 ≤ a) (hd : p*a ≤ d) :
    p*log (1+a*t/k) ≤ d/k := by
  have hl : log (1+a*t/k) ≤ a*t/k := by
    linarith only [log_le_sub_one_of_pos (show 0 < 1+a*t/k by positivity)]
  refine (mul_le_mul_of_nonneg_left hl hr).trans ?_
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) ht').trans hd) hk.le

theorem jump_strict (hd : 0 < d) (hk : 1 < k) :
    d/k < d := by
  exact div_lt_self hd hk

theorem endpoint_exponents (n m : ℕ) (he : 0 < e) (hc : 0 < c)
    (hl : c*e^n ≤ x) (hm : x ≤ y) (hu : y ≤ e^m) :
    m*(-log e) ≤ -log y ∧ -log x ≤ n*(-log e)-log c := by
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hl
  have ha := log_le_log (hp.trans_le hm) hu
  have hb := log_le_log (by positivity) hl
  rw [log_mul hc.ne' (by positivity),log_pow] at hb
  rw [log_pow] at ha
  constructor <;> linarith

end RateChecks.Scale
