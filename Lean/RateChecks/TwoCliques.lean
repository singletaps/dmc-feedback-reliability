module

public import RateChecks.CriticalMix

/-!
# Two disjoint complete graphs with one extra output

This file covers the recurrence, the proposed bounds for all k >= 4 and
the arithmetic of the growth alternative.
-/

@[expose] public section
namespace RateChecks.Boundary

open Real

def cliqueStep (k b : ℕ) : ℕ := 2*(k*(b/2)+b%2)

def cliqueCount (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => cliqueStep k (cliqueCount k n)

theorem even_step (k b : ℕ) :
    cliqueStep k (2*b) = 2*(k*b) := by
  simp [cliqueStep]

theorem clique_count (k n : ℕ) :
    cliqueCount k (n+1) = 2*k^n := by
  induction n with
  | zero => simp [cliqueCount,cliqueStep]
  | succ n ih =>
    rw [cliqueCount,ih,even_step,pow_succ]
    ring

theorem normalized_count (k n : ℕ) (hk : 4 ≤ k) :
    (cliqueCount k (n+1) : ℝ)/(k : ℝ)^(n+1) = 2/k := by
  have h : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [clique_count]
  push_cast
  field_simp
  rw [pow_succ]

variable {k b D s γ x y R c j t C a r z p q B e n : ℝ}

theorem mixture (hk : 4 ≤ k) :
    k*(1-2/k) = k-2 := by
  have hp : 0 < k := by linarith
  field_simp

theorem strict_interior (hk : 4 ≤ k) (hd : 0 < D) :
    D/k < D/(k-2) ∧ D/(k-2) < D := by
  have hp : 0 < k-2 := by linarith
  constructor
  · rw [div_lt_div_iff₀ (by linarith : 0 < k) hp]
    linarith
  · exact div_lt_self hd (by linarith)

theorem low_fraction (hk : 4 ≤ k) :
    2/k < 1-(1+1/8)/(k*(1-1/8)) := by
  have hp : 0 < k := by linarith
  field_simp
  linarith

theorem low_group (hs : 1 ≤ s) (hc : 0 ≤ c)
    (hm : x+y = s) (hu : y ≤ (1-c)*s) : c ≤ x := by
  linarith only [hm,hu,mul_le_mul_of_nonneg_left hs hc]

theorem early_growth (hb : 0 ≤ B) (hj : 0 ≤ j)
    (hc : C*j ≤ n*(D-B)/4) (hn : 0 ≤ n) (hd : B ≤ D) :
    C*j+(n-j)*B ≤ n*(D-(D-B)/2) := by
  linarith only [hc,mul_nonneg hj hb,mul_le_mul_of_nonneg_left hd hn]

theorem interval_gain (h₁ : C*j ≤ D*x*b/2) (h₂ : r*n/2 ≤ b)
    (hd : 0 ≤ D) (hx : 0 ≤ x) :
    -n*(D-D*x*r/4) ≤ -D*n+D*x*b-C*j := by
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hd hx)]

theorem strict_gain (hb : B < D) (hd : 0 < D) (hx : 0 < x) (hr : 0 < r) :
    0 < min ((D-B)/2) (D*x*r/4) := by
  exact lt_min (by linarith) (by positivity)

theorem rates_between (he : 0 < e) (hd : 0 < D) (hk : 4 ≤ k)
    (hl : D/(k-2) ≤ p) (hu : q ≤ D-e) : D/k < p ∧ q < D :=
  ⟨lt_of_lt_of_le (strict_interior hk hd).1 hl,by linarith⟩

end RateChecks.Boundary
