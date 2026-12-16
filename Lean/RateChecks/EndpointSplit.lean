module

public import RateChecks.EndpointEnergy

/-!
# Branching, moment control and exact infeasibility witnesses
-/

@[expose] public section
namespace RateChecks.Endpoint

open Finset

variable {ι τ : Type} [Fintype ι] [Fintype τ]
variable {x z k s a h t g p q u b r v w m d c y : ℝ}

theorem forced_mean (f : ι → τ → ℝ) (p : ι → ℝ)
    (hp : ∀ i, p i = h * ∑ j, f i j) :
    k*(∑ i, p i) = k*h*∑ j, ∑ i, f i j := by
  simp_rw [hp,← mul_sum]
  rw [sum_comm (f := f),mul_assoc]

theorem split_variance (z h p : ℝ) :
    (1-p)*(z+h*p)^2 + p*(z+h*p-h)^2 = z^2+h^2*p*(1-p) := by ring

theorem split_cost :
    (1-p)*(z+h*p)^2 + p*(z+h*p-h)^2 ≤ z^2+h^2 := by
  rw [split_variance]
  have h₀ : p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (p-1/2)]
  linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg h)]

theorem split_trace (V : ℕ → ℝ) (L : ℕ → ℕ) (n : ℕ)
    (hk : 1 ≤ k) (hv : V 0 = 0)
    (hs : ∀ i < n, (L (i+1) = L i ∧ V (i+1) ≤ V i+k^(L i)*h^2) ∨
      (L (i+1) = L i+1 ∧ V (i+1) ≤ k*V i)) :
    V n ≤ k^(L n)*n*h^2 := by
  induction n with
  | zero => simp [hv]
  | succ n ih =>
    have hi := ih (fun i h => hs i (by omega))
    have hkp : 0 ≤ k := by linarith
    rcases hs n (by omega) with ⟨hn,h'⟩ | ⟨hn,h'⟩
    · rw [hn]
      push_cast
      linarith only [hi,h']
    · rw [hn,pow_succ]
      push_cast
      linarith only [h',mul_le_mul_of_nonneg_left hi hkp,
        mul_nonneg (show 0 ≤ k^(L n)*k by positivity) (sq_nonneg h)]

theorem farkas_sound (A : ι → τ → ℝ) (B y : ι → ℝ) (x : τ → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hx : ∀ j, 0 ≤ x j)
    (ha : ∀ j, 0 ≤ ∑ i, y i*A i j) (hb : ∑ i, y i*B i < 0)
    (hs : ∀ i, ∑ j, A i j*x j ≤ B i) : False := by
  have he : (∑ i, ∑ j, y i*A i j*x j) ≤ ∑ i, y i*B i := by
    apply sum_le_sum
    intro i _
    simp_rw [mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hs i) (hy i)
  have hn : 0 ≤ ∑ i, ∑ j, y i*A i j*x j := by
    rw [sum_comm]
    apply sum_nonneg
    intro j _
    rw [← sum_mul]
    exact mul_nonneg (ha j) (hx j)
  exact not_lt_of_ge (hn.trans he) hb

end RateChecks.Endpoint
