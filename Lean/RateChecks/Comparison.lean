module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Common affine increments imply a finite-horizon comparison

The operators can use different subdivisions of a block. Their hypotheses
are local monotonicity and agreement on affine functions. No exchange of
the orders of play is assumed. The smooth penalty estimate is an input.
-/

@[expose] public section
namespace RateChecks

variable {X : Type} [AddCommGroup X]

/-- A block can access its input only on a translate of the displacement set. -/
def BlockLocal (F : (X → ℝ) → X → ℝ) (S : Set X) : Prop :=
  ∀ (f g : X → ℝ) (x : X), (∀ u ∈ S, f (x+u) ≤ g (x+u)) → F f x ≤ F g x

/-- Evaluation of a translated plane. -/
def PlaneStep (F : (X → ℝ) → X → ℝ) (w : X → ℝ) (b : ℝ) : Prop :=
  ∀ (x : X) (a : ℝ), F (fun z => w (z-x)+a) x = b+a

variable {F G : (X → ℝ) → X → ℝ} {S : Set X} {φ : X → ℝ} {e : ℝ}

/-- At each difference there is one common plane with bounded local remainder. -/
def ComparisonTest (F G : (X → ℝ) → X → ℝ) (S : Set X) (φ : X → ℝ) (e : ℝ) : Prop :=
  ∀ d : X, ∃ (w : X → ℝ) (b : ℝ), PlaneStep F w b ∧ PlaneStep G w b ∧
    ∀ u ∈ S, ∀ v ∈ S, φ (d + u - v) ≤ φ d + w u - w v + e

theorem compare_step (hF : BlockLocal F S) (hG : BlockLocal G S)
    (ht : ComparisonTest F G S φ e) {f g : X → ℝ} {c : ℝ}
    (h : ∀ x y, f x - g y ≤ φ (x-y) + c) (x y : X) :
    F f x - G g y ≤ φ (x-y) + (c+e) := by
  obtain ⟨w,b,h₁,h₂,hb⟩ := ht (x-y)
  have aux (v) (hv : v ∈ S) :
      F f x ≤ b + (g (y+v) - w v + φ (x-y) + (c+e)) := by
    rw [← h₁ x]
    apply hF
    intro u hu
    rw [add_sub_cancel_left]
    have hxy := h (x+u) (y+v)
    rw [show x+u-(y+v) = x-y+u-v by abel] at hxy
    linarith only [hxy, hb u hu v hv]
  have final : b + (F f x - b - (φ (x-y) + (c+e))) ≤ G g y := by
    rw [← h₂ y]
    apply hG
    intro v hv
    rw [add_sub_cancel_left]
    linarith only [aux v hv]
  linarith only [final]

theorem compare_blocks (hF : BlockLocal F S) (hG : BlockLocal G S)
    (ht : ComparisonTest F G S φ e) {f g : X → ℝ} {c : ℝ}
    (h : ∀ x y, f x - g y ≤ φ (x-y) + c) (n : ℕ) (x y : X) :
    F^[n] f x - G^[n] g y ≤ φ (x-y) + (c+n*e) := by
  induction n generalizing x y with
  | zero => simpa using h x y
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ]
    linarith only [compare_step hF hG ht ih x y]

theorem compare_equal_start (hF : BlockLocal F S) (hG : BlockLocal G S)
    (ht : ComparisonTest F G S φ e) (hr : ComparisonTest G F S φ e)
    (hz : φ 0 = 0) {g : X → ℝ} {c : ℝ} (h : ∀ x y, g x - g y ≤ φ (x-y) + c)
    (n : ℕ) (x : X) :
    |F^[n] g x - G^[n] g x| ≤ c+n*e := by
  apply abs_sub_le_iff.mpr
  constructor
  · simpa [hz] using compare_blocks hF hG ht h n x x
  · simpa [hz] using compare_blocks hG hF hr h n x x

end RateChecks
