module

public import RateChecks.Cubic

/-!
# The two conjugate values in CD and CH

The active minimizers and their derivatives are hypotheses. These identities
verify the two envelope contacts and their cancellation in the comparison.
-/

@[expose] public section
namespace RateChecks.LocalCurve

open Finset Real

variable {q Q R T V r t d x b y w u g f h z E L S A B K m a : ℝ}

theorem value_contact (hy : 0 < y) (h : L = Q*r+E) :
    V*d+(q*r+y*f-L)/y = V*d+(q-Q)/y*r+(f-E/y) := by
  rw [h]
  field_simp
  ring

theorem time_contact (hy : 0 < y) (h : L = Q*r+E)
    (hu : u = V*d+(q*r+y*f-L)/y) :
    u-r*((q-Q)/y)-d*V = f-E/y := by
  linarith only [hu,value_contact (q := q) (V := V) (d := d) (f := f) hy h]

theorem slope_contact (hy : 0 < y) :
    Q+y*((q-Q)/y) = q := by
  field_simp
  ring

theorem charge_contact (hy : 0 < y) :
    E+y*(f-E/y) = y*f := by
  field_simp
  ring

theorem shift_mean (hy : 0 < y) :
    Q+w*((q-Q)/y)-q = (w-y)*((q-Q)/y) := by
  linarith only [slope_contact (q := q) (Q := Q) hy]

theorem shift_charge (hy : 0 < y) :
    E+w*(f-E/y)-y*f = (w-y)*(f-E/y) := by
  linarith only [charge_contact (E := E) (f := f) hy]

theorem stable_crossing (ha : 0 ≤ a) (hk : K*T ≤ m)
    (hp : B+m*a ≤ x+E) (hu : x+E-K*T*a ≤ S) :
    B ≤ S := by
  linarith only [hp,hu,mul_le_mul_of_nonneg_right hk ha]

theorem extra_slot (ht : 0 ≤ t) (hu : K ≤ m)
    (hp : B-K*t ≤ x+E) (hf : x+m*t ≤ S) :
    B ≤ S+E := by
  linarith only [hp,hf,mul_le_mul_of_nonneg_right hu ht]

theorem pair_variance (hm : 0 ≤ m) (hz : 0 ≤ z)
    (hd : 0 ≤ d) (he : E+m*d ≤ g) (hy : z ≤ y)
    (hf : 0 ≤ E) (hk : K ≤ z*m) (hp : B-z*E-K*d ≤ x) :
    B ≤ x+y*g := by
  have h₁ := mul_le_mul_of_nonneg_right hk hd
  have h₂ := mul_le_mul_of_nonneg_right hy hf
  have h₃ := mul_le_mul_of_nonneg_right hy (mul_nonneg hm hd)
  linarith only [h₁,h₂,h₃,hp,mul_le_mul_of_nonneg_left he (hz.trans hy)]

theorem stationary_average {ι : Type} [Fintype ι] (p v F : ι → ℝ)
    (hs : Q+∑ i, p i*(-v i+F i) = 0) :
    ∑ i, p i*v i = Q+∑ i, p i*F i := by
  simp_rw [mul_add,mul_neg] at hs
  rw [sum_add_distrib,sum_neg_distrib] at hs
  linarith

theorem positive_bending (hm : 0 < m) (hq : q < 0) : 0 < q^2/m :=
  div_pos (sq_pos_of_ne_zero hq.ne) hm

theorem optimal_curvature (hm : 0 < m) (h : m*t+q = 0) :
    -q*t = q^2/m := by
  rw [eq_div_iff hm.ne']
  linarith only [congrArg (fun a => q*a) h]

end RateChecks.LocalCurve
