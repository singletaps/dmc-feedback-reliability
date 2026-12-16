module

public import RateChecks.LocalHorizon

/-!
# Comparisons between two message spaces

These scalar checks cover the two slope regimes in CK, the loss of
exceptional ranks, and the position of the fallback temperature.
-/

@[expose] public section
namespace RateChecks.Scale
noncomputable section

open Real Finset

variable {p q x y s t z r d w u v a b c T S H P J M K E L : ℝ}

def ramp (P d x : ℝ) : ℝ :=
  if x ≤ 0 then x
  else if x ≤ d then x+(P-1)*x^2/(2*d)
  else P*x-(P-1)*d/2

theorem ramp_floor (hp : 1 ≤ P) (hd : 0 < d) (x : ℝ) :
    x ≤ ramp P d x ∧ P*x-(P-1)*d/2 ≤ ramp P d x := by
  have hu := sub_nonneg.mpr hp
  unfold ramp
  split
  next hx =>
    refine ⟨le_rfl,?_⟩
    linarith only [mul_nonpos_of_nonneg_of_nonpos hu hx,mul_nonneg hu hd.le]
  next hx =>
    split
    next h =>
      constructor
      · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hu (sq_nonneg x))
          (by positivity))
      · field_simp
        linarith only [mul_nonneg hu (sq_nonneg (d-x))]
    next h =>
      refine ⟨?_,le_rfl⟩
      linarith only [mul_nonneg hu (sub_nonneg.mpr (le_of_not_ge h)),mul_nonneg hu hd.le]

theorem fallback (hp : 1 ≤ P) (hd : 0 < d) (hr : r ≤ d)
    (hy : y+a ≤ t) :
    P*x-t-3*P*d ≤ ramp P d (x-r)-y-a := by
  have h := (ramp_floor hp hd (x-r)).2
  linarith only [h,hy,hd,mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ P),
    mul_nonneg (by linarith : 0 ≤ P) hd.le]

theorem terminal_pair (hs : 0 ≤ x) (hp : 1 ≤ P) (hy : y ≤ z) :
    x-z-d ≤ P*x-y-d := by
  linarith only [hy,mul_le_mul_of_nonneg_right hp hs]

theorem terminal_pool (hp : 1 ≤ P) (hd : 0 < d) (ht : y+r ≤ z+b) :
    x-z-b ≤ ramp P d (x-r)-y := by
  linarith only [ht,(ramp_floor hp hd (x-r)).1]

theorem rank_loss (hr : r ≤ t) (ha : a ≤ 0) (hb : -L ≤ b)
    (hs : b-E ≤ a+q*(r-t)) :
    0 ≤ t-r ∧ q*(t-r) ≤ L+E := by
  constructor <;> linarith

theorem regroup_span (hr : 0 < r) (hs : c ≤ r*w/2)
    (hx : r*(x-w/4) ≤ c) (hw : 0 ≤ w) :
    x ≤ w := by
  apply le_of_mul_le_mul_left _ hr
  linarith only [hx,hs,mul_nonneg hr.le hw]

theorem price_span (hp : 0 ≤ P) (hs : x ≤ 2*w) (hf : q ≤ t+P*x) :
    q ≤ t+2*P*w := by
  linarith only [hf,mul_le_mul_of_nonneg_left hs hp]

theorem coordinate_span (ha : x+u = y+v) (hu : (t-s)/2 ≤ u-v)
    (hy : y-x ≤ w) : t-s ≤ 2*w := by
  linarith

theorem entropy_dilution (hu : d ≤ x) (ha : a ≤ 2*w) (hs : x-a ≤ y)
    (hw : 4*w ≤ d) : d/2 ≤ y := by
  linarith

theorem splitting_charge (h : S*H ≤ p/P) (hm : M ≤ 1/P)
    (hp : 0 ≤ p) (hv : 0 ≤ v) :
    S*H-p*4/P+M*p-v ≤ -2*p/P := by
  simp only [div_eq_mul_inv] at *
  linarith only [h,hv,mul_le_mul_of_nonneg_right hm hp]

theorem mass_payment (hm : 0 < M) (ha : |a| ≤ b) (w : ℝ) :
    w*a-M*w^2 ≤ b^2/(4*M) := by
  have hs : a^2 ≤ b^2 := sq_le_sq.mpr (ha.trans (le_abs_self b))
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*M*w-a),hs]

theorem group_mass {ι : Type} [Fintype ι] (w a : ι → ℝ) (hm : 0 < M)
    (ha : ∀ i, |a i| ≤ b) :
    ∑ i, (w i*a i-M*(w i)^2) ≤ Fintype.card ι*(b^2/(4*M)) := by
  simpa using (sum_le_sum (s := univ) fun i _ => mass_payment hm (ha i) (w i))

end
end RateChecks.Scale
