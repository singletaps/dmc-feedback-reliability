module

public import RateChecks.Horizon

/-!
# The two-sided departure from the zero-rate tangent

These deductions use normalized exponents and normalized rate. The
support elimination and the operational coding estimates are inputs.
-/

@[expose] public section
namespace RateChecks.Horizon

variable {r B E U Q M v s x y d b h a c : ℝ}

theorem price_gain (hr : 0 ≤ r) (hm : M ≤ Q-d/10)
    (he : B-500*d^2-(M-1)*r ≤ E) (hd : 0 ≤ d) (hu : d ≤ r/10000) :
    B-(Q-1)*r+d*r/20 ≤ E := by
  linarith only [he,mul_le_mul_of_nonneg_right hm hr,mul_le_mul_of_nonneg_left hu hd]

theorem departure (hr : 0 < r)
    (he : B-(Q-1)*r+min (1/10^9) (r/10000)*r/20 ≤ E) :
    B-(Q-1)*r < E := by
  have hd : 0 < min (1/10^9) (r/10000) := by positivity
  linarith only [he,mul_pos hd hr]

theorem critical_power :
    let f := fun t : ℝ => 169/200*((128/127)^2/2+(1-1/t)*(1-1/127^2))
    f (3082317817/10^9) < 1-4/10^12 ∧
    1+4/10^12 < f (3082317819/10^9) := by
  norm_num

theorem calibrated_box (hv : v ≤ 3082317819/10^9)
    (hs : s ≤ 333606/100000) (hp : 0 ≤ v+s) :
    30+(v+s)^2/(2*(1/100)) ≤ 2200 := by
  have ha : v+s ≤ 13/2 := by linarith
  rw [show (2 : ℝ)*(1/100) = 1/50 by norm_num,div_div_eq_mul_div,div_one]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 13/2+(v+s) by linarith)]

theorem crossing_budget (hr : 0 < r) (hu : r ≤ 1/10^10)
    (hq : 254133614/10^8 < Q) (hv : v < 3082317819/10^9)
    (hb : 1 ≤ B) (hh : 1-1/10^7 ≤ h → h ≤ B-(3/10)*(30*r)) :
    2541335/10^6 < Q-30*r ∧ h ≤ B-2*v*r := by
  constructor
  · linarith
  rcases le_total (1-1/10^7) h with ht | ht
  · linarith only [hh ht,mul_lt_mul_of_pos_right hv hr,hr]
  · linarith only [ht,hb,hu,mul_lt_mul_of_pos_right hv hr,hr]

theorem tangent_order (hr : 0 < r) (hs : r ≤ 1/10^10)
    (hl : B-(Q-1)*r+min (1/10^9) (r/10000)*r/20 ≤ E)
    (hu : U ≤ B-(Q-30*r-1)*r+c*r^2) (hc : 30+c ≤ 2200) (he : E ≤ U) :
    let line := B-(Q-1)*r
    1/200000 ≤ (E-line)/r^2 ∧ (E-line)/r^2 ≤ (U-line)/r^2 ∧
      (U-line)/r^2 ≤ 2200 := by
  dsimp only
  have hh : r/10000 ≤ 1/10^9 := by linarith
  have hp : 0 < r^2 := pow_pos hr _
  rw [min_eq_right hh] at hl
  refine ⟨(le_div_iff₀ hp).mpr ?_,div_le_div_of_nonneg_right (by linarith) hp.le,
    (div_le_iff₀ hp).mpr ?_⟩
  · linarith only [hl]
  · linarith only [hu,mul_le_mul_of_nonneg_right hc hp.le]

theorem open_lower (hc : 0 < c)
    (he : B-(Q-1)*r+a*(a*r/(2*c))*r-c*(a*r/(2*c))^2 ≤ E) :
    B-(Q-1)*r+a^2/(4*c)*r^2 ≤ E := by
  have hi : a*(a*r/(2*c))*r-c*(a*r/(2*c))^2 = a^2/(4*c)*r^2 := by
    field_simp
    ring
  linarith only [hi,he]

theorem open_upper (hc : 0 < c) (hh : h ≤ B-c*(2*v*r/c))
    (hu : U ≤ B-(Q-2*v*r/c-1)*r+b*r^2) :
    h ≤ B-2*v*r ∧ U ≤ B-(Q-1)*r+(b+2*v/c)*r^2 := by
  constructor
  · rw [mul_div_cancel₀ _ hc.ne'] at hh
    exact hh
  · have hi : B-(Q-2*v*r/c-1)*r+b*r^2 = B-(Q-1)*r+(b+2*v/c)*r^2 := by
      ring
    rw [hi] at hu
    exact hu

end RateChecks.Horizon
