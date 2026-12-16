module

public import RateChecks.RecordScalar
public import RateChecks.RecordDepth

/-!
# Comparison estimates for CV and CW

These lemmas state the quantitative hypotheses used by the assignment and
time block arguments. They do not postulate an operational coding theorem.
-/

@[expose] public section
namespace RateChecks.Records

open Finset Real

variable {a b c t q p z u v d k w M P T L R s r h x y X Y B F C e : ℝ}

theorem regroup (he : 0 < e) (he' : e ≤ 1/16)
    (hm : M = e^4/64) (h : e*(w-M) ≤ 4*M) :
    w ≤ e^3/4 := by
  apply (mul_le_mul_iff_right₀ he).mp
  rw [hm] at h
  linarith only [h,mul_le_mul_of_nonneg_right he' (show 0 ≤ e^4 by positivity),
    show 0 ≤ e^4 by positivity]

theorem slope_spread (he : 0 < e) (he' : e ≤ 1/16)
    (hw : w ≤ e^3/4) (hm : M = e^4/64) (ht : t ≤ e^3/4)
    (hd : d ≤ w+t+2*M) : d ≤ e*e^2 := by
  rw [hm] at hd
  linarith only [hd,hw,ht,mul_le_mul_of_nonneg_right he'
    (show 0 ≤ e^3 by positivity),show 0 ≤ e^3 by positivity]

theorem heavy_charge (hm : 0 < M) (he : 0 < e) (hu : e ≤ u)
    (hv : 0 ≤ v) (hb : b ≤ M*e^2/16) (hc : M ≤ 1) :
    b-e*v-M*(v-u)^2 < 0 := by
  rcases le_total (e/2) v with h | h
  · linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg e),hb,
      mul_le_mul_of_nonneg_left h he.le,mul_nonneg hm.le (sq_nonneg (v-u)),
      show 0 < e^2 by positivity]
  · have ha : e^2/4 ≤ (v-u)^2 := by nlinarith
    linarith only [hb,mul_le_mul_of_nonneg_left ha hm.le,mul_nonneg he.le hv,
      show 0 < M*e^2 by positivity]

theorem group_payment (hm : 0 < M) (h₁ : |x| ≤ L) (hh : 0 ≤ h) :
    h*x*v-M*v^2 ≤ (h*L)^2/(4*M) := by
  rw [mul_comm (h*x) v]
  apply Scale.mass_payment hm
  rw [abs_mul,abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left h₁ hh

theorem averaged_transfer (hp : 0 ≤ P) (hs : 0 ≤ s)
    (hr : r ≤ e) (h₁ : x ≤ y+r) :
    x-6*e ≤ P*s-3*e+y-2*e := by
  linarith only [h₁,hr,mul_nonneg hp hs]

theorem cut_to_average (hp : 0 ≤ P) (hr : r ≤ s) (hs : 0 ≤ s)
    (hf : P*(x-r)-P*s ≤ F) : P*x-3*P*s ≤ F := by
  linarith only [hf,mul_le_mul_of_nonneg_left hr hp,mul_nonneg hp hs]

theorem charge_per_record (h₀ : -(2*C) ≤ a) (hd : b+a ≤ 2*C) : b ≤ 4*C := by
  linarith

theorem log_smooth_step (hp : 0 < T) (hh : 0 < h)
    (hd : h ≤ e*T) :
    (L*h)^2/(2*T) ≤ L^2*e*h := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ L^2*h by positivity),
    show 0 ≤ L^2*h^2 by positivity]

theorem rate_change (hb : 0 ≤ b)
    (hs : q*b ≤ L) (hr : z ≤ (1+e)*q) (he : 0 ≤ e) :
    (z-q)*b ≤ e*L := by
  linarith only [mul_le_mul_of_nonneg_right hr hb,mul_le_mul_of_nonneg_left hs he]

theorem charge_identity (hq : F-q*b = a) :
    h*F+q*(d-h*b)-z = h*a-(z-q*d) := by
  rw [← hq]
  ring

theorem entropy_join (h₁ : x-y ≤ c+h*a-b)
    (h₃ : y ≤ z+b-d*L)
    (h₄ : t+a ≤ L) (hp : 0 ≤ h) :
    x+h*t-z ≤ c+(h-d)*L := by
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₄ hp]

theorem extraction_once (h₁ : x ≤ y)
    (h₃ : p ≤ t) (h₄ : u ≤ 0) (h₅ : -L*p ≤ v) (hl : 0 ≤ L) :
    x+u ≤ y+v+L*t := by
  linarith only [h₁,h₄,h₅,mul_le_mul_of_nonneg_left h₃ hl]

end RateChecks.Records
