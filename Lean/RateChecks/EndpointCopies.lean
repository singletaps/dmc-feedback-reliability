module

public import RateChecks.EndpointGain

/-!
# Capacity and cost transfer for the common-output example
-/

@[expose] public section
namespace RateChecks.Endpoint

open Real

variable {a b c p q t u v x y h s l g m w z D B C e f j k T : ℝ}

theorem copy_projection (hc : c ≤ s*C+D*x+4*v)
    (hs : s ≤ 1) (hb : b ≤ c+(1-s)*B) (ht : B ≤ C+D*t) :
    b ≤ C+D*(x+(1-s)*t)+4*v := by
  linarith only [hc,hb,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hs)]

theorem copy_lift (hc : s*C+D*x-v-C*j*h ≤ c)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 0 ≤ D) (he : 0 ≤ e)
    (hb : b ≤ x+(1-s)*t) (ht : C+D*t-e ≤ B) :
    C+D*b-v-C*j*h-e ≤ c+(1-s)*B := by
  linarith only [hc,mul_le_mul_of_nonneg_left hb hd,mul_nonneg hs he,
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hs')]

theorem floor_change (hs : 0 ≤ s) (ht : t ≤ u)
    (hb : b ≤ x+(1-s)*u) : b-(u-t) ≤ x+(1-s)*t := by
  linarith only [hb,mul_le_mul_of_nonneg_left ht hs]

theorem cannot_finish (hu : u ≤ 1) (hs : s ≤ 1)
    (hx : x ≤ s-e) (hb : 1-e < b) : x+(1-s)*u < b := by
  linarith only [hx,hb,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs)]

theorem local_curvature (ha : 0 < a) (ha' : a < 1) (hq : 0 < q) :
    q/(1-a/2) ≤ q/(1-a)-a*q/4 := by
  have hp : 0 < 1-a/2 := by linarith
  have hr : 0 < 1-a := by linarith
  have hy : 0 < 2-a := by linarith
  field_simp
  linarith only [ha,sq_nonneg a,mul_lt_mul_of_pos_right ha' (sq_pos_of_pos ha)]

theorem copy_gain (ha : 0 < a) (hq : 0 < q) (hd : 0 < D)
    (hc : D ≤ a*q/800) :
    (a+D/q)*D < (200:ℝ)/180*a*D := by
  field_simp
  linarith only [hc,mul_pos ha hq]

theorem numerator_rows :
    4+16+27 = (47 : ℕ) ∧ 6+9+32 = (47 : ℕ) ∧
    27+16+4 = (47 : ℕ) ∧ 32+9+6 = (47 : ℕ) ∧
    4*16*27 = (12 : ℕ)^3 ∧ 6*9*32 = (12 : ℕ)^3 ∧
    27*16*4 = (12 : ℕ)^3 ∧ 32*9*6 = (12 : ℕ)^3 := by
  norm_num

theorem numerator_columns :
    4*6*27*32 = (12 : ℕ)^4 ∧ 16*9*16*9 = (12 : ℕ)^4 ∧
    27*32*4*6 = (12 : ℕ)^4 := by
  norm_num

theorem opposite_edges (x y z u v w : ℝ)
    (h₁ : x+y+z = 1) (h₂ : x+v+w = 1)
    (h₃ : y+u+w = 1) (h₄ : z+u+v = 1) :
    x = u ∧ y = v ∧ z = w := by
  constructor
  · linarith
  · constructor <;> linarith

theorem divergence_from_product (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : x*y*z = (12:ℝ)^3) :
    (log (47/(3*x))+log (47/(3*y))+log (47/(3*z)))/3 = log (47/36) := by
  have h : 47/(3*x)*(47/(3*y))*(47/(3*z)) = ((47:ℝ)/36)^3 := by
    field_simp
    linarith only [hp]
  rw [← log_mul (by positivity) (by positivity),← log_mul (by positivity) (by positivity),
    h,log_pow]
  norm_num

theorem strict_example (hd : 0 < D) (hl : 1/2+1/32000 < x) (hu : x < 1) :
    C+D/4 < C+D/2 ∧ C+D/2 < C+D*x ∧ C+D*x < C+D := by
  refine ⟨by linarith,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left hl hd,hd]
  · linarith only [mul_lt_mul_of_pos_left hu hd]

end RateChecks.Endpoint
