module

public import RateChecks.LocalCurve

/-!
# Local exactness with a smoothly capped entropy term

The finite coding and profile comparisons are hypotheses. The terminal
argument states a limit for each fixed positive rate.
-/

@[expose] public section
namespace RateChecks.LocalCurve

open Real Filter Topology

variable {a b d x y z s h g t P E L V D B R C K m w v p u Q : ℝ}

theorem cap_direction (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : a ≤ m)
    (hh : h ≤ a*u) (hg : g ≤ a*v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : E ≤ B-L-m*(x*u+y*v)) :
    E+L+x*h+y*g ≤ B := by
  linarith only [ht,mul_le_mul_of_nonneg_left hh hx,mul_le_mul_of_nonneg_left hg hy,
    mul_le_mul_of_nonneg_right ha (add_nonneg (mul_nonneg hx hu) (mul_nonneg hy hv))]

theorem cap_second (hp : P ≤ a*h+L*t) (hc : 0 ≤ C)
    (hh : 0 ≤ h) (hk : C*a ≤ m) :
    C*P ≤ m*h+C*L*t := by
  linarith only [mul_le_mul_of_nonneg_left hp hc,mul_le_mul_of_nonneg_right hk hh]

theorem align_first (hy : 0 ≤ y) (hz : y ≤ z) (ha : 0 ≤ y*(V-1)) (hc : P ≤ b)
    (hp : x ≤ (1-y)*s+y*(d+b)+y*(V-1)*P+h*y*g)
    (hs : s ≤ E) (he : s+z*(d-s+V*b+h*g) ≤ E) :
    x ≤ E := by
  have ht := SecondOrder.two_options hy hz (d-s+V*b+h*g)
  have hb : max 0 (z*(d-s+V*b+h*g)) ≤ E-s :=
    max_le (by linarith only [hs]) (by linarith only [he])
  linarith only [ht.trans hb,hp,mul_le_mul_of_nonneg_left hc ha]

theorem late_far (hy : 0 ≤ y) (hz : y ≤ 1) (hh : 0 ≤ h)
    (hd : w*h ≤ |D|) (h₁ : C ≤ y*w) (h₂ : C ≤ (1-y)*w)
    (hx : x ≤ s+y*D+C*h) :
    x ≤ max s (s+D) := by
  rcases le_total 0 D with hn | hn
  · rw [abs_of_nonneg hn] at hd
    apply le_trans _ (le_max_right _ _)
    linarith only [hx,mul_le_mul_of_nonneg_right h₂ hh,
      mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hz)]
  · rw [abs_of_nonpos hn] at hd
    apply le_trans _ (le_max_left _ _)
    linarith only [hx,mul_le_mul_of_nonneg_right h₁ hh,
      mul_le_mul_of_nonneg_left hd hy]

theorem late_near (hy : 0 ≤ y) (hz : y ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hh : 0 ≤ h) (hd : |D| ≤ w*h) (ha : 0 ≤ K-(1-p)) (hb : t*h ≤ b)
    (hc : 2*w+C ≤ (K-(1-p))*t+g) :
    y*D+C*h ≤ (1-p)*D+(K-(1-p))*b+h*g := by
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  have hw : 0 ≤ w*h := by linarith only [hd₁,hd₂]
  linarith only [mul_le_mul_of_nonneg_right hz hw,mul_le_mul_of_nonneg_left hd₂ hy,
    mul_le_mul_of_nonneg_left hd₁ (sub_nonneg.mpr hp'),mul_nonneg hp hw,
    mul_le_mul_of_nonneg_left hb ha,mul_le_mul_of_nonneg_right hc hh]

theorem zero_horizon (hs : x ≤ E) (ht : y ≤ E) (hp : 0 ≤ p) (hu : p ≤ 1) :
    p*x+(1-p)*y ≤ E := by
  linarith only [mul_le_mul_of_nonneg_left hs hp,
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu)]

theorem exact_rate {f : ℕ → ℝ}
    (hl : ∀ d > (0 : ℝ), ∀ᶠ n in atTop, B+R-L-d ≤ f n)
    (hu : ∀ d > (0 : ℝ), ∀ᶠ n in atTop, f n ≤ B+R-L+d) :
    Tendsto f atTop (𝓝 (B+R-L)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hl ((B+R-L-a)/2) (by linarith)] with n hn
    linarith
  · intro a ha
    filter_upwards [hu ((a-(B+R-L))/2) (by linarith)] with n hn
    linarith

end RateChecks.LocalCurve
