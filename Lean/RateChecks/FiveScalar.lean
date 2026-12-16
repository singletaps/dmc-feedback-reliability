module

public import RateChecks.Moments

/-! # Polynomial certificates for five labels -/

@[expose] public section
namespace RateChecks

private lemma cubic_test {x q c z : ℝ} (hx : x ≤ q) (h : 0 < c+q-2*z)
    (h0 : 4*(c+q-2*z)*(c*(2/5-z)^2-z*(q-z)^2) ≥
      (-2*c*(2/5-z)-(q-z)*(q-3*z))^2) :
    x*(q-x)^2 ≤ c*(2/5-x)^2 := by
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(c+q-2*z) by positivity)
  linarith only [h0, sq_nonneg (2*(c+q-2*z)*(x-z)+(-2*c*(2/5-z)-(q-z)*(q-3*z))),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x-z))) h.le]

private lemma left_test (x : ℝ) :
    x*(max (17/80-x) 0)^2 ≤ 3/200*(2/5-x)^2 := by
  rcases le_total x (17/80) with h | h
  · rw [max_eq_left (by linarith)]
    exact cubic_test (z := 191/2000) h (by norm_num) (by norm_num)
  rw [max_eq_right (by linarith)]
  simp
  positivity

private lemma right_test (x : ℝ) :
    x*(max (31/100-x) 0)^2 ≤ 127/2000*(2/5-x)^2 := by
  rcases le_total x (31/100) with h | h
  · rw [max_eq_left (by linarith)]
    exact cubic_test (z := 173/1000) h (by norm_num) (by norm_num)
  rw [max_eq_right (by linarith)]
  simp
  positivity

private lemma interpolate {x q : ℝ} (hx : 0 ≤ x) (hl : 17/80 ≤ q) (hr : q ≤ 31/100) :
    3*(1-8/25)*x*(max (q-x) 0)^2 ≤ (q-9/50)*(2/5-x)^2 := by
  have hL := left_test x
  have hR := right_test x
  let u := max (17/80-x) 0
  let v := max (31/100-x) 0
  let w := max (q-x) 0
  have hle : (31/100-17/80)*w ≤ (31/100-q)*u + (q-17/80)*v := by
    have e : w = q-x ∨ w = 0 := max_choice _ _
    rcases e with e | e
    · rw [e]
      linarith only [mul_le_mul_of_nonneg_left (show 17/80-x ≤ u from le_max_left _ _)
        (sub_nonneg.mpr hr), mul_le_mul_of_nonneg_left
        (show 31/100-x ≤ v from le_max_left _ _) (sub_nonneg.mpr hl)]
    · rw [e, mul_zero]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr) (le_max_right _ _))
        (mul_nonneg (sub_nonneg.mpr hl) (le_max_right _ _))
  have hsq : (31/100-17/80)*w^2 ≤ (31/100-q)*u^2 + (q-17/80)*v^2 := by
    linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ w from le_max_right _ _),
      mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (u-w)),
      mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (v-w))]
  change x*u^2 ≤ _ at hL
  change x*v^2 ≤ _ at hR
  change _ * w^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hsq hx,
    mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hl),
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (2/5-x)),
    mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (2/5-x))]

theorem five_scalar {t q x : ℝ} (ht : 1/5 ≤ t) (hu : t ≤ 8/25)
    (hl : 1/5 ≤ q) (hr : q ≤ 31/100) (hs : 5/4*(t-1/5)^2 ≤ q-1/5)
    (hx : 0 ≤ x) :
    3*(1-t)*x*(max (q-x) 0)^2 ≤ (3/10+q-3*t/2)*(2/5-x)^2 := by
  rcases le_total q (17/80) with h | h
  · have ht' : t ≤ 3/10 := by nlinarith
    have he := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (show q-x ≤ 17/80-x by linarith) le_rfl) 2) hx
    linarith only [he, left_test x, sq_nonneg (2/5-x),
      mul_nonneg (show 0 ≤ 3/10+q-3*t/2-1/20 by linarith) (sq_nonneg (2/5-x)),
      mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg hx (sq_nonneg (max (q-x) 0)))]
  have hh := mul_le_mul_of_nonneg_left (interpolate hx h hr) (show 0 ≤ 1-t by linarith)
  linarith only [hh, mul_nonneg (mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 6/5-q by linarith)) (sq_nonneg (2/5-x))]

end RateChecks
