module

public import RateChecks.ClipEntropy

/-!
# Exact inequalities separating the two-price construction from the old method

The response formulas are scaled by the common positive signal energy.
-/

@[expose] public section
namespace RateChecks
noncomputable section

def switchMass (q : ℝ) : ℝ := 223/1000+q/20
def switchUpper (q : ℝ) : ℝ := 849/1000+(q-1)/20

def polarPrice (q p : ℝ) : ℝ :=
  let b := 1-1/q
  (1-p)*(p+b*(36/25)+(2*p-b*(36/25-1))^2/(4*(b-p)))

def simplexPrice (q p : ℝ) : ℝ :=
  (1-p)*(36/25)*((1-1/q)+p*(1+2/127))

variable {q p z : ℝ}

theorem switch_poly_polar (hl : -(3:ℝ)/10 ≤ z) (hr : z ≤ 9/10) :
    0 < -2937500*z^4+24835000*z^3+39895175*z^2+4820870*z+5908422 := by
  have hz : z^2 ≤ 1 := by
    nlinarith only [hl,hr,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  linarith only [hl,sq_nonneg z,mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz),
    mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hl)]

theorem switch_poly_simplex (hl : -(3:ℝ)/10 ≤ z) :
    0 < 14512500*z^3+462709000*z^2-45598305*z+32045864 := by
  linarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hl),
    sq_nonneg (z-1/20), sq_nonneg (z-1/25), sq_nonneg z]

theorem switch_mass_range (hl : 29/10 ≤ q) (hr : q ≤ 41/10) :
    1/q < switchMass q ∧ switchMass q < 1/2 ∧ 1/2 < 1-1/q := by
  have hq : 0 < q := by linarith
  have hh : 1/q ≤ 10/29 := (div_le_iff₀ hq).mpr (by linarith)
  unfold switchMass
  exact ⟨by linarith,by linarith,by linarith⟩

theorem polar_price_bound (hl : 29/10 ≤ q) (hr : q ≤ 41/10) :
    polarPrice q (switchMass q) ≤ switchUpper q := by
  obtain ⟨_,hp,hb⟩ := switch_mass_range hl hr
  have hq : 0 < q := by linarith
  have he : 0 < 1-1/q-switchMass q := sub_pos.mpr (hp.trans hb)
  have hs := switch_poly_polar (z := q-16/5) (by linarith) (by linarith)
  have hi : 625000000*q^2*(1-1/q-switchMass q)*
            (switchUpper q-polarPrice q (switchMass q)) =
      -2937500*(q-16/5)^4+24835000*(q-16/5)^3+
      39895175*(q-16/5)^2+4820870*(q-16/5)+5908422 := by
    unfold polarPrice
    dsimp only
    have aux (c b u v x : ℝ) (hb : 0 < b-x) :
        c*(b-x)*(u-(1-x)*(x+b*(36/25)+v/(4*(b-x)))) =
        c*((b-x)*(u-(1-x)*(x+b*(36/25)))-(1-x)*v/4) := by
      field_simp
      ring
    rw [aux _ _ _ _ _ he]
    unfold switchMass switchUpper
    field_simp
    ring
  rw [← hi] at hs
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs.le (by positivity))

theorem simplex_price_bound (hl : 29/10 ≤ q) :
    simplexPrice q (switchMass q) ≤ switchUpper q := by
  have hq : 0 < q := by linarith
  have hs := switch_poly_simplex (z := q-16/5) (by linarith)
  have hi : 3968750000*q*(switchUpper q-simplexPrice q (switchMass q)) =
      14512500*(q-16/5)^3+462709000*(q-16/5)^2-45598305*(q-16/5)+32045864 := by
    unfold simplexPrice switchMass switchUpper
    field_simp
    ring
  rw [← hi] at hs
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs.le (by positivity))

theorem pair_price_bound (hl : 29/10 ≤ q) :
    4*switchMass q*(1-switchMass q) ≤ switchUpper q := by
  unfold switchMass switchUpper
  linarith only [hl,sq_nonneg (q-16/5)]

end
end RateChecks
