module

public import RateChecks.Band

/-!
# Branching with a third affine plane

The distance d is the runner-up score minus the score of the tail.
The nonnegative gap g separates the two highest scores. The lemmas
below use only the explicit scalar hypotheses from the paper.
-/

@[expose] public section
namespace RateChecks
noncomputable section

variable {a b p q v h g d T K U D D₀ A B : ℝ}

def LeftPlane (a g h A : ℝ) : ℝ := a*g-h*A

def RightPlane (b g h B : ℝ) : ℝ := b*g-h*B

def MidPlane (b p v g d h D₀ K T : ℝ) : ℝ :=
  b*g - b*d - h*(D₀ + v*(b-p)) + K - 8*T

theorem bridge_separation
    (hp : p ≤ b) (hb : 0 < b) (hq : b < q) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hT : 0 ≤ T) (hK : (q-b)*K = 20*T*q) (hd : D₀ ≤ D)
    (hr : q*v*(b-p) ≤ (q-b)*(B-D))
    (hu : U ≤ p*g - q*d - h*D₀ + K + T) :
    min U (RightPlane b g h B) + T ≤ MidPlane b p v g d h D₀ K T := by
  have hq' : 0 < q := hb.trans hq
  have hmix : b*U + (q-b)*RightPlane b g h B + q*T ≤
      q*MidPlane b p v g d h D₀ K T := by
    unfold RightPlane MidPlane
    linarith only [hK, mul_nonneg hg (mul_nonneg hb.le (sub_nonneg.mpr hp)),
      mul_nonneg hh (sub_nonneg.mpr hr), mul_le_mul_of_nonneg_left hu hb.le,
      mul_nonneg hh (mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hd)),
      mul_nonneg hT hq'.le, mul_nonneg hT (sub_nonneg.mpr hq.le)]
  apply le_of_mul_le_mul_left _ hq'
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left U (RightPlane b g h B)) hb.le
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right U (RightPlane b g h B))
    (sub_nonneg.mpr hq.le)
  linarith only [hmix,h₁,h₂]

theorem bridge_near
    (ha : a ≤ p) (hp : p ≤ b) (hb : 0 < b) (hq : b < q) (h1 : q ≤ 1)
    (hh : 0 ≤ h) (hT : 0 ≤ T) (hK : 20*T ≤ K) (hd : d ≤ 5*T)
    (hA : D₀-v*(p-a) ≤ A) (hB : D₀+v*(b-p) ≤ B)
    (hu : p*g-q*d-h*D₀+K-T/2 ≤ U) :
    LeftPlane a g h A + T ≤ U ∨
    (MidPlane b p v g d h D₀ K T + T ≤ U ∧ RightPlane b g h B + T ≤ U) := by
  have hdq : q*d ≤ 5*T :=
    (mul_le_mul_of_nonneg_left hd (hb.trans hq).le).trans
      (mul_le_of_le_one_left (by positivity) h1)
  rcases le_total (v*h) g with hx | hx
  · left
    unfold LeftPlane
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_left hA hh,hdq,hT,hK,hu]
  · right
    have hz := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx)
    constructor
    · unfold MidPlane
      have hw : (q-b)*d ≤ 5*T :=
        (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hq.le)).trans
          (mul_le_of_le_one_left (by positivity) (by linarith))
      linarith only [hw,hT,hz,hu]
    · unfold RightPlane
      linarith only [mul_le_mul_of_nonneg_left hB hh,hz,hdq,hK,hu,hT]

/-- Exact scalar margin for the positive two-input three-output example. -/
theorem four_table_margins
    (hD : D ≤ 201/200+1/10000)
    (hA : 953/1000-1/10000 ≤ A)
    (hB : 2039/2000-1/10000 ≤ B) :
    D-2/5*(49/200-2/25) ≤ A ∧
    151/400*(2/5)*(51/200-49/200) + 967/4000000 ≤
      (151/400-51/200)*(B-D) := by
  constructor <;> linarith

end
end RateChecks
