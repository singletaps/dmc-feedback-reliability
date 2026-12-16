module

public import RateChecks.RecordMatch

/-!
# One-cloud versus fixed-message estimates

Only the algebra of charges is needed here. The existence and smoothness
of the strategies producing these bounds are separate mathematical lemmas.
-/

@[expose] public section
namespace RateChecks.Records

open Real Finset

variable {A q b h x y u w t z k T B C R F G H L s p e d a N r : ℝ}

theorem sphere_step (hg : F-q*b ≤ G) (he : H+G ≤ -B) (hh : 0 ≤ h) :
    x+h*F+q*(r-h*b)+h*H ≤ x+q*r-h*B := by
  linarith only [mul_le_mul_of_nonneg_left hg hh,mul_le_mul_of_nonneg_left he hh]

theorem interior_response (he : F-q*b = G) (hb : q = 1 ∨ b = R) :
    H+F-b = H+G+(q-1)*R := by
  rcases hb with h | h <;> subst_vars <;> linarith

theorem count_safe (hb : b ≤ R) (hr : t*R ≤ r) (hh : 0 ≤ h) :
    (t-h)*R ≤ r-h*b := by
  linarith only [hr,mul_le_mul_of_nonneg_left hb hh]

theorem tracked_price (he : F-q*b = G) (hg : -B ≤ H+G)
    (hu : B-(q-1)*R ≤ u) :
    R-u+q*(b-R) ≤ H+F := by
  linarith

theorem tracked_potential (hp : p ≤ q*(b-R)+e)
    (ht : R-u+q*(b-R) ≤ H+F) :
    R-u+p-e ≤ H+F := by
  linarith

theorem tracked_switch (ht : t ≤ 1) (hc : B ≤ u+(q-1)*R)
    (he : z = (1-t)*R-r) (hx : t*(R-u)+q*z-e ≤ x)
    (hr : r ≤ h*L) (hq : 0 ≤ q) :
    R-u-e-q*h*L ≤ x-(1-t)*B := by
  rw [he] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left hr hq,
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht)]

theorem tracked_terminal (he : z = -r) (hx : R-u+z-e ≤ x) :
    R-u-e ≤ x+r := by
  linarith

theorem cloud_shadow (hu : x ≤ u+e) (he : u+w ≤ y+d) :
    x+w ≤ y+(e+d) := by
  linarith

theorem shadow_reuse (hx : x ≤ y+e) : x+d ≤ (y+d)+e := by
  linarith

theorem layer_sandwich (ha : A ≤ B) (hb : B ≤ A+e)
    (hc : C ≤ A) (hd : A ≤ C+d) :
    C ≤ B ∧ B ≤ C+(d+e) := by
  constructor <;> linarith

theorem strict_budget (hp : 0 < G) (hh : G/2 ≤ (R-u)-(R-w))
    (hc : B ≤ R-w) :
    B < R-u := by
  linarith only [hp,hh,hc]

theorem split_horizon (hh : 0 ≤ h) (hb : B ≤ C) (hs : x ≤ -h*C)
    (h₁ : h = 1-t) :
    t*(-B)+x ≤ -B := by
  linarith only [hs,mul_le_mul_of_nonneg_left hb hh,
    congrArg (fun v => v*B) h₁]

theorem finite_horizon_cost (hs : h*T = 1) (hx : x ≤ a+h^2*k)
    (ht : 0 ≤ T) :
    T*x ≤ T*a+h*k := by
  linarith only [mul_le_mul_of_nonneg_left hx ht,congrArg (fun v => h*k*v) hs]

end RateChecks.Records
