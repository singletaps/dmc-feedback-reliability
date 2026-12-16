module

public import RateChecks.Curvature
public import RateChecks.Regroup

/-!
# The simultaneous groups in BS

Local deterministic budgets for the preset handover, the exceptional
singleton, the initial value, and the two straight-line conclusions.
-/

@[expose] public section
namespace RateChecks.Horizon

open Finset

variable {a b d h t u m s c T X Y L A B E Q R k z D y : ℝ}

theorem lost_peer (hg : X-y ≤ L) (ha : A ≤ X+T)
    (hp : min X y-h*B-z ≤ E) (hl : 0 ≤ L) :
    A-T-L-h*B-z ≤ E := by
  have hh : X-L ≤ min X y := le_min (by linarith) (by linarith)
  linarith

theorem profile_drop {ι : Type} [Fintype ι] (w n f : ι → ℝ) (j : ι)
    (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, 0 ≤ n i)
    (hs : ∑ i, w i = 1) (hf : ∀ i, f i ≤ X-s*n i)
    (hj : m ≤ w j) (hm : 0 ≤ m) (hb : b ≤ n j) (hs' : 0 ≤ s) :
    ∑ i, w i*f i ≤ X-m*s*b := by
  have hp : w j*n j ≤ ∑ i, w i*n i :=
    single_le_sum (f := fun i => w i*n i)
      (fun i _ => mul_nonneg (hw i) (hn i)) (mem_univ j)
  calc
    _ ≤ ∑ i, w i*(X-s*n i) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hf i) (hw i)
    _ = X-s*∑ i, w i*n i := by
      simp_rw [mul_sub,mul_left_comm (w _) s]
      rw [sum_sub_distrib,← sum_mul,hs,one_mul,← mul_sum]
    _ ≤ X-m*s*b := by
      have hj' := mul_le_mul_of_nonneg_right hj (hn j)
      linarith only [mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hb hm).trans (hj'.trans hp)) hs']

theorem early_payment (hd : 0 < d) (hh : 0 < h) (hc : 0 ≤ c)
    (ht : d*h*t = 2*c*b) (hk : 4*c*k ≤ d^2) :
    -d*t*b+h*k*t^2 ≤ -(c*b^2/h) := by
  have hb : h*k*t^2 ≤ d*t*b/2 := by
    apply le_of_mul_le_mul_left _ hd
    have he : d*(h*k*t^2) = 2*c*k*b*t := by
      linarith only [congrArg (fun x => x*k*t) ht]
    rw [he]
    have ht' := congrArg (fun x => x*b) ht
    have h₂ : 0 ≤ b*t := by
      apply nonneg_of_mul_nonneg_right _ (mul_pos hd hh)
      linarith only [ht',mul_nonneg hc (sq_nonneg b)]
    linarith only [mul_le_mul_of_nonneg_right hk h₂]
  rw [← neg_div,le_div_iff₀ hh]
  linarith only [mul_le_mul_of_nonneg_right hb hh.le,congrArg (fun x => x*b) ht]

theorem mid_payment (hh : 0 < h) (hb : 0 ≤ b) (hc : c*b ≤ h*d*u) :
    c*b^2/h ≤ d*u*b := by
  rw [div_le_iff₀ hh]
  linarith only [mul_le_mul_of_nonneg_right hc hb]

theorem late_payment (hu : 0 ≤ u) (ha : h ≤ T/2) (hb : b ≤ u*T/2) :
    (T-h)*(B-u)+h*B+b ≤ T*B := by
  linarith only [hb,mul_le_mul_of_nonneg_left ha hu]

theorem pre_quadratic (ha : 0 < a) (h : Q*R-D*t*R+a*t^2 ≤ X) :
    Q*R-(D*R)^2/(4*a) ≤ X := by
  linarith only [h,quadratic_loss ha (D*R) t]

theorem pre_linear (ht : 0 ≤ t) (ha : D*R ≤ a)
    (h : Q*R-D*t*R+a*t ≤ X) :
    Q*R ≤ X := by
  linarith only [h,mul_le_mul_of_nonneg_right ha ht]

theorem suffix_linear (ht : 0 ≤ t) (ha : b ≤ h*k)
    (hy : X-b*t+h*k*t ≤ Y) :
    X ≤ Y := by
  linarith only [hy,mul_le_mul_of_nonneg_right ha ht]

theorem common_line (hl : B-(Q-1)*R ≤ X) (he : X ≤ Y) (hu : Y ≤ B-(Q-1)*R) :
    X = B-(Q-1)*R ∧ Y = B-(Q-1)*R := by
  constructor <;> linarith

end RateChecks.Horizon
