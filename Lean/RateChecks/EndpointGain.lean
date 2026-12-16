module

public import RateChecks.EndpointSplit

/-!
# The two rates for the example with a common extra output

The logarithmic bound uses the product of the two arguments. All
derivatives and the continuous trajectory in DX are external inputs.
-/

@[expose] public section
namespace RateChecks.Endpoint

open Real

variable {u b q a k g m r d x y t s z w v p j h f l : ℝ}

noncomputable def workCost (q u : ℝ) : ℝ := u-q*log u

theorem restart_group (hu : 0 < u) (hk : k*q = 1) :
    k*u*(s*q/u) = s ∧ s*q/u+s*(1-q/u) = s := by
  constructor
  · field_simp
    linarith only [congrArg (fun a => s*a) hk]
  · field_simp
    ring

theorem cost_tangent (hq : 0 ≤ q) (hb : 0 < b) (hm : 0 < m)
    (ha : a = 1-q/b) :
    workCost q b + a*(m-b) ≤ workCost q m := by
  have h := log_le_sub_one_of_pos (div_pos hm hb)
  rw [log_div hm.ne' hb.ne'] at h
  unfold workCost
  rw [ha]
  field_simp
  rw [le_sub_iff_add_le,le_div_iff₀ hb] at h
  linarith only [mul_le_mul_of_nonneg_left h hq]

theorem split_log (hm : 0 < m) (ht : t*m^2 ≤ 1)
    (hp : 0 < m+r) (hn : 0 < m-r) :
    log (m+r)+log (m-r) ≤ 2*log m-t*r^2 := by
  have h := log_le_sub_one_of_pos (div_pos (mul_pos hp hn) (sq_pos_of_pos hm))
  rw [log_div (mul_pos hp hn).ne' (sq_pos_of_pos hm).ne',
    log_mul hp.ne' hn.ne',log_pow] at h
  push_cast at h
  have hr : ((m+r)*(m-r))/m^2 ≤ 1-t*r^2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hm)]
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg r)]
  linarith only [h,hr]

theorem split_gain (hq : 0 ≤ q) (hb : 0 < b) (hm : 0 < m) (ht : t*m^2 ≤ 1)
    (hp : 0 < m+r) (hn : 0 < m-r) (ha : a = 1-q/b)
    (hw : (workCost q (m+r)+workCost q (m-r))/2 = workCost q b+w)
    (hv : w-q*t*r^2/2 ≤ v) : a*(m-b) ≤ v := by
  have hc := cost_tangent hq hb hm ha
  have he := mul_le_mul_of_nonneg_left (split_log hm ht hp hn) hq
  unfold workCost at *
  linarith only [hc,he,hw,hv]

theorem jump_test (ha : 0 < a) (hv : a*(m-b) ≤ v)
    (he : x = m-q-v/a) :
    x ≤ b-q := by
  rw [he]
  have h : m-b ≤ v/a := by
    rw [le_div_iff₀ ha]
    linarith
  linarith

theorem jump_room (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hc : (x+y)/2 ≤ b-q) (hb : k*g*(b-q) = a) :
    k*g*x/2 + k*g*y/2 ≤ a := by
  linarith only [hb,mul_le_mul_of_nonneg_left hc (mul_nonneg hk hg)]

theorem forward_curve (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1+t+t^2 ≤ 3 ∧ 1+t+t^2 ≤ 1+2*t := by
  constructor <;> nlinarith

theorem polynomial_budget (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : 0 ≤ z) (hq : 0 ≤ q)
    (hw : w = (1+t+t^2)*z)
    (hv : v = (1+2*t)*z-(1+t+t^2)*q*r^2/6) :
    w-q*r^2/2 ≤ v := by
  obtain ⟨h₁,h₂⟩ := forward_curve ht ht'
  linarith only [hw,hv,mul_le_mul_of_nonneg_right h₂ hz,
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg hq (sq_nonneg r))]

theorem cost_shift (hq : 0 < q) (hb : q < b) (hd : 0 < d)
    (ha : a = 1-q/b) :
    workCost q (b+d)-workCost q b ≤ (a+d/q)*d := by
  have hb' : 0 < b := by linarith
  have hu : 0 < b+d := by linarith
  have he := log_le_sub_one_of_pos (div_pos hb' hu)
  rw [log_div hb'.ne' hu.ne',le_sub_iff_add_le,le_div_iff₀ hu] at he
  have hx : workCost q (b+d)-workCost q b ≤ (1-q/(b+d))*d := by
    unfold workCost
    field_simp
    linarith only [mul_le_mul_of_nonneg_left he hq.le]
  apply hx.trans
  apply mul_le_mul_of_nonneg_right _ hd.le
  rw [ha]
  field_simp
  have h₁ : q^2 ≤ b*(b+d) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h₁ hd.le]

theorem strict_improvement (hq : 0 < q) (hb : q < b) (hd : 0 < d)
    (ha : a = 1-q/b) (hu : q < u)
    (hw : workCost q u = workCost q b+w) (hw' : (a+d/q)*d < w) :
    b+d < u := by
  by_contra! hh
  have hp : 0 < u := by linarith
  have hx := cost_tangent hq.le hp (show 0 < b+d by linarith)
    (show 1-q/u = 1-q/u by rfl)
  have hn : 0 ≤ 1-q/u := sub_nonneg.mpr ((div_le_one hp).mpr hu.le)
  linarith only [hx,hw,hw',cost_shift hq hb hd ha,mul_nonneg hn (sub_nonneg.mpr hh)]

theorem gain_scale (hk : 0 < k) :
    (2/k+(1/(2000*k^2))/(1/k))*(1/(2000*k^2)) < (1/k^2)^2/(900*(1/k)) := by
  field_simp
  nlinarith

theorem missed_block (ht : t ≤ s+h) (hy : y ≤ t)
    (hu : u ≤ 1) (hx : x ≤ y-s)
    (he : z+x+(1-y)*u = b) :
    b-h ≤ z+(1-t)*u := by
  linarith only [ht,hx,he,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hy)]

end RateChecks.Endpoint
