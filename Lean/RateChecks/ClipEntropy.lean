module

public import RateChecks.GapPrice

/-!
# The extra term in the two-price entropy regularizer

These pointwise statements use the threshold at the old maximizer.
The existence and differentiation of that maximizer are analytic inputs.
-/

@[expose] public section
namespace RateChecks

open Finset
noncomputable section

def clipEntropy (l x : ℝ) : ℝ :=
  if x ≤ l then x*(Real.log (l/x)+1) else l

def clipSlope (l x : ℝ) : ℝ :=
  if x ≤ l then Real.log (l/x) else 0

def relLoss (y x : ℝ) : ℝ := y*Real.log (y/x)-y+x

variable {x y l : ℝ}

theorem relLoss_nonneg (hx : 0 < x) (hy : 0 < y) : 0 ≤ relLoss y x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub y (x/y),mul_div_cancel₀ _ hy.ne'] at hm
  unfold relLoss
  rw [Real.log_div hy.ne' hx.ne']
  linarith only [hm]

theorem clip_upper (hx : 0 < x) (hl : 0 < l) : clipEntropy l x ≤ l := by
  unfold clipEntropy
  split
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hl hx)) hx.le
    rw [mul_sub,mul_div_cancel₀ _ hx.ne'] at h
    linarith
  · exact le_rfl

theorem clip_exact (hx : 0 < x) (hy : 0 < y) (hs : x ≤ l) (ht : y ≤ l) :
    clipEntropy l y - clipEntropy l x =
      clipSlope l x * (y-x) - relLoss y x := by
  have hl : 0 < l := hx.trans_le hs
  unfold clipEntropy clipSlope relLoss
  rw [ite_eq_left ht, ite_eq_left hs, ite_eq_left hs, Real.log_div hl.ne' hy.ne',
    Real.log_div hl.ne' hx.ne', Real.log_div hy.ne' hx.ne']
  ring

theorem clip_tangent (hx : 0 < x) (hy : 0 < y) (hl : 0 < l) :
    clipEntropy l y - clipEntropy l x ≤ clipSlope l x * (y-x) := by
  by_cases hs : x ≤ l
  · rcases le_total y l with ht | ht
    · rw [clip_exact hx hy hs ht]
      exact sub_le_self _ (relLoss_nonneg hx hy)
    have h₁ := clip_exact hx hl hs le_rfl
    have h₂ : clipEntropy l l = l := by
      simp [clipEntropy, div_self hl.ne']
    have hm : 0 ≤ clipSlope l x := by
      rw [clipSlope,ite_eq_left hs]
      exact Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa))
    linarith only [h₁,h₂,clip_upper hy hl,relLoss_nonneg hx hl,
      mul_nonneg hm (sub_nonneg.mpr ht)]
  · have he : clipEntropy l x = l := ite_eq_right hs
    rw [he,clipSlope,ite_eq_right hs,zero_mul]
    exact sub_nonpos.mpr (clip_upper hy hl)

theorem active_threshold {I : Type} [DecidableEq I] (w : I → ℝ)
    (S : Finset I) {j : I} (hj : j ∈ S)
    (hs : ∑ i ∈ S, w i = 1) {t : ℝ} (ht : ∑ i ∈ S, min (w i) l = t) :
    t-1+w j ≤ l := by
  have hm := sum_le_sum (s := S.erase j) fun i _ => min_le_left (w i) l
  rw [sum_erase_eq_sub (f := fun i => min (w i) l) hj,
    sum_erase_eq_sub (f := w) hj,ht,hs] at hm
  linarith only [hm,min_le_right (w j) l]

theorem price_activation (hx : 16/49 < x) (ht : 17/25-1+x ≤ l)
    (hy : y ≤ (8/1225)/2) {z : ℝ} (hz : z-y ≤ (8/1225)/2) :
    y ≤ l ∧ z ≤ l := by
  constructor <;> linarith

theorem price_at_root :
    (49:ℝ)/16+17/25*(7/2-49/16) = 84/25 ∧
    (969:ℝ)/1000-(84/25-1)/20 = 851/1000 := by
  norm_num

end
end RateChecks
