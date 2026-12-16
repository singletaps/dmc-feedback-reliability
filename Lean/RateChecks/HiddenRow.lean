module

public import RateChecks.RecordLayers

/-!
# Hidden input draws and the entropy of the next output

The row entries below are positive weights. In particular we do not
need to renormalize a row that has been clipped from below.
-/

@[expose] public section
namespace RateChecks.Boundary

open Real Finset

variable {p q u v c b w : ℝ} {ι ο : Type} [Fintype ι] [Fintype ο]

theorem entropy_cell (hp : 0 < p) (hw : 0 < w) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hb : 0 < b) (hc : u*v ≤ c) :
    u*v*(log w-log v-log (u/p)) ≤
      u*v*log (b/c)+(c/b)*(p*w)-u*v := by
  rcases eq_or_lt_of_le hu with hz | hu
  · subst u
    simp only [zero_mul,sub_zero,zero_add] at *
    exact mul_nonneg (div_nonneg hc hb.le) (by positivity)
  rcases eq_or_lt_of_le hv with hz | hv
  · subst v
    simp only [mul_zero,zero_mul,sub_zero,zero_add] at *
    exact mul_nonneg (div_nonneg hc hb.le) (by positivity)
  have hc' : 0 < c := (mul_pos hu hv).trans_le hc
  have h := log_le_sub_one_of_pos
    (show 0 < (p*w)*(c/b)/(u*v) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hp.ne' hw.ne',log_div hc'.ne' hb.ne',log_mul hu.ne' hv.ne'] at h
  have hs := mul_le_mul_of_nonneg_left h (mul_pos hu hv).le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity : u*v ≠ 0)] at hs
  rw [log_div hu.ne' hp.ne',log_div hb.ne' hc'.ne']
  linarith only [hs]

theorem entropy_column (p u w v : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hb : 0 < b) (h₁ : ∑ i, p i*w i = b) (h₂ : ∑ i, u i*v i = c) :
    ∑ i, u i*v i*(log (w i)-log (v i)-log (u i/p i)) ≤ c*log (b/c) := by
  have h (i) : u i*v i ≤ c := by
    rw [← h₂]
    exact single_le_sum (f := fun j => u j*v j)
      (fun j _ => mul_nonneg (hu j) (hv j)) (mem_univ i)
  have hs := sum_le_sum (s := univ) fun i _ =>
    entropy_cell (hp i) (hw i) (hu i) (hv i) hb (h i)
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,h₁,h₂,
    div_mul_cancel₀ _ hb.ne',add_sub_cancel_right] at hs
  exact hs

theorem hidden_row (p u : ι → ℝ) (w v : ι → ο → ℝ) (b c : ο → ℝ)
    (hp : ∀ i, 0 < p i) (hw : ∀ i y, 0 < w i y)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i y, 0 ≤ v i y)
    (hn : ∀ i, ∑ y, v i y = 1)
    (hb : ∀ y, 0 < b y) (h₁ : ∀ y, ∑ i, p i*w i y = b y)
    (h₂ : ∀ y, ∑ i, u i*v i y = c y) :
    ∑ i, u i*(∑ y, v i y*(log (w i y)-log (v i y))) ≤
      (∑ y, c y*log (b y/c y))+∑ i, u i*log (u i/p i) := by
  have hs := sum_le_sum (s := univ) fun y _ =>
    entropy_column p u (fun i => w i y) (fun i => v i y)
      hp (fun i => hw i y) hu (fun i => hv i y) (hb y) (h₁ y) (h₂ y)
  rw [sum_comm] at hs
  rw [← sub_le_iff_le_add,← sum_sub_distrib]
  apply le_trans _ hs
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  have hx (y) : u i*v i y*(log (w i y)-log (v i y)-log (u i/p i)) =
      u i*(v i y*(log (w i y)-log (v i y)))-u i*log (u i/p i)*v i y := by ring
  simp_rw [hx]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,hn,mul_one]

theorem selection_cost (u w : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hn : ∑ i, u i = 1) (hp : 0 < p)
    (he : ∀ i, 0 < u i → w i = p*u i) :
    p*(∑ i, u i*log (u i/w i)) ≤ 1-p := by
  have h (i) : u i*log (u i/w i) = u i*log (1/p) := by
    rcases eq_or_lt_of_le (hu i) with h | h
    · simp only [← h,zero_mul]
    rw [he i h,show u i/(p*u i) = 1/p by field_simp]
  simp_rw [h]
  rw [← sum_mul,hn,one_mul]
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < 1/p by positivity)) hp.le
  rwa [mul_sub,mul_div_cancel₀ _ hp.ne',mul_one] at hh

end RateChecks.Boundary
