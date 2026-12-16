module

public import RateChecks.LeaderTree

/-!
# Exact normalized scalar bounds for BF

All channel moment estimates used in these deductions are explicit hypotheses.
-/

@[expose] public section
namespace RateChecks.Leader
noncomputable section

def pre (z l : ℝ) : ℝ :=
  let r := (169:ℝ)/100
  let a := (50:ℝ)/109
  let b := (50:ℝ)/139
  let x := (27:ℝ)/50
  let y := (23:ℝ)/50
  r*(1-x*a-y*b)-x*(1-a)*(r-1)*z-y*(1-b)*(r-1)*l+
    x*(a-x)*z^2+y*(b-y)*l^2+2*x*y*(z*l+r*(1-z)*(1-l)/127)

def margin : ℝ := 4999/5000-1/1000000

variable {z l p D R B G K E : ℝ}

theorem pre_edges (hl : 0 ≤ l) (hu : l ≤ 1) :
    pre 0 l ≤ margin ∧ pre l 0 ≤ margin ∧ pre 1 l ≤ margin ∧ pre l 1 ≤ margin := by
  unfold pre margin
  dsimp only
  have ht := mul_nonneg hl (sub_nonneg.mpr hu)
  constructor
  · linarith only [hl,sq_nonneg l]
  constructor
  · linarith only [hl,sq_nonneg l]
  constructor <;> linarith only [hl,hu,ht,sq_nonneg (l-1)]

theorem pre_diagonal {a t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (s+t)*pre (a+t) (l+t) ≤ s*pre a l+t*pre (a+t+s) (l+t+s) := by
  unfold pre
  dsimp only
  linarith only [mul_nonneg (sq_nonneg s) ht,mul_nonneg (sq_nonneg t) hs]

theorem along_diagonal {a t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ha : pre a l ≤ margin) (hb : pre (a+t+s) (l+t+s) ≤ margin) :
    pre (a+t) (l+t) ≤ margin := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h,add_zero,add_zero]
    exact ha
  apply le_of_mul_le_mul_left _ (show 0 < s+t by linarith)
  exact (pre_diagonal ht hs).trans (by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht))

theorem pre_bound (hz : 0 ≤ z) (hz' : z ≤ 1) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    pre z l ≤ margin := by
  rcases le_total l z with h | h
  · have ha := (pre_edges (sub_nonneg.mpr h) (by linarith)).2.1
    have hb : pre (z-l+l+(1-z)) (0+l+(1-z)) ≤ margin := by
      rw [show z-l+l+(1-z) = 1 by ring]
      exact (pre_edges (by linarith) (by linarith)).2.2.1
    simpa using along_diagonal hl (sub_nonneg.mpr hz') ha hb
  · have ha := (pre_edges (sub_nonneg.mpr h) (by linarith)).1
    have hb : pre (0+z+(1-l)) (l-z+z+(1-l)) ≤ margin := by
      rw [show l-z+z+(1-l) = 1 by ring]
      exact (pre_edges (by linarith) (by linarith)).2.2.2
    simpa using along_diagonal hz (sub_nonneg.mpr hl') ha hb

theorem plain_anchor (p : ℝ) :
    169/100*(1-p^2-(1-p)^2*(5000/7089)+2*p*(1-p)/127) ≤ margin := by
  unfold margin
  linarith only [sq_nonneg (p-5000/12089),sq_nonneg (p-1/2)]

theorem opposite_anchor (hp : p ≤ 49/100) :
    1-(5000/7089)*(1-2*p)^2 ≤ margin := by
  unfold margin
  linarith only [hp,sq_nonneg (p-49/100)]

theorem same_anchor : (1:ℝ)-5000/7089 ≤ margin := by
  norm_num [margin]

theorem crossed_anchor (p : ℝ) :
    p+(1-p)*169/100-5000/7089*(p^2+169/100*(1-p)^2) ≤ margin := by
  unfold margin
  linarith only [sq_nonneg (p-2/5),sq_nonneg (p-1/2)]

theorem bf_parameters :
    (1-49/100:ℝ)*(139/50) = 7089/5000 ∧
    (27/50:ℝ)*(109/50)+(23/50)*(139/50) = 307/125 ∧
    (169/100:ℝ)*(1-20/49)-1/1000000 > 1+1/1000000 ∧
    (1607/1600:ℝ) > 1+2/1000000 ∧ (469/450:ℝ) > 1+2/1000000 := by
  norm_num

theorem strict_actual_gap (hk : 0 < K) (hr : 0 < R) (hu : R ≤ K/10000)
    (hb : (1-1/1000000)*K ≤ B) (hd : D ≤ 4999/5000*K)
    (he : E ≤ max B (D+(139/50-1)*R)-(307/125-1)*R)
    (hg : B-(49/20-1)*R ≤ G) :
    E ≤ B-182/125*R ∧ E < G ∧ 3/500*R ≤ G-E := by
  rw [max_eq_left (by linarith only [hk,hu,hb,hd] : D+(139/50-1)*R ≤ B)] at he
  exact ⟨by linarith only [he],by linarith only [he,hg,hr],by linarith only [he,hg]⟩

end
end RateChecks.Leader
