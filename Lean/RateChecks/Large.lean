module

public import RateChecks.Moments

/-! # The scalar bound for six or more labels -/

@[expose] public section
namespace RateChecks

private lemma ends {a : ℝ} (ha : 0 < a) (hh : a ≤ 1/6) :
    0 ≤ 1-6*a+4*a^2-(1-2*a+2*a^2)*4*(1-2*a)/27 ∧
    0 ≤ 1-5*a+2*a^2-(1-2*a+2*a^2)*16*(1-2*a)*(1-a)^2/27 := by
  let x := 1/6-a
  have hx : 0 ≤ x := sub_nonneg.mpr hh
  have hl : x ≤ 1/6 := by unfold x; linarith
  have bound (n : ℕ) : x^(n+1) ≤ x^n/6 := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hl (pow_nonneg hx n)]
  rw [show a = 1/6-x by unfold x; ring]
  constructor
  · linarith only [bound 2, hx, sq_nonneg x]
  · linarith only [bound 4, bound 3, bound 2, bound 1, hx]

private lemma concave {l r x c b : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (ht : l < r) (hc : 0 ≤ c) (ha : 0 ≤ b+l-c*l^2) (hb : 0 ≤ b+r-c*r^2) :
    0 ≤ b+x-c*x^2 := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ht)
  linarith only [mul_nonneg (sub_nonneg.mpr hr) ha, mul_nonneg (sub_nonneg.mpr hl) hb,
    mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hl))
      (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ht.le))]

theorem scalar_large {a K t q : ℝ} (hK : 6 ≤ K) (ha : K*a = 1) (ha0 : 0 < a)
    (hl : a ≤ q) (hqt : q ≤ t) (hcap : t ≤ 2*a*(1-a)) :
    0 ≤ 1-3*a-2*t+q-(1-t)*(4/27*K*(K-2))*q^2 := by
  let T := 2*a*(1-a)
  let c := 4/27*K*(K-2)
  have hh : a ≤ 1/6 := by nlinarith
  have hT : a < T := by unfold T; nlinarith
  have hT1 : T ≤ 1 := by unfold T; nlinarith
  have hc : 0 ≤ c := by
    unfold c
    have : 0 ≤ K-2 := by linarith
    positivity
  have ha' : c*a^2 = 4*(1-2*a)/27 := by
    unfold c
    linarith only [congrArg (· * a) ha, congrArg (· ^ 2) ha]
  have he : c*T^2 = 16*(1-2*a)*(1-a)^2/27 := by
    unfold T
    linarith only [congrArg (· * (4*(1-a)^2)) ha']
  obtain ⟨h1,h2⟩ := ends ha0 hh
  have endsL : 0 ≤ 1-3*a-2*T+a-(1-T)*c*a^2 := by
    rw [mul_assoc (1-T), ha']
    unfold T
    linarith only [h1]
  have endsR : 0 ≤ 1-3*a-2*T+T-(1-T)*c*T^2 := by
    rw [mul_assoc (1-T), he]
    unfold T
    linarith only [h2]
  have hm := concave hl (hqt.trans hcap) hT
    (mul_nonneg (sub_nonneg.mpr hT1) hc) endsL endsR
  have hcq : c*q^2 ≤ 2 := by
    have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha0.le.trans hl)
      (show q ≤ T from hqt.trans hcap) 2) hc
    rw [he] at hle
    have hh' : (1-a)^2 ≤ 1 := by nlinarith
    linarith only [hle, hh', mul_nonneg ha0.le (sq_nonneg (1-a))]
  change 0 ≤ 1-3*a-2*t+q-(1-t)*c*q^2
  linarith only [hm, mul_nonneg (sub_nonneg.mpr (show t ≤ T from hcap))
    (sub_nonneg.mpr hcq)]

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
variable {p : I → ℝ} {a : ℝ} {k : I}

theorem large (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (hk : ∀ i, p i ≤ p k) (ha : Fintype.card I * a = 1) (ha0 : 0 < a)
    (hK : 6 ≤ Fintype.card I) (hcap : p k ≤ 2*a*(1-a)) :
    a*(1-a) ≤ moment p - 2 * (∑ i, p i ^ 3) + (moment p)^2 - (1-p k) * loss p := by
  have hq := moment_ge h ha
  have hs := scalar_large (by exact_mod_cast hK : 6 ≤ (Fintype.card I:ℝ)) ha ha0 hq
    (q_le hp h hk) hcap
  have ht : p k ≤ 1 := by
    simpa only [h] using single_le_sum (f := p) (fun x _ => hp x) (mem_univ k)
  rw [moment_id h ha]
  linarith only [third_le h hk ha, mul_nonneg hs (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_left (cost_bound hp h hk ha ha0 (by omega)) (sub_nonneg.mpr ht)]

end RateChecks
