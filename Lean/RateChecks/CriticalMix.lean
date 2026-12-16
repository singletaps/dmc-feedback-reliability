module

public import RateChecks.HiddenRow

/-!
# Population and reserve identities at the support threshold

Input load factors include the support value kappa, so a tight column
has normalized load one.
-/

@[expose] public section
namespace RateChecks.Boundary

open Real Finset

variable {c a b A e h r s t u v p q k x y z l d δ γ F J : ℝ}

theorem blend_visible (hu : u = 1) (hv : v = 1) :
    c*v+(s-c)*u = s := by
  rw [hu,hv]
  ring

theorem blend_invisible (hu : u ≤ 1) (hc : 0 ≤ c) (hs : c ≤ s)
    (hv : v ≤ 1-t) :
    c*v+(s-c)*u ≤ s-c*t := by
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left hv hc]

theorem blend_worst (hu : 1 ≤ u) (hs : s ≤ 1+δ)
    (hb : c*v+(1+δ-c)*u ≤ 1+δ-t) :
    c*v+(s-c)*u ≤ s-t := by
  linarith only [hb,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu)]

theorem spare_mix (hk : 0 < k) (ht : 1-1/k ≤ a)
    (hu : u ≤ 1) (ha : a ≤ 1) : k*((1-a)*u) ≤ 1 := by
  have hs : 1-a ≤ 1/k := by linarith
  rw [le_div_iff₀ hk] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha)) hk.le]

theorem active_room (hc : c = a-4*δ) (hs : a-2*δ < s)
    (hl : l ≤ c+δ) : δ < s-l := by
  linarith

theorem reserve_scalar (s z g k u : ℝ) :
    (s+g*z*(k*u-1))+z*(1+g*(1-k*u)) = s+z := by ring

theorem reserve_sum {ι : Type} [Fintype ι] (z q : ι → ℝ)
    (hs : t ≤ s+γ*(∑ i, z i*(q i-1))+e) :
    t+(∑ i, z i*(1+γ*(1-q i))) ≤ s+(∑ i, z i)+e := by
  have h (i) : z i*(1+γ*(1-q i)) = z i-γ*(z i*(q i-1)) := by ring
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum]
  linarith only [hs]

theorem exceptional_count (hd : 0 < d) (he : e ≤ 1)
    (hp : 0 ≤ t) (hm : d*J+t ≤ 1+δ+e) :
    J ≤ (2+δ)/d := by
  rw [le_div_iff₀ hd]
  linarith

theorem propagation_ratio (hd : 0 < δ) (he : 0 ≤ e) (hb : 0 < b)
    (ht : δ ≤ t) (hs : F*b ≤ t+4*e) :
    F ≤ (t/b)*(1+4*e/δ) := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht he,mul_le_mul_of_nonneg_right hs hd.le]

theorem stock_bound {a b : ℕ → ℝ} (n : ℕ)
    (hs : ∀ i < n, a (i+1)+b (i+1) ≤ a i+b i+e) :
    a n+b n ≤ a 0+b 0+n*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    linarith only [hs n (by omega),ih (fun i hi => hs i (by omega))]

theorem critical_closure {B : ℝ} (hl : B ≤ r) (hu : r ≤ max B x)
    (hx : x ≤ B) : r = B := by
  exact le_antisymm (hu.trans (max_le le_rfl hx)) hl

end RateChecks.Boundary
