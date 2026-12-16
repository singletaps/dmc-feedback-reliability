module

public import RateChecks.EndpointJump

/-!
# The clipped scalar support transform of CU

The function f encodes the mean log power at prices at least one.
The analytic supporting-line condition is supplied explicitly.
-/

@[expose] public section
namespace RateChecks.Records
noncomputable section

open Set

variable {f : ℝ → ℝ} {a b c t q z L R T : ℝ}

def priceSet (f : ℝ → ℝ) (b : ℝ) : Set ℝ :=
  insert 0 ((fun u => f u+u*b) '' Ici 1)

def gain (f : ℝ → ℝ) (b : ℝ) := sInf (priceSet f b)

theorem price_floor (hL : 0 ≤ L) (hf : ∀ u ≥ 1, -L ≤ f u) (hb : 0 ≤ b) :
    ∀ z ∈ priceSet f b, -L ≤ z := by
  rintro _ (rfl | ⟨u,hu,rfl⟩)
  · linarith
  · exact (hf u hu).trans (le_add_of_nonneg_right
      (mul_nonneg (zero_le_one.trans hu) hb))

theorem gain_bounds (hL : 0 ≤ L) (hf : ∀ u ≥ 1, -L ≤ f u) (hb : 0 ≤ b) :
    -L ≤ gain f b ∧ gain f b ≤ 0 := by
  have hz : (0 : ℝ) ∈ priceSet f b := mem_insert _ _
  have hp := price_floor hL hf hb
  exact ⟨le_csInf ⟨_,hz⟩ hp,csInf_le ⟨-L,hp⟩ hz⟩

theorem gain_test (hL : 0 ≤ L) (hf : ∀ u ≥ 1, -L ≤ f u) (hb : 0 ≤ b)
    (hq : 1 ≤ q) : gain f b-q*b ≤ f q := by
  rw [sub_le_iff_le_add]
  have hp := price_floor hL hf hb
  exact csInf_le ⟨-L,hp⟩ (Or.inr ⟨q,hq,rfl⟩)

theorem gain_lower (hz : z ≤ 0) (hs : ∀ u ≥ 1, z ≤ f u+u*b) :
    z ≤ gain f b := by
  refine le_csInf ⟨0,mem_insert _ _⟩ ?_
  rintro _ (rfl | ⟨u,hu,rfl⟩)
  · exact hz
  · exact hs u hu

theorem gain_support (hL : 0 ≤ L) (hf : ∀ u ≥ 1, -L ≤ f u) (hb : 0 ≤ b)
    (hq : 1 ≤ q) (hz : f q+q*b ≤ 0)
    (hs : ∀ u ≥ 1, f q-b*(u-q) ≤ f u) :
    gain f b-q*b = f q := by
  apply le_antisymm (gain_test hL hf hb hq)
  have hh : f q+q*b ≤ gain f b := by
    apply gain_lower hz
    intro u hu
    linarith only [hs u hu]
  linarith only [hh]

theorem gain_dual (hL : 0 ≤ L) (hf : ∀ u ≥ 1, -L ≤ f u)
    (hq : 1 ≤ q) (hb : b ∈ Icc 0 L) (hz : f q+q*b ≤ 0)
    (hs : ∀ u ≥ 1, f q-b*(u-q) ≤ f u) :
    IsGreatest ((fun v => gain f v-q*v) '' Icc 0 L) (f q) := by
  refine ⟨⟨b,hb,gain_support hL hf hb.1 hq hz hs⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact gain_test hL hf hv.1 hq

theorem gain_mono (hL : 0 ≤ L) (hf : ∀ u ≥ 1, -L ≤ f u) (ha : 0 ≤ a)
    (hab : a ≤ b) : gain f a ≤ gain f b := by
  apply gain_lower (gain_bounds hL hf ha).2
  intro u hu
  exact (sub_le_iff_le_add.mp (gain_test hL hf ha hu)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hab (zero_le_one.trans hu)) _)

theorem gain_concave {g : ℝ → ℝ} (hL : 0 ≤ L)
    (hf : ∀ u ≥ 1, -L ≤ f u) (hg : ∀ u ≥ 1, -L ≤ g u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Icc 0 1) :
    t*gain f a+(1-t)*gain g b ≤
      gain (fun u => t*f u+(1-t)*g u) (t*a+(1-t)*b) := by
  have h₁ := ht.1
  have h₂ := sub_nonneg.mpr ht.2
  apply gain_lower
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₁ (gain_bounds hL hf ha).2)
      (mul_nonpos_of_nonneg_of_nonpos h₂ (gain_bounds hL hg hb).2)
  intro u hu
  linarith only [mul_le_mul_of_nonneg_left (gain_test hL hf ha hu) h₁,
    mul_le_mul_of_nonneg_left (gain_test hL hg hb hu) h₂]

theorem gain_modulus (hL : 0 ≤ L) (hf : ∀ u ≥ 1, -L ≤ f u)
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : 1 ≤ T) (hc : 0 ≤ c)
    (hh : ∀ u ≥ T, f T ≤ f u+c) :
    gain f b-gain f a ≤ T*(b-a)+c := by
  have hb := ha.trans hab
  have h₀ : 0 ≤ T*(b-a) := mul_nonneg (zero_le_one.trans ht) (sub_nonneg.mpr hab)
  rw [sub_le_comm]
  apply gain_lower (by linarith only [(gain_bounds hL hf hb).2,h₀,hc])
  intro u hu
  rcases le_total u T with h | h
  · linarith only [gain_test hL hf hb hu,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hab),hc]
  · linarith only [gain_test hL hf hb ht,hh u h,mul_le_mul_of_nonneg_right h ha]

end
end RateChecks.Records
