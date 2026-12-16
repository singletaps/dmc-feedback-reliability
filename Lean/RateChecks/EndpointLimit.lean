module

public import RateChecks.EndpointEnergy

/-!
# From uniform finite allocation bounds to the two ordinary limits
-/

@[expose] public section
namespace RateChecks.Endpoint

open Filter Topology Finset

variable {a u v s r w k l p q g e b d x B C : ℝ}

theorem stock_expansion (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : v ≤ a+u)
    (hv' : v ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1-r)*(1+2*u)*v+3*u ≤ a-r*a+6*u ∧ a-r*a ≤ a := by
  constructor
  · have ht : (1+2*u)*v ≤ a+3*u := by
      linarith only [hv,mul_le_mul_of_nonneg_left hv' hu]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hr'),mul_nonneg hr hu]
  · linarith only [mul_nonneg hr ha]

theorem initial_slack (hs : 0 < s) (hs' : s ≤ a)
    (hw : 0 < w) (hu : u < w*s/100) (he : x ≤ a-w*a+6*u) :
    x < a := by
  linarith only [he,hu,mul_pos hw hs,mul_le_mul_of_nonneg_left hs' hw.le]

theorem after_jump_slack (hl : 0 < l) (hs : 0 < s) (hs' : s ≤ a)
    (hk : 1 ≤ k) (hw : 0 < w) (hc : k*w < l*s/100)
    (hu : u < w/100) (he : x ≤ a-l*a+2*k*w+6*u) : x < a := by
  linarith only [he,hu,hc,mul_le_mul_of_nonneg_left hs' hl.le,
    mul_le_mul_of_nonneg_right hk hw.le,mul_pos hl hs]

theorem last_jump_slack (hl : l ≤ 1) (hs : 0 < s) (hs' : s ≤ a)
    (hk : 1 ≤ k) (hw : 0 < w) (hc : k*w < l*s/100)
    (hu : u < w/100) (he : x ≤ s/4+2*k*w+3*u) : x < a := by
  linarith only [he,hu,hc,hs',hs,mul_le_mul_of_nonneg_right hl hs.le,
    mul_le_mul_of_nonneg_right hk hw.le]

theorem prefix_margin (he : 0 ≤ e) (h : x+r*p < b)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hp : B ≤ p+e)
    (hd : d ≤ 4*(e/10)) (hg : g ≤ e) :
    x+d+g+r*(B+e) < b+4*e := by
  linarith only [h,he,hd,hg,mul_le_mul_of_nonneg_left hp hr,
    mul_le_mul_of_nonneg_right hr' he]

theorem suffix_margin (he : 0 ≤ e) (hx : g-2*e ≤ x) (hg : a-g ≤ e)
    (hr : r ≤ 1) (hb : b ≤ a+r*B) :
    b-4*e ≤ x+r*(B-e) := by
  linarith only [hx,hg,hb,mul_le_mul_of_nonneg_right hr he]

theorem endpoint_limits (f F P err : ℕ → ℝ)
    (hc : ∀ j, P j-err j ≤ C) (he : Tendsto err atTop (𝓝 0))
    (ho : ∀ n, f n ≤ F n)
    (hl : ∀ j, ∀ t > (0 : ℝ), ∀ᶠ n in atTop, P j-err j-t ≤ f n)
    (hu : ∀ j, ∀ t > (0 : ℝ), ∀ᶠ n in atTop, F n ≤ P j+err j+t) :
    ∃ V : ℝ, Tendsto f atTop (𝓝 V) ∧ Tendsto F atTop (𝓝 V) ∧
      Tendsto P atTop (𝓝 V) ∧ ∀ j, |P j-V| ≤ err j := by
  let g := fun j => P j-err j
  have h₀ : Tendsto (fun j => err j+err j) atTop (𝓝 0) := by
    simpa using he.add he
  have hu' (j : ℕ) (t : ℝ) (ht : 0 < t) :
      ∀ᶠ n in atTop, F n ≤ g j+(err j+err j)+t := by
    filter_upwards [hu j t ht] with n h
    unfold g
    linarith
  have hl' (j : ℕ) (t : ℝ) (ht : 0 < t) :
      ∀ᶠ n in atTop, g j-t ≤ F n := by
    filter_upwards [hl j t ht] with n h using h.trans (ho n)
  have hm (j : ℕ) (t : ℝ) (ht : 0 < t) :
      ∀ᶠ n in atTop, f n ≤ g j+(err j+err j)+t := by
    filter_upwards [hu' j t ht] with n h using (ho n).trans h
  have hx : BddAbove (Set.range g) := by
    refine ⟨C,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hc i
  obtain ⟨hF,hb⟩ := Boundary.smoothing_limit (g := g) hc h₀ hl' hu'
  have hf := (Boundary.smoothing_limit (g := g) hc h₀ hl hm).1
  refine ⟨iSup g,hf,hF,?_,?_⟩
  · have hv := tendsto_const_nhds (α := ℕ) (x := iSup g) (f := atTop)
    have hlo : Tendsto (fun j => iSup g-err j) atTop (𝓝 (iSup g)) := by
      simpa using hv.sub he
    have hhi : Tendsto (fun j => iSup g+err j) atTop (𝓝 (iSup g)) := by
      simpa using hv.add he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    · intro i
      dsimp
      have h := hb i
      unfold g at *
      linarith
    · intro i
      dsimp
      have h := le_ciSup hx i
      unfold g at *
      linarith
  · intro i
    have h := hb i
    have h' := le_ciSup hx i
    apply abs_le.mpr
    unfold g at *
    constructor <;> linarith

end RateChecks.Endpoint
