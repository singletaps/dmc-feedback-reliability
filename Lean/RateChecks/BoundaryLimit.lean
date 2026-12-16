module

public import RateChecks.HiddenRow

/-!
# The smoothing limit in DD

All finite estimates are explicit parameters. The projection of the
finite-game comparison to an exponent takes its sign from the log risk.
-/

@[expose] public section
namespace RateChecks.Boundary

open Filter Topology Real

variable {f g e F G : ℕ → ℝ} {A B b x y r u w d v s t : ℝ}

theorem smoothing_limit (hb : ∀ k, g k ≤ B)
    (he : Tendsto e atTop (𝓝 0))
    (hl : ∀ k, ∀ t > (0 : ℝ), ∀ᶠ n in atTop, g k-t ≤ f n)
    (hu : ∀ k, ∀ t > (0 : ℝ), ∀ᶠ n in atTop, f n ≤ g k+e k+t) :
    Tendsto f atTop (𝓝 (⨆ k, g k)) ∧ (∀ k, (⨆ j, g j) ≤ g k+e k) := by
  have hx : BddAbove (Set.range g) := by
    refine ⟨B,?_⟩
    rintro _ ⟨k,rfl⟩
    exact hb k
  have h : Tendsto f atTop (𝓝 (⨆ k, g k)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨k,hk⟩ : ∃ k, a < g k := by
        by_contra! h'
        exact not_le_of_gt ha (ciSup_le h')
      filter_upwards [hl k ((g k-a)/2) (by linarith)] with n hn
      linarith
    · intro a ha
      let t := (a-iSup g)/3
      have ht : 0 < t := by unfold t; linarith
      obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds ht)).exists
      change e k < t at hk
      have hm := le_ciSup hx k
      filter_upwards [hu k t ht] with n hn
      unfold t at hk hn
      linarith
  refine ⟨h,fun k => ?_⟩
  by_contra! hbad
  let t := (iSup g-(g k+e k))/3
  have ht : 0 < t := by unfold t; linarith
  have hs : g k+e k+t < iSup g := by unfold t; linarith
  obtain ⟨n,hn,hn'⟩ := ((hu k t ht).and (h.eventually (lt_mem_nhds hs))).exists
  exact not_lt_of_ge hn hn'

theorem game_to_rate (hv : r-v ≤ x+d) (hc : v ≤ u+b) (hu : y = r-u) :
    y ≤ x+d+b := by
  linarith

theorem record_growth (hc : b ≤ 2*A) (ha : 10000 ≤ A) (hn : x ≤ 5000*b*A^18) :
    x ≤ A^20 := by
  have hp : 0 ≤ A := by linarith
  linarith only [hn,mul_le_mul_of_nonneg_right hc (show 0 ≤ A^18 by positivity),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ A^19 by positivity)]

theorem active_boundary (hv : -A-1 ≤ x+t) (hh : t ≤ B)
    (hx : x ≤ -5*s+r) (hc : A+1+B+r < 5*s) :
    False := by
  linarith

theorem cap_budget (hh : v ≤ w+A) (he : x ≤ y+u)
    (hm : w+y ≤ B) : v+x ≤ B+A+u := by
  linarith

theorem row_lower (hw : 0 < w)
    (h : w ≤ u) (hd : u-v ≤ d) (hn : 0 ≤ d) :
    (1-d/w)*u ≤ v := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hn,mul_le_mul_of_nonneg_right hd hw.le]

theorem delay_squeeze (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 x))
    (hl : ∀ᶠ n in atTop, f n ≤ F n) (hu : ∀ᶠ n in atTop, F n ≤ g n) :
    Tendsto F atTop (𝓝 x) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hg hl hu

end RateChecks.Boundary
