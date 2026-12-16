module

public import RateChecks.BlockDual

/-!
# A quantitative doubling argument for the reliability limit

The input estimate is required only for lengths in the same factor-two
window. It can be applied to arbitrary sequences with that estimate.
-/

@[expose] public section
namespace RateChecks.Scale

open Filter Topology

variable {F G D : ℕ → ℝ} {N : ℕ} {r x : ℝ}

theorem extend_window {n m : ℕ} (hr : r < 1) (hd : ∀ k ≥ N, 0 ≤ D k)
    (hs : ∀ k ≥ N, D (2*k) ≤ r*D k)
    (hl : ∀ i ≥ N, ∀ j ≥ i, j ≤ 2*i → |F i-F j| ≤ D i)
    (hn : N ≤ n) (hp : 0 < n) (hm : n ≤ m) :
    |F n-F m| ≤ D n/(1-r) := by
  have den : 0 < 1-r := sub_pos.mpr hr
  by_cases h : m ≤ 2*n
  · apply le_trans (hl n hn m hm h)
    rw [le_div_iff₀ den]
    linarith only [(hd (2*n) (by omega)).trans (hs n hn)]
  have h₂ : |F (2*n)-F m| ≤ D (2*n)/(1-r) :=
    extend_window (n := 2*n) (m := m) hr hd hs hl (by omega) (by omega) (by omega)
  have h₁ := hl n hn (2*n) (by omega) le_rfl
  calc
    _ ≤ |F n-F (2*n)|+|F (2*n)-F m| := abs_sub_le _ _ _
    _ ≤ D n + D (2*n)/(1-r) := add_le_add h₁ h₂
    _ ≤ D n/(1-r) := by
      rw [← le_sub_iff_add_le',div_le_iff₀ den,sub_mul,div_mul_cancel₀ _ den.ne']
      linarith only [hs n hn]
termination_by m-n
decreasing_by omega

theorem limit_with_bound (hr : r < 1) (hd : ∀ k ≥ N, 0 ≤ D k)
    (hs : ∀ k ≥ N, D (2*k) ≤ r*D k)
    (hl : ∀ i ≥ N, ∀ j ≥ i, j ≤ 2*i → |F i-F j| ≤ D i)
    (ht : Tendsto D atTop (𝓝 0)) :
    ∃ v : ℝ, Tendsto F atTop (𝓝 v) ∧
      ∀ i ≥ N, 0 < i → |F i-v| ≤ D i/(1-r) := by
  have hzero : Tendsto (fun i => D i/(1-r)) atTop (𝓝 0) := by
    simpa using ht.div_const (1-r)
  have hc : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro e he
    obtain ⟨j,hj⟩ := eventually_atTop.1 (hzero.eventually (gt_mem_nhds he))
    refine ⟨max (N+1) j,?_⟩
    intro n hn m hm
    rw [Real.dist_eq]
    rcases le_total n m with h | h
    · exact lt_of_le_of_lt (extend_window hr hd hs hl (by omega) (by omega) h)
        (hj n (by omega))
    · rw [abs_sub_comm]
      exact lt_of_le_of_lt (extend_window hr hd hs hl (by omega) (by omega) h)
        (hj m (by omega))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,hv,?_⟩
  intro n hn hp
  apply le_of_tendsto (tendsto_const_nhds.sub hv).abs
  filter_upwards [eventually_ge_atTop n] with m hm
  exact extend_window hr hd hs hl hn hp hm

theorem same_limit (hf : Tendsto F atTop (𝓝 x))
    (hd : Tendsto D atTop (𝓝 0))
    (hb : ∀ᶠ i in atTop, |G i-F i| ≤ D i) :
    Tendsto G atTop (𝓝 x) := by
  have h₁ : ∀ᶠ i in atTop, F i-D i ≤ G i := by
    filter_upwards [hb] with i hi
    linarith only [(abs_le.mp hi).1]
  have h₂ : ∀ᶠ i in atTop, G i ≤ F i+D i := by
    filter_upwards [hb] with i hi
    linarith only [(abs_le.mp hi).2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hf.sub hd) (by simpa using hf.add hd) h₁ h₂

theorem expurgated_bound {a b c e d : ℝ} (ha : |a-x| ≤ e) (hb : |b-x| ≤ e)
    (h₁ : b-d ≤ c) (h₂ : c ≤ a) (hd : 0 ≤ d) : |c-x| ≤ e+d := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

end RateChecks.Scale
