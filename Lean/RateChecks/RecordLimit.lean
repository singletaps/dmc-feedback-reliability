module

public import RateChecks.EndpointJump

/-!
# Ordered limits of finite record games

Indices start at zero. A time index d denotes d+1 intervals. A capacity
index k denotes k+1 records. No coding estimate is assumed uniform in k.
-/

@[expose] public section
namespace RateChecks.Records

open Filter Topology

variable {U a e : ℕ → ℝ} {V : ℕ → ℕ → ℝ} {L R B : ℝ}

/-- The asymptotic refinement inequality implies an actual inner limit. -/
theorem mesh_value (hb : ∀ n, B ≤ a n+e n)
    (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ d, ∀ t > (0 : ℝ), ∀ᶠ n in atTop, a n ≤ a d+e d+t) :
    Tendsto a atTop (𝓝 (⨅ d, a d+e d)) := by
  have hx : BddBelow (Set.range (fun n => a n+e n)) := by
    refine ⟨B,?_⟩
    rintro _ ⟨n,rfl⟩
    exact hb n
  apply tendsto_order.mpr
  constructor
  · intro x h
    filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr h))] with n hn
    have hu := ciInf_le hx n
    change e n < (⨅ d, a d+e d)-x at hn
    linarith
  · intro y h
    obtain ⟨d,hd⟩ : ∃ d, a d+e d < y := by
      by_contra! h'
      exact not_le_of_gt h (le_ciInf h')
    filter_upwards [hr d ((y-(a d+e d))/2) (by linarith)] with i hi
    linarith

/-- Fixed-capacity converses with arbitrarily small slack can be used
before the capacity in the coding bound is chosen. -/
theorem ordered_value {v : ℕ → ℝ}
    (hb : ∀ k, v k ≤ B)
    (hc : ∀ k, Tendsto (V k) atTop (𝓝 (v k)))
    (hl : ∀ k, ∀ t > (0 : ℝ), ∀ᶠ n in atTop, v k-t ≤ U n)
    (hu : ∀ t > (0 : ℝ), ∃ k, ∀ᶠ n in atTop, U n ≤ V k n+t) :
    Tendsto U atTop (𝓝 (⨆ k, v k)) := by
  have hx : BddAbove (Set.range v) := by
    refine ⟨B,?_⟩
    rintro _ ⟨n,rfl⟩
    exact hb n
  apply tendsto_order.mpr
  constructor
  · intro x h
    obtain ⟨k,hk⟩ : ∃ k, x < v k := by
      by_contra! h'
      exact not_le_of_gt h (ciSup_le h')
    filter_upwards [hl k ((v k-x)/2) (by linarith)] with n hn
    linarith
  · intro y h
    let t := (y-iSup v)/3
    have hp : 0 < t := by unfold t; linarith
    obtain ⟨k,hk⟩ := hu t hp
    have hm := le_ciSup hx k
    filter_upwards [hk,(hc k).eventually (gt_mem_nhds
      (show v k < v k+t by linarith))] with n hn hn'
    change V k n < v k+t at hn'
    unfold t at hn hn'
    linarith

/-- The two finite-mesh comparison estimates imply the CT formula.
Both comparisons are explicit hypotheses, not kernel proofs about codes. -/
theorem record_formula {rates : ℕ → ℝ}
    (hR : Tendsto rates atTop (𝓝 R)) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ k d, L ≤ V k d+e d) (ht : ∀ k d, V k d ≤ B)
    (hr : ∀ k d, ∀ t > (0 : ℝ), ∀ᶠ n in atTop, V k n ≤ V k d+e d+t)
    (cv : ∀ t > (0 : ℝ), ∃ k, ∀ᶠ n in atTop, U n ≤ V k n+t)
    (cw : ∀ k, ∀ t > (0 : ℝ),
      ∀ᶠ d in atTop, ∀ᶠ n in atTop, V k d ≤ U n+t) :
    Tendsto (fun n => rates n-U n) atTop
      (𝓝 (R-(⨆ k, ⨅ d, V k d+e d))) := by
  let v := fun k => ⨅ d, V k d+e d
  have hv (k) : Tendsto (V k) atTop (𝓝 (v k)) := mesh_value (hb k) he (hr k)
  have hu (k) : v k ≤ B :=
    le_of_tendsto (hv k) (Eventually.of_forall (ht k))
  have hl (k) (t : ℝ) (hp : 0 < t) : ∀ᶠ n in atTop, v k-t ≤ U n := by
    have hs : v k-t/2 < v k := by linarith
    obtain ⟨d,hd,hn⟩ := (((hv k).eventually (lt_mem_nhds hs)).and
      (cw k (t/2) (by linarith))).exists
    change v k-t/2 < V k d at hd
    filter_upwards [hn] with n hh
    linarith
  exact hR.sub (ordered_value hu hv hl cv)

/-- Exchanging the capacity and time optimizations loses the exponent
when the large-capacity bound and the common pure-row bound hold. -/
theorem reverse_order (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ d k, V k d ≤ R)
    (hl : ∀ d, ∃ k, R-e d ≤ V k d) :
    (⨅ d, ⨆ k, V k d+e d) = R := by
  have h₁ (d) : (⨆ k, V k d+e d) ≤ R+e d :=
    ciSup_le fun k => add_le_add_left (hu d k) _
  have h₂ (d) : R ≤ (⨆ k, V k d+e d) := by
    have hx : BddAbove (Set.range (fun k => V k d+e d)) := by
      refine ⟨R+e d,?_⟩
      rintro _ ⟨k,rfl⟩
      exact add_le_add_left (hu d k) _
    obtain ⟨k,hk⟩ := hl d
    exact (sub_le_iff_le_add.mp hk).trans (le_ciSup hx k)
  refine le_antisymm ?_ (le_ciInf h₂)
  have hx : BddBelow (Set.range (fun d => ⨆ k, V k d+e d)) := by
    refine ⟨R,?_⟩
    rintro _ ⟨d,rfl⟩
    exact h₂ d
  have ht : Tendsto (fun d => R+e d) atTop (𝓝 R) := by
    simpa using tendsto_const_nhds.add (a := R) he
  apply ge_of_tendsto ht
  exact Eventually.of_forall fun d => (ciInf_le hx d).trans (h₁ d)

end RateChecks.Records
