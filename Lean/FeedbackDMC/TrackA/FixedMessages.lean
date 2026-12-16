module

public import FeedbackDMC.TrackA.LayersCY

/-!
# The operational fixed-message theorem (P) and its link to CY

For a strictly positive channel, identify the limit of the fixed-message game in CY
with the optimum for actual causal codes. The finite-length bound is P (2) in
G20, 一般正信道的零速率指数.md. The smooth comparison below specializes the proof
of `A_msg_subdiv_diff` in LayersCY to the stochastic operator on one side.
-/

@[expose] public section
namespace FeedbackDMC.TrackA
open Finset BigOperators Filter Topology

section
variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
variable (W : DMC X Y) {m n : ℕ}

private lemma prob_local_mono (hp : W.IsStrictlyPositive) (hn : 0 < n)
    {f g : (Fin m → ℝ) → ℝ} (x : Fin m → ℝ)
    (hfg : ∀ u : Fin m → ℝ, (∀ i, -(1 / (n : ℝ)) * W.L ≤ u i ∧ u i ≤ 0) →
      f (x + u) ≤ g (x + u)) :
    T_n W n m f x ≤ T_n W n m g x := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold T_n
  rw [Finset.le_inf'_iff]
  intro a _
  refine (Finset.inf'_le _ (Finset.mem_univ a)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.log_le_log (Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty)
  refine Finset.sum_le_sum fun y _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hn'.le)
  apply hfg (fun i => Real.log (W.prob (a i) y) / (n : ℝ))
  intro i
  refine ⟨?_,div_nonpos_of_nonpos_of_nonneg (W.log_prob_le_zero _ _) hn'.le⟩
  rw [show -(1 / (n : ℝ)) * W.L = -W.L / (n : ℝ) by ring]
  exact div_le_div_of_nonneg_right (W.neg_L_le_log (hp _ _)) hn'.le

private lemma prob_lip (hp : W.IsStrictlyPositive) (hn : 0 < n)
    {f : (Fin m → ℝ) → ℝ} (hf : MsgLip m f) : MsgLip m (T_n W n m f) := by
  have oneWay (x y : Fin m → ℝ) (d : ℝ) (h : ∀ i, |x i - y i| ≤ d) :
      T_n W n m f x ≤ T_n W n m f y + d := by
    let g : (Fin m → ℝ) → ℝ := fun z => f (y + (z - x)) + d
    have heq : T_n W n m g x = T_n W n m (fun z => f z + d) y := by
      unfold T_n g
      congr 1
      funext a
      have hshift (b : Y) :
          y + ((fun i => x i + Real.log (W.prob (a i) b) / (n : ℝ)) - x) =
          (fun i => y i + Real.log (W.prob (a i) b) / (n : ℝ)) := by
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
      simp only [hshift]
    rw [← T_n_add_const W hn, ← heq]
    apply prob_local_mono W hp hn
    intro u _
    dsimp [g]
    rw [add_sub_cancel_left]
    have h' := hf (x + u) (y + u) d (by intro i; simpa using h i)
    linarith [(abs_le.mp h').2]
  intro x y d h
  have h' := oneWay y x d (fun i => by rw [abs_sub_comm]; exact h i)
  exact abs_le.mpr ⟨by linarith,by linarith [oneWay x y d h]⟩

private lemma prob_plane (hn : 0 < n)
    (p : Simplex (Fin m)) (x : Fin m → ℝ) (c : ℝ) :
    T_n W n m (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) x =
      (1 / (n : ℝ)) * H_pure W p + c := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [T_n_add_const W hn]
  congr 1
  let score := fun a : Fin m → X =>
    Real.log (∑ y : Y, Real.exp (∑ i : Fin m, p i * Real.log (W.prob (a i) y)))
  have term (a : Fin m → X) (y : Y) :
      (n : ℝ) * (∑ i, p i * (x i + Real.log (W.prob (a i) y) / (n : ℝ) - x i)) =
        ∑ i, p i * Real.log (W.prob (a i) y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_sub_cancel_left]
    field_simp
  unfold T_n
  simp only [term]
  change Finset.univ.inf' Finset.univ_nonempty (fun a => 1 / (n : ℝ) * score a) =
    1 / (n : ℝ) * ⨅ a, score a
  have hb : BddBelow (Set.range score) := (Set.finite_range _).bddBelow
  apply le_antisymm
  · rw [← div_le_iff₀' (show 0 < 1 / (n : ℝ) by positivity)]
    apply le_ciInf
    intro a
    rw [div_le_iff₀' (by positivity)]
    exact Finset.inf'_le _ (Finset.mem_univ a)
  · rw [Finset.le_inf'_iff]
    exact fun a _ => mul_le_mul_of_nonneg_left (ciInf_le hb a) (by positivity)

end


private lemma prob_subdiv_diff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} (hm : 2 ≤ m)
    {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) :
    |(T_n W D m)^[D] (msgSecondMax m) (fun _ => 0) - A_msg W m (k * D)| ≤ W.L * Real.sqrt (2 * Real.log (m : ℝ) / (D : ℝ)) := by
  have hm_pos : 0 < m := by omega
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let h : ℝ := 1 / (D : ℝ)
  let h' : ℝ := 1 / ((k * D : ℕ) : ℝ)
  have hh_nn : 0 ≤ h := by positivity
  have hh'_nn : 0 ≤ h' := by positivity
  have hkh' : (k : ℝ) * h' = h := by
    dsimp [h, h']; push_cast; field_simp [hkpos.ne', hDpos.ne']
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let F := T_n W D m
  let G : ((Fin m → ℝ) → ℝ) → (Fin m → ℝ) → ℝ := (S_msg W m h')^[k]
  have hA_G : A_msg W m (k * D) = G^[D] (msgSecondMax m) (fun _ => 0) := by
    unfold A_msg; dsimp [G, h']
    rw [← Function.iterate_mul]
  -- Core comparison for any `α > 0`: `|F^[D] g 0 - G^[D] g 0| ≤ α ln m + L^2 / (2 D α)`.
  have hbound_α : ∀ α : ℝ, 0 < α →
      |(T_n W D m)^[D] (msgSecondMax m) (fun _ => 0) - A_msg W m (k * D)| ≤ α * Real.log (m : ℝ) + W.L ^ 2 / (2 * (D : ℝ) * α) := by
    intro α hα
    let φ : (Fin m → ℝ) → ℝ := fun d => α * Real.log ((∑ i : Fin m, Real.exp (d i / α)) / (m : ℝ))
    let e : ℝ := (h * W.L) ^ 2 / (2 * α)
    have hstep_cmp : ∀ {F₁ F₂ : ((Fin m → ℝ) → ℝ) → (Fin m → ℝ) → ℝ},
        (∀ f g z, MsgLip m f → MsgLip m g →
          (∀ u, (∀ i, -h * W.L ≤ u i ∧ u i ≤ 0) → f (z + u) ≤ g (z + u)) → F₁ f z ≤ F₁ g z) →
        (∀ f g z, MsgLip m f → MsgLip m g →
          (∀ u, (∀ i, -h * W.L ≤ u i ∧ u i ≤ 0) → f (z + u) ≤ g (z + u)) → F₂ f z ≤ F₂ g z) →
        (∀ p x c, F₁ (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) x = h * H_pure W p + c) →
        (∀ p x c, F₂ (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) x = h * H_pure W p + c) →
        ∀ {f g : (Fin m → ℝ) → ℝ} {c : ℝ}, MsgLip m f → MsgLip m g →
          (∀ x y, f x - g y ≤ φ (x - y) + c) →
          ∀ x y, F₁ f x - F₂ g y ≤ φ (x - y) + (c + e) := by
      intro F₁ F₂ hM1 hM2 hP1 hP2 f g c hf hg hfg x y
      let d : Fin m → ℝ := x - y
      let Z := ∑ i : Fin m, Real.exp (d i / α)
      have hZ : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
      let p : Simplex (Fin m) :=
        { val := fun i => Real.exp (d i / α) / Z
          nonneg := fun i => div_nonneg (Real.exp_pos _).le hZ.le
          sum_eq_one := by rw [← Finset.sum_div, div_self hZ.ne'] }
      have hrem : ∀ u v : Fin m → ℝ,
          (∀ i, -h * W.L ≤ u i ∧ u i ≤ 0) → (∀ i, -h * W.L ≤ v i ∧ v i ≤ 0) →
          φ (d + u - v) ≤ φ d + (∑ i : Fin m, p i * u i) - (∑ i : Fin m, p i * v i) + e := by
        intro u v hu hv
        have htl := lse_taylor_upper α hα d (u - v) (M := h * W.L) (fun i => by
          rw [Pi.sub_apply, abs_le]
          constructor <;> linarith [(hu i).1, (hu i).2, (hv i).1, (hv i).2])
        dsimp only at htl
        have hphi_eq : ∀ w : Fin m → ℝ,
            φ w = α * Real.log (∑ i : Fin m, Real.exp (w i / α)) - α * Real.log (m : ℝ) := by
          intro w
          have hpos_w : 0 < ∑ i : Fin m, Real.exp (w i / α) :=
            Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
          dsimp [φ]
          rw [Real.log_div hpos_w.ne' (by positivity), mul_sub]
        have hlin : (∑ i : Fin m, p i * (u - v) i) =
            (∑ i : Fin m, p i * u i) - (∑ i : Fin m, p i * v i) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; simp [Pi.sub_apply, mul_sub]
        have hsum_eq : (∑ i : Fin m, Real.exp ((d + u - v) i / α)) =
            ∑ i : Fin m, Real.exp ((d i + (u - v) i) / α) := by
          apply Finset.sum_congr rfl; intro i _; congr 1; simp [Pi.add_apply, Pi.sub_apply]; ring
        rw [hphi_eq (d + u - v), hphi_eq d, hsum_eq]
        simp only [Pi.sub_apply] at htl
        dsimp [e, p, Z] at hlin ⊢
        linarith
      have haux : ∀ v : Fin m → ℝ, (∀ i, -h * W.L ≤ v i ∧ v i ≤ 0) →
          F₁ f x ≤ h * H_pure W p + (g (y + v) - (∑ i : Fin m, p i * v i) + φ d + (c + e)) := by
        intro v hv
        rw [← hP1 p x]
        apply hM1 f _ x hf (msgLip_affine p x _)
        intro u hu
        have h1 : (∑ i : Fin m, p i * ((x + u) i - x i)) = ∑ i : Fin m, p i * u i := by
          apply Finset.sum_congr rfl; intro i _; simp [Pi.add_apply]
        rw [h1]
        have hxy := hfg (x + u) (y + v)
        have hsub : (x + u) - (y + v) = d + u - v := by
          funext i; change (x i + u i) - (y i + v i) = (x i - y i) + u i - v i; ring
        rw [hsub] at hxy
        linarith [hrem u v hu hv]
      have hfinal : h * H_pure W p + (F₁ f x - h * H_pure W p - (φ d + (c + e))) ≤ F₂ g y := by
        rw [← hP2 p y]
        apply hM2 _ g y (msgLip_affine p y _) hg
        intro v hv
        have h1 : (∑ i : Fin m, p i * ((y + v) i - y i)) = ∑ i : Fin m, p i * v i := by
          apply Finset.sum_congr rfl; intro i _; simp [Pi.add_apply]
        rw [h1]
        linarith [haux v hv]
      linarith
    have hbase : ∀ x y : Fin m → ℝ, msgSecondMax m x - msgSecondMax m y ≤ φ (x - y) + α * Real.log (m : ℝ) := by
      intro x y
      have hmax : ∀ i : Fin m, (x - y) i ≤ φ (x - y) + α * Real.log (m : ℝ) := by
        intro i
        have hZ : 0 < ∑ j : Fin m, Real.exp ((x - y) j / α) :=
          Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
        have hle : Real.exp ((x - y) i / α) ≤ ∑ j : Fin m, Real.exp ((x - y) j / α) :=
          Finset.single_le_sum (f := fun j : Fin m => Real.exp ((x - y) j / α))
            (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
        have hlog := Real.log_le_log (Real.exp_pos _) hle
        rw [Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hα.le
        rw [mul_div_cancel₀ _ hα.ne'] at hmul
        change (x - y) i ≤ α * Real.log ((∑ j : Fin m, Real.exp ((x - y) j / α)) / (m : ℝ)) + α * Real.log (m : ℝ)
        rw [Real.log_div hZ.ne' (by positivity), mul_sub]
        linarith
      rw [sub_le_iff_le_add', msgSecondMax_le_iff hm]
      intro i j hne
      have hi := hmax i; have hj := hmax j
      simp only [Pi.sub_apply] at hi hj
      have hmin : min (x i) (x j) ≤ min (y i) (y j) + (φ (x - y) + α * Real.log (m : ℝ)) := by
        rw [← min_add_add_right]
        exact min_le_min (by linarith) (by linarith)
      linarith [le_msgSecondMax hm y hne]
    have hM_F : ∀ f g z, MsgLip m f → MsgLip m g →
        (∀ u, (∀ i, -h * W.L ≤ u i ∧ u i ≤ 0) → f (z + u) ≤ g (z + u)) → F f z ≤ F g z :=
      fun _ _ z _ _ hfg => prob_local_mono W hpos hD z hfg
    have hM_G : ∀ f g z, MsgLip m f → MsgLip m g →
        (∀ u, (∀ i, -h * W.L ≤ u i ∧ u i ≤ 0) → f (z + u) ≤ g (z + u)) → G f z ≤ G g z :=
      fun _ _ z hf hg hfg => S_msg_iter_local_mono W hpos hh'_nn k hf hg z (fun u hu => hfg u (by rwa [hkh'] at hu))
    have hP_F : ∀ p x c, F (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) x = h * H_pure W p + c :=
      fun p x c => prob_plane W hD p x c
    have hP_G : ∀ p x c, G (fun z => (∑ i : Fin m, p i * (z i - x i)) + c) x = h * H_pure W p + c := by
      intro p x c; dsimp [G]; rw [S_msg_iter_plane W hpos hh'_nn p k x c, hkh']
    have hLip_F : ∀ r, MsgLip m (F^[r] (msgSecondMax m)) := by
      intro r
      induction r with
      | zero => exact msgSecondMax_lip hm
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        exact prob_lip W hpos hD ih
    have hLip_G : ∀ r, MsgLip m (G^[r] (msgSecondMax m)) := by
      intro r; dsimp [G]; rw [← Function.iterate_mul]
      exact S_msg_iter_lip W hpos hh'_nn (msgSecondMax_lip hm) (k * r)
    have hiter1 : ∀ r x y, F^[r] (msgSecondMax m) x - G^[r] (msgSecondMax m) y ≤
        φ (x - y) + (α * Real.log (m : ℝ) + (r : ℝ) * e) := by
      intro r; induction r with
      | zero => intro x y; simpa using hbase x y
      | succ r ih =>
        intro x y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ]
        have h := hstep_cmp hM_F hM_G hP_F hP_G (hLip_F r) (hLip_G r) ih x y
        linarith
    have hiter2 : ∀ r x y, G^[r] (msgSecondMax m) x - F^[r] (msgSecondMax m) y ≤
        φ (x - y) + (α * Real.log (m : ℝ) + (r : ℝ) * e) := by
      intro r; induction r with
      | zero => intro x y; simpa using hbase x y
      | succ r ih =>
        intro x y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ]
        have h := hstep_cmp hM_G hM_F hP_G hP_F (hLip_G r) (hLip_F r) ih x y
        linarith
    have hφ0 : φ 0 = 0 := by
      dsimp [φ]
      have h1 : (∑ _i : Fin m, Real.exp ((0 : ℝ) / α)) = (m : ℝ) := by simp
      rw [h1, div_self (by positivity), Real.log_one, mul_zero]
    have hDe : (D : ℝ) * e = W.L ^ 2 / (2 * (D : ℝ) * α) := by
      dsimp [e, h]; field_simp [hDpos.ne', hα.ne']
    have h1 := hiter1 D (fun _ => 0) (fun _ => 0)
    have h2 := hiter2 D (fun _ => 0) (fun _ => 0)
    rw [sub_self, hφ0, zero_add, hDe] at h1 h2
    rw [hA_G, abs_le]
    exact ⟨by linarith, h1⟩
  rcases eq_or_lt_of_le W.L_nonneg with hL0 | hLpos
  · rw [← hL0, zero_mul]
    by_contra hlt
    push Not at hlt
    set δ := |(T_n W D m)^[D] (msgSecondMax m) (fun _ => 0) - A_msg W m (k * D)|
    have hα := hbound_α (δ / (2 * Real.log (m : ℝ))) (by positivity)
    rw [← hL0] at hα
    have hcancel : δ / (2 * Real.log (m : ℝ)) * Real.log (m : ℝ) = δ / 2 := by
      field_simp [hlogm_pos.ne']
    rw [hcancel] at hα
    norm_num at hα
    linarith
  · let α : ℝ := W.L / Real.sqrt (2 * (D : ℝ) * Real.log (m : ℝ))
    have hsq_pos : 0 < Real.sqrt (2 * (D : ℝ) * Real.log (m : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hα : 0 < α := div_pos hLpos hsq_pos
    have h := hbound_α α hα
    have hEq : α * Real.log (m : ℝ) + W.L ^ 2 / (2 * (D : ℝ) * α) =
        W.L * Real.sqrt (2 * Real.log (m : ℝ) / (D : ℝ)) := by
      have hsq : Real.sqrt (2 * Real.log (m : ℝ) / (D : ℝ)) =
          Real.sqrt (2 * (D : ℝ) * Real.log (m : ℝ)) / (D : ℝ) := by
        have hrew : 2 * Real.log (m : ℝ) / (D : ℝ) =
            (2 * (D : ℝ) * Real.log (m : ℝ)) / ((D : ℝ) ^ 2) := by
          field_simp [hDpos.ne']
        rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_sq hDpos.le]
      have hsq2 : (Real.sqrt (2 * (D : ℝ) * Real.log (m : ℝ))) ^ 2 = 2 * (D : ℝ) * Real.log (m : ℝ) :=
        Real.sq_sqrt (by positivity)
      rw [hsq]
      dsimp [α]
      field_simp [hsq_pos.ne', hDpos.ne', hLpos.ne']
      nlinarith [hsq2]
    linarith

/-- **Stochastic comparison with the fixed-count game limit**: `|(T_n W D m)^[D] (msgSecondMax m) (fun _ => 0) + B_msg W m| ≤ L * √(2 ln m / D)`. -/
theorem prob_msg_rate {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DMC X Y) (hpos : W.IsStrictlyPositive) {m : ℕ} (hm : 2 ≤ m) {D : ℕ} (hD : 1 ≤ D) :
    |(T_n W D m)^[D] (msgSecondMax m) (fun _ => 0) + B_msg W m| ≤ W.L * Real.sqrt (2 * Real.log (m : ℝ) / (D : ℝ)) := by
  have ht := tendsto_A_msg_neg_B_msg W hpos hm
  have hsub_t : Tendsto (fun k : ℕ => A_msg W m ((k + 1) * D)) atTop (𝓝 (-B_msg W m)) := by
    refine ht.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun k hk => by nlinarith⟩
  have habs_t : Tendsto (fun k : ℕ => |(T_n W D m)^[D] (msgSecondMax m) (fun _ => 0) - A_msg W m ((k + 1) * D)|) atTop
      (𝓝 |(T_n W D m)^[D] (msgSecondMax m) (fun _ => 0) - (-B_msg W m)|) :=
    (tendsto_const_nhds.sub hsub_t).abs
  have hle := le_of_tendsto habs_t (Eventually.of_forall (fun k =>
    prob_subdiv_diff W hpos hm hD (Nat.succ_pos k)))
  simpa [sub_neg_eq_add] using hle

/-- Removing a largest likelihood leaves a sum between the second largest
likelihood and m times that likelihood, with multiplicities counted. -/
lemma second_terminal (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (z : Fin m → ℝ) :
    msgSecondMax m z ≤ g_n n m z ∧
    g_n n m z ≤ msgSecondMax m z + Real.log (m : ℝ) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : 0 < m := by omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  let f := fun i => Real.exp ((n : ℝ) * z i)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm0⟩⟩
  obtain ⟨k,hk,hk'⟩ := Finset.exists_mem_eq_sup' hne f
  have hsum : g_unnorm n m z = ∑ i ∈ Finset.univ.erase k, f i := by
    simp only [g_unnorm, hm0, ↓reduceDIte]
    change (∑ i, f i) - Finset.univ.sup' hne f = _
    rw [hk', ← Finset.sum_erase_add _ f hk, add_sub_cancel_right]
  have hpoint (i : Fin m) (hi : i ≠ k) : z i ≤ g_n n m z := by
    have hle : f i ≤ g_unnorm n m z := by
      rw [hsum]
      exact Finset.single_le_sum (f := f) (fun _ _ => (Real.exp_pos _).le)
        (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hlog
    rw [g_n,one_div,le_inv_mul_iff₀ hn']
    exact hlog
  refine ⟨(msgSecondMax_le_iff hm z _).mpr ?_, ?_⟩
  · intro i j hij
    by_cases h : i = k
    · exact min_le_of_right_le (hpoint j (fun h' => hij (h.trans h'.symm)))
    · exact min_le_of_left_le (hpoint i h)
  · have hub : g_unnorm n m z ≤ (m : ℝ) * Real.exp ((n : ℝ) * msgSecondMax m z) := by
      rw [hsum]
      calc
        _ ≤ ∑ _i ∈ Finset.univ.erase k, Real.exp ((n : ℝ) * msgSecondMax m z) := by
          apply Finset.sum_le_sum
          intro i hi
          have himax : f i ≤ f k := (Finset.le_sup' f (Finset.mem_univ i)).trans hk'.le
          have hiz : z i ≤ z k :=
            (mul_le_mul_iff_right₀ hn').mp (Real.exp_le_exp.mp himax)
          have hmin := le_msgSecondMax hm z (Finset.mem_erase.mp hi).1
          rw [min_eq_left hiz] at hmin
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmin hn'.le)
        _ ≤ ∑ _i : Fin m, Real.exp ((n : ℝ) * msgSecondMax m z) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => (Real.exp_pos _).le)
        _ = _ := by simp
    have hl := Real.log_le_log (g_unnorm_pos n m hm z) hub
    rw [Real.log_mul hm'.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    unfold g_n
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1 / (n : ℝ))).trans ?_
    exact le_of_eq (by field_simp; ring)

section
variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
variable (W : DMC X Y) {m n : ℕ}

private lemma fixed_sandwich (hn : 0 < n) (hm : 2 ≤ m) (k : ℕ) (x : Fin m → ℝ) :
    (T_n W n m)^[k] (msgSecondMax m) x ≤ (T_n W n m)^[k] (g_n n m) x ∧
    (T_n W n m)^[k] (g_n n m) x ≤
      (T_n W n m)^[k] (msgSecondMax m) x + Real.log (m : ℝ) / (n : ℝ) := by
  induction k generalizing x with
  | zero => exact second_terminal n m hn hm x
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨T_n_mono W hn (fun v => (ih v).1) x, ?_⟩
    rw [← T_n_add_const W hn]
    exact T_n_mono W hn (fun v => (ih v).2) x

omit [Nonempty Y] in
private lemma fixed_max_le (n : ℕ) (hm : 0 < m) :
    optMaxErr W n m ≤ (m : ℝ) * optAvgErr W n m := by
  obtain ⟨C,hC⟩ := optAvgErr_attained W n m hm
  rw [← hC, avgErr, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne']
  refine (optMaxErr_le W C).trans ?_
  rw [maxErr, dite_eq_left hm]
  exact Finset.sup'_le _ _ (fun i hi => Finset.single_le_sum
    (f := condErr W C) (fun j _ => condErr_nonneg W C j) hi)

/-- Theorem P (2), for both independently optimized operational error probabilities. -/
theorem fixed_message_error_bound (hp : W.IsStrictlyPositive) (hn : 0 < n) (hm : 2 ≤ m) :
    |expAvReal W n m - B_msg W m| ≤
      W.L * Real.sqrt (2 * Real.log (m : ℝ) / (n : ℝ)) + Real.log (m : ℝ) / (n : ℝ) ∧
    |expMaxReal W n m - B_msg W m| ≤
      W.L * Real.sqrt (2 * Real.log (m : ℝ) / (n : ℝ)) + Real.log (m : ℝ) / (n : ℝ) := by
  have hm0 : 0 < m := by omega
  have hap := optAvgErr_pos_of_pos W hp n m hm
  have hop : 0 < optMaxErr W n m := hap.trans_le (optAvgErr_le_optMaxErr W n m hm0)
  have hlog := Real.log_le_log hop (fixed_max_le W n hm0)
  rw [Real.log_mul (Nat.cast_pos.mpr hm0).ne' hap.ne'] at hlog
  have hx : expAvReal W n m - Real.log (m : ℝ) / (n : ℝ) ≤ expMaxReal W n m := by
    unfold expAvReal expMaxReal
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [show Real.log (m : ℝ) / (n : ℝ) = 1 / (n : ℝ) * Real.log (m : ℝ) by ring]
    linarith
  have hy := expMaxReal_le_expAvReal W hm0 hap
  have hbounds := fixed_sandwich W hn hm n (fun _ => 0)
  change _ ≤ U_n W n m ∧ U_n W n m ≤ _ at hbounds
  rw [U_n_eq_rate_sub_expAvReal W hp hn hm] at hbounds
  have happrox := abs_le.mp (prob_msg_rate W hp hm hn)
  have hlogm : 0 ≤ Real.log (m : ℝ) / (n : ℝ) :=
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hm0)) (Nat.cast_nonneg n)
  rw [abs_le, abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- At fixed m, both exponents converge to layer m+1 of the record game at rate zero. -/
theorem fixed_message_operational_CY (hp : W.IsStrictlyPositive) (hm : 2 ≤ m) :
    let E := ENNReal.ofReal (E_layer W (m + 1) (Nat.succ_pos m) 0 le_rfl)
    Tendsto (fun n => expAv W n m) atTop (𝓝 E) ∧
    Tendsto (fun n => expMax W n m) atTop (𝓝 E) := by
  dsimp only
  rw [E_layer_zero_eq_B_msg W hp hm]
  let b (n : ℕ) :=
    W.L * Real.sqrt (2 * Real.log (m : ℝ) / (n : ℝ)) + Real.log (m : ℝ) / (n : ℝ)
  have hc (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (((hc (2 * Real.log (m : ℝ))).sqrt.const_mul W.L).add
      (hc (Real.log (m : ℝ))))
  have conv (f : ℕ → ℝ) (hf : ∀ n, 0 < n → |f n - B_msg W m| ≤ b n) :
      Tendsto (fun n => ENNReal.ofReal (f n)) atTop (𝓝 (ENNReal.ofReal (B_msg W m))) := by
    have ht : Tendsto f atTop (𝓝 (B_msg W m)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [eventually_ge_atTop 1, hb.eventually (gt_mem_nhds hε)] with n hn he
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hf n hn) he
    exact (ENNReal.continuous_ofReal.tendsto _).comp ht
  have hpos (n : ℕ) := optAvgErr_pos_of_pos W hp n m hm
  have hmax (n : ℕ) : 0 < optMaxErr W n m :=
    (hpos n).trans_le (optAvgErr_le_optMaxErr W n m (by omega))
  simp only [expAv_eq_ofReal W (hpos _), expMax_eq_ofReal W (hmax _)]
  exact ⟨conv _ (fun _ hn => (fixed_message_error_bound W hp hn hm).1),
    conv _ (fun _ hn => (fixed_message_error_bound W hp hn hm).2)⟩

end

end FeedbackDMC.TrackA
