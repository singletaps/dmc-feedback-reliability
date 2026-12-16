import FeedbackDMC

/-!
# Independent statement checks for the G20 feedback-channel manuscript

The file is a client of the library under review. The operational specification uses a pair
of raw functions, direct products of row entries, and the zero-error convention in the paper.
No project source needs to be changed. Run from Lean/ with
`lake env lean -j1 -DwarningAsError=true -DautoImplicit=false IndependentReview.lean`.
-/

open FeedbackDMC Filter Topology
namespace IndependentReview
noncomputable section
variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

/-- G20, DP §1. At time t (counting from zero) the history has exactly t symbols. -/
abbrev Rules (X Y : Type*) (n M : ℕ) :=
  ((t : Fin n) → Fin M → (Fin t.val → Y) → X) × ((Fin n → Y) → Fin M)

def err (W : DMC X Y) {n M : ℕ} (f : Rules X Y n M) (m : Fin M) : ℝ :=
  ∑ y : Fin n → Y, if f.2 y = m then 0 else
    ∏ t : Fin n, W.prob (f.1 t m (fun j => y ⟨j.val, lt_trans j.isLt t.isLt⟩)) (y t)

def avgStar (W : DMC X Y) (n M : ℕ) : ℝ :=
  sInf (Set.range (fun f : Rules X Y n M => (∑ m, err W f m) / (M : ℝ)))

def maxStar (W : DMC X Y) (n M : ℕ) (hm : 0 < M) : ℝ :=
  sInf (Set.range (fun f : Rules X Y n M =>
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (err W f)))

omit [Nonempty X] in
theorem eq_avg (W : DMC X Y) (n M : ℕ) : avgStar W n M = optAvgErr W n M := by
  unfold avgStar optAvgErr
  apply congrArg sInf
  ext p
  constructor
  · rintro ⟨⟨e,d⟩,rfl⟩
    exact ⟨⟨⟨e⟩,d⟩,rfl⟩
  · rintro ⟨⟨⟨e⟩,d⟩,rfl⟩
    exact ⟨(e,d),rfl⟩

omit [Nonempty X] in
theorem eq_max (W : DMC X Y) (n M : ℕ) (hm : 0 < M) :
    maxStar W n M hm = optMaxErr W n M := by
  unfold maxStar optMaxErr
  apply congrArg sInf
  ext p
  constructor
  · rintro ⟨⟨e,d⟩,rfl⟩
    refine ⟨⟨⟨e⟩,d⟩, ?_⟩
    rw [maxErr, dite_eq_left hm]
    rfl
  · rintro ⟨⟨⟨e⟩,d⟩,rfl⟩
    refine ⟨(e,d), ?_⟩
    rw [maxErr, dite_eq_left hm]
    rfl

def exponent (n : ℕ) (p : ℝ) : ENNReal := by
  classical
  exact if p = 0 then ⊤ else ENNReal.ofReal (-Real.log p / (n : ℝ))

lemma exponent_eq (n : ℕ) {p : ℝ} (hp : 0 ≤ p) : exponent n p = errorExponent n p := by
  rcases hp.eq_or_lt with h | h
  · simp [exponent, errorExponent, ← h]
  · simp [exponent, errorExponent, h.ne', not_le.mpr h]

/-- The exact count at the threshold has no slack and no floor. -/
theorem threshold_count (W : DMC X Y) (n : ℕ) :
    exactMsgCount n (R0 W) = Nat.ceil ((kappa W)^n) := by
  rw [exactMsgCount, R0, Real.exp_nat_mul, Real.exp_log (kappa_pos W)]

/-- The rational saddle value used internally really is the minimum over REAL distributions. -/
theorem minimax (W : DMC X Y) :
    IsLeast {b : ℝ | ∃ u : X → ℝ, (∀ x, 0 ≤ u x) ∧ ∑ x, u x = 1 ∧
      ∀ y : Y, (∑ x : X, if 0 < W.prob x y then u x else 0) ≤ b} (1 / kappa W) := by
  constructor
  · obtain ⟨u, hu⟩ := optInputDists_nonempty W
    exact ⟨u.val, u.nonneg, u.sum_eq_one, hu⟩
  · rintro b ⟨u, hu, hs, hb⟩
    obtain ⟨y,hy⟩ := optInputDists_minimax_lb W ⟨u,hu,hs⟩
    exact hy.trans (hb y)

omit [Nonempty X] in
/-- Equivalent extremal definition using the absence of a shared positive output. -/
theorem packing (W : DMC X Y) :
    IsGreatest {m : ℕ | ∃ S : Finset X, S.card = m ∧
      ∀ x ∈ S, ∀ z ∈ S, x ≠ z → ∀ y, ¬ (0 < W.prob x y ∧ 0 < W.prob z y)}
      (disjointSupportCount W) := by
  constructor
  · obtain ⟨S,hS,h⟩ := exists_disjointSupport_family W
    refine ⟨S,hS,?_⟩
    intro x hx z hz hne y hpos
    exact Finset.disjoint_left.mp (h x hx z hz hne)
      ((W.mem_supp_iff x y).mpr hpos.1) ((W.mem_supp_iff z y).mpr hpos.2)
  · rintro m ⟨S,rfl,h⟩
    apply card_le_disjointSupportCount W S
    intro x hx z hz hne
    exact Finset.disjoint_left.mpr (fun y hy hy' => h x hx z hz hne y
      ⟨(W.mem_supp_iff x y).mp hy,(W.mem_supp_iff z y).mp hy'⟩)

/-- At R=0 the literal ceiling always gives one message, at every length. -/
theorem zero_rate (W : DMC X Y) (n : ℕ) :
    exactMsgCount n 0 = 1 ∧ optMaxErr W n (exactMsgCount n 0) = 0 ∧
    expAv W n (exactMsgCount n 0) = ⊤ ∧ expMax W n (exactMsgCount n 0) = ⊤ := by
  have hc : exactMsgCount n 0 = 1 := by simp [exactMsgCount]
  rw [hc]
  obtain ⟨C, hC⟩ := optMaxErr_attained W n 1 (by decide)
  have hz : optMaxErr W n 1 = 0 := by
    refine le_antisymm ?_ (optMaxErr_nonneg W n 1 (by decide))
    rw [← hC, maxErr, dite_eq_left (by decide : 0 < 1)]
    refine Finset.sup'_le _ _ fun m _ => ?_
    have h : ∀ y, C.dec y = m := fun _ => Subsingleton.elim _ _
    simp [condErr, h]
  exact ⟨rfl, hz, TrackC.expAv_eq_top_of_optMaxErr_eq_zero W le_rfl hz,
    TrackC.expMax_eq_top_of_optMaxErr_eq_zero W hz⟩

/-- Average error is at least one half when there are at least twice as many messages
as possible received words. At most one message can be right on each word. -/
lemma high_rate_lower (W : DMC X Y) (n M : ℕ) (hm : 0 < M)
    (h : 2 * (Fintype.card Y)^n ≤ M) : (1 : ℝ) / 2 ≤ optAvgErr W n M := by
  obtain ⟨C,hC⟩ := optAvgErr_attained W n M hm
  have hsuccess : (∑ y : Fin n → Y, pathProb W C.enc (C.dec y) y) ≤
      ((Fintype.card Y : ℝ)^n) := by
    calc
      _ ≤ ∑ _ : Fin n → Y, (1 : ℝ) := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact (Finset.single_le_sum (f := fun z => pathProb W C.enc (C.dec y) z)
          (fun z _ => pathProb_nonneg W C.enc _ z) (Finset.mem_univ y)).trans
            (pathProb_sum_one W C.enc _).le
      _ = _ := by simp
  have hM : (0 : ℝ) < M := by exact_mod_cast hm
  have hbound : 2 * (Fintype.card Y : ℝ)^n ≤ M := by exact_mod_cast h
  rw [← hC, avgErr, le_div_iff₀ hM, sum_condErr_eq_sum_sub, Finset.sum_sub_distrib,
    Finset.sum_comm]
  simp only [pathProb_sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  linarith

theorem high_rate_zero (W : DMC X Y) (M : ℕ → ℕ)
    (h : ∀ᶠ n : ℕ in atTop, 0 < M n ∧ 2 * (Fintype.card Y)^n ≤ M n) :
    Tendsto (fun n => expAv W n (M n)) atTop (𝓝 0) ∧
    Tendsto (fun n => expMax W n (M n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => -Real.log ((1 : ℝ)/2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => ENNReal.ofReal (-Real.log ((1 : ℝ)/2) / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ((ENNReal.continuous_ofReal.tendsto _).comp ht)
  have ha : Tendsto (fun n => expAv W n (M n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [h] with n hn
    have he := high_rate_lower W n (M n) hn.1 hn.2
    have hpos : 0 < optAvgErr W n (M n) := lt_of_lt_of_le (by norm_num) he
    rw [expAv, errorExponent, ite_eq_right (not_le.mpr hpos)]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (by norm_num) he)) (Nat.cast_nonneg n))
  refine ⟨ha,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
    (Eventually.of_forall fun _ => bot_le) ?_⟩
  filter_upwards [h] with n hn
  exact expMax_le_expAv W n (M n) hn.1



/-- A concrete witness that DM needs its asymptotic rate condition.
The six output symbols give at most 6^n successful decisions at blocklength n. -/
theorem dm_rate_is_essential :
    let W := TrackC.oddCycleFive
    let M : ℕ → ℕ := fun n => 2 * 6^n
    2 ≤ disjointSupportCount W ∧
    Tendsto (fun n => (M n : ℝ) / kappa W ^ n) atTop atTop ∧
    0 < spherePackingExp W (R0 W) ∧
    Tendsto (fun n => expAv W n (M n)) atTop (𝓝 0) ∧
    Tendsto (fun n => expMax W n (M n)) atTop (𝓝 0) := by
  let W := TrackC.oddCycleFive
  let M : ℕ → ℕ := fun n => 2 * 6^n
  obtain ⟨hr,hk,_,hsp,_⟩ := TrackC.oddCycleFive_jump
  refine ⟨hr.ge, ?_, ?_, high_rate_zero W M ?_⟩
  · have ht : Tendsto (fun n : ℕ => ((6 : ℝ)/(5/2))^n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    refine tendsto_atTop_mono (fun n => ?_) ht
    dsimp only [M,W]
    rw [hk, div_pow]
    push_cast
    exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ (6 : ℝ)^n by positivity])
      (by positivity)
  · rw [spherePackingExp_eq_ofReal_of_ge_R0 _ le_rfl, hsp, ENNReal.ofReal_pos]
    exact Real.log_pos (by norm_num)
  · refine Eventually.of_forall fun n => ⟨by dsimp [M]; positivity, ?_⟩
    have hc : Fintype.card (Option (Fin 5)) = 6 := by simp
    rw [hc]

/-- Witnesses for the equal-packing regime and both adjacent open intervals. -/
def noiseless : DMC (Fin 2) (Fin 2) where
  prob x y := if x = y then 1 else 0
  nonneg x y := by split <;> norm_num
  row_sum x := by simp

theorem noiseless_params :
    disjointSupportCount noiseless = 2 ∧ kappa noiseless = 2 ∧ 0 < R0 noiseless := by
  have hlo : (Finset.univ : Finset (Fin 2)).card ≤ disjointSupportCount noiseless := by
    apply card_le_disjointSupportCount
    intro x _ z _ hxz
    apply Finset.disjoint_left.mpr
    intro y h₁ h₂
    rw [noiseless.mem_supp_iff] at h₁ h₂
    have hxy : x = y := by
      by_contra hh
      simp [noiseless, hh] at h₁
    have hzy : z = y := by
      by_contra hh
      simp [noiseless, hh] at h₂
    exact hxz (hxy.trans hzy.symm)
  have hhi := disjointSupportCount_le_card_X noiseless
  simp at hlo hhi
  have hr : disjointSupportCount noiseless = 2 := le_antisymm hhi hlo
  have hup := kappa_le_card_X noiseless
  have hl := disjointSupportCount_le_kappa noiseless
  rw [hr] at hl
  norm_num at hup hl
  exact ⟨hr,le_antisymm hup hl,R0_pos_of_two_le_disjoint noiseless hlo⟩

/-- One input, one live output and an entirely unused output. -/
def padded : DMC (Fin 1) (Fin 2) where
  prob _ y := if y = 0 then 1 else 0
  nonneg _ y := by split <;> norm_num
  row_sum _ := by simp

theorem padded_params : disjointSupportCount padded = 1 ∧
    (∀ x, padded.prob x 1 = 0) ∧ ¬padded.IsStrictlyPositive := by
  refine ⟨(disjointSupportCount_eq_one_iff_pairwiseIntersecting padded).mpr ?_, ?_, ?_⟩
  · intro x z
    exact ⟨0,by simp [padded],by simp [padded]⟩
  · intro x
    simp [padded]
  · intro h
    have hzero := h 0 1
    norm_num [padded] at hzero



/-- Gallager's minimization over ordinary probability vectors is attained and positive.
This guards the input of the natural logarithm for all prices used in the formula. -/
theorem gallager_min (W : DMC X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < gallagerZ W ρ ∧
    IsLeast {b : ℝ | ∃ u : X → ℝ, (∀ x, 0 ≤ u x) ∧ ∑ x, u x = 1 ∧
      (∑ y : Y, (∑ x : X, u x * W.prob x y ^ (1 / (1 + ρ))) ^ (1 + ρ)) = b}
      (gallagerZ W ρ) := by
  refine ⟨gallagerZ_pos W hρ, ?_, ?_⟩
  · obtain ⟨u,hu⟩ := gallagerZ_attained W hρ
    exact ⟨u.val,u.nonneg,u.sum_eq_one,hu⟩
  · rintro b ⟨u,hu,hs,rfl⟩
    exact gallagerZ_le W ρ ⟨u,hu,hs⟩

/-- The all-zero columns mentioned in G20 DP §1 can be deleted at the operational level. -/
theorem trim_invariance (W : DMC X Y) (n M : ℕ) (hm : 0 < M) (R : ℝ) :
    expAv W.trimZeroCols n M = expAv W n M ∧
    expMax W.trimZeroCols n M = expMax W n M ∧
    disjointSupportCount W.trimZeroCols = disjointSupportCount W ∧
    kappa W.trimZeroCols = kappa W ∧ spherePackingExp W.trimZeroCols R = spherePackingExp W R := by
  exact ⟨by rw [expAv, expAv, optAvgErr_trimZeroCols W n M hm],
    by rw [expMax, expMax, optMaxErr_trimZeroCols W n M hm],
    disjointSupportCount_trimZeroCols W, kappa_trimZeroCols W, spherePackingExp_trimZeroCols W R⟩

def rawAvg (W : DMC X Y) (R : ℝ) (n : ℕ) : ENNReal :=
  exponent n (avgStar W n (Nat.ceil (Real.exp ((n : ℝ) * R))))

def rawMax (W : DMC X Y) (R : ℝ) (n : ℕ) : ENNReal :=
  exponent n (maxStar W n (Nat.ceil (Real.exp ((n : ℝ) * R))) (Nat.ceil_pos.mpr (Real.exp_pos _)))

theorem raw_avg_eq (W : DMC X Y) (R : ℝ) (n : ℕ) :
    rawAvg W R n = expAv W n (exactMsgCount n R) := by
  unfold rawAvg expAv
  rw [eq_avg]
  exact exponent_eq _ (optAvgErr_nonneg W n _ (exactMsgCount_pos n R))

theorem raw_max_eq (W : DMC X Y) (R : ℝ) (n : ℕ) :
    rawMax W R n = expMax W n (exactMsgCount n R) := by
  unfold rawMax expMax
  rw [eq_max]
  exact exponent_eq _ (optMaxErr_nonneg W n _ (exactMsgCount_pos n R))

/-- The repaired statement applies to the raw pair-of-functions model, including rate zero. -/
theorem literal_model (W : DMC X Y) {R : ℝ} (hr : 0 ≤ R) :
    Tendsto (rawAvg W R) atTop (𝓝 (feedbackReliabilityExact W R hr)) ∧
    Tendsto (rawMax W R) atTop (𝓝 (feedbackReliabilityExact W R hr)) := by
  rw [show rawAvg W R = (fun n => expAv W n (exactMsgCount n R)) from funext (raw_avg_eq W R),
      show rawMax W R = (fun n => expMax W n (exactMsgCount n R)) from funext (raw_max_eq W R)]
  exact general_finite_dmc_exact_reliability_nonneg W hr

/-- Regression test for the one-input channel with one unused output. -/
theorem actual_witness : feedbackReliabilityExact padded 0 le_rfl = ⊤ ∧
    feedbackReliabilityRateLimit padded 0 le_rfl ≠ ⊤ ∧
    ∀ n, rawAvg padded 0 n = ⊤ ∧ rawMax padded 0 n = ⊤ := by
  refine ⟨(exact_zero_rate padded).1, ?_, ?_⟩
  · simp [feedbackReliabilityRateLimit, padded_params.1]
  · intro n
    rw [raw_avg_eq, raw_max_eq]
    exact (zero_rate padded n).2.2

/-- The three conventions in G19 DI give three distinct values on the same channel. -/
theorem five_cycle_conventions :
    let W := TrackC.oddCycleFive
    ∃ hr : 0 ≤ R0 W,
      feedbackReliabilityExact W (R0 W) hr = ENNReal.ofReal (Real.log 32) ∧
      feedbackReliabilitySmoothLimit W (R0 W) hr = ENNReal.ofReal (Real.log 4) ∧
      feedbackReliabilityRateLimit W (R0 W) hr = ⊤ ∧
      feedbackReliabilitySmoothLimit W (R0 W) hr < feedbackReliabilityExact W (R0 W) hr ∧
      feedbackReliabilityExact W (R0 W) hr < feedbackReliabilityRateLimit W (R0 W) hr := by
  let W := TrackC.oddCycleFive
  obtain ⟨hr,hk,_,hs,hav,_,hlt⟩ := TrackC.oddCycleFive_jump
  have hd : 2 ≤ disjointSupportCount W := hr.ge
  have hdk : (disjointSupportCount W : ℝ) < kappa W := by
    unfold W
    rw [hr,hk]
    norm_num
  have hp := R0_pos_of_two_le_disjoint W hd
  have hc := TrackD.critical_exact_limit_DP W hd hdk
  have hcrit : TrackD.criticalExp W = Real.log 32 := tendsto_nhds_unique hc.2.1 hav
  have hex : feedbackReliabilityExact W (R0 W) hp.le = ENNReal.ofReal (Real.log 32) := by
    rw [← hcrit]
    exact tendsto_nhds_unique (general_finite_dmc_exact_reliability W hp).1 hc.2.2.2
  have hne : disjointSupportCount W ≠ 1 := by omega
  have hsm : feedbackReliabilitySmoothLimit W (R0 W) hp.le = ENNReal.ofReal (Real.log 4) := by
    simp only [feedbackReliabilitySmoothLimit,hne, ↓reduceIte]
    rw [spherePackingExp_eq_ofReal_of_ge_R0 _ le_rfl, hs]
  have hrate : feedbackReliabilityRateLimit W (R0 W) hp.le = ⊤ := by
    simp [feedbackReliabilityRateLimit,hne]
  refine ⟨hp.le,hex,hsm,hrate,?_,?_⟩
  · rw [hsm,hex]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))).mpr hlt
  · rw [hrate,hex]
    exact ENNReal.ofReal_lt_top

/-! G20 DZ. The integer data are 94 times the entries of asymmetric-47.json, in manuscript
order. The rows and columns below are indexed independently of the library's sum and option
encodings. Integer reduction checks all 208 entries before the real-valued bridge. -/
def dzTable : List (List ℕ) :=
  [[8, 0, 32, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0],
   [12, 0, 0, 18, 0, 64, 0, 0, 0, 0, 0, 0, 0],
   [0, 54, 32, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0],
   [0, 64, 0, 18, 12, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 8, 0, 32, 0, 54, 0, 0],
   [0, 0, 0, 0, 0, 0, 12, 0, 0, 18, 0, 64, 0],
   [0, 0, 0, 0, 0, 0, 0, 54, 32, 0, 0, 8, 0],
   [0, 0, 0, 0, 0, 0, 0, 64, 0, 18, 12, 0, 0],
   [4, 0, 16, 0, 27, 0, 0, 0, 0, 0, 0, 0, 47],
   [6, 0, 0, 9, 0, 32, 0, 0, 0, 0, 0, 0, 47],
   [0, 27, 16, 0, 0, 4, 0, 0, 0, 0, 0, 0, 47],
   [0, 32, 0, 9, 6, 0, 0, 0, 0, 0, 0, 0, 47],
   [0, 0, 0, 0, 0, 0, 4, 0, 16, 0, 27, 0, 47],
   [0, 0, 0, 0, 0, 0, 6, 0, 0, 9, 0, 32, 47],
   [0, 0, 0, 0, 0, 0, 0, 27, 16, 0, 0, 4, 47],
   [0, 0, 0, 0, 0, 0, 0, 32, 0, 9, 6, 0, 47]]

def dzRow : Fin 8 ⊕ Fin 8 → ℕ
  | .inl i => i.val
  | .inr i => i.val + 8

def dzCol : Option (Fin 12) → ℕ
  | some y => y.val
  | none => 12

def scaled : Fin 8 ⊕ Fin 8 → Option (Fin 12) → ℕ
  | .inl i, some y => 2 * TrackD.k4Num47 i y
  | .inr i, some y => TrackD.k4Num47 i y
  | .inl _, none => 0
  | .inr _, none => 47

set_option maxHeartbeats 800000 in
theorem all_entries : ∀ i y,
    (dzTable.getD (dzRow i) []).getD (dzCol y) 0 = scaled i y := by
  decide

theorem dz_as_supplied (i : Fin 8 ⊕ Fin 8) (y : Option (Fin 12)) :
    (TrackD.asymmetric47DMC (1/2) (by norm_num) (by norm_num)).prob i y =
      (((dzTable.getD (dzRow i) []).getD (dzCol y) 0 : ℕ) : ℝ) / 94 := by
  rw [all_entries]
  cases i <;> cases y <;>
    simp [TrackD.asymmetric47DMC, TrackD.commonCopyDMC, TrackD.asymmetric47Base, scaled] <;>
    ring

#print axioms eq_avg
#print axioms eq_max
#print axioms exponent_eq
#print axioms threshold_count
#print axioms minimax
#print axioms packing
#print axioms zero_rate
#print axioms high_rate_lower
#print axioms high_rate_zero
#print axioms dm_rate_is_essential
#print axioms noiseless_params
#print axioms padded_params
#print axioms gallager_min
#print axioms trim_invariance
#print axioms raw_avg_eq
#print axioms raw_max_eq
#print axioms literal_model
#print axioms actual_witness
#print axioms five_cycle_conventions
#print axioms all_entries
#print axioms dz_as_supplied

end
end IndependentReview

