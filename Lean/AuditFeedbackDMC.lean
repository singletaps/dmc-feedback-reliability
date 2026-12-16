import FeedbackDMC

/-!
# Axiom Audit for `FeedbackDMC` Flagship & Track-Level Theorems

Run with:
  `lake env lean -j1 -DwarningAsError=true AuditFeedbackDMC.lean`
Every theorem below must depend exclusively on `[propext, Classical.choice, Quot.sound]`.
-/

-- Grand Unified Theorems (`FeedbackDMC.Main`)
#print axioms FeedbackDMC.general_finite_dmc_exact_reliability
#print axioms FeedbackDMC.general_finite_dmc_exact_classification
#print axioms FeedbackDMC.general_finite_dmc_rateLimit_DI2
#print axioms FeedbackDMC.general_finite_dmc_smoothing_limit
#print axioms FeedbackDMC.theorem_CT_strictly_positive
#print axioms FeedbackDMC.theorem_CZ_binary_arbitrary_depth
#print axioms FeedbackDMC.theorem_CR_odd_cycle_five_jump
#print axioms FeedbackDMC.theorem_DI5_channel_continuity
#print axioms FeedbackDMC.theorem_DZ_asymmetric_16x13

-- Track A (G18: Strictly Positive DMC Full-Rate Code-Tree-Free Formula & Hierarchy)
#print axioms FeedbackDMC.TrackA.achievability_CV
#print axioms FeedbackDMC.TrackA.converse_CW
#print axioms FeedbackDMC.TrackA.main_formula_CT
#print axioms FeedbackDMC.TrackA.main_formula_CT_exactMsgCount
#print axioms FeedbackDMC.TrackA.E_layer_truncation_CT
#print axioms FeedbackDMC.TrackA.E_game_V_KD_approx_CT
#print axioms FeedbackDMC.TrackA.E_game_continuous
#print axioms FeedbackDMC.TrackA.grid_approx_error_CX
#print axioms FeedbackDMC.TrackA.E_layer_one_eq_spherePacking
#print axioms FeedbackDMC.TrackA.E_layer_two_eq_spherePacking
#print axioms FeedbackDMC.TrackA.E_layer_zero_eq_B_msg
#print axioms FeedbackDMC.TrackA.reverse_order_collapses
#print axioms FeedbackDMC.TrackA.binary_arbitrary_depth_CZ

-- Track B (G19: Zero-Transition Pairwise-Intersecting Smoothing Theorem DD & Continuity)
#print axioms FeedbackDMC.TrackB.dh_dual_clock_comparison
#print axioms FeedbackDMC.TrackB.main_theorem_DD
#print axioms FeedbackDMC.TrackB.main_theorem_DD_exactMsgCount
#print axioms FeedbackDMC.TrackB.E_smooth_quantitative_DD
#print axioms FeedbackDMC.TrackB.E_smooth_eq_E_game_of_strictlyPositive
#print axioms FeedbackDMC.TrackB.dd_rate_liminf_upper
#print axioms FeedbackDMC.TrackB.E_smooth_continuous_in_channel_DI5

-- Track C (G17/G19: Disjoint-Support, Zero-Error, Supercritical, Odd-Cycle Jump, Smoothing, Delay)
#print axioms FeedbackDMC.TrackC.zero_error_of_lt_R0
#print axioms FeedbackDMC.TrackC.zero_error_of_disjoint_eq_kappa
#print axioms FeedbackDMC.TrackC.exists_zero_error_seq_at_R0
#print axioms FeedbackDMC.TrackC.exists_zero_error_seq_at_zero
#print axioms FeedbackDMC.TrackC.converse_lemma_R_part2
#print axioms FeedbackDMC.TrackC.superCritical_tendsto
#print axioms FeedbackDMC.TrackC.superCritical_exactMsgCount_tendsto
#print axioms FeedbackDMC.TrackC.disjoint_smoothing_eq_spherePacking
#print axioms FeedbackDMC.TrackC.delayed_superCritical_tendsto
#print axioms FeedbackDMC.TrackC.delayed_zero_error_of_lt_R0
#print axioms FeedbackDMC.TrackC.channel_perturbation_upper
#print axioms FeedbackDMC.TrackC.oddCycleDMC_critical_jump
#print axioms FeedbackDMC.TrackC.oddCycleFive_jump

-- Track D (G20: Critical-Point Rational LP Theorem DP, Extraction DR, Restoration DU, DY/DZ)
#print axioms FeedbackDMC.TrackD.DM_converse
#print axioms FeedbackDMC.TrackD.exists_DQParams_unconditional
#print axioms FeedbackDMC.TrackD.DM_superconstant_tendsto
#print axioms FeedbackDMC.TrackD.ds_integer_block
#print axioms FeedbackDMC.TrackD.dt_pathwise_bound
#print axioms FeedbackDMC.TrackD.extract_DR_converse
#print axioms FeedbackDMC.TrackD.restore_DU_achievability
#print axioms FeedbackDMC.TrackD.critical_sandwich_DP
#print axioms FeedbackDMC.TrackD.critical_exact_limit_DP
#print axioms FeedbackDMC.TrackD.criticalExp_approx_any_DQParams
#print axioms FeedbackDMC.TrackD.criticalExp_tendsto_P_e
#print axioms FeedbackDMC.TrackD.criticalExp_bounds
#print axioms FeedbackDMC.TrackD.critical_full_classification_DP
#print axioms FeedbackDMC.TrackD.commonCopyDMC_criticalExp_eq_universalF
#print axioms FeedbackDMC.TrackD.universalF_eq_one_iff
#print axioms FeedbackDMC.TrackD.commonCopyDMC_strict_gain_DY
#print axioms FeedbackDMC.TrackD.asymmetric47DMC_spherePackingReal
#print axioms FeedbackDMC.TrackD.asymmetric47DMC_criticalExp
#print axioms FeedbackDMC.TrackD.beta4_bounds
#print axioms FeedbackDMC.TrackD.asymmetric47DMC_exact_limits

-- Independent review additions and complementary hypotheses
#print axioms FeedbackDMC.exact_zero_rate
#print axioms FeedbackDMC.general_finite_dmc_exact_reliability_nonneg
#print axioms FeedbackDMC.critical_rational_limit
#print axioms FeedbackDMC.TrackC.delayed_zero_error_rate_limit
#print axioms FeedbackDMC.TrackD.DM_superconstant_upper
#print axioms FeedbackDMC.TrackD.commonCopyDMC_criticalExp_eq_sp_of_ge_one
#print axioms FeedbackDMC.TrackD.universalF_at_one
#print axioms FeedbackDMC.TrackD.universalF_lipschitz
#print axioms FeedbackDMC.TrackD.commonCopyDMC_strict_gain_DX
#print axioms FeedbackDMC.TrackD.doubleK4DMC_exact_limits
#print axioms FeedbackDMC.TrackD.P_e_eq_cast_P_eQ
#print axioms FeedbackDMC.TrackD.DQFeasible_rat_iff_real
#print axioms FeedbackDMC.TrackD.criticalExp_approx_any_DQParams_sharp

-- Operational fixed-message comparison (P) and the zero-rate layer (CY)
#print axioms FeedbackDMC.TrackA.second_terminal
#print axioms FeedbackDMC.TrackA.prob_msg_rate
#print axioms FeedbackDMC.TrackA.fixed_message_error_bound
#print axioms FeedbackDMC.TrackA.fixed_message_operational_CY
