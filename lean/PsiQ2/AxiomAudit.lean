import PsiQ2.Equality
import PsiQ2.Parametric.SophieGermain
import PsiQ2.Parametric.Q7
import PsiQ2.Parametric.Q17
import PsiQ2.GeneralQ.Unconditional
import PsiQ2.GeneralQ.SmallCases
import PsiQ2.GeneralQ.Ties
import PsiQ2.GeneralQ.SGDifficulty
import PsiQ2.GeneralQ.GeneralIndex
import PsiQ2.GeneralQ.TransitionAllK
import PsiQ2.GeneralQ.JOne
import PsiQ2.GeneralQ.SGStrictCertificates
import PsiQ2.GeneralQ.TiesComplete
import PsiQ2.GeneralQ.TiesV4
import PsiQ2.Parametric.ClassificationV4
import PsiQ2.GeneralQ.UnconditionalV4
import PsiQ2.GeneralQ.Frontier
import PsiQ2.GeneralQ.Explicit
import PsiQ2.Q3.SophieGermainInstance
import PsiQ2.SophieGermain.Admissibility
import PsiQ2.SophieGermain.CRT
import PsiQ2.SophieGermain.ConditionalDensity
import PsiQ2.SophieGermain.Conjecture
import PsiQ2.SophieGermain.DenominatorBound
import PsiQ2.SophieGermain.UpperBound
import PsiQ2.SophieGermain.Reciprocals
import PsiQ2.SophieGermain.Mertens
import PsiQ2.SophieGermain.NTConnection
import PsiQ2.SophieGermain.OptimalBound
import PsiQ2.SophieGermain.Remainder
import PsiQ2.SophieGermain.SelbergOptimal
import PsiQ2.SophieGermain.Sieve
import PsiQ2.SophieGermain.AlmostPrime
import PsiQ2.SophieGermain.MertensUpper
import PsiQ2.SophieGermain.SieveAP
import PsiQ2.SophieGermain.SurvivorStructure
import PsiQ2.SophieGermain.SurvivorWidth
import PsiQ2.SophieGermain.BrunTitchmarsh
import PsiQ2.SophieGermain.BrunTitchmarshExplicit
import PsiQ2.SophieGermain.FullIntervalBound
import PsiQ2.SophieGermain.SharpenedError
import PsiQ2.SophieGermain.RoughCompanion
import PsiQ2.SophieGermain.Hyperbola
import PsiQ2.SophieGermain.SharperUpperBound
import PsiQ2.SophieGermain.DenominatorBounds
import PsiQ2.SophieGermain.ThresholdBounds
import PsiQ2.SophieGermain.SmallRange
import PsiQ2.SophieGermain.AllX
import PsiQ2.SophieGermain.DenominatorRefined
import PsiQ2.SophieGermain.RefinedInterval
import PsiQ2.SophieGermain.SharpenedErrorRefined
import PsiQ2.SophieGermain.SharperUpperBoundRefined
import PsiQ2.SophieGermain.RefinedInterval40
import PsiQ2.SophieGermain.AllX40
import PsiQ2.SophieGermain.RefinedTail
import PsiQ2.SophieGermain.SmallRange210
import PsiQ2.SophieGermain.RefinedInterval41
import PsiQ2.SophieGermain.AllX41
import PsiQ2.SophieGermain.FamilyBound
import PsiQ2.SophieGermain.FamilyClosedForm
import PsiQ2.SophieGermain.RefinedInterval42
import PsiQ2.SophieGermain.AllX42
import PsiQ2.SophieGermain.RefinedTail42
import PsiQ2.SophieGermain.LowerBound.Basic
import PsiQ2.SophieGermain.LowerBound.ChenWeight
import PsiQ2.SophieGermain.LowerBound.LocalDensity
import PsiQ2.SophieGermain.LowerBound.ConditionalChen

/-! Axiom audit for the theorems explicitly called proved in the report. -/

#print axioms PsiQ2.psi_of_cyclic
#print axioms PsiQ2.psiC_eq_zmod
#print axioms PsiQ2.psi_trivial
#print axioms PsiQ2.psiC_three
#print axioms PsiQ2.psiC_seven
#print axioms PsiQ2.psiC_nine
#print axioms PsiQ2.psiC_sixty_three
#print axioms PsiQ2.psi_mulEquiv
#print axioms PsiQ2.psiC_prime_pow
#print axioms PsiQ2.psiC_mul_coprime
#print axioms PsiQ2.psiC_eq_prod_primeFactors
#print axioms PsiQ2.psiC_lower
#print axioms PsiQ2.u_bound
#print axioms PsiQ2.z_bound
#print axioms PsiQ2.final_arith
#print axioms PsiQ2.small_index
#print axioms PsiQ2.exists_zpowers_index_lt_two_of_large_ratio
#print axioms PsiQ2.mulAut_trivial_or_fixedPointFree
#print axioms PsiQ2.conj_action_trivial_or_fixedPointFree
#print axioms PsiQ2.conj_action_fixedPointFree_of_not_mem_centralizerIn
#print axioms PsiQ2.isConj_mul_of_fixedPointFree
#print axioms PsiQ2.orderOf_mul_of_mem_centralizerIn
#print axioms PsiQ2.psi_eq_of_prime_power_complement
#print axioms PsiQ2.exists_normal_cyclic_sylow_of_small_index
#print axioms PsiQ2.zpowers_index_eq_of_dvd_of_lt_two_mul
#print axioms PsiQ2.hlmF_five
#print axioms PsiQ2.hlmF_le_121_521
#print axioms PsiQ2.psiRatio_eq_of_centralising_complement
#print axioms PsiQ2.r_ge_five
#print axioms PsiQ2.step4_setup
#print axioms PsiQ2.not_nilpotent_of_centralising_complement
#print axioms PsiQ2.r_ge_seven_of_not_centralised
#print axioms PsiQ2.psiRatio_eq_centralizer_ratio_form
#print axioms PsiQ2.step4b_ratio_le
#print axioms PsiQ2.not_isCyclic_of_primeIndexCase3
#print axioms PsiQ2.minFac_card_sylow_of_not_cyclic
#print axioms PsiQ2.false_of_primeIndexCase3
#print axioms PsiQ2.step4a_false_of_centralising_complement
#print axioms PsiQ2.step4_false
#print axioms PsiQ2.false_of_nilpotent_case
#print axioms PsiQ2.orderOf_mul_eq_lcm_of_commute_zpowers_inf_bot
#print axioms PsiQ2.psi_zpower_pair_eq_hlm
#print axioms PsiQ2.psi_lt_of_subgroup_ne_top
#print axioms PsiQ2.zpowerConjAction_fixedPointFree_of_not_centralizing
#print axioms PsiQ2.orderOf_mul_eq_orderOf_of_fixedPointFree_of_action
#print axioms PsiQ2.sum_lcm_zpower_pair_eq
#print axioms PsiQ2.psi_eq_sum_zpower_triple
#print axioms PsiQ2.sum_zpower_triple_cosets_noncentral
#print axioms PsiQ2.sum_zpower_triple_cosets_central
#print axioms PsiQ2.psi_zpower_case3_eq_centralizer_formula
#print axioms PsiQ2.centralizerIn_zpowers_b_ne_top
#print axioms PsiQ2.lemma24_case3_proved
#print axioms PsiQ2.lemma24Statement_proved
#print axioms PsiQ2.exists_mul_add_pow_one_add
#print axioms PsiQ2.conjugation_exponent_normal_form_of_noncommute
#print axioms PsiQ2.zpowers_pow_eq_zpowers_of_orderOf_coprime
#print axioms PsiQ2.pgroup_cyclic_index_p
#print axioms PsiQ2.main_conditional_with_lemma24
#print axioms PsiQ2.exists_mul_add_pow_one_add
#print axioms PsiQ2.conjugation_exponent_normal_form_of_noncommute
#print axioms PsiQ2.zpowers_pow_eq_zpowers_of_orderOf_coprime
#print axioms PsiQ2.pgroup_cyclic_index_p
#print axioms PsiQ2.main_conditional
#print axioms PsiQ2.zpower_case3_ratio_antitone
#print axioms PsiQ2.zpower_case3_ratio_le_base
#print axioms PsiQ2.zpower_case3_ratio_exact
#print axioms PsiQ2.card_zpower_pair_case3
#print axioms PsiQ2.psiRatio_case3_sylow_le
#print axioms PsiQ2.false_of_primeIndexCase3_v2
#print axioms PsiQ2.exists_mul_add_pow_one_add
#print axioms PsiQ2.conjugation_exponent_normal_form_of_noncommute
#print axioms PsiQ2.zpowers_pow_eq_zpowers_of_orderOf_coprime
#print axioms PsiQ2.pgroup_cyclic_index_p
#print axioms PsiQ2.main_conditional_v2

#print axioms PsiQ2.card_le_psi
#print axioms PsiQ2.card_lt_psi_of_nontrivial
#print axioms PsiQ2.sum_coset_le_orderOf_mul_psi
#print axioms PsiQ2.psi_le_mul_complement_and_eq_iff_centralizer
#print axioms PsiQ2.centralizerIn_eq_top_iff_central
#print axioms PsiQ2.psi_sylow_factor_bound
#print axioms PsiQ2.sylow_normal_of_le_zpowers_prime_index
#print axioms PsiQ2.exists_normal_cyclic_sylow_of_prime_index
#print axioms PsiQ2.pow_le_prime_mul_totient_prime_pow
#print axioms PsiQ2.maxPrimeFac_mul_totient_ge
#print axioms PsiQ2.sq_div_maxPrimeFac_lt_psiC
#print axioms PsiQ2.exists_orderOf_large_of_psiC_le
#print axioms PsiQ2.exists_zpowers_index_lt_maxPrimeFac_of_psiC_le
#print axioms PsiQ2.one_lt_card_sylow_of_dvd
#print axioms PsiQ2.isCyclic_of_psiC_le_psi
#print axioms PsiQ2.aai_strict
#print axioms PsiQ2.aaiStatement_proved
#print axioms PsiQ2.exists_mul_add_pow_one_add
#print axioms PsiQ2.conjugation_exponent_normal_form_of_noncommute
#print axioms PsiQ2.zpowers_pow_eq_zpowers_of_orderOf_coprime
#print axioms PsiQ2.pgroup_cyclic_index_p
#print axioms PsiQ2.main_conditional_v3

#print axioms PsiQ2.isPrimePow_of_minFac_eq_maxPrimeFac
#print axioms PsiQ2.isPGroup_of_minFac_eq_maxPrimeFac
#print axioms PsiQ2.sylow_complement_in_zpowers_of_prime_index
#print axioms PsiQ2.maxPrimeFac_complement_sylow_eq
#print axioms PsiQ2.sylow_map_subtype_of_complement
#print axioms PsiQ2.exists_normal_sylow_of_cyclic_smaller_sylow
#print axioms PsiQ2.sylow_normal_of_cyclic_smaller_sylow
#print axioms PsiQ2.isCyclic_sylow_of_exists_cyclic
#print axioms PsiQ2.thm31_split
#print axioms PsiQ2.modEq_one_prime_pow_pred_of_pow_prime_modEq_one
#print axioms PsiQ2.mulAut_pow_apply_eq_pow
#print axioms PsiQ2.modEq_one_prime_pow_pred_of_mulAut
#print axioms PsiQ2.not_prime_pow_dvd_cyclotomic_sum_of_modEq_one
#print axioms PsiQ2.pow_mul_eq_central_factor_aux
#print axioms PsiQ2.pow_mul_eq_central_factor
#print axioms PsiQ2.pow_mul_eq_mul_pow_of_central_factor_prime
#print axioms PsiQ2.normal_of_prime_index_in_pgroup
#print axioms PsiQ2.exists_not_mem_of_prime_index
#print axioms PsiQ2.sup_zpowers_eq_top_of_prime_index
#print axioms PsiQ2.exists_card_pow_of_prime_index_in_noncommutative_pgroup
#print axioms PsiQ2.cyclic_prime_index_conj_exponent
#print axioms PsiQ2.exists_central_factor_of_conj_exponent
#print axioms PsiQ2.correction_factor_of_central_factor
#print axioms PsiQ2.mem_zpowers_pow_of_order_le_prime_pow
#print axioms PsiQ2.orderOf_pow_le_of_no_order_prime_outside
#print axioms PsiQ2.exists_order_prime_outside_of_correction
#print axioms PsiQ2.exists_card_pow_of_prime_index_pgroup
#print axioms PsiQ2.zpowers_coe_eq_of_zpowers_eq_top
#print axioms PsiQ2.cyclic_prime_index_conj_exponent_ambient
#print axioms PsiQ2.exists_order_prime_not_mem_of_exponent_data
#print axioms PsiQ2.exists_order_prime_not_mem_of_prime_index_card_prime_sq
#print axioms PsiQ2.cyclic_prime_index_conj_exponent_commutative
#print axioms PsiQ2.exists_order_prime_not_mem_of_prime_index_pgroup
#print axioms PsiQ2.conj_pow_pow_eq_central_factor_mul
#print axioms PsiQ2.pow_pair_eq_mul_pow_of_central_factor_prime
#print axioms PsiQ2.exists_pow_mul_pow_eq_of_sup_eq_top
#print axioms PsiQ2.zpowers_inf_eq_bot_of_order_prime_not_mem
#print axioms PsiQ2.exists_conj_exponent_data_of_prime_index_pgroup
#print axioms PsiQ2.dvd_prime_power_pred_of_prime_power_dvd_mul
#print axioms PsiQ2.mem_closure_prime_layer_of_pow_eq_one
#print axioms PsiQ2.central_prime_layer_of_conj_exponent
#print axioms PsiQ2.exists_prime_layer_form_of_pow_eq_one
#print axioms PsiQ2.exists_mul_modEq_of_coprime_prime
#print axioms PsiQ2.central_translation_trivial_of_unipotent
#print axioms PsiQ2.conj_eq_of_mul_central_right
#print axioms PsiQ2.exists_eigenvector_of_nonunipotent_form
#print axioms PsiQ2.not_mem_of_mulAut_mem_of_fixed_generator
#print axioms PsiQ2.exists_eigen_order_prime_not_mem_of_fixed_generator
#print axioms PsiQ2.commute_of_moved_eigenvector_of_prime_layer
#print axioms PsiQ2.zpowers_join_eq_top_of_order_prime_not_mem
#print axioms PsiQ2.closure_pair_eq_top_of_zpowers_join
#print axioms PsiQ2.mulAut_apply_eq_self_of_fixed_zpower_generators
#print axioms PsiQ2.exists_commuting_eigenvector_of_prime_index_pgroup
#print axioms PsiQ2.mem_normal_sylow_of_orderOf_prime_power
#print axioms PsiQ2.pow_pred_dvd_div_of_pow_dvd
#print axioms PsiQ2.exists_prime_power_mem_normal_sylow_of_prime_index
#print axioms PsiQ2.cyclic_prime_power_subgroupOf_sylow
#print axioms PsiQ2.orderOf_pow_prime_pred
#print axioms PsiQ2.exists_eigen_order_prime_not_mem_of_fixed_generator_commutative
#print axioms PsiQ2.exists_direct_eigen_decomposition_of_prime_index_pgroup
#print axioms PsiQ2.mulAut_conjNormal_apply_eq_self_of_commute
#print axioms PsiQ2.map_zpowers_subtype
#print axioms PsiQ2.zpowers_pair_sup_subtype_eq
#print axioms PsiQ2.zpowers_pair_inf_subtype_eq_bot
#print axioms PsiQ2.zpowers_subtype_eq_top_of_zpowers_eq
#print axioms PsiQ2.commute_of_mulAut_conjNormal_apply_eq_self
#print axioms PsiQ2.exists_moved_sylow_element_of_nonnilpotent
#print axioms PsiQ2.odd_of_maxPrimeFac_of_nonnilpotent
#print axioms PsiQ2.mulAut_conjNormal_apply_eq_self_of_commute_subtype
#print axioms PsiQ2.thm31_trichotomy
#print axioms PsiQ2.thm31Statement_proved

#print axioms PsiQ2.exists_mul_add_pow_one_add
#print axioms PsiQ2.conjugation_exponent_normal_form_of_noncommute
#print axioms PsiQ2.zpowers_pow_eq_zpowers_of_orderOf_coprime
#print axioms PsiQ2.pgroup_cyclic_index_p
#print axioms PsiQ2.main

#print axioms PsiQ2.card_G63
#print axioms PsiQ2.card_c9Action_ker
#print axioms PsiQ2.psiRatio_G63
#print axioms PsiQ2.not_nilpotent_G63
#print axioms PsiQ2.semidirect_63_unique
#print axioms PsiQ2.psiRatio_G63_prod
#print axioms PsiQ2.final_arith_eq
#print axioms PsiQ2.u_bound_eq
#print axioms PsiQ2.z_bound_eq
#print axioms PsiQ2.step4a_eq
#print axioms PsiQ2.step4b_eq
#print axioms PsiQ2.psiRatio_eq_of_isExtremal63
#print axioms PsiQ2.equality_iff
#print axioms PsiQ2.main_sharp

#print axioms PsiQ2.parametric_bound
#print axioms PsiQ2.q3_hypotheses
#print axioms PsiQ2.q3_equality_hypotheses
#print axioms PsiQ2.equality_imp_isCyclicPrimePowerExtremalAt
#print axioms PsiQ2.cyclicPrimePower_equality_iff_at

#print axioms PsiQ2.parametric_bound_v2
#print axioms PsiQ2.cyclicPrimePower_equality_iff_at_v2
#print axioms PsiQ2.sg_hypotheses
#print axioms PsiQ2.sg_equality_hypotheses
#print axioms PsiQ2.sophieGermain_sharp
#print axioms PsiQ2.sophieGermain_attained
#print axioms PsiQ2.main_sharp_is_sg_q3_instance

#print axioms PsiQ2.psiRatio_le_of_card_sylow_eq_two_mul_add_one
#print axioms PsiQ2.step1_prime_trichotomy
#print axioms PsiQ2.parametric_bound_v3
#print axioms PsiQ2.cyclicPrimePower_equality_iff_at_v3
#print axioms PsiQ2.q7_hypotheses
#print axioms PsiQ2.q7_equality_hypotheses
#print axioms PsiQ2.q7_sharp
#print axioms PsiQ2.q7_attained
#print axioms PsiQ2.q13_hypotheses
#print axioms PsiQ2.q13_equality_hypotheses
#print axioms PsiQ2.q13_sharp
#print axioms PsiQ2.q13_attained
#print axioms PsiQ2.q17_hypotheses
#print axioms PsiQ2.q17_bound

#print axioms PsiQ2.exists_configMax
#print axioms PsiQ2.configMax_hypotheses
#print axioms PsiQ2.step1_of_sgCondition
#print axioms PsiQ2.generalQ_equality_iff
#print axioms PsiQ2.generalQ_sharp_of_sgCondition
#print axioms PsiQ2.generalQ_sharp_le
#print axioms PsiQ2.generalQ_sharp_q5
#print axioms PsiQ2.generalQ_sharp_q7

/- Brief 26 endpoints. -/



#print axioms PsiQ2.primeIndex_spec
#print axioms PsiQ2.sgConfigValue_lt_qConfigValue_of_le
#print axioms PsiQ2.configMax_eq_candidates
#print axioms PsiQ2.configMax_eq_familyA_of_sophieGermain
#print axioms PsiQ2.familyB_wins_iff_of_index_two
#print axioms PsiQ2.no_tie_of_index_two
#print axioms PsiQ2.q7_index_two_familyA
#print axioms PsiQ2.q13_index_two_familyA
#print axioms PsiQ2.sgPairCurve_index2_endpoint_gt_qConfig
#print axioms PsiQ2.sgPairCurve_index3_endpoint_gt_qConfig
#print axioms PsiQ2.sgPairCurve_index4_endpoint_gt_qConfig
#print axioms PsiQ2.sgPairCurve_index5_endpoint_gt_qConfig
#print axioms PsiQ2.sgPairCurve_index6_endpoint_gt_qConfig
#print axioms PsiQ2.familyB_wins_of_sg_prime_le
#print axioms PsiQ2.qConfigValue_ne_of_prime_ne
#print axioms PsiQ2.sgConfigValue_ne_of_prime_ne_same_ell
#print axioms PsiQ2.infinite_sophieGermain_of_forall_sgCondition


/- Brief 27 endpoints. -/

#print axioms PsiQ2.SGConditionStrict.imp_sgCondition
#print axioms PsiQ2.sg_pair_beats_j_ge_two
#print axioms PsiQ2.configMax_eq_two_candidates
#print axioms PsiQ2.sgConditionStrict_of_le
#print axioms PsiQ2.sg_pair_gt_familyA_of_le
#print axioms PsiQ2.sg_pair_lt_familyA_of_ge
#print axioms PsiQ2.sg_pair_gt_familyA_iff_le_of_large_index
#print axioms PsiQ2.familyB_wins_iff_all_index
#print axioms PsiQ2.sg_pair_strict_antitone
#print axioms PsiQ2.familyA_ne_sg_pair
#print axioms PsiQ2.familyA_ne_familyB_of_phi10_prime
#print axioms PsiQ2.unique_maximiser_of_sgConditionStrict
#print axioms PsiQ2.generalQ_sharp_explicit
#print axioms PsiQ2.generalQ_sharp_explicit_of_le_1000
#print axioms PsiQ2.configMax_gt_threshold_iff
#print axioms PsiQ2.generalQ_sharp_of_threshold
#print axioms PsiQ2.generalQ_sharp_of_NT
#print axioms PsiQ2.infinite_sophieGermain_of_forall_NT

/- Brief 28 endpoints. -/
#print axioms PsiQ2.psiRatio_le_of_nonnormal_cyclic_sylow
#print axioms PsiQ2.psiRatio_le_tau
#print axioms PsiQ2.step1_index_lt_q_mul_r
#print axioms PsiQ2.step1Weak_of_tau
#print axioms PsiQ2.parametric_bound_v4
#print axioms PsiQ2.equality_imp_isCyclicPrimePowerExtremalAt_v4
#print axioms PsiQ2.cyclicPrimePower_equality_iff_at_v4
#print axioms PsiQ2.configMax_hypotheses_v4
#print axioms PsiQ2.generalQ_sharp_of_tau
#print axioms PsiQ2.tau_lt_familyA_of_index
#print axioms PsiQ2.tau_lt_threshold
#print axioms PsiQ2.tau_lt_configMax_of_IC
#print axioms PsiQ2.generalQ_sharp_of_IC
#print axioms PsiQ2.generalQ_sharp_of_NT_or_IC
#print axioms PsiQ2.ic_of_le
#print axioms PsiQ2.generalQ_sharp_of_le_N
#print axioms PsiQ2.generalQ_sharp_of_le_10000
#print axioms PsiQ2.padicValRat_three_familyB_eq_neg_two_or_nonneg
#print axioms PsiQ2.padicValRat_three_familyA_eq_neg_one_of_mod_two
#print axioms PsiQ2.familyA_ne_familyB_of_mod_two_three_adic
#print axioms PsiQ2.one_sub_qConfigValue_eq
#print axioms PsiQ2.one_sub_sgConfigValue_eq
#print axioms PsiQ2.familyA_eq_familyB_imp_cross_mul
#print axioms PsiQ2.familyA_eq_familyB_imp_q_cube_dvd_pred
#print axioms PsiQ2.familyA_ne_familyB_of_between_and_wide_bound
#print axioms PsiQ2.familyA_ne_familyB_of_between_and_index_lt_cube

/- Brief 29 Sophie Germain endpoints. -/

#print axioms PsiQ2.IsSophieGermain
#print axioms PsiQ2.SGInfinite
#print axioms PsiQ2.piSG
#print axioms PsiQ2.piSG_mono
#print axioms PsiQ2.exists_sophieGermain_gt_le_of_piSG_lt
#print axioms PsiQ2.sgInfinite_of_forall_NT
#print axioms PsiQ2.sg_interval_of_NT_of_three_dvd_two_mul_add_one
#print axioms PsiQ2.sgInfinite_of_NT_infinitely_often_mod_three_mul
#print axioms PsiQ2.sgInfinite_of_NT_infinitely_often_mod_fifteen
#print axioms PsiQ2.sgInfinite_of_NT_infinitely_often_in_class
#print axioms PsiQ2.eventually_sg_interval_of_sgDyadic
#print axioms PsiQ2.eventually_NT_of_sgDyadic
#print axioms PsiQ2.exists_admissible_residue_mod_prime
#print axioms PsiQ2.sgLocalDensity_two
#print axioms PsiQ2.sgLocalDensity_of_odd_prime
#print axioms PsiQ2.sgLocalError_nonneg
#print axioms PsiQ2.sgLocalError_summable
#print axioms PsiQ2.sgLocalError_lt_one
#print axioms PsiQ2.sgSingularProduct_multipliable
#print axioms PsiQ2.sgSingularProduct_pos
#print axioms PsiQ2.natCard_sgZModRoots_eq_prod_rootCount_of_squarefree
#print axioms PsiQ2.sgZModRootCount_prime
#print axioms PsiQ2.prod_sgZModRootCount_primeFactors_le_two_pow_card
#print axioms PsiQ2.sgNu_apply_prime
#print axioms PsiQ2.sgNu_pos_of_prime
#print axioms PsiQ2.sgNu_lt_one_of_prime
#print axioms PsiQ2.sgNu_prime_eq_sgLocalDensity
#print axioms PsiQ2.sgNu_prime_eq_rootcount_div
#print axioms PsiQ2.sgNu_eq_prod_rootcount_div_of_dvd_primorial
#print axioms PsiQ2.card_sgSieveSupport
#print axioms PsiQ2.sgSiftedSum_eq_card
#print axioms PsiQ2.sgSieve_multSum_eq_card
#print axioms PsiQ2.piSG_le_add_one_add_siftedSum
#print axioms PsiQ2.piSG_le_lambdaSquared_main_err
#print axioms PsiQ2.sg_dvd_iff_zmod_root
#print axioms PsiQ2.card_residue_Icc_sub_le_one
#print axioms PsiQ2.card_zmodResidue_Icc_sub_le_one
#print axioms PsiQ2.sgCount_sub_root_mean_abs_le
#print axioms PsiQ2.sgNu_eq_rootcount_div_of_squarefree
#print axioms PsiQ2.sgCount_sub_sgNu_mean_abs_le_two_pow_primeFactors_card
#print axioms PsiQ2.sgBoundingSieve_rem_abs_le_two_pow_primeFactors_card
#print axioms PsiQ2.sgBoundingSieve_errSum_le_weighted_two_pow_primeFactors_card
#print axioms PsiQ2.primeReciprocalSum_eq_pi_div_add_integral
#print axioms PsiQ2.truncatedSelbergDenominator_pos
#print axioms PsiQ2.truncatedSelbergOptimalLambda_support
#print axioms PsiQ2.truncatedSelbergOptimalLambda_one
#print axioms PsiQ2.sum_nu_mul_truncatedSelbergOptimalLambda_eq_optimalX
#print axioms PsiQ2.mainSum_truncatedSelbergOptimalLambda
#print axioms PsiQ2.abs_truncatedSelbergOptimalLambda_le_one
#print axioms PsiQ2.card_divisors_eq_two_pow_primeFactors_card_of_squarefree
#print axioms PsiQ2.abs_lambdaSquared_le_card_divisors_sq
#print axioms PsiQ2.abs_lambdaSquared_le_four_pow_primeFactors_card_of_squarefree
#print axioms PsiQ2.lambdaSquared_eq_zero_of_sq_lt
#print axioms PsiQ2.piSG_le_truncated_optimal_parametric
#print axioms PsiQ2.sgBoundingSieve_errSum_truncatedOptimal_le_eight_pow_sum
#print axioms PsiQ2.two_pow_primeFactors_card_le_self
#print axioms PsiQ2.eight_pow_primeFactors_card_le_cube
#print axioms PsiQ2.sum_eight_pow_primeFactors_card_le_cutoff_pow_eight
#print axioms PsiQ2.piSG_le_truncated_optimal_crude_error

/- Brief 30 Sophie Germain sieve endpoints. -/

#print axioms PsiQ2.truncatedSelbergDenominator_eq_sum_squarefree
#print axioms PsiQ2.selbergTerms_ge_sum_rad
#print axioms PsiQ2.sum_h_ge_sum_tau_div_odd
#print axioms PsiQ2.sum_tau_div_odd_ge_sq
#print axioms PsiQ2.sum_inv_odd_ge_half_log
#print axioms PsiQ2.truncatedSelbergDenominator_ge_log_sq
#print axioms PsiQ2.piSG_le_8000_of_two_pow99_le
#print axioms PsiQ2.piSG_le
#print axioms PsiQ2.piSG_isBigO
#print axioms PsiQ2.piSG_isLittleO_primeCounting
#print axioms PsiQ2.piSG_le_20000_of_two_le
#print axioms PsiQ2.sg_log_fiber_sum_le
#print axioms PsiQ2.sum_inv_succ_sq_le_two
#print axioms PsiQ2.summable_inv_sophieGermain


/- Brief 31 almost-prime, progression-sieve, Mertens, and survivor-structure endpoints. -/

#print axioms PsiQ2.IsAlmostPrime
#print axioms PsiQ2.sgSurvivor
#print axioms PsiQ2.sgSurvivorCount
#print axioms PsiQ2.pow_le_list_prod_of_forall_le
#print axioms PsiQ2.z_succ_le_of_primeFactorsList_mem_of_survivor
#print axioms PsiQ2.z_succ_le_of_primeFactorsList_mem_of_survivor_two_mul_add_one
#print axioms PsiQ2.survivor_almostPrime
#print axioms PsiQ2.sgSurvivor_iff_coprime_primorial
#print axioms PsiQ2.sgSurvivorCount_eq_card_coprime_support
#print axioms PsiQ2.sgSurvivorCount_cast_eq_siftedSum
#print axioms PsiQ2.sgSiftedSum_le_truncated_optimal_crude_error
#print axioms PsiQ2.card_survivors_le
#print axioms PsiQ2.sgAPSieveSupport
#print axioms PsiQ2.sgAPBoundingSieve
#print axioms PsiQ2.sgAPSieve_multSum_eq_card
#print axioms PsiQ2.sgAP_zmod_filter_eq_crt_residue
#print axioms PsiQ2.sgAPFiber_eq_ite
#print axioms PsiQ2.sgAPCount_eq_sum_root_residue_cards
#print axioms PsiQ2.sgAPCount_eq_sum_crt_residue_cards
#print axioms PsiQ2.sgAPCount_sub_root_mean_abs_le
#print axioms PsiQ2.sgAPCount_sub_sgNu_mean_abs_le_two_pow_primeFactors_card
#print axioms PsiQ2.coprime_of_dvd_primorial_of_prime_lt
#print axioms PsiQ2.sgAPBoundingSieve_rem_abs_le_two_pow_primeFactors_card
#print axioms PsiQ2.sgAPBoundingSieve_errSum_le_weighted_two_pow_primeFactors_card
#print axioms PsiQ2.sgAPBoundingSieve_errSum_truncatedOptimal_le_eight_pow_sum
#print axioms PsiQ2.sgAPSiftedSum_le_truncated_optimal_crude_error
#print axioms PsiQ2.truncatedSelbergDenominator_sgAPBoundingSieve_eq
#print axioms PsiQ2.sgCompanionResidue
#print axioms PsiQ2.modEq_sgCompanionResidue_iff_dvd_two_mul_add_one
#print axioms PsiQ2.sgAPSurvivorCount
#print axioms PsiQ2.sgAPSurvivorCount_eq_card_coprime_support
#print axioms PsiQ2.sgAPSiftedSum_eq_card
#print axioms PsiQ2.sgAPSurvivorCount_cast_eq_siftedSum
#print axioms PsiQ2.piSGAP
#print axioms PsiQ2.piSGAP_le_add_one_add_APsurvivorCount
#print axioms PsiQ2.piSG_AP_le
#print axioms PsiQ2.primeCounting_le_eight_mul_div_log
#print axioms PsiQ2.primeCounting_floor_cast_eq_sum_ite
#print axioms PsiQ2.integrableOn_primeCounting_div_sq
#print axioms PsiQ2.primeCounting_div_sq_le_eight_inv_div_log
#print axioms PsiQ2.intervalIntegrable_primeCounting_div_sq
#print axioms PsiQ2.integrableOn_eight_inv_div_log
#print axioms PsiQ2.integral_primeCounting_div_sq_le_eight_loglog_sub
#print axioms PsiQ2.primeReciprocalSum_le_eight_log_log_add_twenty
#print axioms PsiQ2.primeReciprocalSum_sub_eq_pi_sub_add_integral
#print axioms PsiQ2.primeReciprocalSum_sub_le_eight_log_log_ratio_add_eight_inv_log
#print axioms PsiQ2.primeReciprocalSum_sub_eq_sum_prime_floor_Ioc
#print axioms PsiQ2.sgPrimePowerInterval
#print axioms PsiQ2.sgPrimePowerIntervalLarge
#print axioms PsiQ2.prime_of_mem_sgPrimePowerInterval
#print axioms PsiQ2.z_lt_of_mem_sgPrimePowerIntervalLarge
#print axioms PsiQ2.prime_of_mem_sgPrimePowerIntervalLarge
#print axioms PsiQ2.ne_two_of_mem_sgPrimePowerIntervalLarge
#print axioms PsiQ2.mem_sgPrimePowerInterval_le_self_of_beta_le_half
#print axioms PsiQ2.sgSurvivorFactorIntervalCount
#print axioms PsiQ2.sgSurvivorFactorIntervalCount_le_sum_piSGAP
#print axioms PsiQ2.sgSurvivorFactorIntervalCount_le_sum_piSGAP_large
#print axioms PsiQ2.sum_piSGAP_le_sum_truncated_error
#print axioms PsiQ2.sgSurvivorFactorIntervalCount_le_sgSurvivorCount
#print axioms PsiQ2.sgSurvivorFactorIntervalCount_le_width_bound
#print axioms PsiQ2.sum_piSGAP_le_const_mul_height_error_add_main_inverse_sum
#print axioms PsiQ2.sgSurvivorFactorIntervalCount_le_finite_AP_bound
#print axioms PsiQ2.sum_inv_sgPrimePowerInterval_eq_primeReciprocalSum_sub
#print axioms PsiQ2.log_log_rpow_ratio_eq_log_ratio
#print axioms PsiQ2.sgSurvivorFactorIntervalCount_le_finite_width_bound
#print axioms PsiQ2.sum_inv_sgPrimePowerInterval_le_width_mertens
#print axioms PsiQ2.sgSurvivorFactorIntervalCount_le_finite_width_bound_large
#print axioms PsiQ2.sgWidthQ0
#print axioms PsiQ2.sgWidthX0
#print axioms PsiQ2.sgMDyadic
#print axioms PsiQ2.sgWidthQ0_ge_self
#print axioms PsiQ2.sgWidthQ0_ge_thirtysix_pow
#print axioms PsiQ2.sgWidthQ0_ge_thirtysix
#print axioms PsiQ2.sgMDyadic_pos
#print axioms PsiQ2.sgMDyadic_ne_zero
#print axioms PsiQ2.sgMDyadic_powM_le
#print axioms PsiQ2.log_sgMDyadic
#print axioms PsiQ2.nat_succ_le_add_two_mul_div
#print axioms PsiQ2.sgWidthX0_pos
#print axioms PsiQ2.sgWidthQ0_le_log_div_of_width_threshold
#print axioms PsiQ2.width_cutoff_large
#print axioms PsiQ2.log_x_lt_width_factor_log_sgMDyadic
#print axioms PsiQ2.sq_log_x_le_width_factor_sq_mul_sgMDyadic
#print axioms PsiQ2.sgPrimePowerIntervalLarge_card_le_two_sqrt
#print axioms PsiQ2.width_constant_sq_le_sgMDyadic
#print axioms PsiQ2.width_error_factor_sq_le_x
#print axioms PsiQ2.width_error_factor_le_sqrt
#print axioms PsiQ2.width_power_error_mul_log_sq_le_x
#print axioms PsiQ2.width_power_error_le_x_div_log_sq
#print axioms PsiQ2.two_le_rpow_width_alpha
#print axioms PsiQ2.one_le_log_x_of_width_threshold
#print axioms PsiQ2.width_two_mul_x_div_denominator_le
#print axioms PsiQ2.sgSurvivorFactorIntervalCount_le_width_sieve_bound
#print axioms PsiQ2.exists_width_sieve_parameters
#print axioms PsiQ2.sgSurvivorFactorIntervalCount_le_width_sieve_bound_exists

/- Brief 32 Brun--Titchmarsh and full-population endpoints. -/

#print axioms PsiQ2.primorialExcept
#print axioms PsiQ2.primorialExcept_squarefree
#print axioms PsiQ2.primorialExcept_ne_zero
#print axioms PsiQ2.prime_dvd_primorialExcept_iff
#print axioms PsiQ2.apNu
#print axioms PsiQ2.apNu_mult
#print axioms PsiQ2.apNu_apply_prime
#print axioms PsiQ2.apNu_pos_of_prime
#print axioms PsiQ2.apNu_lt_one_of_prime
#print axioms PsiQ2.primesAPSieveSupport
#print axioms PsiQ2.primesAPBoundingSieve
#print axioms PsiQ2.primesAPSieve_multSum_eq_card
#print axioms PsiQ2.apNu_eq_inv_of_dvd_primorialExcept
#print axioms PsiQ2.primesAP_dvd_filter_eq_crt
#print axioms PsiQ2.primesAPBoundingSieve_rem_abs_le_one
#print axioms PsiQ2.primeCountingAP
#print axioms PsiQ2.coprime_primorialExcept_of_prime_gt
#print axioms PsiQ2.primesAPSiftedSum_eq_card
#print axioms PsiQ2.primeCountingAP_le_add_one_add_siftedSum
#print axioms PsiQ2.primeCountingAP_le_lambdaSquared_main_err
#print axioms PsiQ2.primeCountingAP_le_truncated_optimal_parametric
#print axioms PsiQ2.primesAP_errSum_truncatedOptimal_le_sixth_pow
#print axioms PsiQ2.apH
#print axioms PsiQ2.apH_apply_of_ne_zero
#print axioms PsiQ2.apH_one
#print axioms PsiQ2.apH_mul_of_ne_zero
#print axioms PsiQ2.apH_isMultiplicative
#print axioms PsiQ2.apH_prime_pow
#print axioms PsiQ2.apH_nonneg
#print axioms PsiQ2.apRadPowerSum
#print axioms PsiQ2.apRadPowerSum_apply
#print axioms PsiQ2.apRadPowerSum_one
#print axioms PsiQ2.ap_dvd_mul_of_coprime_pow_iff
#print axioms PsiQ2.apRadPowerSum_mul_of_coprime
#print axioms PsiQ2.apRadPowerSum_isMultiplicative
#print axioms PsiQ2.apRadPowerSum_eq_prod_primeFactors
#print axioms PsiQ2.apRadPowerSum_prime
#print axioms PsiQ2.apRadPowerSum_nonneg
#print axioms PsiQ2.sum_apNu_pow_succ_le_div_one_sub
#print axioms PsiQ2.primesAPBoundingSieve_selbergTerms_eq_prod
#print axioms PsiQ2.apRadPowerSum_le_primesAPSelbergTerms
#print axioms PsiQ2.apSquarefreeUpto
#print axioms PsiQ2.dvd_primorialExcept_of_squarefree_le_notdvd
#print axioms PsiQ2.truncatedSelbergDenominator_primesAP_eq_sum_squarefree_except
#print axioms PsiQ2.Icc_notdvd_subset_biUnion_powerBlock_except
#print axioms PsiQ2.sum_apH_Icc_notdvd_le_sum_squarefree_radPowerSum_except
#print axioms PsiQ2.sum_squarefree_radPowerSum_le_truncatedSelbergDenominator_primesAP
#print axioms PsiQ2.sum_apH_Icc_notdvd_le_truncatedSelbergDenominator_primesAP
#print axioms PsiQ2.Icc_filter_dvd_eq_image_mul
#print axioms PsiQ2.sum_inv_Icc_dvd_eq_sum_inv_mul
#print axioms PsiQ2.sum_inv_Icc_notdvd_eq_sub
#print axioms PsiQ2.harmonic_real_eq_sum_Icc
#print axioms PsiQ2.sum_inv_mul_eq_inv_mul_sum
#print axioms PsiQ2.log_natDiv_le_log
#print axioms PsiQ2.sum_inv_notdvd_ge_one_sub_inv_mul_log_sub_one
#print axioms PsiQ2.sum_apH_Icc_notdvd_eq_sum_inv
#print axioms PsiQ2.truncatedSelbergDenominator_primesAP_ge_log
#print axioms PsiQ2.apSeventhDyadic
#print axioms PsiQ2.apSeventhDyadic_pos
#print axioms PsiQ2.apSeventhDyadic_pow_seven_le
#print axioms PsiQ2.log_apSeventhDyadic_ge
#print axioms PsiQ2.log_le_rpow_div
#print axioms PsiQ2.primeCountingAP_le_truncated_optimal_crude
#print axioms PsiQ2.natCast_div_ge_half_div
#print axioms PsiQ2.rpow_le_mul_div_log_of_log_le_complement
#print axioms PsiQ2.apSeventhDyadic_cast_le_rpow_seventh
#print axioms PsiQ2.apSeventhDyadic_pow_six_le_rpow
#print axioms PsiQ2.log_apSeventhDyadic_ge_eighth_log_of_half
#print axioms PsiQ2.truncatedSelbergDenominator_primesAP_half_lower
#print axioms PsiQ2.apSeventhDyadic_pow_six_le_seven_mul_div_log
#print axioms PsiQ2.apSeventhDyadic_add_one_le_seven_thirds_mul_div_log
#print axioms PsiQ2.div_half_one_sub_inv_log_eq
#print axioms PsiQ2.primesAP_main_le_sixteen_target
#print axioms PsiQ2.div_log_le_brun_titchmarsh_scale
#print axioms PsiQ2.brunTitchmarshY0
#print axioms PsiQ2.primeCountingAP_le_twentySix
#print axioms PsiQ2.primeCountingAP_le
#print axioms PsiQ2.sgFactorIntervalCount
#print axioms PsiQ2.sgFactorIntervalCount_le_sum_primeCountingAP
#print axioms PsiQ2.not_dvd_sgCompanionResidue
#print axioms PsiQ2.mem_sgPrimePowerInterval_cast_le_rpow
#print axioms PsiQ2.log_div_ge_one_sub_mul_log_of_le_rpow
#print axioms PsiQ2.rpow_one_sub_le_div_of_le_rpow
#print axioms PsiQ2.primeCountingAP_sgCompanion_le_width_pointwise
#print axioms PsiQ2.sgFactorIntervalX0
#print axioms PsiQ2.brunTitchmarsh_input_of_mem_sgPrimePowerInterval
#print axioms PsiQ2.sgFactorIntervalCount_le_width_factor_mul_sum_inv
#print axioms PsiQ2.sgFactorIntervalCount_le_width_witness
#print axioms PsiQ2.sgAlphaWidthWitness
#print axioms PsiQ2.sgAlphaWidthWitness_ge_nineteen
#print axioms PsiQ2.one_div_sgAlphaWidthWitness_lt
#print axioms PsiQ2.sgFactorIntervalCutoff
#print axioms PsiQ2.sgFactorIntervalCount_le
#print axioms PsiQ2.exists_width_witness
#print axioms PsiQ2.sgFactorIntervalCount_le_eventually
#print axioms PsiQ2.sgFactorIntervalCount_isBigO
/- Brief 33 divisor-error, rough-companion, and hyperbola declarations. -/

#print axioms PsiQ2.tauSix
#print axioms PsiQ2.tauSix_eq_six_pow_primeFactors_card_of_squarefree
#print axioms PsiQ2.abs_lambdaSquared_le_three_pow_primeFactors_card_of_squarefree
#print axioms PsiQ2.sgBoundingSieve_errSum_truncatedOptimal_le_six_pow_sum
#print axioms PsiQ2.positiveMulTupleLE
#print axioms PsiQ2.mem_positiveMulTupleLE
#print axioms PsiQ2.prod_pos_of_mem_positiveMulTupleLE
#print axioms PsiQ2.prod_mem_Icc_of_mem_positiveMulTupleLE
#print axioms PsiQ2.coord_le_prod_of_mem_positiveMulTupleLE
#print axioms PsiQ2.orderedFactorizationCount
#print axioms PsiQ2.tauSix_eq_orderedFactorizationCount_six
#print axioms PsiQ2.filter_positiveMulTupleLE_prod_eq_finMulAntidiag
#print axioms PsiQ2.sum_orderedFactorizationCount_eq_card_positiveMulTupleLE
#print axioms PsiQ2.card_positiveMulTupleLE_one_le
#print axioms PsiQ2.card_positiveMulTupleLE_head_fiber_le
#print axioms PsiQ2.card_positiveMulTupleLE_succ_le_sum
#print axioms PsiQ2.harmonic_mono
#print axioms PsiQ2.harmonic_nonneg
#print axioms PsiQ2.harmonic_cast_real_eq_sum_inv_Icc
#print axioms PsiQ2.card_positiveMulTupleLE_le_mul_harmonic_pow
#print axioms PsiQ2.card_positiveMulTupleLE_le_mul_one_add_log_pow
#print axioms PsiQ2.sum_tauSix_le_mul_one_add_log_pow_five
#print axioms PsiQ2.sum_squarefree_six_pow_primeFactors_card_le
#print axioms PsiQ2.minFacAbove
#print axioms PsiQ2.minFacAboveNat
#print axioms PsiQ2.omega_lt_of_minFacAboveNat_of_pow_gt
#print axioms PsiQ2.floor_add_one_le_of_real_lt
#print axioms PsiQ2.omega_companion_le_of_rough
#print axioms PsiQ2.roughCompanionCount
#print axioms PsiQ2.P2CompanionCount
#print axioms PsiQ2.sgMDyadic_eighth_pow_mul_log_sq_le_x
#print axioms PsiQ2.sgMDyadic_eighth_pow_le_x_div_log_sq
#print axioms PsiQ2.sgSurvivorCount_le_width_sieve_bound
#print axioms PsiQ2.sgMDyadic_lt_rpow_of_inv_lt
#print axioms PsiQ2.roughCompanionCount_le_survivor_add_height
#print axioms PsiQ2.roughCompanionCount_le_width_sieve_bound
#print axioms PsiQ2.P2CompanionCount_le_roughCompanionCount
#print axioms PsiQ2.sgRoughWidthWitness
#print axioms PsiQ2.sgRoughWidthWitness_ge_nineteen
#print axioms PsiQ2.one_div_sgRoughWidthWitness_lt
#print axioms PsiQ2.roughCompanionConstant
#print axioms PsiQ2.roughCompanionCutoff
#print axioms PsiQ2.roughCompanionCount_le
#print axioms PsiQ2.roughCompanionCount_le_eventually
#print axioms PsiQ2.P2CompanionConstant
#print axioms PsiQ2.P2CompanionCutoff
#print axioms PsiQ2.P2CompanionCount_le
#print axioms PsiQ2.oddHyperbolaPairs
#print axioms PsiQ2.mem_oddHyperbolaPairs
#print axioms PsiQ2.oddHyperbolaPairs_eq_biUnion_divisorsAntidiagonal
#print axioms PsiQ2.oddHyperbolaLeft
#print axioms PsiQ2.oddHyperbolaRight
#print axioms PsiQ2.oddHyperbolaPairs_eq_left_union_right
#print axioms PsiQ2.oddHyperbolaLeft_inter_right_eq_pairBox
#print axioms PsiQ2.filter_oddUpto_mul_le_eq_oddUpto_div
#print axioms PsiQ2.oddHyperbolaRectangleSum
#print axioms PsiQ2.oddHyperbolaLeft_eq_product_filter
#print axioms PsiQ2.sum_oddHyperbolaLeft_eq_rectangleSum
#print axioms PsiQ2.oddHyperbolaRight_eq_product_filter
#print axioms PsiQ2.sum_oddHyperbolaRight_eq_rectangleSum
#print axioms PsiQ2.sum_oddHyperbolaPairs_eq_two_mul_rectangle_sub_sq
#print axioms PsiQ2.sum_oddHyperbolaPairs_eq_sum_odd_tau_div
#print axioms PsiQ2.sgOddSquareSide_eq_oddUpto_sqrt
#print axioms PsiQ2.integral_log_div_self
#print axioms PsiQ2.sum_Ico_three_log_div_succ_le
#print axioms PsiQ2.log_div_nat_succ_le_one
#print axioms PsiQ2.sum_range_log_div_succ_le_half_log_sq_add_six
#print axioms PsiQ2.sum_range_inv_sq_succ_le_two
#print axioms PsiQ2.inv_odd_le_half_inv_succ_add_half_inv_sq
#print axioms PsiQ2.sum_inv_odd_le_three_halves_add_half_log
#print axioms PsiQ2.oddLogDivSum
#print axioms PsiQ2.log_div_odd_term_le_half_log_div_succ_add_two_div_succ
#print axioms PsiQ2.oddLogDivSum_le_quarter_log_sq_add_two_log_add_five
#print axioms PsiQ2.real_div_two_mul_le_nat_div
#print axioms PsiQ2.log_real_div_sub_log_two_le_log_nat_div
#print axioms PsiQ2.half_log_sub_two_mul_recip_sub_logdiv_le_rectangle
#print axioms PsiQ2.half_real_sqrt_le_nat_sqrt_cast
#print axioms PsiQ2.half_log_sub_two_le_log_nat_sqrt_div_two
#print axioms PsiQ2.log_nat_sqrt_le_half_log
#print axioms PsiQ2.eighth_log_sq_sub_four_log_sub_seven_le_sum_oddHyperbolaPairs
#print axioms PsiQ2.eighth_log_sq_sub_four_log_sub_seven_le_sum_odd_tau_div
#print axioms PsiQ2.truncatedSelbergDenominator_ge_hyperbola_log_sq
#print axioms PsiQ2.truncatedSelbergDenominator_ge_sixteenth_log_sq_of_seventy_le_log


/- Brief 33 fixed-dyadic sharpened upper-bound declarations. -/

#print axioms PsiQ2.primorial_truncated_six_pow_sum_le
#print axioms PsiQ2.piSG_le_truncated_optimal_sharpened_error
#print axioms PsiQ2.sgFortyEightDyadic
#print axioms PsiQ2.sgSharperX0
#print axioms PsiQ2.sgFortyEightDyadic_pos
#print axioms PsiQ2.sgFortyEightDyadic_ne_zero
#print axioms PsiQ2.sgSharperX0_pos
#print axioms PsiQ2.natLog_ge_8192_of_sgSharperX0_le
#print axioms PsiQ2.sgFortyEightDyadic_pow25_le_x_pow12
#print axioms PsiQ2.sgFortyEightDyadic_sq_le_x
#print axioms PsiQ2.pow175_le_two_pow_sub126_of_8192_le
#print axioms PsiQ2.pow6_le_two_pow_pred_of_64_le
#print axioms PsiQ2.log_two_lt_one
#print axioms PsiQ2.log_x_lt_natLog_succ
#print axioms PsiQ2.two_pow125_mul_log_pow175_le_x
#print axioms PsiQ2.sq_log_x_le_sgFortyEightDyadic
#print axioms PsiQ2.sgFortyEightDyadic_add_one_le_two_mul_x_div_log_sq
#print axioms PsiQ2.two_le_x_of_sgSharperX0_le
#print axioms PsiQ2.one_lt_real_x_of_sgSharperX0_le
#print axioms PsiQ2.one_le_log_x_of_sgSharperX0_le
#print axioms PsiQ2.sgFortyEightDyadic_error_le_x_div_log_sq
#print axioms PsiQ2.log_sgFortyEightDyadic
#print axioms PsiQ2.log_x_lt_natLog_succ_mul_log_two
#print axioms PsiQ2.nineteen_forty_log_x_le_log_sgFortyEightDyadic
#print axioms PsiQ2.log_sgFortyEightDyadic_ge_2594
#print axioms PsiQ2.truncatedSelbergDenominator_ge_ten_div_eightyone_log_sq
#print axioms PsiQ2.sgFortyEightDyadic_256_le
#print axioms PsiQ2.sgFortyEightDyadic_main_term_le
#print axioms PsiQ2.piSG_le_forty_of_sgSharperX0_le
#print axioms PsiQ2.piSG_le_forty

/- Brief 34 denominator lower-bound declarations. -/

#print axioms PsiQ2.sum_range_inv_two_mul_add_one_eq_harmonic_sub_rat
#print axioms PsiQ2.sum_range_inv_two_mul_add_one_eq_harmonic_sub
#print axioms PsiQ2.sum_inv_odd_eq_harmonic_sub
#print axioms PsiQ2.harmonic_lt_eulerMascheroni_add_log_succ
#print axioms PsiQ2.eulerMascheroni_add_log_le_harmonic
#print axioms PsiQ2.half_log_add_nine_sixteenth_le_sum_inv_odd
#print axioms PsiQ2.sum_inv_odd_le_half_log_add_three_quarters
#print axioms PsiQ2.logDivSuccSum_succ
#print axioms PsiQ2.log_div_two_mul_succ_cancel
#print axioms PsiQ2.sum_range_log_div_two_mul_add_one_eq_weighted_sub
#print axioms PsiQ2.logDivSuccSum_eq_sum_Icc
#print axioms PsiQ2.integral_four_log_div_le_tail
#print axioms PsiQ2.tail_log_div_le_logDivSuccSum
#print axioms PsiQ2.log_four_sq_div_two_le_one
#print axioms PsiQ2.half_log_sq_sub_one_le_logDivSuccSum
#print axioms PsiQ2.logDivSuccSum_le_half_log_sq_add_two
#print axioms PsiQ2.oddLogDivSum_eq_range_weighted
#print axioms PsiQ2.oddLogDivSum_le_quarter_log_sq_add_half_log_add_seven
#print axioms PsiQ2.half_log_add_margin_mul_recip_sub_logdiv_le_rectangle
#print axioms PsiQ2.half_log_sub_inv_nat_sqrt_le_log_nat_sqrt
#print axioms PsiQ2.oddTauSum_ge_log_sq_div_eight
#print axioms PsiQ2.sgH_two
#print axioms PsiQ2.even_upto_eq_image_two
#print axioms PsiQ2.sum_sgH_even_upto
#print axioms PsiQ2.sgHIccSum_eq_odd_add_half_div_two
#print axioms PsiQ2.sgHIccSum_two_pow_eq_odd_add_half_pred
#print axioms PsiQ2.log_two_pow_nat
#print axioms PsiQ2.sgHOddSum_le_sgHIccSum
#print axioms PsiQ2.oddTau_lower_le_sgHOddSum_two_pow
#print axioms PsiQ2.sgHIccSum_two_pow32_base
#print axioms PsiQ2.sgHIccSum_two_pow_ge_quarter_log_sq_sub_log
#print axioms PsiQ2.truncatedSelbergDenominator_ge_log_sq_div_four_sub_log

/- Brief 34 free-exponent threshold declarations. -/

#print axioms PsiQ2.piSG_le_of_denominator_bound
#print axioms PsiQ2.pow7_le_two_pow_sub35_of_80_le
#print axioms PsiQ2.dyadic_error_kernel_aux
#print axioms PsiQ2.one_div_mul_main_le_of_log_ratio
#print axioms PsiQ2.dyadic_error_component_le_of_two_pow35_kernel
#print axioms PsiQ2.dyadic_height_le_error_term
#print axioms PsiQ2.sg512_log_ratio_le_1539_640
#print axioms PsiQ2.sg512_denominator_ge_243_1000_log_sq
#print axioms PsiQ2.sg512_error_le_one_div_1000
#print axioms PsiQ2.piSG_le_24_of_two_pow512_le
#print axioms PsiQ2.sg1024_log_ratio_le_3075_1408
#print axioms PsiQ2.sg1024_denominator_ge_245_1000_log_sq
#print axioms PsiQ2.sg1024_error_le_one_div_1000
#print axioms PsiQ2.piSG_le_20_of_two_pow1024_le

/- Brief 35 low-threshold kernel and fixed-interval declarations. -/

#print axioms PsiQ2.pow7_le_mul_two_pow_of_base
#print axioms PsiQ2.dyadic_error_kernel_mul_aux
#print axioms PsiQ2.dyadic_error_component_le_of_mul_kernel
#print axioms PsiQ2.sg256_log_ratio_le_51_20
#print axioms PsiQ2.sg256_denominator_ge_235_1000_log_sq
#print axioms PsiQ2.sg256_error_le_one
#print axioms PsiQ2.piSG_le_30_of_two_pow256_le
#print axioms PsiQ2.sg160_log_ratio_le_29_10
#print axioms PsiQ2.sg160_denominator_ge_224_1000_log_sq
#print axioms PsiQ2.sg160_error_le_one
#print axioms PsiQ2.piSG_le_40_of_two_pow160_le
#print axioms PsiQ2.fixedDyadicIntervalConstant
#print axioms PsiQ2.le_mul_scale_of_sq_le
#print axioms PsiQ2.div_const_le_ratio_scale
#print axioms PsiQ2.piSG_le_of_fixed_dyadic_interval
#print axioms PsiQ2.fixedDyadicIntervalConstantUpper
#print axioms PsiQ2.fixedConstant_le_upper
#print axioms PsiQ2.fixedIntervalConst_32_99_100_le_80
#print axioms PsiQ2.fixedIntervalConst_32_100_102_le_80
#print axioms PsiQ2.fixedIntervalConst_32_102_104_le_80
#print axioms PsiQ2.fixedIntervalConst_33_104_106_le_80
#print axioms PsiQ2.fixedIntervalConst_33_106_110_le_80
#print axioms PsiQ2.fixedIntervalConst_33_110_128_le_80
#print axioms PsiQ2.fixedIntervalConst_40_128_160_le_80
#print axioms PsiQ2.piSG_le_80_of_two_pow99_le

/- Brief 36 clean denominator and explicit-threshold declarations. -/

#print axioms PsiQ2.half_log_succ_add_c_le_sum_inv_odd
#print axioms PsiQ2.log_div_ge_telescope_step
#print axioms PsiQ2.sum_odd_three_le_log_div_ge
#print axioms PsiQ2.sum_odd_log_div_ge
#print axioms PsiQ2.sum_odd_tau_div_eq_sum_odd_rows
#print axioms PsiQ2.oddTauSum_ge_log_sq_div_eight_add_linear
#print axioms PsiQ2.sgHIccSum_two_pow_ge_quarter_log_sq_add
#print axioms PsiQ2.truncatedSelbergDenominator_ge_log_sq_div_four
#print axioms PsiQ2.fixedDyadicIntervalConstantClean
#print axioms PsiQ2.piSG_le_of_fixed_dyadic_interval_clean
#print axioms PsiQ2.fixedDyadicIntervalConstantCleanUpper
#print axioms PsiQ2.fixedConstantClean_le_upper
#print axioms PsiQ2.piSG_le_40_of_two_pow128_le
#print axioms PsiQ2.piSG_le_48_of_two_pow99_le
#print axioms PsiQ2.card_filter_mod_mem_le
#print axioms PsiQ2.piSG_le_card_add
#print axioms PsiQ2.piSG_le_half_add
#print axioms PsiQ2.piSG_le_sixth_add
#print axioms PsiQ2.piSG_le_tenth_add
#print axioms PsiQ2.log_sq_le_self
#print axioms PsiQ2.piSG_le_of_small_range
#print axioms PsiQ2.piSG_le_of_small_range_half
#print axioms PsiQ2.piSG_le_of_small_range_sixth
#print axioms PsiQ2.piSG_le_of_small_range_tenth
#print axioms PsiQ2.piSG_le_of_interval_numeric
#print axioms PsiQ2.piSG_le_const_mono
#print axioms PsiQ2.piSG_le_200_of_two_le
#print axioms PsiQ2.piSG_le_150_of_two_le
#print axioms PsiQ2.piSG_le_110_of_two_le
#print axioms PsiQ2.piSG_le_100_of_two_le
#print axioms PsiQ2.piSG_le_40_of_two_pow160_le_fallback
#print axioms PsiQ2.sg160_clean_denominator_ge_quarter_log_sq


/- Brief 39 declarations. -/
#print axioms PsiQ2.sgCop6Upto
#print axioms PsiQ2.coprime_six_iff_mod
#print axioms PsiQ2.coprime_six_chain_one
#print axioms PsiQ2.coprime_six_chain_five
#print axioms PsiQ2.sgCop6Upto_pos
#print axioms PsiQ2.sgCop6Upto_le
#print axioms PsiQ2.sgCop6Upto_coprime
#print axioms PsiQ2.cop6_chains_disjoint
#print axioms PsiQ2.cop6_chain_one_subset
#print axioms PsiQ2.cop6_chain_five_subset
#print axioms PsiQ2.sixth_log_step
#print axioms PsiQ2.chain_tail_log_le_sum_inv
#print axioms PsiQ2.sgCop6Upto_eq_images
#print axioms PsiQ2.cop6_chain_images_disjoint
#print axioms PsiQ2.cop6_inv_sum_eq_chain_sums
#print axioms PsiQ2.six_mul_count_one_ge
#print axioms PsiQ2.six_mul_count_five_ge
#print axioms PsiQ2.cop6_chain_inv_ge
#print axioms PsiQ2.log_five_le_thirtythree_twenty
#print axioms PsiQ2.log_seven_add_log_eleven_le
#print axioms PsiQ2.sgCop6Upto_eq_singleton_of_lt_five
#print axioms PsiQ2.third_log_succ_add_c_le_sum_inv_cop6
#print axioms PsiQ2.sgLogTelescopeF6
#print axioms PsiQ2.log_div_ge_telescope_step6
#print axioms PsiQ2.sgCop6LogRatioSum
#print axioms PsiQ2.cop6_weighted_sum_eq_chain_sums
#print axioms PsiQ2.sum_range_telescope_reverse
#print axioms PsiQ2.cop6_chain_weighted_segment_ge
#print axioms PsiQ2.cop6_chain_weighted_lower
#print axioms PsiQ2.cop6_weighted_lower
#print axioms PsiQ2.cop6HyperbolaPairs
#print axioms PsiQ2.mem_cop6HyperbolaPairs
#print axioms PsiQ2.coprime_six_of_dvd
#print axioms PsiQ2.cop6HyperbolaPairs_eq_biUnion_divisorsAntidiagonal
#print axioms PsiQ2.sum_cop6HyperbolaPairs_eq_sum_cop6_tau_div
#print axioms PsiQ2.filter_cop6Upto_mul_le_eq_cop6Upto_div
#print axioms PsiQ2.sum_cop6_tau_div_eq_sum_cop6_rows
#print axioms PsiQ2.third_log_ratio_add_c_mul_sum_inv_cop6_le_sum_cop6_tau_div
#print axioms PsiQ2.cop6TauSum_ge_log_sq_div_eighteen_add_linear
#print axioms PsiQ2.sgH_three
#print axioms PsiQ2.sgHCop6Sum
#print axioms PsiQ2.sgCop6Upto_odd
#print axioms PsiQ2.coprime_six_iff_not_three_dvd_of_odd
#print axioms PsiQ2.card_divisors_div_le_sgH_of_cop6
#print axioms PsiQ2.sum_cop6_tau_div_le_sgHCop6Sum
#print axioms PsiQ2.filter_oddUpto_not_three_dvd_eq_cop6Upto
#print axioms PsiQ2.filter_oddUpto_three_dvd_eq_image
#print axioms PsiQ2.sgHOddSum_eq_cop6_add_two_thirds
#print axioms PsiQ2.one_sub_inv_le_log
#print axioms PsiQ2.log_eightyone_eighty_le
#print axioms PsiQ2.one_eightyone_le_log_eightyone_eighty
#print axioms PsiQ2.log_fortynine_fortyeight_le
#print axioms PsiQ2.one_fortynine_le_log_fortynine_fortyeight
#print axioms PsiQ2.log_1331_1296_le
#print axioms PsiQ2.thirtyfive_1331_le_log_1331_1296
#print axioms PsiQ2.log_five_eq_aux
#print axioms PsiQ2.log_seven_eq_aux
#print axioms PsiQ2.log_eleven_eq_aux
#print axioms PsiQ2.log_five_lt_d4
#print axioms PsiQ2.log_five_gt_d4
#print axioms PsiQ2.log_seven_lt_d4
#print axioms PsiQ2.log_seven_gt_d4
#print axioms PsiQ2.log_eleven_lt_d4
#print axioms PsiQ2.log_eleven_gt_d4
#print axioms PsiQ2.log_ten_thirds_eq
#print axioms PsiQ2.log_ten_thirds_lt_d4
#print axioms PsiQ2.log_ten_thirds_gt_d4
#print axioms PsiQ2.sgH_five
#print axioms PsiQ2.sgH_seven
#print axioms PsiQ2.sgH_eleven
#print axioms PsiQ2.sgH_thirteen
#print axioms PsiQ2.sgH_seventeen
#print axioms PsiQ2.sgH_nineteen
#print axioms PsiQ2.sgH_nine
#print axioms PsiQ2.sgH_fifteen
#print axioms PsiQ2.sgHOddSum_eight
#print axioms PsiQ2.sgOddUpto_seven_eq_eight
#print axioms PsiQ2.sgHOddSum_ten
#print axioms PsiQ2.sgOddUpto_nine_eq_ten
#print axioms PsiQ2.sgHOddSum_twelve
#print axioms PsiQ2.sgOddUpto_eleven_eq_twelve
#print axioms PsiQ2.sgHOddSum_fourteen
#print axioms PsiQ2.sgOddUpto_thirteen_eq_fourteen
#print axioms PsiQ2.sgHOddSum_sixteen
#print axioms PsiQ2.sgOddUpto_fifteen_eq_sixteen
#print axioms PsiQ2.sgHOddSum_eighteen
#print axioms PsiQ2.sgOddUpto_seventeen_eq_eighteen
#print axioms PsiQ2.sgHOddSum_twenty
#print axioms PsiQ2.sgOddUpto_nineteen_eq_twenty
#print axioms PsiQ2.strip3g1
#print axioms PsiQ2.strip3g0
#print axioms PsiQ2.strip3_step_algebra
#print axioms PsiQ2.strip3_conv_factor
#print axioms PsiQ2.strip3g1_pos
#print axioms PsiQ2.strip3g1_gt
#print axioms PsiQ2.strip3g1_lt
#print axioms PsiQ2.strip3g0_lt
#print axioms PsiQ2.strip3G_mono
#print axioms PsiQ2.strip3_base_eight
#print axioms PsiQ2.strip3_base_ten
#print axioms PsiQ2.strip3_base_twelve
#print axioms PsiQ2.strip3_base_fourteen
#print axioms PsiQ2.strip3_base_sixteen
#print axioms PsiQ2.strip3_base_eighteen
#print axioms PsiQ2.strip3_base_twenty
#print axioms PsiQ2.sgHOddSum_ge_log_sq_div_six_add_linear
#print axioms PsiQ2.strip2f1
#print axioms PsiQ2.strip2f0
#print axioms PsiQ2.strip2_step_algebra
#print axioms PsiQ2.strip2f1_gt
#print axioms PsiQ2.strip2f1_lt
#print axioms PsiQ2.strip3g0_gt
#print axioms PsiQ2.strip2f0_lt
#print axioms PsiQ2.sgHIccSum_four
#print axioms PsiQ2.sgHIccSum_two_pow_ge_refined
#print axioms PsiQ2.truncatedSelbergDenominator_ge_refined
#print axioms PsiQ2.strip2f0_gt
#print axioms PsiQ2.strip2D_pos
#print axioms PsiQ2.fixedDyadicIntervalConstantRefined
#print axioms PsiQ2.piSG_le_of_fixed_dyadic_interval_refined
#print axioms PsiQ2.fixedDyadicIntervalConstantRefinedUpper
#print axioms PsiQ2.fixedConstantRefined_le_upper
#print axioms PsiQ2.piSG_le_of_interval_numeric_refined
#print axioms PsiQ2.fixedIntervalRefinedConst_7_38_39_le_84
#print axioms PsiQ2.fixedIntervalRefinedConst_7_39_40_le_84
#print axioms PsiQ2.fixedIntervalRefinedConst_8_40_41_le_84
#print axioms PsiQ2.fixedIntervalRefinedConst_8_41_43_le_84
#print axioms PsiQ2.fixedIntervalRefinedConst_9_43_45_le_84
#print axioms PsiQ2.fixedIntervalRefinedConst_9_45_48_le_84
#print axioms PsiQ2.fixedIntervalRefinedConst_10_48_53_le_84
#print axioms PsiQ2.fixedIntervalRefinedConst_12_53_62_le_84
#print axioms PsiQ2.fixedIntervalRefinedConst_15_62_78_le_84
#print axioms PsiQ2.fixedIntervalRefinedConst_19_78_99_le_84
#print axioms PsiQ2.fixedIntervalRefinedConst_30_99_106_le_40
#print axioms PsiQ2.fixedIntervalRefinedConst_33_106_117_le_40
#print axioms PsiQ2.fixedIntervalRefinedConst_38_117_134_le_40
#print axioms PsiQ2.fixedIntervalRefinedConst_45_134_160_le_40
#print axioms PsiQ2.one_div_le_log_div_pred
#print axioms PsiQ2.pow_diff_factor
#print axioms PsiQ2.sum_Icc_two_diff_telescope
#print axioms PsiQ2.weighted_log_telescope
#print axioms PsiQ2.weightedHarmonic_le
#print axioms PsiQ2.mul_pow_log_mono
#print axioms PsiQ2.scaled_mul_pow_log_mono
#print axioms PsiQ2.transport_two
#print axioms PsiQ2.transport_three
#print axioms PsiQ2.transport_four
#print axioms PsiQ2.transport_five
#print axioms PsiQ2.card_two_refined
#print axioms PsiQ2.card_three_refined
#print axioms PsiQ2.card_four_refined
#print axioms PsiQ2.card_five_refined
#print axioms PsiQ2.card_six_refined
#print axioms PsiQ2.sum_tauSix_le_refined
#print axioms PsiQ2.sum_squarefree_six_pow_primeFactors_card_le_refined
#print axioms PsiQ2.sgRemPoly6
#print axioms PsiQ2.sgRemPoly6_apply
#print axioms PsiQ2.sgRemPoly6_nonneg
#print axioms PsiQ2.sgRemPoly6_mono
#print axioms PsiQ2.primorial_truncated_six_pow_sum_le_refined
#print axioms PsiQ2.piSG_le_truncated_optimal_refined_error
#print axioms PsiQ2.piSG_le_of_denominator_bound_refined
#print axioms PsiQ2.fixedDyadicIntervalConstant40
#print axioms PsiQ2.piSG_le_of_fixed_dyadic_interval_40
#print axioms PsiQ2.fixedDyadicIntervalConstant40Upper
#print axioms PsiQ2.fixedConstant40_le_upper
#print axioms PsiQ2.piSG_le_of_interval_numeric_40
#print axioms PsiQ2.fixedIntervalConst40_7_32_33_le_64
#print axioms PsiQ2.fixedIntervalConst40_7_33_34_le_64
#print axioms PsiQ2.fixedIntervalConst40_7_34_35_le_64
#print axioms PsiQ2.fixedIntervalConst40_8_35_36_le_64
#print axioms PsiQ2.fixedIntervalConst40_8_36_38_le_64
#print axioms PsiQ2.fixedIntervalConst40_9_38_40_le_64
#print axioms PsiQ2.fixedIntervalConst40_9_40_42_le_64
#print axioms PsiQ2.fixedIntervalConst40_10_42_46_le_64
#print axioms PsiQ2.fixedIntervalConst40_11_46_51_le_64
#print axioms PsiQ2.fixedIntervalConst40_13_51_59_le_64
#print axioms PsiQ2.fixedIntervalConst40_16_59_72_le_64
#print axioms PsiQ2.fixedIntervalConst40_21_72_95_le_64
#print axioms PsiQ2.fixedIntervalConst40_22_95_99_le_64
#print axioms PsiQ2.fixedIntervalConst40_32_99_100_le_30
#print axioms PsiQ2.fixedIntervalConst40_33_100_102_le_30
#print axioms PsiQ2.fixedIntervalConst40_34_102_105_le_30
#print axioms PsiQ2.fixedIntervalConst40_35_105_108_le_30
#print axioms PsiQ2.fixedIntervalConst40_37_108_113_le_30
#print axioms PsiQ2.fixedIntervalConst40_39_113_120_le_30
#print axioms PsiQ2.fixedIntervalConst40_42_120_129_le_30
#print axioms PsiQ2.fixedIntervalConst40_46_129_142_le_30
#print axioms PsiQ2.fixedIntervalConst40_52_142_160_le_30
#print axioms PsiQ2.piSG_le_64_of_two_le
#print axioms PsiQ2.piSG_le_70_of_two_le
#print axioms PsiQ2.piSG_le_80_of_two_le
#print axioms PsiQ2.sgRemPoly6_le_one_add_pow5
#print axioms PsiQ2.sg160_refined_denominator_ge_13_40_log_sq
#print axioms PsiQ2.piSG_le_28_of_two_pow160_le
#print axioms PsiQ2.piSG_le_30_of_two_pow99_le
#print axioms PsiQ2.sgResidues210
#print axioms PsiQ2.card_filter_mod_two_ten_le
#print axioms PsiQ2.filter_two_ten_card_le
#print axioms PsiQ2.piSG_le_card_add_two_ten
#print axioms PsiQ2.sg_mem_residues_two_ten
#print axioms PsiQ2.piSG_nat_le_fourteenth
#print axioms PsiQ2.piSG_le_fourteenth_add
#print axioms PsiQ2.fixedIntervalConst41_9_39_40_le_59
#print axioms PsiQ2.fixedIntervalConst41_9_40_41_le_59
#print axioms PsiQ2.fixedIntervalConst41_10_41_42_le_59
#print axioms PsiQ2.fixedIntervalConst41_10_42_44_le_59
#print axioms PsiQ2.fixedIntervalConst41_11_44_47_le_59
#print axioms PsiQ2.fixedIntervalConst41_12_47_51_le_59
#print axioms PsiQ2.fixedIntervalConst41_13_51_56_le_59
#print axioms PsiQ2.fixedIntervalConst41_15_56_65_le_59
#print axioms PsiQ2.fixedIntervalConst41_19_65_79_le_59
#print axioms PsiQ2.fixedIntervalConst41_23_79_99_le_59
#print axioms PsiQ2.piSG_le_59_of_two_le
#print axioms PsiQ2.piSG_le_60_of_two_le

/-! Brief 42: the family bound, the closed form, the 46 cover and the 28 tails. -/

#print axioms PsiQ2.mem_powerBlock_sgRad_of_le
#print axioms PsiQ2.finset_subset_biUnion_powerBlock
#print axioms PsiQ2.sum_squarefree_radPowerSum_le_truncatedSelbergDenominator_of_M
#print axioms PsiQ2.sum_sgH_finset_le_truncatedSelbergDenominator
#print axioms PsiQ2.sgH_two_pow
#print axioms PsiQ2.sgH_three_pow
#print axioms PsiQ2.fam_factorization_two
#print axioms PsiQ2.fam_factorization_three
#print axioms PsiQ2.fam_inj_of_coprime
#print axioms PsiQ2.not_dvd_two_of_coprime6
#print axioms PsiQ2.not_dvd_three_of_coprime6
#print axioms PsiQ2.not_dvd_three_two_pow
#print axioms PsiQ2.not_dvd_two_three_pow
#print axioms PsiQ2.sgFamOne
#print axioms PsiQ2.sgFamTwo
#print axioms PsiQ2.sgFamThree
#print axioms PsiQ2.sgFamFour
#print axioms PsiQ2.sgFamily
#print axioms PsiQ2.dvd_two_of_mem_famTwo
#print axioms PsiQ2.not_dvd_three_of_mem_famTwo
#print axioms PsiQ2.not_dvd_two_of_mem_famThree
#print axioms PsiQ2.dvd_three_of_mem_famThree
#print axioms PsiQ2.dvd_two_of_mem_famFour
#print axioms PsiQ2.dvd_three_of_mem_famFour
#print axioms PsiQ2.disjoint_famOne_famTwo
#print axioms PsiQ2.disjoint_famOne_famThree
#print axioms PsiQ2.disjoint_famOne_famFour
#print axioms PsiQ2.disjoint_famTwo_famThree
#print axioms PsiQ2.disjoint_famTwo_famFour
#print axioms PsiQ2.disjoint_famThree_famFour
#print axioms PsiQ2.geom_half_sum
#print axioms PsiQ2.geom_twothirds_sum
#print axioms PsiQ2.sum_sgH_famOne
#print axioms PsiQ2.sum_sgH_famTwo
#print axioms PsiQ2.sum_sgH_famThree
#print axioms PsiQ2.sum_sgH_famFour
#print axioms PsiQ2.sgRad_two_pow_mul
#print axioms PsiQ2.sgRad_three_pow_mul
#print axioms PsiQ2.sgRad_two_pow_three_pow_mul
#print axioms PsiQ2.sgRad_le_of_mem_famOne
#print axioms PsiQ2.sgRad_le_of_mem_famTwo
#print axioms PsiQ2.sgRad_le_of_mem_famThree
#print axioms PsiQ2.sgRad_le_of_mem_famFour
#print axioms PsiQ2.pos_of_mem_famTwo
#print axioms PsiQ2.pos_of_mem_famThree
#print axioms PsiQ2.pos_of_mem_famFour
#print axioms PsiQ2.famOne_le_of_mem
#print axioms PsiQ2.famTwo_le_of_mem
#print axioms PsiQ2.famThree_le_of_mem
#print axioms PsiQ2.famFour_le_of_mem
#print axioms PsiQ2.disjoint_fam12_famThree
#print axioms PsiQ2.disjoint_fam123_famFour
#print axioms PsiQ2.sum_sgH_family
#print axioms PsiQ2.sum_sgH_family_le_truncatedSelbergDenominator
#print axioms PsiQ2.truncatedSelbergDenominator_ge_family
#print axioms PsiQ2.cop6lin
#print axioms PsiQ2.cop6con
#print axioms PsiQ2.famC1
#print axioms PsiQ2.famC0
#print axioms PsiQ2.famCorr
#print axioms PsiQ2.sgHCop6Sum_ge_log_sq_linear
#print axioms PsiQ2.log_one_sub_ge
#print axioms PsiQ2.cast_two_pow_div_three_floor
#print axioms PsiQ2.cast_two_pow_div_six_floor
#print axioms PsiQ2.log_two_pow_div_three_ge
#print axioms PsiQ2.log_two_pow_div_six_ge
#print axioms PsiQ2.log_two_pow_div_two_eq
#print axioms PsiQ2.log_two_pow_div_three_le
#print axioms PsiQ2.log_two_pow_div_six_le
#print axioms PsiQ2.cop6lin_pos
#print axioms PsiQ2.cop6lin_gt
#print axioms PsiQ2.cop6lin_lt
#print axioms PsiQ2.cop6con_gt
#print axioms PsiQ2.cop6con_lt
#print axioms PsiQ2.famC1_gt
#print axioms PsiQ2.famC0_gt
#print axioms PsiQ2.logDerivFactor_nonneg
#print axioms PsiQ2.cop6T_lower_of_log_mem
#print axioms PsiQ2.truncatedSelbergDenominator_ge_family_closed
#print axioms PsiQ2.famD_pos
#print axioms PsiQ2.fixedDyadicIntervalConstant42
#print axioms PsiQ2.piSG_le_of_fixed_dyadic_interval_42
#print axioms PsiQ2.fixedDyadicIntervalConstant42Upper
#print axioms PsiQ2.fixedConstant42_le_upper
#print axioms PsiQ2.piSG_le_of_interval_numeric_42
#print axioms PsiQ2.fixedIntervalConst42_7_33_34_le_46
#print axioms PsiQ2.fixedIntervalConst42_7_34_35_le_46
#print axioms PsiQ2.fixedIntervalConst42_8_35_36_le_46
#print axioms PsiQ2.fixedIntervalConst42_8_36_37_le_46
#print axioms PsiQ2.fixedIntervalConst42_8_37_38_le_46
#print axioms PsiQ2.fixedIntervalConst42_8_38_39_le_46
#print axioms PsiQ2.fixedIntervalConst42_9_39_41_le_46
#print axioms PsiQ2.fixedIntervalConst42_9_41_43_le_46
#print axioms PsiQ2.fixedIntervalConst42_10_43_46_le_46
#print axioms PsiQ2.fixedIntervalConst42_11_46_50_le_46
#print axioms PsiQ2.fixedIntervalConst42_13_50_56_le_46
#print axioms PsiQ2.fixedIntervalConst42_15_56_65_le_46
#print axioms PsiQ2.fixedIntervalConst42_18_65_78_le_46
#print axioms PsiQ2.fixedIntervalConst42_24_78_99_le_46
#print axioms PsiQ2.piSG_le_46_of_two_le
#print axioms PsiQ2.piSG_le_50_of_two_le
#print axioms PsiQ2.piSG_le_55_of_two_le
#print axioms PsiQ2.sg160_family_denominator_ge_third_log_sq
#print axioms PsiQ2.piSG_le_28_of_two_pow160_le_family
#print axioms PsiQ2.fixedIntervalConst42_32_99_100_le_28
#print axioms PsiQ2.fixedIntervalConst42_33_100_102_le_28
#print axioms PsiQ2.fixedIntervalConst42_34_102_105_le_28
#print axioms PsiQ2.fixedIntervalConst42_35_105_108_le_28
#print axioms PsiQ2.fixedIntervalConst42_37_108_113_le_28
#print axioms PsiQ2.fixedIntervalConst42_39_113_120_le_28
#print axioms PsiQ2.fixedIntervalConst42_42_120_129_le_28
#print axioms PsiQ2.fixedIntervalConst42_46_129_142_le_28
#print axioms PsiQ2.fixedIntervalConst42_52_142_160_le_28
#print axioms PsiQ2.piSG_le_28_of_two_pow99_le

#print axioms PsiQ2.sieveProduct
#print axioms PsiQ2.sgChenValues
#print axioms PsiQ2.siftedSum
#print axioms PsiQ2.chenTriplesSmall
#print axioms PsiQ2.chenTriplesLarge
#print axioms PsiQ2.chenSmallCount
#print axioms PsiQ2.chenWeight2
#print axioms PsiQ2.chenExceptions
#print axioms PsiQ2.chenWeightedSum
#print axioms PsiQ2.ChenWeightedSieveInput
#print axioms PsiQ2.prime_dvd_sieveProduct
#print axioms PsiQ2.coprime_sieveProduct_iff
#print axioms PsiQ2.sgChenValues_card
#print axioms PsiQ2.isAlmostPrime_two_iff
#print axioms PsiQ2.mem_chenTriplesSmall
#print axioms PsiQ2.mem_chenTriplesLarge
#print axioms PsiQ2.chenTriplesSmall_nonempty_of_small_one
#print axioms PsiQ2.chenTriplesLarge_nonempty_of_small_zero
#print axioms PsiQ2.chenWeight2_pos_length_le_two
#print axioms PsiQ2.chenWeight2_le_two
#print axioms PsiQ2.chenWeight2_pos_isAlmostPrime
#print axioms PsiQ2.two_not_dvd_two_mul_add_one
#print axioms PsiQ2.prime_dvd_prime_eq
#print axioms PsiQ2.chenBadClasses_eq_singleton_of_odd_prime
#print axioms PsiQ2.card_chenBadClasses_odd_prime
#print axioms PsiQ2.card_linBadClasses_le_one_of_odd_prime
#print axioms PsiQ2.exists_admissible_residue_shifted_pair
#print axioms PsiQ2.mem_chenExceptions
#print axioms PsiQ2.exists_pos_weight_nonexception_of_input
#print axioms PsiQ2.exists_prime_almostPrime_two_mul_add_one_of_chenInput
