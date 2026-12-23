import PsiQ2.AAI
import PsiQ2.Analytic.ArcSum
import PsiQ2.Analytic.CircleExp
import PsiQ2.Analytic.CircleIntegral
import PsiQ2.Analytic.FareySpacing
import PsiQ2.Analytic.GallagherChain
import PsiQ2.Analytic.LargeSieve
import PsiQ2.Analytic.MidpointSobolev
import PsiQ2.Analytic.Perron
import PsiQ2.Analytic.TrigSum
import PsiQ2.Assembly
import PsiQ2.Cyclic
import PsiQ2.Defs
import PsiQ2.Equality
import PsiQ2.Extremal
import PsiQ2.General.CoprimeActions
import PsiQ2.General.CyclicArithmetic
import PsiQ2.General.CyclicMaximality
import PsiQ2.General.CyclicPrimeDrop
import PsiQ2.General.ElementOrderSums
import PsiQ2.General.EqualityTools
import PsiQ2.General.NonNormalSylow
import PsiQ2.General.NonNormalSylowGeneral
import PsiQ2.General.PrimeIndex
import PsiQ2.General.PrimeIndexArithmetic
import PsiQ2.General.PrimeIndexCase3Divisor
import PsiQ2.General.SemidirectIdentities
import PsiQ2.General.Statements
import PsiQ2.General.SylowIndexFour
import PsiQ2.General.SylowIndexQ
import PsiQ2.General.SylowSmallIndex
import PsiQ2.GeneralQ.Candidates
import PsiQ2.GeneralQ.Conditional
import PsiQ2.GeneralQ.ConfigMax
import PsiQ2.GeneralQ.Consistency
import PsiQ2.GeneralQ.Equality
import PsiQ2.GeneralQ.EqualityV4
import PsiQ2.GeneralQ.Explicit
import PsiQ2.GeneralQ.Frontier
import PsiQ2.GeneralQ.FrontierV4
import PsiQ2.GeneralQ.GeneralIndex
import PsiQ2.GeneralQ.ICCertificates
import PsiQ2.GeneralQ.JOne
import PsiQ2.GeneralQ.Main
import PsiQ2.GeneralQ.MaximalHypotheses
import PsiQ2.GeneralQ.MaximalHypothesesV4
import PsiQ2.GeneralQ.SGCertificates
import PsiQ2.GeneralQ.SGCondition
import PsiQ2.GeneralQ.SGDifficulty
import PsiQ2.GeneralQ.SGStrictCertificates
import PsiQ2.GeneralQ.SmallCases
import PsiQ2.GeneralQ.TauArithmetic
import PsiQ2.GeneralQ.Ties
import PsiQ2.GeneralQ.TiesComplete
import PsiQ2.GeneralQ.TiesV4
import PsiQ2.GeneralQ.Transition
import PsiQ2.GeneralQ.TransitionAllK
import PsiQ2.GeneralQ.Unconditional
import PsiQ2.GeneralQ.UnconditionalV4
import PsiQ2.Lemma24
import PsiQ2.Main
import PsiQ2.Parametric.Bounds
import PsiQ2.Parametric.BoundsV4
import PsiQ2.Parametric.Classification
import PsiQ2.Parametric.ClassificationV3
import PsiQ2.Parametric.ClassificationV4
import PsiQ2.Parametric.ExtremalConstruction
import PsiQ2.Parametric.Hypotheses
import PsiQ2.Parametric.HypothesesV4
import PsiQ2.Parametric.PrimePrimeArithmetic
import PsiQ2.Parametric.PrimePrimeClassification
import PsiQ2.Parametric.PrimePrimeExtremal
import PsiQ2.Parametric.Q13
import PsiQ2.Parametric.Q17
import PsiQ2.Parametric.Q17Equality
import PsiQ2.Parametric.Q7
import PsiQ2.Parametric.SophieGermain
import PsiQ2.Q3.Assembly
import PsiQ2.Q3.Equality
import PsiQ2.Q3.Extremal
import PsiQ2.Q3.Main
import PsiQ2.Q3.SophieGermainInstance
import PsiQ2.Semidirect
import PsiQ2.SophieGermain.Admissibility
import PsiQ2.SophieGermain.AllX
import PsiQ2.SophieGermain.AllX40
import PsiQ2.SophieGermain.AllX41
import PsiQ2.SophieGermain.AllX42
import PsiQ2.SophieGermain.AlmostPrime
import PsiQ2.SophieGermain.BrunTitchmarsh
import PsiQ2.SophieGermain.BrunTitchmarshExplicit
import PsiQ2.SophieGermain.CRT
import PsiQ2.SophieGermain.ConditionalDensity
import PsiQ2.SophieGermain.Conjecture
import PsiQ2.SophieGermain.DenominatorBound
import PsiQ2.SophieGermain.DenominatorBounds
import PsiQ2.SophieGermain.DenominatorRefined
import PsiQ2.SophieGermain.FamilyBound
import PsiQ2.SophieGermain.FamilyClosedForm
import PsiQ2.SophieGermain.FullIntervalBound
import PsiQ2.SophieGermain.Hyperbola
import PsiQ2.SophieGermain.LowerBound.AnalyticObligations
import PsiQ2.SophieGermain.LowerBound.BVAssembly
import PsiQ2.SophieGermain.LowerBound.Basic
import PsiQ2.SophieGermain.LowerBound.BrunDistribution
import PsiQ2.SophieGermain.LowerBound.BrunEndpoint
import PsiQ2.SophieGermain.LowerBound.BrunEndpointExpTwo
import PsiQ2.SophieGermain.LowerBound.BrunExpTwo
import PsiQ2.SophieGermain.LowerBound.BrunMainTerm
import PsiQ2.SophieGermain.LowerBound.BrunMertensRefined
import PsiQ2.SophieGermain.LowerBound.BrunPrimes
import PsiQ2.SophieGermain.LowerBound.BrunSieve
import PsiQ2.SophieGermain.LowerBound.BrunTruncation
import PsiQ2.SophieGermain.LowerBound.CharacterObligations
import PsiQ2.SophieGermain.LowerBound.CharacterTransfer
import PsiQ2.SophieGermain.LowerBound.ChenConsistency
import PsiQ2.SophieGermain.LowerBound.ChenDecomposition
import PsiQ2.SophieGermain.LowerBound.ChenDominance
import PsiQ2.SophieGermain.LowerBound.ChenExceptionBound
import PsiQ2.SophieGermain.LowerBound.ChenMap
import PsiQ2.SophieGermain.LowerBound.ChenSieveOutputChain
import PsiQ2.SophieGermain.LowerBound.ChenWeight
import PsiQ2.SophieGermain.LowerBound.ConditionalChen
import PsiQ2.SophieGermain.LowerBound.ConductorReorganization
import PsiQ2.SophieGermain.LowerBound.CoprimeReduction
import PsiQ2.SophieGermain.LowerBound.CoprimeVarianceObligation
import PsiQ2.SophieGermain.LowerBound.CoprimeVarianceProof
import PsiQ2.SophieGermain.LowerBound.DivisorArithmetic
import PsiQ2.SophieGermain.LowerBound.KFrameInterface
import PsiQ2.SophieGermain.LowerBound.LargeSieveBridge
import PsiQ2.SophieGermain.LowerBound.LocalDensity
import PsiQ2.SophieGermain.LowerBound.MoebiusProgressions
import PsiQ2.SophieGermain.LowerBound.SmallConductor
import PsiQ2.SophieGermain.LowerBound.TypeI
import PsiQ2.SophieGermain.LowerBound.TypeII
import PsiQ2.SophieGermain.LowerBound.TypeIIBridge
import PsiQ2.SophieGermain.LowerBound.Vaughan
import PsiQ2.SophieGermain.LowerBound.WellFactorable
import PsiQ2.SophieGermain.Mertens
import PsiQ2.SophieGermain.MertensUpper
import PsiQ2.SophieGermain.NTConnection
import PsiQ2.SophieGermain.OptimalBound
import PsiQ2.SophieGermain.Reciprocals
import PsiQ2.SophieGermain.RefinedInterval
import PsiQ2.SophieGermain.RefinedInterval40
import PsiQ2.SophieGermain.RefinedInterval41
import PsiQ2.SophieGermain.RefinedInterval42
import PsiQ2.SophieGermain.RefinedTail
import PsiQ2.SophieGermain.RefinedTail42
import PsiQ2.SophieGermain.Remainder
import PsiQ2.SophieGermain.RoughCompanion
import PsiQ2.SophieGermain.SelbergOptimal
import PsiQ2.SophieGermain.SharpenedError
import PsiQ2.SophieGermain.SharpenedErrorRefined
import PsiQ2.SophieGermain.SharperUpperBound
import PsiQ2.SophieGermain.SharperUpperBoundRefined
import PsiQ2.SophieGermain.Sieve
import PsiQ2.SophieGermain.SieveAP
import PsiQ2.SophieGermain.SmallRange
import PsiQ2.SophieGermain.SmallRange210
import PsiQ2.SophieGermain.SurvivorStructure
import PsiQ2.SophieGermain.SurvivorWidth
import PsiQ2.SophieGermain.ThresholdBounds
import PsiQ2.SophieGermain.UpperBound
import PsiQ2.Structure
import PsiQ2.Thm31
import PsiQ2.Thm9

/-!
# Obligation audit (Brief 68)

A machine-checked report of what every headline theorem of the library
assumes. It changes no theorem and proves nothing; it only reads the
environment.

* **Named hypotheses.** Every `def` in the `PsiQ2` namespace whose name ends in
  `_obligation`, every `def` in `PsiQ2` whose type is exactly `Prop` (a closed
  statement), and the parameterised statements listed in
  `extraNamedHypotheses`.
* **Headline theorems.** `headlineTheorems`: every theorem the paper's
  formalisation section cites by name, every theorem the README's "Current
  status" names, and the endpoints of Briefs 61–67 (including the two Brief 67
  intermediate endpoints).
* **Premises.** The binders of a theorem's type whose type has a named
  hypothesis as its head constant, read syntactically (nothing is unfolded).
  Every other binder whose type is a proposition is reported separately as an
  `other` premise, by the head constant of its type (`<forall>` for a
  quantified or implicational premise, `<prop>` for any other head), so
  nothing is hidden: numeric side conditions such as `2 ≤ x` appear there as
  `LE.le`. A binder whose type is headed by a structure or inductive type of
  the project (an assumed bundle such as `ChenSieveOutputInput`, which may be
  `Type`-valued) is reported the same way, as `bundle:<name>`.
* **Closure.** The constants reachable from a theorem through types and
  values, theorem proofs included. Only `PsiQ2` constants are followed, since
  no constant outside `PsiQ2` can mention a `PsiQ2` one. A named hypothesis
  in the closure that is not a premise must be the conclusion of some theorem
  in the closure, or occur inside the statement of a named hypothesis in the
  closure (as the antecedent of an implication-shaped obligation does). The
  first case is reported under `proved`, the second under `inside`, and any
  other is reported as `unjustified`.
* **Status.** A named hypothesis is `proved` if some `PsiQ2` theorem whose
  type has no propositional binder and no project-bundle binder concludes it,
  `reduced` if theorems conclude it but each has at least one such premise
  (named or other), and `open` if no theorem concludes it. A projection out of an
  assumed structure, or an implication from another hypothesis, is therefore
  never counted as a proof. The
  documentary status "superseded" is not machine-derived; it is recorded in
  `docs/STATUS.md`.

The command `#obligation_audit` prints one line per fact, sorted. It is run
by `scripts/obligation_audit.lean`, and `check.sh` compares its output with
`PsiQ2/OBLIGATIONS_baseline.txt`.
-/

namespace PsiQ2.ObligationAudit

open Lean Elab Command

/-- Parameterised statements that are named hypotheses, in addition to the
`_obligation` definitions and the closed `Prop` definitions. -/
def extraNamedHypotheses : List Name :=
  [``PsiQ2.ResidualQ2Statement,
   ``PsiQ2.RestrictionAwareSmallConductorInput]

/-- The headline theorems: those the paper's formalisation section and the
README's "Current status" cite, and the endpoints of Briefs 61–67. -/
def headlineTheorems : List Name :=
  [``PsiQ2.BVAssembly.bombieriVinogradov_of_smallConductorInput,
   ``PsiQ2.BVAssembly.large_conductor_sum_le,
   ``PsiQ2.BVAssembly.small_conductor_sum_le,
   ``PsiQ2.BVAssembly.sum_maxDiscrepancy_mangoldtSeq_le,
   ``PsiQ2.MoebiusProgressions.bombieriVinogradov_of_theorem13_2_and_siegelWalfisz,
   ``PsiQ2.MoebiusProgressions.corollary13_4_of_theorem13_2,
   ``PsiQ2.MoebiusProgressions.corollary13_4_of_theorem13_2_and_primeInput,
   ``PsiQ2.MoebiusProgressions.primeInputForThm13_2_of_siegelWalfisz,
   ``PsiQ2.P2CompanionCount_le,
   ``PsiQ2.SmallConductor.bombieriVinogradov_of_corollary13_4,
   ``PsiQ2.SmallConductor.smallConductorInput_of_corollary13_4,
   ``PsiQ2.TypeI.apDiscrepancy_conv_log_le,
   ``PsiQ2.TypeI.apDiscrepancy_conv_one_le,
   ``PsiQ2.TypeI.corollary26_3_holds,
   ``PsiQ2.TypeI.lambdaSharp_apDiscrepancy_le,
   ``PsiQ2.TypeI.sum_maxDiscrepancy_lambdaSharpBook_le,
   ``PsiQ2.TypeI.sum_maxDiscrepancy_truncMangoldtBelow_le_sqrt,
   ``PsiQ2.TypeI.theorem26_2_holds,
   ``PsiQ2.Vaughan.corollary26_7_holds,
   ``PsiQ2.Vaughan.corollary26_7_holds_windowed,
   ``PsiQ2.Vaughan.lambdaFlat_dyadic_decomposition,
   ``PsiQ2.Vaughan.lambdaFlat_mul_coprime_indicator,
   ``PsiQ2.Vaughan.vaughanAlpha_sum_norm_sq_le,
   ``PsiQ2.Vaughan.vaughanBeta_sum_norm_sq_le,
   ``PsiQ2.Vaughan.vaughan_identity,
   ``PsiQ2.additiveToCharacterTransfer_holds,
   ``PsiQ2.arc_sum_le_circle,
   ``PsiQ2.card_chenBadClasses_odd_prime,
   ``PsiQ2.card_window_modEq_le,
   ``PsiQ2.characterLargeSieve_holds,
   ``PsiQ2.characterLargeSieve_primary,
   ``PsiQ2.characterSum_changeLevel_expansion,
   ``PsiQ2.chenExceptions_card_le,
   ``PsiQ2.chenWeight2_pos_length_le_two,
   ``PsiQ2.chenWeightedSieveInput_of_sieveOutput,
   ``PsiQ2.chenWeightedSum_gt_exceptions_at_witness,
   ``PsiQ2.chenWitness_numerology_pointwise,
   ``PsiQ2.chen_exception_dominance_witnessed,
   ``PsiQ2.conductorReorganization_holds,
   ``PsiQ2.coprimeVarianceLargeSieve_holds,
   ``PsiQ2.cross_term_bound,
   ``PsiQ2.dyadic_series_exact,
   ``PsiQ2.dyadic_series_le_26,
   ``PsiQ2.eventually_NT_of_sgDyadic,
   ``PsiQ2.exists_admissible_residue_mod_prime,
   ``PsiQ2.exists_admissible_residue_shifted_pair,
   ``PsiQ2.exists_prime_almostPrime_two_mul_add_one_of_L4_and_gap,
   ``PsiQ2.exists_prime_almostPrime_two_mul_add_one_of_chenInput,
   ``PsiQ2.half_log_succ_add_c_le_sum_inv_odd,
   ``PsiQ2.integral_inv_max_le,
   ``PsiQ2.largeSieveUniform_holds,
   ``PsiQ2.largeSieve_obligation_implies_uniform,
   ``PsiQ2.large_sieve_inequality,
   ``PsiQ2.large_sieve_inequality_uniform,
   ``PsiQ2.mainTerm_eq_integral,
   ``PsiQ2.maxTruncated_le_uniform,
   ``PsiQ2.midpoint_sobolev,
   ``PsiQ2.msWellFactorable_iff_wellFactorable,
   ``PsiQ2.norm_sq_characterSum_changeLevel_le,
   ``PsiQ2.norm_sq_sum_le_card_mul,
   ``PsiQ2.oddTauSum_ge_log_sq_div_eight_add_linear,
   ``PsiQ2.omega_companion_le_of_rough,
   ``PsiQ2.orthogonality_V,
   ``PsiQ2.parseval_translated,
   ``PsiQ2.perModulus_coprime_variance_le,
   ``PsiQ2.per_modulus_inequality,
   ``PsiQ2.perronMean_deformation,
   ``PsiQ2.perronMean_norm_le_right,
   ``PsiQ2.perronMean_norm_le_right_small,
   ``PsiQ2.perronMean_one_sub_half,
   ``PsiQ2.perronMean_right_deformation,
   ``PsiQ2.perronMean_sub_one_le,
   ``PsiQ2.perron_lemma,
   ``PsiQ2.piSG_AP_le,
   ``PsiQ2.piSG_isLittleO_primeCounting,
   ``PsiQ2.piSG_le_100_of_two_le,
   ``PsiQ2.piSG_le_110_of_two_le,
   ``PsiQ2.piSG_le_150_of_two_le,
   ``PsiQ2.piSG_le_20000_of_two_le,
   ``PsiQ2.piSG_le_200_of_two_le,
   ``PsiQ2.piSG_le_20_of_two_pow1024_le,
   ``PsiQ2.piSG_le_24_of_two_pow512_le,
   ``PsiQ2.piSG_le_28_of_two_pow160_le,
   ``PsiQ2.piSG_le_28_of_two_pow160_le_family,
   ``PsiQ2.piSG_le_28_of_two_pow99_le,
   ``PsiQ2.piSG_le_30_of_two_pow256_le,
   ``PsiQ2.piSG_le_30_of_two_pow99_le,
   ``PsiQ2.piSG_le_40_of_two_pow128_le,
   ``PsiQ2.piSG_le_40_of_two_pow99_le,
   ``PsiQ2.piSG_le_46_of_two_le,
   ``PsiQ2.piSG_le_48_of_two_pow99_le,
   ``PsiQ2.piSG_le_50_of_two_le,
   ``PsiQ2.piSG_le_55_of_two_le,
   ``PsiQ2.piSG_le_8000_of_two_pow99_le,
   ``PsiQ2.piSG_le_80_of_two_pow99_le,
   ``PsiQ2.piSG_le_fourteenth_add,
   ``PsiQ2.piSG_le_half_add,
   ``PsiQ2.piSG_le_of_denominator_bound,
   ``PsiQ2.piSG_le_of_fixed_dyadic_interval_clean,
   ``PsiQ2.piSG_le_sixth_add,
   ``PsiQ2.piSG_le_tenth_add,
   ``PsiQ2.piSG_le_truncated_optimal_crude_error,
   ``PsiQ2.piSG_le_truncated_optimal_refined_error,
   ``PsiQ2.primeCountingAP_le,
   ``PsiQ2.primeReciprocalSum_sub_le_eight_log_log_ratio_add_eight_inv_log,
   ``PsiQ2.primitive_expansion,
   ``PsiQ2.roughCompanionCount_le,
   ``PsiQ2.sgFactorIntervalCount_isBigO,
   ``PsiQ2.sgFactorIntervalCount_le,
   ``PsiQ2.sgHIccSum_two_pow_ge_quarter_log_sq_add,
   ``PsiQ2.sgInfinite_of_NT_infinitely_often_in_class,
   ``PsiQ2.sgInfinite_of_NT_infinitely_often_mod_fifteen,
   ``PsiQ2.sgSingularProduct_pos,
   ``PsiQ2.sgSurvivorFactorIntervalCount_le_width_sieve_bound_exists,
   ``PsiQ2.sg_brun_lower_bound,
   ``PsiQ2.sg_brun_lower_bound_exp_two,
   ``PsiQ2.sg_brun_omega_corollary,
   ``PsiQ2.sg_brun_omega_corollary_exp_two,
   ``PsiQ2.sg_brun_omega_unbounded,
   ``PsiQ2.sg_brun_omega_unbounded_exp_two,
   ``PsiQ2.sum_div_totient_le_exp_mul,
   ``PsiQ2.sum_inv_totient_le_exp_mul_one_add_log,
   ``PsiQ2.sum_odd_log_div_ge,
   ``PsiQ2.sum_primesLE_reciprocal_le_log_log_add,
   ``PsiQ2.sum_squarefree_six_pow_primeFactors_card_le,
   ``PsiQ2.sum_squarefree_six_pow_primeFactors_card_le_refined,
   ``PsiQ2.sum_tau_div_totient_le,
   ``PsiQ2.sum_tau_sq_le,
   ``PsiQ2.summable_inv_sophieGermain,
   ``PsiQ2.survivor_almostPrime,
   ``PsiQ2.tau_mul_le,
   ``PsiQ2.truncatedSelbergDenominator_ge_family,
   ``PsiQ2.truncatedSelbergDenominator_ge_family_closed,
   ``PsiQ2.truncatedSelbergDenominator_ge_log_sq,
   ``PsiQ2.truncatedSelbergDenominator_ge_log_sq_div_four,
   ``PsiQ2.truncatedSelbergDenominator_ge_refined,
   ``PsiQ2.twisted_first_moment_le,
   ``PsiQ2.two_mul_chenWeightedSum_eq,
   ``PsiQ2.typeIICharacterSumCorrected_holds,
   ``PsiQ2.typeIICharacterSum_holds_QsqrtM,
   ``PsiQ2.typeIICharacterSum_obligation_implies_corrected,
   ``PsiQ2.variance_expansion_algebra,
   ``PsiQ2.variance_identity_coprime_classes,
   ``PsiQ2.weightedRemainder_le_of_bilinear_control]

/-- The value of a constant, theorem proofs and opaque values included. -/
def valueOf? : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- Whether a constant lives in the `PsiQ2` namespace and is not internal. -/
def inProject (n : Name) : Bool :=
  (`PsiQ2).isPrefixOf n && !n.isInternal

/-- The binder types of a type, read syntactically. -/
partial def binderTypes : Expr → List Expr
  | .forallE _ t b _ => t :: binderTypes b
  | _ => []

/-- The conclusion of a type, after all leading binders. -/
partial def conclusionOf : Expr → Expr
  | .forallE _ _ b _ => conclusionOf b
  | e => e

/-- The head constant of an expression, if any. -/
def headConst? (e : Expr) : Option Name := e.getAppFn.constName?

/-- The named hypotheses: `_obligation` definitions, closed `Prop`
definitions, and `extraNamedHypotheses`. -/
def namedHypotheses (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for (n, ci) in env.constants.toList do
    if inProject n then
      if let .defnInfo d := ci then
        let isObl := match n with
          | .str _ last => last.endsWith "_obligation"
          | _ => false
        if isObl || d.type == .sort .zero then
          s := s.insert n
  for n in extraNamedHypotheses do
    s := s.insert n
  return s

/-- The named-hypothesis premises of a type, read syntactically. -/
def premisesOf (hyps : NameSet) (ty : Expr) : Array Name :=
  (binderTypes ty).foldl (init := #[]) fun acc t =>
    match headConst? t with
    | some c => if hyps.contains c && !acc.contains c then acc.push c else acc
    | none => acc

/-- A label for a propositional premise that is not a named hypothesis. -/
def otherLabel (t : Expr) : String :=
  match t with
  | .forallE .. => "<forall>"
  | _ => match headConst? t with
    | some c => toString c
    | none => "<prop>"

/-- Whether a constant is a structure or inductive type of the project. -/
def isProjectBundle (env : Environment) (c : Name) : Bool :=
  inProject c && match env.find? c with
    | some (.inductInfo _) => true
    | _ => false

/-- The binders of a type that are premises but not named hypotheses:
propositional binders, labelled by `otherLabel`, and binders headed by a
project structure or inductive type, labelled `bundle:<name>`. Sorted and
without repetition. -/
def otherPremisesOf (env : Environment) (hyps : NameSet) (ty : Expr) :
    MetaM (Array String) :=
  Meta.forallTelescope ty fun xs _ => do
    let mut acc : Array String := #[]
    for x in xs do
      let t ← Meta.inferType x
      let named := match headConst? t with
        | some c => hyps.contains c
        | none => false
      unless named do
        let bundle := match headConst? t with
          | some c => isProjectBundle env c
          | none => false
        let l? ← if bundle then
            pure (some s!"bundle:{(headConst? t).getD Name.anonymous}")
          else if ← Meta.isProp t then pure (some (otherLabel t))
          else pure none
        if let some l := l? then
          unless acc.contains l do
            acc := acc.push l
    return acc.qsort (· < ·)

/-- The `PsiQ2` constants reachable from `root` through types and values. -/
def projectClosure (env : Environment) (root : Name) : Array Name := Id.run do
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut queue : Array Name := #[root]
  let mut qi := 0
  while qi < queue.size do
    let n := queue[qi]!
    qi := qi + 1
    if let some ci := env.find? n then
      let mut cs := ci.type.getUsedConstants
      if let some v := valueOf? ci then
        cs := cs ++ v.getUsedConstants
      for m in cs do
        if inProject m && !seen.contains m then
          seen := seen.insert m
          queue := queue.push m
  return queue

/-- Sorted, comma-separated names. -/
def showNames (xs : Array Name) : String :=
  let ss := (xs.map toString).qsort (· < ·)
  "[" ++ ", ".intercalate ss.toList ++ "]"

/-- Comma-separated strings, in the given order. -/
def showStrs (xs : Array String) : String :=
  "[" ++ ", ".intercalate xs.toList ++ "]"

/-- The kind of a named hypothesis. -/
def hypKind (env : Environment) (n : Name) : String :=
  match n, env.find? n with
  | .str _ last, _ =>
    if last.endsWith "_obligation" then "obligation"
    else match env.find? n with
      | some (.defnInfo d) => if d.type == .sort .zero then "statement" else "parameterised"
      | _ => "parameterised"
  | _, _ => "parameterised"

elab "#obligation_audit" : command => do
  let env ← getEnv
  let hyps := namedHypotheses env
  let mut lines : Array String := #[]
  -- the theorems concluding each named hypothesis
  let mut concl : Std.HashMap Name (Array (Name × Array Name × Array String)) := {}
  for (n, ci) in env.constants.toList do
    if inProject n then
      if let .thmInfo t := ci then
        match headConst? (conclusionOf t.type) with
        | some c =>
          if hyps.contains c then
            let others ← liftTermElabM (otherPremisesOf env hyps t.type)
            concl := concl.insert c
              ((concl.getD c #[]).push (n, premisesOf hyps t.type, others))
        | none => pure ()
  for h in hyps.toList do
    let byThms := concl.getD h #[]
    let status :=
      if byThms.isEmpty then "open"
      else if byThms.any (fun p => p.2.1.isEmpty && p.2.2.isEmpty) then "proved"
      else "reduced"
    lines := lines.push s!"HYP {h} | kind={hypKind env h} | status={status}"
    for (t, ps, os) in byThms do
      lines := lines.push
        s!"HYP_CONCLUDED_BY {h} | {t} | premises={showNames ps} | other={showStrs os}"
  -- the headline theorems
  for t in headlineTheorems do
    match env.find? t with
    | none => lines := lines.push s!"HEADLINE {t} | MISSING"
    | some ci =>
      let ps := premisesOf hyps ci.type
      let os ← liftTermElabM (otherPremisesOf env hyps ci.type)
      let axs ← collectAxioms t
      lines := lines.push
        s!"HEADLINE {t} | premises={showNames ps} | other={showStrs os} | axioms={showNames axs}"
      let clo := projectClosure env t
      let inClo := clo.filter hyps.contains
      let assumed := inClo.filter ps.contains
      let provedOnly := inClo.filter (fun h => !ps.contains h)
      let concluded : NameSet := clo.foldl (init := {}) fun acc c =>
        match env.find? c with
        | some (.thmInfo ti) =>
          match headConst? (conclusionOf ti.type) with
          | some h => acc.insert h
          | none => acc
        | _ => acc
      let inStatements : NameSet := inClo.foldl (init := {}) fun acc h =>
        match env.find? h with
        | some ci' => match valueOf? ci' with
          | some v => v.getUsedConstants.foldl (init := acc) fun a c =>
              if hyps.contains c then a.insert c else a
          | none => acc
        | none => acc
      let notConcluded := provedOnly.filter (fun h => !concluded.contains h)
      let inside := notConcluded.filter inStatements.contains
      let unjustified := notConcluded.filter (fun h => !inStatements.contains h)
      let provedNamed := provedOnly.filter concluded.contains
      lines := lines.push
        s!"HEADLINE_CLOSURE {t} | assumed={showNames assumed} | proved={showNames provedNamed} | inside={showNames inside} | unjustified={showNames unjustified}"
  for l in lines.qsort (· < ·) do
    IO.println l

end PsiQ2.ObligationAudit
