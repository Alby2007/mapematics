import Mathlib.Tactic.Simproc.Factors
import PsiQ2.SophieGermain.AlmostPrime
import PsiQ2.SophieGermain.Conjecture
import PsiQ2.SophieGermain.LowerBound.AnalyticObligations
import PsiQ2.Analytic.PerronShift

/-!
# Sanity checks on the definitions (Brief 91, WS4)

Small closed instances that pin what the project's definitions mean, so that a
reader can see, for example, that `IsAlmostPrime` counts prime factors with
multiplicity (Ω, not ω), excludes `0`, and admits `1`. Each check is proved by
`decide`, `norm_num` or `simp`, with no premises. These are not mathematics in
their own right; they guard the fidelity audit against a definition that does
not mean what the paper says.
-/

namespace PsiQ2

theorem sanity_isAlmostPrime_15 : IsAlmostPrime 2 15 := by
  simp [IsAlmostPrime, Nat.primeFactorsList_ofNat]

theorem sanity_isAlmostPrime_25 : IsAlmostPrime 2 25 := by
  simp [IsAlmostPrime, Nat.primeFactorsList_ofNat]

theorem sanity_not_isAlmostPrime_30 : ¬ IsAlmostPrime 2 30 := by
  simp [IsAlmostPrime, Nat.primeFactorsList_ofNat]

theorem sanity_not_isAlmostPrime_27 : ¬ IsAlmostPrime 2 27 := by
  simp [IsAlmostPrime, Nat.primeFactorsList_ofNat]

theorem sanity_not_isAlmostPrime_0 : ¬ IsAlmostPrime 2 0 := by
  simp [IsAlmostPrime]

theorem sanity_isAlmostPrime_1 : IsAlmostPrime 2 1 := by
  simp [IsAlmostPrime]

theorem sanity_primeCountAP_100_4_1 : primeCountAP 100 4 1 = 11 := by
  decide

theorem sanity_primeCountAP_100_4_3 : primeCountAP 100 4 3 = 13 := by
  decide

/-! The predicate of the endpoint `exists_prime_almostPrime_two_mul_add_one`,
`Nat.Prime p ∧ IsAlmostPrime 2 (2 * p + 1)`, at small primes: it holds at
`p = 2, 3, 5, 11` (where `2p + 1` is prime) and at `p = 7` (where `2p + 1 = 15`
is a product of two primes), and fails at `p = 13` (`27 = 3³`, Ω = 3). -/

theorem sanity_endpoint_2 : Nat.Prime 2 ∧ IsAlmostPrime 2 (2 * 2 + 1) := by
  norm_num [IsAlmostPrime, Nat.primeFactorsList_ofNat]

theorem sanity_endpoint_3 : Nat.Prime 3 ∧ IsAlmostPrime 2 (2 * 3 + 1) := by
  norm_num [IsAlmostPrime, Nat.primeFactorsList_ofNat]

theorem sanity_endpoint_5 : Nat.Prime 5 ∧ IsAlmostPrime 2 (2 * 5 + 1) := by
  norm_num [IsAlmostPrime, Nat.primeFactorsList_ofNat]

theorem sanity_endpoint_7 : Nat.Prime 7 ∧ IsAlmostPrime 2 (2 * 7 + 1) := by
  norm_num [IsAlmostPrime, Nat.primeFactorsList_ofNat]

theorem sanity_endpoint_11 : Nat.Prime 11 ∧ IsAlmostPrime 2 (2 * 11 + 1) := by
  norm_num [IsAlmostPrime, Nat.primeFactorsList_ofNat]

theorem sanity_not_endpoint_13 : ¬ IsAlmostPrime 2 (2 * 13 + 1) := by
  norm_num [IsAlmostPrime, Nat.primeFactorsList_ofNat]

/-! Sophie Germain primes: `11` is one, `7` is not, and there are ten up to
`30` (2, 3, 5, 11, 23, 29). -/

theorem sanity_isSophieGermain_11 : IsSophieGermain 11 := by
  norm_num [IsSophieGermain]

theorem sanity_not_isSophieGermain_7 : ¬ IsSophieGermain 7 := by
  norm_num [IsSophieGermain]

theorem sanity_piSG_30 : piSG 30 = 6 := by
  decide

/-! `logIntegral` starts at `2`, as `li(x) = ∫₂ˣ dt / log t` does in
GSM 203, book p. 1. -/

theorem sanity_logIntegral_two : logIntegral 2 = 0 := by
  simp [logIntegral]

/-! There is no exceptional datum below modulus `3`: Theorem 12.3 is stated
for `q ≥ 3`, and `exData` is `none` below it, so the term `ε(a)x^β/β` of
`theorem12_4` vanishes there. -/

theorem sanity_exData_two : exData 2 = none := by
  simp [exData]

end PsiQ2
