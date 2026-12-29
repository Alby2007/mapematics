# Results

One row per main result. "Unconditional" means the Lean theorem assumes no
unproved hypothesis beyond Lean's standard axioms. Nothing here has had
specialist review, and there has been no MathSciNet or zbMATH search.

`ψ(G)` is the sum of the orders of the elements of a finite group `G`, and
`ψ′(G) = ψ(G)/ψ(C_n)` where `n = |G|`. Lean paths are under `lean/PsiQ2/` unless they start with `lean/`.

## Sums of element orders

Paper: `paper/Sharp bound sums of element orders odd order`, unless noted.

| result | Lean | status | limits |
| --- | --- | --- | --- |
| For every odd prime `q`, the largest `ψ′` over groups of odd order with smallest prime divisor `q` that are not supersolvable, and all groups attaining it | `supersolvable_threshold`, `exists_threshold_attained` (`GeneralQ/`) | unconditional for solvable groups | Lean assumes solvability; for all odd-order groups the paper cites Feit-Thompson |
| For `q = 3` that value is `271/3647` | `supersolvable_threshold_three` (`GeneralQ/ThresholdThree.lean`) | unconditional for solvable groups | the inequality is already in the literature (Baniasad Azad and Khosravi) |
| When `2q − 1` is prime, the value is attained only by `(C_{2q−1}² ⋊ C_q) × C_m` | `supersolvable_threshold_two_mul_sub_one` (`GeneralQ/ThresholdTwoMinusOne.lean`) | unconditional for solvable groups | says nothing about other `q` |
| Sharp bound, with equality cases, for non-nilpotent groups of odd order with `q^k` dividing the order | `generalQ_sharp_pow` (`GeneralQ/PowFrontier.lean`) | unconditional | which family attains the maximum is treated only for `k = 2` |
| Odd order and `ψ′ > 85/301` implies nilpotent | `hlmCorollary2Statement_proved` (`General/HLMCorollary2.lean`) | unconditional | formalises a published result (Herzog, Longobardi and Maj) |
| `ψ′ > 67/301` implies Fitting length at most 2; at equality or above, the other groups are `S₄ × C_m` with `(m, 6) = 1` | `metanilpotent_of_lt_psi`, `mulEquiv_perm_four_prod_of_le_psi` (`Fitting/`) | unconditional | note: `paper/fitting-length-note.docx` |

## Finite connected quandles

| result | Lean | status | limits |
| --- | --- | --- | --- |
| If every translation moves `s` points then `\|Q\| ≤ (s + 2)(s + 4)/8`, with equality cases | `connected_quandle_bound` (`Quandle/ClassSize.lean`) | **conditional** on Liebeck-Saxl, Whiston and two GAP checks | Liebeck-Saxl rests on the classification of finite simple groups; the two papers' originals were not read. Note: `paper/quandle-size-note.docx` |

## Finite convex geometries

| result | Lean | status | limits |
| --- | --- | --- | --- |
| If no free set has more than `h` points, every set of `2h` points has a Radon partition, so the Radon number is at most twice the Helly number; for `h ≥ 2` examples attain it | `radon_le_two_mul_helly`, `Sharp.helly_exact` (`lean/ConvexGeometry/Radon.lean`) | unconditional | the identification of `h` with the Helly number is Jamison-Waldner's theorem and is not in Lean; the bound was already known for Carathéodory number at most 2. Note: `paper/radon-helly-note.docx` |

## Sophie Germain primes

Paper: `paper/Sophie Germain primes and the arithmetic input`. This is
formalisation of known mathematics. It does not prove that there are infinitely
many Sophie Germain primes. `piSG x` counts primes `p ≤ x` with `2p + 1` prime.

| result | Lean | status | limits |
| --- | --- | --- | --- |
| `piSG x ≤ 46·x/(log x)²` for all `x ≥ 2` | `piSG_le_46_of_two_le` (`SophieGermain/AllX42.lean`) | unconditional | upper bound only; no claim that the constant is the best known |
| `piSG x ≤ 20·x/(log x)²` for `x ≥ 2^1024` | `piSG_le_20_of_two_pow1024_le` (`SophieGermain/ThresholdBounds.lean`) | unconditional | upper bound only |
| The reciprocals of the Sophie Germain primes have a convergent sum | `summable_inv_sophieGermain` (`SophieGermain/Reciprocals.lean`) | unconditional | |
| Infinitely many primes `p` have `Ω(2p + 1) ≤ 2` | `exists_prime_almostPrime_two_mul_add_one` (`Analytic/SiegelWalfiszPi.lean`) | unconditional | the analogue of Chen's theorem; gives no explicit `p` |
| A lower count of such `p` with every prime factor of `2p + 1` at least `X^{13/94}`, or `X^{7/48}` with a smaller constant | `chenCount1394_lower`, `chenCount748_lower` (`SophieGermain/LowerBound/`) | unconditional | the threshold in `X` is ineffective; `X^{3/11}` is only conditional |

The full list of constants and named hypotheses is in [`docs/STATUS.md`](docs/STATUS.md).

## Adding a result

Put the paper or note in `paper/`, the Lean in `lean/`, and add one row here
with its status and limits. Unfinished or unapproved work does not go in.
