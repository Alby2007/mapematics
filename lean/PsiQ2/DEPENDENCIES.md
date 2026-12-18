# PsiQ2 dependency map

Status values are exactly those requested in Brief 17: `proved`, `hypothesis`,
`blueprint-sorry`, or `not started`.  “Proved” below means proved in the pinned
Lean/mathlib environment with no input hypotheses other than those explicitly
shown in the Lean theorem statement.  Nothing depending on `H_AAI`, `H_Thm9`,
`H_Thm31`, or `H_Lemma24` is called simply “proved”.

## Draft rows

| Draft step / result | Lean name | Status | Source | Notes |
|---|---|---:|---|---|
| Definition of `ψ` | `psi` | proved definition | definition | `∑ g, orderOf g` over a finite group. |
| Definition of `ψ(C_n)` | `psiC` | proved definition | definition | Arithmetic divisor-sum definition; `psiC 0 = 0` by explicit convention and is never used for a positive group order. |
| Semantic agreement for cyclic groups | `psi_of_cyclic`, `psiC_eq_zmod` | proved | stage 1 | Connects the arithmetic definition to cyclic groups and to `Multiplicative (ZMod n)`. |
| Ratio in `ℚ` | `psiRatio` | proved definition | definition | No natural-number division occurs in ratio statements. |
| Stage-1 sanity values | `psi_trivial`, `psiC_three`, `psiC_seven`, `psiC_nine`, `psiC_sixty_three` | proved | stage 1 | Includes `1`, `7`, `43`, `61`, `2623`. |
| Isomorphism invariance | `psi_mulEquiv` | proved | stage 1 | Full multiplicative-equivalence invariance. |
| HLM Lemma 2.3(1) | `psiC_prime_pow` | proved | stage 2 / C1 | `(p+1) * psiC (p^a) = p^(2a+1)+1`. |
| HLM Lemma 2.3(2),(3), cyclic arithmetic | `psiC_mul_coprime`, `psiC_eq_prod_primeFactors` | proved | stage 2 / C2 | This is the arithmetic multiplicativity of `psiC`.  General multiplicativity of `psi` over direct products is not needed and is not yet a separate theorem. |
| HLM Lemma 2.3(4) | `psiC_lower` | proved | stage 2 / C3 | Uses `minFac` and `maxPrimeFac`. |
| `u ≤ 7/43` arithmetic | `u_bound` | proved | stage 2 / C4 | Assumes `r ≥ 7`; deriving that inequality from a nontrivial action is part of the unfinished main-proof assembly. |
| `z ≤ 7/61` arithmetic | `z_bound` | proved | stage 2 / C5 | The Lean theorem includes the necessary hypothesis `Odd s`.  The literal brief statement without oddness is false, e.g. `s=18`, `d=9` gives ratio `1/3`; oddness is present in the intended group-theoretic application. |
| Final linear arithmetic | `final_arith` | proved | stage 2 / C6 | Exactly the `(1-u)z+uc ≤ 679/2623` step. |
| Draft Step 1 averaging argument | `small_index` | proved | stage 2 / C7 | Produces the rational strict inequality. |
| Draft Step 1, natural-index form | `exists_zpowers_index_lt_two_of_large_ratio` | proved | stage 5 support | Bridges the rational element-order quotient to `(zpowers x).index`. |
| HLM Lemma 2.3(7), automorphism dichotomy | `mulAut_trivial_or_fixedPointFree` | proved | stage 3 / S1 core | A coprime-order automorphism of a cyclic `p`-group is trivial or fixed-point-free. |
| HLM Lemma 2.3(7), conjugation form | `conj_action_trivial_or_fixedPointFree`, `conj_action_fixedPointFree_of_not_mem_centralizerIn` | proved | stage 3 / S1 | Internal subgroup/complement form needed by the main proof. |
| Fixed-point-free coset conjugacy | `isConj_mul_of_fixedPointFree` | proved | stage 3 / S2 | Every element of the coset is conjugate to the acting element. |
| Centralizing-order multiplication | `orderOf_mul_of_mem_centralizerIn` | proved | stage 3 / S3 | Uses coprimality of orders. |
| HLM Lemma 2.3(6) | `psi_eq_of_prime_power_complement` | proved | stage 3 / S4 | Full internal complement identity; the sum is over `orderOf f` in `F`, matching the draft. |
| Draft Step 2 | `exists_normal_cyclic_sylow_of_small_index` | proved | stage 4 / T-Step2 | Slightly more general than the draft row: it needs only that `r` is a prime divisor of the odd group order, not explicitly that `r` is the largest prime divisor. |
| Index-divisibility arithmetic in draft Step 3 | `zpowers_index_eq_of_dvd_of_lt_two_mul` | proved | stage 5 support | Positive index `<2r` divisible by prime `r` equals `r`. |
| Draft Step 3 trichotomy input | `Thm31Statement` | hypothesis | HLM Comm. Algebra 47 (2019), Theorem 3.1 | Encoded as `H_Thm31`; see the docstring in `Main.lean`. |
| Draft Step 3 exceptional-case estimate input | `Lemma24Statement` | hypothesis | HLM Lemma 2.4 | Encoded as `H_Lemma24`; see the docstring in `Main.lean`. |
| Non-cyclic `f(q)` input | `Thm9Statement` | hypothesis | HLM Theorem 9 as attributed to arXiv:1901.09662 | Encoded as `H_Thm9`; see the docstring in `Main.lean`. |
| AAI input | `AAIStatement` | hypothesis | Amiri–Jafarian Amiri–Isaacs 2009 | Encoded as `H_AAI`; equality case not needed and not encoded. |
| HLM Lemma 2.1 endpoint needed here | `hlmF_le_121_521` | proved | elementary algebra | Proves `hlmF r ≤ 121/521` for `r ≥ 5`.  The full monotone-on-`[2,∞)` theorem is not separately formalized because the draft uses only this endpoint consequence. |
| Draft Step 3 exceptional branch assembly | — | not started | proof assembly | Missing: direct-product cardinality and noncyclicity extraction, application of `H_Lemma24` and `H_Thm9`, cancellation against `psiC`, and combination with `hlmF_le_121_521`. |
| Schur–Zassenhaus complement existence | `Subgroup.exists_right_complement'_of_coprime` | proved in mathlib | mathlib pin | Available at the pin; the small wrapper transporting Sylow coprimality into its exact input shape is part of the unfinished assembly. |
| Draft Step 4 complement extraction | — | not started | proof assembly | Missing cardinality/coprimality plumbing from a normal cyclic Sylow `r`-subgroup to Schur–Zassenhaus. |
| Draft Step 4a ratio descent identity | `psiRatio_eq_of_centralising_complement` | proved | stage 4 / T-Step4a | Proves `psiRatio G = psiRatio F` when the complement centralizes `P`. |
| Draft Step 4a minimality application | — | not started | proof assembly | Missing: transfer oddness, `9 ∣`, smallest prime `3`, and non-nilpotence to `F`; prove `card F < card G`; apply the induction hypothesis. |
| Draft Step 4b ratio rewriting | — | not started | proof assembly | Missing conversion of the proved sum identity into `(1-u)z+uc`. |
| Draft Step 4b `r ≥ 7` action argument | — | not started | proof assembly | Missing prime-order power of the induced automorphism, `IsCyclic.card_mulAut` arithmetic, and the parity/divisibility conclusion. |
| Draft Step 4b `c ≤ 1` | — | not started | proof assembly | Direct application of `H_AAI` and division by positive `psiC`; not yet assembled. |
| Draft Step 4b final contradiction | — | not started | proof assembly | Missing combination of ratio rewriting, `u_bound`, `z_bound`, `c ≤ 1`, and `final_arith`. |
| Main conditional theorem | `main_conditional` | blueprint-sorry | `PsiQ2/Blueprint.lean` | Stated with all four external inputs as explicit hypotheses.  The proof body is unfinished. |
| Sharpness example `C7 ⋊ C9` | — | not started | optional for upper bound | Not needed for the inequality itself. |
| Equality classification remark | — | not started | explicitly only a draft remark | Outside the brief’s main target. |

## External hypotheses and realistic later work

* `H_AAI`: a research-level universal finite-group theorem.  Formalizing it
  would be a substantial independent project.
* `H_Thm9`: likewise research-level, depending on detailed finite-group
  analysis.  Large.
* `H_Thm31`: a structural finite-group theorem.  More localized than the two
  preceding items but still a significant formalization.
* `H_Lemma24`: localized element-order computation in the exceptional
  semidirect shape; probably the smallest of the four, but still nontrivial.

No needed API was identified that exists on current mathlib master but is absent
at the pinned revision.  In particular Schur–Zassenhaus, the Sylow congruence,
cyclic-group automorphism facts, complement theory, and nilpotence classes are
all present at the pin.
