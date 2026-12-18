# PsiQ2 dependency map

Status values are exactly those requested in Briefs 17 and 18: `proved`,
`hypothesis`, `blueprint-sorry`, or `not started`. “Proved” means that the Lean
proof body is complete at the pinned mathlib revision. Whenever a theorem takes
one or more external statements as arguments, the notes explicitly say that it
is proved only conditionally on those inputs; such a theorem is never described
as an unconditional proof of the corresponding published result.

There is currently no `blueprint-sorry` row.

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
| HLM Lemma 2.3(2),(3), cyclic arithmetic | `psiC_mul_coprime`, `psiC_eq_prod_primeFactors` | proved | stage 2 / C2 | Arithmetic multiplicativity of `psiC`. General multiplicativity of `psi` over direct products is not needed and is not separately a theorem. |
| HLM Lemma 2.3(4) | `psiC_lower` | proved | stage 2 / C3 | Uses `minFac` and `maxPrimeFac`. |
| `u ≤ 7/43` arithmetic | `u_bound` | proved | stage 2 / C4 | Assumes `r ≥ 7`; that hypothesis is discharged in the assembly by `r_ge_seven_of_not_centralised`. |
| `z ≤ 7/61` arithmetic | `z_bound` | proved | stage 2 / C5 | Includes the necessary hypothesis `Odd s`; oddness is available in the group-theoretic application. |
| Final linear arithmetic | `final_arith` | proved | stage 2 / C6 | Exactly `(1-u)z+uc ≤ 679/2623`. |
| Draft Step 1 averaging argument | `small_index` | proved | stage 2 / C7 | Produces the rational strict inequality. |
| Draft Step 1, natural-index form (A2) | `exists_zpowers_index_lt_two_of_large_ratio` | proved | stage 5 support | Bridges the rational element-order quotient to `(zpowers x).index`. |
| HLM Lemma 2.3(7), automorphism dichotomy | `mulAut_trivial_or_fixedPointFree` | proved | stage 3 / S1 core | A coprime-order automorphism of a cyclic `p`-group is trivial or fixed-point-free. |
| HLM Lemma 2.3(7), conjugation form | `conj_action_trivial_or_fixedPointFree`, `conj_action_fixedPointFree_of_not_mem_centralizerIn` | proved | stage 3 / S1 | Internal subgroup/complement form needed by the main proof. |
| Fixed-point-free coset conjugacy | `isConj_mul_of_fixedPointFree` | proved | stage 3 / S2 | Every element of the coset is conjugate to the acting element. |
| Centralizing-order multiplication | `orderOf_mul_of_mem_centralizerIn` | proved | stage 3 / S3 | Uses coprimality of orders. |
| HLM Lemma 2.3(6) | `psi_eq_of_prime_power_complement` | proved | stage 3 / S4 | Full internal complement identity; the sum is over `orderOf f` in `F`, matching the draft. |
| Draft Step 2 (A3) | `exists_normal_cyclic_sylow_of_small_index` | proved | stage 4 / T-Step2 | Slightly more general than the draft row: it needs only that `r` is a prime divisor of the odd group order, not explicitly that `r` is the largest prime divisor. |
| Index-divisibility arithmetic in draft Step 3 (A4) | `zpowers_index_eq_of_dvd_of_lt_two_mul` | proved | stage 5 support | Positive index `<2r` divisible by prime `r` equals `r`. |
| Draft Step 3 trichotomy input | `Thm31Statement` | hypothesis | HLM Comm. Algebra 47 (2019), Theorem 3.1 | Encoded as `H_Thm31`; see the docstring in `Main.lean`. |
| Draft Step 3 exceptional-case estimate | `lemma24Statement_proved` | proved | HLM Lemma 2.4, proved from first principles | The proposition `Lemma24Statement` is unchanged from the tightened odd-prime source encoding in `Main.lean`; it is now proved in `PsiQ2/Lemma24.lean` rather than assumed. |
| Non-cyclic `f(q)` input | `Thm9Statement` | hypothesis | HLM Theorem 9 as attributed to arXiv:1901.09662 | Retained as exact documentation of the published theorem and as an input only to the legacy `main_conditional`; it is **no longer an input** to `main_conditional_v2`. |
| AAI input | `AAIStatement`, `aaiStatement_proved` | proved | Amiri–Jafarian Amiri–Isaacs 2009; proof text used is the open UnB dissertation reproduction | The strict published theorem is proved as `aai_strict`; the encoded non-strict `AAIStatement` is derived from it as `aaiStatement_proved`. See `docs/aai_proof_map.md`. |
| HLM Lemma 2.1 endpoint needed here | `hlmF_le_121_521` | proved | elementary algebra | Proves `hlmF r ≤ 121/521` for `r ≥ 5`. The full monotone-on-`[2,∞)` theorem is not separately formalized because the draft uses only this endpoint consequence. |
| Largest prime at least five (A1) | `r_ge_five` | proved | elementary finite-group arithmetic | If the largest prime were `3`, the group would be a `3`-group and hence nilpotent. |
| Step 3 case (iii): `P` noncyclic | `not_isCyclic_of_primeIndexCase3` | proved | assembly support | Uses the trivial intersection of the two cyclic factors and the subgroup lattice of a cyclic group. |
| Step 3 case (iii): least prime of `P` | `minFac_card_sylow_of_not_cyclic` | proved | assembly support | The noncyclic Sylow `r`-subgroup has cardinal a positive power of `r`. |
| Draft Step 3 exceptional branch assembly (A5) | `false_of_primeIndexCase3` | proved | proof assembly | The intermediate lemma still takes `H_Lemma24` as an explicit argument and is proved conditionally on it and `H_Thm9`; in the final theorem that argument is instantiated by `lemma24Statement_proved`. |
| Case-(iii) Sylow ratio estimate (T2.1) | `psiRatio_case3_sylow_le` | proved | exact cyclic arithmetic from `psi_zpower_pair_eq_hlm` | For `P = ⟨a⟩ × ⟨b⟩` with `o(a)=r^(α−1)`, `o(b)=r`, `r` prime, `r ≥ 5`, and `α > 1`, proves `psi P / psiC (r^α) ≤ 121/521`. At `α = 2` the exact ratio is `hlmF r`; monotonicity in `α` gives the general case. |
| Exceptional branch without Theorem 9 (T2.2) | `false_of_primeIndexCase3_v2` | proved | Brief 19 / T2 | Same exceptional-branch contradiction as before, but uses `psiRatio_case3_sylow_le` rather than `H_Thm9`. It still passes through the now first-principles-proved Lemma 2.4. |
| Conditional theorem without Theorem 9 (T2.3) | `main_conditional_v2` | proved | `PsiQ2/Thm9.lean` | Proved conditionally on `H_AAI` and `H_Thm31` only. The original `main_conditional` and `main_conditional_with_lemma24` are unchanged. |
| AAI Lemma A, complement-coset form | `sum_coset_le_orderOf_mul_psi` | proved | AAI proof reproduction, Lemma A | Gives the pointwise coset inequality and exact equality case for complement representatives; packaging differences are documented in `docs/aai_proof_map.md`. |
| AAI Corollary B | `psi_sylow_factor_bound` | proved | AAI proof reproduction, Corollary B | For a normal cyclic Sylow subgroup, `psi G ≤ psi P * psi (G/P)`, with equality exactly when `P` is central. |
| AAI Lemma C | `maxPrimeFac_mul_totient_ge` | proved | AAI proof reproduction, Lemma C | Division-free form `n ≤ maxPrimeFac n * totient n`, equivalent to `φ(n) ≥ n/p`. |
| AAI Corollary D | `sq_div_maxPrimeFac_lt_psiC` | proved | AAI proof reproduction, Corollary D | Strict cyclic lower bound `n²/maxPrimeFac n < psiC n`. |
| AAI small-index normal Sylow step | `exists_normal_cyclic_sylow_of_prime_index` | proved | AAI proof reproduction, main induction support | No oddness hypothesis is required. |
| AAI cyclic-maximality induction | `isCyclic_of_psiC_le_psi` | proved | AAI proof reproduction, Theorem I | Strong induction on the group order; if `psiC |H| ≤ psi H` then `H` is cyclic. |
| AAI strict theorem | `aai_strict` | proved | Amiri–Jafarian Amiri–Isaacs 2009 | Exact strict form: non-cyclic finite `H` implies `psi H < psiC |H|`. |
| Conditional theorem without AAI or Theorem 9 | `main_conditional_v3` | proved | `PsiQ2/AAI.lean` | Proved conditionally on `H_Thm31` only. `aaiStatement_proved` instantiates the AAI argument of `main_conditional_v2`. |
| Draft Step 3 nilpotent branch exclusion (A6) | `false_of_nilpotent_case` | proved | proof assembly | Direct contradiction with the non-nilpotence hypothesis. |
| Schur–Zassenhaus complement existence | `Subgroup.exists_right_complement'_of_coprime` | proved in mathlib | mathlib pin | Available at the pin. |
| Draft Step 4 complement extraction (A7) | `step4_setup` | proved | proof assembly | Extracts the complement and records cardinality, coprimality, oddness, `9 ∣ \|F\|`, and `minFac \|F\| = 3`. |
| Step 4a non-nilpotence descent | `not_nilpotent_of_centralising_complement` | proved | proof assembly | Uses the direct-product equivalence induced by a centralising complement. |
| Draft Step 4a ratio descent identity | `psiRatio_eq_of_centralising_complement` | proved | stage 4 / T-Step4a | Proves `psiRatio G = psiRatio F` when the complement centralizes `P`. |
| Draft Step 4a induction application (A8) | `step4a_false_of_centralising_complement` | proved | proof assembly | Transfers the residual hypotheses to `F`, proves `card F < card G`, and applies the strong-induction hypothesis. No external hypothesis is used in this lemma. |
| Draft Step 4b `r ≥ 7` action argument (A9) | `r_ge_seven_of_not_centralised` | proved | proof assembly | Uses divisibility in `Aut P`, coprimality, oddness of the complement, and parity of `r-1`. |
| Draft Step 4b ratio rewriting (A10) | `psiRatio_eq_centralizer_ratio_form` | proved | proof assembly | Converts the proved sum identity into `(1-u)z+uc`. |
| Draft Step 4b bounds and contradiction (A11) | `step4b_ratio_le` | proved | proof assembly | Proved conditionally on `H_AAI`; combines it with `z_bound`, `u_bound`, and `final_arith`. |
| Draft Step 4 common branch | `step4_false` | proved | proof assembly | Proved conditionally on `H_AAI` and on the strong-induction hypothesis supplied as an argument; handles both centralising and noncentralising complements. |
| Main conditional theorem | `main_conditional` | proved | `PsiQ2/Lemma24.lean` | Proved conditionally on `H_AAI`, `H_Thm9`, and `H_Thm31` only. The proof is complete and contains no `sorry`. The intermediate four-input assembly is retained as `main_conditional_with_lemma24`. |
| Sharpness example `C7 ⋊ C9` | — | not started | optional for upper bound | Not needed for the inequality itself. |
| Equality classification remark | — | not started | explicitly only a draft remark | Outside the brief’s main target. |
| First-principles proof of HLM Lemma 2.4 | `lemma24_case3_proved`, `lemma24Statement_proved` | proved | stretch task T3 | Proved from first principles. The key exact formula is `psi_zpower_case3_eq_centralizer_formula`; strictness comes from `centralizerIn_zpowers_b_ne_top` and `psi_lt_of_subgroup_ne_top`. |

## External hypotheses and realistic later work

* `H_AAI`: no longer external. The strict published theorem is proved as
  `aai_strict`, and the encoded inequality is proved as `aaiStatement_proved`.
* `H_Thm9`: likewise research-level, depending on detailed finite-group
  analysis. Large. It is no longer needed by the current `main_conditional_v2`
  development; the general statement remains unproved and is kept only as the
  source-shaped proposition `Thm9Statement` and as an input to the legacy
  `main_conditional`.
* `H_Thm31`: a structural finite-group theorem. More localized than the two
  preceding items but still a significant formalization. It is one of the two
  remaining inputs to `main_conditional_v2`, and the only remaining input to
  `main_conditional_v3`.
* HLM Lemma 2.4 is no longer external: `lemma24Statement_proved` proves the
  unchanged source-encoded proposition from first principles.

No needed API was identified that exists on current mathlib master but is absent
at the pinned revision. In particular Schur–Zassenhaus, the Sylow congruence,
cyclic-group automorphism facts, complement theory, and nilpotence classes are
all present at the pin.

## Statement-shape notes

* The external statements are universe-polymorphic definitions in `Main.lean`.
  `main_conditional` instantiates them at the same universe `u` as the ambient
  group. This is the strength actually used for subgroups and complements in
  the proof; it does not add any mathematical hypothesis. `Lemma24Statement`
  remains in `Main.lean` for exact source-shape comparison and is proved as
  `lemma24Statement_proved`; `AAIStatement` is proved as
  `aaiStatement_proved`; `Thm9Statement` is retained only as source-shaped
  documentation and for the legacy three-input theorem. The sole remaining
  external input to the strongest current assembly, `main_conditional_v3`, is
  `Thm31Statement`, whose exact source statement is documented in
  `docs/thm31_source.md`.
* `z_bound` includes oddness of `s`, as already documented in Brief 17.
* Semidirect products are encoded internally by normal subgroup/complement
  pairs, and direct products in case (iii) are encoded by commutation,
  generation, and trivial intersection.
