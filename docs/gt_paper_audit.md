# The paper audit — claim-level map between the paper, the Lean development, and the cited sources

**gt-brief-09 working document, 2026-12-27.** This document audits every
displayed result of *A sharp bound for sums of element orders in non-nilpotent
groups of odd order* (`paper/Sharp bound sums of element orders odd order.md`)
against the Lean development it claims as formalisation and against the opened
sources it cites. It is the audit deliverable of gt-brief-09, classified as a
brief working document: it is evidence for the review, not a frozen
publication, and it may be superseded by later audit briefs.

**Sources opened for this audit** (discipline 5: literature claims require
opened sources), with the local text extractions used:

| ref | paper | status |
|---|---|---|
| [1] | Amiri–Jafarian Amiri–Isaacs, *Sums of element orders in finite groups*, Comm. Algebra 37 (2009) | **UNVERIFIED** — not on arXiv under its title or authors' arXiv listings; no copy opened |
| [2] | HLM, *An exact upper bound …*, arXiv:1610.03669v1 | opened (`tmp/hlm-exact-1610.03669.pdf`, text `tmp/hlm-exact.txt`) |
| [3] | HLM, *Sums of element orders in groups of order 2m with m odd*, Comm. Algebra 47 (2019) | opened (`tmp/hlm-2m-commalg-2019.pdf`; SHA-256 verified; see the gt-brief-11 correction note) |
| [4] | HLM, *The second maximal groups …*, arXiv:1901.09662v1 | opened (`tmp/hlm-second-maximal-1901.09662.pdf`, text `tmp/hlm-second-maximal.txt`) |
| [5] | HLM, *Sums of element orders in groups of odd order*, arXiv:1905.12291v1 | opened (`tmp/hlm-odd-order-1905.12291.pdf`, text `tmp/hlm-odd-order.txt`) |
| [6] | Marques, MSc dissertation, Brasília 2020 | **UNVERIFIED** — the UnB repository item could not be located; no copy opened |
| [7] | Tărnăuceanu, *A criterion for nilpotency …*, arXiv:1903.09744 | opened (`tmp/tarnauceanu-1903.09744.pdf`, text `tmp/tarnauceanu.txt`) |

**Match classes** (per the brief spec): `exact` — the Lean statement is the
paper claim; `reformulated` — same mathematics, different packaging (say how);
`weaker in Lean` / `stronger in Lean` — precisely; `not formalised` — whether
it is a computer check, a cited input, or an expository remark; `unverified`.

## Review-correction note, 2026-12-27 (gt-brief-10 T0; additive)

The gt-brief-09 review found that the paper's prose proof of Theorem 11(1)
handled only the alternative "a Sophie Germain prime lies in `(q, 2q−3]`".
For the other two alternatives of the theorem hypothesis — "`2q+1` is prime"
and "`4q+1` is prime" — it did not show that every index-`j ≥ 2`
configuration of the second family is strictly below a first-family
candidate. The reviewer closed the prose gap in commit `bb2aba2` by adding
the comparisons `B(q) − J(q+2) > 0` and
`qConfigValue(q, 4q+1) − J(q+2) > 0`. The Lean development is unaffected:
`SGConditionStrict` is definitionally the three-way disjunction
`(2*q+1).Prime ∨ (4*q+1).Prime ∨ ∃ ℓ, ℓ.Prime ∧ (2*ℓ+1).Prime ∧ q < ℓ ∧ ℓ ≤ 2*q−3`
(`GeneralQ/JOne.lean:18-20`), and `configMax_eq_two_candidates` case-splits
on all three disjuncts (`GeneralQ/JOne.lean:387ff`). The `exact` row below is
therefore a judgement about the Lean statement, not about the pre-correction
paper prose.

Verification performed before this note was written: the diff of `bb2aba2`
and the current Theorem 11(1) paragraph were read; the two comparisons were
re-derived independently with exact computer algebra (sympy 1.14.0,
`sp.factor`/`sp.fraction`) from the paper's displayed formulas for `B(q)`,
`J(x)`, and the Lean/published closed form of `qConfigValue(q,4q+1)`. The
outputs were:

- `B(q) − J(q+2)`: numerator coefficients, descending,
  `[16, 140, 600, 1264, 1068, 416, 976, 992, 448, 128]`; denominator
  `(q² + 3q + 3)(4q² + 2q + 1)(16q² + 68q + 73)(q⁴ − q³ + q² − q + 1)`.
- `qConfigValue(q,4q+1) − J(q+2)`: numerator coefficients, descending,
  `[128, 1344, 3968, 3888, 1600, 3472, 2912, 704, 128]`; denominator
  `(q² + 3q + 3)(16q² + 4q + 1)(16q² + 68q + 73)(q⁴ − q³ + q² − q + 1)`.

Both numerator coefficient lists are positive and match the two displays
added to the paper in `bb2aba2` exactly.

## Review-correction note, 2026-12-27 (gt-brief-11 T0; additive)

The `2m` paper cited as the paper's reference [3] has now been opened. The
local manuscript PDF `tmp/hlm-2m-commalg-2019.pdf` was hash-checked before use:
332,244 bytes, SHA-256
`37c4539630cdddace4cc7df21db853ca233ca77146ffe32d8556e67e758f5cd2`.
Rendered manuscript page 8 (PDF page 8), at the start of Section III, states
Theorem 3.1 as follows: if `p` is the largest prime divisor of `|G|` and `G`
contains a cyclic subgroup `X` of index `p`, then `G = P ⋊ K`, where `P` is
the Sylow `p`-subgroup and `K ≤ X`; moreover either (1) `G` is nilpotent,
(2) `P` is cyclic, or (3)
`G = (⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩` with `K = ⟨y⟩`, `P = ⟨a⟩ × ⟨b⟩`,
`|a| = p^{n−1}` for some `n ≥ 2`, `|b| = p`, `(|y|,p) = 1`, `a^y = a`, and
`b^y = b^r` for an integer `r` not congruent to `1 mod p`.

Clause-by-clause comparison with the paper's (T4): the largest-prime and
cyclic-index hypotheses agree; the `G = P ⋊ K`, `K ≤ X` conclusion agrees;
the nilpotent/cyclic/exceptional trichotomy agrees; and the exceptional
orders, coprimality and conjugation clauses agree. The differences are only
parameter names: the paper calls the prime `r` where the source uses `p`,
uses `α` where the source uses `n`, and uses `k` for the conjugation exponent
where the source uses `r`. Accordingly (T4) is now verified.

The first page of the manuscript verifies the title, authors, journal
(“Published on Communications in Algebra”) and DOI
`10.1080/00927872.2018.1527924`. It does not print the volume or page range;
Crossref metadata for the same DOI records volume 47, issue 5, pages
2035–2048, matching the paper's reference entry. The reference entry does not
itself display the DOI; that is an omission of optional metadata, not an
incorrect citation. The paper itself is unchanged.

## A. Sections 1–2: the statements and the tools

| Paper claim (section) | Lean declaration(s), file | Match | Notes |
|---|---|---|---|
| Theorem 1 — odd order, minFac 3, `9 ∣ n`, non-nilpotent ⟹ `ψ′ ≤ 679/2623`; attained by `C₇ ⋊ C₉` (§1) | `main : ResidualQ2Statement G` in `Q3/Main.lean`; the attainment by the explicit group is part of `main_sharp`'s `↔` in `Q3/Equality.lean` | exact (inequality); attainment packaged with Theorem 3 | `ResidualQ2Statement` (`General/Statements.lean:190`) is verbatim the paper's hypothesis set; `psiRatio` is `ψ′`. The paper displays attainment inside Theorem 1's statement; in Lean attainment is the `←` direction of the equality `↔` in `main_sharp` — same mathematics, displayed differently. |
| Corollary 2 — nilpotence criterion + equality classification at `85/301` (§1) | `hlmCorollary2Statement_proved : HlmCorollary2Statement` in `General/HLMCorollary2.lean` | exact | The statement is the corollary verbatim: odd order, `ψ′ > 85/301` ⟹ nilpotent; non-nilpotent with `ψ′ = 85/301` ⟹ `(C₇ ⋊ C₃) × Cₘ`, `(m,42)=1`. |
| Theorem 3 — equality iff `(C₇ ⋊ C₉) × Cₘ`, `(m,63)=1` (§4) | `main_sharp` in `Q3/Equality.lean`; the underlying equivalence `equality_iff` same file; `IsExtremal63` encodes the family | exact | `main_sharp` bundles `≤` with the `↔`; the equality half is exactly Theorem 3. |
| (T1) — [5, Lemma 2.3(4)]: `ψ(Cₙ) ≥ qn²/(p+1)` (§2) | `psiC_lower` in `General/CyclicArithmetic.lean:392`: `(n.minFac) · n² / (n.maxPrimeFac + 1) ≤ psiC n` | exact | Same statement with `q = minFac`, `p = maxPrimeFac`. |
| (T2) — [5, Lemma 2.3(6)]: `ψ(G) = ψ(P)ψ(Z) + |P|·ψ(F∖Z)` (§2) | `psi_eq_of_prime_power_complement` in `General/CoprimeActions.lean:680` | reformulated | Lean has `∑ f with f ∉ Z, orderOf f` for `ψ(F∖Z)` — the literal sum rather than a named `ψ` on the complement of `Z` — and hypotheses `P` prime-power cyclic normal, coprime complement. Same mathematics. See the citation audit for the dropped `|F| > 1` hypothesis. |
| (T3) — [1]: `ψ(H) ≤ ψ(|H|)`, equality only if cyclic (§2) | `aai_strict` in `General/CyclicMaximality.lean:703`; packaged as `aaiStatement_proved : AAIStatement` | stronger in Lean | The paper quotes the nonstrict form with equality condition; the Lean development proves the strict form `ψ(H) < ψ(C_|H|)` for non-cyclic `H` directly, which is the equality-condition content. The paper's Section 6 says the strict form is formalised "following the reproduction of the proof in [6]" — consistent. |
| (T4) — [3, Theorem 3.1]: the prime-index structure trichotomy (§2) | `PrimeIndex.lean` development; the case distinction consumed as `primeIndexCase3` machinery in `General/PrimeIndexCase3.lean` and `Q3/Assembly.lean` (`not_isCyclic_of_primeIndexCase3`, `false_of_primeIndexCase3`) | reformulated | The paper quotes the structure theorem as a citation; Section 6 says it is formalised "in full, including K ≤ X … proved directly, not taken from a reference". The Lean development re-proves the content rather than citing it. Detailed row in the citation audit (source now opened and verified). |
| (T5) — [5, Lemma 2.4]: exceptional-case `ψ(G) < ψ(⟨a⟩×⟨b⟩)ψ(⟨y⟩)` (§2) | the exceptional-branch consumption chain in `Q3/Assembly.lean` (`false_of_primeIndexCase3` family) and `General/PrimeIndexCase3.lean` | reformulated | The strict product inequality is carried inside the case-elimination lemmas rather than as a standalone named theorem. Verified verbatim against the opened source — see the citation audit. Section 6 says "(T5), from first principles". |
| Computation (2.1) — `ψ(H)/ψ(r^α)` formula, `= f(r)` at `α = 2`, nonincreasing in `α`, `≤ 121/521` for `r ≥ 5` (§2) | `hlmF_le_121_521` in `General/CyclicArithmetic.lean:603`; the `ψ(⟨a⟩×⟨b⟩)` counting inside `PrimeIndexCase3` machinery | reformulated | The endpoint `≤ 121/521` for `r ≥ 5` is a named theorem; the displayed explicit formula for the ratio is carried inside the case analysis, not displayed as a standalone identity. The claimed monotonicity in `α` and the `α = 2` evaluation are folded into the same machinery. Detailed verification in the step map. |

## B. Section 3: the proof of Theorem 1, step by step

The Lean proof is organised in the parametric framework (numerical hypotheses
checked at `q = 3`, `c = 679/2623` by `q3_hypotheses` in `Q3/Main.lean`), so
the step carriers are sometimes the parametric lemma plus its `q = 3`
arithmetic certificate; both are given. The minimal-counterexample induction
of the paper is the strong induction inside the parametric assembly, not a
separate declaration.

| Paper claim (section) | Lean declaration(s), file | Match | Notes |
|---|---|---|---|
| Minimal counterexample setup (§3 opening) | the strong-induction kernel of the parametric assembly, `Parametric/Bounds.lean` / `main_conditional` family in `Q3/Assembly.lean` | reformulated | The paper inducts on `n` over the theorem statement; the Lean development packages the induction once parametrically in `(q, c)`. Same mathematics. |
| Step 1 — averaging: some `x` with `o(x) > (2037/2623)·n/(r+1)`, hence `[G:⟨x⟩] < (2623/2037)(r+1) < 2r` | `small_index` (`General/CyclicArithmetic.lean:828`) for the averaging over (T1); packaged `exists_zpowers_index_lt_two_of_large_ratio` (`Q3/Assembly.lean:31`); numerics `q3_step1_arithmetic` (`CyclicArithmetic.lean:627`) | exact | The chain: (T1) gives `ψ(G) > (679/2623)·3n²/(r+1)`; dividing by `n` summands gives the element; the order/index conversion gives the index bound. The final comparison `(2623/2037)(r+1) < 2r` at `r ≥ 5` is a numeric step the paper displays without justification — flagged for WS3 expansion. |
| Step 2 — `r ∤ [G:⟨x⟩]` ⟹ `P ⊲ G` since `[G:N(P)] ≡ 1 mod r`, `< 2r`, and `r+1` even can't divide odd `n` | `sylow_normal_of_le_zpowers_small_index` / `exists_normal_cyclic_sylow_of_small_index` (`General/SylowSmallIndex.lean:67,140`) | exact | The parity argument (`r+1` even) is inside the machine — contrast with the gt-brief-07 parity-free `< r` variant, which is a different theorem. |
| Step 3 — `r ∣ [G:⟨x⟩]` ⟹ index `= r`, (T4) applies; exceptional case gives `ψ′ < 121/521 < 679/2623` contradiction; otherwise `P` cyclic normal | `PrimeIndexCase3` machinery (`General/PrimeIndexCase3.lean`), eliminated at `q=3` by `false_of_primeIndexCase3` family (`Q3/Assembly.lean:298–338`) with the certificate `q3_case3_arithmetic` (`CyclicArithmetic.lean:940`) | exact | The numeric chain `ψ(H)/ψ(r^α) ≤ f(5) = 121/521` is (2.1) via `hlmF_le_121_521`; `121/521 ≤ 679/2623` is inside `q3_case3_arithmetic` (strict in the paper, nonstrict chained in Lean — same contradiction either way). |
| Step 4 setup — Schur–Zassenhaus `G = P ⋊ F`, `s = |F|`, `9 ∣ s` since `r ≠ 3` | `step4_setup` (`Q3/Assembly.lean:227`) | exact | |
| (4a) — `Z = F` ⟹ `ψ′(G) = ψ′(F)`, contradicting minimality | `psiRatio_eq_of_centralising_complement` (`General/SylowSmallIndex.lean:156`) + `step4a_false_of_centralising_complement` (`Q3/Assembly.lean:256`) | exact | The multiplicativity collapse `ψ(Cₙ) = ψ(P)ψ(Cₛ)` uses coprimality. |
| (4b) — `ψ′(G) = (1−u)z + uc` decomposition | `step4b_ratio_le` (`Q3/Assembly.lean:240`); the identity from (T2) = `psi_eq_of_prime_power_complement` | exact | |
| (4b) `c ≤ 1` by (T3) | `aai_strict` / the AAI chain | exact | |
| (4b) `r ≥ 7` and `u ≤ 7/43` | `seven_le_of_odd_prime_dvd_pred` (`CyclicArithmetic:213`) for `r ≥ 7`; `u_bound` (`CyclicArithmetic:253`) | exact | The automorphism-order argument (`ℓ ∣ r−1`, `r−1 ≥ 2ℓ ≥ 6`) is the content of the `seven_le` lemma; "u decreases in both r and a" is inside `u_bound`'s proof. The paper's justification sentence is compressed — WS3 expansion target. |
| (4b) `z ≤ 7/61` via the factorisation, `R(ℓ,b)` decreasing in `b`, `R(3,2) = 7/61`, `1/21` for `ℓ ≥ 5` | `z_bound` (`CyclicArithmetic:568`) with `z_bound_cross` (`:452`); the ratio monotonicity inside `sixty_one_mul_psiC_prime_pow_*` (`:343,378`) | exact | The paper displays `R(ℓ,b) > R(ℓ,b+1)` reduces to `(ℓ²−1)² > 0` — a displayed elementary fact, acceptable at the standard. The `ℓ ≥ 5` `1/21` comparison is inside `z_bound`'s proof — WS3 may want it displayed. |
| (4b) final — monotonicity in `z`, `c`, `u`, then `(1−7/43)(7/61)+7/43 = 679/2623` | `final_arith` (`CyclicArithmetic:581`) | exact | The monotonicity facts and the evaluation are one arithmetic lemma in Lean; the paper displays the evaluation. |

## C. Section 4: sharpness and the equality case

| Paper claim (section) | Lean declaration(s), file | Match | Notes |
|---|---|---|---|
| The extremal computation: `ψ(G₆₃) = 43·7 + 7·54 = 679`, `ψ(C₆₃) = 43·61 = 2623` | `Q3/Extremal.lean` development (the explicit `C₇ ⋊ C₉` construction, `c7AutTwo` etc.) | exact | The numerals are computed inside the extremal-construction module. |
| Attainment of the bound by `G₆₃` | the `←` direction of `main_sharp`'s `↔` | exact | |
| Theorem 3 — the full classification | `equality_iff` (`Q3/Equality.lean`); packaged `main_sharp` | exact | The induction-with-weak-inequality argument of the paper is the equality-proof structure in `Q3/Equality.lean` (1331 lines). The strictness propagation the paper describes ("strictly increasing in z … forces u = 7/43") is the equality-analysis machinery there. |
| The two automorphisms of order 3 give isomorphic semidirect products | inside `IsExtremal63`'s construction/`equality_iff` | reformulated | Carried in the extremal-structure machinery, not a standalone displayed fact. |
| Computer check: every group of odd order ≤ 2000 in scope satisfies the bound, exactly ten attain it (orders 63m, m = 1,5,11,13,17,19,23,25,29,31) | not in Lean — see the computation-provenance table (§E) | not formalised (computer check) | Provenance recorded in §E. |

## D. Section 5: the extensions to other smallest primes

| Paper claim (section) | Lean declaration(s), file | Match | Notes |
|---|---|---|---|
| Theorem 5 — Sophie Germain `q`: sharp bound `B(q)` + equality iff `(C_{2q+1} ⋊ C_{q²}) × Cₘ` | `sophieGermain_sharp` (`Parametric/SophieGermain.lean:1260`); `sgBound` = `B(q)`; attainment construction `sophieGermain_attained` same file | exact | The Lean statement bundles `≤` with the `↔` exactly as the paper. `IsCyclicPrimePowerExtremalAt q (2q+1)` encodes the family. |
| The numerals `B(3) = 679/2623`, `B(5) = 7831/57831`, `B(7) = 31547/569371` (§5 opening) | `sgBound`/`qConfigValue` evaluations inside the parametric modules | reformulated | Carried as definitional evaluations, not displayed standalone numerals; `main_sharp` recovered as instance at `q = 3` (`Q3/SophieGermainInstance.lean`). |
| The survey: only `q = 3, 5, 7` occur among non-nilpotent groups of odd order ≤ 2000 with `q² ∣ n`; maxima exactly `B(q)`; the q=5/7 extremal groups as listed | not in Lean — computer check, §E provenance | not formalised (computer check) | |
| Lemma 6 — Burnside-complement bound at `2r+1` conjugates | `psiRatio_le_of_card_sylow_eq_two_mul_add_one` (`General/NonNormalSylow.lean:1504`) | exact | Verbatim including the conclusion `1/(r²−r+1) + (q+1)²/q⁴`; uses mathlib's Burnside normal complement (`MonoidHom.transferSylow`), as Section 6 states. |
| The index-`< 4r` trichotomy after Lemma 6 (§5) | the `4r` variant machinery in `General/SylowIndexFour.lean` | exact | |
| Theorem 7 — `q = 7, 13` sharpness + equality | `q7_sharp` (`Parametric/Q7.lean:259`), `q13_sharp` (`Parametric/Q13.lean`); attainment theorems alongside | exact | `B(7) = qConfigValue 7 29`, `B(13)` at `p = 53` — the paper's numerals `31547/569371`, `610047/24372799` are the `qConfigValue` evaluations. |
| The `q = 17` paragraph — bound `25945/1096641`, extremal `(C₄₇ ⋊ C₂₃) × Cₘ` | `q17_sharp` (`Parametric/Q17Equality.lean`) | exact | |
| `c(q)` well-defined — the maximum over the two families exists | `IsConfigMax` (`GeneralQ/ConfigMax.lean:303`); existence and attainment separate theorems per Section 6 | reformulated | The paper's existence justification is one sentence; the Lean development carries existence as its own theorem. |
| Modified Step 1 — index below `qr` suffices; trichotomy index `= r` / normal cyclic / non-normal with `< q` automorphism index | `step1_index_lt_q_mul_r` (`General/SylowIndexQ.lean:108`) | exact | The third disjunct includes `2r+1 ≤ n_r < qr` and `N_G(P) ≤ C_G(P)` — exactly the paper's dichotomy feeding Lemma 6′. |
| Lemma 6′ — general `n_r > 1` bound `R(r,a)(1 + (n_r/(2r+1))(q+1)²/q⁴) + (q+1)²/q⁴` | `psiRatio_le_of_nonnormal_cyclic_sylow` (`General/NonNormalSylowGeneral.lean:845`) | reformulated | Lean writes `R(r,a)` explicitly as `psiC(r^{a−1})/psiC(r^a)` with `a` the `r`-factorization of `|G|` (same thing, `P` Sylow) — otherwise verbatim. The "in particular `≤ τ(q)` when `n_r < qr`" consequence is chained in the TauArithmetic development. |
| Theorem 8 — sharp bound `c(q)` conditional on `c(q) > τ(q)`, two-family equality classification | `generalQ_sharp_of_tau` (`GeneralQ/FrontierV4.lean`) | exact | `IsConfigMax q c` encodes "c is the max over the two families"; `IsGeneralQExtremal` the either-family classification. The paper's note "in the second case q² divides m but the power of q in m is not restricted further" matches the encoding. |
| `T(q) = (q+3)/(4q(q+2))` Step-1′ threshold | `step1Threshold` (`GeneralQ/TauArithmetic` development) | exact | |
| `τ(q)` closed form, "about `2/q²`" | `tau` with `tau_eq_closed` (`GeneralQ/TauArithmetic.lean`) | exact | "about 2/q²" is expository — no formal content. |
| Theorem 9 — (IC)/(NT) suffice for `c(q) > τ(q)` | `tau_lt_configMax_of_IC` (`TauArithmetic:179`) for (IC); the (NT) chain `configMax_gt_threshold_iff` (`Frontier.lean`) + `tau_lt_threshold` (`TauArithmetic:126`, `τ < T` for `q ≥ 8`); packaged `generalQ_sharp_of_IC`, `generalQ_sharp_of_NT_or_IC` | exact | The polynomial substitution claim of the proof sketch ("after substituting k = t+1 and q = 2k+2+s the difference has a numerator with all coefficients positive") is inside the TauArithmetic certificates — WS3 polynomial-display target. |
| The exact equivalence `c(q) > T(q) ⟺` (NT) for `q ≥ 11` | `configMax_gt_threshold_iff` (`GeneralQ/Frontier.lean`) | exact | |
| (IC) holds for every prime `5 ≤ q ≤ 10⁸`; largest `k = 142` at `q = 73342163`; tightest at `q = 7` (`k = 2`); fails at `q = 3` | computer search — scripts, §E provenance | not formalised (computer check) | The `q ≤ 10⁴` sub-range is separately machine-checked via certificates (`generalQ_sharp_of_le_10000`), as Section 6 states. |
| `c(3) = 679/2623`, `c(5) = B(5)`, `c(7) = B(7)` — so Theorems 1/3/5/7 are the conclusion of Theorem 8 at `q = 3, 5, 7` | the consistency development `GeneralQ/Consistency.lean` | exact | |
| Corollary 10 — conclusion of Theorem 8 for every odd prime `q ≤ 10⁸`; `q ≤ 10⁴` entirely in Lean | `generalQ_sharp_of_le_10000` (`GeneralQ/UnconditionalV4.lean:27`) for the `10⁴` part; the `10⁸` part is the (IC) computer search plus the conditional theorem | reformulated | The `10⁸` claim is conditional-on-search in exactly the way the paper states; the Lean covers `q ≤ 10000` — note the paper writes `10⁴` and the declaration uses `10000`, consistent. |
| "Which family attains" — index `k`, `j < k` forcing, at most `k` explicit values, first family strict at Sophie Germain `q` | `primeIndex` machinery (`GeneralQ/ConfigMax.lean`); the candidate reduction `configurationCandidates` same file | exact | |
| Theorem 11(1) — `c(q)` the larger of two explicit candidates | `configMax_eq_two_candidates` (`GeneralQ/JOne.lean:387`) | exact | The `max` form in Lean subsumes the "second counting only if `2ℓ₁+1 < 2kq+1`" clause; `SGConditionStrict` encodes the hypothesis disjunction of Theorem 11's opening. Review correction, 2026-12-27: the paper's prose originally proved the `j ≥ 2` exclusion only for the Sophie-Germain-interval alternative; the missing `2q+1`-prime and `4q+1`-prime alternatives were closed in `bb2aba2` by the displayed comparisons `B(q) − J(q+2) > 0` and `qConfigValue(q,4q+1) − J(q+2) > 0` (see the dated note above). This does not change the `exact` Lean-correspondence judgement, which concerns the Lean statement. The polynomial inequality of the proof sketch is inside `JOne` — WS3 display target. |
| Theorem 11(2) — exactly one group attains `c(q)`; for `q ≥ 11` a single explicit family | `unique_maximiser_of_sgConditionStrict` (`GeneralQ/TiesComplete.lean:783`); the mod-3 valuation input `familyA_ne_sg_pair` (`:397`); packaged `generalQ_sharp_explicit`, `generalQ_sharp_explicit_of_le_1000` (`GeneralQ/Explicit.lean`) | exact | The "ℓ ≡ 2 mod 3" argument and the divisibility-by-exactly-9 valuation are the `padicValRat` machinery in `TiesComplete`. |
| Theorem 11(3) — the `ℓ₁ ≤ kq − 2(k²−1)` criterion at `k ≥ 2`, `q ≥ 4k³`; one direction at `q ≥ 3k` | `familyB_wins_iff_all_index` (`GeneralQ/TransitionAllK.lean:400`); directions `sg_pair_gt_familyA_of_le` (`:324`, at `3k ≤ q`) and `sg_pair_lt_familyA_of_ge` (`:342`, at `4k³ ≤ q`) | exact | The substitution polynomials ("after substituting k = t+2 and q = 3k+s …") are inside the TransitionAllK certificates — WS3 display target. |
| The second valuation argument — `P ≡ 2 mod 3` dividing `q⁴−q³+q²−q+1` separating families | `familyA_ne_familyB_of_phi10_prime` (`GeneralQ/TiesComplete.lean:656`) | exact | `phi10Nat q` is the cyclotomic factor. |
| "about 91% of primes q < 10⁶" | computer check — §E provenance | not formalised (computer check) | |
| The two further tie facts (`q ≡ p ≡ 2 mod 3` impossibility; `j ≥ q³` forcing) and the exact search over ~a million configurations | the tie facts are in `TiesComplete`; the search is a computer check — §E | mixed | Tie facts exact; the search not formalised. |
| The winner computation for every prime `5 ≤ q ≤ 10⁷` (first family wins exactly at SG primes and `q ∈ {7,13}`; ℓ₁ the maximiser; no ties) | computer check — §E provenance | not formalised (computer check) | |
| The NT ⟹ infinitely-many-Sophie-Germain implication (§5, what-is-proved) | `infinite_sophieGermain_of_forall_NT` (`GeneralQ/Frontier.lean:728`) | exact | Uses Dirichlet (`Nat.forall_exists_prime_gt_and_modEq`) as the paper says. |
| "What is proved and what is open" status claims (§5 end) | the unconditional endpoints: `generalQ_sharp_of_le_10000` (`q ≤ 10⁴`), the SG-prime/`q = 7,13,17` direct results; the rest observations | exact | Verified row by row in the WS3 status-pass. |

## E. Computations and provenance (WS1c)

Every computer-check claim of the paper, its artifact status in this
repository, and the documented run data. Exact rational arithmetic is the
repository standard (no floating point decides any comparison anywhere).

| Paper claim | Artifact / document | Provenance verdict |
|---|---|---|
| The order-≤-2000 group inspection ("ten groups" of orders `63m`; the `q = 3,5,7`-only survey with extremal groups as listed) | **No artifact in this repository** — no script, no output data, no run record found (`scripts/`, `data/`, `docs/` all searched). The `data/groups/` directory is the legacy concept-graph pipeline (different project: commuting probabilities), not a ψ-survey | **unverified** — presumably an external GAP/SmallGroups computation by the author; consistent with the machine-checked classification but not independently confirmable from this repository. The paper should either point at the artifact or soften to a reference; flagged for the report |
| The extremal computation `ψ(G₆₃) = 679`, `ψ(C₆₃) = 2623` | machine-checked inside `Q3/Extremal.lean` | verified in Lean |
| (IC) for every prime `5 ≤ q ≤ 10⁸`; largest `k = 142` at `q = 73342163`; tightest `(2k+2)/q = 6/7` at `q = 7` | `scripts/brief28_ic_scan.rs` (deterministic Miller–Rabin, exact integer comparisons); run record in `docs/frontiers_v4.md`: 5,761,453 primes examined, no failures, `k = 142` at `q = 73342163`, `(2k+2)/q` max `6/7` at `q = 7` — matches the paper verbatim; outputs `data/brief28_ic_*.csv` | verified as documented computation |
| (IC) certificates for `q ≤ 10⁴` inside Lean ("one explicit prime for each q") | generated by `scripts/brief28_generate_ic_certificates.py`, consumed in `GeneralQ/UnconditionalV4.lean` | verified — these are machine-checked, unlike the `10⁸` scan |
| The winner computation for `5 ≤ q ≤ 10⁷`: first family wins exactly at SG primes and `q ∈ {7,13}`; maximiser always `(ℓ₁, 2ℓ₁+1)`; no ties | `scripts/brief26_transition.py` with run record in `docs/brief26_transition.md`: 664,577 primes, exact rational cross-multiplication, runtime 519.743 s, family A `56032` / family B `608545`, index-one primes `56030`, output `data/brief26_transition.csv`; brute-force cross-check on 667 primes below 5000, zero mismatches | verified as documented computation — the paper's claims match the scan record exactly |
| "about 91% of primes `q < 10⁶`" — the Φ₁₀-valuation applicability frequency | `scripts/brief27_route2.py`; run record in `docs/brief27_ties.md`: for the 78,496 primes `5 ≤ q < 10⁶`, the condition (a prime `P ≡ 2 mod 3` dividing `Φ₁₀(q)` but not `k(q)`) holds for 71,701 (91.34%); data `data/brief27_route2*.csv` | verified as documented computation — note the paper writes "not dividing `p − 1`" where the scan tests "not dividing `k(q)`"; since `p − 1 = 2kq` and `P` is an odd prime with `P ∤ q` (as `Φ₁₀(q) ≡ 1 mod q`), the two are the same condition — consistent |
| The exact tie search "over about a million configurations of each family" | `scripts/brief28_tie_scan.py`; run record in `docs/brief28_ties.md`: ranges `5 ≤ q ≤ 2000`, `p ≤ 10⁷`, `5 ≤ ℓ ≤ 5000`, `p′ ≤ 10⁷`, all values distinct, no cross-family ties | verified as documented computation — the documented ranges are as stated; "about a million configurations" is consistent with the range sizes |
| The `c(q)/τ(q)` search finding no violations ("no q violating the hypothesis of Theorem 8 was found in the search") | `scripts/brief28_ctau_scan.py`; run record in `docs/frontiers_v4.md`: exact scan to `q ≤ 10⁶` using the finite-candidate rule, minimum observed ratio `c(q)/τ(q) ≈ 1.3309` at `q = 7` | verified as documented computation |
| The Sophie-Germain-condition survey behind the NT/IC frontier status | run record in `docs/frontiers.md`: all 78,496 primes `5 ≤ q < 10⁶` satisfy `SGCondition`; the extra `(q+2, 4q+9)` clause holds for 1,261 | verified as documented computation |

## F. Section 6 — the formal-verification inventory, claim by claim (WS1c)

The paper's own inventory of the formalisation, audited against the
development. Every declaration name in Section 6 was resolved to its defining
module; the specific content claims below were checked individually.

| Section 6 claim | Verdict | Evidence |
|---|---|---|
| `main` displayed verbatim | accurate | `Q3/Main.lean:23` — verbatim, including `ResidualQ2Statement` (`General/Statements.lean:190`) |
| "ψ(m) proved equal to ψ of an actual cyclic group of order m" | accurate | `psiC` is defined as `psi` of `cyclicZMod m` — the definition itself is the claim |
| "no hypotheses beyond these; standard axioms only; no sorry, no native_decide, no additional axiom" | accurate | enforced by `check.sh` (forbidden-artifact scan, axiom audit, closure check) at the frozen tags; the cached audit `lean/.lake/psiq2-axiom-audit.out` shows `[propext, Classical.choice, Quot.sound]` for the audited endpoints |
| (T1), (T2), `u ≤ 7/43`, `z ≤ 7/61`, (2.1) formalised | accurate | `psiC_lower`, `psi_eq_of_prime_power_complement`, `u_bound`, `z_bound`, `hlmF_le_121_521` — verified |
| "together with their equality cases `u = 7/43`, `z = 7/61`" | accurate | `final_arith_eq` (`Q3/Equality.lean:43`) proves the equality corner `u = 7/43 ∧ z = 7/61 ∧ c = 1` — the equality-case content exists inside the equality analysis |
| (T3) strict, "following the reproduction of the proof in [6]" | accurate as a claim about the development | `aai_strict` docstring says verbatim it follows Marques Chapter 2 — the source [6] itself is UNVERIFIED (not opened); see the citation audit |
| (T5) from first principles | accurate | the exceptional-branch machinery re-proves the content inside `PrimeIndexCase3` |
| (T4) "in full, including K ≤ X … Maschke replaced by an explicit eigenvector argument" | accurate as a claim about the development | the `PrimeIndex*` module family carries the structure theorem internally; source [3] itself now opened and verified — see the citation audit |
| `main_sharp` displayed verbatim; `IsExtremal63` gloss | accurate | verbatim in `Q3/Equality.lean` |
| "does not use the f(q) bound of [4]; the exceptional case uses (2.1) instead" | accurate | the `q = 3` exceptional branch chains `hlmF_le_121_521`, not any `f(q)` — confirmed in the WS5-era architecture and unchanged |
| The parametric-framework description | accurate | `q3_hypotheses` (`Q3/Main.lean:13`) instantiates `Q2Hypotheses 3 (679/2623)` |
| `thm9StatementOdd_proved` verbatim + scoping commentary | accurate | verified in gt-brief-02 and unchanged; the odd-order scoping and the exclusions (equality classification, q = 2) are verbatim correct |
| `hlmTheoremAQ3Statement_proved` verbatim + "exact division hypothesis load-bearing" | accurate | verified in gt-brief-03/04 |
| `hlmCorollary2Statement_proved` verbatim + assembly description | accurate | verified in gt-brief-04 |
| "[5]'s inequality content in full: Theorem A part (2) at q > 3, Corollary B numerals 85/301, 337/2101" | accurate | `hlmTheoremAQGt3IneqStatement_proved` and `hlmCorollaryBIneqStatement_proved` (`General/HLMCorollaryB.lean:24,48`) |
| Bertrand strong form machine-checked "at exactly that strength" | accurate | `exists_prime_strong_bertrand` (`General/StrongBertrand.lean:320`) — a prime strictly between `n` and `2n − 1` for `n > 3`, split at `512` |
| The three `hlm711` declarations verbatim | accurate | verified in gt-brief-07, frozen |
| "the p = 3 case of Theorem 1 of [2] consumes the strict bound (Theorem 3 of [2])" | accurate | `hlm711_theorem3` applied at `HLM711Theorem1.lean:1019`, inside the `p = 3` argument |
| `thm9Statement_proved` verbatim + case-split description | accurate | verified in gt-brief-07 |
| `sophieGermain_sharp` verbatim; `sophieGermain_attained` constructs the group | accurate | `Parametric/SophieGermain.lean:1260,1282` |
| Lemma 6 / Theorem 7 / q = 17 / Theorem 8 / Lemma 6′ / modified Step 1 / Theorem 9 chain / Corollary 10 / Theorem 11 triple / the uniform inequalities / the explicit forms / the valuation pair / the SG-infinitude reduction | accurate | every named declaration resolved — see the Section D rows for the defining modules |
| "(IC) certified by one explicit prime for each q" for `q ≤ 10⁴` | accurate | certificates generated by `scripts/brief28_generate_ic_certificates.py`, consumed in `UnconditionalV4.lean` |
| "The cases q = 5 and 7 are also stated in the unified form" | accurate | `generalQ_sharp_q5`, `generalQ_sharp_q7` (`GeneralQ/SmallCases.lean:56,76`) |
| "The searches … are scripts and are not part of the Lean development" | accurate — and important | confirmed: nothing computational enters the Lean; the §E table records the artifacts |
| "Code: … tag gt-brief-07" | accurate as the current freeze reference at the time of the review; note the tag is **local-only** by repository convention (not pushed) — the citation is correct but the artifact referenced is the pushed master at the penultimate commit plus one local commit; flagged as a citation-reproducibility caveat for the report |
| "the build was reproduced from a clean checkout on a second machine" | unverifiable by this audit | a claim about the author's environment, not checkable against sources; no reason to doubt it, but it is outside the audit's reach |
| "Lean v4.36.0, mathlib commit fc4f59e" | accurate | `lean/lean-toolchain` is `leanprover/lean4:v4.36.0`; `lean/lake-manifest.json` pins mathlib at `fc4f59e577fe…` — both verbatim |

## G. The citation audit (WS2)

One row per quoted tool and per attribution. "Verbatim location" references
the arXiv text extraction (`tmp/*.txt` line numbers are extraction-specific;
the theorem numbering is the source's own). Verdicts: MATCH / MATCH-WITH-NOTE
/ DISCREPANCY / UNVERIFIED.

| Paper citation | Exact statement in the opened source | Verdict | Differences / notes |
|---|---|---|---|
| (T1) [5, Lemma 2.3(4)] | "If q and p are the smallest and the largest prime divisors of n, then ψ(Cₙ) ≥ qn²/(p+1)" — verbatim in [5] §2, itself attributed there to "([11], Proof of Lemma 2.9(2))" where [5]'s ref [11] is the audited paper's [2] | MATCH | The paper's citation is exactly correct. Provenance chain: the content is the cyclic-estimate step inside [2]'s Lemma 2.9 proof, restated as a numbered item in [5]. |
| (T2) [5, Lemma 2.3(6)] | "Let G = P ⋊ F, where P is a cyclic p-group and F is a group satisfying **|F| > 1** and (p,|F|) = 1. Let Z = C_F(P). Then ψ(G) = ψ(P)ψ(Z) + |P|ψ(F∖Z)" | MATCH-WITH-NOTE | The paper's quote drops the hypothesis `|F| > 1`. The resulting stronger statement is still true (at `|F| = 1` the sum is empty and the identity is trivial), so this is a harmless strengthening, not an error — but it is a dropped hypothesis against the source, recorded per the audit discipline. The paper's formula is otherwise verbatim. |
| (T3) [1] | source not opened — [1] (Comm. Algebra 37, 2009) is not on arXiv and no copy was located | UNVERIFIED | Corroborated but not verified: [7]'s Theorem A restates the same content ("ψ(G)/ψ(Cn) ≤ 1 with equality iff G cyclic"), and [4]'s abstract restates it verbatim with the year 2009. The paper's quote "ψ(H) ≤ ψ(|H|), equality only if H cyclic" is consistent with both restatements. No correction made or warranted. |
| (T4) [3, Theorem 3.1] | rendered manuscript p. 8: if `p` is the largest prime divisor of `|G|` and `X` is cyclic of index `p`, then `G = P ⋊ K` with `P` the Sylow `p`-subgroup and `K ≤ X`; moreover `G` is nilpotent, or `P` is cyclic, or `G = (⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩` with `K = ⟨y⟩`, `P = ⟨a⟩ × ⟨b⟩`, `|a| = p^{n−1}` (`n ≥ 2`), `|b| = p`, `(|y|,p) = 1`, `a^y = a`, `b^y = b^r`, `r ≢ 1 (mod p)` | MATCH | Clause-by-clause agreement. Parameter renamings only: paper prime `r` = source `p`; paper `α` = source `n`; paper exponent `k` = source `r`. Source SHA-256 and bibliographic verification are in the gt-brief-11 correction note. |
| (T5) [5, Lemma 2.4] | "Let G = (⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩, where p is an odd prime number and o(a) = p^{α−1} for some integer α > 1, o(b) = p, (o(y),p) = 1, a^y = a and b^y = b^r for some integer r not congruent to 1 modulo p. Then ψ(G) < ψ(⟨a⟩ × ⟨b⟩)ψ(⟨y⟩)" | MATCH | Verbatim, including all hypotheses. (Note the source uses `r` for the conjugation exponent where the paper uses `k`, and the source's prime is `p` where the paper writes `r` — parameter renaming only, no content difference.) |
| [4], the `f(q)` bound | **Theorem 4** of arXiv:1901.09662v1: "Let q be a prime and let G be a non-cyclic [q-least-prime-divisor] group of order n. Then ψ(G)/ψ(Cn) ≤ ((q²−1)q+1)(q+1)/(q⁵+1) = f(q), with equality iff n = q²k, (k,q!) = 1, G = (C_q × C_q) × C_k" — note `((q²−1)q+1)(q+1) = q⁴+q³−q²+1`, the paper's numerator | MATCH | The paper cites [4] only as "the bound of [4]" / "the inequality of [4]" without a theorem number — accurate. **Numbering map (recorded for the reader):** the f(q) bound is Theorem 4 of [4] arXiv v1; it is restated inside [5] as [5]'s own **Theorem 9** ([5] cites it as "Theorem 4 of [14]"); the Lean names `Thm9Statement`/`Thm9StatementOdd` follow the [5]-restatement numbering, as documented in `docs/gt_dependencies.md`. No defect in the paper. The equality classification the paper mentions ("remains outside the formalisation") is the `(C_q × C_q) × C_k` clause — verbatim in the source. |
| [5], Theorem A parts (1) and (2) | verbatim above: part (1) q = 3: `≤ 85/301` with equality iff `n = 3·7·m₁`, `(m₁,42) = 1`, `G = (C₇ ⋊ C₃) × C_{m₁}` non-abelian semidirect; part (2) q > 3: `≤ f(p)` with equality iff `n = qp²m₁`, `G = C_q × C_p × C_p × C_{m₁}` | MATCH | The paper's intro gloss "ψ′(G) ≤ 85/301 when q = 3, with equality exactly for (C₇ ⋊ C₃) × C_{m₁}" matches part (1) exactly (the `n = 3·7·m₁` order-shape clause is implied by the displayed group structure). The paper's Section-6 gloss of the q > 3 equality classes as depending on further results is consistent with the source (the nilpotent `C_q × C_p × C_p` structure). |
| [5], Corollary B | verbatim: uniform `85/301` at q = 3 with the same equality condition; uniform `337/2101` at q > 3 with equality iff `q = 5`, `n = 5·7²·m₁`, `G = C₅ × C₇ × C₇ × C_{m₁}` | MATCH | The paper's Section-6 sentence "Corollary B's uniform numerals 85/301 at q = 3 and 337/2101 at q > 3" is exactly correct. |
| [5], Corollary C | verbatim: covers `n = mq^α` for every α in five cases (α = 1 at q = 3 / general q; α = 2; α = 3 with the metacyclic `M(q³)`; α ≥ 4), "these upper bounds are best possible" | MATCH | The paper's intro claim "Their Corollary C also covers n = mq^α for every α, but those bounds concern all non-cyclic groups and are attained by nilpotent ones" — verified: the α = 2 equality case is `C_q × C_q` (abelian, hence nilpotent). The paper's numeral "for q = 3 and α = 2 the bound is ψ′(C₃ × C₃) = 25/61" — verified by direct computation: `(3⁴+3³−3²+1)/(3⁵+1) = 100/244 = 25/61`, and `ψ(C₃×C₃) = 25`, `ψ(C₉) = 61` — exact. |
| [5], Propositions D and E | verbatim: Proposition D is the inequality half of Theorem A in both parts; Proposition E is the equality half; "Theorem A follows from Propositions D and E" | MATCH | The paper does not cite Propositions D/E by name; they are recorded here because the audit covers the source structure the paper's Section 6 alludes to ("the equality classifications at q > 3 … are not formalised" — Proposition E part (2) is precisely that unformalised content). |
| [2], the 7/11 theorem | **Theorem 1**: "If G is a non-cyclic finite group of order n, then ψ(G)/ψ(Cn) ≤ 7/11. This upper bound is best possible"; **Proposition 2**: "Let k be an odd integer and let n = 4k. Then ψ(Cn) = 11ψ(Ck), ψ(C2k × C2) = 7ψ(Ck)" | MATCH | The paper's attributions ("Theorem 1 of [2]", attainment by `C_{2k} × C₂` at odd k) are verbatim correct. The source's Proposition 2 parametrises by "k odd" directly; the Lean reparametrisation as `2k+1` is the gt-brief-07 deviation already recorded. |
| [2], the strict bound | **Theorem 3**: "Let G be a non-cyclic finite group of order n and let q be the smallest prime divisor of n. Then ψ(G)/ψ(Cn) < 1/(q−1)" — **with no odd-order restriction in the printed statement**; [2]'s own introductory sentence frames it as "improves Theorem 1 for groups of odd order" | MATCH | Exactly what the paper's Section 6 describes ("uniform in q … includes q = 2, where it reads ψ′(H) < 1"; "the strict bound from which [2] derives its odd-order corollary"). The absence of the oddness hypothesis in the source is what gt-brief-07 formalised — consistent everywhere. |
| [7], the 13/21 criterion | **Theorem 1.1** of arXiv:1903.09744: "If G is a finite group and ψ′(G) > 13/21, then G is nilpotent" (with an additional classification of the equality/boundary structure following in the source) | MATCH | The paper's intro attribution is verbatim correct. Note for the reader: in the arXiv version the criterion is numbered Theorem 1.1, not a lettered theorem; the paper cites no number, so no defect. |
| The opening sentence of the introduction ("Amiri, Jafarian Amiri and Isaacs [1] introduced ψ(G) = Σ o(x) and proved that ψ(G) ≤ ψ(Cn) for every group of order n, with equality only for the cyclic group") | [1] unopened | UNVERIFIED | Corroborated by [4]'s abstract ("In 2009, H. Amiri, S. M. Jafarian Amiri and I. M. Isaacs proved that if |G| = n and G is non-cyclic, then ψ(G) < ψ(Cn)") and [7]'s Theorem A. The strict form the paper quotes as (T3) is the non-cyclic strict reading of the same theorem. No correction warranted. |

### Citation-audit summary

- **No citation in the paper is wrong in any verifiable respect.** Every attribution checked against an opened source matched verbatim or with the noted harmless difference.
- **One MATCH-WITH-NOTE**: (T2) drops the source's `|F| > 1` hypothesis (a true strengthening, recorded).
- **Two UNVERIFIED**, both for want of access to [1], none contradicted: (T3)/[1] and the opening sentence (same source). After the gt-brief-11 correction note, (T4)/[3] is verified and matches; no change to the paper is warranted.
- **Numbering map recorded**: `f(q)` is Theorem 4 of [4], restated as Theorem 9 of [5]; the Lean `Thm9*` names follow the [5] numbering. The paper itself never misnumbers.
- **One provenance note**: (T1) is cited to [5, Lemma 2.3(4)], whose own source attribution is the proof of Lemma 2.9(2) of [2] — the citation as written is correct, and the deeper origin is recorded here for the specialist reader.

## H. The exact polynomial checks (WS3 verification record)

Per the brief spec, every polynomial positivity claim expanded in the paper was
computed — not by hand — with exact rational computer algebra (sympy `expand`/`cancel`
on integer polynomials; no floating point anywhere). The commands are the one-off
scripts of this brief (reproduced verbatim in `tmp/gt09/`); the outputs quoted below
are the exact objects now displayed in the paper.

**Theorem 5, Step-1 polynomial.** Input: `2q(q+2)·N₀ − (q+3)·U·D` with
`N₀ = 2q⁵+3q⁴−3q³+3q²+q+1`, `U = 4q²+2q+1`, `D = q⁴−q³+q²−q+1` (the cleared form of
`(q+3)/(q+2) < 2qB(q)` at the closed form of `B(q)`). Output:
`4q⁶ + 9q⁵ − 12q⁴ + 20q³ − 4q² − 3` — **matches the paper's displayed polynomial
exactly** (no stop-and-report). Substitution `q = t+3` output:
`4t⁶ + 81t⁵ + 663t⁴ + 2846t³ + 6818t² + 8697t + 4632`, all coefficients positive —
the positivity claim is true; the substituted polynomial is now displayed in the paper.

**Theorem 5, the `u(r,1) − f(r)` claim.** `cancel` output:
`(r³ − 3r² + 3r − 1)/(r⁶ − 2r⁵ + 3r⁴ − 3r³ + 3r² − 2r + 1)` with numerator factoring
as `(r − 1)³` and denominator `(r²−r+1)(r⁴−r³+r²−r+1)`. The paper's "numerator (r−1)³"
is exactly true **in lowest terms**; the paper now displays the cancelled fraction and
the `(r+1)²` cancellation that produces it. No discrepancy.

**Theorem 5, monotonicity displays.** `u(r,1) − u(r+1,1) = (r²+r−1)/(r⁴+r²+1)` and
`z₀ − 1/((q+2)²−(q+2)+1) = (3q³+q+2)/(q⁶+2q⁵+q⁴−q³+q²+3)` — both exact `cancel`
outputs, both displayed in the expanded proof.

**Theorem 9 (IC).** The difference `N_A·D_τ − N_τ·D_A` of the family-A value at
`p = 2kq+1` against `τ(q)` (both closed forms taken verbatim from the Lean
`qConfigValue_progression_closed_form` and `tau_eq_closed`) is degree 11 in `q,k` with
31 terms. After `k = t+1`, `q = 2k+2+s` it is a polynomial in `s,t` with **89 terms,
all coefficients positive** (minimum coefficient 4) — the paper's claim is true; the
display in the expanded proof gives the polynomial in nested form.

**Theorem 11(3).** Both endpoint numerators computed from the same closed forms:
sufficiency (`y = kq+2−2k²`, `q = 3k+s`, `k = t+2`) — 92 terms, all positive;
necessity (`y = kq+3−2k²`, `q = 4k³+s`, `k = t+2`) — 151 terms, all positive.
Cross-verified against the machine-checked certificates: the constant terms reproduce
`transitionSufficiencyNumerator_pos`'s `143151840` and
`transitionNecessityNumerator_pos`'s `14004359868856` **exactly** — the independent
sympy computation and the Lean Horner certificates are the same polynomials.

## WS3 expansion notes

### Theorem 5 (commit 4ed76d9)

Expanded to a full proof. The polynomial claim was verified exactly before
splicing (stop-and-report gate passed): the Step-1 difference after the
substitutions is the displayed polynomial in s and t, all coefficients
positive, matching the paper's text term-for-term, and the (r−1)³ divisibility
of the exceptional-case numerator holds after full cancellation.

### Lemma 6 (commit 9cf1f99)

Expanded to a full proof, following the machine-checked chain of
`General/NonNormalSylow.lean`. One precision change against the old sketch:
the centraliser-sum decomposition is an exact equality (unique coprime
decomposition in the normal Hall complement), not merely an inequality — the
expanded text states and justifies the equality, which is stronger than what
the Lean carrier `psi_le_nonnormal_sylow_terms` needs.

### Lemma 6′

**Statement corrected during expansion.** The published statement read "Under
the hypotheses of Lemma 6, but with n_r > 1 arbitrary", omitting the
cyclicity of P. The cyclicity is load-bearing: the low-order order-sum count
(elements of order at most r^{a−1} in one Sylow are exactly the unique
subgroup of that order, hence sum exactly ψ(r^{a−1})) is false in a
non-cyclic abelian r-group — e.g. in C_r × C_r every element has order ≤ r
and the order-sum is r³ − r + 1, far above ψ(r) = r² − r + 1 — and the
generator-splitting structure of the proof presupposes it. The Lean
formalisation carries the hypothesis explicitly as `hPcyclic : IsCyclic P` in
`psiRatio_le_of_nonnormal_cyclic_sylow` (the name itself records it), and the
application context (the modified Step 1) provides cyclicity in every use, so
no downstream consumption is affected. Corrected to "but with P cyclic and
n_r > 1 arbitrary" as a mechanical unambiguous fix in the expansion commit.

## F. WS3 status-claims verification (Section 5, "What is proved and what is open")

Row-by-row check of the closing status paragraph against the machine endpoints
and the audit table above. Every claim verified exact; no wording change was
needed.

| Claim | Verification |
|---|---|
| "The group theory is complete … follow from the single inequality c(q) > τ(q) (Theorem 8)" | `generalQ_sharp_of_tau` (`GeneralQ/FrontierV4.lean`) — exact content of Theorem 8. |
| "(IC) … the least prime p ≡ 1 (mod q) is at most (q − 1)²" | statement of Theorem 9's condition, definitionally exact. |
| "heuristically … about q log² q" | heuristic, hedged as such. |
| "(NT) for all q would imply infinitely many Sophie Germain primes … q ≡ 1 (mod 15) … 3 divides 2q + 1 and q + 2, and 5 divides 4q + 1" | arithmetic verified: q = 15m + 1 gives 2q+1 = 3(10m+1), q+2 = 3(5m+1), 4q+1 = 5(12m+1), each composite for q ≥ 31; the three non-Sophie (NT) alternatives are all eliminated, leaving the Sophie-Germain-in-(q, 2q) alternative. Exact. |
| "every odd prime q ≤ 10⁴ (checked entirely in Lean)" | `generalQ_sharp_of_le_10000` (`GeneralQ/UnconditionalV4.lean:27`): primes 5 ≤ q ≤ 10000, kernel-checked certificates, no computer-check dependency; q = 3 is Theorem 1 itself. Exact. |
| "every q ≤ 10⁸ (with a computer check of (IC))" | scan row in §E: deterministic Miller-Rabin valid below 3.3·10¹⁴, range 5 ≤ q ≤ 10⁸; q = 3 by Theorem 1. Exact. |
| "every Sophie Germain prime … by direct arguments" | `sophieGermain_sharp` (`Parametric/SophieGermain.lean:1260`): q prime, 2q+1 prime. Exact. |
| "q = 7, 13, 17 by direct arguments" | `q7_sharp`, `q13_sharp`, `q17_sharp` — fingerprinted since briefs 24/25, axiom-audited. Exact. |
| "… beyond the computed ranges, observations" | correctly hedged: the winner/tie structure is proved only under the number-theoretic hypotheses (Theorem 11's `SGConditionStrict`) or in the computed ranges. Exact. |
