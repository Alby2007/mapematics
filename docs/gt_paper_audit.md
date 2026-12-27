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
| [3] | HLM, *Sums of element orders in groups of order 2m with m odd*, Comm. Algebra 47 (2019) | **UNVERIFIED** — confirmed absent from arXiv (the Herzog arXiv listing in this area is exactly [2]/[4]/[5]); no copy opened |
| [4] | HLM, *The second maximal groups …*, arXiv:1901.09662v1 | opened (`tmp/hlm-second-maximal-1901.09662.pdf`, text `tmp/hlm-second-maximal.txt`) |
| [5] | HLM, *Sums of element orders in groups of odd order*, arXiv:1905.12291v1 | opened (`tmp/hlm-odd-order-1905.12291.pdf`, text `tmp/hlm-odd-order.txt`) |
| [6] | Marques, MSc dissertation, Brasília 2020 | **UNVERIFIED** — the UnB repository item could not be located; no copy opened |
| [7] | Tărnăuceanu, *A criterion for nilpotency …*, arXiv:1903.09744 | opened (`tmp/tarnauceanu-1903.09744.pdf`, text `tmp/tarnauceanu.txt`) |

**Match classes** (per the brief spec): `exact` — the Lean statement is the
paper claim; `reformulated` — same mathematics, different packaging (say how);
`weaker in Lean` / `stronger in Lean` — precisely; `not formalised` — whether
it is a computer check, a cited input, or an expository remark; `unverified`.

## A. Sections 1–2: the statements and the tools

| Paper claim (section) | Lean declaration(s), file | Match | Notes |
|---|---|---|---|
| Theorem 1 — odd order, minFac 3, `9 ∣ n`, non-nilpotent ⟹ `ψ′ ≤ 679/2623`; attained by `C₇ ⋊ C₉` (§1) | `main : ResidualQ2Statement G` in `Q3/Main.lean`; the attainment by the explicit group is part of `main_sharp`'s `↔` in `Q3/Equality.lean` | exact (inequality); attainment packaged with Theorem 3 | `ResidualQ2Statement` (`General/Statements.lean:190`) is verbatim the paper's hypothesis set; `psiRatio` is `ψ′`. The paper displays attainment inside Theorem 1's statement; in Lean attainment is the `←` direction of the equality `↔` in `main_sharp` — same mathematics, displayed differently. |
| Corollary 2 — nilpotence criterion + equality classification at `85/301` (§1) | `hlmCorollary2Statement_proved : HlmCorollary2Statement` in `General/HLMCorollary2.lean` | exact | The statement is the corollary verbatim: odd order, `ψ′ > 85/301` ⟹ nilpotent; non-nilpotent with `ψ′ = 85/301` ⟹ `(C₇ ⋊ C₃) × Cₘ`, `(m,42)=1`. |
| Theorem 3 — equality iff `(C₇ ⋊ C₉) × Cₘ`, `(m,63)=1` (§4) | `main_sharp` in `Q3/Equality.lean`; the underlying equivalence `equality_iff` same file; `IsExtremal63` encodes the family | exact | `main_sharp` bundles `≤` with the `↔`; the equality half is exactly Theorem 3. |
| (T1) — [5, Lemma 2.3(4)]: `ψ(Cₙ) ≥ qn²/(p+1)` (§2) | `psiC_lower` in `General/CyclicArithmetic.lean:392`: `(n.minFac) · n² / (n.maxPrimeFac + 1) ≤ psiC n` | exact | Same statement with `q = minFac`, `p = maxPrimeFac`. |
| (T2) — [5, Lemma 2.3(6)]: `ψ(G) = ψ(P)ψ(Z) + |P|·ψ(F∖Z)` (§2) | `psi_eq_of_prime_power_complement` in `General/CoprimeActions.lean:680` | reformulated | Lean has `∑ f with f ∉ Z, orderOf f` for `ψ(F∖Z)` — the literal sum rather than a named `ψ` on the complement of `Z` — and hypotheses `P` prime-power cyclic normal, coprime complement. Same mathematics. See the citation audit for the dropped `|F| > 1` hypothesis. |
| (T3) — [1]: `ψ(H) ≤ ψ(|H|)`, equality only if cyclic (§2) | `aai_strict` in `General/CyclicMaximality.lean:703`; packaged as `aaiStatement_proved : AAIStatement` | stronger in Lean | The paper quotes the nonstrict form with equality condition; the Lean development proves the strict form `ψ(H) < ψ(C_|H|)` for non-cyclic `H` directly, which is the equality-condition content. The paper's Section 6 says the strict form is formalised "following the reproduction of the proof in [6]" — consistent. |
| (T4) — [3, Theorem 3.1]: the prime-index structure trichotomy (§2) | `PrimeIndex.lean` development; the case distinction consumed as `primeIndexCase3` machinery in `General/PrimeIndexCase3.lean` and `Q3/Assembly.lean` (`not_isCyclic_of_primeIndexCase3`, `false_of_primeIndexCase3`) | reformulated | The paper quotes the structure theorem as a citation; Section 6 says it is formalised "in full, including K ≤ X … proved directly, not taken from a reference". The Lean development re-proves the content rather than citing it. Detailed row in the citation audit (source UNVERIFIED). |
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
| Theorem 11(1) — `c(q)` the larger of two explicit candidates | `configMax_eq_two_candidates` (`GeneralQ/JOne.lean:387`) | exact | The `max` form in Lean subsumes the "second counting only if `2ℓ₁+1 < 2kq+1`" clause; `SGConditionStrict` encodes the hypothesis disjunction of Theorem 11's opening. The polynomial inequality of the proof sketch is inside `JOne` — WS3 display target. |
| Theorem 11(2) — exactly one group attains `c(q)`; for `q ≥ 11` a single explicit family | `unique_maximiser_of_sgConditionStrict` (`GeneralQ/TiesComplete.lean:783`); the mod-3 valuation input `familyA_ne_sg_pair` (`:397`); packaged `generalQ_sharp_explicit`, `generalQ_sharp_explicit_of_le_1000` (`GeneralQ/Explicit.lean`) | exact | The "ℓ ≡ 2 mod 3" argument and the divisibility-by-exactly-9 valuation are the `padicValRat` machinery in `TiesComplete`. |
| Theorem 11(3) — the `ℓ₁ ≤ kq − 2(k²−1)` criterion at `k ≥ 2`, `q ≥ 4k³`; one direction at `q ≥ 3k` | `familyB_wins_iff_all_index` (`GeneralQ/TransitionAllK.lean:400`); directions `sg_pair_gt_familyA_of_le` (`:324`, at `3k ≤ q`) and `sg_pair_lt_familyA_of_ge` (`:342`, at `4k³ ≤ q`) | exact | The substitution polynomials ("after substituting k = t+2 and q = 3k+s …") are inside the TransitionAllK certificates — WS3 display target. |
| The second valuation argument — `P ≡ 2 mod 3` dividing `q⁴−q³+q²−q+1` separating families | `familyA_ne_familyB_of_phi10_prime` (`GeneralQ/TiesComplete.lean:656`) | exact | `phi10Nat q` is the cyclotomic factor. |
| "about 91% of primes q < 10⁶" | computer check — §E provenance | not formalised (computer check) | |
| The two further tie facts (`q ≡ p ≡ 2 mod 3` impossibility; `j ≥ q³` forcing) and the exact search over ~a million configurations | the tie facts are in `TiesComplete`; the search is a computer check — §E | mixed | Tie facts exact; the search not formalised. |
| The winner computation for every prime `5 ≤ q ≤ 10⁷` (first family wins exactly at SG primes and `q ∈ {7,13}`; ℓ₁ the maximiser; no ties) | computer check — §E provenance | not formalised (computer check) | |
| The NT ⟹ infinitely-many-Sophie-Germain implication (§5, what-is-proved) | `infinite_sophieGermain_of_forall_NT` (`GeneralQ/Frontier.lean:728`) | exact | Uses Dirichlet (`Nat.forall_exists_prime_gt_and_modEq`) as the paper says. |
| "What is proved and what is open" status claims (§5 end) | the unconditional endpoints: `generalQ_sharp_of_le_10000` (`q ≤ 10⁴`), the SG-prime/`q = 7,13,17` direct results; the rest observations | exact | Verified row by row in the WS3 status-pass. |
