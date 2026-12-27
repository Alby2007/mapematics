# Statement-fidelity audit (Brief 91)

This audit compares three things for every numbered item of the paper
*Sophie Germain primes and the arithmetic input* (v47; verdicts brought to v48,
and the endpoint's source added, in Brief 92): the paper's statement,
the Lean statement that backs it, and, where the paper calls a result known,
classical, printed or attributed, the published statement it points to. It is
an accuracy check. It changes no theorem, adds no claim, and calls nothing new.

The Lean statements quoted here are machine-generated in
[`FIDELITY_STATEMENTS.md`](FIDELITY_STATEMENTS.md) from the map
[`fidelity_map.tsv`](fidelity_map.tsv) by `tools/gen_fidelity.py`. `check.sh`
re-runs Lean and fails if that file is stale or if the map or paper §10 names a
declaration that does not exist.

**Verdicts, Lean against paper.** *exact*: the Lean statement says what the paper
says, up to the conventions listed in §2. *Lean stronger*: Lean proves more
(weaker hypotheses or a stronger conclusion). *Lean weaker*: Lean proves less
than the paper states. *different*: neither implies the other. *unmapped*: no
Lean statement backs the item.

**Relations, paper against source.** *paper = source*; *source implies paper*
(with a one-line argument); *paper implies source*; *related only*; *source not
found*. "—" means the paper does not attribute the item to a published source.

## 1. Summary

| Item | Lean vs paper | Paper vs source | Open issues |
|---|---|---|---|
| Theorem 1 | exact | — | |
| Theorem 2 | exact | — | (D) satisfiability open (§5) |
| Proposition 3 | exact (v48; Lean weaker as mapped at v47) | — | counts and convergence lemmas now in §10 (F2) |
| Proposition 4 | exact | — | |
| Lemma 5 | exact | — | |
| Theorem 6 | exact | — | |
| Proposition 7 | exact | — | |
| Theorem 8 | exact | — | |
| Theorem 9 | exact | — | |
| Corollary 10 | exact | — | |
| Theorem 11 | exact | — | |
| Corollary 12 | exact | — | |
| Theorem 13 | exact | — | |
| Lemma 14 | exact | — | |
| Theorem 15 | exact (v48; Lean weaker at v47) | — | v48 drops "explicit" (F3) |
| Corollary 16 | exact | — | |
| Theorem 17 | exact | related only | literature form not opened for [5, 11] |
| Theorem 18 | exact (v48; Lean weaker at v47) | — | v48 states the z-roughness condition (F4) |
| Theorem 19 | exact (v48; Lean weaker as mapped at v47) | — | exact lemmas now in §10; the trivially satisfiable Prop is listed as a weaker form (F1) |
| Theorem 20 | exact | paper = source | |
| Theorem 21 | exact | related only | |
| Theorem 22 | exact (v48; Lean weaker at v47) | — | v48 moves the sharper form out of the statement and says it is not formalised separately (F5) |
| Lemma 23 | exact | — | y = 1 value in an unlisted lemma |
| Theorem 24 | exact | paper implies source | source bracket per S2 |
| Lemma 25 | exact | paper implies source | |
| Theorem 26 | exact | paper implies source | |
| Theorem 27 | exact | paper implies source | Λ≤U clause in an unlisted lemma |
| Hypothesis (S) | exact | source implies paper | |
| Theorem 28 | exact | source implies paper | |
| Hypothesis (M) | exact | source implies paper | |
| Theorem 29 | exact | — | |
| Hypothesis (SW) | exact | source implies paper | |
| Hypothesis (T) | exact | source implies paper | |
| Theorem 30 | exact | — | |
| Theorem 31 | exact | paper implies source | |
| Theorem 32 | exact | — | |
| Theorem 33 | exact | paper implies source | (Hypothesis 6.3(1) of [12]) |
| Theorem 34 | Lean stronger | related only | size bound on 𝒟 is `Dset_log_le`, in §10 since v48 |
| Theorem 35 | exact | related only | unconditional form not a separate declaration |
| Theorem 36 | exact | — | |
| Hypothesis (LS) | exact | source implies paper | KT reductions on paper only (as the paper says) |
| Theorem 37 | exact | — | |
| Hypothesis (SD) | exact | — | |
| Theorem 38 | exact | source implies paper (P₂ proviso) | [3, Thm 25.11] as reproduced by GLSU 2020, Thm 6; was related only until Brief 92 (§3.1.1) |
| Theorem 39 | exact | — | |
| Theorem 40 | exact | — | |
| Theorem 41 | exact | source implies paper (SW); source implies paper, P₂ proviso (endpoint) | endpoint half as Theorem 38 (§3.1.1); the count `chenCount_lower` stated in v50 and mapped as a statement since Brief 94; from v54 the X^{1/8} count `chenCount8_lower`, mapped as a statement since Brief 101; from v56 the X^{13/96} count `chenCount1396_lower`, mapped as a statement since Brief 103 (exact, §3.1.1) |

**Counts, Lean against paper (47 items).** exact 46; Lean stronger 1; Lean
weaker 0; different 0; unmapped 0.

*Amended 2026-12-24, Brief 92, against paper v48.* The Brief 91 counts, against
v47, were exact 41, Lean stronger 1, Lean weaker 5. Paper v48 rewords Theorems
15, 18 and 22 and adds the missing declarations to §10 for Proposition 3,
Theorem 19 and Theorem 34. With `docs/FIDELITY_STATEMENTS.md` regenerated
against v48, F1–F5 are exact (§4.1). No Lean statement changed.

**Counts, paper against source (19 attributed items).** paper = source 1; source
implies paper 8; paper implies source 6; related only 4; source not found 0.
Theorem 41 is counted once, under source implies paper, for its (SW) half; its
endpoint half has the status of Theorem 38.

*Amended 2026-12-24, Brief 92.* The Brief 91 counts were source implies paper 7
and related only 5. Theorem 38 moved from related only to source implies paper:
Friedlander–Iwaniec, *Opera de Cribro* Theorem 25.11, as reproduced by
Garcia–Luca–Shi–Udell (2020), Theorem 6, specialises at (a, b, c) = (2, 1, 1) to
the endpoint, provided "at most two prime factors" counts with multiplicity
(§3.1.1). The primary source was not opened.

**Junk values and vacuity.** No headline relies on a junk value. No headline is
vacuous. One registered item, `chen_exception_dominance_open_item` (Theorem 19),
is trivially satisfiable as stated (F1). It is not an input to any endpoint, so
the stop rule does not apply. §5 has the details.

## 2. Conventions accepted as exact

These differences between Lean and the paper are not counted as discrepancies.

- **Natural x.** "For all large x" and "x ≥ x₀" are stated for natural x.
  Every count here is a step function, so the natural and real forms are
  equivalent, up to a change of x₀ where a log factor appears.
- **Eventually.** "There is x₀" and "for all large x" are `∃ x₀, ∀ x ≥ x₀` or
  `∀ᶠ x in atTop`, which are equivalent.
- **Residues.** A residue class a ∈ ℤ is a natural a. Every class mod q has a
  natural representative.
- **Counting with multiplicity.** "Ω(m) ≤ k" is `IsAlmostPrime k m` or
  `primeFactorsList.length ≤ k` (Ω, with multiplicity). `IsAlmostPrime k 0` is
  false and `IsAlmostPrime k 1` is true. `Sanity.lean` pins all of these (§4.2).
- **Floors.** Floors of real levels, such as ⌊x^{1/10}⌋ and ⌊2x^{1/2−ε}⌋, are
  floors in the paper too, or define the same set of integers.

## 3. Paper against source (WS3)

All GSM 203 citations are to the author's preliminary version of Koukoulopoulos,
*The distribution of prime numbers*, opened locally at the page. Book page =
zero-based PDF index − 10, the convention of `docs/corrections.md` (Brief 68).

### 3.1 The endpoint: Ω(2p + 1) ≤ 2 infinitely often (mandatory item 1)

- **[9] GGPY**, arXiv:0803.2636v1, p. 2, opened. The introduction says that
  Chen's method, citing chapter 11 of Halberstam–Richert, proves there are
  infinitely many primes p with 2p + 1 prime or 2p + 1 = p₁p₂ with p₁ ≠ p₂. It
  repeats this in the parity-problem paragraph ("Chen's method yields that
  p + 2 (or 2p + 1)…"). This attributes the result to the method. GGPY does not
  state or prove it as a theorem of its own. Their form (squarefree P₂) implies
  the project's Ω(2p + 1) ≤ 2. The IMRN version and Halberstam–Richert ch. 11
  were not opened.
- **[1] Chen 1973** was not opened. The brief records that it states the
  Goldbach and p + 2 forms. Nothing here confirms or denies a 2p + 1 statement
  in [1].
- **[12] Matomäki–Shao**, arXiv:1512.03213v2, opened. Their Theorem 6.4 (p. 16)
  is a published general Chen theorem for an admissible pair of linear forms
  L₁(n) = u₁n + v₁ and L₂(n) = u₂n + v₂, with weights ωₙ. It holds under their
  Hypothesis 6.3 (p. 15), and its conclusion counts n with L₁(n) prime and
  L₂(n) = P₂ with all prime factors ≥ x^{1/10}. With ωₙ = 1 and
  L = (n, 2n + 1) it gives the endpoint, provided Hypothesis 6.3 holds for that
  pair. The source does not verify that; it verifies it only for its own
  weights. The project proves the parts of Hypothesis 6.3 its route uses
  (Theorems 33 and 39, with S6), but that is the project's proof, not the
  source's.
- **Plain statement (Brief 91; superseded by Brief 92, §3.1.1).** No opened published source states "infinitely many
  primes p with Ω(2p + 1) ≤ 2" as a proved theorem. GGPY attributes it to
  Chen's method. Matomäki–Shao prove a general form conditional on a
  distribution hypothesis that they do not verify for (n, 2n + 1). "The result
  is known" therefore rests on the method. The paper's §4 says exactly this
  ("stated in the literature as a consequence of the method rather than as a
  separate theorem; see [9]"). The remarks after Theorems 38 and 41 are shorter
  and are listed as unclear in §6.

#### 3.1.1 Brief 92: the 2020 reproduction of Friedlander–Iwaniec, Theorem 25.11

Source opened: S. R. Garcia, F. Luca, K. Shi and G. Udell, *Primitive root bias
for twin primes II: Schinzel-type theorems for totient quotients and the
sum-of-divisors function*, J. Number Theory 208 (2020), 400–417 (the journal
typesetting, doi 10.1016/j.jnt.2019.08.003, from the first author's site,
`PAPERS/PRBTP2.pdf`). Theorem 6 was read from page images of pp. 408–409
rendered at 150 dpi, not only from the text extraction. Below, "GLSU" is this
paper.

- **Attribution (p. 408).** §3 says Theorem 6 is a generalisation of Chen's
  theorem to linear forms, due to Friedlander and Iwaniec, citing
  "[9, Thm. 25.11]". GLSU's [9] is *Opera de Cribro* (AMS Colloq. Publ. 57,
  2010), which is [3] in the project's paper. The theorem is headed "Chen,
  Friedlander–Iwaniec".
- **Hypotheses (p. 408), as printed.**
  - a, c ≥ 1 (the page image shows "≥", for both a and c);
  - b ≠ 0;
  - a, b, c pairwise coprime integers;
  - 2 ∣ abc;
  - t sufficiently large, in terms of abc.
- **Conclusion (pp. 408–409).**
  - The counted set is {p ≤ t : ap + b = cs}; p denotes a prime, as in GLSU's
    use of the theorem in §3, where the p obtained is a prime.
  - Its size is at least W(abc)/(31c) · Bt/(log t)².
  - The condition on s is "at most two prime factors, each one larger than
    t^{3/11}" (p. 409).
  - W(d) is the product over odd primes p ∣ d of (1 − 1/(p − 1))^{−1}, and
    B = 2 ∏_{p≥3} (1 − 1/(p − 1)²).
- **How GLSU apply it (§3, p. 409).** With a = b = 1 and c = Q, where Q is even
  and Q > 1, giving p + 1 = QS with S having at most two prime factors, both
  greater than max{Q, x}. So a = 1 is used, and c > 1 there. §5 makes the same
  kind of application for σ. Neither use needs S squarefree: §3 uses only
  φ(S)/S → 1.
- **Multiplicity.** GLSU do not say whether "at most two prime factors" counts
  with multiplicity. The only nearby gloss is the parenthetical
  "semiprime (a number with precisely two prime factors)" in Chen's theorem, on
  p. 408, which is also silent on multiplicity. No notation section defines it.
  So the paper does not settle the point.
- **The specialisation (a, b, c) = (2, 1, 1).** Every hypothesis holds: a = 2
  ≥ 1, c = 1 ≥ 1 (this needs the printed "≥ 1", not "> 1"), b = 1 ≠ 0, the
  three are pairwise coprime, and 2 ∣ abc = 2. W(2) = 1 (no odd prime divides
  2), and B > 0: each factor lies in (0, 1) and the product converges, since
  Σ 1/(p − 1)² < ∞ (B is twice the twin-prime constant). The conclusion: for all
  t ≥ t₀, at least (B/31) · t/(log t)² primes p ≤ t have 2p + 1 = s with s
  having at most two prime factors, each larger than t^{3/11}.
- **The Lean endpoint against that conclusion.** `exists_prime_almostPrime_two_mul_add_one`
  is ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2p + 1), where
  `IsAlmostPrime 2 n` is n ≠ 0 ∧ Ω(n) ≤ 2. Given P₀, t/(log t)² → ∞ gives a
  t ≥ t₀ with (B/31) t/(log t)² > P₀. The counted set then has more than P₀
  members, which are positive integers, so one of them, p, exceeds P₀. That p is
  prime, and s = 2p + 1 ≥ 5, so s ≠ 0. If "at most two prime factors" counts
  with multiplicity (s is a P₂), then Ω(s) ≤ 2, which is `IsAlmostPrime 2 s`.
  So the source implies the Lean endpoint, under that reading.
- **The reading matters.** If it counts distinct primes, s = p₁²p₂ is allowed:
  each factor exceeds t^{3/11}, and 3 · 3/11 < 1, so the size condition does not
  exclude it. Then Ω(s) = 3 and the implication fails. The size condition does
  give Ω(s) ≤ 3 under either reading: s ≤ 2t + 1 and s > t^{3Ω(s)/11}, so
  Ω(s) ≤ 3 for large t. That is weaker than the endpoint.
- **Recorded relation.** Source implies paper (and the Lean endpoint),
  provided "at most two prime factors" means P₂, counted with multiplicity, the
  standard sense for Chen-type theorems. This is to be confirmed in the primary
  source, [3] *Opera de Cribro*, Theorem 25.11.
- **The converse fails (Brief 92; superseded in part by Brief 93, below).** The Lean endpoint proves infinitude only. It does
  not prove the count (B/31) t/(log t)², and it does not prove that the prime
  factors of 2p + 1 exceed t^{3/11}.
- **Primary source.** *Opera de Cribro* was not available to the builder and
  was not opened. Theorem 25.11 is known here only as GLSU reproduce it.
- **Brief 93: the count is formalised.** `PsiQ2.ChenCount.chenCount_lower`
  (no premises) proves, for all large X, that at least
  K·X/(log X)² primes p ∈ (X, 2X] have Ω(2p + 1) ≤ 2, with every prime factor of
  2p + 1 at least X^{1/10}. The constant K = vConst·2e^γ/1600 is an explicit closed
  form (about 3.6 × 10⁻⁸, tiny). The threshold X₀ is ineffective (Siegel–Walfisz).
  `chenCount_lower_plain` drops the size condition, and `chenCountUpTo_lower`
  gives the cumulative form, vConst·2e^γ/6400 · X/(log X)² primes p ≤ X. So the
  Lean statement now matches the source's conclusion in kind: a lower bound of
  order t/(log t)² for the count. It differs in three ways:
  - the window is dyadic, (X, 2X], not p ≤ t (the cumulative corollary covers
    p ≤ X);
  - the constant is smaller than (B/31)·W(2), and no attempt is made to match it;
  - the size condition is X^{1/10}, weaker than the source's t^{3/11}, which is
    not formalised.

  The relation (source implies the Lean statements, with the multiplicity
  proviso) is unchanged. The "infinitude only" statements above, and in
  `docs/corrections.md` (Brief 92), are superseded by Brief 93 to this extent.
- **Brief 94: Theorem 41 against paper v50.** v50's Theorem 41 states the count.
  Re-checked clause by clause against `chenCount_lower` and `siegelWalfisz_proved`:
  - "Hypothesis (SW) holds" is `siegelWalfisz_proved`.
  - "there is X₀ such that for every integer X ≥ X₀" is `∃ X₀ : ℕ, ∀ X ≥ X₀`.
  - "at least K X/(log X)² primes p ∈ (X, 2X]" is the lower bound on
    `chenCountRough X`, a filter of `Finset.Ioc X (2X)` by `p.Prime`.
  - "2p + 1 with at most two prime factors, counted with multiplicity" is
    `IsAlmostPrime 2 (2p + 1)`, i.e. Ω ≤ 2.
  - "each at least X^{1/10}" is `∀ r, r.Prime → r ∣ 2p + 1 → X^{1/10} ≤ r`.
  - "K = 2e^γc₀/1600 with c₀ = exp(−(6/log 2 + 2 − log log 2))" is
    `vConst * (2 * exp γ) / 1600`, with `vConst` defined
    (`MertensTwoSided.vConst`) as exactly that exponential.
  - "X₀ is not effective" is a remark, true of the proof (Siegel–Walfisz).
  - "In particular … infinitely many" is
    `exists_prime_almostPrime_two_mul_add_one(_of_chenCount)`.

  **Verdict: exact.** In `fidelity_map.tsv`, `chenCount_lower`,
  `chenCount_lower_plain` and `chenCountUpTo_lower` now have the role
  *statement*. `FIDELITY_STATEMENTS.md` is regenerated against v50.

  Brief 94 also proves `ChenCountExponent.chenCountExp_lower` (no premises): the
  same count with size condition X^{51/500} and the smaller explicit constant
  vConst·2e^γ/3200. It is a further consequence, not part of v50's statement.
  It is still far from the source's t^{3/11}; see notes §49.
- **Brief 101: Theorem 41 against paper v54.** v54 changes the size condition of
  Theorem 41 to X^{1/8}; the rest of the statement is unchanged. Re-checked clause
  by clause against `ChenCount8.chenCount8_lower`:
  - "there is X₀ such that for every integer X ≥ X₀" is `∃ X₀ : ℕ, ∀ X ≥ X₀`.
  - "at least K X/(log X)² primes p ∈ (X, 2X]" is the lower bound on the card of
    a filter of `Finset.Ioc X (2 * X)` by `p.Prime`.
  - "2p + 1 with at most two prime factors, counted with multiplicity" is
    `IsAlmostPrime 2 (2 * p + 1)` (Ω ≤ 2); `chenCount8_lower_omega` writes it out
    as `(2 * p + 1).primeFactorsList.length ≤ 2`.
  - "each at least X^{1/8}" is `∀ r, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r`,
    with the real exponent written in the statement.
  - "K = 2e^γc₀/1600" is `vConst * (2 * exp γ) / 1600`, the same constant as before.
  - "X₀ is not effective" is a remark, true of the proof (Siegel–Walfisz).

  **Verdict: exact.** In `fidelity_map.tsv`, `chenCount8_lower` and
  `chenCount8_lower_omega` now have the role *statement*; `chenCount_lower`,
  `chenCount_lower_plain` and `chenCountUpTo_lower`, the X^{1/10} count that v54's
  proof sketch and remark name as implied, have the role *consequence*
  (`ChenCount8.chenCount_lower_of_8` derives the first from the X^{1/8} count with
  the same K); `chenCount8_chain` stays *supporting*. `FIDELITY_STATEMENTS.md` is
  regenerated against v54.

  v54's proof sketch and remark were read against the Lean. Each claim holds:
  the sieve and switched estimates exist for general exponents (`ChenSmallTermGen`,
  `SwitchedBVGen`, `SwitchedSieveGen`); the constant comparison is re-proved at
  (1/8, 3/10) (`chenMargin8_ge`, `chenMarginD8_ge`); the switched densities are
  bounded on a 1/400 grid (`SwitchedGrid8`), finer than the frozen 1/200; the
  margin budget is the same 1/100 in doubled units; and the X^{1/8} count implies
  the X^{1/10} one with the same K. Two phrases are slightly broader than the Lean,
  for the reviewer: "for general exponents" (the general theorems carry side
  conditions, among them θ ≤ 6α, α + 3β ≥ 201/200 and a + b ≤ 7/10 on every grid
  box), and "so K is the same" (K also needs the lower bound on V₁, which
  `V1_zChenGen_ge` proves for every α ∈ (0, 1]). Neither changes what is proved.
- **Brief 103: Theorem 41 against paper v56.** v56 changes the size condition of
  Theorem 41 to X^{13/96}; the rest of the statement is unchanged. Re-checked clause
  by clause against `ChenCount1396.chenCount1396_lower`:
  - "Hypothesis (SW) holds" is `siegelWalfisz_proved`.
  - "there is X₀ such that for every integer X ≥ X₀" is `∃ X₀ : ℕ, ∀ X ≥ X₀`.
  - "at least K X/(log X)² primes p ∈ (X, 2X]" is the lower bound on the card of
    a filter of `Finset.Ioc X (2 * X)` by `p.Prime`.
  - "2p + 1 with at most two prime factors, counted with multiplicity" is
    `IsAlmostPrime 2 (2 * p + 1)` (Ω ≤ 2); `chenCount1396_lower_omega` writes it out
    as `(2 * p + 1).primeFactorsList.length ≤ 2`.
  - "each at least X^{13/96}" is
    `∀ r, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((13 : ℝ) / 96) ≤ r`.
  - "K = 2e^γc₀/1600" is `vConst * (2 * exp γ) / 1600`, the same constant as before.
  - "X₀ is not effective" is a remark, true of the proof (Siegel–Walfisz).
  - "In particular … infinitely many" is
    `exists_prime_almostPrime_two_mul_add_one`, re-derived from the count by
    `exists_prime_almostPrime_two_mul_add_one_of_chenCount1396`.

  **Verdict: exact.** In `fidelity_map.tsv`, `chenCount1396_lower` and
  `chenCount1396_lower_omega` now have the role *statement*; `chenCount8_lower`,
  `chenCount8_lower_omega` and `chenCount8b_lower`, which v56's remark names, have
  the role *consequence*; the chains stay *supporting*. `FIDELITY_STATEMENTS.md` is
  regenerated against v56.

  v56's proof sketch and remark were read against the Lean. The claims hold: the
  assembly with the margin budget as a parameter (`chenCountGen_lower_of`), the
  margins re-proved at (13/96, 29/100) (`chenMargin1396_ge`, `chenMarginD1396_ge`),
  the 1/400 grids (`SwitchedGrid1396`), the same budget and so the same K, the
  implication of the X^{1/8} and X^{1/10} counts with the same K
  (`chenCount8_lower_of_1396`, `chenCount1396_chain`), and the constant 3K/2 at
  X^{1/8} with y = x^{147/500} (`chenCount8b_lower`). Two phrases, for the reviewer:
  - "x<sup>13/96</sup> is the largest exponent with the full budget at the grid
    resolution of the formal proof" stands after the parenthesis "(all by interval
    computation, not in Lean)", so it reads as outside that label. It is Brief 101's
    interval computation (notes §56.1), over the rational exponents searched with the
    cover threshold 2001/2000; it is not proved in Lean. It would be exact inside
    the parenthesis, or with "by the same computation".
  - "for general exponents" carries side conditions, as recorded for v54 above.
  Neither changes what is proved.

### 3.2 (SW) against GSM 203 Theorem 12.1, p. 118 (mandatory item 2)

- **Printed.** For A > 0 there is an absolute constant c > 0 such that, for
  1 ≤ q ≤ (log x)^A and a ∈ (ℤ/qℤ)*, π(x; q, a) = li(x)/φ(q) + O_A(x e^{−c√log x}).
  li(x) = ∫₂ˣ dt/log t (book p. 1).
- **Relation: source implies paper.** The registered form takes, for each A,
  some C, c > 0 and x₀, and natural x ≥ x₀. The printed c is absolute, so it
  serves for every A, and the O_A constant is the registered C. So the printed
  statement implies the registered one. The converse fails only in that the
  registered c may depend on A. "A form his printed statement implies" (paper
  and docstring) states the direction correctly.
- **The reviewer's audit.** It is at
  `review/independent_scoring/hypothesis-fidelity-audit.md` (the brief's path omits the
  `independent_scoring/` folder). It judged the same direction from
  secondary sources, and this check at the page agrees. That file is not edited.

### 3.3 (LS) against GSM 203 p. 202 and Kumchev–Tolev §4.2 (mandatory item 3)

- **GSM p. 202.** Iwaniec's choice of the sets Πⱼ gives
  f(u) + o(1) ≤ S(𝒜, 𝒫)/∏(1 − ν(p)/p) ≤ F(u) + o(1) as D, X → ∞, under Axioms
  1–3 (pp. 185–188), with 𝒫 ⊆ [1, y] and u = log D/log y. For κ = 1:
  uF(u) = A = 2e^γ for u ≤ β + 1 = 3, uf(u) = B = 0 for u ≤ β = 2,
  (uF(u))′ = f(u − 1) for u > 3, and (uf(u))′ = F(u − 1) for u > 2. No range
  of u is printed. Axiom 2 (p. 187) is the paper's density condition, uniformly
  for 3/2 ≤ y₁ ≤ y₂ ≤ max 𝒫. Axiom 3 (p. 188) bounds Σ_{d≤D, d|𝒫} τ_m(d)|r_d|
  by X/(log X)^A for one A. S1 records that the printed display omits the
  factor X.
- **Paper's F and f.** F = 2e^γF₀ with F₀(s) = (1 + I(max(s, 3)))/s, and
  f = 2e^γf₀. These match this system: sF(s) = 2e^γ for s ≤ 3, and on
  [2, 4], sf(s) = 2e^γ log(s − 1), as `sieveSmallF0` shows.
- **Relation: source implies paper.** (LS) asks for the remainder bound for
  every A along one family, fixes u, and bounds u to [2, 6] below and [1, 5]
  above. Each of these strengthens the hypotheses or weakens the conclusion of
  the printed statement (S1 caveats apart).
- **Kumchev–Tolev**, arXiv math/0412220v1, §4.2, pp. 31–33, opened. The
  density condition (4.15) holds for 2 ≤ w₁ < w₂ with κ = 1 and K independent
  of w₁, w₂. With s = log y/log z, (4.23) gives
  S ≤ XV(z)(F(s) + O((log y)^{−1/3})) + R for s ≥ 1, and (4.24) gives the lower
  bound with f(s) for s ≥ 2. R is Σ|r(X, d)| over d | P(z), d < y. F and f are
  the continuous solutions of a delay-differential system, cited to Greaves and
  Iwaniec, with no closed forms. The weights λ± are (4.17)–(4.18).
- **u ranges.** F for s ≥ 1 and f for s ≥ 2. The paper's ranges lie inside.
- **Relation: source implies paper**, after the reductions the paper names
  (dropping density-zero primes, placing z just above y, absorbing R). They are
  arguments on paper and are not formalised, as the paper already says.
- **The λ⁻ point S3** is unaffected. The project uses Rosser's weights at β = 2,
  which are proved in Lean (Brief 77), not (4.11) at single primes.

### 3.4 Theorem 28 and Theorem 35 (mandatory item 4)

- **Theorem 28 against GSM (26.5), p. 279.** The book states
  Σ_{q≤Q} max_{√x≤y≤x} max_a |Δ_Λ(y; q, a)| ≪_A x/(log x)^A for x ≥ 2 and
  Q ≤ √x/(log x)^{A+3}. Its Theorem 18.9 (p. 189) is the π-form, at exponent
  A + 1.
  - **Relation: source implies paper**, for the conclusion. Take B = A + 3. The
    range y < √x is absorbed by Chebyshev's bound |Δ_Λ(y; q, a)| ≪ √x, summed
    over q ≤ Q.
  - **Window.** The paper takes the maximum over all y ≤ x, and the book over
    √x ≤ y ≤ x. Lean states the hypothesis-(S) form, and with Theorem 41 the
    conclusion holds unconditionally.
- **Theorem 35 against GSM Corollary 18.13, p. 190.** The book gives
  #{p ≤ x : Ω(p + 2) ≤ 7} ≫ x/(log x)², by the fundamental lemma at level
  x^{1/7.8} with Bombieri–Vinogradov. Remark 18.14 credits Chen with 2 in place
  of 7.
  - **Relation: related only.** The paper's statement is for 2p + 1, p ∈ (x, 2x]
    and level x^{50/399}. It is the same method, not the same statement, and the
    paper says "of the type of", which is accurate.

### 3.5 The analytic chain against GSM 203 (mandatory item 5)

| GSM 203 | Page | Lean | Relation |
|---|---|---|---|
| Theorem 7.2 (Perron) | 71 | `perronDirichlet` | Lean = printed |
| Lemma 8.6(a) | 90 | `landau_lemma` | Lean implies printed (a) |
| Theorem 12.3 | 119 | `theorem12_3`, `exceptionalZero_option` | Lean = printed |
| Theorem 12.5 (Landau) | 123 | `landau_theorem12_5` | Lean = printed |
| Corollary 12.7 (Page) | 124 | `page_corollary12_7` | Lean = printed, for Q ≥ 3 |
| Theorem 12.4 | 121 | `theorem12_4`, `psiChi_estimate_sqrt` | differs (S7 term; range of q) |
| Theorem 12.9 | 125 | (implied by 12.10) | Lean implies printed |
| Theorem 12.10 (Siegel) | 127 | `siegel_theorem12_10` | Lean = printed |

- **Theorem 7.2.** The same hypotheses: |f(n)| ≤ Cn^θ(1 + log n)^A,
  x, T ≥ 2 and α ≥ θ + 1 + 1/log x. The same error x^α(log x)^{A+1}/T +
  x^{α−1}(log x)^A, with K depending on A, C and θ. The integral over
  t ∈ [−T, T] divided by 2π is (1/2πi)∫ ds.
- **Lemma 8.6(a).** The printed constant is 16M/R and Lean's is 12M/R, which is
  sharper. Lean assumes M > 0, where the book allows M ≥ 0. At M = 0 the maximum
  principle makes g constant, and the bound is trivial. Lean also excludes the
  zeros z_ℓ, where the printed expression extends by continuity. Part (b) is not
  among the mapped declarations.
- **Theorem 12.3.**
  - The region is σ ≥ 1 − c₁/log(qτ), τ = max{1, |t|}, q ≥ 3. Lean's
    `InZeroRegion` uses exactly log(q · max 1 |Im ρ|). The brief's concern that
    Lean uses log(q·max(1,|t|)) and q ≥ 3 is therefore no difference: the book
    uses the same.
  - The book says the region holds at most one zero of Z_q, and that if it
    exists it is real and simple, with a real non-principal χ₁. Lean says every
    zero in the region has χ ≠ 1, χ² = 1, Im ρ = 0 and order 1, and that any two
    pairs (χ, ρ) in the region coincide. Together these state the same.
- **Theorem 12.5.** "Not induced by the same primitive character" is encoded as
  "the lifts to q₁q₂ have a non-principal product". The two are equivalent for
  real characters (notes §44.4).
- **Corollary 12.7.** Lean adds Q ≥ 3 and βᵢ < 1. At Q ≤ 2, c/log Q is
  degenerate in the book too. βᵢ < 1 excludes nothing for non-principal
  characters.
- **Theorem 12.4: the term.** The book prints
  ψ(x; q, a) = (x − χ₁(a)x^{β₁})/φ(q) + O(x e^{−c₂√log x}) for x ≥ q ≥ 3 and
  (a, q) = 1. Lean has the term χ₁(a)x^{β}/(βφ(q)), the proof's form (S7).
- **Theorem 12.4: the range.** Lean holds for 1 ≤ q ≤ exp(√log x) and
  log x ≥ 5. The book reduces larger q ≤ x to the trivial bound inside its
  proof, and that step is not formalised (optional in Brief 88).
- **Theorem 12.4: relation.** Lean implies the printed statement with the
  corrected term, restricted to q ≤ e^{√log x}, and nothing more.
- **Theorems 12.9 and 12.10.** Lean's 12.10 is the printed statement: every real
  non-principal χ mod q, every real zero β, β ≤ 1 − c(ε)q^{−ε}, with c
  ineffective. The brief's "real zeros only" is the book's statement too:
  L(σ, χ) ≠ 0 for real σ. Theorem 12.9 (primitive, one exception) follows from
  12.10.

### 3.6 Other attributed items

- **Theorem 17 (related only).** "The combinatorial core of Chen's theorem
  exactly as in the literature [5, 11, 12]". [5] and [11] were not opened.
  Matomäki–Shao's Appendix A proves their Theorem 6.4 with Chen's weighting.
  The combinatorial lemma is not isolated there as a statement, so the relation
  is related only.
- **Theorem 20 (paper = source).** Davenport ch. 27, pp. 156–157: Gallagher's
  method gives the large sieve with Δ = πN + δ^{−1}, and with δ = Q^{−2} this is
  πN + Q². The sharper Q² + 2π⌊N/2⌋ is the project's own form of the same proof.
  Selberg's N + δ^{−1} − 1 is stated there and is not proved here, as the paper
  says.
- **Theorem 21 (related only).** Davenport ch. 27, Theorem 4, p. 160, has
  (N + 3Q²). The paper's πN + Q² is the same transfer applied to Gallagher's
  constant. Neither constant dominates the other.
- **Theorem 24 (paper implies source).** GSM Theorem 26.6, p. 283. The paper's
  explicit 150, with the bracket √(MN) + Q√M + Q√N + Q², implies the printed ≪
  bound in the reading recorded in S2.
- **Lemma 25 (paper implies source).** GSM Lemma 23.1, p. 237, is for U, V ≥ 1.
  The paper and Lean hold for all real U and V.
- **Theorem 26 (paper implies source).** GSM Corollary 26.7, p. 285. The paper
  has the explicit 1800 and the maximum over all y ≤ x.
- **Theorem 27 (paper implies source).** GSM Theorem 26.2 (p. 280) matches,
  constant 2 included. Corollary 26.3 (p. 281) is ≪ UV log x, and the paper's 3
  is explicit.
- **(S) (source implies paper).** GSM Theorem 26.4, p. 281, holds for x ≥ 3,
  r ∈ ℕ with r ≤ x, any χ mod q ≤ (log x)^C, and √x ≤ y ≤ x. The registered form
  has natural x ≥ x₀ and adds r = 0. There the sum has at most the term n = 1,
  where Λ♭(1) = 0, so it vanishes.
- **(M) (source implies paper).** GSM Corollary 13.4, p. 135 (Brief 66).
- **(T) (source implies paper).** GSM Theorem 13.2, p. 134, at k = 1, with
  Remark 13.3. For κ ∈ {0, −1} the main terms vanish, and the error is
  x(log Q)^{J+1}/(log x)^{J+1−κ} for x ≥ e^{(log Q)^{1+ε}}. The constants depend
  on k, J, ε and the constant in (13.1), as the registered ∃ K after C does.
- **Theorem 31 (paper implies source).** GSM Exercise 14.8, p. 155, asks for
  M′ = M′(k, A, M) for any k and A > 0. The paper gives c₁M + c₂ for
  k ∈ {1, 2} and A ≥ k, which is such an M′ in that range.
- **Theorem 33 (paper implies source).** It implies Matomäki–Shao
  Hypothesis 6.3(1), p. 15, for L = (n, 2n + 1), ωₙ = 1 and level x^{1/2−ε}:
  - The two λ shapes are bounded by τ(r), and the saving (log x)^A beats
    (log x)^{10}.
  - The source's main term (1/φ(r))Σ 1/log n differs from the paper's
    Σ 1/log(n + 1), and the source's range p ∈ [x, 2x) from the paper's
    (x, 2x]. Both differences contribute O(x^{1/2}) over r ≤ x^{1/2}.
- **Theorem 34 (related only).** GSM Theorem 19.1, p. 195, gives sieve weights
  λ± with error terms for u ≥ u_κ. The paper's fixed-constant form, with factor
  1/5 and an explicit family 𝒟, is the weaker form the paper describes.

## 4. Lean against paper, item by item (WS2)

Items whose verdict is *exact* with nothing to note beyond §2 are listed in the
table only. The findings F1–F5 were the non-exact verdicts against paper v47.

*Brief 92, against paper v48.* Each finding is resolved by a change to the
paper, not to Lean, and each verdict is now exact:
- **F1, Theorem 19.** §10 now lists `chenWitnessZ_tendsto`,
  `chenWitness_numerology_pointwise` and `chenWitness_dominance_eventually`, and
  describes `chen_exception_dominance_witnessed` as a weaker existential form
  that any fast-growing z satisfies. The map gives it the role "consequence".
- **F2, Proposition 3.** §10 now lists `card_sgBadResidues_two`,
  `card_sgBadResidues_odd_prime` and `sgSingularProduct_multipliable`.
- **F3, Theorem 15.** The statement now reads "There are c > 0 and x₀", which
  is the Lean ∃ c.
- **F4, Theorem 18.** The statement now counts primes p for which 2p + 1 has no
  prime factor below z, which is the set `chenExceptions` counts.
- **F5, Theorem 22.** The statement ends at "with constant exactly 1". The
  sharper NQ + Q(Q + 1)/2 follows in roman type, with the remark that it is not
  stated as a separate formal result. The item still spans three paragraphs, so
  its `paras` entry in the map is unchanged.

The existence of every newly listed declaration is checked by
`tools/gen_fidelity.py`, which `check.sh` runs. The original findings follow
unchanged.

### 4.1 Findings

- **F1. Theorem 19: the mapped statement is trivially satisfiable.**
  - **What §10 maps.** `chen_exception_dominance_witnessed` proves
    `chen_exception_dominance_open_item`, which says: there is z : ℕ → ℕ with
    z → ∞ such that, for every c > 0, eventually (2x + 1)/(z(x) − 1) <
    c·x/(log x)². That holds for z(x) = x², so as stated it carries none of
    Theorem 19's content.
  - **The exact statement exists, unlisted.** `chenWitnessZ_tendsto`
    (z(x) = ⌊x^{1/10}⌋ → ∞) and `chenWitness_dominance_eventually` (the bound
    for that z, for every c > 0) state the paper's claims exactly. The proof of
    the mapped Prop uses them, and the threshold in the proof is
    ⌊(2700/c + 2)^{30}⌋₊ + 1, which is extractible. The numerology
    (`chenWitness_numerology_pointwise`) is exact.
  - **Verdict.** Lean weaker as mapped. The exact form is proved under names
    paper §10 does not list.
  - **Not a stop-rule trigger.** The item feeds no endpoint: the Chen endpoint's
    closure does not contain it (`OBLIGATIONS_baseline.txt`).
- **F2. Proposition 3.** The mapped declarations give an admissible residue for
  every prime and 0 < 𝔖. The exact bad-residue counts are
  `card_sgBadResidues_two` (1) and `card_sgBadResidues_odd_prime` (2). The local
  densities are `sgNu` (1/2 at 2, 2/r at odd r). Convergence of the product is
  `sgSingularProduct_multipliable`. That last lemma also guards against a junk
  value: `sgSingularProduct` is a `tprod`, which would be 1 if the product were
  not multipliable. Paper §10 does not list these lemmas. Verdict: Lean weaker
  as mapped, exact with them.
- **F3. Theorem 15.** The paper says "an explicit c > 0", and Lean states
  ∃ c > 0. Effectivity is not part of the Lean statement. Whether a closed-form
  c can be read off the proof is not checked here. Verdict: Lean weaker, on
  effectivity only.
- **F4. Theorem 18.** The paper counts primes p ≤ x with q² | 2p + 1 for some
  prime q ∈ [z, y). `chenExceptions x z y` counts only values 2p + 1 that are
  also coprime to every prime below z. That is the set the Chen argument needs,
  and the bound is proved only for it. Verdict: Lean weaker.
- **F5. Theorem 22.** Lean states the constant Q(Q + N). The sharper
  NQ + Q(Q + 1)/2 of the paper's "in fact" appears only inside the proof
  (`CoprimeVarianceProof.lean`). It follows by summing the per-modulus lemma
  `perModulus_coprime_variance_le` over q ≤ Q, which paper §10 does not list.
  Verdict: Lean weaker, for that clause only.

### 4.2 Notes on exact and stronger items

- **Theorem 2.** The hypothesis (D) is `SGDyadic`: there is c > 0 with
  π_SG(2x) − π_SG(x) ≥ c x/(log x)² eventually, for natural x.
- **Proposition 7.** Lean adds 1 ≤ s. The case s = 0 has no survivors, so
  nothing is lost.
- **Theorem 9.** x/ℓ ≥ 2^{256} is `brunTitchmarshY0 ≤ x/ℓ`, with
  `brunTitchmarshY0 = 2^256`. ℓ − 1 is natural subtraction at ℓ ≥ 3.
- **Corollary 10 and Theorem 13.** The "explicit bounds" are
  `sgFactorIntervalCutoff α`, `roughCompanionCutoff θ` and
  `P2CompanionCutoff θ`, all closed forms built from 2^256 and
  M = ⌈1/θ⌉ + 20. C(θ) is `roughCompanionConstant θ` = 128(M + 2)² + 2.
- **Theorem 11 and Corollary 12.** Every listed pair and constant exists. The
  map lists a representative set; (40, 2^160), 84, 64, 59, 80, 70 and 60 exist
  as well (paper §10).
- **Lemma 14.** C = 1 + log 4/log 2 + log 2(1/log 2 − 1/log 3) − log log 2,
  about 3.7356.
- **Theorem 17.** Lean adds m ≠ 0. The paper's "no prime factor below z"
  already excludes m = 0 for z ≥ 3. Chen's weight is `chenWeight2` = 2w(m).
- **Lemma 23.** The value arctan(T/α)/π at y = 1 is `perronMean_one`, which is
  unlisted. The within-α/(πT) clause is mapped.
- **Theorem 27.** Λ♯ is `lambdaSharpBook`, the paper's
  μ≤V ∗ log − Λ≤U ∗ μ≤V ∗ 1. The bound (log 4 + 4)U for Λ≤U is
  `apDiscrepancy_truncMangoldtBelow_le_mul`, which is unlisted.
- **Theorem 34: Lean stronger.** Lean allows the aᵢ to be any naturals, 0
  included. `SieveSetup` adds C ≥ 0, which is harmless: the density hypothesis
  with C < 0 implies it with C = 0. The size bound
  log ∏_{q∈S} q ≤ (799/201) log y + (log 4)w for S ∈ 𝒟 is `Dset_log_le`,
  which is unlisted. Verdict: Lean stronger for the inequality, with the size
  clause in an unlisted lemma.
- **Theorem 35 and Theorems 28–33.** Lean states these in their conditional
  form, on `siegelWalfisz_obligation`. The unconditional forms the paper asserts
  are the composition with `siegelWalfisz_proved`, which is not a separate
  declaration. The composition is one application, so this is not counted as a
  discrepancy.
- **Theorem 35's sifting condition.** "No prime factor at most x^{50/399}" is
  coprimality to `primorial ⌊x^{50/399}⌋₊`, which is the same set.
- **(LS), (SD), (S), (M), (T), (SW).** Each registered Prop matches the paper's
  displayed statement quantifier for quantifier. The constants follow the
  paper's order: (T)'s K comes after C : ℝ → ℝ, and (S)'s K is uniform in U, V,
  q, χ and r.
- **Theorem 41.** `exists_prime_almostPrime_two_mul_add_one` takes no premises,
  and `infinite_prime_almostPrime_two_mul_add_one` is its `Set.Infinite` form.

## 5. Definitions, junk values and vacuity (WS4)

### 5.1 Definitions

Every definition the mapped statements use is printed in
`FIDELITY_STATEMENTS.md`: 172 project definitions, transitively. Each was read
against the paper. The ones the brief names:

- **`IsAlmostPrime k n`** is n ≠ 0 ∧ Ω(n) ≤ k, with multiplicity. It is true at
  n = 1.
- **`primeCountAP x q a`** counts primes p ≤ x with p ≡ a (mod q).
- **`logIntegral x`** is ∫₂ˣ dt/log t, the book's li (book p. 1).
- **`thetaAP`, `psiAP`, `psiChi`** are the usual sums over n ≤ ⌊x⌋ (θ over
  primes p ≤ N; ψ with Λ(n)).
- **Sieve functions.** `sieveF0`, `sieveSmallF0` and `sieveI` are the paper's F₀,
  f₀ and I, and `chenMargin` is M(ε).
- **`exData q`** is `none` for q < 3. For q ≥ 3 it is a choice of the at most
  one exceptional datum given by `exceptionalZero_option`: χ real non-principal
  and 0 < β < 1, a simple zero with β ≥ 1 − c₁/log q.
- **`InZeroRegion`** is ρ ≠ 1 ∧ 1 − c/log(q·max 1 |Im ρ|) ≤ Re ρ ∧
  L(ρ, χ) = 0.
- **`maxDiscrepancy` and `apDiscrepancy`** take the maximum over y ≤ x and
  a ∈ {1} ∪ (coprime residues). The discrepancy is the class sum over 1 ≤ n ≤ y
  minus the coprime mean, the book's Δ_f (p. 279).
- **`windowedMaxRestricted`** is the maximum over integers y ∈ [√x, x].

### 5.2 Junk-value sweep

Every headline statement in `FIDELITY_STATEMENTS.md` was checked for the
constructs below. None relies on a junk value.

- **Division.** Every denominator is guarded:
  - φ(q) has q ≥ 1;
  - z − 1 has z ≥ 2;
  - (ℓ − 1)·log(x/ℓ) has ℓ ≥ 3 and x/ℓ ≥ 2^{256};
  - x/D(z, R) has D ≥ 1, since d = 1 lies in the carrier for R ≥ 1;
  - 1/√U and 1/√V have U, V ≥ 1;
  - /(log x)^A has x ≥ 2, or x ≥ x₀ with q ≥ 1 ≤ (log x)^C forcing log x ≥ 1.
- **The one junk division.** In `theorem12_4` the term
  exChar·x^{exBeta}/exBeta becomes x⁰/0 = 0 when `exData q = none`, but it is
  multiplied by `exChar = 0` in that case, so the term is 0, the intended value.
  `sanity_exData_two` pins `none` below 3.
- **log of ≤ 0 and rpow of a base ≤ 0.** Every log argument is guarded by one of
  x ≥ 2, Q ≥ 2, Q ≥ 3, q ≥ 3, y₁ ≥ 3/2, or x ≥ exp(…). (log x)^A uses rpow with
  base log x ≥ 0, and the cases log x ∈ [0, 1) are excluded by the same guards.
- **sqrt.** The arguments are always nonnegative sums, products of naturals,
  or log x with x ≥ 1.
- **Natural subtraction.** ℓ − 1 at ℓ ≥ 3. The case z − 1 is a real cast.
- **⌊·⌋₊ of negatives.** Floors are only of x^θ with x ≥ 0, and of the exp in
  `sgBrunSieveLevel`.
- **tprod and tsum.** `sgSingularProduct` is guarded by
  `sgSingularProduct_multipliable` (F2). No headline uses `tsum`.
  `summable_inv_sophieGermain` asserts summability itself.
- **LSeries off its region.** `perronDirichlet` evaluates the series on
  Re s = α > θ + 1, where it converges absolutely.
- **LFunction 1 1.** Excluded wherever it could matter: `InZeroRegion` and
  `exceptionalZero_option` have ρ ≠ 1, and `lzero_logDeriv` has s ≠ 1.
  `ExceptionalData` has β < 1, and Page's corollary has βᵢ < 1.
- **deriv.** It is used only of `LFunction χ` at points off its pole, where the
  function is differentiable.
- **finsum.** `landau_lemma` and `lzero_logDeriv` sum over the divisor of an
  analytic function that is not identically zero, on a closed ball, which has
  finite support.
- **limUnder.** Not used in any headline.

### 5.3 Non-vacuity

- **The conditional headlines.**
  - The premises `siegelWalfisz_obligation` and `linearSieve_obligation` are
    proved (`siegelWalfisz_proved`, `linearSieve_proved`). `smallConductorInput`,
    `corollary13_4`, `theorem13_2`, `switchedDistribution`, `pntLogPowerError`,
    `wellFactorableBV`, `typeI` and `typeII` are implied by Siegel–Walfisz
    (the machine status is `reduced`). So every headline whose premises are
    among these has satisfiable premises.
  - Their structural hypotheses, such as `LinearSieveHyp` and `SieveSetup`, are
    satisfiable: the Chen endpoint's proof instantiates both, and
    `linearSieveHyp_nonvacuous` states it for the first.
  - The numeric hypotheses, such as 2 ≤ x and 1 ≤ q, are satisfiable on their
    face.
- **The proved obligations use their content.**
  - `siegelWalfisz_obligation` is not trivially true. C x e^{−c√log x}/x → 0, so
    no fixed C, c meets it without the theorem.
  - `linearSieve_obligation` carries the sieve limits f(u) and F(u).
  - The large-sieve obligations carry explicit constants.
  - The one exception is F1, `chen_exception_dominance_open_item`, which is
    trivially satisfiable.
- **The open registered hypotheses.** None is an input to a paper item's Lean
  statement except `SGDyadic`.
  - `SGDyadic` (Theorem 2). Its satisfiability is open: it is a quantitative
    Sophie Germain statement. It is consistent with every proved upper bound,
    such as Theorem 6, and the Hardy–Littlewood conjecture implies it. Theorem 2
    is therefore a conditional of unknown non-vacuity, which is how the paper
    presents it.
  - `largeSieve_obligation` (N + Q²) is true by Selberg's N − 1 + Q², which is
    not proved here.
  - `typeIICharacterSum_obligation` is the superseded √(MQ) reading (Brief 62),
    and its truth is not settled here. Its only headline is the implication to
    the corrected form, which is proved unconditionally.
  - `chenL3MissingSpan`, `bilinearDistribution_obligation`,
    `RestrictionAwareSmallConductorInput` and `Thm9Statement` are premises of no
    paper item's mapped statement. The three superseded Chen-chain headlines
    that assume `chenL3MissingSpan` are not paper items.

### 5.4 Sanity checks

`lean/PsiQ2/Sanity.lean` holds 19 `sanity_*` theorems, each proved by `decide`,
`norm_num` or `simp`, with no premises. They are in the obligation audit as
headlines.

- **`IsAlmostPrime 2`:** 15 and 25 yes; 30, 27 (Ω = 3) and 0 no; 1 yes.
- **Counts:** `primeCountAP 100 4 1 = 11`, `primeCountAP 100 4 3 = 13` and
  `piSG 30 = 6`.
- **The endpoint predicate** `Nat.Prime p ∧ IsAlmostPrime 2 (2p + 1)` at
  p = 2, 3, 5, 7, 11, where 2·7 + 1 = 15 is P₂ and not prime, and its failure
  at 13 (27 = 3³).
- **Sophie Germain:** 11 is one and 7 is not.
- **Definitions:** `logIntegral 2 = 0` and `exData 2 = none`.

## 6. Claims in README, STATUS, ENDPOINTS and the paper (WS5)

Every sentence that says proved, unconditional, effective, known, new or first,
or that draws a Sophie Germain consequence, was read. The sentences that pass are
listed by kind: *supported* means the Lean library and the opened sources back
the sentence as written.

- **Supported.** Every "conditional on …" and "unconditional" sentence for a
  headline whose machine-derived premises match it. Every "ineffective" and
  "not effective" sentence. Every "upper bound" and "not evidence" sentence for
  π_SG. Every "does not prove that infinitely many Sophie Germain primes exist"
  sentence. Paper §4 on the 2p + 1 form ("a consequence of the method"). Paper
  Theorem 35's "of the type of Corollary 18.13". The (SW), (M) and (T) "form his
  printed statement implies" sentences. The (LS) paragraph, including its own
  caveats.
- **Overstated, corrected in this brief** (recorded in `docs/corrections.md`):
  - **STATUS §1.** "This is the project's only unconditional lower bound" (the
    Brun survivor bound) has been false since Brief 90. The Chen endpoint and
    the Theorem 35 count hold unconditionally. Corrected to say the Brun bound
    is the only unconditional lower bound for sieve survivors, and was the only
    unconditional lower bound until Brief 90.
  - **STATUS, "Chen-chain pieces proved outright" (the Brief 71 snapshot).** "No
    positive Chen-weighted count is proved" is stale. Corrected with a pointer to
    Briefs 82–90.
  - **README, history list.** "The first explicit x/(log x)² upper bounds" can
    be read as a priority claim. Corrected to "the project's first".
- **Unclear, qualified in this brief.** These are the "a known theorem" and "the
  result is known" sentences for the 2p + 1 endpoint, in the README "Current
  status", STATUS §1 and the ENDPOINTS generator. Each now says the result is
  known as a consequence of Chen's method and points to §3.1.
- **Unclear, in the paper.** The paper is not edited; these are for the
  reviewer.
  - **Theorem 38's remark.** "Which is known [1, 9]": [9] attributes the 2p + 1
    form to Chen's method, and [1] was not opened (§3.1).
  - **Theorem 41's remark.** "The result is known (Chen's method, …)" has no
    citation at that sentence. Paper §4 gives the accurate form.
  - **Theorem 15.** "An explicit c" is stated as ∃ c in Lean (F3).
  - **Theorem 19.** §10 lists a Prop that is trivially satisfiable as the backing
    declaration (F1). The exact lemmas are `chenWitnessZ_tendsto` and
    `chenWitness_dominance_eventually`.
  - **Theorem 22.** "In fact NQ + Q(Q + 1)/2" is not a stated Lean result (F5).
  - *Brief 92.* Paper v48 addresses all five. Theorems 15, 18, 19 and 22 are
    exact (§4.1). The Theorem 38 and 41 remarks were reworded in v48 to "a
    consequence of Chen's method". They are now superseded by the citation in
    §3.1.1, and the points for v49 are listed in `docs/corrections.md`
    (Brief 92).
- **Understated.** None was found that changes a result's status. The
  unconditional forms of Theorems 28–35 are stated in the paper (Theorem 35's
  remark, and §9 through Theorem 41), so they are not understated there.

## 7. Theorem 42 and Hypothesis (WF<sub>θ</sub>) against the Lean (Brief 111, WS0)

Paper v58 (tag `brief-110`). Findings only: the paper and `WellFactorableHyp.lean` are not edited.

### 7.1 Theorem 42, clause by clause

Lean: `chenCount311_lower_of` and `chenCount311_lower_of_omega` (`ChenCount311.lean`), fidelity role
*statement*.

| clause | paper | Lean | verdict |
|---|---|---|---|
| premise | Hypothesis (WF<sub>29/50</sub>) | `wellFactorableLevel_obligation (29 / 50)` | exact as a name; **but see §7.2, F6: the premise is false as encoded** |
| threshold | there is X<sub>0</sub> such that for every integer X ≥ X<sub>0</sub> | `∃ X₀ : ℕ, ∀ X ≥ X₀` | exact |
| constant | K X/(log X)<sup>2</sup>, K as in Theorem 41 | `vConst * (2 * exp γ) / 1600 * X / log X ^ 2`, the constant of `chenCount1396_lower` | exact |
| counted set | primes p ∈ (X, 2X] | `Finset.Ioc X (2 * X)` filtered by `p.Prime` | exact |
| multiplicity | at most two prime factors, counted with multiplicity | `IsAlmostPrime 2 (2p + 1)` (`primeFactorsList.length ≤ 2`, with multiplicity); the `_omega` form writes it out | exact |
| size condition | each at least X<sup>3/11</sup> | `∀ r, r.Prime → r ∣ 2p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r` | exact |

Verdict on the statement: **exact**, given the premise. The statement is only as meaningful as the
premise, and F6 below shows the premise as written is refutable.

### 7.2 Hypothesis (WF<sub>θ</sub>) against `wellFactorableLevel_obligation`

Clause by clause (paper v58, p. of §8 *Hypothesis (WF<sub>θ</sub>)*):

- **Order of quantifiers.** Paper: for every ε a μ; for every A, for all large x; then z, a, b.
  Lean: `∀ ε > 0, ∃ μ, 0 < μ ∧ μ < θ − ε ∧ ∀ A > 0, ∃ C > 0, ∃ x₀, ∀ x ≥ x₀, ∀ z ≤ x^{(θ−ε)/2},
  ∀ a b, …`. The same order. "All large x" is read as an x₀ chosen before z, a, b (uniform in them),
  which is what the Lean says; C and x₀ depend on ε, A (and θ) only. Match.
- **M and N.** `splitM x μ = ⌈x^μ⌉₊`, `splitN x θ ε μ = ⌈x^{θ−ε−μ}⌉₊`. Match. Lean takes x : ℕ;
  the paper's "all large x" does not say integer (F8, harmless: Theorem 42 uses integers).
- **z.** `z ≤ x^{(θ−ε)/2}`, no lower bound on z in either. Match.
- **Coefficient class.** `IwaniecCoeff z M a`: `|a m| ≤ 1` for all m, and `a m ≠ 0` only for
  `1 ≤ m < M`, m squarefree, every prime factor odd and `< z`. The paper: "supported on
  squarefree m < M and n < N whose prime factors are odd and below z, with |a<sub>m</sub>| ≤ 1".
  Match; the Lean makes the lower bound `1 ≤ m` and real-valuedness explicit (F8).
- **Coprimality filter.** `bilinearRemainder` sums `m ∈ range M`, `n ∈ range N` with
  `Nat.Coprime m n`; the paper "over coprime m and n". Match.
- **r(d).** `msRemainder x d = msPrimeAPCount x d − (1/φ(d))·msLogWeightSum x`, where
  `msPrimeAPCount x d` counts the primes `p ∈ (x, 2x]` with `d ∣ 2p + 1`, **each with weight 1**.
  The paper says "the remainder of the **weighted** count of primes p ∈ (x, 2x] with d ∣ 2p + 1,
  as in the application of Hypothesis (LS)". **Mismatch F7:** the Lean count is unweighted; only
  the main term is log-weighted (`Σ_{x ≤ n < 2x} 1/log(n+1)`, the mass of the primes). The word
  "weighted" misdescribes the count.
- **X.** `msLogWeightSum x = Σ_{x ≤ n < 2x} 1/log(n+1)` (about `x/log x`). The paper's "the
  corresponding weighted total" is this mass, not the weighted total of the sequence; read with F7.
- **The bound.** `|…| ≤ C · msLogWeightSum x / (log x)^A`, C > 0 depending on ε, A; the paper
  "C(ε, A) X/(log x)<sup>A</sup>". Match.
- **F6 (substantive).** Both the paper ("For every ε > 0 there is μ with 0 < μ < θ − ε") and the
  Lean quantify ε over **all** positive reals. For ε ≥ θ there is no μ with `0 < μ < θ − ε`, so the
  statement is **false for every θ**: a scratch Lean check (`tmp/notH.lean`, not in the library)
  proves `¬ wellFactorableLevel_obligation θ` for every real θ, by taking ε = |θ| + 1. Iwaniec's
  Theorem 1 has `0 < ε < 1/3`; the hypothesis needs a bound such as `ε < θ` (or `ε ≤ 1/3`). The
  library consumes it only at ε<sub>H</sub> = (θ − θ′)/2 = 1/2000 (`ChenMainTermsWF.lean`, line
  193), so a corrected statement would be consumed unchanged (notes §66.1). Nothing is edited here.
  As encoded, every theorem "conditional on H" (`chenMainGenWF_lower`, `chenMain311WF_lower`,
  `chenCount311_lower_of`, `_omega`, `chenCount311_lower_of_margin`) is vacuously true, and the
  paper's Theorem 42 and Hypothesis (WF<sub>θ</sub>) have the same defect.

### 7.3 Abstract and introduction (v58) against the Lean

The unconditional claim (the X<sup>13/96</sup> count, `chenCount1396_lower`, `chenCount1396_lower_omega`,
no hypothesis) and the conditional claim (X<sup>3/11</sup> under "an explicit, unproved distribution
hypothesis ... at level x<sup>29/50</sup>") match the Lean in shape and are labelled correctly: the 3/11
claim is described as conditional and unproved. One overstatement follows from F6: the hypothesis is
described as "unproved" and "not known", which is accurate for the intended statement, but the
statement as written is refutable, so "unproved" understates the defect. No other overstatement
found. The sentence that the unconditional exponent remains 13/96 is correct.

## 8. Theorem 41 against paper v62 (Brief 117, WS0)

Paper v62 (tag `brief-116`, Lean files of Brief 116). Findings only: the paper is not edited. Lean:
`ChenCount1394.chenCount1394_lower` and `chenCount1394_lower_omega`, fidelity role *statement*;
`siegelWalfisz_proved` for "Hypothesis (SW) holds". `chenCount1396_lower`, `chenCount1396_lower_omega`,
`chenCount1394_le_chenCount1396`, `chenCount748_lower`, `chenCount748_lower_omega` and
`chenCount748_le_chenCount1394` are *supporting* in `fidelity_map.tsv`. The sections above (§3.1, §6, §7)
describe v50 to v58 and are kept as the record of those versions; where they say the unconditional
exponent is 13/96, that was correct for those versions and is superseded here.

### 8.1 Theorem 41 clause by clause

| clause | paper v62 | Lean | verdict |
|---|---|---|---|
| Hypothesis (SW) holds | "Hypothesis (SW) holds" | `siegelWalfisz_proved : siegelWalfisz_obligation` | exact |
| threshold | there is X₀ such that for every integer X ≥ X₀ | `∃ X₀ : ℕ, ∀ X ≥ X₀` | exact |
| X₀ and ineffectivity | "X₀ is not effective" | no bound on `X₀`; the proof rests on Siegel's theorem | exact (a remark, true of the proof) |
| constant | K = 2e^γ c₀/1600, c₀ = exp(−(6/log 2 + 2 − log log 2)) | `vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600`, where `vConst = exp(−(6/log 2 + 2 − log log 2))` (the docstring of `ChenCount1394.lean` and the Brief 102 audit) | exact |
| the counted set | primes p ∈ (X, 2X] | `(Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ …` | exact |
| multiplicity | "at most two prime factors, counted with multiplicity" | `IsAlmostPrime 2 (2 * p + 1)`; `chenCount1394_lower_omega` writes it as `2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2` | exact |
| the exponent | each at least X^{13/94} | `∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((13 : ℝ) / 94) ≤ r` | exact |
| infinitely many | "there are infinitely many primes p with Ω(2p + 1) ≤ 2" | `exists_prime_almostPrime_two_mul_add_one`, re-derived from the count by `exists_prime_almostPrime_two_mul_add_one_of_chenCount1394` | exact |

The conclusion `chenCount1394_lower` has no premises (obligation baseline: `premises=[]`) and only the
standard three axioms. **Verdict for Theorem 41: exact.**

### 8.2 The remark's X^{7/48} sentence

"the formal proof also gives the count with every prime factor at least X^{7/48}, with constant 21K/100
in place of K" against `chenCount748_lower`: the factor size is `(X : ℝ) ^ ((7 : ℝ) / 48) ≤ r`, the constant is
`21 / 100 * (vConst * (2 * exp γ) / 1600)`, and there are no premises. **Exact.** The sentence is not a
numbered item; it has no fidelity row. The phrase "trading the constant for exponent" is accurate: the constant is
smaller than K.

The same remark's "the X^{13/94} count implies the X^{13/96}, X^{1/8} and X^{1/10} ones with the same K" is
`chenCount1394_chain` (`chenCount1394 ≤ chenCount1396 ≤ chenCount8 ≤ chenCountExp2 ≤ chenCountExp ≤
chenCountRough ≤ chenCount`) with `chenCount1396_lower_of_1394`, `chenCount8_lower_of_1396` and
`chenCount_plain_lower_of_1396`; the `1/8` count with constant 3K/2 is `chenCount8b_lower`, unchanged.
**Exact.**

### 8.3 The proof sketch's formal paragraph

"sifting level x^{13/94} with y = x^{289/1000}" is `(α, β) = (13/94, 289/1000)`; "the switched densities are
bounded on a finer grid (10,039 cells)" is the grid of `SwitchedGrid1394.lean` (149 columns, 10,039 cells,
resolution 1/750, cover threshold 1 + 10⁻⁵); "the margin keeps the same budget" is
`chenMarginD1394_ge` at the budget `1/100` of Theorem 41; "so K is the same" is the constant of
`chenCount1394_lower`. As for v56 (§3.1 above), "for general exponents" carries the side conditions of
`chenCountGen_lower_of`, and the lower bound on V is `V1_zChenGen_ge`. Nothing changes what is proved.

### 8.4 Every other occurrence of 13/96, 13/94 and 7/48 in v62

| place | text | Lean | verdict |
|---|---|---|---|
| abstract | "at least a constant times X/(log X)² primes … Ω(2p + 1) ≤ 2 with every prime factor of 2p + 1 at least X^{13/94}", "same holds with X^{3/11}" conditionally on an unproved hypothesis at level x^{29/50} | `chenCount1394_lower`; `chenCount311_lower_of_wf` under `wellFactorableWeights_obligation (29/50)`, open | exact; the conditional claim is labelled unproved |
| Theorem 41 statement | X^{13/94} | `chenCount1394_lower` | exact (§8.1) |
| proof sketch | "sifting level x^{13/94} with y = x^{289/1000}", "10,039 cells" | §8.3 | exact |
| remark after Theorem 41 | "the size condition X^{13/94}, which is weaker than the t^{3/11} of [17]" | the size condition is the one in `chenCount1394_lower` | exact |
| remark after Theorem 41 | "the X^{13/94} count implies the X^{13/96}, X^{1/8} and X^{1/10} ones with the same K" | §8.2 | exact |
| remark after Theorem 41 | "X^{7/48}, with constant 21K/100" | `chenCount748_lower` | exact (§8.2) |
| remark after Theorem 41 | "positive at sifting level x^{0.15} … about x^{0.1416} … about x^{0.1513} (all by interval computation, not in Lean)" | Brief 101 and Brief 115 computations, labelled not in Lean | not a Lean claim; labelled as such |
| remark after Theorem 42 | "the unconditional exponent remains 13/94 (Theorem 41)" | `chenCount1394_lower` is the unconditional count at constant K; `chenCount748_lower` has exponent 7/48 at a smaller constant | exact: the exponent at constant K is 13/94 |
| remark after Theorem 42 | "the least level at which the argument works is about x^{289/500} … " | Brief 114 computations (notes §69), not Lean | not a Lean claim |
| section 10 | `chenCount1394_lower`, `chenCount1394_lower_omega`, `chenCount748_lower`, `chenCount748_lower_omega`, `chenCount1394_le_chenCount1396`, `chenCount748_le_chenCount1394`, `chenCount1396_lower`, `chenCount1396_chain` | every name resolves (287 section-10 names checked by `gen_fidelity.py --check`); tag `brief-116` exists on origin | exact |

No substantive mismatch between v62 and the Lean. Two points for the reviewer, neither a mismatch:
the paper does not mention that `chenCount748_lower`'s exponent 7/48 is not reached at constant K (it says
"with constant 21K/100 in place of K", which is the statement); and the phrase "the same K" in the proof
sketch is true of `chenCount1394_lower` only, not of the 7/48 count (the paragraph is about the 13/94 run).
