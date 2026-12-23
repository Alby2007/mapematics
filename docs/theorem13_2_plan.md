# Theorem 13.2: a proposed plan

A proposal for the reviewer, written in Brief 68 from the extraction in
§25 of `docs/sg_character_large_sieve.md`. It plans; it proves nothing. Book
pages are those of Koukoulopoulos, GSM 203; the zero-based PDF index is the
book page + 10.

## Status after Brief 70: complete

The arc is complete. Brief 70 proved the case `κ = −1` from
`pntLogPowerError`, itself proved from `siegelWalfisz_obligation`, through
the elementary Möbius induction and Exercise 14.9's `f = μ ∗ g`.
`theorem13_2_obligation_of_siegelWalfisz` reduces the registered obligation
to Siegel–Walfisz, and `bombieriVinogradov_of_siegelWalfisz` makes the
Bombieri–Vinogradov theorem for `Λ` conditional on Siegel–Walfisz alone.
`theorem13_2_obligation` is reduced, not proved. The plan's Briefs D and E
(zero-free region, Perron) were not needed and were not built. Details:
`docs/sg_character_large_sieve.md` §27.

## Status after Brief 69

The reviewer changed the arc after Brief 68 (spec of Brief 69):

- **Brief A** is done. `Λ_f`, `τ_f`, `τ_k`, `r_f` and the identities of
  §14.1 are machine-checked in `MeanValueElementary.lean` (§26.1).
- **Brief B** is done, with one change: Exercise 14.8 is proved with the
  constant linear in `M` (`exercise14_8_linear`, §26.2). The case `κ = 0` of
  `theorem13_2_obligation` is proved as `theorem13_2_kappa_zero` (§26.3).
  `theorem13_2_obligation` stays open.
- **Briefs C, D and E are replaced.** No `moebiusPNT_obligation` is
  registered. Brief 70 proves `Σ_{n⩽x} μ(n) ≪ x/(log x)^A` from the case
  `q = 1` of `siegelWalfisz_obligation`, by the same elementary induction
  (appendix A2 of the Brief 69 spec). It then proves the case `κ = −1`
  through `f = μ ∗ g` with `g = f ∗ 1`, by Exercise 14.8 at `k = 2` applied to
  `g`, and discharges `theorem13_2_obligation` from `siegelWalfisz_obligation`.
  The zero-free region and Perron steps (D, E) are not needed.

After Brief 70, if it succeeds, the Bombieri–Vinogradov theorem for `Λ` would
be conditional on `siegelWalfisz_obligation` alone. That is a plan, not a
result.

## The target

`theorem13_2_obligation` (`lean/PsiQ2/SophieGermain/LowerBound/MoebiusProgressions.lean`,
frozen at Brief 67) is Theorem 13.2 at `k = 1` and `κ ∈ {0, −1}`. Its
hypotheses are:

- `f` multiplicative with `|f| ⩽ 1`;
- `Q ⩾ 2`;
- for every `A > 0`, `|Σ_{p⩽x} f(p) log p − κx| ⩽ C(A)·x/(log x)^A` for
  real `x ⩾ Q`.

Its conclusion: for natural `x ⩾ exp((log Q)^{1+ε})`,
`|Σ_{n⩽x} f(n)| ⩽ K·x(log Q)^{J+1}/(log x)^{J+1−κ}`, where `K` depends only
on `ε`, `J`, `κ` and the function `C`.

Discharging it would leave the Bombieri–Vinogradov theorem for `Λ`
(`bombieriVinogradov_of_theorem13_2_and_siegelWalfisz`) conditional on
Siegel–Walfisz alone.

## Two routes

**The book's route (LSD).** This is the proof as printed (§25.4): smoothed
Perron on the line `Re s = 1 + 1/log x`, then Lemma 13.5.

- Lemma 13.5 needs the `C^∞`-extension of `F(s)(s−1)^κ` to `Re s ⩾ 1`, the
  Taylor coefficients at 1, and bounds for `F^{(m)}` up to height
  `(log x)^{O(1)}`.
- Those bounds come from bounds on `ζ^κ` for `|t| ⩾ 1` (Exercise 8.4(c)),
  which rest on the zero-free region (Theorem 8.3).
- Then Hankel's formula. At `κ ∈ {0, −1}` its main terms vanish, but the
  machinery is still needed to show that.
- mathlib lacks smoothed Perron, the zero-free region, bounds for `ζ` near
  `Re s = 1` at large height, and Hankel's formula. The route needs all of
  them for both values of `κ`.

**The elementary route (proposed).** It splits the obligation by `κ`.

- **`κ = 0`.** Exercise 14.8 (book p. 155) derives log-power savings for
  `Σ f(n)` from log-power savings for `Σ f(p) log p`. It is an elementary
  dyadic induction on the identity `f log = Λ_f ∗ f` ((14.1), p. 143),
  with no contour and no `ζ`.
- **`κ = −1`.** Exercise 14.9 (p. 155) writes `f = μ ∗ g` with `g = f ∗ 1`,
  whose prime values `f(p) + 1` are small on average. This is the `κ = 0`
  case applied to `g`. What remains is one statement:
  `Σ_{n⩽x} μ(n) ≪_A x/(log x)^A`, the Möbius form of the Prime Number
  Theorem with a log-power error term.

The elementary route isolates all the contour analysis in that single
statement about `μ`. It also leaves a clean intermediate state:
Bombieri–Vinogradov for `Λ` conditional on Siegel–Walfisz and the Möbius
Prime Number Theorem, both classical statements about primes and `ζ`.

The plan proves the registered specialisation directly, at `k = 1` and
`κ ∈ {0, −1}`. It does not formalise Theorem 13.2 in general and does not
build Lemma 13.5.

## The briefs

### Brief A — `Λ_f`, `τ_f` and `f log = Λ_f ∗ f` for bounded multiplicative `f`

- **Inputs:**
  - mathlib's `ArithmeticFunction` ring, `IsMultiplicative`, and
    `ArithmeticFunction.vonMangoldt_mul_zeta`;
  - the project's Brief 67 machinery for `1_{(n,n₀)=1}μχ`.
- **Content:**
  - the function `Λ_f`, defined by `f·log = Λ_f ∗ f` (14.1), for
    multiplicative `f` with `f(1) = 1`;
  - its support on prime powers;
  - `Λ_f(p) = f(p) log p`;
  - the identity (14.2), `Σ_{n⩽x} f(n) log n = Σ_{a⩽x} Λ_f(a) Σ_{b⩽x/a} f(b)`;
  - the function `τ_f` of (14.3) with the decomposition `f = τ_f ∗ r_f`,
    `r_f` supported on square-full integers;
  - the bound `Σ_{n⩽x} |r_f(n)| ≪ x^{1−δ}` ((14.4); p. 144) for `|f| ⩽ 1`;
  - and for `|f| ⩽ τ_2`, which Brief C needs.
- **Endpoint:** the identity (14.2) and the bounds `|Λ_f(p^m)| ⩽ c·log p^m`
  and `Σ_{n⩽x}|r_f(n)| ⩽ c·x^{1−δ}` with explicit `c` and `δ`, for
  `|f| ⩽ τ_k`, `k ∈ {1, 2}`.
- **Size:** 800–1500 lines.
- **Main risk:** mathlib may lack a convenient Dirichlet inverse for general
  multiplicative `ℂ`-valued functions. If so, define `Λ_f` prime-power by
  prime-power, from the formal power series of `log F`, and prove (14.1)
  multiplicatively.
- **Honesty:** unconditional, elementary algebra about multiplicative
  functions; no statement about primes.

### Brief B — the `κ = 0` case, unconditionally

- **Inputs:** Brief A.
- **Content:** Exercise 14.8 at `k ∈ {1, 2}`. From
  `|Σ_{p⩽x} f(p) log p| ⩽ Mx/(log x)^A` for all `x ⩾ 2`, derive
  `|Σ_{n⩽x} f(n)| ⩽ M′x/(log x)^{A−k+1}`, with `M′` **linear in `M` plus
  a constant depending on `k` and `A`**. The hint's steps:
  - reduce to `τ_f`;
  - prove the truncated identity
    `Σ f(n) log n = Σ_{ab⩽x, a⩽x^ε} Λ_f(a)f(b) + O(x/(log x)^{A−k})`;
  - induct on the dyadic interval containing `x`.

  Then adapt it from "`x ⩾ 2`" to (13.1)'s "`x ⩾ Q`", as recorded in
  §25.7: below `Q`, `|Σ_{p⩽x} f(p) log p| ⩽ θ(x) ⩽ 2x`, so `M` may be taken
  as `C(A) + 2(log Q)^A`. With `A = J + 1` at `k = 1`, and
  `log Q ⩽ log x`, this gives the obligation's `κ = 0` conclusion
  `≪ x(log Q)^{J+1}/(log x)^{J+1}`, provided `M′` is linear in `M`.
- **Endpoint:** a theorem stating exactly the `κ = 0` instance of
  `theorem13_2_obligation`'s body (the same binders, `κ = 0` fixed), proved
  with no hypothesis. It is a theorem, not a registration, so the fidelity
  rule does not apply; its statement must match the obligation's `κ = 0`
  clause character for character, so Brief C can use it.
- **Size:** 1200–2500 lines.
- **Main risks:**
  1. The exercise does not state how `M′` depends on `M`. If the induction
     only gives `M′` polynomial in `M`, the `(log Q)^A` absorption needs a
     larger `A` and a check that `x ⩾ exp((log Q)^{1+ε})` still wins. It
     does for any polynomial dependence, since `(log Q)^{cA} ⩽ (log x)^{cA/(1+ε)}`,
     but the constants must be tracked.
  2. The exercise is starred and gives only a hint; the dyadic induction
     must be written out in full. Settle risk 1 on paper before any Lean.
- **Honesty:** unconditional. A mean-value theorem for multiplicative
  functions with small prime sums; nothing about the distribution of primes
  by itself.

### Brief C — the `κ = −1` case from the Möbius Prime Number Theorem

- **Inputs:** Brief B (at `k = 2`), and a newly registered obligation.
  `moebiusPNT_obligation`:
  `∀ A > 0, ∃ K x₀, ∀ x ⩾ x₀, |Σ_{n⩽x} μ(n)| ⩽ K x/(log x)^A`.
  - **Fidelity.** It is the instance `f = μ`, `κ = −1`, `k = 1`, `Q = 2` of
    the printed Theorem 13.2, through Remark 13.3's (13.12) (book p. 134).
    The book states that `μ` satisfies (13.1) there (book p. 131).
  - It is also implied by Exercise 8.4(d)'s printed bound
    `x e^{−c₂√log x}` (book p. 93), but an exercise is not a proved result,
    so the registration cites Theorem 13.2 and (13.12).
  - It is weaker than both, never stronger.
- **Content:** Exercise 14.9 at `κ = −1`. Write `f = μ ∗ g` with
  `g = f ∗ 1`, so `|g| ⩽ τ_2` and `g(p) = f(p) + 1`. Then
  `|Σ_{p⩽x} g(p) log p| ⩽ C(A)x/(log x)^A` for `x ⩾ Q`, so Brief B gives
  log-power savings for `Σ g`. Then
  `Σ_{n⩽x} f(n) = Σ_{a⩽x} g(a) M(x/a)`. Split at `a ⩽ x^{1/2}`, using
  `moebiusPNT_obligation` for `M(x/a)` and Brief B for the tail.
- **Endpoints:**
  - `theorem13_2_obligation_of_moebiusPNT : moebiusPNT_obligation → theorem13_2_obligation`;
  - `bombieriVinogradov_of_moebiusPNT_and_siegelWalfisz`, the composition
    with Brief 67.
- **Size:** 800–1500 lines.
- **Main risks:**
  - the `Q`-dependence in the `a`-split, where `x/a` may fall below the
    obligation's threshold;
  - the requirement that `K` not depend on `Q`.
- **Honesty:**
  - Theorem 13.2's specialisation is reduced, not discharged.
  - Bombieri–Vinogradov becomes conditional on Siegel–Walfisz and the
    Möbius Prime Number Theorem with log-power error, neither proved.
  - `theorem13_2_obligation` stays registered and frozen.

### Brief D (and possibly E) — the Möbius Prime Number Theorem with error term

- **Inputs:**
  - mathlib: `riemannZeta`, `riemannZeta_ne_zero_of_one_le_re`,
    `riemannZeta_residue_one`, `Complex.borelCaratheodory`, and the
    rectangle integrals;
  - the project's `perron_lemma` (Brief 61).
- **Content:** the book's route, Exercise 8.4(d) (book p. 93):
  - the zero-free region `σ ⩾ 1 − c/log(|t| + 2)` (Theorem 8.3, p. 86),
    with Lemma 8.2 (p. 84) and Lemma 8.5 (p. 89, the coefficient and
    derivative bounds that mathlib's `Complex.borelCaratheodory` does not
    give);
  - the bounds for `log ζ` and `1/ζ` in that region (Exercise 8.4(a)–(c));
  - truncated Perron for `1/ζ` and a contour shift to `σ = 1 − 0.5δ_T`.
- **Endpoint:** `moebiusPNT_holds : moebiusPNT_obligation`. A weaker
  `∀ A` log-power form suffices; the `e^{−c√log x}` form is optional.
- **Size:** 3000–6000 lines. Split at the zero-free region: Brief D proves
  Theorem 8.3 and the bounds; Brief E does Perron and the contour.
- **Main risk:** the largest of the plan.
  - mathlib has no quantitative zero-free region and no bounds for `ζ` at
    large height near `Re s = 1`. These are the heart of the analytic Prime
    Number Theorem.
  - mathlib's Prime Number Theorem (`Chebyshev.tendsto_psi_div_atTop`,
    through Wiener–Ikehara) has no error term and does not help with
    savings.
  - Lemma 8.2 has not yet been extracted at the page; it must be before
    Brief D is written.
- **Honesty:** if completed, the Bombieri–Vinogradov theorem for `Λ` rests
  on Siegel–Walfisz alone, which stays open and ineffective. The Sophie
  Germain conjecture is untouched.

## Order and what stays conditional

| after | Bombieri–Vinogradov for `Λ` is conditional on | `theorem13_2_obligation` is |
|---|---|---|
| Brief 67 (now) | `theorem13_2_obligation`, `siegelWalfisz_obligation` | open |
| A, B | unchanged; the `κ = 0` half is proved | open (half its content proved) |
| C | `moebiusPNT_obligation`, `siegelWalfisz_obligation` | reduced |
| D, E | `siegelWalfisz_obligation` | proved |

A and B can run before any decision on D and E. C is useful by itself: it
replaces a general mean-value theorem with one classical statement about
`μ`.

## Mathlib material that is absent

- **Brief D/E:** smoothed or truncated Perron for general Dirichlet series
  (the project has the truncated kernel lemma; the series form is a
  corollary to write), Hankel's formula, the quantitative zero-free region,
  bounds for `ζ`, `ζ′/ζ` and `log ζ` near `Re s = 1` at large height, the
  coefficient and derivative form of Borel–Carathéodory, and the Prime
  Number Theorem with an error term. All are needed only by Brief D/E.
- **Brief A:** possibly a general Dirichlet inverse.

Briefs B and C need nothing absent beyond what Brief A builds.

## Fidelity, for every registration

The only new registration proposed is `moebiusPNT_obligation` (Brief C).
It must be implied by a printed statement: Theorem 13.2 with (13.12) at
`f = μ`. Its constant may depend on `A` alone, and it must hold for natural
`x ⩾ x₀`, which is weaker than all `x ⩾ 2`. No registered obligation is
edited. Theorems in Briefs A, B and D need no fidelity check beyond being
proved, but the `κ = 0` endpoint of Brief B must restate the frozen
obligation's clause exactly.
