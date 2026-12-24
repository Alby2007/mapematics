# Siegel–Walfisz: the blueprint (Brief 84)

**Status (Brief 90): the programme is closed.** `siegelWalfisz_obligation` is **proved**
(`siegelWalfisz_proved`, `Analytic/SiegelWalfiszPi.lean`, Stage A, notes §47), with
ineffective constants, and the endpoint for `2p + 1` holds with no premises
(`exists_prime_almostPrime_two_mul_add_one`); see "The programme, closed" at the end. Before
Brief 90 the obligation was the only named hypothesis of the Chen endpoint for `2p + 1` and
of the Bombieri–Vinogradov theorem for `Λ` (`docs/ENDPOINTS.md`). Brief 84 built Stage P below, machine-checked and
unconditional: P1–P5 as `perronDirichlet` (`Analytic/PerronDirichlet.lean`) and the
rectangle residue lemma (`Analytic/RectangleResidue.lean`), and the stretch P6 as
`perronPsiChi` (`Analytic/PerronPsiChi.lean`); see §41.2–§41.4 of
`sg_character_large_sieve.md`. Nothing in it is about primes. Brief 85 built B1 and B2
of Stage B and the facts on `Re s > 1` (§42.1–§42.3), and replaced E1–E3's source with a
paper derivation (§42.4). Brief 86 built B3–B5 (§43), completing Stage B. Brief 87 built
Stage Z (§44): Z1 as `theorem12_3` with `exceptionalZero_option`, Z2 as
`landau_theorem12_5` and Z3 as `page_corollary12_7` (`Analytic/ZeroFreeRegion.lean`), and
(Z1) of §42.4 now cites them. Brief 88 built Stage E (§45) in `Analytic/PerronShift.lean`:
E2 as `logDeriv_rect_bound`, E3 as `psiChi_estimate` and `psiChi_estimate_sqrt`, E4 as
`theorem12_4`, all unconditional with the exceptional zero kept; E1 was not needed. The
exceptional term of E4 is `ε(a) x^{β₁}/(β₁ φ(q))` (§45.0; `docs/corrections.md` S7).

This blueprint replaces the Brief 83 stub. The route is GSM 203 chapters 7, 8, 11 and 12
(Koukoulopoulos), with the source extracted at the page in §41.1 of
`sg_character_large_sieve.md`. Book pages are cited as "p. N". Where the plan departs from
the book, it says so; those departures are derivations recorded in §41.1 item 4, not
citations. The survey `docs/siegel_walfisz_survey.md` holds the mathlib inventory.

The honesty frame for every brief of this programme: the Siegel–Walfisz theorem is
classical (1935–36), and formalising it is not new mathematics; its constant is
ineffective (through Siegel's Theorem 12.10), and nothing claims an effective constant;
nothing here is about Sophie Germain primes; until the last brief,
`siegelWalfisz_obligation` stays open.

## 1. The lemmas, in Lean-ready form

Notation. `χ : DirichletCharacter ℂ q`; `L χ s := DirichletCharacter.LFunction χ s`
(`= LSeries ↗χ s` for `1 < s.re`, `DirichletCharacter.LFunction_eq_LSeries`);
`Λ := ArithmeticFunction.vonMangoldt`; `ψχ x := Σ_{n ∈ Icc 1 ⌊x⌋₊} χ n * Λ n`;
`ψAP x q a := Σ_{n ⩽ x, n ≡ a} Λ n`; `primeCountAP`, `logIntegral` as registered
(`AnalyticObligations.lean`); `thetaAP` (Brief 67, `MoebiusProgressions.lean`).
Constants are written `∃ K, …` before the variables they are uniform in.

**Stage P — Perron and residues (SW1, Brief 84).**

- P1 `perronDirichlet` (p. 71, Theorem 7.2): for `0 ⩽ A`, `0 ⩽ C`, `−1 ⩽ θ` there is `K`
  such that for all `f` with `‖f n‖ ⩽ C n^θ (1 + log n)^A` (`n ⩾ 1`) and all
  `x, T ⩾ 2`, `α ⩾ θ + 1 + 1/log x`,
  `‖Σ_{n⩽x} f n − (2π)⁻¹∫_{−T}^{T} LSeries f (α + it)·e^{(α+it)log x}/(α + it) dt‖ ⩽ K(x^α (log x)^{A+1}/T + x^{α−1}(log x)^A)`.
  Idea: interchange (summable norms), `perron_lemma` termwise, the `E₁–E₄` split.
- P2 (simple pole): the boundary integral of `(s − p)⁻¹` over a rectangle with `p`
  strictly inside is `2πi`. Idea: two explicit primitives
  (`½log(x² + y²) − i·arctan(x/y)` and its vertical analogue) and the arctan reflection.
- P3 (`j ⩾ 2`): the boundary integral of `((s − p)^j)⁻¹` is 0. Idea: the primitive
  `−((s − p)^{j−1})⁻¹/(j − 1)` telescopes over the four sides.
- P4 (the residue lemma): `g = h + Σ_{p∈P} Σ_{j=1}^{m} c p j·((s − p)^j)⁻¹` with `h`
  continuous on the closed rectangle and differentiable on the open one off a countable
  set ⇒ boundary integral of `g` `= 2πi Σ_{p∈P} c p 1`. Idea: mathlib's Cauchy theorem
  for `h`, P2–P3 for the principal parts.
- P5 (the shift form), in the `(2π)⁻¹∫ dt` normalisation of `perronMean`.
- P6 (stretch, Brief 84 WS4): P1 for `f = χ·Λ`, `α = 1 + 1/log x`, with
  `LSeries (χ·Λ) = −deriv (L χ)/L χ` on `Re s > 1`
  (`DirichletCharacter.LSeries_twist_vonMangoldt_eq`); constant absolute.

**Stage B — bounds near `Re s = 1` without the functional equation (SW2).**

- B1 (p. 113, Lemma 11.2's method with the trivial character-sum bound): for
  non-principal `χ` mod `q` and `σ ⩾ σ₀ > 0`, `‖L χ s‖ ⩽ K(σ₀)·q·(‖s‖ + 2)`; partial
  summation from `‖Σ_{n⩽y} χ n‖ ⩽ q`, with `L χ` identified with the partial-summation
  continuation on `Re s > 0` (uniqueness of analytic continuation; `LFunction` is
  entire for `χ ≠ 1`). Same for `(s − 1)·ζ(s)`. **Built (Brief 85):** `LFunction_eq_Lps`,
  `LFunction_norm_le_nonprincipal` (`K = 1 + 1/σ₀`), `sub_one_mul_riemannZeta_norm_le` and
  `sub_one_mul_LFunction_one_norm_le` (`Analytic/LFunctionBounds.lean`).
- B2 (`σ > 1`): `‖L χ s‖ ⩾ ζ(2σ)/ζ(σ) ⩾ (σ − 1)/(2σ)`, from the Euler product. **Built
  (Brief 85)** in the stronger form `(σ − 1)/σ` as `LFunction_norm_ge_right`, with
  `LFunction_norm_le_right`, `logDeriv_LFunction_norm_le`, `vmSum_eq` and `vmSum_le_pole`
  (`Analytic/LFunctionRightHalf.lean`).
- B3 (Lemma 8.6(b), mathlib `AnalyticOnNhd.sum_divisor_le`): centre `w₀ = 1 + η + it`,
  `η = 1/log(q(|t| + 2))`, radius `1/5`:
  `Σᶠ u, divisor (L χ) (closedBall w₀ (1/5)) u ⩽ K log(q(|t| + 2))`.
- B4 (Lemma 8.6(a), from `Complex.borelCaratheodory` and Cauchy's estimate): for
  `‖s − w₀‖ ⩽ 1/5`,
  `‖logDeriv (L χ) s − Σ_{ρ ∈ zeros in closedBall w₀ (2/5)} m(ρ)/(s − ρ)‖ ⩽ K log(q(|t| + 2))`.
- B5 (p. 119, Lemma 12.2): for `σ ∈ (1, 2]` and any sub-multiset `Z` of those zeros,
  `−Re logDeriv (L χ) s ⩽ Re(1_{χ=1}/(s − 1)) − Σ_{ρ∈Z} Re(1/(s − ρ)) + K log(q(|t| + 2))`,
  with the passage to the primitive character (12.1).
- **Built (Brief 86), in this final form** (§43 of `sg_character_large_sieve.md`), every
  character of every modulus, no primitive reduction, for the entire function `lzeroFn χ`
  (`L(s, χ)`, or `(s − 1)L(s, χ₀)` for `χ = 1`; same zeros and orders away from `1`):
  - B3 `lzero_count`: centre `w₀ = 1 + η + it`, `0 < η ⩽ 1/10`, zeros in
    `closedBall w₀ (2/5)` at most `K(log(q(|t| + 2)) + log(1/η))` (radius `2/5`, not `1/5`);
  - B4 `lzero_logDeriv`: for `‖s − w₀‖ ⩽ 1/5`, `s ≠ 1`, `L(s, χ) ≠ 0`,
    `‖L′/L + 1_{χ=1}/(s − 1) − Σᶠ m(ρ)/(s − ρ)‖ ⩽ K(log(q(|t| + 2)) + log(1/η))`, and at
    `η = 1/10` (`lzero_logDeriv_tenth`) with error `K log(q(|t| + 2))`; every `σ + it` with
    `9/10 ⩽ σ ⩽ 13/10` lies in that disc (`strip_mem_tenth_disc`);
  - B5 `lemma12_2`: `σ ∈ (1, 6/5]`, zeros in `closedBall (11/10 + it) (2/5)` with weights
    `0 ⩽ m′ ⩽ m`; enough for Theorem 12.3 (§43.3);
  - from `landau_lemma` (constant 12) and `landau_zero_count` (`M / log 2`),
    `Analytic/LandauLemma.lean`.

**Stage Z — the zero-free region (SW3).**

- Z1 (p. 119, Theorem 12.3): an absolute `c₁ > 0` such that for `q ⩾ 3` all zeros of
  `∏_χ L χ` with `σ ⩾ 1 − c₁/log(q·max{1, |t|})` are at most one real simple `β₁` of a
  real non-principal `χ₁`. Lean shape: a theorem returning `Option (ExceptionalData q)`
  (§5) and the zero-freeness off it.
- Z2 (p. 123, Theorem 12.5, Landau): two real characters not induced by the same
  primitive one cannot both have real zeros above `1 − c/log(q₁q₂)`.
- Z3 (p. 124, Corollary 12.7, Page), from Z2.
- *Built (Brief 87, §44 of `sg_character_large_sieve.md`).* Z1: `theorem12_3` (both clauses,
  with the guard `ρ ≠ 1`) and `exceptionalZero_option` (an `Option (ExceptionalData c₁ q)`),
  `c₁ = 1/(2M²)`, absolute but not an explicit numeral; also `zeta_zeroFreeRegion` and
  `principal_zeroFreeRegion`. Z2: `landau_theorem12_5`, "not induced by the same primitive
  character" taken as: the lifts to `q₁q₂` have non-principal product. Z3:
  `page_corollary12_7`, concluding `q₁ = q₂ ∧ HEq χ₁ χ₂`. The proof uses the classical
  `3 + 4cos + cos 2` form, not `D_σ`.

**Stage E — Perron shifted into the zero-free region (SW4).**

*Source (Brief 85, WS4).* No opened source proves E3 by this route: GSM 203 (Theorems 8.1
and 12.4) and Davenport (ch. 20, pp. 121–122) use explicit formulas, and GSM 203 Exercise
8.4(d) (p. 93) has the shift structure for `Σμ(n)` only. The route is therefore the paper
derivation in §42.4 of `sg_character_large_sieve.md` (assumptions Z1 and B4′, the two-edge
choice for `β₁`, the residues at `1` and `β₁`, and `T = e^{√log x}`), and **Brief 88
formalised that derivation** (§45). It also shows that E1 is not needed on this route: the
rectangle lies inside the zero-free region, so B4 with Z1 bounds `L′/L` on the horizontal
sides at every height. **E1 is removed from the plan** (Brief 88).

- E2: on `Re s = σ₁ := 1 − c₁/(2 log(qT))`, `|t| ⩽ T'`, and on the horizontal sides
  `Im s = ±T'`, `σ₁ ⩽ σ ⩽ 1 + 1/log x`: `‖logDeriv (L χ) s‖ ⩽ K log²(qT)` (B4 with Z1).
  §42.4's (B4′) uses the `η = 1/10` case `lzero_logDeriv_tenth` (Brief 86), whose discs cover
  the rectangle once `log x ⩾ 5`. **Built (Brief 88):** `logDeriv_strip_bound` and
  `logDeriv_rect_bound`: `‖L′/L + 1_{χ=1}/(s − 1) − ε_χ/(s − β₁)‖ ⩽ K L²`, `L = log(q(T + 2))`,
  on `1 − c₁/(2L) ⩽ Re s ⩽ 1 + 1/log x`, `|Im s| ⩽ T`, `s ≠ β₁` when `χ` is exceptional.
- E3 (replaces the use of (11.5) in Theorem 12.4's proof):
  `ψχ x = 1_{χ=χ₀}x − 1_{χ=χ₁} x^{β₁}/β₁ + O(x log²(qT)·(1/T + x^{σ₁−1} log T))`,
  via P1, P4–P5 (the residues at `s = 1` and at `β₁`) and E2. **Built (Brief 88):**
  `psiChi_estimate` (every `q ⩾ 1`, `χ`, `log x ⩾ 5`, `T ⩾ 2`):
  `|ψ(x, χ) − δ_χ x + ε_χ x^{β₁}/β₁| ⩽ K(x log²x/T + log x + L² x/T + L² x^{b} log T)`,
  `b = 1 − c₁/(3L)` in place of `σ₁` (`σ₁ ⩽ b`); and `psiChi_estimate_sqrt` at
  `T = e^{√log x}`, `q ⩽ e^{√log x}`: `⩽ K x e^{−c₃√log x}`, `c₃ = c₁/18`. The singularities
  are filled with `dslope` (`shiftH`), so `rectBoundary_residue` gets a function holomorphic on
  the closed rectangle (`shift_rectBoundary`).
- E4 (p. 121, Theorem 12.4). **Built (Brief 88)** as `theorem12_4`: for `x ⩾ 2`,
  `log x ⩾ 5`, `1 ⩽ q ⩽ e^{√log x}`, `(a, q) = 1`,
  `|ψAP x q a − x/φ(q) + ε(a)x^{β₁}/(β₁φ(q))| ⩽ K x e^{−c₂√log x}`, `c₂ = c₁/18`, with
  `ε(a) = χ₁(a)` (`exChar`, real: `exChar_trichotomy`, `exChar_inv`) or `0`. The book prints
  `χ₁(a)x^{β₁}/φ(q)`; §45.0 shows that form does not follow from the proof without an extra
  input, and records it as S7 in `docs/corrections.md`. Orthogonality (`psiAP_orthogonality`)
  and E3 suffice: no primitive reduction is needed (B3–Z1 hold for every character), and the
  range `q > e^{√log x}` (the trivial bound) is not built, since Stage A needs only
  `q ⩽ (log x)^A`; `log_pow_le_exp_sqrt_log` gives the inclusion once
  `log x ⩾ ((⌈2A⌉₊ + 1)!)²`, and `theorem12_4_logPower` composes it.

**Stage S — Siegel (SW5).**

- S1 (p. 124, Theorem 12.8, effective): **not needed** (Brief 89, notes §46.0 item 3: Goldfeld's
  proof uses it only for `1 − β₁ > 0`, which `LFunction_ne_zero_of_one_le_re` gives).
  As planned: `L(1, χ) ≫ 1/(q log² q)` with the trivial
  character-sum bound (`√q log q` with Pólya–Vinogradov, which the project lacks; the
  weaker form suffices here); positivity of `1 ∗ χ`.
- S2: `f = 1 ∗ χ ∗ χ₁ ∗ χχ₁ ⩾ 0` by the four-case local factor (§41.1 item 5). **Built**
  (Brief 89): `goldF_nonneg`, `LSeries_goldF`.
- S3 (pp. 125–127, Theorems 12.9–12.10): for `ε > 0` there is `c(ε) > 0` with
  `L(σ, χ) ≠ 0` for `σ > 1 − c(ε)q^{−ε}`, all real non-principal `χ`. The smooth weight
  `Φ` of p. 126 and its Mellin transform (Exercise 7.2) are replaced by the Riesz weight
  `(1 − y)₊⁵`, transform `120/(s(s + 1)⋯(s + 5))`, decaying like `|t|^{−6}` (**corrected in
  Brief 89**: the weight `(1 − y)₊` with transform `1/(s(s + 1))` planned here leaves the
  left-line integrand growing like `|t|²`, not integrable; notes §46.0 item 1); the shift goes to `Re s = −1/2` (§41.1 item 4.3), where
  B1 bounds `F(s + 1)` polynomially. The exponent bookkeeping follows p. 126 with `c₁`
  replaced by the exponent of B1. (Derivation, not the book's choice of weight.) **Built**
  (Brief 89): `goldfeld_inequality`, `siegel_theorem12_9`, `siegel_theorem12_10`,
  `siegel_exData` (ineffective constant; notes §46.3–§46.4).

**Stage A — assembly (SW6).**

- A1: for `A > 0` there are `C, c > 0` with `|ψAP x q a − x/φ(q)| ⩽ C x e^{−c√log x}` for
  `q ⩽ (log x)^A`, `(a, q) = 1`, `x ⩾ x₀`: E4 with S3 at `ε = 1/(4A)`. **The Siegel step,
  exactly (Brief 88's E4 fixes its shape).** `theorem12_4_logPower A` leaves the term
  `ε(a)x^{β₁}/(β₁φ(q))` with `|ε(a)| ⩽ 1` and `β₁ = exBeta q ⩾ 1/2` (`exBeta_ge_half`), so
  `|term| ⩽ 2x·x^{β₁−1}`. Brief 89's target is therefore S3 in the form
  `∀ ε > 0, ∃ c > 0, ∀ q ⩾ 1, ∀ e ∈ exData q, e.β ⩽ 1 − c·q^{−ε}`
  (Siegel's Theorem 12.10, p. 127, applied to `e.χ`, which is real and non-principal). With
  `q ⩽ (log x)^A` and `ε = 1/(4A)`, `q^{−ε} ⩾ (log x)^{−1/4}`, so
  `x^{β₁−1} = e^{−(1−β₁)log x} ⩽ exp(−c(ε)(log x)^{3/4}) ⩽ exp(−c(ε)√log x)` for `log x ⩾ 1`;
  A1 follows with `c = min(c₂, c(ε))`. (`ε = 1/(2A)`, as on p. 127, also suffices; `1/(4A)`
  leaves room in the exponent.) **Built** (Brief 89): `siegelWalfisz_psi`, at `ε = 1/(2A)`
  (notes §46.5); `K`, `c` depend on `A`, `c` ineffective.
- A2: `|ψAP − thetaAP| ⩽ K√x log² x` (prime powers; Brief 70's `abs_psi_sub_theta_le` is
  the `q = 1` case and the proof is the same). **Built** (Brief 90):
  `psiAP_sub_thetaAP_bounds`, `0 ⩽ ψAP − thetaAP ⩽ ψ − θ ⩽ 2√x log x` by mathlib's
  `Chebyshev.psi_sub_theta_le`, and `siegelWalfisz_theta` (notes §47.1).
- A3 `siegelWalfisz_proved : siegelWalfisz_obligation`: Abel summation from `thetaAP` to
  `primeCountAP` against `logIntegral`, §3. **Built** (Brief 90): the inverted Abel identity
  `primeCountAP_eq_inv_abel` (by induction, not through `thetaAP_eq_abel`), the main term
  against `li` by telescoping (`liMain_sub_logIntegral_bounds`, `0 ⩽ M(N) − li(N) ⩽ 2/log 2`),
  the error transform with a per-term bound uniform in `q` (`primeCountAP_sub_li_le`), and
  `siegelWalfisz_proved` (notes §47.0, §47.2–§47.3).

## 2. The dependency graph

```
perron_lemma (B61) ─┐
                    ├─ P1 ───────────────────────────┐
mathlib Cauchy ─────┴─ P2, P3 ─ P4 ─ P5 ─────────────┼─ E3 ─ E4 ─┐
                                                     │           ├─ A1 ─ A2 ─ A3
mathlib: LFunction, LSeries_twist_vonMangoldt_eq ────┘           │
B1 ─┬─ B3 (mathlib sum_divisor_le)                               │
B2 ─┴─ B4 (mathlib borelCaratheodory) ─ B5 ─ Z1 ─ Z2, Z3         │
                         B4 + Z1 ─ E2 ─ E3   (E1 not needed)     │
S1, S2, P4, B1 ─ S3 ─────────────────────────────────────────────┘
```

Already available: `perron_lemma`, `perronMean_one_sub_half_eq` (Brief 61); character
orthogonality and the primitive reduction (Briefs 61–63, 76); `thetaAP`, `liAbel` and the
discrete Abel summation of Brief 67 (`thetaAP_eq_abel`, `liAbel_eq`, `abs_liAbel_sub_le`,
`logIntegral_bounds`); `abs_psi_sub_theta_le` (Brief 70). In mathlib:
`DirichletCharacter.LFunction`, `DirichletCharacter.differentiable_LFunction`,
`DirichletCharacter.LFunction_eq_LSeries`, `DirichletCharacter.LSeries_twist_vonMangoldt_eq`,
`DirichletCharacter.LFunction_ne_zero_of_one_le_re`, `Complex.borelCaratheodory`,
`AnalyticOnNhd.sum_divisor_le`, `MeromorphicOn.divisor`, `analyticOrderAt`,
`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`.

## 3. The reduction to the registration

The registration (`AnalyticObligations.lean`) asks, for each `A > 0`, for `C, c > 0` and
`x₀ : ℕ` with `|primeCountAP x q a − logIntegral x/φ(q)| ⩽ C x e^{−c√log x}` for natural
`x ⩾ x₀`, `1 ⩽ q ⩽ (log x)^A` and `Nat.Coprime a q`. GSM 203's Theorem 12.1 has an
absolute `c`; the registration lets `c` depend on `A`, so the printed statement implies it,
and the chain produces it directly:

1. A1 gives `|ψAP x q a − x/φ(q)| ⩽ C₁ x e^{−c√log x}` for natural `x ⩾ x₁`.
2. A2 gives `|thetaAP x q a − x/φ(q)| ⩽ C₂ x e^{−c√log x}` (`√x log² x ⩽ x e^{−c√log x}`
   for large `x`, one eventual inequality).
3. Abel summation, in the reverse direction to Brief 67's: with
   `E(n) := thetaAP n q a − n/φ(q)`, Brief 67's discrete identity `thetaAP_eq_abel`
   (`thetaAP` from `primeCountAP` with the weights `logStep`) is inverted to express
   `primeCountAP N q a` through `thetaAP n` and the weights `1/log n − 1/log(n + 1)`;
   the same identity for `n/φ(q)` is compared with `logIntegral` through `liAbel_eq` and
   `abs_liAbel_sub_le` (`|liAbel N − logIntegral N| ⩽ K`). Subtracting leaves
   `E(N)/log N + Σ_{n<N} E(n)·(1/log n − 1/log(n + 1)) + O(1/φ(q))`, and
   `Σ_{n<N} n e^{−c√log n}/(n log² n) ⩽ K N e^{−c′√log N}` (split at `√N`).
4. Natural `x` with `x ⩾ x₀`: the chain is proved for natural `x`; `x₀` absorbs every
   eventual inequality, as in Briefs 65–70.
5. `Nat.Coprime a q` is the condition `a ∈ (ℤ/qℤ)^*`, with residues by `Nat.ModEq`.

So the chain ends exactly at the registered statement, with no change to it.

## 4. Uniformity bookkeeping

| constant | depends on | where discharged |
|---|---|---|
| `K` in P1 | `A`, `C`, `θ` | Brief 84; used with `A = 1`, `C = 1`, `θ = 0`: absolute |
| B1–B5 constants | absolute | the trivial character-sum bound is uniform in `χ`, `q` |
| `c₁` (Z1), `c` (Z2, Z3) | absolute | from B5 only |
| `c₂` (E4) | absolute | from `c₁` and `T = e^{√log x}` |
| `c(ε)` (S3) | `ε`; **ineffective** | the minimal exceptional conductor `q₁` |
| `C`, `c` in A1 | `A` (through `ε = 1/(2A)`); **ineffective** | A1; the registration lets `c` depend on `A` |
| `x₀` | `A`; ineffective | A3, absorbing the eventual inequalities |

Imprimitive characters: (11.6)–(11.7) pass `ψχ` to the primitive character at a cost
`O((log q)(log x))`; zeros of `L χ` in `Re s > 0` are those of the inducing primitive
character (the extra Euler factors vanish only on `Re s = 0`), so B3–B5, Z1 and E1–E3
are stated for primitive `χ` and transferred once. The principal character uses
`(s − 1)ζ(s)` in B1 and the pole at `s = 1` in E3. (As built, Briefs 86–88 state B3–E4 for every
character of every modulus through `lzeroFn`, so no transfer is needed.)

## 5. Design decisions for later briefs

- **Zeros with multiplicity** are counted through mathlib's
  `MeromorphicOn.divisor (L χ) (closedBall w r)` (a function `ℂ → ℤ` of finite support on
  a compact set) and `analyticOrderAt`; sums over zeros are finsums over the divisor.
  This is the shape of `AnalyticOnNhd.sum_divisor_le`, so B3 is an instance of it. A
  `Multiset ℂ` is derived from the divisor only where a list is unavoidable.
- **"T avoids zeros"** is an existential lemma (E1) returning `T' ∈ [T, T + 1]` with the
  separation; later statements take `T'` from it rather than assuming separation.
- **The exceptional zero** is carried as data,
  `structure ExceptionalData (q : ℕ)` (the character `χ₁`, the zero `β₁`, and the facts
  that `χ₁` is real and non-principal and `L χ₁ β₁ = 0`), and Theorem 12.4 is stated with
  `Option (ExceptionalData q)`: `none` (no `β₁` term) or `some e` (the term
  `χ₁(a)x^{β₁}/φ(q)` present). A disjunction would make every downstream statement
  repeat the case split; the `Option` keeps one statement, with the term `0` in the
  `none` case.
- **Normalisation** stays that of `perronMean`: `(2π)⁻¹∫_{−T}^{T} g(α + it) dt`, with
  `e^{s log x}` for `x^s`; the shift form P5 is stated in it, so no `2πi` rescaling is
  needed downstream.
- **No functional equation and no complex Stirling** on the critical path (§41.1
  item 4). A later brief that wants the full explicit formula (11.5) would need
  Theorem 11.1 (in mathlib) and the Gamma bounds of Exercise 1.12, which mathlib lacks.

## 6. The proposed briefs (85 onward)

| brief | deliverable | stages | size | main risk |
|---|---|---|---|---|
| 85 (SW2a) | B1, B2: polynomial bounds for `L χ` and `(s − 1)ζ` on `Re s ⩾ σ₀ > 0`, the lower bound on `Re s > 1`, uniform in `q` | B1–B2 | 1500–2500 | identifying `LFunction` with the partial-summation continuation on `0 < Re s ⩽ 1` |
| 86 (SW2b) | B3–B5: zero counting and the partial-fraction formula near `Re s = 1`; Lemma 12.2 | B3–B5 | 2000–3000 | turning Borel–Carathéodory into Lemma 8.6(a) with the divisor sum |
| 87 (SW3) | Z1–Z3: the zero-free region with one exceptional zero; Landau; Page | Z1–Z3 | 2000–3000 | the real-zero cases on pp. 120–121 |
| 88 (SW4) | E2–E4: Theorem 12.4 by a shift into the zero-free region (**built**, §45; E1 not needed) | E2–E4 | 2000–3000 | uniformity in `q` and `T` of the horizontal sides |
| 89 (SW5) | S1–S3: Theorem 12.8 and Siegel's theorem with the Riesz weight | S1–S3 | 2000–3000 | the exponent bookkeeping of p. 126 with B1's exponent |
| 90 (SW6) | A1–A3: `siegelWalfisz_proved`; the audit flips the obligation to proved (**built**, §47; 550 lines) | A1–A3 | 1000–2000 | bookkeeping only |

Total about 10,500–16,500 lines, as the survey estimated, but without the Gamma factor
and the full explicit formula, whose place is taken by B1–B2 and E1–E3.

## 7. Risks

- **B1, the identification of the continuation.** `LFunction` is defined through Hurwitz
  zeta functions; that it equals the partial-summation integral on `0 < Re s ⩽ 1` needs
  uniqueness of analytic continuation on a connected open set
  (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`). Split: first prove the integral
  representation analytic on `Re s > 0`, then identify.
- **B4, Lemma 8.6(a).** Borel–Carathéodory in mathlib bounds `|f|`; the derivative bound
  needs Cauchy's estimate and dividing out finitely many zeros. Split into "dividing out"
  and "the estimate".
- **Z1.** The `3 + 4cos + cos 2` inequality through the distance `D` of (8.4), with
  separate cases for real zeros. Split real and non-real zeros into separate lemmas.
- **E2.** The exceptional zero lies inside the region crossed; carry it as an explicit
  residue through P4 rather than avoid it.
- **S3.** Every constant must be uniform in `q`, `χ` and the second character; the only
  ineffective step is the choice of the minimal exceptional conductor, a classical
  existential in Lean. Split into "the Mellin inequality" and "the exponent bookkeeping".

## The programme, closed (Brief 90)

Briefs 84–90 proved the Siegel–Walfisz theorem in the registered form, following GSM 203
chapters 7, 8, 11 and 12 with the departures recorded in the notes:

| brief | stages | file(s) under `lean/PsiQ2/Analytic/` | lines |
|---|---|---|---|
| 84 | P1–P6 (Perron's formula, the residue lemma, `ψ(x, χ)`) | `PerronDirichlet`, `RectangleResidue`, `PerronPsiChi` | 1675 |
| 85 | B1–B2 (bounds for `L(s, χ)` and `(s − 1)ζ`) | `LFunctionBounds`, `LFunctionRightHalf` | 917 |
| 86 | B3–B5 (zero counting, Lemma 12.2) | `LFunctionZeros`, `LandauLemma` | 884 |
| 87 | Z1–Z3 (the zero-free region, Landau, Page) | `ZeroFreeRegion` | 1345 |
| 88 | E2–E4 (Theorem 12.4 with the exceptional zero) | `PerronShift` | 1754 |
| 89 | S1–S3 and A1 (Goldfeld, Siegel's theorem, Siegel–Walfisz for `ψ`) | `Siegel` | 2021 |
| 90 | A2–A3 (`ψ` to `θ` to `π`, `siegelWalfisz_proved`) | `SiegelWalfiszPi` | 550 |

Total: 9146 lines (audit files excluded), against the estimate of 10,500–16,500. Every step is
unconditional; the only ineffective step is Siegel's theorem (Brief 89), so every constant of
`siegelWalfisz_proved` and of everything downstream of it is ineffective. With it, Brief 82's
Chen-type endpoint holds with no premises (`exists_prime_almostPrime_two_mul_add_one`). This is
a formalisation of classical mathematics, not new mathematics; it does not prove that
infinitely many Sophie Germain primes exist, and the Sophie Germain conjecture remains open.
