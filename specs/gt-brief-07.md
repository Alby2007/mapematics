# GT Track: Brief 07

The `7/11` theorem machine-checked: Theorem 3, Theorem 1, Proposition 2 of arXiv:1610.03669, and the unscoped `Thm9Statement`

This is a proof brief in the gt-brief-03/05 shape, implementing the extraction of gt-brief-06 (`docs/gt_711_extraction.md` — read it first; it is the specification of the mathematics). The targets, all verbatim-registered and frozen at the end:

1. **Theorem 3** of the exact-upper-bound paper — the strict `1/(q−1)` bound, uniform in `q` including `q = 2`;
2. **Theorem 1** — the `7/11` bound for non-cyclic finite groups, the mission universe's last unformalized consumption;
3. **Proposition 2** — attainment at `C_{2k} × C₂` for odd `k` (attainment **only**: no equality classification exists in the source, and nothing in this brief may claim one);
4. **The payoff assembly** — `thm9Statement_proved : Thm9Statement`, the unscoped inequality of [4]'s Theorem 9 for **all** finite groups, which completes the mission's only known incomplete honesty surface.

The proof order is load-bearing and not negotiable: Theorem 3 first (Theorem 1 consumes it), then Theorem 1, then attainment, then the assembly. The extraction's central findings are the design basis: **the core is externality-free** (no conditionalization anywhere — every input is machine-checked or elementary), **the parity audit is clean** (the reused machinery is parity-free; the one packaging mismatch is reassembly, not new mathematics), and the residual cost is concentrated in certificate-grade rational arithmetic of exactly the gt-brief-05 character. Priced total envelope: **1300–2300 lines** (the extraction's §5.5 costing, which this spec distributes across workstreams).

## Step 0. The mandated corrections, then foundation verification

**First, the two mandated gt-brief-06 corrections** (the review verdict; both are documentation/process, no Lean content):

1. **The extraction reconstruction fix.** In `docs/gt_711_extraction.md` §3.1 step 5, the reconstruction of `(r^{2s−1}+1)/(r^{2s+1}+1) < 1/(q(q−1))` currently justifies the key step as "a strict-plus-strict sum" of `(r−1)r^{2s} < r^{2s+1}` and `r(r−1) < r² ≤ r^{2s+1}` — **this does not close as written** (the sum of the two pieces bounds only by `2r^{2s+1}`). Replace that justification with the correct mechanism, exactly this content in the document's own style: exact expansion `(r−1)r^{2s} = r^{2s+1} − r^{2s}` identically, so `r(r−1)(r^{2s−1}+1) = r^{2s+1} − r^{2s} + r² − r`, and the comparison against `r^{2s+1} + 1` reduces to `r² − r < r^{2s} + 1`, immediate since `r² − r < r² ≤ r^{2s} + 1` for `s ≥ 1` — a positive-term domination, no summing of strict pieces needed. Keep the surrounding extraction-integrity note intact (its assessment — elementary but not trivial, a guided polynomial comparison of a few lines — was correct; only the mechanism was wrong).
2. Commit the fix as its own commit; **create tag `gt-brief-06` at that commit** (the series `gt-brief-01`…`gt-brief-05` is unbroken and extraction briefs are not exempt).

**Then the foundation sequence**: push master (the gt-brief-06 extraction commits plus the correction), push **both** unpushed tags if any (`gt-brief-06` at minimum), confirm positions, and run the Step-0 gate: `cd lean && bash PsiQ2/check.sh` — report `CHECK_EXIT`. Nothing may have drifted.

## T0. Housekeeping (own commit)

Commit `specs/gt-brief-07.md` unchanged.

## Workstream 1. The registrations (own commit)

Register verbatim in `General/Statements.lean`, with docstrings in the established style — what each statement is, its source (arXiv:1610.03669v1, theorem number, page), what it is **not**:

```
/-- Theorem 3 of arXiv:1610.03669, the strict bound, uniform in the smallest
prime divisor including q = 2.  Strict, and not the 7/11 theorem. -/
def Hlm711Theorem3Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    psiRatio H < 1 / ((Fintype.card H).minFac - 1 : ℚ)

/-- Theorem 1 of arXiv:1610.03669, the exact upper bound: the 7/11 theorem,
in ratio form.  Inequality only — no equality classification exists in the
source beyond the attainment family of Proposition 2. -/
def Hlm711Theorem1Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    psiRatio H ≤ 7 / 11

/-- Proposition 2 of arXiv:1610.03669, attainment: for odd positive k the
group C_{2k} × C₂ attains the 7/11 bound.  Attainment only. -/
def Hlm711Proposition2Statement : Prop :=
  ∀ k : ℕ, 0 < k → ¬ 2 ∣ k →
    psiRatio (cyclicZMod (2 * k) × cyclicZMod 2) = 7 / 11
```

Notes, binding: (i) the `minFac` subtraction in Theorem 3 is in `ℚ` after casting — no natural-subtraction truncation, and `minFac ≥ 2` makes the denominator `≥ 1`; verify the exact cast parenthesization compiles to the intended rational, adjust the parenthesization if Lean's elaboration wants it different, and **record any such adjustment in the report** (mathematical content fixed; elaboration detail free); (ii) `Thm9Statement` is **already registered verbatim** — nothing to add, the endpoint `thm9Statement_proved` is WS6's assembly target; (iii) the product type in attainment carries its instances automatically — if `cyclicZMod` needs its `NeZero`/noncomputability dance at `2*k` or `2`, handle it in the proof, not the statement; (iv) the obligation-audit registrations for the three new headlines plus the `Thm9Statement` flip, in the established pattern.

## Workstream 2. The arithmetic and certificate layer (own commits)

The extraction's §5.5 first row, est. 300–500 lines. Named targets (shapes fixed by the implementer within the mathematics; these are the contents):

1. `hlmF_two : hlmF 2 = 7/11` — numeral, the assembly linchpin.
2. `psiC_gt_card_mul_totient` — `ψ(C_n) > n·φ(n)` for `1 < n`: the generators of `C_n` number `φ(n)` and each contributes `n` to the sum. Elementary counting over the cyclic group; look for the project's existing order-distribution machinery before writing anything new (elementary-attack check, standing policy).
3. Lemma 2.1 — `φ(n) ≥ ((q−1)/p)·n` in rational form, `q = minFac`, `p = maxPrimeFac`: induction on the prime-divisor count exactly as extracted in §2.1, including the `(p_k−1)/p₂ ≥ (p_k−1)/(p₁−1)` monotonicity step the extraction decompressed.
4. **The polynomial-comparison certificates**, both with correct mechanisms:
   - the `1/(r+1)` bound: `(r^{2s−1}+1)/(r^{2s+1}+1) ≤ 1/(r+1)` via the cross-multiplied form `r^{2s−2}(r²−r−1) ≥ 1` (the extraction verified the algebra `r^{2s+1}+1 − (r+1)(r^{2s−1}+1) = r·(r^{2s−2}(r²−r−1) − 1)`);
   - the `1/(q(q−1))` bound: `(r^{2s−1}+1)/(r^{2s+1}+1) < 1/(q(q−1))` for `q ≤ r`, `s ≥ 1` — **use the corrected mechanism of Step 0.1** (exact expansion, reduction to `r² − r < r^{2s} + 1`); the printed "strict-plus-strict sum" does not exist.
5. **The `p = 2`/`p = 3` rational certificates** as standalone lemmas in the variables `a, b` — the two big printed chains of extraction §3.3, decomposed into: the target expansion `(7/11)ψ(C_n) = (7/22)2^{2a}3^{2b} + (7/66)2^{2a} + (7/44)3^{2b} + 7/132` shape (in rationals over the prime-power psi formulas), the two error-sign analyses, and the absorptions (`b ≥ 1` giving `3^{2b} ≥ 9`; the final numeral comparisons). Positive-term dominations throughout, guided — per the gt-brief-05 experience, guided positivity is cheaper than debugging automated nonlinear search. **No `nlinarith` heartbeats overrides anywhere** — the library-wide zero-`set_option` convention is load-bearing; if a certificate resists guidance, that is a stop-and-report, not an override.
6. The numerals: `psiC 4 = 11`, `psi (C₂ × C₂)` as a direct product — the extraction notes this is *not* a `psiC` value; it needs the direct-product machinery on a non-cyclic group. Small but real.

## Workstream 3. The structural glue (own commits)

Est. 250–450 lines, the extraction's §5.5 second row:

1. `sylow_normal_of_index_lt_prime` — **the parity-free small-index machine**: if `⟨x⟩` contains a Sylow `p`-subgroup `P` of `G` and `[G : ⟨x⟩] < p`, then `P ⊲ G`. Reassembly of machine-checked pieces (`Sylow.card_eq_index_normalizer`, `card_sylow_modEq_one`, `le_normalizer_of_le_of_isCyclic`, `Subgroup.normalizer_eq_top_iff` — the extraction's §5.4 verified list), **not** new mathematics, and **not** the existing `sylow_normal_of_le_zpowers_small_index` (wrong shape: `< 2r` bound, oddness hypothesis). The argument: `⟨x⟩ ≤ N_G(P)` gives `[G : N_G(P)] < p`; the count `≡ 1 (mod p)` then forces `= 1`. Also package the `n_3 ∈ {1, 2}` variant consumed by the `p = 3` subcase (count dividing 2, congruent 1 mod 3, hence 1).
2. `psi_lt_prime_power_complement_strict` — the strict packaging of Lemma 2.2(5): `ψ(G) < ψ(P)ψ(F)(ψ(Z)/ψ(F) + |P|/ψ(P))` shape for the proper-centralizer case, on top of the machine-checked identity `psi_eq_of_prime_power_complement`. Positivity over a proper difference — the content is the strictness, exactly as the extraction prices it.
3. Quotient-inheritance helpers at the largest prime: the descent steps of Theorem 3/Theorem 1 (the quotient `G/P` inherits what the induction needs — the extraction's §3.1 step 4 and §3.3 spell out exactly what), including the Schur–Zassenhaus complement extraction producing `G = P ⋊ F` with both factors cyclic of coprime orders.

## Workstream 4. `hlm711_theorem3` (own commit)

Est. 250–450 lines. Theorem 3 exactly as extracted in §3.1 — the contrapositive form (if `psiRatio H ≥ 1/(q−1)` then `H` cyclic), induction on the number of distinct prime divisors `k`:

1. Opening averaging through `psiC_gt_card_mul_totient` + Lemma 2.1 — strict at the first step, composite strict.
2. The normality step through WS3.1 — uniform, parity-free (Theorem 3 covers even order; nothing in the proof may assume oddness).
3. The descent through `psi_le_mul_complement_and_eq_iff_centralizer`'s inequality half + coprime multiplicativity; cancellation of the positive `ψ(P)`.
4. The base case `k = 1`: element orders in a `p`-group divide `n`; the only power of `p` above `n/p` is `n` — `G` cyclic.
5. The endgame: centralizing case gives coprime cyclic direct product (cyclic — contradiction); proper-centralizer case through WS3.2 + the WS2 certificates — the `|P|/ψ(P) < 1/q` chain and the `ψ(Z)/ψ(F) ≤ 1/(q(q−1))` bound — assembling to the exact `1/(q(q−1)) + 1/q = 1/(q−1)` contradiction.

The strictness accounting is load-bearing and displayed in the extraction: final strictness inherits entirely from Lemma 2.2(5); do not weaken it away and do not strengthen anything beyond the printed mathematics.

## Workstream 5. `hlm711_theorem1` (own commits)

Est. 400–700 lines. Theorem 1 exactly as extracted in §3.3 — contradiction induction on the largest prime divisor `p`, opening averaging through `psiC_lower` (the sharper machine-checked form covers `2/(p+1)·n²` at `minFac = 2`):

1. **Case `p = 2`** — the 2-group base: index forced to 2; the split `ψ(G) ≤ ψ(C_{n/2}) + (n/2)²` (element orders in a non-cyclic 2-group are proper divisors of the 2-power `n`, hence `≤ n/2`); the certificate strict for `n² > 16`; **the `n = 4` boundary handled exactly** — the extraction's bookkeeping governs: at `n = 4` the only non-cyclic group is `C₂ × C₂` with `ψ = 7 = (7/11)·11` equality, excluded because the contradiction hypothesis is strict; the formalization must make this exact — either the strict certificate at `n ≥ 8` plus the boundary exclusion, or a cleaner repackaging, but the equality case must be accounted for, not glossed.
2. **Case `p = 3`** — `n = 2^a 3^b`, `a, b ≥ 1`; the 3-group sub-case consumes **Theorem 3** (`1/2 < 7/11` numeral chain); `[G:⟨x⟩] ∈ {2, 3}`; the index-2 sub-case with its `y`-dichotomy (the second-index-2 branch consuming **the `p = 2` result** on the non-cyclic Sylow 2-subgroup — the consumption is the *bound* form, and the multiplicativity split `G = P × Q` must be exact); otherwise the order bound `o(y) ≤ n/3` including the exclusion of order exactly `n/2` (an element of order `n/2` generates an index-2 cyclic subgroup — the excluded case); both final certificates from WS2.5.
3. **Case `p > 3`** — the descent: `11(p+1)/14 ≤ p` numeral, the normality replay through WS3.1, Proposition 2.10 cancellation, induction hypothesis forcing `G/P` cyclic, Schur–Zassenhaus reassembly, endgame mirroring Theorem 3 step 5 but at the numerals `1/3 + 1/4 = 7/12 < 7/11`.

No step uses parity — do not introduce any. No induction principle cleverness beyond the printed architecture; the gt-brief-03/05 descent architectures are direct templates.

## Workstream 6. Attainment, the assembly, the freeze (own commits)

1. `hlm711_proposition2` — attainment, est. 50–100 lines: the multiplicativity chain `ψ(C_{2k} × C₂) = ψ(C_k)·ψ(C₂×C₂) = 7ψ(C_k)` (coprime split `C_{2k} ≅ C_k × C₂` at `k` odd — check the exact isomorphism shape the project's cyclic machinery wants) against `ψ(C_{4k}) = ψ(C₄)ψ(C_k) = 11ψ(C_k)`, ratio `7/11`. The `ψ(C₂×C₂) = 7` numeral from WS2.6. **Attainment only** — the statement is fixed in WS1; nothing about uniqueness or classification anywhere, in code or docstrings.
2. Corollary 4 — optional, zero marginal cost: odd order ⟹ `q ≥ 3` ⟹ `1/(q−1) ≤ 1/2`. Include or omit; it has no consumer. If included it is a remark-level lemma, not a registered statement.
3. **The payoff**: `thm9Statement_proved : Thm9Statement` — the `minFac` case split: `2 ∣ n` case rewrites through `hlmF_two` and applies `hlm711_theorem1`; odd case applies `thm9StatementOdd_proved` verbatim. Est. 30–80 lines of glue, gt-brief-04-shaped. Handle the `minFac n = 2 ⟺ 2 ∣ n` conversion for `n ≥ 2` exactly; non-cyclic gives `n ≥ 4` so no degenerate boundary exists.
4. The freeze: obligation-audit extension (the three new headlines + the `Thm9Statement` flip, empty premises everywhere — the core is unconditional), baseline regenerated deliberately with the commit message saying why; `FINGERPRINT_gtbrief07.txt` registered; every frozen series verifying unchanged piecewise; `ARCHITECTURE.md` module map + `docs/gt_dependencies.md` and `docs/gt_711_extraction.md` dated additive status notes — the extraction note marking its own gap list **discharged**; final `check.sh` green; commits in the established granularity; **tag `gt-brief-07` created locally at the final commit, not pushed**; master pushed through the penultimate commit per convention.

## Constraints and reporting

- **Frozen means frozen**: the `q = 3`/odd-order library is untouched; everything additive-alongside. `git diff` of frozen files empty at the end.
- Zero proof artifacts; standard axioms only for every endpoint (`[propext, Classical.choice, Quot.sound]` — audit all four endpoints, not just the headlines); **zero `set_option` overrides anywhere** — a resisting certificate is a stop-and-report.
- **No equality-classification leakage**: the `7/11` equality content in this brief is exactly the one attainment family. Any accidental strictness strengthening or extremal-classification machinery beyond Proposition 2 is out of scope and must be reported, not shipped silently.
- Honest line accounting in the report — the gt-brief-04/05 standard: per-file counts, priced-vs-actual per workstream, deviations named.
- The extraction is the specification of the mathematics. Where the printed paper and the extraction disagree, the extraction governs (it is the decompressed form); where the extraction is wrong beyond the already-corrected reconstruction, stop and report rather than patching silently.
- Report format per the established template: workstream correspondence table, deviations, honest accounting, freeze results, the axiom audits verbatim.
