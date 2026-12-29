# GT Track: Brief 05

Theorem A part (2) at `q > 3`, the inequality half — plus the inequality content of Corollary B

This is the first brief **beyond the honesty-gap front**: the mission's corollary is closed, and the track now formalizes outward into [5]'s remaining mathematics — Tier 1 of the post-mission inventory, chosen because it is self-contained: everything it needs is either machine-checked, already extracted line-by-line in `docs/gt_dependencies.md` (§3.4.2 Proposition D at `q > 3`, §3.2 Proposition 2.2, Lemma 2.1), or elementary certificate work. The extraction is the proof text and is not re-litigated.

**Scope, fixed precisely:**

- **IN**: Proposition D at `q > 3` — the inequality half of Theorem A part (2): `psiRatio H ≤ hlmF p` for `p` the smallest prime above `q`. **IN**: the inequality content of Corollary B — the uniform numerals `85/301` at `q = 3` and `337/2101` at `q > 3`.
- **OUT, explicitly forbidden**: every equality classification at `q > 3` — Proposition E at `q > 3`, Theorem A part (2)'s equality half, **and the equality cases of Corollary B** (the reviewer opened the source PDF: Corollary B's part-(2) equality case consumes Proposition E at `q > 3` directly, which is Tier-2 material through Proposition 7 of [4] and two further papers). Also out: Proposition 7 of [4], the `7/11` theorem, Corollary C, the `q = 2` case of anything. Do not register any statement whose future Tier-2 completion would need the same name — the registrations below are deliberately named as inequality-content statements.

## Step 0. Foundation verification and the gt-brief-04 tag push (own commit if anything must change)

1. `git status` clean. Master is expected to be one commit ahead of `origin/master`: the reviewer's gt-brief-04 paper-update commit (`de1e68e`, documentation only). **Push master as the first action**, then verify `git ls-remote origin` agrees.
2. **Push the gt-brief-04 tag**: `git push origin gt-brief-04`; confirm it points at `bfcabce`.
3. `cd lean && bash PsiQ2/check.sh` — report `CHECK_EXIT`. If anything drifted, stop and report.

## T0. Housekeeping (own commit)

Commit `specs/gt-brief-05.md` unchanged. No carry-overs this time: the audit inventory is complete and the library is override-free as of gt-brief-04.

## Workstream 1. `nextPrime` and the target registrations (own commits)

**The `nextPrime` API comes first, and it is an anti-gaming contract.** mathlib has no next-prime function. Define `Nat.nextPrime (q : ℕ) : ℕ` (e.g. via `Nat.find` on the infinitude of primes) in a small arithmetic module the statement registry can import, together with its three anchoring characterization lemmas:

```
theorem Nat.nextPrime_prime (q : ℕ) : (q.nextPrime).Prime
theorem Nat.lt_nextPrime (q : ℕ) : q < q.nextPrime
theorem Nat.nextPrime_le_of_prime_lt {q r : ℕ} (hr : r.Prime) (hqr : q < r) :
  q.nextPrime ≤ r
```

These three are the faithfulness anchor: with them machine-checked, the definition cannot be gamed, and the reviewer will probe exactly this. Then register the two targets, additively, in `General/Statements.lean` after `HlmCorollary2Statement`. **The statement texts are fixed verbatim** — deviation is a stop-and-report event:

```
def HlmTheoremAQGt3IneqStatement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    ¬ 2 ∣ Fintype.card H →
    3 < (Fintype.card H).minFac →
    ¬ (Fintype.card H).minFac ^ 2 ∣ Fintype.card H →
    psiRatio H ≤ hlmF ((Fintype.card H).minFac.nextPrime : ℚ)

def HlmCorollaryBIneqStatement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    ¬ 2 ∣ Fintype.card H →
    ¬ (Fintype.card H).minFac ^ 2 ∣ Fintype.card H →
    ((Fintype.card H).minFac = 3 → psiRatio H ≤ 85 / 301) ∧
      (3 < (Fintype.card H).minFac → psiRatio H ≤ 337 / 2101)
```

Encoding notes, fixed and not to be re-litigated: `n = qm` with `(m, q) = 1` is exact division `¬ minFac² ∣ card`, uniform in `q` as in the paper's setup; `hlmF` is the project's encoding of the paper's `f`; the docstrings state plainly that these are the **inequality content only** — Theorem A part (2)'s equality half and Corollary B's equality characterizations are excluded as Tier-2 material, with Corollary B part (1)'s equality case already machine-checked as the equality half of `HlmTheoremAQ3Statement`.

## Workstream 2. The certificate layer (own commits)

Same discipline as gt-brief-02/03: arithmetic before any group theory depends on it. This brief's certificates are genuinely variable-`q`, and two of them are the predicted cost center. In order of increasing friction:

1. **`hlmF_seven`** — `hlmF 7 = 337/2101`, a numeral certificate.
2. **The `f`-monotonicity certificates** — the item deliberately deferred since gt-brief-02 because nothing mission-critical consumed it. It is consumed here in two genuinely variable shapes: `f(p₂) ≤ f(p)` at variable primes `p₂ ≥ p` (Dq.4, the exceptional branch), and `f(p) ≤ f(7)` at variable primes `p ≥ 7` (Corollary B). The paper's proof is the derivative computation displayed in the extraction (Lemma 2.1: `f′(x) = −x·h(x)/(...)²` with `h(x) = x⁵−4x³+8x²−7x+2 > 0`); no calculus is available or needed — the finite-arithmetic form is the integer comparison `hlmF b ≤ hlmF a` for naturals `2 ≤ a ≤ b`, for which the stepwise shape `hlmF (n+1) ≤ hlmF n` plus telescoping induction is the suggested attack. Price this honestly; the cross-multiplied algebra is degree-9 and will need guided factorization, exactly the brief-02/03 certificate species but larger.
3. **The `g_q` monotonicity certificates at variable `q`**: `g_q(x)` decreasing in `x` for `x ≥ 2` — again genuinely variable in both arguments now (the brief-03 certificates were the `q = 3` instances only). The extraction displays the derivative; the needed shape is `g_q(p₂) ≤ g_q(2q+1)` for `p₂ ≥ 2q+1` — see item 4 for why `2q+1` is the right anchor.
4. **Proposition 2.2(2) — the Bertrand-fed pivot, and this brief's flagship friction item.** Read the paper's proof (extraction §3.2) carefully: `q₁ ≥ 2q+1` because `q` odd and `p₂ ≡ 1 (mod q)` force `q ∣ p₂ − 1` with `p₂ − 1` even, so `(p₂−1)/q` is even, whence `p₂ ≥ 2q+1` — **note `2q+1` is a numeral argument to the rational function `g_q`, no primality or existence of `q₁` is ever needed, and none may be introduced** (this encoding decision is fixed: it avoids a Dirichlet-shaped definitional problem entirely). Then `g_q(p₂) ≤ g_q(2q+1) < f(2q−3) ≤ f(p)`. The final comparison unrolls — the paper displays it — to a polynomial inequality true for `q > 3`.

   **The friction the implementer must resolve first, before anything depends on it**: the paper asserts `p ≤ 2q − 3` flatly "by Bertrand's conjecture". The reviewer verified this strength is *load-bearing, not cosmetic*: at `q = 5` the comparison `g₅(11) ≈ 0.1420 < f(x)` **fails** for `x = 8` (`≈ 0.1387`) and for `x = 9` (`≈ 0.1221`), so `p ≤ 2q − 2` or `p ≤ 2q − 1` are genuinely insufficient; and the bound is exactly tight at `q = 5` (`p = 7 = 2q−3`) and `q = 7` (`p = 11 = 2q−3`). mathlib's Bertrand (`Nat.exists_prime_lt_and_le_two_mul`, per the extraction) yields a prime in `(q, 2q)`, and parity excludes `2q` and `2q−2` but **not** `2q−1` — the reviewer does not know an elementary derivation of the needed strengthening and did not find one in an hour of analysis. The implementer's options, in order of preference: (a) find the elementary derivation the paper's audience is expected to know — strengthenings of Bertrand of exactly this shape are classical (primes in shortened intervals); (b) bypass it structurally: verify the small cases `q ∈ {5, 7, 11, 13}` by explicit numeral computation (finite, `norm_num`/`decide`-grade) and reprove the polynomial comparison at the weaker Bertrand strength for `q ≥ 17` — whether the algebra margin at large `q` accommodates the weaker strength is a computation the implementer must actually do, not assume; (c) if neither yields, **stop and report** — this is exactly what the mechanism is for, and a proof that silently assumes the flat assertion is the worst outcome.

## Workstream 3. The structural glue at variable `q` (own commits)

The brief-03 glue is `q = 3`-specialized in exactly the places the extraction marks *mutatis mutandis*. Generalize — as new variable-`q` lemmas alongside (do not touch the frozen `q = 3` declarations):

1. The complement-normalisation chain at variable `q`: the order-`q` subgroup of the cyclic complement centralizing `P` forces `D ⊴ G`; at exact division (`¬ q² ∣ card`) `D` is itself a Sylow `q`-subgroup, normal Sylow is unique, contradiction — the `sylow_minFac_nonnormal_forces_coprime_action` chain of `HLMStructuralGlue.lean` re-proved at general smallest prime `q`. The machinery is all present; the work is the generalization.
2. The modular deduction at variable `q`: a fixed-point-free order-`q` action on `C_{p₂^a}` gives `q ∣ p₂ − 1` — the `ZMod (p₂^a)` units machinery of `hlm_modular_deduction` generalized.
3. The quotient exact-division inheritance at variable `q` — the `hlm_q3_quotient_shape` analog: the quotient inherits oddness, smallest prime divisor `q`, and exact division, keeping the induction inside the theorem's class. This is one of the two load-bearing uses of exact division and the packaging must make it visible, exactly as in brief-03.

What does **not** need generalizing (verified by the reviewer): `burnside_smallest_prime_exact` is already variable-`q`; `hlm_lemma25` is already variable-`q` (`hq3 : 3 ≤ q`); `hlmGQ` is a two-variable function; `thm9StatementOdd_proved` covers every odd `q`.

## Workstream 4. Proposition D at `q > 3` (own commits)

`hlm_propD_qgt3`, following extraction §3.4.2 line by line — the strict-contradiction induction on `|G|` within the exact-division class, architecturally parallel to brief-03's Proposition D. Step correspondence, all extracted:

- **Dq.1** (direct-product exclusion): `ψ(G)/ψ(|G|) = ψ(M)/ψ(|M|)`; `M` non-cyclic with smallest prime divisor `q₂ ≥ p`; `thm9StatementOdd_proved` gives `≤ f(q₂)`, and the Workstream-2 `f`-monotonicity descends `f(q₂) ≤ f(p)` — note carefully: at `q = 3` this step collapsed onto numerals; here it is a genuinely variable comparison and the monotonicity is load-bearing.
- **Dq.2**: T1 averaging with the paper's harmless weakening, the Bertrand-bound index estimate `[G : ⟨x⟩] < 2p₂` — the extraction displays the exact chain (`p ≤ 2q − 2` suffices *here*; the tight `2q − 3` strength is needed only in Proposition 2.2 itself).
- **Dq.3** (the normal-Sylow branch): descent, induction, the Workstream-3 chain and modular deduction forcing `p₂ ≡ 1 (mod q)`, `hlm_lemma25` closing through `g_q(p₂) ≤ g_q(2q+1) < f(2q−3) ≤ f(p)` — the full Proposition-2.2 chain of Workstream 2.
- **Dq.4** (the prime-index branch): T4 trichotomy (`thm31Statement_proved`), T5 strictness (`lemma24Statement_proved`), and the exceptional instance `psiRatio_case3_sylow_le_hlmF` — **already machine-checked, do not re-prove** — closing through `f(p₂) ≤ f(p)` by the variable monotonicity.

## Workstream 5. Corollary B, the inequality content (own commits)

`hlmCorollaryBIneqStatement_proved` — small assembly, no new machinery: the `minFac = 3` case is `hlmTheoremAQ3Statement_proved`'s inequality half directly; the `3 < minFac` case is Workstream 4's `hlm_propD_qgt3` descended through `f(p) ≤ f(7) = 337/2101` (`p ≥ 7` since `q ≥ 5`, the Workstream-2 monotonicity, and `hlmF_seven`). If this assembly exceeds 150 lines something has gone wrong — report the shape honestly rather than padding.

## Workstream 6. Freeze (own commits)

1. `#print axioms` on both endpoint theorems must show exactly `[propext, Classical.choice, Quot.sound]`; add both to `AxiomAudit.lean` in the same pass.
2. **Fingerprint registration**: `lean/PsiQ2/FINGERPRINT_gtbrief05.txt` at the final commit, with its `check.sh` extended-series line. Every previously frozen fingerprint verifies unchanged piecewise — additive only.
3. **Obligation audit**: extend the chain — `Audit/ObligationAuditGt05.lean` importing `ObligationAuditGt04`, both headlines with empty premises; update `scripts/obligation_audit.lean`; regenerate `PsiQ2/OBLIGATIONS_baseline.txt` deliberately and say why in the commit message.
4. **Documentation**: `ARCHITECTURE.md` module map; `docs/gt_dependencies.md` gains a short dated additive status note — the honesty frame applies here too: the note must say precisely what was proved (inequality content) and what was not (everything equality at `q > 3`).
5. Full `check.sh`; report `CHECK_EXIT`.
6. Push master and create tag `gt-brief-05` locally. **Do not push the tag** until the reviewer asks.

## Constraints

- The frozen-statement contract: every declaration in every existing fingerprint file keeps its exact name, type, and value. Add additively. `check.sh` green at every commit; no proof artifacts anywhere outside the unimported Blueprint; standard axioms only; no `set_option` overrides anywhere — the library is override-free again as of gt-brief-04 and stays that way.
- **The equality exclusion is absolute**: any equality classification at `q > 3` — however cheap it looks mid-brief, and however tempting the Eq.x branches become once the Dq.x machinery exists — is scope violation. The reason is structural, not aesthetic: the equality material genuinely depends on Proposition 7 of [4], which depends on two unextracted papers, and a partial equality result here would burn the statement names the Tier-2 completion needs.
- Honest line accounting in the report, exactly as gt-brief-04 modeled it. Estimated size: 1000–1800 lines, dominated by the variable-`q` certificate layer and the glue generalization — the reviewer's honest uncertainty is concentrated in the `f`-monotonicity algebra and the Bertrand-strength resolution.
- All documentation updates additive. Report format as before: workstream correspondence, deviations with justification, honest accounting, freeze results — and for this brief specifically, a full account of how the Bertrand-strength friction was resolved, because the reviewer could not resolve it in advance.
