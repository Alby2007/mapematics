# GT Track: Brief 03

Theorem A at `q = 3` — machine-checking `HlmTheoremAQ3Statement`

This is the second proof brief of the group-theory track and the one that closes the mission's honesty gap. gt-brief-01 extracted both dependencies of Corollary 2 into `docs/gt_dependencies.md`; gt-brief-02 machine-checked [4]'s second-maximal inequality at odd `q` as `thm9StatementOdd_proved`, the input [5]'s proof consumes at its opening step. This brief machine-checks **Theorem A part (1) of [5] at `q = 3`, both halves** — the `85/301` bound *with its equality classification* — after which every input Corollary 2 consumes is machine-checked. The extraction document remains the authoritative proof text: the line-by-line proof is `docs/gt_dependencies.md` §3.4.0, §3.4.1 (Proposition D at `q = 3`) and §3.4.3 (Proposition E at `q = 3`); the dependency inventory with honest project statuses is §3.5; the consumption typing §4.1; the reuse map §4.2; the costing §4.3; the elementary-attack verdicts §4.4; the gap list §4.5. This brief implements that extraction; it does not re-extract. The honesty frame is unchanged throughout.

## Step 0. Foundation verification and the gt-brief-02 tag push (own commit if anything must change)

1. `git status` clean. Master is expected to be one commit ahead of `origin/master`: the reviewer's gt-brief-02 paper-update commit (`f70da0c`, documentation only — the paper's markdown and regenerated docx). **Push master as the first action**, then verify `git ls-remote origin` agrees.
2. **Push the gt-brief-02 tag**: the review of gt-brief-02 has passed, so `git push origin gt-brief-02` — the workflow's tag-publication step. Confirm it points at `4431a44`.
3. `cd lean && bash PsiQ2/check.sh` — report `CHECK_EXIT`. Nothing should have drifted; if anything did, stop and report.

## T0. Housekeeping (own commit)

Commit `specs/gt-brief-03.md` unchanged. In the same commit, or its own small additive commit: **the AxiomAudit carry-over from the gt-brief-02 review** — add `#print axioms PsiQ2.thm9StatementOdd_proved` to `lean/PsiQ2/AxiomAudit.lean` alongside the other group-theory endpoints (`thm31Statement_proved`, `main_sharp` are the neighbouring entries). This is additive audit-inventory completion only; it changes nothing the audit proves.

## Workstream 1. The target registration (own commit)

Register the exact target, additively, in `General/Statements.lean` after `Thm9StatementOdd`. **The statement text is fixed verbatim** — deviation is a stop-and-report event:

```
def HlmTheoremAQ3Statement : Prop :=
  ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H →
    ¬ 2 ∣ Fintype.card H →
    (Fintype.card H).minFac = 3 →
    ¬ 9 ∣ Fintype.card H →
    psiRatio H ≤ 85 / 301 ∧
      (psiRatio H = 85 / 301 ↔ IsPrimePrimeExtremalAt 3 7 H)
```

Encoding notes, fixed by the extraction (§4.1) and not to be re-litigated: `IsPrimePrimeExtremalAt 3 7 H` unpacks to `H ≃* E.group × cyclicZMod m` with `E` a faithful `C₇ ⋊ C₃` configuration and `m.Coprime (3 * 7)` — for the odd `m` at hand exactly the paper's `(m₁, 42) = 1`; `minFac = 3` with `¬ 9 ∣ card` is the exact-division hypothesis `n = 3m`, `(m, 3) = 1`; non-cyclicity (not non-nilpotence) is the theorem's own hypothesis. The docstring follows the file's idiom: Theorem A part (1) of arXiv:1905.12291 at `q = 3`, both halves; part (2), Corollaries B/C, and the `q > 3` material are not part of the statement; exact division is load-bearing and its failure at `9 ∣ n` is the subject of the project's own Theorem 1.

## Workstream 2. The certificate layer (own commits)

Same discipline as gt-brief-02: the arithmetic goes first, before any group theory depends on it. All algebra is displayed in the extraction.

1. `hlmF_five_lt_85_301` — the numeral certificate `121/521 < 85/301`, one-line `norm_num`. Named exactly thus per §4.5.
2. `gq3_at_seven` — `g₃(7) = 85/301` in project notation, where `g₃` is the Lemma-2.5 function of §3.2; and `gq3_antitone` — the `g₃(p₂) ≤ g₃(7)` comparison at variable integer `p₂ ≥ 7`, the one genuine monotonicity-shaped certificate of the brief: a rational inequality in one variable, elementary. The extraction's §3.2 carries the exact definition of `g_q`; §4.4 item 3 records that no calculus is needed.
3. **The ratio-monotonicity certificates of §3.5 row 11** — the equality-propagation heart of Lemma 2.5: `λ(p) ≤ λ(p^α)` for `λ(k) = ψ(C_k)/k`, strict for `α > 1`. The extraction displays the exact algebra: `psiC(p^α)/p^α ≥ psiC(p)/p` cross-multiplies to `p(p^{2α+1}+1) ≥ p^α(p³+1)`, difference factoring as `p(p^{α−1}−1)(p^{α+2}−1)`, non-negative for `α ≥ 1` and strictly positive for `α > 1`. Build the non-strict and strict forms as separate named lemmas on the machine-checked `psiC_prime_pow` closed form — the strict form is what equality propagation consumes.

## Workstream 3. The `hlm_lemma25` package (own commits)

The quantitative heart of the brief (§4.5): for `G = P ⋊ ⟨y⟩` with `P` a nontrivial cyclic `p`-subgroup, coprime complement, `q` the smallest prime divisor of `|⟨y⟩|` — `psiRatio G ≤ g_q(p)` in project notation, **with the equality propagation** (`psiRatio G = g_q(p) → |P| = p`). The assembly reuses the two machine-checked pieces — the exact semidirect identity `psi_eq_of_isComplement_and_fixedPointFree` (`General/CoprimeActions.lean`) and the cyclic divisor drop `psiC_div_le_inv_quad_of_prime_dvd_div` (`General/CyclicPrimeDrop.lean`) — plus the Workstream-2 certificates. Follow the extraction's Lemma-2.5 text (§3.2) line by line. This is the mission's first-order obligation; price it accordingly and do not compress the equality propagation — it is exactly the project's most consistently expensive pattern, and every intermediate inequality must be audited for strictness.

## Workstream 4. The structural glue (own commits)

1. `burnside_smallest_prime_exact` — the opening decomposition (§3.4.0): for `G` of odd order with smallest prime divisor `q` exactly dividing `|G|`, a normal `q`-complement exists and `G = M ⋊ C_q`. mathlib's `MonoidHom.ker_transferSylow_isComplement'` is already in use in the project (`General/NonNormalSylow.lean`); what remains is the smallest-prime normaliser-centraliser argument: `N_G(C)/C_G(C)` embeds in `Aut(C_q) ≅ C_{q−1}`, and no prime `< q` divides `|G|`, so the action is trivial.
2. `sylow_minFac_nonnormal_forces_coprime_action` — the complement-normalisation chain, exactly as displayed at formalisation grade in §3.4.1 (D3.3): the order-3 subgroup `D` of the cyclic complement centralising `P` forces `D ⊴ G` (normaliser generation from the complement decomposition), hence — the Sylow 3-subgroups having prime order by exact division — `C = D ⊴ G`, contradiction. **Do not compress this**: the first version of the extraction did, and it was a review-blocking defect. The chain is elementary but multi-step, and each step is named in the extraction.
3. `three_dvd_autCard_of_fpf_action` — the modular deduction: a fixed-point-free order-3 action on `C_{p₂^a}` gives `3 ∣ p₂ − 1`. The project carries the units-as-automorphisms bridge (`zmodUnitMulAut`, `orderOf_zmodUnitMulAut`, `exists_zmod_unit_orderOf_eq_of_prime_dvd_pred` in `Parametric/ExtremalConstruction.lean`) for prime `p`; the prime-power case needs the same construction over `ZMod (p₂^a)` — generality adaptation, not new machinery, with the honest friction that `ZMod (p^a)` is not a field for `a ≥ 2` (§4.4 item 2).

## Workstream 5. Proposition D at `q = 3` (own commits)

The inequality half, `hlm_propD_q3`, following §3.4.1 line by line. The induction runs on `|G|` within the exact-division class — note carefully: the quotient `G/P` inherits exact divisibility, which is what keeps the induction inside the theorem's class; this is one of the two load-bearing uses of `3 ∤ m` and the packaging must make it visible. Step correspondence, all extracted:

- **D3.1** (direct-product exclusion): consumes `thm9StatementOdd_proved` at `M` — the coupling input, machine-checked since gt-brief-02 — with `hlmF_le_121_521` for the descent to `f(5)` and `hlmF_five_lt_85_301` closing.
- **D3.2**: T1 + averaging — machine-checked family, as in gt-brief-02.
- **D3.3**: the normal-Sylow branch — descent, induction, the Workstream-4 chain, the modular deduction `p₂ ≡ 1 (mod 3)` forcing `p₂ ≥ 7`, and `hlm_lemma25` closing through `gq3_antitone` at `g₃(7) = 85/301`.
- **D3.4**: the prime-index branch — T4 trichotomy (`thm31Statement_proved`), T5 strictness (`lemma24Statement_proved`), and the exceptional-case `f`-instance **`psiRatio_case3_sylow_le_hlmF`, already machine-checked**: this branch needs nothing new. Do not re-prove it.

## Workstream 6. Proposition E at `q = 3` (own commits)

The equality classification, `hlm_propE_q3`, following §3.4.3 line by line. This is the expensive half — equality classifications consistently are. Key structure, all extracted:

- **E3.0**: the extremal group attains `85/301` — the machine-checked parametric formula `psiRatio_group_formula` (`Parametric/PrimePrimeExtremal.lean`) instantiated numerically at `ell = 3, p = 7` (certificate work on the general formula, exactly as the extraction's row 18 records) plus the fixed-point-free coset order count.
- **E3.1–E3.4**: the equality-constrained rerun of the D-branch arguments with every inequality audited for strictness; the induction for the equality half runs the whole argument with weak inequalities — the paper does exactly this explicitly, so no compression is available (friction (ii) of §4.3).
- The final form: `G ≅ C_{5^c} × (C₇ ⋊ C₃)` with `(5^c, 42) = 1` — `extremal_split_cyclic_complement` of §4.5: the splitting of the cyclic complement into its 3-part acting faithfully and its 5-part acting trivially, reusing the machine-checked dichotomy `mulAut_trivial_or_fixedPointFree` and the extremal uniqueness machinery `semidirect_primePrime_unique_of_cyclic`; `Aut(C₇) ≅ C₆` excluding 5-actions is elementary glue on mathlib's `(ZMod 7)ˣ` cardinality.

## Workstream 7. Final assembly and freeze (own commits)

`theorem hlmTheoremAQ3Statement_proved : HlmTheoremAQ3Statement` — unconditional, empty premises, standard axioms only, docstring stating plainly: unconditional, Theorem A part (1) of [5] at `q = 3`, both halves, the exact-division scoping, the source attribution. Then:

1. `#print axioms hlmTheoremAQ3Statement_proved` shows exactly `[propext, Classical.choice, Quot.sound]`. Add it to `AxiomAudit.lean` in the same pass.
2. **Fingerprint registration**: `lean/PsiQ2/FINGERPRINT_gtbrief03.txt` at the final commit, with its `check.sh` extended-series line. Every previously frozen fingerprint verifies unchanged piecewise — additive only.
3. **Obligation audit**: extend the chain — `Audit/ObligationAuditGt03.lean` importing `ObligationAuditGt02`, headline `hlmTheoremAQ3Statement_proved` concluding `HlmTheoremAQ3Statement` with empty premises; update `scripts/obligation_audit.lean`; regenerate `PsiQ2/OBLIGATIONS_baseline.txt` deliberately and say why in the commit message.
4. **Documentation**: `ARCHITECTURE.md` module map; `docs/gt_dependencies.md` gains a short dated additive status note recording that gt-brief-03 discharged its gap list, with the tag reference.
5. Full `check.sh`; report `CHECK_EXIT`.
6. Push master and create tag `gt-brief-03` locally. **Do not push the tag** until the reviewer asks.

## Constraints

- The frozen-statement contract: every declaration in every existing fingerprint file keeps its exact name, type, and value. Add additively. `check.sh` green at every commit; no proof artifacts anywhere outside the unimported Blueprint; standard axioms only.
- The fossilization rule: no edit to any sieve-track file.
- The extraction is the proof text: follow §3.4.0/§3.4.1/§3.4.3 line by line. Where Lean must uncompress a step the paper compresses, record it in the report.
- **Scope discipline — the hard gates**:
  - **Exact division is load-bearing.** The theorem is false without it — `9 ∣ n` is the project's own Theorem-1 territory with the larger bound `679/2623`. A proof that does not genuinely consume `¬ 9 ∣ Fintype.card H` has proved too much and is wrong somewhere: the two load-bearing uses are the opening Burnside decomposition and the quotient inheritance inside the induction. If either use disappears in the formalisation, stop and report.
  - The `q > 3` material is orphaned: no Bertrand, no Proposition 2.2, nothing of §3.4.2/§3.4.4 — do not build any of it.
  - Theorem A part (2), Corollaries B/C — not part of the target, never consumed.
  - No monotonicity theorem for `hlmF` — the deliberate omission of §4.5 stands: every `f`-comparison on the mission-critical path is covered by `hlmF_le_121_521`.
  - The equality classification of [4] (Proposition 7) stays orphaned — the equality branch of Proposition E at `q = 3` never uses it (§3.4.3 displays exactly what it uses instead).
- Small green commits. Nothing pushed except the Step-0 pushes and the final master push.
- Literature claims cite exact pages of the opened sources in `tmp/` — the extraction carries the page positions.

## Out of scope

- The assembly of Corollary 2 itself — the next brief, now fully scoped: every input is machine-checked once this brief lands.
- The `q > 3` half of Theorem A, part (2), Corollaries B/C.
- The expository-completion front (proof sketches to full proofs) — the parallel mission thread, scoped separately.
- The paper — paper updates are reviewer-side.

## Report

Per workstream: the Step-0 verification including both pushes; the exact final statement and its axiom audit; the step-by-step correspondence table (extraction → Lean); the honest reuse-versus-glue accounting against §4.2 — in particular whether the induction packaging and the equality propagation cost what §4.3 predicted; the complement-normalisation chain and the modular deduction honestly (these are the two pieces the review process added or sharpened — report what they actually cost); the line count against the 1300–2200 pricing; stalls, deviations, stop-and-report events; freeze results — fingerprint and obligation registrations, `CHECK_EXIT`, commit hashes.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
- No secrets in commits.
