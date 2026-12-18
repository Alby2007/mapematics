# Math Atlas: Brief 19

**Dependency programme, part 1: screen the inputs, remove H_Thm9, prepare AAI**

## Context

`PsiQ2.main_conditional` (Brief 18) is proved conditionally on three published
inputs: `H_AAI`, `H_Thm9`, `H_Thm31`. From here on, the work is to discharge
those inputs one by one. Rules for the whole programme:

- Each input gets its own file, recording the exact published statement and
  hypotheses, with the source quoted in the docstring.
- Never weaken a published statement to make Lean easier. Where the source has
  a stronger conclusion, prove that stronger form and derive the encoded
  `…Statement` from it, where practical.
- Never edit or delete an existing proved theorem. New, stronger results get
  new names (`main_conditional_v2`, …).

## T0. Housekeeping (first, own commit)

Commit unchanged: `review/independent_scoring/brief-18-scoring-results.md`,
`conjecture/proof_q2_case_draft.md`, `specs/math-atlas-brief-19.md`.

## T1. Vacuity screen of the encoded inputs (before any formalisation)

If an encoded `…Statement` is false for some group, it can never be proved and
`main_conditional` is vacuous. Test each one computationally (GAP, exact
arithmetic) on **every group in the library of order ≤ 500, all orders, even
ones included**, and on all odd-order groups up to 2000:

- **AAIStatement**: ψ(H) ≤ ψ(C_|H|). Also record whether ψ(H) < ψ(C_|H|) for
  every non-cyclic H (the published strict form).
- **Thm9Statement**: for every non-cyclic H, ψ′(H) ≤ f(minFac |H|).
- **Thm31Statement**, exactly as encoded in `Main.lean`: for every group G and
  every x with [G:⟨x⟩] = r = largest prime divisor of |G|, there exist a
  Sylow r-subgroup P and a subgroup F with P normal, F a complement of P,
  F cyclic, and (P cyclic, or G nilpotent, or `PrimeIndexCase3 r P F`). For
  `PrimeIndexCase3`, search explicitly for a, b, y, α, k satisfying every
  clause of the Lean definition. Also record, separately, whether a complement
  K ≤ ⟨x⟩ always exists (the source's stronger form).

Deliverables: `data/verify_19/` (one CSV per statement plus a summary JSON)
with counts of groups and of (G, x) pairs tested, and **every failure in
full**. If any encoded statement fails, stop after T1 and report. Do not start
T2 or T3.

## T2. Remove H_Thm9

`H_Thm9` is used exactly once (`false_of_primeIndexCase3`), applied to the
Sylow subgroup P in case (iii), where P = ⟨a⟩ × ⟨b⟩ with o(a) = r^(α−1),
α > 1, o(b) = r. `psi_zpower_pair_eq_hlm` (Brief 18) already gives
ψ(P) = (r−1)² + r·ψ(⟨a⟩). Therefore:

1. Prove `psiRatio_case3_sylow_le`: in that setting, with r prime and r ≥ 5,
   `psi P / psiC (r^α) ≤ 121/521`. (For α = 2 the ratio is exactly
   (r⁴+r³−r²+1)/(r⁵+1) = `hlmF r`, and it does not increase with α; prove
   whatever form is cleanest, but prove it for every α > 1.)
2. Prove `false_of_primeIndexCase3_v2` with the same conclusion as
   `false_of_primeIndexCase3` but **no `H_Thm9` argument**.
3. Prove
   ```
   theorem main_conditional_v2
       (H_AAI : AAIStatement.{u}) (H_Thm31 : Thm31Statement.{u})
       (G : Type u) [Group G] [Fintype G] : ResidualQ2Statement G
   ```
   reusing the Brief 18 assembly. Leave `main_conditional` and
   `main_conditional_with_lemma24` untouched.
4. Keep `Thm9Statement` defined (it documents the published theorem) and note
   in `DEPENDENCIES.md` that it is no longer an input.

## T3. AAI: source and plan (formalise only if the source is in hand)

The published theorem (Amiri, Jafarian Amiri, Isaacs, *Sums of element orders
in finite groups*, Comm. Algebra 37 (2009) 2978–2980) is: if G is non-cyclic
of order n then ψ(G) < ψ(C_n). This is stronger than `AAIStatement`.

1. Look for an openly accessible text of the proof: the paper itself, or a
   faithful reproduction in a later arXiv paper or thesis. Record exactly where
   it came from. Do not reconstruct a proof from memory and attribute it to
   AAI.
2. If found: write `PsiQ2/AAI.lean` with
   `aai_strict : ¬ IsCyclic G → psi G < psiC (Fintype.card G)` and
   `aaiStatement_proved : AAIStatement` derived from it, following the source
   proof step by step, and a short `docs/aai_proof_map.md` mapping source
   steps to Lean lemmas. If it closes, add `main_conditional_v3 (H_Thm31)`.
3. If not found, or if it does not close: stop, and report what was found and
   which source steps are missing in Lean. `sorry` is allowed only in
   `Blueprint.lean` and only inside named AAI lemmas.

## T4. Theorem 3.1: source only

Do not formalise anything for Theorem 3.1 in this brief. Look for an openly
accessible text of HLM, *Sums of element orders in groups of order 2m with m
odd*, Comm. Algebra 47(5) (2019) 2035–2048, Theorem 3.1. If found, quote the
exact statement in `docs/thm31_source.md` and list every difference from
`Thm31Statement`. If not found, say so.

## Integrity rules (unchanged)

`check.sh` must pass; axiom audit clean for every theorem called proved; add
all new theorems to `AxiomAudit.lean`; conditional results are "proved
conditionally on …"; nothing is called new, novel or a discovery.

## Report

T0 commit; T1 counts and failures; T2 status; T3 source found or not, and
status; T4 source found or not; full axiom audit; commit hashes; tag
`brief-19` on the final pushed commit.

## Rules (unchanged)

- Never rebase, squash, amend or force-push anything already pushed. Never move
  a pushed tag.
- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`,
  `apk_`).
- No mathlib PRs, Zulip posts, emails to authors, or other posting. Alby
  decides and posts.
