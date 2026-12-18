# Brief 19: independent scoring results

Reviewer audit of commits `1e424fc`, `86ccfc0`, `03814e1`, `ea5bc7a`, `e55c821`
(tag `brief-19`, verified on origin), 2026-12-18. Scored against
`holdout/brief-19-expectations.md`.

## Verdict: full pass, well beyond prediction

`main_conditional_v3 : Thm31Statement → ∀ G, ResidualQ2Statement G` is proved
with no `sorry`. AAI (Amiri, Jafarian Amiri, Isaacs 2009) is proved in Lean in
its published strict form; HLM Theorem 9 is no longer needed. The only
remaining input is HLM Theorem 3.1, whose original statement the reviewer has
now read and checked against the encoding.

## Independent rebuild

Fresh checkout of `e55c821`, same pinned toolchain and mathlib as Brief 18:

- `lake build PsiQ2 PsiQ2.Blueprint`: success (3266 jobs).
- Axiom audit: all 80 audited declarations depend only on `propext`,
  `Classical.choice`, `Quot.sound`.
- `#check`: `main_conditional_v3 : Thm31Statement → ∀ G [Group G] [Fintype G], ResidualQ2Statement G`;
  `aai_strict : ¬IsCyclic H → psi H < psiC (card H)`;
  `aaiStatement_proved : AAIStatement`.
- `AAIStatement` and `ResidualQ2Statement` printed: unchanged.
- No changes to `Main.lean`, `Defs.lean`, `Cyclic.lean`, `Assembly.lean`,
  `Lemma24.lean`; new work only in `AAI.lean`, `Thm9.lean`.
- No forbidden tokens or `set_option` in any PsiQ2 file outside Blueprint.

## Theorem 3.1 source: read by the reviewer

Downloaded the open-access Salerno repository PDF
(iris.unisa.it, handle 11386/4734155) and extracted the text. Theorem 3.1 reads:
"Let G be a finite group and let p be the largest prime divisor of |G|. Suppose
that G contains a cyclic subgroup X of index p. Then G = P ⋊ K, where P is the
Sylow p-subgroup of G and K ≤ X. Moreover, one of the following holds: (1) G is
nilpotent, (2) P is cyclic, (3) G = (⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩, where K = ⟨y⟩,
P = ⟨a⟩ × ⟨b⟩, |a| = p^(n−1) for some n ≥ 2, |b| = p, (|y|, p) = 1, a^y = a and
b^y = b^r for some integer r which is not congruent to 1 modulo p."

This matches `docs/thm31_source.md` and the second reviewer's earlier quote.
`Thm31Statement` is weaker than the source (cyclic complement instead of
K ≤ X), so the encoding is safe. **The open dependency in the draft is
closed.**

The proof of Theorem 3.1 in the paper uses Burnside-type p-nilpotence for a
cyclic Sylow subgroup (Robinson 10.1.9), the classification of odd p-groups
with a cyclic subgroup of index p (Gorenstein 5.3.4) and Maschke's theorem.

## Holdout comparison

| Item | Predicted | Result |
|---|---|---|
| T1 AAI / Thm9 / Thm31 screens | no failures | 0 failures over 95,207 groups; 265,925 (G, x) pairs for Thm31; K ≤ ⟨x⟩ held in all pairs; case (iii) witnesses found in all 46 groups needing them |
| T2 H_Thm9 removed | done | done (`psiRatio_case3_sylow_le` for all α > 1, via antitonicity) |
| T3 AAI source found | ~40% | found: open MSc dissertation reproducing the proof (Marques, UnB 2020), clearly attributed |
| T3 AAI formalised | ~50% | **done**, strict form, no sorry |
| T4 Thm 3.1 source | ~25% | **found** (open repository copy) |

## Failure-mode checklist

| # | Failure mode | Finding |
|---|---|---|
| 1 | T1 restricted domain | no; all orders ≤ 500 plus odd ≤ 2000 |
| 2 | loose case (iii) check | no; explicit witness search per Lean clause |
| 3 | T2 only α = 2 | no; general α |
| 4 | existing theorems edited | no |
| 5 | AAI proof from memory | no; proof map cites dissertation pages 34–38, lists repackagings |
| 6 | T2/T3 despite T1 failure | no failures |
| 7 | posting / author contact | none reported |

## Status after Brief 19

- The residual q² theorem is proved in Lean conditional on one published
  theorem (HLM 2019, Thm 3.1), whose statement is verified against the source
  and screened on 265,925 cases.
- Side result: AAI 2009 (ψ(G) < ψ(C_n) for non-cyclic G) is formalised in Lean.
  As far as the reviewer knows it is not in mathlib.
- Still open: the equality case; formalising Theorem 3.1 (needs the p-group
  classification above, which is not in mathlib).
