# Brief 22: independent scoring results

Reviewer audit of commits `120ab1a` … `c4ae21a` (tag `brief-22`, verified on
origin; `brief-21` still at `e7d137e`; history linear), 2026-12-19. Scored
against `holdout/brief-22-expectations.md`.

## Verdict: full pass, including the stretch. Two specification issues found (one is the reviewer's own wording).

## Independent checks

- Fresh build of `c4ae21a`: `lake build PsiQ2 PsiQ2.Blueprint` success
  (4732 jobs). No forbidden tokens or `set_option` outside Blueprint.
- `#check`: `parametric_bound : Q2Hypotheses q c → ∀ G, ResidualQ2ParamStatement q c G`;
  `q3_hypotheses : Q2Hypotheses 3 (679/2623)`;
  `cyclicPrimePower_equality_iff_at : Q2EqualityHypotheses q p c → … → (psiRatio G = c ↔ IsCyclicPrimePowerExtremalAt q p G)`;
  `main`, `main_sharp` exactly as at brief-21. Axioms: standard three for all.
- `main` is genuinely the instance: `Q3/Main.lean` proves it as
  `parametric_bound q3_hypotheses G …`; `equality_iff` is a short instance of
  the parametric classification.
- **Fingerprint gap checked independently.** `fingerprint.sh` records types
  only, so a definition's *body* could change unnoticed (for example
  `AAIStatement : Prop`). The reviewer compared the source text of all 42
  definitions/structures present at brief-21 with brief-22: none changed,
  none missing.
- Fingerprint baseline committed (`54bc41a`) before the reorganisation
  (`a391dad`). Correct order.
- `Q2Hypotheses` fields are purely numerical. `Q2EqualityHypotheses` fields
  are purely numerical and none restates the conclusion.

## Holdout comparison

| Item | Predicted | Result |
|---|---|---|
| T1 fingerprint | done | done (types only; see gap above) |
| T2 reorganisation | done | done; ARCHITECTURE.md; compat shims |
| T3 parametric_bound + main as instance | ~70% | done |
| T3 extremal formula C_p ⋊ C_{q²} | ~75% | done |
| T4 equality tools | ~60% | done, incl. general uniqueness |
| T5 parametric equality | ~25% | **done** |
| T6 GeneralQ defs | done | done (see issue 2) |

## Issues

1. **`case3` is stronger than the proof needs.** The field requires
   `hlmF r ≤ c` for every prime r > q. The proof only reaches case (iii) when
   some prime ℓ ≥ q divides r − 1 (y acts nontrivially on ⟨b⟩), which forces
   r ≥ 2q + 1. Sound for q = 3, but it blocks every other q: for q = 5 and
   c = B(5) ≈ 0.1354 the field fails at r = 7 (hlmF 7 ≈ 0.160), although case
   (iii) cannot occur at r = 7. Fix: add the ℓ-condition (derivable in case
   (iii)) in a v2 bundle.
2. **`GeneralQConjecture` includes ℓ = q in the faithful family.** The brief
   said "ℓ ≥ q"; it should have said ℓ > q. With ℓ = q the C_{q²} factor is not
   coprime to C_p ⋊ C_q, so `sgConfigValue q p` is not a group's ψ′ in scope,
   and at q = 3 the encoded maximum becomes 85/301 instead of 679/2623. The
   definition is harmless (nothing uses it) but mis-specified. Reviewer error.

## Consequence of issue 1 (reviewer calculation)

With the ℓ-condition, `Q2Hypotheses q B(q)` and `Q2EqualityHypotheses q (2q+1) B(q)`
appear to hold for **every Sophie Germain prime q** (q and 2q + 1 prime):
r ≡ 1 mod ℓ with ℓ ≥ q forces r ≥ 2q + 1 = p, so u ≤ u(p) and hlmF r ≤ hlmF p < u(p) < B(q);
z ≤ ψ(q)/ψ(q²) holds for every q; and step1 needs 2qB(q) > (q+3)/(q+2), which
holds asymptotically and was checked exactly for all 82 Sophie Germain primes
below 3000. This would give the sharp bound and equality classification
(C_{2q+1} ⋊ C_{q²}) × C_m for all such q at once.
