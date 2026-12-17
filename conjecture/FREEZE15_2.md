# Brief 15 — freeze 2: the threshold atlas definitions

Frozen before any threshold is computed. Hash recorded in docs/decisions.md.

## Normalised invariants (exact rationals, derived from frozen Brief 14 columns)

ψ(C_n) := Σ_{d|n} φ(d)·d exactly; τ(n) := number of divisors of n;
nr_subgroups(C_n) = τ(n) exactly.

| invariant | definition |
|---|---|
| cp | k / n |
| psi_ratio | ψ(G) / ψ(C_n) |
| cyc_ratio | nr_cyclic_subgroups / τ(n) |
| subs_ratio | nr_subgroups / τ(n) |
| orders_ratio | nr_element_orders / τ(n) |
| z_ratio | z / n |
| ab_ratio | abelianization / n |
| inv_ratio | nr_involutions / (n − 1), NA for n = 1 |
| nsub_ratio | nr_normal_subgroups / nr_subgroups |

All NA-handling: any NA input makes the ratio NA; NA rows are excluded per-triple,
never zero-filled.

## Properties P (10)

1. abelian — column
2. cyclic — column
3. nilpotent — column
4. nilpotent of class ≤ 2 — `nilpotent ∧ nil_class ≤ 2` (false for non-nilpotent)
5. supersolvable — column
6. solvable — column
7. metabelian — `solvable ∧ derived_length ≤ 2` (false for non-solvable)
8. elementary abelian — `abelian ∧ p_group ∧ exponent prime` (false for n = 1)
9. normal Sylow for smallest prime — `sylow_min = 1` (false for n = 1)
10. d(G) ≤ 2 — `d_g ≤ 2`

## Hypotheses H (11)

none; odd order; even order; smallest prime divisor = 2; = 3; = 5; p-group;
nilpotent; solvable; supersolvable; squarefree order; cubefree order.
(Smallest-prime and free-ness conditions are exact integer arithmetic on n.
Order 1: squarefree/cubefree true, smallest-prime hypotheses false.)

## Triples

Every (x, P, H) with x a normalised invariant, P a property, H a hypothesis —
9 × 10 × 11 = 990 candidate triples, minus drops:
- H implies P on all training data (vacuous hypothesis);
- no training group satisfies H and fails P (no negative witness — threshold undefined).

The materialized triple list `conjecture/atlas_triples.json` is part of this freeze.

## Threshold computation (exact)

c(x, P, H) := max of x over training groups satisfying H and failing P, as an exact
`Fraction`. Statement: "under H, x > c ⇒ P". Extremal groups: all training groups
attaining c while failing P. Coverage: count of training groups satisfying H ∧ P
with x > c (vacuous if zero). All arithmetic in `Fraction`, never floats.

## Junk filters (pre-registered, from Brief 14 findings)

- **vacuous**: coverage zero — killed;
- **hypothesis-forced**: H implies P on all data — killed at triple construction;
- **tiny-witness**: all extremal groups have order ≤ 8 AND the threshold is the
  trivial maximum over the hypothesis class — flagged, not killed;
- **duplicate**: two triples whose statements are the same after exact simplification
  (e.g. z_ratio and ab_ratio coincide on nilpotent hypotheses, cp identical to a
  fixed function of another invariant under H) — keep the canonical one
  (lexicographically first invariant name), label the other duplicate.

## Part E pre-registration: linked vs unlinked

For each triple, `linked` := the invariant's concept and the property's concept are
within distance 2 in the corrected Brief 14 evidence graph (hub-exclusion rule as
frozen there). Concept assignments reuse `conjecture/guided_mapping.yaml` verbatim;
properties map through the same table's boolean entries, plus: nilpotent-class-≤2 →
nilpotent-group; metabelian → derived-series; elementary-abelian → abelian-group;
normal-Sylow-smallest → the sylow node used for normal_sylow; d(G)≤2 → the
generating-set node. Invariants map through the ratio's numerator concept.
Comparison: rate of `candidate` outcomes and exact calibration hits, linked vs
unlinked, with small-number caveats. Frozen here, before any outcome is computed.
