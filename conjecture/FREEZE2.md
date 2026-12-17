# Brief 14 — Freeze 2: conjecture grammar, arms, budget, seeds

Frozen after freeze 1, before any generation. Tag `brief-14-freeze-generators`.

## Columns available to the grammar

Numeric invariants (from the frozen tables):
`n, k, z, gprime, abelianization, exponent, nr_subgroups, nr_normal_subgroups,
nr_maximal_subgroups, nr_cyclic_subgroups, nr_involutions, nr_element_orders,
psi, d_g, derived_length, nil_class, frattini_order, fitting_order, sylow_min,
sylow_max, aut_order, tau2`

Derived numerics: `comm_prob` (=k/n), `psi_ratio` (=psi/psi(C_n)),
`subs_ratio` (=nr_subgroups/nr_subgroups(C_n))

Conditional-domain numerics (junk policy): `derived_length` (solvable only),
`nil_class` (nilpotent only), `aut_order` (where computed).

Hypothesis booleans: `abelian, cyclic, nilpotent, supersolvable, solvable,
perfect, simple, p_group, normal_sylow, even_order` — plus the always-true
empty hypothesis.

## Grammar (TxGraffiti-style, per brief)

**Form B — bounds.** Under hypothesis H (empty, one boolean, or a conjunction
of two): `target <= m*f(x) + b` or `target >= m*f(x) + b`.
- target: any numeric invariant
- f: one invariant; or product/ratio of two invariants; or log/sqrt of one
  invariant or of a two-invariant product/ratio
- coefficients (m, b rationals) fitted by LP on the training rows satisfying H
  with all involved invariants defined (NA rows excluded, counted): minimize
  total slack subject to validity on every fitted row. Implemented with
  scipy.optimize.linprog; m, b bounded to [-64, 64] for finiteness.
- rows where a feature is undefined (log of nonpositive, ratio with zero
  denominator, NA inputs) are excluded from both fitting and evaluation,
  with counts recorded — same junk discipline as freeze 1.

**Form D — divisibility.** Under H: `a | b` or `a | f(b)` where a is a numeric
invariant or a small constant in {2,3,4,6,8,12} (constants disclosed here —
needed for parity/divisibility phenomena such as the calibration targets;
invariant-only divisors are also generated), b a numeric invariant, f the
feature grammar above. No fitting: must hold on every training row in domain.

**Form I — implications.** Under H: `x_i > c ⇒ P` or `x_i < c ⇒ P` where x_i is
a numeric (including derived ratios), P a boolean. c is fitted as the extreme
training value among rows NOT satisfying P (in-domain), so the conjecture is
valid on all training rows by construction; c is rounded to a simple rational
(grid of 1/8, 1/12, 1/16 multiples plus integers) nearest the extreme in the
valid direction.

## Arms — equal budget, same grammar

**Budget: 3,000 candidates per arm** (form mix: 60% B, 20% D, 20% I within
both arms identically — enforced by construction).

### Guided arm
Candidate (target, f, H) triples are drawn from atlas evidence:
1. invariant pairs whose mapped concepts are within distance 2 in the frozen
   atlas graph (paths recorded per candidate);
2. hypotheses taken from hypothesis structure of group_theory result nodes
   (sylow ⇒ p_group/normal; structure theorems ⇒ abelian/cyclic; simplicity
   ⇒ simple/nonabelian);
3. templates translated through Brief 8 bridge analogies where the ring/field
   statement shape maps to group element/subgroup counts.
The invariant→concept mapping table is part of this freeze
(conjecture/guided_mapping.yaml). Invariants with no atlas concept are
documented gaps — they cannot appear in guided pairs (they CAN appear in the
blind arm, which is the point of the comparison).

### Blind arm
Identical grammar and budget; (target, f, H) drawn uniformly at random from
the full grammar space with `random.Random(20261217-2)` — seed frozen here.

## Falsification and filtering
Identical for both arms, applied in the brief's fixed order (falsification →
definitional → redundancy → significance → known-check → candidate).
The definitional-triviality rule list is frozen in conjecture/triviality_rules.md
before the runs.
