# FREEZE16 — Brief 16 frozen family list and decision rules

Frozen before any candidate is evaluated. Tag `brief-16-freeze-families`.
Any change after the freeze requires a corrections note, never an edit.

## 1. Candidate pool

All 71 `needs_review` families of `data/threshold_atlas/families.json` (Brief 15,
unchanged), evaluated per statement variant. The 22 orders_ratio families are
stress-tested like everything else — Part A's relabelling is applied only where a
witness family rigorously covers the variant's hypothesis (recorded per row).

## 2. Product families

For each candidate statement, base groups X =
- every extremal group attaining c (capped at 12, largest orders first, cap recorded);
- the 10 groups satisfying the hypothesis, failing the property, with the largest
  invariant values below c (recomputed from the frozen atlas data).

Constructions, for each base X:
- P1: X × (C_p)^k for p in {2, 3, 5}, k = 1..6, order cap 32768;
- P2: X × C_{p^k} for p in {2, 3, 5}, k = 1..5, order cap 32768;
- P3: X × C_m for m in {5, 7, 11, 13, 15, 21, 33, 35} coprime to |X|, order cap 32768;
- P4: X × Y for Y running over the 20 smallest nontrivial groups by order
  (C2, C3, C4, C2², C5, S3, C6, C7, C8, C4×C2, C2³, D8, Q8, C9, C3², C10, D10,
  C11, C12, C2×C6 — ids fixed in the engine), order cap 32768.

## 3. Standard series

Parameter ranges chosen so orders stay within the compute caps; GAP construction
recipes fixed in `conjecture/gap/stress_lib.g` and validated against SmallGroups
library members at small orders before use:

- S1 modular M_{p^k} = C_{p^{k-1}} ⋊ C_p (action x -> x^{1+p^{k-2}}), p in {2,3,5};
- S2 dihedral D_{2^k} (inversion action), k = 3..14;
- S3 generalised quaternion Q_{2^k}, k = 3..13;
- S4 semidihedral SD_{2^k} (action x -> x^{2^{k-2}-1}), k = 4..14;
- S5 extraspecial p^{1+2k}, both types, orders up to 2048 from the library,
  identified by |Z(G)| = |G'| = p and Z(G) = Phi(G); k = 1..2 beyond that gap
  recorded as a limitation;
- S6 Heisenberg UT(3, p) for p in {3, 5, 7, 11};
- S7 C_{p^k} ⋊ C_p faithful action, p in {2,3,5}, k = 2..6;
- S8 Frobenius C_p ⋊ C_q (q | p-1, q prime), small pairs;
- S9 (C_p)^k ⋊ C_q Frobenius-type, small cases;
- S10 S3 × C_{2^k}, k = 0..13;
- S11 A4 × C_{3^k}, k = 0..6;
- S12 dihedral D_{2n} for all n = 3..400 plus selected large n;
- S13 dicyclic Dic_n for n = 2..200.

## 4. Invariant computation along families

GAP computes everything at each constructed member, selectively per need:
- element-order data (orders_ratio, inv_ratio, psi, cyc count): enumerate elements
  in pc representation — feasible to order 65536;
- cp via conjugacy classes;
- subgroup-lattice quantities (nsub_ratio, cyc/sub counts where lattice needed):
  order cap 8192 (lattice explosion), recorded limitation;
- properties and hypotheses: GAP decides per member, no hand-coded structural facts.

Closed forms may additionally be derived for the writeup, but are used for decisions
only after matching GAP on at least 3 in-library members. Decisions rest on GAP
values, never on the forms alone.

## 5. Decision rules (frozen)

For each statement variant (x, c, prop, hyp):
- **refuted**: some constructed member G has x(G) > c exactly (rational arithmetic),
  satisfies hyp, fails prop. Record the smallest refuting member; it must be
  reproducible: by SmallGroups ID if in library range, else by the frozen
  construction recipe, with x value and property failure recomputed in the output.
- **survives-stress**: no family member refutes within the caps. Record per-family
  suprema: the maximum x over family members satisfying hyp and failing prop, per
  family, as evidence (not proof).
- evaluation coverage and caps per candidate are reported; incomplete coverage
  (resource-bound aborts) is disclosed, not silent.

## 6. Per-invariant product lemmas (frozen as claims to verify numerically)

L1. cp(X × A) = cp(X) for abelian A; cp(X × Y) = cp(X)·cp(Y) in general — never
    increases under direct products. Product families cannot refute cp statements.
L2. z_ratio and ab_ratio are exactly multiplicative over ALL direct products —
    never increase. Products cannot refute z/ab statements.
L3. orders_ratio is exactly multiplicative over coprime direct products; coprime
    scaling cannot push it up. The climbing mechanism is non-coprime: in X × C_{2^k},
    lcm-interactions grow the count of distinct orders toward |oddparts(X)|·tau-ratio
    limits; in pure power series (M, D, Q, SD) the ratio climbs to 1.
L4. inv_ratio: the Brief 15 artifact — inv(X × C2^k) ratios climb to j(X)/|X|.
L5. nsub_ratio and cyc/subs ratios: over coprime products, subgroups and normal
    subgroups both multiply exactly (Goursat degenerates), so ratios multiply —
    non-increasing. Non-coprime products proliferate subgroups faster than normal
    subgroups in general; no product mechanism is expected to raise nsub_ratio.
L6. psi_ratio is multiplicative over coprime direct products only; non-coprime
    products have no closed form — evaluated numerically.

Each lemma is verified in GAP on at least 3 library examples before the findings
cite it; violations are reported, not silently dropped.

## 7. Resource caps (frozen)

- member order cap 32768 for lattice-free computation; 8192 where lattice needed;
- per-family member cap 40; total member budget 20000 constructions;
- anything hitting a cap is recorded with the cap in the output.
