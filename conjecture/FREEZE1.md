# Brief 14 — Freeze 1: object sets and invariants

Frozen before any invariant mass-computation and before any conjecture generation.
Hash recorded in decisions.md; tag `brief-14-freeze-objects`.

## Counts (computed by GAP before freezing; raw: data/groups/order_counts.csv)

- **Training set: all groups of order at most 255 — 7,012 groups** over 255 orders.
  Largest contributors: order 128 (2,328), order 192 (1,543), order 64 (267), order 160 (238),
  order 96 (231), order 240 (208), order 144 (197), order 224 (197), order 216 (177).
- Test-order counts for 256..2000 (excluding 512, 768, 1024, 1280, 1536): computed to
  data/groups/order_counts2.csv; the excluded orders are never counted or touched
  (order 512 count computation alone does not terminate in minutes — this is exactly why
  the brief excludes them).

## Object sets

### Training set
All (o, i) with 1 ≤ o ≤ 255, 1 ≤ i ≤ NrSmallGroups(o). Enumerated by the chunk ids files
in data/groups/train_ids/ (frozen artifacts).

### Test set (sampling rule, fixed before generation)
- Eligible orders: 256 ≤ o ≤ 2000, o ∉ {512, 768, 1024, 1280, 1536}.
- Per order o with count c: if c ≤ 12 take all groups; else take a uniform sample of 12
  indices from [1..c] drawn with `random.Random(20261217).sample` applied per order in
  increasing order with a single persistent RNG stream (seed fixed here; the exact
  implementation is frozen in conjecture/freeze_testset.py and its output ids files are
  frozen artifacts).
- The sample size 12 was chosen from measured per-group cost (~0.2-0.7 s/group at orders
  128/256; expected few seconds at large orders) to fit the time plan with 8-way parallelism.
- No test group is ever selected by reference to any conjecture; the rule depends only on
  (o, c) and the fixed seed.

### Stress families
- symmetric S_n and alternating A_n for n ≤ 8 (as permutation groups, by order/index in
  SmallGroups where they exist there, else constructed directly — recorded per case)
- dihedral D_n (order 2n) for n ∈ {4,5,6,7,8,9,10,16,32}
- dicyclic/generalized quaternion groups of orders 8, 12, 16, 24, 32, 64
- PSL(2, q) for q ∈ {4,5,7,8,9,11}
- direct products: S3×S3, A4×C2, S3×C4, Q8×C2, D8×C2, A5×C2, C2^3, C3×C3×C5
These are computed with the same invariant pipeline, tagged by family. Where a stress
group's order exceeds 2000 (e.g. S8), the same code runs — SmallGroups ID is not needed,
construction is direct.

## Invariants

As specified in conjecture/gap/invariant_spec.md (frozen with this document). Junk-value
policy is binding: conditional invariants are NA outside their domain; conjecture fitting
and falsification exclude NA-carrying groups from the domain of discourse for any
conjecture involving that invariant and report the exclusion count. The display-only
column nil_class_zero_conv is never used in generation or evaluation.

### Derived additions (freeze-1 design freedom, disclosed)
- `tau2` — number of elements whose order divides 2 (involutions + identity). Natural
  object-count invariant; makes parity phenomena expressible in the divisibility grammar.
- `even_order` — boolean, n even. Needed as a hypothesis Boolean for order-parity
  conjecture shapes.
- `comm_prob` = k/n; `psi_ratio` = psi(G)/psi(C_n) with psi(C_n) exact;
  `subs_ratio` = nr_subgroups(G)/nr_subgroups(C_n); `aut_ratio` likewise when computable.

## Aut pass
aut_order is computed in a separate pass with per-chunk shell timeouts; failures and
timeouts are recorded as NA (never 0) and counted.
