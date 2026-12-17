# Brief 15 — freeze 1: extended data

Frozen before any extended-data invariant computation. Hash recorded in docs/decisions.md.

## Counts (reported before computing, per protocol)

- Odd-order groups, orders 257–2000: **2,875** (orders ≤ 255 already fully in the
  Brief 14 training set; total odd-order population to 2000 is 3,159).
- Even orders 256–2000 excluding {512, 768, 1024, 1280, 1536}: heavy-sample target
  **12,836** groups (rule below), overlapping the Brief 14 12-per-order sample.
- Extremal-candidate families: every training group G of order ≤ 64 (586 groups)
  × A ∈ {C2, C3, C4, C5, C7, C2×C2, C8} — up to 4,102 direct products, orders ≤ 512.

## Sampling rules (frozen)

1. **Odd orders:** every group of odd order in 257–2000. No sampling.
2. **Even orders:** for each included even order o with count m > 12: a uniform
   sample of size `max(12, floor(0.02·m))` capped at 500, drawn as
   `random.sample(range(1, m+1), k)` with a per-order seed derived from the master
   seed: `random.Random(20261217).randint` stream indexed by ascending order —
   implemented exactly in `conjecture/freeze15_sample.py`; the materialized ID lists
   in `data/groups/ext_ids/` are the frozen artifact. Union with the Brief 14 test
   sample (already computed) — overlap is computed once, not duplicated.
3. **Isoclinism stress:** direct products G × A constructed directly (not via
   SmallGroups lookup), with G running over training groups of order ≤ 64 and A
   over the fixed list above. Commuting probability is isoclinism-invariant, so
   cp(G × A) = cp(G) — the point is testing whether thresholds survive at larger
   orders with controlled structure, NOT claiming property preservation.
4. **Stopping rule:** compute proceeds in the order (1) odd, (2) even heavy,
   (3) isoclinism. If the 4h wall cap hits, whatever is incomplete is recorded
   in findings-15 with exact counts; falsification uses what exists.

## Invariants

Identical to Brief 14 freeze 1 (31 columns), same junk-value policy. The nine
normalised ratios of Brief 15 Part A3 are derived arithmetically from the existing
columns as exact rationals at analysis time — no new GAP computation needed beyond
τ(n), the divisor count of the order (exact integer arithmetic).

## Isoclinism note

GAP `Isoclinism` classification is not needed for construction; extremal-family
reporting uses the direct-product structure itself as the family label.
