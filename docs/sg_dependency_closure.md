# Proof-term dependency closure of the all-range Sophie Germain endpoints

Brief 38 tooling. Upper-bound context only.

## Tool

`scripts/sg_closure_check.lean` is a small Lean metaprogram. It walks,
transitively, the types and proof terms (`thmInfo`/`defnInfo`/`opaqueInfo`
values) of every constant reachable from each all-range endpoint
(`piSG_le_{200,150,110,100}_of_two_le`), breadth-first, recording for each
constant the constant it was first reached from. Because the search is
breadth-first, parent chains are shortest dependency paths.

Run from `lean/`:

```
lake env lean ../scripts/sg_closure_check.lean
```

Pass condition: every line `CLOSURE_RESULT <endpoint> OK`, and no
`CLOSURE_RESULT ... FAIL`. `check.sh` asserts this. On failure the tool prints
`FORBIDDEN_REACHABLE` lines and a `PATH` line with the shortest dependency path
endpoint → … → forbidden name.

The forbidden names (the Brief 34 fallback chain) are:

- `integral_four_log_div_le_tail`
- `integral_log_div_self`
- `sgHIccSum_two_pow32_base`
- `truncatedSelbergDenominator_ge_log_sq_div_four_sub_log`
- `sg160_denominator_ge_224_1000_log_sq`

## Baseline (before Brief 38, at tag `brief-37`)

All five forbidden names are reachable from each of the four all-range
endpoints. The shortest paths all pass through

```
piSG_le_*_of_two_le -> piSG_le_48_of_two_pow99_le -> piSG_le_40_of_two_pow128_le
  -> piSG_le_40_of_two_pow160_le -> sg160_denominator_ge_224_1000_log_sq
```

and then into `truncatedSelbergDenominator_ge_log_sq_div_four_sub_log`, with the
two integral comparisons reached through
`sgHIccSum_two_pow_ge_quarter_log_sq_sub_log -> oddTau_lower_le_sgHOddSum_two_pow
-> oddTauSum_ge_log_sq_div_eight -> oddLogDivSum_le_quarter_log_sq_add_half_log_add_seven
-> half_log_sq_sub_one_le_logDivSuccSum`, and the base step `sgHIccSum_two_pow32_base`
directly through `sgHIccSum_two_pow_ge_quarter_log_sq_sub_log`.

Closure sizes (this tool's measure, which is a full transitive walk and
therefore counts more external constants than the reviewer's audit):

| endpoint | total constants | project constants |
|---|---:|---:|
| `piSG_le_100_of_two_le` | 44924 | 424 |
| `piSG_le_110_of_two_le` | 44897 | 398 |
| `piSG_le_150_of_two_le` | 44888 | 392 |
| `piSG_le_200_of_two_le` | 44888 | 392 |

## Result after Brief 38

(to be filled in at Step 3)
