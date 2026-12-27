# Brief 117: independent scoring results

Reviewer: Claude (independent instance). Fresh clone at `/tmp/mp`, `origin/master` = `33889bc`.

## Verdict

**Full marks.** Records and tooling only, as specified. Theorem 41 is mapped to the X^{13/94} count, and every occurrence of 13/96, 13/94 and 7/48 in paper v62 was audited as exact. A low-memory build script exists, and I ran it on the 8 GB reviewer machine. The release candidate is at the state of Brief 116. One small records inconsistency is noted for a later pass.

## Checks

| Check | Result |
|---|---|
| History | linear from `0dccda4`, 6 commits, 0 merges; `brief-116` on origin at `0dccda4` |
| The rewind | Step 0, T0 and WS0 were committed before the rewind (`a76f248`, `7c45583`). The history is linear, and nothing was amended or force-pushed |
| T0 `a76f248` | spec and Brief 116 scoring byte-identical (`cmp`); paper docx sha256 identical to the Downloads copy `… 62.docx` |
| Lean | no `.lean` file changed; fingerprint and baseline unchanged |
| Changed files | records, the fidelity map and audit, `tools/build_lowmem.sh`, `tools/gen_endpoints.py` (one curated row) |
| `check.sh` | `PsiQ2 integrity checks passed`, `CHECK_EXIT:0`; fidelity 56 items, up to date |

## The low-memory build, run by me

I deleted the build products of the two Brief 116 grid modules and ran `tools/build_lowmem.sh` on the reviewer machine (2 cores, 8 GB). Each heavy module built alone, then the rest.

The run completed with exit 0 and no process killed. SwitchedGrid1394 took 697 s and SwitchedGrid748 591 s; then the rest built. The peak system memory in use, sampled every 5 s, was 5.1 GB of 8 GB. In Brief 116 the same two modules built in parallel were killed (exit 137).

- **Lake parallelism.** My own `lake --help` at Lean v4.36.0 also shows no jobs option. The builder's finding agrees, and the script correctly uses sequential targets.
- **The memory figures.** The builder's 6.1 GB peak working set on Windows includes about 3.2 GB of mapped mathlib `.olean` files. My figure is system used memory sampled with `free` on Linux. The two are consistent: on Linux the mapped files show partly as cache rather than as used memory.

## Fidelity, spot-checked

- `docs/fidelity_map.tsv`: Theorem 41's statement declarations are now `siegelWalfisz_proved`, `chenCount1394_lower` and `chenCount1394_lower_omega`. The 1396, 748 and chain declarations are supporting. Correct.
- The fidelity check is up to date against v62 (56 items).

## Small records inconsistency (for a later pass)

In `tools/gen_endpoints.py`, `chenCount1394_lower` and `chenCount748_lower` are still labelled "Brief 116 (not stated in the paper)". But v62 states the first as Theorem 41 and the second in the remark after it, and the same edit changed `chenCount1396_lower`'s row to "stated in paper v56 to v61". The two labels should say so. The comment in `build_lowmem.sh` also says "about 4.5 GB", while the builder's own table says 6.0–6.1 GB working set. A one-line wording fix in each.

## Against my expectations

| Prediction | Outcome |
|---|---|
| Fidelity fails after T0, passes after WS0 (~80%) | not observable (T0 and WS0 landed before the rewind); passes now |
| Theorem 41 verdict exact (~90%) | hit |
| A wording mismatch in v62 (~30%) | none found |
| Lake has a jobs limit (~15%) | no, confirmed |
| Heaviest modules the two Brief 116 grids, then SwitchedGrid1396 or 311 (~75%) | hit (then SwitchedGrid8b, SwitchedGrid1396, GeneralQ/ICCertificates) |
| No Lean change (~98%) | hit |

## Paper

No change this round (v62 stands, committed at T0).
