# Math Atlas

Machine-checked mathematics in Lean 4, with the papers that go with it: sharp
bounds for sums of element orders in finite groups, a sieve development for
Sophie Germain primes, and results on finite quandles and convex geometries. The project began as a
study of concept-dependency graphs, and that pipeline is still here.

None of this has been reviewed by a specialist.

## Where to look

| you want | read |
| --- | --- |
| what is proved, and on what conditions | [`RESULTS.md`](RESULTS.md) |
| the papers and notes | [`paper/README.md`](paper/README.md) |
| the Lean code and how to check it | [`lean/README.md`](lean/README.md) |
| every document, classified | [`docs/INDEX.md`](docs/INDEX.md) |
| the status of the sieve track in detail | [`docs/STATUS.md`](docs/STATUS.md) |
| how the project got here | [`docs/HISTORY.md`](docs/HISTORY.md) |
| the data and conjecture pipelines | [`docs/PIPELINES.md`](docs/PIPELINES.md) |
| rules for working in the repository | [`AGENTS.md`](AGENTS.md) |

The latest frozen brief is **Brief 116** on the sieve track and
**gt-brief-21** on the group-theory track.

## Check it

```bash
cd lean
lake exe cache get    # prebuilt mathlib; do not build mathlib from source
bash check_all.sh
```

## Setup

- Python 3.14+; install pinned deps: `pip install -r requirements.txt`
  (or use the repo venv in `.venv/`).
- Lean: install elan, then `elan default leanprover/lean4:v4.36.0`.
  A portable elan may live in `.tools/elan-home` on machines used for this
  repository.
- mathlib cache:

```bash
  cd lean
  lake exe cache get
  ```

  This downloads prebuilt mathlib oleans for the pinned commit; do **not**
  build mathlib from source.
- Optional LLM backend for the legacy extraction pipeline: put
  `ANTHROPIC_API_KEY=...` in `.env` (gitignored) and set the model with
  `--model` or `MATHATLAS_ANTHROPIC_MODEL`. Never commit `.env`.

### Building on a small machine

Memory and the low-memory script (Brief 117). Since Brief 116 two modules,
`SwitchedGrid1394` and `SwitchedGrid748`, are large: each needs a peak working set of about
6 GB when compiled alone (6.1 and 6.0 GB measured, of which about 3.2 GB is the mapped mathlib
`.olean` files that every module in the library loads; the median over the other modules built in
one clean run was 3.2 GB, and the next heaviest were `SwitchedGrid8b` at 4.4 GB, `SwitchedGrid1396`
at 4.2 GB and `GeneralQ/ICCertificates` at 4.1 GB). Plain `lake build` starts several modules at
once, so on a machine with about 8 GB it can run out of memory and be killed (the reviewer's 8 GB,
2-core machine, exit 137). At the pinned version (Lake 5.0.0, Lean v4.36.0) `lake build` has no
option that limits how many modules it builds at once (`lake build --help` lists none; the build
command takes targets, `-o` and `--package` only), so `tools/build_lowmem.sh` builds the two heavy
modules one at a time and then runs an ordinary `lake build` for everything else:

```bash
cd lean && lake exe cache get && cd ..   # once, in a fresh clone: mathlib's prebuilt cache (see Setup)
bash tools/build_lowmem.sh               # from the repository root, in Git Bash or a Linux shell
cd lean && bash PsiQ2/check.sh           # then the gate; its own `lake build` finds everything built
```

A fresh clone also needs `lean/.lake` to be built from nothing: the first `lake exe cache get`
fetches mathlib's source revision with git before it unpacks the prebuilt files (about 5 minutes
here, with the archive already in the local cache), and the project's own modules then take about 37
minutes with `tools/build_lowmem.sh` (Brief 118, a genuinely clean clone). The gate takes about
8.5 minutes after that. The finished `lean/.lake` is about 9.3 GB, of which about 2.2 GB is the
project's own build products and 7.1 GB mathlib and the other packages.

The script writes only to `lean/.lake` (like `lake build`), stops at the first failure and does not
touch mathlib's cache. Timings on the author's machine (AMD Ryzen 5 7600, 6 cores / 12 threads,
31 GB, Windows 11; unconstrained, so these are not small-machine figures): `SwitchedGrid1394`
alone 149 s, `SwitchedGrid748` alone 142 s, and the remaining project modules 1,006 s with all 12
threads; a full build of the project's own modules from an empty project build directory took about
40 minutes in all. A machine with fewer cores will take longer in the last step. The memory figures
are Windows peak working set sampled every 0.3 s; on Linux the resident-set peak will be
comparable but not identical.

## Layout

```
RESULTS.md     one row per main result
paper/         papers, notes and export tooling
lean/          Lean: PsiQ2 (the main library), ConvexGeometry and MathAtlas
specs/         brief specifications
docs/          status, history, notes and corrections
extract/ conjecture/ sources/ data/ cache/ config/ schema/ viewer/   the atlas pipelines
scripts/ tools/ tests/ review/                                       tooling and reviews
```

## Data

Large regenerable pipeline outputs — mathlib/ring/field extraction graphs,
order-theory outputs, invariant tables, and related artifacts — are not all in
git. They are mirrored in the private HF dataset
`cybercatcatcher/mapematics-data`; see `data/MANIFEST.md` for paths, sizes,
sha256 checksums, dataset revision, and brief-specific additions. Everything
else regenerates from the extraction and analysis scripts.

## Licences and credits

- **This project's code and data**: MIT — see `LICENSE`.
- **Exception**: `lean/PsiQ2/SophieGermain/SelbergOptimal.lean` is
  Apache-2.0 rather than MIT; see `THIRD_PARTY_NOTICES.md` and
  `LICENSES/Apache-2.0.txt`.
- **Thomas W. Judson's _Abstract Algebra: Theory and Applications_** is
  vendored in `sources/aata/` under the **GNU Free Documentation License
  (GFDL)** — see `sources/aata/COPYING`; source:
  <https://abstract.ups.edu/>. The GFDL applies to those files.
- **Dana C. Ernst's _An Inquiry-Based Approach to Abstract Algebra_** is
  vendored as chapter excerpts in `data/ernst/` under **CC BY-SA 4.0**
  (<https://creativecommons.org/licenses/by-sa/4.0/>); source:
  <https://github.com/dcernst/IBL-AbstractAlgebra>. That licence applies to
  those files.
- **mathlib** (leanprover-community) is **Apache 2.0** and is **not** vendored
  here — the extraction pipeline reads a pinned checkout managed by elan/lake
  (see `lean/`); only derived data (nodes/edges/analyses) is in this repo.
