# gt-brief-21: a size bound for finite connected quandles

**Statement.** A finite connected quandle `Q` with `|Q| > 1`, whose translations each move `s` points, has `|Q| ≤ (s + 2)(s + 4)/8`, with equality exactly for the quandles of transpositions of `S_m` (`m ≥ 3`) and the quandle of 4-cycles of `S_4`.

**What it depends on.** In Lean the theorem is conditional on four named hypotheses: `LiebeckSaxlHypothesis` (Liebeck–Saxl 1991, for almost simple groups; it rests on the classification of finite simple groups; the original was not read), `WhistonHypothesis` (Whiston 2000, in the weaker form `≤ l − 1`; the original was not read), and `PrimitiveCheckHypothesis` and `SymAltCheckHypothesis` (the GAP checks in `scripts/quandle/`).

**Work.** Port the existing Lean development to `lean/PsiQ2/Quandle/` without changing any mathematical statement, register it in the audits and the statement fingerprint, add the GAP scripts and their output, a short draft note and a README entry.

**Not done.** No specialist review, and no MathSciNet or zbMATH search.
