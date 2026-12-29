# Running the atlas pipelines

The concept-graph and conjecture pipelines from Briefs 1-16. Commands run from the repository root.

mathlib ground-truth graph:

```bash
cd lean && lake env lean MathAtlas/ListEnvironment.lean   # environment name index
cd lean && lake env lean MathAtlas/Extract.lean           # raw declaration dump
python -m extract.mathlib.postprocess                     # nodes/edges jsonl + stats
```

Judson textbook graph:

```bash
python -m sources.fetch_judson                  # fetch pinned PreTeXt source (already vendored in sources/aata)
python -m extract.judson.parse_pretext          # layer 1: structural parse, xref edges
python -m extract.judson.write_agent_cache      # compile authored answers into the response cache
python -m extract.judson.run_layer2 --backend agent --input-variant with_xrefs --write-final
python -m extract.judson.run_layer2 --backend agent --input-variant without_xrefs
python -m extract.judson.selfcheck              # xref-recall metrics -> data/judson/selfcheck.json
```

Concept layer, alignment, and scoring:

```bash
python -m extract.concepts.build_judson_concepts   # judson concepts + merges
python -m extract.concepts.build_edges_v2          # edges.v2.jsonl + change log
python -m extract.alignment.assemble               # alignment.jsonl from cache
python -m extract.concepts.build_concepts          # assembled concepts.jsonl
python -m extract.scoring.score                    # data/scores/
python -m extract.scoring.export_concepts          # viewer/data/concepts.json
```

Brief 3 v3 alignment pipeline (does not overwrite Brief-2 outputs):

```bash
python -m extract.alignment.docstrings             # scrape mathlib docstrings
python -m extract.alignment.retrieve_v3            # lexical_v2 + embedding retrieval
python -m extract.alignment.gen_checks             # lean/alignment_checks/*.lean
python -m extract.alignment.lean_checks            # compile checks, capture exact?
python -m extract.alignment.merge_lean             # canonical lean_checks.jsonl
python -m extract.alignment.assemble_v3            # alignment v3 from base+overlay+lean
python -m extract.alignment.gen_none_evidence      # none_evidence.jsonl
python -m extract.concepts.build_concepts --alignment data/alignment/v3/alignment.jsonl --out data/concepts/v3/concepts.jsonl
python -m extract.scoring.score --concepts data/concepts/v3/concepts.jsonl --alignment data/alignment/v3/alignment.jsonl --out data/scores/v3/all --classifications extract/scoring/disagreement_classification_v3.yaml
python scripts/build_review_sample_v3.py           # LAST, after alignment frozen
```

Viewer export and serving:

```bash
python -m extract.viewer_export     # writes viewer/data/{mathlib,judson}.json
cd viewer && python serve.py 8766   # then open http://127.0.0.1:8766/index.html
```

Use `viewer/serve.py` rather than `python -m http.server`: the stdlib server
speaks HTTP/1.0, which Chromium's fetch intermittently aborts mid-stream on
Windows.

Tests:

```bash
python -m pytest tests/ -q
```

Some numerical scripts for the later Sophie Germain work are Rust single-file
programs under `scripts/`; their usage is documented in file headers and the
relevant brief/specification.
