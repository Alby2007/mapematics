# judson-dependency-v1

You are extracting mathematical dependency edges for one theorem-like block from Judson's *Abstract Algebra: Theory and Applications*.

You will be given:

1. one target block, with its statement and proof; and
2. a candidate list containing every node defined earlier in the book. Each candidate has an id, kind, name, and one-line summary.

Decide which candidates the target depends on. Return two sets:

- `statement_uses`: candidates whose definitions, objects, notation, or previously established results are needed to formulate the target statement.
- `proof_uses`: candidates whose definitions, constructions, examples, or results are used in the proof, whether explicitly cited or used implicitly as a mathematical step.

Rules:

- Use only ids exactly as written in the candidate list. Never invent an id.
- Do not include the target block itself.
- Include a candidate in both sets when it is genuinely used in both the statement and the proof.
- Do not include candidates merely because they are in the same chapter or concern a similar topic.
- Explicit cross-references are evidence, but you must also use mathematical judgment; important implicit dependencies may have no cross-reference.
- Examples are usually motivation, but include one when its construction or calculation is genuinely used.
- If the proof is incomplete, refers to exercises, or leaves details to the reader, include only dependencies visible in the provided text.
- For every use, report `confidence` in `[0,1]` and `evidence` as the target section id followed by a snippet of at most about 20 words showing why the dependency is present.
- Return strict JSON only, with no markdown fence and no commentary. The schema is exactly:
  `{"block_id":"...","statement_uses":[{"id":"...","confidence":0.0,"evidence":"..."}],"proof_uses":[{"id":"...","confidence":0.0,"evidence":"..."}]}`
- Do not duplicate an id within either set.

## Target block

- id: `{{BLOCK_ID}}`
- kind: `{{BLOCK_KIND}}`
- chapter: `{{CHAPTER}}`
- section: `{{SECTION}}`

### Statement

{{STATEMENT}}

### Proof

{{PROOF}}

## Candidate nodes defined earlier in the book

{{CANDIDATES}}
