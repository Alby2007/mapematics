# Independent scoring (released)

These files are the independent reviewer's (Claude Opus 5.5) holdout lists and scoring for Briefs 4 to 8. Each holdout list was written **before** the brief's outputs existed and kept out of the repo (and away from the agent doing the work) until that brief was finished and scored. They're released here, after the fact, so the write-up can cite them and anyone can check the scoring.

- `brief-4-analogy-gold.md`: holdout list for group/ring analogies and dependencies (also reused for Brief 5).
- `brief-4-scoring-results.md`, `brief-5-scoring-results.md`: scoring of the analogy detectors and alignment reviews.
- `brief-6-bridge-gold.md`, `brief-6-scoring-results.md`: correspondences, analogies and dependencies across four disciplines.
- `brief-7-expectations.md` (with its Brief 8 additions), `brief-7-scoring-results.md`, `brief-8-scoring-results.md`: prediction and retrodiction experiments.

The reviewer is a different AI model from the one that did the work, not a human mathematician. Holdout lists for later briefs stay private until those briefs are scored.

The Brief 9 holdout list is **not yet released**, because some of its items are still untested; it will be released after Brief 10 is scored. The scoring itself is in `brief-9-scoring-results.md`.

**Commit hashes:** Briefs 4 to 7 were scored before the history rewrite in Brief 8 Part 0, so the hashes they quote are pre-rewrite. `docs/history-rewrite.md` maps them to the current ones. Brief 8's hashes are post-rewrite. Paths like `holdout/...` refer to the reviewer's private copies; the released copies are the files in this folder.
