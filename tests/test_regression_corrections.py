"""A4 anti-reversion test: no LATER alignment version reverts a reviewer correction.

For each entry in data/alignment/regression_corrections.jsonl, check the
latest alignment version of each discipline: if the concept appears, its
realization must not repeat the reviewed-wrong realization (false absence
claims, wrong lemmas, internal implementation equivalences). Historical
versions are never modified — they are the record of what the reviewer
scored — so the test scopes to the newest file set per discipline.
"""
import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def load_regressions():
    fp = ROOT / 'data/alignment/regression_corrections.jsonl'
    return [json.loads(l) for l in fp.read_text(encoding='utf-8').splitlines() if l.strip()]


LATEST_DIRS = ['fields_v3', 'rings_v1.2', 'v3', 'ernst_v2', 'ernst_judson_v2']


def alignment_files():
    """Only the latest alignment version per discipline — historical versions
    are frozen records of what the reviewer scored, not candidates for
    reversion."""
    out = []
    for d in LATEST_DIRS:
        dd = ROOT / 'data/alignment' / d
        if not dd.is_dir():
            # v3 and rings may be files or dirs depending on era
            continue
        for p in dd.rglob('*.jsonl'):
            if 'regression' in p.name or 'candidates' in p.name:
                continue
            out.append(p)
    # top-level current files
    for name in ('alignment.jsonl', 'ernst_judson.jsonl'):
        p = ROOT / 'data/alignment' / name
        if p.exists():
            out.append(p)
    # order theory: v3 is the latest (v1/v2 frozen with reviewed errors)
    p = ROOT / 'data/alignment/order/alignment_v3.jsonl'
    if not p.exists():
        p = ROOT / 'data/alignment/order/alignment_v2.jsonl'
    if p.exists():
        out.append(p)
    return sorted(set(out))


class TestRegressionCorrections(unittest.TestCase):
    def test_regression_file_exists_and_parseable(self):
        entries = load_regressions()
        self.assertGreaterEqual(len(entries), 12)
        for e in entries:
            self.assertIn('concept', e)
            self.assertIn('correct', e)
            self.assertIn('wrong', e)

    def _rows_mentioning(self, path, concept):
        rows = []
        for line in path.read_text(encoding='utf-8', errors='replace').splitlines():
            if concept in line:
                try:
                    rows.append(json.loads(line))
                except json.JSONDecodeError:
                    pass
        return rows

    def test_no_false_absence_for_corrected_concepts(self):
        """Concepts the reviewer corrected to a real mathlib node must not
        reappear as 'none' (false absence) in any alignment version after
        their first flag."""
        entries = load_regressions()
        # concepts whose correction is a definite mathlib realization —
        # these must never again be labelled none/absent
        must_exist = {
            'transcendental-number': 'Transcendental',
            'transposition-p-cycle-generate': 'closure_prime_cycle_swap',
            # order corrections (Brief 10 A3, brief-9 review): these concepts have
            # verified mathlib realizations and must never again be empty/absent
            'boolean-theorem-classification-boolean-algebra': 'toSetOfIsAtom',
            'boolean-lemma-zero-vee': 'inf_eq_bot_of_ne',
        }
        files = alignment_files()
        self.assertTrue(files, 'no alignment files found')
        violations = []
        for concept, needle in must_exist.items():
            for fp in files:
                for row in self._rows_mentioning(fp, concept):
                    label = str(row.get('label', ''))
                    just = str(row.get('justification', '')).lower()
                    if label == 'none' and ('no ' in just or 'not ' in just or 'absence' in just):
                        violations.append(f'{concept} reverted to false absence in {fp.name}')
        self.assertEqual([], violations)

    def test_order_v2_corrected_realizations_present(self):
        """The brief-9-review order corrections must appear in alignment_v2 with
        the correct mathlib realizations, and the wrong ones must be gone."""
        fp = ROOT / 'data/alignment/order/alignment_v2.jsonl'
        if not fp.exists():
            self.skipTest('order alignment v2 not built yet')
        rows = {}
        for line in fp.read_text(encoding='utf-8').splitlines():
            row = json.loads(line)
            rows[row['judson_concept_id']] = row
        expected = {
            'boolean-theorem-classification-boolean-algebra': ('toSetOfIsAtom', 'more_general'),
            'boolean-lemma-zero-vee': ('inf_eq_bot_of_ne', 'exact'),
            'boolean-theorem-partial-order': ("Lattice.mk'", 'exact'),
            'term-boolean-supremum': ('IsLUB', 'reformulated'),
            'term-boolean-infimum': ('IsGLB', 'reformulated'),
        }
        violations = []
        for cid, (needle, label) in expected.items():
            row = rows.get(cid)
            if row is None:
                violations.append(f'{cid} missing from v2')
                continue
            reals = [str(m.get('node_id', m)) if isinstance(m, dict) else str(m)
                     for m in row.get('mathlib_realizations', [])]
            if not any(needle in r for r in reals):
                violations.append(f'{cid}: {needle} not in realizations {reals}')
            if row.get('label') != label:
                violations.append(f'{cid}: label {row.get("label")} != {label}')
        # wrong realizations must not recur
        for cid, bad in [('term-boolean-supremum', 'sSup'), ('term-boolean-infimum', 'sInf')]:
            row = rows.get(cid)
            if row:
                reals = [str(m.get('node_id', m)) if isinstance(m, dict) else str(m)
                         for m in row.get('mathlib_realizations', [])]
                # sSup as a bare node id is wrong; IsLUB may legitimately mention sSup lemmas elsewhere
                if any(r == bad or r.endswith('.' + bad) for r in reals):
                    violations.append(f'{cid}: wrong realization {bad} still primary')
        self.assertEqual([], violations)

    def test_no_wrong_lemma_reversions(self):
        """Specific wrong lemmas must not reappear as the realization of the
        corrected concept in any alignment version."""
        # real concept ids as they appear in the alignment files
        forbidden = {
            'field-isomorphism-extension-lemma': ['algEquivOfEq'],
            'galois-proposition-4': ['algEquivOfEq'],
            'splitting-field-uniqueness': ['algEquivSplittingFieldAux'],
            'splitting-field-isomorphism-extension': ['adjoin_rootSet'],
        }
        violations = []
        for fp in alignment_files():
            for line in fp.read_text(encoding='utf-8', errors='replace').splitlines():
                try:
                    row = json.loads(line)
                except json.JSONDecodeError:
                    continue
                cid = row.get('judson_concept_id', row.get('concept_id', ''))
                if cid not in forbidden:
                    continue
                reals = [str(m.get('node_id', m)) if isinstance(m, dict) else str(m)
                         for m in row.get('mathlib_realizations', [])]
                cov = row.get('coverage') or {}
                for claim in cov.get('claims', []):
                    reals.append(str(claim.get('realization', '')))
                for bad in forbidden[cid]:
                    if any(bad in r for r in reals):
                        violations.append(f'{cid}: {bad} in {fp.name}')
        self.assertEqual([], violations)

    def test_internal_implementation_not_verified(self):
        """algEquivSplittingFieldAux must not appear as a REALIZATION (in
        mathlib_realizations or coverage claims) with any verified status.
        Justification text mentioning it (e.g. documenting the correction)
        is fine."""
        violations = []
        for fp in alignment_files():
            if 'lean' not in fp.name and 'alignment' not in fp.name:
                continue
            for line in fp.read_text(encoding='utf-8', errors='replace').splitlines():
                if 'algEquivSplittingFieldAux' not in line:
                    continue
                try:
                    row = json.loads(line)
                except json.JSONDecodeError:
                    continue
                # check realization fields, not free text
                reals = [str(m.get('node_id', m)) if isinstance(m, dict) else str(m)
                         for m in row.get('mathlib_realizations', [])]
                cov = row.get('coverage') or {}
                for claim in cov.get('claims', []):
                    reals.append(str(claim.get('realization', '')))
                uses_internal = any('algEquivSplittingFieldAux' in r for r in reals)
                verified = 'verified' in str(row.get('lean_verified', ''))
                if uses_internal and verified:
                    violations.append(f'{fp.name}: internal impl equivalence still verified')
        self.assertEqual([], violations)


if __name__ == '__main__':
    unittest.main()
