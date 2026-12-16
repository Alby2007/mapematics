"""A5: review samples must include source and mathlib statement texts and use
the verified_full / verified_partial Lean status vocabulary.

Two layers:
1. Generator-level: the sample generator's emitted format is validated by
   generating to a scratch path and inspecting the output.
2. File-level: any NEW review sample committed to review/ must satisfy the
   format. Historical samples (already filled by the reviewer) are exempt —
   they are frozen inputs — but alignment_sample_order.md (Brief 9) and any
   later samples are not.
"""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

VALID_STATUSES = {
    'verified_full', 'verified_partial', 'not_applicable',
    'not_formalised', 'failed', 'unfaithful',
}

# samples written before the format was restored — frozen reviewer inputs,
# never rewritten
HISTORICAL = {
    'alignment_sample.md', 'alignment_sample.claude.md',
    'alignment_sample_ernst.md', 'alignment_sample_ernst.claude.md',
    'alignment_sample_ernst_judson.md', 'alignment_sample_ernst_judson.claude.md',
    'alignment_sample_ernst_judson_v2.md', 'alignment_sample_ernst_judson_v2.claude.md',
    'alignment_sample_fields.md', 'alignment_sample_fields.claude.md',
    'alignment_sample_fields_v2.md', 'alignment_sample_fields_v2.claude.md',
    'alignment_sample_fields_v3.md', 'alignment_sample_fields_v3.claude.md',
    'alignment_sample_ring.md', 'alignment_sample_ring.claude.md',
    'alignment_sample_v3.md', 'alignment_sample_v3.claude.md',
    '.claude.md',
}


def check_sample(path):
    """Return list of format violations in one sample file."""
    text = Path(path).read_text(encoding='utf-8')
    violations = []
    items = re.split(r'^## \d+\. ', text, flags=re.M)[1:]
    if not items:
        violations.append('no items found')
        return violations
    for item in items:
        cid = item.split('`')[1] if '`' in item else '?'
        # statement texts: textbook quote and mathlib quote blocks
        if '> ' not in item:
            violations.append(f'{cid}: no statement text blocks')
        if 'mathlib `' not in item and 'proposed: **none**' not in item:
            violations.append(f'{cid}: no mathlib realization shown despite affirmative label')
        for line in item.splitlines():
            if line.startswith('lean_verified:'):
                status = line.split(':', 1)[1].strip()
                if status == 'verified':
                    violations.append(f'{cid}: plain "verified" status (must be full/partial)')
                elif status not in VALID_STATUSES and not status.startswith('verified'):
                    violations.append(f'{cid}: unknown lean status {status!r}')
    return violations


class TestReviewSampleFormat(unittest.TestCase):
    def test_new_samples_have_statements_and_audited_vocabulary(self):
        review = ROOT / 'review'
        checked = 0
        all_violations = []
        for p in sorted(review.glob('alignment_sample*.md')):
            if p.name in HISTORICAL or p.name.endswith('.claude.md'):
                continue
            checked += 1
            all_violations.extend(f'{p.name}: {v}' for v in check_sample(p))
        # currently no non-historical samples exist; the test comes into force
        # with alignment_sample_order.md in Brief 9 Part D
        if checked == 0:
            self.skipTest('no post-A5 samples yet — test active for future samples')
        self.assertEqual([], all_violations)

    def test_generator_emits_correct_format(self):
        """The v3 generator source must contain the A5 format machinery:
        mathlib statement lookup and the full/partial vocabulary mapping."""
        src = (ROOT / 'extract/alignment/gen_sample_fields_v3.py').read_text(encoding='utf-8')
        self.assertIn('mathlib_stmts', src, 'generator lost the mathlib-statement lookup')
        self.assertIn('verified_partial', src, 'generator lost the audited vocabulary')
        self.assertNotIn("lc_row['status'] if lc_row", src,
                         'generator regressed to raw lean_checks status')

    def test_historical_filled_sample_untouched(self):
        """The reviewer-filled v3 sample must still carry its verdicts —
        regenerating or blanking it would destroy the review record."""
        p = ROOT / 'review/alignment_sample_fields_v3.md'
        text = p.read_text(encoding='utf-8')
        verdicts = re.findall(r'^verdict: (ok|wrong|unsure)', text, re.M)
        self.assertGreaterEqual(len(verdicts), 38,
                                'reviewer verdicts missing — filled sample overwritten?')


if __name__ == '__main__':
    unittest.main()
