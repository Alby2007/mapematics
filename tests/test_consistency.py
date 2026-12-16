"""Brief 10 A5: the consistency checker itself works, and this brief's outputs
must pass it. findings-9 is frozen; its scan is recorded as an artifact
demonstrating the checker catches the ZMod 6 row the review found."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


class TestConsistencyChecker(unittest.TestCase):
    def test_checker_flags_zmod6_row_in_findings9(self):
        """The retrospective scan of frozen findings-9 must include the
        ZMod 6 row the independent review caught."""
        scan = ROOT / 'data/consistency_findings9_scan.txt'
        self.assertTrue(scan.exists(), 'run the scan first')
        txt = scan.read_text(encoding='utf-8')
        self.assertIn('ZMod 6', txt)
        self.assertIn('holds', txt)

    def test_findings10_rows_consistent(self):
        """findings-10 (once it exists) must pass the checker."""
        f10 = ROOT / 'docs/findings-10.md'
        if not f10.exists():
            self.skipTest('findings-10 not written yet')
        p = subprocess.run(
            [sys.executable, 'extract/consistency/check_findings.py', 'docs/findings-10.md'],
            capture_output=True, text=True, cwd=ROOT)
        self.assertEqual(p.returncode, 0, p.stdout[-1500:])


if __name__ == '__main__':
    unittest.main()
