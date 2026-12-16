"""Check that every number in paper/report.md appears in a cited repo file.

The test extracts numeric tokens (percentages, fractions, ratios, counts)
from the report body and verifies each appears verbatim in at least one of
the files cited in the Appendix A table. Commonplace numbers (section
numbers, brief ordinals 1-9, list indices) are excluded.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent


def load_cited_files(report_text):
    # parse the appendix table for backtick-quoted file paths
    cited = set()
    in_appendix = False
    for line in report_text.splitlines():
        if line.startswith('## Appendix A'):
            in_appendix = True
        if in_appendix:
            for m in re.finditer(r'`([^`]+\.(?:md|jsonl?|txt|lean))`', line):
                cited.add(m.group(1))
    return cited


def numbers_in(text):
    # percentages, fractions a/b, decimals, multi-digit counts
    pats = re.findall(r'\b\d+(?:\.\d+)?%|\b\d+/\d+\b|\b\d+\.\d+\b|\b\d{2,}\b', text)
    return set(pats)


def main():
    report = (ROOT / 'paper/report.md').read_text(encoding='utf-8')
    # exclude the appendix itself from number extraction (it lists sources)
    body = report[:report.find('## Appendix A')]
    cited = load_cited_files(report)
    if not cited:
        print('FAIL: no cited files found in appendix')
        return 1
    missing_files = [c for c in sorted(cited) if not (ROOT / c).exists()]
    if missing_files:
        print('FAIL: cited files missing:', missing_files)
        return 1
    corpus = ''
    for c in sorted(cited):
        corpus += (ROOT / c).read_text(encoding='utf-8', errors='replace')
    nums = numbers_in(body)
    # exclude structural numbers: brief ordinals, section numbers, years, small integers
    allow = {'1', '2', '3', '4', '5', '6', '7', '8', '9', '2026', '100',
             '3.1', '3.2', '3.3', '3.4', '3.5'}  # section numbers
    missing = sorted(n for n in nums if n not in allow and n not in corpus)
    if missing:
        print(f'FAIL: {len(missing)} numbers in report not found in cited files:')
        for n in missing:
            print(' ', n)
        return 1
    print(f'PASS: all {len(nums - allow)} report numbers appear in cited files '
          f'({len(cited)} files)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
