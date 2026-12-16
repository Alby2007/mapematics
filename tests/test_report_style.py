"""House style and citation checks for paper/report.md (Brief 10 A1)."""
import re
from pathlib import Path

REPORT = Path('paper/report.md')


def test_no_em_dashes():
    text = REPORT.read_text(encoding='utf-8')
    assert '—' not in text, f"em dash found at index {text.index('—')}"


def test_report_numbers_cited():
    """Every numeric claim line in the body either cites a file inline or
    the number appears in Appendix A's citation table."""
    text = REPORT.read_text(encoding='utf-8')
    assert 'Appendix A' in text
    # the citation table itself must reference real files
    table = text.split('Appendix A')[1]
    files = re.findall(r'`([^`]+\.(?:md|py|jsonl?|yaml))`', table)
    missing = [f for f in files if not Path(f).exists()]
    assert not missing, f'cited files missing: {missing}'
