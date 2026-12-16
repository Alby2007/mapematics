"""Brief 10 A4 tests: exclusion rule correctness and inventory compliance."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path('extract/generalise').resolve()))
from source_rules import is_compiler_generated


def test_exclusion_rule_catches_compiler_names():
    assert is_compiler_generated('Con.subgroup._proof_1')
    assert is_compiler_generated('Con.subgroup._proof_3')
    assert is_compiler_generated('InvMemClass.coe_inv._simp_2')
    assert is_compiler_generated('Subgroup.toCommGroup._proof_1')
    assert is_compiler_generated('Some.thing._eq_2')
    assert is_compiler_generated('X.match_1')


def test_exclusion_rule_keeps_human_names():
    assert not is_compiler_generated('FiniteField.card')
    assert not is_compiler_generated('orderOf_dvd_natCard')
    assert not is_compiler_generated('Polynomial.isUnit_iff_degree_eq_zero')
    assert not is_compiler_generated('IsAtom.inf_eq_bot_of_ne')
    assert not is_compiler_generated('SubgroupClass.toCommGroup')


def test_v1_trivial_rows_would_have_been_excluded():
    """Regression: the four trivial Brief 9 rows all carry _proof_N names."""
    rows = [json.loads(l) for l in open('data/generalise/final_outcomes_v2.jsonl', encoding='utf-8')]
    trivial = [r for r in rows if r['outcome'] == 'trivial']
    assert len(trivial) == 4
    for r in trivial:
        src = r['id'].split('|')[0]
        assert is_compiler_generated(src), f'{src} should be excluded'
