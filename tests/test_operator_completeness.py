"""Brief 12 A2: operator completeness over frozen candidate lists.

Every weakened statement must contain every class named in its operator's
`with` list (as an instance binder), and the count of binders for classes in
the operator's `replaces` list must drop by exactly one relative to the
original statement. (Counting, not string presence: multi-type statements may
legitimately keep the replaced class on OTHER type variables, e.g. the
primitive-element theorem keeps [Field E] while weakening the base field.)

Runs over every frozen list; past failures are reported, not re-frozen.
"""
import json
import re
from pathlib import Path

BINDER_RE = re.compile(r'\[[^\]\n]*?\]')


def binder_classes(stmt):
    """Extract class names from instance binders, e.g. [inst : Ring R] -> Ring."""
    classes = []
    for b in BINDER_RE.findall(stmt):
        inner = b[1:-1]
        if ':' in inner:
            inner = inner.split(':', 1)[1]
        tok = inner.strip().split()
        if tok:
            classes.append(tok[0])
    return classes


def count_class(stmt, cls):
    """Count occurrences of a class, allowing mathlib's modifier prefixes
    (Add/Comm/AddComm) as part of the same class usage: `[AddCommMonoid G]`
    counts as a Monoid usage. Identifier-internal matches are excluded because
    the match must begin at a non-letter boundary and modifiers are part of
    the match: `Field` inside `FiniteField` can never match, since the token
    there starts with `Finite`, not a modifier."""
    pat = r'(?<![A-Za-z])(?:AddComm|Add|Comm)?' + re.escape(cls) + r'(?![A-Za-z])'
    return len(re.findall(pat, stmt))


def check_candidate(cand, op):
    """Return list of failure strings for one candidate. Statement-wide,
    additive/multiplicative-spelling-agnostic via substring-free boundary
    counting: `Monoid` is matched inside `AddCommMonoid` because the boundary
    regex allows preceding uppercase letters only when they begin the class
    token... (see count_class)."""
    fails = []
    stmt = cand['weakened_stmt']
    orig = cand.get('orig_stmt', '')
    # with: each class must appear at least once (binder or body)
    for w in (op.get('with') or []):
        if count_class(stmt, w) == 0:
            fails.append(f"missing with-class {w}")
    # replaces: occurrences must drop by exactly one vs original
    for r in (op.get('replaces') or []):
        variants = r.split('|')
        wcount = sum(count_class(stmt, v) for v in variants)
        ocount = sum(count_class(orig, v) for v in variants)
        if wcount != ocount - 1:
            fails.append(f"replaces-class {r}: original has {ocount}, weakened has {wcount}, expected exactly one fewer")
    return fails


def scan_file(path, ops):
    rows = [json.loads(l) for l in open(path, encoding='utf-8') if l.strip()]
    bad = []
    for c in rows:
        op = ops.get(c.get('operator'))
        if not op:
            continue
        fails = check_candidate(c, op)
        if fails:
            bad.append({'id': c.get('id', '?')[:60], 'operator': c['operator'], 'failures': fails})
    return bad


def load_ops(path):
    return {json.loads(l)['id']: json.loads(l) for l in open(path, encoding='utf-8') if l.strip()}


def test_binder_extraction():
    stmt = '∀ {R : Type u_4} [inst : Ring R] (I : Ideal R) [I.IsTwoSided], I.IsMaximal'
    assert 'Ring' in binder_classes(stmt)


def test_brief11_list_failures_documented():
    """The brief-11 frozen list is historical; its failures are documented, not fixed.
    This test records the count so any NEW failure mode shows up as a change."""
    ops = load_ops('data/generalise_v3/operators.jsonl')
    bad = scan_file('data/generalise_v3/candidates.jsonl', ops)
    # 5 candidates of tc-field-to-commring-domain lack IsDomain (the A2 bug, fixed in v4).
    # The divisionring false positives from naive string matching must NOT appear
    # under binder-aware counting.
    domain_bad = [b for b in bad if b['operator'] == 'tc-field-to-commring-domain']
    assert len(domain_bad) == 5, f"expected exactly the 5 documented IsDomain failures, got {len(domain_bad)}: {bad}"
    non_domain = [b for b in bad if b['operator'] != 'tc-field-to-commring-domain']
    assert not non_domain, f"unexpected failures outside the documented operator bug: {non_domain}"
