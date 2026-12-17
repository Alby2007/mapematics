"""Brief 12 Part B: Tier 2 — automatic counterexample instantiation.

Design: instantiation happens in generated Lean, not in Python. Python parses the
frozen weakened statement (uniform `∀ binders, body` shape), substitutes the
primary type variable with a witness type, drops that variable's instance binders
(typeclass inference re-finds them on the concrete witness), and emits:

  - finite witnesses: `example : ¬ ∀ remaining, body := by decide` (decide
    enumerates the finite type itself — no probe list needed);
  - any witness with probe values: `example : ∃ probes, ¬ body` closed by
    `refine ⟨values, ?_⟩` followed by the fixed tactic list.

Every generated attempt is logged: candidate, witness, probe values, tactic,
result, time. A hit must pass the faithfulness check (re-parse: the instantiated
statement is the frozen one modulo the witness substitution).
"""
import re


def split_binders(stmt):
    """Split `∀ binders, body` into (binder-group list, body). Bracket-depth scan."""
    s = stmt.strip()
    if not s.startswith('∀'):
        return [], s
    i = 1
    depth = 0
    groups = []
    cur = ''
    started = False
    while i < len(s):
        ch = s[i]
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            depth -= 1
        if ch == ',' and depth == 0:
            if cur.strip():
                groups.append(cur.strip())
            return groups, s[i + 1:].strip()
        cur += ch
        started = True
        # heuristic: a space at depth 0 followed by a bracket starts a new group
        if ch == ' ' and depth == 0:
            if cur.strip():
                groups.append(cur.strip())
                cur = ''
        i += 1
    return groups, ''


def parse_binder(group):
    """Classify one binder group. Returns dict with kind/names/type."""
    g = group.strip()
    out = {'raw': g, 'kind': 'unknown', 'names': [], 'type': ''}
    if not g or g[0] not in '([{':
        # bare variable like `n` — rare; treat as value
        out['kind'] = 'value'
        out['names'] = g.split()
        return out
    close = {'(': ')', '[': ']', '{': '}'}[g[0]]
    inner = g[1:g.rindex(close)]
    if ':' in inner:
        left, right = inner.split(':', 1)
        names = left.strip().split()
        out['type'] = right.strip()
        if g[0] == '[':
            out['kind'] = 'instance'
            out['names'] = []
        elif right.strip().startswith('Type'):
            out['kind'] = 'type'
            out['names'] = names
        else:
            out['kind'] = 'value'
            out['names'] = names
    else:
        # instance without name, e.g. [I.IsTwoSided] or [Finite G]
        out['kind'] = 'instance'
        out['type'] = inner.strip()
    return out


def parse_statement(stmt):
    groups, body = split_binders(stmt)
    return [parse_binder(g) for g in groups], body


def instantiate(stmt, witness_type, primary_var=None):
    """Substitute the primary type variable with the witness type.

    Returns (instantiated_forall_prefix, body, report) where the prefix is the
    remaining binders text. Drops instance binders that mention the primary var
    (typeclass inference re-synthesises them on the concrete witness)."""
    binders, body = parse_statement(stmt)
    if primary_var is None:
        tvars = [b for b in binders if b['kind'] == 'type']
        if not tvars or not tvars[0]['names']:
            return None, body, {'error': 'no type variable found'}
        primary_var = tvars[0]['names'][0]
    report = {'primary_var': primary_var, 'dropped_instances': [], 'kept_binders': []}
    keep = []
    for b in binders:
        if b['kind'] == 'type' and primary_var in b['names']:
            # drop the type binder itself (the variable becomes concrete)
            b['names'].remove(primary_var)
            if b['names']:
                keep.append(b)
            continue
        if b['kind'] == 'instance' and re.search(r'(?<![A-Za-z0-9_.])' + re.escape(primary_var) + r'(?![A-Za-z0-9_])', b['type']):
            report['dropped_instances'].append(b['type'])
            continue
        keep.append(b)
        report['kept_binders'].append(b['raw'][:60])
    # textual substitution of the primary variable everywhere else.
    # compound witness types need parentheses in application positions
    atomic = re.fullmatch("[A-Za-z0-9_.']+", witness_type) is not None
    wt = witness_type if atomic else f'({witness_type})'
    def subst(text):
        return re.sub(r'(?<![A-Za-z0-9_.])' + re.escape(primary_var) + r'(?![A-Za-z0-9_])', wt, text)
    newbinders = []
    for b in keep:
        raw = subst(b['raw'])
        newbinders.append(raw)
    newbody = subst(body)
    prefix = ' '.join(newbinders)
    return prefix, newbody, report


def gen_finite_refutation(stmt, witness_type, tactic='decide'):
    """Finite witness: the negation is decidable by enumeration."""
    prefix, body, report = instantiate(stmt, witness_type)
    if prefix is None:
        return None, report
    forall_part = f'∀ {prefix}, {body}' if prefix else body
    lean = f'example : ¬ ({forall_part}) := by\n  {tactic}'
    return lean, report


def gen_probe_refutation(stmt, witness_type, probe_vars, tactic):
    """Probe witness: existential over the probe variables.

    probe_vars: list of (varname, value) to instantiate existentially.
    Remaining value variables must all be probed for the ∃ form to close the type."""
    prefix, body, report = instantiate(stmt, witness_type)
    if prefix is None:
        return None, report
    binders, _ = parse_statement(stmt)
    # after instantiation the remaining binders live in prefix text; the existential
    # uses the same binder names with probed values
    values = [v for _, v in probe_vars]
    exists_part = f'∃ {prefix}, ¬ ({body})' if prefix else f'¬ ({body})'
    inner = ' ∧ '.join(['True'] * 0)  # placeholder unused
    lean = (f'example : {exists_part} := by\n'
            f'  refine ⟨' + ', '.join(values) + ', ?_⟩\n'
            f'  {tactic}')
    return lean, report
