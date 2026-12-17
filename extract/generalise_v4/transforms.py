"""Brief 12: operators v4 typeclass transforms.
Fix (A2): tc-field-to-commring-domain inserts BOTH CommRing and IsDomain —
the v3 transform inserted only CommRing, dropping the domain hypothesis in
5 of 6 candidates and invalidating the pos24 refutation.

The insertion mechanic: when Field X is replaced, the new binder text is
`[CommRing X] [IsDomain X]` — a single substitution producing both binders.
"""
import re

TC_TRANSFORMS_V4 = {
    'tc-field-to-divisionring': [('Field', 'DivisionRing')],
    'tc-field-to-commring-domain': [('Field', 'CommRing')],
    'tc-divisionring-to-ring': [('DivisionRing', 'Ring')],
    'tc-commring-to-ring': [('CommRing', 'Ring')],
    'tc-isdomain-to-nozerodivisors': [('IsDomain', 'NoZeroDivisors')],
    'tc-commgroup-to-group': [('CommGroup', 'Group')],
    'tc-group-to-divisionmonoid': [('Group', 'DivisionMonoid')],
    'tc-group-to-monoid': [('Group', 'Monoid')],
}

# operators whose substitution emits additional binders after the replacement
EXTRA_BINDERS = {
    'tc-field-to-commring-domain': 'IsDomain',
}


def transform_typeclass_v4(stmt, op_id):
    """Apply textual typeclass substitution, v4. Returns weakened statement or None.
    Identical to the v3 mechanism except: when the operator has EXTRA_BINDERS,
    an additional binder `[Extra X]` is inserted immediately after the replaced
    binder's closing bracket."""
    pairs = TC_TRANSFORMS_V4[op_id]
    out = stmt
    changed = False
    for old, new in pairs:
        pat = re.compile(r'(\[[^\]:]*?:\s*)?' + re.escape(old) + r'(\s)([^\]\s]*)')
        m = pat.search(out)
        if m:
            var = m.group(3)
            # v3-style in-place class-name replacement
            out = out[:m.start(0)] + (m.group(1) or '') + new + m.group(2) + var + out[m.end(0):]
            extra = EXTRA_BINDERS.get(op_id)
            if extra:
                # find the closing bracket of this binder and insert after it
                idx = out.find(']', m.start(0))
                if idx >= 0:
                    out = out[:idx + 1] + f' [{extra} {var}]' + out[idx + 1:]
            changed = True
    if not changed:
        return None
    return out


def strip_add(cls):
    for pre in ('AddComm', 'Add', 'Comm'):
        if cls.startswith(pre):
            return cls[len(pre):]
    return cls
