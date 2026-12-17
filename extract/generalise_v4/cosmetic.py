"""Brief 12 A3: cosmetic-weakening detector.

A candidate is cosmetic_risk when the weakened class is recoverable from the
statement's other hypotheses — the weakening covers no new mathematical objects.

Rules (each documented with its mathlib witness):
1. `AddCommMonoid M` + `Module R M` with `Ring R` (or CommRing) present:
   recovers `AddCommGroup M` via `Module.addCommMonoidToAddCommGroup`
   (a module over a ring is always an additive group — subtraction comes
   from the ring's -1 acting).
2. `Monoid G` + `Finite G`/`Fintype G` + left-cancel structure:
   a finite cancellative monoid is a group. (The cancel hypothesis may be
   ambient — e.g. IsCancelMul — or embedded in the class the monoid came from.)
3. `NoZeroDivisors R` + `Nontrivial R` on a `CommRing R`:
   recovers `IsDomain R` via `NoZeroDivisors.to_isDomain` — IsDomain on a
   commutative ring IS nontrivial + no-zero-divisors.

Detection is textual on the weakened statement, matching the pipeline's
textual nature. A PROVED candidate flagged cosmetic_risk is labelled
`cosmetic`, not `generalisation_proved` — it proves nothing new.
"""
import re


def has_class(stmt, cls):
    return bool(re.search(r'(?<![A-Za-z])(?:AddComm|Add|Comm)?' + re.escape(cls) + r'(?![A-Za-z])', stmt))


def cosmetic_flags(stmt):
    """Return list of (rule_id, explanation) for a weakened statement."""
    flags = []
    # rule 1: module over a ring recovers the additive group
    if (re.search(r'AddCommMonoid\s+\w', stmt) or re.search(r'\[\s*inst[^\]]*AddCommMonoid', stmt)):
        if re.search(r'Module\s+\w+\s+\w|_root_\.Module', stmt) or 'Module' in stmt:
            if has_class(stmt, 'Ring') or has_class(stmt, 'CommRing') or 'CommRing' in stmt or re.search(r'(?<![A-Za-z])Ring(?![A-Za-z])', stmt):
                flags.append(('cosmetic-module-over-ring',
                              'AddCommMonoid M with Module R M and (Comm)Ring R recovers AddCommGroup M '
                              '(Module.addCommMonoidToAddCommGroup) — no new objects'))
    # rule 2: finite cancellative monoid is a group
    if re.search(r'(?<![A-Za-z])Monoid\s+\w', stmt) or has_class(stmt, 'Monoid'):
        has_finite = bool(re.search(r'(Fintype|Finite)\s+\w', stmt))
        has_cancel = bool(re.search(r'(IsLeftCancelMul|IsCancelMul|LeftCancelMonoid|CancelMonoid|IsLeftCancel|IsRightCancel)', stmt))
        if has_finite and has_cancel:
            flags.append(('cosmetic-finite-cancel-monoid',
                          'finite cancellative monoid is a group — the weakening to Monoid is empty'))
    # rule 3: NoZeroDivisors + Nontrivial + CommRing recovers IsDomain.
    # Conservative: Nontrivial must be explicit — pos27 (brief 11) showed the
    # trivial ring is real content when nontriviality is not guaranteed.
    if (has_class(stmt, 'NoZeroDivisors') and (has_class(stmt, 'CommRing') or 'CommRing' in stmt)
            and re.search(r'(?<![A-Za-z])Nontrivial', stmt)):
        flags.append(('cosmetic-nozerodivisors-commring',
                      'NoZeroDivisors + Nontrivial on a CommRing recovers IsDomain '
                      '(NoZeroDivisors.to_isDomain) — no new objects'))
    return flags


if __name__ == '__main__':
    # smoke checks
    s1 = '∀ {R} [CommRing R] {M} [inst_1 : AddCommMonoid M] [inst_2 : _root_.Module R M] (f : M →ₗ[R] M), True'
    print('rule1 fires:', cosmetic_flags(s1) != [])
    s2 = '∀ {G} [Monoid G] [Fintype G] [IsLeftCancelMul G], True'
    print('rule2 fires:', len(cosmetic_flags(s2)) > 0)
    s3 = '∀ {R} [CommRing R] [NoZeroDivisors R], True'
    print('rule3 fires:', len(cosmetic_flags(s3)) > 0)
