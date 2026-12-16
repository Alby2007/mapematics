"""Consolidate D2 outcomes: automation + agent + disproof per top/baseline gap.

Classification rules (pre-registered in decisions.md):
- proof by direct repackaging of ONE library declaration => known_in_mathlib
  with note agent_exact_miss (the maths exists; exact? missed it for packaging reasons)
- proof requiring composition of 2+ lemmas or a construction => proved_not_in_mathlib
  (goes to D3 near-duplicate scrutiny)
- aesop-closed => proved_by_automation (own category; D3 scrutiny too)
- verified counterexample / negation proof => disproved (goes to D4)
- otherwise => open, with the documented analysis
"""
import json, os, sys

D2_CLASS = {
    # exact-misses: single-declaration repackagings (proof files in lean/predictions_v2/agent/)
    't-fiso-1': ('known_in_mathlib', 'agent_exact_miss', 'RingHom.quotientKerEquivOfSurjective'),
    't-iso-1': ('known_in_mathlib', 'agent_exact_miss', 'RingEquiv.symm'),
    't-iso-2': ('known_in_mathlib', 'agent_exact_miss', 'RingEquiv.trans'),
    't-iso-3': ('known_in_mathlib', 'agent_exact_miss', 'RingEquiv.ofBijective'),
    't-norm-1': ('known_in_mathlib', 'agent_exact_miss', 'RingHom.ker with RingHom.mem_ker'),
    't-hom-8': ('known_in_mathlib', 'agent_exact_miss', 'RingHom.range with RingHom.mem_range'),
    't-norm-3': ('known_in_mathlib', 'agent_exact_miss', 'Ideal.map with Ideal.mem_map_iff_of_surjective'),
    't-norm-4': ('known_in_mathlib', 'agent_exact_miss', 'Ideal.comap (definitional membership)'),
    't-fiso-2': ('known_in_mathlib', 'agent_exact_miss', 'RingHom.kerLift with kerLift_injective'),
    't-lin-2': ('known_in_mathlib', 'agent_exact_miss', 'LinearMap.comp'),
    't-dim-3': ('known_in_mathlib', 'agent_exact_miss', 'Module.Basis.indexEquiv'),
    't-fin-4': ('known_in_mathlib', 'agent_exact_miss', 'frobenius ring hom for ExpChar'),
    't-frac-4': ('known_in_mathlib', 'agent_exact_miss', 'IsLocalization.surj'),
    't-frac-3': ('known_in_mathlib', 'agent_exact_miss', 'IsLocalization.lift'),
    's-constructible-ring': ('known_in_mathlib', 'agent_exact_miss', 'IsLocalization.surj on nonZeroDivisors'),
    's-minpoly-char': ('known_in_mathlib', 'agent_exact_miss', 'minpoly.monic + minpoly.aeval'),
    's-ideal-intersection': ('known_in_mathlib', 'agent_exact_miss', 'sInf with Ideal.mem_sInf'),
    't-vsm-1': ('known_in_mathlib', 'agent_exact_miss', 'Module.Basis.singleton'),
    't-norm-6': ('known_in_mathlib', 'agent_exact_miss', 'Ideal.exists_maximal + IsMaximal unfolding'),
    # compositions: genuine multi-step assemblies
    't-iso-4': ('proved_not_in_mathlib', 'composition', 'map_one + units inverse transport'),
    't-fld-4': ('proved_not_in_mathlib', 'composition', 'natDegree-zero normal form + isUnit_C'),
    't-fiso-3': ('proved_not_in_mathlib', 'composition', 'injective_iff_ker_eq_bot + ofBijective'),
    't-fin-3': ('proved_not_in_mathlib', 'composition', 'Finite.isField_of_domain + FiniteField.card reshaping'),
    's-normal-quotient-ring': ('proved_not_in_mathlib', 'composition', 'manual AddSubgroup construction (near-trivial)'),
    'u-linearindependent-alghom': ('proved_not_in_mathlib', 'composition', 'coercion-as-linear-map + kernel trivial + LinearIndependent.map'),
    # automation
    't-sub-4': ('proved_by_automation', 'aesop', ''),
    't-uni-5': ('proved_by_automation', 'aesop', ''),
    # disproofs
    't-fin-1': ('disproved', 'counterexample', 'ZMod 8 units Klein four'),
    'u-closure-induction': ('disproved', 'counterexample', 'ZMod 2 multiplicative monoid, s={0}, motive x=0->y=0'),
    's-kernel-iso': ('disproved', 'counterexample', 'shift endomorphism of (Nat -> ZMod 2)'),
    # open with analysis
    't-dim-1': ('open', 'analysed', 'FALSE for general rings (IBN failure: End of infinite-dim space has finrank self != 1); counterexample formalization beyond budget'),
    't-dim-2': ('open', 'analysed', 'nontrivial case is exactly Module.finrank_mul_finrank; degenerate subsingleton-ring case blocked on missing mathlib API for trivial-ring modules'),
    't-dim-4': ('open', 'analysed', 'splitting argument requires projectivity machinery assembly beyond budget; HasRankNullity instance coverage uncertain'),
    't-dim-5': ('open', 'analysed', 'true via torsion-freeness of free modules over domains; mathlib torsion API surface uncertain within budget'),
    't-gal-2': ('open', 'analysed', 'mathematically uncertain at ring generality even to the oracle; not closable either way within budget'),
    'u-finrank-ext': ('open', 'analysed', 'true for fields by dimension argument; general commutative-ring version depends on missing rank-condition instances'),
}

def main():
    out = {}
    for rid, (outcome, method, note) in D2_CLASS.items():
        rec = {'id': rid, 'outcome': outcome, 'method': method, 'note': note}
        pf = f'lean/predictions_v2/agent/{rid}.lean'
        df = f'lean/predictions_v2/agent/{rid}_disproof.lean'
        alt = {'u-closure-induction': 'lean/predictions_v2/agent/u-closure_disproof.lean',
               's-kernel-iso': 'lean/predictions_v2/agent/s-kernel-iso_disproof.lean'}
        if os.path.exists(pf): rec['proof_file'] = pf
        if os.path.exists(df): rec['proof_file'] = df
        if rid in alt and os.path.exists(alt[rid]): rec['proof_file'] = alt[rid]
        out[rid] = rec
    with open('data/predictions_v2/d2_outcomes.json', 'w', encoding='utf-8') as f:
        json.dump(out, f, indent=1)
    from collections import Counter
    print('d2 outcomes:', Counter(r['outcome'] for r in out.values()))
    missing = [r for r, x in out.items() if 'proof_file' not in x and x['outcome'] in ('proved_not_in_mathlib', 'disproved', 'known_in_mathlib')]
    print('missing files:', missing)

if __name__ == '__main__':
    main()
