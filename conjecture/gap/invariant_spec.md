# Invariant specification — Brief 14 freeze-1 candidate (pre-freeze draft)

## Junk-value policy (binding, per reviewer correction + Alby's instruction)

Every invariant below is tagged **total** (defined and meaningful for every group) or
**conditional** (meaningful only on a subdomain). Conditional invariants are stored as
empty (NA) outside their domain — NEVER folded to 0. Conjecture fitting and falsification
treat any group with an NA in an involved invariant as OUTSIDE THE DOMAIN OF DISCOURSE:
excluded from the fit and incapable of falsifying, with the exclusion counted and reported.
The brief-specified "0 if not nilpotent" column is kept as `nil_class_zero_conv` for
comparability but is NEVER used in generation or evaluation — it exists precisely to
demonstrate the junk-value hazard.

## Numbers

| column | domain | notes |
|---|---|---|
| n | total | order |
| k | total | NrConjugacyClasses |
| z | total | order of center |
| derived_order | total | order of commutator subgroup G' |
| abelianization | total | order of G/G' |
| exponent | total | |
| nr_subgroups | total | lattice count — expensive, per-group cap |
| nr_normal_subgroups | total | |
| nr_maximal_subgroups | total | |
| nr_cyclic_subgroups | total | computed as sum over d of (elements of order d)/phi(d) |
| nr_involutions | total | elements of order 2 |
| nr_element_orders | total | distinct element orders |
| psi | total | sum of element orders |
| d_g | total | minimal number of generators |
| derived_length | **conditional: solvable** | NA for non-solvable — junk hazard |
| nil_class | **conditional: nilpotent** | NA for non-nilpotent — junk hazard |
| nil_class_zero_conv | total (DISPLAY ONLY) | the brief's 0-convention, hazard demonstration |
| frattini_order | total | order of Frattini subgroup |
| fitting_order | total | order of Fitting subgroup |
| sylow_min | total | number of Sylow p-subgroups, smallest prime divisor |
| sylow_max | total | same for largest prime divisor |
| aut_order | **conditional: computed** | NA where Aut computation timed out/failed |

## Derived (computed Python-side, total unless inputs NA)

| column | notes |
|---|---|
| comm_prob | k/n |
| psi_ratio | psi(G)/psi(C_n) — psi(C_n) computed exactly |
| k_ratio | k(G)/k(C_n) = k/n (same as comm_prob for cyclic k=n — note: duplicates, kept as separate named invariant only if distinct) |
| subs_ratio | nr_subgroups(G)/nr_subgroups(C_n) |

## Booleans (total)

abelian, cyclic, nilpotent, supersolvable, solvable, perfect, simple, p_group, normal_sylow

## Stress families

symmetric/alternating n<=8, dihedral, dicyclic, generalized quaternion, PSL(2,q) small q,
selected direct products — computed with the same script, tagged family=...
