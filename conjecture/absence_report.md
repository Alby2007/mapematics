# Absence-claim protocol — guided mapping correction

Reviewer-caught pre-freeze correction. Every `null` and loose entry in the original
guided_mapping.yaml searched against concept inventories by id, name, alias and
description substring. Files searched:

```
data/concepts/v3/concepts.jsonl
data/concepts/v3.1/concepts.jsonl
data/concepts/concepts.jsonl
data/concepts/judson_concepts.jsonl
```

## k (original: null)

- search `conjugacy class`: 2 hits — `class-equation`, `conjugacy-class`
- search `conjugacy`: 5 hits — `actions-example-conjugacy-class-d4`, `actions-example-conjugacy-class-s3`, `actions-example-conjugacy-class-sn`, `class-equation`, `conjugacy-class`
- search `class equation`: 1 hits — `class-equation`
- search `number of classes`: 0 hits

verdict: CONCEPTS EXIST — mapping must be corrected

## comm_prob (original: null)

- search `commuting probability`: 0 hits
- search `conjugacy`: 5 hits — `actions-example-conjugacy-class-d4`, `actions-example-conjugacy-class-s3`, `actions-example-conjugacy-class-sn`, `class-equation`, `conjugacy-class`
- search `centralizer`: 1 hits — `centralizer`
- search `centraliser`: 0 hits
- search `class equation`: 1 hits — `class-equation`

verdict: CONCEPTS EXIST — mapping must be corrected

## d_g (original: null)

- search `generating set`: 2 hits — `finitely-generated`, `generating-set`
- search `minimal generators`: 0 hits
- search `generators`: 2 hits — `cyclic-corollary-mod-n-generators`, `generating-set`
- search `rank of group`: 0 hits

verdict: CONCEPTS EXIST — mapping must be corrected

## frattini_order (original: null)

- search `frattini`: 0 hits
- search `non-generator`: 0 hits

verdict: absence confirmed

## fitting_order (original: null)

- search `fitting`: 0 hits
- search `fittings subgroup`: 0 hits
- search `nilpotent radical`: 0 hits

verdict: absence confirmed

## perfect (original: null)

- search `perfect group`: 0 hits
- search `perfect`: 0 hits

verdict: absence confirmed

## nilpotent (original: null)

- search `nilpotent`: 1 hits — `nilpotent-group`
- search `nilpotency class`: 0 hits
- search `upper central series`: 0 hits
- search `lower central series`: 0 hits

verdict: CONCEPTS EXIST — mapping must be corrected

## gprime (original: quotient-group (loose))

- search `commutator subgroup`: 2 hits — `commutator-subgroup`, `derived-series`
- search `commutator`: 3 hits — `commutator-subgroup`, `derived-series`, `sylow-theorem-commutator-subgroup-theorem`
- search `derived subgroup`: 1 hits — `commutator-subgroup`

verdict: CONCEPTS EXIST — mapping must be corrected

## derived_length (original: solvable-group (loose))

- search `derived series`: 1 hits — `derived-series`
- search `derived length`: 0 hits
- search `solvable series`: 0 hits
- search `soluble`: 1 hits — `solvable-group`

verdict: CONCEPTS EXIST — mapping must be corrected

## supersolvable (original: solvable-group (loose))

- search `supersolvable`: 0 hits
- search `supersoluble`: 0 hits

verdict: absence confirmed

## even_order (original: finite-group (loose))

- search `even order`: 0 hits
- search `order parity`: 0 hits
- search `involution`: 0 hits
- search `cauchy theorem`: 0 hits

verdict: absence confirmed

## nr_cyclic_subgroups (original: cyclic-theorem-6 (loose))

- search `cyclic subgroup`: 1 hits — `cyclic-subgroup`
- search `cyclic`: 30 hits — `cycle`, `cyclic-corollary-1`, `cyclic-corollary-mod-n-generators`, `cyclic-example-2n`, `cyclic-example-complex-add`, `cyclic-example-polar`

verdict: CONCEPTS EXIST — mapping must be corrected

## n (original: finite-group)

- search `finite group`: 4 hits — `cayley-table`, `finite-group`, `infinite-group`, `order-of-group`
- search `order of group`: 0 hits
- search `group order`: 1 hits — `order-of-group`

verdict: CONCEPTS EXIST — mapping must be corrected

## sylow_min (original: first-sylow-theorem)

- search `sylow`: 20 hits — `example-group-99-subgroups`, `example-z15`, `first-sylow-theorem`, `second-sylow-theorem`, `sylow-corollary-1`, `sylow-example-5-sylow-subgroups`

verdict: CONCEPTS EXIST — mapping must be corrected

## psi (original: order-of-element)

- search `sum of element orders`: 0 hits
- search `element orders`: 0 hits

verdict: absence confirmed
