# Brief 24 exact-rational survey

Script: `scripts/brief24_survey.py`

Run:

```bash
python3 scripts/brief24_survey.py
```

Output: `data/brief24_survey.csv`, one row for every prime `5 <= q <= 300`.
All arithmetic in the script uses Python `Fraction` exact rational arithmetic.
The floating-point columns are display conveniences only.

## Quantities computed

For each `q`, `p_standard` is the smallest prime congruent to `1 mod q`, and

```text
u(p) = p/(p^2 - p + 1)
z(q) = (q^2 - q + 1)/(q^4 - q^3 + q^2 - q + 1)
B(q) = (1 - u(p_standard)) z(q) + u(p_standard).
```

For every prime `ell > q`, `p_ell` is the smallest prime congruent to
`1 mod ell`.  Since `ell` is odd, the search is over even multipliers in
`1 + k ell`.  For fixed `ell`, the function `u(p)` decreases as `p` increases,
while the displayed value is increasing in `u(p)` because its coefficient
`1 - 1/(ell^2 - ell + 1)` is positive; hence the smallest admissible `p_ell`
gives the largest value for that `ell`.  The switched-shape value is

```text
E(ell) = (1 - u(p_ell))/(ell^2 - ell + 1) + u(p_ell),
```

and `W(q)` is the largest such value found by the certified scan below.  The
constant `c(q)` is `max(B(q), W(q))`; the `shape` column records which of the
two shapes attains it.

## Tail argument for the `W` scan

Let `ell >= 3` be prime and let `p` be any prime congruent to `1 mod ell`.
Then `p = 1 + k ell` with `k` positive and even, so `p >= 2 ell + 1`.  Also

```text
u(p) = p/(p^2 - p + 1) < 1/(p - 1) <= 1/(2 ell),
```

because `p(p-1) < p^2 - p + 1`.  Since `0 < u(p) < 1`,

```text
E(ell) < 1/(ell^2 - ell + 1) + 1/(2 ell).
```

For `ell >= 3`, `2 ell < ell^2 - ell + 1`, hence
`1/(ell^2 - ell + 1) < 1/(2 ell)`, and therefore

```text
E(ell) < 1/ell.
```

The scan processes primes `ell > q` in increasing order.  After processing
`ell`, if the current best exact value `W` satisfies `ell * W >= 1`, then for
every unprocessed prime `ell' > ell`,

```text
E(ell') < 1/ell' < 1/ell <= W.
```

Thus no unprocessed prime can alter the maximum.  The column `w_tail_ell` is
the prime at which this exact inequality first holds, and `w_scanned_ell` is
the number of primes scanned.

## Coverage of the four v3 numerical hypotheses

The CSV records exact checks of:

1. `step1`: it suffices to check the smallest prime `r > q`, since
   `(r + 1)/r` decreases with `r`.
2. `nonnormal`: direct exact rational evaluation.
3. `case3`: scan primes `r > q` having a prime divisor `ell >= q` of
   `r - 1`.  For the tail, `hlmF(r) < u(r,1) < 1/(r - 1)`; once
   `1/(r - 1) <= c`, all larger `r` are covered.  `case3_tail_r` is the first
   prime at which this tail criterion holds.
4. `step4b`: covered by the definition of `c` as the maximum of the two
   shapes.  If the certified prime is `q`, then `r` is at least the smallest
   prime congruent to `1 mod q` and the value is at most `B(q)`.  If the
   certified prime is `ell > q`, the cyclic-divisor drop is at most
   `1/(ell^2 - ell + 1)`, while `r` is at least the smallest prime congruent
   to `1 mod ell`; hence the value is at most the corresponding scanned
   switched value, and therefore at most `W(q)`.  The `W` tail above covers
   every larger `ell`.

## Selected rows

| q | standard p | B(q) | W witness | W(q) | c(q) | shape |
|---:|---:|---:|---|---:|---:|---|
| 5 | 11 | 7831/57831 | (7,29) | 677/11653 | 7831/57831 | prime-prime-power |
| 7 | 29 | 31547/569371 | (11,23) | 3037/56277 | 31547/569371 | prime-prime-power |
| 13 | 53 | 610047/24372799 | (23,47) | 25945/1096641 | 610047/24372799 | prime-prime-power |
| 17 | 103 | 10965035/828802667 | (23,47) | 25945/1096641 | 25945/1096641 | prime-prime |
| 19 | 191 | 2401937/299533817 | (23,47) | 25945/1096641 | 25945/1096641 | prime-prime |
| 23 | 47 | 13677319/580075503 | (29,59) | 7333/397557 | 13677319/580075503 | prime-prime-power |

The complete table is the CSV.  No statement is made here about primes outside
the scanned range `5 <= q <= 300`.
