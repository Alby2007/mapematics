# Brief 15 — findings: a threshold atlas for finite groups

Date: 2026-12-17. Branch `master`. Freeze tags `brief-15-freeze-data`, `brief-15-freeze-atlas`.

**Headline.** FINAL-PENDING

## 1. Calibration (reported first, per protocol)

| row | expected | computed | status |
|---|---|---|---|
| cp > 5/8 ⇒ abelian (Gustafson) | 5/8 | 5/8 | exact — extremal D8 (8,3), Q8 (8,4) + isoclinic order-16 family |
| cp > 1/2 ⇒ nilpotent | 1/2 | 1/2 | exact — extremal S3 (6,1) |
| cp > 1/3 ⇒ supersolvable (BMNS) | 1/3 | 1/3 | exact — extremal A4 (12,3) |
| cp > 1/12 ⇒ solvable | 1/12 | 1/12 | exact — extremal A5 (60,5) |
| odd order cp > 11/75 ⇒ supersolvable (BMNS) | 11/75 | 11/75 | exact — extremal (75,2) = (C5×C5)⋊C3 |
| psi_ratio > 7/11 ⇒ cyclic (HLM) | 7/11 | 7/11 | exact — extremal C2×C2 (4,2) family |
| inv_ratio > 3/4 ⇒ elementary abelian (Miller/Wall) | 3/4 | 95/127 | different value, explained below |

**Gate: 6/7 exact — PASS (needed 5).** The one different value is the strongest
validation in the table: the universal sharp constant 3/4 is a *supremum never attained* —
the Miller/Wall sharpness family D8 × E approaches it from below as E grows. Within the
training window (orders ≤ 255) the largest attainable value is (6·16 − 1)/(128 − 1) =
95/127 at D8 × (C2)^4 = SmallGroup(128, 2320) — exactly what the data-driven computation
returned, extremal family included. The finite-window threshold is the correct
discretization of the published theorem.

Beyond the frozen rows, the atlas independently reproduced every published constant in
the literature families checked:

- **Joseph 1969**: cp ⇒ abelian under smallest-prime p: exactly (p²+p−1)/p³ for
  p = 2 (5/8), 3 (11/27), 5 (29/125) — extremals at order p³.
- **Martínez 2023**: cp ⇒ nilpotent under smallest-prime 3: exactly 5/21, extremal
  C7⋊C3 (21,1) — the paper's own motivating example; under smallest-prime 5: 7/55 at
  C11⋊C5. The atlas re-derived the paper's number-theoretic sharp values from data.
- **Heffernan–MacHale–Ní Shé 2014**: cp > 7/24 ⇒ metabelian — exact, extremal (24,3).
- **Azad–Khosravi / HLM**: psi_ratio > 211/1617 ⇒ solvable — exact, extremal A5.
- Elementary rows: z_ratio > 1/4 ⇒ abelian (G/Z cyclic argument, sharp at D8/Q8),
  ab_ratio > 1/2 ⇒ abelian (|G′| integrality).

## 2. Data

PENDING-FINAL-COUNTS

Isoclinism-invariance integrity check: cp(G × A) = cp(G) verified exactly on the first
1,175 direct-product rows — zero mismatches.

## 3. The funnel

PENDING-FINAL

## 4. Family-level behavior

PENDING-FINAL

## 5. The known-results check

PENDING-FINAL

## 6. The map comparison (Part E, pre-registered)

PENDING-FINAL

## 7. Candidates

PENDING-FINAL

## 8. Time plan vs actual

PENDING-FINAL
