"""Brief 6 A5: detector inclusion rule v2.

A detector joins the combined ranking only if BOTH:
  1. it passes its null (existing per-detector test, evaluated upstream), AND
  2. its top 100 overlaps with at least one other passing detector's top 100
     by more than chance — the overlap size must exceed the 95th percentile
     of the overlap distribution under random size-100 subsets of the same
     candidate universe (permutation test).

Pure functions, unit-testable with synthetic fixtures.
"""

from __future__ import annotations

import random


def overlap_null_distribution(universe_size: int, top: int = 100, trials: int = 2000,
                              seed: int = 42) -> list[int]:
    """Overlap sizes of two independent random size-`top` subsets of a
    universe of `universe_size` candidates."""
    rng = random.Random(seed)
    universe = list(range(universe_size))
    out = []
    for _ in range(trials):
        a = set(rng.sample(universe, min(top, universe_size)))
        b = set(rng.sample(universe, min(top, universe_size)))
        out.append(len(a & b))
    return out


def overlap_significant(overlap: int, universe_size: int, top: int = 100,
                        trials: int = 2000, seed: int = 42) -> tuple[bool, float]:
    """True if the observed overlap exceeds the 95th percentile of the null.
    Returns (significant, percentile_threshold)."""
    null = overlap_null_distribution(universe_size, top, trials, seed)
    null_sorted = sorted(null)
    idx = min(int(0.95 * len(null_sorted)), len(null_sorted) - 1)
    threshold = null_sorted[idx]
    return overlap > threshold, float(threshold)


def detector_included(passes_null: bool, top100: set, other_top100s: list[set],
                      universe_size: int, top: int = 100) -> dict:
    """The pre-registered inclusion decision.

    passes_null:   the detector's own null test result (upstream).
    top100:        this detector's top-`top` candidate ids.
    other_top100s: top-`top` id sets of the OTHER null-passing detectors.
    universe_size: size of the candidate universe the tops were drawn from.
    """
    if not passes_null:
        return {"included": False, "reason": "failed its own null"}
    best = 0
    for other in other_top100s:
        best = max(best, len(set(top100) & set(other)))
    if not other_top100s:
        return {"included": False, "reason": "no other passing detector to overlap with",
                "best_overlap": 0}
    sig, threshold = overlap_significant(best, universe_size, top)
    if sig:
        return {"included": True, "reason": f"overlap {best} > null95 {threshold:.0f}",
                "best_overlap": best, "null95": threshold}
    return {"included": False,
            "reason": f"top-{top} overlap {best} not above chance (null95 {threshold:.0f})",
            "best_overlap": best, "null95": threshold}
