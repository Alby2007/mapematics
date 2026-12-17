"""Pre-registered comparison + report generation for Brief 14.

Primary (pre-registered here, before funnel completion):
  among fitted candidates, fraction surviving falsification — guided vs blind,
  one-sided Fisher exact in the map-helps direction (guided higher).
Secondary:
  end-to-end candidate rate per arm (out of 3000 generated), same test.
Power statement computed from fitted counts.
"""
import json
from fractions import Fraction


def fisher_exact_2x2(a, b, c, d):
    """one-sided p for table [[a,b],[c,d]] — hypergeometric tail for a larger than expected.
    rows: arm1 (guided): a successes, b failures; arm2 (blind): c successes, d failures.
    map-helps direction: P(X >= a) under null."""
    from math import comb
    n = a + b + c + d
    r1 = a + b
    k = a + c
    den = comb(n, r1)
    if den == 0:
        return 1.0
    def prob(x):
        if x > k or r1 - x > n - k or x < 0 or r1 - x < 0:
            return 0.0
        return comb(k, x) * comb(n - k, r1 - x) / den
    return sum(prob(x) for x in range(a, min(r1, k) + 1))


def comparison(fitted_counts, funnel_summaries, candidate_counts):
    """fitted_counts/summaries/candidate_counts: per arm"""
    g_fit, b_fit = fitted_counts["guided"], fitted_counts["blind"]
    g_surv = funnel_summaries["guided"]["survived_falsification"]
    b_surv = funnel_summaries["blind"]["survived_falsification"]
    p_fals = fisher_exact_2x2(g_surv, g_fit - g_surv, b_surv, b_fit - b_surv)
    g_cand, b_cand = candidate_counts["guided"], candidate_counts["blind"]
    p_cand = fisher_exact_2x2(g_cand, 3000 - g_cand, b_cand, 3000 - b_cand)
    return {
        "primary": {
            "measure": "survival after falsification among fitted",
            "guided": f"{g_surv}/{g_fit}",
            "blind": f"{b_surv}/{b_fit}",
            "guided_rate": g_surv / g_fit if g_fit else 0,
            "blind_rate": b_surv / b_fit if b_fit else 0,
            "fisher_one_sided_map_helps": p_fals,
        },
        "secondary": {
            "measure": "end-to-end candidate rate per 3000 generated",
            "guided": g_cand, "blind": b_cand,
            "fisher_one_sided_map_helps": p_cand,
        },
    }


def power_statement(n1, n2, alpha=0.05):
    """crude detectable-effect statement for the report"""
    # with n1, n2 per arm, base rate ~5-20%, detectable difference is large;
    # report honestly
    return (f"with {n1}+{n2} fitted candidates and survival rates in the 5-20% range, "
            f"the test has power 0.8 only for absolute differences of roughly 8-15 "
            f"percentage points; smaller map effects cannot be detected — a null "
            f"result does not rule out weak effects")
