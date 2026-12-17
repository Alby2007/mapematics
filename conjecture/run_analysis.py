"""Master analysis: funnel -> calibration -> comparison -> sheets. Assumes fitted_* exist."""
import json, os, sys
sys.path.insert(0, os.path.dirname(__file__))
from run_funnel import main as funnel_main
from calibration import calibration_report, scan
from analysis import fisher_exact_2x2, power_statement


def main():
    funnel_main()  # writes funnel_<arm>.jsonl, survivors_<arm>.jsonl, funnel_summary.json
    summaries = json.load(open("conjecture/funnel_summary.json"))
    survivors = {}
    fitted = {}
    funnels = {}
    for arm in ["guided", "blind"]:
        survivors[arm] = [json.loads(l) for l in open(f"conjecture/survivors_{arm}.jsonl")]
        fitted[arm] = [json.loads(l) for l in open(f"conjecture/fitted_{arm}.jsonl")]
        funnels[arm] = [json.loads(l) for l in open(f"conjecture/funnel_{arm}.jsonl")]
    cal = calibration_report(fitted, survivors, funnels)
    with open("conjecture/calibration_report.json", "w") as f:
        json.dump(cal, f, indent=1)
    print("CALIBRATION:", json.dumps(cal, indent=1), flush=True)
    # comparison
    fitted_counts = {a: len(fitted[a]) for a in ["guided", "blind"]}
    cand_counts = {a: len(survivors[a]) for a in ["guided", "blind"]}
    from analysis import comparison
    comp = comparison(fitted_counts, summaries, cand_counts)
    comp["power"] = power_statement(fitted_counts["guided"], fitted_counts["blind"])
    with open("conjecture/comparison.json", "w") as f:
        json.dump(comp, f, indent=1)
    print("COMPARISON:", json.dumps(comp, indent=1), flush=True)
    # sheets
    from gen_report import candidate_sheet, review_sheet
    candidate_sheet(survivors, summaries, comp, cal, "conjecture/candidate_sheet.md")
    review_sheet(survivors, "conjecture/candidates_for_review.md")


if __name__ == "__main__":
    main()
