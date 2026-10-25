"""
test 16 ratio of L/N
create 100 random instances in each ratio
solve each instance by random, 2clause, jw heuristics
record time and splitting num
calculate each ratio's median
comapre the SAT probability in N=100 and N=150
save result in csv file
"""

import argparse
import random
import statistics
import time
import os

from openpyxl import Workbook
from openpyxl.styles import Font, PatternFill, Alignment
from openpyxl.utils import get_column_letter

from DPLL import dpll, verify_solution
from generate_3sat import generate_3sat

HEURISTICS = ["random", "2clause", "jw"]


def solve_instance(clauses, num_vars, heuristic):
    stats = {"splits": 0}
    start = time.perf_counter()

    result = dpll(
        clauses,
        num_vars,
        {},
        heuristic=heuristic,
        stats=stats
    )

    elapsed = time.perf_counter() - start

    if result is not None and not verify_solution(clauses, result):
        raise RuntimeError(
            f"{heuristic} returned an invalid SAT assignment."
        )

    return {
        "status": "SAT" if result is not None else "UNSAT",
        "runtime_seconds": elapsed,
        "splits": stats["splits"]
    }


def format_sheet(ws):
    ws.freeze_panes = "A2"
    ws.auto_filter.ref = ws.dimensions

    for cell in ws[1]:
        cell.font = Font(bold=True, color="FFFFFF")
        cell.fill = PatternFill(
            fill_type="solid",
            fgColor="1F4E78"
        )
        cell.alignment = Alignment(horizontal="center")

    for column in ws.columns:
        max_length = max(
            len(str(cell.value or "")) for cell in column
        )
        letter = get_column_letter(column[0].column)
        ws.column_dimensions[letter].width = min(max_length + 2, 32)


def main():
    parser = argparse.ArgumentParser(
        description="Benchmark DPLL heuristics on random 3-SAT."
    )

    parser.add_argument("--trials", type=int, default=100)
    parser.add_argument("--performance-n", type=int, default=150)
    parser.add_argument(
        "--sat-ns", type=int, nargs="+", default=[100, 150]
    )
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--output-dir", default="results")
    parser.add_argument(
        "--ratios", type=float, nargs="+", default=None
    )
    parser.add_argument("--only-n", type=int, default=None)

    args = parser.parse_args()

    if args.trials < 1:
        parser.error("--trials must be positive.")

    if args.performance_n < 3 or any(n < 3 for n in args.sat_ns):
        parser.error("Every N must be at least 3.")

    if len(set(args.sat_ns)) < 2:
        parser.error("--sat-ns needs at least two distinct N values.")

    if max(args.sat_ns) - min(args.sat_ns) < 25:
        parser.error("SAT probability N values must differ by at least 25.")

    if args.performance_n not in args.sat_ns:
        args.sat_ns.append(args.performance_n)

    os.makedirs(args.output_dir, exist_ok=True)

    ratios = (
        args.ratios
        if args.ratios is not None
        else [round(3.0 + 0.2 * i, 1) for i in range(16)]
    )

    all_ns = sorted(set(args.sat_ns))
    if args.only_n is not None:
        all_ns = [args.only_n]

    output_path = os.path.join(
        args.output_dir, "benchmark_results.xlsx"
    )

    wb = Workbook()
    raw_ws = wb.active
    raw_ws.title = "Raw Results"
    summary_ws = wb.create_sheet("Summary")

    raw_fields = [
        "N", "L", "L_over_N", "trial", "heuristic",
        "status", "runtime_seconds", "splits"
    ]

    summary_fields = [
        "N", "L", "L_over_N", "heuristic",
        "sat_probability", "median_runtime_seconds",
        "median_splits", "jw_over_random_runtime",
        "jw_over_2clause_runtime", "jw_over_random_splits",
        "jw_over_2clause_splits"
    ]

    raw_ws.append(raw_fields)
    summary_ws.append(summary_fields)

    for n in all_ns:
        for ratio in ratios:
            num_clauses = round(n * ratio)
            actual_ratio = num_clauses / n

            print(
                f"\nN={n}, L={num_clauses}, "
                f"L/N={actual_ratio:.2f}"
            )

            outcomes = {h: [] for h in HEURISTICS}
            runtimes = {h: [] for h in HEURISTICS}
            splits = {h: [] for h in HEURISTICS}

            for trial in range(args.trials):
                instance_seed = (
                    args.seed
                    + n * 1_000_003
                    + num_clauses * 10_007
                    + trial
                )

                rng = random.Random(instance_seed)
                clauses = generate_3sat(n, num_clauses, rng)

                instance_results = {}

                # All heuristics solve the same instance.
                for heuristic in HEURISTICS:
                    result = solve_instance(
                        clauses, n, heuristic
                    )
                    instance_results[heuristic] = result

                    outcomes[heuristic].append(result["status"])
                    runtimes[heuristic].append(
                        result["runtime_seconds"]
                    )
                    splits[heuristic].append(result["splits"])

                    raw_ws.append([
                        n,
                        num_clauses,
                        actual_ratio,
                        trial + 1,
                        heuristic,
                        result["status"],
                        result["runtime_seconds"],
                        result["splits"]
                    ])

                # Check agreement only after all three runs.
                statuses = {
                    r["status"] for r in instance_results.values()
                }

                if len(statuses) != 1:
                    raise RuntimeError(
                        f"Heuristics disagree: N={n}, "
                        f"L={num_clauses}, trial={trial + 1}, "
                        f"results={instance_results}"
                    )

                if (trial + 1) % 10 == 0:
                    print(f"  completed {trial + 1}/{args.trials}")

            sat_probability = (
                sum(s == "SAT" for s in outcomes["jw"])
                / args.trials
            )

            med_runtime = {
                h: statistics.median(runtimes[h])
                for h in HEURISTICS
            }
            med_splits = {
                h: statistics.median(splits[h])
                for h in HEURISTICS
            }

            def safe_ratio(a, b):
                return a / b if b != 0 else None

            for heuristic in HEURISTICS:
                row = {
                    "N": n,
                    "L": num_clauses,
                    "L_over_N": actual_ratio,
                    "heuristic": heuristic,
                    "sat_probability": sat_probability,
                    "median_runtime_seconds": med_runtime[heuristic],
                    "median_splits": med_splits[heuristic],
                    "jw_over_random_runtime": None,
                    "jw_over_2clause_runtime": None,
                    "jw_over_random_splits": None,
                    "jw_over_2clause_splits": None
                }

                if heuristic == "jw":
                    row["jw_over_random_runtime"] = safe_ratio(
                        med_runtime["jw"], med_runtime["random"]
                    )
                    row["jw_over_2clause_runtime"] = safe_ratio(
                        med_runtime["jw"], med_runtime["2clause"]
                    )
                    row["jw_over_random_splits"] = safe_ratio(
                        med_splits["jw"], med_splits["random"]
                    )
                    row["jw_over_2clause_splits"] = safe_ratio(
                        med_splits["jw"], med_splits["2clause"]
                    )

                summary_ws.append([
                    row[field] for field in summary_fields
                ])

            print(f"SAT probability: {sat_probability:.3f}")
            for h in HEURISTICS:
                print(
                    f"{h:8s} median time={med_runtime[h]:.6f}s, "
                    f"median splits={med_splits[h]}"
                )

            # Save after every ratio, so progress is not lost.
            format_sheet(raw_ws)
            format_sheet(summary_ws)
            wb.save(output_path)

    print("\nBenchmark complete.")
    print(f"Excel results: {output_path}")


if __name__ == "__main__":
    main()
