"""Generate printable figures for the SAT Project final report.
Outputs are written to ./sat_report_figures/ as PNG files and one combined PDF.
"""
from pathlib import Path
import sys
import math
import pandas as pd
import matplotlib.pyplot as plt
from matplotlib.backends.backend_pdf import PdfPages

HEURISTICS = ["random", "2clause", "jw"]
LABELS = {"random": "Random", "2clause": "2-clause", "jw": "JW"}


def main():
    if len(sys.argv) < 2:
        print("Usage: python plot_benchmark_results.py benchmark_results.xlsx")
        raise SystemExit(2)

    input_path = Path(sys.argv[1]).expanduser().resolve()
    if not input_path.exists():
        raise FileNotFoundError(f"Workbook not found: {input_path}")

    out_dir = input_path.parent / "sat_report_figures"
    out_dir.mkdir(parents=True, exist_ok=True)

    raw = pd.read_excel(input_path, sheet_name="Raw Results")
    required = {"N", "L_over_N", "heuristic", "status", "runtime_seconds", "splits"}
    missing = required - set(raw.columns)
    if missing:
        raise ValueError(f"Missing columns in Raw Results sheet: {sorted(missing)}")

    raw["heuristic"] = raw["heuristic"].astype(str).str.lower()
    raw["status"] = raw["status"].astype(str).str.upper()

    # Report medians (not means), as required by the project handout.
    med = (raw.groupby(["N", "L_over_N", "heuristic"], as_index=False)
              .agg(median_runtime_seconds=("runtime_seconds", "median"),
                   median_splits=("splits", "median")))

    # Reindex to every required ratio so unrun N=150 conditions stay as visible
    # gaps in the lines instead of being misleadingly connected across the gap.
    n_values = sorted(raw["N"].unique())
    ratio_grid = [round(3.0 + 0.2 * i, 1) for i in range(16)]
    full_med_index = pd.MultiIndex.from_product(
        [n_values, ratio_grid, HEURISTICS], names=["N", "L_over_N", "heuristic"])
    med = (med.set_index(["N", "L_over_N", "heuristic"])
              .reindex(full_med_index).reset_index())

    # Each formula is run under all three heuristics. Use one heuristic's status
    # records to avoid counting the same formula three times in SAT probability.
    status_rows = raw[raw["heuristic"] == "jw"]
    sat = (status_rows.groupby(["N", "L_over_N"], as_index=False)
                      .agg(sat_probability=("status", lambda x: (x == "SAT").mean()),
                           completed_trials=("status", "size")))
    full_sat_index = pd.MultiIndex.from_product(
        [n_values, ratio_grid], names=["N", "L_over_N"])
    sat = (sat.set_index(["N", "L_over_N"])
              .reindex(full_sat_index).reset_index())

    # Ratios are medians of the two heuristics' runtime/split medians at each N,r.
    wide = med.pivot(index=["N", "L_over_N"], columns="heuristic",
                     values=["median_runtime_seconds", "median_splits"])
    ratios = wide.reset_index()
    ratios.columns = ["_".join(str(z) for z in c if str(z) != "") if isinstance(c, tuple) else c
                      for c in ratios.columns]

    def get_col(metric, heuristic):
        return f"{metric}_{heuristic}"

    for metric in ["median_runtime_seconds", "median_splits"]:
        jw = ratios[get_col(metric, "jw")]
        ratios[f"jw_over_random_{metric}"] = jw / ratios[get_col(metric, "random")]
        ratios[f"jw_over_2clause_{metric}"] = jw / ratios[get_col(metric, "2clause")]
    full_ratio_index = pd.MultiIndex.from_product(
        [n_values, ratio_grid], names=["N", "L_over_N"])
    ratios = (ratios.set_index(["N", "L_over_N"])
                    .reindex(full_ratio_index).reset_index())

    figures = []

    def save_fig(fig, filename):
        fig.tight_layout()
        fig.savefig(out_dir / filename, dpi=300, bbox_inches="tight")
        figures.append((filename, fig))

    # 1. Median runtime versus L/N. A log scale makes all three heuristics visible.
    fig, ax = plt.subplots(figsize=(9, 5.5))
    for n in sorted(med["N"].unique()):
        for h in HEURISTICS:
            d = med[(med.N == n) & (med.heuristic == h)].sort_values("L_over_N")
            if not d.empty:
                ax.plot(d.L_over_N, d.median_runtime_seconds, marker="o",
                        linewidth=1.7, markersize=3.5, label=f"N={n}, {LABELS[h]}")
    ax.set_yscale("log")
    ax.set_xlabel("Clause-to-variable ratio L/N")
    ax.set_ylabel("Median runtime (seconds, log scale)")
    ax.set_title("Median DPLL runtime vs. L/N")
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(ncol=2, fontsize=8)
    save_fig(fig, "01_median_runtime.png")

    # 2. Median splitting-rule applications.
    fig, ax = plt.subplots(figsize=(9, 5.5))
    for n in sorted(med["N"].unique()):
        for h in HEURISTICS:
            d = med[(med.N == n) & (med.heuristic == h)].sort_values("L_over_N")
            if not d.empty:
                ax.plot(d.L_over_N, d.median_splits, marker="o",
                        linewidth=1.7, markersize=3.5, label=f"N={n}, {LABELS[h]}")
    ax.set_yscale("log")
    ax.set_xlabel("Clause-to-variable ratio L/N")
    ax.set_ylabel("Median splitting-rule applications (log scale)")
    ax.set_title("Median DPLL splitting calls vs. L/N")
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(ncol=2, fontsize=8)
    save_fig(fig, "02_median_splits.png")

    # 3. SAT probability. Missing N=150 ratios remain gaps; they are not UNSAT.
    fig, ax = plt.subplots(figsize=(9, 5.2))
    for n in sorted(sat["N"].unique()):
        d = sat[sat.N == n].sort_values("L_over_N")
        ax.plot(d.L_over_N, 100 * d.sat_probability, marker="o",
                linewidth=1.8, label=f"N={n}")
    ax.set_xlabel("Clause-to-variable ratio L/N")
    ax.set_ylabel("Satisfiable formulas (%)")
    ax.set_ylim(-3, 103)
    ax.set_title("Empirical probability of satisfiability")
    ax.grid(True, alpha=0.3)
    ax.legend()
    save_fig(fig, "03_sat_probability.png")

    ratio_specs = [
        ("jw_over_random_median_runtime_seconds", "JW / Random runtime ratio",
         "04_jw_vs_random_runtime.png"),
        ("jw_over_2clause_median_runtime_seconds", "JW / 2-clause runtime ratio",
         "05_jw_vs_2clause_runtime.png"),
        ("jw_over_random_median_splits", "JW / Random splitting-call ratio",
         "06_jw_vs_random_splits.png"),
        ("jw_over_2clause_median_splits", "JW / 2-clause splitting-call ratio",
         "07_jw_vs_2clause_splits.png"),
    ]
    for col, title, filename in ratio_specs:
        fig, ax = plt.subplots(figsize=(8.8, 5.1))
        for n in sorted(ratios["N"].unique()):
            d = ratios[ratios.N == n].sort_values("L_over_N")
            ax.plot(d.L_over_N, d[col], marker="o", linewidth=1.8,
                    markersize=3.5, label=f"N={n}")
        ax.axhline(1.0, linestyle="--", linewidth=1.2,
                   label="Equal performance (ratio = 1)")
        ax.set_xlabel("Clause-to-variable ratio L/N")
        ax.set_ylabel("Ratio of medians")
        ax.set_title(title)
        ax.grid(True, alpha=0.3)
        ax.legend()
        save_fig(fig, filename)

    pdf_path = out_dir / "final_report_figures.pdf"
    with PdfPages(pdf_path) as pdf:
        for _, fig in figures:
            pdf.savefig(fig, bbox_inches="tight")

    for _, fig in figures:
        plt.close(fig)

    print(f"Read: {input_path}")
    print(f"Figures saved to: {out_dir}")
    print(f"Combined printable PDF: {pdf_path}")
    print("Available data coverage:")
    for n in sorted(raw.N.unique()):
        ratios_n = sorted(raw.loc[raw.N == n, "L_over_N"].unique())
        print(f"  N={n}: {len(ratios_n)} ratios, {ratios_n}")


if __name__ == "__main__":
    main()
