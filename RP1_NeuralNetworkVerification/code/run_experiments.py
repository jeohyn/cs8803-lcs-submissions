#!/usr/bin/env python3
"""Run the Part 3 experiment and write results/experiments.csv.  PROVIDED.

For every property file matching --props (default: the N2 robustness suite),
run four configurations with the same timeout:

    clause            clause encoding, no bounds
    ite               if-then-else encoding, no bounds
    clause+bounds     clause encoding with interval bounds (stable ReLUs eliminated)
    clause+triangle   as clause+bounds, plus the triangle constraints

and record verdict, time, Z3 decisions and conflicts, and the number of
stable / unstable ReLUs that interval_bounds finds.

    python3 run_experiments.py                       # full suite, 30 s timeout
    python3 run_experiments.py --timeout 20 --props "../properties/N2_d0_*.json"

It takes a while: up to (#properties x 4 x timeout).  Start it early, and
leave it running.  You may modify a COPY of this script for extra experiments;
the CSV it writes is the one your report must be based on.
"""
import argparse
import csv
import glob
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from nnv.bounds import count_stable, interval_bounds   # noqa: E402
from nnv.network import load_network                   # noqa: E402
from nnv.spec import load_property                     # noqa: E402
from nnv.verify import verify                          # noqa: E402

CONFIGS = [("clause", "clause", False, False), ("ite", "ite", False, False),
           ("clause+bounds", "clause", True, False), ("clause+triangle", "clause", True, True)]


def main():
    """Run the experiment.

    Inputs (on the command line)
      --props PATTERN   which property files to run (default: the N2 suite).
      --networks DIR    where the network files are (default: ../networks).
      --timeout SECS    time limit per query (default 30).
      --out FILE        where to write the table (default: ../results/experiments.csv).

    Output
      the CSV file, one row per (property, configuration), with the columns
      property, eps, config, status, time_s, decisions, conflicts,
      stable_active, stable_inactive, unstable, counterexample_ok;
      each row is also printed as it is written.
    """
    ap = argparse.ArgumentParser()
    ap.add_argument("--props", default=str(HERE.parent / "properties" / "N2_*.json"))
    ap.add_argument("--networks", default=str(HERE.parent / "networks"))
    ap.add_argument("--timeout", type=float, default=30.0)
    ap.add_argument("--out", default=str(HERE.parent / "results" / "experiments.csv"))
    a = ap.parse_args()

    files = sorted(glob.glob(a.props))
    if not files:
        sys.exit(f"no property files match {a.props}")
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    fields = ["property", "eps", "config", "status", "time_s", "decisions", "conflicts",
              "stable_active", "stable_inactive", "unstable", "counterexample_ok"]
    with open(a.out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=fields)
        w.writeheader()
        for f in files:
            prop = load_property(f)
            net = load_network(Path(a.networks) / prop.network)
            lo, hi = prop.box()
            try:
                act, ina, uns = count_stable(net, interval_bounds(net, lo, hi))
            except NotImplementedError:
                act = ina = uns = ""
            for name, enc, bnd, tri in CONFIGS:
                try:
                    r = verify(net, prop, encoding=enc, use_bounds=bnd, timeout=a.timeout, triangle=tri)
                except NotImplementedError as e:
                    print(f"  skipping {name}: {e}")
                    continue
                ok = ""
                if r.status == "SAT":
                    ok = prop.check_counterexample(net, r.counterexample) is None
                row = {"property": prop.name, "eps": f"{float(prop.eps):g}" if prop.kind == "robust" else "", "config": name,
                       "status": r.status, "time_s": f"{r.stats.get('time', 0):.2f}",
                       "decisions": r.stats.get("decisions", 0), "conflicts": r.stats.get("conflicts", 0),
                       "stable_active": act, "stable_inactive": ina, "unstable": uns,
                       "counterexample_ok": ok}
                w.writerow(row)
                fh.flush()
                print(json.dumps(row))


if __name__ == "__main__":
    main()
