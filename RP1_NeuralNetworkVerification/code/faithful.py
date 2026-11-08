#!/usr/bin/env python3
"""The command that runs your faithfulness check (Part 1).  PROVIDED.

    python3 faithful.py --net ../networks/N1.json [--trials 100] [--encoding ite]

Inputs (on the command line)
  --net FILE       the network, a JSON file in networks/.
  --trials N       how many random inputs to test (default 100).
  --seed S         seed for the random inputs (default 0).
  --encoding E     "clause" (the default) or "ite".
  --lo L, --hi H   the box to draw inputs from: L <= x_i <= H for every input
                   (default -1 and 1; e.g. --lo 0 --hi 1 for N2).

Output
  "faithful on all N inputs (...)" if your faithfulness_check finds no
  disagreement; otherwise "UNFAITHFUL on ..." with the first bad input, and
  exit code 1.
"""
import argparse
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from nnv.network import load_network        # noqa: E402
from nnv.verify import faithfulness_check   # noqa: E402


def main():
    """Read the command-line inputs, call nnv.verify.faithfulness_check, print the outcome."""
    ap = argparse.ArgumentParser()
    ap.add_argument("--net", required=True)
    ap.add_argument("--trials", type=int, default=100)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--encoding", choices=["clause", "ite"], default="clause")
    ap.add_argument("--lo", default="-1")
    ap.add_argument("--hi", default="1")
    a = ap.parse_args()
    net = load_network(a.net)
    lo = [Fraction(a.lo)] * net.inputs
    hi = [Fraction(a.hi)] * net.inputs
    bad = faithfulness_check(net, trials=a.trials, seed=a.seed, encoding=a.encoding, lo=lo, hi=hi)
    if bad:
        print(f"UNFAITHFUL on {len(bad)} of {a.trials} inputs; first: {[str(t) for t in bad[0]]}")
        sys.exit(1)
    print(f"faithful on all {a.trials} inputs ({net.name}, {a.encoding} encoding)")


if __name__ == "__main__":
    main()
