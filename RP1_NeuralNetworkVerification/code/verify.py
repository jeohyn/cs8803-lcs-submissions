#!/usr/bin/env python3
"""The command that decides one property of one network.

PROVIDED -- do not modify.  This is exactly the command the graders run.

    python3 verify.py --net ../networks/N1.json --prop ../properties/N1_r1.json
    python3 verify.py --net ... --prop ... --encoding ite
    python3 verify.py --net ... --prop ... --bounds --timeout 30
    python3 verify.py --net ... --prop ... --bounds --triangle --timeout 30

Inputs (on the command line)
  --net FILE       the network, a JSON file in networks/.
  --prop FILE      the property, a JSON file in properties/.
  --encoding E     "clause" (the default) or "ite".
  --bounds         use interval bounds (Part 3).
  --triangle       also add the triangle constraints (Part 3; needs --bounds).
  --timeout SECS   time limit for Z3, in seconds (default: none).

Output
  One line, a JSON object:
    {"property": ..., "status": "SAT" | "UNSAT" | "UNKNOWN",
     "counterexample": ["3/4", "-1/8", ...] or null, "stats": {...}}
  For SAT, the counterexample is then replayed on the network; if it is not
  genuine, a warning is printed and the command exits with code 2.
"""
import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from nnv.network import load_network   # noqa: E402
from nnv.spec import load_property     # noqa: E402
from nnv.verify import verify          # noqa: E402


def main():
    """Read the command-line inputs, call nnv.verify.verify, print the result."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--net", required=True, help="network JSON file")
    ap.add_argument("--prop", required=True, help="property JSON file")
    ap.add_argument("--encoding", choices=["clause", "ite"], default="clause")
    ap.add_argument("--bounds", action="store_true", help="use interval bound propagation (Part 3)")
    ap.add_argument("--triangle", action="store_true", help="add triangle constraints (Part 3; needs --bounds)")
    ap.add_argument("--timeout", type=float, default=None, help="seconds")
    a = ap.parse_args()
    if a.triangle and not a.bounds:
        ap.error("--triangle needs --bounds")

    net = load_network(a.net)
    prop = load_property(a.prop)
    r = verify(net, prop, encoding=a.encoding, use_bounds=a.bounds, timeout=a.timeout, triangle=a.triangle)

    out = {"property": prop.name, "status": r.status,
           "counterexample": None if r.counterexample is None else [str(t) for t in r.counterexample],
           "stats": r.stats}
    print(json.dumps(out))
    if r.status == "SAT":
        why = prop.check_counterexample(net, r.counterexample)
        if why is not None:
            print(f"WARNING: the counterexample is NOT genuine: {why}", file=sys.stderr)
            sys.exit(2)


if __name__ == "__main__":
    main()
