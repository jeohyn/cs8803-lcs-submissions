#!/usr/bin/env python3
"""Public tests.  PROVIDED.

    python3 tests/test_public.py --part 2     # interim: N0 and N1, both encodings
    python3 tests/test_public.py --part 3     # final: adds bounds and N2 (bounds + triangle)

Every property listed in properties/expected.json for the networks under test
is checked against its expected verdict, and every counterexample is replayed
on the network in exact arithmetic.  The hidden tests used for grading are of
exactly this kind, on properties and networks you have not seen.
"""
import argparse
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))

from nnv.network import load_network          # noqa: E402
from nnv.spec import load_property            # noqa: E402
from nnv.verify import faithfulness_check, verify   # noqa: E402


def main():
    """Run the public tests.

    Inputs (on the command line)
      --part 2 or 3     which tests (see the top of this file); default 2.
      --timeout SECS    time limit per query (default 30).

    Output
      one line "ok ..." or "FAIL ..." per test, then "K of N passed";
      exit code 0 if all passed, 1 otherwise.
    """
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", type=int, choices=[2, 3], default=2)
    ap.add_argument("--timeout", type=float, default=30.0)
    a = ap.parse_args()

    expected = json.loads((ROOT / "properties" / "expected.json").read_text())
    if a.part == 2:
        configs = [("clause", False, False), ("ite", False, False)]
        nets = ("N0", "N1")
    else:
        configs = [("clause", True, False), ("clause", True, True)]
        nets = ("N0", "N1", "N2")

    failures = 0
    total = 0

    for name in ("toy", "N0", "N1"):
        net = load_network(ROOT / "networks" / f"{name}.json")
        for enc in ("clause", "ite"):
            total += 1
            try:
                bad = faithfulness_check(net, trials=20, encoding=enc)
            except NotImplementedError as e:
                failures += 1
                print(f"FAIL faithfulness {name} ({enc}): not implemented ({e})")
                continue
            if bad:
                failures += 1
                print(f"FAIL faithfulness {name} ({enc}): disagrees on {[str(t) for t in bad[0]]}")
            else:
                print(f"ok   faithfulness {name} ({enc})")

    for pname, verdict in sorted(expected.items()):
        prop = load_property(ROOT / "properties" / f"{pname}.json")
        net_name = Path(prop.network).stem
        if net_name not in nets:
            continue
        net = load_network(ROOT / "networks" / prop.network)
        for enc, bnd, tri in configs:
            if net_name == "N2" and not tri:
                continue          # N2 is only tested with bounds + triangle
            total += 1
            label = f"{pname} [{enc}{'+bounds' if bnd else ''}{'+triangle' if tri else ''}]"
            t0 = time.time()
            try:
                r = verify(net, prop, encoding=enc, use_bounds=bnd, timeout=a.timeout, triangle=tri)
            except NotImplementedError as e:
                failures += 1
                print(f"FAIL {label}: not implemented ({e})")
                continue
            dt = time.time() - t0
            if r.status != verdict:
                failures += 1
                print(f"FAIL {label}: got {r.status}, expected {verdict}  ({dt:.1f}s)")
                continue
            if r.status == "SAT":
                why = prop.check_counterexample(net, r.counterexample)
                if why is not None:
                    failures += 1
                    print(f"FAIL {label}: counterexample not genuine: {why}")
                    continue
            print(f"ok   {label}: {r.status}  ({dt:.1f}s)")

    print(f"\n{total - failures} of {total} passed")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
