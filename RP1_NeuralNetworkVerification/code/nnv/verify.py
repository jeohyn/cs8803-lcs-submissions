"""Checking a property of a network with Z3.

YOU WRITE THE FUNCTIONS `violation`, `verify` and `faithfulness_check` IN THIS
FILE.  Keep their names and their arguments exactly as they are.  The class
`Result` and the function `solver_stats` are provided.
"""
from __future__ import annotations

import time
from fractions import Fraction
from typing import Dict, List, Optional

import z3

from .bounds import interval_bounds
from .encode import encode
from .network import Network, fraction_of_z3, zval
from .spec import Property


class Result:
    """What `verify` returns.  PROVIDED.

    Create one with  Result(status, counterexample, stats).

    status          a string:  "SAT"     the property is VIOLATED;
                               "UNSAT"   the property HOLDS;
                               "UNKNOWN" Z3 gave up (for instance, timeout).
    counterexample  for "SAT": a list of Fractions, one per input of the
                    network, an input in the box on which the network
                    violates the property.  For "UNSAT" and "UNKNOWN": None.
    stats           a dictionary of statistics, e.g.
                    {"decisions": 12, "conflicts": 4, "propagations": 30,
                     "time": 0.8}; see `verify` below.
    """

    def __init__(self, status: str, counterexample: Optional[List[Fraction]] = None,
                 stats: Optional[Dict] = None):
        assert status in ("SAT", "UNSAT", "UNKNOWN")
        self.status = status
        self.counterexample = counterexample
        self.stats = stats or {}


def solver_stats(s: z3.Solver) -> Dict:
    """Read Z3's search statistics.  PROVIDED.

    Inputs
      s         a z3.Solver on which s.check() has already been called.

    Returns
      a dictionary with the keys "decisions", "conflicts" and "propagations"
      (each present only if Z3 reports it), mapping to the counts of the last
      check() call.
    """
    st = s.statistics()
    keys = st.keys()
    return {k: st.get_key_value(k) for k in ("decisions", "conflicts", "propagations") if k in keys}


def violation(prop: Property, ys) -> z3.BoolRef:
    """The negation of the property, as a Z3 formula over the outputs.  [Part 2]

    Inputs
      prop      the property, a Property (see nnv/spec.py).  Use:
                  prop.kind    "bound" or "robust";
                  prop.c       (kind "bound") list of Fractions, one per output;
                  prop.d       (kind "bound") a Fraction;
                  prop.label   (kind "robust") an int: the class lambda that
                               must win, as a position in ys counting from 0.
      ys        list of Z3 variables for the outputs of the network, as in
                Encoding.ys; ys[j] is output j, counting from 0.

    Returns
      a Z3 formula over ys that holds exactly when the outputs VIOLATE prop:
        kind "bound":   c[0]*ys[0] + ... + c[K-1]*ys[K-1]  >  d      (strict)
        kind "robust":  Or of  ys[j] >= ys[label]  for every j != label
                        (non-strict: a tie is a violation)
      It must agree exactly with prop.output_violated (see nnv/spec.py).
    """
    #raise NotImplementedError("Part 2: write violation()")
    if prop.kind == "bound":
        # Violation: c[0]*y[0] + ... + c[K-1]*y[K-1] > d
        lhs = sum(
            (
                zval(prop.c[i]) * ys[i]
                for i in range(len(ys))
            ),
            zval(Fraction(0))
        )

        return lhs > zval(prop.d)

    elif prop.kind == "robust":
        # A tie with the target label is also a violation.
        label = prop.label

        return z3.Or(*[
            ys[j] >= ys[label]
            for j in range(len(ys))
            if j != label
        ])

    else:
        raise ValueError(f"Unknown property kind: {prop.kind}")

def verify(net: Network, prop: Property, encoding: str = "clause", use_bounds: bool = False,
           timeout: Optional[float] = None, triangle: bool = False) -> Result:
    """Decide whether the network satisfies the property, with one Z3 call.  [Part 2]

    Inputs
      net         the network, a Network (see nnv/network.py).
      prop        the property, a Property (see nnv/spec.py).  The input box
                  it quantifies over is  lo, hi = prop.box().
      encoding    "clause" or "ite"; passed on to encode.
      use_bounds  False (Part 2), or True (Part 3): then compute
                  interval_bounds(net, lo, hi) on the box and pass the result
                  to encode as its `bounds` argument.
      timeout     None (no limit), or a number of seconds for the Z3 call.
                  Z3's own "timeout" parameter is in MILLISECONDS.
      triangle    False, or True (Part 3, only with use_bounds); passed on to
                  encode unchanged.

    Returns
      a Result (see the class above):
        Result("SAT", x, stats)      if encoding AND violation is satisfiable;
                                     x is the list of input values in Z3's
                                     model, as exact Fractions (fraction_of_z3).
        Result("UNSAT", None, stats) if it is unsatisfiable: the property holds.
        Result("UNKNOWN", None, stats) if Z3 gives up (e.g. on the timeout).
      stats is solver_stats(s) for your solver s, plus the key "time": the
      wall-clock seconds taken by the whole call.
    """
    # Write the implementation for Part 2 here
    #raise NotImplementedError("Part 2: write verify()")
    start_time = time.perf_counter()

    # Get the input box from the property.
    lo, hi = prop.box()

    # Optionally compute interval bounds.
    bounds = None

    if use_bounds:
        bounds = interval_bounds(net, lo, hi)

    # Encode the neural network.
    E = encode(
        net,
        lo,
        hi,
        encoding=encoding,
        bounds=bounds,
        triangle=triangle
    )

    # Create the solver and add network constraints.
    solver = z3.Solver()
    solver.add(E.constraints)

    # Add the negation of the property.
    solver.add(violation(prop, E.ys))

    # Set timeout (Z3 expects milliseconds).
    if timeout is not None:
        solver.set(timeout=int(timeout * 1000))

    # Check satisfiability.
    result = solver.check()

    # Collect solver statistics.
    stats = solver_stats(solver)

    # Convert the result into the required Result object.
    if result == z3.sat:
        model = solver.model()

        counterexample = [
            fraction_of_z3(
                model.eval(x, model_completion=True)
            )
            for x in E.xs
        ]

        status = "SAT"

    elif result == z3.unsat:
        counterexample = None
        status = "UNSAT"

    else:
        counterexample = None
        status = "UNKNOWN"

    # Record total wall-clock time.
    stats["time"] = time.perf_counter() - start_time

    return Result(status, counterexample, stats)


def faithfulness_check(net: Network, trials: int = 100, seed: int = 0, encoding: str = "clause",
                       lo=None, hi=None) -> List[List[Fraction]]:
    """Test the encoding against net.forward at random inputs.  [Part 1]

    Inputs
      net       the network, a Network (see nnv/network.py).
      trials    how many random inputs to test.
      seed      seed for the random choice (use random.Random(seed)), so
                that the same call always tests the same inputs.
      encoding  "clause" or "ite"; passed on to encode.
      lo, hi    None, or lists of Fractions of length net.inputs: the box to
                draw inputs from.  None means -1 for every lo[i] and 1 for
                every hi[i].

    For each trial: draw a random input x in [lo, hi] with RATIONAL
    coordinates; encode the network; fix the input variables of the encoding
    to x; solve; and compare the output values in Z3's model with
    net.forward(x).

    Returns
      the list of inputs x (each a list of Fractions) on which the two
      disagree, or on which the encoding has no solution at all.  An empty
      list means that no disagreement was found.
    """
    #raise NotImplementedError("Part 1: write faithfulness_check()")
    import random
    rng = random.Random(seed)

    # Set the default input box if none is provided.
    if lo is None:
        lo = [Fraction(-1) for _ in range(net.inputs)]

    if hi is None:
        hi = [Fraction(1) for _ in range(net.inputs)]

    # Encode the network once.
    E = encode(net, lo, hi, encoding=encoding)

    bad_inputs = []

    # Test random rational inputs.
    for _ in range(trials):

        x = [
            Fraction(
                rng.randint(0, 1000),
                1000
            ) * (hi[i] - lo[i]) + lo[i]
            for i in range(net.inputs)
        ]

        # Create a solver with the network constraints.
        solver = z3.Solver()
        solver.add(E.constraints)

        # Fix the input variables to the selected input.
        for i in range(net.inputs):
            solver.add(E.xs[i] == zval(x[i]))

        # Solve the encoded network.
        result = solver.check()

        if result != z3.sat:
            bad_inputs.append(x)
            continue

        # Get the output values from the Z3 model.
        model = solver.model()

        z3_outputs = [
            fraction_of_z3(
                model.eval(y, model_completion=True)
            )
            for y in E.ys
        ]

        # Compute the actual network outputs.
        actual_outputs = net.forward(x)

        actual_outputs = [
            Fraction(value) for value in actual_outputs
        ]

        # Compare both outputs.
        if z3_outputs != actual_outputs:
            bad_inputs.append(x)

    return bad_inputs
