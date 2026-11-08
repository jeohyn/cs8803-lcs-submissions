#!/usr/bin/env python3
"""
CS 8803, Research Project 1 -- a complete worked example to build on.

The network  networks/toy.json  has 2 inputs, 2 ReLUs and 1 output:

    z1 = x1 + x2 - 1          h1 = max(0, z1)
    z2 = x1 - x2              h2 = max(0, z2)
    y  = h1 - h2

We ask two questions about it, for inputs in the box  0 <= x1, x2 <= 1:

    (P1)  Is  y <= 1  for every input in the box?      (it is)
    (P2)  Is  y >= 0  for every input in the box?      (it is not)

Everything is written out by hand, one line per constraint, so that you can
see the formula Z3 receives.  Your interim script for N0 should look
like this file; your Part 1 code generalizes it to any network.

Run it with:   python3 starter/toy_z3.py
"""

from fractions import Fraction

from z3 import And, If, Not, Or, Q, Real, Solver, sat, unsat


# --------------------------------------------------------------------------
# 1. One real-valued variable per quantity in the network.
# --------------------------------------------------------------------------
x1, x2 = Real("x1"), Real("x2")      # inputs
z1, z2 = Real("z1"), Real("z2")      # pre-activations
h1, h2 = Real("h1"), Real("h2")      # post-activations (ReLU outputs)
y = Real("y")                        # output


# --------------------------------------------------------------------------
# 2. The network, as a list of constraints whose conjunction is the formula.
# --------------------------------------------------------------------------
network = [
    # The input box.
    x1 >= 0, x1 <= 1,
    x2 >= 0, x2 <= 1,

    # The affine layers are linear EQUATIONS: atoms of linear real arithmetic.
    z1 == x1 + x2 - 1,
    z2 == x1 - x2,
    y == h1 - h2,

    # Each ReLU  h = max(0, z)  is two linear atoms and ONE BINARY CLAUSE:
    #
    #     h >= 0    and    h >= z    and    (h <= 0  or  h <= z)
    #
    # Of the two lower bounds, h >= 0 and h >= z, the clause says one is tight.
    h1 >= 0, h1 >= z1, Or(h1 <= 0, h1 <= z1),
    h2 >= 0, h2 >= z2, Or(h2 <= 0, h2 <= z2),
]
# The formula is a conjunction of linear atoms and two binary clauses whose
# literals are linear atoms.  That is exactly an input to DPLL(T) with
# T = linear real arithmetic: the SAT engine chooses which literal of each
# clause to make true, and the simplex-based theory solver checks whether the
# chosen linear atoms are jointly satisfiable.


# --------------------------------------------------------------------------
# 3. Checking a property = asking for a counterexample.
#
# "P holds for every input in the box" is a universally quantified claim.
# Z3 decides satisfiability, so we ask the dual question: is
#
#       network  AND  NOT P
#
# satisfiable?  unsat  means no input violates P, so P holds.
#               sat    means the model is a counterexample.
# --------------------------------------------------------------------------
def to_fraction(v):
    """Turn a value from a Z3 model into an exact Fraction.

    Input:   v, a rational constant from a model, e.g. m.eval(x1, model_completion=True).
    Returns: the Fraction with the same value.
    """
    return Fraction(v.numerator_as_long(), v.denominator_as_long())


def run_network(a, b):
    """Run the toy network on one input, in exact arithmetic.

    Inputs:  a, b, the two inputs x1 and x2, as Fractions.
    Returns: the output y = max(0, a + b - 1) - max(0, a - b), as a Fraction.
    """
    return max(Fraction(0), a + b - 1) - max(Fraction(0), a - b)


def check(name, violation):
    """Check one property of the toy network, and print what Z3 says.

    Inputs:  name, a string used in the printout, e.g. "P1  (y <= 1)";
             violation, a Z3 formula over y that says the property is
             VIOLATED, e.g. y > 1 for the property y <= 1.
    Output:  nothing is returned; it prints Z3's answer, and for sat the
             counterexample and its replay on the network.
    """
    s = Solver()
    s.add(network)
    s.add(violation)
    result = s.check()
    stats = s.statistics()
    decisions = stats.get_key_value("decisions") if "decisions" in stats.keys() else 0
    print(f"{name}: Z3 says {result}  (decisions: {decisions})")
    if result == unsat:
        print("    -> the property HOLDS on the whole box.")
    elif result == sat:
        m = s.model()
        a = to_fraction(m.eval(x1, model_completion=True))
        b = to_fraction(m.eval(x2, model_completion=True))
        print(f"    -> counterexample: x1 = {a}, x2 = {b}, and Z3's y = {m.eval(y)}")
        # Never trust a counterexample you have not replayed on the network itself.
        print(f"    -> replayed on the network: y = {run_network(a, b)}")
    else:
        print("    -> Z3 gave up (timeout or resource limit).")


check("P1  (y <= 1)", y > 1)          # NOT (y <= 1)
check("P2  (y >= 0)", y < 0)          # NOT (y >= 0)


# --------------------------------------------------------------------------
# 4. The same ReLUs with Z3's if-then-else, for comparison.
#
# If(c, a, b) is a TERM whose value is a when c holds and b otherwise.  Z3
# eliminates it during preprocessing by introducing a fresh Boolean and two
# implications -- that is, it turns it back into a case split.
# --------------------------------------------------------------------------
network_ite = network[:7] + [
    h1 == If(z1 >= 0, z1, 0),
    h2 == If(z2 >= 0, z2, 0),
]
s = Solver()
s.add(network_ite)
s.add(y > 1)
print(f"P1 with If-then-else ReLUs: Z3 says {s.check()}")

s = Solver()
s.add(network_ite)
s.add(y < 0)
print(f"P1 with If-then-else ReLUs: Z3 says {s.check()}")



# --------------------------------------------------------------------------
# 5. A sanity check on the encoding itself (a "faithfulness" test).
#
# Fix the inputs, and the encoding should force exactly the network's output.
# Ask Z3 whether a DIFFERENT output is possible: it must say unsat.
# --------------------------------------------------------------------------
a, b = Fraction(3, 4), Fraction(1, 2)
s = Solver()
s.add(network)
s.add(x1 == Q(3, 4), x2 == Q(1, 2))
s.add(y != Q(run_network(a, b).numerator, run_network(a, b).denominator))
print(f"Faithfulness at x = (3/4, 1/2): another output possible? {s.check()}  (want unsat)")

# --------------------------------------------------------------------------
# 6. Exact constants.  Q(3, 4) is the rational 3/4.  Writing 0.75 in Python
# makes a float first; Z3 then converts that float, and most decimals (0.1,
# 0.37) are not exactly representable in binary.  Build constants from
# Q(numerator, denominator), or from strings such as RealVal("0.37").
# --------------------------------------------------------------------------
