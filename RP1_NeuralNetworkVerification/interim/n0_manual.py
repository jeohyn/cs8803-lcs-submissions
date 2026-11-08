
from fractions import Fraction

from z3 import Or, Q, Real, Solver, sat, unsat

# Create real-valued variables
x1, x2 = Real("x1"), Real("x2")

z1, z2 = Real("z1"), Real("z2")
h1, h2 = Real("h1"), Real("h2")

z3, z4 = Real("z3"), Real("z4")
g1, g2 = Real("g1"), Real("g2")

y = Real("y")


#  Encode the N0 network manually

network = [
    # -1 <= x1, x2 <= 1
    x1 >= -1, x1 <= 1,
    x2 >= -1, x2 <= 1,

    # First affine layer
    z1 == x1 + x2,
    z2 == x1 - x2,

    # First ReLU
    h1 >= 0,
    h1 >= z1,
    Or(h1 <= 0, h1 <= z1),

    h2 >= 0,
    h2 >= z2,
    Or(h2 <= 0, h2 <= z2),

    # Second affine layer
    z3 == h1 + h2 - 1,
    z4 == h1 - h2,

    # Second ReLU
    g1 >= 0,
    g1 >= z3,
    Or(g1 <= 0, g1 <= z3),

    g2 >= 0,
    g2 >= z4,
    Or(g2 <= 0, g2 <= z4),

    # Output layer
    y == g1 - 2 * g2 + Q(1, 2),
]

# Convert Z3 rational values to Python Fractions
def to_fraction(value):
    return Fraction(
        value.numerator_as_long(),
        value.denominator_as_long()
    )

# Replay the network using exact arithmetic
def replay(a, b):
    z1_val = a + b
    h1_val = max(Fraction(0), z1_val) # Fraction(0) = 0

    z2_val = a - b
    h2_val = max(Fraction(0), z2_val)

    z3_val = h1_val + h2_val - 1
    g1_val = max(Fraction(0), z3_val)

    z4_val = h1_val - h2_val
    g2_val = max(Fraction(0), z4_val)

    y_val = g1_val - 2 * g2_val + Fraction(1, 2) # Fraction(1, 2) = 0.5

    print("    Network replay:")
    print(f"      z1 = {z1_val}, h1 = {h1_val}")
    print(f"      z2 = {z2_val}, h2 = {h2_val}")
    print(f"      z3 = {z3_val}, g1 = {g1_val}")
    print(f"      z4 = {z4_val}, g2 = {g2_val}")
    print(f"      y  = {y_val}")

    return y_val

# Check a property by searching for a counterexample
def check_property(name, violation):
    solver = Solver()
    solver.add(network)
    solver.add(violation)

    result = solver.check()

    stats = solver.statistics()
    decisions = (
        stats.get_key_value("decisions")
        if "decisions" in stats.keys()
        else 0
    )

    print(f"{name}: Z3 says {result} (decisions: {decisions})")

    if result == unsat:
        print("    -> The property HOLDS on the whole input box.")

    elif result == sat:
        model = solver.model()

        a = to_fraction(model.eval(x1, model_completion=True))
        b = to_fraction(model.eval(x2, model_completion=True))
        z3_y = to_fraction(model.eval(y, model_completion=True))

        print(f"    -> Counterexample: x1 = {a}, x2 = {b}")
        print(f"    -> Z3 output: y = {z3_y}")

        replay_y = replay(a, b) # Replay the network with the counterexample input

        print(f"    -> Replay matches Z3: {replay_y == z3_y}")

    else:
        print("    -> Z3 returned unknown.")

# Check the two N0 properties

# P1: y <= 3/2
# Violation: y > 3/2
check_property("P1 (y <= 3/2)", y > Q(3, 2))

print()

# P2: y >= -2
# Violation: y < -2
check_property("P2 (y >= -2)", y < Q(-2, 1))
