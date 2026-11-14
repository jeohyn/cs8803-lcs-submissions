"""Encoding a ReLU network as a formula of linear real arithmetic (LRA).

YOU WRITE THE FUNCTION `encode` IN THIS FILE.  Keep its name and its arguments
exactly as they are: the provided command-line tools and the graders call it
with these arguments.

Read Section 4.5.5 of the lecture notes before starting.  The one idea you need
(Lemma 16 there):

    h = max(0, z)   is equivalent to   h >= 0  and  h >= z  and  (h <= 0  or  h <= z)

-- two linear atoms and ONE binary clause.  A network with n ReLUs is
therefore a conjunction of linear (in)equalities and n binary clauses over
linear atoms, and that is exactly the input DPLL(T) with T = LRA is built for.
`starter/toy_z3.py` writes this out by hand for a 2-ReLU network.
"""
from __future__ import annotations

from fractions import Fraction
from typing import List, Optional, Sequence, Tuple

import z3

from .network import Network, zval

# The type of the bounds produced by bounds.interval_bounds (Part 3).
# A value B of this type has one entry per layer of the network, the last
# layer included.  B[k] is a pair (l, u) of lists of Fractions, one number per
# neuron of layer k:  l[i] <= z_k[i] <= u[i]  for the PRE-activation z_k[i].
Bounds = List[Tuple[List[Fraction], List[Fraction]]]


class Encoding:
    """What `encode` returns.  PROVIDED.

    Create one with  E = Encoding()  and fill in its four lists:

    E.xs           list of Z3 Real variables, one per input of the network
                   (length net.inputs).
    E.zs           list with one entry per layer; E.zs[k] is the list of Z3
                   Real variables for the pre-activations of layer k (length
                   net.layers[k].width).
    E.hs           list with one entry per layer; E.hs[k] is the list of Z3
                   Real variables (or terms) for the post-activations of layer
                   k.  For the last layer, which is linear, E.hs[-1] is the
                   same list as E.zs[-1].
    E.constraints  list of Z3 formulas (Booleans).  The encoding is their
                   CONJUNCTION; you never need to build the And yourself.

    E.ys           (read-only) the list of Z3 variables for the outputs of the
                   network, i.e. E.hs[-1].  Its length is net.outputs, and
                   E.ys[j] is output j, counting from 0.
    """

    def __init__(self):
        self.xs: List[z3.ArithRef] = []
        self.zs: List[List[z3.ArithRef]] = []
        self.hs: List[List[z3.ArithRef]] = []
        self.constraints: List[z3.BoolRef] = []

    @property
    def ys(self):
        return self.hs[-1]


def encode(net: Network, lo: Sequence[Fraction], hi: Sequence[Fraction],
           encoding: str = "clause", bounds: Optional[Bounds] = None,
           triangle: bool = False) -> Encoding:
    """Encode the network `net`, restricted to the input box [lo, hi].

    Inputs
      net       the network, a Network (see nnv/network.py).  Use net.inputs,
                net.layers, and for each layer L: L.weights[i][j] (weight from
                input j into neuron i), L.bias[i], L.activation ("relu" or
                "linear") and L.width.  All numbers are Fractions.
      lo, hi    lists of Fractions, each of length net.inputs: the box is
                lo[i] <= x_i <= hi[i] for every input i.
      encoding  how to encode each ReLU, a string:
                  "clause"  two linear atoms plus one binary clause
                            (Lemma 16 of the lecture notes).          [Part 1]
                  "ite"     the equation  h == If(z >= 0, z, 0).      [Part 1]
      bounds    None (no bound information; Parts 1 and 2), or a value B of
                type Bounds (see above), as computed by
                bounds.interval_bounds(net, lo, hi).                  [Part 3]
                When given: for every neuron, assert l <= z <= u; replace the
                ReLU of every neuron with l >= 0 by the equation h == z, and of
                every neuron with u <= 0 by h == 0.  Only the other neurons
                keep their ReLU encoding.
      triangle  False, or True together with bounds and with
                encoding = "clause" (it is never used otherwise).     [Part 3]
                When True: for every neuron that keeps its ReLU encoding
                (l < 0 < u), keep that encoding and also assert the triangle
                constraint (TC) of Section 5.2, in the form
                h * (u - l) <= u * (z - l), where l = B[k][0][i] and
                u = B[k][1][i] are the neuron's bounds.  Stable neurons and
                the last layer get no triangle constraint.

    Returns
      an Encoding E (see the class above), with E.xs, E.zs, E.hs and
      E.constraints filled in.  Its meaning must be EXACTLY the network on the
      box: a choice of values for all the variables satisfies every formula
      in E.constraints if and only if x lies in [lo, hi] and the values of
      E.zs, E.hs and E.ys are the ones the network computes on x.  In
      particular, the values of E.ys are net.forward(x).

    Use zval(q) for every constant: never float().
    """
    # raise NotImplementedError("Part 1: write encode()")
    if encoding not in ("clause", "ite"):
        raise ValueError("encoding must be 'clause' or 'ite'")

    if triangle and encoding != "clause":
        raise ValueError("triangle=True is supported only with encoding='clause'")
    
    if triangle and encoding != "clause":
        raise ValueError(
            "triangle=True is supported only with encoding='clause'"
        )

    E = Encoding()

    # Input variables and input box constraints
    E.xs = [z3.Real(f"x_{i}") for i in range(net.inputs)]

    for i, x in enumerate(E.xs):
        E.constraints.extend([
            x >= zval(lo[i]),
            x <= zval(hi[i])
        ])

    previous = E.xs

    # Encode each layer
    for k, layer in enumerate(net.layers):

        zs_k = [
            z3.Real(f"z_{k}_{i}")
            for i in range(layer.width)
        ]
        E.zs.append(zs_k)

        # Affine transformation: z = Wv + b
        for i in range(layer.width):
            affine = sum(
                (
                    zval(layer.weights[i][j]) * previous[j]
                    for j in range(len(previous))
                ),
                zval(Fraction(0))
            ) + zval(layer.bias[i])

            E.constraints.append(zs_k[i] == affine)

            # Optional interval bounds
            if bounds is not None:
                lower = bounds[k][0][i]
                upper = bounds[k][1][i]

                E.constraints.extend([
                    zs_k[i] >= zval(lower),
                    zs_k[i] <= zval(upper)
                ])

        # Linear output layer
        if layer.activation == "linear":
            hs_k = zs_k

        # ReLU hidden layers
        else:
            hs_k = [
                z3.Real(f"h_{k}_{i}")
                for i in range(layer.width)
            ]

            for i, (z, h) in enumerate(zip(zs_k, hs_k)):

                # Stable ReLU neurons, if bounds are available
                if bounds is not None:
                    lower = bounds[k][0][i]
                    upper = bounds[k][1][i]

                    if lower >= 0:
                        E.constraints.append(h == z)
                        continue

                    if upper <= 0:
                        E.constraints.append(h == 0)
                        continue

                else:
                    lower = upper = None

                # ReLU encoding
                if encoding == "clause":
                    E.constraints.extend([
                        h >= 0,
                        h >= z,
                        z3.Or(h <= 0, h <= z)
                    ])

                elif encoding == "ite":
                    E.constraints.append(
                        h == z3.If(z >= 0, z, 0)
                    )

                # Optional triangle constraint
                if triangle and bounds is not None:
                    E.constraints.append(
                        h * zval(upper - lower)
                        <= zval(upper) * (z - zval(lower))
                    )

        E.hs.append(hs_k)
        previous = hs_k

    return E