"""Loading properties, and deciding exactly whether an input violates one.

PROVIDED -- do not modify.  The graders use this file unchanged.

A property is a JSON file.  There are two kinds.

1. "bound": an upper bound on a linear function of the outputs, over a box.

    {"name": "N0_p1", "network": "N0.json", "kind": "bound",
     "domain": [["-1", "1"], ["-1", "1"]],
     "c": ["1"], "d": "3/2"}

   The property HOLDS if and only if  for every x in the box `domain`,
   c . f(x) <= d.
   An input x in the box with  c . f(x) > d  is a counterexample.

2. "robust": local robustness of a classifier around a point x0.

    {"name": "N2_d7_i4_e06", "network": "N2.json", "kind": "robust",
     "domain": [["0", "1"], ...], "x0": ["0", "0.25", ...], "eps": "0.06",
     "label": 7}

   Let B = { x : |x_i - x0_i| <= eps for all i }  intersected with `domain`.
   The property HOLDS if and only if  for every x in B  and every class
   j != label,
   f(x)_label > f(x)_j  (strictly).
   An input x in B with  f(x)_j >= f(x)_label  for at least one j != label  is a
   counterexample.  Ties count as violations.

`Property.box()` returns the input box (lo, hi) the quantifier ranges over, for
both kinds, already intersected with the domain.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
from typing import List, Optional, Sequence, Tuple

from .network import Network, frac


class Property:
    """A property of a network, read from a JSON file (see the top of this file).

    Attributes, for both kinds
      name      a string, e.g. "N1_r2".
      network   the file name of the network it is about, e.g. "N1.json".
      kind      "bound" or "robust".
      domain    list of pairs (lo, hi) of Fractions, one per input: the input
                domain.

    Attributes, kind "bound"  (the property: c . f(x) <= d on the domain)
      c         list of Fractions, one per output.
      d         a Fraction.

    Attributes, kind "robust"  (the property: class `label` strictly wins
                                everywhere within eps of x0)
      x0        list of Fractions, one per input: the centre point.
      eps       a Fraction: the radius.
      label     an int: the class that must win, as a position in the list of
                outputs, counting from 0.
    """

    def __init__(self, d: dict):
        self.name = d["name"]
        self.network = d.get("network")
        self.kind = d["kind"]
        self.domain = [(frac(lo), frac(hi)) for lo, hi in d["domain"]]
        if self.kind == "bound":
            self.c = [frac(t) for t in d["c"]]
            self.d = frac(d["d"])
        elif self.kind == "robust":
            self.x0 = [frac(t) for t in d["x0"]]
            self.eps = frac(d["eps"])
            self.label = int(d["label"])
        else:
            raise ValueError(f"unknown property kind {self.kind!r}")

    def box(self) -> Tuple[List[Fraction], List[Fraction]]:
        """The input box the property quantifies over.

        Returns: a pair (lo, hi) of lists of Fractions, one entry per input;
                 the box is lo[i] <= x_i <= hi[i].  For kind "bound" this is
                 the domain; for kind "robust" it is the box of points within
                 eps of x0 in every coordinate, cut down to the domain.
        """
        if self.kind == "bound":
            return [lo for lo, _ in self.domain], [hi for _, hi in self.domain]
        lo = [max(a, x - self.eps) for (a, _), x in zip(self.domain, self.x0)]
        hi = [min(b, x + self.eps) for (_, b), x in zip(self.domain, self.x0)]
        return lo, hi

    def output_violated(self, y: Sequence[Fraction]) -> bool:
        """Decide whether a vector of output values violates the property.

        Input:   y, a list of Fractions, one per output of the network.
        Returns: True if y VIOLATES the property, False if y satisfies it:
                   kind "bound":  c . y > d              (strict)
                   kind "robust": y[j] >= y[label] for at least one j != label
                                  (non-strict: a tie is a violation)
        Your function `violation` in nnv/verify.py must say the same thing
        as a Z3 formula.
        """
        if self.kind == "bound":
            return sum((ci * yi for ci, yi in zip(self.c, y)), Fraction(0)) > self.d
        return any(y[j] >= y[self.label] for j in range(len(y)) if j != self.label)

    def check_counterexample(self, net: Network, x: Sequence) -> Optional[str]:
        """Check that an input really violates the property, by running the network.

        Inputs:  net, the Network; x, a list of numbers, one per input.
        Returns: None if x is a genuine counterexample (x lies in the box and
                 net.forward(x) violates the property); otherwise a string
                 saying why it is not.
        """
        x = [frac(t) for t in x]
        if len(x) != net.inputs:
            return f"counterexample has {len(x)} coordinates, network has {net.inputs} inputs"
        lo, hi = self.box()
        for i, (a, t, b) in enumerate(zip(lo, x, hi)):
            if not (a <= t <= b):
                return f"x[{i}] = {t} lies outside [{a}, {b}]"
        y = net.forward(x)
        if not self.output_violated(y):
            return f"the network's actual output {[str(t) for t in y]} satisfies the property"
        return None


def load_property(path) -> Property:
    """Read a property from a JSON file.

    Input:   path, the file name, e.g. "../properties/N1_r1.json".
    Returns: the Property it describes.
    """
    return Property(json.loads(Path(path).read_text()))
