"""Loading feed-forward ReLU networks, and running them in exact arithmetic.

PROVIDED -- do not modify.  The graders use this file unchanged.

A network is a JSON file of the form

    {
      "name":   "N0",
      "inputs": 2,
      "layers": [
        {"weights": [["1", "1"], ["1", "-1"]], "bias": ["0", "0"], "activation": "relu"},
        ...
        {"weights": [["1", "-2"]],            "bias": ["1/2"],     "activation": "linear"}
      ]
    }

Every number is a string holding an exact rational ("0.37", "-1", "3/2").
Row i of "weights" holds the weights INTO neuron i of that layer, so a layer
computes   z = W x + b   and then applies its activation:
"relu" gives  max(0, z)  componentwise, "linear" gives  z  unchanged.
Only the last layer is linear.

THE MEANING OF A NETWORK IS DEFINED BY `Network.forward` BELOW: exact rational
arithmetic, no floating point anywhere.  "The network outputs y on input x"
means `forward(x) == y`, and every verdict in this project is about that.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
from typing import List, Sequence

import z3


def frac(s) -> Fraction:
    """Turn a number into an exact Fraction.

    Input:   s, a string such as "0.37", "-1" or "3/2", or an int or Fraction.
    Returns: the Fraction with exactly that value (frac("0.1") is 1/10).
    """
    return s if isinstance(s, Fraction) else Fraction(str(s))


def zval(q: Fraction) -> z3.ArithRef:
    """Turn a rational number into an exact Z3 constant.  Use this, never float(q).

    Input:   q, a Fraction (or anything frac accepts, such as "0.37").
    Returns: a Z3 real constant equal to q, for use in Z3 formulas,
             e.g.  zval(w) * x  or  y > zval(d).
    """
    q = frac(q)
    return z3.Q(q.numerator, q.denominator)


def fraction_of_z3(v) -> Fraction:
    """Turn a value from a Z3 model back into an exact Fraction.

    Input:   v, a rational constant from a model, e.g. m.eval(x, model_completion=True)
             for a model m = s.model() and a Z3 variable x.
    Returns: the Fraction with the same value (3/7, -2, ...).
    Raises ValueError if v is not a rational constant.
    """
    if z3.is_rational_value(v):
        return Fraction(v.numerator_as_long(), v.denominator_as_long())
    if z3.is_int_value(v):
        return Fraction(v.as_long())
    raise ValueError(f"not a rational constant: {v}")


class Layer:
    """One layer of a network.

    Attributes
      weights      list of lists of Fractions: weights[i][j] is the weight from
                   input j of the layer into neuron i.
      bias         list of Fractions: bias[i] is the bias of neuron i.
      activation   "relu" (hidden layers) or "linear" (the last layer).
      width        the number of neurons, len(bias).
      fan_in       the number of inputs of the layer, len(weights[0]).

    The layer maps a vector v of length fan_in to the pre-activations
    z[i] = sum_j weights[i][j] * v[j] + bias[i], and then to max(0, z[i]) if
    activation is "relu", or to z[i] itself if it is "linear".
    """

    def __init__(self, weights: List[List[Fraction]], bias: List[Fraction], activation: str):
        if activation not in ("relu", "linear"):
            raise ValueError(f"unknown activation {activation!r}")
        if len(weights) != len(bias):
            raise ValueError("weights and bias disagree on the layer width")
        self.weights = weights            # weights[i][j]: input j -> neuron i
        self.bias = bias
        self.activation = activation

    @property
    def width(self) -> int:
        return len(self.bias)

    @property
    def fan_in(self) -> int:
        return len(self.weights[0])


class Network:
    """A feed-forward ReLU network.

    Attributes
      name        a string, e.g. "N1".
      inputs      the number of inputs.
      layers      list of Layer objects, from the first layer to the last.
                  Every layer but the last is "relu"; the last is "linear".
      outputs     the number of outputs, the width of the last layer.
      num_relus   the total number of ReLU neurons.
    """

    def __init__(self, name: str, inputs: int, layers: List[Layer]):
        self.name = name
        self.inputs = inputs
        self.layers = layers
        prev = inputs
        for k, L in enumerate(layers):
            if any(len(row) != prev for row in L.weights):
                raise ValueError(f"layer {k}: every row needs {prev} weights")
            prev = L.width
        if layers[-1].activation != "linear":
            raise ValueError("the last layer must be linear")
        if any(L.activation != "relu" for L in layers[:-1]):
            raise ValueError("every layer but the last must be relu")

    # -- structure -------------------------------------------------------
    @property
    def outputs(self) -> int:
        return self.layers[-1].width

    @property
    def num_relus(self) -> int:
        return sum(L.width for L in self.layers if L.activation == "relu")

    def shape(self) -> List[int]:
        """Returns the list [inputs, width of layer 0, width of layer 1, ...]."""
        return [self.inputs] + [L.width for L in self.layers]

    # -- semantics -------------------------------------------------------
    def forward(self, x: Sequence) -> List[Fraction]:
        """Run the network on one input, in exact arithmetic.

        Input:   x, a list of numbers (Fractions, ints or strings such as
                 "0.75"), one per input of the network.
        Returns: the list of the network's outputs on x, as Fractions, one per
                 output.  This function DEFINES what the network computes.
        Example: for N0, forward(["1", "1"]) returns [Fraction(-5, 2)].
        """
        v = [frac(t) for t in x]
        if len(v) != self.inputs:
            raise ValueError(f"expected {self.inputs} inputs, got {len(v)}")
        for L in self.layers:
            z = [sum((w * t for w, t in zip(row, v)), Fraction(0)) + b
                 for row, b in zip(L.weights, L.bias)]
            v = [max(Fraction(0), t) for t in z] if L.activation == "relu" else z
        return v

    def preactivations(self, x: Sequence) -> List[List[Fraction]]:
        """The pre-activations of every layer on one input, in exact arithmetic.

        Input:   x, a list of numbers, one per input of the network.
        Returns: a list with one entry per layer; entry k is the list of the
                 pre-activations z_k[i] of layer k on x, as Fractions.
        """
        v = [frac(t) for t in x]
        out = []
        for L in self.layers:
            z = [sum((w * t for w, t in zip(row, v)), Fraction(0)) + b
                 for row, b in zip(L.weights, L.bias)]
            out.append(z)
            v = [max(Fraction(0), t) for t in z] if L.activation == "relu" else z
        return out


def load_network(path) -> Network:
    """Read a network from a JSON file.

    Input:   path, the file name, e.g. "../networks/N1.json".
    Returns: the Network it describes (format: see the top of this file).
    """
    d = json.loads(Path(path).read_text())
    layers = [Layer([[frac(w) for w in row] for row in L["weights"]],
                    [frac(b) for b in L["bias"]],
                    L["activation"]) for L in d["layers"]]
    return Network(d.get("name", Path(path).stem), int(d["inputs"]), layers)
