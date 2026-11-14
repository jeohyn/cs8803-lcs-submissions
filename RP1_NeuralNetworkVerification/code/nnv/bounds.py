"""Interval bound propagation (Part 3).

YOU WRITE THE FUNCTION `interval_bounds` IN THIS FILE.  Keep its name and its
arguments exactly as they are.  `count_stable` is provided.
"""
from __future__ import annotations

from fractions import Fraction
from typing import List, Sequence, Tuple

from .network import Network

# The type of the result of interval_bounds; see the comment on Bounds in
# nnv/encode.py.
Bounds = List[Tuple[List[Fraction], List[Fraction]]]


def interval_bounds(net: Network, lo: Sequence[Fraction], hi: Sequence[Fraction]) -> Bounds:
    """Sound bounds on every pre-activation, for inputs in the box [lo, hi].

    Inputs
      net       the network, a Network (see nnv/network.py).
      lo, hi    lists of Fractions, each of length net.inputs: the box is
                lo[i] <= x_i <= hi[i] for every input i.

    Returns
      a list B with one entry per layer of `net`, the last layer included.
      B[k] is a pair (l, u) of lists of Fractions, each of length
      net.layers[k].width, such that for every input x in the box and every
      neuron i of layer k

          l[i] <= z_k[i](x) <= u[i],

      where z_k[i](x) is the pre-activation of neuron i of layer k on the
      input x (net.preactivations(x)[k][i]).  Compute them layer by layer
      with Rules 1 and 2 of Section 5.1 of the instructions.

    Compute in Fractions (exact): a bound computed in floats is not sound.
    """
    # raise NotImplementedError("Part 3: write interval_bounds()")
    if len(lo) != net.inputs or len(hi) != net.inputs:
        raise ValueError("lo and hi must have one entry per network input")
    
    lower_in = [Fraction(v) for v in lo]
    upper_in = [Fraction(v) for v in hi]
    if any(a > b for a, b in zip(lower_in, upper_in)):
        raise ValueError("each lower input bound must be <= its upper bound")
    
    result: Bounds = []
    
    for layer in net.layers:
        lower_z: List[Fraction] = []
        upper_z: List[Fraction] = []

        for weights, bias in zip(layer.weights, layer.bias):
            low = Fraction(bias)
            high = Fraction(bias)
    
            for weight, a, b in zip(weights, lower_in, upper_in):
                weight = Fraction(weight)
                if weight >= 0:
                    low += weight * a
                    high += weight * b
                else:
                    low += weight * b
                    high += weight * a
    
            lower_z.append(low)
            upper_z.append(high)
    
        result.append((lower_z, upper_z))

        if layer.activation == "relu":
            lower_in = [max(Fraction(0), v) for v in lower_z]
            upper_in = [max(Fraction(0), v) for v in upper_z]
        else:
            # The final layer is linear. This is included for completeness;
            # no subsequent layer normally consumes its outputs.
            lower_in, upper_in = lower_z, upper_z
    
    return result


def count_stable(net: Network, bounds: Bounds) -> Tuple[int, int, int]:
    """Count the ReLU neurons whose phase the bounds fix.  PROVIDED.

    Inputs
      net       the network, a Network.
      bounds    bounds on the pre-activations, as returned by interval_bounds.

    Returns
      a triple (active, inactive, unstable) of numbers of ReLU neurons, over
      all hidden layers:  active   = neurons with lower bound >= 0,
                          inactive = neurons with upper bound <= 0,
                          unstable = all the others.
    """
    act = ina = uns = 0
    for L, (l, u) in zip(net.layers, bounds):
        if L.activation != "relu":
            continue
        for a, b in zip(l, u):
            if a >= 0:
                act += 1
            elif b <= 0:
                ina += 1
            else:
                uns += 1
    return act, ina, uns
