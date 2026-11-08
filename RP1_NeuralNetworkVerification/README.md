# Research Project 1: Verifying Neural Networks with an SMT Solver

CS 8803, Logic in Computer Science, Fall 2026. The full instructions are in
`RP1_Instructions.pdf`. This page is only a quick start.

## Setup

```
python3 -m pip install z3-solver          # Python 3.10 or later
python3 -c "import z3; print(z3.get_version_string())"
python3 starter/toy_z3.py                 # the worked example: read it first
```

## The commands

All run from `code/`:

```
python3 faithful.py --net ../networks/N1.json                          # Part 1
python3 verify.py --net ../networks/N1.json --prop ../properties/N1_r1.json
python3 verify.py --net ../networks/N2.json --prop ../properties/N2_d0_i0_e04.json --bounds --triangle --timeout 30
python3 tests/test_public.py --part 2                                  # interim
python3 tests/test_public.py --part 3                                  # final
python3 run_experiments.py                                             # Part 3 experiment
```

## What you write

`code/nnv/encode.py`, `code/nnv/verify.py`, `code/nnv/bounds.py` — and nothing
else in `code/`. Before grading, every other provided file is put back to its
original version.

## Submissions

| Due | What | Where |
|---|---|---|
| Interim (Mon Nov 9) | `N0` by hand; Parts 1–2 on `N0` and `N1` | `interim/interimreport.pdf`, `interim/n0_manual.py`, `code/nnv/encode.py`, `code/nnv/verify.py` |
| Final (Sun Nov 15) | Parts 3–4 | `code/nnv/*.py`, `results/experiments.csv`, `finalreport.pdf` |

Submit by pushing this whole folder, at the top level of your
`cs8803-lcs-submissions` repository (Section 6 of the instructions).
