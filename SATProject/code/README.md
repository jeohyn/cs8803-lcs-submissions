# SAT Solver Project

## Requirements

- Python 3

## 1. Generate `puzzle.cnf`

The `encode_puzzle.py` script encodes the Einstein puzzle as a CNF formula and writes it to `puzzle.cnf`.

From the project root directory, run:

```powershell
python .\code\encode_puzzle.py
```

This generates the `puzzle.cnf` file in the project root directory.

## 2. Run the DPLL Solver

Run the DPLL solver on the generated CNF file:

```powershell
python .\code\DPLL.py -f .\puzzle.cnf
```

The solver reads the DIMACS CNF formula and outputs `SAT` with a satisfying assignment if a solution exists, or `UNSAT` if no solution exists.

## 3. Project Structure

```text
SATProject/
├── puzzle.cnf
├── solution.txt
└── code/
    ├── DPLL.py
    ├── README.md
    └── encode_puzzle.py
```

The generated `puzzle.cnf` file can be recreated by running the encoding script before executing the solver.

## Author

Georgia Institute of Technology
Computer Science
Jeong Hyeon Cha
