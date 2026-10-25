# SAT Solver Project

## Requirements

- Python 3
- Libraries : pandas, openpyxl, matplotlib (for processing and visualizing benchmark results)

## Project Introduction

This project aims to implement a SAT solver using the DPLL algorithm and compare the performance of different branch variable selection heuristics.

This project encodes the Einstein puzzle into a CNF (Conjunctive Normal Form) logic expression to verify the accuracy of a SAT solver and measure execution time and branch count on random 3-SAT problems.

## 2. Execution

All commands are based on running from the project root directory.

### 2.1 Einstein puzzle

The `encode_puzzle.py` script encodes the Einstein puzzle as a CNF formula and writes it to `puzzle.cnf`.

```powershell
python .\code\encode_puzzle.py
```

The solver reads the DIMACS CNF formula and outputs `SAT` with a satisfying assignment if a solution exists, or `UNSAT` if no solution exists.

```powershell
python .\code\DPLL.py -f .\puzzle.cnf
```

### 2.2 Heuristics

The output includes the heuristics used, execution time, number of branches, SAT/UNSAT decision.

#### 2.2.1 Random Heuristic

```powershell
python .\code\DPLL.py -f .\puzzle.cnf --heuristic random
```

#### 2.2.2 2-Clause Heuristic

```powershell
python .\code\DPLL.py -f .\puzzle.cnf --heuristic 2clause
```

#### 2.2.3 JW Heuristic

```powershell
python .\code\DPLL.py -f .\puzzle.cnf --heuristic jw
```

### 2.3 Execute any DIMACS CNF file

CNF files in other DIMACS formats can also be entered using the -f option.

```powershell
python .\code\DPLL.py -f .\path\to\input.cnf
```

Replace path\to\input.cnf with the actual path to the CNF file you want to run.

### 2.4 Execute the benchmark

A performance experiment on a random 3-SAT problem can be run with the following command.

```powershell
python .\code\benchmark.py
```

You can check supported options and settings with the following command.

```powershell
python .\code\benchmark.py --help
```

Benchmark results are saved as an Excel file.

### 2.5 Benchmark Result Visualization

Check the path to the result file and the visualization script `plot_benchmark_results.py`, then run them as follows.

```powershell
python .\code\plot_benchmark_results.py .\benchmark_results.xlsx
```

## 3. Project Structure

```text
SATProject/
├── puzzle.cnf
├── solution.txt
├── interimreport.pdf
├── finalreport.pdf
└── code/
    ├── DPLL.py
    ├── encode_puzzle.py
    ├── generate_3sat.py
    ├── benchmark.py
    ├── plot_benchmark_results.py
    └── README.md
```

The generated `puzzle.cnf` file can be recreated by running the encoding script before executing the solver.

## Author

Georgia Institute of Technology
Computer Science
Jeong Hyeon Cha
