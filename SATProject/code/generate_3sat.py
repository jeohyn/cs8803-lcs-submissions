import argparse
import random

def generate_3sat(num_vars, num_clauses, rng = None):
    if num_vars < 3:
        raise ValueError("3-SAT requires at least 3 variables.")
    if num_clauses < 0:
        raise ValueError("Number of clauses cannot be negative")
    if rng is None:
        rng = random.Random()

    clauses = []

    for _ in range(num_clauses):
        variables = rng.sample(range(1, num_vars + 1), 3)
        clause = [
            var if rng.random() < 0.5 else -var
            for var in variables
        ]

        clauses.append(clause)
    return clauses

def write_dimacs(filename, num_vars, clauses):
    with open(filename, "w", encoding="ascii") as f:
        f.write("c Random 3-SAT instance\n")
        f.write(f"p cnf {num_vars} {len(clauses)}\n")

        for clause in clauses:
            f.write(" ".join(map(str, clause))+" 0\n")

def main():
    parser = argparse.ArgumentParser(
        description = "Generate a random 3-SAT DIMACS formula."
    )
    parser.add_argument("-n", "--variables", type = int, required = True)
    parser.add_argument("-l", "--clauses", type = int, required = True)
    parser.add_argument("-o", "--output", required = True)
    parser.add_argument("--seed", type=int, default = None)

    args = parser.parse_args()

    rng = random.Random(args.seed)
    clauses = generate_3sat(args.variables, args.clauses, rng)
    write_dimacs(args.output, args.variables, clauses)

    print(f"Generated: {args.output}")
    print(f"Variables: {args.variables}")
    print(f"Clauses: {len(clauses)}")
    print(f"L/N: {len(clauses)/args.variables:.2f}")

if __name__ == "__main__":
    main()
    