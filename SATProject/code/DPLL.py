import argparse
import random

CATEGORIES ={
    "nationality":["Brit", "Swede", "Dane", "Norwegian", "German"],
    "color":["Red", "Green", "White", "Yellow", "Blue"],
    "beverage":[ "Tea", "Coffee", "Milk", "Beer", "Water"],
    "cigar":["PallMall", "Dunhill", "Blends", "Bluemasters", "Prince"],
    "pet":[ "Dogs", "Birds", "Cats", "Horse", "Fish"],
}

def read_dimacs(filename):
    clauses = []
    num_vars = 0

    with open(filename, "r") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            #comment
            if line.startswith("c"):
                continue
            #problem line
            if line.startswith("p"):
                parts = line.split()
                num_vars = int(parts[2])
                continue
            #clause
            literals = list(map(int, line.split()))
            #delete last 0
            if literals[-1] == 0:
                literals.pop()
            clauses.append(literals)
    return num_vars, clauses

def literal_value(literal, assignment):
    variable = abs(literal)
    if variable not in assignment:
        return None
    value = assignment[variable]

    if literal > 0: return value
    else: return not value

#clause = SAT -> finish
# Conflict -> fail -> backtrack
# Unit -> unit propagation. ex) False or False or X -> X = true
# Unresolved -> cannot solve now. ex) False or X or Y -> continue
def clause_status(clause, assignment):
    unassigned = []

    for literal in clause:
        value = literal_value(literal, assignment)
        if value is True:
            return "SAT"
        if value is None:
            unassigned.append(literal)

    #every literl = false
    if len(unassigned) == 0:
        return "conflict"
    if len(unassigned) == 1:
         return "unit"
    return "unresolved"

#find unit clause
def get_unit(clause, assignment):
    unassigned = []
    for literal in clause:
        value = literal_value(literal, assignment)
        if value is None:
            unassigned.append(literal)
        elif value is True: #result = true, no need to unit propagation
            return None

    if len(unassigned) == 1:
        return unassigned[0]
    return None #len(unassigned) > 1

#unit propagation
def unit_propagation(clauses, assignment):
    while True: #unit propagation could make another unit clause
        found_unit = False
        for clause in clauses:
            status = clause_status(clause, assignment)
            if status == "conflict":
                return False
            if status == "unit":
                literal = get_unit(clause, assignment)
                var = abs(literal)
                value = literal > 0
                #var > 0
                #literal < 0 - value : false
                #literal > 0 - value : true

                if var in assignment:
                    #literal < 0 - var should be false (literal = not var = true)
                    #literal > 0 - var should be true
                    if assignment[var] != value: #conflict
                        return False
                else:
                    assignment[var] = value
                found_unit = True
        if not found_unit: #no more unit clause - finish while loop
            break
    return True

def form_sat(clauses, assignment):
    for clause in clauses:
        if clause_status(clause, assignment) != "SAT":
            return False
    return True

#random choice heuristic
def random_var(num_var, assignment):
    unassigned=[
        variable
        for variable in range(1, num_var + 1)
        if variable not in assignment
    ]
    if not unassigned:#all assigned
        return None
    return random.choice(unassigned)

def dpll(clauses, num_var, assignment):

    if not unit_propagation(clauses, assignment): #check conflict
        return None
    if form_sat(clauses, assignment): #check SAT
        return assignment

    #random heuristic
    #1. True
    variable = random_var(num_var, assignment)
    if variable is None:
        return None
    assignment_true = assignment.copy()
    assignment_true[variable] = True
    result = dpll(clauses, num_var, assignment_true)
    if result is not None:
        return result

    #2. False
    assignment_false = assignment.copy()
    assignment_false[variable] = False
    result = dpll(clauses, num_var, assignment_false)
    if result is not None:
        return result

    return None


def verify_solution(clauses, assignment):
    for index, clause in enumerate(clauses, start=1):
        satisfied = any(
            (literal > 0 and assignment.get(abs(literal)) is True)
            or
            (literal < 0 and assignment.get(abs(literal)) is False)
            for literal in clause
        )

        if not satisfied:
            print(f"Verification failed at clause {index}: {clause}")
            return False

    return True

def print_solution(assignment):
    variable = 1
    houses = {house: {} for house in range(1, 6)}

    for category, values in CATEGORIES.items():
        for value in values:
            for house in range(1, 6):
                if assignment.get(variable, False):
                    houses[house][category] = value
                variable += 1

    print("\nEinstein Puzzle Solution:")
    for house in range(1, 6):
        print(f"House {house}: {houses[house]}")

    for house in range(1, 6):
        if houses[house].get("pet") == "Fish":
            print(f"\nAnswer: The {houses[house]['nationality']} owns the fish.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "-f", "--file", required=True, help="Path to DIMACS CNF file"
    )
    args = parser.parse_args()

    num_var, clauses = read_dimacs(args.file)

    assignment = {}
    result = dpll(clauses, num_var, assignment)

    if result is None:
        print("UNSAT")
    else:
        if not verify_solution(clauses, result):
            print("ERROR: Invalid SAT assignment")
            return
        print("SAT")
        print_solution(result)
        for var in range(1, num_var + 1):
            value = result.get(var, False)
            if value:
                print(var, end = " ")
            else:
                print(-var, end = " ")
        print("0")
        
        
if __name__=="__main__":
    main()