import argparse
import random
import time
from collections import defaultdict

CATEGORIES = {
    "nationality": ["Brit", "Swede", "Dane", "Norwegian", "German"],
    "color": ["Red", "Green", "White", "Yellow", "Blue"],
    "beverage": ["Tea", "Coffee", "Milk", "Beer", "Water"],
    "cigar": ["PallMall", "Dunhill", "Blends", "Bluemasters", "Prince"],
    "pet": ["Dogs", "Birds", "Cats", "Horse", "Fish"],
}


def read_dimacs(filename):
    clauses = []
    num_vars = 0

    with open(filename, "r") as f:
        for line_number, line in enumerate(f, start=1):
            line = line.strip()

            if not line or line.startswith("c"):
                continue

            if line.startswith("p"):
                parts = line.split()
                num_vars = int(parts[2])
                continue

            literals = list(map(int, line.split()))

            if not literals or literals[-1] != 0:
                raise ValueError(
                    f"Invalid DIMACS clause at line {line_number}: {line}"
                )

            clauses.append(literals[:-1])

    return num_vars, clauses


def literal_value(literal, assignment):
    value = assignment.get(abs(literal))

    if value is None:
        return None

    return value if literal > 0 else not value


def clause_status(clause, assignment):
    unassigned = 0

    for literal in clause:
        value = literal_value(literal, assignment)

        if value is True:
            return "SAT"

        if value is None:
            unassigned += 1

    if unassigned == 0:
        return "conflict"

    if unassigned == 1:
        return "unit"

    return "unresolved"


def get_unit(clause, assignment):
    unassigned_literal = None
    count = 0

    for literal in clause:
        value = literal_value(literal, assignment)

        if value is True:
            return None

        if value is None:
            count += 1
            unassigned_literal = literal

            if count > 1:
                return None

    return unassigned_literal if count == 1 else None


def unit_propagation(clauses, assignment):
    while True:
        units = []

        for clause in clauses:
            status = clause_status(clause, assignment)

            if status == "conflict":
                return False

            if status == "unit":
                literal = get_unit(clause, assignment)

                if literal is not None:
                    units.append(literal)

        if not units:
            return True

        changed = False

        for literal in units:
            var = abs(literal)
            value = literal > 0

            if var in assignment:
                if assignment[var] != value:
                    return False
            else:
                assignment[var] = value
                changed = True

        if not changed:
            return True


def form_sat(clauses, assignment):
    return all(
        clause_status(clause, assignment) == "SAT"
        for clause in clauses
    )


def choose_variable(clauses, num_var, assignment, heuristic):
    unresolved = []
    variables = set()

    for clause in clauses:
        clause_satisfied = False
        remaining = []

        for literal in clause:
            value = literal_value(literal, assignment)

            if value is True:
                clause_satisfied = True
                break

            if value is None:
                remaining.append(literal)

        if not clause_satisfied:
            unresolved.append(remaining)
            variables.update(abs(lit) for lit in remaining)

    if not variables:
        return None

    ordered_variables = sorted(variables)

    if heuristic == "random":
        return random.choice(ordered_variables)

    if heuristic == "2clause":
        scores = {var: 0 for var in ordered_variables}

        for clause in unresolved:
            if len(clause) == 2:
                for literal in clause:
                    scores[abs(literal)] += 1

        best_score = max(scores.values())

        if best_score == 0:
            return random.choice(ordered_variables)

        candidates = [
            var for var, score in scores.items()
            if score == best_score
        ]

        return random.choice(candidates)

    if heuristic == "jw":
        scores = {var: 0.0 for var in ordered_variables}

        for clause in unresolved:
            weight = 2.0 ** (-len(clause))

            for literal in clause:
                scores[abs(literal)] += weight

        best_score = max(scores.values())

        candidates = [
            var for var, score in scores.items()
            if score == best_score
        ]

        return random.choice(candidates)

    raise ValueError(f"Unknown heuristic: {heuristic}")


class _WatchedDPLL:
    """
    Key Optimizations:
    1. Do not inspect all clauses when assignments change.
    2. Prioritize checking only the clauses watching the literal that just became False.
    3. Use the trail to roll back to the assignment state prior to the branch.
    4. Maintain the random, 2-clause, and JW heuristics.
    """

    def __init__(
        self,
        clauses,
        num_vars,
        heuristic,
        stats,
        initial_assignment
    ):
        self.clauses = clauses
        self.num_vars = num_vars
        self.heuristic = heuristic
        self.stats = stats

        # -1: unassign, 0: False, 1: True
        self.values = [-1] * (num_vars + 1)

        # assign literal record
        self.trail = []

        # The start position of the trail that has not yet been propagated.
        self.qhead = 0

        # The indices of the literals watched by each clause.
        self.watched_positions = []

        # literal -> List of clause indices watching the corresponding literal.
        self.watch_lists = defaultdict(list)

        self.initial_units = []
        self.has_empty_clause = False

        # Initialize watched literals
        for ci, clause in enumerate(clauses):

            # empty clause => UNSAT
            if len(clause) == 0:
                self.has_empty_clause = True
                self.watched_positions.append([])

            # unit clause -> propagation
            elif len(clause) == 1:
                self.watched_positions.append([0])
                self.initial_units.append(clause[0])

            # The remaining clauses watch their first two literals.
            else:
                self.watched_positions.append([0, 1])

                self.watch_lists[clause[0]].append(ci)
                self.watch_lists[clause[1]].append(ci)

        # check assignment
        for var, value in initial_assignment.items():

            if var < 1 or var > num_vars:
                raise ValueError(
                    f"Assignment variable {var} outside 1..{num_vars}"
                )

            literal = var if value else -var

            if not self._enqueue(literal):
                self.has_empty_clause = True
                break

    def _literal_state(self, literal):
        """
        return literal state

        -1: unassigned
         0: False
         1: True
        """
        value = self.values[abs(literal)]

        if value == -1:
            return -1

        is_true = (
            value == 1
            if literal > 0
            else value == 0
        )

        return 1 if is_true else 0

    def _enqueue(self, literal):
        """
        Assign the literal to True.

        If it is already assigned, check for consistency.
        """
        var = abs(literal)
        wanted = 1 if literal > 0 else 0

        current = self.values[var]

        if current != -1:
            return current == wanted

        self.values[var] = wanted
        self.trail.append(literal)

        return True

    def _propagate(self):
        """
        Only check clauses that watch the negation of the newly assigned True literal.
        """
        while self.qhead < len(self.trail):

            true_literal = self.trail[self.qhead]
            self.qhead += 1

            # true_literal is true, then the opposite will be false
            false_literal = -true_literal

            watching = self.watch_lists[false_literal]
            i = 0

            while i < len(watching):

                ci = watching[i]
                clause = self.clauses[ci]
                positions = self.watched_positions[ci]

                # unit clause processed in initialization step
                if len(positions) < 2:
                    i += 1
                    continue

                # Find the position of the falsified literal in the watch list.
                if clause[positions[0]] == false_literal:
                    false_watch_slot = 0
                    other_watch_slot = 1

                elif clause[positions[1]] == false_literal:
                    false_watch_slot = 1
                    other_watch_slot = 0

                else:
                    # Remove old items if they exist.
                    watching[i] = watching[-1]
                    watching.pop()
                    continue

                other_literal = clause[positions[other_watch_slot]]

                # If the other watched literal is True, the clause is satisfied.
                if self._literal_state(other_literal) == 1:
                    i += 1
                    continue

                # Search for a literal to replace the falsified watched literal.
                watched_index_set = {
                    positions[0],
                    positions[1]
                }

                replacement = None

                for literal_index, literal in enumerate(clause):

                    if literal_index in watched_index_set:
                        continue

                    # If the literal is not False, it can be used as a replacement watched literal.
                    if self._literal_state(literal) != 0:
                        replacement = literal_index
                        break

                if replacement is not None:

                    # Update the watched position
                    positions[false_watch_slot] = replacement

                    # Remove from the previous watch list.
                    watching[i] = watching[-1]
                    watching.pop()

                    # Add to the new watch list.
                    new_literal = clause[replacement]
                    self.watch_lists[new_literal].append(ci)

                    continue

                # If no replacement literal is found, the other watched literal 
                # must be True, or a unit propagation/conflict occurs.
                other_state = self._literal_state(other_literal)

                # If both watched literals are False, it is a conflict.
                if other_state == 0:
                    return False

                # If the other literal is unassigned, assign it to True.
                if not self._enqueue(other_literal):
                    return False

                i += 1

        return True

    def _select_variable(self):
        """
       Iterate through the unsatisfied clauses to collect candidate variables.

       Returns:
        (variable_number, False): Variable to branch on
        (None, False): All clauses are satisfied
        (None, True): Conflict
       """
        unresolved = []
        variables = set()

        for clause in self.clauses:

            satisfied = False
            remaining = []

            for literal in clause:

                state = self._literal_state(literal)

                if state == 1:
                    satisfied = True
                    break

                if state == -1:
                    remaining.append(literal)

            if satisfied:
                continue

            # there are no unassigned literal but clause not satisfy
            if not remaining:
                return None, True

            unresolved.append(remaining)

            for literal in remaining:
                variables.add(abs(literal))

        # every clause satisfy
        if not variables:
            return None, False

        ordered_variables = sorted(variables)

        # 무작위 변수 선택
        if self.heuristic == "random":
            return random.choice(ordered_variables), False

        # 2-clause heuristic
        if self.heuristic == "2clause":

            scores = {
                var: 0
                for var in ordered_variables
            }

            for clause in unresolved:

                if len(clause) == 2:
                    for literal in clause:
                        scores[abs(literal)] += 1

            best_score = max(scores.values())

            if best_score == 0:
                return random.choice(ordered_variables), False

            candidates = [
                var for var, score in scores.items()
                if score == best_score
            ]

            return random.choice(candidates), False

        # Jeroslow-Wang heuristic
        if self.heuristic == "jw":

            scores = {
                var: 0.0
                for var in ordered_variables
            }

            for clause in unresolved:

                weight = 2.0 ** (-len(clause))

                for literal in clause:
                    scores[abs(literal)] += weight

            best_score = max(scores.values())

            candidates = [
                var for var, score in scores.items()
                if score == best_score
            ]

            return random.choice(candidates), False

        raise ValueError(
            f"Unknown heuristic: {self.heuristic}"
        )

    def _backtrack(self, trail_size):
        """
        Undo all assignments made after the specified trail position.
        The watched literal positions do not need to be rolled back.
        Watched literals can be maintained across branches.
        """
        for literal in reversed(self.trail[trail_size:]):
            self.values[abs(literal)] = -1

        del self.trail[trail_size:]

        self.qhead = min(self.qhead, trail_size)

    def _search(self):
        # unit propagate
        if not self._propagate():
            return False

        variable, conflict = self._select_variable()

        if conflict:
            return False

        # cannot make branch anymore => SAT
        if variable is None:
            return True

        self.stats["splits"] += 1

        trail_size = len(self.trail)

        if self.heuristic == "random":
            first_value = random.choice([True, False])
        else:
            first_value = True

        first_literal = (
            variable if first_value else -variable
        )

        # first branch
        if (
            self._enqueue(first_literal)
            and self._search()
        ):
            return True

        # first branch
        self._backtrack(trail_size)

        # second branch
        second_literal = -first_literal

        if (
            self._enqueue(second_literal)
            and self._search()
        ):
            return True

        # fail
        self._backtrack(trail_size)

        return False

    def solve(self):
        # empty clause = UNSAT
        if self.has_empty_clause:
            return None

        # assign early clauses
        for literal in self.initial_units:

            if not self._enqueue(literal):
                return None

        # early propagate
        if not self._propagate():
            return None

        if not self._search():
            return None

        # return only assigned var
        return {
            var: self.values[var] == 1
            for var in range(1, self.num_vars + 1)
            if self.values[var] != -1
        }


def dpll(
    clauses,
    num_var,
    assignment,
    heuristic="random",
    stats=None
):
    """
    Watched-literal DPLL SAT solver.
    """
    if heuristic not in {"random", "2clause", "jw"}:
        raise ValueError(
            f"Unknown heuristic: {heuristic}"
        )

    if stats is None:
        stats = {"splits": 0}
    else:
        stats.setdefault("splits", 0)

    solver = _WatchedDPLL(
        clauses=clauses,
        num_vars=num_var,
        heuristic=heuristic,
        stats=stats,
        initial_assignment=assignment
    )

    return solver.solve()


def verify_solution(clauses, assignment):
    if assignment is None:
        return False

    for index, clause in enumerate(clauses, start=1):

        satisfied = any(
            (
                literal > 0
                and assignment.get(abs(literal)) is True
            )
            or (
                literal < 0
                and assignment.get(abs(literal)) is False
            )
            for literal in clause
        )

        if not satisfied:
            print(
                f"Verification failed at clause {index}: {clause}"
            )
            return False

    return True


def print_solution(assignment):
    variable = 1

    houses = {
        house: {}
        for house in range(1, 6)
    }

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
            print(
                f"\nAnswer: The "
                f"{houses[house]['nationality']} owns the fish."
            )


def main():
    parser = argparse.ArgumentParser()

    parser.add_argument(
        "-f",
        "--file",
        required=True,
        help="Path to DIMACS CNF file"
    )

    parser.add_argument(
        "--heuristic",
        choices=["random", "2clause", "jw"],
        default="random",
        help="Variable selection heuristic"
    )

    parser.add_argument(
        "--puzzle",
        action="store_true",
        help="Print Einstein puzzle arrangement"
    )

    parser.add_argument(
        "--seed",
        type=int,
        default=None,
        help="Random seed for reproducibility"
    )

    args = parser.parse_args()

    if args.seed is not None:
        random.seed(args.seed)

    num_var, clauses = read_dimacs(args.file)

    stats = {"splits": 0}

    start_time = time.perf_counter()

    result = dpll(
        clauses,
        num_var,
        {},
        heuristic=args.heuristic,
        stats=stats
    )

    elapsed = time.perf_counter() - start_time

    print(f"Heuristic: {args.heuristic}")
    print(f"Runtime: {elapsed:.6f} seconds")
    print(f"Splitting calls: {stats['splits']}")

    if result is None:
        print("UNSAT")
        return

    if not verify_solution(clauses, result):
        print("ERROR: Invalid SAT assignment")
        return

    print("SAT")

    for var in range(1, num_var + 1):
        print(
            var if result.get(var, False) else -var,
            end=" "
        )

    print("0")

    if args.puzzle:

        if num_var != 125:
            print(
                "Warning: Einstein puzzle output "
                "expects 125 variables."
            )
        else:
            print_solution(result)


if __name__ == "__main__":
    main()