CATEGORIES ={
    "nationality":["Brit", "Swede", "Dane", "Norwegian", "German"],
    "color":["Red", "Green", "White", "Yellow", "Blue"],
    "beverage":[ "Tea", "Coffee", "Milk", "Beer", "Water"],
    "cigar":["PallMall", "Dunhill", "Blends", "Bluemasters", "Prince"],
    "pet":[ "Dogs", "Birds", "Cats", "Horse", "Fish"],
}

HOUSES = range(1, 6)

#numbering the variables - 5 houses - 5 each
def numbering_var():
    var = {}
    nextId = 1
    for category in CATEGORIES.values():
        for attribute in category:
            for house in HOUSES:
                var[(attribute, house)] = nextId
                nextId += 1
    return var

#uniqueness constraints
#only one variable satisfy the statement
def create_cons(variables):
    clauses = []
    clauses.append(variables)

    for i in range(len(variables)):
        for j in range(i+1, len(variables)):
            clauses.append([-variables[i], -variables[j]])
    return clauses

#apply uniqueness constraints
def add_cons(clauses, var):
    #every attr must occur in one house
    for attributes in CATEGORIES.values():
        for attribute in attributes:
            variables = [
                var[(attribute, house)]
                for house in HOUSES
            ]
            clauses.extend(create_cons(variables))
    
    #every house must contain only one value from each category
    for attributes in CATEGORIES.values():
        for house in HOUSES:
            variables = [
                var[(attribute, house)]
                for attribute in attributes
            ]
            clauses.extend(create_cons(variables))

#add implication
def add_imp(clauses, var, left, right):
    """
    left -> right
    ==
    (NOT left) OR right
    """
    for house in HOUSES:
        clauses.append([
            -var[(left, house)],
            var[(right, house)]
        ])

#add left adjacent
def add_ladj(clauses, var, left, right):
    # 1<= left <= 4, 2<=right <= 5
    # left -> right == (NOT left) OR right
    for house in range(1, 5):
        clauses.append([
            -var[(left, house)],
            var[(right, house + 1 )]
        ])

#neighbor
def add_neighbors(clauses, var, first, second):
    """
    first-> second
    1-> 2
    2-> 1, 3
    3-> 2, 4
    4-> 3, 5
    5-> 4
    """
    for house in HOUSES:
        neighbors = []
        if house > 1:
            neighbors.append(
                var[(second, house - 1)]
            )
        if house < 5:
            neighbors.append(
                var[(second, house + 1)]
            )
        clause = [
            -var[(first, house)]
        ] + neighbors

        clauses.append(clause)

#generate hints
def create_hints(clauses, var):
    # The Brit lives in the red house.
    add_imp(clauses, var, "Brit", "Red")
    # The Swede keeps dogs as pets.
    add_imp(clauses, var, "Swede", "Dogs")
    # The Dane drinks tea.
    add_imp(clauses, var, "Dane", "Tea")
    # The green house is on the left of (left adjacent to) the white house.
    add_ladj(clauses, var, "Green", "White")
    # The green house’s owner drinks coffee.
    add_imp(clauses, var, "Green", "Coffee")
    # The person who smokes Pall Mall rears birds.
    add_imp(clauses, var, "PallMall", "Birds")
    # The owner of the yellow house smokes Dunhill.
    add_imp(clauses, var, "Yellow", "Dunhill")
    # The man living in the center house drinks milk.
    clauses.append([var[("Milk", 3)]])
    # The Norwegian lives in the first house.
    clauses.append([var[("Norwegian", 1)]])
    # The man who smokes Blends lives next to the one who keeps cats.
    add_neighbors(clauses, var, "Blends", "Cats")
    # The man who keeps the horse lives next to the man who smokes Dunhill.
    add_neighbors(clauses, var, "Horse", "Dunhill")
    # The owner who smokes Bluemasters drinks beer.
    add_imp(clauses, var, "Bluemasters", "Beer")
    # The German smokes Prince.
    add_imp(clauses, var, "German", "Prince")
    # The Norwegian lives next to the blue house.
    add_neighbors(clauses, var, "Norwegian", "Blue")
    # The man who smokes Blends has a neighbor who drinks water.
    add_neighbors(clauses, var, "Blends", "Water")

#generate DIMACS
def create_dimacs(filename, clauses, var_num):
    """
    p cnf var_num clauses_num
    literal literal ... 0
    ...
    """
    with open(filename, "w") as f:
        f.write(
            f"p cnf {var_num} {len(clauses)}\n"
        )

        for clause in clauses:
            f.write(
                " ".join(map(str, clause))
                +" 0\n"
            )

def main():
    var = numbering_var()

    #CNF
    clauses = []

    add_cons(clauses, var)
    create_hints(clauses, var)

    var_num = len(var)
    assert var_num == 125

    create_dimacs("puzzle.cnf", clauses, var_num)

if __name__ == "__main__":
    main()