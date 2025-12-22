def complement(literal):
    if literal[0] == '~': ## negation of an atom
        return literal[1:]
    return '~'+literal

def unit_propagate(literal, clauses):
    # print(literal, clauses)
    lit_comp = complement(literal)
    clauses_new = []
    for c in clauses:
        if literal in c:
            continue
        c_dup = set(c)
        if lit_comp in c:
            c_dup.remove(lit_comp)
        clauses_new.append(c_dup)
    return clauses_new

def give_atom_set(clauses):
    atom_set = set()
    for c in clauses:
        for lit in c:
            if lit[0] == '~':
                atom_set.add(lit[1:])
            else:
                atom_set.add(lit)
    return atom_set

def give_literal_set(clauses):
    literal_set = set()
    for c in clauses:
        for lit in c:
            literal_set.add(lit)
    return literal_set

def dpll_recurse(clauses, assignment = None):
    # print(clauses, assignment)
    if assignment is None:
        assignment = {}
    else:
        assignment = assignment.copy()
    clauses = clauses.copy()
    l = len(clauses)
    found_no_unit_clause = False
    while not found_no_unit_clause:
        found_no_unit_clause = True
        for c in clauses:
            if len(c) == 1:
                lit = ''
                for l in c:
                    lit = l
                clauses_new = unit_propagate(lit, clauses)
                if lit[0] == '~':
                    assignment[lit[1:]] = False
                else:
                    assignment[lit] = True
                clauses = clauses_new
                # print(clauses_new)
                found_no_unit_clause = False
                break
    
    found_no_pure_literal = False
    
    while not found_no_pure_literal:
        atom_set = give_atom_set(clauses)
        literal_set = give_literal_set(clauses)
        found_no_pure_literal = True
        for a in atom_set:
            not_a = '~' + a
            if a not in literal_set:
                assignment[a] = False
                clauses = unit_propagate(not_a, clauses)
                found_no_pure_literal = False
                break
            if not_a not in literal_set:
                assignment[a] = True
                clauses = unit_propagate(a, clauses)
                found_no_pure_literal = False
    
    if len(clauses) == 0:
        return (True, assignment)
    
    for c in clauses:
        if len(c) == 0:
            return (False, {})
    for a in atom_set:
        clauses_1 = unit_propagate(a, clauses)
        clauses_2 = unit_propagate('~'+a, clauses)
        ass_copy1 = assignment.copy()
        ass_copy2 = assignment.copy()
        ass_copy1[a] = True
        ass_copy2[a] = False
        r1 = dpll_recurse(clauses_1, ass_copy1)
        if r1[0]:
            return r1
        r2 = dpll_recurse(clauses_2, ass_copy2)
        if r2[0]:
            return r2
    
    return (False, {})
        

def dpll(clauses, assignment=None):
    """
    clauses: list of sets (e.g. {{'P', '~Q'}, {'Q'}})
    assignment: dict mapping variable -> bool
    Returns: (sat: bool, assignment)
    """
    # print("\n\n" + "#" * 100 + "New Part" + "#" * 100)
    return dpll_recurse(clauses, {})