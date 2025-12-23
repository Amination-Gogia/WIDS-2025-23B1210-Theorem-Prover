"""
First-Order Logic - Robinson's Resolution Algorithm
Implement the Robinson resolution algorithm for FOL theorem proving.
"""



from typing import List, Tuple

def is_var(s: str):
    if s[-1] != ')':
        return True
    return False

def arg_list(f_str):
    if type(f_str) != str:
        print("17")
    args = f_str[f_str.find('(') + 1: -1]
    lis = []
    arg = ""
    paren_count = 0
    for char in args:
        if paren_count == 0 and char == ',':
            lis.append(arg)
            arg = ""
            continue
        arg += char
        if char == '(':
            paren_count += 1
        elif char == ')':
            paren_count -= 1
    if arg:
        lis.append(arg)
    return lis
    
def unify_preds(t1, t2):
    ## t1, t2 are lists of terms
    t1 = t1.copy()
    t2 = t2.copy()
    unify_dict = {}
    l = len(t1)
    for i in range(l):
        res = unify(t1[i], t2[i])
        # #print("Pre Sub", t1, t2)
        if '00' in res:
            return res
        unify_dict.update(res)
        # ##print('update done')
        # #print(50, t1, t2)
        t1 = sub_one(t1, res)
        # #print(52, t1, t2)
        t2 = sub_one(t2, res)
        # #print(54, t1, t2)
        ##print("Post Sub", t1, t2)
    return unify_dict

def sub_one(c1, sub):
    res_list = []
    l1 = len(c1)
    # ##print("Sub")
    ##print(sub)
    for i in range(l1):
        args = c1[i]
        ##print(65, args)
        ans = args
        for v, t in sub.items():
            # ##print(v, t)
            if ans == v:
                ans = t
            else:
                ans = ans.replace(f"({v})", f"({t})")
                ans = ans.replace(f",{v})", f",{t})")
                ans = ans.replace(f"({v},", f"({t},")
                ans = ans.replace(f",{v},", f",{t},")
            
            
        res_list.append(ans)
    # #print("Sub 72", sub, res_list)
    return res_list

def unify(t1, t2) -> dict:
    """
    Unification algorithm - find most general unifier (MGU).
    
    Returns:
        Substitution dictionary if unifiable, None otherwise
    
    t1, t2 are strings (vars / terms)
    """
    # TODO: Implement unification algorithm
    # t1 = str(t1)
    # t2 = str(t2)
    # ##print(t1, t2)
    # ##print("T1, T2",t1, t2)
    # ##print(f"91, {t1}, {t2}")
    if is_var(t2):
        # ##print('True 87')
        temp = str(t2)
        t2 = str(t1)
        t1 = temp
    if is_var(t1):
        # ##print('True 92')
        if t1 == t2:
            # ##print(t1, t2)
            return {}
        else:
            # ##print("Else Loop")
            poss = [f"({t1},", f",{t1},", f"({t1})", f",{t1})"]
            if any(t2.find(x) != -1 for x in poss):
                # ##print('returning')
                return {'00': False}
            # ##print('returning')
            if t2 == '(':
                print(t1, t2)
            return {t1: t2}
    else:
        # ##print(f, g)
        if type(t1) != str or type(t2) != str:
            # ##print(f"112, {t1}, {t2}")
            raise Exception(f"Line 112, {t1}, {t2}")
        f = t1[:t1.find("(")]
        g = t2[:t2.find("(")]
        if f != g:
            return {'00': False}
        else:
            f_args = arg_list(t1)
            g_args = arg_list(t2)
            # ##print("F, g", f_args, g_args)
            k = 0
            unifier = dict()
            unifiable = True
            m = len(f_args)
            # ##print("Arg_lists:" , f_args, g_args)
            while k < m and unifiable:
                _ = unify(f_args[k], g_args[k])
                k += 1
                if '00' in _.keys():
                    unifiable = False
                else:
                    unifier.update(_)
            if unifiable:
                return unifier
            return {'00': False}

def perform_sub(c1, c2, i1, i2, sub):
    res_list = []
    l1 = len(c1)
    for i in range(l1):
        if i == i1:
            continue
        pred = c1[i][0]
        args = c1[i][1]
        new_args = []
        for a in args:
            ans = a
            for v, t in sub.items():
                if ans == v:
                    ans = t
                ans = ans.replace(f"({v})", f"({t})")
                ans = ans.replace(f",{v})", f",{t})")
                ans = ans.replace(f"({v},", f"({t},")
                ans = ans.replace(f",{v},", f",{t},")
                
            new_args.append(ans)
        res_list.append((pred, new_args))
    l2 = len(c2)
    for i in range(l2):
        if i == i2:
            continue
        pred = c2[i][0]
        args = c2[i][1]
        new_args = []
        for a in args:
            ans = a
            for v, t in sub.items():
                if ans == v:
                    ans = t
                ans = ans.replace(f"({v})", f"({t})")
                ans = ans.replace(f",{v})", f",{t})")
                ans = ans.replace(f"({v},", f"({t},")
                ans = ans.replace(f",{v},", f",{t},")
            new_args.append(ans)
        res_list.append((pred, new_args))
    # ##print("Sub 171", sub, res_list)
    return res_list

def to_clause(clauses_lis):
    # ##print("This failed")
    # ##print(clauses_lis, type(clauses_lis))
    # ##print(clauses_lis[0] + '(' + str.join(',', clauses_lis[1]) + ')')
    ##print(clauses_lis)
    return clauses_lis[0] + '(' + str.join(',', clauses_lis[1]) + ')'

def to_dis(clauses_lis):
    if len(clauses_lis ) == 1:
        return '(' + to_clause(clauses_lis[0]) + ')'
    ans_str = "(" + to_clause(clauses_lis[0])
    for t in clauses_lis[1:]:
        ans_str += ' V ' + to_clause(t)
    return ans_str + ')'

def create_proof_str(parent, clauses_lis_list, idx):
    # ##print(clauses_lis_list)
    # ##print(len(parent), idx, len(clauses_lis_list))
    if parent[idx] == (-1,-1):
        return f"Premise-{idx}: " + to_dis(clauses_lis_list[idx])
    st = create_proof_str(parent, clauses_lis_list, parent[idx][0]) + "\n" + create_proof_str(parent, clauses_lis_list, parent[idx][1]) + "\n"
    st += to_dis(clauses_lis_list[parent[idx][0]]) +  " & "  + to_dis(clauses_lis_list[parent[idx][1]]) + " -> "
    # ##print("No issue here")
    if idx == -1:
        return st + "⊥"
    return st + to_dis(clauses_lis_list[idx])
    
def robinson_resolution(clauses: List[List[str]], max_iterations: int = 1000) -> Tuple[str, List]:
    """
    Robinson's resolution algorithm for FOL.
    
    Args:
        clauses: List of clauses in CNF (each clause is list of literals)
        max_iterations: Maximum resolution steps before timeout
        
    Returns:
        ("UNSAT", proof) if empty clause derived (contradiction found)
        ("TIMEOUT", []) if max_iterations reached or no new clauses
    """
    # TODO: Implement Robinson's resolution algorithm
    parent = [(-1, -1)] * len(clauses) 
    proof_str = ""
    pairs_done = set()
    clause_lis_list = []
    for clause in clauses:
        if len(clause) == 0:
            return ("UNSAT", proof_str)
        _ = []
        for lit in clause:
            _.append(give_predicate_arg_dict(lit))
        clause_lis_list.append(_)
    for i1 in range(max_iterations):
        # ##print(i1)
        # for clause in clause_lis_list:
        #     if len(clause) == 0:
        #         ##print(f"Proof: {proof_str}")
        #         return ("UNSAT", proof_str)
        # ##print("Clause Lis List", clause_lis_list)
        for i in range(len(clause_lis_list)):
            for j in range(i + 1, len(clause_lis_list)):
                if((i, j) in pairs_done):
                        continue
                for k in range(len(clause_lis_list[i])):
                    to_find = clause_lis_list[i][k][0]
                    if to_find[0] == '~':
                        to_find = to_find[1:]
                    else:
                        to_find = '~' + to_find 
                    for k2 in range(len(clause_lis_list[j])):
                        if to_find == (clause_lis_list[j][k2][0]):
                            # ##print("Found")
                            sub = unify_preds(clause_lis_list[i][k][1], clause_lis_list[j][k2][1]) 
                            # ##print("Sub done")
                            # if i == 2:
                                #print(clause_lis_list[j], j)
                            if '00' not in sub:
                                #print(j)
                                new_clause = perform_sub(clause_lis_list[i], clause_lis_list[j], k, k2, sub)
                                # ##print()
                                # proof_str += (f'{clause_lis_list[i]}')
                                # clause_lis_list[i] = new_clause
                                # proof_str += f"{new_clause}"
                                # #print('New Clause',new_clause)
                                # clause_lis_list.append(new_clause)
                                # clause_lis_list[0], clause_lis_list[-1] = new_clause, clause_lis_list[0]
                                if new_clause in clause_lis_list:
                                    continue
                                if new_clause:
                                    clause_lis_list.append(new_clause)
                                    #print('New Clause',new_clause, clause_lis_list[2])
                                    parent.append((i, j))
                                    # restart = True
                                    # pairs_done.add((i, j))
                                    # pairs_done.add((i, len(clause_lis_list) - 1))
                                    # pairs_done.add((j, len(clause_lis_list) - 1))
                                    break
                                elif len(new_clause) == 0:
                                    parent.append((i, j))
                                    proof_str = create_proof_str(parent, clause_lis_list, -1)
                                    print(proof_str)
                                    with open('proofs.txt', 'a') as f:
                                        f.write(proof_str[:-1] + " Contradiction\n\n\n") 

                                    return ('UNSAT', proof_str)
                                # clause_lis_list.pop(j)
                                # clause_lis_list.
                                
                pairs_done.add((i, j))
                

    return ('TIMEOUT', [])


def give_predicate_arg_dict(t: str):
    if type(t) != str:
        print("246")
    l = len(t)
    idx = t.find('(')
    pred = t[:idx]
    args = t[idx + 1:l - 1]
    arg = ""
    paren_count = 0
    lis = []
    for char in args:
        if paren_count == 0 and char == ',':
            lis.append(arg)
            arg = ""
            continue
        arg += char
        if char == '(':
            paren_count += 1
        elif char == ')':
            paren_count -= 1
    if arg:
        lis.append(arg)
    return pred, lis
