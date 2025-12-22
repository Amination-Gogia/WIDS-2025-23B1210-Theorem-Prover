class Expr:
    pass


class Var(Expr):
    def __init__(self, name):
        self.name = name
    def __repr__(self):
        return self.name

class Not(Expr):
    def __init__(self, expr):
        self.expr = expr
    
    def __repr__(self):
        return '~' + self.expr.__repr__()


class And(Expr):
    def __init__(self, left, right):
        self.left = left
        self.right = right
    def __repr__(self):
        return '(' + self.left.__repr__() + ' ^ ' + self.right.__repr__() + ')'


class Or(Expr):
    def __init__(self, left, right):
        self.left = left
        self.right = right
    def __repr__(self):
        return '(' + self.left.__repr__() + ' V ' + self.right.__repr__() + ')'


class Implies(Expr):
    def __init__(self, left, right):
        self.left = left
        self.right = right
    def __repr__(self):
        return '(' + self.left.__repr__() + ' -> ' + self.right.__repr__() + ')'

def is_literal(exp: Expr):
    if isinstance(exp, Var): ## pure atom
        return True
    if isinstance(exp, Not) and isinstance(exp.expr, Var):
        return True
    return False

def impl_free(expr: Expr):
    if is_literal(expr):
        return expr
    if isinstance(expr, And):
        return And(impl_free(expr.left), impl_free(expr.right))
    if isinstance(expr, Or):
        return Or(impl_free(expr.left), impl_free(expr.right))
    if isinstance(expr, Not):
        return Not(impl_free(expr.expr))
    if isinstance(expr, Implies):
        return Or(Not(impl_free(expr.left)), impl_free(expr.right))

def to_nnf(exp: Expr):
    """Assumes that expr is implication free"""
    if is_literal(exp):
        return exp
    if isinstance(exp, And):
        return And(to_nnf(exp.left), to_nnf(exp.right))
    if isinstance(exp, Or):
        return Or(to_nnf(exp.left), to_nnf(exp.right))
    if isinstance(exp, Not):
        if(isinstance(exp.expr, Not)):
            return to_nnf(exp.expr.expr)
        if(isinstance(exp.expr, Or)):
            return And(to_nnf(Not(exp.expr.left)), to_nnf(Not(exp.expr.right)))
        if(isinstance(exp.expr, And)):
            return Or(to_nnf(Not(exp.expr.left)), to_nnf(Not(exp.expr.right)))
        
def distr(exp1: Expr, exp2: Expr):
    """Assumes that both exp1 and exp2 are in CNF"""
    if isinstance(exp1, And):
        return And(distr(exp1.left, exp2), distr(exp1.right, exp2))
    if isinstance(exp2, And):
        return And(distr(exp1, exp2.left), distr(exp1, exp2.right))
    return Or(exp1, exp2)

def to_cnf_schematic(exp: Expr):
    """
    Converts a propositional logic expression to CNF.
    Returns a compound expression which belongs to Expr
    """
    exp = impl_free(exp)
    exp = to_nnf(exp)
    if is_literal(exp):
        return exp
    if isinstance(exp, And):
        return And(to_cnf_schematic(exp.left), (to_cnf_schematic(exp.right)))
    if isinstance(exp, Or) :
        return distr(to_cnf_schematic(exp.left), to_cnf_schematic(exp.right))

def to_cnf(exp: Expr) -> list:
    """
    Converts a propositional logic expression to CNF.
    Returns a list of clauses, each clause is a set of literals.
    """
    exp = to_cnf_schematic(exp)
    if is_literal(exp):
        return [{exp.__repr__()}]
    if isinstance(exp, Or):
        _ = (to_cnf(exp.left)[0])
        __ = (to_cnf(exp.right)[0])
        # print(exp, 'This worked', type(_), type(__))
        _ = _.union(__)
        return [_]
    if isinstance(exp, And):
        return to_cnf(exp.left) + (to_cnf(exp.right))

