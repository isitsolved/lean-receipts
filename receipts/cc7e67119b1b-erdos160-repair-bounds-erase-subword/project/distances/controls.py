from pysat.solvers import Cadical195
from edits import aps,seed,x,clauses
def solve():
    _,rules=clauses('pair')
    with Cadical195(bootstrap_with=rules) as slv:
        return slv.solve(assumptions=[x(i,c) for i,c in enumerate(seed+[4])])
assert not solve()
offending=(2,27,52,77);aps.remove(offending)
assert solve()
print('Full-row negative control and one-omitted-row positive control passed.')
