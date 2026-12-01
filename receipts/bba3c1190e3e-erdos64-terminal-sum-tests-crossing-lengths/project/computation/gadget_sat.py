"""Independently count skeletons by SAT. Requires the z3-solver Python package."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import z3

def paths(n, a, b):
    others = [v for v in range(n) if v not in (a,b)]
    for k in range(len(others)+1):
        for middle in permutations(others,k):
            yield (a,*middle,b)

def edges(seq):
    return [tuple(sorted(e)) for e in zip(seq,seq[1:])]

def count(n, ports):
    marked = ((0,1),(2 if ports==4 else 0,ports-1))
    vertices = range(n)
    variables = {e:z3.Bool(f'e{e[0]}_{e[1]}') for e in combinations(vertices,2) if e not in marked}
    solver = z3.Solver()
    for v in vertices:
        occurrences = sum(v in p for p in marked)
        needed = max(0,3-2*occurrences)
        inc = [(ev,1) for e,ev in variables.items() if v in e]
        if len(inc)<needed:
            return Counter()
        if needed:
            solver.add(z3.PbGe(inc,needed))
    forbidden = set()
    for size in (4,8):
        for vs in combinations(vertices,size):
            for rest in permutations(vs[1:]):
                if rest[0] > rest[-1]:
                    continue
                route = (vs[0],*rest,vs[0])
                forbidden.add(frozenset(edges(route)))
    for a,b in marked:
        for route in paths(n,a,b):
            if len(route)-1 not in (3,4):
                forbidden.add(frozenset(edges(route)))
    for bad in forbidden:
        if all(e in variables for e in bad):
            solver.add(z3.Or([z3.Not(variables[e]) for e in bad]))
    options = []
    for route in paths(n,*marked[0]):
        route_edges = edges(route)
        if marked[1] in route_edges:
            others = frozenset(e for e in route_edges if e!=marked[1])
            if all(e in variables for e in others):
                options.append((len(route)-2,others))
    answer = Counter()
    while True:
        status=solver.check()
        if status==z3.unsat:
            break
        assert status==z3.sat, status
        model=solver.model()
        actual={e for e,var in variables.items() if z3.is_true(model.eval(var,model_completion=True))}
        mask=sum(1<<d for d in {d for d,req in options if req<=actual})
        answer[mask]+=1
        solver.add(z3.Or([var!=bool(e in actual) for e,var in variables.items()]))
    return answer

if __name__=='__main__':
    expected={}
    for line in Path('gadget-results-all.txt').read_text().splitlines():
        p=line.split()
        if p[2]=='mask':
            expected[int(p[0]),int(p[1]),int(p[3])]=int(p[5])
    actual={}
    for ports in range(2,5):
        for n in range(ports,9):
            counts=count(n,ports)
            print(ports,n,dict(sorted(counts.items())),flush=True)
            actual.update({(ports,n,k):v for k,v in counts.items()})
    assert actual==expected,(actual,expected)
    print('Exact agreement on every labeled count and offset set.')
