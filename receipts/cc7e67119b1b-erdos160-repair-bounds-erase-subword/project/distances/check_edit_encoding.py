"""Cross-check every short binary input and target against the ordinary edit recurrence."""
from itertools import product
from pysat.solvers import Cadical195
from levenshtein import edit_graph
def distance(u,v):
    row=list(range(len(u)+1))
    for j,b in enumerate(v,1):
        fresh=[j]
        for i,a in enumerate(u,1):fresh.append(min(row[i]+1,fresh[-1]+1,row[i-1]+(a!=b)))
        row=fresh
    return row[-1]
def main():
    cases=0
    for m in range(5):
        for n in range(5):
            for source in product(range(2),repeat=m):
                for e in range(5):
                    rules=[]
                    def atom(j,c):return j+1 if c else -(j+1)
                    edit_graph(n,rules,source,n,e,atom)
                    with Cadical195(bootstrap_with=rules) as slv:
                        for target in product(range(2),repeat=n):
                            actual=slv.solve(assumptions=[atom(j,c) for j,c in enumerate(target)])
                            assert actual==(distance(source,target)<=e),(source,target,e,actual)
                            cases+=1
    print(cases,'exact binary edit-graph controls passed')
if __name__=='__main__':main()
