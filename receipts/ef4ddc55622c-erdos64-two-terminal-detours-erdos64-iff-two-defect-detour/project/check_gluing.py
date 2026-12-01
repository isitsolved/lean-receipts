"""Independent graph and integer checks for the two-copy and ring formulas."""
from itertools import combinations


def graph(size, edges):
    out = [set() for _ in range(size)]
    for a, b in edges:
        if a != b:
            out[a].add(b)
            out[b].add(a)
    return out


def edges(g):
    return [(v, w) for v, row in enumerate(g) for w in row if v < w]


def lengths(g, s, t):
    found = set()
    def visit(v, used):
        if v == t:
            found.add(len(used)-1)
            return
        for w in g[v] - used:
            visit(w, used | {w})
    visit(s, {s})
    return found


def cycles(g):
    found = set()
    for s in range(len(g)):
        def visit(v, used):
            if len(used) >= 3 and s in g[v]:
                found.add(len(used))
            for w in g[v] - used:
                if w > s:
                    visit(w, used | {w})
        visit(s, {s})
    return found


def glue(a, b, join_at):
    # Ports are always 0,1. An interface is an edge if in join_at,
    # otherwise identify its right-hand vertex with the left-hand one.
    project = [v if v < 2 and v not in join_at else len(a)+v for v in range(len(b))]
    e = edges(a) + [(project[u], project[v]) for u,v in edges(b)] + [(v, project[v]) for v in join_at]
    # The old slots of identified right-hand vertices become isolated; exclude them.
    used = sorted(set(range(len(a))) | set(project))
    ids = {x:i for i,x in enumerate(used)}
    return graph(len(used), [(ids[u],ids[v]) for u,v in e])


def family():
    for n in range(2, 5):
        es = list(combinations(range(n), 2))
        for mask in range(1<<len(es)):
            g = graph(n, [e for i,e in enumerate(es) if mask & (1<<i)])
            yield g, lengths(g,0,1), cycles(g)


def main():
    cases = 0
    graphs = list(family())
    for a, al, ac in graphs:
        for b, bl, bc in graphs:
            for interfaces in (set(),{0},{1},{0,1}):
                d = len(interfaces)
                result = glue(a,b,interfaces)
                assert len(result)==len(a)+len(b)-(2-d)
                expected = ac | bc | {p+q+d for p in al for q in bl if p+q+d>=3}
                assert cycles(result)==expected
                cases += 1
    print(f'{cases} labelled two-graph joins checked, including both placements of a single edge.')
    count=0
    for m in range(1,501):
        for M in range(m,2*m+1):
            a,b=m+1,M+1
            p=1 << (a*b).bit_length()
            r=p//a+1
            assert 2<=r<=2*M+3 and p<r*a<=r*b<2*p
            count+=1
    print(f'{count} integer windows checked through shortest length 500.')


if __name__=='__main__':main()
