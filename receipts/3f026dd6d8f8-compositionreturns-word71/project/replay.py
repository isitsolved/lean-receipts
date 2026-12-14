"""Direct test of the involution for all palettes, including the empty one."""
from collections import defaultdict, Counter
from itertools import combinations_with_replacement, combinations
from audit import floors, upper

def reflect(y, U):
    common = U.count(0)
    z = list(y[common:])
    b = U[common:]
    delta = z.count(0) - sum(v == u for v, u in zip(z,b))
    for _ in range(max(-delta,0)):
        i = next(i for i,v in enumerate(z) if v == b[i])
        del z[i]
        z.insert(0,0)
    for _ in range(max(delta,0)):
        assert z.pop(0) == 0
        i = next(i for i,u in enumerate(b) if i == len(z) or z[i] >= u)
        z.insert(i,b[i])
    return (0,)*common + tuple(z)

def test(M=5, K=5):
    totals = Counter()
    for H in range(1,K+1):
        for m in range(0,M+1):
            words = [(1,)+w for w in combinations_with_replacement(range(1,H+1),m)]
            info = {w:floors(w) for w in words}
            for B in words:
                if B[-1] != H:
                    continue
                paths = [P for P in words if all(x<=b for x,b in zip(P,B))]
                for k in range(H+1):
                    for C in combinations(range(1,H+1),k):
                        groups = defaultdict(dict)
                        for P in paths:
                            hs,ns = info[P]
                            O = tuple(h for h in hs if h not in C)
                            s = [C.index(h) for h in hs if h in C]
                            y = tuple(r-i for i,r in enumerate(s))
                            run = next((i for i,h in enumerate(C) if h not in hs),len(C))
                            assert y not in groups[ns,O]
                            groups[ns,O][y] = P,run
                        for (ns,O),group in groups.items():
                            U = tuple(map(max,zip(*group)))
                            assert U == tuple(r-i-1 for i,r in enumerate(upper(B,ns,O,C)))
                            assert U in group
                            totals['classes'] += 1
                            for y,(P,run) in group.items():
                                z = reflect(y,U)
                                assert reflect(z,U) == y
                                Q,run2 = group[z]
                                assert run2 == sum(x==v for x,v in zip(y,U))
                                assert run == sum(x==v for x,v in zip(z,U))
                                new = sorted(O+tuple(C[i+x] for i,x in enumerate(z)))
                                assert Q == tuple(h for h,n in zip(new,ns) for _ in range(n))
                                totals['triples'] += 1
                                totals['moved'] += int(P != Q)
                                totals['empty_selected'] += int(not y)
                                totals['crossings'] += int(any(info[P][0].index(o)!=new.index(o) for o in O))
    print(dict(totals))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    test()
