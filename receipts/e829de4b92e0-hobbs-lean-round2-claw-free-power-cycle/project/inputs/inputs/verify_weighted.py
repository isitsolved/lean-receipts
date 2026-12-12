"""Integer check of the bridge inequalities for subcubic graphs with edge weights 1 and 2.

Run with Python 3.10+ and no third-party modules. The compressed data only
gives case splits and positive integer multipliers for linear inequalities.
The list of words and the inequalities are reconstructed here.
"""
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import gzip
import json


TYPES = ('', '3', '4', '33')
EXCLUDED = {'44', '43', '333', 'mmm', 'rrrrrr'}
PACKAGE = Path(__file__).with_name('uniform.json.gz')


def degree(t):
    return {'r': 2, 'm': 2, '3': 3, '4': 4}[t]


def cases():
    all_types = {b + 'm'*i + 'r'*j for b in TYPES for i in range(3) for j in range(6)}
    return sorted((all_types | EXCLUDED) - {''}, key=lambda t: (len(t), t))


def normal(types, word):
    # Relabel equal types by first occurrence. Try every cyclic order and its reverse.
    labels = {t: [j for j, s in enumerate(types) if s == t] for t in set(types)}
    def first(start, step):
        available = {t: iter(g) for t, g in labels.items()}
        named = {}
        for i in range(len(word)):
            a = word[(start + step*i) % len(word)]
            if a not in named:
                named[a] = next(available[types[a]])
            yield named[a]
    return min(tuple(first(i, d)) for i in range(len(word)) for d in (1, -1))


def erase(types, word, j):
    return normal(types[:j]+types[j+1:], [a - (a > j) for a in word if a != j])


def orders(types, retained):
    # Every word arises by inserting the last symbol into an earlier word.
    # A word may be removed only if some one-symbol deletion is already impossible.
    k = len(types)-1
    p = degree(types[k])
    generated = set()
    for u in sorted(retained[types[:-1]]):
        for loc in combinations(range(p+len(u)), p):
            old = iter(u)
            new = tuple(k if i in loc else next(old) for i in range(p+len(u)))
            generated.add(normal(types, new))
    for w in sorted(generated):
        if k == 0 or all(erase(types, w, j) in retained[types[:j]+types[j+1:]] for j in range(k)):
            yield w


class Form(tuple):
    """Integer coefficients with the constant in the last coordinate."""
    def __add__(self, other):
        if type(other) is int:
            return Form((*self[:-1], self[-1]+other))
        return Form(a+b for a,b in zip(self, other, strict=True))
    __radd__ = __add__
    def __neg__(self):
        return Form(-a for a in self)
    def __sub__(self, other):
        return self + (-other)
    def __rsub__(self, other):
        return -self + other
    def __rmul__(self, k):
        return Form(k*a for a in self)


def boundary_arcs(pairs):
    # Connecting endpoints of the selected bridges with adjacent arcs
    # in either phase gives a cycle exactly when their union is connected.
    labels = {v: j for j,pair in enumerate(pairs) for v in pair}
    ends = sorted(labels)
    for start in (0,1):
        cyclic = ends[start:] + ends[:start]
        arcs = list(zip(cyclic[::2], cyclic[1::2]))
        component = {0}
        for _ in pairs:
            for a,b in arcs:
                if {labels[a], labels[b]} & component:
                    component.update((labels[a], labels[b]))
        if len(component) == len(pairs):
            yield arcs


class Constraints:
    """All rows are integer affine forms f <= 0. Splits list exhaustive alternatives."""
    def __init__(self, types, word):
        self.rows = []
        self.base = []
        self.splits = []
        def make(f):
            self.rows.append(f)
            return len(self.rows)-1
        def add(f):
            self.base.append(make(f))
        def allowed(x):
            add(P+1-x)
            add(x-c)
            self.splits.append([[make(3*x-4*P+1)], [make(2*P+1-x)]])

        n = self.n = 1 + 2*len(word) + types.count('r') + sum(comb(degree(t),2)+(degree(t)>2) for t in types)
        variables = iter(Form(int(i==j) for j in range(n+1)) for i in range(n))
        # P is a free variable. One certificate covers all multiples of four.
        P = next(variables)
        K = P+2
        add(4-P)
        gaps = [next(variables) for v in word]
        c = sum(gaps)
        add(2*P+1-c)
        add(3*c-8*P+1)
        ones = [next(variables) for v in word]
        for a,u in zip(gaps,ones):
            add(1-a)
            add(-u)
            add(u-a)
        def arc(i,j):
            return sum(gaps[i:j] if i<j else gaps[i:]+gaps[:j])
        def doubled(i,j):
            # Twice the number of edges in this arc.
            return arc(i,j)+sum(ones[i:j] if i<j else ones[i:]+ones[:j])

        # Proposed payment minus four times the edge count of the rim.
        surplus = K - 2*c - 2*sum(ones)
        ports = [[i for i,a in enumerate(word) if a==j] for j in range(len(types))]
        length = {}
        for t, group in zip(types, ports):
            for i,j in combinations(group,2):
                # For two attachments choose a path with the fewest edges.
                # For three or four take a path of minimum weight.
                # In both cases the variable records its weight.
                e = length[i,j] = length[j,i] = next(variables)
                add(1-e)
                add(e-arc(i,j))
                add(e-arc(j,i))
                x, y = e+arc(i,j), e+arc(j,i)
                if t in 'mr':
                    add(2*e-P)
                    add(P+1-x)
                    add(P+1-y)
                    if t == 'm':
                        add(3*x-4*P+1)
                        add(3*y-4*P+1)
                        surplus += K-2*e
                    else:
                        # Use the outermost R arc of a chain.
                        short = next(variables)
                        self.splits.append([[make(3*x-4*P+1), make(2*P+1-y), make(short-doubled(i,j))],
                                            [make(3*y-4*P+1), make(2*P+1-x), make(short-doubled(j,i))]])
                        surplus += short-e
                else:
                    allowed(x)
                    allowed(y)
            if len(group) >= 3:
                for i,j,h in permutations(group,3):
                    if i<j:
                        add(length[i,j]-length[i,h]-length[h,j])
                # H is twice the minimum half-perimeter. An existential
                # choice of tour and H >= its length is a relaxation.
                H = next(variables)
                cap = (len(group)-1)*K
                add(H-cap+1)
                surplus += cap-H
                alternatives = []
                for tail in permutations(group[1:]):
                    if tail[0] > tail[-1]:
                        continue
                    route = (group[0],)+tail+(group[0],)
                    perimeter = sum(length[i,j] for i,j in zip(route,route[1:]))
                    alternatives.append([make(perimeter-H)])
                self.splits.append(alternatives)
                if len(group) == 4:
                    # A spanning tree dominates the shortest distances,
                    # and each tree path is at most the corresponding arc.
                    a,b,d,f = group
                    diagonals = length[a,d]+length[b,f]
                    self.splits.append([[make(diagonals-arc(a,b)-arc(d,f))],
                                        [make(diagonals-arc(b,d)-arc(f,a))]])
        assert next(variables,None) is None

        # If two representative r arcs have unlinked ends, their two
        # shorter arcs must be disjoint. Otherwise one contains the other.
        rs = [j for j,t in enumerate(types) if t=='r']
        for j,k in permutations(rs,2):
            a,b = ports[j]
            i,h = ports[k]
            if a<i<b<h or i<a<h<b:
                continue
            if a<i<h<b:
                add(arc(b,a)-arc(a,b)+1)
            else:
                add(arc(a,b)-arc(b,a)+1)

        # Use one chosen path from each of two or three different bridges.
        for k in (2,3):
            for chosen in combinations(ports,k):
                for pairs in product(*(combinations(group,2) for group in chosen)):
                    subtotal = sum(length[pair] for pair in pairs)
                    for rim in boundary_arcs(pairs):
                        allowed(subtotal+sum(arc(a,b) for a,b in rim))
        # An integer violation is at least one.
        self.excess = make(1-surplus)


def verify_proof(system, root, with_excess):
    active = set(system.base)
    if with_excess:
        active.add(system.excess)
    def descend(node):
        assert type(node) is list and node and type(node[0]) is int
        if node[0] < 0:
            k = -node[0]-1
            assert 0 <= k < len(system.splits)
            options = system.splits[k]
            assert len(options)+1 == len(node)
            leaves = 0
            for branch, child in zip(options, node[1:]):
                assert active.isdisjoint(branch)
                active.update(branch)
                leaves += descend(child)
                active.difference_update(branch)
            return leaves

        assert len(node)%2==0 and all(type(i) is int for i in node)
        total = [0]*(system.n+1)
        for key, weight in zip(node[::2], node[1::2]):
            assert key in active and weight > 0
            row = system.rows[key]
            for j,t in enumerate(row):
                total[j] += weight*t
        assert not any(total[:-1])
        assert total[-1]>0
        return 1
    return descend(root)


def verify(path=PACKAGE):
    if not __debug__:
        raise RuntimeError('Run without -O')
    with gzip.open(path,'rt',encoding='utf8') as handle:
        proofs = json.load(handle)
    assert set(proofs)==set(cases())
    retained = {'': {()}}
    words = positive = leaves = 0
    for t in cases():
        retained[t] = set()
        data = iter(proofs[t])
        n = r = hits = 0
        for w in orders(t,retained):
            flag, proof = next(data)
            assert type(flag) is int and flag in (0,1)
            hits += verify_proof(Constraints(t,w), proof, flag)
            if flag:
                retained[t].add(w)
                r += 1
            n += 1
        assert next(data,None) is None
        if t in EXCLUDED:
            assert not retained[t]
        if n:
            print(t, n, r, hits)
        words += n
        positive += r
        leaves += hits
    print('PASS weighted certificates',words,'words,',positive,
          'retained,',leaves,'integer contradictions')
    return retained


if __name__=='__main__':
    verify()
