"""Liao's two questions. Zero-based permutation entries. None denotes a hole.
A code is (word, tuple of marks f(1),...,f(k)); infinity is None.
Only the standard library is needed. No enumeration in either bijection.
"""
from functools import lru_cache


def interchange(w, a):
    """Cyclic Bender--Knuth on adjacent symbols a,a+1."""
    n = len(w)
    frozen = set()
    for i, x in enumerate(w):
        if x == a+1 and w[(i+1) % n] == a:
            frozen.update([i, (i+1) % n])
    free = [x in (a, a+1) and i not in frozen for i, x in enumerate(w)]
    if all(free):
        return tuple(2*a+1-x for x in w)
    out = list(w)
    for i in range(n):
        if free[i] and not free[i-1]:
            j = i
            while free[j % n]:
                j += 1
            for k in range(i, j):
                out[k % n] = 2*a+1-w[(i+j-1-k) % n]
    return tuple(out)


def delete(p):
    s = [i for i, x in enumerate(p) if x != i]
    rank = {x:i for i, x in enumerate(s)}
    return s, tuple(rank[p[i]] for i in s)


def put(n, s, q):
    out = list(range(n))
    for i, x in zip(s, q):
        out[i] = s[x]
    return tuple(out)


def layer(p, low):
    s, q = delete(p)
    w, f = encode_d(q)
    v = [0 if low else len(f)+1]*len(p)
    for i, a in zip(s, w):
        v[i] = a
    v = tuple(v)
    if not low:
        for i in range(len(f)-1, -1, -1):
            v = interchange(v, i+1)
        v = tuple(a-1 for a in v)
    return v, f


def unlayer(w, f, low):
    if not low:
        for i in range(len(f)):
            w = interchange(w, i)
        w = tuple(x+1 if x < len(f) else 0 for x in w)
    s = [i for i, x in enumerate(w) if x]
    q = decode_d(tuple(x for x in w if x), f)
    return put(len(w), s, q)


@lru_cache(maxsize=16384)
def encode_d(p):
    n = len(p)
    if not n:
        return (), ()
    while True:
        q = tuple((x+1) % n for x in p)
        if any(i == x for i, x in enumerate(q)):
            w, f = layer(q, False)
            w, f = tuple(x+1 for x in w), (1,)+f
        else:
            w, f = encode_d(q)
            f = (f[0]+1,)+f[1:]
        if f[0] < w.count(1):
            return w, f
        p = unlayer(tuple(x-1 for x in w), f[1:], True)


@lru_cache(maxsize=16384)
def decode_d(w, f):
    n = len(w)
    if not n:
        return ()
    while True:
        if f[0] == 1:
            q = unlayer(tuple(x-1 for x in w), f[1:], False)
        else:
            q = decode_d(w, (f[0]-1,)+f[1:])
        p = tuple((x-1) % n for x in q)
        r = sum(i == x for i, x in enumerate(p))
        if not r:
            return p
        w, f = layer(p, True)
        w, f = tuple(x+1 for x in w), (r,)+f


def encode(p):
    return layer(p, False)


def decode(w, f):
    return unlayer(w, f, False)


def move_holes(mask, p, reverse=False):
    # Raise the separator past each unbarred letter in increasing value order.
    slots = [i for i, x in enumerate(mask) if x]
    for x, j in sorted(((x,j) for j,x in enumerate(p) if x <= j), reverse=reverse):
        start = slots[j-1]+1 if j else 0
        stop = slots[j+1] if j+1 < len(p) else len(mask)
        slots[j] = start + (slots[j]-start+(-1 if reverse else 1)) % (stop-start)
    return slots


def decorate(p):
    mask = [x is not None for x in p]
    rank = {x:i for i,x in enumerate(j for j,v in enumerate(mask) if v)}
    q = tuple(rank[x] for x in p if x is not None)
    w, f = encode(q)
    v = [None]*len(p)
    for i,x in zip(move_holes(mask,q),w):
        v[i] = x
    return tuple(v), f


def undecorate(v, f):
    q = decode(tuple(x for x in v if x is not None),f)
    s = move_holes([x is not None for x in v],q,True)
    p = [None]*len(v)
    for i,x in zip(s,q):
        p[i] = s[x]
    return tuple(p)

