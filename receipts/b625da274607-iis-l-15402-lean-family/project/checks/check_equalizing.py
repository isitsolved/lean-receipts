"""Check the first example by inverse moves, and both formulae independently."""

def reverse_distances(value, limit):
    frontier = {(value, value)}
    seen = set(frontier)
    for depth in range(limit + 1):
        if (18, 0) in frontier:
            return depth
        parents = set()
        for x, y in frontier:
            if x > 0 and y % 2 == 0:
                parents.add((x - 1, y // 2))
            if y > 0 and x % 2 == 0:
                parents.add((x // 2, y - 1))
        frontier = parents - seen
        seen.update(frontier)

# Under one forward move x+y <= 2*(old x+y)+1. At depth eight
# a diagonal therefore has value at most floor((19*2**8 - 1)/2).
hits = [(m, d) for m in range(19*2**8//2) if (d := reverse_distances(m, 8)) is not None]
assert hits == [(80, 8)], hits
assert reverse_distances(64, 18) == 18
for t in range(1, 10):
    b = 4*t
    K = 2**(b-2)
    n = 5*K-t-1
    x, y = n, 0
    for step in 'RLLR' + 'L'*b:
        x, y = (2*x, y+1) if step == 'R' else (x+1, 2*y)
    assert x == y == 20*K
    assert 2*(n+3*K-t)+b+2 == 2**(b+2) == 16*K
print("Shortest endpoint 80 at depth 8. Endpoint 64 at depth 18. Nine parameters checked.")
