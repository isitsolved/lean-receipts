"""Check the constructive collar and the four forced winding patterns."""

from functools import lru_cache
from random import Random


def perimeter(side):
    return ([(0, j) for j in range(side)] +
            [(i, side - 1) for i in range(1, side)] +
            [(side - 1, j) for j in reversed(range(side - 1))] +
            [(i, 0) for i in reversed(range(1, side - 1))])


def local(u, v):
    return max(abs(a - b) for a, b in zip(u, v)) == 1


def complete_cycle(cycle, removed):
    if not removed:
        return list(zip(cycle[::2], cycle[1::2]))
    result = []
    taken = sorted(removed)
    for a, b in zip(taken, taken[1:] + [taken[0] + len(cycle)]):
        assert (b-a) % 2 == 1
        result.extend((cycle[i % len(cycle)], cycle[(i + 1) % len(cycle)])
                      for i in range(a+1, b, 2))
    return result


def collar(side, marks):
    inner = perimeter(side)
    outer = [(i - 1, j - 1) for i, j in perimeter(side + 2)]
    position = {u: i for i, u in enumerate(outer)}
    used = []
    result = []
    for j, u in enumerate(marks):
        i, column = inner[u]
        if i == 0:
            base = (-1, column)
        elif column == side - 1:
            base = (i, side)
        elif i == side - 1:
            base = (side, column)
        else:
            base = (i, -1)
        b = position[base]
        t = (b + (j - b) % 2) % len(outer)
        used.append(t)
        result.append((inner[u], outer[t]))
    assert len(set(used)) == len(used)
    result.extend(complete_cycle(outer, used))
    all_needed = set(outer) | {inner[i] for i in marks}
    covered = [v for edge in result for v in edge]
    assert len(covered) == len(all_needed) and set(covered) == all_needed
    assert all(local(*edge) for edge in result)


def frames(side):
    ring = perimeter(side)
    idx = {v: i for i, v in enumerate(ring)}
    origin, top_right, bottom_left, opposite = (0, 0), (0, side-1), (side-1, 0), (side-1, side-1)
    east, south = (0, 1), (1, 0)
    for expected, forced in [((0, 0), []), ((1, 0), [(origin, top_right)]),
                             ((0, 1), [(origin, bottom_left)]),
                             ((1, 1), [(origin, opposite), (east, south)])]:
        used = {idx[u] for edge in forced for u in edge}
        pairs = forced + complete_cycle(ring, used)
        covered = [v for edge in pairs for v in edge]
        assert len(covered) == len(ring) and set(covered) == set(ring)
        for (i, j), (r, c) in pairs:
            assert min(abs(r-i), side-abs(r-i)) <= 1 and min(abs(c-j), side-abs(c-j)) <= 1
        parity = tuple(sum(abs(u[d] - v[d]) == side-1 for u,v in pairs) % 2 for d in [1, 0])
        assert parity == expected


def match_counts(side, wrapped):
    vertices = [(i, j) for i in range(side) for j in range(side)]
    neighbors = [[] for _ in vertices]
    for i, u in enumerate(vertices):
        for j, v in enumerate(vertices[i+1:], start=i+1):
            dr, dc = [abs(a-b) for a,b in zip(u,v)]
            if wrapped and max(min(dr, side-dr), min(dc, side-dc)) <= 1:
                sign = int(dc == side-1) + 2 * int(dr == side-1)
            elif local(u,v):
                sign = 0
            else:
                continue
            neighbors[i].append((j, sign))

    @lru_cache(None)
    def count(unused):
        if not unused:
            return (1, 0, 0, 0)
        first = (unused & -unused).bit_length() - 1
        rest = unused ^ (1 << first)
        result = [0] * 4
        for j, sign in neighbors[first]:
            if rest >> j & 1:
                vals = count(rest ^ (1 << j))
                for i, value in enumerate(vals):
                    result[i ^ sign] += value
        return tuple(result)
    return count((1 << len(vertices)) - 1)


def main():
    rng = Random(401670)
    for side in [2, 3, 4, 5, 6, 12, 40]:
        length = len(perimeter(side))
        subsets = range(1 << length) if side <= 5 else (rng.getrandbits(length) for _ in range(1500))
        for mask in subsets:
            marks = [i for i in range(length) if mask >> i & 1]
            if len(marks) % 2 == 0:
                collar(side, marks)
    for side in range(4, 100, 2):
        frames(side)
    print('Every even boundary subset at side 2..5, reproducible larger samples, and the four frames at even sides 4..98 passed.')
    print('Free count on the 4 x 4 board:', match_counts(4, False)[0])
    print('Toroidal counts on the 4 x 4 board (00, 10, 01, 11):', match_counts(4, True))


if __name__ == '__main__':
    main()
