"""Independently count two-sheet projections by their individual simple cycles."""

from functools import lru_cache
from strip import powers, transfer


def king_edges(width, length):
    edges = []
    for r in range(length):
        for c in range(width):
            row = {}
            for dr in (-1, 0, 1):
                for dc in (-1, 0, 1):
                    if dr or dc:
                        rr, cc = (r + dr) % length, (c + dc) % width
                        row[rr * width + cc] = int(abs(rr - r) == length - 1)
            edges.append(row)
    return edges


def cycle_counts(edges):
    """For each vertex set, count orientations of cycles classified by seam parity."""
    count = len(edges)
    bound = 1 << count
    cycles = [(0, 0)] * bound
    for root in range(count):
        initial = 1 << root
        paths = {initial: {(root, 0): 1}}
        for mask in range(initial, bound, initial * 2):
            ends = paths.pop(mask, {})
            totals = [0, 0]
            for (last, parity), ways in ends.items():
                for vertex, crossing in edges[last].items():
                    new_parity = parity ^ crossing
                    bit = 1 << vertex
                    if vertex == root and bin(mask).count("1") > 2:
                        totals[new_parity] += ways
                    if vertex > root and not (mask & bit):
                        dest = paths.setdefault(mask | bit, {})
                        key = (vertex, new_parity)
                        dest[key] = dest.get(key, 0) + ways
            if bin(mask).count("1") == 2:
                # The two parallel lifts of one base edge are the unique doubled-edge component.
                other = (mask ^ initial).bit_length() - 1
                totals[0] = int(other in edges[root])
            cycles[mask] = tuple(totals)
    return cycles


def admissible_totals(cycles, kind):
    """The twisted cover, trivial cover, or their common admissible components."""
    weights = []
    for mask, (even, odd) in enumerate(cycles):
        is_odd = bin(mask).count("1") % 2
        if kind == "twisted":
            weights.append(odd if is_odd else even)
        elif kind == "trivial":
            weights.append(0 if is_odd else even + odd)
        elif kind == "common":
            weights.append(0 if is_odd else even)
        else:
            raise ValueError(kind)

    @lru_cache(None)
    def cover(rest):
        if rest == 0:
            return 1
        anchor = rest & -rest
        other = rest ^ anchor
        subset = other
        total = 0
        while subset:
            contribution = weights[anchor | subset]
            if contribution:
                total += contribution * cover(other ^ subset)
            subset = (subset - 1) & other
        return total

    return cover(len(cycles) - 1)


def main():
    width = length = 4
    cycles = cycle_counts(king_edges(width, length))
    common = admissible_totals(cycles, "common")
    trivial = admissible_totals(cycles, "trivial")
    twisted = admissible_totals(cycles, "twisted")
    counts = powers(transfer(width), [length, 2 * length])
    n0, n1 = counts[length]
    assert trivial == (n0 + n1)**2
    assert twisted == sum(counts[2*length])
    odd = twisted - common
    exc_even = n0**2 + n1**2 - common
    print("4x4 projections: trivial=%d, twisted=%d, common=%d" % (trivial, twisted, common))
    print("O=%d, E=%d, O-E=%d" % (odd, exc_even, odd-exc_even))
    assert twisted == n0**2 + n1**2 + odd - exc_even


if __name__ == "__main__":
    main()
