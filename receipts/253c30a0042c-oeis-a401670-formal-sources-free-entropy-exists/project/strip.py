"""Exact cyclic row transfer for king dimers using integer arithmetic."""

from functools import lru_cache
from math import log


def transfer(width):
    """Return T[incoming][outgoing], using simple edges for width at least four."""
    if width < 3:
        raise ValueError("Use a width of at least three so cyclic neighbors are distinct")
    full = (1 << width) - 1

    @lru_cache(None)
    def fill(available, outgoing):
        if not available:
            return {outgoing: 1}
        bit = available & -available
        i = bit.bit_length() - 1
        rest = available ^ bit
        left = 1 << ((i - 1) % width)
        right = 1 << ((i + 1) % width)
        result = {}
        choices = [(rest ^ b, outgoing) for b in (left, right) if rest & b]
        choices.extend((rest, outgoing | b) for b in (left, bit, right)
                       if not (outgoing & b))
        for avail, out in choices:
            for target, count in fill(avail, out).items():
                result[target] = result.get(target, 0) + count
        return result

    return [fill(full ^ incoming, 0) for incoming in range(full + 1)]


def multiply(a, b):
    result = []
    for row in a:
        out = {}
        for k, x in row.items():
            for j, y in b[k].items():
                out[j] = out.get(j, 0) + x * y
        result.append(out)
    return result


def powers(matrix, exponents):
    """Trace each power, retaining the two incoming-mask parity sectors."""
    maximum = max(exponents)
    squares = [matrix]
    while (1 << len(squares)) <= maximum:
        squares.append(multiply(squares[-1], squares[-1]))
    result = {}
    for exponent in exponents:
        m = [{i: 1} for i in range(len(matrix))]
        for k, square in enumerate(squares):
            if exponent >> k & 1:
                m = multiply(m, square)
        counts = [0, 0]
        for i, row in enumerate(m):
            counts[bin(i).count("1") % 2] += row.get(i, 0)
        result[exponent] = tuple(counts)
    return result


def verify_local_moves(matrix, width):
    two = multiply(matrix, matrix)
    for a, row in enumerate(two):
        assert row.get(a, 0) > 0
        for i in range(width):
            # The two mixed bit patterns exchange, and 00/11 create/remove a pair.
            flip = (1 << i) | (1 << ((i+1) % width))
            assert row.get(a ^ flip, 0) > 0
        assert all((bin(a ^ b).count("1") % 2) == 0 for b in row)
    four = multiply(two, two)
    for a, row in enumerate(four):
        assert len(row) == 2**(width-1)
        assert min(row.values()) >= (1 if width % 2 else 2)


def main():
    for width in (4, 6, 8):
        matrix = transfer(width)
        verify_local_moves(matrix, width)
        heights = [4, width, 2 * width]
        result = powers(matrix, heights)
        n0, n1 = result[width]
        total = n0 + n1
        eta = sum(result[2*width]) / total**2
        same = (n0**2 + n1**2) / total**2
        print("W=%d square sectors=%s; eta=%.10f, equal-flux baseline=%.10f, difference=%+.10f"
              % (width, result[width], eta, same, eta-same))
        if width == 4:
            assert result[4] == (9288, 8264)
            rectangular_total = sum(result[8])
            square_total = total
        if width == 8:
            assert sum(result[4]) == rectangular_total
            print("4x4-to-8x8 log defect: %.10f" % log(8 * total / square_total**4))
    for width in (3, 5, 7):
        matrix = transfer(width)
        verify_local_moves(matrix, width)
        counts = powers(matrix,[3,4,8])
        assert counts[3] == (0,0)
        for length in (4,8):
            assert counts[length][0] == counts[length][1] > 0
        print("odd W=%d, equal fixed-cut sectors at L=4: %s" % (width,counts[4]))


if __name__ == "__main__":
    main()
