"""Reproduce the two-terminal graph census with nauty's geng executable."""
import argparse
import json
from pathlib import Path
import subprocess


def decode(raw):
    n = raw[0] - 63
    assert 0 < n <= 31
    adj = [0] * n
    for y in range(1, n):
        for x in range(y):
            k = y * (y - 1) // 2 + x
            if (raw[1 + k // 6] - 63) >> (5 - k % 6) & 1:
                adj[x] |= 1 << y
                adj[y] |= 1 << x
    return adj


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def has_cycle(adj, length):
    def walk(start, v, used, left):
        if left == 0:
            return bool(adj[v] & (1 << start))
        return any(walk(start, w, used | (1 << w), left - 1) for w in vertices(adj[v] & ~used))
    return any(walk(v, v, 1 << v, length - 1) for v in range(len(adj)))


def census(executable, order, original):
    edges_min = (3 * order - 1) // 2
    args = [str(executable), '-qcf', '-d2', str(order), f'{edges_min}:']
    passed = 0
    witness = 0
    with subprocess.Popen(args, stdout=subprocess.PIPE) as proc:
        for row in proc.stdout:
            adj = decode(row.strip())
            if sum(v.bit_count() == 2 for v in adj) > 2:
                continue
            passed += 1
            if any(has_cycle(adj, k) for k in (8, 16) if k <= order):
                assert original, 'forbidden cycle survived the pruning callback'
                continue
            witness += 1
            print('candidate graph6', row.decode().strip(), flush=True)
        assert proc.wait() == 0
    return passed, witness


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('geng', type=Path)
    parser.add_argument('orders', type=int, nargs='+')
    parser.add_argument('--unmodified', action='store_true', help='use the standard geng and apply the cycle test in Python')
    args = parser.parse_args()
    reference = json.loads((Path(__file__).parent / 'completed.json').read_text())
    for n in args.orders:
        assert 4 <= n <= 31
        passed, found = census(args.geng.resolve(), n, args.unmodified)
        print(n, 'degree-filtered outputs', passed, 'dyadic-cycle-free', found, flush=True)
        if str(n) in reference:
            assert found == reference[str(n)]['eligible']


if __name__ == '__main__':
    main()
