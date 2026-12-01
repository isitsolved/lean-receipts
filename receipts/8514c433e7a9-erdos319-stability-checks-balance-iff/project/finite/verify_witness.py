"""Independent exact half-subset counts for each distinct witness, with no modular pruning."""
from fractions import Fraction
from math import lcm
from pathlib import Path
import json, subprocess, sys
root = Path(__file__).resolve().parent
rows = [json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
seen = set()
for expected, row in enumerate(rows, 1):
    n, size, witness = row['n'], row['c'], tuple(row['witness'])
    values = tuple(map(abs, witness))
    assert expected == n and len(set(values)) == len(values) == size
    assert all(1 <= v <= n for v in values)
    assert sum((Fraction(1, value) for value in witness), Fraction()) == 0
    if not values or witness in seen:
        continue
    seen.add(witness)
    common = lcm(*values)
    weights = [common // v for v in values]
    assert sum(weights) < 2**63 and size < 63
    query = ' '.join(map(str, (size, *weights))) + '\n'
    count = int(subprocess.check_output([root/'verify_witness'], text=True, input=query))
    assert count == 2, (n, count)
    print(n, size, 'balanced subsets', count, flush=True)
print('PASS', len(rows), 'cutoffs and', len(seen), 'distinct nonempty witnesses', flush=True)
