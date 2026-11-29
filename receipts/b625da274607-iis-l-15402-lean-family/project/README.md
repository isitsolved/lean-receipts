# Shortest equalization walks can overshoot another attainable diagonal value without bound

For infinitely many starts, every shortest equalization walk overshoots another reachable diagonal value by an arbitrarily large amount. At (18,0) the first diagonal value is 80, while 64 is reachable.

Catalogue: IIS-L-15402 (https://isitsolved.com/longlist/IIS-L-15402)

Primary source: https://oeis.org/A316232

The written argument is in notes/Equalizing.md.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `Equalizing.family`
- `Equalizing.refutes_table_conjecture`
