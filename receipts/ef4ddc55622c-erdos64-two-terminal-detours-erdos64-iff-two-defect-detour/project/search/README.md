# Finite two-terminal search

We used version 2.9.3 of McKay and Piperno's nauty. The original source archive `nauty2_9_3.tar.gz` has SHA-256 `9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b`. [Source distribution](https://pallini.di.uniroma1.it/nauty2_9_3.tar.gz)

In the extracted nauty source directory, run `./configure` and `make geng`. Copy the supplied `prune_cycles.h` into that directory. The following command builds the 32-bit-word version of geng with the pruning callback on a Unix system with a C compiler.

```sh
cc -O3 -DMAXN=WORDSIZE -DWORDSIZE=32 -DPRUNE=prune_dyadic \
  '-DPLUGIN="prune_cycles.h"' -o geng-pruned geng.c gtoolsW.o nautyW1.o \
  nautilW1.o naugraphW1.o schreierW.o naurng.o
```

Run the following from the archive's `search` directory, replacing the executable paths with the actual locations.

```sh
python3 reproduce.py /path/to/geng-pruned 4 5 6 7 8 9 10 11 12 13 14 15 16 17
python3 reproduce.py --unmodified /path/to/geng 4 5 6 7 8 9 10 11 12 13 14
```

`-c` requires a connected graph and `-f` forbids four-cycles. `-d2` requires minimum degree two. With at most two vertices of degree two, the degree sum is at least `3*n-2`, giving the edge lower bound in the script. `geng` extends each induced subgraph by adding its last labelled vertex. After a parent passes the callback, a newly formed cycle of length 8 or 16 must contain that vertex. We independently compared the entire pruned and unmodified output sets after filtering all connected four-cycle-free graphs on eight and nine vertices without the degree or density sieve. The respective sets had 175 and 642 members. The unmodified run on orders 4–14 uses a final Python test. Orders 1–3 cannot satisfy the degree conditions for two distinct degree-two vertices and every other degree at least three. `completed.json` records completed orders only. Counts are of unlabelled graphs up to isomorphism.
