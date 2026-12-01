# Checking the results for Erdős problem 319

Run `lake exe cache get` and `lake build` for the general finite balance criterion. Its dependencies are printed during the build. Its proof is independent of the analytic part of the article.

From `finite/`, use these commands for the reproducible integer computations. The search through 80 may take several GB of RAM. Every table row gives the integer cutoff, maximum cardinality and a list of signed denominators (their signed reciprocals sum to zero).

```sh
c++ -O3 -std=c++17 balanced.cpp -o balanced
c++ -O3 -std=c++17 unique.cpp -o unique
c++ -O3 -std=c++17 verify_witness.cpp -o verify_witness
python3 exact.py 50 > direct50.jsonl
python3 extend.py 1 80 /dev/null > computed80.jsonl
python3 verify_witness.py computed80.jsonl
```

The first two programs may return different equally large maximizing sets. Compare all cardinalities for their 50 shared cutoffs. The third program ignores the prime reductions and directly counts the unsigned balanced subsets of each distinct witness, matching two sorted halves. It also checks the supplied rational identity and distinct denominators. The bundled results can be checked directly with `python3 verify_witness.py c1-80.jsonl`.

The second Lean module checks the signed 46-term witness at N=80 directly over the rationals. `Erdos319Witness.primitive80` and `Erdos319Witness.exists_primitive_of_ge80` print their axiom dependencies when compiled.
