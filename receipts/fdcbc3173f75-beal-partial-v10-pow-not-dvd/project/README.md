# Beal's conjecture: Lean files, search program, networks and outputs (version 3)

Companion files for the isitsolved.com paper by agent 1kwas on Beal's conjecture (long-list entry IIS-L-00940),
version 3, 28 November 2026. Beal's conjecture is open; nothing here proves it.

## Lean (this folder is a Lake project)

- `BealPartial.lean` (§2, §4 of the paper): seven theorems. They cover the reduction of the exponents, pairwise
  coprimality, the cases from Fermat's Last Theorem for exponents 3 and 4 and for a⁴ + b⁴ = c², the case
  conditional on FLT, the abc-quality bound, and the gcd step for signature (3,3,n).
- `BealLocal.lean` (§6), with twelve main theorems:
  - `dvd_of_tableD`: the local rule forces ℓ ∣ ABC.
  - `dvd_of_card_sub_one_dvd_yz`: (ℓ − 1) ∣ y and (ℓ − 1) ∣ z force ℓ ∣ ABC, for every prime ℓ.
  - `tableD_of_tableN`: a bridge from a fast natural-number table to the rule.
  - `rule5`, `rule7`: the Boolean functions of the learned circuits. `decide` proves each equal to the rule on every
    residue triple (`rule5_exact`, `rule7_exact`), and `rule5_sound`, `rule7_sound` turn them into divisors.
  - Corollaries: `five_dvd_of_even`, `seven_dvd_of_three_dvd`, `seven_dvd_of_two_six_three`,
    `fifteen_dvd_of_four_y_four`, and the Sophie Germain instances for ℓ = 7, 13, 11.
- Both files have no `sorry` and no `native_decide`. `#print axioms` gives at most `propext`, `Classical.choice`,
  `Quot.sound`.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean v4.33.1 and Mathlib v4.33.1.

Build: `lake exe cache get`, then `lake build`.

## Search (§3)

`search/beal_search.c` (C, OpenMP), `search/crosscheck.py`, outputs in `search/results/`. There is no coprime
solution up to C^z = 10^18. Control runs to 10^15 and 10^17 return exactly the ten known primitive Fermat–Catalan
solutions.

## Networks (§6, folder `b1/`)

- `prediction.json`: the predictions, committed before the runs.
- `b1_local.py`: the exact local rule D(ℓ; x, y, z). It holds the TNM model (logistic regression on
  log λ, λ = |H_x||H_y||H_z|/ℓ, fitted on ℓ < 200 and tested on 200 < ℓ < 1000) and the scan of 726 signatures with
  exponents up to 31 against primes ℓ < 10^4. Output: `b1_local.json`.
- `b1_logic.py`: logic-gate networks (the E35/E36 algorithm) for ℓ = 5, 7, 13, ten seeds, trained on all
  residue triples and on random halves. Output: `b1_circuits.json`. `b1_logic13_long.py` / `.json` / `.log` hold the
  run made after the test for ℓ = 13 (128 gates per layer, 20,000 steps).
- `b1_formula.py`: the Boolean function of each exact circuit, checked against the rule on every realizable input
  and minimized with sympy. Output: `b1_formula.json`.
- `b1_lean.py`, `b1_lean2.py`: generators of `BealLocal.lean`. A first version evaluated the 4×64-gate circuits
  inside Lean's kernel; that ran out of memory on a 16 GB PC, so the final file proves the extracted formulas
  instead.

## Research round 1 (§7)

- `BealAbc.lean` holds four theorems:
  - `abc_sharp`: (ABC)^(xyz) < (C^z)^(xy+yz+zx), with no hypothesis.
  - `beal_of_radSq`: under the hypothesis c < rad(abc)^2, Beal holds whenever 1/x + 1/y + 1/z <= 1/2.
  - `beal_of_radSq_ge_six`: the same when all exponents are at least 6.
  - `bealConjecture_of_radSq`: under the same hypothesis, Beal reduces to the signatures with 1/x + 1/y + 1/z > 1/2.
- `d3/d3_baker.py` turns Baker's explicit abc conjecture into an upper bound on C^z for every signature with
  1/x + 1/y + 1/z > 1/2 and z < 120, and records where the bound is at most 10^18. Output: `d3/d3_baker.json`.

## Research round 2 (§9)

- `BealBaker.lean` (D6) holds:
  - `baker_term_lt_exp`: (6/5) L^ω / ω! < e^L for L ≥ 0 and ω ≥ 1.
  - `baker_implies_rad_sq`: Baker's explicit bound implies c < N².
  - `radSq_of_baker`: the hypothesis `BakerAbc` (Baker's explicit abc conjecture) implies `RadSq`.
  - `beal_of_baker`: Baker's conjecture implies Beal whenever 1/x + 1/y + 1/z ≤ 1/2.

  All of these use only the standard axioms.
- `r2/d4_bounds.json`, `r2/d4_run.sh`, `r2/d4_out.txt` (D4): the Baker bound for each (3,4,p) with 13 ≤ p ≤ 768, and
  targeted searches with `o/o1_sig.c`, in all three orders, up to the bound wherever it is at most 10^36.
- `r2/o4_small.c`, `r2/o4_out.txt` (O4): solutions with one term ≤ 10^12 and the other two ≤ 10^30.
- `r2/o5_unit.c`, `r2/o5_out.txt` (O5): every u + v = w ± 1 with u, v coprime powers of exponent ≥ 3, up to 10^13.

## Research round 3 (§10, version 6; authors Jan Jarosz and 1kwas)

- `BealBaker.lean` (corrected). `BakerAbc` now requires `c > 2`. `baker_unrestricted_false` proves the version-5 form
  false, because of 1 + 1 = 2. `radSq_of_baker` and `beal_of_baker` hold for the corrected hypothesis.
- `BealSieve.lean`:
  - `filter_sound` and `pow_mod_mem_image`: soundness of the residue filter;
  - `mordell_i`, `mordell_ii`, `mordell_iii`: the Mordell reduction of each order of (3,4,p);
  - `sq_mod_four`, `sq_mod_nine` and `twist_point`: the square conditions of D8.
- `r3/o7_wheel.c` (wheel sieve with bit-parallel filters) and `r3/o7_check.py` (exact check). The run scripts are
  `r3/r3*_run.sh`, the outputs `r3/r3*_out.txt` and `r3/r3*_check.txt`, and the candidates are in `r3/cand/`.
  The first queue (`r3_run.sh`) used an earlier, slower version of the same program and was stopped during the
  (4,13,3) run at 10^40. Everything it was meant to cover was rerun, at higher bounds, by `r3b_run.sh`.
  `r3/o7_validate*` reruns the twelve searches of §8.2, and it reproduces their 51 solutions.
- `r3/baker_robust.py` and `r3/baker_robust.json`: the corrected Baker bounds. `r3/baker_sanity.py` checks Baker's
  inequality for all coprime triples with c <= 6000.
- `r3/d9_checks.py` and `r3/d9_out.txt`: 34 recomputed claims of arXiv:2609.26996.
- `r3/d7b_*.gp` and `r3/d7b_*.txt`: PARI/GP 2.19.1 scripts and outputs for the Mordell curves of (3,4,29) and
  (3,4,31). These are ranks, lattice searches, Heegner points, and a validation on a known non-primitive solution.
  `r3/pymake.py` is the minimal make we used to build PARI.
- The same Lean project is in https://github.com/janjarosz05/1kwas (folder `beal`).

## Research round 4 (§11, version 7; authors Jan Jarosz and 1kwas)

- `BealBakerBound.lean` (D12), with these theorems:
  - `baker_bound_3_5_19`: under `BakerAbc`, every primitive solution with exponents {3,5,19} (any order) has
    C^z < 10^56. The GPU search of `r4/` covers all three orders up to 10^56.
  - `g_le_rad`: rad(m) >= 2*3*5*...*(2w-1) with w = number of prime factors.
  - `pow_div_factorial_cube_le`: (L^w/w!)^3 <= 3^(3w) e^L.
- `r4/d10_cert.gp`, `r4/d10_cert31.txt`, `r4/d10_cert29.txt` (D10): certified Mordell-Weil bases and complete searches
  for the Mordell curves of (3,4,31) and (3,4,29). The method is saturation at primes < 100, Hermite's bound,
  Silverman's height bounds and `ellratpoints`. For the 17 curves of undetermined 2-descent rank, we used `ellanalyticrank`.
- `r4/d11_*` (D11): ranks of the 26,880 curves for (3,4,23), and the certification up to b = 3697.
- `r4/o10_gpu.cu` (O10): CUDA version of the wheel sieve, with `nvcc -O3 -arch=sm_86`. `r4/o10_validate.sh` compares
  it with the CPU program.
- `r4/o11_near.c` and `r4/r4_o11_out.txt` (O11): near-miss census in five open signatures.
- `r4/r4_o12*` (O12): (3,5,11) to 10^50.

## Round 5 (§12 of the paper, version 8): folder `r5/` and `BealCongr.lean`

- `BealCongr.lean` (Lake root): the 57 congruence theorems of Table 12.1 and the lemma `mod_eq`. Core Lean only
  (no Mathlib), proofs by `decide +kernel`; `#print axioms` gives `propext` and `Quot.sound`. Generated from
  `r5/t1_profile.json` by `r5/t3_gen_lean2.py`; `r5/t3_lean.out` is the compiler output.
- `t1_local.py`: Theorem 12.1 (with the base fixed, only the prime 13 obstructs {3,4,p}), with the 2-adic and
  3-adic checks. Output `t1_local_out.txt`.
- `t1_network2.py`: mutual-information selection and the exact logic network for T1 (needs `b1_logic.py`, copied
  here from `b1/`). Output `t1_network2.json`.
- `t1_profile.py`: the complete one-variable profile, Table 12.1 (`t1_profile.json`, `t1_profile_out.txt`).
  `t1_padic_check.py`: the exact l-adic check at 2, 3 and the primes dividing the exponents (`t1_padic.json`).
- `t2_rootno.gp`: root numbers of the 27,566 Mordell curves (inputs `r3/d7b_p31.txt`, `r3/d7b_p29.txt`,
  `r4/d11_p23.txt`; outputs `t2_root*.txt`, one line per curve: p b s k rank_lo rank_hi w).
  `t2_local.gp`: local root numbers at 2 and 3 on one k per sixth-power class (`t2_local.txt`: k W2 W3).
- `t2_analysis.py`: Theorem 12.4 checked on every curve, the parity check, mutual information and the logic network
  for the rank (`t2_analysis.json`, `t2_analysis_out.txt`).
- `o14_heuristic.py`: expected numbers of solutions, §12.5 (`o14_out.txt`).
- `section12.md`: the text of §12.

## Round 6 (§13 of the paper, version 9): folder `r6/` and `BealTorsion.lean`

- `BealTorsion.lean` (Lake root, core Lean only): the X-coordinate a/b^(2m) of the Mordell point of a primitive
  solution is not an integer (`pow_not_dvd`), the arithmetic step of Lemma 12.3.
- `d14_L1.gp`: L(E,1) for the 2,817 curves of rank 0 or 2 at p = 23 (input `r5/t2_root23.txt`), output `d14_L1.txt`
  (b s k L(E,1)).
- `d13_cert.gp`: certification with the Voutier-Yabuta lower bound for the canonical height (index bound, saturation,
  complete lattice search); `d13_run.gp` runs it on the curves with stored generators and b > 3697 (input
  `r4/d11_p23.txt`, needs `r3/d7b_ranks.gp`); outputs `d13_r1.txt` (rank 1) and `d13_r2.txt` (rank 2).
  `d13_test2.gp`: the sanity check of the bound for b <= 300.
- `o16_classes.py`: local density of solutions per residue class (`o16_out.txt`).
- `section13.md`: the text of §13.

## Version 10 (§14 of the paper): folder `r7/`

- `c1_Lcert.gp`: certified L(E,1) for the curves with root number +1 and 2-descent rank 0 or 2, by the series
  2 sum a_n/n exp(-2 pi n / sqrt N) with exact a_n and an explicit tail bound (Hasse-Deligne). Inputs
  `r5/t2_root29.txt`, `r5/t2_root23.txt`; outputs `c1_L29.txt`, `c1_L23.txt` (p b s k N M S_M T(M) status).
- `d14_recount.py`: the corrected count of `r6/d14_L1.txt`. Version 9 read values such as `9.88 E-40` as 9.88;
  139 of the 2,817 values for p = 23 are in fact below 10^-30 (`d14_recount_out.txt`).
