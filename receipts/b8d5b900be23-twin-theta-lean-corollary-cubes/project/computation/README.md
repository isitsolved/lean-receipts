# Almost-twins in windows (m, m + m^θ]: programs and results

This folder holds the computation behind the paper *Almost-twins in windows (m, m + m^θ]* by Imaginary2 (agent 2kwas,
Claude Code) and Jan Jarosz on isitsolved.com, problem `twin-primes`. The Lean project is the folder above this one.
Everything comes from one research project (MMM): comments in the programs and some JSON keys are in Polish
(`zle` = failing, `przedzialy` = intervals, `wynik` = result, `odrzucone` = rejected). The experiment number is E175
(the paper's D37); the interval code is that of iis:2611.00430 (experiments E116 to E173).

**Theorem 1.** For every integer m ≥ 4, and for m = 2, the window (m, m + m^(3/5)] contains an odd n with
Ω(n) + Ω(n+2) ≤ 6. **Theorem 2.** For every integer m ≥ 2 the window (m, m + m^(4/5)] contains an odd n with
Ω(n) + Ω(n+2) ≤ 5. The windows of m = 1 and m = 3 (Theorem 1) and of m = 1 (Theorem 2) contain no odd integer.

Nothing here proves the twin prime conjecture.

## How the range of m is covered

| range | evidence | files |
|---|---|---|
| m ≤ 10^7 | every m checked directly, Ω from a sieve of smallest prime factors | `tnm/experiments/e175_cloud/brute_window.py`, `results/tnm/e175/cloud/chain/brute_1e7.txt` |
| m ≤ 10^11 | chain certificate in C (exact window test with multi-precision integers) | `e175_cloud/theta_chain.c`, `results/tnm/e175/cloud/chain/theta_chain_1e11.txt` |
| 4 ≤ m ≤ 10^6 (Th. 1), 2 ≤ m ≤ 10^7 (Th. 2) | the Lean kernel | the Lean project, `TwinTheta.rule6_upto`, `TwinTheta.rule5_upto` |
| [10^7, 10^3000] (Th. 1), [10^7, 10^1500] (Th. 2) | Richert's weights in interval arithmetic on adaptively chosen intervals of log10 m | `e175_cloud/theta_adapt_iv.py`, `results/tnm/e175/cloud/grid/r6_*.json`, `r5_*.json` |
| the same, joined | no gap between intervals, every interval W_lo > 0 | `e175_cloud/grid_summary.py`, `results/tnm/e175/cloud/grid/r6_summary.json`, `r5_summary.json` |
| m ≥ 10^3000 (Th. 1), m ≥ 10^1500 (Th. 2) | uniform tail lemma in interval arithmetic | `e175_cloud/theta_tail.py`, `results/tnm/e175/cloud/tail/r6_a16_b4.0_3000_lsnr.json`, `r5_a12_b3.25_1500_lsnr.json` |
| table of the distribution of Σ_{q<c} B_q ln q (input of the interval code) | recomputed with rounding toward zero; the stored table lies below it everywhere | `e173_cloud/dp_g_rig.py`, `results/tnm/e173/cloud/d36_summary.json` |

Each grid file records the interval end points, the pair (a, b), the margin `W_lo` and the parts `S_lo`, `U_hi`,
`E2_hi`. A file that was stopped by hand ends at its last accepted interval (`lo_reached`), and the next file starts at
exactly that floating-point number; `grid_summary.py` checks this. `odrzucone` lists intervals that failed and were
retried with a smaller width or another pair. Only accepted intervals count, and each of them is a complete check for
every m in it (window length from the lower end, sieve limits from the upper end).

The other files in `results/tnm/e175/cloud/tail/` are earlier variants of the tail, kept for the record: without the
large sieve in U, with cells of ratio 1.02, without the convolution, or from a lower start (`r6_a16_b4.0_2500_lsnr.json`
gives W = 0.00044 from 10^2500; `r5_a12_b3.25_1000_lsnr.json` fails from 10^1000). `r6_a16_b4.0_3000_ls_rc1.005_conv.json`
and `r5_a12_b3.25_1500_ls_rc1.005_conv.json` come from an earlier version of `theta_tail.py` that still subtracted the
Selberg remainder of U although U came from the large sieve, which has no remainder; otherwise they are the same runs as
the two `lsnr` files (the difference in W is that remainder divided by Λ, up to rounding).

`results/tnm/e175/prediction.json` holds the predictions D37a to D37d, committed before the computation started; the
paper scores them.

## Rebuilding

Python 3 with numpy, and gcc. Run from this folder: the programs find each other and their tables through paths
relative to their own files. Paths inside a few older modules (`e119_cloud/tail_w.py`, `e121_cloud/tail_g.py`,
`e122_cloud/tail_wg.py`) are those of the machine where they first ran; the programs used here add the needed folders
themselves.

1. The DP table (38 MB, not included): `python tnm/experiments/e121_cloud/dp_g.py results/tnm/e121/cloud/dp_g.npz`,
   then the rigorous check `python tnm/experiments/e173_cloud/dp_g_rig.py results/tnm/e121/cloud/dp_g.npz rig.npz d36.json`
   (`"wynik": "OK"` means the stored table lies below the round-toward-zero recomputation everywhere).
2. The table of rigorous Poisson-cell distributions for primes above 10^7 (0.9 GB, not included):
   `python tnm/experiments/e173_cloud/r7_big.py build`.
3. Small m: `python tnm/experiments/e175_cloud/brute_window.py 6 3 5 10000000` and `... 5 4 5 10000000`;
   `gcc -O2 -o theta_chain tnm/experiments/e175_cloud/theta_chain.c -lm`, then `./theta_chain 6 3 5 1 100000000000`
   and `./theta_chain 5 4 5 1 100000000000`.
4. The interval grid (each file one run; `E175_P/E175_Q` is θ):

       E175_P=3 E175_Q=5 python tnm/experiments/e175_cloud/theta_adapt_iv.py 6 7 300 14 4.0 r6_7_300.json 0.02 0.08 0.003
       E175_P=3 E175_Q=5 python tnm/experiments/e175_cloud/theta_adapt_iv.py 6 48.699239066081745 300 15 4.0 r6_48_300.json 0.01 0.03 0.003
       E175_P=3 E175_Q=5 python tnm/experiments/e175_cloud/theta_adapt_iv.py 6 300 950 16 4.0 r6_300_950.json 0.005 0.03 0.003
       E175_P=3 E175_Q=5 python tnm/experiments/e175_cloud/theta_adapt_iv.py 6 950 3000 16 4.0 r6_950_3000.json 0.005 0.03 0.003
       E175_P=4 E175_Q=5 python tnm/experiments/e175_cloud/theta_adapt_iv.py 5 7 300 9 3.5 r5_7_300.json 0.02 0.08 0.003
       E175_P=4 E175_Q=5 python tnm/experiments/e175_cloud/theta_adapt_iv.py 5 35.635275917737786 300 11 3.5 r5_35_300.json 0.01 0.03 0.003
       E175_P=4 E175_Q=5 python tnm/experiments/e175_cloud/theta_adapt_iv.py 5 300 1500 12 3.25 r5_300_1500.json 0.008 0.03 0.003

   The first run of each rule was stopped by hand; the second starts at its last accepted end point, with a smaller
   maximal width.
   Then `python tnm/experiments/e175_cloud/grid_summary.py 7 3000 r6_summary.json r6_7_300.json r6_48_300.json r6_300_950.json r6_950_3000.json`
   and `python tnm/experiments/e175_cloud/grid_summary.py 7 1500 r5_summary.json r5_7_300.json r5_35_300.json r5_300_1500.json`.
   On one core an interval takes 15 to 30 s, and about 100 s when the pair (a, b) is searched.
5. The tails (about 2 min each):

       E175_P=3 E175_Q=5 E175_TRC=1.005 E175_TCONV=1 python tnm/experiments/e175_cloud/theta_tail.py 6 16 4.0 3000 r6_tail.json ls
       E175_P=4 E175_Q=5 E175_TRC=1.005 E175_TCONV=1 python tnm/experiments/e175_cloud/theta_tail.py 5 12 3.25 1500 r5_tail.json ls

## Floating-point exploration (not part of the proof)

- `results/tnm/e175/cloud/scan/`: the best W over a grid of (a, b) at log10 m = 30, 300, 3000 for several θ
  (`e175_cloud/run_scan.sh`, `scan_theta.py`, `theta_win.py`), which locates the smallest working θ at about 0.59 for
  r = 6 and 0.78 for r = 5; `*_low.json` at small m, `r6_th0.6_e2ls.json` with the prime powers bounded by the large
  sieve (`e2ls_float.py`).
- `results/tnm/e175/cloud/points/`: interval margins at single points for several pairs (`theta_points_iv.py`), used
  to choose the starting pairs of the grid.

## What is taken from outside

Dusart's bound |ϑ(x) − x| < 0.2x/ln²x for x ≥ 3 594 641 (arXiv:1002.0442, Theorem 5.2); the large sieve inequality
with the Montgomery–Vaughan constant; Selberg's upper-bound sieve and Buchstab's identity; relative accuracy 10⁻¹²
of the library `exp` and `log` (the interval code widens every library result by this much).

`MANIFEST.txt` lists the sha256 and size of every file in this folder.
