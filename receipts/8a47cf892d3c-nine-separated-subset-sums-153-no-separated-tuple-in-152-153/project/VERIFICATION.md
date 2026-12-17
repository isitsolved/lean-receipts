# Formal Verification Report: $f_{\mathbb{R}}(9) \ge 153$

This document records the Lean 4.19.0 + Mathlib4 v4.19.0 formal verification of the computer-assisted proof ruling out 9 positive strictly increasing real numbers whose $2^9 = 512$ subset sums are pairwise separated by at least $1$ and whose largest element lies in $[152, 153)$.

## 1. Main Theorems (`MainTheorem.lean`, namespace `SubsetSums153`)

### Theorem 1: `SubsetSums153.no_separated_tuple_in_152_153`
```lean
theorem no_separated_tuple_in_152_153
    (hBM : ∀ a : Fin 9 → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ 152) →
      ∃ S T : Finset (Fin 9), S ≠ T ∧ S.sum a = T.sum a)
    (x : Fin 9 → ℝ)
    (hpos : ∀ i, 0 < x i)
    (hinc : StrictMono x)
    (hsep : ∀ S T : Finset (Fin 9), S ≠ T → |S.sum x - T.sum x| ≥ 1)
    (hlo : 152 ≤ x 8) :
    153 ≤ x 8
```

### Theorem 2: `SubsetSums153.f_R9_ge_153`
```lean
theorem f_R9_ge_153
    (hBM : ∀ a : Fin 9 → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ 152) →
      ∃ S T : Finset (Fin 9), S ≠ T ∧ S.sum a = T.sum a)
    (hSchubr : ∀ x : Fin 9 → ℝ, (∀ i, 0 < x i) → StrictMono x →
      (∀ S T : Finset (Fin 9), S ≠ T → |S.sum x - T.sum x| ≥ 1) → 152 ≤ x 8)
    (x : Fin 9 → ℝ)
    (hpos : ∀ i, 0 < x i)
    (hinc : StrictMono x)
    (hsep : ∀ S T : Finset (Fin 9), S ≠ T → |S.sum x - T.sum x| ≥ 1) :
    153 ≤ x 8
```

### Explicit External Assumptions
Both theorems state their two external mathematical prerequisites explicitly as hypotheses (not custom axioms):
1. **`hBM`** — Borwein–Mossinghoff (2003) integer bound $f_{\mathbb{Z}}(9) > 152$: no positive integer 9-tuple with maximum $\le 152$ has all subset sums distinct.
2. **`hSchubr`** (only in `f_R9_ge_153`) — Scott Schubr (2026, DOI `10.5281/zenodo.24803361`) real lower bound $f_{\mathbb{R}}(9) \ge 152$.

Everything else—Harper's vertex isoperimetric theorem on the Boolean cube, the Extended Cutoff Lemma, the complete enumeration of all 16 critical root cuts, the pairwise compatibility graph and arc/path consistency reduction, and all 16,839 rational LP Farkas / Hall / dominance / domain-disjointness certificates—is proved from scratch inside Lean 4.

## 2. Verification & Axiom Audit Results

Verified with **Lean 4.19.0** (`leanprover/lean4:v4.19.0`) and **Mathlib4 v4.19.0** using:
```bash
python verify_parallel.py -j 12
```

### Observed Output
- **Compilation**: All **67 / 67** Lean modules compiled with exit code `0`.
- **Lexical Audit**:
  ```
  [AUDIT PASS] Lexical scan clean across all 67 Lean modules (0 sorry/admit/native_decide/axiom).
  ```
  Checked across all 67 modules (with comments stripped) for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`.
- **Axiom Audit (`AxiomAudit.lean`)**:
  ```
  'SubsetSums153.no_separated_tuple_in_152_153' depends on axioms: [propext, Classical.choice, Quot.sound]
  'SubsetSums153.f_R9_ge_153' depends on axioms: [propext, Classical.choice, Quot.sound]
  [AXIOM AUDIT PASS] Only standard Lean 4 axioms [propext, Classical.choice, Quot.sound] used.
  FULL VERIFICATION PASSED!
  ```
- **Independent Python Exact-Arithmetic Check (`checkpoint/verify_arithmetic.py`, Python 3.12.10)**:
  ```
  Verified arithmetic only: 16839 {'contradiction': 7311, 'bound': 9528}
  ```
  Exit code `0`.

## 3. Complete 67-Module Architecture & Role Mapping

Every `.lean` module in the repository is part of the verified dependency DAG of `MainTheorem.lean`:

| Layer | Module(s) | Count | Mathematical / Verification Role |
|---:|---|---:|---|
| 0 | `SubsetSumCore.lean` | 1 | Core definitions (`SepTuple`, subset-sum rank `rk`, dominance `domLE`, rational Farkas verifier `checkFarkas` & `checkFarkas_sound`, `maskDiffVec`). |
| 0 | `Harper.lean` | 1 | From-scratch proof of Harper's vertex isoperimetric theorem on $\{0,1\}^n$ via compression operators. |
| 0 | `RootEnumTables.lean`, `FastTables.lean` | 2 | Precomputed 9-bit / 512-bit tables and `BitTree`-indexed fast lookup tables (`pre9Tree`, `suc9Tree`, `harper9Tree`). |
| 1 | `CutoffLemma.lean` | 1 | From-scratch proof of the Extended Cutoff Lemma and `upper_row_of_span` for $x_8 \in [152, 153)$. |
| 1 | `HarperTables.lean` | 1 | Proves `harper8Table` and `harper9Table` equal exact closed-neighborhood cardinalities of initial segments. |
| 2 | `RootEnum.lean` | 1 | Executable root-cut enumerator for the 16 critical cuts. |
| 2 | `FastTablesProof.lean` | 1 | Proves `pre9Fast` and `suc9Fast` exact via covering-relation DP (`testBit_pre9Fast`, `testBit_suc9Fast`). |
| 2 | `Pop512SWAR.lean` | 1 | 512-bit SWAR popcount `pop512SWAR` (15 GMP ops, zero recursion) with proof `pop512SWAR_eq : pop512SWAR x = popBits 64 x`. |
| 3 | `RootEnumSound.lean` | 1 | Soundness of the root-cut enumerator: every realized cut prefix of a `SepTuple` appears in the enumerated state list. |
| 4 | `RootStates.lean` | 1 | Enumerated state tables (`rootStates`, `activeMask`, `Kcuts`) for all 16 critical cuts (819 states total). |
| 5 | `RootEnumA0.lean`, `RootEnumA1.lean` | 2 | Kernel-checked completeness of all 22 A-trees for root enumeration. |
| 5 | `RowVerifier.lean` | 1 | Witness-guided certificate verifier (`LoProof`, `HiProof`, `RowProof`, `checkCert`, `SignTree`) covering Farkas LP, Hall, dominance, and domain-disjointness rows, plus full soundness proofs. |
| 6 | `RootEnumC0.lean` .. `RootEnumC3.lean` | 4 | Kernel-checked completeness of all 16 critical cuts against `rootStates`. |
| 6 | `Compat.lean` | 1 | Bit-reversal `revBits512`, pairwise state compatibility `compatWithRefl` + `compatWithRefl_sound`, and `RankTree` + `checkRankTree_sound`. |
| 7 | `RootEnumFinal.lean` | 1 | Combines `RootEnumA0..1` and `RootEnumC0..3` into `theorem root_cut_realized`. |
| 7 | `RootGraphData.lean` | 1 | Precomputed reflected masks `rootRefl` (kernel-verified via `rootRefl_ok`), initial adjacency `initAdj`, and reduced adjacency `activeAdj`. |
| 8 | `RootGraphHelper.lean` | 1 | Fast pairwise incompatibility checker `incompatFast` using `pop512SWAR`, proved sound against `compatWithRefl`. |
| 8 | `RootGraphSymmHelper.lean` | 1 | Single-pass bit-matrix transpose `transposeBits` and soundness lemmas for `initAdj` symmetry. |
| 8 | `ProfileData.lean` | 1 | All 274 surviving 16-cut profiles (`profileList`). |
| 8 | `RootLPCerts.lean` | 1 | All 11 root LP exclusion certificates, kernel-verified via `decide +kernel`. |
| 9 | `RootGraph0.lean` .. `RootGraph11.lean` | 12 | Load-balanced kernel verification of all 120 cut pairs (309,359 state pairs) against `initAdj`. |
| 9 | `RootGraphSymm0.lean` .. `RootGraphSymm7.lean` | 8 | 8-way parallel kernel verification of `initAdj` symmetry across all 120 cut pairs. |
| 10 | `RootGraphFinal.lean` | 1 | Combines `RootGraph0..11`, `RootGraphSymm0..7`, `RootLPCerts`, 2-round arc consistency (`ac2_matches_active`), and witness-verified 2-round path consistency (`pc1Witnesses`, `pc2Witnesses`) into `theorem root_active_profile`. |
| 10 | `SignBlock0.lean` .. `SignBlock7.lean` | 8 | Kernel verification of all 274 sign-branch trees (4,559 sign certificates). |
| 10 | `RankBlock0a.lean`..`0d.lean`, `RankBlock1a.lean`..`1c.lean`, `RankBlock2.lean`..`6.lean` | 12 | Kernel verification of all 15 initial rank-193 candidate branches (12,269 rank certificates). |
| 11 | `MainTheorem.lean` | 1 | Assembles `root_cut_realized`, `root_active_profile`, `SignBlock0..7`, and `RankBlock0a..6` into `no_separated_tuple_in_152_153` and `f_R9_ge_153`. |
| — | `AxiomAudit.lean` | 1 | Standalone `#print axioms` audit script for both main theorems. |

## 4. Reproducing the Verification

1. Install Lean 4.19.0 (`elan` reads `lean-toolchain`) and fetch Mathlib4 v4.19.0 prebuilt oleans:
   ```bash
   lake exe cache get
   ```
2. Build and audit all 67 modules in parallel:
   ```bash
   python verify_parallel.py -j 12
   ```
   (Use `--clean` to force a full from-scratch recompile, or `--audit-only` to re-run the lexical and axiom audits on existing `.olean` files.)
3. Independently check the raw JSON certificates with exact Python `Fraction` arithmetic (no pickle required):
   ```bash
   cd checkpoint
   python verify_arithmetic.py
   ```
