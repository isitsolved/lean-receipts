# Nine Real Separated Subset Sums: $f_{\mathbb{R}}(9) \ge 153$

Formal Lean 4.19.0 verification and research checkpoint for ruling out 9 positive strictly increasing real numbers $0 < x_0 < x_1 < \dots < x_8 < 153$ whose $2^9 = 512$ subset sums are pairwise separated by at least $1$, assuming the Borwein–Mossinghoff (2003) integer bound $f_{\mathbb{Z}}(9) > 152$ and Scott Schubr's (2026) real lower bound $f_{\mathbb{R}}(9) \ge 152$.

> **Scope note**: This repository proves the interval exclusion $[152, 153)$ (`SubsetSums153.no_separated_tuple_in_152_153`) and derives $f_{\mathbb{R}}(9) \ge 153$ (`SubsetSums153.f_R9_ge_153`) conditional on the two explicitly stated hypotheses `hBM` (Borwein–Mossinghoff 2003) and `hSchubr` (Schubr 2026). It is a separate project from Erdős #963.

## Verification Status

- **Lean 4.19.0 + Mathlib4 v4.19.0**: **VERIFIED** across all 67 modules (`python verify_parallel.py -j 12`).
- **Forbidden constructs**: **0** occurrences of `sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `implemented_by`, or `@[extern]`.
- **Axiom audit (`AxiomAudit.lean`)**: Both `SubsetSums153.no_separated_tuple_in_152_153` and `SubsetSums153.f_R9_ge_153` depend **only** on the three standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
- **Python exact-arithmetic check (`checkpoint/verify_arithmetic.py`)**: `Verified arithmetic only: 16839 {'contradiction': 7311, 'bound': 9528}` (Python 3.12.10, exit code `0`, no pickle files required).

See [`VERIFICATION.md`](VERIFICATION.md) for the exact theorem statements, full 67-module role table, and step-by-step reproduction instructions.

## Repository Contents

- **`*.lean` (67 modules + `AxiomAudit.lean`)**: Complete Lean 4.19.0 formal proof, from Harper's vertex isoperimetric theorem and the Extended Cutoff Lemma through root enumeration, compatibility/AC/PC reduction, and kernel verification of all 16,839 rational certificates.
- **`lakefile.toml`, `lean-toolchain`**: Lake configuration for Lean `v4.19.0` and Mathlib4 `v4.19.0`.
- **`verify_parallel.py`**: Parallel DAG build script, lexical audit, and axiom audit runner.
- **`VERIFICATION.md`**: Formal verification summary, module-to-theorem mapping, and audit logs.
- **`checkpoint/`**: Original Python research checkpoint (`README.txt`, `PROOF_DRAFT.md`, `MATH_AUDIT.md`, `audit_logs.txt`, `progress.json`, `certificates.json`, and Python scripts). All `.pkl` files and `experimental/` probes are intentionally excluded from this public repository.

## Quick Start

### Verify the Lean 4 Proof
```bash
lake exe cache get
python verify_parallel.py -j 12
```

### Verify the JSON Certificates in Python (No Pickle)
```bash
cd checkpoint
python verify_arithmetic.py
```

## References

- P. Borwein and M. J. Mossinghoff, *Barker polynomials and flat polynomials*, 2003 (integer bound $f_{\mathbb{Z}}(9) > 152$).
- S. Schubr, *Real and integer separated subset sums at the Harper bound*, edition 2, 2026-12-03, DOI `10.5281/zenodo.24803361` (real bound $f_{\mathbb{R}}(9) \ge 152$).
