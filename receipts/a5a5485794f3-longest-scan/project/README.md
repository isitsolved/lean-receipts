# Longest nonspanning windows in power contamination on tall strips

Reproduction bundle, 15 December 2026. Lean 4.33.1 with Std only, and Python 3.11 or later with the standard library. Run from this directory, with assertions enabled.

    lake build
    lake env leanchecker --fresh Longest
    python audit.py

The second command may take several minutes. The project lists the axioms of all 13 named declarations. See receipt-template.json for the verification targets. To submit manually, supply the uploaded archive SHA-256 as the zip field alongside the template. The formal file covers deterministic interval witnesses, block geometry, telescoping and rational probability-error propagation. The asymptotic analysis, grid representation and probabilistic independence arguments are in the article. The finite data are separate computations.

hist.csv is a count distribution for all projection candidates of length n. Seam 0 means no short step, seam s means the gap after s letters. Lk counts longest failed length k. windows.csv gives the count with L strictly less than m. All entries are integers. The sample denominator in either file is height^n for each seam choice. The ordinary and each marked geometry are different samples.

audit.py uses direct closure by bit operations and separately a stack of row intervals. At small sizes it compares all word tests including every seam, checks the scan identity and core overlap constraint and reproduces all longest-length histogram entries. A suffix transfer with at most height^(m-1) states counts longer samples. Reflection of seam position is tested separately. The optional --generate flag regenerates CSV files in place. The default checks them byte-for-byte, with LF line endings.

