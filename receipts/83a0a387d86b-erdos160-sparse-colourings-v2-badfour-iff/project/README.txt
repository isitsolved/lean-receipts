Seven colours suffice for any 358 four-term progressions on 78 positions

Run the integer verification with Python 3 from this directory.

    python3 verify_certificate.py sparse-certificate.json
    python3 verify_exceptions.py

The first command recalculates the total integer weight and the failing weight at every one of the 975 progressions. The second checks all five exceptional progressions, all 58 point deletions, and the two sets of eight witnesses used at positions 27 and 52. The mathematical claims use ordinary positions numbered from one. The Lean representation uses zero-based starts.

The Lean 4.27.0 project pins mathlib. With Lake and that toolchain available, run the following commands in order.

    lake exe cache get
    lake build
    lake env lean audit.lean

SparseColourings imports the certified sparse-family theorem, the deletion theorems and the incidence theorem. Each RowCheck file verifies one common difference using small kernel computations. The two dependency chains limit the number of large checks that build concurrently. The code uses kernel reduction for the numerical checks.

Run python3 verify_masks.py for a separate bit-mask check of all progression loads.
