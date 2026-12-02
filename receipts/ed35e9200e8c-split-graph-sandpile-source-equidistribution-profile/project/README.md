# Split-graph sandpiles

The constructive bijection, its local inverse and exact finite checks use Python 3.9+ and only the standard library. From the root run:

    python local_bijection.py --max-total 9
    python profile_certificate.py --max-total 9 --max-edge 16

For the independent all-size equalities in the finite configuration model, run:

    lake update
    lake exe cache get
    lake build
    lake env lean Audit.lean

The audit prints SplitSandpile.equidistribution_profile and SplitSandpile.cti_itc_equidistribution. Their mathematical statements follow the two actual toppling schedules. The claimed explicit algorithm is proved in the article and implemented and exercised in Python; these Lean theorems are the counting consequences. The paper cites the previous proof of those consequences by the open-math-results project.
