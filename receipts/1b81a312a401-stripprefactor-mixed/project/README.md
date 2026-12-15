# The power prefactor in the spectral gap for power contamination on tall strips

Extract to a clean directory. Use Python 3.11 or later with assertions
enabled, Lean 4.33.1 and Lake. The integer certificate and numerical
diagnostics use only the Python standard library. The symbolic transport
calculation uses SymPy 1.14.0. No Mathlib is required.

    lake build
    lake env leanchecker --fresh Boundary
    python certificate.py 200 500 501 1000
    python evaluate.py
    python -m pip install sympy==1.14.0
    python transport_check.py

If SymPy is installed into the .deps subdirectory it will also be found.
Run in a trusted, clean directory. The long step is certificate.py.
It recomputes four enclosures by integer operations and checks the four
data files. Pass individual heights to split this step. Each file has
height h, exponent P and numerators l,u giving l/2^P <= h-rho_h <= u/2^P.
All assertions are part of the certificate. Timings and printed relative
widths use floating point for display only. evaluate.py gives numerical
diagnostics and truncations of the limiting amplitude. The decimals
for the amplitude are not interval claims.

The paper gives the mixed-difference reduction, comparison estimates,
uniform asymptotic proof and rationale for the finite interval checks.
transport_check.py verifies exact rational-function identities after
the second-order expansion. It uses v as parameter and X=x^2. The labels
b1,g1,b2,g2 correspond to the primed coefficients in Section 5.
Boundary.lean includes 14 dependency queries. Some declarations use
rational variables or abstract additive maps. The final product and
matching identities are stated for characteristic-zero fields. No
asymptotic limit theorem or connection to the grid is asserted by Lean.
The response algorithm and the first two exponential constants rely on
the model described at https://isitsolved.com/journal/f02a2208ac47
and https://isitsolved.com/journal/c32d95ee7ddb .

For a standalone receipt add a zip field with the SHA-256 digest of the
unchanged archive to receipt-template.json outside the archive.

