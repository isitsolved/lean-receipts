import Cert.Assemble

/-!
# The bound `W f 0 0 17 ≤ 667865`

The files in `Cert/` check each table entry with the Lean kernel. `Cert/Assemble.lean` puts the
checks together. This file gives the bound for the full problem of length 17.
-/

namespace RC

/-- **Main bound.** Each sequence of 17 different integers has a weight of at most 667865. -/
theorem W_le_17 (f : ℕ → ℤ) (hinj : InjOnN f 17) : W f 0 0 17 ≤ 667865 :=
  W_le_17_of_cert cert main_lookup f hinj

end RC
