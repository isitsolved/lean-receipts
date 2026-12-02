import PolyStatement
import PolySeeds

namespace CubeCells

/-- OEIS A376798. If a(n) is the least possible number of cell classes for
a face-connected n-celled polycube under rotations and reflections,
a(n)−n/48 has least positive eventual period 48. -/
theorem minimum_polycube_period :
    IsTailPeriod 48 ∧ ∀ p : ℕ, 0 < p → IsTailPeriod p → 48 ≤ p :=
  ⟨period_from_seeds seeds,fun _ hp h => Nat.le_of_dvd hp (divides_period h)⟩

#print axioms minimum_spec
#print axioms minimum_polycube_period

end CubeCells
