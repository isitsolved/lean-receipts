import HohnCommon

namespace HohnGraph

/-- Labels can be permuted independently when comparing two unordered quadruples. -/
def SameVertex (a b : Radii) : Prop :=
  ∃ π : Equiv.Perm (Fin 4), ∀ i, a i = b (π i)

/-- Match three radii, counting multiplicities, leaving one slot unconstrained. -/
def SharedTriple (a b : Radii) : Prop :=
  ∃ π : Equiv.Perm (Fin 4), ∃ k : Fin 4, ∀ i, i ≠ k → a i = b (π i)

structure SharedPath (n : ℕ) where
  vertex : ℕ → Radii
  valid : ∀ j, j ≤ n → SourceValid (vertex j)
  distinct : ∀ a b, a < b → b ≤ n → ¬ SameVertex (vertex a) (vertex b)
  adjacent : ∀ j, j < n → SharedTriple (vertex j) (vertex (j+1))

/-- A path with the three unchanged slots aligned at every reflection. -/
structure EncodedPath (n : ℕ) where
  vertex : ℕ → Radii
  word : ℕ → Fin 4
  valid : ∀ j, j ≤ n → SourceValid (vertex j)
  distinct : ∀ a b, a < b → b ≤ n → vertex a ≠ vertex b
  eval : ∀ j, j ≤ n → ∀ i, dotQ (frame word j i) (curvature (vertex 0)) = curvature (vertex j) i

end HohnGraph
