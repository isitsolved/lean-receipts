import physics.NormalizedReconstruction

/-!
# Finite quantum reconstruction from normalized experiments and control assumptions

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace FiniteReconstruction

theorem finite_quantum_reconstruction : type_of% @Theory.FiniteData.Normalized.finite_quantum_reconstruction :=
  @Theory.FiniteData.Normalized.finite_quantum_reconstruction

end FiniteReconstruction

#print axioms FiniteReconstruction.finite_quantum_reconstruction
