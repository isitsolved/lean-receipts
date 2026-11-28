module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 761b9259bf04; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem P455Undecidability.finite_semigroup_finite_basis_undecidable :
    ¬∃ p,
        Partrec p ∧
          ∀ (T : P455Table.Matrix) (valid : P455TableSemantics.SemigroupTable T),
            ∃ b ∈ p T,
              b = true ↔
                ∃ R,
                  ∀ (s t : P455BinaryTerms.Term),
                    (∀ (a : ℕ → Fin (List.length T)), P455StatementAudit.val valid a s = P455StatementAudit.val valid a t) ↔
                      P455SemanticConsequence.entails (fun u v => (u, v) ∈ R) s t := by
  sorry

end