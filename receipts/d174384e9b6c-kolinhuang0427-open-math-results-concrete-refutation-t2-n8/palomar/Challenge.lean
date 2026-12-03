module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d174384e9b6c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ProofComplexityCplsChebPsdR1.witnessP
--   ProofComplexityCplsChebPsdR1.BlockDegLe
--   ProofComplexityCplsChebPsdR1.expectMu
--   ProofComplexityCplsChebPsdR1.piCheb
--   ProofComplexityCplsChebPsdR1.ConjectureStatement

theorem ProofComplexityCplsChebPsdR1.concrete_refutation_t2_n8 :
    ProofComplexityCplsChebPsdR1.witnessP ∈
        ProofComplexityCplsChebPsdR1.BlockDegLe 8 2 ∧
      (ProofComplexityCplsChebPsdR1.expectMu ⋯ (2 * 2) (ProofComplexityCplsChebPsdR1.piCheb 8 2) fun x =>
            ProofComplexityCplsChebPsdR1.witnessP x ^ 2) =
          -29488 / 7203 ∧
        (ProofComplexityCplsChebPsdR1.expectMu ⋯ (2 * 2) (ProofComplexityCplsChebPsdR1.piCheb 8 2) fun x =>
            ProofComplexityCplsChebPsdR1.witnessP x ^ 2) <
          0 := by
  sorry

theorem ProofComplexityCplsChebPsdR1.not_conjecture_proof_complexity_cpls_cheb_psd_r1 :
    ¬ProofComplexityCplsChebPsdR1.ConjectureStatement := by
  sorry

end