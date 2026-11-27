module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 31455fc47d7b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Research.PvsNP.Tau.SLP
--   Research.PvsNP.Tau.Canonical
--   Research.PvsNP.Tau.output
--   Research.PvsNP.Tau.GateSpec
--   Research.PvsNP.Tau.UsedGates
--   Research.PvsNP.Tau.unusedWires
--   Research.PvsNP.Tau.intRootCount
--   Research.PvsNP.Tau.zMaxGe
--   Research.PvsNP.Tau.zMaxMulGe

theorem Research.PvsNP.Tau.exists_canonical :
    ∀ {t : ℕ} (P : Research.PvsNP.Tau.SLP t),
      P.evalPoly ≠ 0 →
        (P.evalPoly = 1 ∨ P.evalPoly = -1 ∨ P.evalPoly = Polynomial.X ∨ P.evalPoly = -Polynomial.X) ∨
          ∃ gs,
            Research.PvsNP.Tau.Canonical gs ∧
              1 ≤ gs.length ∧
                gs.length ≤ t ∧ (Research.PvsNP.Tau.output gs = P.evalPoly ∨ Research.PvsNP.Tau.output gs = -P.evalPoly) := by
  sorry

theorem Research.PvsNP.Tau.deadgate_count_bound :
    ∀ {gs : List Research.PvsNP.Tau.GateSpec},
      Research.PvsNP.Tau.UsedGates gs →
        ∀ {d : ℕ}, d < gs.length → (Research.PvsNP.Tau.unusedWires gs d).card ≤ gs.length - d + 1 := by
  sorry

theorem Research.PvsNP.Tau.zmax9_le_six_of_checklist :
    (∀ (gs : List Research.PvsNP.Tau.GateSpec),
        Research.PvsNP.Tau.Canonical gs →
          1 ≤ gs.length →
            gs.length ≤ 9 →
              Research.PvsNP.Tau.output gs ≠ 0 → Research.PvsNP.Tau.intRootCount (Research.PvsNP.Tau.output gs) ≤ 6) →
      ∀ t ≤ 9, ∀ (P : Research.PvsNP.Tau.SLP t), P.evalPoly ≠ 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 6 := by
  sorry

theorem Research.PvsNP.Tau.zmax10_le_seven_of_checklist :
    (∀ (gs : List Research.PvsNP.Tau.GateSpec),
        Research.PvsNP.Tau.Canonical gs →
          1 ≤ gs.length →
            gs.length ≤ 10 →
              Research.PvsNP.Tau.output gs ≠ 0 → Research.PvsNP.Tau.intRootCount (Research.PvsNP.Tau.output gs) ≤ 7) →
      ∀ t ≤ 10, ∀ (P : Research.PvsNP.Tau.SLP t), P.evalPoly ≠ 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 7 := by
  sorry

theorem Research.PvsNP.Tau.intRootCount_le_of_taylor_zmod :
    ∀ (p : ℕ) [inst : Fact (Nat.Prime p)] (f : Polynomial ℤ)
      (S : Finset ℤ),
      ∀ K < p,
        (∀ (a : ZMod p),
            (Polynomial.map (Int.castRingHom (ZMod p)) f).IsRoot a →
              (Polynomial.derivative (Polynomial.map (Int.castRingHom (ZMod p)) f)).IsRoot a → ∃ b ∈ S, ↑b = a) →
          (∀ b ∈ S,
              ∃ m,
                1 ≤ m ∧
                  (∀ j < m, (f.comp (Polynomial.X + Polynomial.C b)).coeff j = 0) ∧
                    ¬↑p ∣ (f.comp (Polynomial.X + Polynomial.C b)).coeff m) →
            {a | Polynomial.eval a (Polynomial.map (Int.castRingHom (ZMod p)) f) = 0}.card ≤ K →
              Research.PvsNP.Tau.intRootCount f ≤ K := by
  sorry

theorem Research.PvsNP.Tau.poly_eq_zero_of_crt_eval :
    ∀ (Q : Finset ℕ),
      (∀ q ∈ Q, Nat.Prime q) →
        ∀ (h : Polynomial ℤ) (D : ℕ),
          h.natDegree ≤ D →
            (∀ q ∈ Q, ∃ T, D + 1 ≤ T.card ∧ ∀ t ∈ T, Polynomial.eval t (Polynomial.map (Int.castRingHom (ZMod q)) h) = 0) →
              (∀ n ≤ D, 2 * (h.coeff n).natAbs < ∏ q ∈ Q, q) → h = 0 := by
  sorry

theorem Research.PvsNP.Tau.tau_witness_10_seven :
    Research.PvsNP.Tau.zMaxGe 10 7 := by
  sorry

theorem Research.PvsNP.Tau.tau_record_18_fourteen :
    Research.PvsNP.Tau.zMaxGe 18 14 := by
  sorry

theorem Research.PvsNP.Tau.bounded_mult_exact_sharpness_four :
    (∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
        P.mulCount ≤ 0 → P.evalPoly ≠ 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 1) ∧
      Research.PvsNP.Tau.zMaxMulGe 0 1 ∧
        (∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
            P.mulCount ≤ 1 → P.evalPoly ≠ 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 2) ∧
          Research.PvsNP.Tau.zMaxMulGe 1 2 ∧
            (∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
                P.mulCount ≤ 2 → P.evalPoly ≠ 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 4) ∧
              Research.PvsNP.Tau.zMaxMulGe 2 4 ∧
                (∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
                    P.mulCount ≤ 3 → P.evalPoly ≠ 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 8) ∧
                  Research.PvsNP.Tau.zMaxMulGe 3 8 ∧
                    (∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
                        P.mulCount ≤ 4 → P.evalPoly ≠ 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 16) ∧
                      Research.PvsNP.Tau.zMaxMulGe 4 16 := by
  sorry

end