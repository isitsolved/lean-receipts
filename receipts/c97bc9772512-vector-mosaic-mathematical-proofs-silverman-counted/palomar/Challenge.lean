module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c97bc9772512; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem PrimeTwists.Verified.silverman_counted :
    PrimeTwists.Canonical.PrimeModularity →
      PrimeTwists.Elliptic.Specialize.GrossZagier →
        ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
          ∃ e c,
            PrimeTwists.Equation.Root W e ∧
              0 < c ∧
                ∀ᶠ (n : ℕ) in Filter.atTop,
                  c * ↑n.primeCounting ≤
                      ↑{p ∈ n.primesLE | PrimeTwists.Equation.Outcome (W.quadraticTwistOf 0 (-↑↑e * ↑p)) 0}.card ∧
                    c * ↑n.primeCounting ≤
                      ↑{p ∈ n.primesLE | PrimeTwists.Equation.Outcome (W.quadraticTwistOf 0 (↑↑e * ↑p)) 1}.card := by
  sorry

theorem PrimeTwists.Verified.silverman_simultaneous :
    PrimeTwists.Canonical.PrimeModularity →
      PrimeTwists.Elliptic.Specialize.GrossZagier →
        ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
          ∃ e,
            PrimeTwists.Equation.Root W e ∧
              (PrimeTwists.ChebotarevClass fun p => PrimeTwists.Equation.Outcome (W.quadraticTwistOf 0 (-↑↑e * ↑p)) 0) ∧
                PrimeTwists.ChebotarevClass fun p => PrimeTwists.Equation.Outcome (W.quadraticTwistOf 0 (↑↑e * ↑p)) 1 := by
  sorry

theorem PrimeTwists.Verified.prescribed_equation :
    PrimeTwists.Canonical.PrimeModularity →
      PrimeTwists.Elliptic.Specialize.GrossZagier →
        ∀ (W : WeierstrassCurve ℚ) [inst : W.IsElliptic] (S : Finset ℕ),
          2 ∈ S →
            ∀ (hS : ∀ p ∈ S, Nat.Prime p),
              (PrimeTwists.Equation.level W).primeFactors ⊆ S →
                ∀ (v : PrimeTwists.Seed.PadicUnits S hS),
                  ∃ s,
                    (∀ (m : ℕ),
                        ↑m ≠ 0 →
                          Squarefree m →
                            PrimeTwists.Seed.AtUnits S hS v m → PrimeTwists.Equation.Root (W.quadraticTwistOf 0 (-↑m)) s) ∧
                      PrimeTwists.ChebotarevClass fun p =>
                        PrimeTwists.Seed.AtUnits S hS v p ∧
                          PrimeTwists.Equation.Outcome (W.quadraticTwistOf 0 (-↑p)) (PrimeTwists.minimumRank ↑s) := by
  sorry

theorem PrimeTwists.Verified.eleven_finite :
    (PrimeTwists.ChebotarevClass fun p =>
        p % 8 = 5 ∧
          legendreSym 11 ↑p = -1 ∧
            ∃ (hp : Nat.Prime p),
              (PrimeTwists.Marked11.E.primeTwist p hp).rank = 1 ∧
                Finite ↥(PrimeTwists.Marked11.E.primeTwist p hp).model.sha) ∧
      PrimeTwists.ChebotarevClass fun p =>
        p % 8 = 3 ∧
          legendreSym 11 ↑p = 1 ∧
            ∃ (hp : Nat.Prime p),
              (PrimeTwists.Marked11.E.negPrimeTwist p hp).rank = 0 ∧
                Finite ↥(PrimeTwists.Marked11.E.negPrimeTwist p hp).model.sha := by
  sorry

theorem PrimeTwists.Verified.congruent_finite :
    (PrimeTwists.ChebotarevClass fun p =>
        p % 8 = 5 ∧
          ∃ (hp : Nat.Prime p),
            (PrimeTwists.Congruent.E.primeTwist p hp).rank = 1 ∧
              (PrimeTwists.Congruent.E.negPrimeTwist p hp).rank = 1 ∧
                Finite ↥(PrimeTwists.Congruent.E.primeTwist p hp).model.sha ∧
                  Finite ↥(PrimeTwists.Congruent.E.negPrimeTwist p hp).model.sha) ∧
      PrimeTwists.ChebotarevClass fun p =>
        p % 8 = 3 ∧
          ∃ (hp : Nat.Prime p),
            (PrimeTwists.Congruent.E.primeTwist p hp).rank = 0 ∧
              (PrimeTwists.Congruent.E.negPrimeTwist p hp).rank = 0 ∧
                Finite ↥(PrimeTwists.Congruent.E.primeTwist p hp).model.sha ∧
                  Finite ↥(PrimeTwists.Congruent.E.negPrimeTwist p hp).model.sha := by
  sorry

end