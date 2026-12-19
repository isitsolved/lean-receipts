module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 784304bf1968; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FourierEntropy.law
--   FourierEntropy.fourier
--   FourierEntropy.entropy
--   FourierEntropy.joint
--   FourierEntropy.supp

theorem FourierEntropy.atom_bound :
    ∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : Fintype G] {f : G → ℂ},
      f ≠ 0 →
        ∀ (x : G) (χ : AddChar G ℂ),
          FourierEntropy.law f x * FourierEntropy.law (FourierEntropy.fourier f) χ ≤ 1 / ↑(Fintype.card G) := by
  sorry

theorem FourierEntropy.uncertainty :
    ∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : Fintype G] {f : G → ℂ},
      f ≠ 0 →
        Real.log ↑(Fintype.card G) ≤
          FourierEntropy.entropy (FourierEntropy.law f) +
            FourierEntropy.entropy (FourierEntropy.law (FourierEntropy.fourier f)) := by
  sorry

theorem FourierEntropy.probability_uncertainty :
    ∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : Fintype G] (μ : G → ℝ),
      (∀ (x : G), 0 ≤ μ x) →
        ∑ x, μ x = 1 →
          have q := FourierEntropy.law (FourierEntropy.fourier fun x => ↑(μ x));
          FourierEntropy.entropy μ + FourierEntropy.entropy q = FourierEntropy.entropy (FourierEntropy.joint μ q) ∧
            Real.log ↑(Fintype.card G) ≤ FourierEntropy.entropy (FourierEntropy.joint μ q) := by
  sorry

theorem FourierEntropy.support_uncertainty :
    ∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : Fintype G] {f : G → ℂ},
      f ≠ 0 → Fintype.card G ≤ (FourierEntropy.supp f).card * (FourierEntropy.supp (FourierEntropy.fourier f)).card := by
  sorry

end