module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 882c2f35dffd; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Complementary.valid
--   Complementary.types
--   Complementary.dual
--   Complementary.inversions
--   Complementary.types.flatten
--   Complementary.dual.flatten
--   Complementary.laplace
--   Complementary.orient

theorem Complementary.check_types :
    Complementary.valid Complementary.types = true ∧
      Complementary.valid Complementary.dual = true ∧
        Complementary.inversions Complementary.types.flatten = 482 ∧
          Complementary.inversions Complementary.dual.flatten = 1208 ∧
            Complementary.laplace Complementary.types = 256 ∧ Complementary.laplace Complementary.dual = 256 := by
  sorry

theorem Complementary.sign_conversion :
    ∀ {α β : Type} [inst : Fintype α] [inst_1 : DecidableEq α] (u : Finset β)
      (a b c d e f : β → Equiv.Perm α) (h : ℕ),
      (∀ i ∈ u, Complementary.orient (b i) (c i) = 1) →
        (∀ i ∈ u, Complementary.orient (d i) (e i) = 1) →
          (∀ i ∈ u, ↑(Complementary.orient (a i) (f i)) = (-1) ^ h) →
            ∑ i ∈ u, ↑(Complementary.orient (c i) (d i)) * ↑(Complementary.orient (e i) (f i)) =
              (-1) ^ h * ∑ i ∈ u, ↑(Complementary.orient (a i) (b i)) := by
  sorry

theorem Complementary.coefficient_split :
    ∀ {A B G : Type} [inst : AddCommGroup G] [inst_1 : DecidableEq G] (u : Finset A)
      (v : Finset B) (a : A → G) (b : B → G) (f : A → ℤ) (g : B → ℤ) (q : G),
      (∑ i ∈ u, ∑ j ∈ v, if a i + b j = q then f i * g j else 0) =
        ∑ t ∈ Finset.image a u, (∑ i ∈ u with a i = t, f i) * ∑ j ∈ v with b j = q - t, g j := by
  sorry

theorem Complementary.gap_identity :
    ∀ {α : Type} [inst : Fintype α] (τ : Equiv.Perm α) (P σ : α → ℤ),
      (∀ (i : α), σ i ^ 2 = 1) → 2 * (∑ i, P i ^ 2 - ∑ i, σ i * P i * P (τ i)) = ∑ i, (P i - σ i * P (τ i)) ^ 2 := by
  sorry

theorem Complementary.negative_term :
    ∀ (p q : ℤ),
      24 * p = (-1) ^ Complementary.inversions Complementary.types.flatten * -107075520 →
        24 * q = (-1) ^ Complementary.inversions Complementary.dual.flatten * 148016160 →
          (-1) ^ Complementary.laplace Complementary.types * p * q = -27515464063200 ∧
            (-1) ^ Complementary.laplace Complementary.types * p * q < 0 ∧ p ^ 2 = 19904803790400 ∧ p ^ 2 ≠ q ^ 2 := by
  sorry

end