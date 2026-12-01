module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2e164bd52734; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ReciprocalGrid.cofactor
--   ReciprocalGrid.modulus
--   ReciprocalGrid.fiber
--   ReciprocalGrid.harmonic

theorem ReciprocalGrid.cofactor_mul :
    ∀ {S : Finset ℕ} {p : ℕ},
      p ∈ S → ReciprocalGrid.cofactor S p * p = ReciprocalGrid.modulus S := by
  sorry

theorem ReciprocalGrid.cofactor_coprime :
    ∀ {S : Finset ℕ} {p : ℕ},
      p ∈ S → (∀ q ∈ S, Nat.Prime q) → (ReciprocalGrid.cofactor S p).Coprime p := by
  sorry

theorem ReciprocalGrid.choose_digit :
    ∀ {D p w : ℕ},
      0 < p → 4 * p ≤ D → w.Coprime p → ∀ (a : ℕ), ∃ b, D ≤ 2 * b ∧ 4 * b ≤ 3 * D ∧ w * b ≡ a [MOD p] := by
  sorry

theorem ReciprocalGrid.digit_congruence :
    ∀ {S : Finset ℕ} {a : ℕ} (b : ℕ → ℕ),
      (∀ p ∈ S, ReciprocalGrid.cofactor S p * b p ≡ a [MOD p]) →
        ∀ p ∈ S, ∑ q ∈ S, ReciprocalGrid.cofactor S q * b q ≡ a [MOD p] := by
  sorry

theorem ReciprocalGrid.residual_divides :
    ∀ {S : Finset ℕ},
      (∀ p ∈ S, Nat.Prime p) → ∀ {a v : ℕ}, v ≤ a → (∀ p ∈ S, v ≡ a [MOD p]) → ReciprocalGrid.modulus S ∣ a - v := by
  sorry

theorem ReciprocalGrid.bounded_grid_digits :
    ∀ {S : Finset ℕ} {D m a : ℕ},
      (∀ p ∈ S, Nat.Prime p) →
        (∀ p ∈ S, 4 * p ≤ D) →
          2 * m ≤ D →
            m * ReciprocalGrid.modulus S + ∑ p ∈ S, ReciprocalGrid.cofactor S p * D ≤ a →
              a ≤ D * ReciprocalGrid.modulus S →
                ∃ b₀ b,
                  m ≤ b₀ ∧
                    b₀ ≤ D ∧
                      (∀ p ∈ S, m ≤ b p ∧ b p ≤ D) ∧
                        b₀ * ReciprocalGrid.modulus S + ∑ p ∈ S, ReciprocalGrid.cofactor S p * b p = a := by
  sorry

theorem ReciprocalGrid.mem_fiber :
    ∀ {A B : Finset ℕ} {z : ℚ},
      A ∈ ReciprocalGrid.fiber B z ↔ A ⊆ B ∧ ReciprocalGrid.harmonic A = z := by
  sorry

theorem ReciprocalGrid.append_mass :
    ∀ {A F : Finset ℕ},
      Disjoint A F → ReciprocalGrid.harmonic (A ∪ F) = ReciprocalGrid.harmonic A + ReciprocalGrid.harmonic F := by
  sorry

theorem ReciprocalGrid.recover_bulk :
    ∀ {A B F : Finset ℕ}, A ⊆ B → Disjoint B F → (A ∪ F) ∩ B = A := by
  sorry

theorem ReciprocalGrid.append_fiber_card :
    ∀ {B F : Finset ℕ} {z : ℚ},
      Disjoint B F → (ReciprocalGrid.fiber B z).card ≤ (ReciprocalGrid.fiber (B ∪ F) (z + ReciprocalGrid.harmonic F)).card := by
  sorry

theorem ReciprocalGrid.scale_harmonic :
    ∀ (p : ℕ),
      0 < p → ∀ (A : Finset ℕ), ReciprocalGrid.harmonic (Finset.image (fun x => p * x) A) = ReciprocalGrid.harmonic A / ↑p := by
  sorry

theorem ReciprocalGrid.disjoint_prime_copy :
    ∀ {D p : ℕ},
      ¬p ∣ D → ∀ {U V : Finset ℕ}, (∀ n ∈ U, n ∣ D) → Disjoint U (Finset.image (fun x => p * x) V) := by
  sorry

theorem ReciprocalGrid.disjoint_prime_copies :
    ∀ {D p q : ℕ},
      Nat.Prime p →
        Nat.Prime q →
          p ≠ q →
            ¬p ∣ D →
              ∀ {U V : Finset ℕ},
                (∀ n ∈ V, n ∣ D) → Disjoint (Finset.image (fun x => p * x) U) (Finset.image (fun x => q * x) V) := by
  sorry

theorem ReciprocalGrid.glue_harmonic :
    ∀ {D : ℕ} (S A₀ : Finset ℕ) (A : ℕ → Finset ℕ),
      (∀ p ∈ S, Nat.Prime p) →
        (∀ p ∈ S, ¬p ∣ D) →
          (∀ n ∈ A₀, n ∣ D) →
            (∀ p ∈ S, ∀ n ∈ A p, n ∣ D) →
              ReciprocalGrid.harmonic (A₀ ∪ S.biUnion fun p => Finset.image (fun x => p * x) (A p)) =
                ReciprocalGrid.harmonic A₀ + ∑ p ∈ S, ReciprocalGrid.harmonic (A p) / ↑p := by
  sorry

theorem ReciprocalGrid.grid_value :
    ∀ {D a b₀ : ℕ} (S : Finset ℕ) (b : ℕ → ℕ),
      0 < D →
        (∀ p ∈ S, Nat.Prime p) →
          b₀ * ReciprocalGrid.modulus S + ∑ p ∈ S, ReciprocalGrid.cofactor S p * b p = a →
            ↑b₀ / ↑D + ∑ p ∈ S, ↑(b p) / ↑D / ↑p = ↑a / (↑D * ↑(ReciprocalGrid.modulus S)) := by
  sorry

theorem ReciprocalGrid.lift_representation :
    ∀ {D m a : ℕ} {S U : Finset ℕ},
      0 < D →
        (∀ n ∈ U, n ∣ D) →
          (∀ p ∈ S, Nat.Prime p) →
            (∀ p ∈ S, ¬p ∣ D) →
              (∀ p ∈ S, 4 * p ≤ D) →
                2 * m ≤ D →
                  (∀ (n : ℕ), m ≤ n → n ≤ D → ∃ A ⊆ U, ReciprocalGrid.harmonic A = ↑n / ↑D) →
                    m * ReciprocalGrid.modulus S + ∑ p ∈ S, ReciprocalGrid.cofactor S p * D ≤ a →
                      a ≤ D * ReciprocalGrid.modulus S →
                        ∃ V ⊆ U ∪ S.biUnion fun p => Finset.image (fun x => p * x) U,
                          ReciprocalGrid.harmonic V = ↑a / (↑D * ↑(ReciprocalGrid.modulus S)) := by
  sorry

end