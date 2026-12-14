module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 892f6aa17170; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Posed5837.passed

theorem Posed5837.irreducible_from_gcd :
    ∀ {p m k : ℕ},
      Nat.Prime p →
        p % 4 = 3 →
          0 < m →
            0 < k →
              m.gcd k = 2 ∧ 31 ≤ p ^ (k / 2) ∨ ¬p ∣ m.gcd k ∧ (2 * m.gcd k) ^ 5 ≤ p ^ (k / m.gcd k) →
                Irreducible (Polynomial.X * (Polynomial.X ^ 2 + 1) ^ m + Polynomial.C (↑p ^ k)) := by
  sorry

theorem Posed5837.trace_obstruction :
    ∀ {p b E H : ℕ},
      Nat.Prime p →
        p % 4 = 3 →
          2 ≤ b →
            ¬p ∣ b →
              1 ≤ E →
                1 ≤ H →
                  E.Coprime H →
                    ¬Irreducible (Polynomial.X * (Polynomial.X ^ 2 + 1) ^ (b * E) + Polynomial.C (↑p ^ (b * H))) →
                      ∃ r D,
                        1 ≤ r ∧
                          r < 2 * b ∧
                            (b = 2 → r = 2) ∧
                              ↑(p ^ H) ∣ ↑(2 * b) * D - ↑r ∧
                                |↑D| ≤ 3 * ↑r / 2 * (Real.log ↑(p ^ H) / Real.log 2) ∧
                                  |1 - ↑D| ≤ 3 * ↑(2 * b - r) / 2 * (Real.log ↑(p ^ H) / Real.log 2) := by
  sorry

theorem Posed5837.local_weierstrass_and_congr :
    ∀ {p L E H r : ℕ} [hp : Fact (Nat.Prime p)],
      3 ≤ p →
        2 ≤ L →
          ¬p ∣ L →
            2 ≤ E →
              1 ≤ H →
                E.Coprime H →
                  1 ≤ r →
                    r < L →
                      ∀ {A C : Polynomial ℤ},
                        A.Monic →
                          C.Monic →
                            A.natDegree = r * E →
                              (Polynomial.eval 0 A).natAbs = (p ^ H) ^ r →
                                Polynomial.map (Int.castRingHom (ZMod p)) A = Polynomial.X ^ A.natDegree →
                                  A * C =
                                      Polynomial.X ^ (L * E + 1) - Polynomial.X ^ (L * E) - Polynomial.C ((↑p ^ H) ^ L) →
                                    Polynomial.eval 0 A ∣ A.coeff 1 ∧
                                      ↑(p ^ H) ∣ ↑L * (-A.coeff (r * E - 1) + A.coeff 1 / Polynomial.eval 0 A) - ↑r ∧
                                        ∃ r_unr U Ω S,
                                          Ω.card = L ∧
                                            S ⊆ Ω ∧
                                              S.card = r ∧
                                                (∀ ζ ∈ Ω, ζ ^ L = -1) ∧
                                                  (∀ ζ₁ ∈ Ω, ∀ ζ₂ ∈ Ω, ζ₁ ≠ ζ₂ → ‖U.okVal (ζ₁ - ζ₂)‖ = 1) ∧
                                                    ∀ ζ ∈ S, ζ ^ p ∈ S := by
  sorry

theorem Posed5837.reduced_prime_power_bound :
    ∀ {p b E H : ℕ},
      Nat.Prime p →
        p % 4 = 3 →
          2 ≤ b →
            ¬p ∣ b →
              1 ≤ E →
                1 ≤ H →
                  E.Coprime H →
                    ¬Irreducible (Polynomial.X * (Polynomial.X ^ 2 + 1) ^ (b * E) + Polynomial.C (↑p ^ (b * H))) →
                      ↑p ^ H ≤ ↑b * (1 + 3 * (2 * ↑b) / 2 * (Real.log ↑(p ^ H) / Real.log 2)) := by
  sorry

theorem Posed5837.irreducible_large_reduced_power :
    ∀ {p b E H : ℕ},
      Nat.Prime p →
        p % 4 = 3 →
          2 ≤ b →
            ¬p ∣ b →
              1 ≤ E →
                1 ≤ H →
                  E.Coprime H →
                    (2 * b) ^ 5 ≤ p ^ H →
                      Irreducible (Polynomial.X * (Polynomial.X ^ 2 + 1) ^ (b * E) + Polynomial.C (↑p ^ (b * H))) := by
  sorry

theorem Posed5837.irreducible_gcd_two_large :
    ∀ {p E H : ℕ},
      Nat.Prime p →
        p % 4 = 3 →
          1 ≤ E →
            1 ≤ H →
              E.Coprime H →
                31 ≤ p ^ H → Irreducible (Polynomial.X * (Polynomial.X ^ 2 + 1) ^ (2 * E) + Polynomial.C (↑p ^ (2 * H))) := by
  sorry

theorem Posed5837.trinomial_iff :
    ∀ (m : ℕ) (a : ℚ),
      a ≠ 0 →
        (Irreducible (Polynomial.X * (Polynomial.X ^ 2 + 1) ^ m + Polynomial.C a) ↔
          Irreducible (Polynomial.X ^ (2 * m + 1) - Polynomial.X ^ (2 * m) - Polynomial.C (a ^ 2))) := by
  sorry

theorem Posed5837.smallExponent :
    ∀ (e : ℕ), 0 < e → e < 128 → e % 2 = 0 → Posed5837.passed e = true := by
  sorry

end