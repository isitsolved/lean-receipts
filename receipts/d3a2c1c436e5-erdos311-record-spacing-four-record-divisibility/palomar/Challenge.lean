module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d3a2c1c436e5; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ReciprocalRecords.scaledTotal
--   ReciprocalRecords.bandPower
--   ReciprocalRecords.detProduct
--   ReciprocalRecords.taggedEdges
--   ReciprocalRecords.localTotal
--   ReciprocalRecords.equalEdges
--   ReciprocalRecords.pairProduct
--   ReciprocalRecords.fourProduct
--   ReciprocalRecords.PairBound
--   ReciprocalRecords.rate
--   ReciprocalRecords.tolerance
--   ReciprocalRecords.FourBound

theorem ReciprocalRecords.four_record_divisibility :
    ∀ {L m n : ℕ} (S : Finset ℕ),
      2 * n ≤ 3 * m →
        (∀ p ∈ S, Nat.Prime p ∧ p ∣ L ∧ n < 3 * p) →
          ∀ (z : Fin 5 → ℤ) (A : Fin 5 → Finset ℕ),
            (∀ (i : Fin 5), ∀ d ∈ A i, 0 < d ∧ d ≤ n ∧ d ∣ L) →
              (∀ (i : Fin 4), ∀ d ∈ A i.castSucc, d ≤ m) →
                (∀ p ∈ S, ∀ (i : Fin 5), z i ≡ ReciprocalRecords.scaledTotal L (A i) [ZMOD ↑p]) →
                  ∏ p ∈ S, p ^ ReciprocalRecords.bandPower m n p ∣ (ReciprocalRecords.detProduct z).natAbs := by
  sorry

theorem ReciprocalRecords.five_band_count :
    ∀ {p L m n : ℕ},
      Nat.Prime p →
        p ∣ L →
          n < 3 * p →
            2 * n ≤ 3 * m →
              ∀ (z : Fin 5 → ℤ) (A : Fin 5 → Finset ℕ),
                (∀ (i : Fin 5), ∀ d ∈ A i, 0 < d ∧ d ≤ n ∧ d ∣ L) →
                  (∀ (i : Fin 4), ∀ d ∈ A i.castSucc, d ≤ m) →
                    (∀ (i : Fin 5), z i ≡ ReciprocalRecords.scaledTotal L (A i) [ZMOD ↑p]) →
                      ReciprocalRecords.bandPower m n p ≤ (ReciprocalRecords.taggedEdges p z).card := by
  sorry

theorem ReciprocalRecords.local_signature :
    ∀ {L p : ℕ},
      Nat.Prime p →
        p ∣ L →
          ∀ (A : Finset ℕ),
            (∀ d ∈ A, 0 < d ∧ d < 3 * p ∧ d ∣ L) →
              ReciprocalRecords.scaledTotal L A ≡ ReciprocalRecords.localTotal L p A [ZMOD ↑p] := by
  sorry

theorem ReciprocalRecords.combined_divisor :
    ∀ {n : ℕ} (z : Fin n → ℤ) (primes : Finset ℕ) (e : ℕ → ℕ),
      (∀ p ∈ primes, Nat.Prime p) →
        (∀ p ∈ primes, e p ≤ (ReciprocalRecords.taggedEdges p z).card) →
          ∏ p ∈ primes, p ^ e p ∣ (ReciprocalRecords.detProduct z).natAbs := by
  sorry

theorem ReciprocalRecords.five_binary :
    ∀ (a : Fin 5 → Fin 2), 4 ≤ ReciprocalRecords.equalEdges a := by
  sorry

theorem ReciprocalRecords.five_four :
    ∀ (a : Fin 5 → Fin 4), 1 ≤ ReciprocalRecords.equalEdges a := by
  sorry

theorem ReciprocalRecords.four_old_binary :
    ∀ (a : Fin 5 → Fin 4),
      (∀ (i : Fin 4), ↑(a i.castSucc) < 2) → 2 ≤ ReciprocalRecords.equalEdges a := by
  sorry

theorem ReciprocalRecords.four_old_equal :
    ∀ (a : Fin 5 → Fin 2),
      (∀ (i : Fin 4), a i.castSucc = 0) → 6 ≤ ReciprocalRecords.equalEdges a := by
  sorry

theorem ReciprocalRecords.pairProduct_le :
    ∀ {x y : ℝ}, |y| ≤ |x| → ReciprocalRecords.pairProduct x y ≤ 2 * |x| ^ 2 * |y| := by
  sorry

theorem ReciprocalRecords.fourProduct_le :
    ∀ {x y z u : ℝ},
      |y| ≤ |x| → |z| ≤ |y| → |u| ≤ |z| → ReciprocalRecords.fourProduct x y z u ≤ 64 * |x| ^ 4 * |y| ^ 3 * |z| ^ 2 * |u| := by
  sorry

theorem ReciprocalRecords.pair_ratio :
    ∀ {x y : ℝ}, 0 ≤ x → ReciprocalRecords.PairBound x y → y ≤ 106401 / 100000 * x := by
  sorry

theorem ReciprocalRecords.contract :
    ∀ {q q' h m n v : ℝ},
      0 < q →
        0 ≤ n →
          5 / 2 ≤ ReciprocalRecords.rate * (3 + 4 / q) →
            16 / 3 + ReciprocalRecords.tolerance + 5 / 2 / q ≤ ReciprocalRecords.rate * (q' + 2 + 3 / q + 4 / q ^ 2) →
              m ≤ q * h → n ≤ q * m → ReciprocalRecords.FourBound h m n v → v ≤ q' * n := by
  sorry

theorem ReciprocalRecords.ten_records :
    ∀ (a : ℕ → ℝ),
      (∀ (i : ℕ), 0 ≤ a i) →
        a 8 < a 9 →
          (∀ i < 9, ReciprocalRecords.PairBound (a i) (a (i + 1))) →
            (∀ i < 7, ReciprocalRecords.FourBound (a i) (a (i + 1)) (a (i + 2)) (a (i + 3))) → False := by
  sorry

theorem ReciprocalRecords.interval_drop :
    ∀ {d₀ d₁ L c y : ℝ},
      0 < L → 1 / L ≤ d₀ → d₁ ≤ Real.exp (-c * y) → Real.log L < c * y → d₁ < d₀ := by
  sorry

theorem ReciprocalRecords.interval_constants :
    1 < ReciprocalRecords.rate * (123 / 100) ∧ (123 / 100) ^ 10 < 8 := by
  sorry

theorem ReciprocalRecords.density_interval :
    ∀ {f : ℕ → ℝ},
      Antitone f →
        ∀ {m n : ℕ}, m ≤ n → ∀ {c c' : ℝ}, Real.exp (-c * ↑n) < f n → c * ↑n ≤ c' * ↑m → Real.exp (-c' * ↑m) < f m := by
  sorry

end