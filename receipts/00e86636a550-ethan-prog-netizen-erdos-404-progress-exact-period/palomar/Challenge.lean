module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 00e86636a550; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos404.Restart.ExactAt
--   Erdos404.Restart.Full
--   Erdos404.Restart.v

theorem Erdos404.Restart.exact_period :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {a b k : ℕ},
      a ≡ b [MOD p ^ (k + 1)] → (Erdos404.Restart.ExactAt p a k ↔ Erdos404.Restart.ExactAt p b k) := by
  sorry

theorem Erdos404.Restart.exact_class :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {H k n u : ℕ},
      u < p →
        k ≤ H →
          Erdos404.Restart.Full p H (p * (n + 1)) →
            (Erdos404.Restart.ExactAt p (p * n + u) k ↔
              p ^ (k + 1) ∣ p * (n + 1) ∧ Erdos404.Restart.ExactAt p (p ^ (k + 1) - p + u) k) := by
  sorry

theorem Erdos404.Restart.aligned_chain :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {a w M s t N : ℕ},
      a < p * w →
        Erdos404.Foundations.HasFactSumDiv p a (Erdos404.Restart.v p (p * w)) →
          2 * s + t ≤ M →
            w / p ^ t = (w + N * s) / p ^ t →
              (∀ i ≤ N, Erdos404.Restart.Full p M (p * (w + i * s))) →
                Erdos404.Foundations.HasFactSumDiv p a (Erdos404.Restart.v p a + N * s + M) := by
  sorry

theorem Erdos404.Restart.full_base :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {H : ℕ}
      (U V : Erdos404.OddPrimeTailEngine.UniformRowWords p H),
      (∀ (i j : Fin (p ^ (2 * H))), Disjoint (U.word i) (V.word j)) →
        2 ^ 100 ≤ p → 100 ≤ H → ∀ (w : ℕ), Erdos404.Restart.Full p H (p * w) := by
  sorry

theorem Erdos404.Restart.deterministic_chain :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {H a w N : ℕ}
      (U V : Erdos404.OddPrimeTailEngine.UniformRowWords p H),
      (∀ (i j : Fin (p ^ (2 * H))), Disjoint (U.word i) (V.word j)) →
        2 ^ 100 ≤ p →
          100 ≤ H →
            a < p * w →
              Erdos404.Foundations.HasFactSumDiv p a (Erdos404.Restart.v p (p * w)) →
                w + N * (H / 8) < p ^ (3 * H / 4) →
                  Erdos404.Foundations.HasFactSumDiv p a (Erdos404.Restart.v p a + N * (H / 8) + H) := by
  sorry

theorem Erdos404.Restart.exact_gain_location :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {H k n u : ℕ},
      u < p →
        k ≤ H →
          Erdos404.Restart.Full p H (p * (n + 1)) →
            Erdos404.Foundations.HasFactSumDiv p (p * n + u) (Erdos404.Restart.v p (p * n + u) + k) →
              ¬Erdos404.Foundations.HasFactSumDiv p (p * n + u) (Erdos404.Restart.v p (p * n + u) + k + 1) →
                p ^ (k + 1) ∣ p * (n + 1) := by
  sorry

theorem Erdos404.Restart.exact_gain_large_prime :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {H k n u : ℕ}
      (U V : Erdos404.OddPrimeTailEngine.UniformRowWords p H),
      (∀ (i j : Fin (p ^ (2 * H))), Disjoint (U.word i) (V.word j)) →
        2 ^ 100 ≤ p →
          100 ≤ H →
            u < p →
              k ≤ H →
                Erdos404.Foundations.HasFactSumDiv p (p * n + u) (Erdos404.Restart.v p (p * n + u) + k) →
                  ¬Erdos404.Foundations.HasFactSumDiv p (p * n + u) (Erdos404.Restart.v p (p * n + u) + k + 1) →
                    p ^ (k + 1) ∣ p * (n + 1) := by
  sorry

end