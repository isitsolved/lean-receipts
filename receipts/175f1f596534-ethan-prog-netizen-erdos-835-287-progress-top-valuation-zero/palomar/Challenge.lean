module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 175f1f596534; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ErdosProgress.Erdos287.IsUnitFractionRep
--   ErdosProgress.Erdos287.lcmUpTo
--   ErdosProgress.Erdos287.HasMaxGapLeTwo
--   ErdosProgress.Erdos287.CertifiedLink
--   ErdosProgress.Erdos287.ExcludedMaxDenom
--   ErdosProgress.Erdos287.CertifiedChain

theorem ErdosProgress.Erdos287.top_valuation_zero_sum :
    ∀ {S : Finset ℕ} {p e K : ℕ},
      ErdosProgress.Erdos287.IsUnitFractionRep S →
        Nat.Prime p →
          1 ≤ e →
            (∀ d ∈ S, d < (K + 1) * p ^ e) →
              (∃ d ∈ S, p ^ e ∣ d) →
                ∃ J, J.Nonempty ∧ (∀ j ∈ J, 1 ≤ j ∧ j ≤ K ∧ ¬p ∣ j) ∧ p ∣ ∑ j ∈ J, ErdosProgress.Erdos287.lcmUpTo K / j := by
  sorry

theorem ErdosProgress.Erdos287.forbidden_depth1 :
    ∀ {S : Finset ℕ} {p e : ℕ},
      ErdosProgress.Erdos287.IsUnitFractionRep S → Nat.Prime p → 1 ≤ e → (∀ d ∈ S, d < 2 * p ^ e) → ∀ d ∈ S, ¬p ^ e ∣ d := by
  sorry

theorem ErdosProgress.Erdos287.forbidden_depth2 :
    ∀ {S : Finset ℕ} {p e : ℕ},
      ErdosProgress.Erdos287.IsUnitFractionRep S →
        Nat.Prime p → 3 < p → 1 ≤ e → (∀ d ∈ S, d < 3 * p ^ e) → ∀ d ∈ S, ¬p ^ e ∣ d := by
  sorry

theorem ErdosProgress.Erdos287.forbidden_depth6 :
    ∀ {S : Finset ℕ} {q e : ℕ},
      ErdosProgress.Erdos287.IsUnitFractionRep S →
        Nat.Prime q → 137 < q → 1 ≤ e → (∀ d ∈ S, d < 7 * q ^ e) → ∀ d ∈ S, ¬q ^ e ∣ d := by
  sorry

theorem ErdosProgress.Erdos287.forbidden_depth10 :
    ∀ {S : Finset ℕ} {q e : ℕ},
      ErdosProgress.Erdos287.IsUnitFractionRep S →
        Nat.Prime q → 7129 < q → 1 ≤ e → (∀ d ∈ S, d < 11 * q ^ e) → ∀ d ∈ S, ¬q ^ e ∣ d := by
  sorry

theorem ErdosProgress.Erdos287.harmonic_stretch_543_200 :
    ∀ {x M : ℕ},
      2 ≤ x → x + 1 ≤ M → 200 * M ≤ 543 * x → ∑ d ∈ Finset.Icc (x + 1) M, 1 / ↑d < 1 := by
  sorry

theorem ErdosProgress.Erdos287.forbidden_consecutive_pair_excludes :
    ∀ {S : Finset ℕ} {a x M : ℕ},
      ErdosProgress.Erdos287.IsUnitFractionRep S →
        ErdosProgress.Erdos287.HasMaxGapLeTwo S a M → 2 ≤ x → x + 1 ≤ M → 200 * M ≤ 543 * x → x ∉ S → x + 1 ∉ S → False := by
  sorry

theorem ErdosProgress.Erdos287.pocklington_prime :
    ∀ {k q e a : ℕ},
      Nat.Prime q →
        1 ≤ e →
          1 ≤ k →
            k * q ^ e + 1 < (q ^ e) ^ 2 →
              (a ^ (k * q ^ (e - 1))) ^ q % (k * q ^ e + 1) = 1 →
                (a ^ (k * q ^ (e - 1)) - 1).Coprime (k * q ^ e + 1) → Nat.Prime (k * q ^ e + 1) := by
  sorry

theorem ErdosProgress.Erdos287.certified_link_excludes :
    ∀ (L : ErdosProgress.Erdos287.CertifiedLink) {M : ℕ},
      L.lo ≤ M → M ≤ L.hi → ErdosProgress.Erdos287.ExcludedMaxDenom M := by
  sorry

theorem ErdosProgress.Erdos287.certified_chain_excludes :
    ∀ {start finish : ℕ}
      (C : ErdosProgress.Erdos287.CertifiedChain start finish),
      (∀ (M : ℕ), 2 ≤ M → M ≤ start → ErdosProgress.Erdos287.ExcludedMaxDenom M) →
        ∀ (M : ℕ), 2 ≤ M → M ≤ finish → ErdosProgress.Erdos287.ExcludedMaxDenom M := by
  sorry

end