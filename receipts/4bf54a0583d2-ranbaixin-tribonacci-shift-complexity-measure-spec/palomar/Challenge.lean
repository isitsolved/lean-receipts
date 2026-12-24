module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4bf54a0583d2; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   NP13.measure
--   NP13.At
--   NP13.equal

theorem NP13.measure_spec :
    ∀ {Q B : Type} {k : ℕ} (φ : Q → List Q) (u : ∀ (x : Q), (φ x).length = k) (h : Q → B)
      [inst : Fintype Q] [inst_1 : DecidableEq Q] [inst_2 : DecidableEq B] (r : ℕ) (z : Q × Q),
      z ∈ NP13.measure φ u h r ↔ NP13.At φ h r z.1 z.2 := by
  sorry

theorem NP13.analyse :
    ∀ {Q B : Type} [inst : Fintype Q] [inst_1 : DecidableEq Q] [inst_2 : DecidableEq B] {k : ℕ}
      (φ : Q → List Q) (u : ∀ (x : Q), (φ x).length = k) (h : Q → B),
      have n := Fintype.card Q;
      have a := PeriodPeel.solve (n.choose 2) (max 1 (n - 2) * n.choose 2) (NP13.equal φ u h);
      a.1 ≤ max 1 (n - 2) * n.choose 2 ∧
        0 < a.2 ∧
          Nat.card ↑(Set.range (NP13.At φ h)) = a.1 + a.2 ∧
            ∀ (i e : ℕ), 0 < e → (NP13.At φ h i = NP13.At φ h (i + e) ↔ a.1 ≤ i ∧ a.2 ∣ e) := by
  sorry

theorem NP13.query_bound :
    ∀ (M T : ℕ),
      PeriodPeel.Queries T M.factorial (T + M * (M + 1) / 2) (PeriodPeel.solve M T) ∧
        T + M.factorial < 2 ^ (max T (M * M) + 1) := by
  sorry

theorem NP13.at_certificate_iff :
    ∀ {Q B : Type} [Fintype Q] {k : ℕ} (φ : Q → List Q),
      (∀ (x : Q), (φ x).length = k) →
        ∀ (h : Q → B) (s P : ℕ),
          (0 < P ∧
              NP13.At φ h s = NP13.At φ h (s + P) ∧
                (1 ≤ s → NP13.At φ h (s - 1) ≠ NP13.At φ h (s - 1 + P)) ∧
                  ∀ (p : ℕ), Nat.Prime p → p ∣ P → NP13.At φ h s ≠ NP13.At φ h (s + P / p)) ↔
            0 < P ∧ ∀ (i e : ℕ), 0 < e → (NP13.At φ h i = NP13.At φ h (i + e) ↔ s ≤ i ∧ P ∣ e) := by
  sorry

end