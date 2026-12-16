module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6d38490eed68; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Circular.spectral
--   Circular.lin
--   Circular.necklaces
--   Circular.chi
--   Circular.fixed
--   Circular.cycles
--   Circular.block
--   Circular.restricted
--   Circular.arith
--   Circular.ram

theorem Circular.spectrum :
    ∀ {n : ℕ} [inst : NeZero n] (q : ℕ) (x : ZMod n),
      Circular.spectral q x * Circular.lin x Polynomial.X = Circular.lin (x * ↑q) (Polynomial.X ^ q) := by
  sorry

theorem Circular.burnside :
    ∀ {n : ℕ} [inst : NeZero n] (q k : ℕ) (r : ZMod n),
      ↑n * ↑(Circular.necklaces q k r) = ∑ t, Circular.chi (t * -r) * ↑(Circular.fixed q k t) := by
  sorry

theorem Circular.cycle_count :
    ∀ {n : ℕ} [inst : NeZero n] (q k : ℕ) (x : ZMod n),
      ↑(Circular.fixed q k x) = (Circular.cycles q x).coeff k := by
  sorry

theorem Circular.block_coeff :
    ∀ {n : ℕ} [inst : NeZero n] {q k : ℕ},
      0 < q →
        ∀ (x : ZMod n),
          (Circular.cycles q x - Circular.spectral q x).coeff k =
            if addOrderOf x ∣ k then ↑(Circular.block n k q (addOrderOf x)) else 0 := by
  sorry

theorem Circular.formula :
    ∀ {n : ℕ} [inst : NeZero n] {q : ℕ} (k : ℕ),
      0 < q → ∀ (r : ZMod n), ↑n * (↑(Circular.necklaces q k r) - ↑(Circular.restricted q k r)) = Circular.arith n k q r.val := by
  sorry

theorem Circular.short_case :
    ∀ {n : ℕ} [inst : NeZero n] {q k : ℕ},
      k < q → ∀ (r : ZMod n), Circular.necklaces q k r = Circular.restricted q k r := by
  sorry

theorem Circular.coprime_case :
    ∀ {n : ℕ} [inst : NeZero n] {q k : ℕ},
      0 < q → ∀ (r : ZMod n), (n.gcd k).gcd q = 1 → Circular.necklaces q k r = Circular.restricted q k r := by
  sorry

theorem Circular.at_boundary :
    ∀ {n : ℕ} [inst : NeZero n] {q : ℕ},
      0 < q → ∀ (r : ZMod n), Circular.necklaces q q r = Circular.restricted q q r ↔ n.gcd q = 1 := by
  sorry

theorem Circular.decision :
    ∀ {n : ℕ} [inst : NeZero n] {q k : ℕ},
      2 < q →
        ∀ (r : ZMod n),
          Circular.necklaces q k r = Circular.restricted q k r ↔
            Polynomial.eval (↑(n / n.gcd k)) (Qary.poly (n.gcd k) k q (Circular.ram ((n.gcd k).gcd r.val))) = 0 := by
  sorry

theorem Circular.exact_listing :
    ∀ {q k g e : ℕ},
      0 < g →
        g ∣ k →
          2 < q →
            q < k →
              1 < g.gcd q →
                ∃ a,
                  1 ≤ a ∧
                    a ≤ Qary.order g k q + 1 ∧
                      0 < (Polynomial.eval (-↑a) (Qary.poly g k q (Circular.ram e))).natAbs ∧
                        ∀ (n : ℕ) [inst : NeZero n] (r : ZMod n),
                          n.gcd k = g →
                            g.gcd r.val = e →
                              (Circular.necklaces q k r = Circular.restricted q k r ↔
                                n / g + a ∣ (Polynomial.eval (-↑a) (Qary.poly g k q (Circular.ram e))).natAbs ∧
                                  Polynomial.eval (↑(n / g)) (Qary.poly g k q (Circular.ram e)) = 0) := by
  sorry

theorem Circular.finite_table :
    ∀ {q k g e : ℕ},
      0 < g →
        g ∣ k →
          2 < q →
            q < k →
              1 < g.gcd q →
                ∃ T,
                  T.card ≤ (k - q) / (g.gcd q).minFac ∧
                    ∀ (n : ℕ) [inst : NeZero n] (r : ZMod n),
                      n.gcd k = g → g.gcd r.val = e → (Circular.necklaces q k r = Circular.restricted q k r ↔ n ∈ T) := by
  sorry

theorem Circular.all_residues :
    ∀ {n : ℕ} [inst : NeZero n] {q k : ℕ},
      0 < q →
        ((∀ (r : ZMod n), Circular.necklaces q k r = Circular.restricted q k r) ↔
          ∀ (d : ℕ), d ∣ n.gcd k → Circular.block n k q d = 0) := by
  sorry

theorem Circular.at6 :
    ∀ (r : ZMod 6), Circular.necklaces 3 6 r = Circular.restricted 3 6 r ↔ 2 ∣ r.val := by
  sorry

theorem Circular.at666 :
    ∀ (r : ZMod 666), Circular.necklaces 111 259 r = Circular.restricted 111 259 r := by
  sorry

theorem Circular.at5061 :
    ∀ (r : ZMod 5061), Circular.necklaces 964 2169 r = Circular.restricted 964 2169 r := by
  sorry

theorem Circular.counterexample :
    ∃ n k q,
      ∃ (x : NeZero n),
        100 < k ∧
          q < k ∧ 3 ≤ q ∧ k < n ∧ 1 < (n.gcd k).gcd q ∧ ∀ (r : ZMod n), Circular.necklaces q k r = Circular.restricted q k r := by
  sorry

end