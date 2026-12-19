module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0707a71b9184; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   A52.register
--   A52.touching
--   A52.design
--   A52.words
--   A52.Counts
--   A52.Mat
--   A52.Fields.scan
--   A52.gen
--   A52.pauliLabels
--   A52.cost

theorem A52.catalogue :
    ∃ c d,
      ∀ (cut ε : ℝ),
        0 < cut →
          0 < ε →
            ε ≤ 1 →
              ∀ (n m Δ : ℕ) (labels : Fin m → (A52.register n).W),
                Function.Injective labels →
                  (∀ (a : Fin m), labels a ≠ (A52.register n).id) →
                    (∀ (i : Fin n), (A52.touching labels i).card ≤ Δ) →
                      have p := A52.design cut ε m;
                      have w := A52.words labels;
                      m ≤ n * Δ ∧
                        p.T = ⌈cut⌉₊ + 1 ∧
                          p.s = ⌊Real.log (2 / ε) / Real.log 2⌋₊ ∧
                            p.K = 64 * p.T * (m + 1) ^ 2 ∧
                              p.N = 3 * (m + 1) * (p.s + 1) * (8 * p.K ^ 2) ^ 2 ∧
                                0 < p.K ∧
                                  0 < p.N ∧
                                    0 < p.D ∧
                                      p.duration false = ↑p.T ∧
                                        p.duration true = 1 / ↑p.K + ↑p.T ∧
                                          (∀ (e : Bool), cut < p.duration e) ∧
                                            (∀ j < p.s,
                                                ∀ (v : A52.Counts m) (a : Fin m),
                                                  have msg := p.packet w j v a;
                                                  have r := 2 ^ j / p.K + 1;
                                                  msg.schedule n = some (List.replicate r false ++ List.replicate r true) ∧
                                                    ∀ (X : A52.Mat n),
                                                      p.receiveState X msg = some (p.finalState X (p.make w j v a).out)) ∧
                                              (∀ (t : p.Tape),
                                                  (p.state w t 0 = fun x => p.D) ∧
                                                    A52.Fields.scan (p.output w t) 0 =
                                                        some (p.D :: List.ofFn (p.state w t p.s)) ∧
                                                      ∀ j < p.s,
                                                        ∀ (a : Fin m),
                                                          have v := p.state w t j a;
                                                          have k := ∑ i, if t j a i = true then 1 else 0;
                                                          have r := 1 + 2 ^ j / p.K;
                                                          p.state w t (j + 1) a =
                                                            min (2 * p.D)
                                                              ((v * p.N * r + 2 * k * p.K * p.D - p.N * p.K * p.D) /
                                                                (p.N * r))) ∧
                                                (∀ (t : p.Tape),
                                                    have bits :=
                                                      p.startup n +
                                                        ∑ j ∈ Finset.range p.s, (p.stage w j (p.state w t j) (t j)).steps;
                                                    have gates :=
                                                      ∑ j ∈ Finset.range p.s,
                                                        ∑ a, p.N * (p.make w j (p.state w t j) a).out.size;
                                                    have time :=
                                                      ∑ j ∈ Finset.range p.s,
                                                        ∑ a,
                                                          ↑p.N *
                                                            (List.map p.duration
                                                                (((p.packet w j (p.state w t j) a).schedule n).getD
                                                                  [])).sum;
                                                    p.traffic w t ≤ bits ∧
                                                      time ≤
                                                          38654705664 * ↑p.T ^ 5 * (↑(n * Δ) + 1) ^ 10 *
                                                              (1 + Real.log (2 / ε) / Real.log 2)  := by
  sorry

theorem A52.paper_local :
    ∃ c d,
      ∀ (cut ε : ℝ),
        0 < cut →
          0 < ε →
            ε ≤ 1 →
              ∀ (n m Δ : ℕ) (labels : Fin m → (A52.register n).W) (hi : Function.Injective labels)
                (hn : ∀ (a : Fin m), labels a ≠ (A52.register n).id),
                (∀ (i : Fin n), (A52.touching labels i).card ≤ Δ) →
                  have p := A52.design cut ε m;
                  have w := A52.words labels;
                  m ≤ n * Δ ∧
                    p.execution w cut ∧
                      (∀ (t : p.Tape),
                          p.elapsed w t ≤
                              38654705664 * ↑p.T ^ 5 * (↑(n * Δ) + 1) ^ 10 * (1 + Real.log (2 / ε) / Real.log 2) / ε ∧
                            ↑(p.totalBits w t + p.totalGates w t) ≤ ↑c * (↑n + ↑(n * Δ) + ↑p.T + 2 / ε + 1) ^ d) ∧
                        ∀ (x : Fin m → ℝ),
                          (∀ (i : Fin n), ∑ a ∈ A52.touching labels i, |x a| ≤ 1) →
                            p.accurate w (A52.gen (A52.pauliLabels (A52.register n) labels hi hn) x) x ε := by
  sorry

theorem A52.paper_fixed_minimum :
    ∃ c d,
      ∀ (cut ε : ℝ),
        0 < cut →
          0 < ε →
            ε ≤ 1 →
              ∀ (n m : ℕ) (labels : Fin m → (A52.register n).W) (hi : Function.Injective labels)
                (hn : ∀ (a : Fin m), labels a ≠ (A52.register n).id),
                have p := A52.design cut ε m;
                have w := A52.words labels;
                cut < ↑p.T ∧
                  ↑p.T < cut + 2 ∧
                    1 / 2 ^ p.s ≤ ε ∧
                      2 ^ p.s ≤ 2 / ε ∧
                        p.execution w cut ∧
                          (∀ (t : p.Tape),
                              p.elapsed w t = A52.cost p.T m p.s ∧
                                p.elapsed w t ≤ 12 * ↑p.T * ↑m * ↑p.N / ε ∧
                                  p.elapsed w t ≤
                                      38654705664 * ↑p.T ^ 5 * (↑m + 1) ^ 10 * (1 + Real.log (2 / ε) / Real.log 2) / ε ∧
                                    ↑(p.totalBits w t + p.totalGates w t) ≤ ↑c * (↑n + ↑m + ↑p.T + 2 / ε + 1) ^ d) ∧
                            ∀ (x : Fin m → ℝ),
                              (∀ (a : Fin m), |x a| ≤ 1) →
                                p.accurate w (A52.gen (A52.pauliLabels (A52.register n) labels hi hn) x) x ε := by
  sorry

end