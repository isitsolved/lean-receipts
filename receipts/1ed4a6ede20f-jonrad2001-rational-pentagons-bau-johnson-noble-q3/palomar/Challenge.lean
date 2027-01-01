module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 1ed4a6ede20f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem SourceQuestions.bau_johnson_noble_q3 :
    ∀ (d : ℝ),
      0 < d →
        have ι := fun u => WithLp.toLp 2 fun i => ↑(u i);
        have G := SimpleGraph.fromRel fun u v => dist (ι u) (ι v) = d;
        have L := {n | ∃ v w, w.IsCycle ∧ Odd w.length ∧ w.length = n};
        IsLeast L 3 ∨ IsLeast L 5 ∨ L = ∅ ∧ G.Colorable 2 := by
  sorry

theorem SourceQuestions.brouwer_joe_noble_c2 :
    ∀ (t a s : ℕ),
      t % 4 = 2 →
        t = a ^ 2 * s →
          Squarefree s →
            (∃ p, Nat.Prime p ∧ Odd p ∧ p ∣ s ∧ p % 3 = 2) →
              have ι := fun u => WithLp.toLp 2 fun i => ↑(u i);
              have G := SimpleGraph.fromRel fun u v => dist (ι u) (ι v) = √↑t;
              IsLeast {n | ∃ v w, w.IsCycle ∧ Odd w.length ∧ w.length = n} 5 := by
  sorry

theorem SourceQuestions.joe_noble_q2 :
    ∀ (t : ℕ),
      Even t →
        Squarefree t →
          (∃ p, Nat.Prime p ∧ Odd p ∧ p ∣ t ∧ p % 3 = 2) →
            have ι := fun u => WithLp.toLp 2 fun i => ↑(u i);
            ∃ P, Function.Injective P ∧ ∀ (i : Fin 5), dist (ι (P i)) (ι (P (i + 1))) = √↑t := by
  sorry

theorem SourceQuestions.joe_noble_q3 :
    ∀ (t : ℕ),
      Even t →
        Squarefree t →
          (∃ p, Nat.Prime p ∧ Odd p ∧ p ∣ t ∧ p % 3 = 2) →
            have ι := fun u => WithLp.toLp 2 fun i => ↑(u i);
            ∃ P,
              Function.Injective P ∧
                (∀ (i j : Fin 5), dist (ι (P i)) (ι (P j)) = √↑t ↔ i + 1 = j ∨ j + 1 = i) ∧
                  dist (ι (P 2)) (ι (P 0)) = dist (ι (P 2)) (ι (P 4)) ∧
                    have M := midpoint ℝ (ι (P 1)) (ι (P 3));
                    dist M (ι (P 0)) = dist M (ι (P 4)) := by
  sorry

theorem SourceQuestions.metric_adj :
    ∀ {d : ℝ},
      0 < d →
        ∀ (x y : Fin 3 → ℚ),
          have ι := fun u => WithLp.toLp 2 fun i => ↑(u i);
          (SimpleGraph.fromRel fun u v => dist (ι u) (ι v) = d).Adj x y ↔ dist (ι x) (ι y) = d := by
  sorry

theorem SourceQuestions.no_edge_of_irrational_sq :
    ∀ {d : ℝ},
      Irrational (d ^ 2) →
        ∀ (x y : Fin 3 → ℚ),
          have ι := fun u => WithLp.toLp 2 fun i => ↑(u i);
          dist (ι x) (ι y) ≠ d := by
  sorry

theorem SourceQuestions.reflection_formula :
    ∀ (e w : Fin 3 → ℚ) (t : ℚ),
      0 < t →
        ∑ i, e i * e i = t →
          have ι := fun u => WithLp.toLp 2 fun i => ↑(u i);
          let H := AffineSubspace.perpBisector (ι 0) (ι e);
          (EuclideanGeometry.reflection H) (ι w) = ι (w + ((t - 2 * ∑ i, w i * e i) / t) • e) := by
  sorry

theorem SourceQuestions.reflection_twice_odd :
    ∀ (m : ℕ),
      Odd m →
        have ι := fun u => WithLp.toLp 2 fun i => ↑(u i);
        ∃ P,
          P 0 = 0 ∧
            Function.Injective P ∧
              (∀ (i : Fin 5), dist (ι (P i)) (ι (P (i + 1))) = √↑(2 * m)) ∧
                let H := AffineSubspace.perpBisector (ι (P 0)) (ι (P 4));
                ∀ (i : Fin 5), (EuclideanGeometry.reflection H) (ι (P i)) = ι (P (4 - i)) := by
  sorry

theorem SourceQuestions.example_22 :
    have N := ![![0, 0, 0], ![-14, 1, 1], ![-9, 3, 14], ![-4, 16, 16], ![6, 9, 9]];
    have P := fun i j => ↑(N i j) / 3;
    have ι := fun u => WithLp.toLp 2 fun i => ↑(u i);
    (∀ (i : Fin 5), ∑ j, (N (i + 1) j - N i j) ^ 2 = 198) ∧
      (∀ (i : Fin 5), ∑ j, (N (i + 2) j - N i j) ^ 2 = ![286, 550, 286, 528, 528] i) ∧
        (∀ (i : Fin 5), ∑ j, N i j * N 4 j = ![0, -66, 99, 264, 198] i) ∧
          P 0 = 0 ∧
            Function.Injective P ∧
              (∀ (i j : Fin 5), dist (ι (P i)) (ι (P j)) = √↑22 ↔ i + 1 = j ∨ j + 1 = i) ∧
                let H := AffineSubspace.perpBisector (ι 0) (ι (P 4));
                ∀ (i : Fin 5), (EuclideanGeometry.reflection H) (ι (P i)) = ι (P (4 - i)) := by
  sorry

theorem SourceQuestions.least_denominator_22 :
    IsLeast
      {D | 0 < D ∧ ∃ P, ∀ (i : Fin 5), ∑ j, (P (i + 1) j - P i j) ^ 2 = 22 * ↑D ^ 2} 3 := by
  sorry

end