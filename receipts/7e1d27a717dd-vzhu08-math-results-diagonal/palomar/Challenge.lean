module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7e1d27a717dd; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem SliceALS.diagonal :
    ∀ {r m : ℕ},
      0 < r →
        2 * r ≤ m + 1 →
          ∀ (d : Fin r → ℝ) (t : Fin m → ℝ),
            Function.Injective d →
              Function.Injective t →
                (∀ (a : Fin m) (i : Fin r), t a ≠ d i) →
                  ∀ (K : Fin r → Fin r → ℝ),
                    (∀ (a : Fin m), ∑ i, ∑ j, K i j / ((t a - d i) * (t a - d j)) = 0) → ∀ (i : Fin r), K i i = 0 := by
  sorry

theorem SliceALS.transfer :
    ∀ {n r : ℕ} (a b : Fin n → Fin r → ℝ) (l w u : Fin r → ℝ) (c : ℝ),
      (∀ (v v' : Fin r → ℝ), (∀ (i : Fin n), ∑ k, a i k * v k = ∑ k, a i k * v' k) → v = v') →
        (∀ (v v' : Fin r → ℝ), (∀ (j : Fin n), ∑ k, b j k * v k = ∑ k, b j k * v' k) → v = v') →
          (∀ (k : Fin r), l k ≠ 0) →
            (∀ (k : Fin r), w k ≠ 0) →
              (∀ (k : Fin r), c * w k + l k ≠ 0) →
                ∀ (e f g d s x : Fin n → Fin r → ℝ) (z : Fin n → ℝ),
                  ((∀ (i j : Fin n), ∑ k, a i k * e j k = ∑ k, a i k * (l k * b j k)) ∧
                      (∀ (i j : Fin n), ∑ k, a i k / w k * f j k = ∑ k, a i k * b j k) ∧
                        (∀ (j : Fin n) (k : Fin r), g j k = c * f j k + e j k) ∧
                          (∀ (i j : Fin n), ∑ k, d i k * e j k = ∑ k, a i k * (l k * b j k)) ∧
                            (∀ (i j : Fin n), ∑ k, s i k * f j k + ∑ k, x i k * g j k = ∑ k, a i k * b j k) ∧
                              (∀ (i : Fin n) (k : Fin r), s i k = 0) ∧ ∀ (i : Fin n), z i = ∑ k, x i k * u k) ↔
                    (∀ (j : Fin n) (k : Fin r), e j k = l k * b j k) ∧
                      (∀ (j : Fin n) (k : Fin r), f j k = w k * b j k) ∧
                        (∀ (j : Fin n) (k : Fin r), g j k = (c * w k + l k) * b j k) ∧
                          (∀ (i : Fin n) (k : Fin r), d i k = a i k) ∧
                            (∀ (i : Fin n) (k : Fin r), s i k = 0) ∧
                              (∀ (i : Fin n) (k : Fin r), x i k = a i k / (c * w k + l k)) ∧
                                ∀ (i : Fin n), z i = ∑ k, a i k / (c * w k + l k) * u k := by
  sorry

end