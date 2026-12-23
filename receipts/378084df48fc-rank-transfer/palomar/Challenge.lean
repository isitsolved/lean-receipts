module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 378084df48fc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.ZP
--   Letac.Grid
--   Letac.V
--   Letac.outer
--   Letac.inner
--   Letac.Mask
--   Letac.Bit
--   Letac.DigitQ

theorem Letac.transfer :
    ∀ (d t k w : Letac.ZP),
      Polynomial.coeff t 0 = 1 →
        d * t = k * w →
          ∀ (n : ℕ),
            (∀ i < n, Polynomial.coeff k i = 0) → Polynomial.coeff d n = Polynomial.coeff k n * Polynomial.coeff w 0 := by
  sorry

theorem Letac.response :
    ∀ {T M L J : Letac.ZP} {f : ℕ} {b e r : ℤ},
      Letac.Grid T M L J f b e r →
        ∀ (q : ℤ) (n : ℕ),
          (∀ i < n, Polynomial.coeff M i = Polynomial.coeff (Letac.V T f q) i) →
            Polynomial.coeff L n =
                Polynomial.coeff (Letac.outer T f q b) n + 2 * (Polynomial.coeff M n - Polynomial.coeff (Letac.V T f q) n) ∧
              Polynomial.coeff J n =
                Polynomial.coeff (Letac.inner T f q e r) n + 3 * (Polynomial.coeff M n - Polynomial.coeff (Letac.V T f q) n) := by
  sorry

theorem Letac.commonStart :
    ∀ {T M L J : Letac.ZP} {f : ℕ} {b e r : ℤ},
      Letac.Grid T M L J f b e r → ∀ n < 2 * f, Polynomial.coeff M n = Polynomial.coeff (Letac.V T f 0) n := by
  sorry

theorem Letac.parameters :
    ∀ {T M L J : Letac.ZP} {f : ℕ} {b e r : ℤ},
      Letac.Grid T M L J f b e r →
        b = Polynomial.coeff T (2 * f) - 2 * Polynomial.coeff M (2 * f) ∧
          e = 2 * Polynomial.coeff T (2 * f) - 3 * Polynomial.coeff M (2 * f) := by
  sorry

theorem Letac.noPositive :
    ∀ {T M L J : Letac.ZP} {f : ℕ} {b e r : ℤ},
      Letac.Grid T M L J f b e r →
        ∀ (q : ℤ),
          2 * q + b = -Polynomial.coeff T (2 * f) →
            ∀ (n : ℕ),
              (∀ i < n, Polynomial.coeff M i = Polynomial.coeff (Letac.V T f q) i) →
                Polynomial.coeff M n ≤ Polynomial.coeff (Letac.V T f q) n := by
  sorry

theorem Letac.firstBlocks :
    ∀ {T M L J : Letac.ZP} {f : ℕ} {b e r : ℤ},
      Letac.Grid T M L J f b e r →
        ∀ (q : ℤ),
          2 * q + b = -Polynomial.coeff T (2 * f) → ∀ n < 4 * f, Polynomial.coeff M n = Polynomial.coeff (Letac.V T f q) n := by
  sorry

theorem Letac.lastParameter :
    ∀ {T M L J : Letac.ZP} {f : ℕ} {b e r : ℤ},
      Letac.Grid T M L J f b e r → ∀ (q : ℤ), 2 * q + b = -Polynomial.coeff T (2 * f) → r = -Polynomial.coeff T (3 * f) := by
  sorry

theorem Letac.upperInner :
    ∀ {T M L J : Letac.ZP} {f : ℕ} {b e r : ℤ},
      Letac.Grid T M L J f b e r →
        ∀ (q : ℤ),
          q = Polynomial.coeff M (2 * f) - Polynomial.coeff T (2 * f) →
            ∀ (n : ℕ), Polynomial.coeff (Letac.inner T f q e r) n ≤ 2 := by
  sorry

theorem Letac.rigidity :
    ∀ {T M L J : Letac.ZP} {f : ℕ} {b e r : ℤ},
      Letac.Grid T M L J f b e r → M = Letac.V T f (Polynomial.coeff M (2 * f) - Polynomial.coeff T (2 * f)) := by
  sorry

theorem Letac.collapse :
    ∀ {T M L J : Letac.ZP} {f : ℕ} {b e r : ℤ},
      Letac.Grid T M L J f b e r → Polynomial.natDegree T + f + f < Polynomial.natDegree M → False := by
  sorry

theorem Letac.flipStep :
    ∀ (S D E J J' : Letac.ZP) (f : ℕ) (u : ℤ),
      Polynomial.coeff S 0 = 1 →
        Polynomial.coeff D 0 = 1 →
          Polynomial.coeff E 0 = 1 →
            (∀ i ≤ f, Polynomial.coeff J i = Polynomial.coeff (S * D ^ 3) i + if i = f then u else 0) →
              (∀ i ≤ f, Polynomial.coeff J' i = Polynomial.coeff (S * E ^ 3) i) →
                Letac.Mask J →
                  Letac.Mask J' →
                    Polynomial.coeff J f = 0 →
                      Polynomial.coeff J' f = 0 → 3 * (Polynomial.coeff E f - Polynomial.coeff D f) = u := by
  sorry

theorem Letac.alphaZero :
    ∀ (a c t v : ℤ), Letac.Bit t → a = t → c = 2 * t → 3 * v = c → a = 0 ∧ c = 0 ∧ t = 0 := by
  sorry

theorem Letac.obstruction :
    ∀ (T M L J J' S D E : Letac.ZP) (f : ℕ) (a b c e r : ℤ),
      0 < f →
        Letac.Mask T →
          Letac.Mask M →
            Letac.Mask L →
              Letac.Mask J →
                Letac.Mask J' →
                  Letac.Mask (L + T * Polynomial.X ^ (2 * f)) →
                    Polynomial.coeff T 0 = 1 →
                      Polynomial.coeff M 0 = 1 →
                        Polynomial.coeff M f = 0 →
                          Polynomial.coeff L f = 0 →
                            Polynomial.coeff J f = 0 →
                              Polynomial.coeff J' f = 0 →
                                Polynomial.coeff L (2 * f) = 0 →
                                  Polynomial.coeff J (2 * f) = 0 →
                                    Polynomial.coeff J (3 * f) = 0 →
                                      Polynomial.coeff S 0 = 1 →
                                        Polynomial.coeff D 0 = 1 →
                                          Polynomial.coeff E 0 = 1 →
                                            (∀ i ≤ f,
                                                Polynomial.coeff J i =
                                                  Polynomial.coeff (S * D ^ 3) i + if i = f then c else 0) →
                                              (∀ i ≤ f, Polynomial.coeff J' i = Polynomial.coeff (S * E ^ 3) i) →
                                                L * T =
                                                    M ^ 2 + Polynomial.C a * (M * T * Polynomial.X ^ f) +
                                                      Polynomial.C b * (T ^ 2 * Polynomial.X ^ (2 * f)) →
                                                  J * T ^ 2 =
                                                      M ^ 3 + Polynomial.C c * (M ^ 2 * T * Polynomial.X ^ f) +
                                                          Polynomial.C e * (M * T ^ 2 * Polynomial.X ^ (2 * f)) +
                                                        Polynomial.C r * (T ^ 3 * Polynomial.X ^ (3 * f)) →
                                                    Polynomial.natDegree T + f + f < Polynomial.natDegree M → False := by
  sorry

theorem Letac.residue :
    ∀ (d A B : ℕ → ℚ) (p q : ℚ) (N : ℕ),
      0 < p →
        p < q →
          (∀ i < N, (∀ j < i, d j = 0) → A i = p * d i ∧ B i = q * d i) →
            (∀ i < N, Letac.DigitQ (A i)) → (∀ i < N, Letac.DigitQ (B i)) → ∀ i < N, d i = 0 ∧ A i = 0 ∧ B i = 0 := by
  sorry

theorem Letac.cuspCoefficient :
    ∀ (a b s t : ℤ), Letac.Bit b → -1 ≤ t ∧ t ≤ 2 → 3 * (a - s) = 2 * (b - t) → b = t ∧ a = s := by
  sorry

theorem Letac.cuspBound :
    ∀ (a b c u v w : ℤ),
      Letac.Bit a →
        Letac.Bit b →
          Letac.Bit c →
            Letac.Bit u →
              Letac.Bit v →
                Letac.Bit w →
                  a + c ≤ 1 → -1 ≤ c + (v - u) * b + (w - u * (v - u)) * a ∧ c + (v - u) * b + (w - u * (v - u)) * a ≤ 2 := by
  sorry

end