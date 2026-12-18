module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 43033f76a47e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   RayCheck.rows.all

theorem OrbitTrace.squareLaw :
    ∀ {K : Type} [inst : Lean.Grind.Field K] [Lean.Grind.IsCharP K 2] {R : Type} [inst_2 : Add R]
      [inst_3 : Mul R] (T : R → K),
      (∀ (a b : R), T (a + b) = T a + T b) →
        (∀ (a b : R), T ((a + b) * (a + b)) = T (a * a) + T (b * b)) →
          (∀ (x : R), T x ^ 7 + 21 * T x ^ 5 * T (x * x) + 105 * T x ^ 3 * T (x * x) ^ 2 + 105 * T x * T (x * x) ^ 3 = 0) →
            ∀ (x : R), T (x * x) = T x ^ 2 := by
  sorry

theorem OrbitTrace.twelve :
    ∀ {K : Type} [inst : Lean.Grind.Field K] (a b : Nat → K),
      (∀ (i : Nat), a (2 * i) = a i ^ 2) →
        (∀ (i : Nat), b (2 * i) = b i ^ 2) →
          (∀ (j : Nat), j ∈ [1, 3, 5, 7, 9, 11] → a j = b j) → ∀ (i : Nat), 1 ≤ i → i ≤ 12 → a i = b i := by
  sorry

theorem OrbitTrace.centralPair :
    ∀ {K : Type} [inst : Lean.Grind.Field K] [Lean.Grind.IsCharP K 2] {V H : Type} (z : K)
      (d : Nat),
      Trace47.Allowed d →
        Trace47.Primitive47 z →
          ∀ (conj : Nat → V → V),
            (∀ (x : V), conj 0 x = x) →
              ∀ (pair : V → H → Nat → K),
                (∀ (x y : V), (∀ (h : H) (j : Nat), pair x h j = pair y h j) → x = y) →
                  (∀ (x : V) (h : H), pair x h 0 ^ 2 ^ (6 * d) = pair x h 0) →
                    (∀ (x : V) (h : H),
                        ∃ a b c,
                          ∀ (i j : Nat),
                            pair (conj i x) h j = a j + b * z ^ j * (z ^ 2) ^ i + c * (z ^ 46) ^ j * (z ^ 45) ^ i) →
                      ∀ (x : V) (i : Nat), conj i x = x := by
  sorry

theorem RayCheck.orders :
    (RayCheck.rows.all fun x =>
        match x with
        | (n, d, p, m, a, b) =>
          (a * b == n - 1 && p ^ a % n == 1 && (List.range a).all fun i => i == 0 || p ^ i % n != 1) &&
                    b.gcd (2 ^ d - 1) == 1 &&
                  m.gcd 47 == 1 &&
                (2 ^ d - 1) % n != 0 &&
              p ^ 6 % 283 != 1 &&
            p ^ 20 % 941 != 1) =
      true := by
  sorry

end