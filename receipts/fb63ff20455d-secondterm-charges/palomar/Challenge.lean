module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fb63ff20455d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Second.offset
--   Second.Step
--   Second.good
--   Second.single
--   Second.joins
--   Second.cherry
--   Second.debt
--   Second.flags
--   Second.Cert.l
--   Second.Cert.a
--   Second.Cert.T
--   Second.Cert.b
--   Second.Cert.r
--   Second.Cert.fold
--   Second.Cert.den
--   Second.Cert.lo
--   Second.Cert.tailDen
--   Second.Cert.tailNum
--   Second.Cert.hi

theorem Second.charges :
    ∀ (l : List (Nat × Nat)), Second.offset l + ↑(List.map Prod.snd l).sum = 2 * ↑(List.map Prod.fst l).sum := by
  sorry

theorem Second.shortSlot :
    ∀ (a : Nat) (l : List Second.Step),
      0 < a → Second.good l → Second.single l → (Second.joins a l ↔ ¬Second.cherry a l) := by
  sorry

theorem Second.consecutive :
    ∀ (y : Nat → Nat),
      (∀ (i : Nat), y i < y (i + 1)) → (∀ (i : Nat), y i + 3 ≤ y (i + 2)) → ∀ (i j : Nat), i < j → y j ≤ y i + 2 → j = i + 1 := by
  sorry

theorem Second.substitute :
    ∀ (Y z X v : Rat),
      X = Y - z * Y ^ 2 → (v = (Y - z * Y ^ 2) * (1 - v) + v ^ 2 + v ^ 2 ↔ v * (1 - 2 * v) = X * (1 - v)) := by
  sorry

theorem Second.normalize :
    ∀ (y : Rat), 2 * (1 - y) ^ 2 - 1 = 1 - 4 * y + 2 * y ^ 2 := by
  sorry

theorem Second.shift :
    ∀ (x z X : Rat),
      (1 - z) ^ 2 * X = (1 - z) * x - z * x ^ 2 → x - X + z * X * (1 - X) = z * ((x - X) * (1 + x + X) + z * X) := by
  sorry

theorem Second.repayment :
    ∀ (l : List (Bool × Bool)) (a b : Bool),
      Second.debt a b l ≤ Second.flags a b + (List.filter (fun z => z.snd) l).length := by
  sorry

theorem Second.integrand :
    ∀ (v X : Rat), (1 - v) * X = v * (1 - 2 * v) → (1 - X) * (1 - v) = 1 - 2 * v + 2 * v ^ 2 := by
  sorry

theorem Second.Cert.radicals :
    0 < Second.Cert.l ∧
      Second.Cert.l ^ 2 ≤ Second.Cert.a * Second.Cert.T ∧
        Second.Cert.b * Second.Cert.T ≤ Second.Cert.r ^ 2 ∧
          2 * (Second.Cert.T - Second.Cert.b) ^ 2 < Second.Cert.T ^ 2 ∧
            Second.Cert.T ^ 2 < 2 * (Second.Cert.T - Second.Cert.a) ^ 2 ∧
              Second.Cert.a + 1 = Second.Cert.b ∧ 10 * Second.Cert.b < 3 * Second.Cert.T ∧ 2 * Second.Cert.l > Second.Cert.T := by
  sorry

theorem Second.Cert.finiteBounds :
    have s := Second.Cert.fold 101;
    s.lm * Second.Cert.den + Second.Cert.lo * Second.Cert.r < s.lp * Second.Cert.den ∧
      s.up * Second.Cert.den * Second.Cert.tailDen + Second.Cert.l * Second.Cert.den * Second.Cert.tailNum <
        s.um * Second.Cert.den * Second.Cert.tailDen + Second.Cert.hi * Second.Cert.l * Second.Cert.tailDen := by
  sorry

end