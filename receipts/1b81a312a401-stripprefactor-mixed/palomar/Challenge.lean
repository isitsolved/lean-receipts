module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 1b81a312a401; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Strip.e
--   Strip.w
--   Strip.embed
--   Strip.steps

theorem Strip.mixed :
    ∀ (t : Rat) (P : Nat → Nat → Rat) (i j : Nat), Strip.e t P i (j + 1) - Strip.e t P i j = Strip.w P i j := by
  sorry

theorem Strip.telescope :
    ∀ (t : Rat) (P : Nat → Nat → Rat) (i j : Nat),
      Strip.e t P i j = Strip.e t P i 0 + (List.map (Strip.w P i) (List.range j)).sum := by
  sorry

theorem Strip.cancelRank :
    ∀ {V : Type} [inst : Add V] [inst_1 : Sub V] [inst_2 : SMul Rat V] (M : V → V) (total : V → Rat)
      (S Z W : V) (d : Rat), total Z = d → Z = S + M Z - d • W → Z = S + M Z - total Z • W := by
  sorry

theorem Strip.recover :
    ∀ {V : Type} [inst : Sub V] [inst_1 : SMul Rat V] (F : V → V) (sum : V → Rat),
      (∀ (a b : V) (t : Rat), F (a - t • b) = F a - t • F b) →
        (∀ (a b : V) (t : Rat), sum (a - t • b) = sum a - t * sum b) →
          ∀ (Z W Y S : V) (a : Rat),
            F Z - a • W = S → F Y = W → sum Z = a → F (Z - a • Y) = S ∧ sum (Z - a • Y) = a * (1 - sum Y) := by
  sorry

theorem Strip.defect :
    ∀ (err first residual : Rat),
      err ≤ residual + first → 2 * first ≤ 3 * residual + err → err ≤ 5 * residual := by
  sorry

theorem Strip.response :
    ∀ (u y A : Rat), 0 < u → u ≤ y → u * A = 2 * y → 2 ≤ A := by
  sorry

theorem Strip.edge :
    ∀ (r a b c d e y z : Rat),
      y = (r + 2) * c - d - e →
        z = (r + 1) * b - 2 * c - d →
          r ^ 2 * a = 2 * (r * (b + c) + y + z) → r ^ 2 * a = 2 * ((2 * r + 1) * b + 2 * r * c - 2 * d - e) := by
  sorry

theorem Strip.positiveEdge :
    ∀ (r a b c y z : Rat),
      0 < r → 0 ≤ y → 0 ≤ z → r ^ 2 * a = 2 * (r * (b + c) + y + z) → 0 ≤ r * a - 2 * (b + c) := by
  sorry

theorem Strip.productExpansion :
    ∀ {R : Type} [inst : Lean.Grind.Field R] [Lean.Grind.IsCharP R 0] (n : Nat) (v w : R),
      have k := Strip.embed n;
      Strip.steps n v w = { c0 := 1, c1 := k * v, c2 := k * w + (k * v) ^ 2 / 2 + k * (k - 1) / 4 } := by
  sorry

theorem Strip.matching :
    ∀ {R : Type} [inst : Lean.Grind.Field R] [Lean.Grind.IsCharP R 0] (a c v w : R),
      a ^ 2 = c →
        2 * c ^ 2 - 4 * c + 1 = 0 →
          2 * a * v = -1 →
            4 * (1 - c) * w = 3 * c - 2 →
              2 * c - c ^ 2 = 1 / 2 ∧
                2 * a + 4 * c * v - 2 * a * c - 4 * c ^ 2 * v = 0 ∧
                  2 * a * v + 2 * c * (Strip.steps 2 v w).c2 - 6 * a * c * v - c ^ 2 * (Strip.steps 4 v w).c2 = 0 := by
  sorry

theorem Strip.exponent :
    ∀ {R : Type} [inst : Lean.Grind.Field R] [Lean.Grind.IsCharP R 0] (s c w : R),
      s ^ 2 = 2 → 2 * c = 2 - s → 4 * (1 - c) * w = 3 * c - 2 → -2 - (w - 1 / 4) = -1 - s / 4 := by
  sorry

theorem Strip.airy :
    ∀ {R : Type} [inst : Lean.Grind.Field R] [Lean.Grind.IsCharP R 0] (c a d w : R),
      2 * c ^ 2 - 4 * c + 1 = 0 →
        a ^ 2 = 2 * c ^ 2 →
          d ^ 2 = a ^ 2 * (1 - c) → 8 * d * w = 4 * c ^ 2 + 2 - 4 * c → (3 * w) ^ 2 / (3 / 2) ^ 3 = (2 - 2 * c) / 3 := by
  sorry

theorem Strip.terminal :
    ∀ {R : Type} [inst : Lean.Grind.Field R] [Lean.Grind.IsCharP R 0] (b c d e y z : R),
      y = 2 * c - d - e → z = b - 2 * c - d → y + z = b - 2 * d - e := by
  sorry

theorem Strip.sourceMass :
    ∀ {R : Type} [inst : Lean.Grind.Field R] [Lean.Grind.IsCharP R 0] (Q phi A Rsum : R),
      Q * (1 - A) = phi → Rsum = A * Q → Q = phi + Rsum := by
  sorry

end