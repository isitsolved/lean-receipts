module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ff475213414f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SplitCells.err
--   BinaryPlane.Point
--   BinaryPlane.Line
--   BinaryPlane.points
--   BinaryPlane.incident
--   BinaryPlane.Point.a
--   BinaryPlane.dual
--   BinaryPlane.Line.affine
--   BinaryPlane.Point.b
--   BinaryPlane.shift
--   BinaryPlane.Line.side
--   BinaryPlane.Point.top
--   BinaryPlane.Line.base
--   BinaryPlane.sum
--   BinaryPlane.elts
--   BinaryPlane.lower

theorem SplitCells.firstCell :
    ∀ {X : Type u_1} {I : Type u_2} [inst : Zero X] [inst_1 : Sub X] (xs : List X),
      (∀ (x : X), x ∈ xs) →
        (∀ (x : X), x - x = 0) →
          ∀ (D : I → X → X),
            (∀ (i : I) (x y : X), D i (x - y) = D i x - D i y) →
              (∀ (i j : I) (x : X), D i (D j x) = D j (D i x)) →
                ∀ (Y : Nat → Type u_3) [inst_2 : (j : Nat) → Zero (Y j)] [inst_3 : (j : Nat) → Sub (Y j)],
                  (∀ (j : Nat) (y : Y j), y - 0 = y) →
                    ∀ (E : (j : Nat) → I → Y j → Y j),
                      (∀ (j : Nat) (i : I), E j i 0 = 0) →
                        ∀ (π : (j : Nat) → X → Y j),
                          (∀ (j : Nat) (x y : X), π j (x - y) = π j x - π j y) →
                            (∀ (j : Nat), π j 0 = 0) →
                              (∀ (j : Nat) (i : I) (x : X), π j (D i x) = E j i (π j x)) →
                                ∀ (res : (j : Nat) → Y (j + 1) → Y j),
                                  (∀ (j : Nat), res j 0 = 0) →
                                    (∀ (j : Nat) (i : I) (v : Y (j + 1)), res j (E (j + 1) i v) = E j i (res j v)) →
                                      (∀ (y : Y 0), ∃ x, π 0 x = y) →
                                        (∀ (j : Nat) (v : Y (j + 1)), res j v = 0 → ∃ x, π (j + 1) x = v) →
                                          ∀ (N : Nat) (v : Y N),
                                            v ≠ 0 → (∀ (i : I), E N i v = 0) → ∃ x, x ≠ 0 ∧ ∀ (i : I), D i x = 0 := by
  sorry

theorem SplitCells.transfer :
    ∀ {X : Type u_1} {I : Type u_2} {J : Type u_3} [inst : Zero X] [inst_1 : Sub X] (xs : List X),
      (∀ (x : X), x ∈ xs) →
        (∀ (a b : X), a - b = 0 ↔ a = b) →
          (∀ (a b : X), a - b = b - a) →
            (∀ (a b c d : X), a - b - (c - d) = a - c - (b - d)) →
              ∀ (A : J → JointLift.EndSub X),
                (∀ (i j : J) (x : X), (A i).act ((A j).act x) = (A j).act ((A i).act x)) →
                  ∀ (a b s : I → J) (Y : Nat → Type u_4) [inst_2 : (j : Nat) → Zero (Y j)] [inst_3 : (j : Nat) → Sub (Y j)],
                    (∀ (j : Nat) (y : Y j), y - 0 = y) →
                      ∀ (E : (j : Nat) → I × Bool → Y j → Y j),
                        (∀ (j : Nat) (i : I × Bool), E j i 0 = 0) →
                          ∀ (π : (j : Nat) → X → Y j),
                            (∀ (j : Nat) (x y : X), π j (x - y) = π j x - π j y) →
                              (∀ (j : Nat), π j 0 = 0) →
                                (∀ (j : Nat) (i : I × Bool) (x : X), π j (SplitCells.err A a b s i x) = E j i (π j x)) →
                                  ∀ (res : (j : Nat) → Y (j + 1) → Y j),
                                    (∀ (j : Nat), res j 0 = 0) →
                                      (∀ (j : Nat) (i : I × Bool) (v : Y (j + 1)),
                                          res j (E (j + 1) i v) = E j i (res j v)) →
                                        (∀ (y : Y 0), ∃ x, π 0 x = y) →
                                          (∀ (j : Nat) (v : Y (j + 1)), res j v = 0 → ∃ x, π (j + 1) x = v) →
                                            ∀ (N : Nat) (v : Y N),
                                              v ≠ 0 →
                                                (∀ (i : I × Bool), E N i v = 0) →
                                                  ∃ x, x ≠ 0 ∧ ∀ (i : I), (A (a i)).act x = (A (s i)).act x := by
  sorry

theorem RepeatedFlag.flag :
    ∀ {X : Type u_1} {I : Type u_2} {K : Type u_3} [inst : Zero X] [inst_1 : Zero K] [inst_2 : Add X]
      (mul : K → X → X) (D E : I → X → X) (F : I),
      (∀ (i : I), D i 0 = 0) →
        (∀ (x : X), mul 0 x = 0) →
          (∀ (i : I) (a b : K) (x y : X), D i (mul a x + mul b y) = mul a (D i x) + mul b (D i y)) →
            (∀ (a b : K), mul a 0 + mul b 0 = 0) →
              ∀ (P : X → Prop),
                (∀ (x : X), P x ↔ D F (D F x) = 0) →
                  (∃ x, P x ∧ x ≠ 0) →
                    (∀ (x y : X), P x → P y → x ≠ 0 → (¬∃ a, y = mul a x) → ∀ (z : X), P z → ∃ a b, z = mul a x + mul b y) →
                      (∀ (x : X), P x → ∃ y, E F y = x) →
                        (∀ (i j k : I) (x : X), D i (D j (E k x)) = 0) →
                          (∀ (i : I) (x : X), P (E i x)) ∧
                            ∃ x, P x ∧ x ≠ 0 ∧ (∀ (i : I), D i x = 0) ∧ ∀ (j : I) (y : X), P y → ∃ a, D j y = mul a x := by
  sorry

theorem BinaryPlane.coords :
    ∀ (p : BinaryPlane.Point) (l : BinaryPlane.Line),
      p ∈ BinaryPlane.points l ↔ BinaryPlane.incident p l := by
  sorry

theorem BinaryPlane.nine :
    ∀ (l : BinaryPlane.Line), (BinaryPlane.points l).length = 9 ∧ (BinaryPlane.points l).Nodup := by
  sorry

theorem BinaryPlane.horizontal :
    ∀ {V : Type u_1} [inst : Zero V] [inst_1 : Add V],
      (∀ (x : V), x + 0 = x) →
        (∀ (x y : V), x + (x + y) = y) →
          ∀ (f : BinaryPlane.Point → V),
            (∀ (x y : Fano8.F), f (BinaryPlane.Point.a (x + 1) y) = f (BinaryPlane.Point.a x y)) →
              ∀ (u : Fano8.F), BinaryPlane.dual f (BinaryPlane.Line.affine u 0) = f (BinaryPlane.Point.b 0) := by
  sorry

theorem BinaryPlane.transform :
    ∀ {V : Type u_1} [inst : Zero V] [inst_1 : Add V],
      (∀ (x : V), x + 0 = x) →
        (∀ (x : V), x + x = 0) →
          ∀ (f : BinaryPlane.Point → V),
            (∀ (x y z : Fano8.F), f (BinaryPlane.Point.a x (y + z)) = f (BinaryPlane.Point.a x y)) →
              (∀ (u v : Fano8.F),
                  BinaryPlane.dual f (BinaryPlane.Line.affine u v) = f (BinaryPlane.Point.b v) + BinaryPlane.shift f) ∧
                (∀ (u : Fano8.F), BinaryPlane.dual f (BinaryPlane.Line.side u) = f BinaryPlane.Point.top) ∧
                  BinaryPlane.dual f BinaryPlane.Line.base =
                    f BinaryPlane.Point.top + BinaryPlane.sum (fun y => f (BinaryPlane.Point.b y)) BinaryPlane.elts := by
  sorry

theorem BinaryPlane.collisions :
    ∀ (m : Fin 3) (side base block : Bool),
      have e := 2 ^ ↑m;
      have n := 8 / e;
      have shared := e * (n * (n - 1) / 2);
      have cost :=
        ((shared + if side = base then n else 0) + if side = block then e * n else 0) + if base = block then 1 else 0;
      BinaryPlane.lower (↑m) 1 ≤ cost ∧ (side = base → BinaryPlane.lower (↑m) 2 ≤ cost) := by
  sorry

theorem BinaryPlane.values :
    [BinaryPlane.lower 0 1, BinaryPlane.lower 1 1, BinaryPlane.lower 2 1, BinaryPlane.lower 0 2,
        BinaryPlane.lower 1 2, BinaryPlane.lower 2 2] =
      [29, 13, 5, 36, 16, 6] := by
  sorry

end