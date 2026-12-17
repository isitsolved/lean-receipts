module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d0cf615742c7; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   JointLift.EndSub
--   JointLift.copies
--   Quadratic.Group
--   Quadratic.Action
--   Quadratic.Rep
--   Quadratic.Intertwines
--   Quadratic.Central
--   Quadratic.product
--   Quadratic.pair
--   Quadratic.Fr
--   Quadratic.sym

theorem JointLift.joint :
    ∀ {X : Type u_1} {Y : Type u_2} {I : Type u_3} [inst : Zero X] [inst_1 : Sub X] [inst_2 : Zero Y]
      [inst_3 : Sub Y] (xs : List X),
      (∀ (x : X), x ∈ xs) →
        (∀ (x : X), x - x = 0) →
          (∀ (y : Y), y - 0 = y) →
            ∀ (D : I → X → X),
              (∀ (i : I) (x y : X), D i (x - y) = D i x - D i y) →
                (∀ (i j : I) (x : X), D i (D j x) = D j (D i x)) →
                  ∀ (π : X → Y),
                    (∀ (x y : X), π (x - y) = π x - π y) →
                      π 0 = 0 →
                        ∀ (v : Y),
                          v ≠ 0 →
                            (∃ x, π x = v) →
                              (∀ (i : I) (x : X), π x = v ∨ π x = 0 → π (D i x) = 0) → ∃ y, y ≠ 0 ∧ ∀ (i : I), D i y = 0 := by
  sorry

theorem JointLift.descend_copies :
    ∀ {X : Type u_1} {Y : Type u_2} {I : Type u_3} {J : Type u_4} [inst : Zero X]
      [inst_1 : Sub X] [inst_2 : Zero Y] [inst_3 : Sub Y] (xs : List (J → X)),
      (∀ (x : J → X), x ∈ xs) →
        (∀ (a b : X), a - b = 0 ↔ a = b) →
          (∀ (a b c d : X), a - b - (c - d) = a - c - (b - d)) →
            (∀ (y : Y), y - y = 0) →
              (∀ (y : Y), y - 0 = y) →
                ∀ (T S : I → JointLift.EndSub X) (A B : I → JointLift.EndSub Y),
                  (∀ (i j : I) (x : X), (T i).act ((T j).act x) = (T j).act ((T i).act x)) →
                    (∀ (i j : I) (x : X), (T i).act ((S j).act x) = (S j).act ((T i).act x)) →
                      (∀ (i j : I) (x : X), (S i).act ((S j).act x) = (S j).act ((S i).act x)) →
                        ∀ (π : (J → X) → Y),
                          (∀ (x y : J → X), π (x - y) = π x - π y) →
                            π 0 = 0 →
                              (∀ (i : I) (x : J → X), π (JointLift.copies (T i) x) = (A i).act (π x)) →
                                (∀ (i : I) (x : J → X), π (JointLift.copies (S i) x) = (B i).act (π x)) →
                                  ∀ (v : Y),
                                    v ≠ 0 →
                                      (∃ x, π x = v) →
                                        (∀ (i : I), (A i).act v = (B i).act v) →
                                          ∃ x, x ≠ 0 ∧ ∀ (i : I), (T i).act x = (S i).act x := by
  sorry

theorem JointLift.isolated_lift :
    ∀ {X : Type u_1} {Y : Type u_2} {I : Type u_3} {J : Type u_4} {F : Type u_5} [inst : Zero X]
      [inst_1 : Sub X] [inst_2 : Zero Y] [inst_3 : Sub Y] (xs : List (J → X)),
      (∀ (x : J → X), x ∈ xs) →
        (∀ (a b : X), a - b = 0 ↔ a = b) →
          (∀ (a b c d : X), a - b - (c - d) = a - c - (b - d)) →
            (∀ (y : Y), y - y = 0) →
              (∀ (y : Y), y - 0 = y) →
                ∀ (T : I → JointLift.EndSub X) (A : I → JointLift.EndSub Y) (S : F → JointLift.EndSub X)
                  (B : F → JointLift.EndSub Y),
                  (∀ (i j : I) (x : X), (T i).act ((T j).act x) = (T j).act ((T i).act x)) →
                    (∀ (i : I) (a : F) (x : X), (T i).act ((S a).act x) = (S a).act ((T i).act x)) →
                      (∀ (a b : F) (x : X), (S a).act ((S b).act x) = (S b).act ((S a).act x)) →
                        ∀ (π : (J → X) → Y),
                          (∀ (x y : J → X), π (x - y) = π x - π y) →
                            π 0 = 0 →
                              (∀ (i : I) (x : J → X), π (JointLift.copies (T i) x) = (A i).act (π x)) →
                                (∀ (a : F) (x : J → X), π (JointLift.copies (S a) x) = (B a).act (π x)) →
                                  ∀ (v : Y),
                                    v ≠ 0 →
                                      (∃ x, π x = v) →
                                        ∀ (D : Y → Y),
                                          D v = 0 →
                                            (∀ (y : Y), D y = 0 → ∃ a, y = (B a).act v) →
                                              (∀ (i : I) (y : Y), D ((A i).act y) = (A i).act (D y)) →
                                                ∃ e x,
                                                  x ≠ 0 ∧
                                                    (∀ (i : I), (A i).act v = (B (e i)).act v) ∧
                                                      ∀ (i : I), (T i).act x = (S (e i)).act x := by
  sorry

theorem JointLift.simultaneous :
    ∀ {X : Type u_1} {I : Type u_2} [inst : Zero X] [inst_1 : Sub X] (xs : List X),
      (∀ (x : X), x ∈ xs) →
        (∀ (a b : X), a - b = 0 ↔ a = b) →
          (∀ (a b : X), a - b = b - a) →
            (∀ (a b c d : X), a - b - (c - d) = a - c - (b - d)) →
              ∀ (T S : I → JointLift.EndSub X),
                (∀ (i j : I) (x : X), (T i).act ((T j).act x) = (T j).act ((T i).act x)) →
                  (∀ (i j : I) (x : X), (T i).act ((S j).act x) = (S j).act ((T i).act x)) →
                    (∀ (i j : I) (x : X), (S i).act ((S j).act x) = (S j).act ((S i).act x)) →
                      (∀ (l : List I),
                          ∃ x,
                            x ≠ 0 ∧
                              ∀ (i : I),
                                i ∈ l →
                                  (T i).act x = (S i).act x ∨
                                    ∃ U, (T i).act x = U.act x ∧ (T i).act (U.act x) = (S i).act ((S i).act x)) →
                        ∃ y, y ≠ 0 ∧ ∀ (i : I), (T i).act y = (S i).act y := by
  sorry

theorem Quadratic.fixed_extension :
    ∀ {H : Type u_1} {B : Type u_2} [inst : Quadratic.Group H] [inst_1 : Quadratic.Group B]
      (a : Quadratic.Action H) (r : Quadratic.Rep H B) (t : B),
      Quadratic.Intertwines a r t →
        (∀ (z : B), (∀ (h : H), z * r.r h = r.r h * z) → Quadratic.Central z) →
          (∀ (z : B), Quadratic.Central z → ∃ d, Quadratic.Central d ∧ d * d * z = 1) →
            ∃ f,
              (∀ (h : H), f (h, false) = r.r h) ∧
                f (1, false) = 1 ∧ ∀ (x y : H × Bool), f (Quadratic.product a x y) = f x * f y := by
  sorry

theorem Quadratic.pair_mul :
    ∀ {H : Type u_1} {B : Type u_2} [inst : Quadratic.Group H] [inst_1 : Quadratic.Group B]
      {V : Type u_3} (a : Quadratic.Action H) (r : Quadratic.Rep H B) (act : B → V → V),
      (∀ (b c : B) (v : V), act (b * c) v = act b (act c v)) →
        ∀ (x y : H × Bool) (v : V × V),
          Quadratic.pair a r act (Quadratic.product a x y) v = Quadratic.pair a r act x (Quadratic.pair a r act y v) := by
  sorry

theorem Quadratic.split :
    ∀ {F : Type u_1} [inst : Add F] [inst_1 : Mul F] [inst_2 : Zero F] (x y a : F),
      (∀ (r s : F), r + s = 0 → r = s) → x + y = 0 → x * y = a → Quadratic.Fr x = a ∧ Quadratic.Fr y = a := by
  sorry

theorem Quadratic.inert :
    ∀ {F : Type u_1} [inst : Add F] [inst_1 : Mul F] (x y z a b c : F),
      (∀ (r s : F), Quadratic.Fr (r + s) = Quadratic.Fr r + Quadratic.Fr s) →
        (∀ (r s : F), Quadratic.Fr (r * s) = Quadratic.Fr r * Quadratic.Fr s) →
          (∀ (r s : F), Quadratic.Fr r = Quadratic.Fr s → r = s) →
            Quadratic.sym (Quadratic.Fr x) (Quadratic.Fr y) (Quadratic.Fr z) =
                (Quadratic.Fr a, Quadratic.Fr b, Quadratic.Fr c) →
              Quadratic.sym x y z = (a, b, c) := by
  sorry

end