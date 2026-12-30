module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 49257b7abde0; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem EulerMinmod.five_cells :
    have add := fun a x y => (x.1 + a * y.1, x.2.1 + a * y.2.1, x.2.2 + a * y.2.2);
    have prim := fun x => (x.1, x.2.1 / x.1, (x.2.2 - x.2.1 ^ 2 / (2 * x.1)) / x.1 ^ 2);
    have cons := fun z => (z.1, z.1 * z.2.1, z.1 ^ 2 * z.2.2 + z.1 * z.2.1 ^ 2 / 2);
    have flux := fun z =>
      (z.1 * z.2.1, z.1 * z.2.1 ^ 2 + z.1 ^ 2 * z.2.2, z.2.1 * (2 * z.1 ^ 2 * z.2.2 + z.1 * z.2.1 ^ 2 / 2));
    have mm := fun a b => max 0 (min a b) + min 0 (max a b);
    have side := fun U i d =>
      have z := prim (U i);
      have x := add (-1) z (prim (U (i - 1)));
      have y := add (-1) (prim (U (i + 1))) z;
      add (d / 2) z (mm x.1 y.1, mm x.2.1 y.2.1, mm x.2.2 y.2.2);
    have speed := 2001 / 1000;
    have step := fun U i =>
      have f := fun j => flux (side U j 1);
      add (1 / (10 * speed)) (U i) (add (-1) (f (i - 1)) (f i));
    have X := fun i =>
      have r :=
        match ↑i with
        | 0 => 0
        | 1 => 16
        | 2 => 26
        | 3 => 43
        | x => 48;
      have v :=
        match ↑i with
        | 0 => 80
        | 1 => 64
        | 2 => 58
        | 3 => 43
        | x => 32;
      cons (1 + r / 80000, 1 + v / 80000, 1 / 2);
    have Y := step X;
    have Z := step Y;
    have W := fun i => prim (add (1 / 2) (X i) (add (-1) (Z i) (X i)));
    have pos := fun z => 0 < z.1 ∧ 0 < z.2.2;
    have right := fun z => pos z ∧ 0 < z.2.1 ∧ 2 * z.1 * z.2.2 < z.2.1 ^ 2;
    have good := fun U i =>
      have z := prim (U i);
      pos z ∧
        0 < z.2.1 ∧ z.2.1 < speed ∧ 2 * z.1 * z.2.2 ≤ (speed - z.2.1) ^ 2 ∧ right (side U i (-1)) ∧ right (side U i 1);
    have guard :=
      (prim (X 0)).2.1 + 1 = speed ∧
        (prim (X 0)).1 = 1 ∧
          (∀ (i : Fin 5), (prim (X i)).2.2 = 1 / 2 ∧ good X i ∧ good Y i ∧ pos (prim (Z i)) ∧ pos (W i)) ∧
            ∑ i, (prim (X i)).1 = ∑ i, (W i).1 ∧ 8 / 10 ^ 12 < ∑ i, (W i).1 * (1 - 2 * (W i).2.2);
    have entropy := fun z => -↑z.1 * Real.log ↑z.2.2;
    guard ∧ ∑ i, entropy (prim (X i)) + 8 / 10 ^ 12 < ∑ i, entropy (W i) := by
  sorry

end