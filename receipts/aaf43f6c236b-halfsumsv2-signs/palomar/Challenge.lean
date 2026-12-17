module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt aaf43f6c236b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Density72.u.length
--   Density72.z.length
--   Density72.xs.length
--   Density72.ys.length
--   Density72.pos
--   Density72.shift
--   Density72.u
--   Density72.z
--   Density72.reverseAt
--   Density72.p.length
--   Density72.q.length
--   Density72.fourier
--   Density72.p
--   Density72.q
--   Density72.p0
--   Density72.q0
--   Height73.diff
--   Height73.rows.all
--   Height73.limits
--   Height73.dominates
--   Height73.check
--   Local73.cycle
--   Local73.w
--   Local73.w.power
--   Local73.base
--   Local73.shifts
--   Local73.rowSum
--   Local73.list73
--   Local73.differences
--   Local73.ternary
--   Refined73.envelope
--   Refined73.v
--   Refined73.listBound
--   Refined73.slots

theorem Density72.signs :
    Density72.u.length = 33 ∧
      Density72.z.length = 34 ∧
        Density72.xs.length = 16 ∧
          Density72.ys.length = 16 ∧
            Density72.pos (Density72.shift 30 Density72.u) = true ∧
              Density72.pos (Density72.shift 16 Density72.z) = true ∧
                Density72.pos (Density72.shift 1 (Density72.reverseAt Density72.z 16).reverse) = true := by
  sorry

theorem Density72.transform :
    Density72.p.length = 66 ∧ Density72.q.length = 66 ∧ Density72.fourier Density72.p = Density72.q := by
  sorry

theorem Density72.ratio :
    0 < Density72.p0 ∧
      0 < Density72.q0 ∧ (30 * 106 * 1000) ^ 36 * Density72.p0 < (333 * 9541) ^ 36 * Density72.q0 := by
  sorry

theorem Height73.traceArithmetic :
    Height73.diff 1 0 = true ∧ Height73.diff 1 1 = true ∧ Height73.diff 2 1 = true := by
  sorry

theorem Height73.refined :
    (Height73.rows.all fun u => Height73.limits u u.reduced u.H' u.k' u.l') = true := by
  sorry

theorem Height73.uniform :
    Height73.rows.all Height73.dominates = true ∧
      Height73.check 1755 106 [(32, 2), (8, 1), (1, 1)] = true ∧ Height73.check 3510 129 [(64, 1), (4, 2), (1, 1)] = true := by
  sorry

theorem Height73.recover :
    ∀ (a b M : Int), 0 < M → -M < 2 * a → 2 * a < M → -M < 2 * b → 2 * b < M → M ∣ a - b → a = b := by
  sorry

theorem Local73.three :
    Local73.cycle 0 Local73.w := by
  sorry

theorem Local73.five :
    Local73.cycle Local73.w (Local73.w.power 5) := by
  sorry

theorem Local73.orientation :
    Local73.base = Local73.shifts := by
  sorry

theorem Local73.halfInverse :
    ∀ (g : Nat → Int),
      Local73.rowSum g Local73.list73 = 0 → ∀ (y : Int), 2 * y = Local73.rowSum g Local73.differences → y = 4 * g 0 := by
  sorry

theorem Local73.period :
    (List.map Local73.ternary (List.range 292)).Nodup ∧
      Local73.ternary 292 = 1 ∧ (List.map Local73.ternary [0, 73, 146, 219]).Perm [1, 138, 155, 292] := by
  sorry

theorem Refined73.smith :
    ∀ (w x y z : Nat),
      w + x + y + z = 72 →
        x + 2 * y + 3 * z = 108 →
          (w = 21 → z = 21 → x = 15 ∧ y = 15) ∧ (w = 20 → z = 21 → x = 17 ∧ y = 14) ∧ (w = 27 → z = 27 → x = 9 ∧ y = 9) := by
  sorry

theorem Refined73.balanced :
    Height73.rows.all (Refined73.envelope Refined73.v 1315) = true ∧
      Height73.check 1315 97 [(32, 2), (8, 1), (1, 1)] = true ∧ Height73.check 2630 119 [(64, 1), (4, 2), (1, 1)] = true := by
  sorry

theorem Refined73.unscaled :
    Height73.rows.all (Refined73.envelope (fun x => 0) 895) = true ∧
      Height73.check 895 85 [(32, 2), (8, 1), (1, 1)] = true ∧ Height73.check 7160 152 [(64, 1), (4, 2), (1, 1)] = true := by
  sorry

theorem Refined73.decoding :
    (List.map (fun i => i + 2) (List.range 72)).all Refined73.listBound = true ∧
      (List.map (fun i => Refined73.slots (i + 2)) (List.range 72)).prod = 48 ∧ 968 ^ 73 < 73 ^ 73 * (8 * 3 ^ 84) ^ 2 := by
  sorry

end