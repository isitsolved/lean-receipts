module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5b98075d76b2; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   LS.Facts
--   LS.choose
--   LS.sumTo
--   LS.total
--   LS.HLS
--   LS.VFacts
--   LS.get
--   LS.strip
--   LS.chk
--   LS.seqs
--   LS.ciHF
--   LS.boundB
--   LS.mcPossible
--   LS.cOf
--   LS.digitSum

theorem LS.main34 :
    ∀ {P : Nat → List Nat → Prop},
      LS.Facts 4 P →
        ∀ {a : List Nat},
          P 3 a →
            ∀ {r : Nat},
              3 ≤ r → r ≤ LS.choose (3 + 4) 4 → LS.sumTo a 4 ≤ LS.choose (3 + 4) 4 - r → LS.total a ≤ LS.HLS 3 4 r := by
  sorry

theorem LS.main33 :
    ∀ {P : Nat → List Nat → Prop},
      LS.Facts 3 P →
        ∀ {a : List Nat},
          P 3 a →
            ∀ {r : Nat},
              3 ≤ r → r ≤ LS.choose (3 + 3) 3 → LS.sumTo a 3 ≤ LS.choose (3 + 3) 3 - r → LS.total a ≤ LS.HLS 3 3 r := by
  sorry

theorem LS.main42 :
    ∀ {P : Nat → List Nat → Prop},
      LS.Facts 2 P →
        ∀ {a : List Nat},
          P 4 a →
            ∀ {r : Nat},
              4 ≤ r → r ≤ LS.choose (4 + 2) 2 → LS.sumTo a 2 ≤ LS.choose (4 + 2) 2 - r → LS.total a ≤ LS.HLS 4 2 r := by
  sorry

theorem LS.main52 :
    ∀ {P : Nat → List Nat → Prop},
      LS.Facts 2 P →
        LS.VFacts P →
          ∀ {a : List Nat},
            P 5 a →
              ∀ {r : Nat},
                5 ≤ r → r ≤ LS.choose (5 + 2) 2 → LS.sumTo a 2 ≤ LS.choose (5 + 2) 2 - r → LS.total a ≤ LS.HLS 5 2 r := by
  sorry

theorem LS.chk_of_P :
    ∀ {d : Nat} {P : Nat → List Nat → Prop},
      LS.Facts d P →
        ∀ {extra : Nat → List Nat → Bool},
          (∀ {m : Nat} {a : List Nat}, P m a → LS.get a 1 = m → extra m (LS.strip a) = true) →
            ∀ (fuel : Nat) (full : Bool) (m : Nat) (a : List Nat), P m a → LS.chk extra d fuel full m a = true := by
  sorry

theorem LS.bound_of_cert :
    ∀ {d : Nat} {P : Nat → List Nat → Prop},
      LS.Facts d P →
        ∀ {extra : Nat → List Nat → Bool},
          (∀ {m : Nat} {a : List Nat}, P m a → LS.get a 1 = m → extra m (LS.strip a) = true) →
            ∀ {m fuel : Nat},
              ((LS.seqs d m (LS.ciHF (List.replicate m d))).all fun a =>
                    !LS.chk extra d (fuel + 1) true m a || LS.boundB m d a) =
                  true →
                ∀ {a : List Nat}, P m a → LS.boundB m d a = true := by
  sorry

theorem LS.bound_of_cert_mc :
    ∀ {d : Nat} {P : Nat → List Nat → Prop},
      LS.Facts d P →
        ∀ {extra : Nat → List Nat → Bool},
          (∀ {m : Nat} {a : List Nat}, P m a → LS.get a 1 = m → extra m (LS.strip a) = true) →
            ∀ {m fuel : Nat},
              ((LS.seqs d m (LS.ciHF (List.replicate m d))).all fun a =>
                    !LS.chk extra d (fuel + 1) true m a || LS.boundB m d a || !LS.mcPossible m d a) =
                  true →
                (∀ (L : Nat), L ≤ d ^ m → LS.cOf m d L ≤ L) →
                  (∀ (L : Nat),
                      1 ≤ L →
                        L ≤ d ^ m →
                          LS.cOf m d L ≤ LS.cOf m d (L - 1) + 1 ∧
                            (LS.cOf m d L = LS.cOf m d (L - 1) + 1 →
                              (decide (d ^ m ≤ L - 1) || decide (LS.digitSum d (L - 1) ≤ d)) = true)) →
                    ∀ {a : List Nat}, P m a → LS.boundB m d a = true := by
  sorry

end