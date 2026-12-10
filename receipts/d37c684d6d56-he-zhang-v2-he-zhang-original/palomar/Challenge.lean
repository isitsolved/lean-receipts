module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d37c684d6d56; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HeZhang.FacialMap.GraphModel.RotationPlaneInput
--   HeZhang.FacialMap.GraphModel.completeForcingNumber
--   HeZhang.FacialMap.GraphModel.clarNumber
--   HeZhang.FacialMap.GraphModel.friesNumber
--   HeZhang.FacialMap.GraphModel.PlaneInput
--   HeZhang.FacialMap.GraphModel.toMap
--   HeZhang.FacialMap.Sphere.Edge
--   HeZhang.FacialMap.Sphere.left
--   HeZhang.FacialMap.Sphere.right
--   HeZhang.FacialMap.Sphere.Face
--   Coverage.Result
--   HeZhang.FacialMap.GraphModel.WalkPlaneInput
--   HeZhang.FacialMap.Sphere.selected
--   HeZhang.FacialMap.Sphere.Branch600.slots
--   HeZhang.FacialMap.Sphere.Branch600.saddles
--   HeZhang.FacialMap.Sphere.Branch600.fractionalPeaks

theorem HeZhang.FacialMap.GraphModel.RotationPlaneInput.he_zhang_original :
    ∀ {V : Type u_1} [inst : Fintype V]
      [inst_1 : DecidableEq V] {H : SimpleGraph V} [inst_2 : DecidableRel H.Adj]
      (P : HeZhang.FacialMap.GraphModel.RotationPlaneInput H),
      HeZhang.FacialMap.GraphModel.completeForcingNumber P.toPlaneInput =
        HeZhang.FacialMap.GraphModel.clarNumber P.toPlaneInput + HeZhang.FacialMap.GraphModel.friesNumber P.toPlaneInput := by
  sorry

theorem Coverage.paper_theorem_one :
    ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] {H : SimpleGraph V}
      [inst_2 : DecidableRel H.Adj] (P : HeZhang.FacialMap.GraphModel.PlaneInput H),
      let G := HeZhang.FacialMap.GraphModel.toMap P (Fintype.equivFin V);
      (∃ col,
          ∀ (e : HeZhang.FacialMap.Sphere.Edge G),
            col (HeZhang.FacialMap.Sphere.left G e) ≠ col (HeZhang.FacialMap.Sphere.right G e)) ∧
        ∀ (col : HeZhang.FacialMap.Sphere.Face G → ZMod 3),
          (∀ (e : HeZhang.FacialMap.Sphere.Edge G),
              col (HeZhang.FacialMap.Sphere.left G e) ≠ col (HeZhang.FacialMap.Sphere.right G e)) →
            ∃ A B C,
              (A ++ B ++ C).Perm G.faces ∧
                (∀ (f : HeZhang.FacialMap.Sphere.Face G),
                    (↑f ∈ A ↔ col f = 0) ∧ (↑f ∈ B ↔ col f = 1) ∧ (↑f ∈ C ↔ col f = 2)) ∧
                  Coverage.Result P (HeZhang.FacialMap.squares A) (HeZhang.FacialMap.squares B)
                    (HeZhang.FacialMap.squares C) := by
  sorry

theorem HeZhang.FacialMap.GraphModel.he_zhang_original :
    ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V]
      {H : SimpleGraph V} [inst_2 : DecidableRel H.Adj] (P : HeZhang.FacialMap.GraphModel.PlaneInput H),
      HeZhang.FacialMap.GraphModel.completeForcingNumber P =
        HeZhang.FacialMap.GraphModel.clarNumber P + HeZhang.FacialMap.GraphModel.friesNumber P := by
  sorry

theorem HeZhang.FacialMap.Sphere.he_zhang_all_classes :
    HeZhang.FacialMap.AllClasses := by
  sorry

theorem Ver6.explicit_formula :
    ∀ {n : ℕ} {G : HeZhang.FacialMap.Map n} {A B C : List (List (Fin n))},
      (A ++ B ++ C).Perm G.faces →
        HeZhang.FacialMap.CoversOnce A →
          HeZhang.FacialMap.CoversOnce B →
            HeZhang.FacialMap.CoversOnce C →
              B.length ≤ A.length →
                C.length ≤ B.length →
                  ∃ k,
                    HeZhang.FacialMap.leastSize (HeZhang.FacialMap.cfSize G) k ∧
                      k = 2 * A.length + B.length ∧
                        k + C.length = G.faces.length + A.length ∧
                          6 * k + 2 * HeZhang.FacialMap.squares C = 3 * n + 12 + 2 * HeZhang.FacialMap.squares A := by
  sorry

theorem HeZhang.FacialMap.GraphModel.WalkPlaneInput.he_zhang_original :
    ∀ {V : Type u_1} [inst : Fintype V]
      [inst_1 : DecidableEq V] {H : SimpleGraph V} [inst_2 : DecidableRel H.Adj]
      (P : HeZhang.FacialMap.GraphModel.WalkPlaneInput H),
      HeZhang.FacialMap.GraphModel.completeForcingNumber P.toPlaneInput =
        HeZhang.FacialMap.GraphModel.clarNumber P.toPlaneInput + HeZhang.FacialMap.GraphModel.friesNumber P.toPlaneInput := by
  sorry

theorem HeZhang.FacialMap.Sphere.Branch222.complete :
    ∀ {n : ℕ} {G : HeZhang.FacialMap.Map n} {A B C : List (List (Fin n))},
      (A ++ B ++ C).Perm G.faces →
        HeZhang.FacialMap.CoversOnce A →
          HeZhang.FacialMap.CoversOnce B →
            HeZhang.FacialMap.CoversOnce C →
              HeZhang.FacialMap.squares A = 2 →
                HeZhang.FacialMap.squares B = 2 →
                  HeZhang.FacialMap.squares C = 2 → HeZhang.FacialMap.cfSize G (2 * A.length + B.length) := by
  sorry

theorem HeZhang.FacialMap.Sphere.Branch330.complete :
    ∀ {n : ℕ} {G : HeZhang.FacialMap.Map n} {A B C : List (List (Fin n))},
      (A ++ B ++ C).Perm G.faces →
        HeZhang.FacialMap.CoversOnce A →
          HeZhang.FacialMap.CoversOnce B →
            HeZhang.FacialMap.CoversOnce C →
              HeZhang.FacialMap.squares A = 3 →
                HeZhang.FacialMap.squares B = 3 →
                  HeZhang.FacialMap.squares C = 0 → HeZhang.FacialMap.cfSize G (2 * A.length + B.length) := by
  sorry

theorem HeZhang.FacialMap.Sphere.Branch411.complete :
    ∀ {n : ℕ} {G : HeZhang.FacialMap.Map n} {A B C : List (List (Fin n))},
      (A ++ B ++ C).Perm G.faces →
        HeZhang.FacialMap.CoversOnce A →
          HeZhang.FacialMap.CoversOnce B →
            HeZhang.FacialMap.CoversOnce C →
              HeZhang.FacialMap.squares A = 4 →
                HeZhang.FacialMap.squares B = 1 →
                  HeZhang.FacialMap.squares C = 1 → HeZhang.FacialMap.cfSize G (2 * A.length + B.length) := by
  sorry

theorem HeZhang.FacialMap.Sphere.Branch600.complete :
    ∀ {n : ℕ} {G : HeZhang.FacialMap.Map n} {A B C : List (List (Fin n))},
      (A ++ B ++ C).Perm G.faces →
        HeZhang.FacialMap.CoversOnce A →
          HeZhang.FacialMap.CoversOnce B →
            HeZhang.FacialMap.CoversOnce C →
              HeZhang.FacialMap.squares A = 6 →
                HeZhang.FacialMap.squares B = 0 →
                  HeZhang.FacialMap.squares C = 0 → HeZhang.FacialMap.cfSize G (2 * A.length + B.length) := by
  sorry

theorem Ver6.unified_bound :
    ∀ {n : ℕ} {G : HeZhang.FacialMap.Map n} {A B C : List (List (Fin n))}
      (P : HeZhang.FacialMap.Bipartition G) (r : HeZhang.FacialMap.Sphere.Face G),
      (A ++ B ++ C).Perm G.faces →
        HeZhang.FacialMap.CoversOnce A →
          HeZhang.FacialMap.CoversOnce B →
            HeZhang.FacialMap.CoversOnce C →
              ↑r ∈ A →
                (↑r).length = 4 →
                  (Finset.filter (HeZhang.FacialMap.Sphere.selected P r) Finset.univ).card +
                        3 * HeZhang.FacialMap.Sphere.Branch600.slots P r 0 C =
                      3 * C.length ∧
                    3 * HeZhang.FacialMap.Sphere.Branch600.slots P r 0 C +
                          (HeZhang.FacialMap.Sphere.Branch600.saddles P r).card +
                        (HeZhang.FacialMap.Sphere.Branch600.fractionalPeaks P r).card ≤
                      HeZhang.FacialMap.squares C + 2 := by
  sorry

theorem Ver6.example17_left :
    HeZhang.FacialMap.leastSize (HeZhang.FacialMap.cfSize ExampleLeft.G) 15 ∧
      HeZhang.FacialMap.greatestSize (HeZhang.FacialMap.faceSize ExampleLeft.G true) 5 ∧
        HeZhang.FacialMap.greatestSize (HeZhang.FacialMap.faceSize ExampleLeft.G false) 10 := by
  sorry

theorem Ver6.example17_right :
    HeZhang.FacialMap.leastSize (HeZhang.FacialMap.cfSize ExampleRight.G) 16 ∧
      HeZhang.FacialMap.greatestSize (HeZhang.FacialMap.faceSize ExampleRight.G true) 6 ∧
        HeZhang.FacialMap.greatestSize (HeZhang.FacialMap.faceSize ExampleRight.G false) 10 := by
  sorry

end