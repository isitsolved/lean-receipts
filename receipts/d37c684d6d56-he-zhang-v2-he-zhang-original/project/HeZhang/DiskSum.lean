import HeZhang.Counts

namespace HeZhang.DiskSum

/-- Each oriented face contributes its sign once at each of its three edges. -/
def faceIncidences : List Int → List Int
  | [] => []
  | s :: ss => s :: s :: s :: faceIncidences ss

/-- The two sides of an interior edge have opposite signs. -/
def interiorIncidences : List Int → List Int
  | [] => []
  | s :: ss => s :: (-s) :: interiorIncidences ss

/-- Discrete cancellation on an oriented triangulated disk. The permutation
encodes the incidence decomposition. Each of the n boundary incidences is +1. -/
theorem three_face_sum_eq_boundary (faces interiors : List Int) (n : Nat)
    (incidence : (faceIncidences faces).Perm (interiorIncidences interiors ++ List.replicate n 1)) :
    3 * faces.sum = (n : Int) := by
  have triple : (faceIncidences faces).sum = 3 * faces.sum := by
    clear incidence
    induction faces with
    | nil => rfl
    | cons s ss ih => simp only [faceIncidences, List.sum_cons]; omega
  have cancel : (interiorIncidences interiors).sum = 0 := by
    clear incidence
    induction interiors with
    | nil => rfl
    | cons s ss ih => simp [interiorIncidences, ih] <;> omega
  have boundary : (List.replicate n (1 : Int)).sum = (n : Int) := by
    clear incidence
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih, Int.add_comm]
  have append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Int.add_assoc]
  rw [← triple, perm_sum_int incidence, append, cancel, boundary, Int.zero_add]

/-- If external pure faces contribute a correction whose triple is strictly
greater than minus the boundary length, the full pure-face sum stays positive. -/
theorem corrected_sum_pos (faces interiors : List Int) (n : Nat) (correction : Int)
    (incidence : (faceIncidences faces).Perm (interiorIncidences interiors ++ List.replicate n 1))
    (loss : -(n : Int) < 3 * correction) : 0 < faces.sum + correction := by
  have h := three_face_sum_eq_boundary faces interiors n incidence
  omega

end HeZhang.DiskSum

#print axioms HeZhang.DiskSum.three_face_sum_eq_boundary
#print axioms HeZhang.DiskSum.corrected_sum_pos
