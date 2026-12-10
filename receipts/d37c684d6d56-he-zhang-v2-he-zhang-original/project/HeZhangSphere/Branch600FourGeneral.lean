import HeZhangSphere.Branch600SwitchCut
import HeZhangSphere.FourProfile

namespace HeZhang.FacialMap.Sphere.Disk
open Fold Seam
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}

/-- Without adjacent squares, every bicolored four-edge cut has a shore of
at most four vertices. The descent may change the omitted color. -/
theorem bicolored_four_cap_of_separation (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (separate : ¬AdjacentSquares G)
    (R : Fin n → Bool) (four : boundaryLength (G := G) R = 4) (avoid : avoidsClass (G := G) R A) :
    (vertices R).card ≤ 4 ∨ (vertices (fun v => !R v)).card ≤ 4 := by
  classical
  by_contra! big
  have descend (m : Nat) : ∀ (A B C : List (List (Fin n))) (R : Fin n → Bool),
      (A ++ B ++ C).Perm G.faces → CoversOnce A → CoversOnce B → CoversOnce C →
      (vertices R).card = m → boundaryLength (G := G) R = 4 → avoidsClass (G := G) R A →
      4 < (vertices R).card → 4 < (vertices (fun v => !R v)).card → False := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A B C R part ac bc cc size four avoid big other
      have rotate (X Y Z : List (List (Fin n))) (p : (X ++ Y ++ Z).Perm G.faces) :
          (Z ++ X ++ Y).Perm G.faces := by
        simpa only [List.append_assoc] using
          (List.perm_append_comm (l₁ := Z) (l₂ := X ++ Y)).trans p
      have swap : (A ++ C ++ B).Perm G.faces := by
        have p : (A ++ C ++ B).Perm (A ++ B ++ C) := by
          simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := C) (l₂ := B)).append_left A
        exact p.trans part
      rcases opposing_or_peel four avoid part ac bc cc big other separate with
        (⟨_,thinC⟩ | ⟨_,thinB⟩) | ⟨T,next,new,large,far,less⟩
      · obtain ⟨T,next,new,large,less,sub⟩ := switch_thin_color four avoid part ac bc cc separate big thinC
        exact ih _ (less.trans_le size.le) C A B T (rotate A B C part) cc ac bc rfl next new
          large (other.trans_le (Finset.card_le_card sub))
      · obtain ⟨T,next,new,large,less,sub⟩ := switch_thin_color four avoid swap ac cc bc separate big thinB
        exact ih _ (less.trans_le size.le) B A C T (rotate A C B swap) bc ac cc rfl next new
          large (other.trans_le (Finset.card_le_card sub))
      · exact ih _ (less.trans_le size.le) A B C T part ac bc cc rfl next new large far
  exact descend _ A B C R part ac bc cc rfl four avoid big.1 big.2

/-- A nontrivial four-edge seam avoiding one of the face classes gives two
distinct square faces that share a vertex. -/
theorem adjacent_squares_of_four_seam (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {R : Fin n → Bool} (h : Branch600.FourSeam G A R) : AdjacentSquares G := by
  by_contra separate
  rcases bicolored_four_cap_of_separation part ac bc cc separate R h.four h.bc with small|small
  · exact (not_le_of_gt h.inside) small
  · exact (not_le_of_gt h.outside) small

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.bicolored_four_cap_of_separation
#print axioms HeZhang.FacialMap.Sphere.Disk.adjacent_squares_of_four_seam
