import HeZhangSphere.Branch600FourGeneral

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}

private theorem square_of_small_nonempty {R : Fin n → Bool} (nonempty : ∃ v, R v = true)
    (avoid : avoidsClass (G := G) R A) (ac : CoversOnce A)
    (part : (A ++ B ++ C).Perm G.faces) (small : (vertices R).card ≤ 4) :
    ∃ q : Face G, q.val ∈ A ∧ q.val.length = 4 ∧ vertices R = q.val.toFinset := by
  obtain ⟨v,rv⟩ := nonempty
  obtain ⟨q,qa,qv⟩ := class_owner part ac v
  have all (x) (xq : x ∈ q.val) := (pure_same (avoided_pure avoid qa) xq qv).trans rv
  have sub : q.val.toFinset ⊆ vertices R := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,all x (List.mem_toFinset.mp hx)⟩
  obtain ⟨nd,len⟩ := G.facial _ (List.mem_toFinset.mp q.property)
  have card := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd] at card
  have sq : q.val.length = 4 := by omega
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [List.toFinset_card_of_nodup nd,sq]; exact small)
  exact ⟨q,qa,sq,eq.symm⟩

/-- If square faces are pairwise separated, the smaller side of a
bicolored four-cut is the boundary of a square in the omitted color. -/
theorem square_cap_of_bicolored_four (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (separate : ¬AdjacentSquares G)
    (R : Fin n → Bool) (four : boundaryLength (G := G) R = 4) (avoid : avoidsClass (G := G) R A) :
    ∃ q : Face G, q.val ∈ A ∧ q.val.length = 4 ∧
      (vertices R = q.val.toFinset ∨ vertices (fun v => !R v) = q.val.toFinset) := by
  have existsIn (S : Fin n → Bool) (w : boundaryLength (G := G) S = 4) :
      ∃ v, S v = true := by
    obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (crossings (G := G) S).card by
      change 0 < boundaryLength (G := G) S
      omega)
    exact ⟨_,(mem_crossings.mp hd).1⟩
  rcases bicolored_four_cap_of_separation part ac bc cc separate R four avoid with small|small
  · obtain ⟨q,qa,sq,eq⟩ := square_of_small_nonempty (existsIn R four) avoid ac part small
    exact ⟨q,qa,sq,.inl eq⟩
  · obtain ⟨q,qa,sq,eq⟩ := square_of_small_nonempty
      (existsIn _ ((reverse_boundary R).trans four)) (reverse_avoids avoid) ac part small
    exact ⟨q,qa,sq,.inr eq⟩

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.square_cap_of_bicolored_four
