import HeZhangSphere.Parallel330AdjacentRegularCount

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (P : Bipartition G) (o : Fin n) (white : P.part o = true)
variable {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
variable (si : i.val.length = 4) (sj : j.val.length = 4)

include white oi oj ij si sj in
theorem adjacent_regular_two_flats_size {a b : Face G} (ab : a ≠ b)
    (reg : ∀ g, faceDegree P o g ≤ 2)
    (holes : ∀ g, flatFace P o g ↔ g = a ∨ g = b) :
    (TriangleRoot.support P o).card + 2 = G.faces.length := by
  classical
  have tally := face_hole_tally P o white oi oj ij si sj
  have over : (Finset.univ.filter (fun g : Face G => 2 < faceDegree P o g)) = ∅ := by
    ext g
    simp [not_lt_of_ge (reg g)]
  let L := G.faces.filter (fun l => faceValue P o l == 0)
  have nd := (faces_nodup G).filter (fun l => faceValue P o l == 0)
  have ab' : a.val ≠ b.val := fun e => ab (Subtype.ext e)
  have perm : L.Perm [a.val,b.val] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp [ab'])).mpr
    intro l
    simp only [L,List.mem_filter,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨lm,lz⟩
      let g : Face G := ⟨l,List.mem_toFinset.mpr lm⟩
      exact ((holes g).mp ((flat_value P o white g).mpr lz)).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact ⟨List.mem_toFinset.mp a.property,(flat_value P o white a).mp ((holes a).mpr (.inl rfl))⟩
      · exact ⟨List.mem_toFinset.mp b.property,(flat_value P o white b).mp ((holes b).mpr (.inr rfl))⟩
  have two : faceHoles P o G.faces = 2 := by
    simpa [faceHoles,List.countP_eq_length_filter,L] using perm.length_eq
  rw [over,Finset.card_empty,two,add_zero] at tally
  omega

#print axioms adjacent_regular_two_flats_size
end HeZhang.FacialMap.Sphere.Branch330
