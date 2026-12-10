import HeZhangSphere.CircuitCut

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

private theorem bool_sides {e : Edge G} {R : Fin n → Bool} (he : e ∈ Seam.gateEdges G R) (v : Bool) :
    (R (src G e) = v ∨ R (dst G e) = v) := by
  have ne := (Seam.gateEdges_iff _).mp he
  cases u : R (src G e) <;> cases w : R (dst G e) <;> cases v <;> simp_all

/-- Any nonfacial dual triangle yields an actual nontrivial primal
three-edge cut. No disk, separating curve, or assumed Jordan property
appears in the statement. -/
theorem three_cut_of_nonfacial_triangle {a b c : Face G}
    (ab : Adjacent a b) (bc : Adjacent b c) (ca : Adjacent c a)
    (neAB : a ≠ b) (neBC : b ≠ c) (neCA : c ≠ a)
    (empty : ¬∃ x, x ∈ a.val ∧ x ∈ b.val ∧ x ∈ c.val) :
    ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧ largeShore R ∧ largeShore (fun x => !R x) := by
  classical
  obtain ⟨e,j⟩ := join_of_adj ab
  obtain ⟨f,k⟩ := join_of_adj bc
  obtain ⟨g,l⟩ := join_of_adj ca
  have es := joins_sides j
  have fs := joins_sides k
  have gs := joins_sides l
  have ef : e ≠ f := by
    intro eq
    have m : a ∈ sides f := eq ▸ (by simp [es] : a ∈ sides e)
    simp [fs,neAB,Ne.symm neCA] at m
  have eg : e ≠ g := by
    intro eq
    have m : b ∈ sides g := eq ▸ (by simp [es] : b ∈ sides e)
    simp [gs,neBC,Ne.symm neAB] at m
  have fg : f ≠ g := by
    intro eq
    have m : b ∈ sides g := eq ▸ (by simp [fs] : b ∈ sides f)
    simp [gs,neBC,Ne.symm neAB] at m
  have walk : DualWalk a a [e,f,g] := .cons j (.cons k (.cons l (.nil _)))
  obtain ⟨R,h⟩ := cut_of_dual_circuit walk (by simp [ef,eg,fg])
  have h' : Seam.gateEdges G R = {e,f,g} := by simpa using h
  have three : boundaryLength (G := G) R = 3 := by rw [← Seam.gateEdges_card_eq,h']; simp [ef,eg,fg]
  have big (v : Bool) : ∃ u w, R u = v ∧ R w = v ∧ u ≠ w := by
    by_contra no
    have gateE : e ∈ Seam.gateEdges G R := by simp [h']
    have gateF : f ∈ Seam.gateEdges G R := by simp [h']
    have nonempty : ∃ u, R u = v := (bool_sides gateE v).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
    obtain ⟨u,ru⟩ := nonempty
    have all {w} (rw' : R w = v) : w = u := Classical.byContradiction (fun ne => no ⟨w,u,rw',ru,ne⟩)
    have inc {d : Edge G} (hd : d ∈ Seam.gateEdges G R) : atVertex u d :=
      (bool_sides hd v).imp all all
    have owner {d : Edge G} (hd : d ∈ Seam.gateEdges G R) {q : Face G} (hq : q ∈ sides d) : u ∈ q.val := by
      rcases inc hd with i|i
      · exact i ▸ (side_contains hq).1
      · exact i ▸ (side_contains hq).2
    exact empty ⟨u,owner gateE (by simp [es]),owner gateE (by simp [es]),owner gateF (by simp [fs])⟩
  obtain ⟨u,w,ru,rw',uw⟩ := big false
  exact ⟨R,three,big true,⟨u,w,by simp [ru],by simp [rw'],uw⟩⟩

theorem original_extrema_of_nonfacial_triangle {a b c : Face G} (ab : Adjacent a b) (bc : Adjacent b c)
    (ca : Adjacent c a) (neAB : a ≠ b) (neBC : b ≠ c) (neCA : c ≠ a)
    (empty : ¬∃ x, x ∈ a.val ∧ x ∈ b.val ∧ x ∈ c.val) :
    ∃ cf clar fries, leastSize (cfSize G) cf ∧ greatestSize (faceSize G true) clar ∧
      greatestSize (faceSize G false) fries ∧ cf = clar + fries := by
  obtain ⟨R,h,p,q⟩ := three_cut_of_nonfacial_triangle ab bc ca neAB neBC neCA empty
  exact Seam.original_extrema_of_three_cut R h p q

/-- A nontrivial three-edge cut gives a forcing set with one edge per
face. The exact lower bound therefore rules it out in positive width. -/
theorem no_three_cut_of_width {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bcv : CoversOnce B) (cc : CoversOnce C)
    (gap : C.length < A.length) (R : Fin n → Bool) (h : boundaryLength (G := G) R = 3) :
    ¬(largeShore R ∧ largeShore (fun v => !R v)) := by
  rintro ⟨p,q⟩
  obtain ⟨P⟩ := bipartition G
  have impossible := forcing_budget_lower part ac bcv cc (Seam.complete_of_three_cut P R h p q)
  have len := part.length_eq
  simp only [List.length_append] at len; omega

theorem triangles_facial_of_width {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bcv : CoversOnce B) (cc : CoversOnce C)
    (gap : C.length < A.length) {a b c : Face G} (ab : Adjacent a b) (bc : Adjacent b c)
    (ca : Adjacent c a) (neAB : a ≠ b) (neBC : b ≠ c) (neCA : c ≠ a) :
    ∃ x, x ∈ a.val ∧ x ∈ b.val ∧ x ∈ c.val := by
  by_contra empty
  obtain ⟨R,h,p,q⟩ := three_cut_of_nonfacial_triangle ab bc ca neAB neBC neCA empty
  exact no_three_cut_of_width part ac bcv cc gap R h ⟨p,q⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.original_extrema_of_nonfacial_triangle
#print axioms HeZhang.FacialMap.Sphere.triangles_facial_of_width
#print axioms HeZhang.FacialMap.Sphere.no_three_cut_of_width
