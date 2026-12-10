import HeZhangSphere.SeamForcing

namespace HeZhang.FacialMap.Sphere.Seam
variable {n : Nat} {G : Map n}

/-- All maps with a vertex incident only to squares, including the closed
single belt, have a complete forcing set with exactly one edge per face
on average. No tube decomposition or matching is required as input. -/
theorem complete_of_square_cap (o : Fin n) (sq : ∀ f : Face G, o ∈ f.val → f.val.length = 4) :
    cfSize G G.faces.length := by
  classical
  obtain ⟨P⟩ := bipartition G
  let R (v : Fin n) := decide (v ≠ o)
  have cap : squareCap G R := ⟨o,by simp [R],sq⟩
  obtain ⟨U,_,_,size,force⟩ := shore_from_collar P R (singleton_boundary o) (Or.inr cap)
  have vr : vertices R = Finset.univ.erase o := by ext v; simp [vertices,R]
  rw [vr,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at size
  have order := G.order
  have sphere := G.sphere
  have darts := dart_count G
  have budget : U.card = G.faces.length := by omega
  refine ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
    by simpa [primalEdges] using budget,?_,?_⟩
  · intro e he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    exact ⟨v.property,adjacent G v.val⟩
  · intro M N agree v
    have same : respects U M N := by
      intro u mem
      exact (agree u (List.mem_map.mpr ⟨undirected (dartOf G (M.adjacent u)),by simpa using mem,edge_pair _⟩)).symm
    by_cases eq : v = o
    · subst v
      have ne : M.mate o ≠ o := fun h => (G.simple o).2 (by simpa [h] using M.adjacent o)
      have h := force M N same _ (show R (M.mate o) = true by simp [R,ne])
      rw [M.invol] at h
      exact (congrArg N.mate h).trans (N.invol (M.mate o))
    · exact (force M N same v (by simp [R,eq])).symm

theorem original_extrema_of_square_cap (o : Fin n)
    (sq : ∀ f : Face G, o ∈ f.val → f.val.length = 4) :
    ∃ cf clar fries, leastSize (cfSize G) cf ∧ greatestSize (faceSize G true) clar ∧
      greatestSize (faceSize G false) fries ∧ cf = clar + fries :=
  original_extrema_of_face_budget (complete_of_square_cap o sq)

end HeZhang.FacialMap.Sphere.Seam
#print axioms HeZhang.FacialMap.Sphere.Seam.original_extrema_of_square_cap
