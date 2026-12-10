import HeZhangSphere.DualSimple

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

/-- The endpoints in the dual, without a choice of orientation. -/
def sides (e : Edge G) := ({left G e,right G e} : Finset (Face G))

theorem sides_injective : Function.Injective (sides (G := G)) := by
  classical
  intro e d h
  obtain ⟨c,proper⟩ := face_three_color G
  have ne (k : Edge G) : left G k ≠ right G k := fun eq => proper k (congrArg c eq)
  have a : left G e ∈ sides d := h ▸ (by simp [sides] : left G e ∈ sides e)
  have b : right G e ∈ sides d := h ▸ (by simp [sides] : right G e ∈ sides e)
  simp only [sides,Finset.mem_insert,Finset.mem_singleton] at a b
  apply unique_dual_edge
  rcases a with a|a <;> rcases b with b|b
  · exact False.elim (ne e (a.trans b.symm))
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · exact False.elim (ne e (a.trans b.symm))

theorem dart_sides (d : Dart G) :
    sides (undirected d) = {faceOf G d,faceOf G (reverseDart G d)} := by
  unfold undirected sides
  split
  · rfl
  · exact Finset.pair_comm ..

theorem dart_incident (d : Dart G) : atVertex d.val.1 (undirected d) ∧ atVertex d.val.2 (undirected d) := by
  unfold undirected atVertex
  split
  · exact ⟨Or.inl rfl,Or.inr rfl⟩
  · exact ⟨Or.inr rfl,Or.inl rfl⟩

theorem side_contains {e : Edge G} {f : Face G} (h : f ∈ sides e) :
    src G e ∈ f.val ∧ dst G e ∈ f.val := by
  rcases (show f = left G e ∨ f = right G e by simpa [sides] using h) with rfl|rfl
  · exact dart_ends ((faceOf_eq G (d := e.val)).mp rfl)
  · exact (dart_ends ((faceOf_eq G (d := reverseDart G e.val)).mp rfl)).symm

theorem incident_dual_edge {x : Fin n} {a b : Face G} (xa : x ∈ a.val) (xb : x ∈ b.val) (ne : a ≠ b) :
    ∃ e : Edge G, atVertex x e ∧ sides e = {a,b} := by
  obtain ⟨y,ta,tb⟩ := common_edge_at_vertex (List.mem_toFinset.mp a.property)
    (List.mem_toFinset.mp b.property) xa xb
  let d := dartOf G (touch_adj (List.mem_toFinset.mp a.property) ta)
  refine ⟨undirected d,(dart_incident d).1,?_⟩
  rw [dart_sides]
  have owners {f : Face G} (t : Touch f.val x y) : faceOf G d = f ∨ faceOf G (reverseDart G d) = f :=
    t.imp (fun h => (faceOf_eq G).mpr h) (fun h => (faceOf_eq G).mpr h)
  rcases owners ta with i|i <;> rcases owners tb with j|j
  · exact False.elim (ne (i.symm.trans j))
  · rw [i,j]
  · rw [i,j,Finset.pair_comm]
  · exact False.elim (ne (i.symm.trans j))

theorem primal_pair_unique {x y : Fin n} (xy : x ≠ y) {e d : Edge G}
    (ex : atVertex x e) (ey : atVertex y e) (dx : atVertex x d) (dy : atVertex y d) : e = d := by
  have pair {k : Edge G} (a : atVertex x k) (b : atVertex y k) : k.val.val = edge x y := by
    change (src G k,dst G k) = _
    rcases a with a|a <;> rcases b with b|b
    · exact False.elim (xy (a.symm.trans b))
    · rw [← a,← b]; exact (if_pos (le_of_lt k.property)).symm
    · rw [← a,← b]; exact (if_neg (not_le_of_gt k.property)).symm
    · exact False.elim (xy (a.symm.trans b))
  exact Subtype.ext (Subtype.ext ((pair ex ey).trans (pair dx dy).symm))

/-- The three corners of a triangle determine its centroid. -/
theorem starFaces_unique {x y : Fin n} (sub : starFaces (G := G) x ⊆ starFaces y) : x = y := by
  classical
  by_contra xy
  obtain ⟨a,b,c,ab,ac,bc,tri⟩ := Finset.card_eq_three.mp (starFaces_card (G := G) x)
  have mem {q} (h : q ∈ ({a,b,c} : Finset (Face G))) : x ∈ q.val ∧ y ∈ q.val := by
    have hx := tri ▸ h
    exact ⟨(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp (sub hx)).2⟩
  obtain ⟨xa,ya⟩ := mem (q := a) (by simp)
  obtain ⟨xb,yb⟩ := mem (q := b) (by simp)
  obtain ⟨xc,yc⟩ := mem (q := c) (by simp)
  obtain ⟨e,ex,s⟩ := incident_dual_edge xa xb ab
  obtain ⟨d,dx,t⟩ := incident_dual_edge xa xc ac
  obtain ⟨e',ey,s'⟩ := incident_dual_edge ya yb ab
  obtain ⟨d',dy,t'⟩ := incident_dual_edge ya yc ac
  have ee := sides_injective (s.trans s'.symm)
  have dd := sides_injective (t.trans t'.symm)
  have eq := primal_pair_unique xy ex (ee ▸ ey) dx (dd ▸ dy)
  have q : b ∈ sides d := eq ▸ (by simp [s] : b ∈ sides e)
  simp [t,Ne.symm ab,bc] at q

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.starFaces_unique
