import HeZhangSphere.FourSector

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

theorem face_touch_of_side {e : Edge G} {f : Face G} (h : f ∈ sides e) :
    Touch f.val (src G e) (dst G e) := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Or.inl ((faceOf_eq G (d := e.val)).mp rfl)
  · obtain rfl := Finset.mem_singleton.mp h
    exact Or.inr ((faceOf_eq G (d := reverseDart G e.val)).mp rfl)

theorem two_common_touch {a b : Face G} (ab : a ≠ b) {x y : Fin n} (ne : x ≠ y)
    (xa : x ∈ a.val) (xb : x ∈ b.val) (ya : y ∈ a.val) (yb : y ∈ b.val) :
    Touch a.val x y ∧ Touch b.val x y := by
  obtain ⟨e,ex,s⟩ := incident_dual_edge xa xb ab
  obtain ⟨d,dy,t⟩ := incident_dual_edge ya yb ab
  have ey : atVertex y e := (sides_injective (t.trans s.symm)) ▸ dy
  have ta := face_touch_of_side (show a ∈ sides e by simp [s])
  have tb := face_touch_of_side (show b ∈ sides e by simp [s])
  rcases ex with ex|ex <;> rcases ey with ey|ey
  · exact False.elim (ne (ex.symm.trans ey))
  · exact ex ▸ ey ▸ ⟨ta,tb⟩
  · exact ex ▸ ey ▸ ⟨ta.symm,tb.symm⟩
  · exact False.elim (ne (ex.symm.trans ey))

/-- A polyhedral face is an induced cycle in the actual input graph. -/
theorem facial_induced {q : Face G} {x y : Fin n} (xy : y ∈ G.neighbors x)
    (xq : x ∈ q.val) (yq : y ∈ q.val) : Touch q.val x y := by
  obtain ⟨a,b,ab,xa,ya,xb,yb⟩ := Fold.edge_faces xy
  have ne := unequal G (dartOf G xy)
  obtain ⟨ta,tb⟩ := two_common_touch ab ne xa xb ya yb
  by_cases eq : q = a
  · exact eq ▸ ta
  by_cases eq' : q = b
  · exact eq' ▸ tb
  have same := starFaces_unique (G := G) (x := x) (y := y) (by
    intro f hf
    rcases Fold.triangle_faces xa xb xq ab (Ne.symm eq) (Ne.symm eq') (Finset.mem_filter.mp hf).2 with rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ya⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,yb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,yq⟩)
  exact False.elim (ne same)

theorem class_owner (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (x : Fin n) :
    ∃ f : Face G, f.val ∈ A ∧ x ∈ f.val := by
  obtain ⟨l,la,xl⟩ := List.mem_flatten.mp (ac.mem_iff.mpr (List.mem_finRange x))
  exact ⟨⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [la]))⟩,la,xl⟩

theorem bc_matching (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (bc : CoversOnce B) (cc : CoversOnce C) : ∃ M : Perfect G,
      (∀ x, ColorPair B C x (M.mate x)) ∧ ∀ f ∈ B ++ C, alternating M f := by
  have rot : (B ++ C ++ A).Perm (A ++ B ++ C) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := B ++ C) (l₂ := A))
  exact color_pair_matching (rot.trans part) bc cc ac

theorem bc_exits_owner (part : (A ++ B ++ C).Perm G.faces) {M : Perfect G}
    (uses : ∀ x, ColorPair B C x (M.mate x)) {q : Face G} (qa : q.val ∈ A)
    {v : Fin n} (vq : v ∈ q.val) : M.mate v ∉ q.val := by
  intro m
  exact triple_impossible part ⟨⟨q.val,qa,facial_induced (M.adjacent v) vq m⟩,uses v⟩

theorem external_unique (part : (A ++ B ++ C).Perm G.faces) {M : Perfect G}
    (uses : ∀ x, ColorPair B C x (M.mate x)) {q : Face G} (qa : q.val ∈ A)
    {v w : Fin n} (vq : v ∈ q.val) (vw : w ∈ G.neighbors v) (out : w ∉ q.val) : w = M.mate v := by
  obtain ⟨a,b,ab,ta,tb⟩ := two_neighbors (List.mem_toFinset.mp q.property) vq
  have aq := (Fold.touch_ends ta).2
  have bq := (Fold.touch_ends tb).2
  have m := bc_exits_owner part uses qa vq
  by_contra ne
  have four : [a,b,w,M.mate v].Nodup := by
    have aw : a ≠ w := fun h => out (h ▸ aq)
    have bw : b ≠ w := fun h => out (h ▸ bq)
    have am : a ≠ M.mate v := fun h => m (h ▸ aq)
    have bm : b ≠ M.mate v := fun h => m (h ▸ bq)
    simp [List.nodup_cons,ab,aw,bw,am,bm,ne]
  have cap := packing_length _ (G.neighbors v) four (by
    intro z h
    rcases List.mem_cons.mp h with rfl|h
    · exact touch_adj (List.mem_toFinset.mp q.property) ta
    rcases List.mem_cons.mp h with rfl|h
    · exact touch_adj (List.mem_toFinset.mp q.property) tb
    rcases List.mem_cons.mp h with rfl|h
    · exact vw
    · exact List.mem_singleton.mp h ▸ M.adjacent v)
  simp [G.cubic] at cap

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.facial_induced
#print axioms HeZhang.FacialMap.Sphere.Disk.external_unique
