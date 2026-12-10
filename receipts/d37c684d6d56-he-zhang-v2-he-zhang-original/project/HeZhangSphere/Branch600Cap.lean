import HeZhangSphere.Branch600Polygon
import HeZhangSphere.LowPorts

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold Disk Seam
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}

theorem Polygon.touch_indices {q : Face G} {m : Nat} [NeZero m] (L : Polygon q m) {i j}
    (t : Touch q.val (L.v i) (L.v j)) : j = i+1 ∨ i = j+1 := by
  have fst : (darts q.val).map Prod.fst = q.val := by
    rw [darts]; apply List.map_fst_zip
    dsimp only [List.rotateLeft]; split <;> simp <;> omega
  have nd := (G.facial _ (List.mem_toFinset.mp q.property)).1
  rw [←fst] at nd
  rcases t with t|t
  · exact Or.inl (L.verts (congrArg Prod.snd (List.inj_on_of_nodup_map nd t (L.oriented i) rfl)))
  · exact Or.inr (L.verts (congrArg Prod.snd (List.inj_on_of_nodup_map nd t (L.oriented j) rfl)))

theorem hex_no_square {g : Face G} (hex : g.val.length = 6) {u v z w}
    (a : Touch g.val u v) (b : Touch g.val v z) (c : Touch g.val z w) (d : Touch g.val w u)
    (uz : u ≠ z) (vw : v ≠ w) : False := by
  obtain ⟨L⟩ := polygon_exists g 6 hex
  obtain ⟨i,rfl⟩ := L.covers _ (touch_ends a).1
  obtain ⟨j,rfl⟩ := L.covers _ (touch_ends b).1
  obtain ⟨k,rfl⟩ := L.covers _ (touch_ends c).1
  obtain ⟨l,rfl⟩ := L.covers _ (touch_ends d).1
  exact (by decide : ∀ i j k l : Fin 6, (j = i+1 ∨ i = j+1) → (k = j+1 ∨ j = k+1) →
    (l = k+1 ∨ k = l+1) → (i = l+1 ∨ l = i+1) → i = k ∨ j = l)
      i j k l (L.touch_indices a) (L.touch_indices b) (L.touch_indices c) (L.touch_indices d) |>.elim
        (fun eq => uz (congrArg L.v eq)) (fun eq => vw (congrArg L.v eq))

theorem distinct_mate_owners (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (qb : squares B = 0) (qc : squares C = 0) {M : Perfect G}
    (uses : ∀ v, ColorPair B C v (M.mate v)) (alt : ∀ l ∈ B ++ C, alternating M l)
    {q t : Face G} (qa : q.val ∈ A) (ta : t.val ∈ A) {v w}
    (vw : Touch q.val v w) (vt : M.mate v ∈ t.val) (wt : M.mate w ∈ t.val) : False := by
  obtain ⟨vq,wq⟩ := touch_ends vw
  have adj := touch_adj (List.mem_toFinset.mp q.property) vw
  have ne := unequal G (dartOf G adj)
  have tw : M.mate w ∉ q.val := bc_exits_owner part uses qa wq
  have tv : M.mate v ∉ q.val := bc_exits_owner part uses qa vq
  obtain ⟨i,j,ij,vi,wi,vj,wj⟩ := edge_faces adj
  obtain ⟨g,vg,wg,gq⟩ : ∃ g : Face G, v ∈ g.val ∧ w ∈ g.val ∧ g ≠ q := by
    by_cases iq : i = q
    · exact ⟨j,vj,wj,fun e => ij (iq.trans e.symm)⟩
    · exact ⟨i,vi,wi,iq⟩
  have ga : g.val ∉ A := fun ma => gq (Subtype.ext (common_vertex_unique (cover_separates ac) ma qa vg vq))
  have sm : g.val ∈ B ++ C := by
    have mem := part.mem_iff.mpr (List.mem_toFinset.mp g.property)
    simpa [List.mem_append,ga] using mem
  have vmg := alternating_closed (alt _ sm) vg
  have wmg := alternating_closed (alt _ sm) wg
  have gt : g ≠ t := fun eq => ga (eq ▸ ta)
  have mates : M.mate v ≠ M.mate w := fun eq => ne ((M.invol v).symm.trans ((congrArg M.mate eq).trans (M.invol w)))
  exact hex_no_square (six_of_small_face part qb qc g ga) (facial_induced adj vg wg)
    (facial_induced (M.adjacent w) wg wmg) (two_common_touch gt mates.symm wmg wt vmg vt).1
    (facial_induced (G.symmetric _ _ (M.adjacent v)) vmg vg)
    (fun eq => tw (eq ▸ vq)) (fun eq => tv (eq ▸ wq))

theorem square_mates_limit (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (qb : squares B = 0) (qc : squares C = 0) {M : Perfect G}
    (uses : ∀ v, ColorPair B C v (M.mate v)) (alt : ∀ l ∈ B ++ C, alternating M l)
    {q t : Face G} (qa : q.val ∈ A) (sq : q.val.length = 4) (ta : t.val ∈ A) :
    (q.val.toFinset.filter (fun v => M.mate v ∈ t.val)).card ≤ 2 := by
  classical
  obtain ⟨L⟩ := polygon_exists q 4 sq
  let I := Finset.univ.filter (fun i : Fin 4 => M.mate (L.v i) ∈ t.val)
  have no (i : Fin 4) (m : i ∈ I) : i+1 ∉ I := fun m' =>
    distinct_mate_owners part ac qb qc uses alt qa ta (Or.inl (L.oriented i))
      (Finset.mem_filter.mp m).2 (Finset.mem_filter.mp m').2
  have cap := (by decide : ∀ s : Finset (Fin 4), (∀ i ∈ s, i+1 ∉ s) → s.card ≤ 2) I no
  have same : q.val.toFinset.filter (fun v => M.mate v ∈ t.val) = I.image L.v := by
    ext z
    constructor
    · intro h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      obtain ⟨i,rfl⟩ := L.covers _ (List.mem_toFinset.mp a)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨by simp,b⟩,rfl⟩
    · intro h
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (dart_ends (L.oriented i)).1,(Finset.mem_filter.mp im).2⟩
  rw [same]
  exact Finset.card_image_le.trans cap

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.square_mates_limit
