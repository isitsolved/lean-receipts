import HeZhangSphere.FourSimple

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

abbrev matchingEdge (M : Perfect G) (e : Edge G) :=
  M.mate (src G e) = dst G e

theorem touch_has_side {e : Edge G} {f : Face G} (touch : Touch f.val (src G e) (dst G e)) :
    f ∈ sides e := by
  rcases touch with t|t
  · exact Finset.mem_insert.mpr (Or.inl ((faceOf_eq G (d := e.val)).2 t).symm)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((faceOf_eq G (d := reverseDart G e.val)).2 t).symm))

theorem matching_color_edges (part : (A ++ B ++ C).Perm G.faces)
    (cc : CoversOnce C)
    {M : Perfect G} (uses : ∀ v, ColorPair A B v (M.mate v)) (e : Edge G) :
    matchingEdge M e ↔ ∃ a : Face G, a.val ∈ A ∧ ∃ b : Face G, b.val ∈ B ∧ sides e = {a,b} := by
  have rot : (C ++ A ++ B).Perm G.faces := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := C) (l₂ := A ++ B)).trans part
  have distinct {f g : Face G} (fa : f.val ∈ A) (gb : g.val ∈ B) : f ≠ g :=
    fun e => (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr
      (faces_nodup G))).1).2.2 _ fa _ gb (congrArg Subtype.val e)
  constructor
  · intro m
    obtain ⟨⟨a,aa,ta⟩,⟨b,bb,tb⟩⟩ := uses (src G e)
    let f : Face G := ⟨a,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [aa]))⟩
    let g : Face G := ⟨b,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [bb]))⟩
    have inF : f ∈ sides e := touch_has_side (m ▸ ta)
    have inG : g ∈ sides e := touch_has_side (m ▸ tb)
    obtain ⟨h,ne,we⟩ := face_other_on_edge inF
    have eq : g = h := by
      have hg : g = f ∨ g = h := by simpa [we] using inG
      exact hg.resolve_left (Ne.symm (distinct aa bb))
    exact ⟨f,aa,g,bb,eq.symm ▸ we⟩
  · rintro ⟨f,fa,g,gb,fs⟩
    obtain ⟨q,qc,u⟩ := class_owner rot cc (src G e)
    apply (external_unique rot uses qc u (adjacent G e.val) ?_).symm
    intro v
    have inside := touch_has_side (facial_induced (adjacent G e.val) u v)
    rcases (show q = f ∨ q = g by simpa [fs] using inside) with h|h
    · exact (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.2 _
        (List.mem_append_left B fa) _ qc (congrArg Subtype.val h.symm)
    · exact (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.2 _
        (List.mem_append_right A gb) _ qc (congrArg Subtype.val h.symm)

private theorem matched_touch {M : Perfect G} {e : Edge G} (h : matchingEdge M e) {x : Fin n}
    (inc : atVertex x e) : atVertex (M.mate x) e := by
  rcases inc with l|r
  · exact Or.inr (l ▸ h.symm)
  · have k := M.invol (src G e)
    rw [h,r] at k
    exact Or.inl k.symm

theorem matching_border_eq (M : Perfect G) (R : Fin n → Bool) {f : Face G} (alt : alternating M f.val) :
    (border R M f).card = ((gateEdges G R).filter (fun e => f ∈ sides e ∧ matchingEdge M e)).card := by
  classical
  let S := (gateEdges G R).filter (fun e => f ∈ sides e ∧ matchingEdge M e)
  have any (e : ↥S) :
      ∃ u : ↥(border R M f), atVertex u.val e.val := by
    obtain ⟨hit,side,mat⟩ := Finset.mem_filter.mp e.property
    obtain ⟨u,ue,ru,p⟩ := inner_endpoint hit
    have no : R (M.mate u) = false := by
      cases rm : R (M.mate u)
      · rfl
      · have eq := p _ (matched_touch mat ue) rm
        exact False.elim ((G.simple u).2 (by simpa only [eq] using M.adjacent u))
    exact ⟨⟨u,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (end_on_side ue side),ru,no⟩⟩,ue⟩
  let fwd (e : ↥S) := (any e).choose
  have inj : Function.Injective fwd := by
    intro a b eq
    have aHit : atVertex ((fwd a).val) a.val := (any a).choose_spec
    have bHit : atVertex ((fwd a).val) b.val := eq.symm ▸ (any b).choose_spec
    have aMatch := (Finset.mem_filter.mp a.property).2.2
    have bMatch := (Finset.mem_filter.mp b.property).2.2
    have asrc : ∀ {e : Edge G} {x : Fin n}, atVertex x e → matchingEdge M e →
        e.val.val = edge x (M.mate x) := by
      intro e x hx m
      have lt : src G e < dst G e := e.property
      rcases hx with h|h
      · change (src G e,dst G e) = _
        rw [←h,show M.mate (src G e) = dst G e from m]
        simp [edge,lt.le]
      · have op := M.invol (src G e)
        rw [show M.mate (src G e) = dst G e from m] at op
        change (src G e,dst G e) = _
        rw [←h,op]
        simp [edge,not_le_of_gt lt]
    exact Subtype.ext (Subtype.ext (Subtype.ext ((asrc aHit aMatch).trans (asrc bHit bMatch).symm)))
  have sur : Function.Surjective fwd := by
    intro u
    obtain ⟨uf,ru,rm⟩ := Finset.mem_filter.mp u.property
    have ux := List.mem_toFinset.mp uf
    have hit : Touch f.val u.val (M.mate u.val) := by
      obtain ⟨d,hd,h|h⟩ := alt _ ux
      · have eq : d = (u.val,M.mate u.val) := Prod.ext h.1 h.2
        exact Or.inl (eq ▸ hd)
      · have eq : d = (M.mate u.val,u.val) := Prod.ext h.2 h.1
        exact Or.inr (eq ▸ hd)
    let d := dartOf G (M.adjacent u.val)
    let e := undirected d
    have on : e ∈ gateEdges G R := by
      let t : Gate G R := ⟨d,mem_crossings.mpr ⟨ru,rm⟩⟩
      exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
    have side : f ∈ sides e := by
      rw [dart_sides]
      exact hit.elim (fun h => Finset.mem_insert.mpr (Or.inl ((faceOf_eq G (d := d)).2 h).symm))
        (fun h => Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          ((faceOf_eq G (d := reverseDart G d)).2 h).symm)))
    have mat : matchingEdge M e := by
      unfold matchingEdge src dst
      dsimp only [e,undirected]
      split
      · rfl
      · exact M.invol u
    let E : ↥S := ⟨e,Finset.mem_filter.mpr ⟨on,side,mat⟩⟩
    obtain ⟨_,_,_,unique⟩ := inner_endpoint on
    have eq := (unique _ (any E).choose_spec (Finset.mem_filter.mp (fwd E).property).2.1).trans
      (unique _ (dart_incident d).1 ru).symm
    exact ⟨E,Subtype.ext eq⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective fwd ⟨inj,sur⟩).symm

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.matching_color_edges
#print axioms HeZhang.FacialMap.Sphere.Disk.matching_border_eq
