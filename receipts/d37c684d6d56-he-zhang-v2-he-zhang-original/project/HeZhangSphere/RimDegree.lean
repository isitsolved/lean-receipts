import HeZhangSphere.RimSmall

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

private theorem edge_eq_undirected {e : Edge G} {d : Dart G}
    (h : d.val = e.val.val ∨ d.val = (reverseDart G e.val).val) : undirected d = e := by
  rcases h with h|h
  · have eq : d = e.val := Subtype.ext h
    subst d
    simp [undirected,e.property]
  · have eq : d = reverseDart G e.val := Subtype.ext h
    subst d
    have no : ¬ (reverseDart G e.val).val.1 < (reverseDart G e.val).val.2 := not_lt_of_gt e.property
    simp [undirected,no]

theorem gate_of_touch {R : Fin n → Bool} {f : Face G} {u v : Fin n}
    (h : Touch f.val u v) (ne : R u ≠ R v) :
    ∃ e ∈ gateEdges G R, f ∈ sides e ∧ atVertex u e ∧ atVertex v e := by
  let d := dartOf G (touch_adj (List.mem_toFinset.mp f.property) h)
  let e := undirected d
  have ep := dart_incident d
  have diff : R (src G e) ≠ R (dst G e) := by
    dsimp only [e,undirected,src,dst]
    split <;> first | exact ne | exact Ne.symm ne
  refine ⟨e,(gateEdges_iff _).mpr diff,?_,ep⟩
  rw [dart_sides]
  exact h.elim (fun k => Finset.mem_insert.mpr (Or.inl ((faceOf_eq G (d := d)).mpr k).symm))
    (fun k => Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      ((faceOf_eq G (d := reverseDart G d)).mpr k).symm)))

private theorem gate_dart_on_side {R : Fin n → Bool} {e : Edge G} (he : e ∈ gateEdges G R)
    {f : Face G} (side : f ∈ sides e) :
    ∃ d : Dart G, d.val ∈ darts f.val ∧ undirected d = e ∧ R d.val.1 ≠ R d.val.2 := by
  have ne := (gateEdges_iff _).mp he
  rcases Finset.mem_insert.mp side with l|r
  · exact ⟨e.val,(faceOf_eq G).mp l.symm,edge_eq_undirected (Or.inl rfl),ne⟩
  · exact ⟨reverseDart G e.val,(faceOf_eq G).mp (Finset.mem_singleton.mp r).symm,
      edge_eq_undirected (Or.inr rfl),Ne.symm ne⟩

/-- The dual subgraph of a primal bond has degree two at each mixed face.
This version records exactly the two actual edges meeting that face. -/
theorem two_gates_at_face {R : Fin n → Bool}
    (count : (mixedFaces G R).card = boundaryLength (G := G) R)
    {f : Face G} (mix : f ∈ mixedFaces G R) :
    ∃ e d : Edge G, e ≠ d ∧
      ((gateEdges G R).filter (fun a => f ∈ sides a)) = {e,d} := by
  classical
  let T (v : Fin n) := !R v
  have tf : f ∈ mixedFaces G T := reverse_mixed R ▸ mix
  have cnt : (mixedFaces G T).card = boundaryLength (G := G) T :=
    by simpa [T,reverse_mixed,reverse_boundary] using count
  obtain ⟨⟨x,y⟩,hd,rx,ry⟩ := mixed_iff_exit.mp mix
  obtain ⟨⟨s,t⟩,hg,ss,st⟩ := mixed_iff_exit.mp tf
  let a : Dart G := ⟨(x,y),List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨_,List.mem_toFinset.mp f.property,hd⟩)⟩
  let b : Dart G := ⟨(s,t),List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨_,List.mem_toFinset.mp f.property,hg⟩)⟩
  let e := undirected a
  let d := undirected b
  have es : f ∈ sides e := by rw [dart_sides, (faceOf_eq G (d := a)).mpr hd]; simp
  have ds : f ∈ sides d := by rw [dart_sides, (faceOf_eq G (d := b)).mpr hg]; simp
  have eg : e ∈ gateEdges G R := by
    let p : Gate G R := ⟨a,mem_crossings.mpr ⟨rx,ry⟩⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
  have dgT : d ∈ gateEdges G T := by
    let p : Gate G T := ⟨b,mem_crossings.mpr ⟨ss,st⟩⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
  have dg : d ∈ gateEdges G R := (gateEdges_iff d).2 (fun eq =>
    (gateEdges_iff d).1 dgT (congrArg Bool.not eq))
  have ne : e ≠ d := by
    intro eq
    have ea : e.val.val = edge x y := edge_pair a
    have eb : d.val.val = edge s t := edge_pair b
    have ord := unordered_eq (ea.symm.trans ((congrArg (fun q : Edge G => q.val.val) eq).trans eb))
    have sf : R s = false := by simpa [T] using ss
    rcases ord with ⟨xs,_⟩|⟨xt,ys⟩
    · change R x = true at rx
      simp [xs,sf] at rx
    · have forward : faceOf G a = f := (faceOf_eq G).mpr hd
      have backward : faceOf G (reverseDart G a) = f :=
        (faceOf_eq G).mpr (show (y,x) ∈ darts f.val by rwa [ys,xt])
      obtain ⟨c,proper⟩ := face_three_color G
      have different (a : Dart G) : faceOf G a ≠ faceOf G (reverseDart G a) := by
        obtain ⟨e,rfl⟩ := (orientations G).surjective a
        cases e with
        | inl e => exact fun h => proper e (congrArg c h)
        | inr e => exact fun h => proper e (congrArg c h.symm)
      exact different a (forward.trans backward.symm)
  refine ⟨e,d,ne,?_⟩
  ext k
  simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨kg,ks⟩
    obtain ⟨w,wm,we,wn⟩ := gate_dart_on_side kg ks
    cases r₁ : R w.val.1 <;> cases r₂ : R w.val.2 <;> try exact False.elim (wn (r₁.trans r₂.symm))
    · have p : T w.val.1 = true := by simp [T,r₁]
      have q : T w.val.2 = false := by simp [T,r₂]
      have eq := unique_exit cnt wm hg p q ss st
      have same : w = b := Subtype.ext eq
      exact Or.inr (we.symm.trans (congrArg undirected same))
    · have eq := unique_exit count wm hd r₁ r₂ rx ry
      have same : w = a := Subtype.ext eq
      exact Or.inl (we.symm.trans (congrArg undirected same))
  · rintro (rfl|rfl)
    · exact ⟨eg,es⟩
    · exact ⟨dg,ds⟩

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.two_gates_at_face
