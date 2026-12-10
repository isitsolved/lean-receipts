import HeZhangSphere.Branch222Relay
import Mathlib.Combinatorics.Hall.Finite

namespace HeZhang.FacialMap.Sphere.Branch222
variable {n : ℕ} {G : Map n} {X Y : List (List (Fin n))}

def actualFace (xm : ∀ f ∈ X, f ∈ G.faces) (x : ClassFace X) : Face G :=
  ⟨x.val,List.mem_toFinset.mpr (xm _ (List.mem_toFinset.mp x.property))⟩

theorem adjacent_bijection (xm : ∀ f ∈ X, f ∈ G.faces) (ym : ∀ g ∈ Y, g ∈ G.faces)
    (xc : CoversOnce X) (yc : CoversOnce Y) (qx : squares X = 2)
    (ndx : X.Nodup) (ndy : Y.Nodup) (size : X.length = Y.length) :
    ∃ m : ClassFace X ≃ ClassFace Y, ∀ x, touchesClass x (m x) := by
  classical
  let N (x : ClassFace X) := Finset.univ.filter (touchesClass (Y := Y) x)
  have h (s : Finset (ClassFace X)) : s.card ≤ (s.biUnion N).card := relay_hall xm ym xc yc qx _ _
    (fun f fs g fg => Finset.mem_biUnion.mpr ⟨f,fs,Finset.mem_filter.mpr ⟨by simp,fg⟩⟩)
  obtain ⟨f,inj,adj⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp h
  have card : Fintype.card (ClassFace X) = Fintype.card (ClassFace Y) := by
    simp only [ClassFace,Fintype.card_coe,List.toFinset_card_of_nodup ndx,List.toFinset_card_of_nodup ndy,size]
  let m := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩)
  exact ⟨m,fun x => (Finset.mem_filter.mp (adj x)).2⟩

structure PairEdges (G : Map n) (X Y : List (List (Fin n))) where
  edges : Finset (Edge G)
  size : edges.card = X.length
  first : ∀ f ∈ X, ∃! e : Edge G, e ∈ edges ∧ ∃ q ∈ sides e, q.val = f
  second : ∀ f ∈ Y, ∃! e : Edge G, e ∈ edges ∧ ∃ q ∈ sides e, q.val = f
  ends : ∀ e ∈ edges, ∃ q t : Face G, sides e = {q,t} ∧ q.val ∈ X ∧ t.val ∈ Y

theorem pair_edges (xm : ∀ f ∈ X, f ∈ G.faces) (ym : ∀ g ∈ Y, g ∈ G.faces)
    (xc : CoversOnce X) (yc : CoversOnce Y) (qx : squares X = 2)
    (ndx : X.Nodup) (ndy : Y.Nodup) (apart : ∀ f ∈ X, f ∉ Y) (size : X.length = Y.length) :
    Nonempty (PairEdges G X Y) := by
  classical
  obtain ⟨m,near⟩ := adjacent_bijection xm ym xc yc qx ndx ndy size
  let a := actualFace xm
  let b (x : ClassFace X) := actualFace ym (m x)
  have ax (x) : (a x).val ∈ X := List.mem_toFinset.mp x.property
  have by' (x) : (b x).val ∈ Y := List.mem_toFinset.mp (m x).property
  have pick (x) : ∃ e : Edge G, sides e = {a x,b x} := by
    obtain ⟨v,va,vb⟩ := near x
    have ne : a x ≠ b x := fun e => apart _ (ax x) (e ▸ by' x)
    obtain ⟨e,_,h⟩ := incident_dual_edge (G := G) (a := a x) (b := b x) va vb ne
    exact ⟨e,h⟩
  choose E he using pick
  let S := Finset.univ.image E
  have leftOnly {x g} (s : g ∈ sides (E x)) (gx : g.val ∈ X) : g = a x := by
    rw [he] at s
    rcases Finset.mem_insert.mp s with h|h
    · exact h
    · exact False.elim (apart _ gx ((Finset.mem_singleton.mp h) ▸ by' x))
  have rightOnly {x g} (s : g ∈ sides (E x)) (gy : g.val ∈ Y) : g = b x := by
    rw [he] at s
    rcases Finset.mem_insert.mp s with h|h
    · exact False.elim (apart _ (ax x) (h ▸ gy))
    · exact Finset.mem_singleton.mp h
  have inj : Function.Injective E := by
    intro x y e
    have h := leftOnly (x := y) (g := a x) (by rw [←e,he]; simp) (ax x)
    exact Subtype.ext (congrArg (fun t : Face G => t.val) h)
  refine ⟨⟨S,?_,?_,?_,?_⟩⟩
  · simp [S,Finset.card_image_of_injective _ inj,ClassFace,List.toFinset_card_of_nodup ndx]
  · intro f fx
    let x : ClassFace X := ⟨f,List.mem_toFinset.mpr fx⟩
    refine ⟨E x,⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),a x,by rw [he]; simp,rfl⟩,?_⟩
    rintro e ⟨es,g,ge,gf⟩
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp es
    exact congrArg E (Subtype.ext ((congrArg Subtype.val (leftOnly ge (gf ▸ fx))).symm.trans gf))
  · intro f fy
    let y : ClassFace Y := ⟨f,List.mem_toFinset.mpr fy⟩
    let x := m.symm y
    have v : (b x).val = f := by simp [b,x,actualFace,y]
    refine ⟨E x,⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),b x,by rw [he]; simp,v⟩,?_⟩
    rintro e ⟨es,g,ge,gf⟩
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp es
    exact congrArg E (m.injective (Subtype.ext (((congrArg Subtype.val (rightOnly ge (gf ▸ fy))).symm.trans gf).trans v.symm)))
  · intro e he'
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he'
    exact ⟨a x,b x,he x,ax x,by' x⟩

theorem PairEdges.off_class (p : PairEdges G X Y) {e : Edge G} (he : e ∈ p.edges)
    {q : Face G} (qe : q ∈ sides e) : q.val ∈ X ∨ q.val ∈ Y := by
  obtain ⟨f,g,s,fx,gy⟩ := p.ends _ he
  rw [s] at qe
  rcases Finset.mem_insert.mp qe with h|h
  · exact Or.inl (h ▸ fx)
  · exact Or.inr ((Finset.mem_singleton.mp h) ▸ gy)

theorem PairEdges.disjoint_next {Z : List (List (Fin n))} (p : PairEdges G X Y) (q : PairEdges G Y Z)
    (xy : ∀ f ∈ X, f ∉ Y) (xz : ∀ f ∈ X, f ∉ Z) : Disjoint p.edges q.edges := by
  apply Finset.disjoint_left.mpr
  intro e ep eq
  obtain ⟨a,b,h,ax,_⟩ := p.ends _ ep
  exact (q.off_class eq (q := a) (by rw [h]; simp)).elim (xy _ ax) (xz _ ax)

private theorem face_degree_of_unique (S : Finset (Edge G)) (q : Face G)
    (u : ∃! e : Edge G, e ∈ S ∧ ∃ g ∈ sides e, g.val = q.val) :
    (S.filter (fun e => q ∈ sides e)).card = 1 := by
  obtain ⟨e,⟨m,g,ge,same⟩,one⟩ := u
  apply Finset.card_eq_one.mpr; refine ⟨e,?_⟩
  ext d
  simp only [Finset.mem_filter,Finset.mem_singleton]
  refine ⟨fun h => one d ⟨h.1,q,h.2,rfl⟩,?_⟩
  rintro rfl
  exact ⟨m,(Subtype.ext same : g = q) ▸ ge⟩

/-- Every balanced input, including both relay floor configurations, admits
an exact-size edge set meeting each face precisely twice. -/
theorem two_edges_per_face {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2) :
    ∃ U : Finset (Edge G), U.card = 2*A.length+B.length ∧
      ∀ q : Face G, (U.filter (fun e => q ∈ sides e)).card = 2 := by
  classical
  have am (f) (h : f ∈ A) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [h])
  have bm (f) (h : f ∈ B) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [h])
  have cm (f) (h : f ∈ C) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [h])
  obtain ⟨abnd,cn,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  obtain ⟨an,bn,absep⟩ := List.pairwise_append.mp abnd
  have ab {f} (ha : f ∈ A) (hb : f ∈ B) := absep f ha f hb rfl
  have ca {f} (hc : f ∈ C) (ha : f ∈ A) := sep f (List.mem_append_left _ ha) f hc rfl
  have bc' {f} (hb : f ∈ B) (hc : f ∈ C) := sep f (List.mem_append_right _ hb) f hc rfl
  obtain ⟨la,lb,_⟩ := balanced_sizes part ac bc cc qa qb qc
  obtain ⟨p⟩ := pair_edges am bm ac bc qa an bn (fun _ => ab) la
  obtain ⟨q⟩ := pair_edges bm cm bc cc qb bn cn (fun _ => bc') lb
  obtain ⟨t⟩ := pair_edges cm am cc ac qc cn an (fun _ => ca) (la.trans lb).symm
  have pq := p.disjoint_next q (fun _ => ab) (fun _ ha hc => ca hc ha)
  have qt := q.disjoint_next t (fun _ => bc') (fun _ hb ha => ab ha hb)
  have tp := t.disjoint_next p (fun _ => ca) (fun _ hc hb => bc' hb hc)
  refine ⟨p.edges ∪ q.edges ∪ t.edges,?_,?_⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨tp.symm,qt⟩),
      Finset.card_union_of_disjoint pq,p.size,q.size,t.size]; omega
  · intro g
    let test (e : Edge G) := g ∈ sides e
    have share {U V : Finset (Edge G)} (dis : Disjoint U V) :
        ((U ∪ V).filter test).card = (U.filter test).card + (V.filter test).card := by
      rw [Finset.filter_union,Finset.card_union_of_disjoint (dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have zero {I J} (s : PairEdges G I J) (hi : g.val ∉ I) (hj : g.val ∉ J) :
        (s.edges.filter test).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_not_mem
          (fun _ hm => ((s.off_class (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2).elim hi hj)))
    change ((p.edges ∪ q.edges ∪ t.edges).filter test).card = 2
    rw [share (Finset.disjoint_union_left.mpr ⟨tp.symm,qt⟩),share pq]
    rcases (show g.val ∈ A ∨ g.val ∈ B ∨ g.val ∈ C by simpa [or_assoc] using part.mem_iff.mpr (List.mem_toFinset.mp g.property)) with m|m|m
    · exact (by rw [zero q (ab m) (fun hc => ca hc m)]; unfold test; rw [face_degree_of_unique _ _ (p.first _ m),face_degree_of_unique _ _ (t.second _ m)])
    · exact (by rw [zero t (bc' m) (fun ha => ab ha m)]; unfold test; rw [face_degree_of_unique _ _ (q.first _ m),face_degree_of_unique _ _ (p.second _ m)])
    · exact (by rw [zero p (ca m) (fun hb => bc' hb m)]; unfold test; rw [face_degree_of_unique _ _ (t.first _ m),face_degree_of_unique _ _ (q.second _ m)])

#print axioms two_edges_per_face
#print axioms pair_edges
end HeZhang.FacialMap.Sphere.Branch222
