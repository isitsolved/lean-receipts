import HeZhangSphere.FourClassification

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

def adjoin (R : Fin n → Bool) (v : Fin n) (x : Fin n) := R x || decide (x = v)

def inwardDegree (G : Map n) (R : Fin n → Bool) (v : Fin n) :=
  ((G.neighbors v).toFinset.filter (fun x => R x)).card

theorem adjoin_vertices {R : Fin n → Bool} {v : Fin n} (off : R v = false) :
    (vertices (adjoin R v)).card = (vertices R).card + 1 := by
  have eq : vertices (adjoin R v) = insert v (vertices R) := by ext x; simp [vertices,adjoin,or_comm]
  rw [eq,Finset.card_insert_of_not_mem (by simp [vertices,off])]

theorem adjoin_perimeter (R : Fin n → Bool) (v : Fin n) (off : R v = false) :
    boundaryLength (G := G) (adjoin R v) + 2*inwardDegree G R v = boundaryLength (G := G) R + 3 := by
  classical
  let N := (G.neighbors v).toFinset.filter (fun x => R x)
  let E (x : ↥N) := undirected (dartOf G (List.mem_toFinset.mp (Finset.mem_filter.mp x.property).1))
  have oldNew : innerEdges G R ⊆ innerEdges G (adjoin R v) := fun e h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [adjoin,(Finset.mem_filter.mp h).2.1,
      (Finset.mem_filter.mp h).2.2]⟩
  have image : (Finset.univ : Finset ↥N).image E = innerEdges G (adjoin R v) \ innerEdges G R := by
    ext e
    constructor
    · intro h
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
      have old := (Finset.mem_filter.mp x.property).2
      have new : adjoin R v x = true := by simp [adjoin,old]
      have vnew : adjoin R v v = true := by simp [adjoin]
      have q : (E x).val.val = edge v x := edge_pair _
      apply Finset.mem_sdiff.mpr
      have aa : adjoin R v (src G (E x)) = true ∧ adjoin R v (dst G (E x)) = true := by
        change adjoin R v (E x).val.val.1 = true ∧ adjoin R v (E x).val.val.2 = true
        rw [q]
        unfold edge
        split <;> simp [new,vnew]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,aa⟩,fun h => ?_⟩
      have is := (Finset.mem_filter.mp h).2
      change R (E x).val.val.1 = true ∧ R (E x).val.val.2 = true at is
      rw [q] at is
      unfold edge at is
      split at is <;> simp [off,old] at is
    · intro h
      obtain ⟨hnew,hold⟩ := Finset.mem_sdiff.mp h
      obtain ⟨l,r⟩ := (Finset.mem_filter.mp hnew).2
      have left : R (src G e) = true ∨ src G e = v := by simpa [adjoin] using l
      have right : R (dst G e) = true ∨ dst G e = v := by simpa [adjoin] using r
      have ed : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
      have ne : src G e ≠ dst G e := unequal G e.val
      have lt : src G e < dst G e := e.property
      rcases left with a|a <;> rcases right with b|b
      · exact False.elim (hold (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩))
      · let x : ↥N := ⟨src G e,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (b ▸ G.symmetric _ _ ed),a⟩⟩
        have ee : (E x).val.val = edge v (src G e) := edge_pair _
        rw [←b,edge,if_neg (not_le_of_gt lt)] at ee
        exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,Subtype.ext (Subtype.ext ee)⟩
      · let x : ↥N := ⟨dst G e,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (a ▸ ed),b⟩⟩
        have ee : (E x).val.val = edge v (dst G e) := edge_pair _
        rw [←a,edge,if_pos lt.le] at ee
        exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,Subtype.ext (Subtype.ext ee)⟩
      · exact False.elim (ne (a.trans b.symm))
  have inj : Function.Injective E := by
    intro x y eq
    have p := congrArg (fun e : Edge G => e.val.val) eq
    change (E x).val.val = (E y).val.val at p
    rw [show (E x).val.val = edge v x from edge_pair _,show (E y).val.val = edge v y from edge_pair _] at p
    rcases unordered_eq p with ⟨_,h⟩|⟨_,h⟩
    · exact Subtype.ext h
    · have old := (Finset.mem_filter.mp x.property).2
      change R x.val = true at old
      simp [h,off] at old
  have ec := Finset.card_sdiff_add_card_eq_card oldNew
  rw [←image,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe] at ec
  change inwardDegree G R v + _ = _ at ec
  have old := cubic_shore_count (G := G) R
  have new := cubic_shore_count (G := G) (adjoin R v)
  rw [adjoin_vertices off] at new
  omega

theorem adjoin_degree_same {R : Fin n → Bool} {u v : Fin n} (ne : u ∉ G.neighbors v) :
    inwardDegree G (adjoin R u) v = inwardDegree G R v := by
  unfold inwardDegree
  congr 1
  ext w
  simp only [Finset.mem_filter,List.mem_toFinset,adjoin,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨hw,h⟩ => ⟨hw,h.resolve_right (fun e => ne (e ▸ hw))⟩,fun ⟨hw,h⟩ => ⟨hw,Or.inl h⟩⟩

/-- Two nonadjacent low ears with two inward neighbors each reduce a
six-edge cut to four, contradicting the short-cut classification when the
enlarged shore and its complement both have at least five vertices. -/
theorem no_six_with_two_ears {R : Fin n → Bool}
    (six : boundaryLength (G := G) R = 6) {u v : Fin n}
    (ne : u ≠ v) (nonadj : u ∉ G.neighbors v) (ru : R u = false) (rv : R v = false)
    (du : inwardDegree G R u = 2) (dv : inwardDegree G R v = 2)
    (inside : 3 ≤ (vertices R).card) (outside : 7 ≤ (vertices (fun v => !R v)).card)
    (separate : ¬AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v)) : False := by
  let S := adjoin R u
  let T := adjoin S v
  have sv : S v = false := by simp [S,adjoin,rv,ne.symm]
  have one := adjoin_perimeter (G := G) R u ru
  have two := adjoin_perimeter (G := G) S v sv
  have same : inwardDegree G S v = 2 := (adjoin_degree_same nonadj).trans dv
  change boundaryLength (G := G) S + _ = _ at one
  change boundaryLength (G := G) T + _ = _ at two
  have four : boundaryLength (G := G) T = 4 := by omega
  have sCount : (vertices S).card = (vertices R).card + 1 := adjoin_vertices ru
  have tCount : (vertices T).card = (vertices S).card + 1 := adjoin_vertices sv
  have rTotal := shore_vertex_count R
  have tTotal := shore_vertex_count T
  have plenty : 5 ≤ (vertices T).card := by omega
  have rest : 5 ≤ (vertices (fun v => !T v)).card := by omega
  obtain ⟨q,sq,h|h⟩ := square_cap_of_four_of_separation four (by omega) (by omega) separate noThree
  · rw [h,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1,sq] at plenty
    omega
  · rw [h,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1,sq] at rest
    omega

theorem inwardDegree_le (R : Fin n → Bool) (v : Fin n) : inwardDegree G R v ≤ 3 := by
  have le := Finset.card_le_card (Finset.filter_subset (fun x => R x = true) (G.neighbors v).toFinset)
  rw [List.toFinset_card_of_nodup (G.simple v).1,G.cubic] at le
  exact le

theorem large_of_card {R : Fin n → Bool} (many : 2 ≤ (vertices R).card) : largeShore R := by
  classical
  obtain ⟨u,um,v,vm,uv⟩ := Finset.one_lt_card.mp (by omega : 1 < (vertices R).card)
  exact ⟨u,v,(Finset.mem_filter.mp um).2,(Finset.mem_filter.mp vm).2,uv⟩

/-- Even if an ear is specified by a lower bound on its inward degree,
a degree of three would already yield a nontrivial three-edge cut. -/
theorem no_six_with_two_outer_vertices {R : Fin n → Bool}
    (six : boundaryLength (G := G) R = 6) {u v : Fin n}
    (ne : u ≠ v) (nonadj : u ∉ G.neighbors v) (ru : R u = false) (rv : R v = false)
    (du : 2 ≤ inwardDegree G R u) (dv : 2 ≤ inwardDegree G R v)
    (inside : 3 ≤ (vertices R).card) (outside : 7 ≤ (vertices (fun v => !R v)).card)
    (separate : ¬AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v)) : False := by
  have exactly {x : Fin n} (rx : R x = false) (lb : 2 ≤ inwardDegree G R x) : inwardDegree G R x = 2 := by
    have ub := inwardDegree_le (G := G) R x
    by_contra! h
    have per := adjoin_perimeter (G := G) R x rx
    have wt := adjoin_vertices rx
    have vR := shore_vertex_count R
    have vA := shore_vertex_count (adjoin R x)
    exact noThree ⟨adjoin R x,by omega,large_of_card (by omega),large_of_card (by omega)⟩
  exact no_six_with_two_ears six ne nonadj ru rv (exactly ru du) (exactly rv dv) inside outside separate noThree

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.adjoin_perimeter
#print axioms HeZhang.FacialMap.Sphere.Disk.no_six_with_two_ears
#print axioms HeZhang.FacialMap.Sphere.Disk.no_six_with_two_outer_vertices
