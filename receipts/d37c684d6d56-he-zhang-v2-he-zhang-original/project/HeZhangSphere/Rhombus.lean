import HeZhangSphere.PositiveSupport

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

/-- Raising both centroids across a dual rhombus changes only its four
external sides; the common diagonal has zero change. -/
def rhombusPotential (q : Fin n → ℚ) (x y v : Fin n) : ℚ :=
  q v + (if v = x then 1 else 0) + (if v = y then 1 else 0)

theorem rhombus_load (P : Bipartition G) (q : Fin n → ℚ) {x y : Fin n}
    (black : P.part x = false) (white : P.part y = true) (e : Edge G) :
    load P (rhombusPotential q x y) e =
      load P q e + (if atVertex x e then 1 else 0) - (if atVertex y e then 1 else 0) := by
  classical
  have cross := P.cross _ _ (adjacent G e.val)
  change P.part (dst G e) = !P.part (src G e) at cross
  have ne : x ≠ y := by intro eq; rw [eq,white] at black; contradiction
  have uv : src G e ≠ dst G e := unequal G e.val
  by_cases ux : src G e = x <;> by_cases vx : dst G e = x <;>
    by_cases uy : src G e = y <;> by_cases vy : dst G e = y <;>
    cases c : P.part (src G e) <;> simp_all [load,rhombusPotential,atVertex] <;> ring

private def other (x : Fin n) (e : Edge G) : Fin n := if src G e = x then dst G e else src G e

private theorem other_adj {x : Fin n} {e : Edge G} (h : atVertex x e) :
    other x e ∈ G.neighbors x := by
  obtain he := adjacent G e.val
  change dst G e ∈ G.neighbors (src G e) at he
  unfold other
  split
  · rename_i eq; simpa [eq] using he
  · rename_i ne
    obtain eq := h.resolve_left ne
    exact eq ▸ G.symmetric _ _ he

private theorem edge_other {x : Fin n} {e : Edge G} (h : atVertex x e) :
    e.val.val = edge x (other x e) := by
  have lt : src G e < dst G e := e.property
  change (src G e,dst G e) = _
  unfold other
  split
  · rename_i eq; simp [edge,← eq,le_of_lt lt]
  · rename_i ne
    have eq := h.resolve_left ne
    simp [edge,← eq,not_le_of_gt lt]

theorem incident_card (x : Fin n) :
    (Finset.univ.filter (atVertex (G := G) x)).card = 3 := by
  classical
  let star := Finset.univ.filter (atVertex (G := G) x)
  let bij : ↥star ≃ ↥(G.neighbors x).toFinset := {
    toFun := fun e => ⟨other x e.val,List.mem_toFinset.mpr (other_adj (Finset.mem_filter.mp e.property).2)⟩
    invFun := fun y => ⟨undirected (dartOf G (List.mem_toFinset.mp y.property)), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by unfold atVertex src dst; rw [edge_pair]; change (edge x y.val).1 = x ∨ (edge x y.val).2 = x; unfold edge; split <;> simp⟩⟩
    left_inv := fun e => by
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact (edge_pair _).trans (edge_other (Finset.mem_filter.mp e.property).2).symm
    right_inv := fun y => by
      apply Subtype.ext
      dsimp only [other,src,dst]
      rw [edge_pair]
      change (if (edge x y.val).1 = x then (edge x y.val).2 else (edge x y.val).1) = y.val
      unfold edge; split <;> simp_all }
  exact (Fintype.card_coe star).symm.trans ((Fintype.card_congr bij).trans
    ((Fintype.card_coe _).trans ((List.toFinset_card_of_nodup (G.simple x).1).trans (G.cubic x))))

private theorem external_card {x y : Fin n} (xy : y ∈ G.neighbors x) :
    (Finset.univ.filter (fun e : Edge G => atVertex x e ∧ ¬atVertex y e)).card = 2 := by
  classical
  let base := undirected (dartOf G xy)
  have bx : atVertex x base := by unfold atVertex src dst base; rw [edge_pair]; change (edge x y).1 = x ∨ (edge x y).2 = x; unfold edge; split <;> simp
  have by' : atVertex y base := by unfold atVertex src dst base; rw [edge_pair]; change (edge x y).1 = y ∨ (edge x y).2 = y; unfold edge; split <;> simp
  have ne : x ≠ y := unequal G (dartOf G xy)
  have both {e : Edge G} (hx : atVertex x e) (hy : atVertex y e) : e = base := by
    apply Subtype.ext; apply Subtype.ext
    rw [edge_other hx,edge_pair]
    change edge x (other x e) = edge x y
    have ny := Ne.symm ne
    congr 1
    unfold other
    rcases hx with h|h <;> rcases hy with j|j <;> simp_all
  have eq : Finset.univ.filter (fun e : Edge G => atVertex x e ∧ ¬atVertex y e) =
      (Finset.univ.filter (atVertex x)).erase base := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    exact ⟨fun ⟨h,k⟩ => ⟨fun eq => k (eq ▸ by'),h⟩,fun ⟨k,h⟩ => ⟨h,fun j => k (both h j)⟩⟩
  rw [eq,Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bx⟩),incident_card]

/-- For the local 0,0 / 1,1 configuration the move replaces two actual
edges by two actual edges without changing any other edge. -/
theorem rhombus_card (P : Bipartition G) (q : Fin n → ℚ) {x y : Fin n}
    (xy : y ∈ G.neighbors x) (black : P.part x = false) (white : P.part y = true)
    (add : ∀ e : Edge G, atVertex x e → ¬atVertex y e → load P q e = 0)
    (drop : ∀ e : Edge G, atVertex y e → ¬atVertex x e → load P q e = 1) :
    (Finset.univ.filter (fun e : Edge G => 0 < load P (rhombusPotential q x y) e)).card =
    (Finset.univ.filter (fun e : Edge G => 0 < load P q e)).card := by
  classical
  let A := Finset.univ.filter (fun e : Edge G => atVertex x e ∧ ¬atVertex y e)
  let B := Finset.univ.filter (fun e : Edge G => atVertex y e ∧ ¬atVertex x e)
  let keep := Finset.univ.filter (fun e : Edge G => (atVertex x e ↔ atVertex y e) ∧ 0 < load P q e)
  have disjA : Disjoint A keep := Finset.disjoint_left.mpr (by simp [A,keep]; tauto)
  have disjB : Disjoint B keep := Finset.disjoint_left.mpr (by simp [B,keep]; tauto)
  have newSet : Finset.univ.filter (fun e : Edge G => 0 < load P (rhombusPotential q x y) e) = A ∪ keep := by
    ext e
    by_cases a : atVertex x e <;> by_cases b : atVertex y e <;>
      simp [A,keep,rhombus_load P q black white,a,b,add,drop]
  have oldSet : Finset.univ.filter (fun e : Edge G => 0 < load P q e) = B ∪ keep := by
    ext e
    by_cases a : atVertex x e <;> by_cases b : atVertex y e <;> simp [B,keep,a,b,add,drop]
  rw [newSet,oldSet,Finset.card_union_of_disjoint disjA,Finset.card_union_of_disjoint disjB,
    show A.card = 2 from external_card xy,show B.card = 2 from external_card (G.symmetric _ _ xy)]

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.rhombus_card
