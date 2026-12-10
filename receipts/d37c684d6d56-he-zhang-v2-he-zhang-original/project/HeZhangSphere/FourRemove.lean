import HeZhangSphere.FourThreeColor
import HeZhangSphere.Branch600FourCaps

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

def removedSide (R : Fin n → Bool) (U : Finset (Fin n)) (v : Fin n) :=
  R v && decide (v ∉ U)

theorem perimeter_remove (R : Fin n → Bool) (U : Finset (Fin n)) (sub : ∀ v ∈ U, R v = true) :
    boundaryLength (G := G) (removedSide R U) +
      2 * ((gateEdges G R).filter (fun e => src G e ∈ U ∨ dst G e ∈ U)).card =
      boundaryLength (G := G) R + boundaryLength (G := G) (fun v => decide (v ∈ U)) := by
  classical
  let T := removedSide R U
  let S (v : Fin n) := decide (v ∈ U)
  let I (s : Finset (Edge G)) (e : Edge G) : ℕ := if e ∈ s then 1 else 0
  let picked := (gateEdges G R).filter (fun e => src G e ∈ U ∨ dst G e ∈ U)
  have each (e : Edge G) : I (gateEdges G T) e + 2*I picked e = I (gateEdges G R) e + I (gateEdges G S) e := by
    have x := sub (src G e)
    have y := sub (dst G e)
    by_cases a : src G e ∈ U <;> by_cases b : dst G e ∈ U <;>
      cases c : R (src G e) <;> cases d : R (dst G e) <;>
      simp [I,T,S,picked,removedSide,Finset.mem_filter,gateEdges_iff,a,b,c,d] at x y ⊢
  have sum := Finset.sum_congr (rfl (a := (Finset.univ : Finset (Edge G)))) (fun e _ => each e)
  have card (s : Finset (Edge G)) : (∑ e, I s e) = s.card := by simp [I]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,card,gateEdges_card_eq] at sum
  exact sum

theorem remove_two_inside {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (sep : ∀ e ∈ gateEdges G R, ∀ d ∈ gateEdges G R, ∀ x : Fin n, atVertex x e → atVertex x d → e = d)
    {b : Face G} (mixed : b ∈ mixedFaces G R) (two : sectors R b = 2) :
    let U := b.val.toFinset.filter (fun v => R v)
    let T := removedSide R U
    boundaryLength (G := G) T = 4 ∧ (vertices R).card = (vertices T).card + 2 ∧
      vertices (fun v => !R v) ⊆ vertices (fun v => !T v) := by
  classical
  let U := b.val.toFinset.filter (fun v => R v)
  let T := removedSide R U
  have sub (v) (hv : v ∈ U) := (Finset.mem_filter.mp hv).2
  have count := (curvature_of_four R four).1.trans four.symm
  obtain ⟨u,v,uv,touch,arc⟩ := two_inside_arc count mixed two
  let S (x : Fin n) := decide (x ∈ U)
  have eq : U = {u,v} := by
    ext x; simpa only [U,Finset.mem_filter,List.mem_toFinset,Finset.mem_insert,Finset.mem_singleton] using arc x
  have xadj : v ∈ G.neighbors u := touch_adj (List.mem_toFinset.mp b.property) touch
  let base := undirected (dartOf G xadj)
  have card : (vertices S).card = 2 := by
    rw [show vertices S = U from by ext x; simp [vertices,S]]
    change sectors R b = 2; exact two
  have inner : innerEdges G S = {base} := by
    ext e
    have ends (x : Fin n) : S x = true ↔ x = u ∨ x = v := by simp [S,eq]
    simp only [innerEdges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,ends]
    have baseInc := dart_incident (dartOf G xadj)
    constructor
    · rintro ⟨a | a,b | b⟩
      · exact False.elim (unequal G e.val (a.trans b.symm))
      · have p : e.val.val = edge u v := by
          change (src G e,dst G e) = _
          have lt : src G e < dst G e := e.property
          rw [←a,←b,edge,if_pos lt.le]
        exact Subtype.ext (Subtype.ext (p.trans (edge_pair (dartOf G xadj)).symm))
      · have p : e.val.val = edge u v := by
          change (src G e,dst G e) = _
          have lt : src G e < dst G e := e.property
          rw [←a,←b,edge,if_neg (not_le_of_gt lt)]
        exact Subtype.ext (Subtype.ext (p.trans (edge_pair (dartOf G xadj)).symm))
      · exact False.elim (unequal G e.val (a.trans b.symm))
    · rintro rfl
      have a : src G base = u ∨ dst G base = u := baseInc.1
      have b : src G base = v ∨ dst G base = v := baseInc.2
      rcases a with a|a <;> rcases b with b|b <;> try exact False.elim (uv (a.symm.trans b))
      · exact ⟨Or.inl a,Or.inr b⟩
      · exact ⟨Or.inr b,Or.inl a⟩
  have su := cubic_shore_count (G := G) S
  rw [card,inner,Finset.card_singleton] at su
  obtain ⟨e,d,ne,gates⟩ := two_gates_at_face count mixed
  have ep : e ∈ (gateEdges G R).filter (fun z => b ∈ sides z) := by simp [gates]
  have dp : d ∈ (gateEdges G R).filter (fun z => b ∈ sides z) := by simp [gates]
  have a := Finset.mem_filter.mp ep
  have l := Finset.mem_filter.mp dp
  obtain ⟨x,xe,rx,_⟩ := inner_endpoint a.1
  obtain ⟨y,yd,ry,_⟩ := inner_endpoint l.1
  have xy : x ≠ y := fun h => ne (sep e a.1 d l.1 x xe (h ▸ yd))
  have xin : x ∈ U := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (end_on_side xe a.2),rx⟩
  have yin : y ∈ U := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (end_on_side yd l.2),ry⟩
  have ux : U = {x,y} := by
    apply (Finset.eq_of_subset_of_card_le (Finset.insert_subset xin (Finset.singleton_subset_iff.mpr yin)) _).symm
    change sectors R b ≤ _
    simp [two,xy]
  have chosen : (gateEdges G R).filter (fun k => src G k ∈ U ∨ dst G k ∈ U) = {e,d} := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨on,hit⟩
      have v : atVertex x k ∨ atVertex y k := by
        simpa only [ux,Finset.mem_insert,Finset.mem_singleton,atVertex,or_assoc,or_left_comm,or_comm] using hit
      exact v.imp (fun z => sep _ on _ a.1 _ z xe) (fun z => sep _ on _ l.1 _ z yd)
    · rintro (rfl|rfl)
      · refine ⟨a.1,?_⟩
        rcases xe with z|z
        · exact Or.inl (z.symm ▸ xin)
        · exact Or.inr (z.symm ▸ xin)
      · refine ⟨l.1,?_⟩
        rcases yd with z|z
        · exact Or.inl (z.symm ▸ yin)
        · exact Or.inr (z.symm ▸ yin)
  have per := perimeter_remove (G := G) R U sub
  rw [chosen,show ({e,d} : Finset _).card = 2 by simp [ne],four] at per
  change boundaryLength (G := G) T + _ = _ + boundaryLength (G := G) S at per
  have p : vertices R = vertices T ∪ U := by
    ext w
    by_cases h : w ∈ U
    · simp [vertices,h,sub _ h]
    · simp [vertices,T,removedSide,h]
  have dj : Disjoint (vertices T) U := by
    apply Finset.disjoint_left.mpr
    intro v hv hu
    have t := (Finset.mem_filter.mp hv).2
    simp [T,removedSide,hu] at t
  change boundaryLength (G := G) T = 4 ∧ (vertices R).card = (vertices T).card + 2 ∧ _
  refine ⟨by omega,?_,fun w hw => ?_⟩
  · rw [p,Finset.card_union_of_disjoint dj]
    change _ = _ + 2
    rw [show U.card = 2 from two]
  · have r : R w = false := by simpa [vertices] using hw
    simp [vertices,T,removedSide,r]

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.remove_two_inside
