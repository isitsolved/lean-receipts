import HeZhangSphere.BondCircuit
import HeZhangSphere.DualTriangles
import HeZhangSphere.GraphMatching

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped Matrix
variable {n : ℕ} {G : Map n}

def boundaryGraph (s : Face G → Bool) : SimpleGraph (Fin n) where
  Adj := BoundaryAdjacent s
  symm := by
    rintro a b ⟨d,gate,h⟩
    exact ⟨d,gate,h.symm⟩
  loopless := by
    rintro v ⟨d,_,h|h⟩ <;> exact unequal G d.val (h.1.trans h.2.symm)

noncomputable def incidentBondEdges (s : Face G → Bool) (x : Fin n) : Finset (Edge G) := by
  classical exact Finset.univ.filter (fun e => BondEdge s e ∧ atVertex x e)

theorem even_boundary_degree (s : Face G → Bool) (x : Fin n) :
    (incidentBondEdges s x).card = 0 ∨ (incidentBondEdges s x).card = 2 := by
  classical
  let A := incidence (K := ZMod 2) (src G) (dst G)
  let B := incidence (K := ZMod 2) (left G) (right G)
  let p (f : Face G) : ZMod 2 := if s f then 1 else 0
  let z (e : Edge G) := B.mulVecLin p e
  have zero : Aᵀ.mulVecLin z = 0 :=
    LinearMap.mem_ker.mp ((dual_exactness (K := ZMod 2) G).le (LinearMap.mem_range_self _ p))
  have value (e : Edge G) : z e = if BondEdge s e then 1 else 0 := by
    rw [show z e = p (left G e) - p (right G e) from incidence_apply _ _ _ _]
    cases a : s (left G e) <;> cases b : s (right G e) <;> simp [p,BondEdge,a,b]
  have point (e : Edge G) : A e x * z e = if e ∈ incidentBondEdges s x then 1 else 0 := by
    have ne : src G e ≠ dst G e := unequal G e.val
    by_cases gate : BondEdge s e <;> by_cases l : src G e = x <;> by_cases r : dst G e = x
    all_goals
      first
      | exact False.elim (ne (l.trans r.symm))
      | simp [A,incidence,value,incidentBondEdges,atVertex,gate,l,r]
  have sum := congrFun zero x
  change (∑ e, A e x * z e) = 0 at sum
  simp_rw [point] at sum
  rw [← Finset.sum_filter] at sum
  have fil : Finset.univ.filter (· ∈ incidentBondEdges s x) = incidentBondEdges s x := by ext v; simp
  rw [fil,Finset.sum_const,nsmul_eq_mul,mul_one] at sum
  have bound := Finset.card_le_card (show incidentBondEdges s x ⊆ Finset.univ.filter (atVertex (G := G) x) by
    intro e h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.2⟩)
  rw [incident_card] at bound
  have mod := (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).1 sum
  omega

theorem boundary_graph_neighbor_count (s : Face G → Bool) (x : Fin n) :
    ((boundaryGraph s).neighborSet x).ncard = (incidentBondEdges s x).card := by
  classical
  let W := (boundaryGraph s).neighborSet x
  let E := incidentBondEdges s x
  have other (e : ↥E) : ∃ y : ↥W,
      (src G e.val = x ∧ dst G e.val = y.val) ∨ (src G e.val = y.val ∧ dst G e.val = x) := by
    obtain ⟨_,hit,on⟩ := Finset.mem_filter.mp e.property
    rcases on with q|q
    · exact ⟨⟨dst G e.val,⟨e.val,hit,Or.inl ⟨q,rfl⟩⟩⟩,Or.inl ⟨q,rfl⟩⟩
    · exact ⟨⟨src G e.val,⟨e.val,hit,Or.inr ⟨rfl,q⟩⟩⟩,Or.inr ⟨rfl,q⟩⟩
  let f (e : ↥E) := (other e).choose
  have endpoints {e : ↥E} :
      atVertex x e.val ∧ atVertex (f e).val e.val := by
    have q := (other e).choose_spec
    rcases q with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨Or.inl a,Or.inr b⟩
    · exact ⟨Or.inr b,Or.inl a⟩
  have inj : Function.Injective f := by
    intro e g eq
    have ne : x ≠ (f e).val := fun h => (boundaryGraph s).loopless x
      (by have hx : (boundaryGraph s).Adj x (f e).val := (f e).property; rw [←h] at hx; exact hx)
    exact Subtype.ext (primal_pair_unique ne endpoints.1 endpoints.2 endpoints.1 (eq.symm ▸ endpoints.2))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨e,ed,adj⟩ := y.property
    have atX : atVertex x e := adj.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    let z : ↥E := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ed,atX⟩⟩
    refine ⟨z,Subtype.ext ?_⟩
    rcases adj with ⟨a,b⟩|⟨a,b⟩ <;> rcases (other z).choose_spec with ⟨c,d⟩|⟨c,d⟩
    · exact d.symm.trans b
    · exact False.elim (unequal G e.val (a.trans d.symm))
    · exact False.elim (unequal G e.val (c.trans b.symm))
    · exact c.symm.trans a
  letI : Fintype ↥W := Fintype.ofFinite _
  have cardinal := Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Fintype.card_coe] at cardinal
  change W.ncard = E.card
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  exact cardinal.symm

theorem boundary_graph_cycles (s : Face G → Bool) : (boundaryGraph s).IsCycles := by
  intro x nonempty
  have h := boundary_graph_neighbor_count s x
  rcases even_boundary_degree s x with z|t
  · have h0 : ((boundaryGraph s).neighborSet x).ncard = 0 := h.trans z
    have empty := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
    exact False.elim (nonempty.ne_empty empty)
  · exact h.trans t

theorem bond_is_simple_cycle (s : Face G → Bool)
    (ct : ConnectedSide (fun f => s f = true)) (cf : ConnectedSide (fun f => s f = false))
    {e : Edge G} (cross : BondEdge s e) :
    ∃ p : (boundaryGraph s).Walk (src G e) (src G e), p.IsCycle ∧
      ∀ (d : Edge G), BondEdge s d ↔ s(src G d,dst G d) ∈ p.edges := by
  classical
  let H := boundaryGraph s
  let C := H.connectedComponentMk (src G e)
  have start : src G e ∈ C.supp := (C.mem_supp_iff _).2 rfl
  have nonempty : (H.neighborSet (src G e)).Nonempty :=
    ⟨dst G e,⟨e,cross,Or.inl ⟨rfl,rfl⟩⟩⟩
  have cyc := boundary_graph_cycles s
  obtain ⟨p,pc,supp⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp start nonempty
  have path {v : Fin n} (h : Reach (BoundaryAdjacent s) [] (src G e) v) : H.Reachable (src G e) v := by
    induction h with
    | start _ => exact .refl _
    | step _ adj _ ih => exact ih.trans (show H.Adj _ _ from adj).reachable
  refine ⟨p,pc,fun d => ?_⟩
  rw [←p.mem_edges_toSubgraph,SimpleGraph.Subgraph.mem_edgeSet]
  constructor
  · intro hd
    obtain ⟨du,_⟩ := bond_boundary_connected s ct cf cross d hd
    have same : src G d ∈ C.supp := (C.mem_supp_iff _).2 (SimpleGraph.ConnectedComponent.eq.2 (path du).symm)
    have vin : src G d ∈ p.support := p.mem_verts_toSubgraph.mp (supp.symm ▸ same)
    have adj : H.Adj (src G d) (dst G d) := ⟨d,hd,Or.inl ⟨rfl,rfl⟩⟩
    have current := pc.ncard_neighborSet_toSubgraph_eq_two vin
    have full := cyc (show (H.neighborSet (src G d)).Nonempty from ⟨_,adj⟩)
    have eq := Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset (src G d))
      (by rw [current,full])
    change dst G d ∈ p.toSubgraph.neighborSet (src G d)
    exact eq ▸ (show dst G d ∈ H.neighborSet (src G d) from adj)
  · intro hd
    obtain ⟨f,b,ends⟩ := (show H.Adj (src G d) (dst G d) from p.toSubgraph.adj_sub hd)
    have x : atVertex (src G d) f := ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have y : atVertex (dst G d) f := ends.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    exact primal_pair_unique (unequal G d.val) x y (Or.inl rfl) (Or.inr rfl) ▸ b

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.even_boundary_degree
#print axioms HeZhang.FacialMap.Sphere.boundary_graph_cycles
#print axioms HeZhang.FacialMap.Sphere.bond_is_simple_cycle
