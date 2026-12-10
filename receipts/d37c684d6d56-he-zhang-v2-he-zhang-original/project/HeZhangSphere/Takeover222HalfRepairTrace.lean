import HeZhangSphere.Takeover222HalfRepairBond

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private arrival_ascending_data rooted_arm_walk ascending_lists_bounds
  Branch222.RelayWalk.join Branch222.RelayWalk.last_slot Branch222.SourceRhombusOnWalk.move
  from HeZhangSphere.Branch222FractionalCutTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A source half-walk can be built with the exact consecutive outward
rhombi of the ray ending at the specified integer saddle wedge. -/
theorem saddle_half_walk_on_ray {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    (root : c r = 0) {i : ZMod 3} (ine : i ≠ 0)
    {q : Face G} (qs : 2 ≤ arity P r q) {z : Fin n} (wedge : LowWedge P r q z) :
    ∃ (base : Fin n) (k : ℕ) (vs : List (Face G)) (es : List (Edge G)),
      ArmEnds P r base q z ∧ height P r (corner q) = 6*(k+1) ∧
      RelayWalk P r c 0 i r q vs es ∧ vs.Nodup ∧ es.length = 2*(k+1) ∧
      vs.map (relayRank P r c i) = List.range' 1 (es.length+1) ∧
      OneRemovalPerLayer P r es ∧
      (∀ j ≤ k, ∃ p u, vs[2*j]? = some p ∧ Arm P r base j p u) ∧
      (∀ j ≤ k, Nonempty (SourceRhombusOnWalk P r j vs es)) ∧
      (∃ tr : SourceRhombusOnWalk P r k vs es, tr.finish = q ∧ tr.white = z) := by
  obtain ⟨base,_,_,ends⟩ := saddle_wedge_on_terminal_arm P r qs wedge
  obtain ⟨k,p,u,arm,arr,dead⟩ := ends
  have ir : i ≠ c r := root ▸ ine
  obtain ⟨vs,es,walk,span,len,trace,moves⟩ := rooted_arm_walk P r proper ir arm
  let fan := arm.fan P r
  obtain ⟨g,e,d,cp,gi,cq,eside,dside,atE,atD,new,old,gh⟩ :=
    arrival_ascending_data P r fan arr proper ir
  let step : RelayWalk P r c (c r) i p q [p,g,q] [e,d] :=
    .cons eside (.inl ⟨cp,gi,new⟩) (.cons dside (.inr ⟨gi,cq,old⟩) (.nil q))
  have joined := Branch222.RelayWalk.join P r walk step
  have heightP : height P r (corner p) = 6*k := by
    exact Branch600.arm_height P r arm
  have heightQ : height P r (corner q) = 6*(k+1) := by rw [arr.unitRise,heightP]; omega
  have count := congrArg List.length span
  simp only [List.length_map,List.length_range'] at count
  have len' : (es++[e,d]).length = 2*(k+1) := by simp [len]; omega
  have span' : (vs++[g,q]).map (relayRank P r c i) = List.range' 1 ((es++[e,d]).length+1) := by
    simp only [List.map_append,span,List.map_cons,List.map_nil,List.length_append,List.length_cons,List.length_nil]
    have gl : relayRank P r c i g = 1+1*(es.length+1) := by simp [relayRank,gi,gh,heightQ,len]; omega
    have ql : relayRank P r c i q = 1+1*(es.length+1)+1 := by
      simp [relayRank,cq,ir.symm,heightQ,len]; omega
    have tail : [1+1*(es.length+1),1+1*(es.length+1)+1] = List.range' (1+1*(es.length+1)) 2 := by
      simp [List.range'_succ]
    rw [gl,ql,tail,List.range'_append]
  have nd : (vs++[g,q]).Nodup := List.Nodup.of_map (relayRank P r c i) (by rw [span']; exact List.nodup_range')
  have strict : (vs++[g,q]).Pairwise (fun a b => relayRank P r c i a < relayRank P r c i b) := by
    rw [← List.pairwise_map,span']
    exact List.pairwise_lt_range'
  have once : OneRemovalPerLayer P r (es++[e,d]) :=
    fun a ha sel => (ascending_lists_bounds P r joined strict a ha sel).2
  let terminal : SourceRhombusOnWalk P r k (vs++[g,q]) (es++[e,d]) := by
    have start := Branch222.RelayWalk.last_slot P r walk
    rw [len] at start
    refine ⟨p,q,u,z,fan,arr,e,d,atE,atD,(List.getElem?_append_left (by omega)).trans start,?_,?_,?_⟩
    · rw [List.getElem?_append_right (by omega),show 2*k+2-vs.length = 1 by omega]
      rfl
    · rw [List.getElem?_append_right (by omega),show 2*k-es.length = 0 by omega]
      rfl
    · rw [List.getElem?_append_right (by omega),show 2*k+1-es.length = 1 by omega]
      rfl
  refine ⟨base,k,vs++[g,q],es++[e,d],⟨k,p,u,arm,arr,dead⟩,heightQ,root ▸ joined,nd,len',span',once,?_,?_,
    terminal,rfl,rfl⟩
  · intro j hj
    obtain ⟨a,b,slot,on⟩ := trace j hj
    exact ⟨a,b,(List.getElem?_append_left (by omega)).trans slot,on⟩
  · intro j hj
    by_cases eq : j = k
    · exact ⟨eq ▸ terminal⟩
    obtain ⟨tr⟩ := moves j (by omega)
    exact ⟨Branch222.SourceRhombusOnWalk.move P r tr (List.getElem?_append_left (by omega)) (List.getElem?_append_left (by omega))
      (List.getElem?_append_left (by omega)) (List.getElem?_append_left (by omega))⟩

#print axioms saddle_half_walk_on_ray

end HeZhang.FacialMap.Sphere.Branch222
