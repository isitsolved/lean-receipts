import HeZhangSphere.Takeover222CompleteSourceTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open private Branch222.RelayWalk.join from HeZhangSphere.Branch222FractionalCutTrace
open private traced_source_extend from HeZhangSphere.Takeover222CompleteSourceTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Extending a ranked source walk through an explicit entrance keeps
the actual entrance edge as well as all earlier face and edge slots. -/
theorem traced_source_extend_first {allowed : Edge G → Prop} {c : Face G → ZMod 3}
    {i j : ZMod 3} (ne : i ≠ j) {x y z t : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (pre : RelayWalk P r c i j x y vs es)
    (ord : vs.map (relayRank P r c j) = List.range' 1 (es.length+1))
    (iy : c y = i)
    (entry : RankedTracedArc P r allowed c i j y z)
    (suffix : RankedTracedPath P r allowed c i j z t) :
    ∃ as ds, RelayWalk P r c i j x t as ds ∧
      as.map (relayRank P r c j) = List.range' 1 (ds.length+1) ∧
      (∀ k < vs.length, as[k]? = vs[k]?) ∧ (∀ k < es.length, ds[k]? = es[k]?) ∧
      (∀ e ∈ ds, e ∈ es ∨ allowed e) ∧
      ∃ e ∈ ds, sides e = {y,z} ∧ ¬selected P r e := by
  obtain ⟨⟨e,side,tag,record⟩,rise⟩ := entry
  have new : c y = i ∧ c z = j ∧ ¬selected P r e := tag.resolve_right (fun old => ne (iy.symm.trans old.1))
  have step : RelayWalk P r c i j y z [y,z] [e] := .cons side (.inl new) (.nil _)
  have whole := Branch222.RelayWalk.join P r pre step
  have yRank := pre.end_rank P r ord
  have zRank : relayRank P r c j z = 1+(es.length+1) := by omega
  have ranges : (vs++[z]).map (relayRank P r c j) = List.range' 1 ((es++[e]).length+1) := by
    simp only [List.map_append,ord,List.map_cons,List.map_nil,zRank,List.length_append,
      List.length_cons,List.length_nil]
    have tail : [1+(es.length+1)] = List.range' (1+(es.length+1)) 1 := by simp
    rw [tail]
    simpa only [Nat.one_mul,Nat.zero_add,Nat.add_assoc] using
      (List.range'_append (s := 1) (m := es.length+1) (n := 1) (step := 1))
  obtain ⟨as,ds,walk,order,keptV,keptE,has⟩ := traced_source_extend P r whole ranges suffix
  have inWalk : e ∈ ds := by
    have idx : es.length < (es++[e]).length := by simp
    refine List.mem_iff_getElem?.mpr ⟨es.length,(keptE _ idx).trans ?_⟩
    simp [List.getElem?_append]
  refine ⟨as,ds,walk,order,?_,?_,?_,e,inWalk,side,new.2.2⟩
  · intro k hk
    exact (keptV k (by simp; omega)).trans (List.getElem?_append_left hk)
  · intro k hk
    exact (keptE k (by simp; omega)).trans (List.getElem?_append_left hk)
  · intro d dm
    rcases has d dm with earlier|tail
    · rcases List.mem_append.mp earlier with inPrefix|atEntry
      · exact .inl inPrefix
      · exact .inr ((List.mem_singleton.mp atEntry).symm ▸ record)
    · exact .inr tail

#print axioms traced_source_extend_first

end HeZhang.FacialMap.Sphere.Branch222
