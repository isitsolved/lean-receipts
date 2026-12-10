import HeZhangSphere.StrictCut
import HeZhangSphere.Lower

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} (G : Map n)

/-- Actual graph edges associated to a chosen family of dual arcs. -/
noncomputable def primalEdges (U : Finset (Edge G)) : List (Fin n × Fin n) :=
  U.toList.map (fun e => e.val.val)

theorem primalEdges_mem {U : Finset (Edge G)} {e : Edge G} :
    edge (src G e) (dst G e) ∈ primalEdges G U ↔ e ∈ U := by
  unfold primalEdges src dst edge
  rw [if_pos (le_of_lt e.property)]
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    have same : a = e := Subtype.ext (Subtype.ext eq)
    simpa [same] using ha
  · intro h; exact List.mem_map.mpr ⟨e,by simpa using h,rfl⟩

/-- This bridge from the manuscript uses cuts only when both shores are
connected. Pure-vertex counts use the actual incidence lists. -/
theorem forcing_of_cut_imbalance (P : Bipartition G) (U : Finset (Edge G))
    (reject : ∀ s : Face G → Bool, (∃ f, s f = true) → (∃ f, s f = false) →
      ConnectedSide (fun f => s f = true) → ConnectedSide (fun f => s f = false) →
      (∀ e ∈ U, s (tail P e) = true → s (head P e) = true) → ∃ b, charge P s b ≠ 0) :
    forcing G (primalEdges G U) := by
  by_contra h
  obtain ⟨s,hi,lo,conn,conn',noExit,balanced⟩ := balanced_cut_of_not_forcing P _ h
  obtain ⟨b,bad⟩ := reject s hi lo conn conn' (fun e he => noExit e ((primalEdges_mem G).mpr he))
  exact bad (balanced b)

theorem size_of_cut_imbalance (P : Bipartition G) (U : Finset (Edge G))
    (reject : ∀ s : Face G → Bool, (∃ f, s f = true) → (∃ f, s f = false) →
      ConnectedSide (fun f => s f = true) → ConnectedSide (fun f => s f = false) →
      (∀ e ∈ U, s (tail P e) = true → s (head P e) = true) → ∃ b, charge P s b ≠ 0) :
    cfSize G U.card := by
  refine ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
    by simp [primalEdges],?_,forcing_of_cut_imbalance G P U reject⟩
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact ⟨a.property,adjacent G a.val⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.size_of_cut_imbalance
