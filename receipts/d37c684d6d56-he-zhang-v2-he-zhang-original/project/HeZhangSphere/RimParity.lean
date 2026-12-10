import HeZhangSphere.RimDegree

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : Nat} {G : Map n}

/-- An alternating face has even interior size after the endpoints of
matching edges that leave the shore are removed. -/
theorem sector_parity (M : Perfect G) (R : Fin n → Bool) {f : Face G} (alt : alternating M f.val) :
    ∃ k : ℕ, sectors R f = (border R M f).card + 2*k := by
  classical
  let T := f.val.toFinset.filter (fun v => R v = true ∧ R (M.mate v) = true)
  let S := f.val.toFinset.filter (fun v => R v = true)
  have eq : S = border R M f ∪ T := by
    ext v
    cases h : R (M.mate v) <;> simp [S,border,T,h]
  have disj : Disjoint (border R M f) T := Finset.disjoint_left.mpr (fun v h k => by
    have b := (Finset.mem_filter.mp h).2.2
    have z := (Finset.mem_filter.mp k).2.2
    simp [b] at z)
  have h := closed_even M T (fun v hv => by
    obtain ⟨vf,rv,rm⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (alternating_closed alt (List.mem_toFinset.mp vf)),
      rm,by rwa [M.invol]⟩)
  obtain ⟨k,hk⟩ := h
  have size : sectors R f = (border R M f).card + T.card :=
    (congrArg Finset.card eq).trans (Finset.card_union_of_disjoint disj)
  exact ⟨k,by omega⟩

theorem cross_has_mixed {R : Fin n → Bool} {f : Face G} {u v : Fin n}
    (a : R u = true) (b : R v = false) (uf : u ∈ f.val) (vf : v ∈ f.val) :
    f ∈ mixedFaces G R := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,fun h => ?_⟩
  rcases Finset.mem_union.mp h with h|h
  · have := (Finset.mem_filter.mp h).2 v vf
    simp_all
  · have := (Finset.mem_filter.mp h).2 u uf
    simp_all

/-- Exactly zero or one of the gates in a given face uses one specified
matching when the rest of its two-edge rim is known. -/
theorem border_le_gates (M : Perfect G) (R : Fin n → Bool) {f : Face G} (alt : alternating M f.val) :
    (border R M f).card ≤ ((gateEdges G R).filter (fun e => f ∈ sides e)).card := by
  classical
  have hit (v : ↥(border R M f)) :
      ∃ e ∈ (gateEdges G R).filter (fun e => f ∈ sides e), atVertex v.val e := by
    obtain ⟨vf,yes,no⟩ := Finset.mem_filter.mp v.property
    have tt : Touch f.val v.val (M.mate v.val) := by
      obtain ⟨d,hd,h|h⟩ := alt v (List.mem_toFinset.mp vf)
      · have eq : d = (v.val,M.mate v.val) := Prod.ext h.1 h.2
        exact Or.inl (eq ▸ hd)
      · have eq : d = (M.mate v.val,v.val) := Prod.ext h.2 h.1
        exact Or.inr (eq ▸ hd)
    obtain ⟨e,eg,es,ev,_⟩ := gate_of_touch (R := R) tt (by simp [yes,no])
    exact ⟨e,Finset.mem_filter.mpr ⟨eg,es⟩,ev⟩
  let p (v : ↥(border R M f)) : ↥((gateEdges G R).filter (fun e => f ∈ sides e)) :=
    ⟨(hit v).choose,(hit v).choose_spec.1⟩
  have inj : Function.Injective p := by
    intro u v eq
    have gu := (hit u).choose_spec
    have gv := (hit v).choose_spec
    obtain ⟨_,_,_,uniq⟩ := inner_endpoint (Finset.mem_filter.mp gu.1).1
    have eq' : (hit u).choose = (hit v).choose := congrArg Subtype.val eq
    exact Subtype.ext ((uniq u gu.2 (Finset.mem_filter.mp u.property).2.1).trans
      (uniq v (eq'.symm ▸ gv.2) (Finset.mem_filter.mp v.property).2.1).symm)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective p inj

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.sector_parity
#print axioms HeZhang.FacialMap.Sphere.Disk.border_le_gates
