import Frankl78.SmallGroundV48

/-! Reindexing from an arbitrary ambient type to its actual support.
The size cap is retained in both statements. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]

theorem target78_on_seven_v48 [Fintype α] (hn : Fintype.card α ≤ 7) : Target78 α := by
  apply target78_iff_no_root.mpr
  intro F R
  have h := root_ge_eight_v48 R
  have h' := Finset.card_le_univ (activeGround F)
  omega

/-- A half point on the active subtype pulls back to the original family. -/
theorem half_on_support_v48 {F : Family α} (hU : UC F) (hN : HasNonemptyMember F)
    (h78 : F.card ≤ 78) (h : Target78 ↥(activeGround F)) : HalfPoint F := by
  classical
  let U := activeGround F
  let f (T : Finset α) : Finset ↥U := Finset.univ.filter (fun x => x.val ∈ T)
  have mem (T : Finset α) (x : ↥U) : x ∈ f T ↔ x.val ∈ T := by simp [f]
  let G := F.image f
  have hsub (T : Finset α) (ht : T ∈ F) : T ⊆ U := crown_member_ground ht
  have hinj : Set.InjOn f (↑F : Set (Finset α)) := by
    intro T ht S hs he
    ext x
    constructor
    · intro hx
      let u : ↥U := ⟨x,hsub T ht hx⟩
      exact (mem S u).mp (he ▸ (mem T u).mpr hx)
    · intro hx
      let u : ↥U := ⟨x,hsub S hs hx⟩
      exact (mem T u).mp (he.symm ▸ (mem S u).mpr hx)
  have hc : G.card = F.card := Finset.card_image_of_injOn hinj
  have hgu : UC G := by
    intro P hp Q hq
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hq
    apply Finset.mem_image.mpr
    refine ⟨T ∪ S,hU T ht S hs,?_⟩
    ext x
    simp only [mem,Finset.mem_union]
  have hgn : HasNonemptyMember G := by
    obtain ⟨x,T,ht,hx⟩ := hN
    let u : ↥U := ⟨x,hsub T ht hx⟩
    exact ⟨u,f T,Finset.mem_image.mpr ⟨T,ht,rfl⟩,(mem T u).mpr hx⟩
  obtain ⟨x,_,hx⟩ := h G hgu hgn (le_trans hc.le h78)
  have hf : freq G x ≤ freq F x.val := by
    have hs : column G x ⊆ (column F x.val).image f := by
      intro T ht
      obtain ⟨hg,hxT⟩ := Finset.mem_filter.mp ht
      obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_image.mpr ⟨S,Finset.mem_filter.mpr ⟨hS,(mem S x).mp hxT⟩,rfl⟩
    exact le_trans (Finset.card_le_card hs) Finset.card_image_le
  exact ⟨x.val,mem_activeGround.mp x.property,by omega⟩

theorem frankl78_at_most_seven_v48 {F : Family α} (hU : UC F)
    (hN : HasNonemptyMember F) (h78 : F.card ≤ 78)
    (hn : (activeGround F).card ≤ 7) : HalfPoint F :=
  half_on_support_v48 hU hN h78 (target78_on_seven_v48 (by simpa using hn))

#print axioms frankl78_at_most_seven_v48
end Frankl78
