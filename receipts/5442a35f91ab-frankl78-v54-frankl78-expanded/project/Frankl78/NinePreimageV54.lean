import Frankl78.HeavyAvoidV54
namespace Frankl78.Eight51
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3000000

theorem count77 {F : Family α} (R : Root F) {Z : Family α} {T S M : Finset α}
    (hz : Z⊆F) (ht : (T∩M).card=3) (hsub : ∀ B∈Z,B⊆M)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hs : 3≤(S∩M).card) :
    let P := Z.filter (fun B=>B∪T=S)
    2*P.card + 21 ≤ 7*(S∩M).card + (if T=S then 4 else 0) := by
  let P := Z.filter (fun B=>B∪T=S)
  let U := S∩M
  let X := T∩M
  have hX : X.card=3 := ht
  have hor : ∀ B∈P, B⊆U ∧ T⊆S ∧ U\B⊆X := by
    intro B hb
    obtain ⟨hB,he⟩ := Finset.mem_filter.mp hb
    refine ⟨Finset.subset_inter (he ▸ (Finset.subset_union_left : B⊆B∪T)) (hsub B hB),
      he ▸ (Finset.subset_union_right : T⊆B∪T),?_⟩
    intro x hx
    obtain ⟨hxU,hxB⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxS,hxM⟩ := Finset.mem_inter.mp hxU
    rw [←he] at hxS
    exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hxS).resolve_left hxB,hxM⟩
  have hi : Set.InjOn (fun B=>U\B) (↑P : Set (Finset α)) := by
    intro B hB C hC he
    change U\B=U\C at he
    have hbu := (hor B hB).1
    have hcu := (hor C hC).1
    ext x
    have hx := congrArg (fun D : Finset α=>x∈D) he
    simp only [Finset.mem_sdiff] at hx
    constructor
    · intro hb
      by_contra hn
      exact (Iff.of_eq hx).mpr ⟨hbu hb,hn⟩ |>.2 hb
    · intro hc
      by_contra hn
      exact (Iff.of_eq hx).mp ⟨hcu hc,hn⟩ |>.2 hc
  have h8 : P.card ≤ 8 := by
    have h : P.card ≤ X.powerset.card := Finset.card_le_card_of_injOn (fun B=>U\B)
      (fun B hb=>Finset.mem_powerset.mpr (hor B hb).2.2) hi
    rw [Finset.card_powerset,hX] at h
    exact h
  change 2*P.card+21 ≤ 7*U.card + (if T=S then 4 else 0)
  change 3≤U.card at hs
  by_cases hu3 : U.card=3
  · have h:= (count ht (S:=S) hsub hr hs).2
    change P.card+12≤4*U.card+(if T=S then 2 else 0) at h
    split_ifs at * <;> omega
  have hne : ∀ B∈P,B≠∅ := by
    intro B hb he
    have h := (Finset.mem_filter.mp hb).2
    rw [he,Finset.empty_union] at h
    have heq : X=U := by unfold X U;rw [h]
    rw [heq] at hX
    omega
  by_cases hu4 : U.card=4
  · have hs' : P⊆insert U ((crownTriplesV22 F).filter (fun A=>A⊆U)) := by
      intro B hb
      have hU:=(hor B hb).1
      have h3:=hr B (Finset.mem_filter.mp hb).1 (hne B hb)
      by_cases he : B=U
      · exact Finset.mem_insert.mpr (Or.inl he)
      have hlt: B.card<U.card := lt_of_not_ge (fun h=>he (Finset.eq_of_subset_of_card_le hU h))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hz (Finset.mem_filter.mp hb).1,by omega⟩,hU⟩))
    have hh:=(Finset.card_le_card hs').trans (Finset.card_insert_le _ _)
    have h:=tiny_triples_v50 R U (by omega)
    omega
  by_cases hu5 : U.card=5
  · have h : P.card ≤ (X.powerset.erase X).card := by
      apply Finset.card_le_card_of_injOn (fun B=>U\B) _ hi
      intro B hb
      have h3:=hr B (Finset.mem_filter.mp hb).1 (hne B hb)
      have he:=Finset.card_sdiff_add_card_eq_card (hor B hb).1
      exact Finset.mem_erase.mpr ⟨fun h=>by change U\B=X at h;rw [h] at he;omega,Finset.mem_powerset.mpr (hor B hb).2.2⟩
    have he:=Finset.card_erase_add_one (show X∈X.powerset from Finset.mem_powerset.mpr (Finset.Subset.refl _))
    rw [Finset.card_powerset,hX] at he
    omega
  omega
#print axioms count77
end Frankl78.Eight51
