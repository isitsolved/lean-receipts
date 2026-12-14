import Frankl78.TenExteriorV53
import Mathlib.Data.Nat.Choose.Sum
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3600000
theorem no_five_images77 {Z : Family α} {M T : Finset α}
    (h34 : 34≤Z.card) (hm : M∈Z) (hmax : ∀ A∈Z,A⊆M) (h0 : ∅∈Z)
    (hmin : ∀ A∈Z,A≠∅→3≤A.card) (hrank : crownRankSum Z+80+5≤5*Z.card+7*M.card)
    (ht : (T∩M).card≤3) (hf : (Z.image (fun A=>A∪T)).card≤5) : False := by
  let U := T∩M
  let f := fun A : Finset α=>A∪T
  let I := Z.image f
  let P := fun S=>Z.filter (fun A=>f A=S)
  let g := fun A : Finset α=>A∩T
  have hT : T∈I := Finset.mem_image.mpr ⟨∅,h0,by simp [f]⟩
  have hI : I.card≤5 := hf
  have h3 : U.card=3 := by
    have h := small_images (T:=T) hmax
    by_contra hn
    have := Nat.mul_le_mul hf (Nat.pow_le_pow_right (by decide : 0<2)
      (show (T∩M).card≤2 by unfold U at hn;omega))
    omega
  have h2 : (P T).card≤2 := by
    have hin : P T⊆{∅,U} := by
      intro A ha
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
      by_cases h : A=∅
      · simp [h]
      have hs : A⊆U := Finset.subset_inter (he ▸ (show A⊆f A from Finset.subset_union_left)) (hmax A ha)
      have he' := Finset.eq_of_subset_of_card_le hs (h3.le.trans (hmin A ha h))
      simp [he']
    have := Finset.card_insert_le (∅:Finset α) ({U}:Family α)
    rw [Finset.card_singleton] at this
    exact (Finset.card_le_card hin).trans this
  have hg : ∀ S,(P S).image g ⊆ U.powerset := by
    intro S D hd
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_powerset.mpr (fun x hx=>Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hx).2,hmax A (Finset.mem_filter.mp ha).1 (Finset.mem_inter.mp hx).1⟩)
  have hi : ∀ S,Set.InjOn g (↑(P S):Set (Finset α)) := by
    intro S A ha B hb he
    have hjoin := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    ext x
    have h1 := congrArg (fun D : Finset α=>x∈D) hjoin
    have h2 := congrArg (fun D : Finset α=>x∈D) he
    simp only [f,g,Finset.mem_union,Finset.mem_inter] at h1 h2
    tauto
  have h8 : ∀ S,(P S).card≤8 := by
    intro S
    have h := Finset.card_le_card (hg S)
    rw [Finset.card_image_of_injOn (hi S),Finset.card_powerset,h3] at h
    exact h
  have hproj : ∀ A∈Z,f A∈I := fun _ h=>Finset.mem_image_of_mem _ h
  have hZ : (∑ S∈I,(P S).card)=Z.card := (Finset.card_eq_sum_card_fiberwise hproj).symm
  have hsum : ∀ S∈I,(P S).card+(if T=S then 6 else 0)≤8 := by
    intro S hs
    by_cases he : T=S
    · subst S;rw [if_pos rfl];omega
    rw [if_neg he,add_zero]; exact h8 _
  have hupper := Finset.sum_le_sum hsum
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hT,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hZ] at hupper
  have hsat : ∀ S∈I,S≠T→(P S).card=8 := by
    intro S hs hn
    by_contra h
    have hle : ∀ D∈I,(P D).card+(if T=D then 6 else 0)+(if S=D then 1 else 0)≤8 := by
      intro D hd
      by_cases he : S=D
      · subst D
        rw [if_neg hn.symm,if_pos rfl]
        have := h8 S;omega
      rw [if_neg he,add_zero]
      exact hsum _ hd
    have hh := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hT,
      Finset.sum_ite_eq,if_pos hs,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hZ] at hh
    omega
  have htop : M∪T∈I := Finset.mem_image_of_mem f hm
  have hM : M∪T≠T := by
    intro he
    have hi : I⊆{T} := by
      intro S hs
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_singleton.mpr (Finset.union_eq_right.mpr
        (Finset.Subset.trans (hmax A ha) (he ▸ (Finset.subset_union_left : M⊆M∪T))))
    have := Finset.card_le_card hi
    rw [Finset.card_singleton] at this;omega
  have hr : ∀ S∈I,36+(if M∪T=S then 8*M.card-48 else 0) ≤
      (∑ A∈P S,A.card)+(if T=S then 36 else 0) := by
    intro S hs
    by_cases he : S=T
    · subst S;rw [if_neg hM,if_pos rfl];omega
    rw [if_neg (Ne.symm he)]
    have hcard := hsat S hs he
    have heq : (P S).image g=U.powerset := Finset.eq_of_subset_of_card_le (hg S) (by
      rw [Finset.card_image_of_injOn (hi S),Finset.card_powerset,h3,hcard];decide)
    have hs12 : (∑ A∈P S,(g A).card)=12 := by
      rw [←Finset.sum_image (f:=Finset.card) (hi S),heq]
      have := Finset.sum_powerset_apply_card (fun i : ℕ=>i) (x:=U)
      rw [this,h3]
      decide
    have hex : ∀ A∈P S,A\T=S\T := by
      intro A ha
      rw [←(Finset.mem_filter.mp ha).2]
      simp [f,Finset.union_sdiff_distrib]
    have h3' : 3≤(S\T).card := by
      obtain ⟨A,ha,he'⟩ := Finset.mem_image.mp (show (∅:Finset α)∈(P S).image g by rw [heq];simp)
      have hn : A≠∅ := fun h=>he (by have := (Finset.mem_filter.mp ha).2;simpa [f,h] using this.symm)
      have := hmin _ (Finset.mem_filter.mp ha).1 hn
      have h := Finset.card_sdiff_add_card_inter A T
      change A∩T=∅ at he'
      rw [hex A ha,he',Finset.card_empty] at h
      omega
    have hsum' : (∑ A∈P S,((S\T).card+(g A).card))=∑ A∈P S,A.card := by
      apply Finset.sum_congr rfl
      intro A ha
      rw [←hex A ha]
      exact Finset.card_sdiff_add_card_inter A T
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hcard,hs12] at hsum'
    split
    · rename_i h
      subst S
      have h := Finset.card_sdiff_add_card_inter M T
      rw [Finset.inter_comm,show (T∩M).card=3 from h3] at h
      simp only [Finset.union_sdiff_distrib,Finset.sdiff_self,Finset.union_empty] at hsum' h3'
      omega
    omega
  have hh := Finset.sum_le_sum hr
  unfold P at hh
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    Finset.sum_ite_eq,if_pos htop,Finset.sum_ite_eq,if_pos hT,Finset.sum_fiberwise_of_maps_to hproj] at hh
  unfold crownRankSum at hrank
  omega
#print axioms no_five_images77
end Frankl78.D10V53
