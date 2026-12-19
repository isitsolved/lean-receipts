import Frankl78.LowFiveV52
import Frankl78.NineJoin73V51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

theorem projected_size_v54 (R : Root F) (V : Finset α) :
    (activeGround F \ V).card+1≤(F.image (fun A=>A \ V)).card := by
  classical
  let U:=activeGround F
  let f:=fun x=>absenceV23 F x \ V
  have th : ∀ x∈U\V,Threshold F x (absenceV23 F x) :=
    fun _ hx=>root_absence_threshold_v23 R (Finset.mem_sdiff.mp hx).1
  have hin : Set.InjOn f (↑(U\V) : Set α) := by
    intro x hx y hy he
    have hx' := th x hx
    have hy' := th y hy
    have hxy : x∉absenceV23 F y := fun h=>hx'.2.1 (Finset.mem_sdiff.mp
      (show x∈f x from he.symm ▸ (show x∈f y from Finset.mem_sdiff.mpr ⟨h,(Finset.mem_sdiff.mp hx).2⟩))).1
    have hyx : y∉absenceV23 F x := fun h=>hy'.2.1 (Finset.mem_sdiff.mp
      (show y∈f y from he ▸ (show y∈f x from Finset.mem_sdiff.mpr ⟨h,(Finset.mem_sdiff.mp hy).2⟩))).1
    exact root_absence_inj_v23 R (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
      (Finset.Subset.antisymm (hy'.2.2 _ hx'.1 hyx) (hx'.2.2 _ hy'.1 hxy))
  have hh : U∈F := root_actual_crown_subset_v23 R (Finset.mem_insert_self _ _)
  have hn : U\V∉(U\V).image f := by
    intro h
    obtain ⟨x,hx,he⟩:=Finset.mem_image.mp h
    exact (th _ hx).2.1 (Finset.mem_sdiff.mp (show x∈f x by rw [he];exact hx)).1
  have hs : insert (U\V) ((U\V).image f) ⊆ F.image (fun A=>A \ V) := by
    intro D hD
    rcases Finset.mem_insert.mp hD with he|h
    · exact Finset.mem_image.mpr ⟨U,hh,he.symm⟩
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨_,(th _ hx).1,rfl⟩
  have hc:=Finset.card_le_card hs
  rw [Finset.card_insert_of_not_mem hn,Finset.card_image_of_injOn hin] at hc
  exact hc

theorem top6_77_v54 (R : Root F) (hk : R.k=38) (hn : 12≤(activeGround F).card)
    {T : Family α} (hsub : T ⊆ F) {M : Finset α} (hmax : ∀ A ∈ T, A ⊆ M)
    (hB : 12 ≤ T.card) : 6 ≤ M.card := by
  have ht:=Nine51.top5 R hsub hmax (by omega)
  by_contra! h
  have hm : M.card=5:=by omega
  have hZ : T⊆Low52.block F M := fun _ h=>Finset.mem_filter.mpr ⟨hsub h,hmax _ h⟩
  have hc:=Finset.card_le_card hZ
  have hi:=projected_size_v54 R M
  have he:=Finset.card_sdiff_add_card_eq_card (show activeGround F ∩ M ⊆ activeGround F from Finset.inter_subset_left)
  have hle:=Finset.card_le_card (show activeGround F ∩ M ⊆ M from Finset.inter_subset_right)
  have hU : activeGround F \ (activeGround F ∩ M)=activeGround F \ M := by ext; simp
  rw [hU] at he
  have hf:=Low52.five_upper R hm (by omega)
  have hs:=R.size
  omega
#print axioms projected_size_v54
#print axioms top6_77_v54
end Frankl78
