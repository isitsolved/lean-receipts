import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Frankl78.MasterScalar
import Frankl78.LocalDefinitionsV48

/-! Ordinary-crown reduction on actual minimum counterexamples. The
joint-positive case is deliberately not claimed here. -/
namespace Frankl78
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem crown_rank_sum_ge {P : Family α} {p : ℕ}
    (hp : ∀ T ∈ P, p ≤ T.card) : p * P.card ≤ crownRankSum P := by
  classical
  calc
    p * P.card = ∑ _T ∈ P, p := by simp [Nat.mul_comm]
    _ ≤ crownRankSum P := Finset.sum_le_sum hp

/-- The exact deficit of rank-minimal members is controlled by their count. -/
theorem crown_rank_sum_minima {P : Family α} {p : ℕ}
    (hp : ∀ T ∈ P, p ≤ T.card) :
    (p+1)*P.card ≤ crownRankSum P + (P.filter (fun T => T.card=p)).card := by
  classical
  have h : (∑ T∈P, (p+1)) ≤ ∑ T∈P, (T.card + (if T.card=p then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T hT
    have hle := hp T hT
    split <;> omega
  rw [Finset.sum_add_distrib (s:=P) (f:=fun T => T.card) (g:=fun T => if T.card=p then 1 else 0), Finset.sum_boole] at h
  simpa [crownRankSum,Nat.mul_comm] using h

def ordinaryCrown (U : Finset α) : Family α := insert U (U.image fun x=>U.erase x)

def ordinaryResidual (F : Family α) : Family α := F\ordinaryCrown (activeGround F)

theorem crown_member_ground {F : Family α} {T : Finset α} (hT : T∈F) : T⊆activeGround F := by
  intro x hx
  exact mem_activeGround.mpr ⟨T,hT,hx⟩

theorem crown_erase_injective (U : Finset α) : Set.InjOn (fun x=>U.erase x) (↑U : Set α) := by
  intro x hx y hy he
  by_contra hn
  have hm : x∈U.erase y := Finset.mem_erase.mpr ⟨hn,hx⟩
  change U.erase x = U.erase y at he
  rw [←he] at hm
  simpa using hm

theorem ordinary_crown_card (U : Finset α) : (ordinaryCrown U).card=U.card+1 := by
  classical
  unfold ordinaryCrown
  have hn : U∉U.image (fun x=>U.erase x) := by
    intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    have hm : x∈U.erase x := he.symm ▸ hx
    simpa using hm
  rw [Finset.card_insert_of_not_mem hn,Finset.card_image_of_injOn (crown_erase_injective U)]

theorem ordinary_crown_freq {U : Finset α} {x : α} (hx : x∈U) :
    freq (ordinaryCrown U) x=U.card := by
  classical
  let C := ordinaryCrown U
  have hm : U.erase x∈C := Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  have he : column C x=C.erase (U.erase x) := by
    ext T
    simp only [column,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hT,ht⟩
      refine ⟨?_,hT⟩
      intro he
      rw [he] at ht
      simpa using ht
    · rintro ⟨hn,hT⟩
      refine ⟨hT,?_⟩
      rcases Finset.mem_insert.mp hT with h|h
      · rw [h]; exact hx
      · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
        have hxy : x≠y := by
          intro hxy; subst y; exact hn he.symm
        rw [←he]
        exact Finset.mem_erase.mpr ⟨hxy,hx⟩
  unfold freq
  change (column C x).card=U.card
  rw [he]
  have h := Finset.card_erase_add_one hm
  have hc := ordinary_crown_card U
  change C.card=U.card+1 at hc
  omega

theorem root_no_proper_implication_small_span {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+4) {x y : α} (hx : x∈activeGround F) (hy : y∈activeGround F)
    (hne : x≠y) : ¬ (∀ T∈F, x∈T → y∈T) := by
  intro himp
  have hp := root_pairs R y (mem_activeGround.mp hy)
  rw [←sources_eq_doubles] at hp
  have hg := implication_gap_from_physical_pairs hne himp hp
  have hmin := R.zLeast x (mem_activeGround.mp hx)
  have hc := root_cap R y
  have hcut : R.h=freq F R.z := upper_card F R.z
  omega

theorem root_ordinary_crown_subset {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+4) : ordinaryCrown (activeGround F)⊆F := by
  classical
  let U := activeGround F
  have htop : U∈F := by
    obtain ⟨x,T,hT,hx⟩ := R.minimal.1.2.1
    obtain ⟨M,hM,_,hmax⟩ := exists_join_bound R.minimal.1.1 T hT F (fun _ h=>h)
    have he : M=U := by
      apply Finset.Subset.antisymm (crown_member_ground hM)
      intro q hq
      obtain ⟨B,hB,hqB⟩ := mem_activeGround.mp hq
      exact hmax B hB hqB
    exact he ▸ hM
  have herase : ∀ y∈U, U.erase y∈F := by
    intro y hy
    obtain ⟨M,hM⟩ := exists_threshold R.minimal.1.1 y ⟨∅,R.emptyMember,by simp⟩
    have he : M=U.erase y := by
      apply Finset.Subset.antisymm
      · intro q hq
        refine Finset.mem_erase.mpr ⟨?_,crown_member_ground hM.1 hq⟩
        intro he; exact hM.2.1 (he ▸ hq)
      · intro q hq
        have hq' := Finset.mem_erase.mp hq
        by_contra hn
        have himp : ∀ T∈F, q∈T → y∈T := by
          intro T hT ht
          by_contra hyT
          exact hn (hM.2.2 T hT hyT ht)
        exact root_no_proper_implication_small_span R hspan hq'.2 hy hq'.1 himp
    exact he ▸ hM.1
  intro T hT
  rcases Finset.mem_insert.mp hT with h|h
  · exact h.symm ▸ htop
  · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    exact he ▸ herase y hy

theorem ordinary_residual_count {F : Family α} (R : Root F) (hspan : R.k≤R.h+4) :
    (ordinaryResidual F).card+(activeGround F).card+1=F.card := by
  have h := Finset.card_sdiff_add_card_eq_card (root_ordinary_crown_subset R hspan)
  rw [ordinary_crown_card] at h
  change (ordinaryResidual F).card+((activeGround F).card+1)=F.card at h
  omega

theorem ordinary_residual_freq {F : Family α} (R : Root F) (hspan : R.k≤R.h+4)
    {x : α} (hx : x∈activeGround F) :
    freq (ordinaryResidual F) x+(activeGround F).card=freq F x := by
  classical
  let C := ordinaryCrown (activeGround F)
  have hCF := root_ordinary_crown_subset R hspan
  have hsub : column C x⊆column F x := by
    intro T hT
    have h := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hCF h.1,h.2⟩
  have he : column (ordinaryResidual F) x=column F x\column C x := by
    ext T
    simp only [ordinaryResidual,C,column,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  have h := Finset.card_sdiff_add_card_eq_card hsub
  change (column F x\column C x).card+freq C x=freq F x at h
  rw [←he,ordinary_crown_freq hx] at h
  exact h

/-- Every nonempty physical member has rank at least three, without
importing any additional small-ground theorem. -/
theorem root_nonempty_rank_three {F : Family α} (R : Root F) {T : Finset α}
    (hT : T∈F) (hne : T≠∅) : 3≤T.card := by
  classical
  by_contra h
  have hp : 0<T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  have hx1 := Finset.card_erase_add_one hx
  by_cases hz : (T.erase x).card=0
  · have he := Finset.card_eq_zero.mp hz
    have ht := Finset.insert_erase hx
    rw [he] at ht
    exact root_no_singleton R x (by simpa using (show insert x (∅ : Finset α) ∈ F from ht.symm ▸ hT))
  · have ho : (T.erase x).card=1 := by omega
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp ho
    have ht := Finset.insert_erase hx
    rw [hy] at ht
    exact root_no_pair R x y (ht.symm ▸ hT)

/-- Exact double counting of physical incidences. -/
theorem crown_incidence_identity {G : Family α} {U : Finset α}
    (hsub : ∀ T∈G,T⊆U) : crownRankSum G=∑ x∈U,freq G x := by
  classical
  unfold crownRankSum
  calc
    _ = ∑ T ∈ G, ∑ i ∈ U, (if i∈T then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro T hT
      have he : U.filter (fun i=>i∈T)=T := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun hi=>⟨hsub T hT hi,hi⟩⟩
      rw [Finset.sum_boole, Nat.cast_id, he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_boole,Nat.cast_id]
      rfl
/-- Sum the true residual caps, keeping both distinguished deficits. -/
theorem ordinary_residual_incidence_cap {F : Family α} (R : Root F)
    (hs : R.k≤R.h+4) {y : α} (hy : y∈activeGround F) (hne : y≠R.z) :
    crownRankSum (ordinaryResidual F)+(R.k-R.h)+(R.k-freq F y)≤
      (activeGround F).card*(R.k-(activeGround F).card) := by
  classical
  let U := activeGround F
  let G := ordinaryResidual F
  let n := U.card
  let w := freq F y
  have hz : R.z∈U := mem_activeGround.mpr R.zActive
  have hf : ∀ x∈U, freq G x+n=freq F x := fun x hx=>ordinary_residual_freq R hs hx
  have hzn := hf R.z hz
  have hyn := hf y hy
  have hzh : freq F R.z=R.h := (upper_card F R.z).symm
  have hcap := root_cap R y
  have hhk := (root_h_bounds R).2
  have hnk : n≤R.k := by omega
  have hI := crown_incidence_identity (G:=G) (U:=U)
    (fun T hT=>crown_member_ground (Finset.mem_sdiff.mp hT).1)
  let V := (U.erase R.z).erase y
  have hyv : y∈U.erase R.z := Finset.mem_erase.mpr ⟨hne,hy⟩
  have he : (∑ x∈U,freq G x)=(∑ x∈V,freq G x)+freq G y+freq G R.z := by
    have h1 := Finset.sum_erase_add U (f:=freq G) hz
    have h2 := Finset.sum_erase_add (U.erase R.z) (f:=freq G) hyv
    change (∑ x∈V,freq G x)+freq G y=∑ x∈U.erase R.z,freq G x at h2
    omega
  have hrest : (∑ x∈V,freq G x)≤V.card*(R.k-n) := by
    calc
      _ ≤ ∑ _x∈V,(R.k-n) := Finset.sum_le_sum (fun x hx=>by
        have h := hf x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        have hc := root_cap R x
        omega)
      _ = _ := by simp [Nat.mul_comm]
  have hc1 := Finset.card_erase_add_one hz
  have hc2 := Finset.card_erase_add_one hyv
  have hVc : V.card+2=n := by dsimp [V,n]; omega
  have hmul : n*(R.k-n)=V.card*(R.k-n)+2*(R.k-n) := by
    rw [←hVc,Nat.add_mul]
  change crownRankSum G+(R.k-R.h)+(R.k-w)≤n*(R.k-n)
  rw [hI,he,hmul]
  omega

#print axioms root_ordinary_crown_subset
#print axioms ordinary_residual_freq
#print axioms ordinary_residual_incidence_cap
end Frankl78
