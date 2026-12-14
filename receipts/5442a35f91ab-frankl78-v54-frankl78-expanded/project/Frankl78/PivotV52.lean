import Frankl78.SixSeven73V51
import Frankl78.EightUpperV51
import Frankl78.EightZeroV51
import Frankl78.GapNineSourceV51

namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- An arbitrary active column in the same normalized family. Its frequency
need not be the minimum. -/
structure Pivot52 (F : Family α) where
  base : Root F
  z : α
  zActive : Active F z

namespace Pivot52
set_option maxHeartbeats 4000000
noncomputable def j {F : Family α} (R : Pivot52 F) : ℕ := (rootCommon F R.z).card

noncomputable def d {F : Family α} (R : Pivot52 F) : ℕ := (rootVarying F R.z).card

def h {F : Family α} (R : Pivot52 F) : ℕ := (upper F R.z).card


noncomputable def g {F : Family α} (R : Pivot52 F) : ℕ :=
  (fullTrace (lower F R.z) (rootCommon F R.z)).card


theorem root_n_identity {F : Family α} (R : Pivot52 F) :
    (activeGround F).card = R.d + R.j + 1 := root_dimension_identity R.zActive


theorem root_lower_card {F : Family α} (R : Pivot52 F) :
    (lower F R.z).card + R.h = 2*R.base.k+1 := by
  have hc : freq F R.z + (lower F R.z).card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (fun A => R.z ∈ A)
  have hh : R.h = freq F R.z := upper_card F R.z
  have hm := R.base.size
  omega


theorem root_g_ge_five {F : Family α} (R : Pivot52 F) : 5 ≤ R.g := by
  classical
  have hD : lower F R.z ∩ upper F R.z ⊆ fullTrace (lower F R.z) (rootCommon F R.z) := by
    intro T hT
    have hh := Finset.mem_inter.mp hT
    apply Finset.mem_filter.mpr
    refine ⟨hh.1,?_⟩
    intro q hq
    exact (root_common_mem.mp hq).2.2 T hh.2
  exact le_trans (root_pairs R.base R.z R.zActive) (Finset.card_le_card hD)


theorem root_common_slack {F : Family α} (R : Pivot52 F) (hj : 1 ≤ R.j) :
    ∃ t : ℕ, R.h+R.j+R.g+t = R.base.k+1 := by
  classical
  let J := rootCommon F R.z
  have hJ : J.Nonempty := Finset.card_pos.mp hj
  obtain ⟨i,hi⟩ := hJ
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.base.minimal.1.1 R.base.emptyMember R.z J
  have hc : ∀ q ∈ J, q ≠ R.z ∧ ∀ T ∈ upper F R.z, q ∈ T := by
    intro q hq
    have hh := root_common_mem.mp hq
    exact ⟨hh.1,hh.2.2⟩
  have hb := actual_common_trace_budget R.base.minimal.1 R.base.supportMinimal R.zActive R.base.k R.base.size J hc Q hQ hi
  change R.h+R.j+R.g+freq (properUnselected (lower F R.z) J Q) i ≤ R.base.k+1 at hb
  exact ⟨R.base.k+1-(R.h+R.j+R.g),by omega⟩


def ActualSlack {α : Type*} [DecidableEq α] {F : Family α} (R : Pivot52 F) (t : ℕ) : Prop :=
  R.h+R.j+R.g+t=R.base.k+1


structure RootUpperData {F : Family α} (R : Pivot52 F) where
  Q : α → Finset α
  top : Finset α
  K : Family α
  threshold : ∀ q ∈ rootVarying F R.z, Threshold (upper F R.z) q (Q q)
  inj : Set.InjOn Q (↑(rootVarying F R.z) : Set α)
  topMem : top ∈ upper F R.z
  topFull : ∀ q ∈ rootVarying F R.z, q ∈ top
  sub : K ⊆ upper F R.z
  topNot : top ∉ K
  selectedNot : ∀ q ∈ rootVarying F R.z, Q q ∉ K
  part : ∀ T ∈ upper F R.z, T = top ∨ T ∈ K ∨ ∃ c ∈ rootVarying F R.z, T = Q c
  size : K.card + R.d + 1 = R.h
  det : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ rootVarying F R.z, b ∈ T ↔ b ∈ U) → T = U


theorem root_upper_data {F : Family α} (R : Pivot52 F) : Nonempty (RootUpperData R) := by
  classical
  let V := rootVarying F R.z
  let H := upper F R.z
  have hU : UC H := upper_UC R.base.minimal.1.1 R.z
  have hv : ∀ q ∈ V, Varies H q := fun q hq => root_varying_is_varying R.base.minimal.1.1 R.zActive hq
  have he : ∀ q : α, ∃ T : Finset α, q ∈ V → Threshold H q T := by
    intro q
    by_cases hq : q ∈ V
    · obtain ⟨T,hT⟩ := exists_threshold hU q (hv q hq).2
      exact ⟨T,fun _ => hT⟩
    · exact ⟨∅,fun h => False.elim (hq h)⟩
  let Q : α → Finset α := fun q => Classical.choose (he q)
  have hQ : ∀ q ∈ V, Threshold H q (Q q) := fun q => Classical.choose_spec (he q)
  have hne : ∀ q ∈ V, q ≠ R.z := fun q hq => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).1
  have hact : ∀ q ∈ V, Active F q := fun q hq =>
    mem_activeGround.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).2
  have hi : Set.InjOn Q (↑V : Set α) := by
    intro q hq u hu hEq
    by_contra hn
    exact cut_threshold_distinct R.base.minimal.1 R.base.supportMinimal (hne q hq) (hne u hu)
      (hact q hq) hn (hQ q hq) (hQ u hu) hEq
  obtain ⟨T,hT,hzT⟩ := R.zActive
  have hTH : T.erase R.z ∈ H := Finset.mem_image.mpr
    ⟨T,Finset.mem_filter.mpr ⟨hT,hzT⟩,rfl⟩
  obtain ⟨M,hM,_,hMtop⟩ := exists_join_bound hU _ hTH H (fun _ h => h)
  have hf : ∀ q ∈ V, q ∈ M := by
    intro q hq
    obtain ⟨S,hS,hqS⟩ := (hv q hq).1
    exact hMtop S hS hqS
  let C := insert M (V.image Q)
  let K := H \ C
  have hMC : M ∉ V.image Q := by
    intro hm
    obtain ⟨q,hq,hqm⟩ := Finset.mem_image.mp hm
    exact (hQ q hq).2.1 (hqm.symm ▸ hf q hq)
  have hCH : C ⊆ H := by
    intro S hS
    rcases Finset.mem_insert.mp hS with e | hsel
    · subst S; exact hM
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hsel
      exact (hQ q hq).1
  have hCcard : C.card = V.card+1 := by
    change (insert M (V.image Q)).card = V.card+1
    rw [Finset.card_insert_of_not_mem hMC,Finset.card_image_of_injOn hi]
  have hsum := Finset.card_sdiff_add_card_eq_card hCH
  have hsize : K.card + R.d + 1 = R.h := by
    change K.card + C.card = H.card at hsum
    change K.card + V.card + 1 = H.card
    omega
  refine ⟨⟨Q,M,K,hQ,hi,hM,hf,?_,?_,?_,?_,hsize,?_⟩⟩
  · exact fun _ h => (Finset.mem_sdiff.mp h).1
  · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  · intro q hq h
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨q,hq,rfl⟩)))
  · intro S hS
    by_cases hC : S ∈ C
    · rcases Finset.mem_insert.mp hC with e | hsel
      · exact Or.inl e
      · obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hsel
        exact Or.inr (Or.inr ⟨q,hq,heq.symm⟩)
    · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hS,hC⟩))
  · intro T hT U hU heq
    apply root_upper_projection_inj (Finset.mem_sdiff.mp hT).1 (Finset.mem_sdiff.mp hU).1
    ext q
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hq,hqV⟩; exact ⟨(heq q hqV).mp hq,hqV⟩
    · rintro ⟨hq,hqV⟩; exact ⟨(heq q hqV).mpr hq,hqV⟩


theorem root_varying_combined_cap {F : Family α} (R : Pivot52 F) {b : α}
    (hb : b ∈ rootVarying F R.z) : freq (lower F R.z) b + freq (upper F R.z) b ≤ R.base.k := by
  rw [lower_upper_freq_identity F (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1]
  exact root_cap R.base b


theorem root_slack_two {F : Family α} (R : Pivot52 F) (t : ℕ)
    (hj : 2 ≤ R.j) (ht : R.h+R.j+R.g+t=R.base.k+1) : 2 ≤ t := by
  classical
  let J := rootCommon F R.z
  let A := lower F R.z
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.base.minimal.1.1 R.base.emptyMember R.z J
  have hc : ∀ q ∈ J, q ≠ R.z ∧ ∀ T ∈ upper F R.z, q ∈ T := by
    intro q hq
    have hh := root_common_mem.mp hq
    exact ⟨hh.1,hh.2.2⟩
  have hpairs : ∀ q ∈ J, 5 ≤ (physicalSources A q).card := by
    intro q hq
    exact common_five_sources R.base.minimal R.base.supportMinimal R.base.k R.base.size
      (root_common_mem.mp hq).2.1 (hc q hq).1 (hc q hq).2
  have hbudget : ∀ q ∈ J, freq (properUnselected A J Q) q ≤ t := by
    intro q hq
    have h := actual_common_trace_budget R.base.minimal.1 R.base.supportMinimal R.zActive R.base.k R.base.size J hc Q hQ hq
    change R.h+R.j+R.g+freq (properUnselected A J Q) q ≤ R.base.k+1 at h
    omega
  by_contra hn
  have ha : ∀ p ∈ J, ∀ q ∈ J, Q p ⊆ Q q → p=q := by
    intro p hp q hq hs
    by_contra hne
    have hC : ∀ r ∈ ({q} : Finset α), r ∈ J ∧ r ≠ p ∧ Q p ⊆ Q r ∧ Q r ⊆ Q q := by
      intro r hr
      have he := Finset.mem_singleton.mp hr
      subst r
      exact ⟨hq,Ne.symm hne,hs,fun _ h => h⟩
    have hchain : ∀ r ∈ ({q} : Finset α), ∀ s ∈ ({q} : Finset α), Q r ⊆ Q s ∨ Q s ⊆ Q r := by
      intro r hr s hs'
      have er := Finset.mem_singleton.mp hr
      have es := Finset.mem_singleton.mp hs'
      subst r; subst s
      exact Or.inl (fun _ h => h)
    have h := common_chain_budget hQ hp hq hs ({q} : Finset α) hC hchain
      (fun r hr => hpairs r (hC r hr).1)
    have hp' := hbudget p hp
    simp only [Finset.card_singleton, mul_one] at h
    dsimp only [A] at hp'; omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < J.card by change 0 < R.j; omega)
  have hcard := Finset.card_erase_add_one hp
  have hJ : 2 ≤ J.card := hj
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (J.erase p).card by omega)
  have hq' := Finset.mem_erase.mp hq
  have hL := oneSide_width hQ ha hp hq'.2 t (hbudget p hp)
  have hR := oneSide_width hQ ha hq'.2 hp t (hbudget q hq'.2)
  have hpair := pair_side_count (A := A) (Ne.symm hq'.1)
  have hp' := hpairs p hp
  dsimp only [A] at hpair hp'; omega


theorem root_slack_four_v16 {F : Family α} (R : Pivot52 F) (t : ℕ)
    (hj : 4≤R.j) (ht : ActualSlack R t) : 4≤t := by
  classical
  by_contra hn
  let J := rootCommon F R.z
  let A := lower F R.z
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.base.minimal.1.1 R.base.emptyMember R.z J
  have hc : ∀ q∈J, q≠R.z ∧ ∀ T∈upper F R.z, q∈T := by
    intro q hq
    exact ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
  have hpairs : ∀ q∈J, 5≤(physicalSources A q).card := by
    intro q hq
    exact common_five_sources R.base.minimal R.base.supportMinimal R.base.k R.base.size
      (root_common_mem.mp hq).2.1 (hc q hq).1 (hc q hq).2
  have hbudget : ∀ q∈J, freq (properUnselected A J Q) q≤t := by
    intro q hq
    have h := actual_common_trace_budget R.base.minimal.1 R.base.supportMinimal R.zActive R.base.k R.base.size J hc Q hQ hq
    change R.h+R.j+R.g+freq (properUnselected A J Q) q≤R.base.k+1 at h
    unfold ActualSlack at ht
    omega
  have ha : ∀ p∈J, ∀ q∈J, Q p⊆Q q → p=q := by
    intro p hp q hq hs
    by_contra hne
    have hC : ∀ r∈({q}:Finset α), r∈J ∧ r≠p ∧ Q p⊆Q r ∧ Q r⊆Q q := by
      intro r hr
      have he := Finset.mem_singleton.mp hr
      subst r
      exact ⟨hq,Ne.symm hne,hs,fun _ h=>h⟩
    have hchain : ∀ r∈({q}:Finset α), ∀ s∈({q}:Finset α), Q r⊆Q s ∨ Q s⊆Q r := by
      intro r hr s hs'
      have er := Finset.mem_singleton.mp hr
      have es := Finset.mem_singleton.mp hs'
      subst r; subst s
      exact Or.inl (fun _ h=>h)
    have h := common_chain_budget hQ hp hq hs ({q}:Finset α) hC hchain
      (fun r hr=>hpairs r (hC r hr).1)
    have hcap := hbudget p hp
    simp only [Finset.card_singleton,mul_one] at h
    dsimp only [A] at hcap; omega
  obtain ⟨I,hIJ,hIc⟩ := select_card_subset_v6 J 4 hj
  have hdown : ∀ i∈I, ∀ q∈J, Q q⊆Q i → q∈I := by
    intro i hi q hq hs
    have he := ha q hq i (hIJ hi) hs
    exact he.symm ▸ hi
  have hcard : Fintype.card ↥I=4 := by simpa using hIc
  let e : Fin 4 ≃ ↥I := (Fintype.equivFinOfCardEq hcard).symm
  let l : Fin 4→α := fun i => (e i).val
  have hl : Function.Injective l := by
    intro i j he
    exact e.injective (Subtype.ext he)
  have hI : Finset.univ.image l=I := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      exact (e i).property
    · intro hq
      obtain ⟨i,hi⟩ := e.surjective ⟨q,hq⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  apply four_trace_actual_obstruction_v16 hI (fun i hi=>hQ i (hIJ hi))
    (fun i hi q hq=>ha i (hIJ hi) q (hIJ hq)) hl (lower_UC R.base.minimal.1.1 R.z)
  · intro i hi
    have h := freq_mono (ideal_proper_sub hQ hIJ hdown) i
    have hb := hbudget i (hIJ hi)
    dsimp only [A] at hb; omega
  · exact fun i hi=>hpairs i (hIJ hi)


theorem root_three_traces_v50 (R : Pivot52 F) (hj : 2≤R.j) (hspan : R.base.k≤R.h+9) :
    let J := rootCommon F R.z
    let A := lower F R.z
    let Y := A.filter (fun B => (B∩J).Nonempty)
    3 ≤ (Y.image (fun T => T∩J)).card := by
  intro J A Y
  have himp : ∀ i∈J, ProperImpliesV23 F R.z i := by
    intro i hi
    obtain ⟨hne,_,hall⟩ := root_common_mem.mp hi
    refine ⟨hne.symm,fun B hb hz => ?_⟩
    have hu : B.erase R.z ∈ upper F R.z :=
      Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hb,hz⟩,rfl⟩
    exact (Finset.mem_erase.mp (hall _ hu)).2
  have hsep : ∀ x∈J, ∀ y∈J, x≠y → ∃ B∈A, x∈B ∧ y∉B := by
    intro x hx y hy hne
    by_contra! hall
    have hi : ProperImpliesV23 F x y := by
      refine ⟨hne,fun B hb hxb => ?_⟩
      by_cases hz : R.z∈B
      · exact (himp y hy).2 B hb hz
      exact hall B (Finset.mem_filter.mpr ⟨hb,hz⟩) hxb
    have h1 := root_imp_gap_v23 R.base R.zActive (himp x hx)
    have h2 := root_imp_gap_v23 R.base (root_common_mem.mp hx).2.1 hi
    have h3 := root_cap R.base y
    have h4 : R.h = freq F R.z := upper_card F R.z
    omega
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < J.card from hj)
  obtain ⟨B,hB,hxb,hyb⟩ := hsep x hx y hy hne
  obtain ⟨C,hC,hyc,hxc⟩ := hsep y hy x hx hne.symm
  let D := B∪C
  have hD : D∈A := lower_UC R.base.minimal.1.1 R.z B hB C hC
  have hxb' : x∈B∩J := Finset.mem_inter.mpr ⟨hxb,hx⟩
  have hyc' : y∈C∩J := Finset.mem_inter.mpr ⟨hyc,hy⟩
  have hxd : x∈D∩J := Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hxb,hx⟩
  have hyd : y∈D∩J := Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hyc,hy⟩
  have hbc : B∩J ≠ C∩J := fun e => hxc (Finset.mem_inter.mp (e ▸ hxb')).1
  have hbd : B∩J ≠ D∩J := fun e => hyb (Finset.mem_inter.mp (e.symm ▸ hyd)).1
  have hcd : C∩J ≠ D∩J := fun e => hxc (Finset.mem_inter.mp (e.symm ▸ hxd)).1
  have hs : ({B∩J,C∩J,D∩J} : Family α) ⊆ Y.image (fun T => T∩J) :=
    Finset.insert_subset (Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,⟨x,hxb'⟩⟩,rfl⟩)
      (Finset.insert_subset (Finset.mem_image.mpr ⟨C,Finset.mem_filter.mpr ⟨hC,⟨y,hyc'⟩⟩,rfl⟩)
      (Finset.singleton_subset_iff.mpr
        (Finset.mem_image.mpr ⟨D,Finset.mem_filter.mpr ⟨hD,⟨x,hxd⟩⟩,rfl⟩)))
  exact le_trans (by simp [hbc,hbd,hcd]) (Finset.card_le_card hs)


theorem projected_cap_v51 (R : Pivot52 F) {M : Finset α} (hM : M ⊆ rootVarying F R.z) :
    (∑ B∈lower F R.z,(B∩M).card)+ (R.h-R.d-1)+M.card*R.d ≤
      M.card*R.base.k+2^(R.d-M.card) := by
  obtain ⟨C⟩ := root_upper_data R
  let V := rootVarying F R.z
  let f := fun B : Finset α=>B∩V
  let K := C.K
  have hV : V.card=R.d := rfl
  have hi : Set.InjOn f (↑K : Set (Finset α)) :=
    fun _ ha _ hb h=>root_upper_projection_inj (C.sub ha) (C.sub hb) h
  have hsize : R.h=K.card+R.d+1 := C.size.symm
  have h0 : (K.filter (fun B=>B∩M=∅)).card ≤ 2^(R.d-M.card) := by
    have hh : (K.filter (fun B=>B∩M=∅)).card ≤ (V\M).powerset.card := by
      apply Finset.card_le_card_of_injOn f _ (hi.mono (show (↑(K.filter
        (fun B=>B∩M=∅)) : Set (Finset α)) ⊆ ↑K from Finset.filter_subset _ _))
      intro B hB
      apply Finset.mem_powerset.mpr
      intro x hx
      obtain ⟨hb,hv⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hv,fun hm=>Finset.not_mem_empty x
        ((Finset.mem_filter.mp hB).2 ▸ (show x∈B∩M from Finset.mem_inter.mpr ⟨hb,hm⟩))⟩
    have hcard : (V\M).card = R.d-M.card := by
      have h : (V\M).card + M.card = V.card := Finset.card_sdiff_add_card_eq_card hM
      omega
    rw [Finset.card_powerset,hcard] at hh
    exact hh
  have hs : (∑ _B∈K,(1:ℕ)) ≤ ∑ B∈K, ((B∩M).card+if B∩M=∅ then 1 else 0) := by
    apply Finset.sum_le_sum
    intro B _
    split
    · omega
    next h => exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,Finset.sum_add_distrib,
    Finset.sum_boole,Nat.cast_id,trace_incidence_v50] at hs
  have hcap : ∀ x∈M, freq (lower F R.z) x + freq K x + R.d ≤ R.base.k :=
    fun _ hx=> basic_upper_frequency_budget (cut_absorbs R.base.minimal.1.1 R.z)
      C.sub C.threshold C.inj C.topMem C.topFull C.topNot C.selectedNot
      (fun _ hy=>root_varying_combined_cap R hy) (hM hx)
  have h := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id] at h
  rw [trace_incidence_v50]
  omega


private theorem small_singletons {K : Family α} (hu : UC K) (hk : K.card≤30)
    (V : Finset α) (hs : ∀ A∈K,A⊆V) :
    (K.filter (fun T=>T.card=1)).card≤4 := by
  let P := V.filter (fun x=>({x} : Finset α)∈K)
  have hinc : K.filter (fun T=>T.card=1) ⊆ P.image (fun x=>({x} : Finset α)) := by
    intro T ht
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ht
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hc
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
      ⟨hs _ hm (Finset.mem_singleton_self _),hm⟩,rfl⟩
  have hsub : P.powerset ⊆ insert ∅ K := by
    intro S hS
    have hd := Finset.mem_powerset.mp hS
    clear hS
    induction S using Finset.induction_on with
    | empty => exact Finset.mem_insert_self _ _
    | @insert x S hx ih =>
      have h1 := (Finset.mem_filter.mp (hd (Finset.mem_insert_self x S))).2
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_insert.mp (ih (Finset.Subset.trans (Finset.subset_insert _ _) hd)) with h|h
      · simpa [h] using h1
      simpa using hu _ h1 S h
  have ht := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_powerset] at ht
  refine (Finset.card_le_card hinc).trans (Finset.card_image_le.trans ?_)
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤P.card by omega)
  omega


theorem upper_cap_slack_v51 (R : Pivot52 F) (e : ℕ) (hh : R.h≤30) {Z : Family α}
    (hz : Z ⊆ lower F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : R.h < Z.card ∨ 5 ≤ e) (hl' : 2*R.d+8≤Z.card+e) :
    (∑ B∈lower F R.z,(B∩rootVarying F R.z).card)+2*(R.h-R.d-1)+R.d*R.d ≤
      R.d*R.base.k+1+e := by
  obtain ⟨C⟩ := root_upper_data R
  let V := rootVarying F R.z
  let f := fun B : Finset α=> B∩V
  let H := (upper F R.z).image f
  let K := C.K.image f
  have inj : Set.InjOn f (↑(upper F R.z) : Set (Finset α)) :=
    fun _ ha _ hb h=>root_upper_projection_inj ha hb h
  have hi := inj.mono (show (↑C.K : Set (Finset α)) ⊆ ↑(upper F R.z) from C.sub)
  have hc : H.card=R.h := Finset.card_image_of_injOn inj
  have hkc : K.card=C.K.card := Finset.card_image_of_injOn hi
  have hvc : V.card=R.d := rfl
  have hsize := C.size
  have hu : UC H := by
    intro A ha B hb
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_,upper_UC R.base.minimal.1.1 _ _ hX _ hY,Finset.union_inter_distrib_right _ _ _⟩
  have hsub : ∀ A∈H,A⊆V := by
    intro A ha
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.inter_subset_right
  have habs := cut_absorbs R.base.minimal.1.1 R.z
  have ha : Absorbs Z H := by
    intro B hb T ht
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_image.mpr ⟨_,habs B (hz hb) X hX,?_⟩
    unfold f
    rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr (hv B hb)]
  have hKH : K⊆H := Finset.image_subset_image C.sub
  have hs : 2*K.card ≤ crownRankSum K + 1 + e := by
    rcases hl with hl|hl
    · exact unused_rank_slack_v51 e hu hsub hKH (by omega) (by omega) hv hr (by omega) hl' ha
    have h4 := (Finset.card_le_card
      (Finset.filter_subset_filter (fun T=>T.card=1) hKH)).trans (small_singletons hu (by omega) V hsub)
    have hl' : (∑ _T∈K,(2:ℕ)) ≤
        ∑ T∈K,(T.card+(if T.card=1 then 1 else 0)+(if T=∅ then 2 else 0)) := by
      apply Finset.sum_le_sum
      intro T _
      by_cases h0 : T=∅
      · simp [h0]
      have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      rw [if_neg h0]
      split <;> omega
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_boole] at hl'
    unfold crownRankSum
    split_ifs at hl' <;> omega
  have hk : crownRankSum K = ∑ x∈V,freq C.K x := by
    unfold crownRankSum K
    rw [Finset.sum_image hi]
    exact trace_incidence_v50 C.K V
  have hcap : ∀ x∈V, freq (lower F R.z) x + freq C.K x + V.card ≤ R.base.k :=
    fun _ hx=> basic_upper_frequency_budget habs C.sub C.threshold C.inj C.topMem
      C.topFull C.topNot C.selectedNot (fun _ hy=>root_varying_combined_cap R hy) hx
  have h := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,←hk,hvc] at h
  rw [trace_incidence_v50]
  change (∑ x∈V,freq (lower F R.z) x)+2*(R.h-R.d-1)+R.d*R.d≤R.d*R.base.k+1+e
  omega


theorem upper_cap_general_v51 (R : Pivot52 F) (hh : R.h≤30) {Z : Family α}
    (hz : Z ⊆ lower F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : R.h < Z.card) (hl' : 2*R.d+8≤Z.card) :
    (∑ B∈lower F R.z,(B∩rootVarying F R.z).card)+2*(R.h-R.d-1)+R.d*R.d ≤
      R.d*R.base.k+1 := by
  exact upper_cap_slack_v51 R 0 hh hz hv hr (Or.inl hl) hl'


theorem small_upper (R : Pivot52 F) (hd : R.d≤7) (hh : R.h≤30) {Z : Family α}
    (hz : Z ⊆ lower F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : 12≤Z.card) :
    (∑ B∈lower F R.z,(B∩rootVarying F R.z).card)+2*(R.h-R.d-1)+R.d*R.d ≤
      R.d*R.base.k+4 := by
  obtain ⟨C⟩ := root_upper_data R
  let V := rootVarying F R.z
  let f := fun B : Finset α=> B∩V
  let H := (upper F R.z).image f
  let K := C.K.image f
  have inj : Set.InjOn f (↑(upper F R.z) : Set (Finset α)) :=
    fun _ ha _ hb h=>root_upper_projection_inj ha hb h
  have hi := inj.mono (show (↑C.K : Set (Finset α)) ⊆ ↑(upper F R.z) from C.sub)
  have hc : H.card=R.h := Finset.card_image_of_injOn inj
  have hkc : K.card=C.K.card := Finset.card_image_of_injOn hi
  have hvc : V.card=R.d := rfl
  have hsize := C.size
  have hu : UC H := by
    intro A ha B hb
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_,upper_UC R.base.minimal.1.1 _ _ hX _ hY,Finset.union_inter_distrib_right _ _ _⟩
  have hsub : ∀ A∈H,A⊆V := by
    intro A ha
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.inter_subset_right
  have habs := cut_absorbs R.base.minimal.1.1 R.z
  have ha : Absorbs Z H := by
    intro B hb T ht
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_image.mpr ⟨_,habs B (hz hb) X hX,?_⟩
    unfold f
    rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr (hv B hb)]
  have hKH : K⊆H := Finset.image_subset_image C.sub
  have hs : 2*K.card ≤ crownRankSum K + 4 := by
    have h4 := (Finset.card_le_card
      (Finset.filter_subset_filter (fun T=>T.card=1) hKH)).trans (small_singletons hu (by omega) V hsub)
    have hl' : (∑ T∈K,(2+(if 3≤T.card then 1 else 0) : ℕ)) ≤
        ∑ T∈K,(T.card+(if T.card=1 then 1 else 0)+(if T=∅ then 2 else 0)) := by
      apply Finset.sum_le_sum
      intro T _
      by_cases h0 : T=∅
      · simp [h0]
      have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      split_ifs <;> omega
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_boole] at hl'
    unfold crownRankSum
    split at hl'
    next he =>
      have him : Z.erase ∅ ⊆ K.filter (fun T=>3≤T.card) ∪ (H\K) := by
        intro B hB
        obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hB
        by_cases h : B∈K
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hr B hb hne⟩)
        have hBH : B∈H := by simpa using ha B hb ∅ (hKH he)
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hBH,h⟩)
      have hzcard : Z.card≤(Z.erase ∅).card+1 := by
        by_cases h : (∅ : Finset α)∈Z
        · exact (Finset.card_erase_add_one h).symm.le
        rw [Finset.erase_eq_of_not_mem h];omega
      have := Finset.card_sdiff_add_card_eq_card hKH
      have hem := (Finset.card_le_card him).trans (Finset.card_union_le _ _)
      omega
    omega
  have hk : crownRankSum K = ∑ x∈V,freq C.K x := by
    unfold crownRankSum K
    rw [Finset.sum_image hi]
    exact trace_incidence_v50 C.K V
  have hcap : ∀ x∈V, freq (lower F R.z) x + freq C.K x + V.card ≤ R.base.k :=
    fun _ hx=> basic_upper_frequency_budget habs C.sub C.threshold C.inj C.topMem
      C.topFull C.topNot C.selectedNot (fun _ hy=>root_varying_combined_cap R hy) hx
  have h := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,←hk,hvc] at h
  rw [trace_incidence_v50]
  change (∑ x∈V,freq (lower F R.z) x)+2*(R.h-R.d-1)+R.d*R.d≤R.d*R.base.k+4
  omega


theorem upper_bound (R : Pivot52 F) (e : ℕ) (he5 : e≤5) (hd : R.d=8) (hh : R.h≤27) (h22 : 22≤R.h) {Z : Family α}
    (hz : Z ⊆ lower F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : R.h < Z.card) (hl' : 22+2*e≤Z.card) :
    (∑ B∈lower F R.z,(B∩rootVarying F R.z).card)+2*(R.h-R.d-1)+R.d*R.d+e ≤
      R.d*R.base.k+2 := by
  obtain ⟨C⟩ := root_upper_data R
  let V := rootVarying F R.z
  let f := fun B : Finset α=> B∩V
  let H := (upper F R.z).image f
  let K := C.K.image f
  have inj : Set.InjOn f (↑(upper F R.z) : Set (Finset α)) :=
    fun _ ha _ hb h=>root_upper_projection_inj ha hb h
  have hi := inj.mono (show (↑C.K : Set (Finset α)) ⊆ ↑(upper F R.z) from C.sub)
  have hc : H.card=R.h := Finset.card_image_of_injOn inj
  have hkc : K.card=C.K.card := Finset.card_image_of_injOn hi
  have hvc : V.card=R.d := rfl
  have hsize := C.size
  have hu : UC H := by
    intro A ha B hb
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_,upper_UC R.base.minimal.1.1 _ _ hX _ hY,Finset.union_inter_distrib_right _ _ _⟩
  have hsub : ∀ A∈H,A⊆V := by
    intro A ha
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.inter_subset_right
  have habs := cut_absorbs R.base.minimal.1.1 R.z
  have ha : Absorbs Z H := by
    intro B hb T ht
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_image.mpr ⟨_,habs B (hz hb) X hX,?_⟩
    unfold f
    rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr (hv B hb)]
  have hKH : K⊆H := Finset.image_subset_image C.sub
  have hs := Eight51.more_rank e he5 hu hsub hKH (by omega) (by omega) (by omega)
    (by omega) hv hr (by omega) hl' ha
  have hk : crownRankSum K = ∑ x∈V,freq C.K x := by
    unfold crownRankSum K
    rw [Finset.sum_image hi]
    exact trace_incidence_v50 C.K V
  have hcap : ∀ x∈V, freq (lower F R.z) x + freq C.K x + V.card ≤ R.base.k :=
    fun _ hx=> basic_upper_frequency_budget habs C.sub C.threshold C.inj C.topMem
      C.topFull C.topNot C.selectedNot (fun _ hy=>root_varying_combined_cap R hy) hx
  have h := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,←hk,hvc] at h
  rw [trace_incidence_v50]
  change (∑ x∈V,freq (lower F R.z) x)+2*(R.h-R.d-1)+R.d*R.d+e≤R.d*R.base.k+2
  omega


#print axioms root_slack_four_v16
#print axioms upper_bound
end Pivot52
end Frankl78
