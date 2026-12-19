import Frankl78.TenTwoV53
import Frankl78.NineThreshold75V53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3800000

theorem rank77 {H K Z : Family α} {V : Finset α}
    (hu : UC H) (hs : ∀ A∈H,A⊆V) (hk : K⊆H)
    (hh : H.card=K.card+11) (he : 17≤K.card) (he' : K.card≤18)
    (hsmall : ∀ A∈H,A.card≤4 → A∈K)
    (hmiss : ∀ x∈V, ∃ A∈H,A∉K ∧ x∉A)
    (hz : ∀ B∈Z,B⊆V) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hl : 32≤Z.card) (ha : Absorbs Z H) : 3*K.card ≤ crownRankSum K + 8 + (K.card+16-Z.card) := by
  have hne : (∅ : Finset α)∉H := by
    intro h0
    have hsub : Z⊆H := fun B hb => by simpa using ha B hb ∅ h0
    have := Finset.card_le_card hsub
    omega
  have hpos : ∀ A∈K, 1≤A.card := fun A hA=>Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (fun h=>hne (h ▸ hk hA)))
  let P := V.filter (fun x=>({x} : Finset α)∈H)
  let L := K.filter (fun T=>T.card=1)
  have hL : L.card ≤ P.card := by
    have hinc : L ⊆ P.image (fun x=>({x} : Finset α)) := by
      intro T ht
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ht
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hc
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨hs _ (hk hm) (Finset.mem_singleton_self _),hk hm⟩,rfl⟩
    exact (Finset.card_le_card hinc).trans Finset.card_image_le
  by_cases hnon : P.Nonempty
  · obtain ⟨x,hx⟩ := hnon
    obtain ⟨hxV,hxH⟩ := Finset.mem_filter.mp hx
    let T : Finset α := {x}
    let f := fun B : Finset α=>B∪T
    let A := fun D : Finset α=>Z.filter (fun B=>f B=D)
    have hf : ∀ B∈Z,f B∈H := fun B hB=>ha B hB T hxH
    have hsum : (∑ D∈H,(A D).card) = Z.card :=
      (Finset.card_eq_sum_card_fiberwise hf).symm
    have hp : ∀ D∈H,(A D).card≤2 ∧ (D.card≤3 → (A D).card≤1) ∧
        (D.card≤2 → T≠D → (A D).card=0) := by
      intro D hD
      have ht : (T∩V).card=1 := by
        rw [Finset.inter_eq_left.mpr (hs T hxH)]
        exact Finset.card_singleton _
      have h := Small51.preimages (S:=D) (T:=T) (by omega) hz hr
      dsimp only at h
      rw [Finset.inter_eq_left.mpr (hs D hD),ht] at h
      exact h
    have hzero : ∀ D : Finset α, x∉D → (A D).card=0 := by
      intro D h
      apply Finset.card_eq_zero.mpr
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨B,hB⟩
      exact h ((Finset.mem_filter.mp hB).2 ▸ (show x∈f B from
        Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    obtain ⟨Q,hQ,hQK,hxQ⟩ := hmiss x hxV
    have hQ' : Q∈H\K := Finset.mem_sdiff.mpr ⟨hQ,hQK⟩
    have htop : (∑ D∈H\K,(A D).card) ≤ 20 := by
      have hc := Finset.card_sdiff_add_card_eq_card hk
      have her := Finset.card_erase_add_one hQ'
      have h : (∑ D∈(H\K).erase Q,(A D).card) ≤ ∑ _D∈(H\K).erase Q,(2:ℕ) :=
        Finset.sum_le_sum (fun D hD => (hp D
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp hD).2).1).1)
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
      have hs' := Finset.sum_erase_add (H\K) (fun D=>(A D).card) hQ'
      dsimp only at hs'
      rw [hzero Q hxQ] at hs'
      omega
    have hlow : Z.card-20≤∑ D∈K,(A D).card := by
      have hsum2 : (∑ D∈H\K,(A D).card) + (∑ D∈K,(A D).card) = ∑ D∈H,(A D).card := Finset.sum_sdiff hk
      omega
    let U := P.erase x
    have hrow : ∀ D∈K,(A D).card + 2 + (if U=D ∧ 3≤U.card then 1 else 0) ≤
        D.card+(if D.card=1 then 1 else 0)+(if T=D then 1 else 0) := by
      intro D hD
      obtain ⟨h2,h3,h0⟩ := hp D (hk hD)
      have h1 := hpos D hD
      by_cases hu' : U=D ∧ 3≤U.card
      · have h0' := hzero D (by rw [←hu'.1];exact Finset.not_mem_erase _ _)
        rw [if_pos hu',h0']
        have : 3≤D.card := hu'.1 ▸ hu'.2
        omega
      rw [if_neg hu']
      by_cases hd : T=D
      · rw [if_pos hd]; split <;> omega
      have h0' : D.card≤2 → (A D).card=0 := fun h=>h0 h hd
      rw [if_neg hd];split <;> omega
    have hsum' := Finset.sum_le_sum hrow
    have heq : ∀ D : Finset α, (if U=D ∧ 3≤U.card then 1 else 0 : ℕ) =
        (if U=D then (if 3≤U.card then 1 else 0) else 0) := by
      intro D; by_cases h : U=D <;> simp [h]
    have htK : T∈K := hsmall T hxH (by simp [T])
    simp only [heq,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
      Finset.sum_ite_eq,if_pos htK,Finset.sum_boole] at hsum'
    have hsub : P.powerset ⊆ insert ∅ H := by
      intro S hS
      have hd := Finset.mem_powerset.mp hS
      clear hS
      induction S using Finset.induction_on with
      | empty => exact Finset.mem_insert_self _ _
      | @insert y S hy ih =>
        have h1 := (Finset.mem_filter.mp (hd (Finset.mem_insert_self y S))).2
        apply Finset.mem_insert_of_mem
        rcases Finset.mem_insert.mp (ih (Finset.Subset.trans (Finset.subset_insert _ _) hd)) with h|h
        · simpa [h] using h1
        simpa using hu _ h1 S h
    have h4 : P.card≤4 := by
      have ht := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [Finset.card_powerset] at ht
      by_contra h
      have := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤P.card from Nat.lt_of_not_ge h)
      omega
    unfold crownRankSum
    unfold L at hL
    by_cases hP : P.card=4
    · have hc : U.card=3 := by unfold U;have := Finset.card_erase_add_one hx;omega
      have hU : U∈H := (Finset.mem_insert.mp
        (hsub (Finset.mem_powerset.mpr (show U⊆P from Finset.erase_subset _ _)))).resolve_left
          (fun h=>by rw [h,Finset.card_empty] at hc;omega)
      have hUK := hsmall U hU (by omega)
      rw [if_pos hUK,if_pos hc.ge] at hsum'
      omega
    omega
  have hP := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnon)
  let B := H.filter (fun X=>X.card=2)
  let W := H.filter (fun X=>X.card=3 ∨ X.card=4)
  have hpair : B.card^2 ≤ B.card + 6*W.card := binary_square_v51 hu
  have hb : B⊆K := by
    intro X hX
    obtain ⟨hm,h2⟩ := Finset.mem_filter.mp hX
    exact hsmall X hm (by omega)
  have hw : W⊆K\B := by
    intro X hX
    obtain ⟨hm,h34⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_sdiff.mpr ⟨hsmall X hm (by omega),fun h=>by
      have := (Finset.mem_filter.mp h).2;omega⟩
  have hcnt := Finset.card_sdiff_add_card_eq_card hb
  have hle := Finset.card_le_card hw
  have hi := integer_tangent_v49 B.card 8
  have hsum : (∑ _D∈K,(3:ℕ)) ≤ ∑ D∈K,(D.card+(if D∈B then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro D hD
    have h1 := hpos D hD
    have hne1 : D.card≠1 := by
      intro h
      have hh' : 0<L.card := Finset.card_pos.mpr ⟨D,Finset.mem_filter.mpr ⟨hD,h⟩⟩
      omega
    by_cases h2 : D.card=2
    · rw [if_pos (show D∈B from Finset.mem_filter.mpr ⟨hk hD,h2⟩)]
      omega
    omega
  have hB : K.filter (fun D=>D∈B) = B := by ext; simp;exact fun h=>hb h
  rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,hB,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsum
  unfold crownRankSum
  omega
#print axioms rank77
end Frankl78.D10V53

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem ten_rank_cap77_v53 (R : Root F) (hk : 37≤R.k ∧ R.k≤38) (hd : R.d=10) (hh : 28≤R.h ∧ R.h≤29)
    {Z : Family α} {M : Finset α} (hz : Z⊆lower F R.z)
    (hM : M⊆rootVarying F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : 32≤Z.card) (hfreq : ∀ x∈rootVarying F R.z,freq Z x+5≤Z.card) :
    (∑ B∈lower F R.z,(B∩M).card)+3*(R.h-11) ≤ M.card*(R.k-10)+(10-M.card)*(R.h-11)+8+(R.h+5-Z.card) := by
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
    exact Finset.mem_image.mpr ⟨_,upper_UC R.minimal.1.1 _ _ hX _ hY,Finset.union_inter_distrib_right _ _ _⟩
  have hsub : ∀ A∈H,A⊆V := by
    intro A ha
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.inter_subset_right
  have habs := cut_absorbs R.minimal.1.1 R.z
  have ha : Absorbs Z H := by
    intro B hb T ht
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_image.mpr ⟨_,habs B (hz hb) X hX,?_⟩
    unfold f
    rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr (hv B hb)]
  have hKH : K⊆H := Finset.image_subset_image C.sub
  have hsmall : ∀ A∈H,A.card≤4 → A∈K := by
    intro A hA hc'
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hA
    rcases C.part T hT with h|h|⟨q,hq,h⟩
    · subst T
      have heq : f C.top=V := Finset.inter_eq_right.mpr (fun x hx=>C.topFull x hx)
      rw [heq] at hc'
      omega
    · exact Finset.mem_image_of_mem f h
    · subst T
      have ht : 5≤(f (C.Q q)).card :=
        nine_threshold_75_v53 R C hz hv (Finset.Subset.refl V) hfreq q hq
      omega
  have hmiss : ∀ x∈V, ∃ A∈H,A∉K ∧ x∉A := by
    intro x hx
    have hQ := C.threshold x hx
    refine ⟨_,Finset.mem_image_of_mem f hQ.1,?_,fun h=>hQ.2.1 (Finset.mem_inter.mp h).1⟩
    intro h
    obtain ⟨T,hT,he⟩ := Finset.mem_image.mp h
    exact C.selectedNot x hx (inj (C.sub hT) hQ.1 he ▸ hT)
  have hs := D10V53.rank77 hu hsub hKH (by omega) (by omega) (by omega) hsmall hmiss hv hr hl ha
  have hb : crownRankSum K = ∑ x∈V,freq C.K x := by
    unfold crownRankSum K
    rw [Finset.sum_image hi]
    exact trace_incidence_v50 C.K V
  have hcap : ∀ x∈M, freq (lower F R.z) x + freq C.K x ≤ R.k-10 := by
    intro x hx
    have := basic_upper_frequency_budget habs C.sub C.threshold C.inj C.topMem
      C.topFull C.topNot C.selectedNot (fun _ hy=>root_varying_combined_cap R hy) (hM hx)
    change freq (lower F R.z) x + freq C.K x + R.d ≤ R.k at this
    omega
  have h := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have hlost : (∑ x∈V\M,freq C.K x) ≤ ∑ _x∈V\M,(R.h-11) := by
    apply Finset.sum_le_sum
    intro x _
    have hlx : freq C.K x ≤ C.K.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hcM : (V\M).card = 10-M.card := by
    have hh' : (V\M).card + M.card = V.card := Finset.card_sdiff_add_card_eq_card hM
    omega
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hcM] at hlost
  have hh' : (∑ x∈V\M,freq C.K x)+(∑ x∈M,freq C.K x) = ∑ x∈V,freq C.K x :=
    Finset.sum_sdiff hM
  rw [trace_incidence_v50]
  have he : K.card=R.h-11 := by omega
  rw [he] at hs
  have h5 : R.h-11+16=R.h+5 := by omega
  rw [h5] at hs
  omega

#print axioms ten_rank_cap77_v53
end Frankl78

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

private theorem extra1077 {Y Z : Family α} {M : Finset α} {q : ℕ} (hm : 6≤M.card)
    (hq : q=5 ∨ q=6) (hy : 1≤Y.card) (htop : M∈Z)
    (havoid : ∀ x∈M, ∃ B∈Z, x∉B ∧ q≤B.card)
    (hsub : ∀ B∈Z,B⊆M) (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y)
    (h4 : ∀ T∈Y,4≤(T∩M).card) :
    4*Y.card + (M.card-4) + min 2 (Y.card-1)*(q-4) ≤ ∑ T∈Y,(T∩M).card := by
  by_cases ht : ∀ T∈Y, q≤(T∩M).card
  · obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<Y.card by omega)
    have hu := hjoin T hT M htop
    have he : ∀ S∈Y,q+(if M∪T=S then M.card-q else 0) ≤ (S∩M).card := by
      intro S hs
      by_cases h : M∪T=S
      · rw [if_pos h,←h,Finset.inter_eq_right.mpr Finset.subset_union_left];omega
      rw [if_neg h,add_zero]
      exact ht S hs
    have hh := Finset.sum_le_sum he
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_ite_eq,
      if_pos hu] at hh
    rcases hq with rfl|rfl <;> omega
  push_neg at ht
  obtain ⟨T,hT,hlt⟩ := ht
  have hu := hjoin T hT M htop
  obtain ⟨x,hx,hxt⟩ := Finset.not_subset.mp (show ¬M⊆T from fun h=>by
    rw [Finset.inter_eq_right.mpr h] at hlt;omega)
  obtain ⟨B,hB,hxb,hqB⟩ := havoid x hx
  obtain ⟨y,hy',hyt⟩ := Finset.not_subset.mp (show ¬B⊆T from fun h=>by
    have := Finset.card_le_card (Finset.subset_inter h (hsub B hB));omega)
  obtain ⟨C,hC,hyc,hqC⟩ := havoid y (hsub B hB hy')
  have hB' := hjoin T hT B hB
  have hC' := hjoin T hT C hC
  have h1 : M∪T≠B∪T := by
    intro h
    exact hxb ((Finset.mem_union.mp (h ▸ (Finset.mem_union_left T hx))).resolve_right hxt)
  have h2 : M∪T≠C∪T := by
    intro h
    exact hyc ((Finset.mem_union.mp (h ▸ (Finset.mem_union_left T (hsub B hB hy')))).resolve_right hyt)
  have h3 : B∪T≠C∪T := by
    intro h
    exact hyc ((Finset.mem_union.mp (h ▸ (Finset.mem_union_left T hy'))).resolve_right hyt)
  have he : ∀ S∈Y, 4+(if M∪T=S then M.card-4 else 0)+(if B∪T=S then q-4 else 0)+
      (if C∪T=S then q-4 else 0) ≤ (S∩M).card := by
    intro S hs
    by_cases h : M∪T=S
    · subst S
      rw [if_pos rfl,if_neg h1.symm,if_neg h2.symm,Finset.inter_eq_right.mpr Finset.subset_union_left]
      omega
    rw [if_neg h]
    by_cases h' : B∪T=S
    · subst S
      rw [if_pos rfl,if_neg h3.symm]
      have := Finset.card_le_card (Finset.subset_inter (Finset.subset_union_left : B⊆B∪T) (hsub B hB))
      omega
    rw [if_neg h']
    by_cases h'' : C∪T=S
    · subst S
      rw [if_pos rfl]
      have := Finset.card_le_card (Finset.subset_inter (Finset.subset_union_left : C⊆C∪T) (hsub C hC))
      omega
    rw [if_neg h'']
    have := h4 S hs
    omega
  have hh := Finset.sum_le_sum he
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_ite_eq,
    if_pos hu,if_pos hB',if_pos hC'] at hh
  rcases hq with rfl|rfl <;> omega

theorem ten_fibre77_v53 (R : Root F) {M : Finset α} {W Z : Family α}
    (hz : Z⊆F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z)
    (hmax : ∀ B∈Z,B⊆M) (h6 : 6≤M.card) (h34 : 32≤Z.card)
    (hfreq : ∀ x∈M,freq Z x≤27) (hw : W.Nonempty) (hw6 : W.card≤6)
    (ha : Absorbs Z W) :
    4*W.card+M.card+min 2 (W.card-1) ≤ (∑ T∈W,(T∩M).card)+4+
        (if W.card=6 then 1 else 0) := by
  have hr : ∀ B∈Z,B≠∅ → 3≤B.card := fun _ hb=>root_nonempty_rank_three R (hz hb)
  have hjoin : ∀ T∈W,∀ B∈Z,B∪T∈W := fun T ht B hb=>ha B hb T ht
  by_cases h4 : ∀ T∈W, 4≤(T∩M).card
  · have h := extra1077 h6 (q:=5) (Or.inl rfl) (Finset.card_pos.mpr hw) hm (by
      intro x hx
      let K := Z.filter (fun A=>x∉A)
      have hk : K⊆Z := Finset.filter_subset _ _
      have hU : UC K := by
        intro A hA B hB
        exact Finset.mem_filter.mpr ⟨hu A (hk hA) B (hk hB),by
          simp [(Finset.mem_filter.mp hA).2,(Finset.mem_filter.mp hB).2]⟩
      obtain ⟨B,hB,_,hmax⟩ := exists_join_bound hU ∅ (Finset.mem_filter.mpr ⟨h0,by simp⟩) K (fun _ h=>h)
      have h : freq Z x + K.card=Z.card := Finset.card_filter_add_card_filter_not (s:=Z) (fun A=>x∈A)
      have hc' := hfreq x hx
      have hs : K⊆F := Finset.Subset.trans hk hz
      exact ⟨B,hk hB,(Finset.mem_filter.mp hB).2,Nine51.top5 R hs hmax (by omega)⟩) hmax hjoin h4
    omega
  have hlo : ∀ T∈W,3≤(T∩M).card := by
    intro T hT
    apply small_join_rank_bound_v50 h0 hmax hr (t:=W.card-1) (by omega)
    apply le_trans _ (show W.card≤W.card-1+1 by omega)
    apply Finset.card_le_card
    intro S hS
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hS
    exact hjoin T hT B hB
  push_neg at h4
  obtain ⟨T,hT,h3⟩ := h4
  have ht : (T∩M).card=3 := by have := hlo T hT;omega
  let P := fun S : Finset α => Z.filter (fun B=>B∪T=S)
  have hp : (∑ S∈W,(P S).card)=Z.card :=
    (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
  have hu := hjoin T hT M hm
  have hpay : ∀ S∈W, (P S).card+12+(if M∪T=S then 4*(M.card-5) else 0) ≤
      4*(S∩M).card+(if T=S then 2 else 0) := by
    intro S hS
    obtain ⟨h8',h⟩ := Eight51.count ht hmax hr (hlo S hS)
    by_cases he : M∪T=S
    · change (P S).card≤8 at h8'
      subst S
      rw [if_pos rfl,Finset.inter_eq_right.mpr Finset.subset_union_left]
      omega
    rw [if_neg he,add_zero]
    exact h
  have h := Finset.sum_le_sum hpay
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,
    if_pos hT,if_pos hu,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hp] at h
  split <;> omega

#print axioms ten_fibre77_v53
end Frankl78
