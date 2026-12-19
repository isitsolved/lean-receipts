import Frankl78.Eight71V51
namespace Frankl78.Nine51
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3800000

theorem rank73 {H K Z : Family α} {V : Finset α}
    (hu : UC H) (hs : ∀ A∈H,A⊆V) (hk : K⊆H)
    (hh : H.card=K.card+10) (he : 16≤K.card) (he' : K.card≤17)
    (hsmall : ∀ A∈H,A.card≤4 → A∈K)
    (hmiss : ∀ x∈V, ∃ A∈H,A∉K ∧ x∉A)
    (hz : ∀ B∈Z,B⊆V) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hl : 30≤Z.card) (ha : Absorbs Z H) : 3*K.card ≤ crownRankSum K + 7 + (K.card+15-Z.card) := by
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
    have htop : (∑ D∈H\K,(A D).card) ≤ 18 := by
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
    have hlow : Z.card-18≤∑ D∈K,(A D).card := by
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
#print axioms rank73
end Frankl78.Nine51
