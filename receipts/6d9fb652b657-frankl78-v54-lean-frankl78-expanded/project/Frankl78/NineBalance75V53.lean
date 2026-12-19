import Frankl78.NineCount75V53
namespace Frankl78.Nine51
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

theorem proper75 {A Y : Family α} {J : Finset α} {Q : α → Finset α}
    (hQ : ∀ i∈J, Threshold A i (Q i))
    {t : ℕ} (hc : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hy : Y ⊆ A) {T : Finset α} (hne : (T∩J).Nonempty) (hfull : ¬J⊆T) :
    (Y.filter (fun D => D∩J=T∩J)).card ≤ t+1 := by
  have ht : ∀ D∈Y.filter (fun B => B∩J=T∩J), ∀ i∈J, i∈D ↔ i∈T := by
    intro D hD i hi
    have he := congrArg (fun E : Finset α => i ∈ E) (Finset.mem_filter.mp hD).2
    simpa only [Finset.mem_inter,hi,and_true] using (Iff.of_eq he)
  obtain ⟨q,hq,hqt⟩ := Finset.not_subset.mp hfull
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hxt,hxj⟩ := Finset.mem_inter.mp hx
  let P := properUnselected A J Q
  let S := (selected J Q).filter (fun C => ∀ i ∈ J, i ∈ C ↔ i ∈ T)
  have hS : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro B hb C hh
    obtain ⟨hB,hbt⟩ := Finset.mem_filter.mp hb
    obtain ⟨hC,hct⟩ := Finset.mem_filter.mp hh
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hC
    exact Finset.Subset.antisymm
      ((hQ j hj).2.2 _ (hQ i hi).1 (fun h=>(hQ j hj).2.1 ((hct j hj).mpr ((hbt j hj).mp h))))
      ((hQ i hi).2.2 _ (hQ j hj).1 (fun h=>(hQ i hi).2.1 ((hbt i hi).mpr ((hct i hi).mp h))))
  have sub : Y.filter (fun D => D∩J=T∩J) ⊆ S ∪ column P x := by
    intro D hD
    by_cases hs : D∈selected J Q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,ht D hD⟩)
    have hx' := (ht D hD x hxj).mpr hxt
    have hn : ¬ J ⊆ D := fun h => hqt ((ht D hD q hq).mp (h hq))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hy (Finset.mem_filter.mp hD).1,⟨x,Finset.mem_inter.mpr ⟨hx',hxj⟩⟩,hn,hs⟩,hx'⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hf : (column P x).card ≤ t := hc x hxj
  omega

theorem low75 {I : Family α} {J : Finset α} {z h g t d y a : ℕ} {C N : Finset α → ℕ}
    (hh : 26≤h ∧ h≤28) (h5 : 5≤g) (ht : 2≤t) (hg : g+t+h≤36)
    (hc : y+z+h=75)
    (hcZ : 4*z≤d+2 ∧ (31≤z → 4*z≤d+1) ∧ (37≤z → 4*z≤d))
    (hr : a+d+3*(h-10)≤259+(h+5-z))
    (hJ : J∈I) (hcJ : C J=g)
    (hprop : ∀ S∈I,S≠J → C S≤t+1)
    (hpay : ∀ S∈I,Paid75 (C S) z (N S))
    (hsize : ∑ S∈I,C S=y)
    (hsum : ∑ S∈I,N S=a)
    (hi : 2≤I.card) (h2 : I.card=2 → g+5≤y ∧ h+y≤37)
    (hz : 29≤z ∧ (h=27 → 31≤z) ∧ (h=28 → 33≤z)) : False := by
  have hj := hpay J hJ
  rw [hcJ] at hj
  have he := Finset.card_erase_add_one hJ
  have heC := Finset.sum_erase_add I C hJ
  have heN := Finset.sum_erase_add I N hJ
  rw [hcJ,hsize] at heC
  rw [hsum] at heN
  by_cases hi2 : I.card=2
  · have hgap := h2 hi2
    obtain ⟨T,hT⟩ := Finset.card_eq_one.mp (show (I.erase J).card=1 by omega)
    have ht' := hpay T (Finset.mem_erase.mp (show T∈I.erase J by rw [hT];simp)).2
    rw [hT,Finset.sum_singleton] at heC heN
    exact two75 hh h5 (by omega : 5≤C T) (by omega) (by omega) hcZ.2.2 (by omega) hj ht'
  by_cases hi3 : I.card=3
  · obtain ⟨S,T,hn,heq⟩ := Finset.card_eq_two.mp (show (I.erase J).card=2 by omega)
    have hS := Finset.mem_erase.mp (show S∈I.erase J by rw [heq];simp)
    have hT := Finset.mem_erase.mp (show T∈I.erase J by rw [heq];simp)
    rw [heq,Finset.sum_pair hn] at heC heN
    exact three75 hh h5 ht hg (hprop S hS.2 hS.1) (hprop T hT.2 hT.1) (by omega)
      hcZ (by omega) hj (hpay S hS.2) (hpay T hT.2)
  have hf : ∀ S∈I,4*C S+5≤N S := fun S hS=>(hpay S hS).2.1
  have hsum' := Finset.sum_le_sum hf
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hsize,hsum] at hsum'
  omega
#print axioms low75
end Frankl78.Nine51
