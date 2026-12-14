import Frankl78.NineScalarV54
namespace Frankl78.Nine51
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 4000000
theorem low77 {I : Family α} {J : Finset α} {z h g t m y a : ℕ} {C N : Finset α → ℕ}
    (hh : 26≤h ∧ h≤29) (h5 : 5≤g) (ht : 2≤t) (hg : g+t+h≤37)
    (hc : y+z+h=77) (hm : 6≤m ∧ m≤9)
    (hr : a+4*z+4*(9-m)+10≤4*(77-h)+h+(h+5-z)+(if 37≤z then 0 else if 31≤z then 1 else 2))
    (hJ : J∈I) (hcJ : C J=g)
    (hprop : ∀ S∈I,S≠J → C S≤t+1)
    (hpay : ∀ S∈I,Paid77 m (C S) z (N S))
    (hsize : ∑ S∈I,C S=y)
    (hsum : ∑ S∈I,N S=a)
    (hi : 2≤I.card) (h2 : I.card=2 → g+5≤y ∧ h+y≤38)
    (hz : 2*h+2*g≤z+34) (hgap : g+5≤y) : False := by
  have hj := hpay J hJ
  rw [hcJ] at hj
  have he := Finset.card_erase_add_one hJ
  have heC := Finset.sum_erase_add I C hJ
  have heN := Finset.sum_erase_add I N hJ
  rw [hcJ,hsize] at heC
  rw [hsum] at heN
  by_cases hi2 : I.card=2
  · have hgap' := h2 hi2
    obtain ⟨T,hT⟩ := Finset.card_eq_one.mp (show (I.erase J).card=1 by omega)
    have ht' := hpay T (Finset.mem_erase.mp (show T∈I.erase J by rw [hT];simp)).2
    rw [hT,Finset.sum_singleton] at heC heN
    have h1 := large77 hj (by omega) (by omega)
    have h2' := large77 ht' (by omega) (by omega)
    rw [if_pos (by omega)] at hr
    omega
  by_cases hi3 : I.card=3
  · obtain ⟨S,T,hn,heq⟩ := Finset.card_eq_two.mp (show (I.erase J).card=2 by omega)
    have hS := Finset.mem_erase.mp (show S∈I.erase J by rw [heq];simp)
    have hT := Finset.mem_erase.mp (show T∈I.erase J by rw [heq];simp)
    rw [heq,Finset.sum_pair hn] at heC heN
    have hu:=hprop S hS.2 hS.1
    have hv:=hprop T hT.2 hT.1
    have h3:=three77 hh h5 ht hg hu hv (by omega) (by omega) hj (hpay S hS.2) (hpay T hT.2)
    split_ifs at * <;> omega
  have h1:=many77 hh h5 (by omega) hz hj
  have hf : ∀ S∈I.erase J,4*C S+(m-4)≤N S := by
    intro S hS
    have := (hpay S (Finset.mem_erase.mp hS).2).2.1
    omega
  have hsum' := Finset.sum_le_sum hf
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hsum'
  have hs : 3*(m-4)≤(I.erase J).card*(m-4) := Nat.mul_le_mul_right _ (by omega)
  omega
#print axioms low77
end Frankl78.Nine51
