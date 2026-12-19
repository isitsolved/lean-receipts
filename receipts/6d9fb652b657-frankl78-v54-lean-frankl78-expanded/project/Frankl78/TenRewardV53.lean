import Frankl78.TenMissingV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 4700000

def reward (m n : ℕ) := (m-4)+(if n=6 then 1 else min 2 (n-1))

theorem bonus_missing {A Y : Family α} {J : Finset α}
    (hy : Y=A.filter (fun T=>(T∩J).Nonempty))
    {p q r : α} (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (he : J={p,q,r})
    (h5 : 5≤(part Y J J).card)
    (hsrc : ∀ i∈J,5≤(physicalSources A i).card) (hf : ∀ i∈J,freq A i≤10)
    (hmiss : ({p} : Finset α)∉Y.image (fun T=>T∩J))
    {m : ℕ} (hm : 6≤m) :
    6*m≤(∑ S∈Y.image (fun T=>T∩J),reward m (part Y J S).card)+18 ∧ Y.card≤15 := by
  let I := Y.image (fun T=>T∩J)
  let C := fun S=>(part Y J S).card
  let L : Family α := {{q},{r},{p,q},{p,r},{q,r},J}
  obtain ⟨h1,h2,h3,h4,h5',h6⟩ := missing hy hpq hpr hqr he h5 hsrc hf hmiss
  dsimp only at h1 h2 h3 h4 h5' h6
  have hsub : L⊆I := by
    intro S hs
    have hc : 0<(part Y J S).card := by
      simp only [L,Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    obtain ⟨T,ht⟩ := Finset.card_pos.mp hc
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mp ht⟩
  have hv := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun S=>reward m (C S)) hsub (fun _ _ _=>Nat.zero_le _)
  let label := fun S : Finset α=>(if p∈S then 1 else 0)+(if q∈S then 2 else 0)+(if r∈S then 4 else 0)
  have hne : ∀ S T,label S≠label T → S≠T := fun S T h e=>h (congrArg label e)
  have hq : ({q}:Finset α)∉({{r},{p,q},{p,r},{q,r},J}:Family α) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨hne _ _ ?_,hne _ _ ?_,hne _ _ ?_,hne _ _ ?_,hne _ _ ?_⟩ <;>
      simp [label,he,hpq,hpr,hqr,hpq.symm,hpr.symm,hqr.symm]
  have hr : ({r}:Finset α)∉({{p,q},{p,r},{q,r},J}:Family α) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨hne _ _ ?_,hne _ _ ?_,hne _ _ ?_,hne _ _ ?_⟩ <;>
      simp [label,he,hpq,hpr,hqr,hpq.symm,hpr.symm,hqr.symm]
  have hpq' : ({p,q}:Finset α)∉({{p,r},{q,r},J}:Family α) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨hne _ _ ?_,hne _ _ ?_,hne _ _ ?_⟩ <;>
      simp [label,he,hpq,hpr,hqr,hpq.symm,hpr.symm,hqr.symm]
  have hpr' : ({p,r}:Finset α)∉({{q,r},J}:Family α) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨hne _ _ ?_,hne _ _ ?_⟩ <;>
      simp [label,he,hpq,hpr,hqr,hpq.symm,hpr.symm,hqr.symm]
  have hqr' : ({q,r}:Finset α)≠J := hne _ _ (by
    simp [label,he,hpq,hpr,hqr,hpq.symm,hpr.symm,hqr.symm])
  unfold L C at hv
  rw [Finset.sum_insert hq,Finset.sum_insert hr,Finset.sum_insert hpq',Finset.sum_insert hpr',
    Finset.sum_pair hqr',h1,h2,h3,h4,h5',h6] at hv
  constructor
  · change _ ≤ (∑ S∈I,reward m (part Y J S).card)+18
    simp only [reward,show (2:ℕ)≠6 by decide,show (1:ℕ)≠6 by decide,show (5:ℕ)≠6 by decide,if_false] at hv ⊢
    omega
  have hs : Y⊆column A q ∪ column A r := by
    intro T ht
    have ht' := ht
    rw [hy] at ht'
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp ht'
    by_cases hq : q∈T
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hq⟩)
    by_cases hr : r∈T
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,hr⟩)
    exfalso
    obtain ⟨i,hi⟩ := hn
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
    have hp : p∈T := by
      rw [he] at hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | assumption | contradiction
    exact hmiss (Finset.mem_image.mpr ⟨T,ht,by
      rw [he,Finset.inter_insert_of_mem hp,Finset.inter_insert_of_not_mem hq]
      simp [hr]⟩)
  have hsq : (column A q).card≤10 := hf q (by simp [he])
  have hsr : (column A r).card≤10 := hf r (by simp [he])
  have hsrq : part Y J J⊆column A q∩column A r := by
    intro T ht
    obtain ⟨ha,h⟩ := Finset.mem_filter.mp ht
    rw [hy] at ha
    have hi := Finset.inter_eq_right.mp h
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,hi (by simp [he])⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,hi (by simp [he])⟩⟩
  have := Finset.card_le_card hs
  have := Finset.card_le_card hsrq
  have := Finset.card_union_add_card_inter (column A q) (column A r)
  omega
#print axioms bonus_missing
end Frankl78.D10V53
