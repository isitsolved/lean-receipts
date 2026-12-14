import Frankl78.TenBandV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 4300000

def part (Y : Family α) (J S : Finset α) := Y.filter (fun T=>T∩J=S)

theorem disjoint_part (Y : Family α) (J : Finset α) {S T : Finset α} (hne : S≠T) :
    Disjoint (part Y J S) (part Y J T) := by
  apply Finset.disjoint_left.mpr
  intro A ha hb
  exact hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

theorem three_cap {A Y : Family α} {J : Finset α}
    (hy : Y=A.filter (fun T=>(T∩J).Nonempty))
    {p q r : α} (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (he : J={p,q,r}) :
    let C := fun S=>(part Y J S).card
    C {q}+C {p,q}+C {q,r}+C J≤freq A q := by
  intro C
  have hs : ∀ S : Finset α,q∈S → part Y J S⊆column A q := by
    intro S hq T ht
    obtain ⟨ha,he'⟩ := Finset.mem_filter.mp ht
    rw [hy] at ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_inter.mp (he'.symm ▸ hq)).1⟩
  have hu := Finset.card_le_card (Finset.union_subset (Finset.union_subset
    (Finset.union_subset (hs {q} (by simp)) (hs {p,q} (by simp))) (hs {q,r} (by simp))) (hs J (by simp [he])))
  have h1 : ({q} : Finset α) ≠ {p,q} := fun h=>hpq (Finset.mem_singleton.mp (h.symm ▸ Finset.mem_insert_self p {q}))
  have h2 : ({q} : Finset α) ≠ {q,r} := fun h=>hqr (Finset.mem_singleton.mp (h.symm ▸
    (show r∈({q,r} : Finset α) by simp))).symm
  have h3 : ({p,q} : Finset α) ≠ {q,r} := fun h=>by
    have : p∈({q,r} : Finset α) := h ▸ (Finset.mem_insert_self p {q})
    simp [hpq,hpr] at this
  have h4 : ({q} : Finset α) ≠ J := fun h=>hpq (Finset.mem_singleton.mp (h.symm ▸ (show p∈J by simp [he])))
  have h5 : ({p,q} : Finset α) ≠ J := fun h=>by
    have : r∈({p,q} : Finset α) := h.symm ▸ (show r∈J by simp [he])
    simp [Ne.symm hpr,Ne.symm hqr] at this
  have h6 : ({q,r} : Finset α) ≠ J := fun h=>by
    have : p∈({q,r} : Finset α) := h.symm ▸ (show p∈J by simp [he])
    simp [hpq,hpr] at this
  have hd := fun {S T : Finset α} (h:S≠T)=>disjoint_part Y J h
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hd h4,hd h5⟩,hd h6⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd h2,hd h3⟩),
    Finset.card_union_of_disjoint (hd h1)] at hu
  exact hu

theorem side_cap {A Y : Family α} {J : Finset α}
    (hy : Y=A.filter (fun T=>(T∩J).Nonempty))
    {p q r : α} (he : J={p,q,r}) :
    (oneSide A q r).card≤(part Y J {q}).card+(part Y J {p,q}).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro T ht
  obtain ⟨ha,hq,hr⟩ := Finset.mem_filter.mp ht
  have hy' : T∈Y := by
    rw [hy]
    exact Finset.mem_filter.mpr ⟨ha,q,Finset.mem_inter.mpr ⟨hq,by simp [he]⟩⟩
  by_cases hp : p∈T
  · apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨hy',?_⟩
    rw [he,Finset.inter_insert_of_mem hp,Finset.inter_insert_of_mem hq]
    simp [hr]
  apply Finset.mem_union_left
  refine Finset.mem_filter.mpr ⟨hy',?_⟩
  rw [he,Finset.inter_insert_of_not_mem hp,Finset.inter_insert_of_mem hq]
  simp [hr]

theorem missing {A Y : Family α} {J : Finset α}
    (hy : Y=A.filter (fun T=>(T∩J).Nonempty))
    {p q r : α} (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (he : J={p,q,r})
    (h5 : 5≤(part Y J J).card)
    (hsrc : ∀ i∈J,5≤(physicalSources A i).card) (hf : ∀ i∈J,freq A i≤10)
    (hmiss : ({p} : Finset α)∉Y.image (fun T=>T∩J)) :
    let C := fun S=>(part Y J S).card
    C {q}=2 ∧ C {r}=2 ∧ C {p,q}=2 ∧ C {p,r}=2 ∧ C {q,r}=1 ∧ C J=5 := by
  intro C
  have hp : p∈J := by simp [he]
  have hq : q∈J := by simp [he]
  have hr : r∈J := by simp [he]
  have he' : J={p,r,q} := by rw [he]; ext i;simp;tauto
  have heqr : ({r,q}:Finset α)={q,r} := by ext; simp [or_comm]
  have hq' := (three_cap hy hpq hpr hqr he).trans (hf q hq)
  have hr' := (three_cap hy hpr hpq hqr.symm he').trans (hf r hr)
  rw [heqr] at hr'
  have hp' := hsrc p hp
  have hside := (hsrc q hq).trans (pair_side_count (A:=A) hqr)
  have hv := side_cap hy (p:=p) (q:=q) (r:=r) he
  have hw := side_cap hy (p:=p) (q:=r) (r:=q) he'
  let S := physicalSources A p
  let f := fun T : Finset α=>T∩J
  let L : Family α := {{q},{r},{q,r}}
  have hs : ∀ T∈S,T∈Y ∧ f T∈L := by
    intro T ht
    obtain ⟨ha,hn,hi⟩ := Finset.mem_filter.mp ht
    have heT : f T={q} ∨ f T={r} ∨ f T={q,r} := by
      unfold f
      rw [he,Finset.inter_insert_of_not_mem hn]
      by_cases hq' : q∈T <;> by_cases hr' : r∈T
      · right;right;rw [Finset.inter_insert_of_mem hq',Finset.inter_singleton_of_mem hr']
      · left;rw [Finset.inter_insert_of_mem hq'];simp [hr']
      · right;left;rw [Finset.inter_insert_of_not_mem hq',Finset.inter_singleton_of_mem hr']
      exfalso
      have hx : insert p T∩J={p} := by
        ext i
        simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,he]
        constructor
        · rintro ⟨h|h, h'⟩
          · exact h
          rcases h' with h'|h'|h'
          · exact h'
          · exact False.elim (hq' (h' ▸ h))
          exact False.elim (hr' (h' ▸ h))
        exact fun h=>⟨Or.inl h,Or.inl h⟩
      apply hmiss
      rw [hy]
      exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hi,by rw [hx]; simp⟩,hx⟩
    have hn' : (T∩J).Nonempty := by
      change (f T).Nonempty
      rcases heT with h|h|h <;> rw [h] <;> simp
    exact ⟨hy.symm ▸ Finset.mem_filter.mpr ⟨ha,hn'⟩,by simpa [L] using heT⟩
  have hcount : S.card≤∑ X∈L,min (C X) (C (insert p X)) := by
    rw [Finset.card_eq_sum_card_fiberwise (fun T ht=>(hs T ht).2)]
    apply Finset.sum_le_sum
    intro X _
    apply le_min
    · apply Finset.card_le_card
      intro T ht
      obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨(hs T ht).1,he⟩
    apply Finset.card_le_card_of_injOn (fun T=>insert p T)
    · intro T ht
      obtain ⟨ht,heT⟩ := Finset.mem_filter.mp ht
      have hi := (Finset.mem_filter.mp ht).2.2
      have hT : insert p T∈Y := hy.symm ▸ Finset.mem_filter.mpr
        ⟨hi,p,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,hp⟩⟩
      have : insert p T∩J=insert p (T∩J) := by ext i;by_cases h:i=p;subst i;simp [hp];simp [h]
      exact Finset.mem_filter.mpr ⟨hT,this.trans (congrArg (insert p) heT)⟩
    intro T ht U hu hh
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
    exact (Finset.erase_insert h1).symm.trans ((congrArg (fun D : Finset α=>D.erase p) hh).trans (Finset.erase_insert h2))
  have hne : ({q}:Finset α)≠{q,r} := fun h=>hqr (Finset.mem_singleton.mp (h.symm ▸
    (show r∈({q,r} : Finset α) by simp))).symm
  have hne' : ({r}:Finset α)≠{q,r} := fun h=>hqr (Finset.mem_singleton.mp (h.symm ▸
    (show q∈({q,r} : Finset α) by simp)))
  unfold L at hcount
  rw [Finset.sum_insert (by simp [hne,hqr]),Finset.sum_pair hne',←he] at hcount
  unfold S C at hcount
  unfold C
  dsimp only at hq' hr'
  omega
#print axioms missing
end Frankl78.D10V53
