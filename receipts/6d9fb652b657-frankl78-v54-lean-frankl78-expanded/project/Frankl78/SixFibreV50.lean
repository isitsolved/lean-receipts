import Frankl78.Boundary63V50

/-! A trace fibre of size at most six. If a row has rank at most two,
its joins with the empty-trace family fill the fibre. Count the preimages
of each join and pay for the low row from the other non-full rows. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3000000

theorem six_fibre_v50 {Y Z : Family α} {V : Finset α}
    (hv : V.card=6) (h19 : 19≤Z.card) (h0 : ∅∈Z) (htop : V∈Z)
    (hsub : ∀ B∈Z,B⊆V) (hr : ∀ B∈Z,B≠∅→3≤B.card)
    (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y) (hcap : Y.card≤6) :
    (∑ T∈Y, (3 + (if V⊆T then 3 else 0) : ℕ)) ≤ ∑ T∈Y,(T∩V).card := by
  classical
  by_cases ht : ∀ T∈Y,3≤(T∩V).card
  · apply Finset.sum_le_sum
    intro T hT
    by_cases he : V⊆T
    · rw [if_pos he,Finset.inter_eq_right.mpr he,hv]
    · rw [if_neg he,add_zero]; exact ht T hT
  push_neg at ht
  obtain ⟨T,hT,h2⟩ := ht
  let f := fun B : Finset α => B∪T
  let P := fun S : Finset α => Z.filter (fun B => f B=S)
  have hm : ∀ B∈Z,f B∈Y := hjoin T hT
  have he : Z.image f = Y := by
    have hsub' : Z.image f ⊆ Y := by
      intro S hS
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hS
      exact hm B hB
    by_contra hne
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub',hne⟩)
    have hc : (Z.image (fun B => B∪T)).card ≤ 4+1 := by
      change (Z.image f).card ≤ 4+1
      omega
    exact (not_lt_of_ge (small_join_rank_bound_v50 h0 hsub hr (t:=4) (by omega) hc)) h2
  have hsum : ∑ S∈Y, (P S).card = Z.card := (Finset.card_eq_sum_card_fiberwise hm).symm
  have hP4 : ∀ S,(P S).card≤4 := by
    intro S
    have h : (P S).card ≤ (T∩V).powerset.card := by
      apply Finset.card_le_card_of_injOn (fun B=>B∩T)
      · intro B hb
        have hB := (Finset.mem_filter.mp hb).1
        exact Finset.mem_powerset.mpr (fun x hx=>Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hx).2,hsub B hB (Finset.mem_inter.mp hx).1⟩)
      · intro B hB C hC hi
        have hu : B∪T=C∪T :=
          (Finset.mem_filter.mp hB).2.trans (Finset.mem_filter.mp hC).2.symm
        change B∩T=C∩T at hi
        ext x
        have hu' := congrArg (fun D : Finset α=>x∈D) hu
        have hi' := congrArg (fun D : Finset α=>x∈D) hi
        simp only [Finset.mem_union,Finset.mem_inter] at hu' hi'
        tauto
    rw [Finset.card_powerset] at h
    exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show (T∩V).card≤2 by omega))
  have hU : V∪T ∈ Y := hm V htop
  have hpay : ∀ S∈Y,
      3*(3+(if V⊆S then 3 else 0)) + (P S).card ≤
      3*(S∩V).card + 1 + (if T=S then 9 else 0) + (if V∪T=S then 3 else 0) := by
    intro S hS
    have h4 := hP4 S
    by_cases hST : T=S
    · subst S
      have h1 : (P T).card≤1 := by
        have h : P T ⊆ {∅} := by
          intro B hb
          obtain ⟨hB,he⟩ := Finset.mem_filter.mp hb
          apply Finset.mem_singleton.mpr
          by_contra hn
          have hu : B⊆T := by
            change B∪T=T at he
            exact he ▸ (Finset.subset_union_left : B⊆B∪T)
          have hc := Finset.card_le_card (Finset.subset_inter hu (hsub B hB))
          have := hr B hB hn
          omega
        exact (Finset.card_le_card h).trans (by simp)
      have hn : ¬V⊆T := by intro hs; rw [Finset.inter_eq_right.mpr hs,hv] at h2;omega
      rw [if_neg hn,if_pos rfl]
      omega
    obtain ⟨B,hB,hf⟩ := Finset.mem_image.mp (show S∈Z.image f by rw [he];exact hS)
    change B∪T=S at hf
    by_cases hV : V⊆S
    · have hEq : V∪T=S := by
        apply Finset.Subset.antisymm
        · exact Finset.union_subset hV (hf ▸ (Finset.subset_union_right : T⊆B∪T))
        · rw [←hf]; exact Finset.union_subset_union (hsub B hB) (Finset.Subset.refl _)
      rw [if_pos hV,if_pos hEq,Finset.inter_eq_right.mpr hV,hv]
      omega
    rw [if_neg hV]
    have hlow : ∀ C∈P S,3≤C.card ∧ C⊆S∩V := by
      intro C hc
      obtain ⟨hC,hCS⟩ := Finset.mem_filter.mp hc
      change C∪T=S at hCS
      have hn : C≠∅ := by intro he; rw [he,Finset.empty_union] at hCS;exact hST hCS
      exact ⟨hr C hC hn,Finset.subset_inter
        (hCS ▸ (Finset.subset_union_left : C⊆C∪T)) (hsub C hC)⟩
    obtain ⟨hb,hbs⟩ := hlow B (Finset.mem_filter.mpr ⟨hB,hf⟩)
    have hc := Finset.card_le_card hbs
    by_cases h3 : (S∩V).card=3
    · have hsub' : P S ⊆ {S∩V} := by
        intro C hC
        obtain ⟨hl,hs⟩ := hlow C hC
        exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hs (by omega))
      have h1 := Finset.card_le_card hsub'
      rw [Finset.card_singleton] at h1
      omega
    omega
  have hs := Finset.sum_le_sum hpay
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,
    if_pos hT,if_pos hU,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hsum] at hs ⊢
  omega

#print axioms six_fibre_v50
end Frankl78
