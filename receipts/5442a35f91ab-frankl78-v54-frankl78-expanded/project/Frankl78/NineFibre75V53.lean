import Frankl78.NineBalance73V51
import Frankl78.NineCap75V53
namespace Frankl78.Nine51
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

def Paid75 (y z n : ℕ) : Prop :=
  1≤y ∧ 4*y+5≤n ∧ ((4*y+5+min 2 (y-1)≤n ∧
      (38≤z → 4*y+5+2*min 2 (y-1)≤n)) ∨ (12*y+z+14≤4*n ∧ z+6≤8*y))

theorem extra75 {Y Z : Family α} {M : Finset α} {q : ℕ} (hm : M.card=9)
    (hq : q=5 ∨ q=6) (hy : 1≤Y.card) (htop : M∈Z)
    (havoid : ∀ x∈M, ∃ B∈Z, x∉B ∧ q≤B.card)
    (hsub : ∀ B∈Z,B⊆M) (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y)
    (h4 : ∀ T∈Y,4≤(T∩M).card) :
    4*Y.card + 5 + min 2 (Y.card-1)*(q-4) ≤ ∑ T∈Y,(T∩M).card := by
  by_cases ht : ∀ T∈Y, q≤(T∩M).card
  · obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<Y.card by omega)
    have hu := hjoin T hT M htop
    have he : ∀ S∈Y,q+(if M∪T=S then 9-q else 0) ≤ (S∩M).card := by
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
  have he : ∀ S∈Y, 4+(if M∪T=S then 5 else 0)+(if B∪T=S then q-4 else 0)+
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

theorem pay75 {Y Z : Family α} {M : Finset α} (hm : M.card=9)
    (hy : Y.Nonempty) (hy' : Y.card≤8)
    (h0 : ∅∈Z) (htop : M∈Z) (hsub : ∀ B∈Z,B⊆M)
    (hr : ∀ B∈Z,B≠∅ → 3≤B.card)
    (hjoin : ∀ T∈Y,∀ B∈Z,B∪T∈Y)
    (havoid : ∀ x∈M, ∃ B∈Z, x∉B ∧ 5≤B.card ∧ (38≤Z.card → 6≤B.card))
    (hz : 29≤Z.card) (hz' : 4*Y.card+3≤Z.card) :
    Paid75 Y.card Z.card (∑ T∈Y,(T∩M).card) := by
  have hpos := Finset.card_pos.mpr hy
  refine ⟨hpos,?_,?_⟩
  · have h := Eight51.improved_fibre (Y:=Y) (Z:=Z) (M:=M)
      (by omega) (e:=4) (by decide) (by omega) (by omega) (by omega) h0 htop hsub hr hjoin hy
    omega
  by_cases h4 : ∀ T∈Y, 4≤(T∩M).card
  · left
    constructor
    · have h := extra75 hm (q:=5) (Or.inl rfl) hpos htop (by
        intro x hx
        obtain ⟨B,hB,hxB,h5,_⟩ := havoid x hx
        exact ⟨B,hB,hxB,h5⟩) hsub hjoin h4
      omega
    intro h38
    have h := extra75 hm (q:=6) (Or.inr rfl) hpos htop (by
      intro x hx
      obtain ⟨B,hB,hxB,_,h6⟩ := havoid x hx
      exact ⟨B,hB,hxB,h6 h38⟩) hsub hjoin h4
    omega
  right
  have hlo : ∀ T∈Y,3≤(T∩M).card := by
    intro T hT
    apply small_join_rank_bound_v50 h0 hsub hr (t:=Y.card-1) (by omega)
    apply le_trans _ (show Y.card≤Y.card-1+1 by omega)
    apply Finset.card_le_card
    intro S hS
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hS
    exact hjoin T hT B hB
  push_neg at h4
  obtain ⟨T,hT,h3⟩ := h4
  have ht : (T∩M).card=3 := by have := hlo T hT;omega
  let P := fun S : Finset α => Z.filter (fun B=>B∪T=S)
  have hp : (∑ S∈Y,(P S).card)=Z.card :=
    (Finset.card_eq_sum_card_fiberwise (hjoin T hT)).symm
  have hu := hjoin T hT M htop
  have h0' : ∀ S∈Y, (P S).card+(if T=S then 6 else 0)≤8 := by
    intro S hS
    obtain ⟨h8,h⟩ := Eight51.count ht hsub hr (hlo S hS)
    change (P S).card≤8 at h8
    change (P S).card+12≤_ at h
    by_cases he : T=S
    · subst S
      rw [if_pos rfl] at h ⊢
      omega
    rw [if_neg he];omega
  have h8 := Finset.sum_le_sum h0'
  rw [Finset.sum_add_distrib,hp,Finset.sum_ite_eq,if_pos hT,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h8
  have hpay : ∀ S∈Y, (P S).card+12+(if M∪T=S then 16 else 0) ≤
      4*(S∩M).card+(if T=S then 2 else 0) := by
    intro S hS
    obtain ⟨h8',h⟩ := Eight51.count ht hsub hr (hlo S hS)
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
  omega

theorem arith75 (a b N D : ℕ) (h1 : 28≤a+b+N)
    (ht : a^2+10≤a+2*b+10*N) (hq : b^2+300≤b+20*N+70*D)
    (hd : 4≤D) : a+2≤N+D ∧ (36≤a+b+N → a+4≤N+D) := by
  have ha := integer_tangent_v49 a 10
  have ha' := integer_tangent_v49 a 8
  have ha2 := integer_tangent_v49 a 12
  have hb := integer_tangent_v49 b 14
  have hb' := integer_tangent_v49 b 17
  have hb'' := integer_tangent_v49 b 11
  have hb2 := integer_tangent_v49 b 15
  have hb3 := integer_tangent_v49 b 20
  by_contra! h
  have h : a≤16 := by omega
  interval_cases a <;> norm_num at ht <;> omega

theorem z75 (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z ⊆ F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z)
    (h9 : M.card=9) (hl : 29≤Z.card) :
    4*Z.card ≤ crownRankSum Z+2 ∧
    (37≤Z.card → 4*Z.card≤crownRankSum Z) := by
  have hr : ∀ A∈Z,A≠∅ → 3≤A.card := fun _ h=>root_nonempty_rank_three R (hz h)
  obtain ⟨hs,_,hi,_,_,_⟩ := high_counts_v51 h0 hr
  have ht := Rank50.tail_pair R hz hu hm (by omega)
  have hq := tail_quad_square_v51 hu hm h9
  have hD : 4≤∑ A∈Z,(A.card-5) := by
    have h := Finset.single_le_sum (f:=fun A : Finset α=>A.card-5) (fun _ _=>Nat.zero_le _) hm
    dsimp only at h
    omega
  have := arith75 _ _ _ _ (by omega) ht hq hD
  omega

#print axioms pay75
#print axioms z75
end Frankl78.Nine51
