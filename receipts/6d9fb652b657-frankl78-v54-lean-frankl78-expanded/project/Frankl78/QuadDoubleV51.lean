import Frankl78.QuadWeightV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 5000000

/-! Two units per incidence of a four-set with a four-set, allowing
a correction for the diagonal and for triples. -/
theorem quad_trace_double_v51 {D : Finset α} (hd : D.card=4)
    (hu : UC F) (hsub : ∀ X∈F, X⊆D) (htop : D∈F)
    (o : ℕ) (hmin : ∀ X∈F,o+X.card=0 ∨ 3≤o+X.card) :
    (∑ X∈F, (8+(if o+X.card=4 then 2*X.card else 0))) ≤
    (∑ X∈F, (5*X.card+5*(if o+X.card=3 then 1 else 0))) + (if o=0 then 4 else 0) := by
  let S := F.filter (fun X => X.card = 1)
  let P := F.filter (fun X => X.card = 2)
  let L := D.filter (fun x => ({x}:Finset α) ∈ F)
  have h4 : L.card ≤ 4 := (Finset.card_filter_le _ _).trans hd.le
  have hs : S.card ≤ L.card := by
    have hsub' : S ⊆ L.image (fun x => ({x}:Finset α)) := by
      intro A ha
      obtain ⟨hf,h1⟩ := Finset.mem_filter.mp ha
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h1
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨hsub _ hf (Finset.mem_singleton_self _),hf⟩,rfl⟩
    exact (Finset.card_le_card hsub').trans Finset.card_image_le
  have hp : L.card.choose 2 ≤ P.card := by
    rw [←Finset.card_powersetCard]
    apply Finset.card_le_card
    intro A hA
    obtain ⟨ha,h2⟩ := Finset.mem_powersetCard.mp hA
    refine Finset.mem_filter.mpr ⟨?_,h2⟩
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h2
    have hx := (Finset.mem_filter.mp (ha (Finset.mem_insert_self x {y}))).2
    have hy := (Finset.mem_filter.mp (ha (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self y)))).2
    simpa using hu {x} hx {y} hy

  let u : ℕ := if o≥3 then 2 else 0
  let v : ℕ := if o=0 then 4 else 12
  let z : ℕ := if o=3 then 3 else if o=2 then 0 else 8
  let r : ℕ := if o=3 then 5 else if o≥4 then 3 else 0
  let p : ℕ := if o=2 then 2 else 0
  have h6 : P.card ≤ 6 := by
    have hs' : P ⊆ D.powersetCard 2 := fun X h => Finset.mem_powersetCard.mpr
      ⟨hsub X (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
    have := Finset.card_le_card hs'
    rw [Finset.card_powersetCard,hd] at this
    exact this
  have hbal : r*S.card + z + p*P.card ≤ v + u*P.card + (if o=0 then 4 else 0) := by
    have h0 : ∀ l : ℕ, l≤4 → 5*l≤9+2*l.choose 2 ∧ 3*l≤4+2*l.choose 2 := by
      intro l h; interval_cases l <;> decide
    obtain ⟨h1,h2⟩ := h0 _ h4
    have h3 := Nat.mul_le_mul_left 5 hs
    have h4s := Nat.mul_le_mul_left 3 hs
    unfold r z v u p
    split_ifs <;> omega
  have hsum : (∑ X∈F, (8+(if o+X.card=4 then 2*X.card else 0) +
      u*(if X.card=2 then 1 else 0) + (if D=X then v else 0))) ≤
      ∑ X∈F, (5*X.card+5*(if o+X.card=3 then 1 else 0) +
      r*(if X.card=1 then 1 else 0)+(if (∅ : Finset α)=X then z else 0)+p*(if X.card=2 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro X hX
    have hm := hmin X hX
    have h0 : (∅ : Finset α) = X ↔ X.card = 0 := eq_comm.trans Finset.card_eq_zero.symm
    simp only [h0]
    by_cases hD : D=X
    · subst X
      simp [hd,v]
      split_ifs <;> omega
    rw [if_neg hD]
    by_cases h : X.card = 0
    · simp [h,z]; split_ifs <;> omega
    by_cases h1 : X.card=1
    · simp [h1,r]; split_ifs <;> omega
    by_cases h2 : X.card=2
    · simp [h2,u,p]; split_ifs <;> omega
    simp only [if_neg h,if_neg h1,if_neg h2,Nat.mul_zero]
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos htop,
    ←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
    Finset.sum_add_distrib (g:=fun X:Finset α => p*(if X.card=2 then 1 else 0)),
    ←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
    Finset.sum_add_distrib (f:=fun X:Finset α => 5*X.card+5*(if o+X.card=3 then 1 else 0) +
      r*(if X.card=1 then 1 else 0)),
    Finset.sum_add_distrib (f:=fun X:Finset α => 5*X.card+5*(if o+X.card=3 then 1 else 0)),
    Finset.sum_ite_eq,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hsum
  unfold S P at hbal
  split_ifs at hsum hbal ⊢ <;> omega

private theorem qd_exterior_union_v51 (A D : Finset α) : A \ D ∪ D = A ∪ D := by
  ext x
  simp

private theorem qd_low_fibre_v51 (R : Root F) {B : Family α}
    (_hcut : ∀ A∈B,9≤A.card) (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B) {T : Finset α} (hT : T∈F)
    (ht : T.card=4) (O : Finset α) (hO : O ∈ ((F \ B)).image (fun A=>A\T))
    (ho : O∪T ∉ B) :
    let J := ((F \ B)).filter (fun A=>A\T=O)
    (∑ A∈J,(8 + (if A.card=4 then 2*(A∩T).card else 0))) ≤
      ∑ A∈J,(5*(A∩T).card + 5*(if A.card=3 then 1 else 0)+(if T=A then 4 else 0)) := by
  let J := ((F \ B)).filter (fun A=>A\T=O)
  let tr := fun A : Finset α => A∩T
  let K := J.image tr
  have hi : Set.InjOn tr (↑J : Set (Finset α)) := by
    intro A ha B hb he
    have h : A \ T = B \ T :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    calc
      A = (A \ T) ∪ tr A := (Finset.sdiff_union_inter _ _).symm
      _ = (B \ T) ∪ tr B := by rw [h,he]
      _ = B := Finset.sdiff_union_inter _ _
  have hJ : ∀ A∈F, A\T=O → A∈J := by
    intro A ha he
    have ho' := ho
    rw [←he,qd_exterior_union_v51] at ho'
    have hc : A∉B := fun h => ho'
      (hup A h (A∪T) (R.minimal.1.1 A ha T hT) Finset.subset_union_left)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hc⟩,he⟩
  have hu : UC K := by
    intro X hx Y hy
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hfa,hoa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hfb,hob⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_image.mpr ⟨A ∪ B,hJ _ (R.minimal.1.1 A (Finset.mem_sdiff.mp hfa).1 B
      (Finset.mem_sdiff.mp hfb).1) ?_,Finset.union_inter_distrib_right _ _ _⟩
    rw [Finset.union_sdiff_distrib,hoa,hob,Finset.union_idempotent]
  have hs : ∀ X ∈ K, X ⊆ T := by
    intro X hx
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.inter_subset_right
  have top : T ∈ K := by
    obtain ⟨A,hf,he⟩ := Finset.mem_image.mp hO
    refine Finset.mem_image.mpr ⟨A∪T,hJ _ (R.minimal.1.1 A (Finset.mem_sdiff.mp hf).1 T hT) ?_,?_⟩
    · simp [Finset.union_sdiff_distrib,he]
    · exact Finset.inter_eq_right.mpr Finset.subset_union_right

  have hrank : ∀ A∈J,O.card+(tr A).card=A.card := by
    intro A ha
    have h := Finset.card_sdiff_add_card_inter A T
    rw [(Finset.mem_filter.mp ha).2] at h
    exact h
  have hmin : ∀ X∈K,O.card+X.card=0 ∨ 3≤O.card+X.card := by
    intro X hx
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
    rw [hrank A ha]
    by_cases he : A=∅
    · simp [he]
    exact Or.inr (root_nonempty_rank_three R (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1 he)

  have h := quad_trace_double_v51 ht hu hs top O.card hmin
  unfold K at h
  rw [Finset.sum_image hi, Finset.sum_image hi] at h
  have hc : (if O.card=0 then 4 else 0) ≤ ∑ A∈J, (if T=A then 4 else 0 : ℕ) := by
    rw [Finset.sum_ite_eq]
    by_cases h0 : O.card=0
    · have ht' : T∈J := hJ _ hT (by rw [Finset.card_eq_zero.mp h0]; simp)
      rw [if_pos h0,if_pos ht']
    rw [if_neg h0]; omega
  dsimp only
  rw [Finset.sum_add_distrib (f:=fun A : Finset α => 5*(A∩T).card+5*(if A.card=3 then 1 else 0))]
  exact (Finset.sum_congr rfl (s₁:=J) (fun A ha=>by rw [hrank A ha])).le.trans
    (h.trans (Nat.add_le_add (Finset.sum_le_sum (fun A ha=>by rw [hrank A ha])) hc))

theorem quad_double_fibre_v51 (R : Root F) {B : Family α}
    (hcut : ∀ A∈B,9≤A.card) (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B)
    {T : Finset α} (hT : T∈F) (ht : T.card=4) :
    let G := (F \ B)
    8*G.card + (∑ A∈G, (if A.card=4 then 2*(A∩T).card else 0)) ≤
      5*(∑ x∈T,freq G x) + 5*(crownTriplesV22 G).card+4 + (∑ A∈G,quadCutV51 B T A) := by
  classical
  let G := (F \ B)
  let proj := fun A : Finset α => A\T

  let I := G.image proj
  have hproj : ∀ A ∈ G, proj A ∈ I := fun A ha => Finset.mem_image_of_mem _ ha
  have hf : ∀ O∈I, (∑ A ∈ G.filter (fun A=>proj A=O),
      (8+(if A.card=4 then 2*(A∩T).card else 0))) ≤ ∑ A∈G.filter (fun A=>proj A=O),
        (5*(A∩T).card+5*(if A.card=3 then 1 else 0)+(if T=A then 4 else 0)+quadCutV51 B T A) := by
    intro O hO
    have hsame : ∀ A ∈ G.filter (fun A => proj A = O), A∪T=O∪T := by
      intro A hA
      have he : A\T=O := (Finset.mem_filter.mp hA).2
      rw [←he,qd_exterior_union_v51]
    by_cases h : O∪T ∈ B
    · apply Finset.sum_le_sum
      intro A hA
      have hh : A∪T ∈ B := by rw [hsame A hA]; exact h
      have h8 := hcut _ hh
      have hu := Finset.card_union_le A T

      rw [if_neg (show A.card≠4 by omega)]
      have he : Disjoint A T ↔ (A∩T).card=0 :=
        Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
      simp only [quadCutV51,hh,he,true_and]
      split_ifs <;> omega
    · have hl := qd_low_fibre_v51 R hcut hup hT ht O hO h
      exact hl.trans (Finset.sum_le_sum (fun A _ => by omega))
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_fiberwise_of_maps_to hproj,Finset.sum_fiberwise_of_maps_to hproj] at hall
  have hTG : T∈G := Finset.mem_sdiff.mpr ⟨hT,fun h=>by have := hcut T h; omega⟩
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hTG,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    Nat.cast_id,trace_incidence_v50,Finset.sum_boole] at hall
  rw [Nat.mul_comm] at hall
  exact hall

theorem quad_double_sum_v51 (R : Root F) {B C : Family α}
    (hcut : ∀ A∈B,9≤A.card) (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B)
    (hs : ∀ T∈C,T∈F ∧ T.card=4) {M : ℕ}
    (hfreq : ∀ x∈activeGround F,freq (F \ B) x ≤ M) (i : ℕ) :
    8*(F \ B).card*C.card + 2*(2*i+1)*4*C.card ≤
      (20*M+5*(crownTriplesV22 (F \ B)).card+4)*C.card + 2*(activeGround F).card*(i*(i+1)) +
      (∑ A∈F \ B,∑ T∈C,quadCutV51 B T A) := by
  let G := F \ B
  have hrow : ∀ T∈C, 8*G.card+2*(∑ A∈C,(A∩T).card) ≤
      (20*M+5*(crownTriplesV22 G).card+4)+(∑ A∈G,quadCutV51 B T A) := by
    intro T hT
    obtain ⟨hf,h4⟩ := hs T hT
    have hbase := quad_double_fibre_v51 R hcut hup hf h4
    dsimp only at hbase
    have hw : 2*(∑ A∈C,(A∩T).card) ≤ ∑ A∈G, (if A.card=4 then 2*(A∩T).card else 0) := by
      rw [←Finset.sum_filter,Finset.mul_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro A ha
        obtain ⟨hfa,he⟩ := hs A ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfa,fun hb=>by have := hcut A hb; omega⟩,he⟩
      · exact fun _ _ _=> Nat.zero_le _
    have hcap : (∑ x∈T,freq G x) ≤ ∑ _x∈T,M :=
      Finset.sum_le_sum (fun x hx=>hfreq x (crown_member_ground hf hx))
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,h4] at hcap
    unfold G at *
    omega
  have hh := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib (f:=fun _ : Finset α=>20*M+5*(crownTriplesV22 G).card+4),
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,
    ←Finset.mul_sum,Finset.sum_comm (s:=C) (t:=G)] at hh
  have hl := joint_lower_v51 (C:=C) (fun A ha=>crown_member_ground (hs A ha).1) i
  have hc : crownRankSum C=C.card*4 := Finset.sum_const_nat (fun _ h => (hs _ h).2)
  rw [hc,Nat.mul_comm C.card,←Nat.mul_assoc] at hl
  rw [Nat.mul_comm C.card (8*G.card),Nat.mul_comm C.card (20*M+5*(crownTriplesV22 G).card+4)] at hh
  rw [Nat.mul_assoc 2 (2*i+1),Nat.mul_assoc 2, Nat.mul_assoc 2 (activeGround F).card]
  dsimp only [G] at hh
  omega

#print axioms quad_double_sum_v51
end Frankl78
