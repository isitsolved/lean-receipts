import Frankl78.TenPair77V54

namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem sharp77 (R : Root F) (hn : (activeGround F).card=13)
    {B C : Family α} (hB : ∀ A∈B,11≤A.card) (hr : (B.filter (fun A=>A.card=11)).card≤0)
    (hs : C⊆crownTriplesV22 F) (h7 : C.card≤7) (A : Finset α) (hA : A∈F) :
    (∑ T∈C,cutChargeV51 B T A) ≤ 2*(A.card-5) := by
  have h12 : ∀ T∈C,A∪T∈B→12≤(A∪T).card := by
    intro T _ h
    have := hB _ h
    by_contra! h'
    have he := Finset.card_pos.mpr (show (B.filter (fun A=>A.card=11)).Nonempty from
      ⟨A∪T,Finset.mem_filter.mpr ⟨h,by omega⟩⟩)
    omega
  by_cases h8 : A.card≤8
  · have hz : (∑ T∈C,cutChargeV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_le A T
      have he : A∪T∉B := fun h=>by have := h12 _ ht h;omega
      simp [cutChargeV51,he]
    omega
  obtain ⟨h2,h1⟩ := disjoint_triple_count_v50 R hs A hA (by omega)
  by_cases h9 : A.card=9
  · have h : (∑ T∈C,cutChargeV51 B T A) ≤ ∑ T∈C, (if Disjoint A T then 4 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_add_card_inter A T
      by_cases he : A∪T∈B
      · have := h12 _ ht he
        have hd : Disjoint A T := by rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero];omega
        simp [cutChargeV51,he,hd]
      simp [cutChargeV51,he]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    omega
  have h : (∑ T∈C,cutChargeV51 B T A) ≤ ∑ T∈C, (1 + 3*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold cutChargeV51
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  omega

theorem tangents77 (R : Root F) (hn : (activeGround F).card=13)
    {B Z : Family α} {M : Finset α} {l r : ℕ} (hm : M.card≤10) (hs : Z⊆F)
    (hu : ∀ A∈Z,A⊆M) (hB : ∀ A∈B,11≤A.card) (hr : (B.filter (fun A=>A.card=11)).card≤r)
    (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B) (hf : ∀ x∈activeGround F,freq (F \ B) x ≤ 25+l)
    (hg : (F \ B).card=63+l) (htr : (crownTriplesV22 (F \ B)).card ≤ (crownTriplesV22 Z).card) :
    let e := ∑ A∈(F \ B) \ Z,(A.card-5)
    let a := (crownTriplesV22 Z).card
    let b := (Z.filter (fun A=>A.card=4)).card
    (∀ i : ℕ,6*(41*a+5*(2*i+1)*3*a) ≤ 6*(10*l*a+5*M.card*(i*(i+1)))+
      min (16*a) (max (16*r) (3*(a+6)))*e) ∧
    (r=0 → a≤7 → ∀ i : ℕ,41*a+5*(2*i+1)*3*a≤10*l*a+5*M.card*(i*(i+1))+4*e) ∧
    (∀ i : ℕ,3*(2*(2*i+1)*4*b) ≤ 3*((12*l+5*a)*b+2*M.card*(i*(i+1)))+
      max (12*r) (3*b+25)*e) := by
  intro e a b
  let C := crownTriplesV22 Z
  let W := Z.filter (fun A=>A.card=4)
  let G := F \ B
  let X := G \ Z
  have hc : C⊆crownTriplesV22 F := by
    intro T ht
    obtain ⟨h,h3⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hs h,h3⟩
  have hw : ∀ T∈W, T∈F ∧ T.card=4 := by
    intro T ht
    obtain ⟨h,h4⟩ := Finset.mem_filter.mp ht
    exact ⟨hs h,h4⟩
  have hx : ∀ A∈X,A∈F := fun _ h=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
  have hz : Z⊆G := by
    intro A ha
    exact Finset.mem_sdiff.mpr ⟨hs ha,fun h=>by
      have := hB _ h
      have := Finset.card_le_card (hu _ ha)
      omega⟩
  have hdis : ∀ A∈Z,∀ T∈Z,A∪T∉B := by
    intro A ha T ht h
    have := hB _ h
    have := Finset.card_le_card (Finset.union_subset (hu _ ha) (hu _ ht))
    omega
  constructor
  · intro i
    have hu' : ∀ T∈C,T⊆M := fun _ h=>hu _ (Finset.mem_filter.mp h).1
    have h := weighted_sum_v53 R (fun A ha=>by have := hB _ ha;omega) hup hc hf hu' i
    have hh := Finset.sum_le_sum (s:=X) (fun A ha=>thirteen_trim_triple_column_v53 R hn hB hr hc A (hx A ha))
    rw [←Finset.mul_sum,←Finset.mul_sum] at hh
    have he : (∑ A∈X,∑ T∈C,cutChargeV51 B T A)=∑ A∈G,∑ T∈C,cutChargeV51 B T A := by
      have hz0 : (∑ A∈Z,∑ T∈C,cutChargeV51 B T A)=0 := by
        apply Finset.sum_eq_zero
        intro A ha
        exact Finset.sum_eq_zero fun T ht=>by simp [cutChargeV51,hdis A ha T (Finset.mem_filter.mp ht).1]
      have heq := Finset.sum_sdiff (f:=fun A=>∑ T∈C,cutChargeV51 B T A) hz
      rwa [hz0,add_zero] at heq
    rw [he] at hh
    rw [hg] at h
    dsimp only [e,a,G,C,X] at hh h ⊢
    nlinarith only [hh,h]
  constructor
  · intro hr0 h7 i
    rw [hr0] at hr
    have hu' : ∀ T∈C,T⊆M := fun _ h=>hu _ (Finset.mem_filter.mp h).1
    have h := weighted_sum_v53 R (fun A ha=>by have := hB _ ha;omega) hup hc hf hu' i
    have hh := Finset.sum_le_sum (s:=X) (fun A ha=>sharp77 R hn hB hr hc h7 A (hx A ha))
    rw [←Finset.mul_sum] at hh
    have he : (∑ A∈X,∑ T∈C,cutChargeV51 B T A)=∑ A∈G,∑ T∈C,cutChargeV51 B T A := by
      have hz0 : (∑ A∈Z,∑ T∈C,cutChargeV51 B T A)=0 := by
        apply Finset.sum_eq_zero
        intro A ha
        exact Finset.sum_eq_zero fun T ht=>by simp [cutChargeV51,hdis A ha T (Finset.mem_filter.mp ht).1]
      have heq := Finset.sum_sdiff (f:=fun A=>∑ T∈C,cutChargeV51 B T A) hz
      rwa [hz0,add_zero] at heq
    rw [he] at hh
    rw [hg] at h
    dsimp only [e,a,G,C,X] at hh h ⊢
    nlinarith only [hh,h]
  intro i
  have hu' : ∀ T∈W,T⊆M := fun _ h=>hu _ (Finset.mem_filter.mp h).1
  have h := quad_double_sum_v53 R (fun A ha=>by have := hB _ ha;omega) hup hw hf hu' i
  have hh := Finset.sum_le_sum (s:=X) (fun A ha=>thirteen_trim_quad_column_v53 R hn hB hr hw A (hx A ha))
  rw [←Finset.mul_sum,←Finset.mul_sum] at hh
  have he : (∑ A∈X,∑ T∈W,quadCutV51 B T A)=∑ A∈G,∑ T∈W,quadCutV51 B T A := by
    have hz0 : (∑ A∈Z,∑ T∈W,quadCutV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro A ha
      exact Finset.sum_eq_zero fun T ht=>by simp [quadCutV51,hdis A ha T (Finset.mem_filter.mp ht).1]
    have heq := Finset.sum_sdiff (f:=fun A=>∑ T∈W,quadCutV51 B T A) hz
    rwa [hz0,add_zero] at heq
  rw [he] at hh
  rw [hg] at h
  have hh' := Nat.mul_le_mul_right W.card htr
  dsimp only [e,a,b,G,W,X] at hh hh' h ⊢
  nlinarith only [hh,hh',h]
#print axioms tangents77
end Frankl78.D10V53
