import Frankl78.ThirteenBranchColumnV53
import Frankl78.TenThreeV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2400000

theorem weighted_sum_v53 (R : Root F) {B C : Family α}
    (hcut : ∀ A∈B,7≤A.card) (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B)
    (hs : C⊆crownTriplesV22 F) {M : ℕ}
    (hfreq : ∀ x∈activeGround F,freq (F \ B) x ≤ M) {U : Finset α} (hsub : ∀ A∈C,A⊆U) (i : ℕ) :
    8*(F \ B).card*C.card + 5*(2*i+1)*3*C.card ≤
      (18*M+13)*C.card + 5*U.card*(i*(i+1)) +
      2*(∑ A∈F \ B,∑ T∈C,cutChargeV51 B T A) := by
  let G := F \ B
  have hCG : C ⊆ G := by
    intro T hT
    obtain ⟨hf,h3⟩ := Finset.mem_filter.mp (hs hT)
    exact Finset.mem_sdiff.mpr ⟨hf,fun hb=>by have := hcut T hb; omega⟩
  have hrow : ∀ T∈C, 8*G.card+5*(∑ A∈C,(A∩T).card) ≤
      18*M+13+2*(∑ A∈G,cutChargeV51 B T A) := by
    intro T hT
    obtain ⟨hf,h3⟩ := Finset.mem_filter.mp (hs hT)
    have hbase := weighted_fibre_v51 R hcut hup hf h3
    change 8*G.card+5*(∑ A∈G, (if A.card=3 then (A∩T).card else 0)) ≤
      6*(∑ x∈T,freq G x)+13+2*(∑ A∈G,cutChargeV51 B T A) at hbase
    have hw : (∑ A∈C,(A∩T).card) ≤ ∑ A∈G, (if A.card=3 then (A∩T).card else 0) := by
      rw [←Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun _ h => Finset.mem_filter.mpr ⟨hCG h,(Finset.mem_filter.mp (hs h)).2⟩
      · exact fun _ _ _=> Nat.zero_le _
    have hcap : (∑ x∈T,freq G x) ≤ ∑ _x∈T,M :=
      Finset.sum_le_sum (fun x hx=>hfreq x (crown_member_ground hf hx))
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,h3] at hcap
    omega
  have hh := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib (f:=fun _ : Finset α=>18*M+13),
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,
    ←Finset.mul_sum,←Finset.mul_sum,Finset.sum_comm (s:=C) (t:=G)] at hh
  have hl := joint_lower_v51 hsub i
  have hc : crownRankSum C=C.card*3 := Finset.sum_const_nat (fun _ h => (Finset.mem_filter.mp (hs h)).2)
  rw [hc,Nat.mul_comm C.card,←Nat.mul_assoc] at hl
  rw [Nat.mul_comm C.card (8*G.card),Nat.mul_comm C.card (18*M+13)] at hh
  rw [Nat.mul_assoc 5 (2*i+1),Nat.mul_assoc 5,Nat.mul_assoc 5 U.card]
  dsimp only [G] at hh
  omega


theorem quad_double_sum_v53 (R : Root F) {B C : Family α}
    (hcut : ∀ A∈B,9≤A.card) (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B)
    (hs : ∀ T∈C,T∈F ∧ T.card=4) {M : ℕ}
    (hfreq : ∀ x∈activeGround F,freq (F \ B) x ≤ M) {U : Finset α} (hsub : ∀ A∈C,A⊆U) (i : ℕ) :
    8*(F \ B).card*C.card + 2*(2*i+1)*4*C.card ≤
      (20*M+5*(crownTriplesV22 (F \ B)).card+4)*C.card + 2*U.card*(i*(i+1)) +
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
  have hl := joint_lower_v51 hsub i
  have hc : crownRankSum C=C.card*4 := Finset.sum_const_nat (fun _ h => (hs _ h).2)
  rw [hc,Nat.mul_comm C.card,←Nat.mul_assoc] at hl
  rw [Nat.mul_comm C.card (8*G.card),Nat.mul_comm C.card (20*M+5*(crownTriplesV22 G).card+4)] at hh
  rw [Nat.mul_assoc 2 (2*i+1),Nat.mul_assoc 2, Nat.mul_assoc 2 U.card]
  dsimp only [G] at hh
  omega

theorem tangents (R : Root F) (hn : (activeGround F).card=13)
    {B Z : Family α} {M : Finset α} {l r : ℕ} (hm : M.card≤10) (hs : Z⊆F)
    (hu : ∀ A∈Z,A⊆M) (hB : ∀ A∈B,11≤A.card) (hr : (B.filter (fun A=>A.card=11)).card≤r)
    (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B) (hf : ∀ x∈activeGround F,freq (F \ B) x ≤ 24+l)
    (hg : (F \ B).card=61+l) (htr : (crownTriplesV22 (F \ B)).card ≤ (crownTriplesV22 Z).card) :
    let e := ∑ A∈(F \ B) \ Z,(A.card-5)
    let a := (crownTriplesV22 Z).card
    let b := (Z.filter (fun A=>A.card=4)).card
    (∀ i : ℕ,6*(43*a+5*(2*i+1)*3*a) ≤ 6*(10*l*a+5*M.card*(i*(i+1)))+
      min (16*a) (max (16*r) (3*(a+6)))*e) ∧
    (∀ i : ℕ,3*(4*b+2*(2*i+1)*4*b) ≤ 3*((12*l+5*a)*b+2*M.card*(i*(i+1)))+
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
#print axioms tangents
end Frankl78.D10V53
