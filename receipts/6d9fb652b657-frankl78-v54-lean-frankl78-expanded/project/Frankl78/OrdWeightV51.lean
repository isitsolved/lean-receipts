import Frankl78.ThirteenV51
import Frankl78.QuadWeightV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4500000

theorem ordinary_member_min_v51 {U A : Finset α} (h : A∈ordinaryCrown U) :
    U.card ≤ A.card+1 := by
  rcases Finset.mem_insert.mp h with rfl | he
  · omega
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
  exact (Finset.card_erase_add_one hx).symm.le

theorem ordinary_up_v51 {A D : Finset α} (hA : A∈ordinaryCrown (activeGround F))
    (hD : D∈F) (h : A⊆D) : D∈ordinaryCrown (activeGround F) := by
  by_cases he : A=D
  · rwa [←he]
  have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,he⟩)
  have hm := ordinary_member_min_v51 hA
  exact Finset.mem_insert.mpr (Or.inl (Finset.eq_of_subset_of_card_le (crown_member_ground hD) (by omega)))

theorem ord_weight_12_v51 {C : Family α} (hc : ∀ T∈C,T∈F ∧ T.card=4)
    (hn : (activeGround F).card=12) (A : Finset α) (hA : A∈F) :
    (∑ T∈C,quadCutV51 (ordinaryCrown (activeGround F)) T A) ≤ 35*(A.card-5) := by
  have le : (∑ T∈C,quadCutV51 (ordinaryCrown (activeGround F)) T A) ≤ ∑ T∈C,quadExactV50 T A := by
    apply Finset.sum_le_sum
    intro T _
    have hm : A∪T∈ordinaryCrown (activeGround F) → 12≤(A∪T).card+1 :=
      fun h => hn.symm.le.trans (ordinary_member_min_v51 h)
    unfold quadCutV51 quadExactV50
    by_cases hx : A∪T∈ordinaryCrown (activeGround F)
    · simp [hx,hm hx]
    · simp [hx]
  have := quad_exact_column_v50 hc A hA hn
  omega

theorem ord_weight_13_v51 {C : Family α} (hc : ∀ T∈C,T∈F ∧ T.card=4)
    (hn : (activeGround F).card=13) (A : Finset α) (hA : A∈F) :
    (∑ T∈C,quadCutV51 (ordinaryCrown (activeGround F)) T A) ≤ 29*(A.card-5) := by
  apply le_trans _ (quad_exact_column_v51 hc A hA hn)
  apply Finset.sum_le_sum
  intro T _
  have hm : A∪T∈ordinaryCrown (activeGround F) → 13≤(A∪T).card+1 :=
    fun h => hn.symm.le.trans (ordinary_member_min_v51 h)
  unfold quadCutV51 quadExactV51
  by_cases hx : A∪T∈ordinaryCrown (activeGround F)
  · simp [hx,hm hx]
  · simp [hx]

theorem ord_weight_few_v51 {C : Family α} (hc : ∀ T∈C,T∈F ∧ T.card=4)
    (hn : (activeGround F).card=13) (hb : C.card≤6) (A : Finset α) (_hA : A∈F) :
    (∑ T∈C,quadCutV51 (ordinaryCrown (activeGround F)) T A) ≤ 16*(A.card-5) := by
  by_cases h : A.card≥8
  · have hu : (∑ T∈C,quadCutV51 (ordinaryCrown (activeGround F)) T A) ≤ ∑ _T∈C,(8:ℕ) := by
      apply Finset.sum_le_sum
      intro T _
      unfold quadCutV51
      split_ifs <;> omega
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hu
    omega
  have hz : (∑ T∈C,quadCutV51 (ordinaryCrown (activeGround F)) T A)=0 := by
    apply Finset.sum_eq_zero
    intro T hT
    have he : A∪T∉ordinaryCrown (activeGround F) := by
      intro h'
      have := ordinary_member_min_v51 h'
      have := (hc T hT).2
      have := Finset.card_union_le A T
      omega
    simp [quadCutV51,he]
  omega

theorem ord_quad_bound_v51 (R : Root F) (hspan : R.k≤R.h+4)
    (hn : 10≤(activeGround F).card) {C : Family α} (hc : ∀ T∈C,T∈F ∧ T.card=4)
    (i M : ℕ)
    (hh : ∀ A∈F,(∑ T∈C,quadCutV51 (ordinaryCrown (activeGround F)) T A) ≤ M*(A.card-5)) :
    let n := (activeGround F).card
    let a := (crownTriplesV22 ((F.erase ∅) \ ordinaryCrown (activeGround F))).card
    (12*n+4*(2*i+1))*C.card ≤ (4*R.k+4*a)*C.card + n*(i*(i+1)) +
      M*(∑ A∈ordinaryResidual F,(A.card-5)) := by
  let B := ordinaryCrown (activeGround F)
  let G := ordinaryResidual F
  have h9 := (ordinary_cut_large_v49 R hn hspan).2.1
  have hfreq : ∀ x∈activeGround F,freq (F \ B) x ≤ R.k-(activeGround F).card := by
    intro x hx
    exact Nat.le_sub_of_add_le ((ordinary_residual_freq R hspan hx).le.trans (root_cap R x))
  have ht := quad_weight_sum_v51 R h9 (fun _ ha _ hd h=>ordinary_up_v51 ha hd h) hc hfreq i
  have hq : (∑ A∈G,∑ T∈C,quadCutV51 B T A) ≤ M*(∑ A∈G,(A.card-5)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun A ha=>hh A (Finset.mem_sdiff.mp ha).1)
  have he : crownTriplesV22 (F \ B)=crownTriplesV22 ((F.erase ∅) \ B) := by
    ext A
    by_cases he : A=∅
    · simp [he,crownTriplesV22]
    simp [crownTriplesV22,he]
  have hsize := ordinary_residual_count R hspan
  have hn' := (ordinary_residual_freq R hspan (mem_activeGround.mpr R.zActive)).le.trans (root_cap R R.z)
  have hf := R.size
  have hx : R.k-(activeGround F).card+(activeGround F).card=R.k := by omega
  have hx' := congrArg (fun m=>m*C.card) hx
  have hy := congrArg (fun m=>m*C.card) (show G.card+(activeGround F).card=2*R.k by unfold G; omega)
  change 8*G.card*C.card + (2*i+1)*4*C.card ≤
      (20*(R.k-(activeGround F).card)+4*(crownTriplesV22 (F \ B)).card)*C.card +
      (activeGround F).card*(i*(i+1)) + (∑ A∈G,∑ T∈C,quadCutV51 B T A) at ht
  rw [he] at ht
  dsimp only [G,B] at *
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm (2*i+1) 4] at hx' hy ht ⊢
  have hi : i*(4*C.card) = 4*(i*C.card) := Nat.mul_left_comm _ _ _
  omega
end Frankl78
