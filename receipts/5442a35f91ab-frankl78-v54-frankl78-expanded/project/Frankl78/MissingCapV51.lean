import Frankl78.UpperCapV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2200000

/-- On any subset M of the varying labels we can still charge at
least one incidence per unused upper row unless that row projects to
a subset of the omitted labels. -/
theorem projected_cap_v51 (R : Root F) {M : Finset α} (hM : M ⊆ rootVarying F R.z) :
    (∑ B∈lower F R.z,(B∩M).card)+ (R.h-R.d-1)+M.card*R.d ≤
      M.card*R.k+2^(R.d-M.card) := by
  obtain ⟨C⟩ := root_upper_data R
  let V := rootVarying F R.z
  let f := fun B : Finset α=>B∩V
  let K := C.K
  have hV : V.card=R.d := rfl
  have hi : Set.InjOn f (↑K : Set (Finset α)) :=
    fun _ ha _ hb h=>root_upper_projection_inj (C.sub ha) (C.sub hb) h
  have hsize : R.h=K.card+R.d+1 := C.size.symm
  have h0 : (K.filter (fun B=>B∩M=∅)).card ≤ 2^(R.d-M.card) := by
    have hh : (K.filter (fun B=>B∩M=∅)).card ≤ (V\M).powerset.card := by
      apply Finset.card_le_card_of_injOn f _ (hi.mono (show (↑(K.filter
        (fun B=>B∩M=∅)) : Set (Finset α)) ⊆ ↑K from Finset.filter_subset _ _))
      intro B hB
      apply Finset.mem_powerset.mpr
      intro x hx
      obtain ⟨hb,hv⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hv,fun hm=>Finset.not_mem_empty x
        ((Finset.mem_filter.mp hB).2 ▸ (show x∈B∩M from Finset.mem_inter.mpr ⟨hb,hm⟩))⟩
    have hcard : (V\M).card = R.d-M.card := by
      have h : (V\M).card + M.card = V.card := Finset.card_sdiff_add_card_eq_card hM
      omega
    rw [Finset.card_powerset,hcard] at hh
    exact hh
  have hs : (∑ _B∈K,(1:ℕ)) ≤ ∑ B∈K, ((B∩M).card+if B∩M=∅ then 1 else 0) := by
    apply Finset.sum_le_sum
    intro B _
    split
    · omega
    next h => exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,Finset.sum_add_distrib,
    Finset.sum_boole,Nat.cast_id,trace_incidence_v50] at hs
  have hcap : ∀ x∈M, freq (lower F R.z) x + freq K x + R.d ≤ R.k :=
    fun _ hx=> basic_upper_frequency_budget (cut_absorbs R.minimal.1.1 R.z)
      C.sub C.threshold C.inj C.topMem C.topFull C.topNot C.selectedNot
      (fun _ hy=>root_varying_combined_cap R hy) (hM hx)
  have h := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id] at h
  rw [trace_incidence_v50]
  omega

#print axioms projected_cap_v51
end Frankl78
