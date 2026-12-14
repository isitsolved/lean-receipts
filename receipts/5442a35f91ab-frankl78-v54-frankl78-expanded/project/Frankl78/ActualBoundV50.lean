import Frankl78.ActualFibreV50
import Frankl78.ActualColumnV50
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem actual_double_count_v50 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=31) (hspan : R.k ≤ R.h+8) :
    let G := (F.erase ∅) \ actualCrownV23 F
    let a := (crownTriplesV22 G).card
    48*a ≤ max 16 (a+6) * (∑ A∈G, (A.card-5)) := by
  let G := (F.erase ∅) \ actualCrownV23 F
  let C := crownTriplesV22 G
  have hg : actualResidualV25 F ⊆ F := Finset.sdiff_subset
  have hs : C ⊆ crownTriplesV22 F := by
    intro T ht
    obtain ⟨hm,h3⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h3⟩
  have hh := actual_charge_sum_v50 R hn hspan hs hg (m:=24)
    (fun T ht=>actual_charge_row_v50 R hn hk hspan (Finset.mem_filter.mp (hs ht)).1
      (Finset.mem_filter.mp (hs ht)).2)
  have heg : G=(actualResidualV25 F).erase ∅ := by
    ext A
    simp [G,actualResidualV25,and_assoc,and_left_comm,and_comm]
  have he : (∑ A∈actualResidualV25 F,(A.card-5)) = ∑ A∈G,(A.card-5) := by
    rw [heg]
    by_cases h0 : (∅ : Finset α)∈actualResidualV25 F
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  rw [he] at hh
  change 48*C.card ≤ max 16 (C.card+6)*(∑ A∈G, (A.card-5))
  omega
#print axioms actual_double_count_v50
end Frankl78
