import Frankl78.GapNineSourceV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- Away from p, q and their common successor v, every global absence
maximum contains both sources. The eight distinct maxima therefore remain
thresholds after restricting to the family containing the two sources. -/
theorem sink_threshold_v51 (R : Root F) (hk : R.k=35)
    (hn : (activeGround F).card=11) (hh : R.h=26)
    {p q v : α} (hpq : p≠q) (hp : Active F p) (hq : Active F q)
    (hv : ProperImpliesV23 F p v) (hw : ProperImpliesV23 F q v) :
    let W := (((activeGround F).erase p).erase q).erase v
    let H := F.filter (fun A=>p∈A ∧ q∈A)
    W.card=8 ∧ ∃ Q : α→Finset α, (∀ w∈W,Threshold H w (Q w)) ∧
      Set.InjOn Q (↑W : Set α) ∧ activeGround F ∈ H ∧ activeGround F ∉ W.image Q := by
  intro W H
  have hpG := mem_activeGround.mpr hp
  have hqG := mem_activeGround.mpr hq
  have hvG : v∈activeGround F := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact crown_member_ground hT (hv.2 T hT hpT)
  have hq' : q∈(activeGround F).erase p := Finset.mem_erase.mpr ⟨hpq.symm,hqG⟩
  have hv' : v∈((activeGround F).erase p).erase q :=
    Finset.mem_erase.mpr ⟨hw.1.symm,Finset.mem_erase.mpr ⟨hv.1.symm,hvG⟩⟩
  have hW : W⊆activeGround F := fun _ hi =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  refine ⟨?_,absenceV23 F,?_,fun _ hi _ hj e => root_absence_inj_v23 R (hW hi) (hW hj) e,?_,?_⟩
  · have := Finset.card_erase_add_one hpG
    have h1 := Finset.card_erase_add_one hq'
    have h2 : W.card+1= _ := Finset.card_erase_add_one hv'
    omega
  · intro w h
    obtain ⟨hwv,h'⟩ := Finset.mem_erase.mp h
    obtain ⟨hwq,h''⟩ := Finset.mem_erase.mp h'
    obtain ⟨hwp,hwG⟩ := Finset.mem_erase.mp h''
    have ht := root_absence_threshold_v23 R hwG
    have hpw : p∈absenceV23 F w := by
      refine Finset.mem_sdiff.mpr ⟨hpG,?_⟩
      intro he
      rcases missing_mem_v23.mp he with e|⟨_,hi⟩
      · exact hwp e.symm
      exact hwv (root_unique_gap9_v51 R hk hn hh hp hi hv)
    have hqw : q∈absenceV23 F w := by
      refine Finset.mem_sdiff.mpr ⟨hqG,?_⟩
      intro he
      rcases missing_mem_v23.mp he with e|⟨_,hi⟩
      · exact hwq e.symm
      exact hwv (root_unique_gap9_v51 R hk hn hh hq hi hw)
    exact ⟨Finset.mem_filter.mpr ⟨ht.1,hpw,hqw⟩,ht.2.1,
      fun T hT => ht.2.2 T (Finset.mem_filter.mp hT).1⟩
  · exact Finset.mem_filter.mpr ⟨root_actual_crown_subset_v23 R (Finset.mem_insert_self _ _),hpG,hqG⟩
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
    exact (root_absence_threshold_v23 R (hW hw)).2.1 (he.symm ▸ hW hw)

#print axioms sink_threshold_v51
end Frankl78
