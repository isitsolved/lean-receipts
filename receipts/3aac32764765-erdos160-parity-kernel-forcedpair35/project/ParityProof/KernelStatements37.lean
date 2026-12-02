import ParityProof.Grid37

namespace ParityPalettes

theorem forcedPair37 (left right : Nat) (hl : legal 19 left = true)
    (hr : legal 18 right = true) (wl : left < 4^19) (wr : right < 4^18) :
    ∃ row ∈ crossRows 37, sameAt 37 left false row = true ∧ sameAt 37 right true row = true := by
  obtain ⟨p,hp,lp⟩ := normalize 15 left hl wl
  obtain ⟨q,hq,rq⟩ := normalize 14 right hr wr
  have t := table37Kernel
  unfold incompatible37 at t
  simp only [List.all_eq_true,List.mem_map,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂, bne_iff_ne] at t
  have hx := t _ lp _ rq
  change eqMask 37 (rename p ((37+1-Bool.false.toNat)/2) left) false &&&
    eqMask 37 (rename q ((37+1-Bool.true.toNat)/2) right) true ≠ 0 at hx
  rw [eqMask_rename p hp, eqMask_rename q hq] at hx
  by_contra! h
  apply hx
  exact and_zero_of_avoids _ _ _ (by simpa using h)

end ParityPalettes

