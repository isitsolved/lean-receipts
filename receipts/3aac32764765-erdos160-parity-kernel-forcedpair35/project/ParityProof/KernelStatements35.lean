import ParityProof.Grid35

namespace ParityPalettes

theorem forcedPair35 (left right : Nat) (a b : Fin 4) (hl : legal 18 left = true)
    (hr : legal 17 right = true) (wl : left < 4^18) (wr : right < 4^17) :
    ∃ r ∈ crossRows 35,
      (sameAt 35 left false r = true ∧ sameAt 35 right true r = true) ∨
      (hasShared 35 left false a true r = true ∧ hasShared 35 right true b false r = true) ∨
      (hasShared 35 left false a false r = true ∧ hasShared 35 right true b true r = true) := by
  obtain ⟨p,hp,lp⟩ := normalize 14 left hl wl
  obtain ⟨q,hq,rq⟩ := normalize 13 right hr wr
  have t := table35Kernel
  unfold incompatible35 at t
  simp only [List.all_eq_true,List.mem_map,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂,Bool.or_eq_true,bne_iff_ne] at t
  rcases t _ lp _ rq with separate | shared
  · change eqMask 35 (rename p ((35+1-Bool.false.toNat)/2) left) false &&&
      eqMask 35 (rename q ((35+1-Bool.true.toNat)/2) right) true ≠ 0 at separate
    rw [eqMask_rename p hp, eqMask_rename q hq] at separate
    obtain ⟨r, hr, h⟩ := overlap_of_ne_zero _ _ _ separate
    exact ⟨r,hr,Or.inl h⟩
  · simp only [info,List.mem_map,forall_exists_index,and_imp,
      List.mem_finRange, forall_const] at shared
    have hh := shared _ (p a) rfl _ (q b) rfl
    change (marks 35 (rename p ((35+1-Bool.false.toNat)/2) left) false (p a)).1 &&&
        (marks 35 (rename q ((35+1-Bool.true.toNat)/2) right) true (q b)).2 ≠ 0 ∨
      (marks 35 (rename p ((35+1-Bool.false.toNat)/2) left) false (p a)).2 &&&
        (marks 35 (rename q ((35+1-Bool.true.toNat)/2) right) true (q b)).1 ≠ 0 at hh
    rw [marks_rename p hp,marks_rename q hq] at hh
    rcases hh with h | h
    · obtain ⟨r, hr, hv⟩ := overlap_of_ne_zero _ _ _ h
      exact ⟨r,hr,Or.inr (Or.inl hv)⟩
    · obtain ⟨r, hr, hv⟩ := overlap_of_ne_zero _ _ _ h
      exact ⟨r,hr,Or.inr (Or.inr hv)⟩

end ParityPalettes

