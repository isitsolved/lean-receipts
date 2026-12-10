import HeZhangSphere.ThreeSeam

namespace HeZhang.FacialMap.Sphere.Branch222
variable {n : Nat} {G : Map n}

def matchedPorts (M : Perfect G) (R : Fin n → Bool) :=
  Finset.univ.filter (fun x => R x && !R (M.mate x))

/-- Each perfect matching uses exactly one edge of every actual three-edge cut.
This permits agreements on a selected triangle seam to be read in both
directions even though the definition of forcing only gives one direction. -/
theorem three_cut_tight (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) (M : Perfect G) :
    (matchedPorts M R).card = 1 := by
  classical
  obtain ⟨b,port⟩ := three_crossings_part P R three
  let sign : ℤ := if b then -1 else 1
  let mass := ∑ x : Fin n, if R x then spin P x else 0
  have all (d : Dart G) (hd : d ∈ crossings R) : spin P d.val.1 = sign := by
    simp only [spin,sign,port d hd]
  have trip := three_times_mass P R
  conv at trip => rhs; rw [←Finset.sum_filter]
  change 3*mass = ∑ d ∈ crossings R, spin P d.val.1 at trip
  rw [Finset.sum_congr rfl all,Finset.sum_const,nsmul_eq_mul,show (crossings (G := G) R).card = 3 from three] at trip
  let inside (x : Fin n) : ℤ := if R x && R (M.mate x) then spin P x else 0
  let flip : Fin n ≃ Fin n := ⟨M.mate,M.mate,M.invol,M.invol⟩
  have anti (x : Fin n) : inside (flip x) = -inside x := by
    change inside (M.mate x) = _
    simp only [inside,M.invol,spin,P.cross _ _ (M.adjacent x)]
    cases R x <;> cases R (M.mate x) <;> cases P.part x <;> simp
  have paired := flip.sum_comp inside
  simp_rw [anti] at paired
  rw [Finset.sum_neg_distrib] at paired
  have localEq (x : Fin n) : (if R x then spin P x else 0) =
      inside x + if x ∈ matchedPorts M R then sign else 0 := by
    by_cases h : x ∈ matchedPorts M R
    · obtain ⟨rx,ry⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp h).2
      let d := dartOf G (M.adjacent x)
      have out : R (M.mate x) = false := by simpa using ry
      have dc : d ∈ crossings R := mem_crossings.mpr ⟨rx,out⟩
      have spinEq : spin P x = sign := all d dc
      simp [h,inside,rx,out,spinEq]
    · cases a : R x <;> cases c : R (M.mate x) <;> simp_all [matchedPorts,inside]
  have sum : mass = (∑ x, inside x) + ((matchedPorts M R).card : ℤ) * sign := by
    unfold mass
    rw [Finset.sum_congr rfl (fun x _ => localEq x),Finset.sum_add_distrib]
    simp [←Finset.sum_filter,nsmul_eq_mul]
  cases c : b <;> simp [sign,c] at sum trip <;> omega

theorem seam_agreement {P : Bipartition G} {R : Fin n → Bool}
    (three : boundaryLength (G := G) R = 3) {M N : Perfect G}
    (agree : ∀ x ∈ matchedPorts M R, N.mate x = M.mate x) :
    matchedPorts M R = matchedPorts N R := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have eq := agree x hx
    simpa [matchedPorts,eq] using hx
  · rw [three_cut_tight P R three M,three_cut_tight P R three N]

#print axioms three_cut_tight
#print axioms seam_agreement
end HeZhang.FacialMap.Sphere.Branch222
