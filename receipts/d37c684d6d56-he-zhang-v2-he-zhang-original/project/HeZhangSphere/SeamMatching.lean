import HeZhangSphere.SeamCollar

namespace HeZhang.FacialMap.Sphere.Seam
variable {n : Nat} {G : Map n} {R : Fin n → Bool}

private theorem matched_mass (P : Bipartition G) (R : Fin n → Bool) (M : Perfect G) :
    (∑ x : Fin n, if R x then spin P x else 0) =
    ∑ x : Fin n, if R x && !R (M.mate x) then spin P x else 0 := by
  let w (x : Fin n) := if R x && R (M.mate x) then spin P x else 0
  let e : Fin n ≃ Fin n := ⟨M.mate,M.mate,M.invol,M.invol⟩
  have flip (x : Fin n) : w (e x) = -w x := by
    change w (M.mate x) = _
    simp only [w,M.invol,spin,P.cross _ _ (M.adjacent x)]
    cases R x <;> cases R (M.mate x) <;> cases P.part x <;> decide
  have perm := e.sum_comp w
  simp_rw [flip] at perm
  rw [Finset.sum_neg_distrib] at perm
  have zero : ∑ x, w x = 0 := by omega
  calc
    _ = (∑ x : Fin n, if R x && !R (M.mate x) then spin P x else 0) + ∑ x, w x := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      cases rx : R x <;> cases ry : R (M.mate x) <;> simp [w,rx,ry]
    _ = _ := by rw [zero,add_zero]

def matchingPorts (R : Fin n → Bool) (M : Perfect G) :=
  Finset.univ.filter (fun x : Fin n => R x && !R (M.mate x))

/-- Every perfect matching uses precisely one gate of a three-edge cut. -/
theorem one_matched_port (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) (M : Perfect G) :
    (matchingPorts R M).card = 1 := by
  obtain ⟨b,col⟩ := three_crossings_part P R three
  let s : ℤ := if b then -1 else 1
  have cutSum : (∑ d : Dart G, if R d.val.1 && !R d.val.2 then spin P d.val.1 else 0) = 3*s := by
    rw [← Finset.sum_filter]
    change (∑ d ∈ crossings (G := G) R, spin P d.val.1) = _
    trans ∑ _d ∈ crossings (G := G) R, s
    · exact Finset.sum_congr rfl (fun d hd => by simp [spin,s,col d hd])
    · simp [show (crossings (G := G) R).card = 3 from three]
  have m := three_times_mass P R
  rw [cutSum,matched_mass P R M,← Finset.sum_filter] at m
  have same (v : Fin n) (hv : v ∈ matchingPorts R M) : spin P v = s := by
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hv).2
    have h := col (dartOf G (M.adjacent v)) (mem_crossings.mpr ⟨yes,by simpa using no⟩)
    change P.part v = b at h
    simp [spin,s,h]
  change 3 * (∑ v ∈ matchingPorts R M, spin P v) = 3*s at m
  rw [Finset.sum_congr rfl same,Finset.sum_const,nsmul_eq_mul] at m
  cases cb : b <;> simp [s,cb] at m <;> omega

theorem gate_choice (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) (M : Perfect G) :
    ∃ d : Gate G R, M.mate (x d) = y d ∧ ∀ e : Gate G R, M.mate (x e) = y e → e = d := by
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (one_matched_port P R three M)
  have mem : v ∈ matchingPorts R M := by simp [hv]
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp mem).2
  let d : Gate G R := ⟨dartOf G (M.adjacent v),mem_crossings.mpr ⟨yes,by simpa using no⟩⟩
  refine ⟨d,rfl,fun e he => ?_⟩
  have m : x e ∈ matchingPorts R M := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by simp [x_in,he,y_out]⟩
  rw [hv,Finset.mem_singleton] at m
  exact Subtype.ext (Subtype.ext (Prod.ext m (he.symm.trans (congrArg M.mate m))))

theorem gate_status (P : Bipartition G) (R : Fin n → Bool)
    (three : boundaryLength (G := G) R = 3) {M N : Perfect G}
    (forward : ∀ d : Gate G R, M.mate (x d) = y d → N.mate (x d) = y d) (d : Gate G R) :
    M.mate (x d) = y d ↔ N.mate (x d) = y d := by
  obtain ⟨m,hm,_⟩ := gate_choice P R three M
  obtain ⟨v,_,uniq⟩ := gate_choice P R three N
  exact ⟨forward d,fun nd => (show d = m from (uniq d nd).trans (uniq m (forward m hm)).symm) ▸ hm⟩

end HeZhang.FacialMap.Sphere.Seam
#print axioms HeZhang.FacialMap.Sphere.Seam.gate_status
