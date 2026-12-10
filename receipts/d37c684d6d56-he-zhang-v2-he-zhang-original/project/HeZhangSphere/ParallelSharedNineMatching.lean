import HeZhangSphere.SeamMatching

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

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

/-- Under a monochromatic crossing condition, each perfect matching uses
one third of all gates, with no connectivity assumption. -/
theorem monochrome_matching_ports (P : Bipartition G) (M : Perfect G)
    (R : Fin n → Bool) {b : Bool}
    (color : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = b) :
    3*(matchingPorts R M).card = boundaryLength (G := G) R := by
  let sign : ℤ := if b then -1 else 1
  have cutSum : (∑ d : Dart G, if R d.val.1 && !R d.val.2 then spin P d.val.1 else 0) =
      (boundaryLength (G := G) R : ℤ)*sign := by
    rw [←Finset.sum_filter]
    change (∑ d ∈ crossings (G := G) R, spin P d.val.1) = _
    trans ∑ _d ∈ crossings (G := G) R, sign
    · exact Finset.sum_congr rfl (fun d hd => by simp [spin,sign,color d hd])
    · simp [show (crossings (G := G) R).card = boundaryLength (G := G) R from rfl]
  have mass := three_times_mass P R
  rw [cutSum,matched_mass P R M,←Finset.sum_filter] at mass
  have port (v : Fin n) (hv : v ∈ matchingPorts R M) : spin P v = sign := by
    obtain ⟨on,off⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hv).2
    have c := color (dartOf G (M.adjacent v)) (mem_crossings.mpr ⟨on,by simpa using off⟩)
    change P.part v = b at c
    simp [spin,sign,c]
  change 3 * (∑ v ∈ matchingPorts R M, spin P v) =
    (boundaryLength (G := G) R : ℤ)*sign at mass
  rw [Finset.sum_congr rfl port,Finset.sum_const,nsmul_eq_mul] at mass
  cases b <;> simp [sign] at mass <;> omega

theorem monochrome_nine_matching_ports (P : Bipartition G) (M : Perfect G)
    (R : Fin n → Bool) (nine : boundaryLength (G := G) R = 9) {b : Bool}
    (color : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = b) :
    (matchingPorts R M).card = 3 := by
  have := monochrome_matching_ports P M R color
  omega

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.monochrome_matching_ports
#print axioms HeZhang.FacialMap.Sphere.Disk.monochrome_nine_matching_ports
