import AxialDefs

namespace Axial
noncomputable section
open Classical

theorem Integral.neg {q : ℚ} (h : Integral q) : Integral (-q) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨-z,by simp⟩

theorem finite_clearing {n : ℕ} (A : Mat n) :
    ∃ d : ℕ, 0<d ∧ IntegralMat ((d:ℚ) • A) := by
  let d := ∏ x : Fin n × Fin n, (A x.1 x.2).den
  refine ⟨d,Finset.prod_pos (fun _ _ => Rat.den_pos _),?_⟩
  intro i j
  have hd : (A i j).den ∣ d :=
    Finset.dvd_prod_of_mem (fun x : Fin n × Fin n => (A x.1 x.2).den) (Finset.mem_univ (i,j))
  obtain ⟨k,hk⟩ := hd
  refine ⟨(k:ℤ)*(A i j).num,?_⟩
  change _ = (d:ℚ)*A i j
  rw [hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  have he := Rat.num_div_den (A i j)
  have hh := (div_eq_iff (show ((A i j).den:ℚ)≠0 by exact_mod_cast (A i j).den_nz)).mp he
  rw [hh]; ring

theorem exists_normalized_of_one {n : ℕ} (A : Mat n) (i j : Fin n) (h : A i j=1) :
    ∃ t : ℚ, Normalized A t := by
  let E := finite_clearing A
  have he := Nat.find_spec E
  refine ⟨(Nat.find E : ℚ),by exact_mod_cast he.1.ne',he.2,?_⟩
  intro u hu hmat
  obtain ⟨z,hz⟩ := hmat i j
  change (z:ℚ)=u*A i j at hz
  rw [h,mul_one] at hz
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr (by intro h0; simp [h0] at hz; exact hu hz.symm)
  have habs : (z.natAbs : ℚ)=|u| := by rw [←hz,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  have hnat : IntegralMat ((z.natAbs:ℚ) • A) := by
    rw [habs]
    rcases le_or_gt 0 u with hp|hn
    · simpa only [abs_of_nonneg hp] using hmat
    · rw [abs_of_neg hn]
      intro a b
      change Integral ((-u)*A a b)
      rw [neg_mul]
      exact (hmat a b).neg
  rw [← habs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.find_min' E (show 0<z.natAbs ∧ IntegralMat ((z.natAbs:ℚ) • A) from ⟨hpos,hnat⟩)

end
end Axial
