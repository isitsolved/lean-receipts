import Erdos311Lower
import Erdos311Digits
import Erdos311Residues
import Erdos311Witnesses

open Finset
namespace Erdos311Certificates

/-- An arithmetic residue certificate for strict minimality transfers to the rational minimum.
The transfer quantifies over every candidate numerator; it does not enumerate subsets. -/
theorem exact_of_gap (N : ℕ) (d : ℚ) (hd : 0 < d)
    (attains : ∃ x ∈ Erdos311Residues.subsetSums N, |x-1|=d)
    (exclude : ∀ u : ℕ, Erdos311Residues.locallyAdmissible N u →
      (u : ℚ) / Erdos311Residues.commonDen N ≠ 1 → d ≤ |(u : ℚ)/Erdos311Residues.commonDen N-1|) :
    IsLeast {y : ℚ | ∃ x ∈ Erdos311Residues.subsetSums N, x ≠ 1 ∧ y=|x-1|} d := by
  obtain ⟨x,hx,hv⟩ := attains
  refine ⟨⟨x,hx,?_,hv.symm⟩,?_⟩
  · intro h; rw [h] at hv; simp at hv; linarith
  · intro y hy
    obtain ⟨z,hz,hz',rfl⟩ := hy
    obtain ⟨A,hA,hval⟩ := Finset.mem_image.mp hz
    have he := Erdos311Residues.weight_sum_eq N A (Finset.mem_powerset.mp hA)
    let u := ∑ j ∈ A, Erdos311Residues.commonDen N/j
    have hL : (Erdos311Residues.commonDen N : ℚ) ≠ 0 := by exact_mod_cast Erdos311Residues.commonDen_ne_zero N
    have hfrac : (u : ℚ)/Erdos311Residues.commonDen N=z := by
      apply (div_eq_iff hL).mpr
      change (∑ j ∈ A, (j : ℚ)⁻¹)=z at hval
      simpa [u,hval,mul_comm] using he
    have hloc := Erdos311Residues.necessary N u (by rwa [hfrac])
    simpa [hfrac] using exclude u hloc (by simpa [hfrac] using hz')

#print axioms exact_of_gap
end Erdos311Certificates
