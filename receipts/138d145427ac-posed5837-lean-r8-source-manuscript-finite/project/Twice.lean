import Symmetry
import Roots
import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section
open Polynomial
namespace Trinomial

theorem exists_monic_int_factors_of_not_irreducible {F : ℤ[X]} (hF : F.Monic)
    (hdeg : 1 ≤ F.natDegree) (hred : ¬ Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ 1 ≤ A.natDegree ∧ 1 ≤ B.natDegree ∧ F = A * B := by
  have hredZ : ¬ Irreducible F := by
    intro hirr
    have hmap : Irreducible (F.map (algebraMap ℤ ℚ)) :=
      (hF.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr
    exact hred hmap
  have hnotunit : ¬ IsUnit F := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff, not_and_or] at hredZ
  rcases hredZ with hnu | hfac
  · exact absurd hnotunit hnu
  push Not at hfac
  rcases hfac with ⟨A₀, B₀, hAB₀, hA₀u, hB₀u⟩
  have hlead : A₀.leadingCoeff * B₀.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hAB₀, hF.leadingCoeff]
  have hu_cases : A₀.leadingCoeff = 1 ∨ A₀.leadingCoeff = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one hlead
  let u : ℤ := A₀.leadingCoeff
  have hu2 : u * u = 1 := by
    rcases hu_cases with h1 | hm1
    · simp [u, h1]
    · simp [u, hm1]
  have hBu : u * B₀.leadingCoeff = 1 := hlead
  let A : ℤ[X] := C u * A₀
  let B : ℤ[X] := C u * B₀
  have hFAB : F = A * B := by
    calc F = 1 * (A₀ * B₀) := by rw [one_mul, hAB₀]
    _ = C (u * u) * (A₀ * B₀) := by rw [hu2, C_1]
    _ = (C u * A₀) * (C u * B₀) := by rw [C_mul]; ring
  have hAm : A.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hu2
  have hBm : B.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hBu
  have hAd : 1 ≤ A.natDegree := by
    by_contra hlt
    have h0 : A.natDegree = 0 := by omega
    have hA1 : A = 1 := eq_one_of_monic_natDegree_zero hAm h0
    have : IsUnit A₀ := isUnit_iff_exists_inv.mpr ⟨C u, by rw [mul_comm]; exact hA1⟩
    exact hA₀u this
  have hBd : 1 ≤ B.natDegree := by
    by_contra hlt
    have h0 : B.natDegree = 0 := by omega
    have hB1 : B = 1 := eq_one_of_monic_natDegree_zero hBm h0
    have : IsUnit B₀ := isUnit_iff_exists_inv.mpr ⟨C u, by rw [mul_comm]; exact hB1⟩
    exact hB₀u this
  exact ⟨A, B, hAm, hBm, hAd, hBd, hFAB⟩


lemma factor_absurd {d : ℕ} (hd : 0 < d) (he : Even d) {A B : ℤ[X]}
    (ha : A.Monic) (hb : B.Monic) (hda : 1 ≤ A.natDegree) (hdb : 1 ≤ B.natDegree)
    (hf : bin d = A*B) (hunit : A.coeff 0 = 1 ∨ A.coeff 0 = -1) : False := by
  have hsym := factor_symmetric hd ha hb hdb hf hunit
  let i := Int.castRingHom ℂ
  have hdeg : (A.map i).degree ≠ 0 := by
    have hnd : (A.map i).natDegree ≠ 0 := by rw [ha.natDegree_map]; omega
    simpa using (degree_ne_of_natDegree_ne hnd)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (A.map i) hdeg
  have hzero : A.eval₂ i z = 0 := by rwa [← eval_map]
  have aux (x : ℂ) (hx : A.eval₂ i x = 0) : x * (x^d + 1)^2 = 3 := by
    have hh : (bin d).eval₂ i x = 0 := by
      rw [hf,eval₂_mul,hx,zero_mul]
    unfold bin at hh
    simpa [eval₂_sub,eval₂_mul,eval₂_add,eval₂_pow,sub_eq_zero,i] using hh
  have h := aux z hzero
  have hn : z ≠ 0 := by
    intro heq
    rw [heq,zero_mul] at h
    norm_num at h
  let _ : Invertible z := invertibleOfNonzero hn
  have hr := (eval₂_reverse_eq_zero_iff i z A).mpr hzero
  rw [invOf_eq_inv] at hr
  exact no_inverse he hn h (aux _ (by rw [hsym,eval₂_mul,hr,mul_zero]))

/-- For every positive even d, including multiples of three. -/
theorem irreducible_even (d : ℕ) (hd : 0 < d) (he : Even d) :
    Irreducible (X * (X^d + 1)^2 - C 3 : ℚ[X]) := by
  obtain ⟨hm, hdeg⟩ := bin_monic hd
  by_contra h
  have hr : ¬ Irreducible ((bin d).map (Int.castRingHom ℚ)) := by
    have hm' : (bin d).map (Int.castRingHom ℚ) = (X * (X^d+1)^2 - C 3 : ℚ[X]) := by
      rw [bin, Polynomial.map_sub, map_C]
      simp
    rwa [hm']
  obtain ⟨A,B,ha,hb,hda,hdb,hf⟩ :=
    exists_monic_int_factors_of_not_irreducible hm (by omega) hr
  have hc : A.coeff 0 * B.coeff 0 = -3 := by
    rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,← eval_mul,← hf]
    simp [bin]
  have hc' : (A.coeff 0).natAbs * (B.coeff 0).natAbs = 3 := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hc
  rcases (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd (A.coeff 0).natAbs
    ⟨(B.coeff 0).natAbs, hc'.symm⟩ with h1|h3
  · exact factor_absurd hd he ha hb hda hdb hf (by omega)
  · rw [h3] at hc'
    exact factor_absurd hd he hb ha hdb hda (hf.trans (mul_comm A B)) (by omega)

theorem trinomial_even (d : ℕ) (hd : 0 < d) (he : Even d) :
    Irreducible (X^(2*d+1)-X^(2*d)-C ((3:ℚ)^d) : ℚ[X]) := by
  rw [mul_comm 2 d]
  exact (reduction d hd.ne' 2 3 (by norm_num)).mp (irreducible_even d hd he)

/-- The family x(x^2+1)^(2g) + 3^g for every positive g. -/
theorem posed5837_twice (g : ℕ) (hg : 0 < g) :
    Irreducible (X*(X^2 + 1)^(2*g) + C ((3:ℚ)^g) : ℚ[X]) := by
  have h := trinomial_even (2*g) (by omega) (even_two_mul _)
  have hh : (-(3:ℚ)^g)^2 = 3^(2*g) := by
    rw [neg_sq, ← pow_mul, mul_comm g 2]
  have : Irreducible (X * (X^2+1)^(2*g) - C (-(3:ℚ)^g) : ℚ[X]) := by
    apply (reduction 2 (by decide) (2*g) (-(3:ℚ)^g) (by exact neg_ne_zero.mpr (by positivity))).mpr
    rw [hh]
    exact h
  simpa using this

#print axioms irreducible_even
#print axioms trinomial_even
#print axioms posed5837_twice
end Trinomial
