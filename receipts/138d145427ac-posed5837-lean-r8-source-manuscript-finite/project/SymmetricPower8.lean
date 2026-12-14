import SupportGroup8Application
import TraceLabels
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
§7, symmetric branch. Discrete Fourier inversion on the signed roots
forces p^H to divide every coefficient. Sharpness of the energy bound
then forces a single coefficient, of magnitude p^H.
-/
noncomputable section
open Polynomial Finset Trinomial.LabelSupport Trinomial.WildBlock
namespace Trinomial.FiniteApplication
variable {F : Type*} [Field F] {p H L : ℕ} {s : ℤ} {U : ℤ[X]}

lemma rotating_power_sum {ω : F} (hω : IsPrimitiveRoot ω L) (ξ : F)
    {m : ℕ} (hm : ¬ L ∣ m) :
    ∑ j ∈ range L, (ξ*ω^j)^m = 0 := by
  have h1 : ω^m ≠ 1 := mt (hω.pow_eq_one_iff_dvd m).mp hm
  have hsum : ∑ j ∈ range L, (ω^m)^j = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h1)
    rw [geom_sum_mul,← pow_mul,pow_mul',hω.pow_eq_one,one_pow,sub_self]
  have hs (j : ℕ) : (ω^j)^m = (ω^m)^j := by rw [← pow_mul,pow_mul']
  simp only [mul_pow,hs,← Finset.mul_sum,hsum,mul_zero]

lemma signed_coefficient_sum {ω : F} (hω : IsPrimitiveRoot ω L) (ξ : F)
    (hd : U.natDegree < L) {i : ℕ} (hi : i ∈ U.support) :
    (∑ j ∈ range L, U.eval₂ (Int.castRingHom F) (ξ*ω^j) * (ξ*ω^j)^(L-i)) =
      (U.coeff i:F) * (L:F) * ξ^L := by
  have hil := (le_natDegree_of_mem_supp _ hi).trans_lt hd
  simp only [eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul,Int.coe_castRingHom,
    mul_assoc,← pow_add]
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · rw [show i+(L-i) = L by omega]
    have ht (j : ℕ) : (ξ*ω^j)^L = ξ^L := by
      rw [mul_pow,← pow_mul,pow_mul',hω.pow_eq_one,one_pow,mul_one]
    simp only [ht,sum_const,card_range,nsmul_eq_mul]
    ring
  · intro k hk hki
    have hkl := (le_natDegree_of_mem_supp _ hk).trans_lt hd
    have hnd : ¬ L ∣ k+(L-i) := by
      rintro ⟨m,hm⟩
      by_cases hm' : 2 ≤ m
      · have := Nat.mul_le_mul_left L hm'
        omega
      · interval_cases m <;> simp only [mul_zero,mul_one] at hm <;> omega
    rw [← Finset.mul_sum,rotating_power_sum hω ξ hnd,mul_zero]

theorem symmetric_divides [CharZero F] [IsAlgClosed F] (v : AddValuation F (WithTop ℚ))
    (hp : p.Prime) (hv : v p = 1) (hs : s=1 ∨ s= -1) (hl : ¬p ∣ L)
    (hd : U.natDegree < L)
    (hm : ∀ t : F, t^L = -(s:F) → ↑(H:ℚ) ≤ v (U.eval₂ (Int.castRingHom F) t))
    (i : ℕ) : (p:ℤ)^H ∣ U.coeff i := by
  by_cases hi : i ∈ U.support
  swap
  · rw [mem_support_iff,not_not] at hi
    rw [hi]
    exact dvd_zero _
  have hL : 0 < L := by omega
  let _ : NeZero L := ⟨hL.ne'⟩
  obtain ⟨ω,hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F L
  obtain ⟨ξ,hξ⟩ := IsAlgClosed.exists_pow_nat_eq (-(s:F)) hL
  have hz : v (-(s:F)) = 0 := by rcases hs with rfl|rfl <;> simp [v.map_neg]
  apply valuation_divides v hp hv
  have ht : ↑(H:ℚ) ≤ v ((U.coeff i:F)*(L:F)*ξ^L) := by
    rw [← signed_coefficient_sum hω ξ hd hi]
    apply v.map_le_sum
    intro j _
    have hx : (ξ*ω^j)^L = -(s:F) := by
      rw [mul_pow,← pow_mul,pow_mul',hω.pow_eq_one,one_pow,mul_one,hξ]
    have hy : v (ξ*ω^j) = 0 := by
      have h0 : v ((ξ*ω^j)^L) = ↑(0:ℚ) := by rw [hx,hz,WithTop.coe_zero]
      simpa using divide_value v hL h0
    rw [v.map_mul,v.map_pow,hy,smul_zero,add_zero]
    exact hm _ hx
  rwa [hξ,v.map_mul,hz,add_zero,v.map_mul,unit_nat v hv (hp.coprime_iff_not_dvd.mpr hl),
    add_zero] at ht

lemma monomial_of_energy {q : ℕ} (hq : 0 < q) (hd : U.natDegree < L)
    (he : (∑ i, coeffWeight U i) = q^2)
    (hdiv : ∀ i : ℕ, (q:ℤ) ∣ U.coeff i) :
    ∃ b < L, ∃ a : ℤ, (a=1 ∨ a= -1) ∧ U = C (a*(q:ℤ)) * X^b := by
  have hU : U ≠ 0 := by
    intro h
    subst U
    have : (0:ℕ) < q^2 := by positivity
    simp [coeffWeight] at he
    omega
  obtain ⟨b,hb⟩ := support_nonempty.mpr hU
  let i : U.support := ⟨b,hb⟩
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (mem_support_iff.mp hb))
    (Int.natCast_dvd.mp (hdiv b))
  have hlo : q^2 ≤ coeffWeight U i := Nat.pow_le_pow_left hle 2
  have hsum := Finset.sum_erase_add univ (coeffWeight U) (mem_univ i)
  have heq : (U.coeff b).natAbs = q := by
    apply le_antisymm _ hle
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    change coeffWeight U i ≤ q^2
    omega
  have hz : ∑ j ∈ univ.erase i, coeffWeight U j = 0 := by omega
  have hu : U = C (U.coeff b)*X^b := by
    conv_lhs => rw [as_sum_support_C_mul_X_pow U]
    rw [sum_eq_single_of_mem b hb]
    intro k hk hkb
    let j : U.support := ⟨k,hk⟩
    have hji : j ≠ i := fun h => hkb (congrArg Subtype.val h)
    have hj : coeffWeight U j = 0 := Finset.sum_eq_zero_iff.mp hz j
      (mem_erase.mpr ⟨hji,mem_univ _⟩)
    exact False.elim ((coeffWeight_pos U j).ne' hj)
  refine ⟨b,(le_natDegree_of_mem_supp _ hb).trans_lt hd,?_⟩
  rcases Int.natAbs_eq_iff.mp heq with h|h
  · exact ⟨1,Or.inl rfl,by rw [one_mul,← h];exact hu⟩
  · exact ⟨-1,Or.inr rfl,by rw [neg_one_mul,← h];exact hu⟩

theorem symmetric_monomial [CharZero F] [IsAlgClosed F] (v : AddValuation F (WithTop ℚ))
    (hp : p.Prime) (hv : v p = 1) (hs : s=1 ∨ s= -1) (hl : ¬p ∣ L)
    (hd : U.natDegree < L) (he : (∑ i, coeffWeight U i) = (p^H)^2)
    (hm : ∀ t : F, t^L = -(s:F) → v (U.eval₂ (Int.castRingHom F) t) = ↑(H:ℚ)) :
    ∃ b < L, ∃ a : ℤ, (a=1 ∨ a= -1) ∧ U = C (a*(p:ℤ)^H) * X^b := by
  rw [← Nat.cast_pow]
  exact monomial_of_energy (pow_pos hp.pos H) hd he (fun i => by
    rw [Nat.cast_pow]
    exact symmetric_divides v hp hv hs hl hd (fun t ht => (hm t ht).ge) i)

#print axioms symmetric_divides
#print axioms symmetric_monomial
end Trinomial.FiniteApplication
