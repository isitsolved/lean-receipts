import AxialDefs
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.EuclideanDomain

namespace Axial
private theorem splitFactors (D a b : ℕ) (hab : a.Coprime b) (hD : D ≠ 0) :
    ∃ l r : ℕ, D = l*r ∧ l.Coprime r ∧ l.Coprime b ∧ r.Coprime a := by
  induction D using Nat.recOnPrimePow with
  | zero => contradiction
  | one => exact ⟨1,1,by simp⟩
  | prime_pow_mul d p k hp hpd hk ih =>
    obtain ⟨l,r,rfl,hlr,hlb,hra⟩ := ih (by rintro rfl; simp at hD)
    have hplr := (hp.coprime_iff_not_dvd.mpr hpd).pow_left k
    obtain ⟨hpl,hpr⟩ := Nat.coprime_mul_iff_right.mp hplr
    by_cases hpa : p ∣ a
    · have hpb := (Nat.Coprime.of_dvd_left hpa hab).pow_left k
      exact ⟨p^k*l,r,by ring,hpr.mul_left hlr,hpb.mul_left hlb,hra⟩
    · have hpc := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
      exact ⟨l,p^k*r,by ring,hpl.symm.mul_right hlr,hlb,hpc.mul_left hra⟩

/-- Pick a parameter close to zero or one at the requisite prime factors of D.
The two transported multiples then generate the original integer ideal. -/
theorem glueIntegers (D : ℕ) (hD : D ≠ 0) (x y : ℤ) (hy : y ≠ 0) :
    ∃ h : ℤ, ∃ l r : ℕ, (D : ℤ) ∣ l*h ∧ (D : ℤ) ∣ r*(h-1) ∧
      ∃ c e : ℤ, c*((l:ℤ)^3*x)+e*((r:ℤ)^3*y) = x+y := by
  let g := GCDMonoid.gcd x y
  let a := x / g
  let b := y / g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hy
  have ha : g*a=x := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left x y)
  have hb : g*b=y := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right x y)
  have hab : IsCoprime a b := isCoprime_div_gcd_div_gcd hy
  obtain ⟨l,r,hlr,hlr',hlb,hra⟩ := splitFactors D a.natAbs b.natAbs
    (Int.isCoprime_iff_nat_coprime.mp hab) hD
  obtain ⟨s,t,hst⟩ := hlr'.isCoprime
  have hco : IsCoprime ((l:ℤ)^3*a) ((r:ℤ)^3*b) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using
      ((hlr'.pow_left 3).pow_right 3).mul_right (hlb.pow_left 3) |>.mul_left
        ((hra.symm.pow_right 3).mul_right (Int.isCoprime_iff_nat_coprime.mp hab))
  obtain ⟨c,e,hce⟩ := hco
  refine ⟨t*r,l,r,⟨t,?_⟩,⟨-s,?_⟩, c*(a+b),e*(a+b),?_⟩
  · rw [hlr]; push_cast; ring
  · rw [hlr]; push_cast; linear_combination (r:ℤ)*hst
  · rw [←ha,←hb]
    linear_combination g*(a+b)*hce
end Axial
