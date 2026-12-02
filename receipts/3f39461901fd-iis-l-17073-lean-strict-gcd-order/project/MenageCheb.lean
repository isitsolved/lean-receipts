import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic
open Polynomial Finset
open scoped Polynomial
namespace Menage

noncomputable def cycZ (i : ℤ) : ℤ[X] := (Polynomial.Chebyshev.C ℤ i).comp (X-2)
noncomputable def cyc (m : ℕ) : ℤ[X] := cycZ m

@[simp] theorem cycZ_zero : cycZ 0 = 2 := by simp [cycZ]
@[simp] theorem cycZ_neg (i : ℤ) : cycZ (-i) = cycZ i := by simp [cycZ,Chebyshev.C_neg]

theorem cycZ_product (i k : ℤ) : cycZ i * cycZ k = cycZ (i+k) + cycZ (i-k) := by
  unfold cycZ
  rw [← mul_comp,Chebyshev.C_mul_C,add_comp]

private theorem binom_step (d : ℕ) (f : ℕ → ℤ[X]) :
    ∑ j ∈ range (d+1), (d.choose j : ℤ[X])*(f j+f (j+1)) =
      ∑ j ∈ range (d+1+1), ((d+1).choose j : ℤ[X])*f j := by
  have aux : (∑ j ∈ range (d+1), (d.choose (j+1):ℤ[X])*f (j+1)) + f 0 =
      ∑ j ∈ range (d+1), (d.choose j:ℤ[X])*f j := by
    have h := sum_range_succ' (fun j => (d.choose j:ℤ[X])*f j) (d+1)
    rw [sum_range_succ] at h
    simpa [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d)] using h.symm
  conv_rhs => rw [sum_range_succ']
  simp_rw [Nat.choose_succ_succ',Nat.cast_add,add_mul,mul_add,sum_add_distrib]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [← aux]
  abel

/-- Pairing j against d-j in this full expansion gives the positive half-sum. -/
theorem cyc_pow_full (d m : ℕ) : 2*cyc m^d =
    ∑ j ∈ range (d+1), (d.choose j:ℤ[X])*cycZ (((d:ℤ)-2*j)*m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,← mul_assoc,ih,sum_mul]
    let f (j : ℕ) := cycZ ((((d:ℤ)+1)-2*j)*m)
    have step (j : ℕ) :
        ((d.choose j:ℤ[X])*cycZ (((d:ℤ)-2*j)*m))*cyc m =
          (d.choose j:ℤ[X])*(f j+f (j+1)) := by
      rw [mul_assoc,cyc,cycZ_product]
      congr 2
      · unfold f;congr 1;ring
      · unfold f;push_cast;congr 1;ring
    simp_rw [step]
    simpa only [f,Nat.cast_succ] using binom_step d f

#print axioms cyc_pow_full
end Menage
