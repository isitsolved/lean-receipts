import MenagePairBase
import MenageCheb

namespace Menage
open Polynomial
open scoped Polynomial

/-- Pair equal binomial contributions at j and d-j. At the midpoint C₀=2,
so the folded polynomial contributes one copy of the constant polynomial. -/
theorem cyc_pow_half (d m : ℕ) : cyc m ^ d =
    ∑ j ∈ Finset.range (d/2+1), d.choose j •
      (if 2*j=d then (1:ℤ[X]) else cyc ((d-2*j)*m)) := by
  let f (j : ℕ) := (d.choose j : ℤ[X]) * cycZ (((d:ℤ)-2*j)*m)
  let mid := (d.choose (d/2) : ℤ[X])
  have hs (j : ℕ) (hj : j≤d) : f (d-j) = f j := by
    dsimp only [f]
    rw [Nat.choose_symm hj, Nat.cast_sub hj]
    rw [show (((d:ℤ)-2*(d-j))*m) = -(((d:ℤ)-2*j)*m) by ring, cycZ_neg]
  have hm (j : ℕ) (hj : 2*j=d) : f j = mid+mid := by
    have he : d/2=j := by omega
    have h' : (d:ℤ)=2*j := by exact_mod_cast hj.symm
    simp [f, mid, he, h', cycZ_zero, mul_two]
  have half (j : ℕ) (hj : j ∈ Finset.range (d/2+1)) :
      (if 2*j=d then mid else f j) =
        d.choose j • (if 2*j=d then (1:ℤ[X]) else cyc ((d-2*j)*m)) := by
    have hle : 2*j≤d := by have := Finset.mem_range.mp hj; omega
    by_cases h : 2*j=d
    · have he : d/2=j := by omega
      simp [mid,h,he,nsmul_eq_mul]
    · simp [f,h,cyc,Nat.cast_sub hle, nsmul_eq_mul]
  apply mul_left_cancel₀ (by norm_num : (2:ℤ[X])≠0)
  rw [cyc_pow_full]
  change (∑ j ∈ Finset.range (d+1), f j) = _
  rw [fold_symmetric d f mid hs hm, Finset.sum_congr rfl half, nsmul_eq_mul]
  norm_num

end Menage
