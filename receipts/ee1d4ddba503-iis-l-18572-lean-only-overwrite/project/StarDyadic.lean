import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic

namespace RotatingStars

/-- The rational two-adic norm measures the power of two in a reduced
denominator whenever that power is positive. -/
def size (x : ℚ) : ℚ := padicNorm 2 x

theorem size_int (z : ℤ) : size z ≤ 1 := padicNorm.of_int z

@[simp] theorem size_zero : size 0 = 0 := padicNorm.zero

private theorem size_two : size 2 = 1/2 := by
  change padicNorm 2 ((2:ℕ):ℚ) = _
  rw [padicNorm.padicNorm_p_of_prime]
  norm_num

theorem size_half : size ((1:ℚ)/2) = 2 := by
  change padicNorm 2 (1/2) = _
  rw [padicNorm.div,padicNorm.one]
  change 1/size 2 = _
  rw [size_two]
  norm_num

theorem size_quarter : size ((1:ℚ)/4) = 4 := by
  rw [show (1:ℚ)/4=(1/2)*(1/2) by norm_num]
  change padicNorm 2 _ = _
  rw [padicNorm.mul]
  change size (1/2)*size (1/2) = _
  rw [size_half]
  norm_num

theorem size_shift {n : ℕ} {x : ℚ} (hx : size x ≤ 2^n) (z : ℤ) :
    size (x+z) ≤ 2^n :=
  padicNorm.nonarchimedean.trans (max_le hx
    ((size_int z).trans (one_le_pow₀ (by norm_num))))

theorem size_add_eq {x y : ℚ} (hy : size y < size x) : size (x+y)=size x :=
  (padicNorm.add_eq_max_of_ne (Ne.symm hy.ne)).trans (max_eq_left hy.le)

theorem size_half_sum {x y : ℚ} (hy : size y < size x) :
    size ((x+y)/2)=2*size x := by
  change padicNorm 2 _ = _
  rw [padicNorm.div]
  change size (x+y)/size 2 = _
  rw [size_add_eq hy,size_two]
  ring

private theorem exponential_bound (n : ℕ) (hn : 3 ≤ n) : n < 2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have he : k+1-1 = (k-1)+1 := by omega
    rw [he,pow_succ]
    omega

/-- The denominator of the offsets j/n contributes at most the two-part
of n, which is at most n and hence smaller than 2^(n-1) for n ≥ 3. -/
theorem size_fraction_lt (n j : ℕ) (hn : 3≤n) :
    size ((j:ℚ)/(n:ℚ)) < (2:ℚ)^(n-1) := by
  have hn0 : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnorm : padicNorm 2 (n:ℚ) = ((2:ℚ)^(padicValNat 2 n))⁻¹ := by
    rw [padicNorm.eq_zpow_of_nonzero hn0,padicValRat.of_nat,zpow_neg,zpow_natCast]
    norm_num
  have hj : padicNorm 2 (j:ℚ) ≤ 1 := by simpa only [Int.cast_natCast] using size_int (j:ℤ)
  have hpow : 2^(padicValNat 2 n) ≤ n :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  change padicNorm 2 _ < _
  rw [padicNorm.div,hnorm,div_inv_eq_mul]
  calc
    _ ≤ 1*((2:ℚ)^padicValNat 2 n) := mul_le_mul_of_nonneg_right hj (by positivity)
    _ = (2:ℚ)^padicValNat 2 n := one_mul _
    _ ≤ (n:ℚ) := by exact_mod_cast hpow
    _ < (2:ℚ)^(n-1) := by exact_mod_cast exponential_bound n hn

#print axioms size_fraction_lt
end RotatingStars
