import CubeEdges
import GeneralCoprime

open Polynomial
namespace Trinomial.Lifting

/-- An e-th power modulo p and its signed reversal can differ only in
degrees divisible by every power of p dividing e. -/
theorem diff_sparse {p e a j : ℕ} [Fact p.Prime] {A : ℤ[X]} {R : (ZMod p)[X]}
    (ha : A.Monic) (hr : A.map (red p) = R^e) (hdv : p^a ∣ e)
    (hn : ¬ (p:ℤ) ∣ (Trinomial.Cubic.diff A).coeff j) : p^a ∣ j := by
  by_contra hj
  have h0 := mt (Nat.modEq_zero_iff_dvd (a:=j) (n:=p^a)).mp hj
  have hA : (p:ℤ) ∣ A.coeff j :=
    sparse_shift (W:=R) hdv (by rw [pow_zero,one_mul,hr]) h0
  have hR : (p:ℤ) ∣ A.reverse.coeff j :=
    sparse_shift (W:=R.reverse) hdv (by rw [pow_zero,one_mul,map_reverse_pow ha hr]) h0
  apply hn
  rw [Trinomial.Cubic.diff,coeff_sub,coeff_C_mul]
  exact dvd_sub hR (dvd_mul_of_dvd_right hA _)

#print axioms diff_sparse
end Trinomial.Lifting
