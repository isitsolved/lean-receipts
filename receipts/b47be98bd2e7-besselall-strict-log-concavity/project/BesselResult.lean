import BesselRow

/-!
Log-concavity of the factorial-scaled coefficient rows, written using the
homogeneous components of the original quotient.
-/
namespace BesselGeneral
open Finset
noncomputable section
set_option maxHeartbeats 4000000
variable (p : Param)


/-- Finite rising product formula for the coefficients used to form K. -/
theorem kap_explicit (k i : ℕ) :
    kap p k i = (-1:ℝ)^i / (i.factorial * ∏ h ∈ range i, (p.val+k+h)) := by
  induction i with
  | zero => simp [kap]
  | succ i ih =>
    rw [kap,ih,prod_range_succ,Nat.factorial_succ,pow_succ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- The coefficient at z^i w^(2N-i), times the two factorials. -/
def entry (N i : ℕ) :=
  (i.factorial : ℝ) * (2*N-i).factorial * (row p N).coeff i

def rowLC (N : ℕ) : Prop := ∀ i, 1 ≤ i → i < 2*N →
  entry p N (i-1) * entry p N (i+1) ≤ entry p N i ^ 2

theorem normalize (N i : ℕ) (hi : i ≤ 2*N) :
    entry p N i = ((2*N).factorial:ℝ) * ((row p N).coeff i / ((2*N).choose i:ℝ)) := by
  have hn : (0:ℝ) < (2*N).choose i := by exact_mod_cast Nat.choose_pos hi
  have h : (((2*N).choose i:ℝ)* i.factorial) * (2*N-i).factorial = (2*N).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  unfold entry
  rw [← h]
  field_simp

end
end BesselGeneral
