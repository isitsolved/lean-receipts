import BesselRow

/-!
Log-concavity of the factorial-scaled coefficient rows, written using the
homogeneous components of the original quotient.  The case reduction is
kept separate from the finite comparison certificates.
-/
namespace BesselGeneral
open Finset
noncomputable section
set_option maxHeartbeats 4000000
variable (p : Param)
local notation "A" => p.val

/-- Finite rising product formula for the coefficients used to form K. -/
theorem kap_explicit (k i : ℕ) :
    kap p k i = (-1:ℝ)^i / (i.factorial * ∏ h ∈ range i, (A+k+h)) := by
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

theorem of_comparisons (N : ℕ) (hc : ∀ k m : ℕ, N = k + m + 3 → comparison p k m) :
    rowLC p N := by
  rintro (_|k) hk hi
  · omega
  have h := (row_ulc p N hc).lc k (by omega)
  rw [normalize _ _ _ (by omega),normalize _ _ _ (by omega),normalize _ _ _ (by omega)]
  rw [Nat.add_sub_cancel, mul_pow,mul_mul_mul_comm,←sq]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- The unverified finite range is expressed in the variables k−2 and m−1. -/
def certificates (cap : ℕ) : Prop := ∀ k m : ℕ, 1 ≤ m → m < cap →
  (m:ℝ)+1 < A → comparison p k m

theorem of_certificates (cap N : ℕ) (hc : certificates p cap)
    (hb : A ≤ (cap:ℝ)+1 ∨ N ≤ cap+2) : rowLC p N := by
  refine of_comparisons p N fun k m h => ?_
  by_cases hm : A ≤ (m:ℝ)+1
  · exact large_case p k m hm
  by_cases h0 : m = 0
  · subst m
    exact first_case p k
  have lt : m < cap := by
    rcases hb with he | he
    · have : (m:ℝ) < cap := by linarith
      exact_mod_cast this
    · omega
  exact hc k m (by omega) lt (lt_of_not_ge hm)

theorem all_orders_small_parameter (N : ℕ) (hp : A ≤ 2) : rowLC p N :=
  of_certificates p 1 N (fun _ _ h1 h2 => by omega) (.inl (by norm_num; exact hp))

theorem all_parameters_small_order (N : ℕ) (h : N ≤ 3) : rowLC p N :=
  of_certificates p 1 N (fun _ _ h1 h2 => by omega) (.inr h)

theorem published_ranges_reduction (N : ℕ) (h : certificates p 50)
    (hb : A ≤ 51 ∨ N ≤ 52) : rowLC p N := by
  apply of_certificates p 50 N h
  norm_num
  exact hb

end
end BesselGeneral

#print axioms BesselGeneral.kap_explicit
#print axioms BesselGeneral.product_formula
#print axioms BesselGeneral.antidiagonal
#print axioms BesselGeneral.all_orders_small_parameter
#print axioms BesselGeneral.all_parameters_small_order
#print axioms BesselGeneral.published_ranges_reduction

