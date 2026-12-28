import TanSmooth
import TanCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Real Finset
namespace TanTail

/-- Coefficients from the actual even derivatives of the squared tangent. -/
def κ (k : ℕ) : ℝ :=
  iteratedDeriv (2*k) (fun x : ℝ => tan x ^ 2) 0 / ((2*k).factorial:ℝ)

/-- This is T_(2n-1)[tan²] for n ≥ 1, with the removable value at zero. -/
def T (n : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 1 else
    (tan x ^ 2 - ∑ k ∈ range n, κ k * x^(2*k)) / (κ n * x^(2*n))

lemma coefficient_odd (k : ℕ) : iteratedDeriv (2*k+1) (fun x : ℝ => tan x ^ 2) 0 = 0 := by
  have h := iteratedDeriv_comp_neg (2*k+1) (fun x : ℝ => tan x ^ 2) 0
  simp only [tan_neg, neg_zero, pow_succ, pow_mul, smul_eq_mul] at h
  simp only [sq]
  norm_num at h
  linarith

lemma coefficient_eq {u : ℕ → ℝ}
    (h : Expansion u (fun k => 2*k) (π/2) (fun x => tan x ^ 2)) (k : ℕ) : κ k = u k := by
  have hs := h.jet (2*k) 0 (by rw [abs_zero]; positivity)
  dsimp only at hs
  unfold κ
  rw [← hs.tsum_eq, tsum_eq_single k]
  · rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, mul_div_cancel_right₀]
    positivity
  · intro i hi
    rcases lt_or_gt_of_ne hi with hi | hi
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp
    · rw [zero_pow (by omega : 2*i-2*k ≠ 0), mul_zero]

lemma T_even (n : ℕ) (x : ℝ) : T n (-x) = T n x := by
  simp only [T, neg_eq_zero, tan_neg, neg_sq, pow_mul]

lemma z_bound {x : ℝ} (hx : |x| < π/2) : ((2/π)*x)^2 < 1 := by
  have ht : |(2/π)*x| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2/π)]
    field_simp
    linarith
  have h := abs_lt.mp ht
  nlinarith [h.1,h.2]

lemma T_eq_aux (n : ℕ) (hn : 0<n)
    (hc : ∀ k, 0 < k → κ k = 8/π^2 * a k * (2/π)^(2*k))
    (hs : Expansion κ (fun k => 2*k) (π/2) (fun x => tan x ^ 2))
    (x : ℝ) (hx : |x| < π/2) :
    T n x = D n (((2/π)*x)^2) / a n := by
  have hz := z_bound hx
  have hd := D_series n hn (sq_nonneg _) hz
  unfold T
  split
  · rename_i h
    subst x
    have he := D_step n hn (z := 0) le_rfl zero_lt_one
    simp only [mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, add_zero] at he ⊢
    rw [he, div_self (a_pos _).ne']
  rename_i h
  have htail := (hasSum_nat_add_iff' n).mpr (hs x hx)
  have hscale := hd.mul_left (8/π^2 * (2/π)^(2*n) * x^(2*n))
  have he : tan x ^ 2 - ∑ k ∈ range n, κ k*x^(2*k) =
      8/π^2 * (2/π)^(2*n) * x^(2*n) * D n (((2/π)*x)^2) := by
    apply htail.unique
    apply hscale.congr_fun
    intro k
    dsimp only
    rw [hc _ (by omega), Nat.add_comm k n, Nat.mul_add, pow_add, pow_add x, ← pow_mul, mul_pow]
    ring
  rw [he, hc n hn]
  have ha := a_pos n
  field_simp

end TanTail

