import Proofs.GuFrac
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Bessel

/-!
General real parameter extension of the product argument in GuBessel.lean,
wray-lee/oeis-conjectures-lean, f3402ea3d1a6674f14602935add79be9bfc7abaf.
Copyright (c) 2026 wray-lee. MIT license included in Proofs/LICENSE.
Adaptation by ZMD Math Lab, 2026. See also Bessel.lean for the rational comparison.
-/
namespace BesselGeneral
open Finset Nat GammaULC
noncomputable section
set_option maxHeartbeats 4000000

abbrev Param := {u : ℝ // (1:ℝ)/2 < u}
variable (p : Param)
local notation "A" => p.val

theorem positive : 0 < A := lt_trans (by norm_num) p.property

/-- The coefficient is (-1)^i / (i! (A+k)_i). -/
def kap (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => -kap k i / ((i+1 : ℝ) * (k+A+i))

theorem kap_zero (k : ℕ) : kap p k 0 = 1 := rfl

theorem kap_succ (k i : ℕ) :
    kap p k (i+1) * ((i+1) * (k+A+i)) = -kap p k i := by
  have hp := positive p
  rw [kap,div_mul_cancel₀ _ (by positivity)]

theorem kap_index (k i : ℕ) : kap p (k+1) i * (k+A+i) = kap p k i * (k+A) := by
  have hp := positive p
  induction i with
  | zero => simp [kap]
  | succ i ih =>
    rw [kap,kap]
    push_cast
    have h : kap p (k+1) i = kap p k i * (k+A) / (k+A+i) :=
      (eq_div_iff (by positivity)).mpr ih
    rw [h,show (k:ℝ)+1+A+i=k+A+(i+1) by ring]
    field_simp

def dd (k : ℕ) : ℝ := 1 / ((k+A)*(k+A+1))

theorem dd_pos (k : ℕ) : 0 < dd p k := by
  have hp := positive p
  unfold dd
  positivity

theorem dd_anti (k : ℕ) : dd p (k+1) ≤ dd p k := by
  have hp := positive p
  unfold dd
  refine one_div_le_one_div_of_le (by positivity) ?_
  push_cast
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem fr_eq_r (m k : ℕ) : fr (dd p) m k = Bessel.r A m k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [fr,Bessel.r]
    exact sum_congr rfl fun i _ => by rw [ih,dd,add_comm (i:ℝ) A]; ring

theorem kap_rec (k i : ℕ) : kap p (k + 1) (i + 1) = kap p k (i + 1) + dd p k * kap p (k + 2) i := by
  have hp := positive p
  have h1 := kap_index p k (i + 1)
  have h2 := kap_succ p k i
  have h3 := kap_index p k i
  have h4 := kap_index p (k + 1) i
  unfold dd
  push_cast at h1 h4
  have a3 : (i : ℝ) + 1 ≠ 0 := by positivity
  have a4 : (k : ℝ) + A + i ≠ 0 := by positivity
  have a5 : (k : ℝ) + A + 1 + i ≠ 0 := by positivity
  have e1 : kap p k i = - kap p k (i + 1) * ((i + 1) * (k + A + i)) := by linarith
  have e3 : kap p (k + 1) i = kap p k i * (k + A) / (k + A + i) := by rw [eq_div_iff a4]; exact h3
  have e4 : kap p (k + 2) i = kap p (k + 1) i * (k + A + 1) / (k + A + 1 + i) := by
    rw [eq_div_iff a5]; linarith
  have e2 : kap p (k + 1) (i + 1) = kap p k (i + 1) * (k + A) / (k + A + 1 + i) := by
    rw [eq_div_iff a5]; linarith
  rw [e4, e3, e2, e1]
  field_simp
  ring

/-- The generating function of `kap p k`. -/
def K (k : ℕ) : PowerSeries ℝ := PowerSeries.mk (kap p k)

/-- The coefficients of `1 / K p 0`. -/
def ei (m : ℕ) : ℝ := PowerSeries.coeff m (K p 0)⁻¹

theorem K_mul_inv : K p 0 * (K p 0)⁻¹ = 1 := by
  refine PowerSeries.mul_inv_cancel _ ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, K, PowerSeries.coeff_mk, kap_zero p]
  norm_num

theorem K_rec (k : ℕ) : K p (k + 1) = K p k + PowerSeries.C (dd p k) * (PowerSeries.X * K p (k + 2)) := by
  ext i
  rw [map_add, PowerSeries.coeff_C_mul]
  rcases i with _ | i
  · simp [K, kap_zero p]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [K, PowerSeries.coeff_mk]
    exact kap_rec p k i

theorem coeff_K_inv (m : ℕ) : ∀ k, PowerSeries.coeff m (K p k * (K p 0)⁻¹) = fr (dd p) m k := by
  induction m with
  | zero =>
    intro k
    have h : PowerSeries.constantCoeff (K p 0) * PowerSeries.constantCoeff (K p 0)⁻¹ = 1 := by
      rw [← map_mul, K_mul_inv p, map_one]
    have hk : ∀ k, PowerSeries.constantCoeff (K p k) = 1 := fun k => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, K, PowerSeries.coeff_mk, kap_zero p]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hk]
    rw [hk] at h
    rw [h]; rfl
  | succ m ih =>
    intro k
    induction k with
    | zero => rw [K_mul_inv p, fr_zero, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m)]
    | succ k ihk =>
      rw [K_rec p, add_mul, map_add, ihk, fr_succ, ← ih (k + 2), mul_assoc, PowerSeries.coeff_C_mul,
        mul_assoc, PowerSeries.coeff_succ_X_mul]

theorem fr_eq_sum (m k : ℕ) : fr (dd p) m k = ∑ i ∈ range (m + 1), kap p k i * ei p (m - i) := by
  rw [← coeff_K_inv p, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun i _ => by simp [K, ei]


end
end BesselGeneral
