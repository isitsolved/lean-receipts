import SlopeBounds
import Proofs.GuStrong

/-! # Strict log-concavity of every row of the generalized Bessel quotient

The original parameter ν is represented by t = ν+1. The theorem all_rows
states strict log-concavity on the entire interior 1 ≤ i < 2N, including
the comparisons next to either endpoint. The row N = 0 is vacuous.
-/

namespace BesselGeneral
open BesselSlope GammaULC
noncomputable section
set_option maxHeartbeats 2000000

theorem all_strict (p : Param) (N i : ℕ) (hl : 1 ≤ i) (hr : i < 2*N) :
    entry p N (i-1) * entry p N (i+1) < entry p N i ^ 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have h0 : gg p N 0 = 0 := by
    by_contra h
    have h1 := (gg_ne p).mp h
    omega
  have hp : ∀ j : ℕ, 1 ≤ j → j ≤ N → 0 < gg p N j :=
    fun j hj hN => lt_of_le_of_ne (gg_nonneg p N j)
      (Ne.symm ((gg_ne p).mpr ⟨hN,Or.inl hj⟩))
  have hs : ∀ j : ℕ, N < j → gg p N j = 0 := by
    intro j hj
    exact if_neg (by omega : ¬ j ≤ N)
  have h := gamma_strict_relaxed N (gg p N) h0 hp hs
    (fun i j hi hij hj => V_bound p hi hij hj) k (by omega)
  dsimp only at h
  rw [← row_eq p N] at h
  rw [normalize _ _ _ (by omega),normalize _ _ _ (by omega),normalize _ _ _ (by omega)]
  rw [Nat.succ_sub_one, mul_pow, mul_mul_mul_comm, ← sq]
  have hf : (0:ℝ) < (2*N).factorial := by exact_mod_cast Nat.factorial_pos _
  exact mul_lt_mul_of_pos_left h (by positivity)

theorem all_rows (ν : ℝ) (hν : -(1:ℝ)/2 < ν) (N i : ℕ) (hl : 1 ≤ i) (hr : i < 2*N) :
    let p : Param := ⟨ν+1, by linarith⟩
    entry p N (i-1) * entry p N (i+1) < entry p N i ^ 2 :=
  all_strict _ N i hl hr

theorem all_orders (p : Param) (N : ℕ) : rowLC p N :=
  fun i hi hr => (all_strict p N i hi hr).le

end
end BesselGeneral

#print axioms BesselGeneral.all_strict
#print axioms BesselGeneral.all_rows
#print axioms BesselGeneral.all_orders
