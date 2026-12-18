import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The WZ pair of Lemma 2.1 of the Van Hamme note

For `n, k ≥ 0`, with `a = n + 1` and `x = k + 2a`,
`F(n,k) = n!^4 (n+k)!^2 / ((2n)! (2n+k+1)!^2)` and
`G(n,k) = F(n,k) (2x + a - 2 + a^3/x^2) / (2(2a-1))`.

Proved here for all `n, k`: the WZ relation `G(n,k) - G(n,k+1) = F(n,k) - F(n+1,k)`, the value
`G(n,0) = (21a-8)/(a^3 C(2a,a)^3)`, and the finite double telescoping
`T(N) = ∑_{k<K} F(0,k) - ∑_{k<K} F(N,k) + ∑_{n<N} G(n,K)`.
Not proved here: the passage `K → ∞` and the partial-fraction evaluation of `∑_k F(N,k)` that give
the closed form (2.1).
-/

namespace Supercongruences.VanHammeWZ

open Finset

/-- `F(n,k) = n!^4 (n+k)!^2 / ((2n)! (2n+k+1)!^2)`. -/
def FW (n k : ℕ) : ℚ :=
  (n.factorial : ℚ) ^ 4 * ((n + k).factorial : ℚ) ^ 2 /
    ((2 * n).factorial * ((2 * n + k + 1).factorial : ℚ) ^ 2)

/-- `G(n,k) = F(n,k) (2x + a - 2 + a^3/x^2) / (2(2a-1))`, `a = n+1`, `x = k + 2a`. -/
def GW (n k : ℕ) : ℚ :=
  let a : ℚ := n + 1
  let x : ℚ := k + 2 * a
  FW n k * (2 * x + a - 2 + a ^ 3 / x ^ 2) / (2 * (2 * a - 1))

/-- `T(N) = ∑_{a=1}^N (21a-8)/(a^3 C(2a,a)^3)`. -/
def T (N : ℕ) : ℚ :=
  ∑ i ∈ range N, (21 * ((i : ℚ) + 1) - 8) / (((i : ℚ) + 1) ^ 3 * ((2 * (i + 1)).choose (i + 1) : ℚ) ^ 3)

private theorem fact_pos (m : ℕ) : (m.factorial : ℚ) ≠ 0 := by positivity

theorem FW_succ_k (n k : ℕ) :
    FW n (k + 1) = FW n k * ((n : ℚ) + k + 1) ^ 2 / ((k : ℚ) + 2 * n + 2) ^ 2 := by
  have h1 : (n + (k + 1)).factorial = (n + k + 1) * (n + k).factorial := by
    rw [← Nat.factorial_succ]; congr 1
  have h2 : (2 * n + (k + 1) + 1).factorial = (2 * n + k + 2) * (2 * n + k + 1).factorial := by
    rw [← Nat.factorial_succ]; congr 1
  simp only [FW, h1, h2]
  have := fact_pos (n + k); have := fact_pos (2 * n + k + 1); have := fact_pos (2 * n)
  have := fact_pos n
  push_cast
  field_simp
  ring

theorem FW_succ_n (n k : ℕ) :
    FW (n + 1) k = FW n k * ((n : ℚ) + 1) ^ 4 * ((n : ℚ) + k + 1) ^ 2 /
      ((2 * (n : ℚ) + 1) * (2 * n + 2) * ((k : ℚ) + 2 * n + 2) ^ 2 * ((k : ℚ) + 2 * n + 3) ^ 2) := by
  have h0 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have h1 : (n + 1 + k).factorial = (n + k + 1) * (n + k).factorial := by
    rw [← Nat.factorial_succ]; congr 1; omega
  have h2 : (2 * (n + 1)).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) := by
    rw [← Nat.factorial_succ, ← Nat.factorial_succ]; congr 1
  have h3 : (2 * (n + 1) + k + 1).factorial
      = (2 * n + k + 3) * ((2 * n + k + 2) * (2 * n + k + 1).factorial) := by
    rw [← Nat.factorial_succ, ← Nat.factorial_succ]; congr 1; omega
  simp only [FW, h0, h1, h2, h3]
  have := fact_pos (n + k); have := fact_pos (2 * n + k + 1); have := fact_pos (2 * n)
  have := fact_pos n
  push_cast
  field_simp
  ring

/-- The WZ relation `G(n,k) - G(n,k+1) = F(n,k) - F(n+1,k)`, for all `n, k`. -/
theorem wz (n k : ℕ) : GW n k - GW n (k + 1) = FW n k - FW (n + 1) k := by
  simp only [GW]
  rw [FW_succ_k, FW_succ_n]
  have hx : ((k : ℚ) + 2 * n + 2) ≠ 0 := by positivity
  have hx1 : ((k : ℚ) + 2 * n + 3) ≠ 0 := by positivity
  have hx2 : ((k : ℚ) + 1 + 2 * ((n : ℚ) + 1)) ≠ 0 := by positivity
  have hx3 : ((k : ℚ) + 2 * ((n : ℚ) + 1)) ≠ 0 := by positivity
  have ha : (2 * ((n : ℚ) + 1) - 1) ≠ 0 := by
    have : (0 : ℚ) ≤ n := by positivity
    intro h; linarith
  have hb : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `G(n,0) = (21a-8)/(a^3 C(2a,a)^3)` with `a = n+1`. -/
theorem GW_zero (n : ℕ) :
    GW n 0 = (21 * ((n : ℚ) + 1) - 8) /
      (((n : ℚ) + 1) ^ 3 * ((2 * (n + 1)).choose (n + 1) : ℚ) ^ 3) := by
  have hc : ((2 * (n + 1)).choose (n + 1) : ℚ)
      = (2 * (n + 1)).factorial / ((n + 1).factorial * (n + 1).factorial) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
    rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at h
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast h
  have h0 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have h2 : (2 * (n + 1)).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) := by
    rw [← Nat.factorial_succ, ← Nat.factorial_succ]; congr 1
  have h3 : (2 * n + 0 + 1).factorial = (2 * n + 1) * (2 * n).factorial := by
    rw [← Nat.factorial_succ]
  rw [hc]
  simp only [GW, FW, h0, h2, h3, Nat.add_zero]
  have := fact_pos (2 * n); have := fact_pos n
  have ha : (2 * ((n : ℚ) + 1) - 1) ≠ 0 := by
    have : (0 : ℚ) ≤ n := by positivity
    intro h; linarith
  push_cast
  field_simp
  ring

/-- Double telescoping of the WZ relation over `0 ≤ n < N`, `0 ≤ k < K`:
`T(N) = ∑_{k<K} F(0,k) - ∑_{k<K} F(N,k) + ∑_{n<N} G(n,K)`. -/
theorem T_telescoped (N K : ℕ) :
    T N = ∑ k ∈ range K, FW 0 k - ∑ k ∈ range K, FW N k + ∑ n ∈ range N, GW n K := by
  have hrow (n : ℕ) : GW n 0 = ∑ k ∈ range K, (FW n k - FW (n + 1) k) + GW n K := by
    induction K with
    | zero => simp
    | succ K ih => rw [sum_range_succ, ← wz]; linarith
  have hT : T N = ∑ n ∈ range N, GW n 0 := by
    simp only [T, GW_zero]
  rw [hT]
  simp only [hrow, sum_add_distrib]
  rw [sum_comm, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun k _ => sum_range_sub' (fun n => FW n k) N

/-- `H_n = ∑_{i=1}^n 1/i`, by recursion. -/
def harm : ℕ → ℚ
  | 0 => 0
  | n + 1 => harm n + 1 / (n + 1)

/-- `H^{(2)}_n = ∑_{i=1}^n 1/i^2`, by recursion. -/
def harm2 : ℕ → ℚ
  | 0 => 0
  | n + 1 => harm2 n + 1 / (n + 1) ^ 2

/-- `T(N)` by recursion (for kernel evaluation). -/
def Trec : ℕ → ℚ
  | 0 => 0
  | n + 1 => Trec n + (21 * ((n : ℚ) + 1) - 8) / (((n : ℚ) + 1) ^ 3 * ((2 * (n + 1)).choose (n + 1) : ℚ) ^ 3)

theorem T_eq_Trec (N : ℕ) : T N = Trec N := by
  induction N with
  | zero => simp [T, Trec]
  | succ N ih => rw [T, sum_range_succ, ← T, ih, Trec]

/-- Right side of (2.1): `C(2N,N)^{-1} ∑_{j=0}^N C(N,j)^2 [H^{(2)}_{N+j} + 2(H_j - H_{N-j}) H_{N+j}]`. -/
def closedForm (N : ℕ) : ℚ :=
  ((List.range (N + 1)).map fun j => ((N.choose j : ℚ)) ^ 2 *
      (harm2 (N + j) + 2 * (harm j - harm (N - j)) * harm (N + j))).sum / ((2 * N).choose N : ℚ)

/-- Identity (2.1) checked exactly for `1 ≤ N ≤ 30` (instances; the general proof is not formalized). -/
theorem closedForm_instances : ∀ N, N < 31 → 1 ≤ N → T N = closedForm N := by
  simp only [T_eq_Trec]; decide +kernel

end Supercongruences.VanHammeWZ
