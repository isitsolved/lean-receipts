import HDet
import HReduction
import HEntries
import HMatrix
import HOrtho
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Guo-Niu Han, Conjecture 2.6 (Part C of arXiv:2612.42464v1, p. 267). -/
namespace Han
open Polynomial

theorem sm_symm (g : ℕ → ℤ) (u : ℕ → ℤ[X]) (i j : ℕ) :
    sm g u i j = sm g u j i := by
  rw [sm, sm, sch, sch, beta, beta, mul_comm (van (u j)) (van (u i))]
  ring

theorem exact_tail (g : ℕ → ℤ) (hg : Model g) (n : ℕ) :
    Exact (extra n) (Matrix.of (fun i j : Fin n => sm g q i.val j.val)).det :=
  matrix_law (sm g q) (sm_symm g q) (sm_diag g hg) (sm_blockA g hg) (sm_blockB g hg)
    (Cert.first_a g hg) (Cert.first_b g hg) (Cert.first_c g hg) n

/-- The six values in increasing order of the residue are 2, 2, 0, 1, 0, 2. -/
def excess (n : ℕ) : ℕ :=
  if n%6 = 2 ∨ n%6 = 4 then 0 else if n%6 = 3 then 1 else 2

theorem excess_agrees (n : ℕ) : excess (n+2) = extra n := by
  unfold extra excess
  split_ifs <;> omega

/-- In an exact power-of-two factorization the second factor is odd. -/
theorem Exact.val {e : ℕ} {a : ℤ} (ha : Exact e a) : a ≠ 0 ∧ padicValInt 2 a = e := by
  obtain ⟨z, hz⟩ := ha
  have hd : (2:ℤ)^e ∣ a := ⟨2*z+1, hz⟩
  have hn : ¬ (2:ℤ)^(e+1) ∣ a := by
    rintro ⟨w,hw⟩
    rw [hz, pow_succ, mul_assoc] at hw
    have hw' := mul_left_cancel₀ (show (2:ℤ)^e ≠ 0 by positivity) hw
    omega
  have hd' : a = 0 ∨ e ≤ padicValInt 2 a := (padicValInt_dvd_iff (p:=2) e a).mp hd
  have hn' : ¬ (a = 0 ∨ e+1 ≤ padicValInt 2 a) :=
    fun h => hn ((padicValInt_dvd_iff (p:=2) (e+1) a).mpr h)
  omega

/-- The shifted determinant is an odd multiple of the specified power of two. -/
theorem factorization (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1)
    (hc : ∀ k, (16:ℤ) ∣ ρ.coeff k - (1-2*X-X^2 : ℤ[X]).coeff k)
    (n : ℕ) (hn : 1 ≤ n) : Exact (n + excess n - 2) (hankel ρ n) := by
  let g := mahler (1-2*X-X^2)
  have hg : Model g := mahler_model
  have h := mahler_mod ρ h0 hc g hg
  match n with
  | 0 => omega
  | 1 =>
    have h1 : g 1 = -2 := by simpa [hg.zero] using hg.odd 0
    have hr := h 1
    rw [hankel, Matrix.det_fin_one, Matrix.of_apply]
    change Exact 1 (mahler ρ 1)
    rw [Exact.iff_dvd]
    norm_num
    omega
  | m+2 =>
    rw [excess_agrees, show m+2+extra m-2 = m+extra m by omega]
    have he : extra m ≤ 2 := by unfold extra; split_ifs <;> decide
    exact reduction g (mahler ρ) hg h q q_monic q_degree m (extra m) he (exact_tail g hg m)

/-- Han's full period-six law. The numerator n + E(n) is formed before subtracting
two, so that the natural-number expression agrees with the formula also for n = 1. -/
theorem conjecture_2_6 (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1)
    (hc : ∀ k, (16:ℤ) ∣ ρ.coeff k - (1-2*X-X^2 : ℤ[X]).coeff k)
    (n : ℕ) (hn : 1 ≤ n) :
    hankel ρ n ≠ 0 ∧ padicValInt 2 (hankel ρ n) = n + excess n - 2 :=
  (factorization ρ h0 hc n hn).val

end Han
#print axioms Han.conjecture_2_6
#print axioms Han.factorization
