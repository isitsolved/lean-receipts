import HReductionScale
import HMatrixAdj
import HMatrixExact
import Mathlib.Tactic.FinCases

/-! Pivoting over the integers and transferring exact valuations back to the Hankel matrix. -/
namespace Han
namespace Reduction
open Matrix Polynomial
noncomputable section

private def pivot : Matrix (Fin 2) (Fin 2) ℤ := !![-2, -3; -3, 4]

private theorem pivot_det : pivot.det = -17 := by
  norm_num [pivot, det_fin_two]

private theorem pivot_adj : pivot.adjugate = !![4, 3; 3, -2] := by
  rw [pivot, adjugate_fin_two_of]
  norm_num

private def top (g : ℕ → ℤ) (u : ℕ → ℤ[X]) (n : ℕ) : Matrix (Fin 2) (Fin n) ℤ :=
  Matrix.of fun i j => ![v0 g (u j.val), v1 g (u j.val)] i

private def tail (g : ℕ → ℤ) (u : ℕ → ℤ[X]) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => beta g (u i.val) (u j.val)

private theorem init (g : ℕ → ℤ) (hg : Model g) (i j : Fin 2) :
    fm g ((X^i.val) * (X^j.val)) = pivot i j := by
  have h1 : g 1 = -2 := by simpa [hg.zero] using hg.odd 0
  have h2 : g 2 = -3 := by
    have h := hg.even 1
    norm_num [prev, hg.zero, h1] at h
    exact h
  have h3 : g 3 = 4 := by
    have h := hg.odd 1
    norm_num [h1] at h
    exact h
  rw [← pow_add, fm_X_pow]
  fin_cases i <;> fin_cases j <;> norm_num [pivot, h1, h2, h3]

private theorem scaled_blocks (g : ℕ → ℤ) (hg : Model g) (u : ℕ → ℤ[X]) (n : ℕ) :
    scaled g u n = fromBlocks pivot ((2:ℤ) • top g u n) (top g u n)ᵀ (tail g u n) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact init g hg i j
    | inr j =>
      change fm g (X ^ i.val * van (u j.val)) = 2 * top g u n i j
      have h : 2 ∣ fm g (X ^ i.val * van (u j.val)) := by
        rw [mul_comm]
        exact fm_van_mul_even g hg _ _
      rw [← Int.mul_ediv_cancel' h]
      congr 1
      fin_cases i <;> simp [top, v0, v1]
  | inr i =>
    cases j with
    | inl j =>
      change fm g (van (u i.val) * X ^ j.val) / 2 = top g u n j i
      rw [mul_comm]
      fin_cases j <;> simp [top, v0, v1]
    | inr j => rfl

private theorem sch_eq (g : ℕ → ℤ) (u : ℕ → ℤ[X]) (n : ℕ) :
    pivot.det • tail g u n - (top g u n)ᵀ * pivot.adjugate * ((2 : ℤ) • top g u n) =
      -(Matrix.of (fun i j : Fin n => sm g u i.val j.val)) := by
  rw [pivot_det, pivot_adj]
  ext i j
  simp [tail, top, Matrix.mul_apply, Fin.sum_univ_two, sm, sch]
  ring

theorem scaled_exact (g : ℕ → ℤ) (hg : Model g) (u : ℕ → ℤ[X]) (n e : ℕ)
    (hs : Exact e (Matrix.of (fun i j : Fin n => sm g u i.val j.val)).det) :
    Exact e (scaled g u n).det := by
  have hp : Exact 0 pivot.det := by rw [pivot_det]; exact ⟨-9, by decide⟩
  have hn : Exact 0 (-1 : ℤ) := ⟨-1, by decide⟩
  rw [scaled_blocks g hg u n, ← Exact.odd_mul (hp.pow_odd (Fintype.card (Fin n))),
    block_adj_det, sch_eq, det_neg, Exact.odd_mul hp, Exact.odd_mul (hn.pow_odd _)]
  exact hs

end
end Reduction

open Matrix Polynomial Reduction

/-- With the first two moments pivoted away, an excess at most two is insensitive
to changing every coefficient by a multiple of sixteen. -/
theorem reduction (g h : ℕ → ℤ) (hg : Model g) (hc : ∀ k, 16 ∣ h k - g k)
    (u : ℕ → ℤ[X]) (hm : ∀ i, (u i).Monic) (hd : ∀ i, (u i).natDegree = i)
    (n e : ℕ) (he : e ≤ 2) (hs : Exact e (Matrix.of (fun i j : Fin n => sm g u i.val j.val)).det) :
    Exact (n+e) (Matrix.of (fun i j : Fin (n+2) => h (i.val+j.val+1))).det := by
  rw [scaled_det g h hg hc u hm hd n]
  have hpow : Exact n ((2:ℤ)^n) := ⟨0, by simp⟩
  apply hpow.mul
  apply (scaled_exact g hg u n e hs).change
  have hdiv : (2:ℤ)^(e+1) ∣ 2^3 := pow_dvd_pow _ (by omega)
  exact hdiv.trans (scaled_mod hc u n)

end Han
