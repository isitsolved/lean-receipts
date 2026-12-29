import GuMarginRow
import BesselFull

/-! # A lower bound for each Turán difference of the Bessel quotient

The boundary pairs in the weighted sum give an explicit positive multiple
of the square of the first interior coefficient. This is an equality at
the two extreme interior indices.
-/
namespace BesselGeneral
open BesselSlope GammaULC
noncomputable section
set_option maxHeartbeats 2000000

theorem quantitative (p : Param) (N i : ℕ) (hl : 1 ≤ i) (hr : i < 2*N) :
    let b := max i (2*N-i)
    ((b:ℝ)*(b+1)/((2*(N:ℝ))*(2*N-1))) * entry p N 1 ^2
      ≤ entry p N i ^2 - entry p N (i-1) * entry p N (i+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have h0 : gg p N 0 = 0 := by
    by_contra h
    have h1 := (gg_ne p).mp h
    omega
  have hs : ∀ j : ℕ, N < j → gg p N j = 0 := by
    intro j hj
    exact if_neg (by omega : ¬ j ≤ N)
  have h := gamma_margin_relaxed N (gg p N) h0 (gg_nonneg p N) hs
    (fun i j hi hij hj => V_bound p hi hij hj) k (by omega)
  dsimp only at h ⊢
  rw [← row_eq p N] at h
  rw [normalize _ _ _ (by omega),normalize _ _ _ (by omega),normalize _ _ _ (by omega),
      normalize _ _ _ (by omega),Nat.succ_sub_one]
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg ((2*N).factorial : ℝ))
  convert hm using 1 <;> ring

end
end BesselGeneral

#print axioms BesselGeneral.quantitative
