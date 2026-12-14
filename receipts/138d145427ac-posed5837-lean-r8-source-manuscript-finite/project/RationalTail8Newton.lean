import RationalTail8Recovery
import PeriodTwelveNewton

/-! §10 to §12. Interpret the common-denominator output of Lemma 2
as a family of real polynomials. Integrality is only used on each
polynomial's own arithmetic progression. -/
noncomputable section
open Polynomial Trinomial.PeriodTwelve Trinomial.ResidueRecovery
namespace Trinomial.RationalTail

def unpack (d : ℕ) (Q : ℕ → ℤ[X]) (i : ℕ) : ℝ[X] :=
  C ((d:ℝ)⁻¹) * (Q i).map (Int.castRingHom ℝ)

lemma unpack_eval (d : ℕ) (hd : 0 < d) (Q : ℕ → ℤ[X]) (i n : ℕ) (z : ℤ) :
    (unpack d Q i).eval (n:ℝ) = z ↔ (Q i).eval (n:ℤ) = (d:ℤ)*z := by
  have he : ((Q i).map (Int.castRingHom ℝ)).eval (n:ℝ) =
      (Int.cast ((Q i).eval (n:ℤ)) : ℝ) := by
    simp
  rw [unpack,eval_mul,eval_C,he,← div_eq_inv_mul,div_eq_iff (by positivity : (d:ℝ) ≠ 0),
    mul_comm (z:ℝ)]
  norm_cast

/-- A direct interface for the integer polynomial witnesses in lemma_two.
It retains the fit interval and, separately, gives the integral continuation
required by formula26. -/
theorem newton_input {H r L T : ℕ} (hr : H+4 ≤ r) (D : ℕ → ℤ) (Q : ℕ → ℤ[X])
    (hq : ∀ i, (Q i).natDegree ≤ H+4)
    (hfit : ∀ n : ℕ, L ≤ n → n ≤ T → (Q (n%12)).eval (n:ℤ) = (den (H+4):ℤ)*D n)
    (hint : ∀ i : ℕ, i < 12 → ∀ x : ℤ, x%12 = i → (den (H+4):ℤ) ∣ (Q i).eval x) :
    let P := unpack (den (H+4)) Q
    (∀ i < 12, (P i).natDegree ≤ r) ∧
    (∀ n : ℕ, ∃ z : ℤ, (P (n%12)).eval (n:ℝ) = z) ∧
    (∀ n : ℕ, L ≤ n → n ≤ T → (P (n%12)).eval (n:ℝ) = D n) := by
  have hd : 0 < den (H+4) := by unfold den; positivity
  refine ⟨fun i _ => (natDegree_C_mul_le _ _).trans
    (natDegree_map_le.trans ((hq i).trans hr)),?_,?_⟩
  · intro n
    obtain ⟨z,hz⟩ := hint (n%12) (by omega) (n:ℤ) (by omega)
    exact ⟨z,(unpack_eval _ hd Q _ _ _).mpr hz⟩
  · intro n hl ht
    exact (unpack_eval _ hd Q _ _ _).mpr (hfit _ hl ht)

#print axioms newton_input
end Trinomial.RationalTail
