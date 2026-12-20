import E19.TestForm

/-!
# Necessity of the absolute PPT radius

Any two orthonormal columns can be carried to the two antisymmetric
directions by a global unitary. The diagonal test vector has entries
`2,s,t`, so the witness works at zero weights as well.
-/
noncomputable section
namespace E19.Test
open Matrix Frames Factors RankOne
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

theorem transport {n : Type} [Fintype n] [DecidableEq n] {x y z w : n → ℂ}
    (h : OrthoPair x y) (h' : OrthoPair z w) :
    ∃ U : Mat n, U ∈ unitaryGroup n ℂ ∧ U *ᵥ x = z ∧ U *ᵥ y = w := by
  obtain ⟨U,hu,he⟩ := gram_unitary _ _ (h.gram.trans h'.gram.symm)
  refine ⟨U,hu,?_,?_⟩
  · funext i
    simpa [cols, Matrix.mul_apply, mulVec, dotProduct] using
      congrArg (fun M : Matrix n Two ℂ => M i 0) he
  · funext i
    simpa [cols, Matrix.mul_apply, mulVec, dotProduct] using
      congrArg (fun M : Matrix n Two ℂ => M i 1) he

def halfRoot := Real.sqrt (1/2)
def anti (i : Three) : Sites → ℂ := fun p =>
  if p = (0,i) then (halfRoot : ℂ) else if p = (i,0) then -(halfRoot : ℂ) else 0

theorem halfRoot_sq : halfRoot^2 = 1/2 := Real.sq_sqrt (by norm_num)

private theorem h02 : (0 : Three) ≠ 2 := by decide
private theorem h12 : (1 : Three) ≠ 2 := by decide

theorem antisymmetric : OrthoPair (anti 1) (anti 2) := by
  constructor
  · rw [dot_weight, Complex.ofReal_eq_one]
    norm_num [anti, weight, Fintype.sum_prod_type, Fin.sum_univ_succ, h02, h12, Ne.symm h02, Ne.symm h12]
    nlinarith [halfRoot_sq]
  · rw [dot_weight, Complex.ofReal_eq_one]
    norm_num [anti, weight, Fintype.sum_prod_type, Fin.sum_univ_succ, h02, h12, Ne.symm h02, Ne.symm h12]
    nlinarith [halfRoot_sq]
  · norm_num [anti, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, h02, h12, Ne.symm h02, Ne.symm h12]

theorem negative_test (s t : ℝ) :
    let z := ket ![2,s,t]
    star z ⬝ᵥ (pt (1 + spikes (anti 1) (anti 2) s t) *ᵥ z) =
      ((4 - s^2 - t^2 : ℝ) : ℂ) := by
  dsimp only
  rw [test_form]
  apply Complex.ofReal_injective.eq_iff.mpr
  norm_num [mass, value, minus, plus, anti, Complex.normSq_apply, h02, h12, Ne.symm h02, Ne.symm h12,
    show ![2,s,t] (2 : Three) = t from rfl]
  linear_combination (-4*s^2-4*t^2) * halfRoot_sq

theorem appt_radius {x y : Sites → ℂ} (h : OrthoPair x y) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ha : APPT (state x y s t)) : s^2+t^2 ≤ 4 := by
  obtain ⟨U,hU,hx,hy⟩ := transport h antisymmetric
  have hp := ha ⟨U,hU⟩
  change (pt (U * state x y s t * Uᴴ)).PosSemidef at hp
  rw [state_action _ _ _ _ hU, hx, hy, state, pt_smul] at hp
  have hn : 0 < 9+s+t := by positivity
  have hpt := hp.smul hn.le
  rw [smul_inv_smul₀ hn.ne'] at hpt
  have he := hpt.dotProduct_mulVec_nonneg (ket ![2,s,t])
  rw [negative_test s t] at he
  linarith only [Complex.zero_le_real.mp he]

end E19.Test
