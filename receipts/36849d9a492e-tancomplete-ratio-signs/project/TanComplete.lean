import TanSeries
import TanRatio
import TanT
import TanSigns

/-! # First and Second Conjectures of Qi, §12.7.1.1–2

Here T n denotes the normalized Taylor remainder of order 2n-1
for the actual squared tangent, normalized to equal 1 at the origin.
All inequalities are strict in the stated open intervals.
-/

noncomputable section
open Real Set
namespace TanTail

theorem coefficient_formula (k : ℕ) (hk : 0<k) :
    κ k = 8/π^2 * a k * (2/π)^(2*k) := by
  rw [coefficient_eq tan_sq_series k, tcoef, if_neg hk.ne']

theorem T_eq (n : ℕ) (hn : 0<n) (x : ℝ) (hx : |x| < π/2) :
    T n x = D n (((2/π)*x)^2) / a n := by
  refine T_eq_aux n hn coefficient_formula ?_ x hx
  rw [show κ = tcoef from funext (coefficient_eq tan_sq_series)]
  exact tan_sq_series

theorem T_pos (n : ℕ) (hn : 0<n) (x : ℝ) (hx : |x| < π/2) : 0 < T n x := by
  rw [T_eq n hn x hx]
  exact div_pos (D_pos n hn (sq_nonneg _) (z_bound hx)) (a_pos n)

/-- The stronger coefficientwise sign statement for the forward ratio. -/
theorem first_expansion (n : ℕ) (hn : 0<n) :
    ∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧
      Expansion u (fun k => 2*k+2) (π/2)
        ((fun _ => (1:ℝ)) - (fun x => T (n+1) x / T n x)) := by
  obtain ⟨b,hb,hs⟩ := ratio_series n hn
  refine ⟨fun k => b k * (2/π)^(2*k+2), fun k => ?_, ?_⟩
  · have := hb k
    positivity
  intro x hx
  simp only [Pi.sub_apply, T_eq n hn x hx, T_eq (n+1) (by omega) x hx]
  apply (hs _ (sq_nonneg _) (z_bound hx)).congr_fun
  intro k
  rw [← pow_mul, Nat.mul_add, Nat.mul_one, mul_pow, mul_assoc]

theorem ratio_signs (n : ℕ) (hn : 0<n) :
    StrictConcaveOn ℝ (Ioo (-(π/2)) (π/2)) (fun x => T (n+1) x / T n x) ∧
    (∀ m : ℕ, 0 < m → ∀ x : ℝ, 0 < x → x < π/2 →
      iteratedDeriv m (fun x => T (n+1) x / T n x) x < 0) ∧
    (∀ m : ℕ, ∀ x : ℝ, 0 < x → x < π/2 →
      0 < iteratedDeriv m (fun x => T n x / T (n+1) x) x) := by
  obtain ⟨u,hu,hs⟩ := first_expansion n hn
  have h := expansion_signs _ _ _ hu hs
    (fun x hx => div_pos (T_pos (n+1) (by omega) x hx) (T_pos n hn x hx))
  simpa only [inv_div] using h

/-- Liu and Qi, Remark 4.1, also Guess 1 of Shuang, He and Qi. -/
theorem first_guess (n : ℕ) (hn : 0<n) :
    StrictConcaveOn ℝ (Ioo (-(π/2)) (π/2)) (fun x => T (n+1) x / T n x) :=
  (ratio_signs n hn).1

/-- Guess 2 on the positive half-interval, with all derivatives strictly positive. -/
theorem second_guess_plus (n : ℕ) (hn : 0<n) (m : ℕ) (x : ℝ) (hx : 0 < x) (hx' : x < π/2) :
    0 < iteratedDeriv m (fun t => T n t / T (n+1) t) x :=
  (ratio_signs n hn).2.2 m x hx hx'

/-- Guess 2 on the negative half-interval, with strict alternation. -/
theorem second_guess_minus (n : ℕ) (hn : 0<n) (m : ℕ) (x : ℝ)
    (hx : -(π/2) < x) (hx' : x < 0) :
    0 < (-1:ℝ)^m * iteratedDeriv m (fun t => T n t / T (n+1) t) x := by
  have he := iteratedDeriv_comp_neg m (fun t => T n t / T (n+1) t) (-x)
  simp only [T_even, neg_neg, smul_eq_mul] at he
  rw [← he]
  exact second_guess_plus n hn m (-x) (by linarith) (by linarith)

#print axioms coefficient_odd
#print axioms coefficient_formula
#print axioms first_expansion
#print axioms ratio_signs
#print axioms first_guess
#print axioms second_guess_plus
#print axioms second_guess_minus

end TanTail

