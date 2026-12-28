import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! Expansion of the tangent into odd reciprocal moments via the cotangent partial fractions. -/

namespace TanTail
open Filter Topology
open scoped Real

private theorem cot_sum (y : ℝ) (hy : 0 < y) (hy' : y < 1) :
    HasSum (fun n : ℕ => 1 / (y - (n + 1)) + 1 / (y + (n + 1)))
      (π * Real.cot (π * y) - 1 / y) := by
  have hz : (y : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨z, hz⟩
    have he : (z : ℝ) = y := by exact_mod_cast hz
    have hp : (0 : ℤ) < z := by exact_mod_cast he.symm ▸ hy
    have hl : z < (1 : ℤ) := by exact_mod_cast he.symm ▸ hy'
    omega
  apply Complex.hasSum_ofReal.mp
  push_cast
  rw [cot_series_rep' hz]
  exact (Summable_cotTerm hz).hasSum

private theorem tan_fractions {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun n : ℕ => x / ((2 * (n : ℝ) + 1)^2 - x^2))
      (π / 4 * Real.tan (π / 2 * x)) := by
  let y := (1-x) / 2
  have hy : 0 < y := by dsimp [y]; linarith
  have hy' : y < 1 := by dsimp [y]; linarith
  have hcot : Real.cot (π * y) = Real.tan (π / 2 * x) := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos,
      show π * y = π / 2 - π / 2 * x by dsimp [y]; ring,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hC := (cot_sum y hy hy').tendsto_sum_nat
  rw [hcot] at hC
  let f : ℕ → ℝ := fun n => 1 / (y+n)
  have hf : Tendsto f atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => y + (n : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
      intro n
      linarith
    simpa [f, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).mpr ?_
  · intro n
    have hn : x < 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_nonneg hx (by nlinarith)
  have hh := ((hC.sub (hf.sub (tendsto_const_nhds (x := f 0)))).div_const 4)
  rw [show (π * Real.tan (π / 2 * x) - 1 / y - (0 - f 0)) / 4 =
      π / 4 * Real.tan (π / 2 * x) by simp [f]; ring] at hh
  refine hh.congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [← Finset.sum_range_sub f, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [f, y]
  push_cast
  have h₁ : 0 < (1-x)/2 + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h₂ : (1-x)/2 - (j+1 : ℝ) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h₄ : 0 < (2 * (j : ℝ)+1)^2 - x^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [show ∀ a b c : ℝ, a+b-(b-c) = a+c by intros; ring,
    div_add_div 1 1 h₂.ne h₁.ne', div_div, div_eq_div_iff]
  · ring
  · exact mul_ne_zero (mul_ne_zero h₂.ne h₁.ne') (by norm_num)
  · exact h₄.ne'

private theorem odd_geometric {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (j : ℕ) :
    HasSum (fun k : ℕ => (1 / (2 * (j : ℝ)+1)^2)^(k+1) * x^(2*k+1))
      (x / ((2 * (j : ℝ)+1)^2 - x^2)) := by
  have h₁ : x < 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h₂ : 0 < (2 * (j : ℝ)+1)^2 := by positivity
  have h₃ : x^2 < (2 * (j : ℝ)+1)^2 := by nlinarith
  have hr : x^2 / (2 * (j : ℝ)+1)^2 < 1 := (div_lt_one h₂).mpr h₃
  have hh := (hasSum_geometric_of_lt_one (by positivity) hr).mul_right
    (x / (2 * (j : ℝ)+1)^2)
  have he : (1 - x^2 / (2 * (j : ℝ)+1)^2)⁻¹ * (x / (2 * (j : ℝ)+1)^2) =
      x / ((2 * (j : ℝ)+1)^2 - x^2) := by
    have h := sub_pos.mpr h₃
    rw [one_sub_div h₂.ne']
    field_simp
  rw [he] at hh
  refine hh.congr_fun fun k => ?_
  rw [pow_succ _ k, pow_succ x, pow_mul, div_pow, div_pow]
  ring

private theorem tan_series_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun k : ℕ => ((∑' j : ℕ, (1 / (2*(j:ℝ)+1)^2)^(k+1)) * x^(2*k+1)))
      (π / 4 * Real.tan (π / 2 * x)) := by
  let f : ℕ → ℕ → ℝ := fun j k => (1 / (2*(j:ℝ)+1)^2)^(k+1) * x^(2*k+1)
  have h₀ : 0 ≤ Function.uncurry f := by
    intro z
    simp only [Function.uncurry, f, Pi.zero_apply]
    positivity
  have hh : HasSum (fun j => ∑' k, f j k) (π / 4 * Real.tan (π / 2 * x)) :=
    (tan_fractions hx hx').congr_fun (fun j => (odd_geometric hx hx' j).tsum_eq)
  have hs : Summable (Function.uncurry f) := (summable_prod_of_nonneg h₀).mpr
    ⟨fun j => (odd_geometric hx hx' j).summable, hh.summable⟩
  rw [← hh.tsum_eq, ← hs.tsum_comm]
  suffices H : HasSum (fun k => ∑' j, f j k) (∑' k, ∑' j, f j k) by
    simpa only [f, tsum_mul_right] using H
  exact hs.prod_symm.prod.hasSum

/-- Odd reciprocal moments are the Taylor coefficients of the scaled tangent. -/
theorem tan_series (x : ℝ) (hx : |x| < 1) :
    HasSum (fun k : ℕ => ((∑' j : ℕ, (1 / (2*(j:ℝ)+1)^2)^(k+1)) * x^(2*k+1)))
      (Real.pi/4 * Real.tan (Real.pi/2*x)) := by
  rcases le_total 0 x with hp | hm
  · exact tan_series_nonneg hp (abs_lt.mp hx).2
  have hh := (tan_series_nonneg (x := -x) (neg_nonneg.mpr hm)
    (by linarith [(abs_lt.mp hx).1])).neg
  simp only [mul_neg, Real.tan_neg, neg_neg] at hh
  refine hh.congr_fun fun k => ?_
  rw [pow_succ (-x), pow_mul, neg_sq, pow_succ x, pow_mul]
  ring

#print axioms tan_series
end TanTail

