import LeanFull.Setup

/-!
# Lifting binary forms to ternary forms (Lemma 2 surjectivity, Lemma 3 nodes)

`sec j p` is a ternary form of degree `j` with `res (sec j p) = p` (for `deg p ≤ 2j`), built monomial by
monomial as in the proof of Lemma 2: `t^s ↦ a^{j-⌊s/2⌋-(s mod 2)} b^{s mod 2} c^{⌊s/2⌋}`.
At a node `v` (a nonzero point with `Q(v) = v₀v₂ - v₁² = 0`), `sec j p` evaluates to
`v₀^j p(v₁/v₀)` if `v₀ ≠ 0`, and to `v₂^j [t^{2j}] p` if `v₀ = 0` (Lemma 3).
-/

open MvPolynomial Finset

namespace Comon

noncomputable def mono (j s : ℕ) : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ (j - s / 2 - s % 2) * X 1 ^ (s % 2) * X 2 ^ (s / 2)

noncomputable def sec (j : ℕ) (p : Polynomial ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ s ∈ range (2 * j + 1), C (p.coeff s) * mono j s

lemma mono_isHomogeneous (j s : ℕ) (hs : s ≤ 2 * j) : (mono j s).IsHomogeneous j := by
  have h := ((isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) (j - s / 2 - s % 2)).mul
    (isHomogeneous_X_pow (R := ℝ) (1 : Fin 3) (s % 2))).mul (isHomogeneous_X_pow (R := ℝ) (2 : Fin 3) (s / 2))
  have e : j - s / 2 - s % 2 + s % 2 + s / 2 = j := by omega
  rw [e] at h
  exact h

lemma sec_isHomogeneous (j : ℕ) (p : Polynomial ℝ) : (sec j p).IsHomogeneous j := by
  apply IsHomogeneous.sum
  intro s hs
  have hs' : s ≤ 2 * j := by have := mem_range.mp hs; omega
  have := (mono_isHomogeneous j s hs').C_mul (p.coeff s)
  simpa using this

lemma res_mono (j s : ℕ) : res (mono j s) = Polynomial.X ^ s := by
  simp only [mono, map_mul, map_pow, res_X0, res_X1, res_X2, one_pow, one_mul, ← pow_mul, ← pow_add]
  congr 1
  omega

lemma res_sec (j : ℕ) (p : Polynomial ℝ) (hp : p.natDegree < 2 * j + 1) : res (sec j p) = p := by
  simp only [sec, map_sum, map_mul, res_mono]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' hp]
  apply sum_congr rfl; intro s _
  simp [res, Polynomial.C_eq_algebraMap]

lemma eval_mono_of_ne (j s : ℕ) (hs : s ≤ 2 * j) (v : Pt) (h0 : v 0 ≠ 0)
    (hQ : v 0 * v 2 - v 1 ^ 2 = 0) : eval v (mono j s) = v 0 ^ j * (v 1 / v 0) ^ s := by
  set τ := v 1 / v 0 with hτ
  have h1 : v 1 = v 0 * τ := by rw [hτ]; field_simp
  have h2 : v 2 = v 0 * τ ^ 2 := by
    have hQ' := hQ
    rw [h1] at hQ'
    have : v 0 * v 2 = v 0 * (v 0 * τ ^ 2) := by linear_combination hQ'
    exact mul_left_cancel₀ h0 this
  simp only [mono, map_mul, map_pow, eval_X]
  rw [h1, h2, mul_pow, mul_pow, ← pow_mul]
  have e1 : v 0 ^ (j - s / 2 - s % 2) * (v 0 ^ (s % 2) * τ ^ (s % 2)) * (v 0 ^ (s / 2) * τ ^ (2 * (s / 2)))
      = v 0 ^ (j - s / 2 - s % 2 + s % 2 + s / 2) * τ ^ (s % 2 + 2 * (s / 2)) := by
    rw [pow_add, pow_add, pow_add]; ring
  rw [e1]
  congr 2
  · omega
  · omega

lemma eval_sec_of_ne (j : ℕ) (p : Polynomial ℝ) (hp : p.natDegree < 2 * j + 1) (v : Pt) (h0 : v 0 ≠ 0)
    (hQ : v 0 * v 2 - v 1 ^ 2 = 0) : eval v (sec j p) = v 0 ^ j * p.eval (v 1 / v 0) := by
  rw [Polynomial.eval_eq_sum_range' hp, mul_sum]
  simp only [sec, map_sum, map_mul, eval_C]
  apply sum_congr rfl; intro s hs
  rw [eval_mono_of_ne j s (by have := mem_range.mp hs; omega) v h0 hQ]; ring

lemma eval_sec_of_eq (j : ℕ) (p : Polynomial ℝ) (v : Pt) (h0 : v 0 = 0)
    (hQ : v 0 * v 2 - v 1 ^ 2 = 0) : eval v (sec j p) = v 2 ^ j * p.coeff (2 * j) := by
  have h1 : v 1 = 0 := by
    rw [h0] at hQ; have : v 1 ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  simp only [sec, map_sum, map_mul, eval_C]
  rw [sum_eq_single (2 * j)]
  · simp only [mono, map_mul, map_pow, eval_X]
    have e1 : j - 2 * j / 2 - 2 * j % 2 = 0 := by omega
    have e2 : 2 * j % 2 = 0 := by omega
    have e3 : 2 * j / 2 = j := by omega
    rw [e1, e2, e3]; ring
  · intro s hs hne
    have hs' : s < 2 * j := by have := mem_range.mp hs; omega
    simp only [mono, map_mul, map_pow, eval_X, h0, h1]
    rcases Nat.mod_two_eq_zero_or_one s with hm | hm
    · have : j - s / 2 - s % 2 ≠ 0 := by omega
      simp [zero_pow this]
    · simp [hm]
  · intro hs; exact absurd (mem_range.mpr (by omega)) hs

end Comon
