/-
Corollaries of the two window rules for gaps between consecutive powers (the r = 7 rule of iis:2611.00430 gives the
same for consecutive squares with Ω(n) + Ω(n+2) ≤ 7):
  * `corollary_cubes` (from `Rule6`): for every k ≥ 1 there is an odd n with k³ < n < n + 2 < (k+1)³ and
    Ω(n) + Ω(n+2) ≤ 6;
  * `corollary_fifth` (from `Rule5`): for every k ≥ 1 there is an odd n with k⁵ < n < n + 2 < (k+1)⁵ and
    Ω(n) + Ω(n+2) ≤ 5.
For k ≥ 2 the window W_θ(k³) resp. W_θ(k⁵) lies inside the gap; k = 1 is n = 3 (Ω(3) + Ω(5) = 2).
-/
import Mathlib
import TwinTheta.ThetaWindow

namespace TwinTheta
open ArithmeticFunction
open scoped ArithmeticFunction.Omega

lemma omega_three_five : Ω 3 + Ω (3 + 2) = 2 := by
  rw [show (3 : ℕ) + 2 = 5 by norm_num, cardFactors_apply_prime (by norm_num),
    cardFactors_apply_prime (by norm_num)]

/-- From Theorem 1: an almost-twin pair with Ω(n) + Ω(n+2) ≤ 6 between any two consecutive cubes. -/
theorem corollary_cubes (h : Rule6) (k : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, Odd n ∧ k ^ 3 < n ∧ n + 2 < (k + 1) ^ 3 ∧ Ω n + Ω (n + 2) ≤ 6 := by
  rcases Nat.eq_or_lt_of_le hk with hk1 | hk2
  · subst hk1
    refine ⟨3, by decide, by norm_num, by norm_num, ?_⟩
    rw [omega_three_five]
    norm_num
  · have hk8 : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk2 3
    obtain ⟨n, ⟨h1, h2⟩, hodd, hΩ⟩ := h (k ^ 3) (by norm_num at hk8; omega)
    -- (n − k³)^5 ≤ (k³)³ = k⁹ < k¹⁰ = (k²)^5, so n − k³ < k²
    have hlt : (k ^ 3) ^ 3 < (k ^ 2) ^ 5 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_lt_pow_right (by omega) (by norm_num)
    have ht := sub_lt_of_pow h2 hlt
    have hexp : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
    refine ⟨n, hodd, h1, ?_, hΩ⟩
    rw [hexp]
    omega

/-- From Theorem 2: an almost-twin pair with Ω(n) + Ω(n+2) ≤ 5 between any two consecutive fifth powers. -/
theorem corollary_fifth (h : Rule5) (k : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, Odd n ∧ k ^ 5 < n ∧ n + 2 < (k + 1) ^ 5 ∧ Ω n + Ω (n + 2) ≤ 5 := by
  rcases Nat.eq_or_lt_of_le hk with hk1 | hk2
  · subst hk1
    refine ⟨3, by decide, by norm_num, by norm_num, ?_⟩
    rw [omega_three_five]
    norm_num
  · have hk32 : 2 ^ 5 ≤ k ^ 5 := Nat.pow_le_pow_left hk2 5
    obtain ⟨n, ⟨h1, h2⟩, hodd, hΩ⟩ := h (k ^ 5) (by norm_num at hk32; omega)
    -- (n − k⁵)^5 ≤ (k⁵)⁴ = (k⁴)^5 < (k⁴ + 1)^5, so n − k⁵ ≤ k⁴
    have hlt : (k ^ 5) ^ 4 < (k ^ 4 + 1) ^ 5 := by
      have e : (k ^ 5) ^ 4 = (k ^ 4) ^ 5 := by rw [← pow_mul, ← pow_mul]
      rw [e]
      exact Nat.pow_lt_pow_left (by omega) (by norm_num)
    have ht := sub_lt_of_pow h2 hlt
    have hexp : (k + 1) ^ 5 = k ^ 5 + 5 * k ^ 4 + 10 * k ^ 3 + 10 * k ^ 2 + 5 * k + 1 := by ring
    refine ⟨n, hodd, h1, ?_, hΩ⟩
    rw [hexp]
    omega

end TwinTheta
