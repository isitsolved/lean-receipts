import Mathlib

/-!
# Two-sided bounds for `S(u + j, u)` (deficit `j`)

`Q u j = S(u+j, u)`, the Stirling number with deficit `j`.
* upper: `Q u j * j! ≤ (n(n-1)/2)^j` with `n = u + j`;
* lower: `Q u j * j! ≥ (u(u+1)/2)^j`;
* surjection bound: `k! S(s,k) ≤ k^s`.
-/

open Finset

namespace N00001

/-- Deficit-indexed Stirling number: `Q u j = S(u+j, u)`. -/
def Q (u j : ℕ) : ℕ := Nat.stirlingSecond (u + j) u

theorem Q_zero_right (u : ℕ) : Q u 0 = 1 := by
  simp [Q, Nat.stirlingSecond_self]

theorem Q_zero_left (j : ℕ) (hj : 1 ≤ j) : Q 0 j = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [Q]

/-- `Q (u+1) (j+1) = (u+1) Q (u+1) j + Q u (j+1)`. -/
theorem Q_succ (u j : ℕ) : Q (u + 1) (j + 1) = (u + 1) * Q (u + 1) j + Q u (j + 1) := by
  unfold Q
  have h : u + 1 + (j + 1) = (u + j + 1) + 1 := by ring
  rw [h, Nat.stirlingSecond_succ_succ]
  congr 2; ring_nf

/-- `x^j + j y x^(j-1) ≤ (x+y)^j`, stated as `x^(j+1) + (j+1) y x^j ≤ (x+y)^(j+1)`. -/
theorem bern_up (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ j : ℕ, x ^ (j + 1) + (j + 1) * y * x ^ j ≤ (x + y) ^ (j + 1)
  | 0 => by simp
  | j + 1 => by
    have ih := bern_up x y hx hy j
    have hxj : 0 ≤ x ^ j := pow_nonneg hx j
    have hxy : x ^ (j + 1) ≤ (x + y) ^ (j + 1) := pow_le_pow_left₀ hx (by linarith) _
    push_cast
    calc x ^ (j + 1 + 1) + (j + 1 + 1) * y * x ^ (j + 1)
        = x * (x ^ (j + 1) + (j + 1) * y * x ^ j) + y * x ^ (j + 1) := by ring
      _ ≤ x * (x + y) ^ (j + 1) + y * (x + y) ^ (j + 1) := by
          gcongr
      _ = (x + y) ^ (j + 1 + 1) := by ring

/-- `X^(j+1) ≤ Y^(j+1) + (j+1)(X-Y) X^j` for `0 ≤ Y ≤ X`. -/
theorem bern_down (X Y : ℝ) (hY : 0 ≤ Y) (hXY : Y ≤ X) :
    ∀ j : ℕ, X ^ (j + 1) ≤ Y ^ (j + 1) + (j + 1) * (X - Y) * X ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := bern_down X Y hY hXY j
    have hX : 0 ≤ X := le_trans hY hXY
    have hYX : Y ^ (j + 1) ≤ X ^ (j + 1) := pow_le_pow_left₀ hY hXY _
    push_cast
    calc X ^ (j + 1 + 1) = X * X ^ (j + 1) := by ring
      _ ≤ X * (Y ^ (j + 1) + (j + 1) * (X - Y) * X ^ j) := by gcongr
      _ = Y * Y ^ (j + 1) + (X - Y) * Y ^ (j + 1) + (j + 1) * (X - Y) * X ^ (j + 1) := by ring
      _ ≤ Y * Y ^ (j + 1) + (X - Y) * X ^ (j + 1) + (j + 1) * (X - Y) * X ^ (j + 1) := by
          gcongr
      _ = Y ^ (j + 1 + 1) + (j + 1 + 1) * (X - Y) * X ^ (j + 1) := by ring

/-- Upper bound: `Q u j * j! ≤ (n(n-1)/2)^j`, `n = u + j`. -/
theorem Q_upper : ∀ u j : ℕ,
    (Q u j : ℝ) * j.factorial ≤ (((u + j : ℕ) : ℝ) * ((u + j : ℕ) - 1) / 2) ^ j
  | u, 0 => by simp [Q_zero_right]
  | 0, j + 1 => by
    rw [Q_zero_left _ (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    apply pow_nonneg
    have : (1 : ℝ) ≤ ((0 + (j + 1) : ℕ) : ℝ) := by push_cast; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
    have : (0 : ℝ) ≤ ((0 + (j + 1) : ℕ) : ℝ) - 1 := by linarith
    positivity
  | u + 1, j + 1 => by
    have ih1 := Q_upper (u + 1) j
    have ih2 := Q_upper u (j + 1)
    rw [Q_succ]
    set g : ℝ := ((u + 1 + j : ℕ) : ℝ) * ((u + 1 + j : ℕ) - 1) / 2 with hg
    have hg2 : ((u + (j + 1) : ℕ) : ℝ) * ((u + (j + 1) : ℕ) - 1) / 2 = g := by
      rw [hg]; congr 2 <;> push_cast <;> ring
    rw [hg2] at ih2
    have hg3 : ((u + 1 + (j + 1) : ℕ) : ℝ) * ((u + 1 + (j + 1) : ℕ) - 1) / 2
        = g + ((u + 1 + j : ℕ) : ℝ) := by
      rw [hg]; push_cast; ring
    rw [hg3]
    have hg0 : 0 ≤ g := by
      rw [hg]
      have : (1 : ℝ) ≤ ((u + 1 + j : ℕ) : ℝ) := by push_cast; linarith [(u.cast_nonneg : (0:ℝ) ≤ u), (j.cast_nonneg : (0:ℝ) ≤ j)]
      have : (0 : ℝ) ≤ ((u + 1 + j : ℕ) : ℝ) - 1 := by linarith
      positivity
    have hb := bern_up g ((u + 1 + j : ℕ) : ℝ) hg0 (Nat.cast_nonneg _) j
    have hj : ((j + 1).factorial : ℝ) = (j + 1) * j.factorial := by
      push_cast [Nat.factorial_succ]; ring
    push_cast at ih1 ih2 hb ⊢
    rw [hj]
    have hu : (u : ℝ) + 1 ≤ (u : ℝ) + 1 + j := by linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
    have hgj : 0 ≤ g ^ j := pow_nonneg hg0 j
    have hQ : (0 : ℝ) ≤ (Q (u + 1) j : ℝ) * j.factorial := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ih1 (show (0:ℝ) ≤ (u + 1) * (j + 1) by positivity),
      mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ (j + 1) * g ^ j by positivity)]

/-- Lower bound: `Q u j * j! ≥ (u(u+1)/2)^j`. -/
theorem Q_lower : ∀ u j : ℕ, ((u : ℝ) * (u + 1) / 2) ^ j ≤ (Q u j : ℝ) * j.factorial
  | u, 0 => by simp [Q_zero_right]
  | 0, j + 1 => by simp; positivity
  | u + 1, j + 1 => by
    have ih1 := Q_lower (u + 1) j
    have ih2 := Q_lower u (j + 1)
    rw [Q_succ]
    set X : ℝ := ((u + 1 : ℕ) : ℝ) * ((u + 1 : ℕ) + 1) / 2 with hX
    set Y : ℝ := (u : ℝ) * (u + 1) / 2 with hY
    have hY0 : 0 ≤ Y := by positivity
    have hXY : X - Y = (u : ℝ) + 1 := by rw [hX, hY]; push_cast; ring
    have hb := bern_down X Y hY0 (by linarith) j
    have hj : ((j + 1).factorial : ℝ) = (j + 1) * j.factorial := by
      push_cast [Nat.factorial_succ]; ring
    push_cast at ih1 ih2 hb ⊢
    rw [hj]
    rw [hXY] at hb
    have hQ : (0 : ℝ) ≤ (Q (u + 1) j : ℝ) * j.factorial := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ih1 (show (0:ℝ) ≤ (u + 1) * (j + 1) by positivity)]

/-- Surjection bound: `k! S(s,k) ≤ k^s`. -/
theorem fact_mul_stirling_le (s k : ℕ) : k.factorial * Nat.stirlingSecond s k ≤ k ^ s := by
  rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k s]
  rcases Nat.lt_or_ge s k with h | h
  · rw [Nat.stirlingSecond_eq_zero_of_lt h]; simp
  · have hmem : k ∈ range (s + 1) := Finset.mem_range.mpr (by omega)
    calc k.factorial * Nat.stirlingSecond s k
        = Nat.stirlingSecond s k * k.descFactorial k := by
          rw [Nat.descFactorial_self]; ring
      _ ≤ ∑ j ∈ range (s + 1), Nat.stirlingSecond s j * k.descFactorial j :=
          Finset.single_le_sum (f := fun j => Nat.stirlingSecond s j * k.descFactorial j)
            (fun _ _ => Nat.zero_le _) hmem

end N00001
