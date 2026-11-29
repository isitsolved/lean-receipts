import N00001Lean.Crossing
import N00001Lean.StirlingBounds

/-!
# Diagonal normalisation

`F t s = (s! s^(t-2s))^2 * G s (t-2s)`, where `G s e = ∑_{j<s} W s j e` and
`W s j e = (a s j * ((s-j)/s)^e)^2`, `a s j = (s-j)! S(s,s-j) / s!`.
At `t = h m - d` the two diagonal terms differ exactly by the factor `(1+1/m)^(-d)`.
-/

open Real Finset

namespace N00001

noncomputable def a (s j : ℕ) : ℝ :=
  ((s - j).factorial : ℝ) * (Nat.stirlingSecond s (s - j) : ℝ) / s.factorial

noncomputable def W (s j : ℕ) (e : ℝ) : ℝ :=
  (a s j * (((s - j : ℕ) : ℝ) / s) ^ e) ^ 2

noncomputable def G (s : ℕ) (e : ℝ) : ℝ := ∑ j ∈ range s, W s j e

/-- `h(m) = 2m + log(m+1)/log(1+1/m)`. -/
noncomputable def hfun (m : ℕ) : ℝ := 2 * m + Real.log (m + 1) / Real.log (1 + 1 / m)

theorem sum_Icc_reflect (s : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Icc 1 s, f k = ∑ j ∈ range s, f (s - j) := by
  refine Finset.sum_nbij' (fun k => s - k) (fun j => s - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro j hj; simp only [Finset.mem_range] at hj; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk
    congr 1; omega

theorem F_eq_G (t : ℝ) (s : ℕ) (hs : 1 ≤ s) :
    F t s = ((s.factorial : ℝ) * (s : ℝ) ^ (t - 2 * (s : ℝ))) ^ 2 * G s (t - 2 * (s : ℝ)) := by
  unfold F G
  rw [sum_Icc_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j < s := Finset.mem_range.mp hj
  unfold W a
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hk0 : (0 : ℝ) < ((s - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < s - j by omega)
  have hf : (s.factorial : ℝ) ≠ 0 := by positivity
  rw [Real.div_rpow hk0.le hs0.le]
  have hse : (s : ℝ) ^ (t - 2 * (s : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
  field_simp

/-- `b = 1 + 1/m` satisfies `b ^ (h m - 2m) = m + 1`. -/
theorem base_pow_E (m : ℕ) (hm : 1 ≤ m) :
    (1 + 1 / (m : ℝ)) ^ (hfun m - 2 * m) = m + 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : (1 : ℝ) < 1 + 1 / (m : ℝ) := by have := one_div_pos.mpr hm0; linarith
  have hL : Real.log (1 + 1 / (m : ℝ)) ≠ 0 := (Real.log_pos hb).ne'
  rw [Real.rpow_def_of_pos (by linarith)]
  have : Real.log (1 + 1 / (m : ℝ)) * (hfun m - 2 * m) = Real.log (m + 1) := by
    have e : hfun m - 2 * m = Real.log (m + 1) / Real.log (1 + 1 / (m : ℝ)) := by
      unfold hfun; ring
    rw [e]
    exact mul_div_cancel₀ _ hL
  rw [this, Real.exp_log (by linarith)]

/-- The exact comparison at `t = h m - d`, with `η = t - 2m`. -/
theorem diff_eq_G (m : ℕ) (hm : 1 ≤ m) (d : ℝ) :
    F (hfun m - d) (m + 1) - F (hfun m - d) m =
      ((m.factorial : ℝ) * (m : ℝ) ^ (hfun m - d - 2 * m)) ^ 2 *
        (((1 + 1 / (m : ℝ)) ^ (-d)) ^ 2 * G (m + 1) (hfun m - d - 2 * m - 2)
          - G m (hfun m - d - 2 * m)) := by
  set η := hfun m - d - 2 * m with hη
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set b : ℝ := 1 + 1 / (m : ℝ) with hbdef
  have hb0 : 0 < b := by have := one_div_pos.mpr hm0; linarith
  have hbm : (m : ℝ) + 1 = m * b := by rw [hbdef]; field_simp
  have hbE := base_pow_E m hm
  rw [← hbdef] at hbE
  rw [F_eq_G _ (m + 1) (by omega), F_eq_G _ m hm]
  have e1 : hfun m - d - 2 * (((m + 1 : ℕ) : ℝ)) = η - 2 := by rw [hη]; push_cast; ring
  have e2 : hfun m - d - 2 * (m : ℝ) = η := by rw [hη]
  rw [e1, e2]
  -- the diagonal of row m+1
  have hdiag : ((m + 1).factorial : ℝ) * (((m + 1 : ℕ) : ℝ)) ^ (η - 2)
      = (m.factorial : ℝ) * (m : ℝ) ^ η * b ^ (-d) := by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast, Real.rpow_sub hm1, Real.rpow_two, hbm, Real.mul_rpow hm0.le hb0.le,
      Real.rpow_neg hb0.le]
    have hbη : b ^ η = b ^ (hfun m - 2 * m) / b ^ d := by
      rw [← Real.rpow_sub hb0]; congr 1; rw [hη]; ring
    rw [hbη, hbE, Nat.factorial_succ]
    have hbd : b ^ d ≠ 0 := (Real.rpow_pos_of_pos hb0 d).ne'
    have hmη : (m : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos hm0 η).ne'
    push_cast
    rw [hbm]
    field_simp
  rw [hdiag]
  ring

end N00001
