import Solution.Congr

/-!
# Main theorem: the seven congruences of Lin and Liu

For every `n`, and each `(a, b, k)` in
`{(10,2,2), (10,6,2), (14,2,2), (14,10,2), (14,12,2), (8,6,3), (8,7,4)}`,
`2^k ∣ σmex₂ᵒ(a n + b)`, where `sigmaMexTwoOdd` is defined from partitions in
`Solution.Defs`. The theorem has no hypotheses: the three classical identities it uses (two
identities of Gauss and Jacobi's identity for `(q;q)_∞³`) are proved in `Solution.Jacobi`.
-/

open PowerSeries

namespace Solution

theorem DivBy.two_mul8 {S : ℤ⟦X⟧} (h : DivBy 4 S) : DivBy 8 (2 * S) := by
  rw [two_eq_C]; exact h.Cmul' 2 8 (by norm_num)

theorem DivBy.two_mul16 {S : ℤ⟦X⟧} (h : DivBy 8 S) : DivBy 16 (2 * S) := by
  rw [two_eq_C]; exact h.Cmul' 2 16 (by norm_num)


section


/-- `σmex₂ᵒ(2m) ≡ [q^m] F(q²) (mod 4)`. -/
theorem sigma_two_mul_mod4 (m : ℕ) (hm : coeff m (e2 F) = 0) : 4 ∣ sigmaMexTwoOdd (2 * m) := by
  have h := evG_mod4 m
  rw [map_sub, coeff_ev, coeff_Gser, hm, sub_zero] at h
  exact_mod_cast h

theorem sigma_four_mul_add_two (k : ℕ) : 4 ∣ sigmaMexTwoOdd (4 * k + 2) := by
  have := sigma_two_mul_mod4 (2 * k + 1) (coeff_e2_odd F k)
  rwa [show 2 * (2 * k + 1) = 4 * k + 2 by ring] at this

/-- `σmex₂ᵒ(4k) ≡ [q^k] (q;q)_∞ (mod 4)`, for every `k`. -/
theorem sigma_four_mul_congr (k : ℕ) :
    (4 : ℤ) ∣ (sigmaMexTwoOdd (4 * k) : ℤ) - coeff k F := by
  have h := evG_mod4 (2 * k)
  rwa [map_sub, coeff_ev, coeff_Gser, coeff_e2_two_mul,
    show 2 * (2 * k) = 4 * k by ring] at h

theorem sigma_four_mul (k : ℕ) (hk : coeff k F = 0) : 4 ∣ sigmaMexTwoOdd (4 * k) := by
  have h := sigma_four_mul_congr k
  rw [hk, sub_zero] at h
  exact_mod_cast h

/-- `σmex₂ᵒ(8n+6) ≡ 0 (mod 8)`. -/
theorem sigma_8n6 (n : ℕ) : 8 ∣ sigmaMexTwoOdd (8 * n + 6) := by
  have hE : od (od (ev Gser)) = e2 phi * od (od D) + 2 * (e2 (e2 psi) * ev (od D)) := by
    rw [ev_Gser, mul_comm, od_e2_mul, od_mul, ev_phi, od_phi]; ring
  have hdiv : DivBy 8 (od (od (ev Gser))) := by
    rw [hE]
    exact (od_od_D_mod8.mul_left _).add ((od_D_mod4.ev'.mul_left _).two_mul8)
  have h := hdiv n
  rw [coeff_od_od_ev, coeff_Gser] at h
  exact_mod_cast h

/-- `σmex₂ᵒ(8n+7) ≡ 0 (mod 16)`. -/
theorem sigma_8n7 (n : ℕ) : 16 ∣ sigmaMexTwoOdd (8 * n + 7) := by
  have hO : od (od (od Gser)) = 2 * (psi * od (od D)) := by
    rw [od_Gser, show D * (2 * e2 (e2 psi)) = C 2 * (e2 (e2 psi) * D) by rw [two_eq_C]; ring,
      od_C_mul, od_C_mul, od_e2_mul, od_e2_mul, two_eq_C]
  have hdiv : DivBy 16 (od (od (od Gser))) := by
    rw [hO]; exact (od_od_D_mod8.mul_left _).two_mul16
  have h := hdiv n
  rw [coeff_od_od_od, coeff_Gser] at h
  exact_mod_cast h

/-- **Main theorem** (Conjecture 1.1 of arXiv:2612.27984, due to Lin and Liu). -/
theorem lin_liu_congruences (n : ℕ) :
    4 ∣ sigmaMexTwoOdd (10 * n + 2) ∧ 4 ∣ sigmaMexTwoOdd (10 * n + 6) ∧
    4 ∣ sigmaMexTwoOdd (14 * n + 2) ∧ 4 ∣ sigmaMexTwoOdd (14 * n + 10) ∧
    4 ∣ sigmaMexTwoOdd (14 * n + 12) ∧ 8 ∣ sigmaMexTwoOdd (8 * n + 6) ∧
    16 ∣ sigmaMexTwoOdd (8 * n + 7) := by
  have A := sigma_four_mul_add_two
  have B := sigma_four_mul
  have Z := coeff_F_eq_zero
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨?_, ?_, ?_, ?_, ?_, sigma_8n6 _, sigma_8n7 _⟩
    · have := A (5 * t); rwa [show 4 * (5 * t) + 2 = 10 * (2 * t) + 2 by ring] at this
    · have := A (5 * t + 1); rwa [show 4 * (5 * t + 1) + 2 = 10 * (2 * t) + 6 by ring] at this
    · have := A (7 * t); rwa [show 4 * (7 * t) + 2 = 14 * (2 * t) + 2 by ring] at this
    · have := A (7 * t + 2); rwa [show 4 * (7 * t + 2) + 2 = 14 * (2 * t) + 10 by ring] at this
    · have := B (7 * t + 3) (Z _ (by omega))
      rwa [show 4 * (7 * t + 3) = 14 * (2 * t) + 12 by ring] at this
  · refine ⟨?_, ?_, ?_, ?_, ?_, sigma_8n6 _, sigma_8n7 _⟩
    · have := B (5 * t + 3) (Z _ (by omega))
      rwa [show 4 * (5 * t + 3) = 10 * (2 * t + 1) + 2 by ring] at this
    · have := B (5 * t + 4) (Z _ (by omega))
      rwa [show 4 * (5 * t + 4) = 10 * (2 * t + 1) + 6 by ring] at this
    · have := B (7 * t + 4) (Z _ (by omega))
      rwa [show 4 * (7 * t + 4) = 14 * (2 * t + 1) + 2 by ring] at this
    · have := B (7 * t + 6) (Z _ (by omega))
      rwa [show 4 * (7 * t + 6) = 14 * (2 * t + 1) + 10 by ring] at this
    · have := A (7 * t + 6); rwa [show 4 * (7 * t + 6) + 2 = 14 * (2 * t + 1) + 12 by ring] at this

end

/-- The main theorem in the form of Conjecture 1.1: for each listed `(a, b, k)` and every
`n`, `2^k ∣ σmex₂ᵒ(a n + b)`. -/
theorem conjecture_1_1 :
    ∀ a b k : ℕ, (a, b, k) ∈ ({(10, 2, 2), (10, 6, 2), (14, 2, 2), (14, 10, 2), (14, 12, 2),
      (8, 6, 3), (8, 7, 4)} : Finset (ℕ × ℕ × ℕ)) →
      ∀ n, 2 ^ k ∣ sigmaMexTwoOdd (a * n + b) := by
  intro a b k h n
  have M := lin_liu_congruences n
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact M.1
  · exact M.2.1
  · exact M.2.2.1
  · exact M.2.2.2.1
  · exact M.2.2.2.2.1
  · exact M.2.2.2.2.2.1
  · exact M.2.2.2.2.2.2

end Solution
