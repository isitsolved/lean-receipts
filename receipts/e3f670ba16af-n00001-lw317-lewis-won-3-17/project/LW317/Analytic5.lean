import LW317.Analytic4

/-!
# Rows `m ≥ 128`: `F_t(m+1) < F_t(m)` at `t = h(m-1)`
-/

open Real Finset

namespace LW317

open N00001

theorem W_self_zero (m : ℕ) (hm : 1 ≤ m) (e : ℝ) : W m m e = 0 := by
  unfold W a
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [Nat.stirlingSecond_succ_zero]

theorem G_ge_one (m : ℕ) (hm : 1 ≤ m) (e : ℝ) : 1 ≤ G m e := by
  unfold G
  have h0 : W m 0 e = 1 := W_zero m e hm
  have : W m 0 e ≤ ∑ j ∈ range m, W m j e :=
    Finset.single_le_sum (f := fun j => W m j e) (fun j _ => by unfold W; positivity)
      (Finset.mem_range.mpr (by omega))
  linarith

/-- `G(m+1, η-2) - G(m, η) ≤ (2/m)(4 + (4/3)η/m) S₂`. -/
theorem delta_le (m : ℕ) (hm : 128 ≤ m) :
    G (m + 1) (eta m - 2) - G m (eta m) ≤
      (2 / (m : ℝ)) * (4 + (4 / 3) * eta m / m) *
        ∑ j ∈ range (m + 1), (j : ℝ) ^ 2 * W (m + 1) j (eta m - 2) := by
  have hm' : (128 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have heta : 2 ≤ eta m := eta_nonneg m hm
  set K := (2 / (m : ℝ)) * (4 + (4 / 3) * eta m / m) with hK
  have hK0 : 0 ≤ K := by positivity
  have hGm : G m (eta m) = ∑ j ∈ range (m + 1), W m j (eta m) := by
    unfold G; rw [Finset.sum_range_succ, W_self_zero m (by omega), add_zero]
  rw [hGm]
  unfold G
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hW0 : 0 ≤ W (m + 1) j (eta m - 2) := by unfold W; positivity
  have hW0' : 0 ≤ W m j (eta m) := by unfold W; positivity
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [W_zero _ _ (by omega), W_zero _ _ (by omega)]; simp
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  by_cases hR1 : 4 * j ≤ m
  · have h := W_diff_le m j (by omega) hj1 hR1 (eta m) (by linarith)
    have hc : 2 * ((8 / 3) * (j : ℝ) ^ 2 / m + (4 / 3) * eta m * j / (m : ℝ) ^ 2 + (4 / 3) * j / m) ≤
        K * (j : ℝ) ^ 2 := by
      rw [hK]
      have t1 : (4 / 3) * eta m * j / (m : ℝ) ^ 2 ≤ (4 / 3) * eta m * (j : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hjj (by positivity)
      have t2 : (4 / 3) * (j : ℝ) / m ≤ (4 / 3) * (j : ℝ) ^ 2 / m := by
        apply div_le_div_of_nonneg_right _ hm0.le; linarith
      have e : (2 / (m : ℝ)) * (4 + (4 / 3) * eta m / m) * (j : ℝ) ^ 2 =
          2 * ((8 / 3) * (j : ℝ) ^ 2 / m + (4 / 3) * eta m * (j : ℝ) ^ 2 / (m : ℝ) ^ 2 + (4 / 3) * (j : ℝ) ^ 2 / m) := by
        field_simp; ring
      rw [e]; linarith
    calc W (m + 1) j (eta m - 2) - W m j (eta m)
        ≤ 2 * ((8 / 3) * (j : ℝ) ^ 2 / m + (4 / 3) * eta m * j / (m : ℝ) ^ 2 + (4 / 3) * j / m) *
            W (m + 1) j (eta m - 2) := h
      _ ≤ K * (j : ℝ) ^ 2 * W (m + 1) j (eta m - 2) := mul_le_mul_of_nonneg_right hc hW0
      _ = K * ((j : ℝ) ^ 2 * W (m + 1) j (eta m - 2)) := by ring
  · push_neg at hR1
    have hjm : (m : ℝ) < 4 * j := by exact_mod_cast hR1
    have hKj : 1 ≤ K * (j : ℝ) ^ 2 := by
      rw [hK]
      have h8 : (8 : ℝ) / m * (j : ℝ) ^ 2 ≤ (2 / (m : ℝ)) * (4 + (4 / 3) * eta m / m) * (j : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (0 : ℝ) ≤ (4 / 3) * eta m / m := by positivity
        rw [show (8 : ℝ) / m = (2 / (m : ℝ)) * 4 by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have : 1 ≤ (8 : ℝ) / m * (j : ℝ) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm0]; nlinarith
      linarith
    calc W (m + 1) j (eta m - 2) - W m j (eta m) ≤ W (m + 1) j (eta m - 2) := by linarith
      _ ≤ K * (j : ℝ) ^ 2 * W (m + 1) j (eta m - 2) := by nlinarith
      _ = K * ((j : ℝ) ^ 2 * W (m + 1) j (eta m - 2)) := by ring

/-- **Rows `m ≥ 128`.** At `t = h(m-1)` the block `m` beats the block `m+1`. -/
theorem large_rows (m : ℕ) (hm : 128 ≤ m) :
    F (hfun (m - 1)) (m + 1) < F (hfun (m - 1)) m := by
  have hm' : (128 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set d := hfun m - hfun (m - 1) with hd
  have hdiff := diff_eq_G m (by omega) d
  have ht : hfun m - d = hfun (m - 1) := by rw [hd]; ring
  have hη : hfun m - d - 2 * m = eta m := by rw [ht]; exact hfun_pred m (by omega)
  rw [ht] at hdiff
  rw [show hfun (m - 1) - 2 * (m : ℝ) = eta m by rw [← ht]; exact hη] at hdiff
  set ρ := (1 + 1 / (m : ℝ)) ^ (-d) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  have hG1 := G_ge_one m (by omega) (eta m)
  have hδ := delta_le m hm
  have hS := S2_le m hm
  have heta : 2 ≤ eta m := eta_nonneg m hm
  have hR := rho_inv_lower m hm
  rw [← hd] at hR
  change (2 / (m : ℝ)) * (8 / 3 + eta m / m) ≤ (ρ ^ 2)⁻¹ - 1 at hR
  have hKS : (2 / (m : ℝ)) * (4 + (4 / 3) * eta m / m) *
      ∑ j ∈ range (m + 1), (j : ℝ) ^ 2 * W (m + 1) j (eta m - 2) <
      (2 / (m : ℝ)) * (8 / 3 + eta m / m) := by
    have hK0 : 0 < (2 / (m : ℝ)) * (4 + (4 / 3) * eta m / m) := by positivity
    calc (2 / (m : ℝ)) * (4 + (4 / 3) * eta m / m) *
          ∑ j ∈ range (m + 1), (j : ℝ) ^ 2 * W (m + 1) j (eta m - 2)
        ≤ (2 / (m : ℝ)) * (4 + (4 / 3) * eta m / m) * (3 / 5) := mul_le_mul_of_nonneg_left hS hK0.le
      _ < (2 / (m : ℝ)) * (8 / 3 + eta m / m) := by
          have : (0 : ℝ) ≤ eta m / m := by positivity
          have e : (2 / (m : ℝ)) * (4 + (4 / 3) * eta m / m) * (3 / 5) =
              (2 / (m : ℝ)) * (12 / 5 + (4 / 5) * (eta m / m)) := by ring
          rw [e]
          apply mul_lt_mul_of_pos_left _ (by positivity)
          linarith
  have hlt : G (m + 1) (eta m - 2) < (ρ ^ 2)⁻¹ * G m (eta m) := by
    have h1 : 0 ≤ (ρ ^ 2)⁻¹ - 1 := by
      have : (0 : ℝ) ≤ (2 / (m : ℝ)) * (8 / 3 + eta m / m) := by positivity
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hG1 h1]
  have hneg : ρ ^ 2 * G (m + 1) (eta m - 2) - G m (eta m) < 0 := by
    have hρ2 : 0 < ρ ^ 2 := by positivity
    have := mul_lt_mul_of_pos_left hlt hρ2
    rw [← mul_assoc, mul_inv_cancel₀ hρ2.ne', one_mul] at this
    linarith
  have hpre : 0 < ((m.factorial : ℝ) * (m : ℝ) ^ (eta m)) ^ 2 := by positivity
  have : F (hfun (m - 1)) (m + 1) - F (hfun (m - 1)) m < 0 := by
    rw [hdiff]; exact mul_neg_of_pos_of_neg hpre hneg
  linarith

end LW317
