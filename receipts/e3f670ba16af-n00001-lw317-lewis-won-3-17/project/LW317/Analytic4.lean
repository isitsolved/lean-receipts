import LW317.Analytic3

/-!
# Rows `m ≥ 128`: `S₂ ≤ 3/5` and the sign of `F_t(m+1) - F_t(m)` at `t = h(m-1)`
-/

open Real Finset

namespace LW317

open N00001

theorem nat_sq_two_pow (j : ℕ) (hj : 3 ≤ j) : j ^ 2 * 2 ^ j ≤ 2 * j.factorial ^ 2 := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h1 : (n + 1) ^ 2 * 2 ≤ n ^ 2 * (n + 1) ^ 2 := by
      have : 2 ≤ n ^ 2 := by nlinarith
      nlinarith
    calc (n + 1) ^ 2 * (2 ^ n * 2) = 2 ^ n * ((n + 1) ^ 2 * 2) := by ring
      _ ≤ 2 ^ n * (n ^ 2 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = (n ^ 2 * 2 ^ n) * (n + 1) ^ 2 := by ring
      _ ≤ (2 * n.factorial ^ 2) * (n + 1) ^ 2 := Nat.mul_le_mul_right _ ih
      _ = 2 * ((n + 1) * n.factorial) ^ 2 := by ring

/-- The dominating sequence for `j² W(m+1, j, η-2)` (plus a uniform `1/(100(m+1))`). -/
noncomputable def A (j : ℕ) : ℝ :=
  (if j = 1 then 0.33 else 0) + (if j = 2 then 0.12 else 0) + (if 3 ≤ j then 2 * 0.315 ^ j else 0)

theorem A_nonneg (j : ℕ) : 0 ≤ A j := by
  unfold A; split_ifs <;> positivity

theorem ratio_le_exp (m j : ℕ) (hj : 4 * j ≤ m) (hm : 1 ≤ m) :
    ((m : ℝ) + 1) / ((m : ℝ) + 1 - j) ≤ Real.exp ((4 / 3) * j / m) := by
  have hjr : 4 * (j : ℝ) ≤ m := by exact_mod_cast hj
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : (0 : ℝ) < (m : ℝ) + 1 - j := by linarith
  have e1 : ((m : ℝ) + 1) / ((m : ℝ) + 1 - j) = 1 + j / ((m : ℝ) + 1 - j) := by field_simp; ring
  rw [e1]; apply one_add_le_exp_of
  rw [div_le_div_iff₀ hp hm0]; nlinarith

set_option maxHeartbeats 1000000 in
-- several numeric cases
theorem term_bound (m j : ℕ) (hm : 128 ≤ m) (hj : j < m + 1) :
    (j : ℝ) ^ 2 * W (m + 1) j (eta m - 2) ≤ A j + 1 / (100 * ((m : ℝ) + 1)) := by
  have hm' : (128 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hT : 0 < 1 / (100 * ((m : ℝ) + 1)) := by positivity
  have hW0 : 0 ≤ W (m + 1) j (eta m - 2) := by unfold W; positivity
  have hA := A_nonneg j
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    linarith
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  by_cases hR1 : 4 * j ≤ m
  · -- region 1
    have hU := U_le m j hm hj1 (by omega)
    have hrat := ratio_le_exp m j hR1 (by omega)
    have hp : (0 : ℝ) < (m : ℝ) + 1 - j := by
      have : 4 * (j : ℝ) ≤ m := by exact_mod_cast hR1
      linarith
    have hb : Real.exp (1 / 8) * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1 - j)) ≤
        Real.exp (1 / 8) / 2 * Real.exp ((4 / 3) * j / m) := by
      have e : Real.exp (1 / 8) * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1 - j)) =
          Real.exp (1 / 8) / 2 * (((m : ℝ) + 1) / ((m : ℝ) + 1 - j)) := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left hrat (by positivity)
    have hW1 : W (m + 1) j (eta m - 2) ≤
        (1 / (j.factorial : ℝ)) ^ 2 * (Real.exp (1 / 4) / 4) ^ j * Real.exp ((8 / 3) * (j : ℝ) ^ 2 / m) := by
      refine hU.trans ?_
      have hb0 : 0 ≤ Real.exp (1 / 8) * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1 - j)) := by positivity
      have h2 := pow_le_pow_left₀ hb0 hb j
      calc ((1 / (j.factorial : ℝ)) * (Real.exp (1 / 8) * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1 - j))) ^ j) ^ 2
          ≤ ((1 / (j.factorial : ℝ)) * (Real.exp (1 / 8) / 2 * Real.exp ((4 / 3) * j / m)) ^ j) ^ 2 := by
            apply pow_le_pow_left₀ (by positivity)
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 / (j.factorial : ℝ)) ^ 2 * (Real.exp (1 / 4) / 4) ^ j * Real.exp ((8 / 3) * (j : ℝ) ^ 2 / m) := by
            have e1 : (Real.exp (1 / 8)) ^ 2 = Real.exp (1 / 4) := by
              rw [← Real.exp_natCast_mul]; norm_num
            have e2 : (Real.exp ((4 / 3) * j / m)) ^ j = Real.exp ((4 / 3) * (j : ℝ) ^ 2 / m) := by
              rw [← Real.exp_natCast_mul]; ring_nf
            have e3 : (Real.exp ((4 / 3) * (j : ℝ) ^ 2 / m)) ^ 2 = Real.exp ((8 / 3) * (j : ℝ) ^ 2 / m) := by
              rw [← Real.exp_natCast_mul]; ring_nf
            have e4' : ((Real.exp (1 / 8) / 2) ^ j) ^ 2 = (Real.exp (1 / 4) / 4) ^ j := by
              rw [← pow_mul, mul_comm j 2, pow_mul, div_pow, e1]; norm_num
            rw [mul_pow, mul_pow, e2, mul_pow, e3, e4']; ring
    have h4 := e4
    have hx0 : 0 ≤ Real.exp (1 / 4) / 4 := by positivity
    have hx : Real.exp (1 / 4) / 4 ≤ 0.321025 := by linarith
    rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | h3
    · have hA1 : A 1 = 0.33 := by unfold A; norm_num
      rw [hA1]
      have hexp : Real.exp ((8 / 3) * ((1 : ℕ) : ℝ) ^ 2 / m) ≤ 1.0211 := by
        refine le_trans (Real.exp_le_exp.mpr ?_) e48
        rw [div_le_div_iff₀ hm0 (by norm_num)]; push_cast; nlinarith
      have := hW1
      simp only [Nat.factorial_one, Nat.cast_one, div_one, one_pow, one_mul, pow_one] at this
      push_cast at hexp this ⊢
      nlinarith [mul_le_mul hx hexp (Real.exp_pos _).le (by norm_num)]
    · have hA2 : A 2 = 0.12 := by unfold A; norm_num
      rw [hA2]
      have hexp : Real.exp ((8 / 3) * ((2 : ℕ) : ℝ) ^ 2 / m) ≤ 1.087 := by
        refine le_trans (Real.exp_le_exp.mpr ?_) e12
        rw [div_le_div_iff₀ hm0 (by norm_num)]; push_cast; nlinarith
      have := hW1
      simp only [show Nat.factorial 2 = 2 by rfl] at this
      push_cast at hexp this ⊢
      have hx2 : (Real.exp (1 / 4) / 4) ^ 2 ≤ 0.321025 ^ 2 := pow_le_pow_left₀ hx0 hx 2
      have := mul_le_mul hx2 hexp (Real.exp_pos _).le (by norm_num)
      nlinarith
    · have hA3 : A j = 2 * 0.315 ^ j := by
        unfold A; rw [if_neg (by omega), if_neg (by omega), if_pos h3]; ring
      rw [hA3]
      have hR1r : 4 * (j : ℝ) ≤ m := by exact_mod_cast hR1
      have hexp : Real.exp ((8 / 3) * (j : ℝ) ^ 2 / m) ≤ Real.exp (2 / 3) ^ j := by
        rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ hm0]; nlinarith
      have h23 : Real.exp (2 / 3) ≤ 1.087 ^ 8 := by
        have : Real.exp (2 / 3) = Real.exp (1 / 12) ^ 8 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [this]; exact pow_le_pow_left₀ (Real.exp_pos _).le e12 8
      have hy : Real.exp (1 / 4) / 4 * Real.exp (2 / 3) ≤ 0.63 := by
        have := mul_le_mul hx h23 (Real.exp_pos _).le (by norm_num)
        norm_num at this ⊢; linarith
      have hyj : (Real.exp (1 / 4) / 4) ^ j * Real.exp (2 / 3) ^ j ≤ 0.63 ^ j := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hy j
      have hnat := nat_sq_two_pow j h3
      have hnat' : (j : ℝ) ^ 2 * 2 ^ j ≤ 2 * (j.factorial : ℝ) ^ 2 := by exact_mod_cast hnat
      have hW2 : W (m + 1) j (eta m - 2) ≤ (1 / (j.factorial : ℝ)) ^ 2 * 0.63 ^ j := by
        refine hW1.trans ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans hyj
      have e : (2 : ℝ) * 0.315 ^ j = 2 * 0.63 ^ j / 2 ^ j := by
        rw [show (0.63 : ℝ) = 0.315 * 2 by norm_num, mul_pow]; field_simp
      rw [e]
      have h63 : (0 : ℝ) < 0.63 ^ j := by positivity
      have h2j : (0 : ℝ) < 2 ^ j := by positivity
      calc (j : ℝ) ^ 2 * W (m + 1) j (eta m - 2)
          ≤ (j : ℝ) ^ 2 * ((1 / (j.factorial : ℝ)) ^ 2 * 0.63 ^ j) :=
            mul_le_mul_of_nonneg_left hW2 (by positivity)
        _ = ((j : ℝ) ^ 2 * 2 ^ j) * 0.63 ^ j / ((j.factorial : ℝ) ^ 2 * 2 ^ j) := by
            field_simp
        _ ≤ (2 * (j.factorial : ℝ) ^ 2) * 0.63 ^ j / ((j.factorial : ℝ) ^ 2 * 2 ^ j) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hnat' h63.le
        _ = 2 * 0.63 ^ j / 2 ^ j := by field_simp
        _ ≤ 2 * 0.63 ^ j / 2 ^ j + 1 / (100 * ((m : ℝ) + 1)) := by linarith
  · push_neg at hR1
    have hj33 : 33 ≤ j := by omega
    by_cases hR2 : 2 * j ≤ m
    · -- region 2
      have hU := U_le m j hm hj1 hR2
      have hjr : 2 * (j : ℝ) ≤ m := by exact_mod_cast hR2
      have hp : (0 : ℝ) < (m : ℝ) + 1 - j := by linarith
      have hb : Real.exp (1 / 8) * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1 - j)) ≤ Real.exp (1 / 8) := by
        rw [div_le_iff₀ (by positivity)]
        have := Real.exp_pos (1 / 8)
        nlinarith
      have hW1 : W (m + 1) j (eta m - 2) ≤ (1 / (j.factorial : ℝ)) ^ 2 * 1.2841 ^ j := by
        refine hU.trans ?_
        have hb0 : 0 ≤ Real.exp (1 / 8) * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1 - j)) := by positivity
        have h2 := pow_le_pow_left₀ hb0 hb j
        have e1 : (Real.exp (1 / 8)) ^ 2 = Real.exp (1 / 4) := by
          rw [← Real.exp_natCast_mul]; norm_num
        calc ((1 / (j.factorial : ℝ)) * (Real.exp (1 / 8) * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1 - j))) ^ j) ^ 2
            ≤ ((1 / (j.factorial : ℝ)) * (Real.exp (1 / 8)) ^ j) ^ 2 := by
              apply pow_le_pow_left₀ (by positivity)
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (1 / (j.factorial : ℝ)) ^ 2 * Real.exp (1 / 4) ^ j := by
              rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, e1]
          _ ≤ (1 / (j.factorial : ℝ)) ^ 2 * 1.2841 ^ j := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact pow_le_pow_left₀ (Real.exp_pos _).le e4 j
      have hfac := nat_four_pow j (by omega)
      have hfac' : (4 : ℝ) ^ j * j ≤ (j.factorial : ℝ) := by exact_mod_cast hfac
      have h12 := nat_twelve_pow j (by omega)
      have h12' : (400 : ℝ) * j ≤ 12 ^ j := by exact_mod_cast h12
      have hmj : (m : ℝ) + 1 ≤ 4 * j := by
        have : m + 1 ≤ 4 * j := by omega
        exact_mod_cast this
      have key : (j : ℝ) ^ 2 * ((1 / (j.factorial : ℝ)) ^ 2 * 1.2841 ^ j) ≤ 1 / (100 * ((m : ℝ) + 1)) := by
        have h4j : (0 : ℝ) < 4 ^ j * j := by positivity
        have hsq : ((4 : ℝ) ^ j * j) ^ 2 ≤ (j.factorial : ℝ) ^ 2 := pow_le_pow_left₀ h4j.le hfac' 2
        have hpow : (1.2841 : ℝ) ^ j * 12 ^ j ≤ 16 ^ j := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
        rw [div_pow, one_pow, ← mul_assoc, mul_comm ((j : ℝ) ^ 2), mul_assoc]
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have e16 : ((4 : ℝ) ^ j * j) ^ 2 = 16 ^ j * (j : ℝ) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
        rw [e16] at hsq
        have hjpos : (0 : ℝ) < j := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hmj (show (0 : ℝ) ≤ 100 * 1.2841 ^ j * (j : ℝ) ^ 2 by positivity),
          mul_le_mul_of_nonneg_left h12' (show (0 : ℝ) ≤ 1.2841 ^ j * (j : ℝ) ^ 2 by positivity)]
      calc (j : ℝ) ^ 2 * W (m + 1) j (eta m - 2)
          ≤ (j : ℝ) ^ 2 * ((1 / (j.factorial : ℝ)) ^ 2 * 1.2841 ^ j) :=
            mul_le_mul_of_nonneg_left hW1 (by positivity)
        _ ≤ 1 / (100 * ((m : ℝ) + 1)) := key
        _ ≤ A j + 1 / (100 * ((m : ℝ) + 1)) := by linarith
    · -- region 3: the tail
      push_neg at hR2
      have hlog : 3 ≤ Real.log (((m + 1 : ℕ) : ℝ)) := three_le_log _ (by push_cast; linarith)
      have he : (((m + 1 : ℕ) : ℝ)) * (Real.log (((m + 1 : ℕ) : ℝ)) - 2) ≤ eta m - 2 := by
        push_cast; exact (eta_lower2 m hm).2
      have ht := tail_bound (m + 1) j (eta m - 2) hj (by omega) hlog he
      have hn := nat_two_pow (m + 1) (by omega)
      have hn' : (100 : ℝ) * ((m : ℝ) + 1) ^ 3 ≤ 2 ^ (m + 1) := by exact_mod_cast hn
      have hjm : (j : ℝ) ≤ (m : ℝ) + 1 := by
        have : j ≤ m + 1 := by omega
        exact_mod_cast this
      have hj2 : (j : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hjm 2
      have h2p : ((1 : ℝ) / 2) ^ (m + 1) = 1 / 2 ^ (m + 1) := by rw [div_pow, one_pow]
      have key : ((m : ℝ) + 1) ^ 2 * (1 / 2 ^ (m + 1)) ≤ 1 / (100 * ((m : ℝ) + 1)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        nlinarith
      calc (j : ℝ) ^ 2 * W (m + 1) j (eta m - 2) ≤ ((m : ℝ) + 1) ^ 2 * ((1 : ℝ) / 2) ^ (m + 1) :=
            mul_le_mul hj2 ht hW0 (by positivity)
        _ ≤ 1 / (100 * ((m : ℝ) + 1)) := by rw [h2p]; exact key
        _ ≤ A j + 1 / (100 * ((m : ℝ) + 1)) := by linarith

/-- `S₂ ≤ 3/5`. -/
theorem S2_le (m : ℕ) (hm : 128 ≤ m) :
    ∑ j ∈ range (m + 1), (j : ℝ) ^ 2 * W (m + 1) j (eta m - 2) ≤ 3 / 5 := by
  have hm' : (128 : ℝ) ≤ m := by exact_mod_cast hm
  calc ∑ j ∈ range (m + 1), (j : ℝ) ^ 2 * W (m + 1) j (eta m - 2)
      ≤ ∑ j ∈ range (m + 1), (A j + 1 / (100 * ((m : ℝ) + 1))) :=
        Finset.sum_le_sum (fun j hj => term_bound m j hm (Finset.mem_range.mp hj))
    _ = ∑ j ∈ range (m + 1), A j + 1 / 100 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; field_simp
    _ ≤ 3 / 5 := by
        have hsplit : ∑ j ∈ range (m + 1), A j =
            0.33 + 0.12 + ∑ j ∈ range (m + 1), (if 3 ≤ j then 2 * (0.315 : ℝ) ^ j else 0) := by
          unfold A
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          rw [if_pos (Finset.mem_range.mpr (by omega)), if_pos (Finset.mem_range.mpr (by omega))]
        have hgeo : ∑ j ∈ range (m + 1), (if 3 ≤ j then 2 * (0.315 : ℝ) ^ j else 0) ≤ 0.0913 := by
          rw [← Finset.sum_filter]
          have hf : (range (m + 1)).filter (fun j => 3 ≤ j) = Ico 3 (m + 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hf, ← Finset.mul_sum]
          have := geom_sum_Ico_le_of_lt_one (show (0 : ℝ) ≤ 0.315 by norm_num)
            (show (0.315 : ℝ) < 1 by norm_num) (m := 3) (n := m + 1)
          have h2 : (2 : ℝ) * ((0.315 : ℝ) ^ 3 / (1 - 0.315)) ≤ 0.0913 := by norm_num
          nlinarith
        rw [hsplit]; linarith

end LW317
