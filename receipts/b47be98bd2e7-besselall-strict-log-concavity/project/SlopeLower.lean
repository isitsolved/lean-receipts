import SlopeDefs
namespace BesselSlope
noncomputable section
set_option maxHeartbeats 2200000

lemma C_ge_one {k m : ℝ} (hk : 1 ≤ k) (hm : 1 ≤ m) : 1 ≤ C k m := by
  have hk1 : 0 < k+1 := by linarith
  have hm1 : 0 < m := by linarith
  unfold C
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k+m by linarith)]

lemma C_one_left {m : ℝ} (hm : 0 < m) : C 1 m = 1 := by
  unfold C
  field_simp
  ring

lemma C_one_right {k : ℝ} (hk : 0 < k) : C k 1 = k := by
  unfold C
  field_simp
  ring

lemma C_step {k m : ℝ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    C (k+1) (m+1) = 1 + C k (m+1) * (1-1/C (k+2) m) := by
  have hp : 0 < k := by linarith
  have hq : 0 < m := by linarith
  have hr : 0 < k+2+2*m-1 := by linarith
  unfold C
  field_simp
  ring

lemma G_ge_C {t : ℝ} (ht : 0 < t) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    C k m ≤ G t k m := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst m
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hkk : (0:ℝ) < k := by linarith
      rw [show 0+1=(1:ℕ) from rfl, G_one_right ht, Nat.cast_one, C_one_right hkk, le_div_iff₀ ht]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    induction k with
    | zero => omega
    | succ k ihk =>
      by_cases hk0 : k = 0
      · subst k
        rw [show 0+1=(1:ℕ) from rfl, Nat.cast_one, C_one_left (by positivity), G_one_left ht hm]
      have hkk : 1 ≤ k := by omega
      have hmp : 1 ≤ m := by omega
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hkk
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hmp
      have h1 := ihk hkk
      have h2 := ih (k := k+2) (by omega) hmp
      push_cast at h1 h2 ⊢
      have hC1 := C_ge_one hk' (show 1 ≤ (m:ℝ)+1 by linarith)
      have hC2 := C_ge_one (show 1 ≤ (k:ℝ)+2 by linarith) hm'
      have hC2p : 0 < C ((k:ℝ)+2) m := by linarith
      have h3 : C k ((m:ℝ)+1) ≤ E t ((k:ℝ)+1) * G t k (m+1) :=
        le_trans h1 (le_mul_of_one_le_left (G_pos ht hkk).le (E_ge_one ht (by linarith)))
      have h4 : 0 ≤ 1-1/C ((k:ℝ)+2) m :=
        sub_nonneg.mpr ((div_le_iff₀ hC2p).mpr (by simpa))
      have h5 := sub_le_sub_left (one_div_le_one_div_of_le hC2p h2) 1
      rw [C_step hk' hm', G_step ht hkk hmp]
      exact add_le_add_right (mul_le_mul h3 h5 h4 (le_trans (by linarith) h3)) _

end
end BesselSlope
