import SlopeLower
namespace BesselSlope
noncomputable section
set_option maxHeartbeats 2500000

lemma B_pos {t k m : ℝ} (ht : 0 < t) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    0 < B t k m := by
  have : 0 < t+k-1/2 := by linarith
  have : 0 < t+k-1 := by linarith
  have : 0 < 2*t+k-1 := by linarith
  have : 0 < k+2*m := by linarith
  unfold B
  positivity

lemma B_mono {t u k m : ℝ} (ht : 1/2 < t) (hu : t ≤ u) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    B t k m ≤ B u k m := by
  have h1 : 0 < 2*t+k-1 := by linarith
  have h2 : 0 < 2*u+k-1 := by linarith
  have h3 : 0 < k+2*m := by linarith
  unfold B
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
  obtain ⟨z,hzp,rfl⟩ := exists_nonneg_add_of_le hu
  obtain ⟨x,hxp,rfl⟩ := exists_nonneg_add_of_le ht.le
  obtain ⟨y,hyp,rfl⟩ := exists_nonneg_add_of_le hk
  have hmp : 0 < m := by linarith
  ring_nf
  positivity

def P (t k m : ℝ) : ℝ :=
  (2*t+k-1)*k*(k+2*m-1)*(k+2*m) - (2*t+2*k-1)*(t+k-1)*m*(k+1)

lemma B_bound {t k m : ℝ} (ht : 0 < t) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hp : 0 ≤ P t k m) : B t k m ≤ 2*C k m := by
  have h1 : 0 < 2*t+k-1 := by linarith
  have h2 : 0 < k+1 := by linarith
  have h3 : 0 < k+2*m := by linarith
  have h4 : 0 < m := by linarith
  unfold B C
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  unfold P at hp
  linarith only [hp]

lemma P_large {k m : ℝ} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    0 ≤ P (3*(k+m)-5) k m := by
  obtain ⟨u,hup,rfl⟩ := exists_nonneg_add_of_le hk
  obtain ⟨v,hvp,rfl⟩ := exists_nonneg_add_of_le hm
  unfold P
  ring_nf
  positivity

lemma P_two {m : ℝ} (hm : 1 ≤ m) : 0 ≤ P 5 2 m := by
  obtain ⟨v,hvp,rfl⟩ := exists_nonneg_add_of_le hm
  unfold P
  ring_nf
  positivity

lemma B_two {t m : ℝ} (ht : 5 ≤ t) (hm : 1 ≤ m) :
    B t 2 m ≤ B t 1 (m+1) * C 2 m := by
  have ht' : 0 < t := by linarith
  have hm' : 0 < m := by linarith
  have h1 : 0 < 2*t+2-1 := by linarith
  have h2 : 0 < 2*t+1-1 := by linarith
  unfold B C
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
  obtain ⟨u,hup,rfl⟩ := exists_nonneg_add_of_le ht
  obtain ⟨v,hvp,rfl⟩ := exists_nonneg_add_of_le hm
  ring_nf
  positivity

def ratio (t : ℝ) (k m : ℕ) : ℝ := B t k m / G t k m

lemma ratio_le_two {t : ℝ} (ht : 1/2 < t) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {u : ℝ} (hu : t ≤ u) (hp : 0 ≤ P u k m) :
    ratio t k m ≤ 2 := by
  have ht' : 0 < t := by linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold ratio
  rw [div_le_iff₀ (G_pos ht' hk)]
  exact (B_mono ht hu hk' hm').trans <| (B_bound (ht'.trans_le hu) hk' hm' hp).trans <|
    mul_le_mul_of_nonneg_left (G_ge_C ht' hk hm) (by norm_num)

lemma ratio_two {t : ℝ} (ht : 5 ≤ t) {m : ℕ} (hm : 1 ≤ m) :
    ratio t 2 m ≤ ratio t 1 (m+1) := by
  have ht' : 0 < t := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc := G_ge_C ht' (k:=2) (by omega) hm
  have h := G_pos ht' (k:=2) (m:=m) (by omega)
  unfold ratio
  rw [G_one_left ht' (by omega), div_one, div_le_iff₀ h]
  push_cast at hc ⊢
  exact (B_two ht hm').trans (mul_le_mul_of_nonneg_left hc
    (B_pos ht' (by norm_num) (by linarith)).le)

end
end BesselSlope
