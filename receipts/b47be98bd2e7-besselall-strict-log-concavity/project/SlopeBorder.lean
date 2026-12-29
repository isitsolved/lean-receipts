import SlopeLower
namespace BesselSlope
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

lemma R_ge_one {t k m : ℝ} (hk : 1 ≤ k) (hm : 1 ≤ m) (ht : 2*(k+2*m) ≤ 5*t) :
    1 ≤ R t k m := by
  have h1 : 0 < t := by linarith
  have h2 : 0 < k := by linarith
  have h3 : 0 < k+2*m-1 := by linarith
  have h4 : 0 < m := by linarith
  have hA : 1 ≤ (k+1)^2 / (k*(k+2)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hB : 1 ≤ (k+2*m)/(k+2*m-1)*(1-2/(5*t)) := by
    field_simp
    linarith
  unfold R
  rw [mul_assoc]
  exact one_le_mul_of_one_le_of_one_le hA hB

lemma R_first {t m : ℝ} (ht : 0 < t) (hm : 2 ≤ m) :
    R t 1 m ≤ C (1+1) (m-1) := by
  have h1 : 0 < m-1 := by linarith
  have h2 : 0 < 1+2*m-1 := by linarith
  have h3 : 0 < m := by linarith
  unfold R C
  field_simp
  rw [← sub_nonneg]
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hm
  ring_nf
  positivity

lemma slope_aux {t k m : ℝ} (hk : 1 ≤ k) (hm : 2 ≤ m) (ht : 3*(k+m)-5 ≤ t) :
    B t (k+1) (m-1) - R t k m * B t k m ≤ C (k+1) (m-1) / (k+m) := by
  have h1 : 0 < t := by linarith
  have h2 : 0 < k := by linarith
  have h3 : 0 < k+2*m-1 := by linarith
  have h4 : 0 < m-1 := by linarith
  have h5 : 0 < 2*t+k-1 := by linarith
  have h6 : 0 < m := by linarith
  have h7 : 0 < t*2+k-1 := by linarith
  unfold B R C
  rw [show 2*t+(k+1)-1=2*t+k by ring,show k+1+2*(m-1)=k+2*m-1 by ring]
  field_simp
  field_simp
  rw [← sub_nonneg]
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le ht
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hk
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hm
  ring_nf
  positivity

end
end BesselSlope
