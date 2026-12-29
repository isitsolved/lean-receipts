import SlopeBorder
import SlopePivot

namespace BesselSlope
noncomputable section
set_option maxHeartbeats 2200000

lemma propagate {H U r s t e f : ℝ}
    (hh : 1 < H) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (he : 1 ≤ e) (hf : 1 ≤ f)
    (hbound : 1 + f*(t*U)*(1-1/(s*H)) ≤ H)
    (hp : e*r*s*(H-1)^2 ≤ t*f*(H-r)*(s*H-1)) :
    r*(1+e*U*(1-1/H)) ≤ H := by
  have hh' : 0 < H := by linarith
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := by linarith
  have hf' : 0 < f := by linarith
  have hm : 0 < s*H-1 := sub_pos.mpr (lt_of_lt_of_le hh (le_mul_of_one_le_left hh'.le hs))
  have hx : f*(t*U)*(s*H-1) ≤ s*H*(H-1) := by
    field_simp at hbound
    linarith only [hbound]
  have he' : 0 < e := by linarith
  have hr' : 0 < r := by linarith
  have h := mul_le_mul_of_nonneg_left hx
    (mul_pos (mul_pos he' hr') (sub_pos.mpr hh)).le
  have h' := mul_le_mul_of_nonneg_right hp hh'.le
  have h'' : e*r*U*(H-1) * (t*f*(s*H-1)) ≤ H*(H-r) * (t*f*(s*H-1)) := by
    linarith only [h, h']
  have h''' := (mul_le_mul_iff_left₀ (by positivity : 0 < t*f*(s*H-1))).mp h''
  field_simp
  linarith only [h''']

lemma G_gt_one {t : ℝ} (ht : 0 < t) {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    1 < G t k m := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0:ℝ) < m := by linarith
  refine lt_of_lt_of_le ?_ (G_ge_C ht (by omega) hm)
  unfold C
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos (show 0 < (k:ℝ)-1 by linarith)
    (show 0 < (k:ℝ)+m by positivity)]

lemma G_next {t : ℝ} (ht : 0 < t) {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {r : ℝ} (hr : 1 ≤ r)
    (hne : 2 ≤ m-1 → r * G t (k+1) (m-1) ≤ G t (k+2) (m-1-1)) :
    1 + E t (k+1) * G t k (m-1) * (1-1/(r*G t (k+1) (m-1))) ≤
      G t (k+1) (m-1) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr' : 0 < r := by linarith
  have h1 := G_pos ht (k:=k+1) (m:=m-1) (by omega)
  have h2 : 0 ≤ E t (k+1)*G t k (m-1) := mul_nonneg
    (le_trans zero_le_one (E_ge_one ht (by linarith))) (G_pos ht hk).le
  by_cases h3 : m = 2
  · subst m
    rw [show 2-1=(1:ℕ) from rfl] at h1 h2 ⊢
    rw [G_step₁ ht hk]
    exact add_le_add_right (mul_le_of_le_one_right h2 (sub_le_self _ (by positivity))) _
  have h4 := hne (by omega)
  have h5 := G_step ht hk (by omega : 1 ≤ m-1-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m-1)] at h5
  conv_rhs => rw [h5]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (one_div_le_one_div_of_le (mul_pos hr' h1) h4) 1) h2) _

end
end BesselSlope
