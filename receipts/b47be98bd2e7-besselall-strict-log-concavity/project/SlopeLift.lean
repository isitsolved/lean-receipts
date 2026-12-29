import SlopePhase
import SlopeBorder
namespace BesselSlope
noncomputable section
set_option maxHeartbeats 3500000

lemma leading {t k m : ℝ} (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : 3*(k+m)-5 ≤ t) :
    E t k * R t k m ≤ R t (k-1) m * E t (k+1) := by
  have ht' : 0 < t := by linarith
  have hk' : 0 < k := by linarith
  have hm' : 0 < m := by linarith
  have hp1 : 0 < k+2*m-1 := by linarith
  have hp2 : 0 < k+2*m-2 := by linarith
  have hp3 : 0 < k-1 := by linarith
  have hp5 : 0 < t+k-2 := by linarith
  have hp6 : 0 < t+k-1 := by linarith
  have hp7 : 0 < 5*t-2 := by linarith
  rw [R_quot t k m ht' hk' hp1,R_quot t (k-1) m ht' hp3 (by linarith)]
  unfold E
  rw [show t+(k+1)=t+k+1 by ring,show t+k+1-2=t+k-1 by ring,
    show k-1+1=k by ring, show k-1+2=k+1 by ring,
    show k-1+2*m=k+2*m-1 by ring, show k+2*m-1-1=k+2*m-2 by ring]
  have h := aGap_nonneg hk hm ht
  unfold aGap at h
  dsimp only at h
  field_simp
  linarith only [mul_nonneg hp7.le h]

lemma at_base {t k m : ℝ} (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : 3*(k+m)-5 ≤ t) :
    let H := C (k+1) (m-1)
    E t k * R t k m * R t (k+1) (m-1) * (H-1)^2 ≤
      R t (k-1) m * E t (k+1) * (H-R t k m) * (R t (k+1) (m-1)*H-1) := by
  have h := bGap_nonneg hk hm ht
  have hp : 0 < k^2*(k+1)^2*(k+2)^2*(k+2*m-2) := by
    have h1 : 0 < k := by linarith
    have h2 : 0 < k+2*m-2 := by linarith
    positivity
  have hb := mul_nonneg hp.le h
  have goal := pivot (X:=0) hk hm ht
  simp only [zero_mul,add_zero] at goal
  apply goal
  unfold bGap at hb
  dsimp only at hb ⊢
  have hd : (k+1)*(k+2*m-2)-(m-1)*(k+2)=k*(k+m) := by ring
  rw [hd]
  generalize k+2*m = y at hb ⊢
  have hu : (k+1)*(y-2)*5*t*k*(k+2)*(y-1)-(m-1)*(k+2)*(5*t-2)*(k+1)^2*y =
      (k+1)*(k+2)*(5*t*k*(y-1)*(y-2)-(m-1)*(5*t-2)*(k+1)*y) := by ring
  have hv : (k+1)*(y-2)*(5*t-2)*(k+2)^2*(y-1)-(m-1)*(k+2)*5*t*(k+1)*(k+3)*(y-2) =
      (k+1)*(k+2)*(y-2)*((5*t-2)*(k+2)*(y-1)-5*t*(m-1)*(k+3)) := by ring
  rw [hu,hv]
  generalize 5*t*k*(y-1)*(y-2)-(m-1)*(5*t-2)*(k+1)*y = U at hb ⊢
  generalize (5*t-2)*(k+2)*(y-1)-5*t*(m-1)*(k+3) = V at hb ⊢
  generalize t+k+1 = l at hb ⊢
  generalize t+k-2 = r at hb ⊢
  generalize t+k-1 = s at hb ⊢
  generalize t+k = w at hb ⊢
  generalize k+m = v at hb ⊢
  convert hb using 1
  ring

lemma lifted {t k m H : ℝ} (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : 3*(k+m)-5 ≤ t)
    (hH : C (k+1) (m-1) ≤ H) :
    E t k * R t k m * R t (k+1) (m-1) * (H-1)^2 ≤
      R t (k-1) m * E t (k+1) * (H-R t k m) * (R t (k+1) (m-1)*H-1) := by
  have ht' : 0 < t := by linarith
  have h1 : 1 < C (k+1) (m-1) := by
    have hk' : 0 < k := by linarith
    have hm' : 0 < m-1 := by linarith
    unfold C
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hk' (show 0 < k+m by linarith)]
  apply propagate_quadratic _ (leading hk hm ht) (R_ge_one (by linarith) (by linarith) (by linarith))
    (R_ge_one (by linarith) (by linarith) (by linarith)) h1 hH (at_base hk hm ht)
  exact mul_nonneg (zero_le_one.trans (R_ge_one (by linarith) (by linarith) (by linarith)))
    (zero_le_one.trans (E_ge_one ht' (by linarith)))

end
end BesselSlope
