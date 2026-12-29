import SlopePivot
namespace BesselSlope
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def aGap (t k m : ℝ) : ℝ :=
  let h := k+2*m
  k^3*(k+2)*(h-1)^2*(t+k+1)*(t+k-2)-(k-1)*(k+1)^3*h*(h-2)*(t+k-1)*(t+k)

def bGap (t k m : ℝ) : ℝ :=
  let h := k+2*m
  let U := 5*t*k*(h-1)*(h-2)-(m-1)*(5*t-2)*(k+1)*h
  let V := (5*t-2)*(k+2)*(h-1)-5*t*(m-1)*(k+3)
  (t+k+1)*(t+k-2)*U*V - (k+m)^2*(k-1)*(k+1)*h*(t+k-1)*(t+k)*5*t*(5*t-2)

lemma aGap_nonneg {k m t : ℝ} (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : 3*(k+m)-5 ≤ t) :
    0 ≤ aGap t k m := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le ht
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hk
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hm
  unfold aGap
  dsimp only
  ring_nf
  positivity

lemma bGap_nonneg {k m t : ℝ} (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : 3*(k+m)-5 ≤ t) :
    0 ≤ bGap t k m := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le ht
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hk
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hm
  unfold bGap
  dsimp only
  ring_nf
  positivity

/-- A quadratic in H-1 with nonnegative leading term and nonpositive constant term
remains nonnegative beyond any positive point where it is nonnegative. -/
lemma propagate_quadratic {H C r s A B : ℝ}
    (hA : 0 ≤ A) (hB : B ≤ A) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hC : 1 < C) (hH : C ≤ H)
    (hp : B*s*(C-1)^2 ≤ A*(C-r)*(s*C-1)) :
    B*s*(H-1)^2 ≤ A*(H-r)*(s*H-1) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ H-1 by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ (A-B)*s*(C-1)*(H-1)+A*(r-1)*(s-1) by
    have h' := sub_nonneg.mpr hB
    have h'' := sub_nonneg.mpr hr
    have h''' := sub_nonneg.mpr hs
    have h4 := sub_pos.mpr hC
    have h5 : 0 ≤ H-1 := by linarith
    have h6 : 0 < s := by linarith
    positivity)
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hC)).mp
  linarith only [h1,h2]

end
end BesselSlope
