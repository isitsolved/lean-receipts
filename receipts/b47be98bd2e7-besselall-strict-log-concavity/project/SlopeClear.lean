import SlopeDefs

namespace BesselSlope
noncomputable section
set_option maxHeartbeats 1800000

lemma clear_phase {d t0 r0 s0 e0 e2 : ℝ}
    (hd : 0 < d) (ht : 0 < t0) (hr : 0 < r0) (hs : 0 < s0) (he : 0 < e0)
    (hf : 0 < e2) (H t1 r1 s1 e1 e3 : ℝ)
    (hp : 0 ≤ e3*t1*e0*(H*r0-d*r1)*(H*s1-d*s0) - e1*r1*s1*e2*t0*(H-d)^2) :
    e1/e0 * (r1/r0) * (s1/s0) * (H/d-1)^2 ≤
    t1/t0 * (e3/e2) * (H/d-r1/r0) * (s1/s0*(H/d)-1) := by
  rw [← sub_nonneg]
  field_simp
  linarith only [hp]

lemma R_quot (t k m : ℝ) (h : 0 < t) (h1 : 0 < k) (h2 : 0 < k+2*m-1) :
    R t k m = (k+1)^2 * (k+2*m)*(5*t-2) / (5*t*k*(k+2)*(k+2*m-1)) := by

  unfold R
  rw [show 5*t*k*(k+2)=(5*t)*(k*(k+2)) by ring]
  field_simp


end
end BesselSlope
