import SlopeClear
namespace BesselSlope
noncomputable section
set_option maxHeartbeats 2200000

/-- Exact common factor removed before checking nonnegativity. -/
lemma drop_common {t k h H d : ℝ}
    (h1 : 0 < h-1) (h2 : 0 < 5*t-2)
    (hp : 0 ≤ k^2*(t+k+1)*(t+k-2)*
        (H*5*t*k*(k+2)*(h-1)-d*(5*t-2)*(k+1)^2*h)*
        (H*(5*t-2)*(k+2)^2*(h-1)-d*5*t*(k+1)*(k+3)*(h-2))-
        (H-d)^2*(k-1)*(k+1)^3*h*(h-2)*(t+k-1)*(t+k)*5*t*(5*t-2)*(k+2)^2) :
    0 ≤ (t+k+1) * (k^2*(h-1)*(5*t-2)) * (t+k-2) *
      (H*(5*t*k*(k+2)*(h-1))-d*((k+1)^2*h*(5*t-2))) *
      (H*((k+2)^2*(h-1)*(5*t-2))-d*(5*t*(k+1)*(k+3)*(h-2))) -
      (t+k) * ((k+1)^2*h*(5*t-2)) * ((k+2)^2*(h-1)*(5*t-2)) *
        (t+k-1) * (5*t*(k-1)*(k+1)*(h-2)) * (H-d)^2 := by
  have heq :
      H*(5*t*k*(k+2)*(h-1))-d*((k+1)^2*h*(5*t-2)) =
      H*5*t*k*(k+2)*(h-1)-d*(5*t-2)*(k+1)^2*h := by ring
  have heq' :
      H*((k+2)^2*(h-1)*(5*t-2))-d*(5*t*(k+1)*(k+3)*(h-2)) =
      H*(5*t-2)*(k+2)^2*(h-1)-d*5*t*(k+1)*(k+3)*(h-2) := by ring
  rw [heq,heq']
  generalize H*5*t*k*(k+2)*(h-1)-d*(5*t-2)*(k+1)^2*h = x at hp ⊢
  generalize H*(5*t-2)*(k+2)^2*(h-1)-d*5*t*(k+1)*(k+3)*(h-2) = y at hp ⊢
  generalize (H-d)^2 = j at hp ⊢
  have hh := mul_nonneg (mul_pos h1 h2).le hp
  convert hh using 1
  ring

lemma pivot {t k m X : ℝ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : 3*(k+m)-5 ≤ t)
    (hp :
      let h := k+2*m
      let d := (m-1)*(k+2)
      let L := (k+1)*(h-2)+X*d
      let U := L*5*t*k*(k+2)*(h-1)-d*(5*t-2)*(k+1)^2*h
      let V := L*(5*t-2)*(k+2)^2*(h-1)-d*5*t*(k+1)*(k+3)*(h-2)
      0 ≤ k^2*(t+k+1)*(t+k-2)*U*V-
        (L-d)^2*(k-1)*(k+1)^3*h*(h-2)*(t+k-1)*(t+k)*5*t*(5*t-2)*(k+2)^2) :
    let H := C (k+1) (m-1) + X
    E t k * R t k m * R t (k+1) (m-1) * (H-1)^2 ≤
      R t (k-1) m * E t (k+1) * (H-R t k m) * (R t (k+1) (m-1)*H-1) := by
  have ht' : 0 < t := by linarith
  have hk' : 0 < k := by linarith
  have hm' : 0 < m := by linarith
  have hp1 : 0 < k+2*m-1 := by linarith
  have hp2 : 0 < k+2*m-2 := by linarith
  have hp3 : 0 < k-1 := by linarith
  have hp4 : 0 < m-1 := by linarith
  have hp5 : 0 < t+k-2 := by linarith
  have hp6 : 0 < t+k-1 := by linarith
  have hp7 : 0 < 5*t-2 := by linarith
  have hC : C (k+1) (m-1) + X =
      ((k+1)*(k+2*m-2)+X*((m-1)*(k+2)))/((m-1)*(k+2)) := by
    unfold C
    rw [show k+1+1=k+2 by ring]
    field_simp
    ring
  dsimp only
  rw [hC, R_quot t k m ht' hk' hp1, R_quot t (k-1) m ht' hp3 (by linarith),
    R_quot t (k+1) (m-1) ht' (by linarith) (by linarith)]
  unfold E
  rw [show t+(k+1)=t+k+1 by ring,show t+k+1-2=t+k-1 by ring,
    show k-1+1=k by ring, show k-1+2=k+1 by ring,
    show k+1+1=k+2 by ring,show k+1+2=k+3 by ring,
    show k-1+2*m=k+2*m-1 by ring, show k+1+2*(m-1)=k+2*m-1 by ring,
    show k+2*m-1-1=k+2*m-2 by ring]
  apply clear_phase (by positivity) (by positivity) (by positivity) (by positivity) hp5 hp6
  exact drop_common hp1 hp7 hp

end
end BesselSlope
