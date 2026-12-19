import Frankl78.WideScalarV53
namespace Frankl78.Eight53
set_option maxHeartbeats 3000000

theorem pass75 {h j g t z : ℕ} (hh : 22≤h) (hhi : h≤28)
    (hj : 2≤j) (hg : 5≤g) (ht : 2≤t) (hs : h+j+g+t=38)
    (hz : (j=2 ∧ 37≤z+t) ∨ (3≤j ∧ 37≤z+2*t) ∨ (j=4 ∧ 43≤z+3*t)) :
    21≤z ∧ (max g (t+1)≤11 ∨ max g (t+1)≤12 ∧ 34≤z) ∧
    (z≤23 → h≤23 ∧ max g (t+1)≤9 ∧ j≤4 ∧ (j=4 → z=22 ∨ z=23 ∧ h=22 ∧ max g (t+1)≤8)) ∧
    (z≤25 ∧ h=22 → max g (t+1)≤9) ∧
    (24≤z → (26≤z ∨ 23≤h) → ∃ e u : ℕ, e≤4 ∧ u≤5 ∧ 22+2*u≤z ∧ h<z ∧
      4*max g (t+1)+4*e ≤ z+13 ∧
      ((e=0 ∧ h=22 ∧ j≤3) ∨ 1≤e) ∧
      (h≤e+23 ∨ h=28 ∧ e=4) ∧
      (2*h≤42+2*e+u ∨ (2*h≤42+3*e+u ∧ (h=28 ∨ 2*max g (t+1)+z+h<75)))) := by
  have h1 : 21≤z ∧ (max g (t+1)≤11 ∨ max g (t+1)≤12 ∧ 34≤z) ∧
      (z≤23 → h≤23 ∧ max g (t+1)≤9 ∧ j≤4 ∧ (j=4 → z=22 ∨ z=23 ∧ h=22 ∧ max g (t+1)≤8)) := by omega
  refine ⟨h1.1,h1.2.1,h1.2.2,by omega,?_⟩
  intro h24 hspecial
  clear h1
  let e := min 4 ((z+13)/4-max g (t+1))
  let u := min 5 ((z-22)/2)
  refine ⟨e,u,by unfold e;omega,by unfold u;omega,by unfold u;omega,by omega,?_,?_,?_,?_⟩
  · unfold e;omega
  · unfold e;omega
  · unfold e;omega
  · unfold e u; interval_cases h <;> omega
#print axioms pass75
end Frankl78.Eight53
