import Frankl78.WideScalarV51
namespace Frankl78.Eight51
set_option maxHeartbeats 3000000

theorem pass73 {h j g t z : ℕ} (hh : 22≤h) (hhi : h≤27)
    (hj : 2≤j) (hg : 5≤g) (ht : 2≤t) (hs : h+j+g+t=37)
    (hz : (j=2 ∧ 36≤z+t) ∨ (3≤j ∧ 2*h+2*g≤z+32)) :
    22≤z ∧ max g (t+1)≤11 ∧ (z≤23 → h=22 ∧ max g (t+1)≤8) ∧
    (24≤z → ∃ e u : ℕ, e≤4 ∧ u≤5 ∧ 22+2*u≤z ∧ h<z ∧
      4*max g (t+1)+4*e ≤ z+13 ∧
      ((e=0 ∧ h=22 ∧ j=2) ∨ 1≤e) ∧
      h≤e+22+1 ∧ (h=27 → e=4) ∧ 2*h≤42+2*e+u) := by
  have h1 : 22≤z ∧ max g (t+1)≤11 ∧ (z≤23 → h=22 ∧ max g (t+1)≤8) := by omega
  refine ⟨h1.1,h1.2.1,h1.2.2,?_⟩
  intro h24
  let e := if g=11 then 0 else if z≤25 ∧ h=23 then 2 else max 1 (min 4 (h-22))
  let u := if 32≤z then 5 else if 26≤z then 2 else 1
  refine ⟨e,u,?_,?_,?_,by omega,?_,?_,?_,?_,?_⟩
  · unfold e; split_ifs <;> omega
  · unfold u; split_ifs <;> omega
  · unfold u; split_ifs <;> omega
  · unfold e; split_ifs <;> omega
  · unfold e; split_ifs <;> omega
  · unfold e; split_ifs <;> omega
  · unfold e; split_ifs <;> omega
  · unfold e u; split_ifs <;> omega
#print axioms pass73
end Frankl78.Eight51
