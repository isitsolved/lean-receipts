import Frankl78.EightFlexibleV51
namespace Frankl78.Eight51
set_option maxHeartbeats 4000000

theorem parameters {h j g t z p : ℕ}
    (hh : 22≤h) (hj : 2≤j) (hg : 5≤g) (ht : 2≤t)
    (ht4 : 4≤j → 4≤t) (hs : h+j+g+t=36)
    (hp : p≤j*t) (hp' : 2*p≤j*t+3*t) (hz : 35+t≤z+p) :
    ∃ e u : ℕ, e≤4 ∧ u≤5 ∧ 22+2*u≤z ∧ h<z ∧ 23≤z ∧
      (4*max g (t+1)+4*e ≤ z+13) ∧
      (z+2 < 4*max g (t+1) → 6*max g (t+1)+3*e ≤ z+13+2*((z+2)/4)) ∧
      ((e=0 ∧ h=22 ∧ j=2) ∨ 2≤e) ∧
      (25≤h → e=4) ∧
      (24≤z ∧ h≤25 → 2*h≤39+2*e+u) ∧ (2*h≤39+3*e+u) := by
  have hj5 : j≤5 := by omega
  have ht7 : t≤7 := by omega
  have htop : 2*h≤z+21 ∧ 4*g≤z+7 ∧ 4*(t+1)≤z+5 ∧
      (g=10 → 33≤z) ∧ (g=9 → h=23 → 33≤z) ∧
      (g=8 → h=24 → 33≤z) ∧ 4*(t+1)+4*(h-20)≤z+13 ∧
      (z<31 → 4*g+4*(h-20)≤z+13) := by
    interval_cases j <;> omega
  have hh27 : h≤27 := by omega
  have hg10 : g≤10 := by omega
  let e := if g=10 then 0 else min 4 (min (h-20) (11-g))
  let u := if 32≤z then 5 else if 28≤z then 3 else if 24≤z then 1 else 0
  have he4 : e≤4 := by unfold e;split <;> omega
  have hu : u≤5 ∧ 22+2*u≤z := by unfold u;split_ifs <;> omega
  have he : (e=0 ∧ h=22 ∧ j=2) ∨ 2≤e := by unfold e;split <;> omega
  have he' : 25≤h → e=4 := by unfold e;split <;> omega
  have hl : 4*max g (t+1)+4*e ≤ z+13 := by
    unfold e
    split
    · omega
    omega
  refine ⟨e,u,he4,hu.1,hu.2,by omega,by omega,hl,?_,he,he',?_,?_⟩
  · intro h
    have h2 : e≤2 := by omega
    omega
  · intro hz'
    unfold e u
    split_ifs <;> omega
  · unfold e u
    split_ifs <;> omega

#print axioms parameters
end Frankl78.Eight51
