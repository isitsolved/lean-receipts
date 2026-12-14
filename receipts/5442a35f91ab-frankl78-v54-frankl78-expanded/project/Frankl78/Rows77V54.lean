import Frankl78.WideScalarV54
namespace Frankl78.Wide54
set_option maxHeartbeats 2500000

theorem rows6 {h j g t p s z y i l : ℕ}
    (hh : 18≤h) (hj : 4≤j) (hg : 5≤g) (ht : 4≤t) (hs : h+j+g+t=39)
    (hp : p≤3*t ∨ (j=4 ∧ p+6≤4*t ∧ 4≤s) ∨ (5≤j ∧ 10≤t ∧ p≤3*t+1))
    (hz : 38+t≤z+p) (hy : y+z+h=77) (hs4 : 4≤s → 15≤i)
    (hl : l=max g (t+1)) (hi : y+l≤g+i*l) :
    8≤z ∧ h≤26 ∧ l≤13 ∧ (z≤13 → j=4 ∧ 15≤i ∧ g≤9) ∧
    (z=14 → 5≤i ∧ h≤20) ∧ (z≤17 → 4≤i ∧ h≤21) := by
  have h13 : l≤13 := by omega
  refine ⟨by omega,by omega,h13,by omega,?_,?_⟩
  · intro h14
    refine ⟨?_,by omega⟩
    by_cases h : 5≤i
    · exact h
    have := Nat.mul_le_mul_right l (show i≤4 by omega)
    omega
  intro h17
  refine ⟨?_,by omega⟩
  by_cases h : 4≤i
  · exact h
  have := Nat.mul_le_mul_right l (show i≤3 by omega)
  omega

theorem rows7 {h j g t p s z y i l : ℕ}
    (hh : 20≤h) (hj : 3≤j) (hg : 5≤g) (ht : 2≤t) (hs : h+j+g+t=39)
    (hp : p≤3*t ∨ (j=4 ∧ p+6≤4*t ∧ 4≤s) ∨ (5≤j ∧ 10≤t ∧ p≤3*t+1))
    (hz : 38+t≤z+p) (hy : y+z+h=77) (hs4 : 4≤s → 15≤i)
    (hs3 : 3≤s → 7≤i) (hs2 : j=4 → 2≤s → 5≤i)
    (hl : l=max g (t+1)) (hi : y+l≤g+i*l) (hw : 2*p≤j*t+s*t) :
    14≤z ∧ h≤29 ∧ l≤14 ∧ (z≤27 → l≤12) ∧
    (z≤15 → 15≤i) ∧ (16≤z → z≤17 → 7≤i ∧ (h=20 ∨ h=21 ∧ z=17)) ∧
    (11≤l → 28≤z → h≤23) ∧ (22≤z → z≤27 → 11≤l → 3≤i ∧ h≤21) ∧
    (18≤z → (z≤19 ∨ z≤21 ∧ 11≤l) →
      (7≤i ∧ h≤21) ∨ (5≤i ∧ l≤11 ∧ h=20)) ∧
    (20≤z → 2*h≤z+24) := by
  have h0 : p≤3*t ∨ (j=4 ∧ p+6≤4*t ∧ 4≤s) := by omega
  clear hp
  have hwide : z≤27 → l≤12 := by omega
  have h3 : j=3 → 5*t<2*p → 7≤i := by
    intro hj3 hp
    apply hs3
    by_cases h : 3≤s
    · exact h
    have := Nat.mul_le_mul_right t (show s≤2 by omega)
    rw [hj3] at hw
    omega
  have h4 : j=4 → 5*t<2*p → 5≤i := by
    intro hj4 hp
    apply hs2 hj4
    by_cases h : 2≤s
    · exact h
    have := Nat.mul_le_mul_right t (show s≤1 by omega)
    rw [hj4] at hw
    omega
  clear hs2 hs3 hw
  refine ⟨by omega,by omega,by omega,hwide,by omega,by omega,by omega,?_,by omega,by omega⟩
  intro h22 h27 hl11
  refine ⟨?_,by omega⟩
  by_cases h : 3≤i
  · exact h
  have := Nat.mul_le_mul_right l (show i≤2 by omega)
  omega
#print axioms rows7
end Frankl78.Wide54
