import Frankl78.MatchingPairV53
namespace Frankl78
set_option maxHeartbeats 6500000

/-- Narrow the possible parameters before comparing the two height counts. -/
theorem thirteen_pre_v53 (a b d S m Q : ℕ) (ha : a≤20) (hd : d+4*S≤15+2*a+b)
    (hd' : d≤97) (hm : 4*m≤d)
    (h1 : 1≤a → 7≤m+S) (h2 : 2≤a → 56≤5*m+8*S)
    (hc : ∀ i : ℕ, 12*(41*a+5*(2*i+1)*3*a) ≤
      12*(5*13*(i*(i+1)))+2*(min (16*a) (max 32 (3*(a+6)))*d))
    (hq : ∀ i : ℕ, 2*(2*i+1)*4*b+(20*i-40)*S ≤ 5*a*b+2*13*(i*(i+1))+Q)
    (hq' : Q≤30*d) :
    (S=0 ∧ b≤31) ∨ (S=1 ∧ b≤27) ∨ (S=2 ∧ b≤21) ∨
    (a=0 ∧ ((S=3 ∧ b≤11) ∨ (S=4 ∧ b≤7))) := by
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have h11 : a≤11 := by
    by_cases h : a≤11
    · exact h
    rw [max_eq_right (by omega), min_eq_right (by omega)] at hc3
    have := Nat.mul_le_mul_left (3*(a+6)) hd'
    omega
  have q3 := hq 3
  have q4 := hq 4
  have q5 := hq 5
  have q6 := hq 6
  have q7 := hq 7
  have q8 := hq 8
  have q9 := hq 9
  have q10 := hq 10
  clear hc hq
  interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 q3 q4 q5 q6 q7 q8 q9 q10 <;> omega

theorem thirteen_mid_v53 (a b d S m Q : ℕ)
    (ha : a≤20) (hd : d+4*S≤15+2*a+b)
    (hd' : d≤97) (hm : 4*m≤d)
    (h1 : 1≤a → 7≤m+S) (h2 : 2≤a → 56≤5*m+8*S)
    (hc : ∀ i : ℕ, 12*(41*a+5*(2*i+1)*3*a) ≤
      12*(5*13*(i*(i+1)))+2*(min (16*a) (max 32 (3*(a+6)))*d))
    (hq : ∀ i : ℕ, 2*(2*i+1)*4*b+(20*i-40)*S ≤ 5*a*b+2*13*(i*(i+1))+Q)
    (hq' : Q≤30*d)
    (hmix : ∀ M u : ℕ, 14≤M → 3*b+5≤4*M → (40+24*S≤3*M ∨ M=30) →
      u≤m → Q+(4*M-(3*b+5))*u≤M*d) :
    (S=0 ∧ a≤1 ∧ b≤12) ∨ (S=1 ∧ a=0 ∧ b≤14) ∨ (S=2 ∧ a=0 ∧ b≤15) ∨
      (a=0 ∧ ((S=3 ∧ b≤11) ∨ (S=4 ∧ b≤7))) := by
  have hp := thirteen_pre_v53 a b d S m Q ha hd hd' hm h1 h2 hc hq hq'
  by_cases hs : S≤2
  swap
  · omega
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have q3 := hq 3
  have q4 := hq 4
  have q5 := hq 5
  have q6 := hq 6
  have q7 := hq 7
  have q8 := hq 8
  have q9 := hq 9
  have q10 := hq 10
  have h6 : a≤5 := by
    by_cases h : a≤5
    · exact h
    rw [max_eq_right (by omega),min_eq_right (by omega)] at hc3
    have := Nat.mul_le_mul_left (3*(a+6)) (show d≤86 by omega)
    have ha' : a≤10 := by omega
    interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 q7 q8 q9 q10 <;> omega
  have hmain : (a=0 ∧ ((S=0 ∧ b≤20) ∨ (S=1 ∧ b≤18) ∨ (S=2 ∧ b≤15))) ∨
      (a=1 ∧ S=0 ∧ b≤14) := by
    have hm0 : S=0 → 2≤a → Q+(4*30-(3*b+5))*12≤30*d :=
      fun h h'=>hmix 30 12 (by omega) (by omega) (Or.inr rfl) (by omega)
    have hm1 : S=1 → 2≤a → Q+(4*30-(3*b+5))*10≤30*d :=
      fun h h'=>hmix 30 10 (by omega) (by omega) (Or.inr rfl) (by omega)
    have hm2 : S=2 → 2≤a → Q+(4*30-(3*b+5))*8≤30*d :=
      fun h h'=>hmix 30 8 (by omega) (by omega) (Or.inr rfl) (by omega)
    have hma : S=0 → 1≤a → Q+(4*30-(3*b+5))*7≤30*d :=
      fun h h'=>hmix 30 7 (by omega) (by omega) (Or.inr rfl) (by omega)
    have hmb : S=1 → 1≤a → Q+(4*30-(3*b+5))*6≤30*d :=
      fun h h'=>hmix 30 6 (by omega) (by omega) (Or.inr rfl) (by omega)
    have hmc : S=2 → 1≤a → Q+(4*30-(3*b+5))*5≤30*d :=
      fun h h'=>hmix 30 5 (by omega) (by omega) (Or.inr rfl) (by omega)
    interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 q3 q4 q5 q6 q7 q8 q9 q10 <;> omega
  by_cases h : S=2
  · omega
  have h22 := hmix 22 0 (by omega) (by omega) (by omega) (by omega)
  have h17 : b≤17 := by
    have : a=0 ∨ a=1 := by omega
    rcases this with rfl|rfl <;> norm_num at q4 q5 q6 <;> omega
  by_cases h' : S=1
  · have : a=0 := by omega
    subst a
    norm_num at q4 q5
    omega
  have h14 := hmix 14 (7*a) (by omega) (by omega) (by omega) (by omega)
  have : a=0 ∨ a=1 := by omega
  rcases this with rfl|rfl <;> norm_num at q3 q4 q5 h14 <;> omega

#print axioms thirteen_mid_v53
end Frankl78
