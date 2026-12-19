import Frankl78.FourteenPairV53
namespace Frankl78
set_option maxHeartbeats 3800000

theorem fourteen_no_triple_v53 (a b d S m Q : ℕ)
    (ha : a≤20) (hd : d+4*S≤31+2*a+b) (hd' : d≤112)
    (hm : 5*m≤d) (h1 : 1≤a → 9≤m+S) (h2 : 2≤a → 66≤5*m+8*S)
    (hc : ∀ i : ℕ, 5*(51*a+5*(2*i+1)*3*a) ≤
      5*(5*14*(i*(i+1)))+2*(max 10 (a+6)*d))
    (hq : ∀ i : ℕ, 12*b+2*(2*i+1)*4*b+(20*i-40)*S ≤ 5*a*b+2*14*(i*(i+1))+Q)
    (hq' : Q≤26*d) (hmix : ∀ B : ℕ,b≤B → B≤41 → Q+(125-3*B)*m≤26*d) :
    a=0 ∧ b≤22 := by
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have h9 : a≤9 := by
    by_cases h : a≤9
    · exact h
    rw [max_eq_right (by omega)] at hc3
    have := Nat.mul_le_mul_left (a+6) hd'
    omega
  have q3 := hq 3
  have q4 := hq 4
  have q5 := hq 5
  have q6 := hq 6
  have q7 := hq 7
  have q8 := hq 8
  have q9 := hq 9
  have hpre : (a=0 ∧ b≤22) ∨ (a=1 ∧ b≤23) ∨ (a=2 ∧ b≤16) ∨ (a=3 ∧ b≤23) := by
    clear hq hc hmix
    interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 q3 q4 q5 q6 q7 q8 q9 <;> try omega
    all_goals have hs : S≤8 := by omega
    all_goals interval_cases S <;> omega
  have h23 := hmix 23 (by omega) (by omega)
  rcases hpre with h|h|h|h
  · exact h
  · have h' : a=1 := h.1
    subst a
    norm_num at q3 q4 q5 q6 q7
    have h17 := hmix 17 (by omega) (by omega)
    have h14 := hmix 14 (by omega) (by omega)
    have h12 := hmix 12 (by omega) (by omega)
    omega
  · have h' : a=2 := h.1
    subst a
    have h16 := hmix 16 (by omega) (by omega)
    norm_num at q3 q4 q5 q6 q7 hc0
    omega
  · have h' : a=3 := h.1
    subst a
    norm_num at q3 q4 q5 q6 q7 hc0
    omega
#print axioms fourteen_no_triple_v53
end Frankl78
