import Frankl78.MatchingTangentsV51
namespace Frankl78
set_option maxHeartbeats 3500000

theorem thirteen_numeric_v51 (a b N E : ℕ)
    (hs : a+b+N=56) (he : E≤a+58) (hle : N≤E) (hcap : E≤7*N)
    (ht : a^2≤a+2*b+10*N)
    (hc : ∀ i : ℕ, 12*(47*a+5*(2*i+1)*3*a) ≤
      12*(5*13*(i*(i+1)))+2*(min (16*a) (max 32 (3*(a+6)))*(E-N)))
    (hq : ∀ i : ℕ, 1*(12*b+2*(2*i+1)*4*b) ≤
      1*((0+5*a)*b+2*13*(i*(i+1)))+30*(E-N)) :
    a+b≤9 ∧ E-N≤11 ∧ E+36≤2*N := by
  have ha := integer_tangent_v49 a 19
  have h1 : a≤19 := by omega
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have h8 : a≤8 := by
    by_cases h : a≤8
    · exact h
    rw [max_eq_right (by omega),min_eq_right (by omega)] at hc3
    have h2 := Nat.mul_le_mul_left (3*(a+6)) (show E-N≤66 by omega)
    omega
  have h3 := hq 3
  have h7 := hq 7
  have h11 := hq 11
  clear hc hq
  interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 h3 h7 h11 <;> omega

#print axioms thirteen_numeric_v51
end Frankl78
