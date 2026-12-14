import Frankl78.MatchingTangentsV51
namespace Frankl78
set_option maxHeartbeats 5000000

theorem thirteen_bound_v51 (a b N E S : ℕ)
    (hs : a+b+N=58) (he : E+4*S≤a+67) (hle : N≤E) (hcap : E≤7*N)
    (ht : a^2≤a+2*b+10*N)
    (hc : ∀ i : ℕ, 12*(45*a+5*(2*i+1)*3*a) ≤
      12*(5*13*(i*(i+1)))+2*(min (16*a) (max 32 (3*(a+6)))*(E-N)))
    (hu : S≤1 → ∀ i : ℕ, 4*(45*a+5*(2*i+1)*3*a) ≤
      4*(5*13*(i*(i+1)))+2*((a+6)*(E-N)))
    (hq : ∀ i : ℕ, 1*(8*b+2*(2*i+1)*4*b) ≤
      1*((0+5*a)*b+2*13*(i*(i+1)))+30*(E-N))
    (hq' : ∀ M : ℕ, 14≤M → 3*b+5≤4*M → 40+24*S≤3*M →
      ∀ i : ℕ, 1*(8*b+2*(2*i+1)*4*b) ≤
      1*((0+5*a)*b+2*13*(i*(i+1)))+M*(E-N)) :
    2*(a+b)+(E-N)≤35 ∧ E-N≤17 ∧ E+33≤2*N := by
  have ha := integer_tangent_v49 a 19
  have h1 : a≤20 := by omega
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have h10 : a≤10 := by
    by_cases h : a≤10
    · exact h
    rw [max_eq_right (by omega),min_eq_right (by omega)] at hc3
    have h2 := Nat.mul_le_mul_left (3*(a+6)) (show E-N≤74 by omega)
    omega
  have h2 := hq 2
  have h3 := hq 3
  have h5 := hq 5
  have h7 := hq 7
  have h9 := hq 9
  clear hc hq
  by_cases hS : S≤1
  · have hu0 := hu hS 0
    have hu1 := hu hS 1
    have hu2 := hu hS 2
    have hu3 := hu hS 3
    have hb : b≤27 := by
      interval_cases a <;> norm_num at hu0 hu1 hu2 hu3 h5 h7 h9 <;> omega
    have h22 := hq' 22 (by omega) (by omega) (by omega)
    have h22a := h22 3
    have h22b := h22 5
    have h22c := h22 7
    have hsmall : b≤17 := by
      interval_cases a <;> norm_num at hc0 hc1 hu0 hu1 hu2 hu3 h22a h22b h22c <;> omega
    by_cases h : S=0
    · have h14 := hq' 14 (by omega) (by omega) (by omega)
      have h14a := h14 2
      have h14b := h14 3
      have h14c := h14 5
      interval_cases a <;> norm_num at hc0 hc1 hu0 hu1 hu2 hu3 h14a h14b h14c <;> omega
    · interval_cases a <;> norm_num at hc0 hc1 hu0 hu1 hu2 hu3 h22a h22b h22c <;> omega
  interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 h2 h3 h5 h7 h9 <;> omega

#print axioms thirteen_bound_v51
end Frankl78
