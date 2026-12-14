import Frankl78.MatchingTangentsV51
namespace Frankl78
set_option maxHeartbeats 10000000

theorem twelve_end_numeric_v51 (k a b N E S : ℕ) (hk : k≤38) (hk' : 36≤k) (hone : S≤1)
    (hs : a+b+N+13=2*k) (he : E+92+4*S≤a+4*k) (hle : N≤E) (hcap : E≤6*N)
    (ht : a^2≤a+2*b+10*N)
    (hc : ∀ i : ℕ, 3*(31*a+5*(2*i+1)*3*a) ≤
      3*(5*12*(i*(i+1)))+2*(max 6 (min (4*a) (a+6))*(E-N)))
    (hq : ∀ i : ℕ, 3*(0*b+2*(2*i+1)*4*b) ≤
      3*((12+5*a)*b+2*12*(i*(i+1)))+104*(E-N))
    (hu : S=0 → ∀ i : ℕ, 4*(31*a+5*(2*i+1)*3*a) ≤
      4*(5*12*(i*(i+1)))+2*(max 11 (a+3)*(E-N)))
    (hv : S=0 → 12*(46*a) ≤ 2*(max 16 (3*(a+3))*(E-N)+48*(a*a-a))) :
    S=0 ∧ a+b≤14 ∧ E-N≤11 ∧ E+38≤2*N := by
  have ha := integer_tangent_v49 a 19
  have h1 : a≤21 := by omega
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have h10 : a≤10 := by
    by_cases h : a≤10
    · exact h
    rw [min_eq_right (by omega),max_eq_right (by omega)] at hc3
    have h2 := Nat.mul_le_mul_left (a+6) (show E-N≤67 by omega)
    omega
  have h3 := hq 3
  have h5 := hq 5
  have h6 := hq 6
  have h7 := hq 7
  have h9 := hq 9
  have h11 := hq 11
  clear hc hq
  have hz : S=0 := by
    by_cases h : S=0
    · exact h
    clear hu hv
    interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 h3 h5 h6 h7 h9 h11 <;> omega
  have hu0 := hu hz 0
  have hu1 := hu hz 1
  have hu2 := hu hz 2
  have hu3 := hu hz 3
  specialize hv hz
  clear hu hc0 hc1 hc2 hc3
  interval_cases a <;> norm_num at hu0 hu1 hu2 hu3 hv h3 h5 h6 h7 h9 h11 <;> omega

#print axioms twelve_end_numeric_v51
end Frankl78
