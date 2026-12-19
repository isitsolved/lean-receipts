import Frankl78.MainV50
namespace Frankl78
set_option maxHeartbeats 3000000

theorem gap_numeric_v51 (a b N E m : ℕ) (hm : 1≤m)
    (hs : a+b+N=58) (he : E+4*m≤a+28) (hle : N≤E) (hcap : E≤5*N)
    (ht : a^2≤a+2*b+10*N) (hq : b^2≤47*E+b) (hq' : b^2+50*N≤70*E+b)
    (hc : ∀ i : ℕ, 27*a+5*(2*i+1)*3*a ≤ 55*(i*(i+1))+
      max (if m≤1 then 8 else 32) (a+6)*(E-N)) : False := by
  have ha := integer_tangent_v49 a 19
  have h1 : a≤20 := by omega
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hb31 := integer_tangent_v49 b 31
  have hb32 := integer_tangent_v49 b 32
  have hb33 := integer_tangent_v49 b 33
  have hb34 := integer_tangent_v49 b 34
  have hb35 := integer_tangent_v49 b 35
  have hb36 := integer_tangent_v49 b 36
  have hb37 := integer_tangent_v49 b 37
  have hb38 := integer_tangent_v49 b 38
  by_cases h : m≤1
  · rw [if_pos h] at hc0 hc1 hc2
    have h8 : a≤8 := by
      by_cases h' : a≤8
      · exact h'
      rw [max_eq_right (by omega)] at hc2
      have := Nat.mul_le_mul_left (a+6) (show E-N≤35 by omega)
      omega
    interval_cases a <;> norm_num at hc0 hc1 hc2 <;> omega
  · rw [if_neg h,max_eq_left (by omega)] at hc0 hc1 hc2
    omega

#print axioms gap_numeric_v51
end Frankl78
