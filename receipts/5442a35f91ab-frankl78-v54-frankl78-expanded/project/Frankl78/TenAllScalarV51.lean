import Frankl78.TenScalarV51

/-! A linear certificate for all normalized roots on ten points. With
the rank-three count fixed there are only linear inequalities left. -/
namespace Frankl78
set_option maxHeartbeats 12000000

theorem ten_all_scalar_v51 (k a b E N S l r H : ℕ)
    (hk : k≤38) (hs : a+b+N+11=2*k) (hb : E+56+2*S≤a+2*k) (hn : N≤E)
    (ht : 3*a^2≤3*a+6*b+30*N+10*S)
    (hq : b^2+50*N≤70*E+70*S+b)
    (hc : 2*l+r≤S) (hH : H+N≤E+l) (hH' : H≤N+l)
    (hcharge : 73*a ≤ 500 + a*(5*l+4*r) + H*(a+6)) : False := by
  have ha := integer_tangent_v49 a 20
  have hb25 := integer_tangent_v49 b 25
  have hb35 := integer_tangent_v49 b 35
  have hb38 := integer_tangent_v49 b 38
  have hlo : 10≤a := by omega
  have hhi : a≤21 := by omega
  have hS : S≤15 := by omega
  interval_cases a <;> norm_num at ht hcharge <;> first | omega | (interval_cases S <;> omega)

#print axioms ten_all_scalar_v51
end Frankl78
