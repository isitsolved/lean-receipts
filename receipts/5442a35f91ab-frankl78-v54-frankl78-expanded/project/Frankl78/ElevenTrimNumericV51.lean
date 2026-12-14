import Frankl78.MainV50
namespace Frankl78
set_option maxHeartbeats 6500000

theorem eleven_trim_numeric_v51 (a b N E t r : ℕ)
    (ht12 : t≤12) (hs : a+b+N=60+t) (he : E+4*t+4*r≤a+31) (he' : E≤a+27)
    (hle : N≤E) (ht : a^2≤a+2*b+10*N) (hq : b^2≤47*E+b)
    (hq' : b^2+50*N≤70*E+b)
    (hc : ∀ i : ℕ, 25*a+5*(2*i+1)*3*a ≤ 55*(i*(i+1))+
      10*t*a+8*r*a+(a+6)*(E-N)) : False := by
  have ha := integer_tangent_v49 a 20
  have h1 : a≤22 := by omega
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hb32 := integer_tangent_v49 b 32
  have hb34 := integer_tangent_v49 b 34
  have hb35 := integer_tangent_v49 b 35
  have hb36 := integer_tangent_v49 b 36
  have hb37 := integer_tangent_v49 b 37
  have hb38 := integer_tangent_v49 b 38
  have hb39 := integer_tangent_v49 b 39
  have hb40 := integer_tangent_v49 b 40
  have hb42 := integer_tangent_v49 b 42
  interval_cases a <;> norm_num at hc0 hc1 hc2 ht <;> omega

#print axioms eleven_trim_numeric_v51
end Frankl78
