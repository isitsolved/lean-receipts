import Frankl78.MainV50
namespace Frankl78
set_option maxHeartbeats 28000000
set_option maxRecDepth 6000

theorem trim12_nums_v53 (a b N E t r : ℕ)
    (hs : a+b+N=61+t)
    (he : E+4*r+3*t+max 4 (7*t)≤a+56)
    (he' : E+4≤a+56+5*t-4)
    (hle : N≤E) (ht : a^2≤a+2*b+10*N) (hq : b^2≤47*E+b) (hq' : b^2+50*N≤70*E+b)
    (hc : ∀ i : ℕ, 3*(33*a+5*(2*i+1)*3*a) ≤ 3*(60*(i*(i+1))+10*t*a)+
       2*(max (6*r) (a+6)*(E-N)))
    (hw : ∀ i : ℕ, 2*(2*(2*i+1)*4*b) ≤ 2*((8+12*t+5*a)*b+24*(i*(i+1)))+
      max 70 (40+21*r)*(E-N)) : False := by
  have ha := integer_tangent_v49 a 20
  have h1 : a≤24 := by omega
  have h2 : t≤7 := by omega
  have h3 : r≤18 := by omega
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have hc4 := hc 4
  have hb34 := integer_tangent_v49 b 34
  have hb38 := integer_tangent_v49 b 38
  have hb40 := integer_tangent_v49 b 40
  have hb42 := integer_tangent_v49 b 42
  have hb44 := integer_tangent_v49 b 44
  have hb46 := integer_tangent_v49 b 46
  have hb48 := integer_tangent_v49 b 48

  clear hc
  have hh : a≤10 ∧ t≤2 ∧ r≤7 := by
    clear hw
    have hE : E-N≤a+56-4*r-10*t := by omega
    have hhit := Nat.mul_le_mul_left (6*r) (show E-N≤a+56-4*r-10*t by omega)
    by_cases hx : 6*r≤a+6
    · rw [max_eq_right hx] at hc0 hc1 hc2 hc3 hc4
      interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 hc4 ht <;> omega
    rw [max_eq_left (by omega)] at hc0 hc1 hc2 hc3 hc4
    interval_cases r <;> norm_num at hc0 hc1 hc2 hc3 hc4 <;>
      first | omega | (interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 hc4 ht <;> omega)
  obtain ⟨ha',ht',hr'⟩ := hh
  have hw4 := hw 4
  have hw7 := hw 7
  have hw10 := hw 10
  have hw13 := hw 13
  have hw15 := hw 15

  clear hw h1 h2 h3
  interval_cases r <;> norm_num at hc0 hc1 hc2 hc3 hc4 hw4 hw7 hw10 hw13 hw15 <;>
    interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 hc4 ht <;>
      first | omega | (interval_cases t <;> norm_num at hw4 hw7 hw10 hw13 hw15 <;> omega)
#print axioms trim12_nums_v53
end Frankl78
