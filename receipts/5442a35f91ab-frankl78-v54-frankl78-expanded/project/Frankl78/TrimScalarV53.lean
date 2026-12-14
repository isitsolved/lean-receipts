import Frankl78.ElevenTrimNumericV51
namespace Frankl78
set_option maxHeartbeats 25000000
set_option maxRecDepth 8000
theorem trim_bound_v53 (a b N E t r k : ℕ)
    (hk : k=37 ∨ k=38) (hs : a+b+N+12=2*k+t)
    (he : E+4*t+4*r+77≤a+3*k) (he' : E+81≤a+3*k)
    (hle : N≤E) (ht : a^2≤a+2*b+10*N) (hq : b^2≤47*E+b)
    (hq' : b^2+50*N≤70*E+b)
    (hc : ∀ i : ℕ, 21*a+5*(2*i+1)*3*a ≤ 55*(i*(i+1))+
      10*t*a+8*r*a+(a+6)*(E-N)) :
    t+r≤2 ∧ a≤11 := by
  have ha := integer_tangent_v49 a 20
  have h1 : a≤23 := by omega
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have hc4 := hc 4
  have hb35 := integer_tangent_v49 b 35
  have hb38 := integer_tangent_v49 b 38
  have hb40 := integer_tangent_v49 b 40
  have hb42 := integer_tangent_v49 b 42
  have hb44 := integer_tangent_v49 b 44
  have hb46 := integer_tangent_v49 b 46
  clear hc
  interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 hc4 ht <;> omega

theorem trim_end_v53 (a b N E t r k : ℕ)
    (hk : k=37 ∨ k=38) (hs : a+b+N+12=2*k+t)
    (he : E+4*t+4*r+77≤a+3*k) (he' : E+81≤a+3*k)
    (hle : N≤E) (ht : a^2≤a+2*b+10*N) (hq : b^2≤47*E+b)
    (hq' : b^2+50*N≤70*E+b)
    (hc : ∀ i : ℕ, 21*a+5*(2*i+1)*3*a ≤ 55*(i*(i+1))+
      10*t*a+8*r*a+(a+6)*(E-N))
    (hQ : 2*(2*14+1)*4*b ≤ (24+12*t+5*a)*b+22*(14*(14+1))+
      (8*r*N+(46+18*r)*(E-N))) : False := by
  obtain ⟨hr,ha⟩ := trim_bound_v53 a b N E t r k hk hs he he' hle ht hq hq' hc
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have hb40 := integer_tangent_v49 b 40
  have hb44 := integer_tangent_v49 b 44
  clear hc ht
  have hb42 := integer_tangent_v49 b 42
  have hb46 := integer_tangent_v49 b 46
  have hb38 := integer_tangent_v49 b 38
  have ht2 : t≤2 := by omega
  have hr2 : r≤2 := by omega
  interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 <;>
    first | omega | (interval_cases t <;> interval_cases r <;> norm_num at hQ <;> omega)
#print axioms trim_end_v53
end Frankl78
