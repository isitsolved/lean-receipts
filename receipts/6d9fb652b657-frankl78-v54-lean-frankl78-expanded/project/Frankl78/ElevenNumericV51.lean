import Frankl78.ElevenQuadV51

/-! Scalar closure for all eleven-point matching crowns. The first
exceptional row is cheaper when no pair is omitted. There is an additional
four-unit saving in the residual rank budget per omitted pair. -/
namespace Frankl78
set_option maxHeartbeats 5500000

def elevenTripleV51 (S a : ℕ) := if S=0 then a+6 else max 16 (a+6)

theorem eleven_numeric_v51 (k a b N E S : ℕ) (hk : k≤38) (hs : a+b+N+12=2*k)
    (he : E+73+4*S≤a+3*k) (hle : N≤E) (hcap : E≤5*N)
    (ht : a^2≤a+2*b+10*N)
    (hc : ∀ i : ℕ, 21*a+5*(2*i+1)*3*a ≤ 55*(i*(i+1))+elevenTripleV51 S a*(E-N))
    (hq : ∀ i : ℕ, 2*(2*i+1)*4*b≤(24+5*a)*b+22*(i*(i+1))+
      (elevenBaseV51 S*N+elevenSlopeV51 S*(E-N))) : False := by
  have ha := integer_tangent_v49 a 19
  have h1 : a≤21 := by omega
  have hc1 := hc 1
  have hc2 := hc 2
  have h10 : a≤10 := by
    by_cases h : a≤10
    · exact h
    have hh : 11≤a := by omega
    rw [show elevenTripleV51 S a=a+6 by simp [elevenTripleV51,max_eq_right (show 16≤a+6 by omega)]] at hc2
    have h2 := Nat.mul_le_mul_left (a+6) (show E-N≤49 by omega)
    have hmid := Nat.mul_le_mul_left (a+6) (show E-N≤43 by omega)
    have h3 := Nat.mul_le_mul_left (a+6) (show E-N≤42 by omega)
    omega
  have h9 := hq 9
  have h11 := hq 11
  have h13 := hq 13
  clear hc hq
  rcases lt_trichotomy S 1 with h|h|h
  · have h0 : S=0 := by omega
    simp only [elevenBaseV51,elevenSlopeV51,elevenTripleV51,h0,if_true] at hc1 hc2 h9 h11 h13
    interval_cases a <;> norm_num at hc1 hc2 h9 h11 h13 <;> omega
  · simp only [elevenBaseV51,elevenSlopeV51,elevenTripleV51,h,if_true,
      show (1:ℕ)≠0 by decide,if_false,max_eq_left (show a+6≤16 by omega)] at hc1 hc2 h9 h11 h13
    interval_cases a <;> norm_num at h9 h11 h13 <;> omega
  · simp only [elevenBaseV51,elevenSlopeV51,elevenTripleV51,show S≠0 by omega,
      show S≠1 by omega,if_false,max_eq_left (show a+6≤16 by omega)] at hc1 hc2 h9 h11 h13
    interval_cases a <;> norm_num at h9 h11 h13 <;> omega

#print axioms eleven_numeric_v51
end Frankl78
