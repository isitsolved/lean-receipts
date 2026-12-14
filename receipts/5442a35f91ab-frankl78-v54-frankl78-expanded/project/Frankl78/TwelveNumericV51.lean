import Frankl78.MainV50
namespace Frankl78
set_option maxHeartbeats 1500000

/-- Two tangents for the quad count, together with the triple estimate and the
rank cap of ten for residual rows, exclude both 67 and 69 members. -/
theorem twelve_numeric_v51 (a b N E : ℕ) (hs : a+b+N≤55)
    (he : E+70≤a+2*(a+b+N)) (hle : N≤E) (hcap : E≤6*N)
    (ht : a^2≤a+2*b+10*N)
    (hc : 78*a≤max 12 (a+6)*(E-N))
    (hq : ∀ i : ℕ, 8*b+(2*i+1)*4*b≤4*a*b+12*(i*(i+1))+41*(E-N)) : False := by
  have ha := integer_tangent_v49 a 19
  have h1 : a≤19 := by omega
  have h6 : a≤6 := by
    by_contra! h
    rw [max_eq_right (by omega)] at hc
    have h2 := hc.trans (Nat.mul_le_mul_left (a+6) (show E-N≤49 by omega))
    have h3 := hc.trans (Nat.mul_le_mul_left (a+6) (show E-N≤41 by omega))
    omega
  rw [max_eq_left (by omega)] at hc
  have h7 := hq 7
  have h11 := hq 11
  interval_cases a <;> norm_num at h7 h11 <;> omega

#print axioms twelve_numeric_v51
end Frankl78
