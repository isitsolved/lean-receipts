import Frankl78.MainV50

/-! Scalar bounds on a root with 65 members on ten points. The crown
shortfall can only be one or three. In either case very little rank
remains above level five in the part outside the crown. -/
namespace Frankl78
set_option maxHeartbeats 8000000

theorem ten_parameters_v51 (a b E N S D : ℕ)
    (hs : a+b+N=53) (hb : E+D≤a+8+S) (hn : N≤E)
    (ht : 3*a^2≤3*a+6*b+30*N+10*S)
    (hq : b^2+50*N≤70*E+70*S+b)
    (hl : 3*S≤D) (hl' : D≤8 → 5*S≤D) (h5 : 5≤D) :
    14≤a ∧ ((S=1 ∧ E≤N+5) ∨ (S=3 ∧ E≤N+4)) := by
  have ha := integer_tangent_v49 a 14
  have ha' := integer_tangent_v49 a 15
  have hb' := integer_tangent_v49 b 26
  have hc := integer_tangent_v49 b 25
  have hd := integer_tangent_v49 b 22
  have hf := integer_tangent_v49 b 20
  have hg := integer_tangent_v49 b 21
  have hu := integer_tangent_v49 b 16
  have ht' : 51*b ≤ b^2+651 := by omega
  have h17 : a≤18 := by omega
  have h13 : 12≤a := by omega
  interval_cases a <;> norm_num at ht <;> omega

#print axioms ten_parameters_v51
end Frankl78
