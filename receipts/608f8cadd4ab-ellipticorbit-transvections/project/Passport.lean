import Std

namespace Passport
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem degree (d m : Nat) (hd : d > 0) (h3 : d = 3*m)
    (k : Nat) (hodd : d = 2*k+1)
    (cost : 3*k+2*m ≤ 2*d) : d = 3 ∨ d = 9 := by omega

theorem sharp (a b c g : Nat) (ha : a ≥ 4) (hb : b ≥ 4)
    (hc : c ≥ 4) (hg : g ≥ 6) (h : a+b+c+g ≤ 18) :
    a = 4 ∧ b = 4 ∧ c = 4 ∧ g = 6 := by omega

variable {K : Type} [Lean.Grind.CommRing K]
theorem invariant (a b c d x y : K) (two : (2 : K) = 0)
    (det : a*d-b*c=1) (hx : x^8=x) (hy : y^8=y) :
    (a*x+b*y)^4 * (c*x+d*y)^4 =
    (a*c)^4*x+(b*d)^4*y+x^4*y^4 := by
  have sq : ∀ u v : K, (u+v)^4 = u^4 + v^4 := by
    intro u v
    grind
  have hd : (a*d)^4 + (b*c)^4 = 1 := by
    rw [← sq]
    have e : a*d+b*c = 1 := by grind
    rw [e]
    grind
  rw [sq,sq]
  grind

theorem independent (u v : K)
    (h : ∀ x y : K, x^4*y^4 = u*x+v*y) : (1:K)=0 := by
  have h₁ := h 1 0
  have h₂ := h 0 1
  have h₃ := h 1 1
  grind

theorem rank (m r : Nat) :
    3*m + (m+r) - 2*(2*m) = r := by omega

end Passport
#print axioms Passport.degree
#print axioms Passport.sharp
#print axioms Passport.invariant
#print axioms Passport.independent
#print axioms Passport.rank
