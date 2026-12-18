import Std
namespace InnerHurwitz
set_option autoImplicit false
set_option maxHeartbeats 8000000
variable {K : Type} [Lean.Grind.CommRing K]
def N (s : K) := s^3-3*s^2-9*s+3
def H (s : K) := s^3+13*s^2-9*s-13
def F (x : K) := 2401*x^5-441*x^4-3366*x^3+2430*x^2-2187*x+2187
def R (x : K) := (49*x^2+6*x+9)*(x+3)
def D (x : K) :=
  x*(x-1)*(3*(12005*x^4-1764*x^3-10098*x^2+4860*x-2187)*R x+
    F x*(147*x^2+306*x+27))-(11*x-9)*F x*R x

theorem belyi (x : K) :
    (F x)^3 * R x - (D x)^2 = 2^30 * 3^9 * x^9 * (x-1)^2 := by
  unfold D F R; grind

theorem wronskian (s : K) :
    (3*s^2-6*s-9)*H s-N s*(3*s^2+26*s-9)=16*(s^2+3)^2 := by
  unfold N H; grind

theorem branch (s : K) (h : s^2+3=0) :
    49*N s=(-3+12*s)*H s := by unfold N H; grind

theorem deck (s : K) :
    (s-3)^3-3*(s-3)^2*(s+1)-9*(s-3)*(s+1)^2+3*(s+1)^3= -8*N s ∧
    (s-3)^3+13*(s-3)^2*(s+1)-9*(s-3)*(s+1)^2-13*(s+1)^3= -8*H s := by
  unfold N H; grind

theorem cusp7 (t : K) (h : t^3+t^2-2*t-1=0) :
    H (3+2*t-4*t^2)=0 := by unfold H; grind

theorem cusp9 (t : K) (h : t^3-3*t+1=0) : N (1-2*t)=0 := by unfold N; grind

theorem invariant (f r d : K) :
    4*(-3*f*r)^3*(f^3*r-d^2)=f^3*r*(4*(-3*f*r)^3+27*(-2*r*d)^2) := by grind

#print axioms belyi
#print axioms wronskian
#print axioms branch
#print axioms deck
#print axioms cusp7
#print axioms cusp9
#print axioms invariant
end InnerHurwitz
