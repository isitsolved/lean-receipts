import Std
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace Trigonal
variable {R : Type} [Lean.Grind.CommRing R]

def cubic (x y z w : R) : R :=
  -x^3-x^2*y+2*x^2*z+x^2*w+5*x*y^2+6*x*y*z-x*y*w-2*x*z*w+
  4*y^3+y^2*z-3*y*z^2+y*z*w-z^3+z^2*w
def A (t : R) : R := 28+7*t-t^2
def B (t : R) : R := 343+392*t+126*t^2+14*t^3+t^4
def C (t : R) : R := 343*t+343*t^2+98*t^3+7*t^4
def G (t l : R) := l^3+A t*l^2+B t*l+C t
def e (t : R) : R := 3*t^2+49*t+147
def d (t : R) : R := 49*t*(t+3)
def quartic (t : R) : R := 6*t^4+119*t^3+833*t^2+2646*t+3087
def J (t : R) : R := 3*d t^2-2*A t*d t*e t+B t*e t^2

theorem substitution (t l : R) :
  cubic (t^2+14+7*t-l) l (t^2+7+7*t) (-t^2+7+l) = G t l := by
  unfold cubic G A B C
  grind

theorem noRoot : ∀ i : Fin 3, G (1:Int) i.val % 3 ≠ 0 := by
  decide +kernel

theorem norm (t : R) :
  d t^3-A t*d t^2*e t+B t*d t*e t^2-C t*e t^3 = 7*t^2*quartic t^2 := by
  unfold quartic A B C d e
  grind

theorem coprime (t : R) :
  J t*(182284263+118977916407*t+57151474870*t^2+10547392429*t^3+614550702*t^4)
  -t*quartic t*(286386486223425+362525658170102*t+189135733799418*t^2+
   53227440668738*t^3+8585797382897*t^4+795795377489*t^5+40556754399*t^6+921826053*t^7)
  = 1351070359234281 := by
  unfold J quartic A B d e
  grind

theorem derivative (l t : R) (h : e t*l+d t=0) :
   e t^2*(3*l^2+2*A t*l+B t) = J t := by
  unfold J
  grind

theorem quotient (a b c : R) :
   (a+b*c)^2=a^2+2*a*b*c+b^2*c^2 := by grind

theorem project (s : R) :
   (1+s+s^5)*(1+s+s^3)=(1+s+s^2+s^3+s^4+s^5+s^6)+s*(s^7-1)+2*s := by
  grind

theorem signs :
  (23*35*35:Nat)^35 % 71=70 ∧ (62*19*23:Nat)^35 % 71=1 := by
  decide +kernel
#print axioms substitution
#print axioms noRoot
#print axioms norm
#print axioms coprime
#print axioms derivative
#print axioms quotient
#print axioms project
#print axioms signs
end Trigonal
