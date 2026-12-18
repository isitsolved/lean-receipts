import Std
namespace Separation
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {R : Type} [Lean.Grind.CommRing R]
def iv (k q w : R) :=
  (32*k^3-108*w+36*q*k)^2+81*(4*k^2*q^2+4*q^3-108*w^2+72*q*k*w)
def pv (k q w : R) := 3*q^2-36*k*w+4*k^2*q
theorem eliminate (k q w : R) :
    1296*k^2*iv k q w - 324*(8*k^2+3*q)^4 =
    pv k q w * (36*k^2*(6912*k^2+1944*q)-2916*(36*k*w+3*q^2+4*k^2*q)) := by
  unfold iv pv
  grind
theorem reduceP (k q w : R) :
    3*pv k q w = (3*q+8*k^2)*(3*q-4*k^2) + 32*k^4 - 108*k*w := by
  unfold pv
  grind
def disc (k a b : R) := 4*k^3*b-9*a^2*k^2+27*b^2-54*a*k*b+108*a^3
theorem translate (r A B : R) :
    let f := r^3+A*r+B
    disc (3*r^2+A) (r*f) (f^2) = f^2*(4*A^3+27*B^2) := by
  dsimp [disc]
  grind
theorem vanish (k a b : R)
    (ha : 36*a = -5*k^2) (hb : 27*b = k^3) :
    46656*disc k a b = 0 := by
  have eq : 46656*disc k a b =
    6912*k^3*(27*b) - 324*(36*a)^2*k^2 + 1728*(27*b)^2 -
    2592*(36*a)*k*(27*b) + 108*(36*a)^3 := by
      unfold disc
      grind
  rw [eq,ha,hb]
  grind
theorem node (r a : R) :
    let k := 3*r^2-3*a^2
    let f := r^3-3*a^2*r+2*a^3
    let q := 12*r*f-k^2
    iv k q (8*f^2) = 11664*a^2*(r-a)^6*(3*r+5*a)^4 := by
  dsimp [iv]
  grind
#print axioms eliminate
#print axioms reduceP
#print axioms translate
#print axioms vanish
#print axioms node
end Separation
