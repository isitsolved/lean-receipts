import Std
namespace Addition
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {K : Type} [Lean.Grind.CommRing K]
def F (A B x : K) := x^3+A*x+B
def den (x y : K) := (x-y)^2
def chord (x y t : K) := t^2-(x+y)*den x y
def S (A B x y : K) := 2*((x+y)*(x*y+A)+2*B)
def T (A B x y : K) := (x*y-A)^2-4*B*(x+y)

theorem sum (A B x y u v : K) (hp : u^2=F A B x) (hq : v^2=F A B y) :
    chord x y (u-v)+chord x y (u+v)=S A B x y := by
  unfold chord den S
  unfold F at hp hq
  grind

theorem product (A B x y u v : K) (hp : u^2=F A B x) (hq : v^2=F A B y) :
    chord x y (u-v)*chord x y (u+v)=den x y*T A B x y := by
  unfold chord den T
  unfold F at hp hq
  grind

theorem diagonalSum (A B x : K) : S A B x x=4*F A B x := by
  unfold S F
  grind

theorem diagonalProduct (A B x : K) :
    T A B x x=(3*x^2+A)^2-8*x*F A B x := by
  unfold T F
  grind

#print axioms sum
#print axioms product
#print axioms diagonalSum
#print axioms diagonalProduct
end Addition
