import Std
namespace MatchThree
set_option autoImplicit false
set_option maxHeartbeats 3000000
def R (u v : Int) :=
  (25*u^6+32*u^5*v-8*u^4*v^2-46*u^3*v^3-4*u^2*v^4+4*u*v^5-11*v^6)*
   (((u+v)^2%81)^53%81)%81
def W (u v : Int) :=
  (v^8-236*u*v^7+1666*u^2*v^6-3360*u^3*v^5+3395*u^4*v^4-1736*u^5*v^3+
    42*u^6*v^2+228*u^7*v+u^8)%81
def S (u v : Int) :=
  -3*u^7-7*u^6*v+8*u^4*v^3+6*u^3*v^4-u^2*v^5-3*u*v^6-v^7
def basic (u v : Int) :=
  (u+v)%3 != 0 && R u v %3==1 && W u v %3==1 &&
  (R u v ^2-W u v)%9 != 0 && ((u-v)*S u v)%3==0
theorem smooth : ∀ i : Fin 3,
    let a : Int := 3*i.val
    basic (1+a) 1 && basic 1 a := by decide +kernel
def inv (x : Int) := ((x%27)^17)%27
def check (u v : Int) (small : Bool) :=
  let w := W u v
  let a := (w^14)%27
  let f := (4*u^2-3*v^2)*(((u-v)*S u v)/3)^2*inv (4*(u+v)^6)%27
  let l := ((R u v ^2-w)/3)*inv 16%27
  let z := (l^2*inv (4*f)-3*R u v*inv 2)%27
  basic u v && (a^2-w)%27==0 && a%3==1 &&
    (f%3==0 || (z%3==1 && ([4,5] : List Int).all fun j =>
      let k := (4*z*inv (j*j*a)+5)%27
      (if small then k%9 != 0 else k != 0)))
theorem first : ∀ i : Fin 27,
    let b : Int := i.val
    (b%9=4 ∨ b%9=5) →
      check (1+3*b) 1 true && check 1 (3*b) true := by decide +kernel
theorem deep : check 1 1 false && check 1 0 false := by decide +kernel

theorem signs : ∀ i : Fin 9,
    let b : Int := i.val
    let x := 1+3*b
    let y := 3*b
    (x*b*(x^3-8*x^2+5*x+1)^7)%9=(-b)%9 ∧
    (b*(1-y)*(1-8*y+5*y^2+y^3)^7)%9=b := by decide +kernel

#print axioms smooth
#print axioms first
#print axioms deep
#print axioms signs
end MatchThree
