import Std
namespace Polar
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem normParity (m d s y b a c e δ : Int) (hm : m%2=1)
    (hy : y=1+252*(2*b-2)+126*a+168*c+224*e)
    (hd : δ%28=0) (adj : δ=1+m*m+28*m-7*d-8*s-y) :
    d%2=1 := by
  have hm' : (m*m)%2=1 := by rw [Int.mul_emod, hm]; decide
  omega

theorem unitCase (t d : Int) (hd : d%2=1) :
    t%2=1 ∨ (t*t-d)%2=1 := by
  by_cases ht : t%2=1
  · exact Or.inl ht
  · have e : t%2=0 := by omega
    have m : (t*t)%2=0 := by rw [Int.mul_emod,e];decide
    omega

theorem characters :
    1+63+216+56+168=504 ∧ 7^2+63+56*4+168=504 ∧
    8^2+216+56+168=504 ∧ (7*8+56*2:Int)=168 ∧
    (2-4:Int)=2*(-1)+2*0 ∧ (2-8:Int)=2*(-2)+2*(-1) ∧
    56*8=168*2+56*2 ∧ 168*2=56*6 ∧ 63*4=252 := by decide

variable {K : Type} [Lean.Grind.CommRing K]
theorem cube (t n z : K) (h : z^2-t*z+n=0) :
    z^3=(t^2-n)*z-t*n ∧ (t-z)*z=n := by grind

theorem flex (a b : K) (t : K) (h : t*b=a^3-27*b) :
    (a*(a^3-24*b))^3 = b^4*(t+27)*(t+3)^3 ∧
    b^3*(a^3-27*b) = b^4*t := by grind

theorem factor (u v : K) :
    (u^3-8*u^2*v+5*u*v^2+v^3) =
       (u-v)^3-5*(u-v)^2*v-8*(u-v)*v^2-v^3 := by grind

theorem tate (u v : K) :
    let a := v^2-u*(u-v)
    let b := -u^2*(u-v)*v
    let c := -u^2*(u-v)*v^3
    let d := a^2+4*b
    let e := a*c
    let f := c^2
    (-(d^2)*b*c^2-8*e^3-27*f^2+9*d*e*f) =
      (u*v*(u-v))^7*(u^3-8*u^2*v+5*u*v^2+v^3) := by
  grind

theorem valuations (n e x : Int) (hv : -7*n*e=3*x)
    (he : e%3≠0) : n%3=0 := by
  have h : (n*e)%3=0 := by
    have a : -7*(n*e)=3*x := by grind
    omega
  rw [Int.mul_emod] at h
  have a : e%3=1 ∨ e%3=2 := by omega
  rcases a with h1|h1 <;> rw [h1] at h <;> omega

#print axioms normParity
#print axioms unitCase
#print axioms characters
#print axioms cube
#print axioms flex
#print axioms factor
#print axioms tate
#print axioms valuations
end Polar
