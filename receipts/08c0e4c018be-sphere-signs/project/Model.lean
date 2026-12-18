import Std

namespace SphereModel
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def a (x : Rat) := 2-3*x
def b (x : Rat) := -2+2*x-x^2+2*x^3
def c (x : Rat) := -x^2+x^3-x^4
def e (x : Rat) := 1-x+3*x^2
def p (x : Rat) := -2*x+3*x^2-4*x^3
def q (x : Rat) := -x^3+5*x^4/4
def F (x y : Rat) := a x*y^2+b x*y+c x
def G (x y : Rat) := -y^3+e x*y^2+p x*y+q x
def Q (x : Rat) := 5*x^4-16*x^3+28*x^2-24*x+8

private theorem sq (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := Rat.mul_nonneg h h
    rw [show x^2=x*x by grind]
    exact this
  · have hn : 0 ≤ -x := by grind
    rw [show x^2=(-x)*(-x) by grind]
    exact Rat.mul_nonneg hn hn

theorem noRoot (x : Rat) : Q x ≠ 0 := by
  have e : Q x = (x^2)^2+4*((x-1)^2)^2+4*(x-1)^2 := by unfold Q; grind
  have h := sq (x^2)
  have k := sq ((x-1)^2)
  have m := sq (x-1)
  intro z
  have u : (x^2)^2=0 := by grind
  have v : (x-1)^2=0 := by grind
  grind

theorem eliminate (a b c e p q y : Rat)
    (f : a*y^2+b*y+c=0) (g : -y^3+e*y^2+p*y+q=0) :
    let h := a*e+b
    let H := a*(a*p+c)-b*h
    let I := a^2*q-c*h
    a*I^2-b*I*H+c*H^2=0 := by
  intro h H I
  have lin : H*y+I=0 := by
    have r : H*y+I=(a*y-h)*(a*y^2+b*y+c)+a^2*(-y^3+e*y^2+p*y+q) := by
      unfold H I h
      grind
    rw [r,f,g]
    grind
  rw [show I=-(H*y) by grind,
    show a*(-(H*y))^2-b*(-(H*y))*H+c*H^2=H^2*(a*y^2+b*y+c) by grind,f]
  grind

theorem factor (x : Rat) :
    let h := a x*e x+b x
    let H := a x*(a x*p x+c x)-b x*h
    let I := (a x)^2*q x-c x*h
    a x*I^2-b x*I*H+c x*H^2=49/16*x^6*(2-3*x)^2*(x-2)*Q x := by
  dsimp only [a,b,c,e,p,q,Q]
  grind

theorem casesXY (x y : Rat) (hf : F x y=0) (hg : G x y=0) :
    (x=0 ∧ (y=0 ∨ y=1)) ∨ (x=2 ∧ y=2) := by
  have z := eliminate (a x) (b x) (c x) (e x) (p x) (q x) y hf hg
  have t := (factor x).symm.trans z
  have nr := noRoot x
  have hx : x=0 ∨ x=2/3 ∨ x=2 := by
    simp only [Rat.mul_eq_zero] at t
    grind
  unfold F a b c at hf
  unfold G e p q at hg
  rcases hx with rfl|rfl|rfl
  · left
    have h : y*(y-1)=0 := by grind
    have := Rat.mul_eq_zero.mp h
    grind
  · have h : y= -2/3 := by grind
    rw [h] at hg
    grind
  · right
    grind

private theorem vanish (a b c d e f g h i : Rat)
    (u : ∀ t : Rat, a*t^8+b*t^7+c*t^6+d*t^5+e*t^4+f*t^3+g*t^2+h*t+i=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 := by
  have v₀ := u 0
  have v₁ := u 1
  have v₂ := u 2
  have v₃ := u 3
  have v₄ := u 4
  have w₁ := u (-1)
  have w₂ := u (-2)
  have w₃ := u (-3)
  have w₄ := u (-4)
  clear u
  grind

def Identity (A B C D E x y z w : Rat) :=
  ∀ t : Rat, t^9+A*t^8+B*t^7-C*t^2-D*t-E =
    (t-1)*(t^4+x*t^3+y*t^2+z*t+w)^2

theorem coefficients (A B C D E x y z w : Rat) (h : Identity A B C D E x y z w) :
    A=2*x-1 ∧ B=x^2+2*y-2*x ∧ C=2*y*w+z^2-2*z*w ∧ D=2*z*w-w^2 ∧ E=w^2 ∧
    z=x^2/2+y-x*y ∧ w=z+x*y-x*z-y^2/2 ∧ F x y=0 ∧ G x y=0 := by
  have v := vanish (2*x-1-A) (x^2+2*y-2*x-B) (2*z+2*x*y-x^2-2*y)
    (2*w+2*x*z+y^2-2*z-2*x*y) (2*x*w+2*y*z-2*w-2*x*z-y^2)
    (2*y*w+z^2-2*x*w-2*y*z) (C+2*z*w-2*y*w-z^2) (D+w^2-2*z*w) (E-w^2)
    (by intro t; have := h t; clear h; grind)
  clear h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := v
  have hz : z=x^2/2+y-x*y := by grind
  have hw : w=z+x*y-x*z-y^2/2 := by grind
  refine ⟨by grind,by grind,by grind,by grind,by grind,hz,hw,?_,?_⟩
  · rw [hw,hz] at h₅
    unfold F a b c
    grind
  · rw [hw,hz] at h₆
    unfold G e p q
    grind

theorem classify (A B C D E x y z w : Rat)
    (h : Identity A B C D E x y z w) (nondeg : E ≠ 0) :
    (x=0 ∧ y=1 ∧ z=1 ∧ w=1/2 ∧ A= -1 ∧ B=2 ∧ C=1 ∧ D=3/4 ∧ E=1/4) ∨
    (x=2 ∧ y=2 ∧ z=0 ∧ w=2 ∧ A=3 ∧ B=4 ∧ C=8 ∧ D= -4 ∧ E=4) := by
  obtain ⟨hA,hB,hC,hD,hE,hz,hw,hf,hg⟩ := coefficients A B C D E x y z w h
  clear h
  rcases casesXY x y hf hg with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ <;> grind

theorem models : Identity (-1) 2 1 (3/4) (1/4) 0 1 1 (1/2) ∧
    Identity 3 4 8 (-4) 4 2 2 0 2 := by
  constructor <;> intro t <;> grind

-- Reversing the source and interchanging zero and infinity on the target.
theorem reversal (t u : Rat) (hu : t*u=1) :
    (t^7*(t^2+3*t+4))*(u^7*(u^2-u+2))=(8*t^2-4*t+4)*(u^2+3*u/4+1/4) := by
  grind

#print axioms classify
#print axioms models
#print axioms reversal
#print axioms casesXY
#print axioms noRoot
#print axioms eliminate
#print axioms factor
#print axioms coefficients
end SphereModel
