import Std

namespace Gram
open Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {K : Type} [Field K]

def D (x y z : K) := 1+2*x*y*z-x^2-y^2-z^2
def Q (a b c : K) := (a+b+c)^2-2*(a^2+b^2+c^2)
def param (a b c w : K) := (7*w^2-Q a b c)/(2*a*b*c)

theorem determinant (x y z : K) :
    1*(1*1-y*y)-x*(x*1-y*z)+z*(x*y-1*z)=D x y z := by
  unfold D
  grind

theorem minor (x y z : K) : D x y z=(1-x^2)*(1-z^2)-(y-x*z)^2 := by
  unfold D
  grind

theorem expansion (a b c w t : K) :
    D (1+t*a) (1+t*b) (1+t*c)-7*(t*w)^2 =
      t^2*(Q a b c+2*a*b*c*t-7*w^2) := by
  unfold D Q
  grind

-- Includes all zero-denominator and zero-parameter degeneracies.
theorem line (a b c w t : K) :
    D (1+t*a) (1+t*b) (1+t*c)=7*(t*w)^2 ↔
      t=0 ∨ 2*a*b*c*t=7*w^2-Q a b c := by
  have E := expansion a b c w t
  constructor
  · intro h
    have p : t*(t*(Q a b c+2*a*b*c*t-7*w^2))=0 := by grind
    have : t=0 ∨ Q a b c+2*a*b*c*t-7*w^2=0 := by grind
    grind
  · rintro (h|h) <;> grind

theorem parameterization (a b c w t : K) (den : 2*a*b*c ≠ 0) :
    D (1+t*a) (1+t*b) (1+t*c)=7*(t*w)^2 ↔ t=0 ∨ t=param a b c w := by
  rw [line]
  unfold param
  have := Field.mul_inv_cancel den
  rw [Field.div_eq_mul_inv]
  grind

-- The two relevant entries of the Gram pairing.
def perp (x z u v s : K) := u+x*v+z*s
def norm (x y z u v s : K) :=
  u*(u+x*v+z*s)+v*(x*u+v+y*s)+s*(z*u+y*v+s)

def Y₂ (x : K) := 1-x^2
def Y₁ (x y z r δ : K) := x*z-y+r*δ
def Y₀ (x y z r δ : K) := -x*Y₁ x y z r δ-z*Y₂ x

theorem orthogonal (x y z r δ : K) :
    perp x z (Y₀ x y z r δ) (Y₁ x y z r δ) (Y₂ x)=0 := by
  unfold perp Y₀
  grind

theorem normIdentity (x y z r δ : K) :
    norm x y z (Y₀ x y z r δ) (Y₁ x y z r δ) (Y₂ x)=
      (1-x^2)*(D x y z+r^2*δ^2) := by
  unfold norm Y₀ Y₁ Y₂ D
  grind

theorem isotropic (x y z r δ : K) (sol : D x y z=7*r^2) (root : δ^2= -7)
    (hx : x^2 ≠ 1) :
    let u := Y₀ x y z r δ
    let v := Y₁ x y z r δ
    let s := Y₂ x
    perp x z u v s=0 ∧ norm x y z u v s=0 ∧ s ≠ 0 := by
  refine ⟨orthogonal _ _ _ _ _,?_,?_⟩
  · rw [normIdentity,sol,root]
    grind
  · unfold Y₂
    grind

private theorem sq (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · rw [show x^2=x*x by grind]
    exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    rw [show x^2=(-x)*(-x) by grind]
    exact Rat.mul_nonneg hn hn

theorem boundary (x y z r : Rat) (sol : D x y z=7*r^2) (hx : x^2=1) :
    r=0 ∧ y=x*z := by
  rw [minor,hx] at sol
  have E : 7*r^2+(y-x*z)^2=0 := by grind
  have h := sq r
  have k := sq (y-x*z)
  have f : r^2=0 := by grind
  have g : (y-x*z)^2=0 := by grind
  grind

theorem nonzeroMinors (x y z r : Rat) (sol : D x y z=7*r^2) (hr : r ≠ 0) :
    x^2 ≠ 1 ∧ y^2 ≠ 1 ∧ z^2 ≠ 1 := by
  have sl : D y z x=7*r^2 := by unfold D at *; grind
  have sr : D z x y=7*r^2 := by unfold D at *; grind
  exact ⟨fun h => hr (boundary x y z r sol h).1,
         fun h => hr (boundary y z x r sl h).1,
         fun h => hr (boundary z x y r sr h).1⟩

-- A normalized direction has w=1 and t=r. The slots are x,y,z in that order.
def Chart (x y z r a b c : Rat) :=
  2*a*b*c ≠ 0 ∧ r=param a b c 1 ∧ x=1+r*a ∧ y=1+r*b ∧ z=1+r*c

theorem chartIff (x y z r a b c : Rat) (hr : r ≠ 0) :
    Chart x y z r a b c ↔
    D x y z=7*r^2 ∧ a=(x-1)/r ∧ b=(y-1)/r ∧ c=(z-1)/r := by
  have inv := Rat.mul_inv_cancel r hr
  constructor
  · rintro ⟨den,pr,hx,hy,hz⟩
    have sol := (parameterization a b c 1 r den).mpr (Or.inr pr)
    rw [← hx, ← hy, ← hz] at sol
    simp only [Rat.div_def]
    grind
  · rintro ⟨sol,rfl,rfl,rfl⟩
    obtain ⟨nx,ny,nz⟩ := nonzeroMinors x y z r sol hr
    have point (u : Rat) : u=1+r*((u-1)/r) := by
      rw [Rat.div_def]
      grind
    have dir (u : Rat) (nu : u^2 ≠ 1) : (u-1)/r ≠ 0 := by
      have := point u
      grind
    have den : 2*((x-1)/r)*((y-1)/r)*((z-1)/r) ≠ 0 := by
      intro eq
      simp only [Rat.mul_eq_zero] at eq
      have := dir x nx
      have := dir y ny
      have := dir z nz
      grind
    refine ⟨den,?_,point x,point y,point z⟩
    apply Or.resolve_left ((parameterization _ _ _ 1 r den).mp ?_) hr
    rw [← point x, ← point y, ← point z, sol]
    grind

theorem rational (x y z r : Rat) (hr : r ≠ 0) :
    D x y z=7*r^2 ↔ ∃ a b c, Chart x y z r a b c := by
  constructor
  · exact fun sol => ⟨_,_,_,(chartIff x y z r _ _ _ hr).mpr ⟨sol,rfl,rfl,rfl⟩⟩
  · rintro ⟨a,b,c,h⟩
    exact ((chartIff x y z r a b c hr).mp h).1

#print axioms boundary
#print axioms nonzeroMinors
#print axioms chartIff
#print axioms rational
#print axioms determinant
#print axioms line
#print axioms parameterization
#print axioms normIdentity
#print axioms isotropic
#print axioms minor
#print axioms expansion
#print axioms orthogonal
end Gram
