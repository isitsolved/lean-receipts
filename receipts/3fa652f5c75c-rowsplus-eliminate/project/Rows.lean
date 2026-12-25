import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Letac.Rows

theorem shift (e I T A B L U : ℤ)
    (mode : (e=0 ∧ I=1) ∨ (e=1 ∧ I=0))
    (traceT : 1 ≤ T ∧ T ≤ 2) (traceB : 1 ≤ B ∧ B ≤ 2)
    (first : A=U+L) (second : B=I*T+e*U+2*L) :
    (e=0 ∧ L=0 ∧ B=T) ∨ (e=1 ∧ L=B-A) := by
  rcases mode with ⟨r,s⟩|⟨r,s⟩ <;> subst e <;> subst I <;> simp at * <;> omega

theorem project (a u e I : ℝ) :
    let b := 1-a
    let g := a*b
    let D := a*(1-g-u)+b*u
    let D' := D+e*b*u+a*(1-2*g-I*a-e*u)
    (1+e)*D-D'+(1-e-I)*a+I*g=(2-e)*a*g ∧
    a+u-a*g-D=2*a*u := by
  dsimp
  constructor <;> ring

theorem determinant (t x y c d r s g v : ℝ) :
    (t-v)*((t-1)*(t*(t-c)-y)+t*x)+d*((t-1)*(-t*g-s)+t*r) =
      t^4-(1+c+v)*t^3+(c*v+c+v-d*g+x-y)*t^2
      -(c*v-d*g+v*(x-y)-d*(r-s)-y)*t+d*s-v*y := by ring

theorem coefficients (c v d g x y r s L : ℝ)
    (l : L=c*v-d*g+x-y) :
    c*v-d*g+v*(x-y)-d*(r-s)-y=L+(v-1)*(x-y)-d*(r-s)-y ∧
    L-(c*v-d*g+v*(x-y)-d*(r-s)-y)+(d*s-v*y)=(1-v)*x+d*r := by
  subst L
  constructor <;> ring

theorem endpoint (x y d i j s z I a0 : ℝ) :
    let v := (1-a0-d)/2
    let r := (1-x-(1-i-s-z+I*z))/2
    let t := (-y-(1-j-s-z))/2
    2*(d*t-v*y)=d*(j+s+z-1)-(1-a0)*y ∧
    2*((1-v)*x+d*r)=(1+a0)*x+d*(i+s+z-I*z) := by
  dsimp
  constructor <;> ring

theorem difference (L d c a0 p s z : ℝ) :
    L-c*((1-a0-d)/2)+d*((p-s-2*z-c)/2) =
      L-c*(1-a0)/2+d*(p-s-2*z)/2 := by ring

theorem tracePower (T L M : ℝ) (t : T=1 ∨ T=2) :
    (T-2*L)-(T^3-3*T*(L+T-1)+3*M)=(3*T-2)*L-3*M := by
  rcases t with h|h <;> subst T <;> ring

theorem recover (T L U d c X y w I z a0 M : ℝ)
    (traceU : T*X+4*y+2*L*c+d*U=(3*T-2)*L-3*M)
    (coef : M=L+((1-a0-d)/2-1)*X-d*((1-X+w-I*z)/2)-y) :
    3*d*w=(2*T-3-3*a0)*X+2*y+4*L*c+2*d*U-2*(3*T-5)*L+3*d*(I*z-1) := by
  linear_combination -2 * traceU + 6 * coef

theorem integralStep (u0 u1 b2 c2 T : ℤ)
    (a : -1≤u0 ∧ u0≤1) (b : -1≤u1 ∧ u1≤1)
    (nz : u0 ≠ u1) (rel : b2+2*u0+u0-u1=2)
    (even : b2=4*T-4-2*c2) :
    (u0=1 ∧ u1= -1) ∨ (u0= -1 ∧ u1=1) := by omega

theorem evenCount (i N : ℤ) (nn : 0 ≤ i) (nz : N ≠ 0)
    (h : i=2*N ∨ i= -2*N) : 2≤i := by omega

theorem gap (a u : ℝ) (ha : 0<a) (hb : a<1)
    (hu : 0<u) (hv : 0<1-a*(1-a)-u) :
    a*(1-a)<a*(1-a*(1-a)-u)+(1-a)*u := by
  rcases le_total a (1-a) with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) hu.le,
      mul_pos ha (show 0<a^2 by nlinarith)]
  · have b : 0<1-a := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hv.le,
      mul_pos b (show 0<(1-a)^2 by nlinarith)]

theorem positiveCase (a u : ℝ) (ha : 0<a) (hb : a<1) :
    let b := 1-a
    let g := a*b
    let v := 1-g-u
    let D := a*v+b*u
    D+v+2*b ≤ 1 → D+a*(1-2*g)+u ≤ 1 → False := by
  dsimp
  intro h k
  have s := mul_le_mul_of_nonneg_left h (show 0≤1-a by linarith)
  have t := mul_le_mul_of_nonneg_left k ha.le
  nlinarith [sq_nonneg (a^2-a/2),sq_nonneg (7*a-5)]

theorem negativeCase (a u : ℝ) (ha : 0<a) (hb : a<1) :
    let b := 1-a
    let g := a*b
    let v := 1-g-u
    let D := a*v+b*u
    D+u+2*a ≤ 1 → D+a*(1-2*g)+v ≤ 1 → False := by
  dsimp
  intro h k
  have s := mul_le_mul_of_nonneg_left k (show 0≤1-a by linarith)
  have t := mul_le_mul_of_nonneg_left h ha.le
  have c := mul_pos ha (mul_pos ha ha)
  nlinarith [mul_pos c (show 0<2-a by linarith)]

theorem limitCount (p a : ℝ) (ha : 1/100<a) (hb : a<99/100)
    (hp : 0≤p) (bound : p*(a*(1-a))<1) : p<102 := by
  have q : 99/10000 < a*(1-a) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left q.le hp]

theorem minimumSide (R S x y : ℝ)
    (x0 : 0 < x) (y0 : 0 < y) (mass : R*x+S*y<1) (sum : 1≤2*(x+y)) :
    R<2 ∨ S<2 := by
  by_contra h
  have r : 2≤R := le_of_not_gt (fun z => h (Or.inl z))
  have s : 2≤S := le_of_not_gt (fun z => h (Or.inr z))
  nlinarith

theorem exceptionalRow (a u : ℝ) (ha : 0<a) (hu : 0<u)
    (hv : 0<1-a*(1-a)-u)
    (row : a*(1-a*(1-a)-u)+(1-a)*u+(1-a)+(1-a*(1-a)-u)+a*(1-a)=1) :
    1/2<a := by
  by_contra ht
  have h := le_of_not_gt ht
  have q : (1-a)*(1-a*(1-a))>a^2 := by
    have p : 0≤a*(1-a)*(1-a) := by nlinarith [mul_nonneg ha.le (sq_nonneg (1-a))]
    nlinarith [mul_nonneg (show 0≤1-a by linarith) (show 0≤1/4-a*(1-a) by nlinarith)]
  nlinarith [mul_pos ha hv]

theorem exceptionalPoly (a M T : ℝ) (h : 1/2<a) (b : a<1)
    (m : M<0) (t : 0<T) :
    0<a^4-T*a^3+T*a^2-M*a+M/2 := by
  have w : 0<a := by linarith
  have q := mul_pos (mul_pos t (mul_pos w w)) (show 0<1-a by linarith)
  nlinarith [sq_nonneg (a^2)]

end Letac.Rows
#print axioms Letac.Rows.shift
#print axioms Letac.Rows.project
#print axioms Letac.Rows.determinant
#print axioms Letac.Rows.coefficients
#print axioms Letac.Rows.endpoint
#print axioms Letac.Rows.difference
#print axioms Letac.Rows.tracePower
#print axioms Letac.Rows.recover
#print axioms Letac.Rows.integralStep
#print axioms Letac.Rows.evenCount
#print axioms Letac.Rows.gap
#print axioms Letac.Rows.positiveCase
#print axioms Letac.Rows.negativeCase
#print axioms Letac.Rows.limitCount
#print axioms Letac.Rows.minimumSide
#print axioms Letac.Rows.exceptionalRow
#print axioms Letac.Rows.exceptionalPoly
