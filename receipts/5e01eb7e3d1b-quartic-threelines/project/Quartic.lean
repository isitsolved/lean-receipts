import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Letac.Quartic
set_option maxHeartbeats 1600000

-- Three independent conjugate lines have no common point in the projective plane.
theorem threeLines {K : Type*} [Field K] (a b c u v w F X Z : K)
    (det : (b-a)*(w-u)-(c-a)*(v-u) ≠ 0)
    (l : F+a*X+u*Z=0) (m : F+b*X+v*Z=0) (n : F+c*X+w*Z=0) :
    F=0 ∧ X=0 ∧ Z=0 := by
  have hx : ((b-a)*(w-u)-(c-a)*(v-u))*X=0 := by
    linear_combination (w-u)*(m-l) - (v-u)*(n-l)
  have hz : ((b-a)*(w-u)-(c-a)*(v-u))*Z=0 := by
    linear_combination (b-a)*(n-l) - (c-a)*(m-l)
  have x := (mul_eq_zero.mp hx).resolve_left det
  have z := (mul_eq_zero.mp hz).resolve_left det
  subst X; subst Z
  simp at l
  exact ⟨l,rfl,rfl⟩

-- Factor the collinearity determinant for values of a polynomial of degree ≤3.
theorem collinear {K : Type*} [CommRing K] (a b c r s t u : K) :
    let P := fun x => r+s*x+t*x^2+u*x^3
    (b-a)*(P c-P a)-(c-a)*(P b-P a) =
      (b-a)*(c-a)*(c-b)*(t+u*(a+b+c)) := by
  dsimp
  ring

-- Finite geometric series used to read inverse coefficients.
theorem inverseTerms {K : Type*} [CommRing K] (z : K) :
    (1+z)*(1-z+z^2-z^3+z^4)=1+z^5 := by ring

-- Coefficients in the projection onto a^3 after a^4=T*a^3+L*a^2+M*a+N.
theorem squareCoord (a A B T L M N : ℝ)
    (rel : a^4=T*a^3+L*a^2+M*a+N) :
    (a^2+A*a+B)^2 = (T+2*A)*a^3+(L+A^2+2*B)*a^2+
      (M+2*A*B)*a+N+B^2 := by linarith only [rel]

theorem mixedCoord (a A B T L M N : ℝ)
    (rel : a^4=T*a^3+L*a^2+M*a+N) :
    a^2*(a^2+A*a+B) = (T+A)*a^3+(L+B)*a^2+M*a+N := by
  linarith only [rel]

theorem orderCut (p f : ℕ) (lo : f<p) (hi : p<2*f) :
    2*p < 2*f+p ∧ 3*f < 2*f+p ∧ 2*f+p < 3*p ∧
    2*f+p < f+2*p ∧ 2*f+p < 4*f := by omega

-- In the early case integrality at the two low orders implies T=2,
-- then the order 2f+p contradicts the parity of the linear coefficient.
theorem earlyParity (T m A k r j : ℤ)
    (tr : 1 ≤ T ∧ T ≤ 3) (even : m=2*r)
    (sq : T+2*A=2*m*k) (last : 3*(T+A)=2*j) : False := by
  have aux : T+2*A=4*(r*k) := by rw [sq,even]; ring
  omega

theorem collision (T m A k : ℤ)
    (eq : T+2*A-m^2=2*m*k) (odd : m%2=1) : T%2=1 := by
  have h : (m^2)%2=1 := by rw [sq,Int.mul_emod,odd]; decide
  have t : T=m^2+2*(m*k-A) := by linarith
  rw [t,Int.add_emod,h,Int.mul_emod 2]
  norm_num

theorem earlyIndex (T m A k j : ℤ) (p f : ℕ)
    (tr : 1 ≤ T ∧ T ≤ 3)
    (integral : 2*p ≠ 3*f ∨ m%2=0 →
      m%2=0 ∧ T+2*A=2*m*k ∧ 3*(T+A)=2*j) :
    2*p=3*f ∧ m%2=1 := by
  by_contra bad
  obtain ⟨e,h,l⟩ := integral (by omega)
  exact earlyParity T m A k (m/2) j tr (by omega) h l

-- If 2u=a^2+A*a+B then the cubic coefficient of the weight-four
-- terms in the inverse is -T/4-A, up to integral lower terms.
theorem fourth (T A : ℚ) :
    (T+2*A)/4-3*(T+A)/2+T= -T/4-A := by ring

theorem noHalf (T A r : ℤ) (tr : 1 ≤ T ∧ T ≤ 3)
    (eq : T+2*A-6*(T+A)+4*T=4*r) : False := by omega

-- k marks u at 2f, l marks u at e+f and j the low partner digit.
def bit (x : ℚ) := x=0 ∨ x=1
def change (x : ℚ) := x=0 ∨ x=1 ∨ x= -1

theorem earlyChange (s k i r d : ℚ) (nz : s ≠ 0)
    (bk : bit k) (bi : i=1 ∨ i= -1) (br : change r) (bd : change d)
    (second : s*i+(1-k*s)*r=0)
    (third : 2*s*i=(2*k*s-1)*d) : False := by
  unfold bit at bk
  unfold change at br bd
  rcases bk with rfl|rfl <;> rcases bi with rfl|rfl <;>
    rcases br with rfl|rfl|rfl <;> rcases bd with rfl|rfl|rfl <;>
    (apply nz; linarith)

theorem equalCubic (s i d : ℚ) (hs : s=1)
    (hi : i=1 ∨ i= -1) (hd : change d)
    (response : 2*s*i=d) : False := by
  rcases hi with rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> linarith

theorem simpleDigits (s k l j d : ℚ)
    (bk : bit k) (bl : bit l) (bj : bit j) (bd : bit d)
    (second : 2=l*s+j*(1-k*s))
    (third : 2*s*(k+l)-3=(2*k*s-1)*d) :
    k=0 ∧ s=1 ∧ l=1 ∧ j=1 ∧ d=1 := by
  rcases bk with rfl|rfl <;> rcases bl with rfl|rfl <;>
    rcases bj with rfl|rfl <;> rcases bd with rfl|rfl <;>
    (first | (exfalso; linarith) | (refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith))

theorem missingSecond (l d q : ℚ) (bl : bit l) (bd : bit d)
    (second : 2=l+q) (third : 2*(1+l)-3=d) :
    l=1 ∧ d=1 ∧ q=1 := by
  rcases bl with rfl|rfl <;> rcases bd with rfl|rfl <;>
    constructor <;> first | linarith | (constructor <;> linarith)

theorem halfDigits (l j : ℚ) (bl : bit l) (bj : bit j)
    (second : 2=l/2+j/2) : False := by
  rcases bl with rfl|rfl <;> rcases bj with rfl|rfl <;> linarith

-- Off-grid contributions to a product. In applications (r,s) are
-- (f,2f) or (f,f), and u,v are the first permitted non-grid indices.
def conv (x y : ℕ → ℚ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), x i * y (n-i)

theorem boundary (x y : ℕ → ℚ) (f r s u v n : ℕ)
    (rr : f ∣ r) (uu : ¬ f ∣ u)
    (xr : ∀ i < r, x i=0) (ys : ∀ i < s, y i=0)
    (xu : ∀ i < u, ¬ f ∣ i → x i=0)
    (yv : ∀ i < v, ¬ f ∣ i → y i=0)
    (off : ¬ f ∣ n) (hu : n ≤ u+s) (hv : n ≤ r+v) :
    conv x y n = (if n=u+s then x u*y s else 0) +
      (if n=r+v then x r*y v else 0) := by
  have neq : r ≠ u := fun h => uu (h ▸ rr)
  have terms (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      x i*y (n-i) = (if i=u then (if n=u+s then x u*y s else 0) else 0) +
        (if i=r then (if n=r+v then x r*y v else 0) else 0) := by
    have le : i ≤ n := by simp at hi; omega
    by_cases h : i=u
    · subst i
      rw [if_pos rfl,if_neg (Ne.symm neq),add_zero]
      by_cases hh : n=u+s
      · simp [hh]
      · rw [if_neg hh,ys _ (by omega),mul_zero]
    rw [if_neg h,zero_add]
    by_cases k : i=r
    · subst i
      rw [if_pos rfl]
      by_cases hh : n=r+v
      · simp [hh]
      · have ho : ¬f ∣ n-r := fun hn => off (by simpa [Nat.add_sub_of_le le] using dvd_add rr hn)
        rw [if_neg hh,yv _ (by omega) ho,mul_zero]
    rw [if_neg k]
    by_cases a : n-i<s
    · rw [ys _ a,mul_zero]
    by_cases b : i<r
    · rw [xr _ b,zero_mul]
    by_cases c : f ∣ i
    · have ho : ¬f ∣ n-i := fun hn => off (by simpa [Nat.add_sub_of_le le] using dvd_add c hn)
      rw [yv _ (by omega) ho,mul_zero]
    rw [xu _ (by omega) c,zero_mul]
  unfold conv
  rw [Finset.sum_congr rfl terms,Finset.sum_add_distrib]
  have pulse (j k : ℕ) (q : ℚ) :
      (∑ i ∈ Finset.range (n+1), if i=j then (if n=j+k then q else 0) else 0)
      = if n=j+k then q else 0 := by
    by_cases w : n=j+k
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
      · simp
      · intro i _ ne
        simp [ne]
    · simp [w]
  rw [pulse u s, pulse r v]

end Letac.Quartic

#print axioms Letac.Quartic.threeLines
#print axioms Letac.Quartic.collinear
#print axioms Letac.Quartic.inverseTerms
#print axioms Letac.Quartic.squareCoord
#print axioms Letac.Quartic.mixedCoord
#print axioms Letac.Quartic.orderCut
#print axioms Letac.Quartic.earlyParity
#print axioms Letac.Quartic.collision
#print axioms Letac.Quartic.earlyIndex
#print axioms Letac.Quartic.fourth
#print axioms Letac.Quartic.noHalf
#print axioms Letac.Quartic.earlyChange
#print axioms Letac.Quartic.equalCubic
#print axioms Letac.Quartic.simpleDigits
#print axioms Letac.Quartic.missingSecond
#print axioms Letac.Quartic.halfDigits
#print axioms Letac.Quartic.boundary
