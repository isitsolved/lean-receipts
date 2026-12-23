import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

namespace Letac.Complement
set_option maxHeartbeats 1400000

def bit (z : ℤ) := z = 0 ∨ z = 1

-- The two overlapping binary masks F+Z, F+X survive the rational flip.
theorem convex (a : ℝ) (u v : ℤ) (hu : bit u) (hv : bit v) :
    (1-a)*(u:ℝ)+a*(v:ℝ) = 0 ∨ (1-a)*(u:ℝ)+a*(v:ℝ) = a ∨
    (1-a)*(u:ℝ)+a*(v:ℝ) = 1-a ∨ (1-a)*(u:ℝ)+a*(v:ℝ) = 1 := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp

-- T, L, N are the elementary symmetric functions of a's conjugates.
-- i and j count the two types of lights on A against units at 2f.
theorem traceReduction (T L N i j : ℤ)
    (ht : bit (1-T)) (n : 1 ≤ N) (endpt : N ≤ L-T)
    (hi : 0 ≤ i) (hj : 0 ≤ j)
    (q : 2 ≤ 3-2*L-i*T-j*(3-T)+L ∧ 3-2*L-i*T-j*(3-T)+L ≤ 3) :
    T=0 ∧ L=1 ∧ N=1 ∧ j=0 := by
  rcases ht with h|h
  · have t : T = 1 := by omega
    rw [t] at q
    omega
  · have t : T = 0 := by omega
    rw [t] at q
    omega

theorem interval (a : ℝ) (ha : 0 < a) (poly : a^3+a=1) :
    2 < 3*a ∧ 10*a < 7 := by
  constructor
  · by_contra! h
    have r : 9*a^2 ≤ 4 := by nlinarith only [ha,h]
    linarith only [mul_le_mul_of_nonneg_right r ha.le,h,poly]
  · by_contra! h
    have r : 49 ≤ 100*a^2 := by nlinarith only [h]
    linarith only [mul_le_mul_of_nonneg_right r ha.le,h,poly]

-- h is the digit of the B unit mask. At the first change the shifted
-- b mask has digit h+delta and the quadratic coefficient is h+2*delta.
theorem offset (h delta : ℤ) (hj : bit h) (hq : bit (h+delta)) :
    (delta = 0 ∧ bit (h+2*delta)) ∨
    (delta = 1 ∧ h=0 ∧ h+2*delta=2) ∨
    (delta = -1 ∧ h=1 ∧ h+2*delta = -1) := by
  unfold bit at *
  omega

theorem noEarlyChange (h delta : ℤ) (hj : bit h) (hr : bit (h+2*delta)) :
    delta = 0 := by
  unfold bit at *
  omega

-- At q in (2f,3f) a shift with delta=-1 supplies b*b in place of
-- a*b. Both have zero value under linear evaluation at one.
theorem earlyProjection (i E r : ℤ)
    (hi : bit i) (hr : r*(1-E)=0) :
    bit (1-i-r*(1-E)) := by
  rw [hr]
  unfold bit at *
  omega

-- Identities used in the three- and four-step residuals.
theorem residual0 (a : ℝ) (p : a^3+a=1) :
    1-a*(1-a*(1-a))=a^2 := by linarith

theorem residual1 (a : ℝ) (p : a^3+a=1) :
    1-a*(1-a)-a*(1-a)^2=3*a^2-a := by linarith

theorem narrowResidual (a : ℝ) (ha : 0 < a) (poly : a^3+a=1) :
    3*a^2-a < 3*(1-a) := by
  have h := (interval a ha poly).2
  have h2 : 100*a^2 < 49 := by nlinarith only [ha,h]
  linarith

theorem combine (a j s : ℝ) (h : a^3+a=1) :
    (j-s)*a*(1-a)+s*(1-a)^2+a*(1-a)^2+a*(3*a^2-a-j*(1-a)) =
    4-3*a-3*a^2+s*(1-3*a+2*a^2) := by
  linarith only [h]

-- Counts j',r',y' of b,c,d against units on either side at 4f.
-- s is the number of b against units from the first die at 3f.
theorem obstruction (j s j' r' y' : ℤ)
    (hj : j ≤ 2) (hs : 0 ≤ s)
    (hb : 0 ≤ j') (hc : 0 ≤ r') (hd : 0 ≤ y')
    (constant : j'+r'-j*y' = -3-s)
    (quadratic : r'+3*y' = 3-2*s) : False := by
  have hy : y' ≤ 1 := by omega
  have h := mul_le_mul_of_nonneg_right hj hd
  omega
end Letac.Complement
namespace Letac.First
def digit (x y : ℤ) := (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)
def listed (x y : ℤ) : Prop :=
  (x = 1 ∧ y = 0) ∨
  (x = 0 ∧ y = 1) ∨
  (x = -1 ∧ y = 0) ∨
  (x = 0 ∧ y = -1) ∨
  (x = 2 ∧ y = 0) ∨
  (x = 0 ∧ y = 2) ∨
  (x = -2 ∧ y = 0) ∨
  (x = 0 ∧ y = -2) ∨
  (x = 4 ∧ y = 0) ∨
  (x = 0 ∧ y = 4) ∨
  (x = -4 ∧ y = 0) ∨
  (x = 0 ∧ y = -4) ∨
  (x = 2 ∧ y = -2) ∨
  (x = -2 ∧ y = 2) ∨
  (x = 4 ∧ y = -2) ∨
  (x = -2 ∧ y = 4) ∨
  (x = -4 ∧ y = 2) ∨
  (x = 2 ∧ y = -4) ∨
  (x = -2 ∧ y = 1) ∨
  (x = 1 ∧ y = -2)

-- Eliminate a^2 from the responses at 2f and e+f.
theorem cancel (a u c d : ℝ) (m n m' n' r s t w k l : ℤ)
    (earlier : a^2 = (m:ℝ)+n*a+k*u+r*c+s*d)
    (later : 2*a^2 = (m':ℝ)+n'*a+l*u+t*c+w*d) :
    ((2*k-l:ℤ):ℝ)*u = ((m'-2*m:ℤ):ℝ)+((n'-2*n:ℤ):ℝ)*a+
      ((t-2*r:ℤ):ℝ)*c+((w-2*s:ℤ):ℝ)*d := by
  push_cast
  linarith

theorem nonzero (k l r s t w : ℤ) (hl : l=0 ∨ l=1)
    (b : digit r s) (c : digit t w)
    (avoid : k=0 → r=0 → s=0 → False)
    (rel : 2*k-l=0 → t-2*r=0 ∧ w-2*s=0) :
    2*k-l ≠ 0 := by
  intro h
  have g := rel h
  unfold digit at *
  apply avoid <;> omega

theorem twice (x y : ℚ) (m r s t w : ℤ)
    (b : digit r s) (c : digit t w)
    (hm : m = 1 ∨ m = -1 ∨ m = 2)
    (hx : (m:ℚ)*x = t - 2*(r:ℚ)) (hy : (m:ℚ)*y = w - 2*(s:ℚ))
    (nz : x ≠ 0 ∨ y ≠ 0) :
    ∃ i j : ℤ, 2*x = i ∧ 2*y = j ∧ listed i j := by
  rcases hm with hm|hm|hm
  · subst m
    refine ⟨2*(t-2*r),2*(w-2*s),?_,?_,?_⟩
    · push_cast; norm_num at hx; linarith
    · push_cast; norm_num at hy; linarith
    · rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [listed] at hx hy ⊢
      rcases nz with h|h <;> apply h <;> linarith
  · subst m
    refine ⟨-2*(t-2*r),-2*(w-2*s),?_,?_,?_⟩
    · push_cast; norm_num at hx; linarith
    · push_cast; norm_num at hy; linarith
    · rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [listed] at hx hy ⊢
      rcases nz with h|h <;> apply h <;> linarith
  · subst m
    refine ⟨t-2*r,w-2*s,?_,?_,?_⟩
    · push_cast; norm_num at hx; linarith
    · push_cast; norm_num at hy; linarith
    · rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [listed] at hx hy ⊢
      rcases nz with h|h <;> apply h <;> linarith

theorem early (r s t w : ℤ) (b : digit r s) (c : digit t w)
    (nz : r ≠ t ∨ s ≠ w) : listed (2*(r-t)) (2*(s-w)) := by
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [listed] at *

theorem doubleDifference (x : ℤ) (b c : ℤ) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1)
    (h : b-c = 2*x) : x = 0 := by omega

-- The light-light convolution up to and including the first response.
def cross (x y : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), x i * y (n-i)

theorem boundary (x y : ℕ → ℝ) (f e n : ℕ) (hf : 0 < f) (he : f < e)
    (xn : ∀ i < f, x i = 0) (yn : ∀ i < f, y i = 0)
    (xg : ∀ i < e, ¬ f ∣ i → x i = 0) (yg : ∀ i < e, ¬ f ∣ i → y i = 0)
    (off : ¬ f ∣ n) (hn : n ≤ e+f) :
    cross x y n = if n = e+f then x e*y f + x f*y e else 0 := by
  have vanish (i : ℕ) (hi : i ≤ n) (a : n ≠ e+f ∨ (i ≠ e ∧ i ≠ f)) :
      x i*y (n-i) = 0 := by
    by_cases h : i < f
    · simp [xn _ h]
    by_cases k : n-i < f
    · simp [yn _ k]
    by_cases d : f ∣ i
    · have h2 : ¬f ∣ n-i := fun h2 => off (by simpa [Nat.add_sub_of_le hi] using dvd_add d h2)
      rw [yg _ (by omega) h2, mul_zero]
    · rw [xg i (by omega) d,zero_mul]
  unfold cross
  split
  next eq =>
    have em : e ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ em]
    rw [Finset.sum_eq_single_of_mem f (by simp; omega)]
    · rw [show n-e=f by omega, show n-f=e by omega]
    · intro i hi h
      simp only [Finset.mem_erase,Finset.mem_range] at hi
      exact vanish i (by omega) (by omega)
  next ne =>
    apply Finset.sum_eq_zero
    intro i hi
    exact vanish i (by have := Finset.mem_range.mp hi; omega) (Or.inl ne)

end Letac.First
#print axioms Letac.Complement.convex
#print axioms Letac.Complement.traceReduction
#print axioms Letac.Complement.interval
#print axioms Letac.Complement.offset
#print axioms Letac.Complement.noEarlyChange
#print axioms Letac.Complement.earlyProjection
#print axioms Letac.Complement.residual1
#print axioms Letac.Complement.narrowResidual
#print axioms Letac.Complement.combine
#print axioms Letac.Complement.obstruction
#print axioms Letac.First.cancel
#print axioms Letac.First.nonzero
#print axioms Letac.First.twice
#print axioms Letac.First.early
#print axioms Letac.First.doubleDifference
#print axioms Letac.First.boundary
