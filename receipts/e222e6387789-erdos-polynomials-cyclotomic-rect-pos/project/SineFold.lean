import SineCore
namespace ErdosPolynomial
open Real Finset

def foldSide (m a : ℕ) := min (a % m) (m-1-a%m)

theorem fold_bound {m a : ℕ} (hm : 0<m) : 2*foldSide m a < m := by
  have modlt := Nat.mod_lt a hm
  unfold foldSide
  omega

private theorem sin_nat_zero (n : ℕ) {x : ℝ} (h : sin x=0) : sin ((n:ℝ)*x)=0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,sin_add,ih,h];ring

theorem row_fold (m n k : ℕ) (hm : 0<m) (x : ℝ) (period : (m:ℝ)*x=k*(2*π)) :
    sineRow n x = sineRow (foldSide m n) x := by
  by_cases zero : sin (x/2)=0
  · have sx : sin x=0 := by rw [show x=2*(x/2) by ring,Real.sin_two_mul];simp [zero]
    have all (j : ℕ) : sin (((j:ℝ)+1)*x)=0 := by simpa using sin_nat_zero (j+1) sx
    simp [sineRow,all]
  have mymod := Nat.mod_lt n hm
  let r:=n%m
  have split : (n:ℝ)=(r:ℝ)+(m:ℝ)*(n/m:ℕ) := by exact_mod_cast (Nat.mod_add_div n m).symm
  have trig : cos (((n:ℝ)+1/2)*x)=cos (((r:ℝ)+1/2)*x) := by
    have e : (((n:ℝ)+1/2)*x)=(((r:ℝ)+1/2)*x)+((n/m*k:ℕ):ℝ)*(2*π) := by
      push_cast
      calc
        _ = (((r:ℝ)+1/2)*x)+(n/m:ℕ)*((m:ℝ)*x) := by rw [split];ring
        _ = _ := by rw [period];ring
    rw [e,Real.cos_add_nat_mul_two_pi]
  have same : cos (((r:ℝ)+1/2)*x)=cos ((((foldSide m n:ℕ):ℝ)+1/2)*x) := by
    unfold foldSide
    change _ = cos ((((min r (m-1-r):ℕ):ℝ)+1/2)*x)
    by_cases h : r ≤ m-1-r
    · rw [min_eq_left h]
    rw [min_eq_right (by omega)]
    have er : ((m-1-r:ℕ):ℝ)=(m:ℝ)-1-r := by have : r<m := mymod;push_cast [Nat.cast_sub (by omega : r≤m-1),Nat.cast_sub (by omega : 1≤m)];rfl
    rw [er,show ((m:ℝ)-1-r+1/2)*x=(k:ℝ)*(2*π)-((r:ℝ)+1/2)*x by rw [←period];ring,Real.cos_nat_mul_two_pi_sub]
  have A:=row_telescopes n x
  have B:=row_telescopes (foldSide m n) x
  rw [trig,same] at A
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) zero) (A.trans B.symm)

theorem rect_comm (a b : ℕ) (θ : ℝ) : rect a b θ=rect b a θ := by
  unfold rect sineRow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1 <;> push_cast <;> ring

theorem fold_right (a b m : ℕ) (hm : 0<m) (θ : ℝ) (per : (m:ℝ)*θ=2*π) :
    rect a b θ=rect a (foldSide m b) θ := by
  unfold rect
  apply Finset.sum_congr rfl
  intro i hi
  apply row_fold m b (i+1) hm
  push_cast
  calc
   _ = ((i:ℝ)+1)*((m:ℝ)*θ) := by ring
   _ = _ := by rw [per]

theorem rect_fold (a b m : ℕ) (hm : 0<m) (θ : ℝ) (per : (m:ℝ)*θ=2*π) :
   rect a b θ=rect (foldSide m a) (foldSide m b) θ := by
  rw [fold_right a b m hm θ per,rect_comm a (foldSide m b),fold_right (foldSide m b) a m hm θ per,rect_comm]

#print axioms rect_fold
end ErdosPolynomial
