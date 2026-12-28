import StairPredecessor
import StairSeries

namespace Stair
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 5500000
variable {u : Key} {S : Finset Key}

def denom (S : Finset Key) : ℤ⟦X⟧ := ∏ u ∈ S, (1 - X^(u.2+1))
def first (S : Finset Key) : ℤ⟦X⟧ := ∑ u ∈ S, X^(u.2+1)
def second (S : Finset Key) : ℤ⟦X⟧ := ∑ u ∈ S, (X^(u.2+1))^2
def w0 (_ : ℕ) : ℤ := 1
def w1 (n : ℕ) : ℤ := n
def w2 (n : ℕ) : ℤ := pairsWeight n

theorem gen_empty (w : ℕ → ℤ) : gen ∅ w = C (w 0) := by
  apply PowerSeries.ext
  intro n
  rw [gen,coeff_mk,coeff_C]
  unfold weight
  by_cases hn : n=0
  · subst n
    let x : Four 0 := ⟨∅,by intro c b i j k l h;exact False.elim (notMem_empty _ h),rfl⟩
    have he : slice ∅ 0 = {x} := by
      ext y
      have hh : y=x := Subtype.ext (card_eq_zero.mp y.property.2)
      have hs : support x.val = ∅ := by simp [x,support,keys]
      simp [hh,mem_slice,hs]
    rw [he,sum_singleton]
    simp [x,support,keys]
  · have he : slice ∅ n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hs := Finset.subset_empty.mp ((mem_slice _ _).mp hx)
      have he := support_empty x.property.1 hs
      exact hn (x.property.2.symm.trans (card_eq_zero.mpr he))
    simp [he,hn]

theorem gen_d0 (S : Finset Key) : gen S (deltaW w0) = 0 := by
  apply PowerSeries.ext
  intro n
  simp [gen,weight,deltaW,w0]

theorem gen_d1 (S : Finset Key) : gen S (deltaW w1) = gen S w0 := by
  have he : deltaW w1 = w0 := by funext i;simp [deltaW,w0,w1]
  rw [he]

theorem gen_d2 (S : Finset Key) : gen S (deltaW w2) = 4*gen S w0 + gen S w1 := by
  apply PowerSeries.ext
  intro n
  have h4 : (4:ℤ⟦X⟧) = C (4:ℤ) := by simp
  rw [h4,map_add,coeff_C_mul]
  simp only [gen,coeff_mk,weight,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold deltaW w2 w0 w1 pairsWeight
  rw [show (support x.val).card+1+4=(support x.val).card+4+1 by omega,
    Nat.choose_succ_succ,Nat.choose_one_right]
  push_cast
  ring

theorem rec_step (hu : u∉S) (w : ℕ → ℤ) :
    denom (insert u S)*gen (insert u S) w = denom S*gen S w +
      X^(u.2+1)*(denom S*gen S (deltaW w)) := by
  have he : denom (insert u S) = (1-X^(u.2+1))*denom S := prod_insert hu
  rw [he,mul_comm _ (denom S),mul_assoc,series_rec hu]
  ring

theorem moments (S : Finset Key) :
    denom S*gen S w0 = 1 ∧ denom S*gen S w1 = first S ∧
      2*(denom S*gen S w2) = 12 + 8*first S + (first S)^2 - second S := by
  induction S using Finset.induction_on with
  | empty =>
    have h : w2 0 = 6 := by decide
    simp [denom,first,second,gen_empty,w0,w1,h]
    norm_num
  | @insert u S hu ih =>
    have h₁ : first (insert u S) = X^(u.2+1)+first S := sum_insert hu
    have h₂ : second (insert u S) = (X^(u.2+1))^2 + second S := sum_insert hu
    refine ⟨?_,?_,?_⟩
    · rw [rec_step hu,gen_d0,ih.1]
      ring
    · rw [rec_step hu,gen_d1,ih.1,ih.2.1,h₁]
      ring
    · rw [rec_step hu,gen_d2,h₁,h₂,mul_add (denom S),←mul_assoc (denom S),
        mul_comm (denom S) 4,mul_assoc 4,ih.1,ih.2.1,mul_add 2,ih.2.2]
      ring

#print axioms moments
end
end Stair

