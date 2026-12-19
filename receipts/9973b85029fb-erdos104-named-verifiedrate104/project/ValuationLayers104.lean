import Mathlib.Data.Int.Interval
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos104Valuation

noncomputable def score (a b j : ℤ) : ℤ :=
  (if j < a then 1 else 0) + (if -b ≤ j then 1 else 0) - 1

theorem mass (a b lo hi : ℤ) (ha : lo ≤ a) (hb : lo ≤ -b)
    (ha' : a ≤ hi) (hb' : -b ≤ hi) :
    ∑ j ∈ Ico lo hi, score a b j = a+b := by
  have h1 : (Ico lo hi).filter (fun j => j < a) = Ico lo a := by
    ext j
    simp only [mem_filter, mem_Ico]
    omega
  have h2 : (Ico lo hi).filter (fun j => -b ≤ j) = Ico (-b) hi := by
    ext j
    simp only [mem_filter, mem_Ico]
    omega
  have hN := Int.card_Ico_of_le lo hi (ha.trans ha')
  simp only [score, sum_sub_distrib, sum_add_distrib]
  rw [← sum_filter, ← sum_filter, h1, h2]
  simp only [sum_const, nsmul_eq_mul, mul_one,
    Int.card_Ico_of_le lo a ha, Int.card_Ico_of_le (-b) hi hb', hN]
  omega

theorem score_off (a b j lo hi : ℤ) (ha : lo ≤ a) (hb : lo ≤ -b)
    (ha' : a ≤ hi) (hb' : -b ≤ hi) (h : j ∉ Ico lo hi) :
    score a b j = 0 := by
  simp only [mem_Ico] at h
  by_cases l : j < lo
  · have ha0 : j < a := by omega
    have hb0 : ¬-b ≤ j := by omega
    simp [score, ha0, hb0]
  · have ha0 : ¬j < a := by omega
    have hb0 : -b ≤ j := by omega
    simp [score, ha0, hb0]

theorem product_formula {ι : Type*}
    (W : Finset ι) (A B m lo hi : ι → ℤ)
    (ha : ∀ x ∈ W, lo x ≤ A x - m x)
    (hb : ∀ x ∈ W, lo x ≤ -(B x + m x))
    (ha' : ∀ x ∈ W, A x - m x ≤ hi x)
    (hb' : ∀ x ∈ W, -(B x + m x) ≤ hi x)
    (hp : ∑ x ∈ W, (A x + B x) = 0) :
    ∑ x ∈ W, ∑ j ∈ Ico (lo x) (hi x), score (A x - m x) (B x + m x) j = 0 := by
  rw [← hp]
  apply sum_congr rfl
  intro x hx
  rw [mass _ _ _ _ (ha x hx) (hb x hx) (ha' x hx) (hb' x hx)]
  ring

#print axioms mass
#print axioms score_off
#print axioms product_formula
end Erdos104Valuation

namespace Erdos104Valuation

theorem unique_axis (a b j : ℤ) (h : a+b=0) :
    (j<a ∧ ¬ -b≤j) ∨ (-b≤j ∧ ¬ j<a) := by
  omega

theorem score_incident (A B median j : ℤ) (h : A+B=0) :
    score (A-median) (B+median) j = 0 := by
  obtain h₁|h₁ := unique_axis (A-median) (B+median) j (by omega)
  · simp only [score,h₁.1,h₁.2,if_true,if_false]
    norm_num
  · simp only [score,h₁.1,h₁.2,if_true,if_false]
    norm_num

def indicator (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

theorem omission_nonneg (eqA eqB outI outJ : Prop)
    [Decidable eqA] [Decidable eqB] [Decidable outI] [Decidable outJ]
    (h : ¬outI → ¬outJ → eqA ∨ eqB) :
    0 ≤ indicator eqA + indicator eqB - 1 + indicator outI + indicator outJ := by
  by_cases ha : eqA
  · simp only [indicator, if_pos ha]
    split <;> split <;> split <;> omega
  by_cases hb : eqB
  · simp only [indicator, if_neg ha, if_pos hb]
    split <;> split <;> omega
  by_cases hI : outI
  · simp only [indicator, if_neg ha, if_neg hb, if_pos hI]
    split <;> omega
  have hJ : outJ := Decidable.byContradiction (fun hJ => (h hI hJ).elim ha hb)
  simp [indicator,ha,hb,hI,hJ]

#print axioms unique_axis
#print axioms score_incident
#print axioms omission_nonneg
end Erdos104Valuation
