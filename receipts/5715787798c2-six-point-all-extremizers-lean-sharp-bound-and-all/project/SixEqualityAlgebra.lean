import Mathlib

namespace SixEquality

abbrev H := Fin 10
abbrev V := Fin 6
abbrev Edge := Fin 15

def sqSum {n : ℕ} (z : Fin n → ℝ) := ∑ j, (z j)^2
def fourth {n : ℕ} (z : Fin n → ℝ) := ∑ j, (z j)^4
def cross (m l : H → ℝ) := ∑ j, (m j)^2 * (l j)^2

def total (m l : H → ℝ) (k : ℕ) := ∑ j, ((m j+l j)^k + (m j-l j)^k)

theorem total_two (m l : H → ℝ) : total m l 2 = 2*(sqSum m+sqSum l) := by
  unfold total sqSum
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem total_four (m l : H → ℝ) :
    total m l 4 = 2 * (fourth m + 6*cross m l + fourth l) := by
  unfold total fourth cross
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sq_nonnegative {n} (z : Fin n → ℝ) : 0 ≤ sqSum z :=
  Finset.sum_nonneg fun i _ => sq_nonneg (z i)

theorem single_sq_le {n} (z : Fin n → ℝ) (i : Fin n) : (z i)^2 ≤ sqSum z :=
  Finset.single_le_sum (f := fun j => (z j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem nonnegative_zero {n} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hs : ∑ i, f i = 0) (i : Fin n) : f i = 0 := by
  have hi := Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ i)
  exact le_antisymm (hs ▸ hi) (hf i)

theorem equality_support (m l : H → ℝ) (hl : ∀ i, 2 * (l i)^2 ≤ sqSum l)
    (he : 18*fourth l ≤ 5*(sqSum l)^2)
    (pos : 0 < total m l 2)
    (eq : 124*total m l 4 = 71*(total m l 2)^2) :
    ∃ i : H, m i ≠ 0 ∧ (∀ j, j ≠ i → m j = 0) ∧
       2*(l i)^2 = sqSum l ∧ 9*(m i)^2 = 22 * sqSum l := by
  let A := sqSum m
  let B := sqSum l
  let C := fourth m
  let D := cross m l
  let E := fourth l
  have cdef : ∑ j, (m j)^2 * (A - (m j)^2) = A^2-C := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change A*A - ∑ j, (m j)^2*(m j)^2 = A^2 - ∑ j, (m j)^4
    simp [← pow_add, pow_two A]
  have ddef : ∑ j, (m j)^2 * (B - 2*(l j)^2) = A*B-2*D := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change A*B - ∑ j, (m j)^2*(2*(l j)^2) = A*B-2*∑ j, (m j)^2*(l j)^2
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcpos (j : H) : 0 ≤ (m j)^2 * (A-(m j)^2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (single_sq_le m j))
  have hdpos (j : H) : 0 ≤ (m j)^2 * (B-2*(l j)^2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hl j))
  have hc := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hcpos j)
  have hd := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hdpos j)
  rw [cdef] at hc
  rw [ddef] at hd
  change 18*E ≤ 5*B^2 at he
  rw [total_four,total_two] at eq
  change 124*(2*(C+6*D+E)) = 71*(2*(A+B))^2 at eq
  have hs := sq_nonneg (9*A-22*B)
  have hc0 : A^2-C=0 := by nlinarith only [hc,hd,he,hs,eq]
  have hd0 : A*B-2*D=0 := by nlinarith only [hc,hd,he,hs,eq]
  have hr0 : (9*A-22*B)^2=0 := by nlinarith only [hc,hd,he,hs,eq]
  have hr : 9*A=22*B := by nlinarith only [hr0]
  have hsome : ∃ i, m i ≠ 0 := by
    by_contra! h
    have hA : A=0 := by simp [A,sqSum,h]
    rw [total_two] at pos
    change 0 < 2*(A+B) at pos
    linarith
  obtain ⟨i,hi⟩ := hsome
  have Ai : A = (m i)^2 := by
    have hh := nonnegative_zero hcpos (cdef.trans hc0) i
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hi))
  have Bi : B = 2 * (l i)^2 := by
    have hh := nonnegative_zero hdpos (ddef.trans hd0) i
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hi))
  refine ⟨i,hi,?_,Bi.symm,by rw [← Ai]; exact hr⟩
  intro j hji
  have hsub : ({i,j} : Finset H) ⊆ Finset.univ := Finset.subset_univ _
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (m k)^2) hsub
    (fun k _ _ => sq_nonneg _)
  rw [Finset.sum_pair hji.symm] at hh
  change (m i)^2 + (m j)^2 ≤ A at hh
  nlinarith only [Ai,hh,sq_nonneg (m j)]

end SixEquality
