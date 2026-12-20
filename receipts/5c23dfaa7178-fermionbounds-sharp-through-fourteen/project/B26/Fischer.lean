import B26.Matching
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

/-!
The bilinear Fischer product of two positive matrix-coefficient polynomials is
nonnegative. A coefficient counts a pair of words. The factorial weight counts
bijections identifying their letter-pairs. Each bijection contributes one
absolute square, even when the underlying amplitudes are complex.
-/
namespace B26.Color
open Finset MvPolynomial
open scoped ComplexConjugate
noncomputable section
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

abbrev Poly (σ : Type*) := MvPolynomial (σ × σ) ℂ

def fischer (P Q : Poly σ) : ℂ :=
  ∑ t ∈ P.support, (weight t : ℂ) * coeff t P * coeff t Q

omit [DecidableEq σ] in
lemma fischer_eq_sum (P Q : Poly σ) (s : Finset ((σ × σ) →₀ ℕ))
    (hs : P.support ⊆ s) :
    fischer P Q = ∑ t ∈ s, (weight t : ℂ) * coeff t P * coeff t Q := by
  apply sum_subset hs
  intro t _ ht
  rw [MvPolynomial.notMem_support_iff.mp ht,mul_zero,zero_mul]

lemma fischer_comm (P Q : Poly σ) : fischer P Q = fischer Q P := by
  rw [fischer_eq_sum P Q _ (subset_union_left (s₂ := Q.support)),
    fischer_eq_sum Q P _ (subset_union_right (s₁ := P.support))]
  exact sum_congr rfl fun _ _ => mul_right_comm ..

lemma fischer_add (P Q R : Poly σ) : fischer (P+Q) R = fischer P R + fischer Q R := by
  let s := P.support ∪ Q.support
  rw [fischer_eq_sum (P+Q) R s MvPolynomial.support_add,
    fischer_eq_sum P R s subset_union_left,fischer_eq_sum Q R s subset_union_right]
  simp only [coeff_add,mul_add,add_mul,sum_add_distrib]

lemma fischer_sum {α : Type*} (s : Finset α) (f : α → Poly σ) (Q : Poly σ) :
    fischer (∑ i ∈ s, f i) Q = ∑ i ∈ s, fischer (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, fischer_add, ih]

lemma fischer_rsum {α : Type*} (s : Finset α) (f : α → Poly σ) (Q : Poly σ) :
    fischer Q (∑ i ∈ s, f i) = ∑ i ∈ s, fischer Q (f i) := by
  rw [fischer_comm,fischer_sum]
  exact sum_congr rfl fun _ _ => fischer_comm ..

lemma fischer_monomial (s t : (σ × σ) →₀ ℕ) (z w : ℂ) :
    fischer (monomial s z) (monomial t w) =
      (if s = t then (weight s : ℂ) else 0) * (z * w) := by
  rw [fischer_eq_sum _ _ {s} MvPolynomial.support_monomial_subset,sum_singleton]
  by_cases h : s = t
  · subst t; simp [mul_assoc]
  · simp [h,Ne.symm h]

variable {α β ι κ : Type*} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]

def kernel (f : α → ι → σ) (a : α → ℂ) : Poly σ :=
  ∑ i, ∑ j, monomial (counts fun t => (f i t, f j t)) (conj (a i) * a j)

def overlap (f : α → ι → σ) (g : β → κ → σ) (a : α → ℂ) (b : β → ℂ)
    (e : ι ≃ κ) : ℂ :=
  ∑ i, ∑ j, if ∀ t, g j (e t) = f i t then a i * b j else 0

variable [DecidableEq ι] [DecidableEq κ]

lemma monomial_count (f : ι → σ × σ) (g : κ → σ × σ) (z w : ℂ) :
    fischer (monomial (counts f) z) (monomial (counts g) w) =
      ∑ e : ι ≃ κ, if ∀ i, g (e i) = f i then z*w else 0 := by
  classical
  rw [fischer_monomial,← sum_filter,sum_const,nsmul_eq_mul,
    ← Fintype.card_subtype,matching_card]
  split <;> simp

lemma fischer_kernel (f : α → ι → σ) (g : β → κ → σ) (a : α → ℂ) (b : β → ℂ) :
    fischer (kernel f a) (kernel g b) =
      ∑ e : ι ≃ κ, conj (overlap f g a b e) * overlap f g a b e := by
  classical
  let T (i j : α) (k l : β) (e : ι ≃ κ) :=
    if ∀ t, (g k (e t), g l (e t)) = (f i t, f j t) then
      (conj (a i) * a j) * (conj (b k) * b l) else 0
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, ∑ e, T i j k l e := by
      simp only [kernel, fischer_sum]
      simp only [fischer_rsum, monomial_count, T]
    _ = ∑ e, ∑ i, ∑ k, ∑ j, ∑ l, T i j k l e := by
      simp_rw [show ∀ i j k, (∑ l, ∑ e, T i j k l e) = ∑ e, ∑ l, T i j k l e from
        fun _ _ _ => sum_comm]
      simp_rw [show ∀ i j, (∑ k, ∑ e, ∑ l, T i j k l e) =
        ∑ e, ∑ k, ∑ l, T i j k l e from fun _ _ => sum_comm]
      simp_rw [show ∀ i, (∑ j, ∑ e, ∑ k, ∑ l, T i j k l e) =
        ∑ e, ∑ j, ∑ k, ∑ l, T i j k l e from fun _ => sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun e _ => ?_
      simp only [overlap, map_sum, sum_mul]
      simp only [mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
        sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
      by_cases h : ∀ t, g k (e t) = f i t <;>
        by_cases h' : ∀ t, g l (e t) = f j t <;>
        simp [T,Prod.mk.injEq,forall_and,h,h',map_mul]
      ring

theorem fischer_kernel_nonneg (f : α → ι → σ) (g : β → κ → σ)
    (a : α → ℂ) (b : β → ℂ) : 0 ≤ (fischer (kernel f a) (kernel g b)).re := by
  rw [fischer_kernel,Complex.re_sum]
  refine sum_nonneg fun e _ => ?_
  simp [Complex.mul_re]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

end
end B26.Color
