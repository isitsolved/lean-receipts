import Mathlib.LinearAlgebra.Lagrange
import AffineTail

/-! §12, Lemma 4. Recover the residues of a finite sum of simple fractions
by interpolating its cleared numerator. There are r+1 poles and r+1 nodes. -/
noncomputable section
open Finset Polynomial Lagrange
namespace Trinomial.ResidueRecovery

def frac (r : ℕ) (y c : ℕ → ℝ) (z : ℝ) :=
  ∑ i ∈ range (r+1), c i / (z - y i)

def numerator (r : ℕ) (y c : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ range (r+1), C (c i) * nodal ((range (r+1)).erase i) y

def sep (r : ℕ) (y : ℕ → ℝ) (k : ℕ) :=
  |eval (y k) (nodal ((range (r+1)).erase k) y)|

lemma degree_num (r : ℕ) (y c : ℕ → ℝ) :
    (numerator r y c).degree < ↑(range (r+1)).card := by
  rw [card_range]
  apply lt_of_le_of_lt _ (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self r))
  unfold numerator
  apply (degree_sum_le _ _).trans
  apply Finset.sup_le
  intro i hi
  by_cases h : c i = 0
  · simp [h]
  · rw [degree_C_mul h,degree_nodal,card_erase_of_mem hi,card_range,Nat.add_sub_cancel]; exact le_rfl

lemma at_node (r : ℕ) (y c : ℕ → ℝ) (z : ℝ)
    (h : ∀ j ∈ range (r+1), z ≠ y j) :
    eval z (numerator r y c) = frac r y c z * eval z (nodal (range (r+1)) y) := by
  rw [numerator,eval_finsetSum,frac,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [nodal_eq_mul_nodal_erase hi,eval_mul,eval_C,eval_mul,eval_sub,eval_X,eval_C,
    ← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr (h i hi))]

lemma at_pole (r : ℕ) (y c : ℕ → ℝ) {k : ℕ} (hk : k ∈ range (r+1)) :
    |eval (y k) (numerator r y c)| = |c k| * sep r y k := by
  rw [numerator,eval_finsetSum,sum_eq_single_of_mem k hk,eval_mul,eval_C,abs_mul]
  · rfl
  · intro i hi hne
    rw [eval_mul,eval_nodal_at_node (mem_erase.mpr ⟨hne.symm,hk⟩),mul_zero]

lemma bound_nodal (s : Finset ℕ) (x : ℕ → ℝ) (z T : ℝ) (h : ∀ j ∈ s, |z - x j| ≤ T) :
    |eval z (nodal s x)| ≤ T^s.card := by
  rw [eval_nodal,abs_prod,← prod_const]
  exact prod_le_prod (fun _ _ => abs_nonneg _) h

lemma bound_basis (r : ℕ) (x : ℕ → ℝ) (z T A : ℝ) (hA : 0 < A)
    (h : ∀ j ∈ range (r+1), |z - x j| ≤ T)
    {i : ℕ} (hi : i ∈ range (r+1)) (ha : A ≤ sep r x i) :
    |eval z (Lagrange.basis (range (r+1)) x i)| ≤ A⁻¹ * T^r := by
  have hh := bound_nodal ((range (r+1)).erase i) x z T (fun j hj => h j (mem_erase.mp hj).2)
  rw [card_erase_of_mem hi,card_range,Nat.add_sub_cancel] at hh
  simp only [Lagrange.basis,basisDivisor,eval_prod,eval_mul,eval_C,eval_sub,eval_X,
    prod_mul_distrib,prod_inv_distrib,abs_mul,abs_inv]
  rw [eval_nodal] at hh
  unfold sep at ha
  rw [eval_nodal] at ha
  exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le hA ha)
    hh (abs_nonneg _) (by positivity)

theorem recover (r : ℕ) (x y c : ℕ → ℝ) (A B T E : ℝ)
    (hA : 0 < A) (hB : 0 < B)
    (hx : ∀ i ∈ range (r+1), A ≤ sep r x i)
    (hy : ∀ i ∈ range (r+1), B ≤ sep r y i)
    (hd : ∀ i ∈ range (r+1), ∀ j ∈ range (r+1), x i ≠ y j ∧ |x i - y j| ≤ T)
    (he : ∀ i ∈ range (r+1), |frac r y c (x i)| ≤ E)
    {k : ℕ} (hk : k ∈ range (r+1)) :
    |c k| ≤ ((r:ℝ)+1) * (E*T^(r+1) * (A⁻¹*T^r)) / B := by
  have hinj : Set.InjOn x (range (r+1)) := by
    intro i hi j hj heq
    by_contra hne
    have h := hA.trans_le (hx i hi)
    rw [sep,heq,eval_nodal_at_node (mem_erase.mpr ⟨Ne.symm hne,hj⟩),abs_zero] at h
    exact lt_irrefl _ h
  rw [le_div_iff₀ hB]
  apply (mul_le_mul_of_nonneg_left (hy k hk) (abs_nonneg (c k))).trans
  rw [← at_pole r y c hk,eq_interpolate hinj (degree_num r y c),interpolate_apply,eval_finsetSum]
  apply (abs_sum_le_sum_abs _ _).trans
  suffices ∀ i ∈ range (r+1),
      |eval (y k) (C (eval (x i) (numerator r y c)) * Lagrange.basis (range (r+1)) x i)| ≤
        E*T^(r+1) * (A⁻¹*T^r) by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ this
  intro i hi
  have ht : 0 ≤ T := (abs_nonneg _).trans (hd i hi k hk).2
  have he0 : 0 ≤ E := (abs_nonneg _).trans (he i hi)
  have hh := bound_nodal (range (r+1)) y (x i) T (fun j hj => (hd i hi j hj).2)
  rw [card_range] at hh
  rw [eval_mul,eval_C,abs_mul,at_node _ _ _ _ (fun j hj => (hd i hi j hj).1),abs_mul]
  exact mul_le_mul (mul_le_mul (he i hi) hh (abs_nonneg _) he0)
    (bound_basis r x (y k) T A hA (fun j hj => by rw [abs_sub_comm];exact (hd j hj k hk).2)
      hi (hx i hi)) (abs_nonneg _) (by positivity)

#print axioms recover
end Trinomial.ResidueRecovery
