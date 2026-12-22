module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
/-!
# A dual Hilbert-space estimate for finite maxima
The times are indexed by n = 0,1,... with averaging length n+1.
For disjoint choices of time, think of q n k as the translates of the
nth diagonal event projection in the real trace Hilbert space.
Only the explicit pairing properties below are needed.
-/
@[expose] public section
noncomputable section
namespace Ballistic.Dual
open Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def avg (q : ℤ → E) (i : ℕ) :=
  ((i:ℝ)+1)⁻¹ • ∑ k ∈ range (i+1), q (k : ℤ)

def major (q : ℕ → ℤ → E) (i j : ℕ) : ℝ :=
  ((i:ℝ)+1)⁻¹ * ∑ k ∈ Icc (-(i:ℤ)) (i:ℤ), ⟪q i k,q j 0⟫

structure Tests (s : Finset ℕ) (q : ℕ → ℤ → E) (m : ℕ → ℝ) : Prop where
  mass : ∀ i ∈ s, 0 ≤ m i
  station : ∀ i ∈ s, ∀ j ∈ s, ∀ a b : ℤ, ⟪q i a,q j b⟫ = ⟪q i (a-b),q j 0⟫
  pos : ∀ i ∈ s, ∀ j ∈ s, ∀ a, 0 ≤ ⟪q i a,q j 0⟫
  sums : ∀ i ∈ s, ∀ a, ∑ j ∈ s, ⟪q i a,q j 0⟫ ≤ m i

variable {s : Finset ℕ} {q : ℕ → ℤ → E} {m : ℕ → ℝ} {i j : ℕ}

theorem Tests.major_nonneg (h : Tests s q m) (hi : i ∈ s) (hj : j ∈ s) :
    0 ≤ major q i j := by
  exact mul_nonneg (by positivity) (sum_nonneg fun k _ => h.pos i hi j hj k)

theorem Tests.block (h : Tests s q m) (hi : i ∈ s) (hj : j ∈ s) (hji : j ≤ i) :
    ⟪avg (q i) i,avg (q j) j⟫ ≤ major q i j := by
  have a : ∀ l ∈ range (j+1), ⟪avg (q i) i,q j (l:ℤ)⟫ ≤ major q i j := by
    intro l hl
    rw [avg,real_inner_smul_left,sum_inner,major]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [show ∀ k : ℕ, ⟪q i (k:ℤ),q j (l:ℤ)⟫ = ⟪q i ((k:ℤ)-l),q j 0⟫ from fun k => h.station i hi j hj _ _]
    let shift := fun k : ℕ => (k:ℤ) - l
    have he : Set.InjOn shift (↑(range (i+1))) := by
      intro a _ b _ hab; unfold shift at hab; omega
    have sub : (range (i+1)).image shift ⊆ Icc (-(i:ℤ)) (i:ℤ) := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      rw [mem_range] at hk hl
      rw [mem_Icc]; unfold shift; omega
    have aux := sum_le_sum_of_subset_of_nonneg
      (f := fun k => ⟪q i k,q j 0⟫) sub (fun k _ _ => h.pos i hi j hj k)
    rw [sum_image he] at aux
    exact aux
  conv_lhs => rhs; unfold avg
  rw [real_inner_smul_right,inner_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ a) (by positivity :
    0 ≤ ((j:ℝ)+1)⁻¹)).trans
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,inv_mul_cancel_left₀ (by positivity)]

theorem Tests.row (h : Tests s q m) (hi : i ∈ s) : ∑ j ∈ s, major q i j ≤ 2*m i := by
  unfold major
  rw [← mul_sum,sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (m i)
    (fun a _ => h.sums i hi a)) (by positivity : 0 ≤ ((i:ℝ)+1)⁻¹)).trans
  rw [nsmul_eq_mul,Int.card_Icc,show ((i:ℤ) + 1 - -(i:ℤ)).toNat = 2*i+1 by omega]
  push_cast
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [h.mass i hi]

theorem Tests.square (h : Tests s q m) :
    ‖∑ i ∈ s, avg (q i) i‖^2 ≤ 4 * ∑ i ∈ s, m i := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (major q i j + major q j i) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      rcases le_total j i with a|a
      · exact (h.block hi hj a).trans (le_add_of_nonneg_right (h.major_nonneg hj hi))
      · rw [real_inner_comm]
        exact (h.block hj hi a).trans (le_add_of_nonneg_left (h.major_nonneg hi hj))
    _ ≤ _ := by
      have hr := sum_le_sum fun i hi => h.row (i := i) hi
      rw [← mul_sum] at hr
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => major q j i)]
      linarith

theorem Tests.maximal (h : Tests s q m) {z : E} {δ : ℝ} (hd : 0 < δ)
    (big : ∀ i ∈ s, δ*m i ≤ ⟪avg (q i) i,z⟫) :
    δ^2 * (∑ i ∈ s, m i) ≤ 4 * ‖z‖^2 := by
  have hh := sum_le_sum big
  rw [← mul_sum, ← sum_inner] at hh
  have ub := hh.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (norm_inner_le_norm (𝕜 := ℝ) _ _)))
  have hm := sum_nonneg h.mass
  rcases hm.eq_or_lt with hz|hp
  · rw [← hz,mul_zero]; positivity
  have h2 := mul_self_le_mul_self (mul_nonneg hd.le hm) ub
  have h3 := mul_le_mul_of_nonneg_right h.square (sq_nonneg ‖z‖)
  apply le_of_mul_le_mul_right _ hp
  linarith

#print axioms Tests.maximal
end Ballistic.Dual
