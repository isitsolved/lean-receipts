import RowSymmetric8
import LocalBlock8Count
import RieszOrder8Small
import SymmetricPower8

/-! Apply the monomial test to the two residue classes. In characteristic
two, one point suffices for the degree estimate. -/
noncomputable section
open Polynomial Trinomial.RowDerivative Trinomial.LocalBlock8 Trinomial.LabelSupport
namespace Trinomial.FiniteApplication
variable {p H E L N k u b j : ℕ} {s a : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] [IsAlgClosed K] [IsAlgClosed F]
  [DecidableEq F] {ρ : F → K} {ω : F} {w d : K}

theorem RowPair.no_middle_monomial [CharP K p] (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u b) (hm : 100000000 ≤ Mlog N) (hl : ¬p ∣ L)
    (φ : ZMod (p^H) →+* K)
    (hρ : ∀ t, t^L = -(s:F) → (ρ t)^L = -(s:K))
    (hω : IsPrimitiveRoot ω L) (hw : IsPrimitiveRoot w L)
    (hrot : ∀ t, t^L = -(s:F) → ρ (ω*t) = w*ρ t)
    (hj : j < L) (ha : a=1 ∨ a= -1) (hd : d ≠ 0)
    (hall : ∀ t : F, t^L = -(s:F) →
      (a:K)*(ρ t)^j = if t ∈ rowLabels L E u s A φ ρ then (-1:K)^E*d*(ρ t)^2 else d) :
    False := by
  have hmin := f.min_blocks hr hm
  have hL : 2 < L := by have := f.count;split at hmin <;> omega
  have hL0 : 0 < L := by omega
  have hs : s=1 ∨ s= -1 := hr.2.1
  have hQ := f.Q_gt hr
  let _ : Fact (1 < p^H) := ⟨hQ⟩
  have hQ0 : 0 < p^H := by omega
  have hd' : 0 < u+b := by rw [← f.count];omega
  let P := (row (p^H) E u 0 A).map φ
  let R := (row (p^H) E b 0 B).map φ
  have hp : P*R = -X^L-C (s:K) := by
    rw [f.count]
    exact row_pair_product hQ0 f.above hd' f.regA f.regB f.product_eq φ
  have hdeg : P.natDegree = u ∧ R.natDegree = b :=
    row_pair_degrees hQ0 f.above hd' f.regA f.regB f.product_eq f.left.monic f.degA φ
  have hne : -(s:K) ≠ 0 := by rcases hs with h|h <;> rw [h] <;> simp
  have hna : (a:K) ≠ 0 := by rcases ha with h|h <;> rw [h] <;> simp
  have hnc : (-1:K)^E*d ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hd
  have hcoord : ∀ t : K, t^L= -(s:K) →
      (P.eval t = 0 → (a:K)*t^j=(-1:K)^E*d*t^2) ∧ (P.eval t ≠ 0 → (a:K)*t^j=d) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := lift_signed_root hL0 hs hw hω hrot hρ t ht
    have ht' : x ∈ rowLabels L E u s A φ ρ ↔ P.eval (ρ x) = 0 := by
      unfold P
      rw [mem_rowLabels φ ρ hL0,eval_map,and_iff_right hx]
    constructor
    · intro h;simpa only [if_pos (ht'.mpr h)] using hall x hx
    · intro h;simpa only [if_neg (mt ht'.mp h)] using hall x hx
  obtain ⟨z,hz⟩ := fiber_confinement (fun x => P.eval x=0) hw hL hj hne hna hd hnc hcoord
  have ht (t : K) (h : t^L = -(s:K)) : (t⁻¹)^L = -(s:K) := by
    rw [inv_pow,h];rcases hs with h|h <;> rw [h] <;> simp
  have hz' {t : K} (h : (t⁻¹)^2=z) : t^2=z⁻¹ := by rw [← h,inv_pow,inv_inv]
  rcases hz with h|h
  · have hh := selected_degree_bound hs hL0 hl hp
      (fun t hh ht' => hz' (h _ (ht t hh) ht'))
    rw [hdeg.1] at hh
    exact f.no_small_side hr hm ⟨Or.inl hh.1,fun h => Or.inl (hh.2 h)⟩
  · have hh := complement_degree_bound hs hL0 hl hp
      (fun t hh ht' => hz' (h _ (ht t hh) ht'))
    rw [hdeg.2] at hh
    exact f.no_small_side hr hm ⟨Or.inr hh.1,fun h => Or.inr (hh.2 h)⟩

#print axioms RowPair.no_middle_monomial
end Trinomial.FiniteApplication
