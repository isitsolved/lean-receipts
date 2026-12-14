import RowFull8

/-!
A two-row obstruction for the positive sign, valid also at p=2.
If L=2, the first residue factor is monic linear with constant ±1.
Thus −X²−1 has a root ±1 modulo p^H, so p^H divides 2. The reciprocal
trace congruence also forces p^H to divide the odd number 2 D₁−1.
-/
noncomputable section
open Polynomial Finset Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p N k L E H u b : ℕ} {A B : ℤ[X]}

lemma RowPair.two_divides (hr : (p,1,N,k) ∈ remaining)
    (f : RowPair p 1 N k A B L E H u b) (hL : L = 2) : (p:ℤ)^H ∣ (2:ℤ) := by
  have hcnt := f.count
  have hu : u = 1 := by have := f.first;have := f.second;omega
  have hQ := f.Q_gt hr
  let Q := p^H
  let _ : Fact (1 < Q) := ⟨hQ⟩
  have hQ0 : 0 < Q := by unfold Q;omega
  have hE := Nat.zero_lt_of_lt f.above
  let P := row Q E u 0 A
  obtain ⟨hm,hd⟩ := row_top hE f.regA f.left.monic f.degA
  have hc : (P.coeff 0)^2 = 1 := by
    unfold P
    rw [row_coeff hE f.regA,scaledCoeff,mul_zero,zero_add,Nat.zero_div,tsub_zero]
    have hnn : (Q:ℤ)^u ≠ 0 := by positivity
    have ha : (A.coeff 0).natAbs = Q^u := f.constA
    rcases Int.natAbs_eq_iff.mp ha with h|h
    · rw [h,Nat.cast_pow,Int.ediv_self hnn,Int.cast_one,one_pow]
    · rw [h,Nat.cast_pow,show -(Q:ℤ)^u = -1*(Q:ℤ)^u by ring,
        Int.mul_ediv_cancel _ hnn,Int.cast_neg,Int.cast_one,neg_sq,one_pow]
  have ht : P.natDegree = 1 := hd.trans hu
  have htop : P.coeff 1 = 1 := by rw [← ht];exact hm.coeff_natDegree
  have hx : P.eval (-(P.coeff 0)) = 0 := by
    rw [eval_eq_sum_range,ht,sum_range_succ,sum_range_succ,sum_range_zero,htop]
    simp
  have he := (product_pair hQ0 f.above (by omega : 0 < u+b) f.regA f.regB f.product_eq).1
  have hv := congrArg (eval (-(P.coeff 0))) he
  change (P * row Q E b 0 B).eval _ = _ at hv
  rw [eval_mul,hx,zero_mul,eval_sub,eval_neg,eval_pow,eval_X,eval_C,← hcnt,hL,
    neg_sq,hc,Int.cast_one] at hv
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp
  push_cast
  linear_combination hv

theorem RowPair.not_two_all (hr : (p,1,N,k) ∈ remaining)
    (f : RowPair p 1 N k A B L E H u b) : L ≠ 2 := by
  intro hL
  have h2 := f.two_divides hr hL
  have ht := (f.congruences hr).2
  rw [hL,Nat.cast_ofNat] at ht
  have hd := dvd_sub (dvd_mul_of_dvd_left h2 (dint A 1)) ht
  have hu : u = 1 := by have := f.first;have := f.second;have := f.count;omega
  rw [sub_sub_cancel,hu,Nat.cast_one] at hd
  have hh := f.Q_gt hr
  rw [← Nat.cast_pow,Int.natCast_dvd] at hd
  exact hh.not_ge (Nat.le_of_dvd (by decide) hd)

#print axioms RowPair.not_two_all
end Trinomial.FiniteApplication
