import OriginalFilter8

/-!
The positive trinomial over a four-block lattice. Both initial rows must
have degree two. For the original family this fixes the degrees of the
two integer factors whenever gcd(m,k)=2, in particular when m=8.
-/
noncomputable section
open Polynomial Finset Trinomial.RowDerivative
namespace Trinomial.FiniteApplication

private lemma signed_linear_root {R : Type*} [CommRing R] [Nontrivial R]
    (P : R[X]) (hd : P.natDegree ≤ 1) (h0 : (P.coeff 0)^2 = 1)
    (h1 : (P.coeff 1)^2 = 1) :
    ∃ z : R, z^2 = 1 ∧ P.eval z = 0 := by
  have he : P.natDegree = 1 := natDegree_eq_of_le_of_coeff_ne_zero hd
    (fun hz => by rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0)] at h1;exact zero_ne_one h1)
  refine ⟨-(P.coeff 0*P.coeff 1),by rw [neg_sq,mul_pow,h0,h1,one_mul],?_⟩
  rw [eval_eq_sum_range,he,sum_range_succ,sum_range_succ,sum_range_zero]
  simp only [pow_zero,mul_one,zero_add,pow_one]
  linear_combination -(P.coeff 0)*h1

variable {p N k L E H u b m : ℕ} {A B : ℤ[X]}

/-- Neither side can consist of just one block when L is even and
the prime is odd. The calculation works over ZMod (p^H). -/
theorem RowPair.even_blocks (hr : (p,1,N,k) ∈ remaining)
    (f : RowPair p 1 N k A B L E H u b) (hp3 : 3 ≤ p) (hL : Even L) :
    1 < u ∧ 1 < b := by
  have hcnt := f.count
  have hu := f.first
  have hb := f.second
  have hQ := f.Q_gt hr
  let Q := p^H
  let _ : Fact (1 < Q) := ⟨hQ⟩
  have hQ0 : 0 < Q := by unfold Q;omega
  have hE := Nat.zero_lt_of_lt f.above
  let P := row Q E u 0 A
  let R := row Q E b 0 B
  obtain ⟨hm,hd⟩ := row_top hE f.regA f.left.monic f.degA
  have hP : P.natDegree = u := hd
  have hR : R.natDegree ≤ b :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun _ h => row_gt hE f.regB 0 h)
  have htop : P.coeff u = 1 := by rw [← hP];exact hm.coeff_natDegree
  have h0 : (P.coeff 0)^2 = 1 := by
    unfold P
    rw [row_coeff hE f.regA,scaledCoeff,mul_zero,zero_add,Nat.zero_div,tsub_zero]
    have hnn : (Q:ℤ)^u ≠ 0 := by positivity
    have ha : (A.coeff 0).natAbs = Q^u := f.constA
    rcases Int.natAbs_eq_iff.mp ha with h|h
    · rw [h,Nat.cast_pow,Int.ediv_self hnn,Int.cast_one,one_pow]
    · rw [h,Nat.cast_pow,show -(Q:ℤ)^u = -1*(Q:ℤ)^u by ring,
        Int.mul_ediv_cancel _ hnn,Int.cast_neg,Int.cast_one,neg_sq,one_pow]
  have he : P * R = -X^(u+b) - 1 := by
    simpa only [Int.cast_one,map_one] using
      (product_pair hQ0 f.above (by omega : 0 < u+b) f.regA f.regB f.product_eq).1
  have hzero : (R.coeff 0)^2 = 1 := by
    have h := congrArg (fun W : (ZMod Q)[X] => W.coeff 0) he
    have hx : P.coeff 0*R.coeff 0 = -1 := by
      simpa [coeff_X_pow,show u+b ≠ 0 by omega,show 0 ≠ u+b by omega] using h
    have ht := congrArg (fun x => x^2) hx
    simpa only [mul_pow,h0,one_mul,neg_sq,one_pow] using ht
  have hlast : R.coeff b = -1 := by
    have h := coeff_mul_add_eq_of_natDegree_le hP.le hR
    rw [he,htop,one_mul,coeff_sub,coeff_neg,coeff_X_pow,if_pos rfl] at h
    rw [coeff_one,if_neg (by omega : u+b ≠ 0),sub_zero] at h
    exact h.symm
  by_contra h
  have hx : ∃ z : ZMod Q, z^2 = 1 ∧ (P*R).eval z = 0 := by
    by_cases h1 : u = 1
    · obtain ⟨z,hz,hPz⟩ := signed_linear_root P (by omega) h0
        (by rw [← h1,htop,one_pow])
      exact ⟨z,hz,by rw [eval_mul,hPz,zero_mul]⟩
    · have h1' : b = 1 := by omega
      obtain ⟨z,hz,hRz⟩ := signed_linear_root R (by omega) hzero
        (by rw [← h1',hlast,neg_sq,one_pow])
      exact ⟨z,hz,by rw [eval_mul,hRz,mul_zero]⟩
  obtain ⟨z,hz,hz0⟩ := hx
  obtain ⟨j,hj⟩ := hL
  rw [he,eval_sub,eval_neg,eval_pow,eval_X,eval_one,← hcnt,hj,← two_mul,pow_mul,hz,one_pow] at hz0
  have hdiv : (Q:ℤ) ∣ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp
    push_cast
    linear_combination -hz0
  have hle : Q ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd.mp hdiv)
  have hpQ : p ≤ Q := Nat.le_self_pow f.positive.ne' _
  omega

theorem RowPair.four_blocks (hr : (p,1,N,k) ∈ remaining)
    (f : RowPair p 1 N k A B L E H u b) (hp3 : 3 ≤ p) (hL : L = 4) :
    u = 2 ∧ b = 2 := by
  have := f.count
  obtain ⟨hu,hb⟩ := f.even_blocks hr hp3 (by rw [hL];decide)
  omega

theorem gcd_two_degree (hr : (p,m,k) ∈ counterexamples) (hg : m.gcd k = 2) :
    ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ A.natDegree = m ∧ B.natDegree = m+1 ∧
      triZ p 1 (2*m) (2*k) = A*B := by
  have hp3 : 3 ≤ p := hr.2.1
  have hs := (original_slope hr).1
  have ht := ((mem_iff _ _ _).mp hr).2
  obtain ⟨A,B,L,E,H,u,b,_,f⟩ := odd_rows ht hp3 (by omega)
  have hdl := Nat.dvd_gcd (show L ∣ 2*m from ⟨E,f.splitN⟩) (show L ∣ 2*k from ⟨H,f.splitk⟩)
  rw [Nat.gcd_mul_left,hg] at hdl
  have hL : L = 4 := by
    have := f.count
    have := f.first
    have := f.second
    have := f.not_two_all ht
    have hle : L ≤ 4 := Nat.le_of_dvd (by decide) hdl
    have hne : L ≠ 3 := fun h => by rw [h] at hdl;exact (by decide : ¬3 ∣ 2*2) hdl
    omega
  obtain ⟨hu,hb⟩ := f.four_blocks ht hp3 hL
  have hN := f.splitN
  rw [hL] at hN
  exact ⟨A,B,f.left.monic,f.right.monic,by rw [f.degA,hu];omega,
    by rw [f.degB,hb];omega,f.product⟩

theorem eight_degree (hr : (p,8,k) ∈ counterexamples) :
    ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ A.natDegree = 8 ∧ B.natDegree = 9 ∧
      triZ p 1 16 (2*k) = A*B := by
  have hg := Nat.gcd_pos_of_pos_left k (by decide : 0 < 8)
  have hD := (original_filter hr).1
  have hlo := hD.trans_le (Nat.le_of_dvd hg (Nat.ordCompl_dvd (Nat.gcd 8 k) p))
  have hhi := (Nat.le_div_iff_mul_le hg).mp (small_constants hr).2.2
  exact gcd_two_degree hr (by omega)

#print axioms RowPair.even_blocks
#print axioms gcd_two_degree
#print axioms eight_degree
end Trinomial.FiniteApplication
