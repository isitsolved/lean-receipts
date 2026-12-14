import RowProduct8

/-! The full truncated product in the scaled coordinates, including
the constant and linear rows over the possibly nonreduced ring ℤ/Q. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.RowDerivative
variable {e Q u v i r d : ℕ} {s : ℤ} {A B : ℤ[X]}

def rhsRow (Q d i : ℕ) (s : ℤ) : (ZMod Q)[X] :=
  if i = 0 then -X^d - C (s:ZMod Q) else if i = 1 then X^d else 0

lemma row_gt (he : 0 < e) (h : regular Q e u A) (i : ℕ) (hr : u < r) :
    (row Q e u i A).coeff r = 0 := by
  rw [row_coeff he h,scaled_zero h,Int.cast_zero]
  rw [Nat.mul_add_div he]
  exact hr.trans_le (Nat.le_add_right _ _)

lemma row_top [Nontrivial (ZMod Q)] (he : 0 < e) (h : regular Q e u A)
    (ha : A.Monic) (hu : A.natDegree = e*u) :
    (row Q e u 0 A).Monic ∧ (row Q e u 0 A).natDegree = u := by
  have hm : (row Q e u 0 A).coeff u = 1 := by
    rw [row_coeff he h,scaledCoeff,add_zero,Nat.mul_div_cancel_left _ he,
        Nat.sub_self,pow_zero,Int.ediv_one,← hu,ha.coeff_natDegree,Int.cast_one]
  have hl := (natDegree_le_iff_coeff_eq_zero).mpr (fun r hr => row_gt he h 0 hr : ∀ r, u < r →
    (row Q e u 0 A).coeff r = 0)
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one u hl hm,
    natDegree_eq_of_le_of_coeff_ne_zero hl (by rw [hm];exact one_ne_zero)⟩

lemma row_short (he : 0 < e) (h : regular Q e u A) (hu : A.natDegree = e*u)
    (hi : 0 < i) (r : ℕ) (hr : u ≤ r) : (row Q e u i A).coeff r = 0 := by
  rw [row_coeff he h,scaledCoeff,coeff_eq_zero_of_natDegree_lt
    (by rw [hu];exact (Nat.mul_le_mul_left e hr).trans_lt (by omega) : A.natDegree < e*r+i),
    Int.zero_ediv,Int.cast_zero]

lemma rhs_coeff (hQ : 0 < Q) (he : 1 < e) (hd : 0 < d) (hi : i < e)
    (hr : r ≤ d) (s : ℤ) :
    (scaledCoeff Q e d (X^(e*d+1)-X^(e*d)-C (s*(Q:ℤ)^d)) (e*r+i) : ZMod Q) =
      (rhsRow Q d i s).coeff r := by
  have he0 : 0 < e := by omega
  rw [scaledCoeff,Nat.mul_add_div he0,Nat.div_eq_of_lt hi,add_zero,coeff_sub,
    coeff_sub,coeff_X_pow,coeff_X_pow,coeff_C]
  by_cases h : r = d
  · subst r
    have hp : 0 < e*d := Nat.mul_pos he0 hd
    by_cases ha : i = 0
    · subst i;simp [rhsRow,hp.ne',hd.ne',-map_intCast,coeff_C]
    by_cases hb : i = 1
    · subst i;simp [rhsRow]
    simp [rhsRow,ha,hb]
  have hl : e*r+i < e*d := calc
    _ < e*(r+1) := by rw [Nat.mul_succ];omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  rw [if_neg (by omega),if_neg (by omega),sub_zero]
  by_cases hi0 : i = 0
  · subst i
    by_cases hr0 : r = 0
    · subst r
      simp [rhsRow,Ne.symm hd.ne']
      rw [← neg_mul,Int.mul_ediv_cancel _ (by positivity),Int.cast_neg]
    have hpos : 0 < e*r := Nat.mul_pos he0 (by omega)
    simp [rhsRow,hpos.ne',hr0,h,-map_intCast,coeff_C]
  by_cases hi1 : i = 1 <;> simp [rhsRow,hi0,hi1,h]

theorem row_product (hQ : 0 < Q) (he : 1 < e) (hd : 0 < u+v) (hi : i < e)
    (hA : regular Q e u A) (hB : regular Q e v B)
    (hf : A*B = X^(e*(u+v)+1)-X^(e*(u+v))-C (s*(Q:ℤ)^(u+v))) :
    (∑ b ∈ antidiagonal i, row Q e u b.1 A * row Q e v b.2 B) = rhsRow Q (u+v) i s := by
  ext r
  by_cases hr : r ≤ u+v
  · rw [← scaled_product hQ hi hA hB r hr,hf]
    exact rhs_coeff hQ he hd hi hr s
  have he0 : 0 < e := by omega
  have hz : (rhsRow Q (u+v) i s).coeff r = 0 := by
    unfold rhsRow
    split_ifs <;> simp [show r ≠ 0 by omega,show r ≠ u+v by omega,-map_intCast,coeff_C]
  rw [hz,finsetSum_coeff]
  apply sum_eq_zero
  intro b _
  rw [coeff_mul]
  apply sum_eq_zero
  intro a ha
  have := mem_antidiagonal.mp ha
  by_cases hx : u < a.1
  · rw [row_gt he0 hA _ hx,zero_mul]
  · rw [row_gt he0 hB _ (by omega : v < a.2),mul_zero]

theorem product_pair (hQ : 0 < Q) (he : 1 < e) (hd : 0 < u+v)
    (hA : regular Q e u A) (hB : regular Q e v B)
    (hf : A*B = X^(e*(u+v)+1)-X^(e*(u+v))-C (s*(Q:ℤ)^(u+v))) :
    row Q e u 0 A * row Q e v 0 B = -X^(u+v) - C (s:ZMod Q) ∧
    row Q e u 1 A * row Q e v 0 B + row Q e u 0 A * row Q e v 1 B = X^(u+v) := by
  have h0 := row_product hQ he hd (by omega : 0 < e) hA hB hf
  have h1 := row_product hQ he hd he hA hB hf
  have h : antidiagonal (1:ℕ) = {(1,0),(0,1)} := by decide
  exact ⟨by simpa [rhsRow] using h0,by simpa [rhsRow,h] using h1⟩

#print axioms row_product
end Trinomial.RowDerivative
