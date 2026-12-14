import RowEquation8

/-! Recurrence on the bottom coefficients of every row. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.RowDerivative
variable {R : Type*} [CommRing R] {u v d n e Q : ℕ} {s : ℤ} {A B : ℤ[X]}

lemma coprime_rows {a b x y : R[X]} {t : R} (ht : IsUnit t)
    (h0 : a*b = -X^d - C t) (h1 : x*b + a*y = X^d) : IsCoprime a b := by
  obtain ⟨w,hw⟩ := (ht.map (C : R →+* R[X])).exists_left_inv
  refine ⟨-w*(b+y),-w*x,?_⟩
  linear_combination -w * h0 - w * h1 + hw

lemma euler_pow (d : ℕ) : (X:R[X])*derivative (X^d) = C (d:R)*X^d := by
  ext i
  rw [euler_coeff,coeff_C_mul,coeff_X_pow]
  split
  · subst i;simp
  · simp

lemma rhs_err (Q d n : ℕ) (s : ℤ) :
    err d (0:ZMod Q) (fun i => rhsRow Q d i s) n = 0 := by
  unfold err up diag
  match n with
  | 0 =>
    simp only [rhsRow,if_true,if_false,show (1:ℕ) ≠ 0 by decide,Nat.cast_zero,Nat.cast_one,zero_add,
      map_zero,map_one,one_mul,zero_mul,sub_zero,map_sub,map_neg,derivative_C,mul_neg,euler_pow]
    ring
  | 1 =>
    simp [rhsRow,euler_pow]
  | n+2 => simp [rhsRow]

theorem coeff_recurrence [Nontrivial (ZMod Q)] (hQ : 0 < Q) (he : 1 < e)
    (hd : 0 < u+v) (hs : IsUnit (s:ZMod Q))
    (hA : regular Q e u A) (hB : regular Q e v B)
    (ha : A.Monic) (hda : A.natDegree = e*u)
    (hf : A*B = X^(e*(u+v)+1)-X^(e*(u+v))-C (s*(Q:ℤ)^(u+v))) (hn : n+1 < e) :
    ((u+v:ℕ):ZMod Q)*(((n+1:ℕ):ZMod Q)*(scaledCoeff Q e u A (n+1):ZMod Q) -
      n*(scaledCoeff Q e u A n:ZMod Q)) = (u:ZMod Q)*(scaledCoeff Q e u A n:ZMod Q) := by
  let F := fun i => row Q e u i A
  let G := fun i => row Q e v i B
  have he0 : 0 < e := by omega
  obtain ⟨hm,hu⟩ := row_top he0 hA ha hda
  obtain ⟨h0,h1⟩ := product_pair hQ he hd hA hB hf
  have hcp : IsCoprime (F 0) (G 0) := coprime_rows hs h0 h1
  have hprod : ∀ j, j < e → convolution F G j = rhsRow Q (u+v) j s :=
    fun _ hj => row_product hQ he hd hj hA hB hf
  have herr : ∀ j, j+1 < e → err (u+v) (0:ZMod Q) (convolution F G) j = 0 := by
    intro j hj
    have hh := rhs_err Q (u+v) j s
    unfold err up diag at hh ⊢
    rw [hprod _ hj,hprod j (by omega)]
    exact hh
  have hh := (err_vanish hcp hm hu (fun _ hj => row_short he0 hA hda hj) herr hn).1
  have hw := congrArg (fun P : (ZMod Q)[X] => P.coeff 0) hh
  simp only [err,coeff_sub,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,up,diag,F,
    row_coeff he0 hA,mul_zero,zero_add,coeff_zero,sub_eq_zero] at hw
  exact hw

theorem coeff_cumulative [Nontrivial (ZMod Q)] (hQ : 0 < Q) (he : 1 < e)
    (hd : 0 < u+v) (hs : IsUnit (s:ZMod Q))
    (hA : regular Q e u A) (hB : regular Q e v B)
    (ha : A.Monic) (hda : A.natDegree = e*u)
    (hf : A*B = X^(e*(u+v)+1)-X^(e*(u+v))-C (s*(Q:ℤ)^(u+v))) (hn : n < e) :
    ((u+v:ℕ):ZMod Q)*(n*(scaledCoeff Q e u A n:ZMod Q)) =
    (u:ZMod Q) * ∑ i ∈ range n, (scaledCoeff Q e u A i:ZMod Q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,← ih (by omega)]
    have hh := coeff_recurrence hQ he hd hs hA hB ha hda hf hn
    rw [mul_sub] at hh
    exact (sub_eq_iff_eq_add'.mp hh)

#print axioms coeff_cumulative
end Trinomial.RowDerivative
