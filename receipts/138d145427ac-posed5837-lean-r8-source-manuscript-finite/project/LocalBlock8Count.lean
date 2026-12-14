import LocalBlock8Multiplicity
import RowTrinomial8
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! §7. If a side of the residue partition is confined to a single
square fibre, its cardinality is at most two, and at most one in
characteristic two. -/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8

section
variable {K : Type*} [Field K] [IsAlgClosed K] {p L : ℕ} [CharP K p]
  {A B : K[X]} {s : ℤ} {c : K}

lemma square_fiber_bound (hsep : A.Separable)
    (hroot : ∀ t : K, A.IsRoot t → t^2=c) :
    A.natDegree ≤ 2 ∧ (p=2 → A.natDegree ≤ 1) := by
  classical
  have hnodup := nodup_roots hsep
  rw [(IsAlgClosed.splits A).natDegree_eq_card_roots]
  have ha : A ≠ 0 := hsep.ne_zero
  have hall : ∀ t ∈ A.roots, t^2=c :=
    fun t ht => hroot t ((mem_roots ha).mp ht)
  constructor
  · have hle : A.roots ≤ (X^2-C c).roots := by
      apply (Multiset.le_iff_subset hnodup).mpr
      intro t ht
      apply (mem_roots (X_pow_sub_C_ne_zero (by decide : 0<2) c)).mpr
      rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,hall t ht,sub_self]
    have hb := (Multiset.card_le_card hle).trans (card_roots' _)
    rwa [natDegree_X_pow_sub_C] at hb
  · intro hp
    subst p
    rw [← Multiset.toFinset_card_of_nodup hnodup,Finset.card_le_one]
    intro x hx y hy
    apply frobenius_inj K 2
    rw [frobenius_def,frobenius_def,hall x (Multiset.mem_toFinset.mp hx),
      hall y (Multiset.mem_toFinset.mp hy)]

omit [IsAlgClosed K] in
lemma signed_separable (hs : s=1 ∨ s= -1) (hpl : ¬p∣L)
    (hprod : A*B= -X^L - C (s:K)) : (-A*B).Separable := by
  have hsz : -(s:K) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hL : (L:K) ≠ 0 := mt (CharP.cast_eq_zero_iff _ _ _).mp hpl
  rw [neg_mul,hprod,show -(-(X:K[X])^L-C (s:K)) = X^L-C (-(s:K)) by rw [map_neg];ring]
  exact separable_X_pow_sub_C _ hL hsz

theorem selected_degree_bound (hs : s=1 ∨ s= -1) (_hl : 0<L) (hpl : ¬p∣L)
    (hprod : A*B= -X^L - C (s:K))
    (hroot : ∀ t : K, t^L= -(s:K) → A.eval t⁻¹ = 0 → t^2=c) :
    A.natDegree ≤ 2 ∧ (p=2 → A.natDegree ≤ 1) := by
  have hsep := signed_separable hs hpl hprod
  have hAsep : A.Separable := hsep.of_dvd (dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)
  apply square_fiber_bound (c := c⁻¹) hAsep
  intro t ht
  have hAB := ht.dvd (dvd_mul_right A B)
  rw [hprod,IsRoot.def,eval_sub,eval_neg,eval_pow,eval_X,eval_C,sub_eq_zero] at hAB
  have hpow : t^L = -(s:K) := by rw [← hAB,neg_neg]
  have hh := hroot t⁻¹ ((root_condition_inv hs t L).mpr hpow) (by rwa [inv_inv])
  rw [inv_pow] at hh
  exact inv_eq_iff_eq_inv.mp hh

theorem complement_degree_bound (hs : s=1 ∨ s= -1) (hl : 0<L) (hpl : ¬p∣L)
    (hprod : A*B= -X^L - C (s:K))
    (hroot : ∀ t : K, t^L= -(s:K) → A.eval t⁻¹ ≠ 0 → t^2=c) :
    B.natDegree ≤ 2 ∧ (p=2 → B.natDegree ≤ 1) := by
  have hc : IsCoprime A B :=
    (IsCoprime.neg_left_iff _ _).mp (signed_separable hs hpl hprod).isCoprime
  apply selected_degree_bound (B:=A) (c:=c) hs hl hpl (by rw [mul_comm];exact hprod)
  intro t ht hb
  apply hroot t ht
  intro ha
  exact not_isUnit_X_sub_C t⁻¹
    (hc.isUnit_of_dvd' (dvd_iff_isRoot.mpr ha) (dvd_iff_isRoot.mpr hb))
end

section
open Trinomial.RowDerivative
variable {K : Type*} [Field K] {Q e u v : ℕ} {A B : ℤ[X]} {s : ℤ}

lemma row_pair_product (hQ : 0 < Q) (he : 1 < e) (hd : 0 < u+v)
    (hA : regular Q e u A) (hB : regular Q e v B)
    (hf : A*B = X^(e*(u+v)+1)-X^(e*(u+v))-C (s*(Q:ℤ)^(u+v)))
    (φ : ZMod Q →+* K) :
    (row Q e u 0 A).map φ * (row Q e v 0 B).map φ = -X^(u+v)-C (s:K) := by
  rw [← Polynomial.map_mul, (product_pair hQ he hd hA hB hf).1, Polynomial.map_sub,
    Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_intCast]

theorem row_pair_degrees [Nontrivial (ZMod Q)] (hQ : 0 < Q) (he : 1 < e) (hd : 0 < u+v)
    (hA : regular Q e u A) (hB : regular Q e v B)
    (hf : A*B = X^(e*(u+v)+1)-X^(e*(u+v))-C (s*(Q:ℤ)^(u+v)))
    (ha : A.Monic) (hu : A.natDegree = e*u) (φ : ZMod Q →+* K) :
    ((row Q e u 0 A).map φ).natDegree = u ∧ ((row Q e v 0 B).map φ).natDegree = v := by
  obtain ⟨hm,hdA⟩ := row_top (by omega : 0<e) hA ha hu
  have ha' := (hm.natDegree_map φ).trans hdA
  have hprod := row_pair_product hQ he hd hA hB hf φ
  rw [show -(X:K[X])^(u+v)-C (s:K) = -(X^(u+v)-C (-(s:K))) by rw [map_neg];ring] at hprod
  have hn := (mul_ne_zero_iff.mp (hprod ▸ neg_ne_zero.mpr
    (X_pow_sub_C_ne_zero hd (-(s:K))) :
    (row Q e u 0 A).map φ * (row Q e v 0 B).map φ ≠ 0))
  have heq := congrArg Polynomial.natDegree hprod
  rw [natDegree_mul hn.1 hn.2,ha',natDegree_neg,natDegree_X_pow_sub_C] at heq
  exact ⟨ha',Nat.add_left_cancel heq⟩
end

#print axioms selected_degree_bound
#print axioms complement_degree_bound
#print axioms row_pair_degrees
end Trinomial.LocalBlock8
