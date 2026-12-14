import RieszOrder8Direct
import SupportGroup8Reduction

/-! Detect the period of a row from its roots, with no choice of
splitting of the row itself. The auxiliary polynomial (P(wX)-P(X))*Q
has the L reduced roots and also 0, yet degree at most L. -/
noncomputable section
open Polynomial Real Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p E H L u v r N k : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {F K : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field K]

theorem rotation_support {P Q : K[X]} {w : K} {ρ : F → K}
    (hs : s=1 ∨ s= -1) (hL : 0 < L)
    (hinj : Set.InjOn ρ {t | t^L = -(s:F)})
    (hρ : ∀ t, t^L = -(s:F) → (ρ t)^L = -(s:K))
    (hpq : P*Q = -X^L - C (s:K)) (hr : 0 < r) (hw : IsPrimitiveRoot w r)
    (hrot : ∀ t, t^L = -(s:F) → P.eval (ρ t)=0 → P.eval (w*ρ t)=0) :
    ∀ i, P.coeff i ≠ 0 → r ∣ i := by
  classical
  let T := (X^L + C (s:F)).roots.toFinset
  have hT (t : F) : t ∈ T ↔ t^L = -(s:F) := by
    unfold T
    rw [Multiset.mem_toFinset,
      mem_roots (monic_X_pow_add_C (s:F) hL.ne').ne_zero,IsRoot.def,
      eval_add,eval_pow,eval_X,eval_C,add_eq_zero_iff_eq_neg]
  have hcard : T.card = L := by
    have hne : -(s:F) ≠ 0 := by rcases hs with rfl|rfl <;> simp
    have hspl := IsAlgClosed.splits (X^L + C (s:F))
    have hsep : Separable (X^L + C (s:F)) := by
      simpa only [map_neg,sub_neg_eq_add] using
        separable_X_pow_sub_C (-(s:F)) (by exact_mod_cast hL.ne' : (L:F) ≠ 0) hne
    unfold T
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← hspl.natDegree_eq_card_roots,natDegree_X_pow_add_C]
  let S := insert (0:K) (T.image ρ)
  have hS : S.card = L+1 := by
    have h0 : (0:K) ∉ T.image ρ := by
      intro hz
      obtain ⟨t,ht,hz⟩ := Finset.mem_image.mp hz
      have h := hρ t ((hT t).mp ht)
      rw [hz,zero_pow hL.ne'] at h
      rcases hs with rfl|rfl <;> norm_num at h
    have hinj' : Set.InjOn ρ T := fun a ha b hb =>
      hinj ((hT a).mp ha) ((hT b).mp hb)
    unfold S
    rw [Finset.card_insert_of_notMem h0,Finset.card_image_iff.mpr hinj',hcard]
  let D := (P.comp (C w * X) - P)*Q
  have hzero (a : K) (ha : a ∈ S) : D.eval a = 0 := by
    unfold D
    rw [eval_mul,eval_sub,eval_comp,eval_mul,eval_C,eval_X]
    rcases Finset.mem_insert.mp ha with rfl | hai
    · simp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hai
    have ht' := (hT t).mp ht
    have hp : P.eval (ρ t)*Q.eval (ρ t) = 0 := by
      rw [← eval_mul,hpq,eval_sub,eval_neg,eval_pow,eval_X,eval_C,hρ t ht',neg_neg,sub_self]
    rcases mul_eq_zero.mp hp with h|h
    · rw [hrot t ht' h,h,sub_self,zero_mul]
    · rw [h,mul_zero]
  have hprod : P*Q ≠ 0 := by
    rw [hpq,show -X^L - C (s:K) = -(X^L + C (s:K)) by ring]
    exact neg_ne_zero.mpr (monic_X_pow_add_C _ hL.ne').ne_zero
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hprod
  have hdeg : P.natDegree + Q.natDegree = L := by
    rw [← natDegree_mul hp hq,hpq,show -X^L - C (s:K) = -(X^L + C (s:K)) by ring,
      natDegree_neg,natDegree_X_pow_add_C]
  have hdegD : D.natDegree ≤ L := by
    unfold D
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add_right (natDegree_sub_le _ _) _).trans
    rw [natDegree_comp,natDegree_C_mul_X w (hw.ne_zero hr.ne'),mul_one,max_self,hdeg]
  have hD : D=0 := by
    apply D.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f:=fun a : S => a.val)
      Subtype.val_injective (fun a => hzero a.val a.property)
    rw [Fintype.card_coe,hS]
    exact Nat.lt_succ_of_le hdegD
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hD).resolve_right hq)
  intro i hi
  apply (hw.pow_eq_one_iff_dvd i).mp
  apply mul_left_cancel₀ hi
  rw [← comp_C_mul_X_coeff,he,mul_one]

#print axioms rotation_support
end Trinomial.FiniteApplication
