import RieszOrder8Rotation

/-! All the signed roots in the target are reductions of signed roots.
The proof uses only injectivity on the source roots and their images. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication

theorem signed_root_surj {F K : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field K]
    {L : ℕ} {s : ℤ} {ρ : F → K} (hs : s=1 ∨ s= -1) (hL : 0 < L)
    (hinj : Set.InjOn ρ {t | t^L = -(s:F)})
    (hρ : ∀ t, t^L = -(s:F) → (ρ t)^L = -(s:K)) {a : K} (ha : a^L = -(s:K)) :
    ∃ t : F, t^L = -(s:F) ∧ ρ t = a := by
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
  by_contra hn
  let S := insert a (T.image ρ)
  have hS : S.card = L+1 := by
    have h0 : a ∉ T.image ρ := by
      intro hz
      obtain ⟨t,ht,hz⟩ := Finset.mem_image.mp hz
      exact hn ⟨t,(hT t).mp ht,hz⟩
    have hinj' : Set.InjOn ρ T := fun x hx y hy =>
      hinj ((hT x).mp hx) ((hT y).mp hy)
    unfold S
    rw [Finset.card_insert_of_notMem h0,Finset.card_image_iff.mpr hinj',hcard]
  have hroot (b : K) (hb : b ∈ S) : (X^L + C (s:K)).eval b = 0 := by
    rw [eval_add,eval_pow,eval_X,eval_C,add_eq_zero_iff_eq_neg]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    exact hρ t ((hT t).mp ht)
  apply (monic_X_pow_add_C (s:K) hL.ne').ne_zero
  apply (X^L + C (s:K)).eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f:=fun a : S => a.val)
    Subtype.val_injective (fun a => hroot a.val a.property)
  rw [Fintype.card_coe,hS,natDegree_X_pow_add_C]
  exact Nat.lt_succ_self L

#print axioms signed_root_surj
end Trinomial.FiniteApplication
