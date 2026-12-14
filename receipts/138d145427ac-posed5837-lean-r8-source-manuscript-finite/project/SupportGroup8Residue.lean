import SupportGroup8Fiber

/-! §7. Derive the support congruence from the shape of the reduced
polynomial on signed roots. Only one nonzero evaluation is needed. -/
noncomputable section
namespace Trinomial.LabelSupport
open Polynomial Finset
variable {k : Type*} [Field k] {L r : ℕ} {U A B : ℤ[X]} {σ : ℤ} {w s : k}

lemma rotation_by_index (hr : r = coeffPeriod L U) (hr0 : 0 < r)
    (hw : IsPrimitiveRoot w r) (i : U.support) (t : k) :
    U.eval₂ (Int.castRingHom k) (w*t) =
      w^i.val * U.eval₂ (Int.castRingHom k) t := by
  simp only [eval₂_eq_sum,Polynomial.sum_def,mul_sum]
  apply sum_congr rfl
  intro j hj
  have h : (r:ℤ) ∣ (j:ℤ) - (i.val:ℤ) := by
    rw [hr]
    exact period_dvd_sub L (fun j : U.support => j.val) ⟨j,hj⟩ i
  have hv := (hw.zpow_eq_one_iff_dvd _).mpr h
  rw [zpow_sub₀ (hw.ne_zero hr0.ne'),zpow_natCast,zpow_natCast,
    div_eq_one_iff_eq (pow_ne_zero _ (hw.ne_zero hr0.ne'))] at hv
  rw [mul_pow,hv]
  ring

/-- The factor V accounts for the scalar and the power (C* J)^E. -/
def ReducedShape (U : ℤ[X]) (L r : ℕ) (s : k) : Prop :=
  (∃ V : k → k, ∀ t, t^L = s → U.eval₂ (Int.castRingHom k) t = t * V (t^r)) ∧
  (∃ t, t^L = s ∧ U.eval₂ (Int.castRingHom k) t ≠ 0)

theorem support_one (hr : r = coeffPeriod L U) (hr0 : 0 < r)
    (hw : IsPrimitiveRoot w r) (h : ReducedShape U L r s) :
    ∃ i : U.support, (r:ℤ) ∣ ((i.val:ℤ) - 1) := by
  obtain ⟨⟨V,hV⟩,t,ht,hn⟩ := h
  have hu : U ≠ 0 := by
    intro h0
    rw [h0,eval₂_zero] at hn
    contradiction
  obtain ⟨i⟩ : Nonempty U.support := nonempty_coe_sort.mpr (support_nonempty.mpr hu)
  have hwL : w^L = 1 := (hw.pow_eq_one_iff_dvd L).mpr (by
    rw [hr]; exact period_dvd_length L _)
  have ht' : (w*t)^L = s := by rw [mul_pow,hwL,one_mul,ht]
  have hv : w^i.val = w := by
    apply mul_right_cancel₀ hn
    rw [← rotation_by_index hr hr0 hw i t,hV _ ht',hV _ ht,mul_pow,hw.pow_eq_one,
      one_mul,mul_assoc]
  refine ⟨i,(hw.zpow_eq_one_iff_dvd _).mp ?_⟩
  rw [zpow_sub₀ (hw.ne_zero hr0.ne'),zpow_natCast,zpow_one,hv,
    div_self (hw.ne_zero hr0.ne')]

/-- A useful form directly on the two reduced factors. -/
theorem shape_from_factors {V : k → k}
    (h : ∀ t : k, t^L = -(σ:k) →
      (-(A.coeff 0:k)) * A.reverse.eval₂ (Int.castRingHom k) t *
        B.eval₂ (Int.castRingHom k) t = t * V (t^r))
    (hn : ∃ t : k, t^L = -(σ:k) ∧ t * V (t^r) ≠ 0) :
    ReducedShape (signedU L σ A B) L r (-(σ:k)) := by
  have he (t : k) (ht : t^L = -(σ:k)) :
      (signedU L σ A B).eval₂ (Int.castRingHom k) t = t * V (t^r) := by
    have hu := congrArg (eval₂ (Int.castRingHom k) t)
      (modByMonic_add_div (C (-A.coeff 0) * A.reverse * B) (X ^ L + C σ))
    simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,Int.coe_castRingHom,
      Int.cast_neg,ht,neg_add_cancel,zero_mul,add_zero] at hu
    exact hu.trans (h t ht)
  obtain ⟨t,ht,hv⟩ := hn
  exact ⟨⟨V,he⟩,t,ht,by rwa [he t ht]⟩

#print axioms support_one
#print axioms shape_from_factors
end Trinomial.LabelSupport
