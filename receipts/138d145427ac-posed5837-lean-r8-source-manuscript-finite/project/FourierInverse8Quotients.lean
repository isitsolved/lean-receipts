import FourierInverse8Mirror
/-! §7. Polynomial quotients for both branches of the middle valuation. -/
noncomputable section
open Polynomial Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p H E L N k u b Q : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] {ρ : F → K}

lemma eval₂_rev_at (P : ℤ[X]) {t : F} (ht0 : t ≠ 0) :
    P.reverse.eval₂ (Int.castRingHom F) t =
      P.eval₂ (Int.castRingHom F) t⁻¹*t^P.natDegree := by
  let _ := invertibleOfNonzero (inv_ne_zero ht0)
  have hr := eval₂_reverse_mul_pow (Int.castRingHom F) t⁻¹ P
  rw [invOf_eq_inv,inv_inv] at hr
  rw [←hr,inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ht0),mul_one]

theorem signedU_quotients [CharZero F] {t : F} (hs : s=1 ∨ s= -1) (hl : 0<L)
    (hp : 0<p) (he : 0<E)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (ht : t^L = -(s:F)) :
    let r := (signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t / ((p:F)^H*t)
    r = (C (A₁.coeff 0)*A₁.reverse).eval₂ (Int.castRingHom F) t /
        (A₁*X).eval₂ (Int.castRingHom F) t ∧
    r = (C (A₁.coeff 0)*C ((-s)^E)*B₁).eval₂ (Int.castRingHom F) t /
        B₁.reverse.eval₂ (Int.castRingHom F) t := by
  have ht0 : t ≠ 0 := by
    intro hz;rw [hz,zero_pow hl.ne'] at ht
    rcases hs with h|h <;> rw [h] at ht <;> norm_num at ht
  have hq : (p:F)^H ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have hi : (t⁻¹)^L = -(s:F) := by rw [inv_pow,ht];rcases hs with h|h <;> rw [h] <;> simp
  have h1 := transformed_product_at g hs he ht
  have h2 := transformed_product_at g hs he hi
  have hA := left_ne_zero_of_mul (h1.symm ▸ neg_ne_zero.mpr hq)
  have hB := right_ne_zero_of_mul (h2.symm ▸ neg_ne_zero.mpr hq)
  have hdeg := (transformed_data (Q:=p^H) (E:=E) hs hl).1
  rw [←g.product,natDegree_mul g.monic.ne_zero (by
    intro hz;rw [hz,eval₂_zero,mul_zero] at h1;exact (neg_ne_zero.mpr hq) h1.symm)] at hdeg
  have hpow : t^A₁.natDegree*t^B₁.natDegree = (-(s:F))^E*t := by
    rw [←pow_add,hdeg,pow_succ,Nat.mul_comm E L,pow_mul,ht]
  dsimp only
  rw [signedU_reverse_at _ _ ht ht0]
  simp only [eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom,Int.cast_pow,Int.cast_neg,
    eval₂_rev_at _ ht0]
  constructor
  · rw [div_eq_div_iff (mul_ne_zero hq ht0) (mul_ne_zero hA ht0)]
    linear_combination -(A₁.coeff 0:F)*A₁.eval₂ (Int.castRingHom F) t⁻¹*t^A₁.natDegree*t*h1
  · rw [div_eq_div_iff (mul_ne_zero hq ht0) (mul_ne_zero hB (pow_ne_zero _ ht0))]
    linear_combination -(A₁.coeff 0:F)*B₁.eval₂ (Int.castRingHom F) t*t^A₁.natDegree*t^B₁.natDegree*h2 +
      (A₁.coeff 0:F)*B₁.eval₂ (Int.castRingHom F) t*(p:F)^H*hpow

#print axioms signedU_quotients
end Trinomial.FiniteApplication
