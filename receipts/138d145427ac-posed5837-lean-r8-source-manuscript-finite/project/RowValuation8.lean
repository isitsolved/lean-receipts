import SupportGroup8Transform
import SupportGroup8Fiber

/-! §7, the valuation formula (12). The residue tests on the two
transformed factors suffice. The values at all inverse arguments and
the normalization by H are deduced internally. -/
noncomputable section
open Polynomial Finset Trinomial.LabelSupport
namespace Trinomial.FiniteApplication
variable {F : Type*} [Field F] {A A₁ B₁ : ℤ[X]} {p L H E : ℕ} {s : ℤ}
  {t : F} (v : AddValuation F (WithTop ℚ))

lemma transformed_product_at (f : TransformedFactors A s L E (p^H) A₁ B₁)
    (hs : s=1 ∨ s= -1) (he : 0 < E) (ht : t^L = -(s:F)) :
    A₁.eval₂ (Int.castRingHom F) t * B₁.eval₂ (Int.castRingHom F) t = -(p:F)^H := by
  have hz : 1 + (s:F) * t^L = 0 := by
    rw [ht]
    rcases hs with rfl|rfl <;> norm_num
  rw [← eval₂_mul,f.product,transformed,eval₂_sub,eval₂_mul,eval₂_X,eval₂_pow,eval₂_add,eval₂_one,
    eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_C]
  change t * (1 + (s:F) * t^L)^E - ((↑(p^H:ℕ):ℤ):F) = _
  rw [hz,zero_pow he.ne',mul_zero,zero_sub,Int.cast_natCast,Nat.cast_pow]

lemma signedU_reverse_at (A₁ B₁ : ℤ[X]) (ht : t^L = -(s:F)) (ht0 : t ≠ 0) :
    (signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t =
      (-(A₁.coeff 0:F)) * (A₁.eval₂ (Int.castRingHom F) t⁻¹*t^A₁.natDegree) *
        B₁.eval₂ (Int.castRingHom F) t := by
  have hu := congrArg (eval₂ (Int.castRingHom F) t)
    (modByMonic_add_div (C (-A₁.coeff 0) * A₁.reverse * B₁) (X ^ L + C s))
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,Int.coe_castRingHom,
    Int.cast_neg,ht,neg_add_cancel,zero_mul,add_zero] at hu
  let _ := invertibleOfNonzero (inv_ne_zero ht0)
  have hr := eval₂_reverse_mul_pow (Int.castRingHom F) t⁻¹ A₁
  rw [invOf_eq_inv,inv_inv] at hr
  rw [signedU,hu]
  have he : A₁.reverse.eval₂ (Int.castRingHom F) t =
      A₁.eval₂ (Int.castRingHom F) t⁻¹*t^A₁.natDegree := by
    rw [← hr,inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ht0),mul_one]
  rw [he]

lemma transformed_values [DecidableEq F] {I : Finset F}
    (f : TransformedFactors A s L E (p^H) A₁ B₁)
    (hv : v p = 1) (hs : s=1 ∨ s= -1) (he : 0 < E)
    (hA : ∀ x : F, x^L = -(s:F) → x⁻¹ ∉ I → v (A₁.eval₂ (Int.castRingHom F) x) = 0)
    (hB : ∀ x : F, x^L = -(s:F) → x⁻¹ ∈ I → v (B₁.eval₂ (Int.castRingHom F) x) = 0)
    (ht : t^L = -(s:F)) :
    v (A₁.eval₂ (Int.castRingHom F) t) = ↑(if t⁻¹ ∈ I then (H:ℚ) else 0) ∧
    v (B₁.eval₂ (Int.castRingHom F) t) = ↑(if t⁻¹ ∈ I then (0:ℚ) else H) := by
  have hm := congrArg v (transformed_product_at f hs he ht)
  rw [v.map_mul,v.map_neg,v.map_pow,hv,← WithTop.coe_one,← WithTop.coe_nsmul,
    nsmul_eq_mul,mul_one] at hm
  by_cases hi : t⁻¹ ∈ I
  · rw [hB _ ht hi,add_zero] at hm
    simp [hi,hm,hB _ ht hi]
  · rw [hA _ ht hi,zero_add] at hm
    simp [hi,hm,hA _ ht hi]

theorem label_values_of_units [DecidableEq F] {I : Finset F}
    (f : TransformedFactors A s L E (p^H) A₁ B₁)
    (hv : v p = 1) (hs : s=1 ∨ s= -1) (he : 0 < E) (hl : 0 < L)
    (hA : ∀ x : F, x^L = -(s:F) → x⁻¹ ∉ I → v (A₁.eval₂ (Int.castRingHom F) x) = 0)
    (hB : ∀ x : F, x^L = -(s:F) → x⁻¹ ∈ I → v (B₁.eval₂ (Int.castRingHom F) x) = 0) :
    LabelValues v (signedU L s A₁ B₁) L H (-(s:F)) I := by
  intro t ht
  have ht0 : t ≠ 0 := by
    intro h
    rw [h,zero_pow hl.ne'] at ht
    rcases hs with rfl|rfl <;> norm_num at ht
  have hinv : (t⁻¹)^L = -(s:F) := by rw [inv_pow,ht];rcases hs with rfl|rfl <;> simp
  have hz : v t = 0 := by
    have hz' : v (t^L) = ↑(0:ℚ) := by
      rw [ht,v.map_neg,WithTop.coe_zero]
      rcases hs with rfl|rfl <;> simp [v.map_neg]
    simpa using WildBlock.divide_value v hl hz'
  have hc : v (-(A₁.coeff 0:F)) = 0 := by
    rcases f.constant with h|h <;> rw [h] <;> simp [v.map_neg]
  have ha := (transformed_values v f hv hs he hA hB hinv).1
  rw [inv_inv] at ha
  have hb := (transformed_values v f hv hs he hA hB ht).2
  rw [signedU_reverse_at _ _ ht ht0,v.map_mul,v.map_mul,v.map_mul,v.map_pow,hz,
    smul_zero,add_zero,hc,zero_add,ha,hb,← WithTop.coe_add]
  split_ifs <;> congr 1 <;> ring

#print axioms label_values_of_units
end Trinomial.FiniteApplication
