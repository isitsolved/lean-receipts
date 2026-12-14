import SupportGroup8Weights
import LocalBlock8Symmetric

/-! §7. If all valuations equal H, identify the complete reciprocal
product. In every case its rotation law follows from the support period. -/
noncomputable section
open Polynomial Trinomial.LabelSupport
namespace Trinomial.FiniteApplication
variable {p H E L N k u b : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] [DecidableEq F] [DecidableEq K] [CharP K p]
  [IsAlgClosed K] [IsAlgClosed F] [CharZero F] {ρ : F → K} {ω : F} {w : K}

theorem RowPair.symmetric_product (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hl : ¬ p ∣ L) (hv : v p = 1) (hρ : RootReduction v L s ρ)
    (hinj : Set.InjOn ρ {t | t^L = -(s:F)})
    (hall : ∀ t : F, t^L = -(s:F) →
      v ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t) = ↑(H:ℚ)) :
    ∃ a : K, a ≠ 0 ∧ reciprocalY K A₁ B₁ = C a * (X*(X^L+C (s:K))^E) := by
  have hL : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  apply Trinomial.LocalBlock8.symmetric_root_product hr.2.1 hL (Nat.zero_lt_of_lt f.above) hl
  intro x
  by_cases hx : x^L = -(s:K)
  · obtain ⟨t,ht,rfl⟩ := signed_root_surj hr.2.1 hL hinj (fun y hy => (hρ y hy).1) hx
    obtain ⟨n,hn,hx'⟩ := f.point_weight v hr g φ hl hv hρ ht
    rw [hall t ht,WithTop.coe_eq_coe] at hn
    have hp : (H:ℚ) ≠ 0 := by exact_mod_cast f.positive.ne'
    have hn1 : (n:ℚ) = 1 := mul_left_cancel₀ hp (hn.symm.trans (mul_one _).symm)
    rw [if_neg (signed_point_ne_zero hr.2.1 hL hx),if_pos hx,hx',
      (show n=1 by exact_mod_cast hn1),mul_one]
  · rw [f.reduced_multiplicity hr g φ hl,if_neg hx,if_neg hx]

theorem RowPair.reciprocal_rotation (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hl : ¬ p ∣ L) (hv : v p = 1) (hρ : RootReduction v L s ρ)
    (hinj : Set.InjOn ρ {t | t^L = -(s:F)})
    (hw : IsPrimitiveRoot ω (coeffPeriod L (signedU L s A₁ B₁)))
    (hw' : IsPrimitiveRoot w (coeffPeriod L (signedU L s A₁ B₁)))
    (hrot : ∀ t, t^L = -(s:F) → ρ (ω*t) = w*ρ t) :
    (reciprocalY K A₁ B₁).comp (C w*X) = C w * reciprocalY K A₁ B₁ := by
  have hL : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  have hp : 0 < coeffPeriod L (signedU L s A₁ B₁) := Nat.gcd_pos_of_pos_left _ hL
  have hw0 := hw'.ne_zero hp.ne'
  have hwL : w^L = 1 := (hw'.pow_eq_one_iff_dvd L).mpr (period_dvd_length L _)
  apply rotation_of_multiplicity hw0
  · rw [f.reduced_multiplicity hr g φ hl,if_pos rfl]
  intro x
  by_cases hx : x^L = -(s:K)
  · obtain ⟨t,ht,rfl⟩ := signed_root_surj hr.2.1 hL hinj (fun y hy => (hρ y hy).1) hx
    exact f.point_rotation v hr g φ hl hv hρ hw hrot ht
  · simp only [f.reduced_multiplicity hr g φ hl,mul_eq_zero,hw0,false_or,
      mul_pow,hwL,one_mul,if_neg hx]

#print axioms RowPair.symmetric_product
#print axioms RowPair.reciprocal_rotation
end Trinomial.FiniteApplication
