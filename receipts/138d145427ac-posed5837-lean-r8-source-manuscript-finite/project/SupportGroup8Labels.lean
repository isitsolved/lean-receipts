import SupportGroup8Rows
import SupportGroup8Complement
import RowValuation8

/-! §7, equation (12). The first two row identities prevent a common
zero. The row lift then identifies which transformed factor is a unit
at every signed root. -/
noncomputable section
open Polynomial Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p H E L N k u b Q : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F]

theorem RowPair.factor_units (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u b) (g : TransformedFactors A s L E (p^H) A₁ B₁)
    (φ : ZMod (p^H) →+* K) {t : K} (ht : t^L = -(s:K)) :
    ((row (p^H) E u 0 A).eval₂ φ t⁻¹ ≠ 0 → A₁.eval₂ (Int.castRingHom K) t ≠ 0) ∧
    ((row (p^H) E u 0 A).eval₂ φ t⁻¹ = 0 → B₁.eval₂ (Int.castRingHom K) t ≠ 0) := by
  have hl : 0 < L := Nat.pos_of_mul_pos_right ((show 0 < N from hr.2.2.1).trans_eq f.splitN)
  have he : 0 < E := Nat.zero_lt_of_lt f.above
  have ht0 : t ≠ 0 := by
    intro h
    rw [h,zero_pow hl.ne'] at ht
    rcases (show s=1 ∨ s= -1 from hr.2.1) with h|h <;> rw [h] at ht <;> norm_num at ht
  have ht' : 1+(s:K)*t^L = 0 := by
    rw [ht]
    rcases (show s=1 ∨ s= -1 from hr.2.1) with h|h <;> rw [h] <;> norm_num
  constructor
  · intro hn h0
    have h := eval₂_dvd (Int.castRingHom K) t (rowLift_dvd hr f.left f.splitN f.splitk
      f.regA g.monic g.roots (yRoots_simple hr f.left f.splitN f.splitk))
    rw [h0,zero_dvd_iff,rowLift_first φ he ht' ht0] at h
    exact mul_ne_zero (pow_ne_zero _ ht0) hn h
  · intro hn h0
    obtain ⟨hm,hy⟩ := f.complement hr g
    have h := eval₂_dvd (Int.castRingHom K) t (rowLift_dvd hr f.right f.splitN f.splitk
      f.regB hm hy (yRoots_simple hr f.right f.splitN f.splitk))
    rw [eval₂_mul,h0,mul_zero,zero_dvd_iff,rowLift_first φ he ht' ht0] at h
    have hb := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht0)
    have hp := congrArg (eval₂ φ t⁻¹)
      (product_pair (Nat.zero_lt_of_lt (f.Q_gt hr)) f.above (f.count ▸ hl)
        f.regA f.regB f.product_eq).2
    rw [eval₂_add,eval₂_mul,eval₂_mul,hn,hb,zero_mul,mul_zero,add_zero,
      eval₂_pow,eval₂_X] at hp
    exact pow_ne_zero _ (inv_ne_zero ht0) hp.symm

/-- The compatibility needed of reduction at signed roots. It only
concerns evaluations of integral polynomials at those points. -/
def RootReduction (v : AddValuation F (WithTop ℚ)) (L : ℕ) (s : ℤ) (ρ : F → K) : Prop :=
  ∀ t, t^L = -(s:F) → (ρ t)^L = -(s:K) ∧ ρ t⁻¹ = (ρ t)⁻¹ ∧
    ∀ P : ℤ[X], P.eval₂ (Int.castRingHom K) (ρ t) ≠ 0 →
      v (P.eval₂ (Int.castRingHom F) t) = 0

theorem RowPair.label_values [DecidableEq F] {I : Finset F} {ρ : F → K}
    (v : AddValuation F (WithTop ℚ)) (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u b) (g : TransformedFactors A s L E (p^H) A₁ B₁)
    (φ : ZMod (p^H) →+* K) (hv : v p = 1) (hρ : RootReduction v L s ρ)
    (hI : ∀ ζ : F, ζ^L = -(s:F) →
      (ζ ∈ I ↔ (row (p^H) E u 0 A).eval₂ φ (ρ ζ) = 0)) :
    LabelValues v (signedU L s A₁ B₁) L H (-(s:F)) I := by
  have hL : 0 < L := Nat.pos_of_mul_pos_right ((show 0 < N from hr.2.2.1).trans_eq f.splitN)
  have lab (t : F) (ht : t^L = -(s:F)) :
      t⁻¹ ∈ I ↔ (row (p^H) E u 0 A).eval₂ φ (ρ t)⁻¹ = 0 := by
    have hi : (t⁻¹)^L = -(s:F) := by
      rw [inv_pow,ht]
      rcases (show s=1 ∨ s= -1 from hr.2.1) with h|h <;> rw [h] <;> simp
    rw [hI _ hi,(hρ t ht).2.1]
  apply label_values_of_units v g hv hr.2.1 (Nat.zero_lt_of_lt f.above) hL
  · intro t ht h
    exact (hρ t ht).2.2 _ ((f.factor_units hr g φ (hρ t ht).1).1 (mt (lab t ht).mpr h))
  · intro t ht h
    exact (hρ t ht).2.2 _ ((f.factor_units hr g φ (hρ t ht).1).2 ((lab t ht).mp h))

#print axioms RowPair.factor_units
#print axioms RowPair.label_values
end Trinomial.FiniteApplication
