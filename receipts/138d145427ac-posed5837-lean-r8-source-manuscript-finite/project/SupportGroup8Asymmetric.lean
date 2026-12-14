import SupportGroup8Shape
import SupportGroup8Middle
import RieszOrder8Rotated

/-! §7, nonsymmetric case. The lower bound for Q from the actual
tame factorization, a compatible residue map and a valuation witness.
Neither a period bound nor a series expansion is required. -/
noncomputable section
open Polynomial Real Trinomial.LabelSupport
namespace Trinomial.FiniteApplication
variable {p H E L N k u b : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] [CharZero F] [IsAlgClosed F] [DecidableEq F]
  [CharP K p] [IsAlgClosed K] [DecidableEq K] {ρ : F → K} {ω : F} {w : K}

theorem RowPair.asymmetric_Q_lower (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁)
    (hm : 100000000 ≤ Mlog N) (hl : ¬ p ∣ L) (φ : ZMod (p^H) →+* K)
    (hv : v p = 1) (hρ : RootReduction v L s ρ) (hq : QuotientReduction L s ρ)
    (hinj : Set.InjOn ρ {t | t^L = -(s:F)})
    (hw : IsPrimitiveRoot ω (coeffPeriod L (signedU L s A₁ B₁)))
    (hw' : IsPrimitiveRoot w (coeffPeriod L (signedU L s A₁ B₁)))
    (hrot : ∀ t, t^L = -(s:F) → ρ (ω*t) = w*ρ t)
    (hne : ∃ t : F, t^L = -(s:F) ∧
      v ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t) ≠ ↑(H:ℚ)) :
    (1/(1920*exp 1)) * Mlog N / (log (Mlog N))^2 ≤ ((p^H:ℕ):ℝ) := by
  have hp := f.reciprocal_rotation v hr g φ hl hv hρ hinj hw hw' hrot
  have hshape := f.reduced_shape v hr g φ hl hv hρ hw' hp hne
  obtain ⟨R,T,hres⟩ := f.middle_residues v hr g φ hv hρ hq hinj hw hw' hrot hp
  exact f.rowLabel_Q_lower hr g hm hl φ hinj (fun t ht => (hρ t ht).1) hw' hrot
    (f.full_row_labels v hr g φ hv hρ hw hw' hshape hres)

#print axioms RowPair.asymmetric_Q_lower
end Trinomial.FiniteApplication
