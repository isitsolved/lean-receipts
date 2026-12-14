import SupportGroup8Reduction
import SupportGroup8Residue

/-! §7 with the actual row labels. The period and the finite support
are determined by the transformed factors. Only their local reduction
data and the trace expansion are inputs to the bound. -/
noncomputable section
open Polynomial Real Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p H E L N k u b : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] [DecidableEq F]
  {ρ R T : F → K} {ω : F} {w : K}

theorem RowPair.full_row_labels (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hv : v p = 1) (hρ : RootReduction v L s ρ)
    (hw : IsPrimitiveRoot ω (coeffPeriod L (signedU L s A₁ B₁)))
    (hw' : IsPrimitiveRoot w (coeffPeriod L (signedU L s A₁ B₁)))
    (hshape : ReducedShape (signedU L s A₁ B₁) L (coeffPeriod L (signedU L s A₁ B₁)) (-(s:K)))
    (hres : MiddleResidues v (signedU L s A₁ B₁) L (coeffPeriod L (signedU L s A₁ B₁))
      H (-(s:F)) ((p:F)^H) ρ R T)
    (hr3 : 3 ≤ coeffPeriod L (signedU L s A₁ B₁)) :
    ∀ ζ ∈ rowLabels L E u s A φ ρ, ω*ζ ∈ rowLabels L E u s A φ ρ := by
  have hL : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  have hs : -(s:F) ≠ 0 := by
    rcases (show s=1 ∨ s= -1 from hr.2.1) with h|h <;> rw [h] <;> norm_num
  have hval := f.rowLabel_values v hr g φ hv hρ
  exact full_fibers v rfl hw (support_one rfl (by omega) hw' hshape) hres hs hL
    f.positive hval (fun _ hζ => ((mem_rowLabels φ ρ hL).mp hζ).1) hr3

variable [CharZero F] [TopologicalSpace F]

theorem RowPair.local_Q_lower (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (hm : 100000000 ≤ Mlog N)
    (f : RowPair p s N k A B L E H u b) (hsmall : B.natDegree ≤ A.natDegree+1)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hv : v p = 1) (hl : ¬p ∣ L) (hc : ∀ d : ℕ, IsClosed {x : F | ↑(d:ℚ) ≤ v x})
    (hρ : RootReduction v L s ρ)
    (hw : IsPrimitiveRoot ω (coeffPeriod L (signedU L s A₁ B₁)))
    (hw' : IsPrimitiveRoot w (coeffPeriod L (signedU L s A₁ B₁)))
    (hshape : ReducedShape (signedU L s A₁ B₁) L (coeffPeriod L (signedU L s A₁ B₁)) (-(s:K)))
    (hres : MiddleResidues v (signedU L s A₁ B₁) L (coeffPeriod L (signedU L s A₁ B₁))
      H (-(s:F)) ((p:F)^H) ρ R T)
    (he : TraceExpansion A p H E L 1 (rowLabels L E u s A φ ρ) (blockCoefficient F L)) :
    (1/(1920*exp 1)) * Mlog N / (log (Mlog N))^2 ≤ ((p^H:ℕ):ℝ) := by
  have hL : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  exact selected_Q_lower v hr hm (f.selected_of_smaller hr hsmall) g.product g.constant
    hv hl hc (fun _ hζ => ((mem_rowLabels φ ρ hL).mp hζ).1) hw
    (f.full_row_labels v hr g φ hv hρ hw hw' hshape hres) he

#print axioms RowPair.full_row_labels
#print axioms RowPair.local_Q_lower
end Trinomial.FiniteApplication
