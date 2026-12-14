import RieszOrder8Application
import SupportGroup8Residue

/-! §7. Connect the two residue branches and the label valuation
formula to the explicit lower bound. -/
noncomputable section
open Polynomial Real Trinomial.LabelSupport
namespace Trinomial.FiniteApplication
variable {p H E L N k : ℕ} {s : ℤ} {A A₁ B₁ : ℤ[X]}
  {F K : Type*} [Field F] [DecidableEq F] [CharZero F] [TopologicalSpace F]
  [Field K] {I : Finset F} {ω : F} {w : K} {ρ R T : F → K}

theorem local_support_Q_lower [NeZero L] (v : AddValuation F (WithTop ℚ))
    (h : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hnd : ¬ N ∣ 2*k)
    (hN : N=L*E) (hk : k=L*H) (hm : 100000000 ≤ log (2*(N:ℝ)))
    (h7 : (E:ℝ) ≤ (L:ℝ)^2*log (2*(N:ℝ))^4)
    (hf : A₁ * B₁ = transformed L E (p^H) s) (ha₁ : A₁.coeff 0 = 1 ∨ A₁.coeff 0 = -1)
    (hv : v p = 1) (hl : ¬p ∣ L) (hc : ∀ b : ℕ, IsClosed {x : F | ↑(b:ℚ) ≤ v x})
    (hz : ∀ ζ ∈ I, ζ^L = -(s:F)) (hw : IsPrimitiveRoot ω (coeffPeriod L (signedU L s A₁ B₁)))
    (hw' : IsPrimitiveRoot w (coeffPeriod L (signedU L s A₁ B₁)))
    (hshape : ReducedShape (signedU L s A₁ B₁) L (coeffPeriod L (signedU L s A₁ B₁)) (-(s:K)))
    (hres : MiddleResidues v (signedU L s A₁ B₁) L (coeffPeriod L (signedU L s A₁ B₁))
      H (-(s:F)) ((p:F)^H) ρ R T)
    (hval : LabelValues v (signedU L s A₁ B₁) L H (-(s:F)) I)
    (he : TraceExpansion A p H E L 1 I (blockCoefficient F L)) :
    (1/(1536*exp 1)) * log (2*(N:ℝ)) / (log (log (2*(N:ℝ))))^2 ≤ ((p^H:ℕ):ℝ) := by
  refine fiber_Q_lower v h ha hu hnd hN hk hm h7 hf ha₁ hv hl hc hz hw ?_ he
  have hp : 0 < k := h.2.2.2.1
  have hh : 0 < H := Nat.pos_of_mul_pos_left (hp.trans_eq hk)
  have hs : -(s:F) ≠ 0 := by
    rcases (show s=1 ∨ s= -1 from h.2.1) with h|h <;> rw [h] <;> norm_num
  have hr : 0 < coeffPeriod L (signedU L s A₁ B₁) := Nat.gcd_pos_of_pos_left _ (NeZero.pos L)
  exact full_fibers v rfl hw (support_one rfl hr hw' hshape) hres hs (NeZero.pos L) hh hval hz

#print axioms local_support_Q_lower
end Trinomial.FiniteApplication
