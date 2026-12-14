import RowConfinement8
import SupportGroup8Symmetry
import FourierInverse8Symmetric

/-! §7, exclusion of an inversion-invariant selection. The auxiliary
field, reduction, primitive roots and rotation are constructed here. -/
noncomputable section
open Polynomial Trinomial.PadicField Trinomial.LabelSupport
namespace Trinomial.FiniteApplication
variable {p H E L N k u b : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]} [Fact p.Prime]

theorem RowPair.not_all_middle (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u b) (hm : 100000000 ≤ Mlog N)
    (hl : ¬p ∣ L) (g : TransformedFactors A s L E (p^H) A₁ B₁)
    (hall : ∀ t : F p, t^L = -(s:F p) →
      v p ((signedU L s A₁ B₁).eval₂ (Int.castRingHom (F p)) t) = ↑(H:ℚ)) : False := by
  classical
  have hL : 0 < L := by rw [f.count];exact Nat.add_pos_left f.first _
  have hs : s=1 ∨ s= -1 := hr.2.1
  let _ : NeZero L := ⟨hL.ne'⟩
  have he := (signedU_energy hs (Nat.zero_lt_of_lt f.above)
    (Nat.zero_lt_of_lt (f.Q_gt hr)) g.product g.constant).1
  obtain ⟨j,hj,a,ha,hU⟩ := symmetric_monomial (v p) hr.1 (hv p) hs hl
    (signedU_degree L s A₁ B₁) he hall
  have hp := f.symmetric_product (v p) hr g (φ p H f.positive) hl
    (hv p) (hρ p hs hL) (hinj p hs hL hl) hall
  have hq : QuotientReduction L s (ρ p) :=
    quotient_reduction_of_lifts (ι p) (π p) (rho_iota p) (fun a => (pi_unit p a).mp)
      (lift p hs hL)
  obtain ⟨d,hd,h⟩ := f.symmetric_middle (v p) hr g (φ p H f.positive) (hv p)
    (hρ p hs hL) hq hU hall hp
  obtain ⟨ω,w,hω,hw,hrot⟩ := rotation p hs hL hl hL (dvd_refl L)
  exact f.no_middle_monomial hr hm hl (φ p H f.positive)
    (fun t ht => (hρ p hs hL t ht).1) hω hw hrot hj ha hd h

#print axioms RowPair.not_all_middle
end Trinomial.FiniteApplication
