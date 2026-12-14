import PadicField8Reduction
import RowUniform8
import SupportGroup8Asymmetric

/-! §7. Apply the asymmetric support argument in a specific pair of
fields. This leaves a single alternative of constant valuation. -/
noncomputable section
open Polynomial Trinomial.PadicField Trinomial.LabelSupport
namespace Trinomial.FiniteApplication
variable {p H E L N k u b : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]} [Fact p.Prime]

theorem RowPair.asymmetric_seven (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u b) (g : TransformedFactors A s L E (p^H) A₁ B₁)
    (hm : 100000000 ≤ Mlog N) (hl : ¬p ∣ L)
    (hne : ∃ t : F p, t^L = -(s:F p) ∧
      v p ((signedU L s A₁ B₁).eval₂ (Int.castRingHom (F p)) t) ≠ ↑(H:ℚ)) :
    Seven p N H := by
  classical
  have hL : 0 < L := by rw [f.count]; exact Nat.add_pos_left f.first _
  have hs : s=1 ∨ s= -1 := hr.2.1
  let r := coeffPeriod L (signedU L s A₁ B₁)
  have hr0 : 0 < r := Nat.gcd_pos_of_pos_left _ hL
  have hrd : r ∣ L := period_dvd_length L _
  obtain ⟨ω,w,hω,hw,hrot⟩ := rotation p hs hL hl hr0 hrd
  have hq : QuotientReduction L s (ρ p) :=
    quotient_reduction_of_lifts (ι p) (π p) (rho_iota p) (fun a => (pi_unit p a).mp) (lift p hs hL)
  have h := f.asymmetric_Q_lower (v p) hr g hm hl (φ p H f.positive)
    (hv p) (hρ p hs hL) hq (hinj p hs hL hl) hω hw hrot hne
  simpa only [Seven,Nat.cast_pow] using h

theorem RowPair.seven_or_middle (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u b) (hm : 100000000 ≤ Mlog N) (hl : ¬p ∣ L) :
    Seven p N H ∨ ∃ A₁ B₁, TransformedFactors A s L E (p^H) A₁ B₁ ∧
      ∀ t : F p, t^L = -(s:F p) →
        v p ((signedU L s A₁ B₁).eval₂ (Int.castRingHom (F p)) t) = ↑(H:ℚ) := by
  obtain ⟨A₁,B₁,g⟩ := f.transformed_factors hr
  by_cases h : Seven p N H
  · exact Or.inl h
  refine Or.inr ⟨A₁,B₁,g,?_⟩
  intro t ht
  by_contra he
  exact h (f.asymmetric_seven hr g hm hl ⟨t,ht,he⟩)

#print axioms RowPair.asymmetric_seven
#print axioms RowPair.seven_or_middle
end Trinomial.FiniteApplication

