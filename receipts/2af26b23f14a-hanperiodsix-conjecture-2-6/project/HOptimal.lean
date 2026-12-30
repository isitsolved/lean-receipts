import HSharp
import HAnswer

/-! Perturbations by eight times a monomial at the last visible coefficient. -/
namespace Han
open Polynomial

private theorem extra_power {a b : ℤ} (n : ℕ) (h : Exact (n+3) a) (g : Exact n b) :
    (2:ℤ)^(n+4) ∣ a + 8*b := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := g
  refine ⟨u+v+1, ?_⟩
  rw [pow_add, pow_add]
  ring

/-- A modulus-eight perturbation raises the divisibility for each order 6k+5.
This also applies over every admissible multiplier, without restricting its degree. -/
theorem sharpness (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1)
    (hc : ∀ i, (16:ℤ) ∣ ρ.coeff i - (1-2*X-X^2 : ℤ[X]).coeff i) (k : ℕ) :
    (2:ℤ)^(6*k+6) ∣ hankel (ρ + 8 * X^(12*k+9)) (6*k+5) := by
  have a := factorization ρ h0 hc (6*k+5) (by omega)
  have b := factorization ρ h0 hc (6*k+4) (by omega)
  rw [show excess (6*k+5) = 2 by unfold excess; split_ifs <;> omega,
    show 6*k+5+2-2 = 6*k+2+3 by omega] at a
  rw [show excess (6*k+4) = 0 by unfold excess; split_ifs <;> omega,
    show 6*k+4+0-2 = 6*k+2 by omega] at b
  rw [show 12*k+9 = 2*(6*k+3)+3 by omega, hankel_perturb ρ h0 (6*k+3)]
  exact extra_power (6*k+2) a b

end Han
#print axioms Han.sharpness
