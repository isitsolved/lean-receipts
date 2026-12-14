import FourierInverse8Limit
import RationalTail8Moderate

/-! §§8–10. The parameter family need not assume the determinant
test. Bounds for (15), the height, the logarithm and the two input
errors imply the test eventually. -/
noncomputable section
open Real Filter Trinomial.RankWindow
namespace Trinomial.RationalTail
variable {ι : Type*} {F : Filter ι} {H : ι → ℕ} {L B ℓ ε U c : ι → ℝ}

/-- A uniform upper bound by exp H implies moderate growth at H⁴. -/
lemma moderate.of_exp (hn : Tendsto H F atTop)
    (hu : ∀ᶠ x in F, |U x| ≤ exp (H x)) : moderate F H U := by
  refine ⟨exp 1,one_le_exp_iff.mpr zero_le_one,?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop 1),hu] with x hx hy
  apply hy.trans
  rw [←exp_nat_mul,mul_one,exp_le_exp]
  exact_mod_cast le_self_pow₀ hx (by decide : (4:ℕ) ≠ 0)

theorem traceTolerance_negligible (hn : Tendsto H F atTop)
    (hu : moderate F H U) (hb : moderate F H B)
    (hi : moderate F H (fun x => (ℓ x)⁻¹))
    (hL : negligible F H (fun x => (L x)⁻¹)) (he : negligible F H ε) :
    negligible F H (fun x => traceTolerance (H x) (L x) (ℓ x) (B x) (U x) (ε x)) := by
  have hp : moderate F H (fun x => U x*(1+(((H x)^6:ℕ):ℝ))^2) := by
    simpa only [Nat.cast_pow] using hu.mul (((moderate.const hn 1).add
      ((moderate.nat hn).pow 6) hn).pow 2)
  have h1 := ((moderate.const hn 2).mul hi).mul hp
  have h2 := (hb.add h1 hn).add he.is_moderate hn
  have hh := hL.mul_right (moderate.const hn (2:ℝ)⁻¹)
  simpa only [traceTolerance,tolerance17,div_eq_mul_inv,mul_inv_rev] using hh.mul_left h2

theorem traceBarrier_of_scales (hn : Tendsto H F atTop)
    (h0 : ∀ᶠ x in F, 0 ≤ U x ∧ U x ≤ exp (H x) ∧ exp (-(H x:ℝ)) ≤ c x ∧
      0 ≤ ε x ∧ 0 < ℓ x)
    (hb : moderate F H B) (hl : moderate F H ℓ) (hi : moderate F H (fun x => (ℓ x)⁻¹))
    (hL : negligible F H (fun x => (L x)⁻¹)) (he : negligible F H ε) :
    ∀ᶠ x in F, traceBarrier (H x) (L x) (ℓ x) (B x) (U x) (ε x) (c x) < 1 := by
  have hu : moderate F H U := moderate.of_exp hn (by
    filter_upwards [h0] with x hx
    rw [abs_of_nonneg hx.1];exact hx.2.1)
  have hδ : negligible F H (fun x => ℓ x/2*ε x) := by
    simpa only [div_eq_mul_inv] using he.mul_left (hl.mul (moderate.const hn (2:ℝ)⁻¹))
  exact traceBarrier_eventually hn h0 hδ (traceTolerance_negligible hn hu hb hi hL he)

#print axioms traceTolerance_negligible
#print axioms traceBarrier_of_scales
end Trinomial.RationalTail
