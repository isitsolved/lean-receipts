import SupportGroup8Pattern
import RieszOrder8Surj

/-! §7. Transfer the normalized valuation of U to the divisor of
the reduced reciprocal product, and prove its constancy on fibers. -/
noncomputable section
open Polynomial Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p H E L N k u b Q : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] [DecidableEq F] [DecidableEq K] [CharP K p]
  {ρ : F → K} {ω : F} {w : K}

omit [DecidableEq F] in
lemma signed_point_ne_zero (hs : s=1 ∨ s= -1) (hL : 0 < L) {t : F}
    (ht : t^L = -(s:F)) : t ≠ 0 := by
  intro h
  rw [h,zero_pow hL.ne'] at ht
  rcases hs with rfl|rfl <;> norm_num at ht

omit [DecidableEq F] in
lemma signed_inv_point (hs : s=1 ∨ s= -1) {t : F} (ht : t^L = -(s:F)) :
    (t⁻¹)^L = -(s:F) := by
  rw [inv_pow,ht]
  rcases hs with rfl|rfl <;> simp

theorem RowPair.point_weight (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hl : ¬ p ∣ L) (hv : v p = 1) (hρ : RootReduction v L s ρ)
    {t : F} (ht : t^L = -(s:F)) :
    ∃ n : ℕ, v ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t) = ↑((H:ℚ)*n) ∧
      rootMultiplicity (ρ t) (reciprocalY K A₁ B₁) = E*n := by
  have hL : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  have ht' := (hρ t ht).1
  have hn := signed_point_ne_zero hr.2.1 hL ht'
  have hi := f.eval_zero_iff v hr g φ hρ (signed_inv_point hr.2.1 ht)
  rw [(hρ t ht).2.1,inv_inv] at hi
  have hj := f.eval_zero_iff v hr g φ hρ ht
  rw [f.rowLabel_values v hr g φ hv hρ t ht,f.reduced_multiplicity hr g φ hl,
    if_neg hn,if_pos ht',if_congr hi rfl rfl,if_congr hj rfl rfl]
  split_ifs
  · exact ⟨1,by norm_num⟩
  · exact ⟨2,by norm_num⟩
  · exact ⟨0,by norm_num⟩
  · exact ⟨1,by norm_num⟩

omit [DecidableEq F] in
lemma RowPair.valuation_shift (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁)
    (hw : IsPrimitiveRoot ω (coeffPeriod L (signedU L s A₁ B₁))) (t : F) :
    v ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) (ω*t)) =
    v ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t) := by
  have hL : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  let _ : NeZero L := ⟨hL.ne'⟩
  have hp : p.Prime := hr.1
  have hU := (signedU_flat hr.2.1 (Nat.zero_lt_of_lt f.above) (pow_pos hp.pos H)
    g.product g.constant).1
  obtain ⟨i⟩ : Nonempty (signedU L s A₁ B₁).support :=
    Finset.nonempty_coe_sort.mpr (support_nonempty.mpr hU)
  have hpos : 0 < coeffPeriod L (signedU L s A₁ B₁) := Nat.gcd_pos_of_pos_left _ hL
  rw [rotation_by_index rfl hpos hw i,v.map_mul,v.map_pow,root_unit_value v hpos hw,
    smul_zero,zero_add]

theorem RowPair.point_rotation (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hl : ¬ p ∣ L) (hv : v p = 1) (hρ : RootReduction v L s ρ)
    (hw : IsPrimitiveRoot ω (coeffPeriod L (signedU L s A₁ B₁)))
    (hrot : ∀ t, t^L = -(s:F) → ρ (ω*t) = w*ρ t)
    {t : F} (ht : t^L = -(s:F)) :
    rootMultiplicity (w*ρ t) (reciprocalY K A₁ B₁) =
      rootMultiplicity (ρ t) (reciprocalY K A₁ B₁) := by
  have hω : ω^L = 1 := (hw.pow_eq_one_iff_dvd L).mpr (period_dvd_length L _)
  have ht' : (ω*t)^L = -(s:F) := by rw [mul_pow,hω,one_mul,ht]
  obtain ⟨a,ha,hA⟩ := f.point_weight v hr g φ hl hv hρ ht'
  obtain ⟨c,hc,hC⟩ := f.point_weight v hr g φ hl hv hρ ht
  rw [f.valuation_shift v hr g hw,hc,WithTop.coe_eq_coe] at ha
  have hn : (H:ℚ) ≠ 0 := by exact_mod_cast f.positive.ne'
  have he : c = a := by exact_mod_cast mul_left_cancel₀ hn ha
  rw [← hrot t ht,hA,hC,he]

#print axioms RowPair.point_weight
#print axioms RowPair.point_rotation
end Trinomial.FiniteApplication
