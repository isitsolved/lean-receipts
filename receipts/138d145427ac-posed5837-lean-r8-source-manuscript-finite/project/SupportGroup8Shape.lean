import SupportGroup8Symmetry

/-! §7, nonsymmetric case. A valuation different from H gives a unit
evaluation on one of an inverse pair. This supplies the nonzero value
in the reduced shape theorem. -/
noncomputable section
open Polynomial Trinomial.LabelSupport
namespace Trinomial.FiniteApplication
variable {p H E L N k u b : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] [DecidableEq F] [DecidableEq K] [CharP K p]
  [IsAlgClosed K] [IsAlgClosed F] [CharZero F] {ρ : F → K} {ω : F} {w : K}

omit [IsAlgClosed F] [CharZero F] in
lemma unit_from_asymmetry (v : AddValuation F (WithTop ℚ))
    {U : ℤ[X]} {I : Finset F} (hs : s=1 ∨ s= -1) (h : LabelValues v U L H (-(s:F)) I)
    (hne : ∃ t : F, t^L = -(s:F) ∧ v (U.eval₂ (Int.castRingHom F) t) ≠ ↑(H:ℚ)) :
    ∃ t : F, t^L = -(s:F) ∧ v (U.eval₂ (Int.castRingHom F) t) = 0 := by
  obtain ⟨t,ht,hn⟩ := hne
  have hi := signed_inv_point hs ht
  rw [h t ht] at hn
  by_cases ha : t ∈ I
  · by_cases hb : t⁻¹ ∈ I
    · exact (hn (by rw [if_pos ha,if_pos hb];simp)).elim
    · exact ⟨t⁻¹,hi,by rw [h t⁻¹ hi,inv_inv,if_neg hb,if_pos ha];simp⟩
  · by_cases hb : t⁻¹ ∈ I
    · exact ⟨t,ht,by rw [h t ht,if_neg ha,if_pos hb];simp⟩
    · exact (hn (by rw [if_neg ha,if_neg hb];simp)).elim

omit [IsAlgClosed K] [DecidableEq K] [CharP K p] in
lemma signedU_residue (g : TransformedFactors A s L E (p^H) A₁ B₁)
    (hs : s=1 ∨ s= -1) (hL : 0 < L) {x : K} (hx : x^L = -(s:K)) :
    (signedU L s A₁ B₁).eval₂ (Int.castRingHom K) x =
      -(A₁.coeff 0:K) * (reciprocalY K A₁ B₁).eval x := by
  have hu := congrArg (eval₂ (Int.castRingHom K) x)
    (modByMonic_add_div (C (-A₁.coeff 0) * A₁.reverse * B₁) (X ^ L + C s))
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,Int.coe_castRingHom,
    Int.cast_neg,hx,neg_add_cancel,zero_mul,add_zero] at hu
  rw [reciprocalY,← (g.map_reverse K hs hL).1,eval_mul,reduceY,reduceY,eval_map,
    eval_map,← mul_assoc]
  exact hu

omit [IsAlgClosed F] [IsAlgClosed K] [CharZero F] in
theorem RowPair.reduced_shape (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hl : ¬ p ∣ L) (hv : v p = 1) (hρ : RootReduction v L s ρ)
    (hw' : IsPrimitiveRoot w (coeffPeriod L (signedU L s A₁ B₁)))
    (hp : (reciprocalY K A₁ B₁).comp (C w*X) = C w * reciprocalY K A₁ B₁)
    (hne : ∃ t : F, t^L = -(s:F) ∧
      v ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t) ≠ ↑(H:ℚ)) :
    ReducedShape (signedU L s A₁ B₁) L (coeffPeriod L (signedU L s A₁ B₁)) (-(s:K)) := by
  have hL : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  have hpos : 0 < coeffPeriod L (signedU L s A₁ B₁) := Nat.gcd_pos_of_pos_left _ hL
  let _ : NeZero (coeffPeriod L (signedU L s A₁ B₁)) := ⟨hpos.ne'⟩
  obtain ⟨V,hV⟩ := rotation_shape hw' hp
  refine ⟨⟨fun x => -(A₁.coeff 0:K)*V x,?_⟩,?_⟩
  · intro x hx
    rw [signedU_residue g hr.2.1 hL hx,hV x (signed_point_ne_zero hr.2.1 hL hx)]
    ring
  · obtain ⟨t,ht,hn⟩ := unit_from_asymmetry v hr.2.1 (f.rowLabel_values v hr g φ hv hρ) hne
    obtain ⟨n,hn',hm⟩ := f.point_weight v hr g φ hl hv hρ ht
    have hH : (H:ℚ) ≠ 0 := by exact_mod_cast f.positive.ne'
    rw [hn,← WithTop.coe_zero,WithTop.coe_eq_coe] at hn'
    have hn0 : n = 0 := by exact_mod_cast (mul_eq_zero.mp hn'.symm).resolve_left hH
    rw [hn0,mul_zero] at hm
    have hP : reciprocalY K A₁ B₁ ≠ 0 := by
      intro h0
      have h1 := f.reduced_multiplicity hr g φ hl (0:K)
      rw [h0,rootMultiplicity_zero,if_pos rfl] at h1
      exact zero_ne_one h1
    have hx := (hρ t ht).1
    refine ⟨ρ t,hx,?_⟩
    rw [signedU_residue g hr.2.1 hL hx]
    exact mul_ne_zero (neg_ne_zero.mpr (g.constant_ne K))
      (fun he => hP ((rootMultiplicity_eq_zero_iff.mp hm) he))

#print axioms RowPair.reduced_shape
end Trinomial.FiniteApplication
