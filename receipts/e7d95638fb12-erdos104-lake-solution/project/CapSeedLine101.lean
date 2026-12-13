import CapLineTest101
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

namespace CapLineTest101
open CapScaleVal101 IntermediateField
noncomputable section
variable {ι K : Type} [Field K] [Algebra ℚ K]
/-- An internal finite transcendence basis is extracted from finite
generation; it is not additional input or a distinguished sample. -/
theorem finite_basis (K : Type) [Field K] [Algebra ℚ K] [Algebra.EssFiniteType ℚ K] :
    ∃ s : Set K, s.Finite ∧ IsTranscendenceBasis ℚ ((↑) : s → K) := by
  obtain ⟨S,he⟩ := IntermediateField.fg_top ℚ K
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (S : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,he]
    exact ⟨fun x => isAlgebraic_algebraMap (⟨x,by simp⟩ : (⊤ : IntermediateField ℚ K))⟩
  obtain ⟨s,hs,hb⟩ := (isAlgebraic_iff_exists_isTranscendenceBasis_subset.mp halg)
  exact ⟨s,S.finite_toSet.subset hs,hb⟩

theorem send_basis {b : ι → K} (hb : IsTranscendenceBasis ℚ b)
    {x : ι → AC} (hx : AlgebraicIndependent ℚ x) :
    ∃ φ : K →ₐ[ℚ] AC, ∀ z : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) (φ z) := by
  let A := Algebra.adjoin ℚ (Set.range b)
  let D := Algebra.adjoin ℚ (Set.range x)
  let e : A ≃ₐ[ℚ] D := hb.1.aevalEquiv.symm.trans hx.aevalEquiv
  let f : A →+* AC := D.val.toRingHom.comp e.toRingEquiv.toRingHom
  let : Algebra A D := e.toRingEquiv.toRingHom.toAlgebra
  let : Algebra A AC := f.toAlgebra
  let : IsScalarTower A D AC := .of_algebraMap_eq fun _ => rfl
  let : Algebra.IsAlgebraic A K := hb.isAlgebraic
  let : Module.IsTorsionFree A AC := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (Subtype.val_injective.comp e.injective)
  let g : K →ₐ[A] AC := IsAlgClosed.lift
  let φ : K →ₐ[ℚ] AC := {g.toRingHom with commutes' := RingHom.map_rat_algebraMap _}
  refine ⟨φ,fun z => ?_⟩
  have hz : IsAlgebraic A (g z) := IsAlgebraic.algHom g (Algebra.IsAlgebraic.isAlgebraic z)
  exact IsAlgebraic.extendScalars (S:=D) e.injective hz
/-- One embedding tests algebraicity of *all* elements at once.
An image in ℂ forces the original element to be algebraic over ℚ. -/
theorem detect (K : Type) [Field K] [Algebra ℚ K] [Algebra.EssFiniteType ℚ K] :
    ∃ φ : K →ₐ[ℚ] AC, ∀ (z : K) (c : ℂ), φ z = algebraMap ℂ AC c → IsAlgebraic ℚ z := by
  obtain ⟨s,hs,hb⟩ := finite_basis K
  let : Finite s := hs
  obtain ⟨x,hx,ht⟩ := line s
  obtain ⟨φ,hφ⟩ := send_basis hb hx
  refine ⟨φ,fun z c he => ?_⟩
  have h : IsAlgebraic ℚ c := by
    by_contra h
    exact ht c h (he ▸ hφ z)
  let ψ : ℂ →ₐ[ℚ] AC := IsScalarTower.toAlgHom ℚ ℂ AC
  apply (isAlgebraic_algHom_iff φ φ.injective).mp
  rw [he]
  exact IsAlgebraic.algHom ψ h

theorem finite_range (φ : K →ₐ[ℚ] AC) [Algebra.EssFiniteType ℚ K] :
    ∃ L : IntermediateField RF AC, FiniteDimensional RF L ∧ ∀ z : K, φ z ∈ L := by
  obtain ⟨s,hs⟩ := IntermediateField.fg_top ℚ K
  let t := φ '' (s : Set K)
  let : Finite t := s.finite_toSet.image φ
  let L := IntermediateField.adjoin RF t
  refine ⟨L,finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x),?_⟩
  intro z
  have h : z ∈ IntermediateField.adjoin ℚ (s : Set K) := by rw [hs];simp
  apply IntermediateField.adjoin_induction ℚ (p:=fun x _ => φ x ∈ L) _ _ _ _ _ h
  · exact fun x hx => IntermediateField.subset_adjoin RF t ⟨x,hx,rfl⟩
  · intro c
    rw [φ.commutes, ← (algebraMap RF AC).map_rat_algebraMap c]
    exact L.algebraMap_mem _
  · intro x y _ _ a b
    rw [map_add]
    exact L.add_mem a b
  · intro x _ a
    rw [map_inv₀]
    exact L.inv_mem a
  · intro x y _ _ a b
    rw [map_mul]
    exact L.mul_mem a b
theorem finite_test (K : Type) [Field K] [Algebra ℚ K] [Algebra.EssFiniteType ℚ K] :
    ∃ (L : IntermediateField RF AC) (_ : FiniteDimensional RF L) (ψ : K →+* L),
      ∀ z : K, (∃ c : ℂ, algebraMap ℂ L c = ψ z) → IsAlgebraic ℚ z := by
  obtain ⟨φ,hφ⟩ := detect K
  obtain ⟨L,fl,hl⟩ := finite_range φ
  refine ⟨L,fl,φ.toRingHom.codRestrict L hl,?_⟩
  rintro z ⟨c,hc⟩
  apply hφ z c
  rw [IsScalarTower.algebraMap_apply ℂ RF L] at hc
  rw [IsScalarTower.algebraMap_apply ℂ RF AC]
  exact congrArg Subtype.val hc.symm
end
end CapLineTest101
#print axioms CapLineTest101.finite_basis
#print axioms CapLineTest101.send_basis
#print axioms CapLineTest101.detect
#print axioms CapLineTest101.finite_range
#print axioms CapLineTest101.finite_test
