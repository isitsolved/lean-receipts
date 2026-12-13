import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.Polynomial

namespace CapVariation101
open KaehlerDifferential
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {k A F ι : Type} [Field k] [CommRing A] [Field F] [Algebra k F]

theorem extend [Algebra k A] [Algebra A F] [IsScalarTower k A F] [Algebra.FormallyEtale A F]
    (δ : Derivation k A F) : ∃ D' : Derivation k F F, ∀ a : A, D' (algebraMap A F a)=δ a := by
  let e := tensorKaehlerEquivOfFormallyEtale k A F
  let l := δ.liftKaehlerDifferential.liftBaseChange F
  refine ⟨(l.comp e.symm.toLinearMap).compDer (D k F),fun a => ?_⟩
  change l (e.symm (D k F (algebraMap A F a)))=δ a
  unfold e l
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,
    one_smul]
  exact Derivation.congr_fun δ.liftKaehlerDifferential_comp a

theorem move [Algebra k A] [Algebra A F] [IsScalarTower k A F] [Algebra.FormallyEtale A F]
    {B : Type} [CommRing B] [Algebra k B] (e : B ≃ₐ[k] A) (δ : Derivation k B B) :
    ∃ D' : Derivation k F F, ∀ b : B, D' (algebraMap A F (e b))=algebraMap A F (e (δ b)) := by
  let r := IsScalarTower.toAlgHom k A F
  let l := r.toLinearMap.comp (e.toLinearMap.comp (δ.toLinearMap.comp e.symm.toLinearMap))
  let d : Derivation k A F :=
    { toLinearMap := l
      map_one_eq_zero' := by
        change r (e (δ (e.symm 1)))=0
        simp
      leibniz' := by
        intro x y
        change r (e (δ (e.symm (x*y))))=x • r (e (δ (e.symm y))) + y • r (e (δ (e.symm x)))
        simp [Derivation.leibniz,Algebra.smul_def,r] }
  obtain ⟨D',h⟩ := extend d
  refine ⟨D',fun b => ?_⟩
  rw [h]
  change r (e (δ (e.symm (e b))))=_
  rw [e.symm_apply_apply]
  rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem axes [CharZero k] {x : ι → F} (hx : AlgebraicIndependent k x) (j : ι) :
    ∃ D' : Derivation k F F, ∀ i, D' (x i) = if x i=x j then 1 else 0 := by
  obtain ⟨s,hs,hb⟩:=exists_isTranscendenceBasis_superset hx.to_subtype_range
  let b : s→F := Subtype.val
  let a : s := ⟨x j,hs (Set.mem_range_self j)⟩
  let R := Algebra.adjoin k (Set.range b)
  let S := IntermediateField.adjoin k (Set.range b)
  have : Algebra.IsAlgebraic S F := hb.isAlgebraic_field
  have : Algebra.FormallyEtale S F := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.comp R S F
  obtain ⟨δ,h⟩ := move (F:=F) hb.1.aevalEquiv (MvPolynomial.pderiv a)
  refine ⟨δ,fun i => ?_⟩
  let c : s := ⟨x i,hs (Set.mem_range_self i)⟩
  have t := h (MvPolynomial.X c)
  rw [hb.1.algebraMap_aevalEquiv,MvPolynomial.aeval_X,MvPolynomial.pderiv_X] at t
  simpa [a,c,Subtype.ext_iff,Pi.single_apply,apply_ite] using t
end
end CapVariation101
#print axioms CapVariation101.extend
#print axioms CapVariation101.move
#print axioms CapVariation101.axes
