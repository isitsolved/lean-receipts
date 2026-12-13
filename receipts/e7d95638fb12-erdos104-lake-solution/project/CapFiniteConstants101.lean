import Mathlib.NumberTheory.NumberField.Basic
import CapGlobalGauge101
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Localization.Module

namespace CapFiniteConstants101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101 CapWord101
  CapGlobalGauge101 IntermediateField MvPolynomial Classical
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K : Type} [Field K] {J : Type} [Field J] [Algebra J K] {ι γ : Type}

theorem constants_independent {x : ι → K} (hx : AlgebraicIndependent J x)
    {b : γ → algebraicClosure J K} (hb : LinearIndependent J b) :
    LinearIndependent (Algebra.adjoin J (Set.range x)) (fun i => (b i : K)) := by
  rw [linearIndependent_iff']
  intro s g hh i hi
  let p := fun j => hx.aevalEquiv.symm (g j)
  have hp (j) : aeval x (p j)=(g j:K) := by
    exact congrArg (fun z : Algebra.adjoin J (Set.range x) => (z:K))
      (hx.aevalEquiv.apply_symm_apply (g j))
  let B := algebraicClosure J K
  let f := fun j => C (b j) * MvPolynomial.map (algebraMap J B) (p j)
  have hf : ∑ j∈s, f j=0 := by
    apply hx.algebraicClosure
    rw [map_sum,map_zero]
    refine (Finset.sum_congr rfl ?_).trans hh
    intro j _
    dsimp only [f,B]
    rw [map_mul,aeval_C,aeval_map_algebraMap,hp,mul_comm]
    rfl
  have hz : p i=0 := by
    ext n
    rw [coeff_zero]
    apply linearIndependent_iff'.mp hb s (fun j => coeff n (p j)) _ i hi
    have he := congrArg (coeff n) hf
    rw [coeff_sum,coeff_zero] at he
    refine (Finset.sum_congr rfl ?_).trans he
    intro j _
    dsimp only [f,B]
    rw [coeff_C_mul,coeff_map,mul_comm,Algebra.smul_def]
  apply hx.aevalEquiv.symm.injective
  rw [map_zero]
  exact hz

theorem constants_finite (J K : Type) [Field J] [Field K] [Algebra J K]
    [Algebra.EssFiniteType J K] : FiniteDimensional J (algebraicClosure J K) := by
  obtain ⟨s,hx⟩ := exists_isTranscendenceBasis J K
  let x := ((↑) : s → K)
  let A := Algebra.adjoin J (Set.range x)
  let L := IntermediateField.adjoin J (Set.range x)
  have ha : Algebra.IsAlgebraic L K := hx.isAlgebraic_field
  have he : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp J _ _
  have hf : Module.Finite L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let b := Module.Free.chooseBasis J (algebraicClosure J K)
  have h := constants_independent (x:=x) hx.1 b.linearIndependent
  have ht := (LinearIndependent.iff_fractionRing A L).mp h
  have hi := ht.finite
  exact Module.Finite.of_basis b

open CapGermAlg101

variable {ν : Code} {L M : Ref → Prop} {V I : Type} {F : Series V I ℝ}
  {tests : ℕ → Tests I} (T : Model F tests ν L M)

theorem finite : FiniteDimensional ℚ (scalars T) := by
  have h : Algebra.EssFiniteType ℚ T.K := IntermediateField.essFiniteType_iff.mpr T.finite
  exact constants_finite ℚ T.K

theorem number : NumberField (scalars T) := by
  let _ := finite T
  exact ⟨⟩

def read (x : scalars T) : Label :=
  ((visible_K (x:T.K)).mp (mem_algebraicClosure_iff.mp x.2)).choose

theorem read_spec (x : scalars T) : ((x:T.K):G)=embed (read T x) :=
  ((visible_K (x:T.K)).mp (mem_algebraicClosure_iff.mp x.2)).choose_spec

theorem read_injective : Function.Injective (read T) := by
  intro x y he
  exact Subtype.ext (Subtype.ext (by rw [read_spec,read_spec,he]))

theorem countable : Countable (scalars T) := (read_injective T).countable

end
end CapFiniteConstants101

#print axioms CapFiniteConstants101.constants_independent
#print axioms CapFiniteConstants101.constants_finite
#print axioms CapFiniteConstants101.finite
#print axioms CapFiniteConstants101.number
#print axioms CapFiniteConstants101.read_spec
#print axioms CapFiniteConstants101.countable
