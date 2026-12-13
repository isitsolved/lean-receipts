import CapFFScalars101
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

namespace CapLineTest101
open CapScaleVal101 Cardinal
open scoped Cardinal
noncomputable section
variable {ι : Type}
/-- Two disjoint independent endpoint lists. No choice of numerical
generators, transcendence conjectures, or field embeddings into ℝ. -/
theorem independent_pair (ι : Type) [Countable ι] :
    ∃ u v : ι → ℂ, AlgebraicIndependent ℚ (Sum.elim v u) := by
  obtain ⟨s,b⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact aleph0_lt_continuum
  have eq := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ b Cardinal.mk_le_aleph0 h
  have hh : #(ι ⊕ ι) ≤ #s := by rw [←eq]; exact Cardinal.mk_le_aleph0.trans h.le
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp hh
  let x : ι ⊕ ι → ℂ := (Subtype.val : s → ℂ) ∘ j
  refine ⟨x ∘ Sum.inr,x ∘ Sum.inl,?_⟩
  have he : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext i; cases i <;> rfl
  rw [he]
  exact b.1.comp _ j.injective

def plus (c : ℂ) (u : ι → ℂ) (o : Option ι) := o.elim c u

theorem endpoint {u v : ι → ℂ} (h : AlgebraicIndependent ℚ (Sum.elim v u))
    {c : ℂ} (hc : Transcendental ℚ c) :
    AlgebraicIndependent ℚ (plus c u) ∨ AlgebraicIndependent ℚ (plus c v) := by
  obtain ⟨hu,hv⟩ := AlgebraicIndependent.sumElim_iff.mp h
  by_cases hcu : IsAlgebraic (Algebra.adjoin ℚ (Set.range u)) c
  case neg => exact .inl ((hu.option_iff_transcendental c).mpr hcu)
  right
  let S := Subalgebra.algebraicClosure (Algebra.adjoin ℚ (Set.range u)) ℂ
  have hm : c ∈ S := (Subalgebra.mem_algebraicClosure _ _).mpr hcu
  have hs : AlgebraicIndependent ℚ (fun _ : Unit => c) :=
    algebraicIndependent_unique_type_iff.mpr hc
  have h' : AlgebraicIndependent ℚ (Sum.elim v (fun _ : Unit => c)) := by
    apply hs.sumElim_of_tower (S:=S) _ hv.subalgebraAlgebraicClosure
    rintro z ⟨_,rfl⟩
    exact ⟨⟨c,hm⟩,rfl⟩
  let f : Option ι → ι ⊕ Unit := fun o => o.elim (.inr ()) Sum.inl
  have inj : Function.Injective f := by
    intro i j
    cases i <;> cases j <;> simp [f]
  have eq : plus c v = Sum.elim v (fun _ : Unit => c) ∘ f := by
    funext i;cases i <;> rfl
  rw [eq]
  exact h'.comp f inj
open Polynomial

def blend (u v : ι → ℂ) (i : ι) : ℂ[X] := (1-X)*C (u i) + X*C (v i)

def specialize (a : ℂ) : ℂ[X] →ₐ[ℚ] ℂ := (aeval a).restrictScalars ℚ

def intoAC : ℂ[X] →ₐ[ℚ] AC where
  toRingHom := (algebraMap RF AC).comp (algebraMap ℂ[X] RF)
  commutes' := RingHom.map_rat_algebraMap _

theorem intoAC_inj : Function.Injective intoAC :=
  (algebraMap RF AC).injective.comp (IsFractionRing.injective ℂ[X] RF)

theorem intoAC_const (c : ℂ) : intoAC (C c) = algebraMap ℂ AC c := by
  change algebraMap RF AC (algebraMap ℂ[X] RF (C c)) = _
  rw [RatFunc.algebraMap_C,IsScalarTower.algebraMap_apply ℂ RF AC,RatFunc.algebraMap_eq_C]

theorem end0 (u v : ι → ℂ) : specialize 0 ∘ blend u v = u := by
  funext i
  change aeval (0 : ℂ) (blend u v i) = _
  simp [blend]

theorem end1 (u v : ι → ℂ) : specialize 1 ∘ blend u v = v := by
  funext i
  change aeval (1 : ℂ) (blend u v i) = _
  simp [blend]

def through (u v : ι → ℂ) := intoAC ∘ blend u v

theorem through_indep {u v : ι → ℂ} (h : AlgebraicIndependent ℚ u) :
    AlgebraicIndependent ℚ (through u v) := by
  apply AlgebraicIndependent.map' (f:=intoAC) _ intoAC_inj
  apply AlgebraicIndependent.of_comp (specialize 0)
  rwa [end0]
theorem through_augmented {u v : ι → ℂ} (h : AlgebraicIndependent ℚ (Sum.elim v u))
    {c : ℂ} (hc : Transcendental ℚ c) :
    AlgebraicIndependent ℚ
        (fun o : Option ι => o.elim (algebraMap ℂ AC c) (through u v)) := by
  let g : Option ι → ℂ[X] := fun o => o.elim (C c) (blend u v)
  have he : (fun o : Option ι => o.elim (algebraMap ℂ AC c) (through u v)) = intoAC ∘ g := by
    funext i;cases i with
    | none => exact (intoAC_const c).symm
    | some => rfl
  rw [he]
  apply AlgebraicIndependent.map' _ intoAC_inj
  rcases endpoint h hc with h₀|h₁
  · apply AlgebraicIndependent.of_comp (specialize 0)
    suffices specialize 0 ∘ g = plus c u by rwa [this]
    funext i
    cases i with
    | none => exact aeval_C (0 : ℂ) c
    | some i => exact congrFun (end0 u v) i
  · apply AlgebraicIndependent.of_comp (specialize 1)
    suffices specialize 1 ∘ g = plus c v by rwa [this]
    funext i
    cases i with
    | none => exact aeval_C (1 : ℂ) c
    | some i => exact congrFun (end1 u v) i

theorem line (ι : Type) [Countable ι] :
    ∃ x : ι → AC, AlgebraicIndependent ℚ x ∧
      ∀ c : ℂ, Transcendental ℚ c →
        Transcendental (Algebra.adjoin ℚ (Set.range x)) (algebraMap ℂ AC c) := by
  obtain ⟨u,v,h⟩ := independent_pair ι
  have hi := through_indep (v:=v) (AlgebraicIndependent.sumElim_iff.mp h).1
  exact ⟨_,hi,fun c hc => (hi.option_iff_transcendental _).mp (through_augmented h hc)⟩
end
end CapLineTest101
#print axioms CapLineTest101.independent_pair
#print axioms CapLineTest101.endpoint
#print axioms CapLineTest101.through_indep
#print axioms CapLineTest101.through_augmented
#print axioms CapLineTest101.line
