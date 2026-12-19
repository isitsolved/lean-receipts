import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Analysis.Complex.Basic

/-!
# Complex numbers annihilated by every field derivation are algebraic

Prescribe the change x ↦ x + ε on a transcendence basis and lift it
through the projection of the dual numbers. This is a purely algebraic
argument. No continuity or compatibility with conjugation is assumed.
-/

noncomputable section
namespace N3
open TrivSqZeroExt MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

def Leibniz (δ : ℂ →+ ℂ) : Prop :=
  ∀ x y : ℂ, δ (x * y) = δ x * y + x * δ y

private abbrev E := TrivSqZeroExt ℂ ℂ

private theorem smooth {ι : Type} {v : ι → ℂ} (h : IsTranscendenceBasis ℚ v) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range v)) ℂ := by
  let K := IntermediateField.adjoin ℚ (Set.range v)
  have : Algebra.IsAlgebraic K ℂ := h.isAlgebraic_field
  have : Algebra.FormallyEtale K ℂ := Algebra.FormallyEtale.of_isSeparable K ℂ
  have : Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range v)) K :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors _)
  exact Algebra.FormallySmooth.comp _ K _

private theorem lift_change {ι : Type} {v : ι → ℂ} (h : IsTranscendenceBasis ℚ v) :
    ∃ f : ℂ →+* E, (∀ z, (f z).fst = z) ∧ ∀ i, (f (v i)).snd = 1 := by
  let R := Algebra.adjoin ℚ (Set.range v)
  let t : ι → E := fun i => ⟨v i, 1⟩
  let ρ : R →ₐ[ℚ] E := (aeval t).comp h.1.aevalEquiv.symm.toAlgHom
  have eval (p : MvPolynomial ι ℚ) : ρ (h.1.aevalEquiv p) = aeval t p := by
    simp [ρ]
  let : Algebra R E := ρ.toRingHom.toAlgebra
  let π : E →ₐ[R] ℂ :=
    { (fstHom ℚ ℂ ℂ).toRingHom with
      commutes' := by
        intro u
        change (fstHom ℚ ℂ ℂ) (ρ u) = algebraMap R ℂ u
        obtain ⟨p, rfl⟩ := h.1.aevalEquiv.surjective u
        rw [eval, h.1.algebraMap_aevalEquiv]
        exact AlgHom.congr_fun (comp_aeval t (fstHom ℚ ℂ ℂ)) p }
  have surj : Function.Surjective π := fun y => ⟨⟨y, 0⟩, rfl⟩
  have nil : IsNilpotent (RingHom.ker π) := ⟨2, kerIdeal_sq ℂ ℂ⟩
  have : Algebra.FormallySmooth R ℂ := smooth h
  let F := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R ℂ) π surj nil
  refine ⟨F.toRingHom, fun z =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R ℂ) π surj nil z, ?_⟩
  intro i
  have eq := F.commutes (h.1.aevalEquiv (X i))
  change F (algebraMap R ℂ _) = ρ _ at eq
  rw [h.1.algebraMap_aevalEquiv, aeval_X, eval, aeval_X] at eq
  change (F (v i)).snd = 1
  rw [eq]
  rfl

theorem exists_derivative {x : ℂ} (hx : Transcendental ℚ x) :
    ∃ δ : ℂ →+ ℂ, Leibniz δ ∧ δ x = 1 := by
  have ha : AlgebraicIndepOn ℚ id ({x} : Set ℂ) :=
    algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset ha
  obtain ⟨f, hf, hg⟩ := lift_change hs
  let δ : ℂ →+ ℂ := {
    toFun := fun z => (f z).snd
    map_zero' := by simp
    map_add' := by intros; simp }
  refine ⟨δ, ?_, hg ⟨x, hxs (Set.mem_singleton x)⟩⟩
  intro a b
  change (f (a * b)).snd = (f a).snd * b + a * (f b).snd
  rw [map_mul, snd_mul, hf, hf, add_comm]
  rfl

theorem algebraic_of_constant (x : ℂ) (h : ∀ δ : ℂ →+ ℂ, Leibniz δ → δ x = 0) :
    IsAlgebraic ℚ x := by
  by_contra hn
  obtain ⟨δ, hd, e⟩ := exists_derivative hn
  exact one_ne_zero (e.symm.trans (h δ hd))

end N3
