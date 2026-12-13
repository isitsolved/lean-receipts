import CapAbsPlaces101
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.GoingUp
namespace CapOnePlace101
open Filter Classical
noncomputable section

open IsDedekindDomain WithZero Multiplicative
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]

def centered (A : Type) [CommRing A] [IsDomain A] (x : A) : Prop :=
  ∃ v : Valuation (FractionRing A) ℤᵐ⁰, v (algebraMap A (FractionRing A) x)<1 ∧
    ∀a,v (algebraMap A (FractionRing A) a)≤1

theorem down (f : A →+* B) (hf : Function.Injective f) {x : A}
    (h : centered B (f x)) : centered A x := by
  obtain ⟨v,hv,hb⟩ := h
  let g := (algebraMap B (FractionRing B)).comp f
  have hg : Function.Injective g := (IsFractionRing.injective B _).comp hf
  refine ⟨v.comap (IsFractionRing.lift hg),?_,?_⟩
  · rw [Valuation.comap_apply,IsFractionRing.lift_algebraMap]
    exact hv
  intro a
  rw [Valuation.comap_apply,IsFractionRing.lift_algebraMap]
  exact hb (f a)

theorem normal [IsNoetherianRing A] [IsIntegrallyClosed A] {x : A}
    (hx : x ≠ 0) (hu : ¬ IsUnit x) : centered A x := by
  obtain ⟨P,hp⟩ := (Ideal.nonempty_minimalPrimes (mt Ideal.span_singleton_eq_top.mp hu)).some
  have : P.IsPrime := hp.1.1
  have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp
  let S := Localization.AtPrime P
  have hdim : Ring.KrullDimLE 1 S := by
    apply Ring.krullDimLE_iff.mpr
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S]
    simpa using (WithBot.coe_le_coe.mpr h1)
  have : Ring.DimensionLEOne S := by
    constructor
    intro p hpn hpp
    apply (Ring.krullDimLE_one_iff.mp hdim p hpp).resolve_left
    intro h
    exact hpn (le_bot_iff.mp (h.2 ⟨Ideal.isPrime_bot,bot_le⟩ bot_le))
  have := isIntegrallyClosed_of_isLocalization S _ P.primeCompl_le_nonZeroDivisors
  have : IsDedekindDomain S := { }
  have hi := IsLocalization.injective S P.primeCompl_le_nonZeroDivisors
  apply down (algebraMap A S) hi
  have hm : algebraMap A S x ∈ IsLocalRing.maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S P x).mpr
      (hp.1.2 (Ideal.subset_span (Set.mem_singleton x)))
  have hn : IsLocalRing.maximalIdeal S ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at hm
    exact hx (hi (hm.trans (map_zero _).symm))
  let v : HeightOneSpectrum S := ⟨_,inferInstanceAs (IsLocalRing.maximalIdeal S).IsPrime,hn⟩
  exact ⟨v.valuation _,(v.valuation_lt_one_iff_mem _).mpr hm,v.valuation_le_one⟩

omit [IsDomain A] [IsDomain B] in
theorem over [Algebra A B] [Algebra.IsIntegral A B]
    (hi : Function.Injective (algebraMap A B)) {x : A} (hu : ¬IsUnit x) :
    ¬ IsUnit (algebraMap A B x) := by
  obtain ⟨P,hp,hs⟩ := Ideal.exists_le_maximal (Ideal.span {x}) (mt Ideal.span_singleton_eq_top.mp hu)
  obtain ⟨Q,_,hq,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal B)
    ((Ideal.comap_bot_of_injective _ hi).le.trans bot_le)
  have hx : x ∈ P := hs (Ideal.subset_span (Set.mem_singleton x))
  rw [← hc] at hx
  exact fun h => hq.ne_top (Q.eq_top_of_isUnit_mem hx h)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem finite (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsNoetherianRing R] [CharZero R] [Algebra R A] [Module.Finite R A]
    [Module.IsTorsionFree R A] {x : A} (hx : x≠0) (hu : ¬IsUnit x) : centered A x := by
  let K := FractionRing R
  let L := FractionRing A
  let C := integralClosure R L
  have : FiniteDimensional K L := inferInstance
  have : IsNoetherianRing C := IsIntegralClosure.isNoetherianRing R K L C
  have : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension K
  let f : A →+* C := (algebraMap A L).codRestrict C fun a =>
    isIntegral_trans _ isIntegral_algebraMap
  let := f.toAlgebra
  have hi : Function.Injective (algebraMap A C) :=
    fun _ _ h => IsFractionRing.injective A L (congrArg Subtype.val h)
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun a =>
    Subtype.ext (IsScalarTower.algebraMap_apply R A L a)
  have : Algebra.IsIntegral A C := ⟨fun a => IsIntegral.tower_top
    (Algebra.IsIntegral.isIntegral (R:=R) a)⟩
  exact down _ hi (normal (fun h => hx (hi (h.trans (map_zero _).symm))) (over hi hu))

theorem affine [Algebra ℚ A] [Algebra.FiniteType ℚ A] {x : A}
    (hx : x≠0) (hu : ¬IsUnit x) : centered A x := by
  obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg ℚ A
  let R := MvPolynomial (Fin s) ℚ
  let : Algebra R A := g.toRingHom.toAlgebra
  have : Module.Finite R A := hf
  have : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  exact finite R hx hu


end
end CapOnePlace101
#print axioms CapOnePlace101.down
#print axioms CapOnePlace101.normal
#print axioms CapOnePlace101.over
#print axioms CapOnePlace101.finite
#print axioms CapOnePlace101.affine
