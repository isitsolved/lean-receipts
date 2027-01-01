module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9e50f0540959; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem IdelicRigidity.GLN.matrixAt_eq_placeMatrix :
    ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
      (v : IdelicRigidity.Place K) (g : GL (Fin 1) (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)),
      (RamanujanBound.Statement.matrixAt v) g = (IdelicRigidity.placeMatrix v) (Matrix.GeneralLinearGroup.det g) := by
  sorry

theorem IdelicRigidity.GLN.satake_one :
    ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] (χ : IdelicRigidity.G1 K → ℂ),
      (∀ (x y : IdelicRigidity.G1 K), χ (x * y) = χ x * χ y) →
        ∀ (v : IdelicRigidity.Place K) (a : ℂ),
          (∀ (u : (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)ˣ) (j : ℤ),
              Valued.v ↑u = WithZero.exp (-j) → χ ((IdelicRigidity.placeMatrix v) u) = a ^ j) →
            RamanujanBound.Statement.HasSatake v χ fun x => a := by
  sorry

theorem IdelicRigidity.GLN.cusp_one :
    ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] (χ : IdelicRigidity.G1 K → ℂ),
      Continuous χ →
        (∀ (x y : IdelicRigidity.G1 K), χ (x * y) = χ x * χ y) →
          (∀ (x : IdelicRigidity.G1 K), ‖χ x‖ = 1) →
            (∀ (g : GL (Fin 1) K),
                χ
                    ((Matrix.GeneralLinearGroup.map (algebraMap K (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)))
                      g) =
                  1) →
              RamanujanBound.Statement.IsCuspForm χ := by
  sorry

theorem IdelicRigidity.GLN.regular_of_langlands :
    ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K],
      ModelCorollaries.Statement.LanglandsRiemannHypothesis K →
        ∀ (χ : IdelicRigidity.G1 K → ℂ),
          Continuous χ →
            (∀ (x y : IdelicRigidity.G1 K), χ (x * y) = χ x * χ y) →
              (∀ (x : IdelicRigidity.G1 K), ‖χ x‖ = 1) →
                (∀ (g : GL (Fin 1) K),
                    χ
                        ((Matrix.GeneralLinearGroup.map
                            (algebraMap K (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)))
                          g) =
                      1) →
                  ∀ (S : Finset (IdelicRigidity.Place K)) (b : IdelicRigidity.Place K → ℂ),
                    (∀ v ∉ S, ∀ (R : Finset (IdelicRigidity.G1 K)), IdelicRigidity.representatives v 1 R → R.sum χ = b v) →
                      ¬IdelicRigidity.Twist S b →
                        BoundaryPoles.RegularCritical (IdelicRigidity.residueSize S) (IdelicRigidity.valuesAway S b) := by
  sorry

end