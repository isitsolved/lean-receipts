module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2f8dfa7283f8; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   IdelicRigidity.G1
--   IdelicRigidity.Place
--   IdelicRigidity.representatives
--   IdelicRigidity.Twist
--   IdelicRigidity.eulerValue
--   IdelicRigidity.valuesAway
--   BoundaryPoles.line
--   IdelicRigidity.principal
--   IdelicRigidity.LocalValues
--   IdelicRigidity.partialResidue
--   IdelicRigidity.scalarCharacter
--   IdelicRigidity.single
--   IdelicRigidity.Away
--   BoundaryPoles.half
--   BoundaryPoles.OnTail
--   IdelicRigidity.residueSize
--   BoundaryPoles.denominator
--   IdelicRigidity.Sampled
--   BoundaryPoles.factor
--   IdelicRigidity.rayValue
--   IdelicRigidity.PositiveContinuation
--   IdelicRigidity.StripContinuation
--   IdelicRigidity.StripZeros
--   BoundaryPoles.RegularCritical
--   IdelicRigidity.OpenStripInput
--   IdelicRigidity.RegularInput
--   BoundaryPoles.Label
--   BoundaryPoles.primeTrace
--   BoundaryPoles.differences
--   BoundaryPoles.primeDensity

theorem IdelicRigidity.hecke_boundary :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      (χ : IdelicRigidity.G1 K → ℂ),
      Continuous χ →
        (∀ (x y : IdelicRigidity.G1 K), χ (x * y) = χ x * χ y) →
          (∀ (x : IdelicRigidity.G1 K), ‖χ x‖ = 1) →
            (∀ (g : GL (Fin 1) K),
                χ
                    ((Matrix.GeneralLinearGroup.map (algebraMap K (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)))
                      g) =
                  1) →
              ∀ (S : Finset (IdelicRigidity.Place K)) (b : IdelicRigidity.Place K → ℂ),
                (∀ v ∉ S, ∀ (R : Finset (IdelicRigidity.G1 K)), IdelicRigidity.representatives v 1 R → R.sum χ = b v) →
                  ¬IdelicRigidity.Twist S b →
                    ∀ (t : ℝ),
                      Filter.Tendsto
                        (fun u =>
                          ↑u * IdelicRigidity.eulerValue S (IdelicRigidity.valuesAway S b) (BoundaryPoles.line t + ↑u))
                        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

theorem IdelicRigidity.limit_zero_iff :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      {S : Finset (IdelicRigidity.Place K)} {b : IdelicRigidity.Place K → ℂ}
      (η : (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)ˣ →* ℂ),
      Continuous ⇑η →
        (∀ (x : Kˣ), η ((IdelicRigidity.principal K) x) = 1) →
          IdelicRigidity.LocalValues η S b →
            (∀ v ∉ S, ‖b v‖ = 1) →
              ∀ (t : ℝ),
                Filter.Tendsto
                    (fun u => ↑u * IdelicRigidity.eulerValue S (IdelicRigidity.valuesAway S b) (BoundaryPoles.line t + ↑u))
                    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
                  ¬∀ v ∉ S, b v = ↑(Ideal.absNorm v.asIdeal) ^ (↑t * Complex.I) := by
  sorry

theorem IdelicRigidity.twist_residue :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      {S : Finset (IdelicRigidity.Place K)} {b : IdelicRigidity.Place K → ℂ} (t : ℝ),
      (∀ v ∉ S, b v = ↑(Ideal.absNorm v.asIdeal) ^ (↑t * Complex.I)) →
        Filter.Tendsto
          (fun u => ↑u * IdelicRigidity.eulerValue S (IdelicRigidity.valuesAway S b) (BoundaryPoles.line t + ↑u))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (IdelicRigidity.partialResidue S)) := by
  sorry

theorem IdelicRigidity.hecke_iff_local :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      (χ : IdelicRigidity.G1 K → ℂ) (hm : ∀ (x y : IdelicRigidity.G1 K), χ (x * y) = χ x * χ y)
      (hn : ∀ (x : IdelicRigidity.G1 K), ‖χ x‖ = 1) (S : Finset (IdelicRigidity.Place K)) (b : IdelicRigidity.Place K → ℂ),
      (∀ v ∉ S, ∀ (R : Finset (IdelicRigidity.G1 K)), IdelicRigidity.representatives v 1 R → R.sum χ = b v) ↔
        IdelicRigidity.LocalValues (IdelicRigidity.scalarCharacter χ hm hn) S b := by
  sorry

theorem IdelicRigidity.character_iff :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      (η θ : (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)ˣ →* ℂ),
      Continuous ⇑η →
        Continuous ⇑θ →
          (∀ (x : (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)ˣ), ‖η x‖ = 1) →
            (∀ (x : (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)ˣ), ‖θ x‖ = 1) →
              (∀ (x : Kˣ), η ((IdelicRigidity.principal K) x) = 1) →
                (∀ (x : Kˣ), θ ((IdelicRigidity.principal K) x) = 1) →
                  ∀ (w : (v : IdelicRigidity.Place K) → (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)ˣ),
                    (∀ (v : IdelicRigidity.Place K), Valued.v ↑(w v) = WithZero.exp (-1)) →
                      (η = θ ↔
                        Summable fun v =>
                          ‖η ((IdelicRigidity.single v) (w v)) - θ ((IdelicRigidity.single v) (w v))‖ ^ 2 /
                            ↑(Ideal.absNorm v.asIdeal)) := by
  sorry

theorem IdelicRigidity.poles_exact :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      {S : Finset (IdelicRigidity.Place K)} {b : IdelicRigidity.Place K → ℂ}
      (η : (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)ˣ →* ℂ),
      Continuous ⇑η →
        (∀ (x : Kˣ), η ((IdelicRigidity.principal K) x) = 1) →
          IdelicRigidity.LocalValues η S b →
            (∀ v ∉ S, ‖b v‖ = 1) →
              ∀ {E : Finset (IdelicRigidity.Away S)} {T : Multiset ℝ} {G : ℂ → ℂ},
                DifferentiableOn ℂ G (BoundaryPoles.half 0) →
                  (BoundaryPoles.OnTail (IdelicRigidity.residueSize S) (IdelicRigidity.valuesAway S b) E 1 fun s =>
                      G s / BoundaryPoles.denominator (Multiset.map BoundaryPoles.line T) s) →
                    ∀ (t : ℝ),
                      G (BoundaryPoles.line t) ≠ 0 →
                        Multiset.count t T = if ∀ v ∉ S, b v = ↑(Ideal.absNorm v.asIdeal) ^ (↑t * Complex.I) then 1 else 0 := by
  sorry

theorem IdelicRigidity.normalized_product :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      {S : Finset (IdelicRigidity.Place K)} {b : IdelicRigidity.Away S → ℂ},
      (∀ (i : IdelicRigidity.Away S), ‖b i‖ ≤ 1) →
        ∀ {F : ℂ → ℂ},
          MeromorphicOn F (BoundaryPoles.half 0) →
            IdelicRigidity.Sampled S b F →
              ∀ {s : ℂ},
                1 < s.re →
                  HasProd (fun i => (BoundaryPoles.factor (IdelicRigidity.residueSize S) b s i)⁻¹)
                    (toMeromorphicNFOn F (BoundaryPoles.half 0) s) := by
  sorry

theorem IdelicRigidity.square_twist_of_zero :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      {S : Finset (IdelicRigidity.Place K)} (η : (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)ˣ →* ℂ),
      Continuous ⇑η →
        (∀ (x : Kˣ), η ((IdelicRigidity.principal K) x) = 1) →
          ∀ {b : IdelicRigidity.Place K → ℂ},
            IdelicRigidity.LocalValues η S b →
              (∀ v ∉ S, ‖b v‖ = 1) →
                ∀ {t : ℝ} {F : ℂ → ℂ},
                  DifferentiableAt ℂ F (BoundaryPoles.line t) →
                    F (BoundaryPoles.line t) = 0 →
                      (∃ᶠ (u : ℝ) in nhdsWithin 0 (Set.Ioi 0),
                          F (BoundaryPoles.line t + ↑u) =
                            IdelicRigidity.eulerValue S (IdelicRigidity.valuesAway S b) (BoundaryPoles.line t + ↑u)) →
                        ∀ v ∉ S, b v ^ 2 = ↑(Ideal.absNorm v.asIdeal) ^ (2 * ↑t * Complex.I) := by
  sorry

theorem IdelicRigidity.Landau.sign_nonzero :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      {S : Finset (IdelicRigidity.Place K)} {z : IdelicRigidity.Away S → ℂ},
      (∀ (i : IdelicRigidity.Away S), z i = 1 ∨ z i = -1) →
        ∀ {G F : ℂ → ℂ},
          DifferentiableOn ℂ G (BoundaryPoles.half (1 / 2)) →
            ContinuousAt G (1 / 2) →
              (∀ (x : ℝ), 0 < x → G (1 + ↑x) = ↑x * IdelicRigidity.rayValue S (fun x => 1) x) →
                DifferentiableOn ℂ F (BoundaryPoles.half (1 / 2)) →
                  ContinuousAt F (1 / 2) → (∀ (x : ℝ), 0 < x → F (1 + ↑x) = IdelicRigidity.rayValue S z x) → F 1 ≠ 0 := by
  sorry

theorem IdelicRigidity.Landau.positive_for_all :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K],
      IdelicRigidity.PositiveContinuation ∅ →
        ∀ (S : Finset (IdelicRigidity.Place K)),
          ∃ G,
            DifferentiableOn ℂ G (BoundaryPoles.half (1 / 2)) ∧
              ContinuousAt G (1 / 2) ∧ ∀ (x : ℝ), 0 < x → G (1 + ↑x) = ↑x * IdelicRigidity.rayValue S (fun x => 1) x := by
  sorry

theorem IdelicRigidity.boundary_order_exact :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      {S : Finset (IdelicRigidity.Place K)} {b : IdelicRigidity.Place K → ℂ}
      (η : (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)ˣ →* ℂ),
      Continuous ⇑η →
        (∀ (x : Kˣ), η ((IdelicRigidity.principal K) x) = 1) →
          IdelicRigidity.LocalValues η S b →
            (∀ v ∉ S, ‖b v‖ = 1) →
              ∀ {F : ℂ → ℂ},
                IdelicRigidity.StripContinuation S (IdelicRigidity.valuesAway S b) F →
                  IdelicRigidity.PositiveContinuation ∅ →
                    ∀ (t : ℝ),
                      meromorphicOrderAt F (BoundaryPoles.line t) =
                        if ∀ v ∉ S, b v = ↑(Ideal.absNorm v.asIdeal) ^ (↑t * Complex.I) then ↑(-1) else 0 := by
  sorry

theorem IdelicRigidity.hecke_boundary_order_exact :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      (χ : IdelicRigidity.G1 K → ℂ),
      Continuous χ →
        (∀ (x y : IdelicRigidity.G1 K), χ (x * y) = χ x * χ y) →
          (∀ (x : IdelicRigidity.G1 K), ‖χ x‖ = 1) →
            (∀ (g : GL (Fin 1) K),
                χ
                    ((Matrix.GeneralLinearGroup.map (algebraMap K (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)))
                      g) =
                  1) →
              ∀ (S : Finset (IdelicRigidity.Place K)) (b : IdelicRigidity.Place K → ℂ),
                (∀ v ∉ S, ∀ (R : Finset (IdelicRigidity.G1 K)), IdelicRigidity.representatives v 1 R → R.sum χ = b v) →
                  ∀ {F : ℂ → ℂ},
                    IdelicRigidity.StripContinuation S (IdelicRigidity.valuesAway S b) F →
                      IdelicRigidity.PositiveContinuation ∅ →
                        ∀ (t : ℝ),
                          meromorphicOrderAt F (BoundaryPoles.line t) =
                            if ∀ v ∉ S, b v = ↑(Ideal.absNorm v.asIdeal) ^ (↑t * Complex.I) then ↑(-1) else 0 := by
  sorry

theorem IdelicRigidity.regular_of_open_strip :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      {S : Finset (IdelicRigidity.Place K)} {b : IdelicRigidity.Place K → ℂ}
      (η : (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)ˣ →* ℂ),
      Continuous ⇑η →
        (∀ (x : Kˣ), η ((IdelicRigidity.principal K) x) = 1) →
          IdelicRigidity.LocalValues η S b →
            (∀ v ∉ S, ‖b v‖ = 1) →
              ∀ {F : ℂ → ℂ},
                IdelicRigidity.StripContinuation S (IdelicRigidity.valuesAway S b) F →
                  IdelicRigidity.StripZeros F →
                    ¬IdelicRigidity.Twist S b →
                      IdelicRigidity.PositiveContinuation ∅ →
                        BoundaryPoles.RegularCritical (IdelicRigidity.residueSize S) (IdelicRigidity.valuesAway S b) := by
  sorry

theorem IdelicRigidity.open_strip_reduction :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K],
      IdelicRigidity.OpenStripInput K → IdelicRigidity.RegularInput K := by
  sorry

theorem BoundaryPoles.density_disagreement :
    ∀ {N : ℕ} [inst : NeZero N] (A B : Multiset (BoundaryPoles.Label N)),
      A ≠ B →
        ∀ (E : Set Nat.Primes),
          (∀ v ∉ E, BoundaryPoles.primeTrace A v = BoundaryPoles.primeTrace B v) →
            ∀ {δ : ℝ},
              ↑(BoundaryPoles.differences A B).card * δ < 1 →
                ∀ᶠ (h : ℝ) in nhdsWithin 0 (Set.Ioi 0), δ < BoundaryPoles.primeDensity E h := by
  sorry

theorem BoundaryPoles.density_sharp :
    ∀ (d : ℕ),
      0 < d →
        ∃ q,
          Nat.Prime q ∧
            ∃ A B,
              A.card = d ∧
                B.card = d ∧
                  A.Nodup ∧
                    B.Nodup ∧
                      Disjoint A B ∧
                        A ≠ B ∧
                          Filter.Tendsto
                            (BoundaryPoles.primeDensity {v | BoundaryPoles.primeTrace A v ≠ BoundaryPoles.primeTrace B v})
                            (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (2 * ↑d))) := by
  sorry

end