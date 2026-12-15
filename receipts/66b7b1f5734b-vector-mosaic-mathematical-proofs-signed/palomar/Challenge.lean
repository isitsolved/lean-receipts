module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 66b7b1f5734b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   PrimeTwists.NewformInput
--   PrimeTwists.ComplexAdic.embedding
--   PrimeTwists.Canonical.PrimeModularity
--   PrimeTwists.Elliptic.Specialize.GrossZagier
--   PrimeTwists.Equation.Root
--   PrimeTwists.ChebotarevClass
--   PrimeTwists.Equation.Outcome
--   PrimeTwists.Equation.level
--   PrimeTwists.Seed.PadicUnits
--   PrimeTwists.Seed.AtUnits
--   PrimeTwists.minimumRank
--   PrimeTwists.ComplexAdic.B
--   PrimeTwists.Deligne
--   PrimeTwists.LatticeTheta.unary
--   PrimeTwists.Marked11.E.primeTwist
--   PrimeTwists.Marked11.E.negPrimeTwist
--   PrimeTwists.Congruent.E.primeTwist
--   PrimeTwists.Congruent.E.negPrimeTwist
--   PrimeTwists.ShortCurve
--   PrimeTwists.Canonical.Types
--   PrimeTwists.Canonical.Images
--   PrimeTwists.Elliptic.SpecializationAt
--   PrimeTwists.Elliptic.CMAt
--   PrimeTwists.ShellData
--   PrimeTwists.Labels
--   PrimeTwists.ShellData.TorsionShell
--   PrimeTwists.Orientations.Transport
--   PrimeTwists.Prescription
--   PrimeTwists.GQ
--   PrimeTwists.Spectrum
--   PrimeTwists.ComplexAdic.R
--   PrimeTwists.frob
--   PrimeTwists.thetaMix
--   PrimeTwists.InFrobeniusClass
--   PrimeTwists.primeCount
--   PrimeTwists.Aux.GammaOneRepresentation

theorem PrimeTwists.Equation.signed :
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      PrimeTwists.NewformInput PrimeTwists.ComplexAdic.embedding →
        PrimeTwists.Canonical.PrimeModularity →
          PrimeTwists.Elliptic.Specialize.GrossZagier →
            ∃ e,
              PrimeTwists.Equation.Root W e ∧
                (PrimeTwists.ChebotarevClass fun p => PrimeTwists.Equation.Outcome (W.quadraticTwistOf 0 (-↑↑e * ↑p)) 0) ∧
                  PrimeTwists.ChebotarevClass fun p => PrimeTwists.Equation.Outcome (W.quadraticTwistOf 0 (↑↑e * ↑p)) 1 := by
  sorry

theorem PrimeTwists.Equation.prescribed :
    ∀ (W : WeierstrassCurve ℚ) [inst : W.IsElliptic],
      PrimeTwists.NewformInput PrimeTwists.ComplexAdic.embedding →
        PrimeTwists.Canonical.PrimeModularity →
          PrimeTwists.Elliptic.Specialize.GrossZagier →
            ∀ (S : Finset ℕ),
              2 ∈ S →
                ∀ (hS : ∀ p ∈ S, Nat.Prime p),
                  (PrimeTwists.Equation.level W).primeFactors ⊆ S →
                    ∀ (v : PrimeTwists.Seed.PadicUnits S hS),
                      ∃ s,
                        (∀ (m : ℕ),
                            ↑m ≠ 0 →
                              Squarefree m →
                                PrimeTwists.Seed.AtUnits S hS v m →
                                  PrimeTwists.Equation.Root (W.quadraticTwistOf 0 (-↑m)) s) ∧
                          PrimeTwists.ChebotarevClass fun p =>
                            PrimeTwists.Seed.AtUnits S hS v p ∧
                              PrimeTwists.Equation.Outcome (W.quadraticTwistOf 0 (-↑p)) (PrimeTwists.minimumRank ↑s) := by
  sorry

theorem PrimeTwists.exact_prime_transfer :
    ∀ (ι : ℂ →+* PrimeTwists.ComplexAdic.B),
      PrimeTwists.Deligne ι →
        ∀ (S : Finset ℕ),
          2 ∈ S →
            ∀ (hS : ∀ p ∈ S, Nat.Prime p) (v : PrimeTwists.Seed.PadicUnits S hS),
              (∀ (n : ℕ), PrimeTwists.Seed.AtUnits S hS v n → ¬IsSquare n) →
                ∀ {A M P : ℕ} [NeZero P],
                  0 < A →
                    A.primeFactors ⊆ S →
                      0 < M →
                        8 ∣ M →
                          (∀ p ∈ S, p ∣ M) →
                            P.primeFactors = S →
                              ∀ {ξ : (ZMod P)ˣ →* ℂˣ} (W : ↥(TauCeti.modFormCharSpace 2 ξ)) (f : UpperHalfPlane → ℂ)
                                (F : ℕ → ℂ),
                                ⇑↑W = f * PrimeTwists.LatticeTheta.unary (A * M) →
                                  (∀ (z : UpperHalfPlane),
                                      HasSum (fun n => F n * Function.Periodic.qParam 1 ↑z ^ n) (f z)) →
                                    (∃ n, PrimeTwists.Seed.AtUnits S hS v n ∧ F (A * n) ≠ 0) →
                                      ∃ r,
                                        0 < r ∧
                                          (∀ (n : ℕ), PrimeTwists.Seed.AtUnits S hS v n → ‖ι (F (A * n))‖ ≤ r) ∧
                                            PrimeTwists.ChebotarevClass fun p =>
                                              PrimeTwists.Seed.AtUnits S hS v p ∧ ‖ι (F (A * p))‖ = r := by
  sorry

theorem PrimeTwists.Marked11.classes_finite :
    PrimeTwists.NewformInput PrimeTwists.ComplexAdic.embedding →
      (PrimeTwists.ChebotarevClass fun p =>
          p % 8 = 5 ∧
            legendreSym 11 ↑p = -1 ∧
              ∃ (hp : Nat.Prime p),
                (PrimeTwists.Marked11.E.primeTwist p hp).rank = 1 ∧
                  Finite ↥(PrimeTwists.Marked11.E.primeTwist p hp).model.sha) ∧
        PrimeTwists.ChebotarevClass fun p =>
          p % 8 = 3 ∧
            legendreSym 11 ↑p = 1 ∧
              ∃ (hp : Nat.Prime p),
                (PrimeTwists.Marked11.E.negPrimeTwist p hp).rank = 0 ∧
                  Finite ↥(PrimeTwists.Marked11.E.negPrimeTwist p hp).model.sha := by
  sorry

theorem PrimeTwists.Congruent.classes_finite :
    PrimeTwists.NewformInput PrimeTwists.ComplexAdic.embedding →
      (PrimeTwists.ChebotarevClass fun p =>
          p % 8 = 5 ∧
            ∃ (hp : Nat.Prime p),
              (PrimeTwists.Congruent.E.primeTwist p hp).rank = 1 ∧
                (PrimeTwists.Congruent.E.negPrimeTwist p hp).rank = 1 ∧
                  Finite ↥(PrimeTwists.Congruent.E.primeTwist p hp).model.sha ∧
                    Finite ↥(PrimeTwists.Congruent.E.negPrimeTwist p hp).model.sha) ∧
        PrimeTwists.ChebotarevClass fun p =>
          p % 8 = 3 ∧
            ∃ (hp : Nat.Prime p),
              (PrimeTwists.Congruent.E.primeTwist p hp).rank = 0 ∧
                (PrimeTwists.Congruent.E.negPrimeTwist p hp).rank = 0 ∧
                  Finite ↥(PrimeTwists.Congruent.E.primeTwist p hp).model.sha ∧
                    Finite ↥(PrimeTwists.Congruent.E.negPrimeTwist p hp).model.sha := by
  sorry

theorem PrimeTwists.Elliptic.SpecializationAt.cm :
    ∀ {B : PrimeTwists.ShortCurve} {τ : PrimeTwists.Canonical.Types}
      {X : PrimeTwists.Canonical.Images}, PrimeTwists.Elliptic.SpecializationAt B τ X → PrimeTwists.Elliptic.CMAt B τ X := by
  sorry

theorem PrimeTwists.ShellData.CMChoice.unique_orbit :
    ∀ {A U : Type} [inst : AddCommGroup A] [inst_1 : CommGroup U] {k : ℕ}
      {d : PrimeTwists.ShellData A U k} {u : PrimeTwists.Labels k} {I : Type} (C : d.CMChoice u I) (i : I),
      ∃! x, C.q ↑x = ↑(C.classes i) := by
  sorry

theorem PrimeTwists.ShellData.TorsionShell.value_signed_of_pairs :
    ∀ {A U : Type} [inst : AddCommGroup A]
      [inst_1 : CommGroup U] {k : ℕ} (W : PrimeTwists.ShellData.TorsionShell A U k) {u : PrimeTwists.Labels k} {I B : Type}
      [inst_2 : Fintype I] [inst_3 : AddCommGroup B] (C : W.data.CMChoice u I) (i₀ : I) (degree : I → ℤ)
      (transport : (i : I) → (j : W.J) → PrimeTwists.Orientations.Transport (W.plane C i j) (W.plane C i₀ j) (degree i))
      (Y : I → B) (red : B →+ A),
      (∀ (i : I) (x : W.data.Orbits), C.q x = ↑(C.classes i) → W.P x.fst = red (Y i)) →
        W.data.value u = red (W.genusPoint degree Y) ∨ W.data.value u = -red (W.genusPoint degree Y) := by
  sorry

theorem PrimeTwists.Spectrum.theta_class :
    ∀ {H : Type u_1} {I : Type u_2} [inst : CommGroup H] [Fintype I]
      {D : PrimeTwists.Prescription PrimeTwists.GQ H} (E : PrimeTwists.Spectrum (↥PrimeTwists.ComplexAdic.R) I D),
      (∀ (i : I) (a b : Fin 2), Continuous fun g => (E.ρ i) g a b) →
        ∀ (L : (I → ↥PrimeTwists.ComplexAdic.R) →ₗ[↥PrimeTwists.ComplexAdic.R] PrimeTwists.ComplexAdic.B),
          D.frob = PrimeTwists.frob →
            ∀ {M : ℕ},
              0 < M →
                D.M ∣ M →
                  ∀ (F : ℕ → PrimeTwists.ComplexAdic.B),
                    (∀ (n : ℕ), D.allowed n → PrimeTwists.thetaMix M F n = L (E.a n)) →
                      (∃ n, D.allowed n ∧ F n ≠ 0) →
                        ∃ r,
                          0 < r ∧
                            (∀ (n : ℕ), D.allowed n → ‖F n‖ ≤ r) ∧
                              PrimeTwists.ChebotarevClass fun p => D.allowed p ∧ ‖F p‖ = r := by
  sorry

theorem PrimeTwists.trace_mul :
    ∀ {R : Type u_1} {G : Type u_2} {ι : Type u_3} [inst : CommRing R] [inst_1 : Group G]
      (ρ : ι → G →* Matrix (Fin 2) (Fin 2) R) (δ : G → R),
      (∀ (i : ι) (g : G), ((ρ i) g).det = δ g) →
        ∀ (g h : G),
          ((fun i => ((ρ i) g).trace) * fun i => ((ρ i) h).trace) =
            (fun i => ((ρ i) (g * h)).trace) + δ h • fun i => ((ρ i) (g * h⁻¹)).trace := by
  sorry

theorem PrimeTwists.ChebotarevClass.exact_density :
    ∀ {P : ℕ → Prop},
      PrimeTwists.ChebotarevClass P →
        ∃ F,
          have x := ⋯;
          ∃ g S,
            have Q := fun p => PrimeTwists.InFrobeniusClass g p ∧ p ∉ S;
            have c := ↑(Nat.card ↑(ConjClasses.mk g).carrier) / ↑(Nat.card Gal(↥F.toIntermediateField/ℚ));
            (∀ (p : ℕ), Q p → Nat.Prime p ∧ P p) ∧
              0 < c ∧ Filter.Tendsto (fun n => ↑(PrimeTwists.primeCount Q n) / ↑n.primeCounting) Filter.atTop (nhds c) := by
  sorry

theorem PrimeTwists.Deligne.attached :
    ∀ {ι : ℂ →+* ℂ_[2]}, PrimeTwists.Deligne ι → PrimeTwists.NewformInput ι := by
  sorry

theorem PrimeTwists.Aux.deligne_at :
    PrimeTwists.Aux.GammaOneRepresentation →
      ∀ (ι : ℂ →+* PrimeTwists.ComplexAdic.B), PrimeTwists.Deligne ι := by
  sorry

end