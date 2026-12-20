module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9510d5965c86; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem MaxwellField.free_maxwell :
    (∀ (g : Theory.SpinPoincare.Lifted) (f : Theory.MaxwellReadings.Test) (b : Bool)
        (x : Theory.SpinFrame.Four),
        Matrix.transpose (Theory.MaxwellReadings.spin g b) *
              Theory.MaxwellReadings.matrixAt ((Theory.MaxwellReadings.photon.change g) f) b
                (Theory.SpinPoincare.event g x) *
            Theory.MaxwellReadings.spin g b =
          Theory.MaxwellReadings.matrixAt f b x) ∧
      (∀ (f : Theory.MaxwellReadings.Test),
          Theory.MaxwellReadings.divergence f →
            (Theory.MaxwellReadings.strengthField Theory.MaxwellReadings.photon) f = 0) ∧
        (∀ (g : Theory.SpinPoincare.Lifted) (f : Theory.MaxwellReadings.Test) (p : Theory.PhotonField.State),
            (Theory.MaxwellReadings.transform Theory.MaxwellReadings.photon g)
                (((Theory.MaxwellReadings.strengthField Theory.MaxwellReadings.photon) f) p) =
              ((Theory.MaxwellReadings.strengthField Theory.MaxwellReadings.photon)
                  ((Theory.MaxwellReadings.photon.change g) f))
                ((Theory.MaxwellReadings.transform Theory.MaxwellReadings.photon g) p)) ∧
          (∀ (f g : Theory.MaxwellReadings.Test),
              Theory.MaxwellReadings.separated f g →
                Commute ((Theory.MaxwellReadings.strengthField Theory.MaxwellReadings.photon) f)
                  ((Theory.MaxwellReadings.strengthField Theory.MaxwellReadings.photon) g)) ∧
            ∀ (b : Bool),
              ∃ f g,
                (Theory.MaxwellReadings.photon.emit f !b) = 0 ∧
                  Theory.FieldPolynomials.vacuum
                      (((Theory.MaxwellReadings.strengthField Theory.MaxwellReadings.photon) g)
                        (((Theory.MaxwellReadings.strengthField Theory.MaxwellReadings.photon) f) 1)) ≠
                    0 := by
  sorry

theorem MaxwellField.spacelike_commutation :
    ∀ {f k : Theory.MaxwellReadings.Test},
      Theory.MaxwellReadings.separated f k →
        Commute ((Theory.MaxwellReadings.strengthField Theory.MaxwellReadings.photon) f)
          ((Theory.MaxwellReadings.strengthField Theory.MaxwellReadings.photon) k) := by
  sorry

theorem MaxwellField.free_vacuum :
    (∀ (l : List ↥Theory.MaxwellReadings.realTests),
        (Theory.MaxwellReadings.photonState Theory.MaxwellReadings.photon).W l =
          Theory.MaxwellReadings.correlation Theory.MaxwellReadings.photon (List.map Subtype.val l)) ∧
      (∃ u, 0 < ((Theory.MaxwellReadings.photonState Theory.MaxwellReadings.photon).W [u, u]).re) ∧
        ∃ U,
          (∀ (u : Theory.SpinPoincare.Ordinary),
              (U u) ↑(Theory.WightmanDomain.Ω (Theory.MaxwellReadings.model Theory.MaxwellReadings.photon)) =
                ↑(Theory.WightmanDomain.Ω (Theory.MaxwellReadings.model Theory.MaxwellReadings.photon))) ∧
            ∀ (g : Theory.SpinPoincare.Lifted) (l : List ↥Theory.MaxwellReadings.realTests),
              (U (Theory.SpinPoincare.projection g))
                  ((Theory.MaxwellReadings.model Theory.MaxwellReadings.photon).j (Theory.WightmanDomain.ket l)) =
                (Theory.MaxwellReadings.model Theory.MaxwellReadings.photon).j
                  (Theory.WightmanDomain.ket
                    (List.map (Theory.MaxwellReadings.frameTest Theory.MaxwellReadings.covariant g) l)) := by
  sorry

theorem MaxwellField.hilbert_commutation :
    ∀ (f k : ↥Theory.MaxwellReadings.realTests),
      Theory.MaxwellReadings.separated ↑f ↑k →
        Commute (Theory.WightmanDomain.field (Theory.MaxwellReadings.model Theory.MaxwellReadings.photon) f)
          (Theory.WightmanDomain.field (Theory.MaxwellReadings.model Theory.MaxwellReadings.photon) k) := by
  sorry

end