import CapHost101
import CapTerminalGauge101

namespace CapFrontier101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101
  CapGermAlg101 CapChart101 CapWord101 CapVal101 CapCoordinates101
  CapTape101 CapCircuit101 CapGlobalGauge101 CapGaugedRows101 CapChosen101
  CapLinearTape101 CapFieldList101 CapFrameTape101 CapLattice101 CapRankTape101 CapDefects101 CapRoutes101 CapLinked101 CapFoot101 CapDensity101 CapTickets101
  CapTransferTape101 CapTapeSupply101 CapFieldSupply101 CapWide101 CapHost101 Classical

variable {V I : Type} {F : Series V I ℝ} {ν : Code} {L M : Ref → Prop}
  {q r d b D c p₀ m : ℕ} {k : IntermediateField ℚ G}


def Residue (P : Family) :=
  ∀ (k : Fields),AlmostUnit (P k) → ∀ {V I : Type} {F : Series V I ℝ}
    {tests : ℕ → Tests I} {ν : Code} {L M : Ref → Prop} {d q b r : ℕ},
    Sample ν L M d q b → Model F tests ν L M → ∀ B : Frame k.val ν L M r,
      CapEscape101.Joint ν L M d (ResidueTests (P k) B.X)

def Special (P : Family) :=
  ∀ (k : Fields),∀ {V I : Type} {F : Series V I ℝ}
    {tests : ℕ → Tests I} {ν : Code} {L M : Ref → Prop} {d q b r : ℕ},
    Sample ν L M d q b → Model F tests ν L M → ∀ B : Frame k.val ν L M r,
      CapShortGauge101.Exceptional (P k) B.X (quads ν L M d)

theorem contradiction {P : Family} (h : Host F P d q) (aff : Affine)
    (hp : ∀ k,ActivePlaces (P k)) (hu : ∀ k,AlmostUnit (P k))
    (hj : Residue P) (hc : Special P) : False := by
  obtain ⟨ν,L,M,m,k,r,T,B,S,hrec⟩ := h
  let _ : NumberField k.val := k.property
  have few := hj k (hu k) S T B
  exact CapTerminalGauge101.from_recurrence aff S T B few (hp k) (hc k S T B)
    (hrec few (hp k) (hu k))

theorem from_large (hn : CapRank101.PositiveRoots ℝ) (ha : Accumulates ℝ)
    (hc : CapOrder101.Complete ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : CapSupply101.Original V I ℝ, n ≤ o.s.length ∧
      δ*(cnt ℝ o.s.length*cnt ℝ o.s.length) ≤ cnt ℝ o.lines.length)
    (curves : Curves) (aff : Affine) (P : Family)
    (hp : ∀ k,ActivePlaces (P k)) (hu : ∀ k,AlmostUnit (P k))
    (hj : Residue P) (hs : Special P) : False := by
  obtain ⟨_,_,_,h⟩ := CapHost101.from_large hn ha hc hδ hδ' large curves aff
  exact contradiction (h P) aff hp hu hj hs

end
end CapFrontier101

#print axioms CapFrontier101.contradiction
#print axioms CapFrontier101.from_large
