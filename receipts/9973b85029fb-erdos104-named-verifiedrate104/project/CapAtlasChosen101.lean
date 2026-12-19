import CapAtlasAD101
import CapChosen101

namespace CapAtlasChosen101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapBits101 CapDefects101 CapCanvas101 CapCluster101
  CapEntry101 CapDensity101 CapLift101 CapChart101 CapPlane101 CapSeedField101
  CapViewAD101 CapVal101 CapProtect101 CapAtlasAD101 CapChosen101 CapWide101 Classical

variable {ν : Code} {V I : Type} {F : Series V I ℝ} {tests : ℕ → Tests I}
  {L M : Ref → Prop} {q d k : ℕ}

def Supported (ν : Code) (L M : Ref → Prop) (d : ℕ) {K : Type} [Field K]
    (X : Ref → XYZ → K) :=
  ∀ D : ℕ, FrameGraph (B ν L d D) (quads ν L M d D) X ∧ ThinLines (B ν L d D) X ∧
    ∀ P : ℕ, ∃ Y : Ref → XYZ → ℝ, FrameGraph (B ν L d D) (quads ν L M d D) Y ∧
      ThinLines (B ν L d D) Y ∧ Keeps P (B ν L d D) Y X

theorem supported (H : Sample ν L M d q k) (T : Model F tests ν L M) :
    Supported ν L M d (CapViewAD101.point T.X T.Y) :=
  fun D => window T H.core (CapRobust101.scale d * D)

theorem chosen (S : Snapshot F tests ν d q) :
    ∃ (L M : Ref → Prop) (k : ℕ) (T : Model F tests ν L M),
      Sample ν L M d (CapDefects101.cost q) k ∧ (∀ a,L a → Lines q ν a) ∧
      (∀ p,M p → Marks q ν p) ∧ (∃ i : ℕ, M (CapRef101.point i)) ∧
      Backing ν L M (CapViewAD101.point T.X T.Y) ∧
      Supported ν L M d (CapViewAD101.point T.X T.Y) := by
  obtain ⟨L,M,k,H,hL,hM,hp⟩ := extract S
  obtain ⟨T⟩ := model S H.core H.generated
  exact ⟨L,M,k,T,H,hL,hM,hp,backed T H.core,supported H T⟩

theorem from_large (hn : CapRank101.PositiveRoots ℝ) (ha : Accumulates ℝ)
    (hc : CapOrder101.Complete ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : CapSupply101.Original V I ℝ, n ≤ o.s.length ∧
      δ*(cnt ℝ o.s.length*cnt ℝ o.s.length) ≤ cnt ℝ o.lines.length) :
    ∃ (F : Series V I ℝ) (d : ℕ), ∀ tests : ℕ → Tests I, ∃ (q : ℕ) (ν : Code),
      Snapshot F tests ν d q ∧ ∃ (L M : Ref → Prop) (k : ℕ) (T : Model F tests ν L M),
        Sample ν L M d (CapDefects101.cost q) k ∧ (∀ a,L a → Lines q ν a) ∧
        (∀ p,M p → Marks q ν p) ∧ (∃ i : ℕ, M (CapRef101.point i)) ∧
        Backing ν L M (CapViewAD101.point T.X T.Y) ∧
        Supported ν L M d (CapViewAD101.point T.X T.Y) := by
  obtain ⟨F,d,hs⟩ := CapDefects101.from_large hn ha hc hδ hδ' large
  refine ⟨F,d,?_⟩
  intro tests
  obtain ⟨q,ν,h,-⟩ := hs tests
  exact ⟨q,ν,h,chosen h⟩

end
end CapAtlasChosen101

#print axioms CapAtlasChosen101.supported
#print axioms CapAtlasChosen101.chosen
#print axioms CapAtlasChosen101.from_large
