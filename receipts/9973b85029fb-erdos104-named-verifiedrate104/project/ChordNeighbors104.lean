import ChordLink104

/-! Codegree at most two for any positive fixed squared distance. -/

namespace UnitCircleNetwork.T4.QE.ChordLink
open Lean.Grind Chords
variable {F : Type} [Field F]

def rescale (b : F) (p : Pt F) : Pt F := (p.1,b⁻¹*p.2)

theorem rescale_inj {b : F} (hb : b ≠ 0) : Function.Injective (rescale b) := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change b⁻¹ * p.2 = b⁻¹ * q.2 at h₂
  have c := Field.mul_inv_cancel hb
  exact Prod.ext h₁ (by grind)

theorem on_rescale {b : F} (hb : b ≠ 0) {p q : Pt F}
    (h : dist2 p q = b) : on (rescale b p) (rescale b q) := by
  have c := Field.mul_inv_cancel hb
  unfold dist2 at h
  unfold on rescale
  grind

theorem common_dist {b : F} (hb : b ≠ 0) {p q : Pt F} (hne : p ≠ q) :
    AtMost (fun z => dist2 p z = b ∧ dist2 q z = b) 2 := by
  apply AtMost.pull (rescale b) (rescale_inj hb) _ (centerCount (rescale b p) (rescale b q))
  exact fun z h => ⟨fun e => hne (rescale_inj hb e), on_rescale hb h.1, on_rescale hb h.2⟩

end UnitCircleNetwork.T4.QE.ChordLink
#print axioms UnitCircleNetwork.T4.QE.ChordLink.common_dist
