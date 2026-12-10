import HeZhangSphere.Takeover222CompleteSourceTrace

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- An actual inward move on a strand, retaining the entire prefix
from its original seed and the suffix to its destination. -/
inductive RelayNight222StrandOrigin (dest : Site G) {q g : Face G} {b x : Fin n}
    (move : Inward P r q g b x) : Face G → Prop where
  | atSeed : Strand P r g dest → RelayNight222StrandOrigin dest move q
  | after {a s : Face G} {j y : Fin n} :
      Inward P r a s j y → RelayNight222StrandOrigin dest move s → RelayNight222StrandOrigin dest move a

def RelayNight222StrandEdgeFrom (seed : Face G) (dest : Site G) (e : Edge G) : Prop :=
  ∃ (q g : Face G) (b x : Fin n) (move : Inward P r q g b x),
    RelayNight222StrandOrigin P r dest move seed ∧ InwardTraceEdge P r move e

private theorem RelayNight222StrandEdgeFrom.prepend
    {a s : Face G} {b x : Fin n} {dest : Site G} {e : Edge G}
    (move : Inward P r a s b x) (trace : RelayNight222StrandEdgeFrom P r s dest e) :
    RelayNight222StrandEdgeFrom P r a dest e := by
  obtain ⟨q,g,j,y,step,origin,atE⟩ := trace
  exact ⟨q,g,j,y,step,.after move origin,atE⟩

theorem strand_ranked_edges_with_origin {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q p : Face G} (tag : c q = j)
    (a : Strand P r q (corner p)) :
    RankedTracedPath P r
      (fun e => StrandTraceEdge P r (height P r (corner q)) (corner p) e ∧
        TerminalEdgeFrom P r q p e ∧ RelayNight222StrandEdgeFrom P r q (corner p) e)
      c i j q p := by
  generalize eq : corner p = dest at a
  induction a with
  | peak => cases eq; exact .refl
  | blackEnd | whiteEnd => cases eq
  | @extend q t b w dest move more ih =>
    obtain ⟨color,_,head,_,_,_⟩ := inward_ranked_traced_arcs P r move proper ij tag
    have tail := ih color eq
    subst dest
    have head' : RankedTracedPath P r
        (fun e => StrandTraceEdge P r (height P r (corner q)) (corner p) e ∧
          TerminalEdgeFrom P r q p e ∧ RelayNight222StrandEdgeFrom P r q (corner p) e)
        c i j q t :=
      head.mono (fun _ _ ⟨⟨e,side,step,hit,_⟩,rank⟩ =>
        ⟨⟨e,side,step,⟨_,_,_,_,move,le_rfl,more,hit⟩,
          (fun new side => by obtain ⟨_,atW,there⟩ := hit.2.resolve_left (fun h => new h.1)
                              exact terminal_tip_contact P r proper move more atW there side),
          ⟨_,_,_,_,move,.atSeed more,hit⟩⟩,rank⟩)
    have lift : height P r (corner q) ≤ height P r (corner t) := by have := move.rise; omega
    exact head'.trans (tail.mono (fun _ _ ⟨⟨e,side,step,⟨_,_,_,_,m,low,rest,tr⟩,tip,origin⟩,rank⟩ =>
      ⟨⟨e,side,step,⟨_,_,_,_,m,lift.trans low,rest,tr⟩,tip.prepend P r move,origin.prepend P r move⟩,rank⟩))

#print axioms strand_ranked_edges_with_origin

end HeZhang.FacialMap.Sphere.Branch222
