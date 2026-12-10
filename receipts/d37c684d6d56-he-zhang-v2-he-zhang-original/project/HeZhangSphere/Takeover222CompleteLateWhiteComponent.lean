import HeZhangSphere.Takeover222CompleteLateWhiteInner
import HeZhangSphere.Sprint222CommonDifferent

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private bandBlack above_iff from HeZhangSphere.Sprint222CommonDifferent
open private old_selected_high_centroid from HeZhangSphere.Split222RelayAbove
open private selected_layer_at_black edge_has_nonroot_face shared_bridge_reaches_peak high_join
  from HeZhangSphere.Takeover222CompleteHighProvenance
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem upper_path_lower_threshold {a b : Site G} {H K : ℕ} (hk : H ≤ K)
    (path : Via (fun z => K < height P r z) a b) :
    Via (fun z => H < height P r z) a b := by
  refine ⟨hk.trans_lt path.1, path.2.mono ?_⟩
  exact fun _ _ h => ⟨h.1,hk.trans_lt h.2.1,hk.trans_lt h.2.2⟩

private theorem black_endpoint_eq_bandBlack {e : Edge G} {x : Fin n}
    (atX : atVertex x e) (black : P.part x = false) : x = bandBlack P e := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  rcases atX with hx|hx
  · simp [bandBlack,hx,black]
  · have dstBlack : P.part (dst G e) = false := hx ▸ black
    have srcWhite : P.part (src G e) = true := by cases cc : P.part (src G e) <;>
      simp [P.cross _ _ adj,cc] at dstBlack ⊢
    simp [bandBlack,hx,srcWhite]

private theorem selected_black_path_to_face {e : Edge G} (old : selected P r e)
    {H : ℕ} (high : H < 6*oldEdgeLayer P r e) {g : Face G} (gs : g ∈ sides e) :
    Via (fun z => H < height P r z) (center (bandBlack P e)) (corner g) := by
  obtain ⟨x,atX,black,xt,xh,hi⟩ := old_selected_high_centroid P r old
  have eq := black_endpoint_eq_bandBlack P atX black
  have xg : x ∈ g.val := endpoints_on_face atX gs
  have gh : height P r (corner g) = 6*oldEdgeLayer P r e := selected_at_height P r old gs
  exact ⟨eq ▸ (by omega : H < height P r (center x)), .single
    ⟨Spoke.back (eq ▸ xg),eq ▸ (by omega : H < height P r (center x)),by omega⟩⟩

/-- Every crossed successor withdrawal follows its actual recorded
arm to the late integer peak or the common peak. -/
theorem GuardedRelayResidual.late_successor_crossing_route
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = level P r v+1) :
    let j := level P r v+1
    let D (z : Site G) := 6*j-2 < height P r z
    (Via D (center (bandBlack P e)) (corner t) ∧ (e ∈ cut.ca ∨ e ∈ cut.bt ∧ outerT j = some e)) ∨
    (Via D (center (bandBlack P e)) (center w) ∧ e ∈ cut.bt ∧
      ((StrandTraceEdge P r 0 (center w) e ∧ innerU j = some e) ∨
        (StrandTraceEdge P r 0 (center w) e ∧ innerV j = some e) ∨
        (SharedBridgeTrace w e ∧ RelayNight222WhiteBridge P r w e ∧ (P.part w = false → atVertex w e)))) := by
  dsimp only
  let j := level P r v+1
  let K := 6*j-2
  have high : K < 6*oldEdgeLayer P r e := by dsimp [K,j]; omega
  have usable : H < 6*oldEdgeLayer P r e := by omega
  obtain ⟨off,noEarly⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  obtain ⟨g,gs,gn⟩ := edge_has_nonroot_face r cross
  have approach := selected_black_path_to_face P r old high gs
  rcases ((relay_crossing P cut.loads cut.bond.flat e cross).mp old).resolve_left (noEarly e cross old) with bt|ca
  · rcases (record e bt).1 old with toP|toT|fromU|fromV|uCenter|vCenter|bridge
    · exact (off g gn (toP.1.1.selected_reaches_destination P r old usable gs)).elim
    · exact .inl ⟨high_join approach (toT.1.1.selected_reaches_destination P r old high gs),
        .inr ⟨bt,band ▸ toT.1.2 old⟩⟩
    · exact .inr ⟨high_join approach (fromU.1.1.selected_reaches_destination P r old high gs),
        bt,.inl ⟨fromU.1.1,band ▸ fromU.1.2 old⟩⟩
    · exact .inr ⟨high_join approach (fromV.1.1.selected_reaches_destination P r old high gs),
        bt,.inr (.inl ⟨fromV.1.1,band ▸ fromV.1.2 old⟩)⟩
    · have := selected_layer_at_black P r old uCenter.1 uCenter.2
      omega
    · have := selected_layer_at_black P r old vCenter.1 vCenter.2
      omega
    · exact .inr ⟨high_join approach (shared_bridge_reaches_peak P r second.fractional old bridge.1 high gs),
        bt,.inr (.inr ⟨bridge.1,bridge.2.1,fun black => bridge.2.2 black old⟩)⟩
  · rcases source.outerC e ca with low|port|strand
    · have a := low g gs
      have b : height P r (corner g) = 6*oldEdgeLayer P r e := selected_at_height P r old gs
      omega
    · exact (port.1 old).elim
    · exact .inl ⟨high_join approach (strand.selected_reaches_destination P r old high gs),.inl ca⟩

/-- An original successor edge lies on an integral upper component,
which refines the component used to read its actual arm. -/
theorem GuardedRelayResidual.late_successor_upper_components
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (early : level P r u < level P r v)
    {e : Edge G} (old : selected P r e) (band : oldEdgeLayer P r e = level P r v+1) :
    let j := level P r v+1
    EdgeInUpperComponent P r j (corner p) e ∨ EdgeInUpperComponent P r j (corner t) e ∨
      EdgeInUpperComponent P r j (center w) e := by
  let j := level P r v+1
  have uLow : height P r (center u) ≤ 6*j := by dsimp [j]; unfold level at early ⊢; omega
  have vLow : height P r (center v) ≤ 6*j := by dsimp [j]; unfold level; omega
  obtain ⟨cover,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv uLow vLow
  obtain ⟨x,atX,black,_,_,hi⟩ := old_selected_high_centroid P r old
  have eq := black_endpoint_eq_bandBlack P atX black
  exact cover _ (eq ▸ (show 6*j < height P r (center x) by dsimp [j]; omega))

#print axioms GuardedRelayResidual.late_successor_crossing_route
#print axioms GuardedRelayResidual.late_successor_upper_components

end HeZhang.FacialMap.Sphere.Branch222
