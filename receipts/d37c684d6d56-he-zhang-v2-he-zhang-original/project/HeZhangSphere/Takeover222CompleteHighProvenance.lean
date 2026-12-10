import HeZhangSphere.Takeover222CompleteRecordedBond

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330
open private old_selected_sides_joined from HeZhangSphere.Split222RelayAbove

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem high_join {D : Site G → Prop} {x y z : Site G}
    (a : Via D x y) (b : Via D y z) : Via D x z :=
  ⟨a.1,a.2.trans b.2⟩

private theorem selected_faces_joined {e : Edge G} (old : selected P r e)
    {H : ℕ} (high : H < 6*oldEdgeLayer P r e) {a b : Face G} (ha : a ∈ sides e) (hb : b ∈ sides e) :
    Via (fun z => H < height P r z) (corner a) (corner b) := by
  have path := old_selected_sides_joined P r old high
  rw [main_sides P] at ha hb
  rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
  · exact ⟨path.1,.refl⟩
  · obtain rfl := Finset.mem_singleton.mp hb
    exact path
  · obtain rfl := Finset.mem_singleton.mp ha
    exact via_symm path
  · obtain rfl := Finset.mem_singleton.mp ha
    obtain rfl := Finset.mem_singleton.mp hb
    exact ⟨(via_symm path).1,.refl⟩

theorem StrandTraceEdge.selected_reaches_destination {L H : ℕ} {dest : Site G} {e : Edge G}
    (edge : StrandTraceEdge P r L dest e) (old : selected P r e) (high : H < 6*oldEdgeLayer P r e)
    {g : Face G} (side : g ∈ sides e) :
    Via (fun z => H < height P r z) (corner g) dest := by
  obtain ⟨q,p,b,w,move,_,rest,record⟩ := edge
  obtain ⟨_,_,qSide⟩ := record.2.resolve_right (fun h => h.1 old)
  have entry := selected_faces_joined P r old high side qSide
  exact high_join entry (strand_above P r (.extend move rest) (via_symm entry).1)

private theorem selected_layer_at_black {e : Edge G} (old : selected P r e)
    {x : Fin n} (on : atVertex x e) (col : P.part x = false) :
    oldEdgeLayer P r e = level P r x := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  rcases on with rfl|rfl
  · have step := (level_step r adj col).resolve_left old
    unfold oldEdgeLayer
    omega
  · have step := (level_step r (G.symmetric _ _ adj) col).resolve_left old.symm
    unfold oldEdgeLayer
    omega

private theorem shared_bridge_reaches_peak {w : Fin n} (peak : CenterPeak P r w)
    {e : Edge G} (old : selected P r e) (trace : SharedBridgeTrace w e)
    {H : ℕ} (high : H < 6*oldEdgeLayer P r e) {g : Face G} (side : g ∈ sides e) :
    Via (fun z => H < height P r z) (corner g) (center w) := by
  obtain ⟨q,qSide,wq⟩ := trace
  have use := selected_faces_joined P r old high side qSide
  have qh := (via_symm use).1
  exact ⟨use.1,use.2.tail ⟨Spoke.out wq,qh,qh.trans (peak.1 q wq)⟩⟩

private theorem edge_has_nonroot_face {s : Face G → Bool} {e : Edge G}
    (cross : s (left G e) ≠ s (right G e)) : ∃ g ∈ sides e, s g = !s r := by
  by_cases h : s (left G e) = !s r
  · exact ⟨left G e,by simp [sides],h⟩
  · have opp := (by decide : ∀ a b c : Bool, a ≠ b → a ≠ !c → b = !c) _ _ _ cross h
    exact ⟨right G e,by simp [sides],opp⟩

/-- Every retained middle withdrawal in a separated outer component is
from an actual inward move to that component's integer peak. A retained
middle withdrawal in the common component comes from a shared inward
move or the fractional peak bridge. -/
theorem GuardedRelayResidual.middle_crossing_provenance
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (peak : CenterPeak P r w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : ∀ e ∈ cut.bt, MiddleRelayTrace P r u v w p t e)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H + 2 < 6*cut.bond.firstLayer)
    {e : Edge G} (mem : e ∈ cut.bt)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) :
    let D (z : Site G) := H < height P r z
    let shoreAt (dest : Site G) := ∀ g, cut.bond.shore g = !cut.bond.shore r → Via D (corner g) dest
    (shoreAt (corner p) ∧ StrandTraceEdge P r 0 (corner p) e) ∨
    (shoreAt (corner t) ∧ StrandTraceEdge P r 0 (corner t) e) ∨
    (shoreAt (center w) ∧ (StrandTraceEdge P r 0 (center w) e ∨ SharedBridgeTrace w e)) := by
  dsimp only
  let D (z : Site G) := H < height P r z
  have old := (relay_crossing P cut.loads cut.bond.flat e cross).mpr (.inr (.inl mem))
  have lower := cut.bond.first e cross old
  have he : H < 6*oldEdgeLayer P r e := by omega
  obtain ⟨q,on,opp⟩ := edge_has_nonroot_face r cross
  have whole {dest : Site G} (route : Via D (corner q) dest) :
      ∀ g, cut.bond.shore g = !cut.bond.shore r → Via D (corner g) dest :=
    fun g h => high_join (cut.bond.nonroot_corners_joined_near_first P r near h opp) route
  rcases record e mem old with atP|atT|atW|atU|atV|bridge
  · exact .inl ⟨whole (atP.selected_reaches_destination P r old he on),atP⟩
  · exact .inr (.inl ⟨whole (atT.selected_reaches_destination P r old he on),atT⟩)
  · exact .inr (.inr ⟨whole (atW.selected_reaches_destination P r old he on),.inl atW⟩)
  · have layer := selected_layer_at_black P r old atU.1 atU.2
    unfold level at layer
    omega
  · have layer := selected_layer_at_black P r old atV.1 atV.2
    unfold level at layer
    omega
  · exact .inr (.inr ⟨whole (shared_bridge_reaches_peak P r peak old bridge he on),.inr bridge⟩)

#print axioms GuardedRelayResidual.middle_crossing_provenance

end HeZhang.FacialMap.Sphere.Branch222
