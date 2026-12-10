import HeZhangSphere.RelayNight222MiddleFloorSuccessorPair
import HeZhangSphere.Takeover222CompleteLateWhiteRelabel

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_layer_at_black selected_faces_joined high_join
  from HeZhangSphere.Takeover222CompleteHighProvenance
open private relay_directed_cross from HeZhangSphere.Split222RelayBetween
open private regular_selected_rim_exhaust from HeZhangSphere.Takeover222CompleteLateWhiteRelabel

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem RelayNight222StrandEdgeFrom.old_on_successor_seed
    {seed : Face G} {dest : Site G} {e : Edge G}
    (trace : RelayNight222StrandEdgeFrom P r seed dest e) (old : selected P r e)
    {j : ℕ} (band : oldEdgeLayer P r e = j) (height' : height P r (corner seed) = 6*j) :
    ∃ b, HighWedge P r seed b ∧ atVertex b e ∧ seed ∈ sides e := by
  obtain ⟨a,g,b,x,move,origin,hit⟩ := trace
  obtain ⟨_,atB,aOn⟩ := hit.2.resolve_right (fun data => data.1 old)
  have lev := selected_layer_at_black P r old atB move.start.black
  have ah := relayNight222_wedge_layer P r move.start
  have eq := origin.departure_eq_seed P r (by omega)
  subst a
  exact ⟨b,move.start,atB,aOn⟩

theorem StrandSlots.old_on_successor_seed
    {seed : Face G} {dest : Site G} {e : Edge G} {slot : ℕ → Option (Edge G)}
    (route : StrandSlots P r seed dest slot)
    {j : ℕ} (atJ : slot j = some e) (height' : height P r (corner seed) = 6*j) :
    ∃ b, HighWedge P r seed b ∧ atVertex b e ∧ seed ∈ sides e := by
  obtain ⟨a,g,b,x,move,origin,lev,_,atB,aOn⟩ := route.relayNight222_old_origin P r atJ
  have ah := relayNight222_wedge_layer P r move.start
  have eq := origin.departure_eq_seed P r (by omega)
  subst a
  exact ⟨b,move.start,atB,aOn⟩

/-- A successor crossing determines a pair on its own actual seed, even
when another exterior component also has a successor crossing. -/
theorem RelayBond.successor_component_pair
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (none : saddles P r = ∅) {j H : ℕ} (high : H < 6*j)
    (seeds : Finset (Face G)) (height' : ∀ g ∈ seeds, height P r (corner g) = 6*j)
    (apart : ∀ g ∈ seeds, ∀ h ∈ seeds, g ≠ h →
      ¬Via (fun z => H < height P r z) (corner g) (corner h))
    (locate : ∀ e : Edge G, BondEdge bond.shore e → selected P r e → oldEdgeLayer P r e = j →
      ∃ g ∈ seeds, ∃ b, HighWedge P r g b ∧ atVertex b e ∧ g ∈ sides e)
    {e : Edge G} (cross : BondEdge bond.shore e) (old : selected P r e) (band : oldEdgeLayer P r e = j) :
    ∃ g ∈ seeds, ∃ b d, HighWedge P r g b ∧ atVertex b e ∧ atVertex b d ∧ e ≠ d ∧
      g ∈ sides e ∧ g ∈ sides d ∧ selected P r d ∧ BondEdge bond.shore d := by
  obtain ⟨g,gMem,b,wedge,be,ge⟩ := locate e cross old band
  have directed : bond.shore (tail P e) ≠ bond.shore (head P e) := by
    cases col : P.part (src G e) <;> simpa [BondEdge,tail,head,col,ne_comm] using cross
  obtain ⟨d,dt,dh,dOld,dLayer,join⟩ := relayNight222_component_opposite P r high old band directed
  have dCross : BondEdge bond.shore d := relay_directed_cross P (by rw [dt,dh]; exact directed.symm)
  have ed : e ≠ d := fun eq => directed (eq ▸ dt)
  obtain ⟨h,hMem,z,wedge',zd,hd⟩ := locate d dCross dOld dLayer
  have tailOn (a : Edge G) : tail P a ∈ sides a := by
    cases col : P.part (src G a) <;> simp [tail,sides,col]
  have untilD := selected_faces_joined P r old (band.symm ▸ high) ge (tailOn e)
  have fromD := selected_faces_joined P r dOld (dLayer.symm ▸ high) (tailOn d) hd
  have same : g = h := Classical.byContradiction (fun no =>
    apart g gMem h hMem no (high_join untilD (high_join join fromD)))
  subst h
  have reg := relayNight222_wedge_regular_of_positive_corner P r none
    (show 0 < height P r (corner g) from (height' g gMem).symm ▸ (Nat.zero_le H |>.trans_lt high)) wedge
  have bz := relayNight222_regular_high_black P r reg wedge z wedge'.onFace wedge'.black wedge'.high
  subst z
  exact ⟨g,gMem,b,d,wedge,be,zd,ed,ge,hd,dOld,dCross⟩

/-- For a regular successor seed, any incident edge that touches the
successor layer is an original selected edge. -/
theorem relayNight222_successor_seed_high_edge
    {g : Face G} {b : Fin n} (regular : arity P r g = 1) (wedge : HighWedge P r g b)
    {j : ℕ} (height' : height P r (corner g) = 6*j)
    {e : Edge G} (on : g ∈ sides e)
    (high : j ≤ level P r (src G e) ∨ j ≤ level P r (dst G e)) :
    selected P r e ∧ oldEdgeLayer P r e = j := by
  obtain ⟨sg,dg⟩ := side_contains on
  have lowWhite {x : Fin n} (xg : x ∈ g.val) (white : P.part x = true) : level P r x < j := by
    by_contra! lev
    have mod := height_mod P r (center x)
    simp [phase,white] at mod
    have up : height P r (corner g) < height P r (center x) := by unfold level at lev; omega
    have hit := (high_mem P r).mpr ⟨xg,white,up⟩
    rw [regular_high_wedge_no_high_white P r regular wedge] at hit
    exact List.not_mem_nil hit
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have old : selected P r e := by
    cases col : P.part (src G e)
    · have white : P.part (dst G e) = true := by simp [P.cross _ _ adj,col]
      have low := lowWhite dg white
      unfold selected
      omega
    · have low := lowWhite sg col
      unfold selected
      omega
  exact ⟨old,by have eq := selected_at_height P r old on; unfold oldEdgeLayer; omega⟩

#print axioms RelayBond.successor_component_pair
#print axioms relayNight222_successor_seed_high_edge

end HeZhang.FacialMap.Sphere.Branch222
