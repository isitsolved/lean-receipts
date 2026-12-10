import HeZhangSphere.RelayNight222MiddleFloorWhiteRises

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The departure height and the index of its high black coincide. -/
theorem relayNight222_wedge_layer {q : Face G} {b : Fin n} (wedge : HighWedge P r q b) :
    height P r (corner q) = 6*level P r b := by
  have mod := height_mod P r (corner q)
  have rad := height_of_radius P r wedge.onFace
  have up := wedge.high
  simp [phase,wedge.black] at mod rad
  unfold level
  omega

/-- A selected slot comes from an actual move with its original prefix. -/
theorem StrandSlots.relayNight222_old_origin {seed : Face G} {dest : Site G}
    {slot : ℕ → Option (Edge G)} (route : StrandSlots P r seed dest slot)
    {j : ℕ} {e : Edge G} (old : slot j = some e) :
    ∃ (a g : Face G) (b x : Fin n) (move : Inward P r a g b x),
      RelayNight222StrandOrigin P r dest move seed ∧
      j = level P r b ∧ selected P r e ∧ atVertex b e ∧ a ∈ sides e := by
  induction route with
  | peak | blackEnd | whiteEnd => simp at old
  | @extend q p b x dest slot d move selected atB on rest ih =>
    by_cases atFirst : j = height P r (corner q)/6
    · have eq : d = e := by simpa [atFirst] using old
      subst e
      refine ⟨q,p,b,x,move,.atSeed (rest.route P r),?_,selected,atB,on⟩
      rw [atFirst,relayNight222_wedge_layer P r move.start]
      omega
    · obtain ⟨a,g,z,y,next,origin,jz,selected',atZ,on'⟩ := ih (by simpa [atFirst] using old)
      exact ⟨a,g,z,y,next,.after move origin,jz,selected',atZ,on'⟩

theorem RelayNight222StrandOrigin.seed_height_le
    {dest : Site G} {a g seed : Face G} {b x : Fin n} {move : Inward P r a g b x}
    (origin : RelayNight222StrandOrigin P r dest move seed) :
    height P r (corner seed) ≤ height P r (corner a) := by
  induction origin with
  | atSeed => exact le_rfl
  | after move _ ih => exact (Nat.le_of_lt (by have := move.rise; omega)).trans ih

/-- Along an actual original prefix above the first saddle, the lower
bound on the high wedge increases once for every completed step. -/
theorem RelayNight222StrandOrigin.floor_growth
    {F : Fin n → ℚ} {k : ℕ}
    (step : ∀ {a g : Face G} {b x z : Fin n}, Inward P r a g b x →
      k < level P r b → HighWedge P r g z → F z = F b + 1)
    {dest : Site G} {a g seed : Face G} {b x : Fin n} {move : Inward P r a g b x}
    (origin : RelayNight222StrandOrigin P r dest move seed)
    (above : 6*(k+1) ≤ height P r (corner seed))
    {L : ℚ} (start : ∀ z, HighWedge P r seed z → L ≤ F z) :
    L + ((height P r (corner a) - height P r (corner seed))/6 : ℕ) ≤ F b := by
  induction origin generalizing L with
  | atSeed =>
    simpa using start b move.start
  | @after q p j y first rest ih =>
    have layer := relayNight222_wedge_layer P r first.start
    have rise := first.rise
    have higher : k < level P r j := by omega
    have above' : 6*(k+1) ≤ height P r (corner p) := by omega
    have bounds (z : Fin n) (wedge : HighWedge P r p z) : L+1 ≤ F z := by
      rw [step first higher wedge]
      exact add_le_add_right (start j first.start) 1
    have ih' := ih above' bounds
    have seedLe := rest.seed_height_le P r
    have eq : (height P r (corner a) - height P r (corner q))/6 =
        (height P r (corner a) - height P r (corner p))/6 + 1 := by omega
    rw [eq,Nat.cast_add,Nat.cast_one]
    linarith

/-- The actual source withdrawal carries the lower bound of its seed. -/
theorem RelayNight222StrandEdgeFrom.old_floor_growth
    {F : Fin n → ℚ} {k : ℕ}
    (step : ∀ {a g : Face G} {b x z : Fin n}, Inward P r a g b x →
      k < level P r b → HighWedge P r g z → F z = F b + 1)
    {dest : Site G} {seed : Face G} {e : Edge G}
    (trace : RelayNight222StrandEdgeFrom P r seed dest e) (old : selected P r e)
    (above : height P r (corner seed) = 6*(k+1))
    {L : ℚ} (start : ∀ z, HighWedge P r seed z → L ≤ F z) :
    ∃ b, atVertex b e ∧ P.part b = false ∧
      L + ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) ≤ F b := by
  obtain ⟨a,g,b,x,move,origin,trace⟩ := trace
  obtain ⟨_,atB,_⟩ := trace.2.resolve_right (fun h => h.1 old)
  have layer := selected_layer_at_black P r old atB move.start.black
  have bounds := origin.floor_growth P r step above.ge start
  have heightA := relayNight222_wedge_layer P r move.start
  have eq : (height P r (corner a) - height P r (corner seed))/6 =
      oldEdgeLayer P r e - (k+1) := by omega
  exact ⟨b,atB,move.start.black,eq ▸ bounds⟩

#print axioms StrandSlots.relayNight222_old_origin
#print axioms RelayNight222StrandOrigin.floor_growth
#print axioms RelayNight222StrandEdgeFrom.old_floor_growth

end HeZhang.FacialMap.Sphere.Branch222
