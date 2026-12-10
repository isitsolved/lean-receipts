import HeZhangSphere.RelayNight222MiddleFloorRouteEquality

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The terminal of the actual common strand inherits its initial bound. -/
theorem GuardedRelayResidual.common_strand_floor_value
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {u v w : Fin n} {p t seed : Face G} (cut : GuardedRelayResidual P r A B C u v w p t)
    {k : ℕ} (step : ∀ {a g : Face G} {b x z : Fin n}, Inward P r a g b x →
      k < level P r b → HighWedge P r g z → cut.F z = cut.F b + 1)
    (path : Strand P r seed (center w))
    (colored : classColor (G := G) A B seed = 1 ∨ classColor (G := G) A B seed = 2)
    (high : 6*(k+1) ≤ height P r (corner seed))
    {L : ℚ} (start : ∀ z, HighWedge P r seed z → L ≤ cut.F z) : L ≤ cut.F w := by
  have proper := classColor_proper part ac bc cc
  generalize eq : center w = dest at path
  induction path with
  | peak => cases eq
  | blackEnd wedge peak =>
    cases eq
    exact start _ wedge
  | @whiteEnd q b y wedge adj peak =>
    cases eq
    have white : P.part w = true := by simp [P.cross _ _ adj,wedge.black]
    have gap := centroid_gap r adj wedge.black
    have down := peak.2 _ (G.symmetric _ _ adj)
    have wb := white_end_outside P r wedge adj peak
    have same : level P r w = level P r b := by
      have wbMod := height_mod P r (center w)
      have bMod := height_mod P r (center b)
      simp [phase,white,wedge.black] at wbMod bMod
      unfold level
      omega
    rw [←cut.white_terminal_peak_value P r part ac bc cc peak white adj same wedge.onFace wb colored]
    exact start _ wedge
  | @extend a g b x dest move rest ih =>
    have level := relayNight222_wedge_layer P r move.start
    have rise := move.rise
    have colorEq := move.same_color P r (classColor (G := G) A B) proper
    refine ih (colorEq ▸ colored) (by omega) ?_ eq
    intro z wedge
    rw [step move (by omega) wedge]
    linarith [start b move.start]

/-- Any later old crossing lies on a recorded exterior strand at the
successor level. The two shared strands and their terminal bridge have
strictly higher potential already in that layer. -/
theorem GuardedRelayResidual.same_first_white_old_crossing
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {u v w : Fin n} {p t seedP seedT g h : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (peak : CenterPeak P r w)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (step : ∀ {a g : Face G} {b x z : Fin n}, Inward P r a g b x →
      k < level P r b → HighWedge P r g z → cut.F z = cut.F b + 1)
    (fromP : ∀ e ∈ cut.ab, RelayNight222SourceOrigin P r u seedP p e)
    (fromT : ∀ e ∈ cut.ca, RelayNight222SourceOrigin P r v seedT t e)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (records : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (aPlan : StrandSlots P r seedP (corner p) outerP) (cPlan : StrandSlots P r seedT (corner t) outerT)
    (pHeight : height P r (corner seedP) = 6*(k+1))
    (tHeight : height P r (corner seedT) = 6*(k+1))
    (pBound : ∀ b, HighWedge P r seedP b → cut.bond.band ≤ cut.F b)
    (tBound : ∀ b, HighWedge P r seedT b → cut.bond.band ≤ cut.F b)
    (commonU : StrandSlots P r g (center w) innerU) (commonV : StrandSlots P r h (center w) innerV)
    (gHeight : height P r (corner g) = 6*(k+1)) (hHeight : height P r (corner h) = 6*(k+1))
    (gBound : ∀ b, HighWedge P r g b → cut.bond.band+1 ≤ cut.F b)
    (hBound : ∀ b, HighWedge P r h b → cut.bond.band+1 ≤ cut.F b)
    (commonColored : (classColor (G := G) A B g = 1 ∨ classColor (G := G) A B g = 2) ∨
      (classColor (G := G) A B h = 1 ∨ classColor (G := G) A B h = 2))
    {e : Edge G} (old : selected P r e)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (higher : k < oldEdgeLayer P r e) :
    oldEdgeLayer P r e = k+1 ∧
      ((e ∈ cut.ab ∧ RelayNight222StrandEdgeFrom P r seedP (corner p) e) ∨
        (e ∈ cut.ca ∧ RelayNight222StrandEdgeFrom P r seedT (corner t) e) ∨
        (e ∈ cut.bt ∧ outerP (k+1) = some e) ∨ (e ∈ cut.bt ∧ outerT (k+1) = some e)) := by
  have atBand {b : Fin n} (atB : atVertex b e) : cut.F b = cut.bond.band :=
    atB.elim (fun eq => eq ▸ (cut.bond.flat e cross).1) (fun eq => eq ▸ (cut.bond.flat e cross).2)
  have exterior {s : Face G} {d : Site G} (height' : height P r (corner s) = 6*(k+1))
      (bound : ∀ b, HighWedge P r s b → cut.bond.band ≤ cut.F b)
      (origin : RelayNight222StrandEdgeFrom P r s d e) : oldEdgeLayer P r e = k+1 := by
    obtain ⟨b,atB,_,value⟩ := origin.old_floor_growth P r step old height' bound
    have zero : ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) ≤ 0 := by rw [atBand atB] at value; linarith
    have subzero : oldEdgeLayer P r e - (k+1) ≤ 0 := by exact_mod_cast zero
    omega
  have planned {s : Face G} {d : Site G} {slot : ℕ → Option (Edge G)}
      (route : StrandSlots P r s d slot) (hit : slot (oldEdgeLayer P r e) = some e)
      (height' : height P r (corner s) = 6*(k+1)) {L : ℚ}
      (bound : ∀ b, HighWedge P r s b → L ≤ cut.F b) :
      L + ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) ≤ cut.bond.band := by
    obtain ⟨q,f,b,x,move,origin,layer,_,atB,_⟩ := route.relayNight222_old_origin P r hit
    have value := origin.floor_growth P r step height'.ge bound
    have qHeight := relayNight222_wedge_layer P r move.start
    have eq : (height P r (corner q) - height P r (corner s))/6 = oldEdgeLayer P r e - (k+1) := by omega
    simpa [eq,atBand atB] using value
  have ordinaryLayer (value : cut.bond.band + ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) ≤ cut.bond.band) :
      oldEdgeLayer P r e = k+1 := by
    have zero : ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) ≤ 0 := by linarith
    have subzero : oldEdgeLayer P r e - (k+1) ≤ 0 := by exact_mod_cast zero
    omega
  rcases (relay_crossing P cut.loads cut.bond.flat e cross).mp old with ab|bc'|ca
  · rcases fromP e ab with origin|limited
    · exact ⟨exterior pHeight pBound origin,.inl ⟨ab,origin⟩⟩
    · exact (Nat.not_le_of_gt (uk ▸ higher) (limited.2 old)).elim
  · rcases (records e bc').1 old with tP|tT|iU|iV|uBase|vBase|bridge
    · have hit := tP.1.2 old
      have layer := ordinaryLayer (planned aPlan hit pHeight pBound)
      exact ⟨layer,.inr (.inr (.inl ⟨bc',layer ▸ hit⟩))⟩
    · have hit := tT.1.2 old
      have layer := ordinaryLayer (planned cPlan hit tHeight tBound)
      exact ⟨layer,.inr (.inr (.inr ⟨bc',layer ▸ hit⟩))⟩
    · linarith [planned commonU (iU.1.2 old) gHeight gBound,
        (show (0 : ℚ) ≤ ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) by positivity)]
    · linarith [planned commonV (iV.1.2 old) hHeight hBound,
        (show (0 : ℚ) ≤ ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) by positivity)]
    · have layer := selected_layer_at_black P r old uBase.1 uBase.2
      omega
    · have layer := selected_layer_at_black P r old vBase.1 vBase.2
      omega
    · have value : cut.bond.band+1 ≤ cut.F w := commonColored.elim
        (fun color => cut.common_strand_floor_value P r part ac bc cc step (commonU.route P r) color gHeight.ge gBound)
        (fun color => cut.common_strand_floor_value P r part ac bc cc step (commonV.route P r) color hHeight.ge hBound)
      have layer := bridge_old_layer P r peak old bridge.1
      cases col : P.part w
      · linarith [atBand (bridge.2.2 col old)]
      · obtain ⟨b,atB,eq⟩ := cut.white_bridge_black_value P r part ac bc cc peak col bc' old layer bridge.2.1
        linarith [atBand atB]
  · rcases fromT e ca with origin|limited
    · exact ⟨exterior tHeight tBound origin,.inr (.inl ⟨ca,origin⟩)⟩
    · exact (Nat.not_le_of_gt (vk ▸ higher) (limited.2 old)).elim

#print axioms GuardedRelayResidual.common_strand_floor_value
#print axioms GuardedRelayResidual.same_first_white_old_crossing

end HeZhang.FacialMap.Sphere.Branch222
