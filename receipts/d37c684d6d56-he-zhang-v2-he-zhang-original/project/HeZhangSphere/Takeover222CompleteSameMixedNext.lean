import HeZhangSphere.Takeover222CompleteSameMixedSeeds
import HeZhangSphere.RelayNight222MiddleFloorSuccessorSeeds

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_join selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween
open private same_mixed_high_regions same_mixed_third_seed_wedge_high from HeZhangSphere.Takeover222CompleteSameMixedSeeds
open private RelayBond.crossing_endpoint_value from HeZhangSphere.Takeover222CompleteSharedTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At a same-floor black and white pair, every higher crossed removal
comes from the initial wedge of the white exterior seed. -/
theorem GuardedRelayResidual.same_mixed_high_old_on_white_seed
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q seedP h g : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (white : P.part v = true)
    (anchor : ∀ x ∈ G.neighbors u, level P r x = level P r u → cut.bond.band ≤ cut.F x)
    (pPort : MixedPortSeed P r u p w seedP)
    (fromP : ∀ e ∈ cut.ab, RelayNight222SourceOrigin P r u seedP p e)
    (fromT : ∀ e ∈ cut.ca, RelayNight222SourceOrigin P r v h t e)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (records : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (pStart : RelayNight222OuterStart P r u w p outerP)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (tPlan : StrandSlots P r h (corner t) outerT) (gPlan : StrandSlots P r g (center w) innerV)
    (hHeight : height P r (corner h) = 6*(k+1)) (gHeight : height P r (corner g) = 6*(k+1))
    (gColor : classColor A B g = 1)
    (hBound : ∀ b, HighWedge P r h b → cut.bond.band ≤ cut.F b)
    (gBound : ∀ b, HighWedge P r g b → cut.bond.band+1 ≤ cut.F b)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (above : k < oldEdgeLayer P r e) :
    oldEdgeLayer P r e = k+1 ∧ ∃ b, HighWedge P r h b ∧ atVertex b e ∧ h ∈ sides e := by
  let c := classColor (G := G) A B
  let D (x : Site G) := 6*k+4 < height P r x
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have p1 : c p = 1 := (main_class_B_iff part).mpr pb
  have notRoot : c p ≠ c r := by rw [p1,r0]; decide
  obtain ⟨_,noPT,_,noTW⟩ := same_mixed_high_regions P r part ac bc cc qa qb qc ra sq none uv pb tc
    first second uk vk white
  have step {a g : Face G} {b x z : Fin n} (mv : Inward P r a g b x)
      (higher : k < level P r b) (wedge : HighWedge P r g z) :
      cut.F z = cut.F b+1 :=
    cut.same_first_ordinary_wedge_rises P r part ac bc cc qa qb qc ra sq none pb tc first second
      source uk vk mv higher wedge
  have atBand {b : Fin n} (atB : atVertex b e) : cut.F b = cut.bond.band :=
    RelayBond.crossing_endpoint_value P r cut.bond cross atB
  have blackSeed (a : Face G) (aH : height P r (corner a) = 6*(k+1))
      (noT : ¬Via D (corner a) (corner t)) {x : Fin n} (xa : x ∈ a.val) (xu : x ∈ G.neighbors u) :
      ∀ b, HighWedge P r a b → cut.bond.band+1 ≤ cut.F b := fun b wedge =>
    same_mixed_third_seed_wedge_high P r part ac bc cc qa qb qc ra sq none pb tc first second cut source
      third uk vk anchor aH noT wedge xa xu
  have fromPort {a : Face G} (port : MixedPortSeed P r u p w a) :
      height P r (corner a) = 6*(k+1) ∧ ∀ b, HighWedge P r a b → cut.bond.band+1 ≤ cut.F b := by
    have aH : height P r (corner a) = 6*(k+1) :=
      (port.seed_height P r proper notRoot none).trans (congrArg (fun j => 6*(j+1)) uk)
    refine ⟨aH,?_⟩
    cases port with
    | @third _ _ _ _ L _ j _ _ _ _ th xOn _ path _ =>
      have toP : Via D (corner a) (corner p) := strand_above P r path (by change 6*k+4 < _; omega)
      exact blackSeed a aH (fun toT => noPT (high_join (via_symm toP) toT)) xOn (L.adjacent j)
    | twoThirds two _ _ _ _ _ _ _ =>
      have whiteU := P.cross _ _ two.across
      simp [third.black,two.fan.1] at whiteU
  have fromPlan {a : Face G} {dest : Site G} {slot : ℕ → Option (Edge G)}
      (plan : StrandSlots P r a dest slot) (hit : slot (oldEdgeLayer P r e) = some e)
      (aH : height P r (corner a) = 6*(k+1)) {L : ℚ}
      (bound : ∀ b, HighWedge P r a b → L ≤ cut.F b) :
      L + ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) ≤ cut.bond.band := by
    obtain ⟨q,f,b,x,mv,origin,lev,_,eb,_⟩ := plan.relayNight222_old_origin P r hit
    have value := origin.floor_growth P r step aH.ge bound
    have qH := relayNight222_wedge_layer P r mv.start
    have eq : (height P r (corner q) - height P r (corner a))/6 = oldEdgeLayer P r e - (k+1) := by omega
    simpa [eq,atBand eb] using value
  have toNext (value : cut.bond.band + ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) ≤ cut.bond.band) :
      oldEdgeLayer P r e = k+1 := by
    have real : ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) ≤ 0 := by linarith
    have nat : oldEdgeLayer P r e - (k+1) ≤ 0 := by exact_mod_cast real
    omega
  have impossible (value : cut.bond.band+1 + ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) ≤ cut.bond.band) :
      False := by
    linarith [show 0 ≤ ((oldEdgeLayer P r e - (k+1) : ℕ) : ℚ) by positivity]
  rcases (relay_crossing P cut.loads cut.bond.flat e cross).mp old with ab|bt|ca
  · rcases fromP e ab with origin|low
    · obtain ⟨height',bound⟩ := fromPort pPort
      obtain ⟨b,eb,_,val⟩ := origin.old_floor_growth P r step old height' bound
      rw [atBand eb] at val
      exact (impossible val).elim
    · exact (Nat.not_le_of_gt (uk.symm ▸ above) (low.2 old)).elim
  · rcases (records e bt).1 old with pTrace|tTrace|uTrace|vTrace|uBase|vBase|bridge
    · obtain ⟨a,port,plan⟩ := pStart
      obtain ⟨aH,bound⟩ := fromPort port
      exact (impossible (fromPlan plan (pTrace.1.2 old) aH bound)).elim
    · have hit := tTrace.1.2 old
      have layer := toNext (fromPlan tPlan hit hHeight hBound)
      exact ⟨layer,tPlan.old_on_successor_seed P r (layer ▸ hit) hHeight⟩
    · obtain ⟨a,f,_,_,start,_⟩ := starts
      have hit := uTrace.1.2 old
      cases start with
      | short eq _ => simp [eq] at hit
      | @third a x aH xa xu plan _ _ =>
        have height' := aH.trans (congrArg (fun j => 6*(j+1)) uk)
        have toW : Via D (corner a) (center w) :=
          strand_above P r (plan.route P r) (by change 6*k+4 < _; omega)
        have noT : ¬Via D (corner a) (corner t) := fun path => noTW (high_join (via_symm path) toW)
        exact (impossible (fromPlan plan hit height' (blackSeed a height' noT xa xu))).elim
      | twoThirds _ whiteU _ _ => simp [third.black] at whiteU
    · exact (impossible (fromPlan gPlan (vTrace.1.2 old) gHeight gBound)).elim
    · have layer := selected_layer_at_black P r old uBase.1 uBase.2
      omega
    · have layer := selected_layer_at_black P r old vBase.1 vBase.2
      omega
    · have value := cut.common_strand_floor_value P r part ac bc cc step (gPlan.route P r)
        (.inl gColor) gHeight.ge gBound
      have layer := bridge_old_layer P r first.fractional old bridge.1
      cases col : P.part w
      · linarith [atBand (bridge.2.2 col old)]
      · obtain ⟨b,eb,eq⟩ := cut.white_bridge_black_value P r part ac bc cc first.fractional col
          bt old layer bridge.2.1
        linarith [atBand eb]
  · rcases fromT e ca with origin|low
    · obtain ⟨b,eb,_,val⟩ := origin.old_floor_growth P r step old hHeight hBound
      rw [atBand eb] at val
      have layer := toNext val
      exact ⟨layer,origin.old_on_successor_seed P r old layer hHeight⟩
    · exact (Nat.not_le_of_gt (vk.symm ▸ above) (low.2 old)).elim

#print axioms GuardedRelayResidual.same_mixed_high_old_on_white_seed

end HeZhang.FacialMap.Sphere.Branch222
