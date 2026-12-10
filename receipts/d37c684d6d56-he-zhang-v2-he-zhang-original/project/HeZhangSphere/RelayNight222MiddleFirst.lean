import HeZhangSphere.RelayNight222MiddlePortRim
import HeZhangSphere.RelayNight222MiddleBetween

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem first_inner_wedge_of_third
    {v w : Fin n} {front : Face G} {slot : ℕ → Option (Edge G)}
    (start : RelayNight222InnerStart P r v w slot front) (black : P.part v = false)
    {e : Edge G} (hit : slot (level P r v+1) = some e) :
    ∃ (g : Face G) (b x : Fin n), height P r (corner g) = 6*(level P r v+1) ∧
      HighWedge P r g b ∧ atVertex b e ∧ x ∈ g.val ∧ x ∈ G.neighbors v := by
  cases start with
  | short noSlot _ => simp [noSlot] at hit
  | @third g x height' xg adj plan _ _ =>
    have idx : height P r (corner g)/6 = level P r v+1 := by omega
    cases plan with
    | blackEnd | whiteEnd => simp at hit
    | extend mv old atB atG next =>
      simp [idx] at hit
      exact ⟨g,_,x,height',mv.start,hit ▸ atB,xg,adj⟩
  | twoThirds _ white _ _ => simp [black] at white

/-- The first ring with two centered withdrawals cannot also cross the
next original ring. Both exterior branches and both common branches
use the same strict first-tip rise, including the peak bridge. -/
theorem GuardedRelayResidual.centered_first_no_next_crossing
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startP : RelayNight222OuterStart P r u w p outerP)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (sharedStarts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    {a d : Edge G} (au : atVertex u a) (dv : atVertex v d)
    (aOld : selected P r a) (dOld : selected P r d)
    (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (dCross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
    {k : ℕ} (aBand : oldEdgeLayer P r a = k) (dBand : oldEdgeLayer P r d = k)
    (none : saddles P r = ∅) {e : Edge G} (old : selected P r e)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (band : oldEdgeLayer P r e = k+1) : False := by
  classical
  obtain ⟨_,thA,_⟩ := mixed_centered_old_third P r first.port au aOld
  obtain ⟨_,thC,_⟩ := mixed_centered_old_third P r second.port dv dOld
  have uk : level P r u = k := by have := selected_layer_at_black P r aOld au thA.black; omega
  have vk : level P r v = k := by have := selected_layer_at_black P r dOld dv thC.black; omega
  obtain ⟨q,s,qColor,sColor,startU,startV⟩ := sharedStarts
  have atBand {x : Fin n} (on : atVertex x e) : cut.F x = cut.bond.band :=
    on.elim (fun eq => eq ▸ (cut.bond.flat e cross).1) (fun eq => eq ▸ (cut.bond.flat e cross).2)
  have portContradiction {g : Face G} {b x : Fin n}
      (height' : height P r (corner g) = 6*(k+1)) (wedge : HighWedge P r g b)
      (atB : atVertex b e) (xg : x ∈ g.val) (origin : x ∈ G.neighbors u ∨ x ∈ G.neighbors v) : False :=
    cut.centered_port_no_crossing P r part ac bc cc ra first second source record au dv aOld dOld
      aCross dCross aBand dBand none cross height' wedge atB xg origin
  have offSource := cut.centered_next_not_outer_source P r part ac bc cc ra pb tc first second
    source record au dv aOld dOld aCross dCross aBand dBand none old cross band
  have mid := (((relay_crossing P cut.loads cut.bond.flat e cross).mp old).resolve_left offSource.1)
    |>.resolve_right offSource.2
  have offOuter := cut.centered_next_not_outer_slot P r part ac bc cc ra pb tc first second
    source record au dv aOld dOld aCross dCross aBand dBand none startP startT cross
  rcases (record e mid).1 old with aOuter|dOuter|aInner|dInner|atU|atV|bridge
  · exact offOuter (.inl (band ▸ aOuter.1.2 old))
  · exact offOuter (.inr (band ▸ dOuter.1.2 old))
  · obtain ⟨g,b,x,h,w,atB,xg,adj⟩ := first_inner_wedge_of_third P r startU thA.black
      (by rw [uk]; exact band ▸ aInner.1.2 old)
    exact portContradiction (by rwa [uk] at h) w atB xg (.inl adj)
  · obtain ⟨g,b,x,h,w,atB,xg,adj⟩ := first_inner_wedge_of_third P r startV thC.black
      (by rw [vk]; exact band ▸ dInner.1.2 old)
    exact portContradiction (by rwa [vk] at h) w atB xg (.inr adj)
  · have := selected_layer_at_black P r old atU.1 atU.2
    omega
  · have := selected_layer_at_black P r old atV.1 atV.2
    omega
  have wLayer := (bridge_old_layer P r first.fractional old bridge.1).symm.trans band
  cases startU with
  | short _ adjacent =>
    have gap := centroid_gap r adjacent thA.black
    have high := first.fractional.2 u (G.symmetric _ _ adjacent)
    have mod := height_mod P r (center u)
    simp [phase,thA.black] at mod
    unfold level at uk wLayer
    omega
  | twoThirds _ white _ _ => simp [thA.black] at white
  | @third g x height' xg adj plan front sameLayer =>
    have eq := sameLayer (by rw [uk]; exact wLayer)
    have h : height P r (corner q) = 6*(k+1) := by rw [eq,height',uk]
    have xq : x ∈ q.val := eq.symm ▸ xg
    have reg {b : Fin n} (wedge : HighWedge P r q b) : arity P r q = 1 := by
      have pos : 0 < arity P r q := by
        by_contra! zero
        have nr : q ≠ r := by intro eq; rw [eq,root_height] at h; omega
        exact Nat.lt_asymm wedge.high (zero_arity_centers P r nr (by omega) b wedge.onFace)
      have upper : arity P r q ≤ 1 := by
        by_contra! tooMany
        have : q ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
        simp [none] at this
      omega
    have rise {b : Fin n} (wedge : HighWedge P r q b) : cut.F b = cut.bond.band+1 :=
      cut.centered_port_rise P r part ac bc cc ra first second source record au dv aOld dOld
        aCross dCross aBand dBand h (reg wedge) wedge xq (.inl adj)
    rcases front with ⟨wedge,peak⟩ | ⟨b,wedge,bw,peak⟩
    · have value := rise wedge
      have atW := bridge.2.2 wedge.black old
      linarith [atBand atW]
    · have white : P.part w = true := by simp [P.cross _ _ bw,wedge.black]
      have out := white_end_outside P r wedge bw peak
      have bLevel : level P r b = k+1 := by
        have rad := height_of_radius P r wedge.onFace
        have high := wedge.high
        simp [phase,wedge.black] at rad
        unfold level
        omega
      have value := cut.white_terminal_peak_value P r part ac bc cc peak white bw (wLayer.trans bLevel.symm)
        wedge.onFace out (.inr qColor)
      obtain ⟨z,ze,hz⟩ := cut.white_bridge_black_value P r part ac bc cc peak white mid old
        (band.trans wLayer.symm) bridge.2.1
      linarith [atBand ze,rise wedge]

#print axioms GuardedRelayResidual.centered_first_no_next_crossing

end HeZhang.FacialMap.Sphere.Branch222
