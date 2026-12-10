import HeZhangSphere.RelayNight222MiddleSynchronization

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private white_opposite_wedge_unique third_neighbor_low_flanks from HeZhangSphere.RelayNight222MiddlePortRim
open private first_inner_wedge_of_third from HeZhangSphere.RelayNight222MiddleFirst
open private corner_lower_level from HeZhangSphere.Split222RelayBelowCoarea
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private relay_rank_at_slot from HeZhangSphere.Branch222FractionalCutGate
open private equal_third_corner_unique from HeZhangSphere.Split222RelayBetweenCentered
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Both common-third sides contribute only at the entering white
of a first narrow rim. The repaired high black gains one unit. -/
theorem GuardedRelayResidual.same_third_narrow_rim_increase
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t q g h : Face G}
    (peak : CenterPeak P r w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (third : Third P r g u) (other : Third P r h v)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (heightQ : height P r (corner q) = 6*(k+1))
    {b x : Fin n} (regular : arity P r q = 1) (wedge : HighWedge P r q b)
    (xq : x ∈ q.val) (origin : x ∈ G.neighbors u ∨ x ∈ G.neighbors v) :
    cut.F b = cut.F x+1 := by
  have gHeight := (Third.corner_height_eq_layer P r third).trans (congrArg (fun j => 6*j) uk)
  have hHeight := (Third.corner_height_eq_layer P r other).trans (congrArg (fun j => 6*j) vk)
  have white : P.part x = true := by
    rcases origin with e|e
    · simp [P.cross _ _ e,third.black]
    · simp [P.cross _ _ e,other.black]
  have flank : ∀ z, Touch q.val x z → height P r (center z) < height P r (corner q) :=
    origin.elim (third_neighbor_low_flanks P r third gHeight heightQ)
      (third_neighbor_low_flanks P r other hHeight heightQ)
  have fromLocal {l : Fin n} {d : Face G} (th : Third P r d l)
      (dh : height P r (corner d) = 6*k) {e : Edge G} (qs : q ∈ sides e)
      {y : Fin n} (on : atVertex y e) (ly : y ∈ G.neighbors l) : atVertex x e := by
    have yq := endpoints_on_face on qs
    have wh : P.part y = true := by simp [P.cross _ _ ly,th.black]
    have low := third_neighbor_low_flanks P r th dh heightQ ly
    have eq := white_opposite_wedge_unique P r wedge xq yq white wh flank low
    exact eq.symm ▸ on
  have localPort {l : Fin n} {d : Face G} (th : Third P r d l)
      (dh : height P r (corner d) = 6*k) {e : Edge G} (qs : q ∈ sides e)
      (new : ¬selected P r e) (tag : SaddleSidePort P r l w e) : atVertex x e := by
    cases tag with
    | third _ _ on adjacent _ _ _ _ _ _ _ => exact fromLocal th dh qs on adjacent
    | twoThirds _ _ _ _ _ _ white _ _ _ => simp [th.black] at white
    | selectedAtBase _ _ old _ => exact (new old).elim
  have fromSource {l : Fin n} {d p : Face G} (th : Third P r d l) (lev : level P r l = k)
      (dh : height P r (corner d) = 6*k) {e : Edge G} (qs : q ∈ sides e)
      (new : ¬selected P r e) (tag : RelayNight222SourceDetailed P r l p e) : atVertex x e := by
    rcases tag with low | ⟨_,white|⟨y,ly,on⟩,_⟩ | strand
    · have := low q qs
      omega
    · simp [th.black] at white
    · exact fromLocal th dh qs on ly
    · obtain ⟨a,b,z,y,step,_,rest,hit⟩ := strand
      exact StrandTraceEdge.addition_at_narrow_wedge P r regular wedge xq white flank
        ⟨a,b,z,y,step,Nat.zero_le _,rest,hit⟩ new qs
  have addedAt (e : Edge G) (new : ¬selected P r e) (qs : q ∈ sides e)
      (on : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) : atVertex x e := by
    rcases on with fromA|fromB|fromC
    · exact fromSource third uk gHeight qs new (source.outerA _ fromA)
    · rcases (record e fromB).2 with ⟨_,saddlePort|outer|shared⟩ | ⟨_,saddlePort|outer|shared⟩ | bridge
      · exact localPort third gHeight qs new saddlePort
      · exact outer.addition_at_narrow_wedge P r regular wedge xq white flank new qs
      · exact shared.addition_at_narrow_wedge P r regular wedge xq white flank new qs
      · exact localPort other hHeight qs new saddlePort
      · exact outer.addition_at_narrow_wedge P r regular wedge xq white flank new qs
      · exact shared.addition_at_narrow_wedge P r regular wedge xq white flank new qs
      · have atPeak := bridge.2 new
        have wq := endpoints_on_face atPeak qs
        have above := peak.1 q wq
        cases color : P.part w
        · obtain ⟨z,wz,_,sel⟩ := edge_at P r atPeak
          have lower := peak.2 z wz
          have gap := centroid_gap r wz color
          have wm := height_mod P r (center w)
          have zm := height_mod P r (center z)
          have zw : P.part z = true := by simp [P.cross _ _ wz,color]
          simp [phase,color,zw] at wm zm
          exact (new (sel.mpr (by unfold level; omega))).elim
        · have high := (high_mem P r).mpr ⟨wq,color,above⟩
          rw [regular_high_wedge_no_high_white P r regular wedge] at high
          exact (List.not_mem_nil high).elim
    · exact fromSource other vk hHeight qs new (source.outerC _ fromC)
  exact cut.first_narrow_port_rise P r heightQ regular wedge xq white addedAt

/-- Once both common-third entrances are at least at the cut value,
a successor-layer old withdrawal cannot cross the omission bond. -/
theorem GuardedRelayResidual.same_third_no_next_crossing_from_anchors
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {u v w : Fin n} {p t q' s' : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startP : RelayNight222OuterStart P r u w p outerP)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (sharedStarts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (thA : Third P r q' u) (thC : Third P r s' v)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (anchorU : ∀ x ∈ G.neighbors u, level P r x = k → cut.bond.band ≤ cut.F x)
    (anchorV : ∀ x ∈ G.neighbors v, level P r x = k → cut.bond.band ≤ cut.F x)
    (none : saddles P r = ∅) {e : Edge G} (old : selected P r e)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (band : oldEdgeLayer P r e = k+1) : False := by
  classical
  obtain ⟨q,s,qColor,sColor,startU,startV⟩ := sharedStarts
  have atBand {x : Fin n} (on : atVertex x e) : cut.F x = cut.bond.band :=
    on.elim (fun eq => eq ▸ (cut.bond.flat e cross).1) (fun eq => eq ▸ (cut.bond.flat e cross).2)
  have riseAt {g : Face G} {b x : Fin n}
      (height' : height P r (corner g) = 6*(k+1)) (wedge : HighWedge P r g b)
      (xg : x ∈ g.val) (origin : x ∈ G.neighbors u ∨ x ∈ G.neighbors v) :
      cut.bond.band < cut.F b := by
    have regular : arity P r g = 1 := by
      have pos : 0 < arity P r g := by
        by_contra! zero
        have nr : g ≠ r := by intro eq; rw [eq,root_height] at height'; omega
        exact Nat.lt_asymm wedge.high (zero_arity_centers P r nr (by omega) b wedge.onFace)
      have upper : arity P r g ≤ 1 := by
        by_contra! large
        have member : g ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
        simp [none] at member
      omega
    have bound (z : Fin n) (adj : x ∈ G.neighbors z) (black : P.part z = false)
        (zk : level P r z = k) : level P r x = k := by
      have lower := corner_lower_level P r xg (show 6*k < height P r (corner g) by omega)
      rcases level_step r adj black with eq|eq <;> omega
    have low : cut.bond.band ≤ cut.F x := origin.elim
      (fun on => anchorU x on (bound u on thA.black uk)) (fun on => anchorV x on (bound v on thC.black vk))
    have rise := cut.same_third_narrow_rim_increase P r first.fractional source record thA thC uk vk
      height' regular wedge xg origin
    linarith
  have portContradiction {g : Face G} {b x : Fin n}
      (height' : height P r (corner g) = 6*(k+1)) (wedge : HighWedge P r g b)
      (atB : atVertex b e) (xg : x ∈ g.val) (origin : x ∈ G.neighbors u ∨ x ∈ G.neighbors v) : False :=
    (riseAt height' wedge xg origin).ne (atBand atB).symm
  have proper := classColor_proper part ac bc cc
  have rootColor : classColor (G := G) A B r = 0 := by simp [classColor,ra]
  have pColor : classColor A B p = 1 := main_class_B_iff part |>.mpr pb
  have tColor : classColor A B t = 2 := main_class_C_iff part |>.mpr tc
  have pRoot : classColor A B p ≠ classColor A B r := by rw [pColor,rootColor]; decide
  have tRoot : classColor A B t ≠ classColor A B r := by rw [tColor,rootColor]; decide
  have offA : e ∉ cut.ab := by
    intro on
    obtain ⟨g,b,x,h,w,bOn,xg,adj⟩ :=
      cut.walkA.first_outer_withdrawal_wedge P r proper (by decide) thA.black pColor cut.orderA
        source.onceA source.outerA on old (by rwa [uk])
    exact portContradiction (by rwa [uk] at h) w bOn xg (.inl adj)
  have offC : e ∉ cut.ca := by
    intro on
    have ord : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
        List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
    have once : OneRemovalPerLayer P r cut.ca.reverse := by simpa [OneRemovalPerLayer] using source.onceC
    obtain ⟨g,b,x,h,w,bOn,xg,adj⟩ :=
      (cut.walkC.reverse P r).first_outer_withdrawal_wedge P r proper (by decide) thC.black tColor ord
        once (fun e on => source.outerC e (List.mem_reverse.mp on)) (List.mem_reverse.mpr on)
        old (by rwa [vk])
    exact portContradiction (by rwa [vk] at h) w bOn xg (.inr adj)
  have mid := (((relay_crossing P cut.loads cut.bond.flat e cross).mp old).resolve_left offA).resolve_right offC
  have offOuter : ¬(outerP (k+1) = some e ∨ outerT (k+1) = some e) := by
    rintro (pHit|tHit)
    · obtain ⟨g,b,x,h,w,bOn,xg,adj⟩ :=
        startP.first_third_wedge P r proper pRoot none thA.black (by rwa [uk])
      exact portContradiction (by rwa [uk] at h) w bOn xg (.inl adj)
    · obtain ⟨g,b,x,h,w,bOn,xg,adj⟩ :=
        startT.first_third_wedge P r proper tRoot none thC.black (by rwa [vk])
      exact portContradiction (by rwa [vk] at h) w bOn xg (.inr adj)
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
    have rise {b : Fin n} (wedge : HighWedge P r q b) : cut.bond.band < cut.F b :=
      riseAt h wedge xq (.inl adj)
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

private theorem third_absent_from_ranked_peer {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e)) (rootColor : c r = 0)
    {j : ZMod 3} (nonroot : (0 : ZMod 3) ≠ j)
    {q z : Face G} {v b : Fin n} (h : Third P r q v) (other : Third P r z b)
    (different : v ≠ b) {k : ℕ} (vk : level P r v = k)
    {vs : List (Face G)} {len : ℕ}
    (order : vs.map (relayRank P r c j) = List.range' 1 len)
    (atZ : vs[2*k]? = some z) : q ∉ vs := by
  intro on
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp on
  have rank := relay_rank_at_slot P r order atI
  have color : c q = 0 := (third_base_color P r h c proper).trans rootColor
  have heightQ := (Third.corner_height_eq_layer P r h).trans (congrArg (fun j => 6*j) vk)
  have index : i = 2*k := by
    simp [relayRank,color,heightQ,nonroot] at rank
    omega
  rw [index] at atI
  have qz := Option.some.inj (atI.symm.trans atZ)
  exact different (equal_third_corner_unique P r h (qz.symm ▸ other))

/-- A crossed source on a common third layer fixes both source
terminal values, and both first saddle rims prevent any successor
old withdrawal from crossing. -/
theorem GuardedRelayResidual.same_third_port_values_of_outer_source
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    (sq : r.val.length = 4)
    {u v w : Fin n} {p t q z : Face G} (different : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) (other : Third P r z v)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a)
    (crossA : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (bandA : oldEdgeLayer P r a = k) :
    (∀ x ∈ G.neighbors u, level P r x = k → cut.bond.band ≤ cut.F x) ∧
    (∀ x ∈ G.neighbors v, level P r x = k → cut.bond.band ≤ cut.F x) := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have rootColor : c r = 0 := by simp [c,classColor,ra]
  have orderC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
    simpa using cut.orderC
  have qOff : q ∉ cut.vc := fun on =>
    third_absent_from_ranked_peer P r proper rootColor (by decide) third other different uk orderC
      (by simpa only [vk] using source.terminalC z other) (List.mem_reverse.mpr on)
  have zOff : z ∉ cut.va := third_absent_from_ranked_peer P r proper rootColor (by decide)
    other third different.symm vk cut.orderA (by simpa only [uk] using source.terminalA q third)
  have positive : 0 < k := uk ▸ Third.has_positive_level P r third
  obtain ⟨moveA⟩ := source.movesA (k-1) (by omega)
  obtain ⟨moveC⟩ := source.movesC (k-1) (by omega)
  have agree := cut.source_whites_agree_through_first_floor P r part ac bc cc ra sq different
    source (by omega) moveA moveC
  have atBand {x : Fin n} (on : atVertex x a) : cut.F x = cut.bond.band :=
    on.elim (fun eq => eq ▸ (cut.bond.flat a crossA).1) (fun eq => eq ▸ (cut.bond.flat a crossA).2)
  have fixedA : cut.F moveA.white = cut.bond.band := by
    rcases fromSource with left|right
    · obtain ⟨on,old,layer⟩ := source_rhombus_old_layer P r (by decide) cut.walkA cut.orderA moveA
      have eq := source.onceA _ on old _ left aOld (show oldEdgeLayer P r moveA.oldEdge = oldEdgeLayer P r a by
        change oldEdgeLayer P r moveA.oldEdge = k-1+1 at layer
        omega)
      exact atBand (eq ▸ moveA.atOld)
    · obtain ⟨on,old,layer⟩ :=
        source_rhombus_old_layer P r (by decide) (cut.walkC.reverse P r) orderC moveC
      have eq := source.onceC _ (List.mem_reverse.mp on) old _ right aOld
        (show oldEdgeLayer P r moveC.oldEdge = oldEdgeLayer P r a by
          change oldEdgeLayer P r moveC.oldEdge = k-1+1 at layer
          omega)
      exact agree.trans (atBand (eq ▸ moveC.atOld))
  have fixedC := agree.symm.trans fixedA
  have terminalA (x : Fin n) (on : x ∈ q.val) : cut.bond.band ≤ cut.F x := by
    have low := cut.walkA.terminal_third_rim_minimum P r cut.binary cut.loads proper rootColor (by decide)
      (by decide) cut.walkB cut.walkC cut.simpleA cut.orderA third (source.terminalA q third)
      uk.symm moveA qOff (cut.unit q) x on
    simpa only [fixedA] using low
  have terminalC (x : Fin n) (on : x ∈ z.val) : cut.bond.band ≤ cut.F x := by
    have loads (f : Edge G) : load P cut.F f =
        load P (initial P r) f + toggle P r cut.ca.reverse f + toggle P r cut.bt.reverse f +
          toggle P r cut.ab.reverse f := by
      simpa [toggle,List.mem_reverse] using (cut.loads f).trans
        (by ring : _ = load P (initial P r) f + toggle P r cut.ca f + toggle P r cut.bt f +
          toggle P r cut.ab f)
    have low := (cut.walkC.reverse P r).terminal_third_rim_minimum P r cut.binary loads proper rootColor
      (by decide) (by decide) (cut.walkB.reverse P r) (cut.walkA.reverse P r) (by simpa using cut.simpleC)
      orderC other (source.terminalC z other) vk.symm moveC (fun hit => zOff (List.mem_reverse.mp hit)) (cut.unit z) x on
    simpa only [fixedC] using low
  exact ⟨fun x adj lev => terminalA x (Third.same_level_neighbor_on_corner P r third adj (lev.trans uk.symm)),
    fun x adj lev => terminalC x (Third.same_level_neighbor_on_corner P r other adj (lev.trans vk.symm))⟩

theorem GuardedRelayResidual.same_third_no_next_crossing_of_outer_source
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    (sq : r.val.length = 4)
    {u v w : Fin n} {p t q z : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startP : RelayNight222OuterStart P r u w p outerP)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (third : Third P r q u) (other : Third P r z v)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a)
    (crossA : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (bandA : oldEdgeLayer P r a = k)
    (none : saddles P r = ∅) {e : Edge G} (old : selected P r e)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (band : oldEdgeLayer P r e = k+1) : False := by
  obtain ⟨left,right⟩ := cut.same_third_port_values_of_outer_source P r part ac bc cc ra sq different
    source third other uk vk fromSource aOld crossA bandA
  exact cut.same_third_no_next_crossing_from_anchors P r part ac bc cc ra pb tc first source record
    startP startT starts third other uk vk left right none old cross band

#print axioms GuardedRelayResidual.same_third_narrow_rim_increase
#print axioms GuardedRelayResidual.same_third_no_next_crossing_from_anchors
#print axioms GuardedRelayResidual.same_third_port_values_of_outer_source
#print axioms GuardedRelayResidual.same_third_no_next_crossing_of_outer_source

end HeZhang.FacialMap.Sphere.Branch222
