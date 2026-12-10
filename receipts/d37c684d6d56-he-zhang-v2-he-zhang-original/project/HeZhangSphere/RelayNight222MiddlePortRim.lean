import HeZhangSphere.RelayNight222MiddleCentered
import HeZhangSphere.RelayNight222MiddleTrace
import HeZhangSphere.Takeover222CompleteOuterRise

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private strand_not_high_white from HeZhangSphere.Branch222FractionalCutTrace
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private old_regular_wedge_edge from HeZhangSphere.Takeover222CompleteOuterRise

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem white_opposite_wedge_unique {q : Face G} {b x y : Fin n}
    (wedge : HighWedge P r q b)
    (xq : x ∈ q.val) (yq : y ∈ q.val) (xWhite : P.part x = true) (yWhite : P.part y = true)
    (xLow : ∀ z, Touch q.val x z → height P r (center z) < height P r (corner q))
    (yLow : ∀ z, Touch q.val y z → height P r (center z) < height P r (corner q)) : x = y := by
  have qOn := List.mem_toFinset.mp q.property
  obtain ⟨a,d,ad,ba,bd⟩ := two_neighbors qOn wedge.onFace
  have white {w : Fin n} (touch : Touch q.val b w) : P.part w = true := by
    simp [P.cross _ _ (touch_adj qOn touch),wedge.black]
  have xFar : ¬Touch q.val b x := fun on => Nat.lt_asymm wedge.high (xLow b on.symm)
  have yFar : ¬Touch q.val b y := fun on => Nat.lt_asymm wedge.high (yLow b on.symm)
  by_contra xy
  have distinct : [a,d,x,y].Nodup := by
    simp [ad,xy,show a ≠ x from fun e => xFar (e ▸ ba),show a ≠ y from fun e => yFar (e ▸ ba),
      show d ≠ x from fun e => xFar (e ▸ bd),show d ≠ y from fun e => yFar (e ▸ bd)]
  have count := packing_length [a,d,x,y] (q.val.filter P.part) distinct
    (by simp [(touch_ends ba).2,(touch_ends bd).2,white ba,white bd,xq,yq,xWhite,yWhite])
  have whites := face_whites P q
  have bound := (G.facial _ qOn).2
  simp only [List.length_cons,List.length_nil,List.length_append] at count
  omega

private theorem radial_corner_at_other_side {t : Face G} {x y : Fin n}
    (xy : y ∈ G.neighbors x) (xt : x ∈ t.val) (outside : y ∉ t.val) :
    ∀ g : Face G, x ∈ g.val → g ≠ t → y ∈ g.val := by
  obtain ⟨a,b,ab,xa,ya,xb,yb⟩ := edge_faces xy
  have ta : t ≠ a := fun e => outside (e ▸ ya)
  have tb : t ≠ b := fun e => outside (e ▸ yb)
  intro g xg gt
  rcases triangle_faces xa xb xt ab ta.symm tb.symm xg with rfl|rfl|rfl
  · exact ya
  · exact yb
  · exact (gt rfl).elim

/-- At a regular narrow wedge, every arriving strand addition is
incident to the unique white whose two rim neighbors are below the
corner. The other side of that addition has a high white. -/
theorem StrandTraceEdge.addition_at_narrow_wedge
    {q : Face G} {b x : Fin n} (regular : arity P r q = 1) (wedge : HighWedge P r q b)
    (xq : x ∈ q.val) (white : P.part x = true)
    (flank : ∀ z, Touch q.val x z → height P r (center z) < height P r (corner q))
    {dest : Site G} {e : Edge G} (trace : StrandTraceEdge P r 0 dest e)
    (new : ¬selected P r e) (qSide : q ∈ sides e) :
    atVertex x e := by
  obtain ⟨before,after,a,y,step,_,_,hit⟩ := trace
  obtain ⟨_,atY,aSide⟩ := hit.2.resolve_left (fun h => new h.1)
  have yq := endpoints_on_face atY qSide
  have af : a ∉ after.val := ((step.tips P r after).2.mpr rfl).2
  have same : q = after := by
    by_contra ne
    have aq := radial_corner_at_other_side (G.symmetric _ _ step.across) step.target af q yq ne
    have high : height P r (corner q) < height P r (center y) := by
      rw [wedge_corners P r step.start aq]
      have rad := height_of_radius P r step.target
      have rise := step.rise
      simp [phase,step.white] at rad
      omega
    have empty := regular_high_wedge_no_high_white P r regular wedge
    have on := (high_mem P r).mpr ⟨yq,step.white,high⟩
    rw [empty] at on
    exact List.not_mem_nil on
  subst q
  have eq := white_opposite_wedge_unique P r wedge xq step.target white step.white flank step.flankLow
  exact eq.symm ▸ atY

/-- Compare the entry white of a first narrow ring face with its high
black. All retained old load lies on the wedge and all added load lies
at the entry white. -/
theorem GuardedRelayResidual.first_narrow_port_rise
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t q : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {k : ℕ} (heightQ : height P r (corner q) = 6*(k+1))
    {b x : Fin n} (regular : arity P r q = 1) (wedge : HighWedge P r q b)
    (xq : x ∈ q.val) (white : P.part x = true)
    (addedAt : ∀ e, ¬selected P r e → q ∈ sides e →
      (e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) → atVertex x e) :
    cut.F b = cut.F x+1 := by
  apply occupied_rim_polar_difference P wedge.onFace xq wedge.black white _ (cut.unit q)
  intro d dOn ab bb ax bx
  let e := undirected d
  have side : q ∈ sides e := by
    have fq := (faceOf_eq G).mpr dOn
    rw [show q = faceOf G d from fq.symm,dart_sides]
    simp
  have off {z : Fin n} (l : d.val.1 ≠ z) (h : d.val.2 ≠ z) : ¬atVertex z e := by
    change ¬(src G (undirected d) = z ∨ dst G (undirected d) = z)
    unfold src dst
    rw [edge_pair]
    unfold edge
    split <;> simp [l,h]
  have bOff := off ab bb
  have xOff := off ax bx
  have new : ¬selected P r e := fun old => bOff (old_regular_wedge_edge P r heightQ regular wedge old side)
  have stayA : e ∉ cut.ab := fun on => xOff (addedAt e new side (.inl on))
  have stayB : e ∉ cut.bt := fun on => xOff (addedAt e new side (.inr (.inl on)))
  have stayC : e ∉ cut.ca := fun on => xOff (addedAt e new side (.inr (.inr on)))
  have value := cut.loads e
  unfold initial at value
  rw [height_load,if_neg new] at value
  simpa [toggle,stayA,stayB,stayC] using value

private theorem third_neighbor_low_flanks {d q : Face G} {v x : Fin n} {k : ℕ}
    (third : Third P r d v) (dHeight : height P r (corner d) = 6*k)
    (qHeight : height P r (corner q) = 6*(k+1)) (vx : x ∈ G.neighbors v) :
    ∀ y, Touch q.val x y → height P r (center y) < height P r (corner q) := by
  have white : P.part x = true := by simp [P.cross _ _ vx,third.black]
  intro y touch
  have adj := touch_adj (List.mem_toFinset.mp q.property) touch
  have black : P.part y = false := by simp [P.cross _ _ adj,white]
  obtain ⟨L⟩ := link_exists (G := G) x
  obtain ⟨a,atA⟩ := L.neighbors v (G.symmetric _ _ vx)
  obtain ⟨b,atB⟩ := L.neighbors y adj
  obtain ⟨j,ja,jb⟩ := (by decide : ∀ a b : Fin 3, ∃ j, j ≠ a ∧ j ≠ b) a b
  have vj : v ∈ (L.face j).val := atA ▸ (neighbor_on_corner L j a).mpr ja
  have yj : y ∈ (L.face j).val := atB ▸ (neighbor_on_corner L j b).mpr jb
  have hj := third.flat _ vj
  have rad := height_of_radius P r yj
  simp [phase,black] at rad
  omega

/-- A narrow wedge one layer above two crossed third saddles has
repaired black potential strictly above the bond value whenever
its entry white is incident to one of those saddle centers. -/
theorem GuardedRelayResidual.centered_port_rise
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {u v w : Fin n} {p t q : Face G}
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    {a d : Edge G} (au : atVertex u a) (dv : atVertex v d)
    (aOld : selected P r a) (dOld : selected P r d)
    (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (dCross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
    {k : ℕ} (aBand : oldEdgeLayer P r a = k) (dBand : oldEdgeLayer P r d = k)
    (heightQ : height P r (corner q) = 6*(k+1))
    {b x : Fin n} (regular : arity P r q = 1) (wedge : HighWedge P r q b)
    (xq : x ∈ q.val) (origin : x ∈ G.neighbors u ∨ x ∈ G.neighbors v) :
    cut.F b = cut.bond.band+1 := by
  obtain ⟨g,third,gHeight⟩ := mixed_centered_old_third P r first.port au aOld
  obtain ⟨h,other,hHeight⟩ := mixed_centered_old_third P r second.port dv dOld
  rw [aBand] at gHeight
  rw [dBand] at hHeight
  have uk : level P r u = k := by
    have level' := selected_layer_at_black P r aOld au third.black
    omega
  have vk : level P r v = k := by
    have level' := selected_layer_at_black P r dOld dv other.black
    omega
  have white : P.part x = true := by
    rcases origin with e|e
    · simp [P.cross _ _ e,third.black]
    · simp [P.cross _ _ e,other.black]
  have flank : ∀ z, Touch q.val x z → height P r (center z) < height P r (corner q) :=
    origin.elim (third_neighbor_low_flanks P r third gHeight heightQ)
      (third_neighbor_low_flanks P r other hHeight heightQ)
  have atX : cut.F x = cut.bond.band :=
    origin.elim (fun on => cut.centered_crossing_flattens_spokes P r part ac bc cc ra first.port au aOld aCross x on)
      (fun on => cut.centered_crossing_flattens_spokes P r part ac bc cc ra second.port dv dOld dCross x on)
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
        have above := first.fractional.1 q wq
        cases color : P.part w
        · obtain ⟨z,wz,_,sel⟩ := edge_at P r atPeak
          have lower := first.fractional.2 z wz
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
  rw [cut.first_narrow_port_rise P r heightQ regular wedge xq white addedAt,atX]

/-- The first old edge above a source saddle occurs at the narrow
wedge reached by its actual local addition. -/
theorem RelayWalk.first_outer_withdrawal_wedge_on
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {j : ZMod 3} (j0 : (0 : ZMod 3) ≠ j) {v : Fin n} (black : P.part v = false)
    {p : Face G} (tag : c p = j) {vs es}
    (walk : RelayWalk P r c 0 j r p vs es)
    (order : vs.map (relayRank P r c j) = List.range' 1 (es.length+1))
    (once : OneRemovalPerLayer P r es)
    (source : ∀ e ∈ es, RelayNight222SourceDetailed P r v p e)
    {e : Edge G} (on : e ∈ es) (old : selected P r e)
    (band : oldEdgeLayer P r e = level P r v+1) :
    ∃ (g : Face G) (b x : Fin n), height P r (corner g) = 6*(level P r v+1) ∧
      HighWedge P r g b ∧ atVertex b e ∧ x ∈ g.val ∧ x ∈ G.neighbors v ∧ g ∈ sides e := by
  obtain ⟨i,iLt,ie⟩ := List.mem_iff_getElem.mp on
  have here : es[i]? = some e := (List.getElem?_eq_getElem iLt).trans (congrArg some ie)
  obtain ⟨_,_,_,_,_,phase⟩ := source_edge_slot P r j0 walk order here
  have ob := phase.resolve_left (fun h => h.1 old)
  have full : 2*(level P r v+1) ≤ es.length := by unfold oldEdgeLayer at band; omega
  obtain ⟨port⟩ := source_layer_port P r j0 walk order (Nat.succ_pos (level P r v)) full
  have face : port.middle ∈ sides port.remove := by simp [port.remove_sides]
  have rem := selected_at_height P r port.old_edge face
  change height P r (corner port.middle) = 6*oldEdgeLayer P r port.remove at rem
  have eq := once e on old port.remove port.remove_mem port.old_edge (by
    change oldEdgeLayer P r e = oldEdgeLayer P r port.remove
    have := port.middle_height
    omega)
  have strand : StrandTraceEdge P r (6*(level P r v+1)) (corner p) e := by
    rcases source e on with bounded | localPort | onStrand
    · have eq := selected_at_height P r old (show left G e ∈ sides e by simp [sides])
      change height P r (corner (left G e)) = 6*oldEdgeLayer P r e at eq
      have le := bounded _ (show left G e ∈ sides e by simp [sides])
      omega
    · exact (localPort.1 old).elim
    · exact onStrand
  obtain ⟨g,h,b,z,move,_,there,trace⟩ := strand
  obtain ⟨_,atB,gSide⟩ := trace.2.resolve_right (fun h => h.1 old)
  have gColor : c g = j :=
    (move.same_color P r c proper).trans ((there.endpoint P r c proper).1.symm.trans tag)
  have gEq := around_distinct G c proper (side_contains gSide).1 (side_contains (eq.symm ▸ face)).1
    (gColor.trans port.middle_color.symm)
  subst g
  have near : port.middle ∈ sides port.enter := by simp [port.enter_sides]
  have below : port.below ∈ sides port.enter := by simp [port.enter_sides]
  rcases source port.enter port.enter_mem with bounded | ⟨_,white|⟨x,adj,atX⟩,_⟩ | outer
  · have le := bounded _ near
    have := port.middle_height
    omega
  · simp [black] at white
  · exact ⟨port.middle,b,x,port.middle_height,move.start,atB,endpoints_on_face atX near,adj,eq.symm ▸ face⟩
  · have le := outer.height_bound P r below
    have := port.below_height
    omega

theorem RelayWalk.first_outer_withdrawal_wedge
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {j : ZMod 3} (j0 : (0 : ZMod 3) ≠ j) {v : Fin n} (black : P.part v = false)
    {p : Face G} (tag : c p = j) {vs es}
    (walk : RelayWalk P r c 0 j r p vs es)
    (order : vs.map (relayRank P r c j) = List.range' 1 (es.length+1))
    (once : OneRemovalPerLayer P r es)
    (source : ∀ e ∈ es, RelayNight222SourceDetailed P r v p e)
    {e : Edge G} (on : e ∈ es) (old : selected P r e)
    (band : oldEdgeLayer P r e = level P r v+1) :
    ∃ (g : Face G) (b x : Fin n), height P r (corner g) = 6*(level P r v+1) ∧
      HighWedge P r g b ∧ atVertex b e ∧ x ∈ g.val ∧ x ∈ G.neighbors v := by
  obtain ⟨g,b,x,gh,wedge,atB,xg,adj,_⟩ :=
    walk.first_outer_withdrawal_wedge_on P r proper j0 black tag order once source on old band
  exact ⟨g,b,x,gh,wedge,atB,xg,adj⟩


/-- The first narrow rim entered from a crossed third saddle cannot
contribute a crossed old wedge edge at the same bond value. -/
theorem GuardedRelayResidual.centered_port_no_crossing
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {u v w : Fin n} {p t : Face G} 
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    {a d : Edge G} (au : atVertex u a) (dv : atVertex v d)
    (aOld : selected P r a) (dOld : selected P r d)
    (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (dCross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
    {k : ℕ} (aBand : oldEdgeLayer P r a = k) (dBand : oldEdgeLayer P r d = k)
    (none : saddles P r = ∅) {e : Edge G}
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    {g : Face G} {b x : Fin n} (heightG : height P r (corner g) = 6*(k+1))
    (wedge : HighWedge P r g b) (atB : atVertex b e) (xg : x ∈ g.val)
    (origin : x ∈ G.neighbors u ∨ x ∈ G.neighbors v) : False := by
  have regular : arity P r g = 1 := by
    have pos : 0 < arity P r g := by
      by_contra! zero
      have nr : g ≠ r := by intro eq; rw [eq,root_height] at heightG; omega
      exact Nat.lt_asymm wedge.high (zero_arity_centers P r nr (by omega) b wedge.onFace)
    have upper : arity P r g ≤ 1 := by
      by_contra! tooMany
      have : g ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      simp [none] at this
    omega
  have high := cut.centered_port_rise P r part ac bc cc ra first second source record au dv aOld dOld
    aCross dCross aBand dBand heightG regular wedge xg origin
  have value : cut.F b = cut.bond.band :=
    atB.elim (fun eq => eq ▸ (cut.bond.flat e cross).1) (fun eq => eq ▸ (cut.bond.flat e cross).2)
  linarith
/-- For a first cut whose old withdrawals touch the two black
third saddles, no withdrawal on either outer source walk can cross
at the next original layer. -/
theorem GuardedRelayResidual.centered_next_not_outer_source
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    {a d : Edge G} (au : atVertex u a) (dv : atVertex v d)
    (aOld : selected P r a) (dOld : selected P r d)
    (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (dCross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
    {k : ℕ} (aBand : oldEdgeLayer P r a = k) (dBand : oldEdgeLayer P r d = k)
    (none : saddles P r = ∅) {e : Edge G} (old : selected P r e)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (band : oldEdgeLayer P r e = k+1) : e ∉ cut.ab ∧ e ∉ cut.ca := by
  obtain ⟨_,thA,_⟩ := mixed_centered_old_third P r first.port au aOld
  obtain ⟨_,thC,_⟩ := mixed_centered_old_third P r second.port dv dOld
  have uk : level P r u = k := by have := selected_layer_at_black P r aOld au thA.black; omega
  have vk : level P r v = k := by have := selected_layer_at_black P r dOld dv thC.black; omega
  have proper := classColor_proper part ac bc cc
  have pColor : classColor A B p = 1 := main_class_B_iff part |>.mpr pb
  have tColor : classColor A B t = 2 := main_class_C_iff part |>.mpr tc
  have contradict {g : Face G} {b x : Fin n} (heightG : height P r (corner g) = 6*(k+1))
      (wedge : HighWedge P r g b) (atB : atVertex b e) (xg : x ∈ g.val)
      (origin : x ∈ G.neighbors u ∨ x ∈ G.neighbors v) : False :=
    cut.centered_port_no_crossing P r part ac bc cc ra first second source record au dv aOld dOld
      aCross dCross aBand dBand none cross heightG wedge atB xg origin
  constructor
  · intro on
    obtain ⟨g,b,x,h,w,bOn,xg,adj⟩ :=
      cut.walkA.first_outer_withdrawal_wedge P r proper (by decide) thA.black pColor cut.orderA
        source.onceA source.outerA on old (by rw [uk]; exact band)
    exact contradict (by rwa [uk] at h) w bOn xg (.inl adj)
  · intro on
    have ord : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
        List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
    have once : OneRemovalPerLayer P r cut.ca.reverse := by simpa [OneRemovalPerLayer] using source.onceC
    obtain ⟨g,b,x,h,w,bOn,xg,adj⟩ :=
      (cut.walkC.reverse P r).first_outer_withdrawal_wedge P r proper (by decide) thC.black tColor ord
        once (fun e on => source.outerC e (List.mem_reverse.mp on)) (List.mem_reverse.mpr on)
        old (by rw [vk]; exact band)
    exact contradict (by rwa [vk] at h) w bOn xg (.inr adj)

/-- At its first possible layer, a recorded exterior BC slot
withdraws from the narrow wedge of the original third-branch tip. -/
theorem RelayNight222OuterStart.first_third_wedge_on
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {u w : Fin n} {p : Face G} (notRoot : c p ≠ c r)
    (none : saddles P r = ∅) (black : P.part u = false)
    {slot : ℕ → Option (Edge G)} (start : RelayNight222OuterStart P r u w p slot)
    {e : Edge G} (hit : slot (level P r u+1) = some e) :
    ∃ (g : Face G) (b x : Fin n), height P r (corner g) = 6*(level P r u+1) ∧
      HighWedge P r g b ∧ atVertex b e ∧ x ∈ g.val ∧ x ∈ G.neighbors u ∧ g ∈ sides e := by
  obtain ⟨g,seed,plan⟩ := start
  cases seed with
  | @third u w p g L a d i ad ai di th xt xout arm shared =>
    have white : P.part (L.nbr d) = true := by simp [P.cross _ _ (L.adjacent d),th.black]
    have gc := (arm.endpoint P r c proper).1
    have rad := height_of_radius P r xt
    have centerH := (third_side_high P r th ((L.touches a d).mpr ad)).2
    have level' := (third_base_levels P r L a th).1
    have md := height_mod P r (corner (L.face a))
    have rem := height_mod P r (corner g)
    have above := strand_not_high_white P r arm (gc ▸ notRoot) none xt white
    simp [phase,white] at rad md rem
    have gh : height P r (corner g) = 6*(level P r u+1) := by omega
    have idx : height P r (corner g)/6 = level P r u+1 := by omega
    cases plan with
    | peak => simp at hit
    | extend mv old atB atG next =>
      simp [idx] at hit
      exact ⟨g,_,L.nbr d,gh,mv.start,hit ▸ atB,xt,L.adjacent d,hit ▸ atG⟩
  | twoThirds hh _ _ _ _ _ _ _ =>
    have white : P.part u = true := by simp [P.cross _ _ hh.across,hh.fan.1]
    simp [black] at white

theorem RelayNight222OuterStart.first_third_wedge
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {u w : Fin n} {p : Face G} (notRoot : c p ≠ c r)
    (none : saddles P r = ∅) (black : P.part u = false)
    {slot : ℕ → Option (Edge G)} (start : RelayNight222OuterStart P r u w p slot)
    {e : Edge G} (hit : slot (level P r u+1) = some e) :
    ∃ (g : Face G) (b x : Fin n), height P r (corner g) = 6*(level P r u+1) ∧
      HighWedge P r g b ∧ atVertex b e ∧ x ∈ g.val ∧ x ∈ G.neighbors u := by
  obtain ⟨g,b,x,gh,wedge,atB,xg,adj,_⟩ :=
    start.first_third_wedge_on P r proper notRoot none black hit
  exact ⟨g,b,x,gh,wedge,atB,xg,adj⟩


/-- Neither exterior BC strand crosses the first successor layer
when the centered first withdrawals already fix the bond value. -/
theorem GuardedRelayResidual.centered_next_not_outer_slot
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    {a d : Edge G} (au : atVertex u a) (dv : atVertex v d)
    (aOld : selected P r a) (dOld : selected P r d)
    (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (dCross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
    {k : ℕ} (aBand : oldEdgeLayer P r a = k) (dBand : oldEdgeLayer P r d = k)
    (none : saddles P r = ∅)
    (startP : RelayNight222OuterStart P r u w p outerP)
    (startT : RelayNight222OuterStart P r v w t outerT)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) :
    ¬(outerP (k+1) = some e ∨ outerT (k+1) = some e) := by
  obtain ⟨_,thA,_⟩ := mixed_centered_old_third P r first.port au aOld
  obtain ⟨_,thC,_⟩ := mixed_centered_old_third P r second.port dv dOld
  have uk : level P r u = k := by have := selected_layer_at_black P r aOld au thA.black; omega
  have vk : level P r v = k := by have := selected_layer_at_black P r dOld dv thC.black; omega
  have proper := classColor_proper part ac bc cc
  have rColor : classColor (G := G) A B r = 0 := by simp [classColor,ra]
  have pColor : classColor A B p = 1 := main_class_B_iff part |>.mpr pb
  have tColor : classColor A B t = 2 := main_class_C_iff part |>.mpr tc
  have pRoot : classColor A B p ≠ classColor A B r := by rw [pColor,rColor]; decide
  have tRoot : classColor A B t ≠ classColor A B r := by rw [tColor,rColor]; decide
  have contradict {g : Face G} {b x : Fin n} (heightG : height P r (corner g) = 6*(k+1))
      (wedge : HighWedge P r g b) (atB : atVertex b e) (xg : x ∈ g.val)
      (origin : x ∈ G.neighbors u ∨ x ∈ G.neighbors v) : False :=
    cut.centered_port_no_crossing P r part ac bc cc ra first second source record au dv aOld dOld
      aCross dCross aBand dBand none cross heightG wedge atB xg origin
  rintro (pHit|tHit)
  · obtain ⟨g,b,x,h,w,bOn,xg,adj⟩ :=
      startP.first_third_wedge P r proper pRoot none thA.black (by rwa [uk])
    exact contradict (by rwa [uk] at h) w bOn xg (.inl adj)
  · obtain ⟨g,b,x,h,w,bOn,xg,adj⟩ :=
      startT.first_third_wedge P r proper tRoot none thC.black (by rwa [vk])
    exact contradict (by rwa [vk] at h) w bOn xg (.inr adj)

#print axioms RelayWalk.first_outer_withdrawal_wedge
#print axioms RelayNight222OuterStart.first_third_wedge
#print axioms StrandTraceEdge.addition_at_narrow_wedge
#print axioms GuardedRelayResidual.first_narrow_port_rise
#print axioms GuardedRelayResidual.centered_port_rise
#print axioms GuardedRelayResidual.centered_next_not_outer_source
#print axioms GuardedRelayResidual.centered_next_not_outer_slot

end HeZhang.FacialMap.Sphere.Branch222
