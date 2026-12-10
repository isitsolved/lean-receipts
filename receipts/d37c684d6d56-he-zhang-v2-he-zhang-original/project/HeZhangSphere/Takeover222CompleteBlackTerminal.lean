import HeZhangSphere.Takeover222CompleteBlackCapLocal

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join selected_layer_at_black edge_has_nonroot_face from HeZhangSphere.Takeover222CompleteHighProvenance
open private GuardedRelayResidual.shared_slots_below_peak from HeZhangSphere.Takeover222CompleteNoSharedSpan
open private local_color_pair_unique from HeZhangSphere.Split222RelayAboveTerminal
open private white_predecessor_unique old_regular_wedge_edge from HeZhangSphere.Takeover222CompleteOuterRise
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private along_rim_vertex_removed white_neighbor_value from HeZhangSphere.Branch222FractionalCutTipValue
open private dartVal dartVal_load from HeZhangSphere.Branch600Rim
open private edge_eq_undirected from HeZhangSphere.RimDegree

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem load_edge_at_black_white {F : Fin n → ℚ} {e : Edge G} {b x : Fin n}
    (atB : atVertex b e) (atX : atVertex x e) (black : P.part b = false) (white : P.part x = true) :
    load P F e = F b-F x := by
  rcases atB with a|a <;> rcases atX with d|d
  · have bad := a.symm.trans d
    simp [bad,white] at black
  · simp [load,a,d,black]
  · simp [load,a,d,white]
  · have bad := a.symm.trans d
    simp [bad,white] at black

private theorem edge_at_dart_source_eq {x y : Fin n} (adj : y ∈ G.neighbors x) :
    atVertex x (undirected (dartOf G adj)) := dart_incident (dartOf G adj) |>.1

private theorem edge_at_dart_target_eq {x y : Fin n} (adj : y ∈ G.neighbors x) :
    atVertex y (undirected (dartOf G adj)) := dart_incident (dartOf G adj) |>.2

private theorem dart_edge_at_pair_eq {w x : Fin n} (adj : x ∈ G.neighbors w) {e : Edge G}
    (we : atVertex w e) (xe : atVertex x e) : undirected (dartOf G adj) = e := by
  have ne : w ≠ x := unequal G (dartOf G adj)
  apply edge_eq_undirected
  rcases we with u|u <;> rcases xe with v|v
  · exact (ne (u.symm.trans v)).elim
  · exact .inl (Prod.ext u.symm v.symm)
  · exact .inr (Prod.ext u.symm v.symm)
  · exact (ne (u.symm.trans v)).elim

private theorem three_distinct_not_in_sides {e : Edge G} (a b c : Face G)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ae : a ∈ sides e) (be : b ∈ sides e) (ce : c ∈ sides e) :
    False := by
  classical
  have sub : ({a,b,c} : Finset (Face G)) ⊆ sides e := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have card := Finset.card_le_card sub
  have max := (Finset.card_insert_le (left G e) {right G e}).trans (by simp : ({right G e} : Finset (Face G)).card+1 ≤ 2)
  change (sides e).card ≤ 2 at max
  have eq : ({a,b,c} : Finset (Face G)).card = 3 := by simp [Finset.card_insert_of_not_mem,ab,ac,bc]
  omega

private theorem white_contact_unique {e : Edge G} {x z : Fin n}
    (xe : atVertex x e) (ze : atVertex z e) (white : P.part x = true) (white' : P.part z = true) :
    x = z := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have flip := P.cross _ _ adj
  rcases xe with a|a <;> rcases ze with b|b
  · exact a.symm.trans b
  · simp [a,b,white,white'] at flip
  · simp [a,b,white,white'] at flip
  · exact a.symm.trans b

private theorem edge_at_white_rim {q : Face G} {w x : Fin n} (touch : Touch q.val w x) :
    let adj := touch_adj (List.mem_toFinset.mp q.property) touch
    q ∈ sides (undirected (dartOf G adj)) := by
  let d := dartOf G (touch_adj (List.mem_toFinset.mp q.property) touch)
  change q ∈ sides (undirected d)
  rw [dart_sides]
  rcases touch with lr|rl
  · exact Finset.mem_insert.mpr (.inl ((faceOf_eq G (d := d)).mpr lr).symm)
  · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr ((faceOf_eq G (d := reverseDart G d)).mpr rl).symm))

private theorem edge_white_rim_value {F : Fin n → ℚ} {q : Face G} {w x : Fin n}
    (touch : Touch q.val w x) (black : P.part w = false)
    (one : load P F (undirected (dartOf G (touch_adj (List.mem_toFinset.mp q.property) touch))) = 1) :
    F x = F w-1 := by
  let adj := touch_adj (List.mem_toFinset.mp q.property) touch
  have white : P.part x = true := by simp [P.cross _ _ adj,black]
  have eq := load_edge_at_black_white P (F := F) (edge_at_dart_source_eq adj) (edge_at_dart_target_eq adj) black white
  linarith

/-- The black shared cap admits no bounded matched omission. The two
actual incoming whites are cut vertices, while the two exterior black
neighbors of the bridge's white vertex would have the same mate. -/
theorem GuardedRelayResidual.no_bounded_black_terminal_at
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    {H : ℕ} (pastU : height P r (center u) ≤ H) (pastV : height P r (center v) ≤ H)
    (near : H < 6*cut.bond.firstLayer)
    (above : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (terminal : height P r (center w) = 6*(cut.bond.firstLayer+1)+2)
    (neighbors : ∀ x ∈ G.neighbors w, level P r x = cut.bond.firstLayer)
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner g) (center w))
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (z : Site G) := H < height P r z
  let high (z : Site G) := 6*k+4 < height P r z
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have black : P.part w = false := by
    have mod := height_mod P r (center w)
    cases color : P.part w <;> simp [phase,color,terminal] at mod ⊢
  have wLevel : level P r w = k+1 := by unfold level; omega
  have wHigh : high (center w) := by dsimp [high]; omega
  have wedge {g : Face G} (wg : w ∈ g.val) :=
    black_cap_wedge P r first.fractional black wLevel neighbors wg
  obtain ⟨regularAt,uniquePeak⟩ := mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second
  have regular {g : Face G} (wg : w ∈ g.val) : arity P r g = 1 := by
    have gr : g ≠ r := by
      intro eq
      have h := (wedge wg).1
      rw [eq,root_height] at h
      omega
    have no {a : Face G} (zero : arity P r a = 0) (eq : g = a) : False :=
      Nat.lt_asymm (wedge wg).2.high (zero_arity_centers P r gr (eq.symm ▸ zero) w wg)
    exact regularAt g gr (no first.integer) (no second.integer)
  have localLow {g : Face G} (wg : w ∈ g.val) {x : Fin n} (xg : x ∈ g.val) (notW : x ≠ w) :
      height P r (center x) ≤ 6*k+4 := by
    have below := regular_wedge_only_high P r (wedge wg).2 (regular wg) x xg notW
    have rad := height_of_radius P r xg
    have gh := (wedge wg).1
    cases col : P.part x <;> simp [phase,col] at rad <;> omega
  obtain ⟨_,_,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv pastU pastV
  have highU : height P r (center u) ≤ 6*k+4 := by omega
  have highV : height P r (center v) ≤ 6*k+4 := by omega
  obtain ⟨cover,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv highU highV
  have lower {x y : Site G} (path : Via high x y) : Via D x y := by
    have weaken (z : Site G) (hz : high z) : D z := by dsimp [high,D] at *; omega
    exact ⟨weaken _ path.1,path.2.mono (fun _ _ step => ⟨step.1,weaken _ step.2.1,weaken _ step.2.2⟩)⟩
  have rises (g : Face G) (gHigh : 6*k < height P r (corner g)) (route : Via D (corner g) (center w)) :
      Via high (corner g) (center w) := by
    have md := height_mod P r (corner g)
    simp [phase] at md
    have hp : high (corner g) := by dsimp [high]; omega
    rcases cover _ hp with toP|toT|toW
    · exact (pw (high_join (via_symm (lower toP)) route)).elim
    · exact (tw (high_join (via_symm (lower toT)) route)).elim
    · exact toW
  have belongsToStar (g : Face G) (gHigh : 6*k < height P r (corner g)) (gn : s g = !s r) :
      w ∈ g.val :=
    black_cap_high_faces P r black neighbors
      (fun _ wg _ xg xw => localLow wg xg xw) (rises g gHigh (component g gn))
  have ears : fullEars P r k = ∅ := by
    have h := no_full_ear_after_both_mixed_saddles P r sq uv first second (k := k-1) (by omega)
    rwa [show k-1+1 = k by omega] at h
  have pureLevel {x : Fin n} (pure : Strict s (!s r) x) : k ≤ level P r x :=
    cut.bond.nonroot_strict_level_of_no_ear P r ears pure
  obtain ⟨L⟩ := link_exists (G := G) w
  have anchorHeight : high (corner (L.face 0)) := by
    have h := (wedge (L.incident 0)).1
    dsimp [high]
    omega
  have anchor : Via high (corner (L.face 0)) (center w) :=
    ⟨anchorHeight,.single ⟨.out (L.incident 0),anchorHeight,wHigh⟩⟩
  obtain ⟨aSide,whiteHigh⟩ := cut.bond.bounded_component_white_supply_at P r cut.unit ears near bounded component
    (fun x _ lev peak _ => by rw [uniquePeak x peak,wLevel] at lev; omega) anchor rises
  have wPure : Strict s (!s r) w := by
    let mask (x : Fin n) := if level P r x ≤ k then 0 else 1
    have cutBound : BoundaryAt s mask 0 := fun e cross => ⟨if_pos (bounded e cross).1,if_pos (bounded e cross).2⟩
    have strict := strict_off_level cutBound (x := w) (by simp [mask,wLevel]) (L.incident 0)
    exact aSide ▸ strict
  have whiteOnStar (x : Fin n) (white : P.part x = true) (pure : Strict s (!s r) x) :
      level P r x = k ∧ ∃ g : Face G, x ∈ g.val ∧ w ∈ g.val := by
    have xw : x ≠ w := fun h => by simp [h,black] at white
    have low := pureLevel pure
    obtain ⟨S⟩ := link_exists (G := G) x
    have atK : level P r x = k := by
      by_cases same : level P r x = k
      · exact same
      exfalso
      have more : k < level P r x := by omega
      have pre := lower_relay_corner_height_ge_layer P r (rfl : level P r x = level P r x) (S.incident 0)
      have wg := belongsToStar _ (by omega) (pure _ (S.incident 0))
      have xh := localLow wg (S.incident 0) xw
      unfold level at more
      omega
    obtain ⟨g,xg,hg,gn⟩ := whiteHigh x white atK ⟨_,S.incident 0,pure _ (S.incident 0)⟩
    exact ⟨atK,g,xg,belongsToStar g hg gn⟩
  have liveNew {e : Edge G} (new : ¬selected P r e) (on : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca)
      {g : Face G} (gs : g ∈ sides e) (gn : s g = !s r) :
      ∃ (a q : Face G) (b z : Fin n), Inward P r a q b z ∧ atVertex z e ∧
        q ∈ sides e ∧ w ∈ q.val ∧ e ∈ cut.bt := by
    have pos := cut.added_edge_load_one P r new on
    have live : 0 < load P cut.F e := by rw [pos]; norm_num
    have sides := cut.bond.nonroot_faces_of_live_edge P r live gs gn
    have strict := cut.bond.live_edge_has_strict_endpoint P r live gs gn
    have eq : level P r (src G e) = level P r (dst G e) := Classical.not_not.mp new
    have srcHigh : k ≤ level P r (src G e) :=
      strict.elim pureLevel (fun hh => eq.symm ▸ pureLevel hh)
    obtain ⟨a,g,b,z,mv,_,atZ,gSide,gh,used⟩ := cut.black_cap_new_route P r part ac bc cc qa qb qc
      ra sq none pb tc first second uv record pastU pastV (by omega) above component black new sides srcHigh on
    exact ⟨a,g,b,z,mv,atZ,gSide,belongsToStar g (by omega) (sides g gSide),used⟩
  obtain ⟨seedP,seedT,_,_,caps⟩ := record.caps.sourced
  obtain ⟨slotP,slotT,slotU,slotV,_,_,q,t',qt,cq,ct,armU,armV,edges⟩ := caps.traced
  have classify {e : Edge G} (cross : s (left G e) ≠ s (right G e)) (old : selected P r e)
      (pre : oldEdgeLayer P r e < level P r w) :=
    GuardedRelayResidual.shared_slots_below_peak P r part ac bc cc qa qb qc ra sq none pb tc first second uv
      cut (fun e he => (edges e he).1) pastU pastV (by omega) component cross old pre
  have view {e : Edge G} (h : s (tail P e) ≠ s (head P e)) : s (left G e) ≠ s (right G e) := by
    cases col : P.part (src G e) <;> simpa [tail,head,col,ne_comm] using h
  obtain ⟨e,et,eh,eo,el,_⟩ := cut.bond.firstCrossings true
  obtain ⟨f,ft,fh,fo,fl,_⟩ := cut.bond.firstCrossings false
  change oldEdgeLayer P r e = k at el
  change oldEdgeLayer P r f = k at fl
  have eCross := view (e := e) (by simp [s,et,eh])
  have fCross := view (e := f) (by simp [s,ft,fh])
  obtain ⟨em,es⟩ := classify eCross eo (by omega)
  obtain ⟨fm,fs⟩ := classify fCross fo (by omega)
  have distinct : e ≠ f := by rintro rfl; simp [et] at ft
  have both : ∃ e f : Edge G, slotU k = some e ∧ slotV k = some f ∧
      selected P r e ∧ selected P r f ∧ oldEdgeLayer P r e = k ∧ oldEdgeLayer P r f = k ∧
      e ∈ cut.bt ∧ f ∈ cut.bt ∧ s (left G e) ≠ s (right G e) ∧ s (left G f) ≠ s (right G f) := by
    rcases es with eu|ev <;> rcases fs with fu|fv
    · have ha : slotU k = some e := el ▸ eu eo
      have hb : slotU k = some f := fl ▸ fu fo
      exact (distinct (Option.some.inj (ha.symm.trans hb))).elim
    · exact ⟨e,f,el ▸ eu eo,fl ▸ fv fo,eo,fo,el,fl,em,fm,eCross,fCross⟩
    · exact ⟨f,e,fl ▸ fu fo,el ▸ ev eo,fo,eo,fl,el,fm,em,fCross,eCross⟩
    · have ha : slotV k = some e := el ▸ ev eo
      have hb : slotV k = some f := fl ▸ fv fo
      exact (distinct (Option.some.inj (ha.symm.trans hb))).elim
  obtain ⟨i,j,islot,jslot,io,jo,il,jl,im,jm,ix,jx⟩ := both
  have incoming {slot : ℕ → Option (Edge G)} {g : Face G} {e : Edge G}
      (arm : SharedArmTerminal P r slot g w) (hit : slot k = some e)
      (old : selected P r e) (band : oldEdgeLayer P r e = k) (on : e ∈ cut.bt)
      (cross : s (left G e) ≠ s (right G e)) (col : c g ≠ c r) :
      ∃ (a : Face G) (b z : Fin n), w ∈ g.val ∧ Inward P r a g b z ∧ cut.F z = cut.bond.band ∧
        ¬Strict s (!s r) z := by
    obtain ⟨tip,wed,atW,_⟩ := arm.wedge_of_nonempty ⟨k,e,hit⟩
    have wg : w ∈ g.val := atW black ▸ wed.onFace
    have gh := (wedge wg).1
    obtain ⟨a,b,z,mv,atB,_,aSide⟩ := arm.approach k e (by omega) hit
    have vb := atB.elim (fun h => h ▸ (cut.bond.flat e cross).1) (fun h => h ▸ (cut.bond.flat e cross).2)
    have r0 : c r = 0 := by simp [c,classColor,ra]
    have ca : c a ≠ 0 := fun h => col ((mv.same_color P r c proper).symm.trans (h.trans r0.symm))
    have bcColor := (by decide : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2) _ ca
    have flat := cut.shared_center_flat P r part ac bc cc mv bcColor
    have refuse := cut.arrival_white_not_strict P r proper mv old on atB aSide cross (fun d dc do' dl =>
      (classify dc do' (by omega)).1)
    exact ⟨a,b,z,wg,mv,by linarith,refuse⟩
  obtain ⟨a,b,z,wq,mv,zBand,zNotPure⟩ := incoming armU islot io il im ix cq
  obtain ⟨a',b',z',wt,mv',zBand',zNotPure'⟩ := incoming armV jslot jo jl jm jx ct
  have sameArrival {g : Face G} {a : Face G} {b y : Fin n}
      (wg : w ∈ g.val) (move : Inward P r a g b y)
      {e : Edge G} (new : ¬selected P r e) (gs : g ∈ sides e)
      (on : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) : atVertex y e := by
    obtain ⟨a',g',b',z,mv',atZ,gSide,wg',_⟩ := liveNew new on gs (wPure g wg)
    have eq := cap_move_on_both_high_sides P r mv' atZ gSide gs ((wedge wg).1.trans (wedge wg').1.symm)
    subst g'
    exact (white_predecessor_unique P r move mv' (wedge wg).2).symm ▸ atZ
  have rise := cut.rim_rise_of_added_at_white P r (wedge wq).1 (regular wq) mv (wedge wq).2
    (fun new gs used => sameArrival wq mv new gs used)
  have wValue : cut.F w = cut.bond.band+1 := by linarith
  have oldAtW {e : Edge G} (we : atVertex w e) : selected P r e := by
    obtain ⟨x,adj,_,iff'⟩ := edge_at P r we
    exact iff'.mpr (by have := neighbors x adj; omega)
  have outerAvoidW {e : Edge G} (we : atVertex w e) : e ∉ cut.ab ∧ e ∉ cut.ca := by
    have old := oldAtW we
    have layer := selected_layer_at_black P r old we black
    have up : H < 6*oldEdgeLayer P r e := by omega
    have ls : left G e ∈ sides e := by simp [sides]
    have wl := endpoints_on_face we ls
    have toW := component _ (wPure _ wl)
    have rank : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
    exact ⟨fun ha => pw (high_join (via_symm (cut.walkA.selected_in_endpoint_component P r
      (by decide) cut.orderA ha old up ls)) toW),fun hc => tw
      (high_join (via_symm ((cut.walkC.reverse P r).selected_in_endpoint_component P r
        (by decide) rank (List.mem_reverse.mpr hc) old up ls)) toW)⟩
  have existsBridge : ∃ d ∈ cut.bt, atVertex w d := by
    apply Classical.byContradiction
    intro rejects
    have noneW (d : Edge G) (on : d ∈ cut.bt) : ¬atVertex w d := fun atW => rejects ⟨d,on,atW⟩
    obtain ⟨g,gs,gn⟩ := edge_has_nonroot_face r ix
    have atG := cut.walkB.edges_on P r c 1 2 im gs
    have gp : g ≠ p := fun eq => pw (eq ▸ component g gn)
    have gt : g ≠ t := fun eq => tw (eq ▸ component g gn)
    obtain ⟨d,dm,ds,new⟩ := cut.walkB.inner_face_new_edge P r (by decide) atG gp gt
    have newLoad := cut.added_edge_load_one P r new (.inr (.inl dm))
    obtain ⟨a,g',x,y,move,dy,ds',wg',_⟩ := liveNew new (.inr (.inl dm)) ds gn
    obtain ⟨j,l,jl,tj,tl⟩ := two_neighbors (List.mem_toFinset.mp g'.property) wg'
    let ej := undirected (dartOf G (touch_adj (List.mem_toFinset.mp g'.property) tj))
    let el := undirected (dartOf G (touch_adj (List.mem_toFinset.mp g'.property) tl))
    have jw : atVertex w ej := edge_at_dart_source_eq _
    have lw : atVertex w el := edge_at_dart_source_eq _
    have jl' : ej ≠ el := by
      intro eq
      have endJ : atVertex j ej := edge_at_dart_target_eq (touch_adj (List.mem_toFinset.mp g'.property) tj)
      have endL : atVertex l el := edge_at_dart_target_eq (touch_adj (List.mem_toFinset.mp g'.property) tl)
      have cj : P.part j = true := by
        have adj := touch_adj (List.mem_toFinset.mp g'.property) tj
        simp [P.cross _ _ adj,black]
      have cl : P.part l = true := by
        have adj := touch_adj (List.mem_toFinset.mp g'.property) tl
        simp [P.cross _ _ adj,black]
      exact jl (white_contact_unique P (eq ▸ endJ) endL cj cl)
    have positive {e : Edge G} (atW : atVertex w e) : load P cut.F e = 1 := by
      have away := outerAvoidW atW
      have formula := cut.loads e
      unfold initial at formula
      rw [height_load,if_pos (oldAtW atW)] at formula
      have awayB : e ∉ cut.bt := fun on => noneW e on atW
      simpa [toggle,away.1,away.2,awayB] using formula
    exact face_no_three_live P cut.binary (cut.unit g') (a := ej) (b := el) (d := d) jl'
      (fun eq => new (eq ▸ oldAtW jw)) (fun eq => new (eq ▸ oldAtW lw))
      (edge_at_white_rim tj) (edge_at_white_rim tl) ds' (positive jw) (positive lw) newLoad
  obtain ⟨d,dm,dw⟩ := existsBridge
  obtain ⟨x0,w0,d0,_⟩ := edge_at P r dw
  have x0White : P.part x0 = true := by simp [P.cross _ _ w0,black]
  have bridgePure : cut.F x0 = cut.bond.band+1 := by
    have formula := cut.loads d
    have away := outerAvoidW dw
    unfold initial at formula
    rw [height_load,if_pos (oldAtW dw)] at formula
    simp [toggle,toggleWeight,oldAtW dw,dm,away.1,away.2] at formula
    have val := load_edge_at_black_white P (F := cut.F) dw d0 black x0White
    linarith
  have onlyBridge {e : Edge G} (we : atVertex w e) (different : e ≠ d) : load P cut.F e = 1 := by
    have stay : e ∉ cut.bt := fun on => different (local_color_pair_unique P r c proper we dw
      (cut.walkB.edge_colors P r on) (cut.walkB.edge_colors P r dm))
    have away := outerAvoidW we
    have formula := cut.loads e
    unfold initial at formula
    rw [height_load,if_pos (oldAtW we)] at formula
    simpa [toggle,away.1,away.2,stay] using formula
  have rimNeighbor {g : Face G} {x : Fin n} (touch : Touch g.val w x) (different : x ≠ x0) :
      cut.F x = cut.bond.band := by
    let adj := touch_adj (List.mem_toFinset.mp g.property) touch
    have white : P.part x = true := by simp [P.cross _ _ adj,black]
    have eNe : undirected (dartOf G adj) ≠ d := fun eq =>
      different (white_contact_unique P (eq ▸ edge_at_dart_target_eq adj) d0 white x0White)
    have load := onlyBridge (edge_at_dart_source_eq adj) eNe
    linarith [edge_white_rim_value P touch black load]
  have portsOn (g : Face G) (wg : w ∈ g.val) (nonA : c g ≠ c r) :
      g ∈ sides d := by
    have root : c r = 0 := by simp [c,classColor,ra]
    have tags := cut.walkB.edge_colors P r dm
    obtain ⟨⟨f,fs,fc⟩,⟨h,hs,hc⟩⟩ := tags
    have col := (by decide : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2) _ (root ▸ nonA)
    rcases col with one|two
    · have eq := around_distinct G c proper wg (endpoints_on_face dw fs) (one.trans fc.symm)
      exact eq.symm ▸ fs
    · have eq := around_distinct G c proper wg (endpoints_on_face dw hs) (two.trans hc.symm)
      exact eq.symm ▸ hs
  have qSide := portsOn q wq cq
  have tSide := portsOn t' wt ct
  have q0 := endpoints_on_face d0 qSide
  have t0 := endpoints_on_face d0 tSide
  have onArm {g a : Face G} {b y x : Fin n} (wg : w ∈ g.val) (move : Inward P r a g b y)
      (yBand : cut.F y = cut.bond.band) (xg : x ∈ g.val) (white : P.part x = true) (xNe : x ≠ x0) :
      cut.F x = cut.bond.band := by
    obtain ⟨j,l,jl,tj,tl⟩ := two_neighbors (List.mem_toFinset.mp g.property) wg
    have ji : P.part j = true := by
      have jn := touch_adj (List.mem_toFinset.mp g.property) tj
      simp [P.cross _ _ jn,black]
    have li : P.part l = true := by
      have ln := touch_adj (List.mem_toFinset.mp g.property) tl
      simp [P.cross _ _ ln,black]
    have noTouch (v : Fin n) (touch : Touch g.val w v) : v ≠ y := by
      intro eq
      have hf := move.flankLow w (eq ▸ touch.symm)
      exact Nat.lt_asymm hf (wedge wg).2.high
    have casesX : x = y ∨ x = j ∨ x = l := by
      apply Classical.byContradiction
      intro failed
      have xy : x ≠ y := fun h => failed (.inl h)
      have xj : x ≠ j := fun h => failed (.inr (.inl h))
      have xl : x ≠ l := fun h => failed (.inr (.inr h))
      have pack := packing_length [x,y,j,l] (g.val.filter P.part)
        (by simp [xy,xj,xl,(noTouch j tj).symm,(noTouch l tl).symm,jl])
        (by simp [xg,white,move.target,move.white,(touch_ends tj).2,(touch_ends tl).2,ji,li])
      have count := face_whites P g
      have len := (G.facial _ (List.mem_toFinset.mp g.property)).2
      simp only [List.length_cons,List.length_nil] at pack
      omega
    rcases casesX with rfl|rfl|rfl
    · exact yBand
    · exact rimNeighbor tj xNe
    · exact rimNeighbor tl xNe
  have onlyRootRim {g : Face G} (wg : w ∈ g.val) (rootCol : c g = c r) :
      ∀ u v, Touch g.val u v → u ≠ w → v ≠ w → cut.F u = cut.F v := by
    intro u' v' touch uOff vOff
    let d' := dartOf G (touch_adj (List.mem_toFinset.mp g.property) touch)
    let e := undirected d'
    have gs : g ∈ sides e := edge_at_white_rim touch
    have off : ¬atVertex w e := by
      change ¬(src G (undirected d') = w ∨ dst G (undirected d') = w)
      unfold src dst
      rw [edge_pair]
      unfold edge
      split <;> simp [d',dartOf,uOff,vOff]
    have new : ¬selected P r e := fun old => off
      (old_regular_wedge_edge P r (wedge wg).1 (regular wg) (wedge wg).2 old gs)
    have noLive : load P cut.F e = 0 := by
      rcases cut.binary e with zero|one
      · exact zero
      have used := cut.positive_edge_used P r new (by rw [one]; norm_num)
      obtain ⟨a,g',b,z,mv,atz,side,wg',walk⟩ := liveNew new used gs (wPure _ wg)
      have eq := cap_move_on_both_high_sides P r mv atz side gs ((wedge wg).1.trans (wedge wg').1.symm)
      subst g'
      obtain ⟨⟨f,fs,fc⟩,⟨h,hs,hc⟩⟩ := cut.walkB.edge_colors P r walk
      have r0 : c r = 0 := by simp [c,classColor,ra]
      have diff (d : Face G) (hd : d ∈ sides e) (val : c d ≠ 0) : d ≠ g :=
        fun h => val (h ▸ rootCol.trans r0)
      change c f = 1 at fc
      change c h = 2 at hc
      have df := diff f fs (by rw [fc]; decide)
      have dh := diff h hs (by rw [hc]; decide)
      have fh : f ≠ h := fun h => (by decide : (1 : ZMod 3) ≠ 2) (fc.symm.trans (h ▸ hc))
      exact (three_distinct_not_in_sides f h g fh df dh fs hs gs).elim
    rw [←dartVal_load] at noLive
    change (if P.part u' then cut.F v'-cut.F u' else cut.F u'-cut.F v') = 0 at noLive
    split at noLive <;> linarith
  have pureWhiteVal (x : Fin n) (white : P.part x = true) (pure : Strict s (!s r) x)
      (xNe : x ≠ x0) : cut.F x = cut.bond.band := by
    obtain ⟨_,g,xg,wg⟩ := whiteOnStar x white pure
    by_cases eqQ : g = q
    · subst g
      exact onArm wq mv zBand xg white xNe
    by_cases eqT : g = t'
    · subst g
      exact onArm wt mv' zBand' xg white xNe
    have rootCol : c g = c r := by
      have gq := fun eq => eqQ (around_distinct G c proper wg wq eq)
      have gt := fun eq => eqT (around_distinct G c proper wg wt eq)
      exact (by decide : ∀ a b c d : ZMod 3, b ≠ c → b ≠ d → c ≠ d →
        a ≠ b → a ≠ c → a = d) _ _ _ _ qt cq ct gq gt
    obtain ⟨j,l,jl,tj,tl⟩ := two_neighbors (List.mem_toFinset.mp g.property) wg
    have jOff : j ≠ x0 := by
      intro eq
      have gs := edge_at_white_rim (eq ▸ tj)
      have dEq : undirected (dartOf G (touch_adj (List.mem_toFinset.mp g.property) (eq ▸ tj))) = d := by
        have h := dart_edge_at_pair_eq (touch_adj (List.mem_toFinset.mp g.property) (eq ▸ tj)) dw d0
        exact h
      have all : g ∈ sides d := dEq ▸ gs
      have r0 : c r = 0 := by simp [c,classColor,ra]
      obtain ⟨⟨f,fs,fc⟩,⟨h,hs,hc⟩⟩ := cut.walkB.edge_colors P r dm
      have neqA : g ≠ f := fun e => (by decide : (0 : ZMod 3) ≠ 1)
        ((rootCol.trans r0).symm.trans ((congrArg c e).trans fc))
      have neqB : g ≠ h := fun e => (by decide : (0 : ZMod 3) ≠ 2)
        ((rootCol.trans r0).symm.trans ((congrArg c e).trans hc))
      have neq : f ≠ h := fun e => (by decide : (1 : ZMod 3) ≠ 2) (fc.symm.trans (e ▸ hc))
      exact three_distinct_not_in_sides f h g neq neqA.symm neqB.symm fs hs all
    have jEq := rimNeighbor tj jOff
    have xOff : x ≠ w := fun eq => by simp [eq,black] at white
    have jw : j ≠ w := (unequal G (dartOf G (touch_adj (List.mem_toFinset.mp g.property) tj))).symm
    exact (along_rim_vertex_removed g wg (touch_ends tj).2 xg jw xOff
      (fun v => cut.F v = cut.bond.band) (fun u v tv uOff vOff => by
        change (cut.F u = cut.bond.band) ↔ (cut.F v = cut.bond.band)
        rw [onlyRootRim wg rootCol u v tv uOff vOff])).mp jEq
  obtain ⟨X⟩ := link_exists (G := G) x0
  obtain ⟨nW,wn⟩ := X.neighbors w (G.symmetric _ _ w0)
  obtain ⟨nQ,qn⟩ := X.corners q q0
  obtain ⟨nT,tn⟩ := X.corners t' t0
  have nqW : nQ ≠ nW := (neighbor_on_corner X nQ nW).mp (qn.symm ▸ wn.symm ▸ wq)
  have ntW : nT ≠ nW := (neighbor_on_corner X nT nW).mp (tn.symm ▸ wn.symm ▸ wt)
  have nqT : nQ ≠ nT := fun eq => qt (congrArg c (qn.symm.trans ((congrArg X.face eq).trans tn)))
  let y := X.nbr nT
  let y' := X.nbr nQ
  have yq : y ∈ q.val := qn ▸ (neighbor_on_corner X nQ nT).mpr nqT
  have yt : y' ∈ t'.val := tn ▸ (neighbor_on_corner X nT nQ).mpr nqT.symm
  have yw : y ≠ w := fun eq => ntW (X.nbrs (eq.trans wn.symm))
  have yw' : y' ≠ w := fun eq => nqW (X.nbrs (eq.trans wn.symm))
  have diff : y ≠ y' := fun eq => nqT (X.nbrs eq).symm
  have compulsory {y : Fin n} (adj : y ∈ G.neighbors x0) (nonW : y ≠ w)
      {g : Face G} (wg : w ∈ g.val) (yg : y ∈ g.val) : cut.bond.matching.mate y = x0 := by
    have yb : P.part y = false := by simp [P.cross _ _ adj,x0White]
    have hi := (white_neighbor_value P cut.binary x0White adj).1
    have pure : Strict s (!s r) y := (wPure _ wg) ▸
      cut.bond.strict_of_off_band P r yg (by rw [bridgePure] at hi; linarith)
    have levelY : level P r y = k := by
      have lo := pureLevel pure
      have up := localLow wg yg nonW
      unfold level at *
      omega
    let x := cut.bond.matching.mate y
    have adjX : x ∈ G.neighbors y := cut.bond.matching.adjacent y
    have pureX : Strict s (!s r) x := cut.bond.paired _ _ pure
    have whiteX : P.part x = true := by simp [P.cross _ _ adjX,yb]
    have atK := (whiteOnStar x whiteX pureX).1
    apply Classical.byContradiction
    intro xNe
    have xb := pureWhiteVal x whiteX pureX xNe
    let e := undirected (dartOf G adjX)
    have ee := load_edge_at_black_white P (F := cut.F)
      (edge_at_dart_source_eq adjX) (edge_at_dart_target_eq adjX) yb whiteX
    have newE : ¬selected P r e := by
      have eqs : level P r (src G e) = level P r (dst G e) := by
        unfold src dst e
        rw [edge_pair]
        unfold edge
        split <;> simp [dartOf,levelY,atK]
      exact fun old => old eqs
    have on := cut.positive_edge_used P r newE (by rw [ee,xb]; linarith)
    have left : left G e ∈ sides e := by simp [sides]
    have gn := pure _ (endpoints_on_face (edge_at_dart_source_eq adjX) left)
    obtain ⟨a,g',b,z'',move,onZ,side,wg',used⟩ := liveNew newE on left gn
    have zx := white_contact_unique P (edge_at_dart_target_eq adjX) onZ whiteX move.white
    have cne : c g' ≠ c r := by
      intro root
      obtain ⟨⟨f,fs,fc⟩,⟨h,hs,hc⟩⟩ := cut.walkB.edge_colors P r used
      have r0 : c r = 0 := by simp [c,classColor,ra]
      have diffF : g' ≠ f := fun h => (by decide : (0 : ZMod 3) ≠ 1)
        ((root.trans r0).symm.trans ((congrArg c h).trans fc))
      have diffH : g' ≠ h := fun eq => (by decide : (0 : ZMod 3) ≠ 2)
        ((root.trans r0).symm.trans ((congrArg c eq).trans hc))
      have fh : f ≠ h := fun eq => (by decide : (1 : ZMod 3) ≠ 2) (fc.symm.trans (eq ▸ hc))
      exact three_distinct_not_in_sides f h g' fh diffF.symm diffH.symm fs hs side
    have loc : g' = q ∨ g' = t' := by
      have values := (by decide : ∀ a b d e : ZMod 3, b ≠ d → b ≠ e → d ≠ e → a ≠ e → a = b ∨ a = d)
        (c g') (c q) (c t') (c r) qt cq ct cne
      exact values.imp (around_distinct G c proper wg' wq) (around_distinct G c proper wg' wt)
    rcases loc with eq|eq
    · subst g'
      have same := white_predecessor_unique P r move mv (wedge wq).2
      exact zNotPure (same ▸ zx ▸ pureX)
    · subst g'
      have same := white_predecessor_unique P r move mv' (wedge wt).2
      exact zNotPure' (same ▸ zx ▸ pureX)
  have mY := compulsory (X.adjacent nT) yw wq yq
  have mT := compulsory (X.adjacent nQ) yw' wt yt
  have equal := congrArg cut.bond.matching.mate (mY.trans mT.symm)
  simp only [cut.bond.matching.invol] at equal
  exact diff equal

theorem GuardedRelayResidual.no_bounded_black_terminal
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3)
    (above : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (terminal : height P r (center w) = 6*(cut.bond.firstLayer+1)+2)
    (neighbors : ∀ x ∈ G.neighbors w, level P r x = cut.bond.firstLayer)
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => 6*cut.bond.firstLayer-3 < height P r z) (corner g) (center w))
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    False := by
  exact cut.no_bounded_black_terminal_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    record pastU pastV (by omega) above terminal neighbors component bounded

#print axioms GuardedRelayResidual.no_bounded_black_terminal

end HeZhang.FacialMap.Sphere.Branch222
