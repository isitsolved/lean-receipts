import HeZhangSphere.Takeover222CompleteLateShort

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private link_sides from HeZhangSphere.Split222RelayBelowCoarea
open private local_color_pair_unique from HeZhangSphere.Split222RelayAboveTerminal
open private dart_edge_at_pair_eq from HeZhangSphere.Takeover222CompleteBlackTerminal
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private selected_layer_at_black edge_has_nonroot_face from HeZhangSphere.Takeover222CompleteHighProvenance
open private strand_old_layer_lt_its_peak from HeZhangSphere.RelayNight222MiddleBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem outside_face_of_edge_at_neighbor {v w : Fin n} (vw : w ∈ G.neighbors v)
    (same : level P r v = level P r w) {e : Edge G} (old : selected P r e) (atV : atVertex v e) :
    ∃ g ∈ sides e, v ∈ g.val ∧ w ∉ g.val := by
  obtain ⟨L⟩ := link_exists (G := G) v
  obtain ⟨y,vy,atY,test⟩ := edge_at P r atV
  have yw : y ≠ w := fun eq => (test.mp old) (eq.symm ▸ same)
  obtain ⟨i,wi⟩ := L.neighbors w vw
  obtain ⟨j,yj⟩ := L.neighbors y vy
  have ij : i ≠ j := fun eq => yw (yj.symm.trans ((congrArg L.nbr eq).symm.trans wi))
  have eq := dart_edge_at_pair_eq (L.adjacent j) atV (yj.symm ▸ atY)
  have side : L.face i ∈ sides e := by
    rw [←eq,link_sides L j]
    have table : ∀ i j : Fin 3, i ≠ j → i = j+1 ∨ i = j+2 := by decide
    simpa using (table i j ij).imp (congrArg L.face) (congrArg L.face)
  exact ⟨L.face i,side,L.incident i,fun on => (neighbor_on_corner L i i).mp (wi.symm ▸ on) rfl⟩

/-- In the short late band there is at most one old crossing from
the late source and at most one at each of the two white-peak ports. -/
theorem GuardedRelayResidual.short_late_first_crossings_le_three
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (short : ShortArm P r v w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) :
    (Finset.univ.filter (fun e : Edge G => cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = cut.bond.firstLayer)).card ≤ 3 := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let c := classColor (G := G) A B
  let hit (e : Edge G) := s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k
  let port (i : ZMod 3) (e : Edge G) := e ∈ cut.bt ∧
    ∃ x, w ∈ G.neighbors x ∧ atVertex x e ∧ ∃ g ∈ sides e, x ∈ g.val ∧ w ∉ g.val ∧ c g = i
  let U := Finset.univ.filter hit
  let S := U.filter (fun e => e ∈ cut.ca)
  let X := U.filter (port 1)
  let Y := U.filter (port 2)
  have proper := classColor_proper part ac bc cc
  have root : c r = 0 := by simp [c,classColor,ra]
  have tColor : c t = 2 := (main_class_C_iff part).mpr tc
  have diff : c t ≠ c r := by rw [tColor,root]; decide
  have vw := (short_arm_floor P r short).1
  obtain ⟨q,third,touch⟩ := short
  have adj := touch_adj (List.mem_toFinset.mp q.property) touch
  have white : P.part w = true := by simp [P.cross _ _ adj,third.black]
  obtain ⟨off,noEarly⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  have shortTag {e : Edge G} (middle : e ∈ cut.bt) (eh : hit e) :
      ∃ i, (i = 1 ∨ i = 2) ∧ port i e := by
    obtain ⟨cross,old,band⟩ := eh
    obtain ⟨g,gs,gn⟩ := edge_has_nonroot_face r cross
    have contact : ∃ x, w ∈ G.neighbors x ∧ atVertex x e ∧
        ∃ g ∈ sides e, x ∈ g.val ∧ w ∉ g.val := by
      rcases (record e middle).1 old with outer|lateOuter|shared|lateShared|uCenter|vCenter|bridge
      · exact (off g gn (outer.1.1.selected_reaches_destination P r old (by omega) gs)).elim
      · have bound := startT.slot_strictly_above_floor P r proper diff none (lateOuter.1.2 old)
        omega
      · have bound := strand_old_layer_lt_its_peak P r shared.1.1 old
        omega
      · have bound := strand_old_layer_lt_its_peak P r lateShared.1.1 old
        omega
      · have bound := selected_layer_at_black P r old uCenter.1 uCenter.2
        omega
      · exact ⟨v,adj,vCenter.1,outside_face_of_edge_at_neighbor P r adj vw old vCenter.1⟩
      · obtain ⟨x,_,xw,atX,a,aOn,xa,wa⟩ := bridge.2.1 white old
        exact ⟨x,xw,atX,a,aOn,xa,wa⟩
    obtain ⟨x,xw,atX,a,aOn,xa,wa⟩ := contact
    exact ⟨c a,color_on_walk_edge P r cut.walkB middle aOn,middle,x,xw,atX,a,aOn,xa,wa,rfl⟩
  have cover : U ⊆ S ∪ (X ∪ Y) := by
    intro e eU
    have eh := (Finset.mem_filter.mp eU).2
    rcases ((relay_crossing P cut.loads cut.bond.flat e eh.1).mp eh.2.1).resolve_left
      (noEarly e eh.1 eh.2.1) with middle|fromC
    · obtain ⟨i,one|two,tag⟩ := shortTag middle eh
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨eU,one ▸ tag⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨eU,two ▸ tag⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨eU,fromC⟩)
  have sOne : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨eu,eC⟩ := Finset.mem_filter.mp he
    obtain ⟨fu,fC⟩ := Finset.mem_filter.mp hf
    have eOld := (Finset.mem_filter.mp eu).2.2
    have fOld := (Finset.mem_filter.mp fu).2.2
    exact source.onceC e eC eOld.1 f fC fOld.1 (eOld.2.trans fOld.2.symm)
  obtain ⟨L⟩ := link_exists (G := G) w
  have portOne (i : ZMod 3) : (U.filter (port i)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨eB,x,xw,atX,a,_,xa,wa,ca⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨fB,y,yw,atY,b,_,yb,wb,cb⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨j,jx⟩ := L.neighbors x (G.symmetric _ _ xw)
    obtain ⟨l,ly⟩ := L.neighbors y (G.symmetric _ _ yw)
    have cj := tip_color L c proper (jx.symm ▸ xa) wa
    have cl := tip_color L c proper (ly.symm ▸ yb) wb
    have eq := around_distinct G c proper (L.incident j) (L.incident l)
      (cj.symm.trans (ca.trans (cb.symm.trans cl)))
    have xy := jx.symm.trans ((congrArg L.nbr (L.faces eq)).trans ly)
    exact local_color_pair_unique P r c proper atX (xy.symm ▸ atY)
      (cut.walkB.edge_colors P r eB) (cut.walkB.edge_colors P r fB)
  have bnd := (Finset.card_le_card cover).trans
    ((Finset.card_union_le S (X ∪ Y)).trans (Nat.add_le_add_left (Finset.card_union_le X Y) _))
  have xOne : X.card ≤ 1 := portOne 1
  have yOne : Y.card ≤ 1 := portOne 2
  change U.card ≤ 3
  omega

#print axioms GuardedRelayResidual.short_late_first_crossings_le_three

end HeZhang.FacialMap.Sphere.Branch222
