import HeZhangSphere.Takeover222CompleteEarlyWhiteSeeds

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private same_black_endpoint from HeZhangSphere.Branch330MainPathSingleton
open private radial_corner_at_other_side from HeZhangSphere.RelayNight222MiddlePortRim
open private late_white_seed_white_old_crossing from HeZhangSphere.Takeover222CompleteLateWhiteDefectRim
open private old_regular_wedge_edge from HeZhangSphere.Takeover222CompleteOuterRise
open private white_late_high_face_flanks from HeZhangSphere.Takeover222CompleteLateWhiteRim
open private high_join selected_faces_joined from HeZhangSphere.Takeover222CompleteHighProvenance
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private source_rhombus_ear from HeZhangSphere.Split222RelayBelowInterior
open private relay_night_mixed_ended_ray from HeZhangSphere.RelayNight222Concavity

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem unique_shared_primal_neighbor
    {f g : Face G} (fg : f ≠ g) {x y z : Fin n} (xf : x ∈ f.val) (xg : x ∈ g.val)
    (xy : y ∈ G.neighbors x) (xz : z ∈ G.neighbors x)
    (yf : y ∈ f.val) (yg : y ∈ g.val) (zf : z ∈ f.val) (zg : z ∈ g.val) : y = z := by
  obtain ⟨L⟩ := link_exists (G := G) x
  obtain ⟨i,ifc⟩ := L.corners f xf
  obtain ⟨j,jgc⟩ := L.corners g xg
  obtain ⟨a,ay⟩ := L.neighbors y xy
  obtain ⟨b,bz⟩ := L.neighbors z xz
  have ij : i ≠ j := fun eq => fg (ifc.symm.trans (eq ▸ jgc))
  have ai : a ≠ i := ((neighbor_on_corner L i a).mp (ifc.symm ▸ ay.symm ▸ yf)).symm
  have aj : a ≠ j := ((neighbor_on_corner L j a).mp (jgc.symm ▸ ay.symm ▸ yg)).symm
  have bi : b ≠ i := ((neighbor_on_corner L i b).mp (ifc.symm ▸ bz.symm ▸ zf)).symm
  have bj : b ≠ j := ((neighbor_on_corner L j b).mp (jgc.symm ▸ bz.symm ▸ zg)).symm
  have eq : a = b := by omega
  exact ay.symm.trans (eq ▸ bz)

/-- The second black flank of the early white exterior seed has
two low corners. A high third corner there would give another
full ear in the first successor ring, in the wrong component. -/
theorem GuardedRelayResidual.early_white_successor_second_flank
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w b x : Fin n} {p t q a g h : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (atFloor : cut.bond.firstLayer = level P r u) (early : level P r u < level P r v)
    (two : TwoThirds P r q b u a) (ug : u ∈ g.val) (uh : u ∈ h.val)
    (bg : b ∈ g.val) (bh : b ∈ h.val) (gh : g ≠ h)
    (gHeight : height P r (corner g) = 6*(level P r u+1))
    (hHeight : height P r (corner h) = 6*(level P r u+1)) (hStrand : Strand P r h (corner p))
    (reg : arity P r h = 1) (wedge : HighWedge P r h x)
    {d f : Edge G} (df : d ≠ f) (hd : h ∈ sides d) (hf : h ∈ sides f)
    (both : ∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = level P r u+1 ∧
      cut.bond.shore (left G z) ≠ cut.bond.shore (right G z)) :
    ∃ (b' : Fin n) (l : Face G), b' ≠ b ∧ P.part b' = false ∧ level P r b' = cut.bond.firstLayer ∧
      b' ∈ h.val ∧ b' ∈ a.val ∧ b' ∈ l.val ∧ l ≠ h ∧ l ≠ a ∧
      height P r (corner a) = 6*cut.bond.firstLayer ∧ height P r (corner l) = 6*cut.bond.firstLayer := by
  classical
  let k := cut.bond.firstLayer
  let K := 6*level P r u+4
  let D (z : Site G) := K < height P r z
  let c := classColor (G := G) A B
  let s := cut.bond.shore
  have white : P.part u = true := by simp [P.cross _ _ two.across,two.fan.1]
  have uLow : height P r (center u) ≤ K := by
    have phi := height_mod P r (center u)
    simp [phase,white] at phi
    dsimp [K]; unfold level; omega
  have order : height P r (center u) ≤ height P r (center v) := by unfold level at early; omega
  obtain ⟨_,apart,_,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv order uLow
  have hToP : Via D (corner h) (corner p) := strand_above P r hStrand (by dsimp [D,K]; omega)
  obtain ⟨a1,a2,ane,ua1,ua2⟩ := two_neighbors (List.mem_toFinset.mp h.property) uh
  have flank : ∃ z, z ≠ b ∧ Touch h.val u z := by
    by_cases eq : a1 = b
    · exact ⟨a2,fun other => ane (eq.trans other.symm),ua2⟩
    · exact ⟨a1,eq,ua1⟩
  obtain ⟨b',bb',ub'⟩ := flank
  have b'h := (touch_ends ub').2
  have uAdj := touch_adj (List.mem_toFinset.mp h.property) ub'
  have black : P.part b' = false := by simp [P.cross _ _ uAdj,white]
  have b'Off : b' ∉ g.val := by
    intro b'g
    obtain ⟨d,db,ds⟩ := incident_dual_edge bg bh gh
    obtain ⟨e,eb,es⟩ := incident_dual_edge b'g b'h gh
    have eq := sides_injective (es.trans ds.symm)
    exact bb' (same_black_endpoint (eq ▸ eb) db black two.fan.1)
  obtain ⟨_,j,_,qH,uH⟩ := two_thirds_trace P r two
  have uk : level P r u = j := by unfold level; omega
  have aH := two.low.trans qH
  have ag : a ≠ g := fun eq => by rw [←eq,aH,uk] at gHeight; omega
  have ah : a ≠ h := fun eq => by rw [←eq,aH,uk] at hHeight; omega
  have b'a := radial_corner_at_other_side uAdj ug b'Off a two.opposite ag
  have b'low := white_late_high_face_flanks P r two rfl uh hHeight b' ub'
  have kEq : level P r b' = k := by
    have step := level_step r (G.symmetric _ _ uAdj) black
    rcases step with eq|up
    · exact eq.trans atFloor.symm
    · have hUpper : level P r b' < level P r u+1 := by
        unfold level at hHeight ⊢
        omega
      omega
  obtain ⟨y1,y2,yne,by1,by2⟩ := two_neighbors (List.mem_toFinset.mp h.property) b'h
  have rim : ∃ y, y ≠ u ∧ Touch h.val b' y := by
    by_cases eq : y1 = u
    · exact ⟨y2,fun other => yne (eq.trans other.symm),by2⟩
    · exact ⟨y1,eq,by1⟩
  obtain ⟨y,yu,byh⟩ := rim
  have yh := (touch_ends byh).2
  have bAdj := touch_adj (List.mem_toFinset.mp h.property) byh
  have whiteY : P.part y = true := by simp [P.cross _ _ bAdj,black]
  have yOff : y ∉ a.val := by
    intro ya
    exact yu (unique_shared_primal_neighbor ah.symm b'h b'a bAdj (G.symmetric _ _ uAdj) yh ya uh two.opposite)
  obtain ⟨l1,l2,ll,b'l1,yl1,b'l2,yl2⟩ := edge_faces bAdj
  have other : ∃ l, l ≠ h ∧ b' ∈ l.val ∧ y ∈ l.val := by
    by_cases eq : l1 = h
    · exact ⟨l2,fun ne => ll (eq.trans ne.symm),b'l2,yl2⟩
    · exact ⟨l1,eq,b'l1,yl1⟩
  obtain ⟨l,lh,b'l,yl⟩ := other
  have la : l ≠ a := fun eq => yOff (eq ▸ yl)
  obtain ⟨z,yz,zCross,zOld,hz⟩ := late_white_seed_white_old_crossing P r two hHeight uh yh whiteY yu
    reg wedge df hd hf both
  have xz := old_regular_wedge_edge P r hHeight reg wedge zOld hz
  have otherHigh : ∃ r' ∈ sides z, r' ≠ h := by
    rw [sides,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with hl|hr
    · exact ⟨right G z,by simp [sides],fun eq => zCross (congrArg s (hl.symm.trans eq.symm))⟩
    · exact ⟨left G z,by simp [sides],fun eq => zCross (congrArg s (eq.trans hr))⟩
  obtain ⟨m,mz,mh⟩ := otherHigh
  have ym := endpoints_on_face yz mz
  have xm := endpoints_on_face xz mz
  have xyAdj : x ∈ G.neighbors y := by
    obtain ⟨x',adj,atX',_⟩ := edge_at P r yz
    have x'Black : P.part x' = false := by simp [P.cross _ _ adj,whiteY]
    have eq := same_black_endpoint xz atX' wedge.black x'Black
    exact eq.symm ▸ adj
  have lm : l ≠ m := by
    intro eq
    have bb' : b' = x := unique_shared_primal_neighbor mh.symm yh ym
      (G.symmetric _ _ bAdj) xyAdj b'h (eq ▸ b'l) wedge.onFace xm
    exact Nat.lt_asymm wedge.high (bb' ▸ b'low)
  have mH : height P r (corner m) = 6*(level P r u+1) := by
    have a := selected_at_height P r zOld mz
    have b := selected_at_height P r zOld hz
    omega
  have zBand : oldEdgeLayer P r z = level P r u+1 := by
    have a : height P r (corner h) = 6*oldEdgeLayer P r z := selected_at_height P r zOld hz
    omega
  have mToP := high_join (selected_faces_joined P r zOld (by dsimp [K]; omega) mz hz) hToP
  have lLow : height P r (corner l) ≤ 6*k := by
    apply Nat.le_of_not_gt
    intro lHigh
    have rem := height_mod P r (corner l)
    simp [phase] at rem
    have lJ : height P r (corner l) ≥ 6*(k+1) := by omega
    have yHeight : height P r (center y) = 6*(k+1)-2 := by
      have r1 := height_of_radius P r yh
      have yLow := regular_wedge_only_high P r wedge reg y yh (fun eq => by simp [eq,wedge.black] at whiteY)
      simp [phase,whiteY] at r1
      omega
    have full : y ∈ fullEars P r (k+1) := (mem_fullEars P r).mpr ⟨whiteY,by omega,fun f yf => by
      rcases triangle_faces yh ym yl mh.symm lh.symm lm.symm yf with rfl|rfl|rfl
      · omega
      · omega
      · have rad := height_of_radius P r yl
        simp [phase,whiteY] at rad
        omega⟩
    obtain ⟨next⟩ := source.movesC k (by omega)
    obtain ⟨gC,_,gSlot,arm⟩ := source.traceC k (by omega)
    have start := Option.some.inj (next.startSlot.symm.trans gSlot)
    have hStart : height P r (corner next.start) = 6*k := start.symm ▸ arm_height P r arm
    have finish := next.arrival.unitRise
    have ear := source_rhombus_ear P r next (by omega : height P r (corner next.finish) = 6*(k+1))
    have few := relay_night_middle_full_ears_le_one P r sq (relay_night_mixed_ended_ray P r first)
      (show level P r u ≤ k by exact atFloor.symm.le)
    have eq := Finset.card_le_one.mp few y full next.white ear
    let walk := cut.walkC.reverse P r
    have ord : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
      simpa using cut.orderC
    obtain ⟨on,old,layer⟩ := source_rhombus_old_layer P r (by decide) walk ord next
    have toT {f : Face G} (nf : f ∈ sides next.oldEdge) : Via D (corner f) (corner t) :=
      walk.selected_in_endpoint_component P r (by decide) ord on old (by dsimp [D,K]; omega) nf
    have forbidden {f : Face G} (nf : f ∈ sides next.oldEdge) : f = l := by
      have yf := eq.symm ▸ endpoints_on_face next.atOld nf
      have dest := toT nf
      rcases triangle_faces yh ym yl mh.symm lh.symm lm.symm yf with rfl|rfl|rfl
      · exact (apart (high_join (via_symm hToP) dest)).elim
      · exact (apart (high_join (via_symm mToP) dest)).elim
      · rfl
    have lEq := forbidden (show left G next.oldEdge ∈ sides next.oldEdge by simp [sides])
    have rEq := forbidden (show right G next.oldEdge ∈ sides next.oldEdge by simp [sides])
    exact (classColor_proper part ac bc cc next.oldEdge) (congrArg c (lEq.trans rEq.symm))
  have lHeight : height P r (corner l) = 6*k := by
    have low := lower_relay_corner_height_ge_layer P r kEq b'l
    omega
  exact ⟨b',l,bb',black,kEq,b'h,b'a,b'l,lh,la,by omega,lHeight⟩

#print axioms GuardedRelayResidual.early_white_successor_second_flank

end HeZhang.FacialMap.Sphere.Branch222
