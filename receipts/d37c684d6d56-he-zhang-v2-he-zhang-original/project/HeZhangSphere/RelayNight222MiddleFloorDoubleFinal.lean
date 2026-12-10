import HeZhangSphere.RelayNight222MiddleFloorDoubleJunction

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private bounded_high_corner_shore from HeZhangSphere.RelayNight222MiddleFloorWidth
open private white_common_seed_color from HeZhangSphere.RelayNight222MiddleFloorSeedValues
open private two_face_vertices from HeZhangSphere.Takeover222CompleteUpperBounded

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Two white saddles at the first height cannot support an actual
missed bond. This includes every crossing of the successor ring. -/
theorem GuardedRelayResidual.no_same_first_two_white_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (whiteU : P.part u = true) (whiteV : P.part v = true)
    (origins : RelayNight222SourceOrigins P r (A := A) (B := B)
      u v w p t cut.va cut.vc cut.ab cut.bt cut.ca)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (records : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (outerA : RelayNight222OuterStart P r u w p outerP) (outerC : RelayNight222OuterStart P r v w t outerT)
    (innerA : RelayNight222InnerSeed P r u w innerU) (innerC : RelayNight222InnerSeed P r v w innerV) :
    False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (z : Site G) := 6*k+4 < height P r z
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have rootColor : c r = 0 := by simp [c,classColor,ra]
  have pColor : c p = 1 := main_class_B_iff part |>.mpr pb
  have tColor : c t = 2 := main_class_C_iff part |>.mpr tc
  have pNe : c p ≠ c r := by rw [pColor,rootColor]; decide
  have tNe : c t ≠ c r := by rw [tColor,rootColor]; decide
  have floor : k = min (level P r u) (level P r v) := by omega
  have wHigh : k < level P r w := uk.trans_lt
    (upper_arm_floor P r (relay_shared_floors P r first second different (uk.symm.trans_le vk.le)).1)
  have heightWhite {x : Fin n} (white : P.part x = true) (lev : k = level P r x) :
      height P r (center x) = 6*k+4 := by
    have mod := height_mod P r (center x)
    simp [phase,white] at mod
    unfold level at lev
    omega
  have uH := heightWhite whiteU uk
  have vH := heightWhite whiteV vk
  obtain ⟨_,noPT,noPW,tw⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different (uH.trans_le vH.ge) uH.le
  have noTW : ¬Via D (corner t) (center w) := fun hit => (Nat.not_lt_of_ge vH.le) (tw.mp hit)
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  obtain ⟨a,aOn,d,dOn,_,_,_,pair⟩ := cut.white_first_floor_source_pair P r first second floor
    (fun _ => whiteU) (fun _ => whiteV)
  obtain ⟨aCross,aOld,aLayer⟩ := (pair a).mpr (.inl rfl)
  obtain ⟨dCross,dOld,dLayer⟩ := (pair d).mpr (.inr rfl)
  obtain ⟨seedA,seedC,portA,portC,entryA,entryC,_,bands,fromA,fromC⟩ :=
    cut.source_ports_with_origins P r part ac bc cc ra none pb tc source origins
  have seedAH : height P r (corner seedA) = 6*(k+1) := (portA.seed_height P r proper pNe none).trans (congrArg (fun j => 6*(j+1)) uk.symm)
  have seedCH : height P r (corner seedC) = 6*(k+1) := (portC.seed_height P r proper tNe none).trans (congrArg (fun j => 6*(j+1)) vk.symm)
  obtain ⟨h,hPort,hPlan⟩ := outerA
  obtain ⟨i,iPort,iPlan⟩ := outerC
  have heq := portA.white_outer_seed_unique P r proper pNe none whiteU hPort (by rw [←uk]; exact noPW)
  have ieq := portC.white_outer_seed_unique P r proper tNe none whiteV iPort (by rw [←vk]; exact noTW)
  have planA : StrandSlots P r seedA (corner p) outerP := heq.symm ▸ hPlan
  have planC : StrandSlots P r seedC (corner t) outerT := ieq.symm ▸ iPlan
  have seedAtoP := strand_above P r (planA.route P r) (show D (corner seedA) by dsimp [D]; omega)
  have seedCtoT := strand_above P r (planC.route P r) (show D (corner seedC) by dsimp [D]; omega)
  have seedApart : ¬Via D (corner seedA) (corner seedC) :=
    fun path => noPT (high_join (via_symm seedAtoP) (high_join path seedCtoT))
  have aOpp := cut.first_source_crossing_seed P r entryA uk aOn aOld aLayer aCross
  have cOpp := cut.late_source_crossing_seed P r entryC vk dOn dOld dLayer dCross
  have uValue := (cut.white_first_source_port_value P r part ac bc cc ra sq different second source floor
    uk whiteU (.inl aOn) aOld aCross aLayer).1
  have vValue := (cut.white_second_source_port_value_at_first_floor P r part ac bc cc ra sq different
    first source floor vk whiteV (.inl aOn) aOld aCross aLayer).1
  obtain ⟨eC,eCmem,fC,eCSide,eCnew,eCat,eCout,eCin⟩ := cut.walkB.white_saddle_actual_seed_connection P r
    proper first second portA portC bands none unique uk.symm vk.symm wHigh whiteV noPT noTW
  have reversed : ∀ e ∈ cut.bt.reverse, RelayNight222MiddleBand P r v u w t p e := by
    intro e mem
    rcases bands e (List.mem_reverse.mp mem) with early|late|bridge
    · exact .inr (.inl early)
    · exact .inl late
    · exact .inr (.inr bridge)
  obtain ⟨eA,eAmem,fA,eASide,eAnew,eAat,eAout,eAin⟩ :=
    (cut.walkB.reverse P r).white_saddle_actual_seed_connection P r proper second first portC portA
      reversed none unique vk.symm uk.symm wHigh whiteU (fun path => noPT (via_symm path)) noPW
  have highSides {e : Edge G} {g f : Face G} (side : sides e = {g,f})
      {v : Fin n} (lev : k = level P r v)
      (out : D (corner g)) (inn : D (corner f)) :
      ∀ q ∈ sides e, 6*level P r v < height P r (corner q) := by
    intro q mem
    rw [side,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl <;> dsimp [D] at * <;> omega
  have aBound (b : Fin n) (wedge : HighWedge P r seedA b) : cut.bond.band ≤ cut.F b := by
    rw [cut.white_outer_seed_wedge_value P r sq different source.stopA source.stopC proper rootColor
      portA entryA whiteU (List.mem_reverse.mp eAmem) eAnew eAat
      (highSides eASide uk eAout.1 eAin.1) wedge]
    exact uValue
  have cBound (b : Fin n) (wedge : HighWedge P r seedC b) : cut.bond.band ≤ cut.F b := by
    rw [cut.white_other_outer_seed_wedge_value P r sq different source.stopC source.stopA proper rootColor
      portC entryC whiteV eCmem eCnew eCat (highSides eCSide vk eCout.1 eCin.1) wedge]
    exact vValue
  obtain ⟨g,gH,ug,gPlan⟩ := innerA whiteU
  obtain ⟨h,hH,vh,hPlan⟩ := innerC whiteV
  have gHeight : height P r (corner g) = 6*(k+1) := by omega
  have hHeight : height P r (corner h) = 6*(k+1) := by omega
  have gBound := cut.same_first_white_common_entrance_value P r part ac bc cc qa qb qc ra sq none
    pb tc first second source uk.symm vk.symm uk.symm noPW noTW first.port whiteU uValue
    ug gHeight (gPlan.route P r)
  have hBound := cut.same_first_white_common_entrance_value P r part ac bc cc qa qb qc ra sq none
    pb tc first second source uk.symm vk.symm vk.symm noPW noTW second.port whiteV vValue
    vh hHeight (hPlan.route P r)
  have gNe := white_common_seed_color P r proper portA whiteU ug gH (gPlan.route P r)
    (by rw [←uk]; exact noPW)
  have gColor : c g = 1 ∨ c g = 2 := by
    change c g ≠ c r at gNe
    rw [rootColor] at gNe
    exact (by decide : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = 2) _ gNe
  have step {a g : Face G} {b x z : Fin n} (move : Inward P r a g b x)
      (higher : k < level P r b) (wedge : HighWedge P r g z) : cut.F z = cut.F b+1 :=
    cut.same_first_ordinary_wedge_rises P r part ac bc cc qa qb qc ra sq none pb tc first second
      source uk.symm vk.symm move higher wedge
  have classify {e : Edge G} (cross : BondEdge s e) (old : selected P r e) (higher : k < oldEdgeLayer P r e) :=
    cut.same_first_white_old_crossing P r part ac bc cc first.fractional uk.symm vk.symm step
      fromA fromC records planA planC seedAH seedCH aBound cBound gPlan hPlan gHeight hHeight
      gBound hBound (.inl gColor) old cross higher
  let seeds : Finset (Face G) := {seedA,seedC}
  have locate (e : Edge G) (cross : BondEdge s e) (old : selected P r e) (band : oldEdgeLayer P r e = k+1) :
      ∃ g ∈ seeds, ∃ b, HighWedge P r g b ∧ atVertex b e ∧ g ∈ sides e := by
    rcases (classify cross old (by omega)).2 with ab|ca|middleA|middleC
    · exact ⟨seedA,by simp [seeds],ab.2.old_on_successor_seed P r old band seedAH⟩
    · exact ⟨seedC,by simp [seeds],ca.2.old_on_successor_seed P r old band seedCH⟩
    · exact ⟨seedA,by simp [seeds],planA.old_on_successor_seed P r middleA.2 seedAH⟩
    · exact ⟨seedC,by simp [seeds],planC.old_on_successor_seed P r middleC.2 seedCH⟩
  have bound (e : Edge G) (cross : BondEdge s e) :
      level P r (src G e) ≤ k+1 ∧ level P r (dst G e) ≤ k+1 := by
    obtain ⟨a,b⟩ := cut.bond.bound_of_no_old_at P r (j := k+2) (by dsimp [k]; omega)
      (fun d dc old layer => by have := (classify dc old (by omega)).1; omega) cross
    omega
  have seedsHeight (g : Face G) (mem : g ∈ seeds) : height P r (corner g) = 6*(k+1) := by
    rcases (show g = seedA ∨ g = seedC by simpa [seeds] using mem) with rfl|rfl
    · exact seedAH
    · exact seedCH
  have seedsApart (g : Face G) (gm : g ∈ seeds) (h : Face G) (hm : h ∈ seeds) (ne : g ≠ h) :
      ¬Via D (corner g) (corner h) := by
    rcases (show g = seedA ∨ g = seedC by simpa [seeds] using gm) with ga|gc <;>
      rcases (show h = seedA ∨ h = seedC by simpa [seeds] using hm) with ha|hc
    · exact (ne (ga.trans ha.symm)).elim
    · rw [ga,hc]
      exact seedApart
    · rw [gc,ha]
      exact fun path => seedApart (via_symm path)
    · exact (ne (gc.trans hc.symm)).elim
  let active := relayNight222_activeSeeds P r s (k+1) seeds
  let l := relayNight222_clearSeeds s active
  obtain ⟨cleared,impure⟩ := cut.bond.toggle_paired_successor_seeds P r none
    (H := 6*k+4) (by omega) (by dsimp [k]; omega) bound seeds seedsHeight seedsApart locate
  have lBound (e : Edge G) (cross : l (left G e) ≠ l (right G e)) :
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k := by
    have hi := cleared e cross
    omega
  have memActive {g : Face G} (on : g ∈ active) : g ∈ seeds := (Finset.mem_filter.mp on).1
  have aHeight {g : Face G} (on : g ∈ active) := seedsHeight g (memActive on)
  have activeOpp (g : Face G) (on : g ∈ active) : s g = !s r := by
    rcases (show g = seedA ∨ g = seedC by simpa [seeds] using memActive on) with rfl|rfl
    · exact aOpp
    · exact cOpp
  have rOff : r ∉ active := fun on => by have eq := aHeight on; rw [root_height] at eq; omega
  have lRoot : l r = s r := by simp [l,relayNight222_clearSeeds,rOff]
  have unchanged (g : Face G) (a : g ≠ seedA) (b : g ≠ seedC) : l g = s g := by
    have off : g ∉ active := fun on => by simpa [seeds,a,b] using memActive on
    simp [l,relayNight222_clearSeeds,off]
  have fCoffA : fC ≠ seedA := fun eq => noPW (high_join (via_symm seedAtoP) (eq ▸ eCin))
  have fCoffC : fC ≠ seedC := fun eq => noTW (high_join (via_symm seedCtoT) (eq ▸ eCin))
  have fCOpp : s fC = !s r := by
    have live := cut.added_edge_load_one P r eCnew (.inr (.inl eCmem))
    exact cut.bond.nonroot_faces_of_live_edge P r (by rw [live]; norm_num)
      (show seedC ∈ sides eC by simp [eCSide]) cOpp fC (by simp [eCSide])
  have wStrict : Strict l (!l r) w := by
    intro f wf
    have hi : D (corner f) := by
      have rad := height_of_radius P r wf
      have mod := height_mod P r (center w)
      dsimp [D]
      unfold level at wHigh
      cases col : P.part w <;> simp [phase,col] at rad mod <;> omega
    have via : Via D (corner fC) (corner f) :=
      ⟨eCin.1,eCin.2.tail ⟨Spoke.back wf,(via_symm eCin).1,hi⟩⟩
    rw [←bounded_high_corner_shore P r lBound via,unchanged fC fCoffA fCoffC,lRoot]
    exact fCOpp
  have noEar := no_full_ear_after_both_mixed_saddles P r sq different first second
    (show max (level P r u) (level P r v) ≤ k by omega)
  have cutCharge := relayNight222_clear_nonroot_rollback_charge P r active
    (fun g mem => aHeight mem) activeOpp (fun g gm x xg hi => (impure g gm x xg hi).2) noEar
  have pureAt := cut.first_saddle_no_strict_low P r part ac bc cc sq different first second source floor
  have fanSafe {f : Face G} {x : Fin n} (fan : Fan P r f x) (lev : level P r x = k)
      (e : Edge G) (on : atVertex x e) : s (left G e) = s (right G e) :=
    cut.both_white_first_fans_safe P r part ac bc cc ra sq different first second source uk vk
      whiteU whiteV (.inl aOn) aOld aCross aLayer fan lev e on
  have chargeBound := cut.first_saddle_rollback_charge P r part ac bc cc qa qb qc ra sq none
    different pb tc first second source floor pureAt fanSafe
  let S (g : Face G) := if 6*k < height P r (corner g) then l g else l r
  let R (x : Fin n) := decide (k < level P r x ∧ Strict l (!l r) x)
  obtain ⟨original,kept⟩ := lower_bond_upper_rollback P r lBound
  have width := original_cut_boundary_le_ear_history P r original (h := k+1) (by omega) le_rfl
  have agree : highShore P r S k = R := by
    funext x
    change decide (k < level P r x ∧ Strict S (!S r) x) =
      decide (k < level P r x ∧ Strict l (!l r) x)
    by_cases hi : k < level P r x
    · have equiv := kept x hi
      change Strict S (!S r) x ↔ Strict l (!l r) x at equiv
      simp [hi,equiv]
    · simp [hi]
  change (boundaryLength (G := G) (highShore P r S k) : ℤ) ≤
    -3*charge P S (!S r)+3*((fullEars P r (k+1)).card : ℤ) at width
  rw [agree,noEar,Finset.card_empty] at width
  have cLower : (-1 : ℤ) ≤ charge P S (!S r) := by rw [cutCharge]; exact chargeBound.1
  have narrow : boundaryLength (G := G) R ≤ 3 := by omega
  have flat := cut.same_first_two_white_flat_contact_after_clear P r part ac bc cc qa qb qc ra sq none
    noThree different pb tc first second source uk vk whiteU whiteV portA portC entryA entryC planA planC
    l lRoot unchanged wStrict lBound narrow
  have nonneg : 0 ≤ charge P S (!S r) := by
    rw [cutCharge]
    exact chargeBound.2 (.inr (.inr flat))
  obtain ⟨a,b,ar,br,ne⟩ := two_face_vertices r
  have outside : R a = false := by
    apply decide_eq_false
    intro yes
    exact (by decide : ∀ b : Bool, b ≠ !b) _ (yes.2 r ar)
  have lo := at_least_three_crossings (G := G) R ⟨w,decide_eq_true ⟨wHigh,wStrict⟩⟩ ⟨a,outside⟩
  omega

#print axioms GuardedRelayResidual.no_same_first_two_white_cut

end HeZhang.FacialMap.Sphere.Branch222
