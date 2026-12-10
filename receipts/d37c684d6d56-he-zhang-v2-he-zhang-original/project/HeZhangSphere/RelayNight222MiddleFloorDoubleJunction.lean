import HeZhangSphere.RelayNight222MiddleFloorDoublePorts
import HeZhangSphere.RelayNight222MiddleFloorClearCharge

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open scoped Classical
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private two_face_vertices strict_above_bounded from HeZhangSphere.Takeover222CompleteUpperBounded
open private corner_lower_level corner_upper_level from HeZhangSphere.Split222RelayBelowCoarea
open private StrandSlots.corner_height from HeZhangSphere.Takeover222CompleteOuterTerminal
open private white_source_exact_finish_contacts from HeZhangSphere.RelayNight222MiddleFloorWhiteEars
open private pair_contains_other_vertex_unique from HeZhangSphere.RelayNight222MiddleFloorWhiteDouble
open private first_strand_center_wedge from HeZhangSphere.RelayNight222MiddleSeeds
open private bounded_high_corner_shore from HeZhangSphere.RelayNight222MiddleFloorWidth
open private remaining_color from HeZhangSphere.Branch222FractionalCutAbove
open private same_black_endpoint from HeZhangSphere.Branch330MainPathSingleton

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Under the three-edge high bound, the two original retained source
contacts force a flat black vertex on the original first ring. -/
theorem GuardedRelayResidual.same_first_two_white_flat_contact_after_clear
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
    {seedA seedC : Face G}
    (portA : MixedPortSeed P r u p w seedA) (portC : MixedPortSeed P r v t w seedC)
    (entryA : RelayNight222SourcePortOnWalk P r source.baseA u seedA cut.va cut.ab)
    (entryC : RelayNight222SourcePortOnWalk P r source.baseC v seedC cut.vc.reverse cut.ca.reverse)
    {outerP outerT : ℕ → Option (Edge G)}
    (planA : StrandSlots P r seedA (corner p) outerP) (planC : StrandSlots P r seedC (corner t) outerT)
    (l : Face G → Bool) (root : l r = cut.bond.shore r)
    (unchanged : ∀ g, g ≠ seedA → g ≠ seedC → l g = cut.bond.shore g)
    (wStrict : Strict l (!l r) w)
    (bounded : ∀ e : Edge G, l (left G e) ≠ l (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer)
    (width : boundaryLength (G := G) (fun x => decide
      (cut.bond.firstLayer < level P r x ∧ Strict l (!l r) x)) ≤ 3) :
    ∃ x, P.part x = false ∧ level P r x = cut.bond.firstLayer ∧ Strict cut.bond.shore (!cut.bond.shore r) x ∧
      ∀ g, x ∈ g.val → height P r (corner g) = 6*cut.bond.firstLayer := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (z : Site G) := 6*k+4 < height P r z
  let c := classColor (G := G) A B
  let R (x : Fin n) := decide (k < level P r x ∧ Strict l (!l r) x)
  have proper := classColor_proper part ac bc cc
  have pColor : c p = 1 := main_class_B_iff part |>.mpr pb
  have tColor : c t = 2 := main_class_C_iff part |>.mpr tc
  have rColor : c r = 0 := by simp [c,classColor,ra]
  have pNe : c p ≠ c r := by rw [pColor,rColor]; decide
  have tNe : c t ≠ c r := by rw [tColor,rColor]; decide
  have floor : k = min (level P r u) (level P r v) := by omega
  have wLayer : k < level P r w := uk.trans_lt
    (upper_arm_floor P r (relay_shared_floors P r first second different (uk.symm.trans_le vk.le)).1)
  have singleton (x : Fin n) (high : k < level P r x) (strict : Strict l (!l r) x) : x = w := by
    apply Classical.byContradiction
    intro neq
    have wx : R w = true := decide_eq_true ⟨wLayer,wStrict⟩
    have xx : R x = true := decide_eq_true ⟨high,strict⟩
    obtain ⟨a,b,ar,br,ab⟩ := two_face_vertices r
    have outside {z : Fin n} (zr : z ∈ r.val) : R z = false := by
      apply decide_eq_false
      intro hit
      exact (by decide : ∀ b : Bool, b ≠ !b) _ (hit.2 r zr)
    have lo := at_least_three_crossings (G := G) R ⟨w,wx⟩ ⟨a,outside ar⟩
    exact noThree ⟨R,by change boundaryLength (G := G) R ≤ 3 at width; omega,
      ⟨x,w,xx,wx,neq⟩,⟨a,b,by simp [outside ar],by simp [outside br],ab⟩⟩
  have shallow {z : Face G} (higher : 6*k < height P r (corner z)) (opp : l z = !l r) :
      height P r (corner z) = 6*(k+1) := by
    have rem := height_mod P r (corner z)
    simp [phase] at rem
    apply Classical.byContradiction
    intro ne
    have deep : 6*(k+1) < height P r (corner z) := by omega
    obtain ⟨a,b,az,bz,ab⟩ := two_face_vertices z
    have aHi := corner_lower_level P r az deep
    have bHi := corner_lower_level P r bz deep
    have wa := singleton a (by omega) (opp ▸ strict_above_bounded P r bounded (by omega) az)
    have wb := singleton b (by omega) (opp ▸ strict_above_bounded P r bounded (by omega) bz)
    exact ab (wa.trans wb.symm)
  have core := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).1
  have highRegular (g : Face G) (gh : 6*k < height P r (corner g)) (gp : g ≠ p) (gt : g ≠ t) (opp : l g = !l r) : w ∈ g.val := by
    have gr : g ≠ r := by intro eq; rw [eq,root_height] at gh; omega
    have ar := core g gr gp gt
    have nHigh : 0 < (highs P r g false).length := by
      have cap := (caps P r g).1
      unfold arity at ar
      omega
    obtain ⟨x,xH⟩ := List.exists_mem_of_length_pos nHigh
    obtain ⟨xg,col,up⟩ := (high_mem P r).mp xH
    have rem := height_mod P r (corner g)
    simp [phase] at rem
    have kx : k < level P r x := by unfold level; omega
    exact singleton x kx (opp ▸ strict_above_bounded P r bounded kx xg) ▸ xg
  obtain ⟨qA,gA,bA,qSlot,qAH,fanA,bAp,bAg,uA,uG,gAH,outA,inA,distinctA⟩ :=
    white_source_exact_finish_contacts P r sq different source.stopA source.stopC portA entryA whiteU
  obtain ⟨qC,gC,bC,tSlot,qCH,fanC,bCt,bCg,vT,vG,gCH,outC,inC,distinctC⟩ :=
    white_source_exact_finish_contacts P r sq different.symm source.stopC source.stopA portC entryC whiteV
  have qAColor := (fan_root_color P r c proper fanA).trans rColor
  have qCColor := (fan_root_color P r c proper fanC).trans rColor
  have seedAH := portA.seed_height P r proper (by
    intro absurd
    exact (by decide : (1 : ZMod 3) ≠ 0) (pColor.symm.trans (absurd.trans rColor))) none
  have seedCH := portC.seed_height P r proper (by
    intro absurd
    exact (by decide : (2 : ZMod 3) ≠ 0) (tColor.symm.trans (absurd.trans rColor))) none
  have seedAHeight : height P r (corner seedA) = 6*(k+1) := by omega
  have seedCHeight : height P r (corner seedC) = 6*(k+1) := by omega
  have pH : 6*k < height P r (corner p) := by have := (StrandSlots.corner_height P r planA).1; omega
  have tH : 6*k < height P r (corner t) := by have := (StrandSlots.corner_height P r planC).1; omega
  have seedAColor : c seedA = 1 := (outA.endpoint P r c proper).1.symm.trans pColor
  have seedCColor : c seedC = 2 := (outC.endpoint P r c proper).1.symm.trans tColor
  have gAHeight : height P r (corner gA) = 6*(k+1) :=
    gAH.trans (congrArg (fun j => 6*(j+1)) uk.symm)
  have gCHeight : height P r (corner gC) = 6*(k+1) :=
    gCH.trans (congrArg (fun j => 6*(j+1)) vk.symm)
  have gAColor : c gA = 2 := by
    have pAt := seedAColor
    have different : c gA ≠ 1 := fun eq => by
      have same := around_distinct G c proper bAg bAp (eq.trans pAt.symm)
      exact distinctA same.symm
    have notRoot : c gA ≠ 0 := fun eq => by
      have same := around_distinct G c proper bAg fanA.2.1 (eq.trans qAColor.symm)
      have bounds : height P r (corner gA) = height P r (corner qA) :=
        congrArg (fun f => height P r (corner f)) same
      omega
    exact remaining_color _ _ _ _ (by decide) (by decide) (by decide) different notRoot
  have gCColor : c gC = 1 := by
    have tAt := seedCColor
    have different : c gC ≠ 2 := fun eq => by
      have same := around_distinct G c proper bCg bCt (eq.trans tAt.symm)
      exact distinctC same.symm
    have notRoot : c gC ≠ 0 := fun eq => by
      have same := around_distinct G c proper bCg fanC.2.1 (eq.trans qCColor.symm)
      have bounds : height P r (corner gC) = height P r (corner qC) :=
        congrArg (fun f => height P r (corner f)) same
      omega
    exact remaining_color _ _ _ _ (by decide) (by decide) (by decide) different notRoot
  have gAneC : gA ≠ gC := fun eq => (by decide : (2 : ZMod 3) ≠ 1)
    (gAColor.symm.trans ((congrArg c eq).trans gCColor))
  have sharedSide {g : Face G} (gh : height P r (corner g) = 6*(k+1))
      (arm : Strand P r g (center w)) : l g = !l r := by
    have toW := strand_above P r arm (show D (corner g) by dsimp [D]; omega)
    obtain ⟨L⟩ := link_exists (G := G) w
    have wOn := L.incident 0
    have high : D (corner (L.face 0)) := by
      have rad := height_of_radius P r wOn
      have mod := height_mod P r (center w)
      dsimp [D]
      unfold level at wLayer
      cases col : P.part w <;> simp [phase,col] at rad mod <;> omega
    have route : Via D (corner g) (corner (L.face 0)) :=
      ⟨toW.1,toW.2.tail ⟨Spoke.back wOn,(via_symm toW).1,high⟩⟩
    exact (bounded_high_corner_shore P r bounded route).trans (wStrict _ wOn)
  obtain ⟨a,aOn,d,dOn,_,_,_,pair⟩ := cut.white_first_floor_source_pair P r first second floor
    (fun _ => whiteU) (fun _ => whiteV)
  obtain ⟨aCross,aOld,aLayer⟩ := (pair a).mpr (.inl rfl)
  obtain ⟨dCross,dOld,dLayer⟩ := (pair d).mpr (.inr rfl)
  have wOnA : w ∈ gA.val := by
    have gh : 6*k < height P r (corner gA) := by omega
    have neP : gA ≠ p := fun eq => (by decide : (2 : ZMod 3) ≠ 1)
      (gAColor.symm.trans ((congrArg c eq).trans pColor))
    have neT : gA ≠ t := by
      intro eq
      have tr : t ≠ r := fun eq => (by decide : (2 : ZMod 3) ≠ 0)
        (tColor.symm.trans ((congrArg c eq).trans rColor))
      have bad := (first_strand_center_wedge P r (eq ▸ inA))
      obtain ⟨x,wedge⟩ := bad
      exact Nat.lt_asymm wedge.high (zero_arity_centers P r tr second.integer x wedge.onFace)
    exact highRegular _ gh neP neT (sharedSide gAHeight inA)
  have wOnC : w ∈ gC.val := by
    have gh : 6*k < height P r (corner gC) := by omega
    have neT : gC ≠ t := fun eq => (by decide : (1 : ZMod 3) ≠ 2)
      (gCColor.symm.trans ((congrArg c eq).trans tColor))
    have neP : gC ≠ p := by
      intro eq
      have pr : p ≠ r := fun eq => (by decide : (1 : ZMod 3) ≠ 0)
        (pColor.symm.trans ((congrArg c eq).trans rColor))
      obtain ⟨x,wedge⟩ := first_strand_center_wedge P r (eq ▸ inC)
      exact Nat.lt_asymm wedge.high (zero_arity_centers P r pr first.integer x wedge.onFace)
    exact highRegular _ gh neP neT (sharedSide gCHeight inC)
  obtain ⟨qA',qC',neq,slotA,slotC,⟨x,f,xBlack,xLev,xPure,xq,xf,fh,fColor⟩,
    ⟨y,g,yBlack,yLev,yPure,yq,yg,gh,gColor⟩⟩ :=
    cut.both_white_first_live_ear_contacts_at_seed_shores P r part ac bc cc ra sq different first second source uk vk
      whiteU whiteV none
      (fun _ _ entry => cut.first_source_crossing_seed P r entry uk aOn aOld aLayer aCross)
      (fun _ _ entry => cut.late_source_crossing_seed P r entry vk dOn dOld dLayer dCross)
  have qAEq : qA' = qA := Option.some.inj (slotA.symm.trans (by simpa only [←uk] using qSlot))
  have qCEq : qC' = qC := Option.some.inj (slotC.symm.trans (by simpa only [←vk] using tSlot))
  subst qA'
  subst qC'
  have flatOrMeet {q m gOwn gPeer f : Face G} {x b : Fin n}
      (qCol : c q = 0) (fCol : c f ≠ 0) (mCol : c m ≠ 0) (diffCols : c f ≠ c m)
      (mIs : m = seedA ∨ m = seedC) (mPeer : c m = c gPeer) (ownPeer : gOwn ≠ gPeer)
      (qHeight : height P r (corner q) = 6*k)
      (ownHeight : 6*k < height P r (corner gOwn))
      (fan : Fan P r q b) (bOwn : b ∈ gOwn.val) (bm : b ∈ m.val)
      (wOwn : w ∈ gOwn.val) (wPeer : w ∈ gPeer.val)
      (xBlack : P.part x = false) (xLevel : level P r x = k)
      (pure : Strict s (!s r) x) (xq : x ∈ q.val) (xf : x ∈ f.val) (fh : height P r (corner f) = 6*k) :
      (∀ a : Face G, x ∈ a.val → height P r (corner a) = 6*k) ∨
        ∃ z, z ∈ q.val ∧ z ∈ gOwn.val ∧ z ∈ gPeer.val := by
    by_cases flat : ∀ a : Face G, x ∈ a.val → height P r (corner a) = 6*k
    · exact .inl flat
    right
    push_neg at flat
    obtain ⟨h,xh,hNE⟩ := flat
    have hh := lt_of_le_of_ne (lower_relay_corner_height_ge_layer P r xLevel xh) hNE.symm
    have hq : h ≠ q := fun eq => (Nat.ne_of_gt hh) (eq ▸ qHeight)
    have hf : h ≠ f := fun eq => (Nat.ne_of_gt hh) (eq ▸ fh)
    have hColor : c h = c m := by
      have notQ : c h ≠ 0 := fun eq => hq (around_distinct G c proper xh xq (eq.trans qCol.symm))
      have notF : c h ≠ c f := fun eq => hf (around_distinct G c proper xh xf eq)
      exact remaining_color _ _ _ _ diffCols fCol mCol notF notQ
    have hm : h ≠ m := by
      intro eq
      have qm : q ≠ m := fun eq' => mCol ((congrArg c eq').symm.trans qCol)
      have xm := eq ▸ xh
      obtain ⟨e,xE,sideE⟩ := incident_dual_edge xq xm qm
      obtain ⟨d,bD,sideD⟩ := incident_dual_edge fan.2.1 bm qm
      have bE := (sides_injective (sideD.trans sideE.symm)) ▸ bD
      have xb := same_black_endpoint xE bE xBlack fan.1
      have lo : f ≠ q := fun eq' => fCol ((congrArg c eq').trans qCol)
      have past : height P r (corner f) = height P r (corner q)+6 := fan.2.2 f (xb ▸ xf) lo
      omega
    have hPeer : h = gPeer := by
      have regular : w ∈ h.val := by
        have hOpp (hA : h ≠ seedA) (hC : h ≠ seedC) : l h = !l r :=
          (unchanged h hA hC).trans ((pure h xh).trans (congrArg Bool.not root.symm))
        rcases mIs with rfl|rfl
        · have hC : h ≠ seedC := fun eq => (by decide : (1 : ZMod 3) ≠ 2)
            (seedAColor.symm.trans (hColor.symm.trans ((congrArg c eq).trans seedCColor)))
          have opp := hOpp hm hC
          have hp : h ≠ p := by
            intro eq
            have ph := shallow pH (eq ▸ opp)
            have seedEq := (StrandSlots.corner_height P r planA).2 (seedAHeight.trans ph.symm)
            exact hm (eq.trans seedEq.symm)
          have ht : h ≠ t := fun eq => (by decide : (1 : ZMod 3) ≠ 2)
            (seedAColor.symm.trans (hColor.symm.trans ((congrArg c eq).trans tColor)))
          exact highRegular h hh hp ht opp
        · have hA : h ≠ seedA := fun eq => (by decide : (2 : ZMod 3) ≠ 1)
            (seedCColor.symm.trans (hColor.symm.trans ((congrArg c eq).trans seedAColor)))
          have opp := hOpp hA hm
          have ht : h ≠ t := by
            intro eq
            have th := shallow tH (eq ▸ opp)
            have seedEq := (StrandSlots.corner_height P r planC).2 (seedCHeight.trans th.symm)
            exact hm (eq.trans seedEq.symm)
          have hp : h ≠ p := fun eq => (by decide : (2 : ZMod 3) ≠ 1)
            (seedCColor.symm.trans (hColor.symm.trans ((congrArg c eq).trans pColor)))
          exact highRegular h hh hp ht opp
      exact around_distinct G c proper regular wPeer (hColor.trans mPeer)
    have qOwn : q ≠ gOwn := fun eq => (Nat.ne_of_gt ownHeight) (eq ▸ qHeight)
    have qPeer : q ≠ gPeer := fun eq => (Nat.ne_of_gt hh) ((eq.trans hPeer.symm) ▸ qHeight)
    obtain ⟨e,_,es⟩ := incident_dual_edge fan.2.1 bOwn qOwn
    obtain ⟨d,_,ds⟩ := incident_dual_edge wOwn wPeer ownPeer
    obtain ⟨f,_,fs⟩ := incident_dual_edge (hPeer ▸ xh) xq qPeer.symm
    apply Classical.byContradiction
    intro noMeet
    exact noThree (three_cut_of_nonfacial_triangle (adjacent_of_pair qOwn es)
      (adjacent_of_pair ownPeer ds) (adjacent_of_pair qPeer.symm fs) qOwn ownPeer qPeer.symm noMeet)
  have flatStop : ∃ z, P.part z = false ∧ level P r z = k ∧ Strict s (!s r) z ∧
      ∀ g : Face G, z ∈ g.val → height P r (corner g) = 6*k := by
    have fCol : c f = 2 := fColor
    have gCol : c g = 1 := gColor
    have fNe0 : c f ≠ 0 := by rw [fCol]; decide
    have pNe0 : c seedA ≠ 0 := by rw [seedAColor]; decide
    have fpDiff : c f ≠ c seedA := by rw [fCol,seedAColor]; decide
    rcases flatOrMeet (m := seedA) (f := f) (gOwn := gA) (gPeer := gC) qAColor fNe0 pNe0 fpDiff
      (.inl rfl) (seedAColor.trans gCColor.symm) gAneC
      (qAH.trans (congrArg (fun j => 6*j) uk.symm)) (by omega) fanA bAg bAp
      wOnA wOnC xBlack xLev xPure xq xf fh with flat|⟨a,aq,agA,agC⟩
    · exact ⟨x,xBlack,xLev,xPure,flat⟩
    have gNe0 : c g ≠ 0 := by rw [gCol]; decide
    have tNe0 : c seedC ≠ 0 := by rw [seedCColor]; decide
    have gtDiff : c g ≠ c seedC := by rw [gCol,seedCColor]; decide
    rcases flatOrMeet (m := seedC) (f := g) (gOwn := gC) (gPeer := gA) qCColor gNe0 tNe0 gtDiff
      (.inr rfl) (seedCColor.trans gAColor.symm) gAneC.symm
      (qCH.trans (congrArg (fun j => 6*j) vk.symm)) (by omega) fanC bCg bCt
      wOnC wOnA yBlack yLev yPure yq yg gh with flat|⟨b,bq,bgC,bgA⟩
    · exact ⟨y,yBlack,yLev,yPure,flat⟩
    have ane : a ≠ w := fun eq => Nat.not_lt_of_ge ((corner_upper_level P r aq
      (qAH.trans (congrArg (fun j => 6*j) uk.symm)).le)) (eq.symm ▸ wLayer)
    have bne : b ≠ w := fun eq => Nat.not_lt_of_ge ((corner_upper_level P r bq
      (qCH.trans (congrArg (fun j => 6*j) vk.symm)).le)) (eq.symm ▸ wLayer)
    have eq := pair_contains_other_vertex_unique gAneC wOnA wOnC ane bne agA agC bgA bgC
    exact (neq (around_distinct G c proper aq (eq.symm ▸ bq) (qAColor.trans qCColor.symm))).elim
  exact flatStop

#print axioms GuardedRelayResidual.same_first_two_white_flat_contact_after_clear

end HeZhang.FacialMap.Sphere.Branch222
