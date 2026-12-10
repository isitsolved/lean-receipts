import HeZhangSphere.RelayNight222MiddleFloorWhiteEars

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private no_bounded_large_high no_deep_integer_bounded_bond strict_above_bounded
  from HeZhangSphere.Takeover222CompleteUpperBounded
open private StrandSlots.corner_height from HeZhangSphere.Takeover222CompleteOuterTerminal
open private bounded_high_corner_shore from HeZhangSphere.RelayNight222MiddleFloorWidth
open private bounded_white_first_common_side from HeZhangSphere.RelayNight222MiddleFloorWhiteBounded
open private white_source_exact_finish_contacts from HeZhangSphere.RelayNight222MiddleFloorWhiteEars
open private first_strand_center_wedge from HeZhangSphere.RelayNight222MiddleSeeds
open private corner_upper_level from HeZhangSphere.Split222RelayBelowCoarea
open private same_black_endpoint from HeZhangSphere.Branch330MainPathSingleton
open private remaining_color from HeZhangSphere.Branch222FractionalCutAbove

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem pair_contains_other_vertex_unique
    {a b : Face G} (different : a ≠ b) {x : Fin n} (xa : x ∈ a.val) (xb : x ∈ b.val)
    {y z : Fin n} (yx : y ≠ x) (zx : z ≠ x)
    (ya : y ∈ a.val) (yb : y ∈ b.val) (za : z ∈ a.val) (zb : z ∈ b.val) : y = z := by
  obtain ⟨e,xe,es⟩ := incident_dual_edge xa xb different
  obtain ⟨d,yd,ds⟩ := incident_dual_edge ya yb different
  obtain ⟨f,zf,fs⟩ := incident_dual_edge za zb different
  have ye := (sides_injective (ds.trans es.symm)) ▸ yd
  have ze := (sides_injective (fs.trans es.symm)) ▸ zf
  rcases xe with sx|dx <;> rcases ye with sy|dy <;> rcases ze with sz|dz <;>
    first | exact False.elim (yx (sy.symm.trans sx)) | exact False.elim (yx (dy.symm.trans dx)) |
      exact False.elim (zx (sz.symm.trans sx)) | exact False.elim (zx (dz.symm.trans dx)) |
      exact dy.symm.trans dz | exact sy.symm.trans sz

/-- With two white saddles on a bounded first ring, the entire old high
shore is nonroot. If neither surviving black source contact were flat
on the ring, both root-colored source corners would meet the same
noncentral endpoint of the two shared corners' common edge. -/
theorem GuardedRelayResidual.no_bounded_same_first_two_white_source_cut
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
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (z : Site G) := 6*k+4 < height P r z
  let S (x : Fin n) := decide (k < level P r x ∧ Strict s (!s r) x)
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have pColor : c p = 1 := main_class_B_iff part |>.mpr pb
  have tColor : c t = 2 := main_class_C_iff part |>.mpr tc
  have rColor : c r = 0 := by simp [c,classColor,ra]
  have floor : k = min (level P r u) (level P r v) := by omega
  obtain ⟨a,aOn,_,_,_,_,_,pair⟩ := cut.white_first_floor_source_pair P r first second floor
    (fun _ => whiteU) (fun _ => whiteV)
  obtain ⟨aCross,aOld,aBand⟩ := (pair a).mpr (.inl rfl)
  have pureAt := cut.first_saddle_no_strict_low P r part ac bc cc sq different first second source floor
  have fanSafe {f : Face G} {x : Fin n} (fan : Fan P r f x) (lev : level P r x = k)
      (e : Edge G) (on : atVertex x e) : s (left G e) = s (right G e) :=
    cut.both_white_first_fans_safe P r part ac bc cc ra sq different first second source uk vk
      whiteU whiteV (.inl aOn) aOld aCross aBand fan lev e on
  have width := cut.bounded_first_saddle_high_width P r part ac bc cc qa qb qc ra sq none different pb tc
    first second source floor pureAt fanSafe bounded
  have noEar := no_full_ear_after_both_mixed_saddles P r sq different first second
    (show max (level P r u) (level P r v) ≤ k by omega)
  have noEarK : (fullEars P r (k+1)).card = 0 := by rw [noEar,Finset.card_empty]
  have narrow : boundaryLength (G := G) S ≤ 3 := by
    have bound : boundaryLength (G := G) S ≤ 3+3*(fullEars P r (k+1)).card := width.1
    omega
  have heightWhite {x : Fin n} (white : P.part x = true) (lev : k = level P r x) :
      height P r (center x) = 6*k+4 := by
    have mod := height_mod P r (center x)
    simp [phase,white] at mod
    unfold level at lev
    omega
  have uHeight := heightWhite whiteU uk
  have vHeight := heightWhite whiteV vk
  obtain ⟨cover,_,_,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different (uHeight.trans_le vHeight.ge) uHeight.le
  have wLayer : k < level P r w := uk.trans_lt
    (upper_arm_floor P r (relay_shared_floors P r first second different (uk.symm.trans_le vk.le)).1)
  obtain ⟨pOpp,tOpp⟩ := cut.white_first_bounded_outer_peaks P r first second floor
    (fun _ => whiteU) (fun _ => whiteV) bounded
  have wSide := bounded_white_first_common_side P r part ac bc cc qa qb qc ra sq none different pb tc
    first second cut source uk vk whiteV bounded
  have wStrict : Strict s (!s r) w := fun g wg => (wSide g wg).trans tOpp
  have highSide (g : Face G) (gh : 6*k < height P r (corner g)) : s g = !s r := by
    have gHigh : D (corner g) := by
      have rem := height_mod P r (corner g)
      simp [phase] at rem
      dsimp [D]
      omega
    rcases cover _ gHigh with toP|toT|toW
    · exact (bounded_high_corner_shore P r bounded toP).trans pOpp
    · exact (bounded_high_corner_shore P r bounded toT).trans tOpp
    · obtain ⟨L⟩ := link_exists (G := G) w
      have wz := L.incident 0
      have zHigh : D (corner (L.face 0)) := by
        have rad := height_of_radius P r wz
        have rem := height_mod P r (center w)
        unfold level at wLayer
        dsimp [D]
        cases col : P.part w <;> simp [phase,col] at rad rem <;> omega
      have path : Via D (corner g) (corner (L.face 0)) :=
        ⟨toW.1,toW.2.tail ⟨Spoke.back wz,(via_symm toW).1,zHigh⟩⟩
      exact (bounded_high_corner_shore P r bounded path).trans (wStrict _ wz)
  have singleton (x : Fin n) (high : k < level P r x) (strict : Strict s (!s r) x) : x = w := by
    apply Classical.byContradiction
    intro neq
    exact no_bounded_large_high P r cut.bond
      ⟨x,w,decide_eq_true ⟨high,strict⟩,decide_eq_true ⟨wLayer,wStrict⟩,neq⟩ narrow noThree
  have shallow {z : Face G} {x : Fin n} (arm : UpperArm P r x (corner z)) (lev : k = level P r x)
      (opp : s z = !s r) : height P r (corner z) = 6*(k+1) := by
    obtain ⟨g,gh,strand⟩ := arm
    have gh' := gh.trans (congrArg (fun j => 6*(j+1)) lev.symm)
    have high := (via_symm (strand_above P r strand
      (show 6*(k+1)-1 < height P r (corner g) by omega))).1
    change 6*(k+1)-1 < height P r (corner z) at high
    have rem := height_mod P r (corner z)
    simp [phase] at rem
    apply Nat.le_antisymm ?_ (by omega)
    apply Nat.le_of_not_gt
    intro deep
    exact no_deep_integer_bounded_bond P r cut.bond bounded (by omega) opp narrow noThree
  have pH := shallow first.integerArm uk pOpp
  have tH := shallow second.integerArm vk tOpp
  have core := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).1
  have highRegular (g : Face G) (gh : 6*k < height P r (corner g)) (gp : g ≠ p) (gt : g ≠ t) : w ∈ g.val := by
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
    exact singleton x kx ((highSide _ gh) ▸ strict_above_bounded P r bounded kx xg) ▸ xg
  obtain ⟨seedA,seedC,portA,portC,entryA,entryC,mid,_⟩ := source.ports
  obtain ⟨_,_,_,_,planA,planC,_,_,_,_,_,_,_,_⟩ := mid.traced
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
  have seedAEq : seedA = p := (StrandSlots.corner_height P r planA).2 (by omega)
  have seedCEq : seedC = t := (StrandSlots.corner_height P r planC).2 (by omega)
  have qADiffP : qA ≠ p := fun eq => (by decide : (0 : ZMod 3) ≠ 1)
    (qAColor.symm.trans ((congrArg c eq).trans pColor))
  have qCDiffT : qC ≠ t := fun eq => (by decide : (0 : ZMod 3) ≠ 2)
    (qCColor.symm.trans ((congrArg c eq).trans tColor))
  have gAHeight : height P r (corner gA) = 6*(k+1) :=
    gAH.trans (congrArg (fun j => 6*(j+1)) uk.symm)
  have gCHeight : height P r (corner gC) = 6*(k+1) :=
    gCH.trans (congrArg (fun j => 6*(j+1)) vk.symm)
  have gAColor : c gA = 2 := by
    have pAt := (congrArg c seedAEq).trans pColor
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
    have tAt := (congrArg c seedCEq).trans tColor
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
    exact highRegular _ gh neP neT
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
    exact highRegular _ gh neP neT
  obtain ⟨qA',qC',neq,slotA,slotC,⟨x,f,xBlack,xLev,xPure,xq,xf,fh,fColor⟩,
    ⟨y,g,yBlack,yLev,yPure,yq,yg,gh,gColor⟩⟩ :=
    cut.both_white_first_live_ear_contacts P r part ac bc cc ra sq different first second source uk vk
      whiteU whiteV none highSide
  have qAEq : qA' = qA := Option.some.inj (slotA.symm.trans (by simpa only [←uk] using qSlot))
  have qCEq : qC' = qC := Option.some.inj (slotC.symm.trans (by simpa only [←vk] using tSlot))
  subst qA'
  subst qC'
  have flatOrMeet {q m gOwn gPeer f : Face G} {x b : Fin n}
      (qCol : c q = 0) (fCol : c f ≠ 0) (mCol : c m ≠ 0) (diffCols : c f ≠ c m)
      (mIs : m = p ∨ m = t) (mPeer : c m = c gPeer) (ownPeer : gOwn ≠ gPeer)
      (qHeight : height P r (corner q) = 6*k)
      (ownHeight : 6*k < height P r (corner gOwn))
      (fan : Fan P r q b) (bOwn : b ∈ gOwn.val) (bm : b ∈ m.val)
      (wOwn : w ∈ gOwn.val) (wPeer : w ∈ gPeer.val)
      (xBlack : P.part x = false) (xLevel : level P r x = k)
      (xq : x ∈ q.val) (xf : x ∈ f.val) (fh : height P r (corner f) = 6*k) :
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
        rcases mIs with rfl|rfl
        · exact highRegular h hh hm (fun eq => (by decide : (1 : ZMod 3) ≠ 2)
            (pColor.symm.trans (hColor.symm.trans ((congrArg c eq).trans tColor))))
        · exact highRegular h hh (fun eq => (by decide : (2 : ZMod 3) ≠ 1)
            (tColor.symm.trans (hColor.symm.trans ((congrArg c eq).trans pColor)))) hm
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
    have pNe0 : c p ≠ 0 := by rw [pColor]; decide
    have fpDiff : c f ≠ c p := by rw [fCol,pColor]; decide
    rcases flatOrMeet (m := p) (f := f) (gOwn := gA) (gPeer := gC) qAColor fNe0 pNe0 fpDiff
      (.inl rfl) (pColor.trans gCColor.symm) gAneC
      (qAH.trans (congrArg (fun j => 6*j) uk.symm)) (by omega) fanA bAg (seedAEq ▸ bAp)
      wOnA wOnC xBlack xLev xq xf fh with flat|⟨a,aq,agA,agC⟩
    · exact ⟨x,xBlack,xLev,xPure,flat⟩
    have gNe0 : c g ≠ 0 := by rw [gCol]; decide
    have tNe0 : c t ≠ 0 := by rw [tColor]; decide
    have gtDiff : c g ≠ c t := by rw [gCol,tColor]; decide
    rcases flatOrMeet (m := t) (f := g) (gOwn := gC) (gPeer := gA) qCColor gNe0 tNe0 gtDiff
      (.inr rfl) (tColor.trans gAColor.symm) gAneC.symm
      (qCH.trans (congrArg (fun j => 6*j) vk.symm)) (by omega) fanC bCg (seedCEq ▸ bCt)
      wOnC wOnA yBlack yLev yq yg gh with flat|⟨b,bq,bgC,bgA⟩
    · exact ⟨y,yBlack,yLev,yPure,flat⟩
    have ane : a ≠ w := fun eq => Nat.not_lt_of_ge ((corner_upper_level P r aq
      (qAH.trans (congrArg (fun j => 6*j) uk.symm)).le)) (eq.symm ▸ wLayer)
    have bne : b ≠ w := fun eq => Nat.not_lt_of_ge ((corner_upper_level P r bq
      (qCH.trans (congrArg (fun j => 6*j) vk.symm)).le)) (eq.symm ▸ wLayer)
    have eq := pair_contains_other_vertex_unique gAneC wOnA wOnC ane bne agA agC bgA bgC
    exact (neq (around_distinct G c proper aq (eq.symm ▸ bq) (qAColor.trans qCColor.symm))).elim
  have zero : boundaryLength (G := G) S ≤ 0 := by
    have bound : boundaryLength (G := G) S ≤ 3*(fullEars P r (k+1)).card :=
      width.2 (.inr (.inr flatStop))
    omega
  obtain ⟨low,lo⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have outside : S low = false := by
    apply decide_eq_false
    intro pure
    exact (by decide : ∀ b : Bool, b ≠ !b) _ (pure.2 r lo)
  have lower := at_least_three_crossings (G := G) S ⟨w,decide_eq_true ⟨wLayer,wStrict⟩⟩ ⟨low,outside⟩
  omega

#print axioms GuardedRelayResidual.no_bounded_same_first_two_white_source_cut

end HeZhang.FacialMap.Sphere.Branch222
