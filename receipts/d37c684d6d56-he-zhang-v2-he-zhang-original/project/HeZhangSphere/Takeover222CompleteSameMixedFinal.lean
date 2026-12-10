import HeZhangSphere.Takeover222CompleteSameMixedThirdMark
import HeZhangSphere.Takeover222CompleteSameMixedSeedCharge
import HeZhangSphere.Takeover222CompleteEarlyWhiteBounded

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private same_mixed_high_regions from HeZhangSphere.Takeover222CompleteSameMixedSeeds
open private bounded_high_corner_shore from HeZhangSphere.RelayNight222MiddleFloorWidth
open private strict_above_bounded two_face_vertices from HeZhangSphere.Takeover222CompleteUpperBounded
open private strand_integer_eq_of_not_rising from HeZhangSphere.Takeover222CompleteEarlyWhiteBounded
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private RelayBond.bounded_or_crosses_next from HeZhangSphere.Takeover222CompleteUpperEntry

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem GuardedRelayResidual.no_spanning_same_first_third_white_source_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t q : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (origins : RelayNight222SourceOrigins P r (A := A) (B := B)
      u v w p t cut.va cut.vc cut.ab cut.bt cut.ca)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (records : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (pStart : RelayNight222OuterStart P r u w p outerP)
    (tStart : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (inner : RelayNight222InnerSeed P r v w innerV)
    (third : Third P r q u)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (white : P.part v = true)
    {a : Edge G} (aOn : a ∈ cut.ab ∨ a ∈ cut.ca) (aOld : selected P r a)
    (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer)
    {d : Edge G} (dCross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
    (dOld : selected P r d) (dLayer : oldEdgeLayer P r d = cut.bond.firstLayer+1) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (z : Site G) := 6*k+4 < height P r z
  have floor : cut.bond.firstLayer = min (level P r u) (level P r v) := by omega
  have order : level P r u ≤ level P r v := uk.symm.trans_le vk.le
  have wHigh : k < level P r w := uk.trans_lt
    (upper_arm_floor P r (relay_shared_floors P r first second uv order).1)
  have noEar : fullEars P r (k+1) = ∅ := no_full_ear_after_both_mixed_saddles P r sq uv first second
    (show max (level P r u) (level P r v) ≤ k by change _ ≤ cut.bond.firstLayer; omega)
  obtain ⟨_,noPT,noPW,noTW⟩ := same_mixed_high_regions P r part ac bc cc qa qb qc ra sq none uv pb tc
    first second uk.symm vk.symm white
  obtain ⟨anchor,vBound,fanSafe⟩ := cut.same_first_third_white_port_values P r part ac bc cc ra sq uv
    source third first uk vk white aOn aOld aCross aLayer
  obtain ⟨seedP,h,pPort,hPort,pEntry,hEntry,_,middle,fromP,fromT⟩ := cut.source_ports_with_origins P r
    part ac bc cc ra none pb tc source origins
  obtain ⟨j,qv,g,b,e,two,vg,vh,bg,bh,gh,gHeight,hHeight,g1,h2,gPlan,hPlan,eOn,ehg,eNew,ev,gBound,hValue⟩ :=
    cut.same_mixed_white_seeds P r part ac bc cc qa qb qc ra sq none uv pb tc first second source
      pPort hPort hEntry middle tStart inner uk.symm vk.symm white vBound
  have locate (e : Edge G) (cross : BondEdge s e) (old : selected P r e) (above : k < oldEdgeLayer P r e) :
      oldEdgeLayer P r e = k+1 ∧ ∃ x, HighWedge P r h x ∧ atVertex x e ∧ h ∈ sides e :=
    cut.same_mixed_high_old_on_white_seed P r part ac bc cc qa qb qc ra sq none uv pb tc first second
      source third uk.symm vk.symm white anchor pPort fromP fromT records pStart starts hPlan gPlan
      hHeight gHeight g1 (fun x wedge => (hValue x wedge).symm ▸ vBound) gBound cross old above
  have near : 6*k+4 < 6*(k+1) := by omega
  obtain ⟨h',hMem,x,f,wedge,xd,xf,df,hd,hf,fOld,fCross⟩ := cut.bond.successor_component_pair P r none
    near {h} (by intro h hh; simpa only [Finset.mem_singleton.mp hh] using hHeight)
    (by intro h₁ m₁ h₂ m₂ ne; exact (ne ((Finset.mem_singleton.mp m₁).trans (Finset.mem_singleton.mp m₂).symm)).elim)
    (fun e cross old band => by
      obtain ⟨_,x,wedge,xe,he⟩ := locate e cross old (by rw [band]; exact Nat.lt_succ_self _)
      exact ⟨h,by simp,x,wedge,xe,he⟩) dCross dOld dLayer
  have sameSeed : h' = h := Finset.mem_singleton.mp hMem
  subst h'
  have reg := relayNight222_wedge_regular_of_positive_corner P r none (show 0 < height P r (corner h) by omega) wedge
  let S (g : Face G) := if g = h then !s h else s g
  let T₀ (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  let T (g : Face G) := if 6*k < height P r (corner g) then S g else S r
  have bounded : ∀ e : Edge G, S (left G e) ≠ S (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k :=
    cut.bond.flip_one_paired_successor_seed P r reg wedge hHeight df xd xf hd hf dOld fOld dCross fCross
      (fun e cross old high => (locate e cross old high).imp id (fun ⟨_,_,_,he⟩ => he))
  have hr : h ≠ r := fun eq => by rw [eq,root_height] at hHeight; omega
  have sr : S r = s r := by simp [S,hr.symm]
  have clash : s r ≠ !s r := by cases s r <;> decide
  have gSame : s g = s h := by
    apply Classical.byContradiction
    intro ne
    have cross := (incident_pair_crossing ehg).mpr (fun eq => ne eq.symm)
    exact eNew ((relay_crossing P cut.loads cut.bond.flat e cross).mpr (.inr (.inl eOn)))
  have hToT : Via D (corner h) (corner t) := strand_above P r (hPlan.route P r) (by omega)
  have gToW : Via D (corner g) (center w) :=
    strand_above P r (gPlan.route P r) (by change 6*k+4 < _; omega)
  have wSShore (a : Face G) (aw : Via D (corner a) (center w)) : S a = s h := by
    have ag := bounded_high_corner_shore P r bounded (high_join aw (via_symm gToW))
    exact ag.trans (by simpa [S,gh] using gSame)
  have wOrig (a : Face G) (aw : Via D (corner a) (center w)) : s a = s h := by
    have ah : a ≠ h := fun eq => noTW (high_join (via_symm hToT) (eq ▸ aw))
    simpa [S,ah] using wSShore a aw
  have pureAt := cut.first_saddle_no_strict_low P r part ac bc cc sq uv first second source floor
  have baseCharge := (cut.first_saddle_rollback_charge P r part ac bc cc qa qb qc ra sq none uv pb tc
    first second source floor pureAt fanSafe).2
  have baseline : 0 ≤ charge P T₀ (!T₀ r) := by
    apply baseCharge
    by_cases mark : s h = !s r
    · by_cases found : ∃ e ∈ cut.ab, selected P r e ∧ oldEdgeLayer P r e = k ∧ s (left G e) ≠ s (right G e)
      · obtain ⟨a,aa,aOld,aBand,aCross⟩ := found
        have seedMark := cut.first_source_crossing_seed P r pEntry uk aa aOld aBand aCross
        have seedToP : Via D (corner seedP) (corner p) := by
          have proper := classColor_proper part ac bc cc
          have p1 : classColor A B p = 1 := (main_class_B_iff part).mpr pb
          have r0 : classColor (G := G) A B r = 0 := by simp [classColor,ra]
          have notRoot : classColor A B p ≠ classColor A B r := by rw [p1,r0]; decide
          have height' : height P r (corner seedP) = 6*(k+1) :=
            (pPort.seed_height P r proper notRoot none).trans (congrArg (fun j => 6*(j+1)) uk.symm)
          have path : Strand P r seedP (corner p) := by
            cases pPort with
            | third _ _ _ _ _ _ _ path _ => exact path
            | twoThirds _ _ _ _ _ _ path _ => exact path
          exact strand_above P r path (by change 6*k+4 < _; omega)
        have pSide (a : Face G) (ap : Via D (corner a) (corner p)) : s a = !s r := by
          have off {f : Face G} (fp : Via D (corner f) (corner p)) : f ≠ h :=
            fun eq => noPT (high_join (via_symm (eq ▸ fp)) hToT)
          have eq := bounded_high_corner_shore P r bounded (high_join ap (via_symm seedToP))
          have same : s a = s seedP := by simpa [S,off ap,off seedToP] using eq
          exact same.trans seedMark
        have strict := cut.same_mixed_black_strict_of_two_marked_arms P r part ac bc cc qa qb qc ra sq none
          uv pb tc first second source third uk.symm vk.symm white (rfl : cut.bond.firstLayer = k)
          aa aOld aBand aCross pSide (fun a aw => (wOrig a aw).trans mark)
        exact .inr (.inr ⟨u,third.black,uk.symm,strict,
          fun a ua => (third.flat a ua).trans ((Third.corner_height_eq_layer P r third).trans
            (congrArg (fun j => 6*j) uk.symm))⟩)
      · exact .inl (fun e mem old band => Classical.byContradiction
          (fun cross => found ⟨e,mem,old,band,cross⟩))
    · exact .inr (.inl (fun e mem old band => Classical.byContradiction
        (fun cross => mark (cut.late_source_crossing_seed P r hEntry vk mem old band cross))))
  obtain ⟨chargeLower,chargeZero⟩ := same_mixed_seed_rollback_charge P r s vk.symm two vg vh bg bh gh
    gHeight hHeight reg wedge noEar baseline
  change (-1 : ℤ) ≤ charge P T (!T r) at chargeLower
  obtain ⟨upper,kept⟩ := lower_bond_upper_rollback P r (s := S) (k := k) bounded
  let R := highShore P r T k
  have width := original_cut_boundary_le_ear_history P r upper (h := k+1) (by omega) le_rfl
  change (boundaryLength (G := G) R : ℤ) ≤ -3*charge P T (!T r)+3*((fullEars P r (k+1)).card : ℤ) at width
  rw [noEar,Finset.card_empty] at width
  have rootOut {y : Fin n} (yr : y ∈ r.val) : R y = false := by
    apply decide_eq_false
    intro inside
    have opposite := inside.2 r yr
    exact (by decide : ∀ b : Bool, b ≠ !b) _ opposite
  obtain ⟨l,m,lr,mr,lm⟩ := two_face_vertices r
  by_cases mark : s h = !s r
  · have wMark : Strict S (!S r) w := by
      intro a wa
      have high : D (corner a) := by
        have rad := height_of_radius P r wa
        have rem := height_mod P r (center w)
        unfold level at wHigh
        change 6*k+4 < height P r (corner a)
        cases col : P.part w <;> simp [phase,col] at rad rem <;> omega
      have aw : Via D (corner a) (center w) := ⟨high,.single ⟨Spoke.out wa,high,(via_symm gToW).1⟩⟩
      exact (wSShore a aw).trans (mark.trans (congrArg Bool.not sr.symm))
    have wIn : R w = true := decide_eq_true ⟨wHigh,(kept w wHigh).mpr wMark⟩
    have widthLower := at_least_three_crossings (G := G) R ⟨w,wIn⟩ ⟨l,rootOut lr⟩
    have zero : 0 ≤ charge P T (!T r) := chargeZero mark
    omega
  · have tMark : S t = !S r := by
      have eq := bounded_high_corner_shore P r bounded hToT
      have root : s h = s r := (by decide : ∀ a b : Bool, a ≠ !b → a = b) _ _ mark
      exact eq.symm.trans (by simp [S,root,sr,hr.symm])
    have tDeep : 6*(k+2) ≤ height P r (corner t) := by
      have rem := height_mod P r (corner t)
      simp [phase] at rem
      apply Nat.le_of_not_gt
      intro shallow
      have same := strand_integer_eq_of_not_rising P r (hPlan.route P r) (by omega)
      exact Nat.lt_asymm wedge.high (zero_arity_centers P r hr (same.symm ▸ second.integer) x wedge.onFace)
    have tIn {y : Fin n} (yt : y ∈ t.val) : R y = true := by
      have rad := height_of_radius P r yt
      have deep : k < level P r y := by
        unfold level
        cases col : P.part y <;> simp [phase,col] at rad <;> omega
      have pure : Strict S (!S r) y := tMark ▸ strict_above_bounded P r bounded deep yt
      exact decide_eq_true ⟨deep,(kept y deep).mpr pure⟩
    obtain ⟨a,b,at',bt,ab⟩ := two_face_vertices t
    have widthLower := at_least_three_crossings (G := G) R ⟨a,tIn at'⟩ ⟨l,rootOut lr⟩
    exact noThree ⟨R,by omega,⟨a,b,tIn at',tIn bt,ab⟩,⟨l,m,by simp [rootOut lr],by simp [rootOut mr],lm⟩⟩

/-- No omission at the shared first integer layer remains when the
first saddle is a third and the second is a two-thirds saddle. -/
theorem GuardedRelayResidual.no_same_first_third_white_source_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t q : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (origins : RelayNight222SourceOrigins P r (A := A) (B := B)
      u v w p t cut.va cut.vc cut.ab cut.bt cut.ca)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (records : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (pStart : RelayNight222OuterStart P r u w p outerP)
    (tStart : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (inner : RelayNight222InnerSeed P r v w innerV)
    (third : Third P r q u)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (white : P.part v = true)
    {a : Edge G} (aOn : a ∈ cut.ab ∨ a ∈ cut.ca) (aOld : selected P r a)
    (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer) : False := by
  rcases RelayBond.bounded_or_crosses_next P r cut.bond with bounded|⟨d,cross,old,band⟩
  · exact cut.no_bounded_same_first_third_white_source_cut P r part ac bc cc qa qb qc ra sq none sep noThree
      uv pb tc first second source third uk vk white aOn aOld aCross aLayer bounded
  · exact cut.no_spanning_same_first_third_white_source_cut P r part ac bc cc qa qb qc ra sq none noThree
      uv pb tc first second source origins records pStart tStart starts inner third uk vk white
      aOn aOld aCross aLayer cross old band

#print axioms GuardedRelayResidual.no_spanning_same_first_third_white_source_cut
#print axioms GuardedRelayResidual.no_same_first_third_white_source_cut

end HeZhang.FacialMap.Sphere.Branch222
