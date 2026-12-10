import HeZhangSphere.Takeover222CompleteHighSources
import HeZhangSphere.Takeover222RelayBuild
import HeZhangSphere.Split222RelayAboveWhite

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem join {D : Site G → Prop} {x y z : Site G}
    (a : Via D x y) (b : Via D y z) : Via D x z :=
  ⟨a.1,a.2.trans b.2⟩

/-- The nonroot faces of a matched relay bond lie in one old component
at every threshold at least three height units below the first layer. -/
theorem RelayBond.nonroot_corners_joined_near_first
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor H : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (above : H+2 < 6*bond.firstLayer)
    {q t : Face G} (hq : bond.shore q = !bond.shore r) (ht : bond.shore t = !bond.shore r) :
    Via (fun z => H < height P r z) (corner q) (corner t) := by
  let D (z : Site G) := H < height P r z
  have lower {g : Face G} (hg : bond.shore g = !bond.shore r) : 6*bond.firstLayer ≤ height P r (corner g) := by
    by_contra! low
    have eq := (bond.root_shore_below_first_layer P r low).symm.trans hg
    cases sr : bond.shore r <;> simp [sr] at eq
  have high {g : Face G} (hg : bond.shore g = !bond.shore r) : D (corner g) := by
    exact (by omega : H < 6*bond.firstLayer).trans_le (lower hg)
  have connected : ConnectedSide (fun g => bond.shore g = !bond.shore r) := by
    cases e : bond.shore r
    · simpa [e] using bond.insideConnected
    · simpa [e] using bond.outsideConnected
  have share {a b : Face G} (adj : Adjacent a b) (ha : bond.shore a = !bond.shore r)
      (hb : bond.shore b = !bond.shore r) : Via D (corner a) (corner b) := by
    obtain ⟨d,da,db⟩ := adj
    have endsA := dart_ends ((faceOf_eq G (d := d)).mp da)
    have endsB := dart_ends ((faceOf_eq G (d := reverseDart G d)).mp db)
    have white : ∃ x ∈ a.val, x ∈ b.val ∧ P.part x = true := by
      cases co : P.part d.val.1
      · exact ⟨d.val.2,endsA.2,endsB.1,by simp [P.cross _ _ (adjacent G d),co]⟩
      · exact ⟨d.val.1,endsA.1,endsB.2,co⟩
    obtain ⟨x,xa,xb,col⟩ := white
    have rad := height_of_radius P r xa
    simp [phase,col] at rad
    have lo := lower ha
    have hw : D (center x) := by dsimp [D]; omega
    exact ⟨high ha,(Relation.ReflTransGen.single ⟨Spoke.out xa,high ha,hw⟩).tail
      ⟨Spoke.back xb,hw,high hb⟩⟩
  have walk := connected q hq t ht
  induction walk with
  | nil mem => exact ⟨high mem,.refl⟩
  | snoc pre edge mem ih => exact join (ih pre.last) (share edge pre.last mem)

private theorem high_peak_partition
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H) :
    let D (z : Site G) := H < height P r z
    (∀ z, D z → Via D z (corner p) ∨ Via D z (corner t) ∨ Via D z (center w)) ∧
    ¬Via D (corner p) (corner t) ∧ ¬Via D (corner p) (center w) ∧ ¬Via D (corner t) (center w) := by
  rcases le_total (height P r (center u)) (height P r (center v)) with order|order
  · obtain ⟨cover,pt,pw,tw⟩ :=
      mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc first second uv order hu
    exact ⟨cover,pt,pw,fun path => (not_lt_of_ge hv) (tw.mp path)⟩
  · have revPart : (A ++ C ++ B).Perm G.faces := by
      rw [List.append_assoc]
      exact ((List.perm_append_comm : (C ++ B).Perm (B ++ C)).append_left A).trans
        (by simpa [List.append_assoc] using part)
    obtain ⟨cover,tp,tw,pw⟩ :=
      mixed_high_regions_after P r revPart ac cc bc qa qc qb ra sq none tc pb second first uv.symm order hv
    exact ⟨fun z hz => by
        rcases cover z hz with h|h|h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h),
      fun path => tp (via_symm path),fun path => (not_lt_of_ge hu) (pw.mp path),tw⟩

/-- Above both saddles, when the three old components are already
separate at the nonroot shore's threshold, the whole shore lies in one
component. Every first-layer pair uses the middle walk. In the shared
component all crossed withdrawn edges belong to the middle walk. -/
theorem GuardedRelayResidual.high_shore_component
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H+2 < 6*cut.bond.firstLayer) :
    let s := cut.bond.shore
    let D (z : Site G) := H < height P r z
    let hit (es : List (Edge G)) := ∃ e ∈ es, s (left G e) ≠ s (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = cut.bond.firstLayer
    let whole (z : Site G) := ∀ g, s g = !s r → Via D (corner g) z
    hit cut.bt ∧
    ((whole (corner p) ∧ ∀ e ∈ cut.ca, s (left G e) = s (right G e)) ∨
     (whole (corner t) ∧ ∀ e ∈ cut.ab, s (left G e) = s (right G e)) ∨
     (whole (center w) ∧ (∀ e ∈ cut.ab, s (left G e) = s (right G e)) ∧
       ∀ e ∈ cut.ca, s (left G e) = s (right G e))) := by
  classical
  dsimp only
  let s := cut.bond.shore
  let D (z : Site G) := H < height P r z
  let whole (z : Site G) := ∀ g, s g = !s r → Via D (corner g) z
  obtain ⟨cover,pt,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv hu hv
  have opposite {e : Edge G} (cross : s (left G e) ≠ s (right G e)) :
      ∃ g ∈ sides e, s g = !s r := by
    cases root : s r <;> cases a : s (left G e) <;> cases b : s (right G e) <;>
      simp [a,b] at cross
    · exact ⟨right G e,by simp [sides],by simp [root,b]⟩
    · exact ⟨left G e,by simp [sides],by simp [root,a]⟩
    · exact ⟨left G e,by simp [sides],by simp [root,a]⟩
    · exact ⟨right G e,by simp [sides],by simp [root,b]⟩
  have back := cut.walkC.reverse P r
  have order : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  have pTrace {e : Edge G} (on : e ∈ cut.ab) (cross : s (left G e) ≠ s (right G e)) :
      ∃ g, s g = !s r ∧ Via D (corner g) (corner p) := by
    have old := (relay_crossing P cut.loads cut.bond.flat e cross).mpr (.inl on)
    have layer := cut.bond.first e cross old
    obtain ⟨g,gOn,gOpp⟩ := opposite cross
    exact ⟨g,gOpp,cut.walkA.selected_in_endpoint_component P r (by decide) cut.orderA on old (by omega) gOn⟩
  have tTrace {e : Edge G} (on : e ∈ cut.ca) (cross : s (left G e) ≠ s (right G e)) :
      ∃ g, s g = !s r ∧ Via D (corner g) (corner t) := by
    have old := (relay_crossing P cut.loads cut.bond.flat e cross).mpr (.inr (.inr on))
    have layer := cut.bond.first e cross old
    obtain ⟨g,gOn,gOpp⟩ := opposite cross
    exact ⟨g,gOpp,back.selected_in_endpoint_component P r (by decide) order
      (List.mem_reverse.mpr on) old (by omega) gOn⟩
  have avoidA {z : Site G} (place : whole z) (disjoint : ¬Via D z (corner p)) :
      ∀ e ∈ cut.ab, s (left G e) = s (right G e) := by
    intro e on
    by_contra cross
    obtain ⟨g,opp,path⟩ := pTrace on cross
    exact disjoint (join (via_symm (place g opp)) path)
  have avoidC {z : Site G} (place : whole z) (disjoint : ¬Via D z (corner t)) :
      ∀ e ∈ cut.ca, s (left G e) = s (right G e) := by
    intro e on
    by_contra cross
    obtain ⟨g,opp,path⟩ := tTrace on cross
    exact disjoint (join (via_symm (place g opp)) path)
  have firstCross (b : Bool) : ∃ e, s (left G e) ≠ s (right G e) ∧
      s (tail P e) = b ∧ s (head P e) = !b ∧ selected P r e ∧
      oldEdgeLayer P r e = cut.bond.firstLayer ∧ (e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) := by
    obtain ⟨e,et,eh,old,band,on⟩ := cut.bond.firstCrossings b
    have directed : s (tail P e) ≠ s (head P e) := by dsimp [s]; cases b <;> simp [et,eh]
    have diff : s (left G e) ≠ s (right G e) := by
      cases color : P.part (src G e) <;> simpa [tail,head,color,ne_comm] using directed
    exact ⟨e,diff,et,eh,old,band,on⟩
  obtain ⟨e,ec,et,eh,eo,ek,es⟩ := firstCross true
  obtain ⟨d,dc,dt,dh,do',dk,ds⟩ := firstCross false
  have ne : e ≠ d := by rintro rfl; simp [dt] at et
  obtain ⟨g,_,opp⟩ := opposite ec
  have sourceHigh : D (corner g) := (cut.bond.nonroot_corners_joined_near_first P r near opp opp).1
  have pull {z : Site G} (path : Via D (corner g) z) : whole z :=
    fun a ao => join (cut.bond.nonroot_corners_joined_near_first P r near ao opp) path
  have onceA := cut.walkA.ordered_one_removal P r cut.orderA
  have onceC : OneRemovalPerLayer P r cut.ca := by
    have h := back.ordered_one_removal P r order
    simpa [OneRemovalPerLayer] using h
  have middle (denyA : e ∈ cut.ab → d ∈ cut.ab → False)
      (denyC : e ∈ cut.ca → d ∈ cut.ca → False)
      (noMix : ¬(e ∈ cut.ab ∧ d ∈ cut.ca) ∧ ¬(d ∈ cut.ab ∧ e ∈ cut.ca)) :
      ∃ a ∈ cut.bt, s (left G a) ≠ s (right G a) ∧ selected P r a ∧
        oldEdgeLayer P r a = cut.bond.firstLayer := by
    by_cases em : e ∈ cut.bt
    · exact ⟨e,em,ec,eo,ek⟩
    by_cases dm : d ∈ cut.bt
    · exact ⟨d,dm,dc,do',dk⟩
    rcases es with ea|eb|eC <;> rcases ds with da|db|dC
    · exact False.elim (denyA ea da)
    · exact False.elim (dm db)
    · exact False.elim (noMix.1 ⟨ea,dC⟩)
    · exact False.elim (em eb)
    · exact False.elim (em eb)
    · exact False.elim (em eb)
    · exact False.elim (noMix.2 ⟨da,eC⟩)
    · exact False.elim (dm db)
    · exact False.elim (denyC eC dC)

  rcases cover _ sourceHigh with pReach|tReach|wReach
  · have allP := pull pReach
    have sameC := avoidC allP pt
    refine ⟨middle (fun ea da => ne (onceA e ea eo d da do' (ek.trans dk.symm)))
      (fun eC _ => ec (sameC e eC))
      ⟨fun h => dc (sameC d h.2),fun h => ec (sameC e h.2)⟩,.inl ⟨allP,sameC⟩⟩
  · have allT := pull tReach
    have sameA := avoidA allT (fun v => pt (via_symm v))
    refine ⟨middle (fun ea _ => ec (sameA e ea))
      (fun eC dC => ne (onceC e eC eo d dC do' (ek.trans dk.symm)))
      ⟨fun h => ec (sameA e h.1),fun h => dc (sameA d h.1)⟩,.inr (.inl ⟨allT,sameA⟩)⟩
  · have allW := pull wReach
    have sameA := avoidA allW (fun v => pw (via_symm v))
    have sameC := avoidC allW (fun v => tw (via_symm v))
    exact ⟨⟨e,(es.resolve_left (fun h => ec (sameA e h))).resolve_right
      (fun h => ec (sameC e h)),ec,eo,ek⟩,.inr (.inr ⟨allW,sameA,sameC⟩)⟩

#print axioms RelayBond.nonroot_corners_joined_near_first
#print axioms GuardedRelayResidual.high_shore_component

end HeZhang.FacialMap.Sphere.Branch222
