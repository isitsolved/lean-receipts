import HeZhangSphere.Takeover330CompleteLowCharge
import HeZhangSphere.Takeover330IntegerSaddle

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped BigOperators
open private highChargeAt_triangle from HeZhangSphere.Branch330MainPathCCharge
open private height_level_high_iff stable_component_rim from HeZhangSphere.Branch330IntegerLowCharge
open private A_wedge_cannot_join_B from HeZhangSphere.Split330IntegerHighCStar
open private missing_corner_wedge from HeZhangSphere.Branch330MainPathBridge
open private repaired_natural from HeZhangSphere.Split330IntegerHighComponent
open private oriented_ports_of_regular from HeZhangSphere.Split330IntegerHighExclude
open private crosses_iff from HeZhangSphere.Split330IntegerHighPorts

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

noncomputable def faceLayerCoreCharge (P : Bipartition G) (r : Face G)
    (s : Face G → Bool) (h : ℕ) (l : List (Fin n)) : ℤ := by
  classical
  exact (l.map (fun v => if h ≤ level P r v then highChargeAt P s v else 0)).sum

/-- At the cutoff height the layer core contains precisely the three
high centroids of a C star. In particular its low crossing ear is not
counted in this charge. -/
theorem CStarFrame.layer_core_charge_formula {g : Face G} (F : CStarFrame P r g A B)
    (part : (A ++ B ++ C).Perm G.faces) (s : Face G → Bool)
    {h : ℕ} (gh : height P r (corner g) = 6*h) :
    faceLayerCoreCharge P r s h g.val = shoreMark s g *
      (shoreMark s F.aRise.other * shoreMark s F.bRise.other -
        shoreMark s F.aRise.other * shoreMark s F.bIn.other -
        shoreMark s F.aOut.other * shoreMark s F.bRise.other) := by
  classical
  obtain ⟨wg,ww,wHi⟩ := (high_mem P r).mp F.rim.wUp
  obtain ⟨xg,xb,xHi⟩ := (high_mem P r).mp F.rim.xUp
  obtain ⟨yg,yb,yHi⟩ := (high_mem P r).mp F.rim.yUp
  have lvl (v : Fin n) : h ≤ level P r v ↔ height P r (corner g) < height P r (center v) := by
    rw [gh,height_level_high_iff]
  have wH := (lvl _).mpr wHi
  have xH := (lvl _).mpr xHi
  have yH := (lvl _).mpr yHi
  have uLow : ¬h ≤ level P r F.rim.u := fun hh => (not_lt_of_ge F.rim.uLow.le) ((lvl _).mp hh)
  have vLow : ¬h ≤ level P r F.rim.v := fun hh => (not_lt_of_ge F.rim.vLow.le) ((lvl _).mp hh)
  have zLow : ¬h ≤ level P r F.rim.z := fun hh => (not_lt_of_ge F.rim.zLow.le) ((lvl _).mp hh)
  have facene {a b : Face G} (ha : a.val ∈ A) (hb : b.val ∈ B) : a ≠ b :=
    fun e => main_A_not_B part ha (e.symm ▸ hb)
  have w := highChargeAt_triangle P s wg F.aRise.xOther F.bRise.yOther
    F.aRise.ne.symm F.bRise.ne.symm (facene F.aRiseA F.bRiseB)
  have x := highChargeAt_triangle P s xg F.aRise.yOther F.bIn.xOther
    F.aRise.ne.symm F.bIn.ne.symm (facene F.aRiseA F.bInB)
  have y := highChargeAt_triangle P s yg F.aOut.yOther F.bRise.xOther
    F.aOut.ne.symm F.bRise.ne.symm (facene F.aOutA F.bRiseB)
  unfold faceLayerCoreCharge
  rw [←(F.rim.face.map _).sum_eq]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    if_neg uLow,if_neg vLow,if_neg zLow,if_pos wH,if_pos xH,if_pos yH,w,x,y,
    ww,xb,yb,if_true,if_false,Bool.false_eq_true]
  ring

/-- A B-component C star at the saddle layer has a strictly higher
B neighbor on the rising side. The high white centroid witnesses
its component even though the corner itself is at the saddle. -/
theorem CStarFrame.saddle_B_rise {g : Face G}
    (F : CStarFrame P r g A B) (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v, ¬Critical P r (center v)) (integer : 2 ≤ arity P r t)
    (gC : g.val ∈ C) (gh : height P r (corner g) = height P r (corner t))
    (wB : Via (fun z => height P r (corner t) < height P r z)
      (center F.rim.w) (corner peaks.bPeak)) :
    height P r (corner F.bRise.other) = height P r (corner g)+6 := by
  obtain ⟨wg,ww,wh⟩ := (high_mem P r).mp F.rim.wUp
  have H := F.integer_heights part ac bc cc qa qb qc ra sq none
  apply H.bRise.resolve_left
  intro eq
  obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none integer
  let D (z : Site G) := height P r (corner t) < height P r z
  have qData (q : Face G) (wq : F.rim.w ∈ q.val) (qg : q ≠ g) (qb' : q ≠ F.bRise.other)
      (qh : height P r (corner q) = height P r (corner g)+6) :
      q.val ∈ A ∧ Via D (corner q) (corner peaks.bPeak) := by
    have all : q.val ∈ A ∨ q.val ∈ B ∨ q.val ∈ C := by
      simpa [or_assoc] using part.mem_iff.mpr (List.mem_toFinset.mp q.property)
    have qA := all.resolve_right (fun h => h.elim
      (fun qB => qb' (Subtype.ext (common_vertex_unique (cover_separates bc)
        qB F.bRiseB wq F.bRise.yOther)))
      (fun qC => qg (Subtype.ext (common_vertex_unique (cover_separates cc) qC gC wq wg))))
    have qHi : D (corner q) := by unfold D; omega
    exact ⟨qA,qHi,(Relation.ReflTransGen.single ⟨Spoke.out wq,qHi,wB.1⟩).trans wB.2⟩
  have reg (q : Face G) (wq : F.rim.w ∈ q.val) (qg : q ≠ g) (qb' : q ≠ F.bRise.other)
      (qh : height P r (corner q) = height P r (corner g)+6) : arity P r q = 1 := by
    obtain ⟨qA,path⟩ := qData q wq qg qb' qh
    have qHi : height P r (corner t) < height P r (corner q) := path.1
    have nz : arity P r q ≠ 0 := by
      intro zero
      rcases (peaks.vacancies q).mp zero with e|e|e
      · rw [e,root_height] at qHi; omega
      · exact peaks.separate (e ▸ path)
      · exact main_A_not_B part qA (e.symm ▸ peaks.bColor)
    have lt : ¬2 ≤ arity P r q := by
      intro many
      rw [unique q many] at qh
      omega
    omega
  obtain ⟨q,z,wq,qg,qb',qh,wed⟩ := missing_corner_wedge P r wg F.bRise.yOther
    F.bRise.ne.symm ww eq.symm wh (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none _) reg
  obtain ⟨qA,path⟩ := qData q wq qg qb' qh
  exact A_wedge_cannot_join_B P r peaks part ac bc cc qa qb qc ra sq none qA path wed

set_option maxHeartbeats 850000 in
/-- Every kept B-component C star on the saddle level contributes
nonpositive charge after the old low ears have been removed. -/
theorem PureIntegerCapped.saddle_B_cutoff_core_charge
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {g : Face G} (F : CStarFrame P r g A B) (gc : g.val ∈ C)
    (gh : height P r (corner g) = height P r (corner t)) (gs : s g = true)
    (wB : Via (fun z => height P r (corner t) < height P r z)
      (center F.rim.w) (corner d.peaks.bPeak)) :
    s F.aOut.other = true ∧ s F.bRise.other = true ∧
      faceLayerCoreCharge P r s (i.val+1) g.val =
        shoreMark s F.aRise.other * (1 - shoreMark s F.bIn.other) - 1 := by
  classical
  let Q := d.orientation
  let h := i.val+1
  let D (z : Site G) := height P r (corner t) < height P r z
  have gt : g ≠ t := by
    intro eq
    have tCol := saddle_root_color P r (classColor A B) (classColor_proper part ac bc cc) saddle
    have tA := (main_class_A_iff (B := B)).mp (tCol.trans (main_class_A_iff.mpr ra))
    exact (main_C_not_AB part gc).1 (eq.symm ▸ tA)
  have wg := ((high_mem P r).mp F.rim.wUp).1
  have allFixed (x : Fin n) (xg : x ∈ g.val) : d.f x = initial P r x := by
    by_cases low : level P r x < h
    · exact d.fixed x (by unfold h at low; omega)
    have hi : D (center x) := by
      change height P r (corner t) < _
      rw [←atSaddle]
      exact (height_level_high_iff P r h x).mpr (Nat.le_of_not_gt low)
    have xB := (d.peaks.cover _ hi).resolve_left
      (fun xA => d.peaks.high_rim_not_split P r gt xg wg xA wB)
    exact d.peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq saddle none
      d.uses d.fixed xB
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  obtain ⟨back,_,bt,_,_,ports⟩ :=
    p.path.missed_ports d.compatible d.binary (repaired_natural d (by omega)) sections closed outT outH
  have H := F.integer_heights part ac bc cc qa qb qc ra sq none
  obtain ⟨_,⟨et,eh⟩⟩ := F.oriented_ports part gc d.cyclic
  have atH : height P r (corner g) = 6*h := gh.trans atSaddle.symm
  have outA : s F.aOut.other = true := by
    cases off : s F.aOut.other
    · have side : g ∈ sides F.aOut.edge := by rw [F.aOut.sidesEq]; simp
      have hit : 0 < load P (integerSection d.f h) F.aOut.edge := by
        rw [integer_section_unchanged P r allFixed side]
        exact main_layer_of_selected P r H.aOutSelected side atH
      have cross : BondEdge s F.aOut.edge :=
        (crosses_iff (Q := Q) _).mpr (by simp [Q,et,eh,gs,off])
      rcases (ports _).mp ⟨cross,integer_section_retains P d.binary hit⟩ with eq|eq
      · have removedA : (tail Q (p.path.removed i)).val ∈ A := by
          change (tail Q (p.path.removed i)).val ∈ A
          rw [p.sameRemoved]
          exact (d.route.port i).1
        have same := et.symm.trans (congrArg (tail Q) eq)
        exact ((main_C_not_AB part gc).1 (same ▸ removedA)).elim
      · exact (Bool.false_ne_true (bt.symm.trans (eq ▸ (et.symm ▸ gs)))).elim
    · rfl
  have rise := F.saddle_B_rise d.peaks part ac bc cc qa qb qc ra sq none saddle gc gh wB
  have hi : D (corner F.bRise.other) := by unfold D; omega
  have path : Via D (corner F.bRise.other) (corner d.peaks.bPeak) :=
    ⟨hi,(Relation.ReflTransGen.single ⟨Spoke.out F.bRise.yOther,hi,wB.1⟩).trans wB.2⟩
  have bRise := (p.saddle_missed_shores part ac bc cc qa qb qc ra sq saddle none
    closed ct cf atSaddle outT outH).2 _ path
  refine ⟨outA,bRise,?_⟩
  rw [F.layer_core_charge_formula part s atH]
  simp only [show shoreMark s g = 1 by simp [shoreMark,gs],
    show shoreMark s F.bRise.other = 1 by simp [shoreMark,bRise],
    show shoreMark s F.aOut.other = 1 by simp [shoreMark,outA]]
  ring

/-- The part of a C face charge contributed by the old strict B
component. White ears below the saddle are outside this component. -/
noncomputable def faceSaddleBCharge (P : Bipartition G) (r t bPeak : Face G)
    (s : Face G → Bool) (l : List (Fin n)) : ℤ := by
  classical
  exact (l.map (fun v => if Via (fun z => height P r (corner t) < height P r z)
    (center v) (corner bPeak) then highChargeAt P s v else 0)).sum

set_option maxHeartbeats 1200000 in
/-- No C face contributes positive charge to the original strict B
component at a saddle cut. A kept B-to-C port at the cutoff contributes
a full negative unit. -/
theorem PureIntegerCapped.saddle_B_C_charge_nonpositive
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {g : Face G} (F : CStarFrame P r g A B) (gc : g.val ∈ C) :
    faceSaddleBCharge P r t d.peaks.bPeak s g.val ≤ 0 ∧
    (height P r (corner g) = height P r (corner t) → s g = true →
      Via (fun z => height P r (corner t) < height P r z)
        (center F.rim.w) (corner d.peaks.bPeak) → s F.bIn.other = true →
      faceSaddleBCharge P r t d.peaks.bPeak s g.val = -1) := by
  classical
  let D (z : Site G) := height P r (corner t) < height P r z
  let Bside (v : Fin n) := Via D (center v) (corner d.peaks.bPeak)
  let h := i.val+1
  have gt : g ≠ t := by
    intro eq
    have tCol := saddle_root_color P r (classColor A B) (classColor_proper part ac bc cc) saddle
    have tA := (main_class_A_iff (B := B)).mp (tCol.trans (main_class_A_iff.mpr ra))
    exact (main_C_not_AB part gc).1 (eq.symm ▸ tA)
  obtain ⟨wg,_,wh⟩ := (high_mem P r).mp F.rim.wUp
  have core (wB : Bside F.rim.w) :
      faceSaddleBCharge P r t d.peaks.bPeak s g.val = faceLayerCoreCharge P r s h g.val := by
    unfold faceSaddleBCharge faceLayerCoreCharge
    congr 1
    apply List.map_congr_left
    intro v vg
    have iffB : Bside v ↔ h ≤ level P r v := by
      have level : h ≤ level P r v ↔ D (center v) := by
        unfold D
        rw [←atSaddle,height_level_high_iff]
      refine ⟨fun p => level.mpr p.1,fun hi => ?_⟩
      exact (d.peaks.cover _ (level.mp hi)).resolve_left
        (fun a => d.peaks.high_rim_not_split P r gt vg wg a wB)
    simp [Bside,D] at iffB
    simp [iffB]
  refine ⟨?_,?_⟩
  · obtain ⟨below,above⟩ := p.saddle_missed_shores part ac bc cc qa qb qc ra sq saddle none
      closed ct cf atSaddle outT outH
    cases gs : s g
    · have sumzero : faceSaddleBCharge P r t d.peaks.bPeak s g.val = 0 := by
        unfold faceSaddleBCharge
        apply List.sum_eq_zero
        intro z zm
        obtain ⟨v,vg,rfl⟩ := List.mem_map.mp zm
        have off : ¬Strict s true v := fun pure => Bool.false_ne_true (gs.symm.trans (pure g vg))
        simp [highChargeAt,off]
      rw [sumzero]
    have gHeight : height P r (corner t) ≤ height P r (corner g) :=
      le_of_not_gt (fun lo => Bool.false_ne_true ((below _ lo).symm.trans gs))
    rcases d.peaks.cover _ (gHeight.trans_lt wh) with wA|wB
    · have sumzero : faceSaddleBCharge P r t d.peaks.bPeak s g.val = 0 := by
        unfold faceSaddleBCharge
        apply List.sum_eq_zero
        intro z zm
        obtain ⟨v,vg,rfl⟩ := List.mem_map.mp zm
        have off : ¬ Bside v := fun p => d.peaks.high_rim_not_split P r gt wg vg wA p
        change (if Bside v then highChargeAt P s v else 0) = 0
        simp [off]
      rw [sumzero]
    rw [core wB]
    rcases eq_or_lt_of_le gHeight with eq|high
    · rw [(p.saddle_B_cutoff_core_charge part ac bc cc qa qb qc ra sq saddle none
        closed ct cf atSaddle outT outH F gc eq.symm gs wB).2.2]
      cases ar : s F.aRise.other <;> cases bi : s F.bIn.other <;> norm_num [shoreMark,ar,bi]
    · have gB : Via D (corner g) (corner d.peaks.bPeak) :=
        ⟨high,(Relation.ReflTransGen.single ⟨Spoke.out wg,high,wB.1⟩).trans wB.2⟩
      have full : faceLayerCoreCharge P r s h g.val = faceHighCharge P s g.val := by
        unfold faceLayerCoreCharge faceHighCharge
        congr 1
        apply List.map_congr_left
        intro v vg
        exact if_pos (stable_component_rim P r (atSaddle.symm ▸ high) vg)
      rw [full]
      have near {v : Fin n} {q : Face G} (vg : v ∈ g.val) (vq : v ∈ q.val)
          (hi : D (corner q)) : shoreMark s q = 1 := by
        have vB := d.peaks.rim_in_B_component P r gB vg
        have qB : Via D (corner q) (corner d.peaks.bPeak) :=
          ⟨hi,(Relation.ReflTransGen.single ⟨Spoke.out vq,hi,vB.1⟩).trans vB.2⟩
        simp [shoreMark,above q qB]
      obtain ⟨H,bd⟩ := F.integer_upper_heights d.peaks part ac bc cc qa qb qc ra sq none saddle gc gB
      have ar := near wg F.aRise.xOther (by
        unfold D; rcases H.aRise with a|a <;> omega)
      have br := near wg F.bRise.yOther (by unfold D; have := H.bRise; omega)
      have bi := near ((high_mem P r).mp F.rim.xUp).1 F.bIn.xOther
        (by unfold D; have := H.bIn; omega)
      have ao := near ((high_mem P r).mp F.rim.yUp).1 F.aOut.yOther
        (by unfold D; have := H.aOut; omega)
      rw [F.charge_formula part,ar,br,bi,ao]
      cases aa : s F.aDrop.other <;> cases bb : s F.bDrop.other <;>
        norm_num [shoreMark,gs,aa,bb]
  · intro gh gs wB inB
    rw [core wB,(p.saddle_B_cutoff_core_charge part ac bc cc qa qb qc ra sq saddle none
        closed ct cf atSaddle outT outH F gc gh gs wB).2.2]
    simp [shoreMark,inB]

/-- The C class accounts for the signed mass of all strict retained
centroids in the old B component. -/
theorem saddle_B_charge_sum (P : Bipartition G) (r t bPeak : Face G)
    (s : Face G → Bool) (h : ℕ) (cc : CoversOnce C)
    (atSaddle : 6*h = height P r (corner t)) :
    (C.map (faceSaddleBCharge P r t bPeak s)).sum =
      -(∑ v : Fin n, if saddleStrictComponent P r s h bPeak v then spin P v else 0) := by
  classical
  let D (z : Site G) := height P r (corner t) < height P r z
  let R := saddleStrictComponent P r s h bPeak
  let val (v : Fin n) := if Via D (center v) (corner bPeak) then highChargeAt P s v else 0
  have point (v : Fin n) : val v = -(if R v then spin P v else 0) := by
    by_cases vs : Strict s true v <;> by_cases path : Via D (center v) (corner bPeak) <;>
      cases color : P.part v <;> simp [val,highChargeAt,R,saddleStrictComponent,spin,vs,D,
        ← atSaddle,color] at path ⊢ <;> simp [path]
  have group (L : List (List (Fin n))) :
      (L.map (faceSaddleBCharge P r t bPeak s)).sum = (L.flatten.map val).sum := by
    induction L with
    | nil => simp
    | cons l L ih =>
      simp only [List.flatten_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
      rfl
  change (C.map (faceSaddleBCharge P r t bPeak s)).sum =
    -(∑ v : Fin n, if R v then spin P v else 0)
  have mass : (C.map (faceSaddleBCharge P r t bPeak s)).sum =
      -(∑ v : Fin n, if R v then spin P v else 0) := by
    rw [group,(cc.map val).sum_eq]
    have full : (List.finRange n).toFinset = Finset.univ := by ext v; simp
    rw [←List.sum_toFinset _ (List.nodup_finRange _),full,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun v _ => point v)
  exact mass

/-- The total B component charge is at least minus one, because the
actual matching can attach only one strict low ear to the B side. -/
theorem PureIntegerCapped.saddle_B_charge_floor
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v)) :
    -1 ≤ (C.map (faceSaddleBCharge P r t d.peaks.bPeak s)).sum := by
  classical
  let h := i.val+1
  let R := saddleStrictComponent P r s h d.peaks.bPeak
  have mass := saddle_B_charge_sum P r t d.peaks.bPeak s h cc atSaddle
  have below old (lo : height P r (corner old) < 6*h) : s old = false :=
    (p.saddle_missed_shores part ac bc cc qa qb qc ra sq saddle none closed ct cf atSaddle outT outH).1
      old (atSaddle ▸ lo)
  have pairs := saddle_strict_component_mass d.peaks.bPeak below M paired
  dsimp only at pairs
  obtain ⟨x,y,xy,wx,wy,_⟩ :=
    no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  obtain ⟨v,ear,off⟩ := p.saddle_port_exposes_ear sq xy wx wy atSaddle tailSaddle outH
  have ve : v ∈ fullEars P r h := (mem_fullEars P r).mpr ear
  have sub : Finset.univ.filter (fun w : Fin n => FullEar P r h w ∧ Strict s true w ∧
      R (M.mate w) = true) ⊆ (fullEars P r h).erase v := by
    intro w wm
    obtain ⟨_,we,pure,_⟩ := Finset.mem_filter.mp wm
    exact Finset.mem_erase.mpr ⟨fun eq => off (eq ▸ pure),(mem_fullEars P r).mpr we⟩
  have few := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem ve] at few
  have two := fullEars_card_le_two P r sq (h := h) (by unfold h; omega)
  rw [mass]
  change (∑ w : Fin n, if R w then spin P w else 0) =
    ((Finset.univ.filter (fun w : Fin n =>
      FullEar P r h w ∧ Strict s true w ∧ R (M.mate w) = true)).card : ℤ) at pairs
  rw [pairs]
  omega

/-- There cannot be two distinct negative B-component C stars in a
matched saddle cutoff of the traced route. -/
theorem PureIntegerCapped.saddle_B_negative_C_unique
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v))
    {g q : List (Fin n)} (gc : g ∈ C) (qc' : q ∈ C)
    (gn : faceSaddleBCharge P r t d.peaks.bPeak s g < 0)
    (qn : faceSaddleBCharge P r t d.peaks.bPeak s q < 0) : g = q := by
  classical
  by_contra ne
  let fee := faceSaddleBCharge P r t d.peaks.bPeak s
  have nonpos (l : List (Fin n)) (lc : l ∈ C.toFinset) : fee l ≤ 0 := by
    have lC := List.mem_toFinset.mp lc
    let f : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lC]))⟩
    obtain ⟨rim⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none (show f.val ∈ C from lC)
    obtain ⟨F⟩ := rim.frame part ac bc cc lC
    exact (p.saddle_B_C_charge_nonpositive part ac bc cc qa qb qc ra sq saddle none
      closed ct cf atSaddle outT outH F lC).1
  have point (l : List (Fin n)) (lc : l ∈ C.toFinset) :
      fee l ≤ (if l = g then (-1 : ℤ) else 0) + (if l = q then -1 else 0) := by
    by_cases e : l = g
    · subst l
      simp [ne]
      exact Int.le_sub_one_of_lt gn
    by_cases f : l = q
    · subst l
      simp [e]
      exact Int.le_sub_one_of_lt qn
    simpa [e,f] using nonpos l lc
  have sum := Finset.sum_le_sum point
  have cnd : C.Nodup := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',
    if_pos (List.mem_toFinset.mpr gc),if_pos (List.mem_toFinset.mpr qc')] at sum
  have floor := p.saddle_B_charge_floor part ac bc cc qa qb qc ra sq saddle none
    closed ct cf atSaddle tailSaddle outT outH M paired
  change -1 ≤ (C.map fee).sum at floor
  rw [←List.sum_toFinset _ cnd] at floor
  change -1 ≤ (∑ l ∈ C.toFinset, fee l) at floor
  omega

set_option maxHeartbeats 1100000 in
/-- A kept B face in the old B component at the saddle cutoff leads
to a kept C face with negative B component charge. -/
theorem PureIntegerCapped.saddle_kept_B_yields_negative_C
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {b : Face G} (bB : b.val ∈ B) (bh : height P r (corner b) = height P r (corner t))
    (bs : s b = true) {v : Fin n} (vb : v ∈ b.val)
    (vB : Via (fun z => height P r (corner t) < height P r z) (center v) (corner d.peaks.bPeak)) :
    ∃ c : Face G, c.val ∈ C ∧ height P r (corner c) = height P r (corner t) ∧
      MainLayerArc P d.orientation r (i.val+1) b c ∧ faceSaddleBCharge P r t d.peaks.bPeak s c.val = -1 := by
  classical
  let h := i.val+1
  let Q := d.orientation
  let D (z : Site G) := height P r (corner t) < height P r z
  have tA := main_class_A_iff.mp ((saddle_root_color P r (classColor A B)
    (classColor_proper part ac bc cc) saddle).trans (main_class_A_iff.mpr ra))
  have bt : b ≠ t := fun eq => main_A_not_B part tA (eq ▸ bB)
  obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have br : arity P r b = 1 := by
    have nz : arity P r b ≠ 0 := by
      intro eq
      rcases (d.peaks.vacancies b).mp eq with eq|eq|eq
      · rw [eq,root_height] at bh
        omega
      · rw [eq] at bh
        have := d.peaks.aAbove
        omega
      · rw [eq] at bh
        have := d.peaks.bAbove
        omega
    have lt : ¬2 ≤ arity P r b := fun two => bt (unique b two)
    omega
  have bAt : height P r (corner b) = 6*h := bh.trans atSaddle.symm
  obtain ⟨e,⟨ep,et⟩⟩ := (oriented_ports_of_regular d.compatible br bAt).1.exists
  let c := head Q e
  have col := d.cyclic e
  rw [et,main_class_B part bB] at col
  have cC : c.val ∈ C := (main_class_C_iff part).mp col
  have bSide : b ∈ sides e := et ▸ main_tail_side Q e
  have cSide : c ∈ sides e := by rw [main_sides Q]; simp [c]
  have cAt : height P r (corner c) = 6*h := positive_arc_layer P r h ep c cSide
  have cHeight : height P r (corner c) = height P r (corner t) := cAt.trans atSaddle
  have allFixed (x : Fin n) (xb : x ∈ b.val) : d.f x = initial P r x := by
    by_cases low : level P r x < h
    · exact d.fixed x (by unfold h at low; omega)
    have hi : D (center x) := by
      change height P r (corner t) < _
      rw [←atSaddle]
      exact (height_level_high_iff P r h x).mpr (Nat.le_of_not_gt low)
    have xB := (d.peaks.cover _ hi).resolve_left
      (fun xA => d.peaks.high_rim_not_split P r bt xb vb xA vB)
    exact d.peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq saddle none
      d.uses d.fixed xB
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  obtain ⟨back,_,backTail,_,_,ports⟩ :=
    p.path.missed_ports d.compatible d.binary (repaired_natural d (by omega)) sections closed outT outH
  have cs : s c = true := by
    cases side : s c
    · have hit : 0 < load P (integerSection d.f h) e := by rwa [integer_section_unchanged P r allFixed bSide]
      have cross : BondEdge s e := (crosses_iff (Q := Q) e).mpr (by change s (tail Q e) ≠ s c; simp [Q,et,bs,side])
      rcases (ports e).mp ⟨cross,integer_section_retains P d.binary hit⟩ with eq|eq
      · have removedA : (tail Q (p.path.removed i)).val ∈ A := by
          change (tail Q (p.path.removed i)).val ∈ A
          rw [p.sameRemoved]
          exact (d.route.port i).1
        have same := et.symm.trans (congrArg (tail Q) eq)
        exact (main_A_not_B part (same ▸ removedA) bB).elim
      · exact (Bool.false_ne_true (backTail.symm.trans (eq ▸ (et.symm ▸ bs)))).elim
    · rfl
  obtain ⟨F₀⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none cC
  obtain ⟨F⟩ := F₀.frame part ac bc cc cC
  have cReg := C_regular_330 P r part ac bc cc qa qb qc ra sq cC
  have H := F.integer_heights part ac bc cc qa qb qc ra sq none
  obtain ⟨⟨it,ih⟩,_⟩ := F.oriented_ports part cC d.cyclic
  have cIn : c ∈ sides F.bIn.edge := by rw [F.bIn.sidesEq]; simp
  have eEq : F.bIn.edge = e :=
    (oriented_ports_of_regular d.compatible cReg cAt).2.unique
      ⟨main_layer_of_selected P r H.bInSelected cIn cAt,ih⟩ ⟨ep,rfl⟩
  have biEq : F.bIn.other = b := it.symm.trans ((congrArg (tail Q) eEq).trans et)
  obtain ⟨xg,_,xHi⟩ := (high_mem P r).mp F.rim.xUp
  have xb : F.rim.x ∈ b.val := biEq ▸ F.bIn.xOther
  have xD : D (center F.rim.x) := by unfold D; omega
  have xB : Via D (center F.rim.x) (corner d.peaks.bPeak) :=
    (d.peaks.cover _ xD).resolve_left (fun a => d.peaks.high_rim_not_split P r bt xb vb a vB)
  have ct' : c ≠ t := fun eq => (main_C_not_AB part cC).1 (eq.symm ▸ tA)
  obtain ⟨wg,_,wHi⟩ := (high_mem P r).mp F.rim.wUp
  have wD : D (center F.rim.w) := by unfold D; omega
  have wB : Via D (center F.rim.w) (corner d.peaks.bPeak) :=
    (d.peaks.cover _ wD).resolve_left (fun a => d.peaks.high_rim_not_split P r ct' wg xg a xB)
  exact ⟨c,cC,cHeight,⟨e,ep,et,rfl⟩,
    (p.saddle_B_C_charge_nonpositive part ac bc cc qa qb qc ra sq saddle none
      closed ct cf atSaddle outT outH F cC).2 cHeight cs wB (biEq.symm ▸ bs)⟩

/-- The B side of an actual matched saddle cut cannot retain two
different B faces on the original saddle level. -/
theorem PureIntegerCapped.saddle_kept_B_unique
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v))
    {b b' : Face G} (bB : b.val ∈ B) (b'B : b'.val ∈ B)
    (bh : height P r (corner b) = height P r (corner t))
    (b'h : height P r (corner b') = height P r (corner t))
    (bs : s b = true) (b's : s b' = true)
    {v v' : Fin n} (vb : v ∈ b.val) (v'b' : v' ∈ b'.val)
    (vB : Via (fun z => height P r (corner t) < height P r z) (center v) (corner d.peaks.bPeak))
    (v'B : Via (fun z => height P r (corner t) < height P r z) (center v') (corner d.peaks.bPeak)) :
    b = b' := by
  obtain ⟨c,cC,ch,⟨e,ep,et,eh⟩,neg⟩ :=
    p.saddle_kept_B_yields_negative_C part ac bc cc qa qb qc ra sq saddle none
      closed ct cf atSaddle outT outH bB bh bs vb vB
  obtain ⟨c',c'C,_,⟨e',e'p,e't,e'h⟩,neg'⟩ :=
    p.saddle_kept_B_yields_negative_C part ac bc cc qa qb qc ra sq saddle none
      closed ct cf atSaddle outT outH b'B b'h b's v'b' v'B
  have cEq : c = c' := Subtype.ext (p.saddle_B_negative_C_unique part ac bc cc qa qb qc ra sq
    saddle none closed ct cf atSaddle tailSaddle outT outH M paired cC c'C
    (by rw [neg]; decide) (by rw [neg']; decide))
  have reg := C_regular_330 P r part ac bc cc qa qb qc ra sq cC
  have ports := oriented_ports_of_regular d.compatible reg (ch.trans atSaddle.symm)
  have eEq := ports.2.unique ⟨ep,eh⟩ ⟨e'p,e'h.trans cEq.symm⟩
  exact et.symm.trans ((congrArg (tail d.orientation) eEq).trans e't)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.layer_core_charge_formula
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.saddle_B_rise

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_B_cutoff_core_charge

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_B_C_charge_nonpositive

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_B_charge_floor

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_B_negative_C_unique

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_kept_B_yields_negative_C

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_kept_B_unique

#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_B_charge_sum
