import HeZhangSphere.Split330IntegerHighCap
import HeZhangSphere.Branch330MainPathCLinks

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open private length_four from HeZhangSphere.Branch330MainPathCRim
open private missing_corner_wedge from HeZhangSphere.Branch330MainPathBridge
open private side_height_of_white_high side_height_of_black_low edge_between_hi_black_low_white
  from HeZhangSphere.Branch330MainPathCHeight

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

theorem integer_C_high_centers
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : ∀ v : Fin n, ¬Critical P r (center v))
    {g : Face G} (gC : g.val ∈ C) :
    g.val.length = 6 ∧ ∃ (w x y : Fin n), x ≠ y ∧
      w ∈ highs P r g true ∧ Touch g.val w x ∧ Touch g.val w y ∧
      (∀ z, z ∈ highs P r g true ↔ z = w) ∧
      ∀ z, z ∈ highs P r g false ↔ z = x ∨ z = y := by
  classical
  have len := (G.facial _ (List.mem_toFinset.mp g.property)).2
  have not4 : g.val.length ≠ 4 := by
    intro e
    have cnt : 0 < squares C := List.countP_pos_iff.mpr ⟨g.val,gC,by simp [e]⟩
    omega
  have six : g.val.length = 6 := by omega
  have notA := (main_C_not_AB part gC).1
  have reg := C_regular_330 P r part ac bc cc qa qb qc ra sq gC
  have cap := caps P r g
  have posB : 0 < (highs P r g false).length := by unfold arity at reg; omega
  obtain ⟨z,zh⟩ := List.exists_mem_of_length_pos posB
  obtain ⟨zg,zb,zup⟩ := (high_mem P r).mp zh
  have posW : ∃ w, w ∈ highs P r g true := by
    exact Classical.byContradiction (fun absent => by
      apply C_no_high_wedge_of_no_fractional P r part ac bc cc qa qb qc ra sq none gC
      refine ⟨zb,zg,zup,?_⟩
      intro w t
      have wg := (touch_ends t).2
      have white : P.part w = true := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) t),zb]
      have noHi : ¬height P r (corner g) < height P r (center w) :=
        fun hi => absent ⟨w,(high_mem P r).mpr ⟨wg,white,hi⟩⟩
      exact lt_of_le_of_ne (le_of_not_gt noHi) (radial_ne P r wg))
  obtain ⟨w,wh⟩ := posW
  obtain ⟨wg,ww,wu⟩ := (high_mem P r).mp wh
  have onlyW (v : Fin n) : v ∈ highs P r g true ↔ v = w := by
    refine ⟨fun vh => ?_,fun e => e ▸ wh⟩
    exact Classical.byContradiction (fun neq => by
      obtain ⟨vg,vw,vu⟩ := (high_mem P r).mp vh
      have same := two_high_color P r (classColor A B) (classColor_proper part ac bc cc)
        vg wg neq vw ww vu wu
      exact notA (main_class_A_iff.mp (same.trans (main_class_A_iff.mpr ra))))
  have whiteCount : (highs P r g true).length = 1 := by
    have uniq : (highs P r g true).Nodup := (G.facial _ (List.mem_toFinset.mp g.property)).1.filter _
    have sub := packing_length _ [w] uniq (fun v hv => by simp [(onlyW v).mp hv])
    simp at sub
    have pos := List.length_pos_of_mem wh
    omega
  have blackCount : (highs P r g false).length = 2 := by
    unfold arity at reg
    omega
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp g.property) wg
  have black (v : Fin n) (t : Touch g.val w v) : v ∈ highs P r g false := by
    have vn := touch_adj (List.mem_toFinset.mp g.property) t
    have vb : P.part v = false := by simp [P.cross _ _ vn,ww]
    have vg := (touch_ends t).2
    exact (high_mem P r).mpr ⟨vg,vb,white_high_black_high P r (G.symmetric _ _ vn) vb wu vg wg⟩
  have onlyB (v : Fin n) : v ∈ highs P r g false ↔ v = x ∨ v = y := by
    refine ⟨fun vh => ?_,fun h => h.elim (fun e => e ▸ black x tx) (fun e => e ▸ black y ty)⟩
    exact Classical.byContradiction (fun no => by
      have vx : v ≠ x := fun e => no (.inl e)
      have vy : v ≠ y := fun e => no (.inr e)
      have c := packing_length [v,x,y] (highs P r g false) (by simp [vx,vy,xy])
        (by simp [vh,black x tx,black y ty])
      simp [blackCount] at c)
  exact ⟨six,w,x,y,xy,wh,tx,ty,onlyW,onlyB⟩

theorem integer_C_rim (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : ∀ v : Fin n, ¬Critical P r (center v))
    {g : Face G} (gC : g.val ∈ C) :
    Nonempty (CStarRim P r g) := by
  classical
  obtain ⟨six,w,i,j,ij,wh,ti,tj,onlyW,onlyB⟩ :=
    integer_C_high_centers P r part ac bc cc qa qb qc ra sq none gC
  obtain ⟨wg,white,_⟩ := (high_mem P r).mp wh
  have fst : (darts g.val).map Prod.fst = g.val := by
    unfold darts
    apply List.map_fst_zip
    dsimp only [List.rotateLeft]
    split <;> simp
    omega
  obtain ⟨⟨w',x⟩,wx,ew⟩ := List.mem_map.mp (fst.symm ▸ wg)
  change w' = w at ew
  subst w'
  obtain ⟨tail,face,dartsPerm⟩ := start_at_dart (by omega : 2 ≤ g.val.length) wx
  have size := face.length_eq
  simp [six] at size
  obtain ⟨u,z,v,y,rfl⟩ := length_four (by omega : tail.length = 4)
  let rim := [w,x,u,z,v,y]
  have td {a b : Fin n} (t : (a,b) ∈ darts rim) : Touch g.val a b :=
    Or.inl (dartsPerm.mem_iff.mp t)
  have wx' : Touch g.val w x := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have xu : Touch g.val x u := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have uz : Touch g.val u z := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have zv : Touch g.val z v := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have vy : Touch g.val v y := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have yw : Touch g.val y w := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have member {a : Fin n} (h : a ∈ rim) : a ∈ g.val := face.mem_iff.mp h
  have nodup := face.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp g.property)).1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nodup
  have mg := List.mem_toFinset.mp g.property
  have xBlack : P.part x = false := by simp [P.cross _ _ (touch_adj mg wx'),white]
  have yBlack : P.part y = false := by simp [P.cross _ _ (touch_adj mg yw.symm),white]
  have uWhite : P.part u = true := by simp [P.cross _ _ (touch_adj mg xu),xBlack]
  have vWhite : P.part v = true := by simp [P.cross _ _ (touch_adj mg vy.symm),yBlack]
  have zBlack : P.part z = false := by simp [P.cross _ _ (touch_adj mg uz),uWhite]
  have xUp := (onlyB x).mpr (Disk.two_rim_options ti tj ij wx')
  have yUp := (onlyB y).mpr (Disk.two_rim_options ti tj ij yw.symm)
  have uLow : height P r (center u) < height P r (corner g) := by
    have ug := member (by simp [rim] : u ∈ rim)
    exact lt_of_le_of_ne (le_of_not_gt (fun hi => nodup.1.2.1
      (((onlyW u).mp ((high_mem P r).mpr ⟨ug,uWhite,hi⟩)).symm))) (radial_ne P r ug)
  have vLow : height P r (center v) < height P r (corner g) := by
    have vg := member (by simp [rim] : v ∈ rim)
    exact lt_of_le_of_ne (le_of_not_gt (fun hi => nodup.1.2.2.2.1
      (((onlyW v).mp ((high_mem P r).mpr ⟨vg,vWhite,hi⟩)).symm))) (radial_ne P r vg)
  have zLow : height P r (center z) < height P r (corner g) := by
    have zg := member (by simp [rim] : z ∈ rim)
    refine lt_of_le_of_ne (le_of_not_gt (fun hi => ?_)) (radial_ne P r zg)
    have zm := (onlyB z).mp ((high_mem P r).mpr ⟨zg,zBlack,hi⟩)
    have xm := (onlyB x).mp xUp
    have ym := (onlyB y).mp yUp
    have xy : x ≠ y := by tauto
    have zx : z ≠ x := by
      intro e
      have ex : x ≠ z := by tauto
      exact ex e.symm
    have zy : z ≠ y := by tauto
    rcases xm with xi|xj <;> rcases ym with yi|yj <;> rcases zm with zi|zj <;> aesop
  exact ⟨⟨w,x,u,z,v,y,face,wx',xu,uz,zv,vy,yw,wh,xUp,yUp,uWhite,vWhite,zBlack,uLow,vLow,zLow⟩⟩


private theorem A_wedge_cannot_join_B
    {t g : Face G} (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v : Fin n, ¬Critical P r (center v))
    (gA : g.val ∈ A)
    (gB : Via (fun z => height P r (corner t) < height P r z) (corner g) (corner peaks.bPeak))
    {v : Fin n} (wed : HighWedge P r g v) : False := by
  obtain ⟨last,strand⟩ := wedge_strand P r wed
  have ends := strand.endpoint P r (classColor A B) (classColor_proper part ac bc cc)
  cases last with
  | center x => exact no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none x ends
  | corner q =>
    have qA := (main_class_A_iff (B := B)).mp (ends.1.trans (main_class_A_iff.mpr gA))
    have path := strand_above P r strand gB.1
    have qr : q ≠ r := by
      intro eq
      have h := (via_symm path).1
      change height P r (corner t) < height P r (corner q) at h
      rw [eq,root_height] at h
      omega
    rcases ((peaks.vacancies q).mp ends.2).resolve_left qr with eq|eq
    · exact peaks.separate (eq ▸ (show Via _ (corner q) (corner peaks.bPeak) from
        ⟨(via_symm path).1,(via_symm path).2.trans gB.2⟩))
    · exact main_A_not_B part qA (eq.symm ▸ peaks.bColor)

/-- In a strict upper B-component C star both downward neighbors drop
one layer. The B neighbor on the upper half-rim rises one layer. -/
theorem CStarFrame.integer_upper_heights
    {t g : Face G} {P : Bipartition G} {r : Face G}
    (F : CStarFrame P r g A B) (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v : Fin n, ¬Critical P r (center v)) (integer : 2 ≤ arity P r t)
    (gC : g.val ∈ C)
    (gB : Via (fun z => height P r (corner t) < height P r z) (corner g) (corner peaks.bPeak)) :
    CStarHeights F ∧ height P r (corner F.bDrop.other)+6 = height P r (corner g) := by
  obtain ⟨wg,ww,wh⟩ := (high_mem P r).mp F.rim.wUp
  obtain ⟨xg,xb,xh⟩ := (high_mem P r).mp F.rim.xUp
  obtain ⟨yg,yb,yh⟩ := (high_mem P r).mp F.rim.yUp
  have ug := (touch_ends F.rim.xu).2
  have vg := (touch_ends F.rim.vy).1
  have zg := (touch_ends F.rim.uz).2
  have bj := edge_between_hi_black_low_white F.bIn xb F.rim.uWhite xg ug xh F.rim.uLow
  have ao := edge_between_hi_black_low_white F.aOut.flip yb F.rim.vWhite yg vg yh F.rim.vLow
  have levelS {x y : Fin n} (d : RimSide g x y) (hit : selected P r d.edge) :
      height P r (corner d.other) = height P r (corner g) := by
    have on : g ∈ sides d.edge := by rw [d.sidesEq]; simp
    have alt : d.other ∈ sides d.edge := by rw [d.sidesEq]; simp
    exact (selected_at_height P r hit alt).trans (selected_at_height P r hit on).symm
  obtain ⟨u,v,uv,loU,loV,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none integer
  let D (z : Site G) := height P r (corner t) < height P r z
  have gHi : D (corner g) := gB.1
  have bRise := (side_height_of_white_high P r wg F.bRise.yOther ww wh).resolve_left (fun eq => by
    have qData (q : Face G) (wq : F.rim.w ∈ q.val) (qg : q ≠ g) (qb' : q ≠ F.bRise.other)
        (qh : height P r (corner q) = height P r (corner g)+6) :
        q.val ∈ A ∧ Via D (corner q) (corner peaks.bPeak) := by
      have all : q.val ∈ A ∨ q.val ∈ B ∨ q.val ∈ C := by
        simpa [or_assoc] using part.mem_iff.mpr (List.mem_toFinset.mp q.property)
      have qA := (all.resolve_right (fun h => h.elim
        (fun qB => qb' (Subtype.ext (common_vertex_unique (cover_separates bc)
          qB F.bRiseB wq F.bRise.yOther)))
        (fun qC => qg (Subtype.ext (common_vertex_unique (cover_separates cc)
          qC gC wq wg)))))
      have wB := peaks.rim_in_B_component P r gB wg
      have qHi : D (corner q) := by unfold D at gHi ⊢; omega
      exact ⟨qA,⟨qHi,(Relation.ReflTransGen.single ⟨Spoke.out wq,qHi,wB.1⟩).trans wB.2⟩⟩
    have reg (q : Face G) (wq : F.rim.w ∈ q.val) (qg : q ≠ g) (qb' : q ≠ F.bRise.other)
        (qh : height P r (corner q) = height P r (corner g)+6) : arity P r q = 1 := by
      obtain ⟨qA,path⟩ := qData q wq qg qb' qh
      have qHi : height P r (corner t) < height P r (corner q) := path.1
      have q0 : arity P r q ≠ 0 := by
        intro zero
        rcases (peaks.vacancies q).mp zero with e|e|e
        · rw [e,root_height] at qHi; omega
        · exact peaks.separate (e ▸ path)
        · exact main_A_not_B part qA (e.symm ▸ peaks.bColor)
      have qt : q ≠ t := fun e => by rw [e] at qHi; omega
      have lt := Nat.lt_of_not_ge (fun h => qt (unique q h))
      omega
    obtain ⟨q,z,wq,qg,qb',qh,wed⟩ := missing_corner_wedge P r wg F.bRise.yOther
      F.bRise.ne.symm ww eq.symm wh (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none _) reg
    obtain ⟨qA,path⟩ := qData q wq qg qb' qh
    exact A_wedge_cannot_join_B P r peaks part ac bc cc qa qb qc ra sq none qA path wed)
  have aDrop := (side_height_of_black_low P r zg F.aDrop.yOther F.rim.zBlack F.rim.zLow).resolve_left
    (fun eq => main_A_no_equal_low P r part ac bc cc ra F.aDropA F.aDrop.ne F.aDrop.yOther zg
      F.rim.zBlack (eq.symm ▸ F.rim.zLow) eq)
  have bDrop := (side_height_of_black_low P r zg F.bDrop.xOther F.rim.zBlack F.rim.zLow).resolve_left
    (fun eq => by
      obtain ⟨a,za,ah⟩ := black_has_low_corner P r F.rim.zBlack
      have rad := height_of_radius P r zg
      have zLow := F.rim.zLow
      simp [phase,F.rim.zBlack] at rad
      have ag : a ≠ g := fun e => by rw [e] at ah; omega
      have ab : a ≠ F.bDrop.other := fun e => by rw [e,eq] at ah; omega
      have f : Fan P r a F.rim.z := by
        refine ⟨F.rim.zBlack,za,fun q zq ne => ?_⟩
        rcases triangle_faces za zg F.bDrop.xOther ag ab F.bDrop.ne.symm zq with e|e|e
        · exact (ne e).elim
        · rw [e]; omega
        · rw [e,eq]; omega
      have gm := height_mod P r (corner g)
      have tm := height_mod P r (corner t)
      simp [phase] at gm tm
      unfold D at gHi
      exact double_integer_no_fan P r sq integer uv loU loV (by omega) f)
  exact ⟨⟨side_height_of_white_high P r wg F.aRise.xOther ww wh,levelS F.bIn bj,
    aDrop,.inr bDrop,levelS F.aOut ao,bRise,bj,ao⟩,bDrop⟩

theorem CStarFrame.rise_out_distinct {P : Bipartition G} {r g : Face G}
    (F : CStarFrame P r g A B) : F.aRise.other ≠ F.aOut.other := by
  intro eq
  have sideEq : sides F.aRise.edge = sides F.aOut.edge := by
    rw [F.aRise.sidesEq,F.aOut.sidesEq,eq]
  have eEq := sides_injective sideEq
  have nd := F.rim.face.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp g.property)).1
  have far : F.rim.w ≠ F.rim.v ∧ F.rim.w ≠ F.rim.y ∧ F.rim.v ≠ F.rim.y := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd
    tauto
  have w := F.aRise.xEdge
  have v := F.aOut.xEdge
  have y := F.aOut.yEdge
  rw [eEq] at w
  rcases w with w|w <;> rcases v with v|v <;> rcases y with y|y <;>
    first | exact far.1 (w.symm.trans v) | exact far.2.1 (w.symm.trans y) | exact far.2.2 (v.symm.trans y)

theorem CStarFrame.integer_upper_charge_cases
    {P : Bipartition G} {r t g : Face G}
    (F : CStarFrame P r g A B) (peaks : IntegerPeakPair P r t A B)
    (H : CStarHeights F) (bDrop : height P r (corner F.bDrop.other)+6 = height P r (corner g))
    (part : (A ++ B ++ C).Perm G.faces) {s : Face G → Bool} {h : ℕ}
    (upper : height P r (corner t) < 6*h)
    (below : ∀ q, height P r (corner q) < 6*h → s q = false)
    (above : ∀ q, 6*h < height P r (corner q) →
      Via (fun z => height P r (corner t) < height P r z) (corner q) (corner peaks.bPeak) →
      s q = true)
    (sg : s g = true)
    (gB : Via (fun z => height P r (corner t) < height P r z) (corner g) (corner peaks.bPeak)) :
    faceHighCharge P s g.val =
      if height P r (corner g) = 6*h then
        shoreMark s F.aRise.other * (1 - shoreMark s F.bIn.other) - shoreMark s F.aOut.other
      else if height P r (corner g) = 6*(h+1) then
        -((1 - shoreMark s F.aDrop.other)*(1 - shoreMark s F.bDrop.other))
      else 0 := by
  let D (z : Site G) := height P r (corner t) < height P r z
  have near {v : Fin n} {q : Face G} (vg : v ∈ g.val) (vq : v ∈ q.val)
      (qHi : 6*h < height P r (corner q)) : shoreMark s q = 1 := by
    have vPath := peaks.rim_in_B_component P r gB vg
    have hq : D (corner q) := upper.trans qHi
    have qPath : Via D (corner q) (corner peaks.bPeak) :=
      ⟨hq,(Relation.ReflTransGen.single ⟨Spoke.out vq,hq,vPath.1⟩).trans vPath.2⟩
    simp [shoreMark,above q qHi qPath]
  have gmod := height_mod P r (corner g)
  simp [phase] at gmod
  obtain ⟨wg,_,_⟩ := (high_mem P r).mp F.rim.wUp
  obtain ⟨xg,_,_⟩ := (high_mem P r).mp F.rim.xUp
  obtain ⟨yg,_,_⟩ := (high_mem P r).mp F.rim.yUp
  have zg := (touch_ends F.rim.uz).2
  have lowG : 6*h ≤ height P r (corner g) := by
    by_contra! lt
    exact Bool.false_ne_true ((below g lt).symm.trans sg)
  rw [F.charge_formula part]
  have one : shoreMark s g = 1 := by simp [shoreMark,sg]
  rw [one,one_mul]
  by_cases same : height P r (corner g) = 6*h
  · have ad := below _ (by have := H.aDrop; omega : height P r (corner F.aDrop.other) < 6*h)
    have bd := below _ (by omega : height P r (corner F.bDrop.other) < 6*h)
    have br := near wg F.bRise.yOther (by have := H.bRise; omega)
    rw [if_pos same,br,show shoreMark s F.aDrop.other = 0 by simp [shoreMark,ad],
      show shoreMark s F.bDrop.other = 0 by simp [shoreMark,bd]]
    ring
  · rw [if_neg same]
    have hi : 6*h < height P r (corner g) := by omega
    have br := near wg F.bRise.yOther (by have := H.bRise; omega)
    have ar := near wg F.aRise.xOther (by rcases H.aRise with e|e <;> omega)
    have bi := near xg F.bIn.xOther (by have := H.bIn; omega)
    have ao := near yg F.aOut.yOther (by have := H.aOut; omega)
    rw [br,ar,bi,ao]
    by_cases plus : height P r (corner g) = 6*(h+1)
    · rw [if_pos plus]; ring
    · have high : 6*(h+1) < height P r (corner g) := by omega
      have ad := near zg F.aDrop.yOther (by have := H.aDrop; omega)
      have bd := near zg F.bDrop.xOther (by omega)
      simp [plus,ad,bd]

theorem CStarFrame.integer_lower_ab_port {P Q : Bipartition G} {r g : Face G} (F : CStarFrame P r g A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : ∀ v : Fin n, ¬Critical P r (center v))
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {h : ℕ} (lev : height P r (corner g) = 6*(h+1))
    (aLev : height P r (corner F.aDrop.other) = 6*h)
    (bLev : height P r (corner F.bDrop.other) = 6*h) :
    ∃ e : Edge G, atVertex F.rim.z e ∧ 0 < load P (layerPotential P r h) e ∧
      tail Q e = F.aDrop.other ∧ head Q e = F.bDrop.other := by
  classical
  let a := F.aDrop.other
  let b := F.bDrop.other
  let z := F.rim.z
  have ab : F.aDrop.other ≠ F.bDrop.other := fun eq =>
    main_A_not_B part F.aDropA (eq.symm ▸ F.bDropB)
  obtain ⟨e,ze,es⟩ := incident_dual_edge F.aDrop.yOther F.bDrop.xOther ab
  have as : a ∈ sides e := by rw [es]; simp [a,b]
  have bs : b ∈ sides e := by rw [es]; simp [a,b]
  have hz : h ≤ level P r z := by
    have ga := height_of_radius P r (touch_ends F.rim.uz).2
    have lo := F.rim.zLow
    simp only [phase,F.rim.zBlack,Bool.false_eq_true,if_false,lev] at ga lo
    unfold level
    change h ≤ height P r (center F.rim.z) / 6
    omega
  have lower {y : Fin n} (yw : P.part y = true) (ya : y ∈ a.val) (yb : y ∈ b.val) :
      level P r y < h := by
    have no := AB_no_equal_high_of_no_fractional P r part ac bc cc qa qb qc ra sq none
      F.aDropA F.bDropB ya yb yw
    have noHigh : ¬ height P r (corner a) < height P r (center y) := by
      intro hi
      exact no hi (aLev.trans bLev.symm)
    have ry := height_of_radius P r ya
    simp only [phase,yw,if_true,a,aLev] at ry
    unfold level
    change ¬ height P r (corner F.aDrop.other) < height P r (center y) at noHigh
    rw [aLev] at noHigh
    omega
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have pos : 0 < load P (layerPotential P r h) e := by
    rw [layer_load]
    rcases ze with zs|zt
    · have yw : P.part (dst G e) = true := by
        simpa [zs,F.rim.zBlack,z] using P.cross _ _ adj
      have hl := lower yw (side_contains as).2 (side_contains bs).2
      simp [show h ≤ level P r (src G e) from zs.symm ▸ hz,not_le_of_gt hl]
    · have yw : P.part (src G e) = true := by
        simpa [zt,F.rim.zBlack,z] using P.cross _ _ (G.symmetric _ _ adj)
      have hl := lower yw (side_contains as).1 (side_contains bs).1
      simp [show h ≤ level P r (dst G e) from zt.symm ▸ hz,not_le_of_gt hl]
  have aCol := (main_class_A_iff (B := B)).mpr F.aDropA
  have bCol := (main_class_B_iff part).mpr F.bDropB
  exact ⟨e,ze,pos,main_oriented_edge Q step es aCol (by simpa using bCol)⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_C_rim

#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.integer_upper_heights

#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.integer_upper_charge_cases

#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.integer_lower_ab_port
