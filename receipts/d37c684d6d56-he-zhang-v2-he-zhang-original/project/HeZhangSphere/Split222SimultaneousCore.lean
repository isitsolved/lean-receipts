import HeZhangSphere.Split222SimultaneousBridge
import HeZhangSphere.CutVertex

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Seam
open Branch330 (highComponent highComponent_iff highComponent_of_step)
open private Branch330.height_level_high_iff Branch330.rim_in_high_component
  from HeZhangSphere.Branch330IntegerLowCharge
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem first_move_of_integer_landing {q g : Face G} {u w : Fin n}
    (landing : Lands P r q u (.integer g w)) :
    ∃ t z, Inward P r q t u z := by
  have first {t : Face G} {v : Fin n} (tr : Track P r q u t v) :
      (t = q ∧ v = u) ∨ ∃ p z, Inward P r q p u z := by
    induction tr with
    | start => exact .inl ⟨rfl,rfl⟩
    | step _ a _ ih =>
      rcases ih with ⟨rfl,rfl⟩|done
      · exact .inr ⟨_,_,a⟩
      · exact .inr done
  cases landing with
  | integer track move _ =>
    rcases first track with ⟨rfl,rfl⟩|done
    · exact ⟨_,_,move⟩
    · exact done

/-- The two original gate tips of a six-edge common high component
are leaves. Removing them exposes exactly the common peak face,
which is a square. -/
theorem simultaneous_six_core_square {q t g : Face G} {u v w₁ w₂ a : Fin n} {L : ℕ}
    (sq : r.val.length = 4) (pos : 0 < L)
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qH : height P r (corner q) = 6*L) (tH : height P r (corner t) = 6*L)
    (lq : Lands P r q u (.integer g w₁)) (lt : Lands P r t v (.integer g w₂))
    (ag : a ∈ g.val)
    (six : boundaryLength (G := G) (highComponent P r L a) = 6)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) :
    g.val.length = 4 ∧
    ∀ x, highComponent P r L a x = true ↔ x = u ∨ x = v ∨ x ∈ g.val := by
  classical
  let H := highComponent P r L a
  let R := fun x => H x && decide (x ≠ u) && decide (x ≠ v)
  obtain ⟨p,x,mq⟩ := first_move_of_integer_landing P r lq
  obtain ⟨j,y,mt⟩ := first_move_of_integer_landing P r lt
  have uv : u ≠ v := by
    rintro rfl
    obtain ⟨c,proper⟩ := face_three_color G
    exact qt (around_distinct G c proper mq.start.onFace mt.start.onFace
      ((saddle_root_color P r c proper qs).trans (saddle_root_color P r c proper ts).symm))
  have nonadj : u ∉ G.neighbors v := by
    intro vu
    have col := P.cross _ _ vu
    simp [mq.start.black,mt.start.black] at col
  obtain ⟨above,ua⟩ := integer_landing_common_component P r qH lq ag
  have va := (integer_landing_common_component P r tH lt ag).2
  have uHigh : L ≤ level P r u := (Branch330.height_level_high_iff P r L u).mp (qH ▸ mq.start.high)
  have vHigh : L ≤ level P r v := (Branch330.height_level_high_iff P r L v).mp (tH ▸ mt.start.high)
  have reverse {d : Fin n} (dh : L ≤ level P r d) (path : highComponent P r L d a = true) :
      H d = true := by
    apply (highComponent_iff P r).mpr
    refine ⟨dh,?_⟩
    apply Relation.ReflTransGen.symmetric ?_ ((highComponent_iff P r).mp path).2
    intro s t step
    exact ⟨G.symmetric _ _ step.1,step.2.2,step.2.1⟩
  have hu : H u = true := reverse uHigh ua
  have hv : H v = true := reverse vHigh va
  have on (z : Fin n) (zg : z ∈ g.val) : R z = true := by
    have hz : H z = true := Branch330.rim_in_high_component P r above ag zg
    have zu : z ≠ u := by
      rintro rfl
      have old := wedge_corners P r mq.start zg
      omega
    have zv : z ≠ v := by
      rintro rfl
      have old := wedge_corners P r mt.start zg
      omega
    simp [R,hz,zu,zv]
  have degree_leaf {b z : Fin n} {s p : Face G} (sm : height P r (corner s) = 6*L)
      (move : Inward P r s p b z) (hb : H b = true) :
      Disk.inwardDegree G R b = 1 := by
    have bl := (move.band P r).1
    have bL : level P r b = L := by omega
    have zl := move.flat
    have zh : H z = true := highComponent_of_step P r hb move.across (by omega)
    have zu : z ≠ u := fun eq => by
      have white := move.white
      rw [eq,mq.start.black] at white
      contradiction
    have zv : z ≠ v := fun eq => by
      have white := move.white
      rw [eq,mt.start.black] at white
      contradiction
    have zr : R z = true := by simp [R,zh,zu,zv]
    have eq : ((G.neighbors b).toFinset.filter (fun z => R z)) = {z} := by
      ext c
      simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_singleton]
      constructor
      · rintro ⟨bc,cr⟩
        by_contra cz
        have ch : H c = true := (by simpa [R,and_assoc] using (show R c = true from cr) :
          H c = true ∧ c ≠ u ∧ c ≠ v).1
        have cl := ((highComponent_iff P r).mp ch).1
        have eq := move.blackLegs c bc cz
        omega
      · rintro rfl
        exact ⟨move.across,zr⟩
    simp [Disk.inwardDegree,eq]
  have du := degree_leaf qH mq hu
  have dv := degree_leaf tH mt hv
  have uOut : R u = false := by simp [R]
  let S := Disk.adjoin R u
  have vOut : S v = false := by simp [S,Disk.adjoin,R,uv.symm]
  have dv' : Disk.inwardDegree G S v = 1 := (Disk.adjoin_degree_same nonadj).trans dv
  have eq : Disk.adjoin S v = H := by
    funext z
    by_cases zu : z = u
    · simp [S,Disk.adjoin,R,zu,hu]
    by_cases zv : z = v
    · simp [S,Disk.adjoin,R,zv,hv]
    simp [S,Disk.adjoin,R,zu,zv]
  have one := Disk.adjoin_perimeter (G := G) R u uOut
  have two := Disk.adjoin_perimeter (G := G) S v vOut
  rw [eq,dv',six] at two
  rw [du] at one
  have four : boundaryLength (G := G) R = 4 := by
    change boundaryLength (G := G) S + 2*1 = _ at one
    omega
  have inside : g.val.toFinset ⊆ vertices R := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,on z (List.mem_toFinset.mp hz)⟩
  have ic := Finset.card_le_card inside
  rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp g.property)).1] at ic
  have gg := (G.facial _ (List.mem_toFinset.mp g.property)).2
  have oldOut {z : Fin n} (low : level P r z < L) : R z = false := by
    have off : H z = false := Bool.eq_false_iff.mpr (fun hz =>
      (not_le_of_gt low) ((highComponent_iff P r).mp hz).1)
    simp [R,off]
  have rootSub : r.val.toFinset ⊆ vertices (fun z => !R z) := by
    intro z zr
    have ht := incident_height (P := P) (List.mem_toFinset.mp zr)
    have lo : level P r z < L := by
      unfold level
      cases c : P.part z <;> simp [phase,c] at ht <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [oldOut lo]⟩
  obtain ⟨z,wedge⟩ := saddle_has_wedge P r qs
  have zr : z ∉ r.val := by
    intro zr
    have qr : q ≠ r := by
      intro same
      rw [same,root_height] at qH
      omega
    obtain ⟨c,proper⟩ := face_three_color G
    exact qr (around_distinct G c proper wedge.1 zr (saddle_root_color P r c proper qs))
  have zl : level P r z < L := by unfold level; have := wedge.2.2.1; omega
  have outside : 5 ≤ (vertices (fun z => !R z)).card := by
    have sub : insert z r.val.toFinset ⊆ vertices (fun z => !R z) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [oldOut zl]⟩
      · exact rootSub hx
    have size := Finset.card_le_card sub
    rw [Finset.card_insert_of_not_mem (by simpa using zr),
      List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp r.property)).1,sq] at size
    omega
  obtain ⟨c,cs,cover|cover⟩ := Disk.square_cap_of_four_of_separation four (by omega) (by omega) sep noThree
  · have card : (vertices R).card = 4 := by
      rw [cover,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp c.property)).1,cs]
    have gFour : g.val.length = 4 := by omega
    have all := (Finset.eq_of_subset_of_card_le inside
      (by rw [card,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp g.property)).1,gFour])).symm
    refine ⟨gFour,fun z => ?_⟩
    have zOn : R z = true ↔ z ∈ g.val := by
      have eqv : z ∈ vertices R ↔ z ∈ g.val := by rw [all]; simp
      simpa [vertices] using eqv
    change H z = true ↔ _
    by_cases zu : z = u
    · simp [zu,hu]
    by_cases zv : z = v
    · simp [zv,hv]
    simpa [R,zu,zv] using zOn
  · rw [cover,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp c.property)).1,cs] at outside
    omega

/-- In the common square core, both outward tracks arrive at the peak
in one move and use its two different white ports. -/
theorem simultaneous_square_core_ports {q t g : Face G} {u v w₁ w₂ a : Fin n} {L : ℕ}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qH : height P r (corner q) = 6*L) (tH : height P r (corner t) = 6*L)
    (lq : Lands P r q u (.integer g w₁)) (lt : Lands P r t v (.integer g w₂))
    (core : ∀ x, highComponent P r L a x = true ↔ x = u ∨ x = v ∨ x ∈ g.val) :
    ∃ x y, x ≠ y ∧ Inward P r q g u x ∧ Inward P r t g v y := by
  obtain ⟨p,x,mq⟩ := first_move_of_integer_landing P r lq
  obtain ⟨j,y,mt⟩ := first_move_of_integer_landing P r lt
  have same {s d : Face G} {b z : Fin n}
      (ss : 2 ≤ arity P r s) (sH : height P r (corner s) = 6*L)
      (move : Inward P r s d b z) (bh : highComponent P r L a b = true) : d = g := by
    have band := (move.band P r).1
    have lev : L ≤ level P r z := by have eq := move.flat; omega
    have zh := highComponent_of_step P r bh move.across lev
    have zu : z ≠ u := fun eq => by
      have bad := move.white
      rw [eq,mq.start.black] at bad
      contradiction
    have zv : z ≠ v := fun eq => by
      have bad := move.white
      rw [eq,mt.start.black] at bad
      contradiction
    have zg : z ∈ g.val := ((core z).mp zh).resolve_left zu |>.resolve_left zv
    obtain ⟨c,proper⟩ := face_three_color G
    have dCol := (move.same_color P r c proper).symm.trans (saddle_root_color P r c proper ss)
    exact around_distinct G c proper move.target zg (dCol.trans (lq.integer_data P r c proper).2.2.symm)
  have pg := same qs qH mq ((core u).mpr (.inl rfl))
  have jg := same ts tH mt ((core v).mpr (.inr (.inl rfl)))
  subst p j
  have xy : x ≠ y := by
    rintro rfl
    obtain ⟨c,proper⟩ := face_three_color G
    have arityZero := (lq.integer_data P r c proper).2.1
    have endQ : Lands P r q u (.integer g x) := .integer (.start qs mq.start) mq arityZero
    have endT : Lands P r t v (.integer g x) := .integer (.start ts mt.start) mt arityZero
    exact qt (endQ.unique_origin P r endT).1
  exact ⟨x,y,xy,mq,mt⟩

/-- The original cap geometry available to a half-deficit repair.
The common component consists of the square peak and the two gates,
and the side components consist of the respective other high tips. -/
structure SameHeightHalfRepairCase (q t : Face G) where
  layer : ℕ
  positive : 0 < layer
  heightQ : height P r (corner q) = 6*(layer+1)
  heightT : height P r (corner t) = 6*(layer+1)
  peak : Face G
  peakSquare : peak.val.length = 4
  peakArity : arity P r peak = 0
  anchor : Fin n
  anchorOnPeak : anchor ∈ peak.val
  gateQ : Fin n
  gateT : Fin n
  whiteQ : Fin n
  whiteT : Fin n
  whiteDistinct : whiteQ ≠ whiteT
  moveQ : Inward P r q peak gateQ whiteQ
  moveT : Inward P r t peak gateT whiteT
  sideQ : Fin n
  sideT : Fin n
  sideQOnSaddle : sideQ ∈ highs P r q false
  sideTOnSaddle : sideT ∈ highs P r t false
  common : ∀ x, highComponent P r (layer+1) anchor x = true ↔
    x = gateQ ∨ x = gateT ∨ x ∈ peak.val
  sideQ_single : ∀ x, highComponent P r (layer+1) sideQ x = true ↔ x = sideQ
  sideT_single : ∀ x, highComponent P r (layer+1) sideT x = true ↔ x = sideT
  sideQ_outside : highComponent P r (layer+1) anchor sideQ = false
  sideT_outside : highComponent P r (layer+1) anchor sideT = false
  sides_apart : highComponent P r (layer+1) sideQ sideT = false

/-- The full same-height case reduces to constructing a forcing set
for the explicit square-core configuration. -/
theorem same_height_integer_forcing_or_square_core {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (equal : height P r (corner q) = height P r (corner t)) :
    cfSize G (2*A.length+B.length) ∨ Nonempty (SameHeightHalfRepairCase P r q t) := by
  rcases same_height_integer_forcing_or_small_caps P r part ac bc cc qa qb qc ra sq separated noThree
    qs ts qt equal with done|⟨K,g,a,b₁,b₂,pos,tH,_,ag,six,_,_,b₁out,b₂out,apart,single₁,single₂,bq,bt,u,v,w₁,w₂,lq,lt⟩
  · exact Or.inl done
  have qH := equal.trans tH
  obtain ⟨square,core⟩ := simultaneous_six_core_square P r sq (by omega) qt qs ts
    qH tH lq lt ag six separated noThree
  obtain ⟨x,y,xy,mq,mt⟩ := simultaneous_square_core_ports P r qt qs ts qH tH lq lt core
  obtain ⟨c,proper⟩ := face_three_color G
  have arityZero := (lq.integer_data P r c proper).2.1
  exact Or.inr ⟨⟨K,pos,qH,tH,g,square,arityZero,a,ag,u,v,x,y,xy,mq,mt,b₁,b₂,bq,bt,
    core,single₁,single₂,b₁out,b₂out,apart⟩⟩

/-- The incoming lower white at a saddle is incident to both of its
high black tips. These are the two possible terminal half-move ports. -/
theorem simultaneous_low_wedge_ports {q t : Face G} {z x y : Fin n}
    (sq : r.val.length = 4) (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (wedge : LowWedge P r q z)
    (hx : x ∈ highs P r q false) (hy : y ∈ highs P r q false) :
    Touch q.val z x ∧ Touch q.val z y := by
  classical
  obtain ⟨u,v,uv,tu,tv⟩ := two_neighbors (List.mem_toFinset.mp q.property) wedge.1
  have high {d : Fin n} (touch : Touch q.val z d) : d ∈ highs P r q false := by
    have black : P.part d = false := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) touch),wedge.2.1]
    exact (high_mem P r).mpr ⟨(touch_ends touch).2,black,wedge.2.2.2 _ touch⟩
  have port {d : Fin n} (hd : d ∈ highs P r q false) : Touch q.val z d := by
    by_cases du : d = u
    · exact du ▸ tu
    by_cases dv : d = v
    · exact dv ▸ tv
    have many := packing_length [d,u,v] (highs P r q false) (by simp [du,dv,uv])
      (by simp [hd,high tu,high tv])
    simp [simultaneous_high_black_count P r sq qt qs ts] at many
  exact ⟨port hx,port hy⟩

/-- In the square-core case the lower arrival of each saddle touches
both its common-cap gate and its side-cap tip. -/
theorem SameHeightHalfRepairCase.lower_ports {q t : Face G}
    (d : SameHeightHalfRepairCase P r q t)
    (sq : r.val.length = 4) (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) :
    ∃ z₁ z₂, LowWedge P r q z₁ ∧ LowWedge P r t z₂ ∧
      Touch q.val z₁ d.gateQ ∧ Touch q.val z₁ d.sideQ ∧
      Touch t.val z₂ d.gateT ∧ Touch t.val z₂ d.sideT := by
  obtain ⟨z₁,w₁⟩ := saddle_has_wedge P r qs
  obtain ⟨z₂,w₂⟩ := saddle_has_wedge P r ts
  have qg : d.gateQ ∈ highs P r q false := (high_mem P r).mpr
    ⟨d.moveQ.start.onFace,d.moveQ.start.black,d.moveQ.start.high⟩
  have tg : d.gateT ∈ highs P r t false := (high_mem P r).mpr
    ⟨d.moveT.start.onFace,d.moveT.start.black,d.moveT.start.high⟩
  obtain ⟨qMain,qSide⟩ := simultaneous_low_wedge_ports P r sq qt qs ts w₁ qg d.sideQOnSaddle
  obtain ⟨tMain,tSide⟩ := simultaneous_low_wedge_ports P r sq qt.symm ts qs w₂ tg d.sideTOnSaddle
  exact ⟨z₁,z₂,w₁,w₂,qMain,qSide,tMain,tSide⟩

/-- A singleton side component with a high black tip is an actual
fractional peak, with every incident corner at saddle altitude. -/
theorem simultaneous_single_side_peak {q : Face G} {b : Fin n} {L : ℕ}
    (qH : height P r (corner q) = 6*L) (bm : b ∈ highs P r q false)
    (single : ∀ x, highComponent P r L b x = true ↔ x = b) :
    CenterPeak P r b ∧ ∀ f : Face G, b ∈ f.val → height P r (corner f) = 6*L := by
  obtain ⟨bq,black,high⟩ := (high_mem P r).mp bm
  have hb : height P r (center b) = 6*L+2 := by
    have radius := height_of_radius P r bq
    simp [phase,black,qH] at radius
    omega
  have near {x : Fin n} (bx : x ∈ G.neighbors b) : level P r x < L := by
    apply lt_of_not_ge
    intro hi
    have on := (single b).mpr rfl
    have eq := (single x).mp (highComponent_of_step P r on bx hi)
    exact (G.simple b).2 (eq ▸ bx)
  have corners (f : Face G) (bf : b ∈ f.val) : height P r (corner f) = 6*L := by
    obtain ⟨x,_,_,tx,_⟩ := two_neighbors (List.mem_toFinset.mp f.property) bf
    have bx := touch_adj (List.mem_toFinset.mp f.property) tx
    have wh : P.part x = true := by simp [P.cross _ _ bx,black]
    have radB := height_of_radius P r bf
    have radW := height_of_radius P r (touch_ends tx).2
    simp [phase,black,hb] at radB
    simp [phase,wh] at radW
    have lo := near bx
    unfold level at lo
    omega
  refine ⟨⟨fun f bf => by rw [corners f bf,hb]; omega,?_⟩,corners⟩
  intro x bx
  have low := near bx
  unfold level at low
  omega

/-- Integration point for the half-deficit construction. The remaining
hypothesis applies only to the square core with two singleton caps. -/
theorem same_height_integer_exact_of_half_repair {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (equal : height P r (corner q) = height P r (corner t))
    (halfRepair : SameHeightHalfRepairCase P r q t → cfSize G (2*A.length+B.length)) :
    cfSize G (2*A.length+B.length) := by
  rcases same_height_integer_forcing_or_square_core P r part ac bc cc qa qb qc ra sq separated noThree
      qs ts qt equal with done|residual
  · exact done
  · obtain ⟨core⟩ := residual
    exact halfRepair core

#print axioms simultaneous_six_core_square
#print axioms simultaneous_square_core_ports
#print axioms same_height_integer_forcing_or_square_core
#print axioms SameHeightHalfRepairCase.lower_ports
#print axioms simultaneous_single_side_peak
#print axioms same_height_integer_exact_of_half_repair
end HeZhang.FacialMap.Sphere.Branch222
