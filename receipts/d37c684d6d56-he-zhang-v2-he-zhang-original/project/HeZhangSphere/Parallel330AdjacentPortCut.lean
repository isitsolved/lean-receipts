import HeZhangSphere.Parallel330AdjacentBond
import HeZhangSphere.Parallel330AdjacentHighWidth
import HeZhangSphere.Parallel330AdjacentHighPorts
import HeZhangSphere.Parallel330AdjacentHighHits
import HeZhangSphere.Parallel330AdjacentHigh

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (P : Bipartition G) (o : Fin n) (white : P.part o = true)
variable {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
variable (si : i.val.length = 4) (sj : j.val.length = 4)
include part ac bc cc qa qb qc white oi oj ij si sj

set_option maxHeartbeats 1000000 in
/-- A filled adjacent-root profile is forcing when any omitted old selected
edge puts the repaired cut above both terminal ports. In that range the
opposite shore meets at most two localized inward repairs. -/
theorem adjacent_port_cut_forcing
    {p c u v : Face G} {b x : Fin n} {f h F : Fin n → ℚ}
    (last : LastFaceBand P o p c b x) (m H : ℕ)
    (pHeight : dist P o (corner p) ≤ 6*m) (hBound : H ≤ 6*m+4)
    (stopMoved : F x ≠ trianglePotential P o x ∨ dist P o (corner p) < 6*m)
    (one : FaceCutRepair P o u f) (two : FaceCutRepair P o v h)
    (separate : ¬Via (fun z => H < dist P o z) (corner u) (corner v))
    (locF : ∀ z, f z ≠ trianglePotential P o z →
      Via (fun w => H < dist P o w) (corner u) (center z))
    (locH : ∀ z, h z ≠ trianglePotential P o z →
      Via (fun w => H < dist P o w) (corner v) (center z))
    (shape : ∀ z, F z = trianglePotential P o z ∨ F z = trianglePotential P o z - 1)
    (movedBand : ∀ {z}, F z ≠ trianglePotential P o z → 0 < band P o z)
    (touches : ∀ z, F z ≠ trianglePotential P o z →
      ∃ g : Face G, z ∈ g.val ∧ dist P o (corner g) ≤ 6*band P o z)
    (combine : ∀ z, m+1 ≤ band P o z → F z = f z + h z - trianglePotential P o z)
    (values : ∀ z, m+1 ≤ band P o z → F z = f z ∨ F z = h z)
    (guard : ∀ (s : Face G → Bool) (K : ℕ),
        (∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = K ∧ F (dst G e) = K) →
        (∃ e ∈ TriangleRoot.support P o, s (left G e) ≠ s (right G e)) → m+1 ≤ K)
    (unit : Binary P F) (cm : c.val ∈ C)
    (fullC : ∀ g : Face G, g.val ∈ C → ¬flatFace P o g)
    (occ : ∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0)) :
    forcing G (primalEdges G (supp P F)) := by
  classical
  let D := faceCutLevel P o F
  let upper := fun z => H < dist P o z
  have ob : band P o o = 0 := by simp [band,at_incident_center P o oi oi,phase,white]
  have cast (z : Fin n) : (D z : ℚ) = F z := by
    by_cases eq : F z = trianglePotential P o z
    · simp [D,faceCutLevel,eq,trianglePotential]
    · have ge := movedBand eq
      have zo : z ≠ o := fun h => by rw [h,ob] at ge; omega
      have e := (shape z).resolve_left eq
      change F z ≠ (triangleLevel P o z : ℚ) at eq
      rw [show D z = _ from if_neg eq,triangleLevel,if_neg zo,Nat.add_sub_cancel]
      rw [trianglePotential,triangleLevel,if_neg zo] at e
      simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using e.symm
  have nn (e : Edge G) : 0 ≤ load P F e := by
    rcases unit e with z|w
    · rw [z]
    · rw [w]; norm_num
  apply Classical.byContradiction
  intro failed
  obtain ⟨M,s,K,yes,no,ct,cf,flat,zero,internal⟩ := matched_level_bond P F nn failed
  obtain ⟨e,oldSelected,cross⟩ := adjacent_repaired_bond_crosses_old part ac bc cc qa qb qc P o white
    oi oj ij si sj M internal flat yes no ct cf zero fullC c cm occ
  let L := D (src G e)
  have oldFlat : ∀ d : Edge G, s (left G d) ≠ s (right G d) →
      F (src G d) = (L : ℚ) ∧ F (dst G d) = (L : ℚ) := by
    have base := (flat e cross).1.symm.trans (cast (src G e)).symm
    exact fun d diff => ⟨(flat d diff).1.trans base,(flat d diff).2.trans base⟩
  have minL : m+1 ≤ L := guard s L oldFlat ⟨e,oldSelected,cross⟩
  have cut : BoundaryAt s D L := fun d diff =>
    ⟨Nat.cast_injective ((cast _).trans (oldFlat d diff).1),
      Nat.cast_injective ((cast _).trans (oldFlat d diff).2)⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  have geK : m ≤ k := by omega
  rw [hk] at cut
  let sh := s i
  let far := !sh
  let R := highPart D s far (k+1)
  have ne : far ≠ sh := by unfold far; cases sh <;> decide
  have root : Strict s sh o :=
    strict_off_level cut (by rw [show D o = 0 from faceCutLevel_root P o]; omega) oi
  have farGe (g : Face G) (sg : s g = far) (z : Fin n) (zg : z ∈ g.val) : k+1 ≤ D z := by
    by_contra! small
    exact ne (sg.symm.trans (adjacent_high_low_shore P o cut root touches small g zg))
  have classGe (z : Fin n) (pure : Strict s far z) : k+1 ≤ D z := by
    obtain ⟨g,zg⟩ := TriangleRoot.incident (G := G) z
    exact farGe g (pure g zg) z zg
  have mono (a d : Fin n) (adj : d ∈ G.neighbors a) (black : P.part a = false) : D d ≤ D a := by
    let E := undirected (dartOf G adj)
    have eVal : load P F E = F a - F d := by
      have col := P.cross _ _ adj
      unfold load src dst
      rw [show E.val.val = edge a d from edge_pair _]
      unfold edge
      split <;> simp [black,col]
    have rel := nn E
    rw [eVal,←cast a,←cast d,sub_nonneg] at rel
    exact_mod_cast rel
  have whiteMoved z (hz : z ∈ plateauWhites P D s far (k+1)) :
      F z ≠ trianglePotential P o z :=
    by
      rcases stopMoved with moved|strict
      · exact adjacent_high_plateau_white_moved_at_stop P o white oi oj ij si sj last (by omega) moved cut root hz
      · exact adjacent_high_plateau_white_moved P o white oi oj ij si sj last (by omega) cut root hz
  have whiteBand z (hz : z ∈ plateauWhites P D s far (k+1)) : band P o z = k+1 := by
    have level := (Finset.mem_filter.mp hz).2.2.1
    have zo : z ≠ o := by
      intro e
      rw [e,show D o = 0 from faceCutLevel_root P o] at level
      omega
    change faceCutLevel P o F z = k+1 at level
    have moved : F z ≠ (triangleLevel P o z : ℚ) := whiteMoved z hz
    rw [faceCutLevel,if_neg moved,triangleLevel,if_neg zo,Nat.add_sub_cancel] at level
    exact level
  have whiteSource z (hz : z ∈ plateauWhites P D s far (k+1)) : F z = f z ∨ F z = h z :=
    values z (by have := whiteBand z hz; omega)
  obtain ⟨width,wide⟩ := adjacent_high_width_two_strands P o one two mono cut classGe (zero _) whiteMoved whiteSource
  have outside {z : Fin n} (zi : z ∈ i.val) : R z = false := by
    cases e : R z
    · rfl
    · exact False.elim (ne ((of_decide_eq_true e).2 i zi).symm)
  have farExists : ∃ g, s g = far := by
    cases side : s i
    · simpa [far,sh,side] using yes
    · simpa [far,sh,side] using no
  by_cases small : boundaryLength (G := G) R ≤ 3
  · obtain ⟨a,d,ad,ta,td⟩ := two_neighbors (List.mem_toFinset.mp i.property) oi
    have outLarge : largeShore (fun z => !R z) :=
      ⟨a,d,by simp [outside (Fold.touch_ends ta).2],by simp [outside (Fold.touch_ends td).2],ad⟩
    have hit (g : Face G) : s g = far ↔ ∃ z ∈ g.val, R z = true :=
      adjacent_high_faces_hit P cut (fun _ _ z _ => (cast z).symm) farGe
        (fun g _ => by rw [occ]; split <;> norm_num) g
    exact adjacent_high_narrow part ac bc cc qa qb qc P R small outLarge farExists hit (zero _)
  · have high {z : Fin n} (hz : R z = true) : upper (center z) := by
      have gt := (of_decide_eq_true hz).1
      have zo : z ≠ o := fun eq => by rw [eq,show D o = 0 from faceCutLevel_root P o] at gt; omega
      have orig := faceCutLevel_le (P := P) (o := o) (f := F) z
      rw [triangleLevel,if_neg zo] at orig
      change H < dist P o (center z)
      change faceCutLevel P o F z ≤ band P o z + 1 at orig
      unfold band at orig
      change k+1 < faceCutLevel P o F z at gt
      omega
    obtain ⟨w,z,_,hw,fw,hz,hz'⟩ := wide (lt_of_not_ge small)
    have legs {r : Face G} {a : Fin n → ℚ} (rep : FaceCutRepair P o r a)
        (loc : ∀ t, a t ≠ trianglePotential P o t → Via upper (corner r) (center t))
        {r' : Face G} {a' : Fin n → ℚ}
        (loc' : ∀ t, a' t ≠ trianglePotential P o t → Via upper (corner r') (center t))
        (split : ¬Via upper (corner r) (corner r'))
        (combine' : ∀ t, m+1 ≤ band P o t → F t = a t + a' t - trianglePotential P o t)
        {w : Fin n} (hw : w ∈ plateauWhites P D s far (k+1)) (fEq : F w = a w) :
        ∃ d d' : Fin n, d ≠ d' ∧ R d = true ∧ R d' = true ∧
          Via upper (corner r) (center d) ∧ Via upper (corner r) (center d') := by
      obtain ⟨ww,wlev,pure⟩ := (Finset.mem_filter.mp hw).2
      have wm : a w ≠ trianglePotential P o w := fun e => whiteMoved w hw (fEq.trans e)
      have walk := loc w wm
      have w0 : w ≠ o := fun eq => by rw [eq,show D o = 0 from faceCutLevel_root P o] at wlev; omega
      have bandEq : band P o w = k+1 := by
        have moved : F w ≠ (triangleLevel P o w : ℚ) := whiteMoved w hw
        change faceCutLevel P o F w = k+1 at wlev
        rw [faceCutLevel,if_neg moved,triangleLevel,if_neg w0,Nat.add_sub_cancel] at wlev
        exact wlev
      obtain ⟨q,t,j,y,mv,_,_,which,_,_⟩ := (rep.history w).resolve_left wm
      have wy := which.resolve_left (fun eq => by rw [eq,mv.start.black] at ww; contradiction)
      subst y
      have fixed (d : Fin n) (wd : d ∈ G.neighbors w) (dj : d ≠ j) : F d = trianglePotential P o d := by
        have oldBand := mv.whiteLegs d wd dj
        have dn : m+1 ≤ band P o d := by omega
        have same := adjacent_high_own_legs_fixed P o rep mv wm d wd dj
        have dh : upper (center d) := by
          change H < dist P o (center d)
          unfold band at oldBand bandEq
          omega
        have keep : a' d = trianglePotential P o d := by
          apply Classical.byContradiction
          intro changed
          have v := via_symm (loc' d changed)
          exact split ⟨walk.1,(walk.2.tail ⟨.across wd,(via_symm walk).1,dh⟩).trans v.2⟩
        rw [combine' d dn,same,keep,add_sub_cancel_right]
        rfl
      obtain ⟨d,d',ne,wd,wd',hd,hd'⟩ := adjacent_high_port_legs P o mv cut white pure bandEq fixed
      exact ⟨d,d',ne,hd,hd',⟨walk.1,walk.2.tail ⟨.across wd,(via_symm walk).1,high hd⟩⟩,
        ⟨walk.1,walk.2.tail ⟨.across wd',(via_symm walk).1,high hd'⟩⟩⟩
    obtain ⟨d,d',dd',rd,rd',du,du'⟩ := legs one locF locH separate combine hw fw
    have rev : ¬Via upper (corner v) (corner u) := fun path => separate (via_symm path)
    have comm t (tx : m+1 ≤ band P o t) : F t = h t + f t - trianglePotential P o t := by rw [combine t tx,add_comm (f t)]
    obtain ⟨e,_,_,re,_,ev,_⟩ := legs two locH locF rev comm hz hz'
    have duBack := via_symm du
    have same : Via upper (center d) (center d') := ⟨duBack.1,duBack.2.trans du'.2⟩
    have diff : ¬Via upper (center d) (center e) := fun path =>
      separate ⟨du.1,(du.2.trans path.2).trans (via_symm ev).2⟩
    exact adjacent_high_separated_ports part ac bc cc qa qb qc P R width ⟨o,outside oi⟩ upper
      (fun _ hh => high hh) rd rd' re dd' same diff

#print axioms adjacent_port_cut_forcing
end HeZhang.FacialMap.Sphere.Branch330
