import HeZhangSphere.Parallel330MixedRepairs
import HeZhangSphere.Branch330MixedPeakAbove

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch222
open private mixed_slots from HeZhangSphere.Branch330Mixed
open private anchor_band from HeZhangSphere.Branch330FractionalCut
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The mixed repair records which original fractional stop terminates
the source ray. The field supplies the terminal path for the first-gate
rollback on this very potential. -/
theorem mixed_occupancy_recorded_stop {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    ∃ (x : Fin n) (c u : Face G) (source aArm bArm f : Fin n → ℚ),
      c.val ∈ C ∧ x ∈ c.val ∧ MixedRepairs P r s u source aArm bArm ∧
      EndedRay P r (level P r x) ∧ level P r x = height P r (corner u)/6 ∧
      level P r w = level P r x ∧ u ≠ r ∧ arity P r u ≤ 1 ∧ x ∈ u.val ∧
      (Third P r u w ∨ ∃ b t, TwoThirds P r u b w t) ∧
      ((P.part x = true ∧ WhiteAnchorLowPair P r x) ∨ ∃ z d, TwoThirds P r u x z d) ∧
      f = anchorPotential P (Branch222.combine (initial P r) source
        (Branch222.combine (initial P r) aArm bArm)) x ∧ Branch600.Binary P f ∧
      (supp P f).card = 2*A.length+B.length ∧ (∀ e, atVertex x e → load P f e = 1) ∧
      ∀ g, occupancyQ P f g = 1 + (if g = c then 1 else 0) := by
  classical
  have one := mixed_fractional_saddle_unique P r sq saddle frac
  have only := mixed_integer_saddle_unique P r sq saddle frac
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have pick : ∃ (u g p : Face G) (x : Fin n) (k : ℕ) (f : Fin n → ℚ), Branch411.Repaired P r k u f ∧
      Strand P r g (corner p) ∧ x ∈ u.val ∧ x ∈ g.val ∧ col u = col r ∧
      height P r (corner g) = height P r (corner u)+6 ∧ (lows P r u true).length ≤ 1 ∧
      EndedRay P r (height P r (corner u)/6) ∧
      level P r w = height P r (corner u)/6 ∧ u ≠ r ∧ arity P r u ≤ 1 ∧
      (Third P r u w ∨ ∃ b t, TwoThirds P r u b w t) ∧
      ((P.part x = true ∧ WhiteAnchorLowPair P r x) ∨ ∃ z d, TwoThirds P r u x z d) ∧
      ∃ v ∈ u.val, height P r (corner u) < height P r (center v) := by
    rcases frac with ⟨u,h⟩|⟨u,b,t,h⟩
    · obtain ⟨x,g,p,tx,xg,_,rise,arm⟩ := single_third_arm P r part ac bc cc qa qb qc ra sq h one
      obtain ⟨k,f,rep⟩ := root_to_third P r h
      obtain ⟨_,_,_,_,wedge,_⟩ := third_terminal P r h
      have band : level P r w = height P r (corner u)/6 := by
        have high := (third_side_high P r h tx).1
        have corner := height_mod P r (Site.corner u)
        simp [phase] at corner
        unfold level
        omega
      have white : P.part x = true := by
        simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp u.property) tx),h.black]
      have pair : WhiteAnchorLowPair P r x := by
        intro colX
        have rad := height_of_radius P r xg
        simp [phase,colX] at rad
        have heightU : height P r (corner u) ≤ 6*level P r x := by
          have hm := height_mod P r (Site.center x)
          simp only [phase,colX,if_true] at hm
          unfold level
          omega
        obtain ⟨a,d,ad,ba,xa,bd,xd⟩ :=
          edge_faces (touch_adj (List.mem_toFinset.mp u.property) tx)
        exact ⟨a,d,ad,xa,xd,(h.flat a ba).trans_le heightU,(h.flat d bd).trans_le heightU⟩
      exact ⟨u,g,p,x,k,f,rep,arm,(touch_ends tx).2,xg,wedge_color P r col proper wedge,rise,
        third_low_whites P r h,h.ended_ray P r,band,h.corner_ne_root P r,third_arity P r h,.inl h,.inl ⟨white,pair⟩,_,(touch_ends tx).2,h.rise _ tx⟩
    · obtain ⟨g,p,bg,wg,arm⟩ := single_two_thirds_arm P r part ac bc cc qa qb qc ra sq h one
      obtain ⟨k,f,rep⟩ := root_to_two_thirds P r h
      have rise := h.fan.2.2 g bg (fun e => h.outside (e ▸ wg))
      obtain ⟨_,_,_,hu,hw⟩ := two_thirds_trace P r h
      have band : level P r w = height P r (corner u)/6 := by unfold level; omega
      have regular : arity P r u ≤ 1 := by
        have no : ¬2 ≤ arity P r u := fun hi => saddle_ends_arm P r hi b h.fan
        omega
      exact ⟨u,g,p,b,k,f,rep,arm,h.fan.2.1,bg,fan_root_color P r col proper h.fan,rise,
        fan_low_whites P r h.fan,h.ended_ray P r,band,h.corner_ne_root P r,regular,.inr ⟨b,t,h⟩,.inr ⟨w,t,h⟩,
        _,h.fan.2.1,fan_black_high P r h.fan b h.fan.2.1 h.fan.1⟩
  obtain ⟨u,g,p,x,k,f,rep,arm,xu,xg,cr,rise,cap,ended,band,ur,regular,stop,geometry,up⟩ := pick
  obtain ⟨_,t,_,land⟩ := integer_port P r part ac bc cc qa qb qc ra sq saddle
  have high := land.integer_strand P r
  have endA := high.endpoint P r col proper
  have endB := arm.endpoint P r col proper
  have sg := saddle_root_color P r col proper saddle
  have ug : u ≠ g := by intro eq; rw [eq] at rise; omega
  have diff : col g ≠ col s := fun eq => ug (around_distinct G col proper xu xg (cr.trans (sg.symm.trans eq.symm)))
  have pr : p ≠ r := fun eq => diff (endB.1.symm.trans ((congrArg col eq).trans sg.symm))
  have pt : p ≠ t := fun eq => diff (endB.1.symm.trans ((congrArg col eq).trans endA.1))
  have tr := (land.integer_data P r col proper).1
  have slots := mixed_slots P r part ac bc cc qa qb qc ra sq only pr tr pt endB.2 endA.2
  obtain ⟨aArm,bArm,F,repairs,F_eq,bin,cost,occ⟩ := mixed_join_recorded P r col proper rep land arm rise cr (fun c => diff (c.trans sg.symm)) tr cap up
  have holes (v : Face G) : occupancyQ P F v = 1 - (if v = u then 1 else 0) - (if v = g then 1 else 0) := by
    rw [occ]; linarith [slots v]
  obtain ⟨cv,cvC,xc⟩ := List.mem_flatten.mp (cc.mem_iff.mpr (List.mem_finRange x))
  let c : Face G := ⟨cv,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [cvC]))⟩
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have noA {f} (fc : f ∈ C) : f ∉ A := fun fa => nd.2.2 _ (List.mem_append_left _ fa) _ fc rfl
  have noB {f} (fc : f ∈ C) : f ∉ B := fun fb => nd.2.2 _ (List.mem_append_right _ fb) _ fc rfl
  have colC : col c = 2 := by simp [col,classColor,c,noA cvC,noB cvC]
  have colU : col u = 0 := by rw [cr]; simp [col,classColor,ra]
  have nu : u ≠ c := fun e => by
    have ne : (0 : ZMod 3) ≠ 2 := by decide
    exact ne (colU.symm.trans ((congrArg col e).trans colC))
  have noPc : p.val ∉ C := by
    intro pc
    have prof := (exact_profile P r part ac bc cc qa qb qc ra sq).1
    have isZero : valence P r p.val = 0 := by simpa [valence,List.mem_toFinset.mp p.property] using endB.2
    exact List.count_eq_zero.mp prof (List.mem_map.mpr ⟨_,pc,isZero⟩)
  have ng : g ≠ c := by
    intro e
    have colP : col p = 2 := endB.1.trans ((congrArg col e).trans colC)
    have pm : p.val ∈ A ∨ p.val ∈ B := by
      simpa [noPc] using part.mem_iff.mpr (List.mem_toFinset.mp p.property)
    rcases pm with pa|pb
    · simp [col,classColor,pa] at colP
      revert colP; decide
    · by_cases pa : p.val ∈ A <;> simp [col,classColor,pa,pb] at colP <;> revert colP <;> decide
  have empty (e : Edge G) (xe : atVertex x e) : load P F e = 0 :=
    empty_star_of_two_holes P xu xg ug bin (by simp [holes,ug]) (by simp [holes,ug.symm]) xe
  obtain ⟨unit,size⟩ := fill_triangle P F bin x empty
  have init : supp P (initial P r) = Finset.univ.filter (selected P r) := Branch222.initial_support P r
  have xl := anchor_band P r rise xu xg
  refine ⟨x,c,u,f,aArm,bArm,anchorPotential P F x,cvC,xc,repairs,xl.symm ▸ ended,xl,band.trans xl.symm,ur,regular,xu,stop,geometry,
    by rw [F_eq],unit,?_,fun e he => by simp [anchor_load,he,empty e he],?_⟩
  · change (support P (anchorPotential P F x)).card = _
    rw [size,cost]; change (supp P (initial P r)).card + 3 = _
    rw [init]; exact (exact_profile P r part ac bc cc qa qb qc ra sq).2.2.2
  · intro v
    rw [Branch222.anchor_occupancy,holes]
    have xc' : x ∈ c.val := xc
    have iff : x ∈ v.val ↔ v = u ∨ v = g ∨ v = c := by
      constructor
      · exact triangle_faces xu xg xc' ug nu ng
      · rintro (rfl|rfl|rfl)
        · exact xu
        · exact xg
        · exact xc'
    by_cases vu : v = u
    · subst v; simp [ug,xu,nu]
    by_cases vg : v = g
    · subst v; simp [ug.symm,xg,ng]
    simp [vu,vg,iff]

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_occupancy_recorded_stop
