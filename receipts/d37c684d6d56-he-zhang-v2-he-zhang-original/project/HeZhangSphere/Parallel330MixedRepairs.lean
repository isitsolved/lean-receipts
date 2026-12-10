import HeZhangSphere.Branch330Mixed
import HeZhangSphere.Branch330FractionalCut
import HeZhangSphere.Branch600Bands

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch222
open private ray_inward_disjoint band_gap from HeZhangSphere.Branch330MixedJoin
open private mixed_slots from HeZhangSphere.Branch330Mixed
open private anchor_band from HeZhangSphere.Branch330FractionalCut
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The A-strand's local records describe at most one adjacent pair in
each integer band. The track determines its face and black tip at that height. -/
theorem recorded_inwardBands {s : Face G} {b : Fin n} {h : Fin n → ℚ}
    (record : Recorded P r s b h) : InwardBands P r h := by
  classical
  intro j
  by_cases fixed : ∀ v, level P r v = j → h v = initial P r v
  · exact .inl fixed
  push_neg at fixed
  obtain ⟨v,vj,change⟩ := fixed
  obtain ⟨q,p,a,w,track,mv,hit,ha,hw⟩ := record v change
  obtain ⟨la,lw,_⟩ := mv.band P r
  have band : height P r (corner q)/6 = j := by rcases hit with rfl|rfl <;> omega
  have aw : a ≠ w := unequal G (dartOf G mv.across)
  refine .inr ⟨q,p,a,w,mv,la.trans band,lw.trans band,fun x xj => ?_⟩
  by_cases xa : x = a
  · subst x; simp [ha,aw]
  by_cases xw : x = w
  · subst x; simp [hw,xa]
  have fixedX : h x = initial P r x := by
    apply Classical.byContradiction
    intro changed
    obtain ⟨q',p',a',w',track',mv',hit',_,_⟩ := record x changed
    obtain ⟨la',lw',_⟩ := mv'.band P r
    have band' : height P r (corner q')/6 = j := by rcases hit' with rfl|rfl <;> omega
    have modQ := height_mod P r (corner q)
    have modQ' := height_mod P r (corner q')
    simp [phase] at modQ modQ'
    obtain ⟨rfl,rfl⟩ := track.by_height P r track' (by omega)
    obtain ⟨rfl,rfl⟩ := mv.deterministic P r mv'
    exact hit'.elim xa xw
  simp [fixedX,xa,xw]

/-- The two inward arms never lower the same vertex. A, B and source
potentials are retained separately, along with their two binary partial sums. -/
structure MixedRepairs (s u : Face G) (f h z : Fin n → ℚ) : Prop where
  source : ∃ j, Branch411.Repaired P r j u f
  aBands : InwardBands P r h
  bBands : InwardBands P r z
  aLow : ∀ v, level P r v < height P r (corner s)/6 → h v = initial P r v
  bLow : ∀ v, level P r v ≤ height P r (corner u)/6 → z v = initial P r v
  inwardDisjoint : ∀ v, h v = initial P r v ∨ z v = initial P r v
  sourceInteger : Branch600.Binary P (Branch222.combine (initial P r) f h)
  twoInward : Branch600.Binary P (Branch222.combine (initial P r) h z)
  armColors : ∃ (c : Face G → ZMod 3) (a b : ZMod 3),
    (∀ e : Edge G, c (left G e) ≠ c (right G e)) ∧ a ≠ b ∧
    (∀ v, h v ≠ initial P r v → UsedColor P r c a v) ∧
    (∀ v, z v ≠ initial P r v → UsedColor P r c b v)

/-- Keep the individual potentials from the mixed join. -/
theorem mixed_join_recorded (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i p s t : Face G} {j f b w}
    (rep : Branch411.Repaired P r j u f) (land : Lands P r s b (.integer t w))
    (Barm : Strand P r i (corner p))
    (rise : height P r (corner i) = height P r (corner u)+6)
    (uc : c u = c r) (diff : c i ≠ c r) (tr : t ≠ r)
    (cap : (lows P r u true).length ≤ 1)
    (up : ∃ v ∈ u.val, height P r (corner u) < height P r (center v)) :
    ∃ (h z F : Fin n → ℚ), MixedRepairs P r s u f h z ∧
      F = Branch222.combine (initial P r) f (Branch222.combine (initial P r) h z) ∧
      Branch600.Binary P F ∧ (support P F).card = (support P (initial P r)).card ∧
      ∀ g, occupancyQ P F g = arity P r g + (if g = r then 1 else 0) +
        (if g = p then 1 else 0) + (if g = t then 1 else 0) -
        (if g = u then 1 else 0) - (if g = i then 1 else 0) - (if g = s then 1 else 0) := by
  obtain ⟨h,push,hist⟩ := land.localized_record P r
  obtain ⟨z,bz,cz,zLow,zOcc,zBands,zUses⟩ := strand_band_repair P r Barm
  have zColors (v : Fin n) : z v = initial P r v ∨
      (z v = initial P r v - 1 ∧ UsedColor P r c (c i) v) := by
    by_cases same : z v = initial P r v
    · exact .inl same
    exact .inr ⟨(zBands.range P r v).resolve_left same,zUses c proper v same⟩
  let q := initial P r
  have old : Branch600.Binary P q := initial_binary P r
  have paint (v : Fin n) : h v = q v ∨ (h v = q v - 1 ∧ UsedColor P r c (c r) v) := by
    by_cases eq : h v = q v
    · exact .inl eq
    obtain ⟨a,d,j,k,path,mv,side,hj,hk⟩ := hist v eq
    have dz : h v = q v-1 := side.elim (fun e => e.symm ▸ hj) (fun e => e.symm ▸ hk)
    exact .inr ⟨dz,a,d,j,k,mv,path.color P r c proper,side⟩
  have point (v) : (h v = q v ∧ z v = q v) ∨
      (h v = q v - 1 ∧ z v = q v) ∨ (h v = q v ∧ z v = q v - 1) := by
    rcases paint v with e|⟨e,m⟩ <;> rcases zColors v with a|⟨a,n⟩
    · exact .inl ⟨e,a⟩
    · exact .inr (.inr ⟨e,a⟩)
    · exact .inr (.inl ⟨e,a⟩)
    · exact False.elim (diff (color_exclusive P r c proper n m))
  let H := Branch222.combine q h z
  have gap (x y) : H x - H y = h x - h y ∨ H x - H y = z x - z y ∨ H x - H y = q x - q y := by
    unfold H Branch222.combine
    rcases point x with ⟨hx,zx⟩|⟨hx,zx⟩|⟨hx,zx⟩ <;>
      rcases point y with ⟨hy,zy⟩|⟨hy,zy⟩|⟨hy,zy⟩ <;>
      simp only [hx,zx,hy,zy] <;> first | left; ring1 | right; left; ring1 | right; right; ring1
  have binH : Branch600.Binary P H := by
    intro e
    have a := push.binary e
    have b := bz e
    have base := old e
    cases col : P.part (src G e) <;> simp only [load,col,Bool.false_eq_true,if_false,if_true] at *
    · rcases gap (src G e) (dst G e) with h|h|h <;> rwa [h]
    · rcases gap (dst G e) (src G e) with h|h|h <;> rwa [h]
  obtain ⟨cf,above,bf⟩ := rep.invariants P r
  let F := Branch222.combine q f H
  have bin : Branch600.Binary P F := by
    intro e
    change load P (Branch222.combine q f H) e = 0 ∨ load P (Branch222.combine q f H) e = 1
    rw [Branch222.combine_load]
    by_cases ef : load P f e = load P q e
    · rcases binH e with l|l <;> simp [ef,l]
    have df := ray_inward_disjoint P r rep land push cap up tr c proper uc e
    have dh : load P h e = load P q e := df.resolve_left ef
    have low : level P r (src G e) < height P r (corner i)/6 ∧
        level P r (dst G e) < height P r (corner i)/6 := by
      have eq : ¬(height P r (corner u)/6 ≤ level P r (src G e) ∧
          height P r (corner u)/6 ≤ level P r (dst G e)) :=
        fun hv => ef (by simp only [load,above _ hv.1,above _ hv.2,q]; rfl)
      have bound := band_gap P r e
      rcases not_and_or.mp eq with lo|lo <;> omega
    have dz : load P z e = load P q e := by simp [load,zLow _ low.1,zLow _ low.2,q]
    have eq : load P H e = load P q e := by simp [H,Branch222.combine_load,dh,dz]
    rcases bf e with l|l <;> simp [eq,l]
  have size := Branch222.combine_card P old push.binary bz binH push.size cz
  have binFH : Branch600.Binary P (Branch222.combine q f h) := by
    intro e
    rw [Branch222.combine_load]
    rcases ray_inward_disjoint P r rep land push cap up tr c proper uc e with eq|eq
    · simpa [eq,q] using push.binary e
    · simpa [eq,q] using bf e
  have repair : MixedRepairs P r s u f h z := by
    refine ⟨⟨j,rep⟩,recorded_inwardBands P r hist,zBands,push.low,?_,?_,binFH,binH,?_⟩
    · intro v hv
      apply zLow
      omega
    · intro v
      rcases point v with h|h|h
      · exact .inl h.1
      · exact .inr h.2
      · exact .inl h.1
    · exact ⟨c,c r,c i,proper,diff.symm,
        fun v ne => ((paint v).resolve_left ne).2,
        fun v ne => ((zColors v).resolve_left ne).2⟩
  refine ⟨h,z,F,repair,rfl,bin,Branch222.combine_card P old bf binH bin cf size,?_⟩
  intro g
  rw [show occupancyQ P F g = _ from Branch222.combine_occupancy P q f H g,
    show occupancyQ P H g = _ from Branch222.combine_occupancy P q h z g, repaired_occupancy P r rep,push.occ,zOcc,
    show occupancyQ P q g = _ from initial_occ P r g]
  ring

/-- Both saddle orders give the same exact budget and occupancy, with
all three repair profiles preserved for level-cut arguments. -/
theorem mixed_occupancy_recorded {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    ∃ (x : Fin n) (c u : Face G) (source aArm bArm f : Fin n → ℚ),
      c.val ∈ C ∧ x ∈ c.val ∧ MixedRepairs P r s u source aArm bArm ∧
      EndedRay P r (level P r x) ∧ level P r x = height P r (corner u)/6 ∧
      level P r w = level P r x ∧ u ≠ r ∧
      f = anchorPotential P (Branch222.combine (initial P r) source
        (Branch222.combine (initial P r) aArm bArm)) x ∧ Branch600.Binary P f ∧
      (supp P f).card = 2*A.length+B.length ∧ (∀ e, atVertex x e → load P f e = 1) ∧
      ∀ g, occupancyQ P f g = 1 + (if g = c then 1 else 0) := by
  classical
  have budget := saddle_counts P r sq
  let S := Finset.univ.filter (fun g : Face G => 2 ≤ arity P r g)
  let V := Finset.univ.filter (fun w : Fin n => Critical P r (center w))
  have si : s ∈ S := Finset.mem_filter.mpr ⟨by simp,saddle⟩
  have wi : w ∈ V := Finset.mem_filter.mpr ⟨by simp,frac⟩
  change S.card + V.card ≤ 2 at budget
  have sc := Finset.card_pos.mpr (show S.Nonempty from ⟨_,si⟩)
  have vc := Finset.card_pos.mpr (show V.Nonempty from ⟨_,wi⟩)
  have se : S = {s} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr si)
    (by rw [Finset.card_singleton]; omega)).symm
  have ve : V = {w} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr wi)
    (by rw [Finset.card_singleton]; omega)).symm
  have one (v : Fin n) (cv : Critical P r (center v)) : v = w := Finset.mem_singleton.mp
    (ve ▸ (show v ∈ V from Finset.mem_filter.mpr ⟨by simp,cv⟩))
  have only (g : Face G) (cg : 2 ≤ arity P r g) : g = s := Finset.mem_singleton.mp
    (se ▸ (show g ∈ S from Finset.mem_filter.mpr ⟨by simp,cg⟩))
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have pick : ∃ (u g p : Face G) (x : Fin n) (k : ℕ) (f : Fin n → ℚ), Branch411.Repaired P r k u f ∧
      Strand P r g (corner p) ∧ x ∈ u.val ∧ x ∈ g.val ∧ col u = col r ∧
      height P r (corner g) = height P r (corner u)+6 ∧ (lows P r u true).length ≤ 1 ∧
      EndedRay P r (height P r (corner u)/6) ∧
      level P r w = height P r (corner u)/6 ∧ u ≠ r ∧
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
      exact ⟨u,g,p,x,k,f,rep,arm,(touch_ends tx).2,xg,wedge_color P r col proper wedge,rise,
        third_low_whites P r h,h.ended_ray P r,band,h.corner_ne_root P r,_,(touch_ends tx).2,h.rise _ tx⟩
    · obtain ⟨g,p,bg,wg,arm⟩ := single_two_thirds_arm P r part ac bc cc qa qb qc ra sq h one
      obtain ⟨k,f,rep⟩ := root_to_two_thirds P r h
      have rise := h.fan.2.2 g bg (fun e => h.outside (e ▸ wg))
      obtain ⟨_,_,_,hu,hw⟩ := two_thirds_trace P r h
      have band : level P r w = height P r (corner u)/6 := by unfold level; omega
      exact ⟨u,g,p,b,k,f,rep,arm,h.fan.2.1,bg,fan_root_color P r col proper h.fan,rise,
        fan_low_whites P r h.fan,h.ended_ray P r,band,h.corner_ne_root P r,_,h.fan.2.1,fan_black_high P r h.fan b h.fan.2.1 h.fan.1⟩
  obtain ⟨u,g,p,x,k,f,rep,arm,xu,xg,cr,rise,cap,ended,band,ur,up⟩ := pick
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
  refine ⟨x,c,u,f,aArm,bArm,anchorPotential P F x,cvC,xc,repairs,xl.symm ▸ ended,xl,band.trans xl.symm,ur,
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

#print axioms HeZhang.FacialMap.Sphere.Branch330.recorded_inwardBands
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_join_recorded
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_occupancy_recorded
