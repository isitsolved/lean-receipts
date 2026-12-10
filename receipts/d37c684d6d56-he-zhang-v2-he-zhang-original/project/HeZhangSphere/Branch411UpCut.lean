import HeZhangSphere.Branch411Up
import HeZhangSphere.Branch600Width
import HeZhangSphere.Branch411Adjacent

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {f : Fin n → ℚ}

/- The level and port calculations use the strand history and binary
loads, as in Branch600. They are independent of the number of anchors. -/
theorem UpRepair.cast_corrected (rep : UpRepair P r f) (v : Fin n) :
    (corrected P r f v : ℚ) = f v := by
  unfold corrected
  split
  · rename_i h; exact h.symm
  · rename_i h
    obtain ⟨origin,all⟩ := rep.history
    obtain ⟨s,q,t,b,w,tr,mv,bw,fb,fw⟩ := all v h
    obtain ⟨z,_,lt⟩ := lower_incident_center P r (tr.not_root P r)
    have hm := height_mod P r (corner q)
    simp only [phase] at hm
    have band := mv.band P r
    have pos : 0 < height P r (corner q)/6 := by omega
    rcases bw with rfl|rfl
    · rw [Nat.cast_sub (by omega : 1 ≤ level P r v),fb]; rfl
    · rw [Nat.cast_sub (by omega : 1 ≤ level P r v),fw]; rfl

theorem UpRepair.small_corner (rep : UpRepair P r f) {s k}
    (cut : BoundaryAt s (corrected P r f) k) {g : Face G} (low : height P r (corner g) ≤ 6*k) :
    s g = s r := by
  by_cases gr : g = r
  · rw [gr]
  obtain ⟨v,vg,lt⟩ := lower_incident_center P r gr
  have small : height P r (center v) < 6*k := by omega
  have pure := short_path_root_side_of_low P r (s := s) (k := k)
    (fun x le _ xf => strict_off_level cut (lt_of_le_of_lt (corrected_le P r x) le).ne xf)
    (height_path P r (center v)) small
  exact pure g vg

theorem UpRepair.low_incident_root (rep : UpRepair P r f) {s k}
    (cut : BoundaryAt s (corrected P r f) k) {v : Fin n} (low : corrected P r f v < k) :
    Strict s (s r) v := by
  by_cases old : level P r v < k
  · apply short_path_root_side_of_low P r (s := s) (k := k) (a := center v)
      (fun x le _ xf => strict_off_level cut (lt_of_le_of_lt (corrected_le P r x) le).ne xf)
      (height_path P r (center v))
    unfold level at old; omega
  have diff : f v ≠ Branch600.initial P r v := by
    intro h; simp [corrected,h] at low; omega
  have atK : level P r v = k := by
    simp [corrected,diff] at low; omega
  obtain ⟨origin,history⟩ := rep.history
  obtain ⟨_,q,t,b,w,_,mv,bw,_,_⟩ := history v diff
  obtain ⟨g,_,_,bg,wg,_⟩ := edge_faces mv.across
  have band := mv.band P r
  have eq := wedge_corners P r mv.start bg
  have hm := height_mod P r (corner q)
  simp only [phase] at hm
  rcases bw with rfl|rfl
  · have root := rep.small_corner P r cut (g := g) (by omega)
    exact root ▸ strict_off_level cut low.ne (f := g) bg
  · have root := rep.small_corner P r cut (g := g) (by omega)
    exact root ▸ strict_off_level cut low.ne (f := g) wg

theorem UpRepair.monotone (rep : UpRepair P r f) {x y} (adj : y ∈ G.neighbors x)
    (black : P.part x = false) : corrected P r f y ≤ corrected P r f x := by
  let d := dartOf G adj
  obtain ⟨e,eq⟩ := (orientations G).surjective d
  have nn (e) : 0 ≤ load P f e := by rcases rep.binary e with h|h <;> simp [h]
  suffices h : (corrected P r f y : ℚ) ≤ (corrected P r f x : ℚ) by exact_mod_cast h
  rw [rep.cast_corrected,rep.cast_corrected]
  cases e with
  | inl e =>
    have a := congrArg (fun z : Dart G => z.val.1) eq
    have b := congrArg (fun z : Dart G => z.val.2) eq
    change src G e = x at a; change dst G e = y at b
    simpa [load,a,b,black] using nn e
  | inr e =>
    have a := congrArg (fun z : Dart G => z.val.1) eq
    have b := congrArg (fun z : Dart G => z.val.2) eq
    change dst G e = x at a; change src G e = y at b
    simpa [load,a,b,P.cross _ _ adj,black] using nn e

theorem up_ear_of_pure {f s k w} (rep : UpRepair P r f)
    (cut : BoundaryAt s (corrected P r f) k) (white : P.part w = true)
    (atK : level P r w = k) (pure : Strict s (!s r) w) :
    ∃ base, base ∈ r.val ∧ P.part base = false ∧ Ear P r k base w := by
  have wh : height P r (center w) = 6*k+4 := by
    have hm := height_mod P r (center w)
    simp [phase,white] at hm
    unfold level at atK; omega
  have high (g : Face G) (wg : w ∈ g.val) : height P r (corner g) = 6*k+6 := by
    have lo : ¬ height P r (corner g) ≤ 6*k := by
      intro le
      have j := (rep.small_corner P r cut le).symm.trans (pure g wg)
      cases sr : s r <;> simp [sr] at j
    have rad := height_of_radius P r wg
    simp [phase,white] at rad; omega
  obtain ⟨q,b,fan,hq,bw,wq⟩ := fan_of_low_white P r white wh high
  obtain ⟨u,j,arm,ht⟩ := every_fan_on_arm P r fan
  have jk : j = k := by omega
  subst j
  have root := arm.base_fan P r
  exact ⟨u,root.2.1,root.1,q,b,arm,bw,wq⟩

theorem UpRepair.plateau_mass (rep : UpRepair P r f) {s k}
    (cut : BoundaryAt s (corrected P r f) k) (zero : charge P s (!s r) = 0) :
    (boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) : ℤ) =
      3*((plateau P r f s k true).card - ((plateau P r f s k false).card : ℤ)) := by
  classical
  let R := highPart (corrected P r f) s (!s r) k
  have closed (x y) (hx : R x = true) (adj : y ∈ G.neighbors x) (high : k+1 ≤ corrected P r f y) : R y = true := by
    obtain ⟨g,gm,d⟩ := dart_iff.mp adj
    let g' : Face G := ⟨g,List.mem_toFinset.mpr gm⟩
    obtain ⟨xg,yg⟩ := dart_ends d
    have sx := (of_decide_eq_true hx).2 g' xg
    exact decide_eq_true ⟨high,fun t yt => (strict_off_level cut (by omega : corrected P r f y ≠ k) (f := g') yg t yt).trans sx⟩
  have mass := corrected_charge_of_order P _ (fun _ _ adj black => rep.monotone P r adj black)
    (k+1) R s (!s r) (fun _ h => (of_decide_eq_true h).1) closed
  have count (c) : ((plateau P r f s k c).card : ℤ) =
      ∑ v : Fin n, if P.part v = c ∧ corrected P r f v = k ∧ Strict s (!s r) v then 1 else 0 := by
    simp [plateau]
  have corr : correction P s (!s r) R = ((plateau P r f s k false).card : ℤ) - (plateau P r f s k true).card := by
    rw [count,count,←Finset.sum_sub_distrib]
    unfold correction
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : Strict s (!s r) v
    · have ge : k ≤ corrected P r f v := by
        by_contra! low
        obtain ⟨S⟩ := link_exists (G := G) v
        have z := (rep.low_incident_root P r cut low (S.face 0) (S.incident 0)).symm.trans (h _ (S.incident 0))
        cases a : s r <;> simp [a] at z
      rcases eq_or_lt_of_le ge with eq|gt
      · cases c : P.part v <;> simp [R,highPart,spin,c,h,←eq]
      · cases c : P.part v <;> simp [R,highPart,spin,c,h,gt,gt.ne']
    · simp [R,highPart,h]
  rw [zero,corr] at mass
  change (boundaryLength (G := G) R : ℤ) = _
  linarith

theorem UpRepair.port_image (rep : UpRepair P r f) {s k} (cut : BoundaryAt s (corrected P r f) k) :
    (earPorts P r f s k).image Prod.fst = unchanged P r f s k := by
  classical
  ext w
  constructor
  · rintro hw
    obtain ⟨v,m,rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp m).2.1
  · intro hw
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hw
    obtain ⟨white,lk,pure⟩ := (Finset.mem_filter.mp m).2
    have l : level P r w = k := by simpa [corrected,h] using lk
    obtain ⟨v,_,_,ear⟩ := up_ear_of_pure P r rep cut white l pure
    exact Finset.mem_image.mpr ⟨(w,v),Finset.mem_filter.mpr ⟨by simp,hw,ear⟩,rfl⟩

theorem UpRepair.port_width (rep : UpRepair P r f) (sq : r.val.length = 4) (s : Face G → Bool) (k : Nat) :
    (earPorts P r f s k).card + ((plateau P r f s k true) \ (unchanged P r f s k)).card ≤
      (plateau P r f s k false).card + 2 := by
  classical
  let W := plateau P r f s k true
  let B := plateau P r f s k false
  let roots := (r.val.filter (fun x => !P.part x)).toFinset
  have size : roots.card = 2 := by
    have white := face_whites P r
    have sum := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_append] at sum
    change (List.filter _ _).toFinset.card = 2
    rw [List.toFinset_card_of_nodup (((G.facial _ (List.mem_toFinset.mp r.property)).1).filter _)]
    omega
  let E := earPorts P r f s k
  let X := W \ unchanged P r f s k
  obtain ⟨origin,history⟩ := rep.history
  have terminal (t : ↥(saddles P r)) : ∃ base : ↥roots, ∃ z, ArmEnds P r base.val t.val z := by
    have saddle := (Finset.mem_filter.mp t.property).2
    obtain ⟨z,h⟩ := saddle_has_wedge P r saddle
    obtain ⟨v,vr,vb,hit⟩ := saddle_wedge_on_terminal_arm P r saddle h
    exact ⟨⟨v,by simp [roots,vr,vb]⟩,z,hit⟩
  choose port tip ends using terminal
  have eData (w : ↥E) : w.val.2 ∈ roots ∧ Ear P r k w.val.2 w.val.1 := by
    have e := (Finset.mem_filter.mp w.property).2.2
    obtain ⟨_,_,arm,_,_⟩ := e
    have root := arm.base_fan P r
    exact ⟨by simp [roots,root.2.1,root.1],(Finset.mem_filter.mp w.property).2.2⟩
  let ePort (w : ↥E) : ↥roots := ⟨w.val.2,(eData w).1⟩
  have ear (w : ↥E) : Ear P r k (ePort w).val w.val.1 := (eData w).2
  have eInj : Function.Injective ePort := by
    intro v w eq
    exact Subtype.ext (Prod.ext ((ear v).unique P r (eq ▸ ear w)) (congrArg Subtype.val eq))
  have xData (v : ↥X) : ∃ (t : ↥(saddles P r)) (q g : Face G) (b : Fin n),
      Track P r t.val (origin t) q b ∧ Inward P r q g b v.val ∧
      level P r v.val = k+1 ∧ f b = Branch600.initial P r b-1 := by
    obtain ⟨m,ne⟩ := Finset.mem_sdiff.mp v.property
    have diff : f v.val ≠ Branch600.initial P r v.val := fun h => ne (Finset.mem_filter.mpr ⟨m,h⟩)
    obtain ⟨white,lk,pure⟩ := (Finset.mem_filter.mp m).2
    obtain ⟨t,q,g,b,w,tr,mv,h,fb,fw⟩ := history v.val diff
    have vw : v.val = w := h.resolve_left (fun eq => by have := mv.start.black; simp_all)
    subst w
    have val := rep.cast_corrected P r v.val
    rw [lk,fw] at val
    change (k : ℚ) = (level P r v.val : ℚ)-1 at val
    refine ⟨t,q,g,b,tr,mv,?_,fb⟩
    exact_mod_cast (show (level P r v.val : ℚ) = ↑k+1 by linarith)
  choose saddle q g b tr mv band shift using xData
  let xPort (v : ↥X) := port (saddle v)
  have xInj : Function.Injective xPort := by
    intro v w eq
    have ew := ends (saddle w)
    change port (saddle v) = port (saddle w) at eq
    rw [←eq] at ew
    have same := (terminal_unique P r (ends (saddle v)) ew).1
    have ss : saddle w = saddle v := Subtype.ext same.symm
    have tw := tr w
    rw [ss] at tw
    have ht (u : ↥X) : height P r (corner (q u)) = 6*(k+1) := by
      have m := height_mod P r (corner (q u)); simp only [phase] at m
      have h := ((mv u).band P r).2.1
      have l := band u; omega
    obtain ⟨sq',sb⟩ := (tr v).by_height P r tw ((ht v).trans (ht w).symm)
    have mw := mv w
    rw [←sq',←sb] at mw
    exact Subtype.ext ((mv v).deterministic P r mw).2
  let I := Finset.univ.image ePort
  let J := Finset.univ.image xPort
  have comp (u : ↥(I ∩ J)) : ∃ z : ↥B, ∃ t : ↥(saddles P r), port t = u.val ∧ z.val ∈ t.val.val := by
    obtain ⟨a,aa⟩ := Finset.mem_inter.mp u.property
    obtain ⟨v,_,ev⟩ := Finset.mem_image.mp a
    obtain ⟨w,_,xw⟩ := Finset.mem_image.mp aa
    have ep := ear v
    change port (saddle w) = u.val at xw
    rw [ev,←xw] at ep
    have pv := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp v.property).2.1).1).2.2.2
    have pw := (Finset.mem_filter.mp (Finset.mem_sdiff.mp w.property).1).2.2.2
    obtain ⟨eq,_,pure⟩ := collision P r (ends (saddle w)) ep (tr w) (mv w) (band w) pv pw
    have lb := (mv w).flat.trans (band w)
    have cast := rep.cast_corrected P r (b w)
    rw [shift,show Branch600.initial P r (b w) = (level P r (b w) : ℚ) from rfl,lb] at cast
    have atK : corrected P r f (b w) = k := by exact_mod_cast (by simpa using cast : (corrected P r f (b w) : ℚ) = k)
    exact ⟨⟨b w,Finset.mem_filter.mpr ⟨by simp,(mv w).start.black,atK,pure⟩⟩,saddle w,xw,eq ▸ (mv w).start.onFace⟩
  choose black own named incident using comp
  obtain ⟨c,proper⟩ := face_three_color G
  have bInj : Function.Injective black := by
    intro v w eq
    have atw := incident w
    rw [←eq] at atw
    have col (t : ↥(saddles P r)) := saddle_root_color P r c proper (Finset.mem_filter.mp t.property).2
    have same := around_distinct G c proper (incident v) atw ((col _).trans (col _).symm)
    have eq' : own v = own w := Subtype.ext same
    exact Subtype.ext ((named v).symm.trans ((congrArg port eq').trans (named w)))
  have bound := Fintype.card_le_of_injective black bInj
  have total := Finset.card_union_add_card_inter I J
  have room := Finset.card_le_univ (I ∪ J)
  have ei : I.card = E.card := by simp [I,Finset.card_image_of_injective _ eInj]
  have xi : J.card = X.card := by simp [J,Finset.card_image_of_injective _ xInj]
  simp only [Fintype.card_coe,size] at room bound
  change E.card + X.card ≤ B.card+2
  omega

theorem UpRepair.plateau_width (rep : UpRepair P r f) (sq : r.val.length = 4)
    {s k} (cut : BoundaryAt s (corrected P r f) k) :
    (plateau P r f s k true).card ≤ (plateau P r f s k false).card + 2 := by
  have bound := rep.port_width P r sq s k
  have card := Finset.card_image_le (s := earPorts P r f s k) (f := Prod.fst)
  rw [rep.port_image P r cut] at card
  have partition := Finset.card_sdiff_add_card_eq_card
    (show unchanged P r f s k ⊆ plateau P r f s k true from Finset.filter_subset _ _)
  omega


end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.UpRepair.plateau_width
