import HeZhangSphere.Takeover330MixedFirstRollback
import HeZhangSphere.Branch222TerminalGap
import HeZhangSphere.Parallel330MixedUpperCap

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private three_fan_whites_impossible from HeZhangSphere.Branch222IntegerTerminalGates
open private neighbor_off_face from HeZhangSphere.Branch222TerminalGap
open private two_inward_degree from HeZhangSphere.Branch330FractionalBondsShrink
open private opposite_unique from HeZhangSphere.Branch330Fraction
open private inward_nat_mono from HeZhangSphere.Branch330FractionalBondsUpper

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

set_option maxHeartbeats 1000000 in
/-- If the first lowered white is on the root shore, the exceptional
arrival has two old strict whites and its compensating black has been
raised by the source ray. -/
theorem mixed_first_gate_perimeter
    {s t u : Face G} {b y w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r s)
    (frac : Critical P r (center w)) (uRegular : arity P r u ≤ 1)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    (anchor : level P r x = height P r (corner u)/6)
    (xu : x ∈ u.val) (xs : x ∉ s.val)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, 0 < occupancyQ P F q)
    (mv : Inward P r s t b y) {k : ℕ} (pos : 0 < k) (below : k < level P r x)
    (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    {d : Face G → Bool} (cut : MixedLevelCut F d (k : ℚ))
    (strict : Strict d (d t) y) (split : d s ≠ d t)
    (yes : ∃ g, d g = true) (no : ∃ g, d g = false)
    (zero : charge P d (!d r) = 0) :
    d t = !d r ∨
      ∃ (q : Face G) (v : Fin n), height P r (corner q) = 6*k ∧
        d q = !d r ∧ Fan P r q v ∧ Strict d (!d r) v ∧
        f v = initial P r v+1 ∧
        (∃ p : Fin n → ℕ, (∀ y, (p y : ℚ) = Branch222.combine (initial P r) f h y) ∧
          boundaryLength (G := G) (highPart p d (!d r) k) = 6) ∧
        charge P (Branch411.restoreRoot r d q) (!Branch411.restoreRoot r d q r) = -1 ∧
        Disk.AdjacentSquares G := by
  classical
  obtain ⟨p,cast,bd,belowRoot,ge,faces,plateau⟩ :=
    mixed_first_gate_high_data P r rep c proper sq saddle frac uRegular anchor xu xs join full occ
      mv pos below bk values cut strict split
  let R := highPart p d (!d r) k
  let W := plateauWhites P p d (!d r) k
  let B := Finset.univ.filter (fun v => P.part v = false ∧ p v = k ∧ Strict d (!d r) v)
  let E := W.erase y
  obtain ⟨m,ray⟩ := rep.source
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have projK := (rep.boundary_reductions (join ▸ full) (join ▸ cut)).1
    (show (k : ℚ) < (height P r (corner u)/6 : ℕ) by rw [←anchor]; exact_mod_cast below)
  have proj : MixedLevelCut (Branch222.combine (initial P r) f h) d ((j : ℚ)+1) := by
    simpa only [hj,Nat.cast_succ] using projK
  by_cases target : d t = !d r
  · exact .inl target
  right
  have yn : y ∉ W := by
    intro yw
    have pure := (Finset.mem_filter.mp yw).2.2.2
    exact target ((strict t mv.target).symm.trans (pure t mv.target))
  have yErase : E = W := Finset.erase_eq_of_not_mem yn
  have mono := inward_nat_mono P cast rep.sourceInteger
  have closed (v w : Fin n) (hv : R v = true) (adj : w ∈ G.neighbors v)
      (hi : k+1 ≤ p w) : R w = true := by
    obtain ⟨g,_,_,vg,wg,_⟩ := edge_faces adj
    have sg := (of_decide_eq_true hv).2 g vg
    exact decide_eq_true ⟨hi,sg ▸ strict_off_level bd (by omega : p w ≠ k) wg⟩
  have mass := corrected_charge_of_order P p mono (k+1) R d (!d r)
    (fun _ hv => (of_decide_eq_true hv).1) closed
  have corr : correction P d (!d r) R = (B.card : ℤ) - W.card := by
    have points (v : Fin n) :
        ((if Strict d (!d r) v ∧ !R v then spin P v else 0) -
          (if R v ∧ ¬Strict d (!d r) v then spin P v else 0)) =
        (if v ∈ B then 1 else 0) - (if v ∈ W then 1 else 0) := by
      by_cases pure : Strict d (!d r) v
      · rcases eq_or_lt_of_le (ge v pure) with eq|lt
        · cases col : P.part v <;> simp [B,W,R,highPart,plateauWhites,spin,pure,col,←eq]
        · cases col : P.part v <;> simp [B,W,R,highPart,plateauWhites,spin,pure,col,lt,lt.ne']
      · simp [B,W,R,highPart,plateauWhites,pure]
    unfold correction
    simp_rw [points]
    rw [Finset.sum_sub_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [zero,corr] at mass
  obtain ⟨large,outside,lower⟩ := Branch222.high_shores P r sq yes no zero faces
  change 3 ≤ boundaryLength (G := G) R at lower
  have width : 3 < boundaryLength (G := G) R :=
    lt_of_le_of_ne lower (fun eq => noThree ⟨R,eq.symm,large,outside⟩)
  have excess : (B.card : ℤ)+2 ≤ W.card := by omega
  have more : 1 < E.card := by rw [yErase]; omega
  obtain ⟨a,aE,e,eE,ae⟩ := Finset.one_lt_card.mp (show 1 < E.card by omega)
  have owns {v} (vE : v ∈ E) :
      P.part v = true ∧ Strict d (!d r) v ∧ level P r v = k ∧
      ∃ q : Face G, v ∈ q.val ∧ height P r (corner q) ≤ 6*k ∧ d q ≠ d r := by
    obtain ⟨vy,hw⟩ := Finset.mem_erase.mp vE
    have details := (Finset.mem_filter.mp hw).2
    have old := (plateau v hw).resolve_left vy
    exact ⟨details.1,details.2.2,old.1,old.2⟩
  obtain ⟨aw,ap,ak,g,ag,gh,gr⟩ := owns aE
  rcases mixed_source_inward_exception P r ray rep.aBands proj with all|⟨i,q,c',z',fan,arr,zj,mz,qh,cr,zr,unique⟩
  · exact (gr (all g (by omega))).elim
  obtain ⟨ew,ep,ek,l,el,lh,lr⟩ := owns eE
  have aq := unique g (by omega) gr ▸ ag
  have eq := unique l (by omega) lr ▸ el
  obtain ⟨g',_,_,cg',zg',_⟩ := edge_faces arr.across
  have zOff (v : Fin n) (hv : Strict d (!d r) v) : v ≠ z' := by
    intro same
    have bad := (cr g' cg').symm.trans (hv g' (same.symm ▸ zg'))
    cases co : d r <;> simp [co] at bad
  obtain ⟨v,vq,vb,vp⟩ := Branch411.compensate_two P r arr aq eq ae (zOff a ap) (zOff e ep) aw ew ap ep
  have ord : level P r v ≤ k := by
    have rad := height_of_radius P r vq
    simp [phase,vb] at rad
    unfold level
    omega
  have atLeast : k ≤ level P r v := by
    obtain ⟨g'',vg'',lo⟩ := black_has_low_corner P r vb
    have vmod := height_mod P r (center v)
    simp [phase,vb] at vmod
    apply le_of_not_gt
    intro vlt
    have lowG : height P r (corner g'') ≤ 6*j := by unfold level at vlt; omega
    have farG : d g'' ≠ d r := by
      have side := vp g'' vg''
      cases co : d r <;> simp [co,side]
    have same := unique g'' (by omega) farG
    rw [same] at lowG
    omega
  have band : level P r v = k := le_antisymm ord atLeast
  let Q := (q.val.filter P.part).toFinset
  have sizeQ : Q.card ≤ 3 := by
    have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
    have ws := face_whites P q
    have count : Q.card = (q.val.filter P.part).length :=
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)
    omega
  have size : E.card ≤ 2 := by
    have zE : z' ∉ E := fun mem => zOff z' (owns mem).2.1 rfl
    have sub : insert z' E ⊆ Q := by
      intro w mem
      rcases Finset.mem_insert.mp mem with rfl|inE
      · simp [Q,arr.wedge.1,arr.wedge.2.1]
      · obtain ⟨white,_,_,g,wg,gh,gr⟩ := owns inE
        have wq := unique g (by omega) gr ▸ wg
        simp [Q,white,wq]
    have card := Finset.card_le_card sub
    rw [Finset.card_insert_of_not_mem zE] at card
    omega
  have changed : f v ≠ initial P r v := by
    intro fixed
    have hf := rep.aLow v (by have := (mv.band P r).1; omega)
    have cv := cast v
    rw [Branch222.combine,fixed,hf,add_sub_cancel_right,initial,band] at cv
    have pv : p v = k := by exact_mod_cast cv
    have mem : v ∈ B := by simp [B,vb,pv,vp]
    have positive := Finset.card_pos.mpr ⟨v,mem⟩
    rw [yErase] at size
    omega
  have raised := (ray.range P r v).resolve_left changed
  rcases ray.band P r k with fix|⟨i',l',black',white',fan',arr',_,_,data⟩
  · exact (changed (fix v band)).elim
  have notWhite : v ≠ white' := fun same => by simp [same,arr'.wedge.2.1] at vb
  have same : v = black' := Classical.byContradiction (fun ne =>
    changed (by simpa [ne,notWhite,Branch411.initial,initial] using data v band))
  have sameQ : i' = q := by
    have l := (Branch411.arrival_levels P r fan' arr').1
    have hm := height_mod P r (corner i')
    simp [phase] at hm
    apply unique i'
    · rw [←same,band] at l
      omega
    · have hh := vp i' (same.symm ▸ fan'.2.1)
      cases co : d r <;> simp [co,hh]
  have qFar : d q = !d r := by simpa [sameQ] using vp i' (same.symm ▸ fan'.2.1)
  have six : boundaryLength (G := G) R = 6 := by
    rw [yErase] at size
    omega
  have blackNotTouch {w : Fin n} (wq : w ∈ q.val) (wp : Strict d (!d r) w) :
      ¬Touch q.val z' w := by
    intro touch
    have adj := touch_adj (List.mem_toFinset.mp q.property) touch
    obtain ⟨g,l,gl,zg,wg,zl,wl⟩ := edge_faces adj
    obtain ⟨g,gq,zg,wg⟩ : ∃ g : Face G, g ≠ q ∧ z' ∈ g.val ∧ w ∈ g.val := by
      by_cases h : g = q
      · exact ⟨l,fun e => gl (h.trans e.symm),zl,wl⟩
      · exact ⟨g,h,zg,wg⟩
    have clash := (zr g zg gq).symm.trans (wp g wg)
    cases co : d r <;> simp [co] at clash
  have blacks : Branch411.doubleCut_removed P r d q false = {v} := by
    ext w
    simp only [Branch411.doubleCut_removed,Finset.mem_filter,List.mem_toFinset,Finset.mem_singleton]
    constructor
    · rintro ⟨wq,wb,wp⟩
      exact opposite_unique P arr.wedge.1 arr.wedge.2.1 wq vq wb vb
        (blackNotTouch wq wp) (blackNotTouch vq vp)
    · rintro rfl
      exact ⟨vq,vb,vp⟩
  have whites : Branch411.doubleCut_removed P r d q true = {a,e} := by
    ext w
    simp only [Branch411.doubleCut_removed,Finset.mem_filter,List.mem_toFinset,
      Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨wq,ww,wp⟩
      by_contra absent
      have hwa : w ≠ a := fun h => absent (.inl h)
      have hwe : w ≠ e := fun h => absent (.inr h)
      have nd : [w,a,e,z'].Nodup := by
        simp [hwa,hwe,zOff w wp,ae,zOff a ap,zOff e ep]
      have card := packing_length [w,a,e,z'] (q.val.filter P.part) nd (by
        simp [wq,ww,aq,aw,eq,ew,arr.wedge.1,arr.wedge.2.1])
      have count : Q.card = (q.val.filter P.part).length :=
        List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)
      simp only [List.length_cons,List.length_nil] at card
      omega
    · rintro (rfl|rfl)
      · exact ⟨aq,aw,ap⟩
      · exact ⟨eq,ew,ep⟩
  have charge := Branch411.doubleCut_restore_charge P r qFar
  rw [zero,blacks,whites,Finset.card_singleton,Finset.card_pair ae] at charge
  refine ⟨q,v,by omega,qFar,same.symm ▸ (sameQ ▸ fan'),vp,raised,⟨p,cast,six⟩,?_,?_⟩
  · norm_num at charge
    exact charge
  by_contra separate
  have dT : d t = d r := by
    cases a : d r <;> cases b : d t <;> simp [a,b] at target ⊢
  have sBand : height P r (corner s)/6 = k+1 := (mv.band P r).1.symm.trans bk
  have bOther {g : Face G} (bg : b ∈ g.val) (gs : g ≠ s) : d g = d r :=
    (strict g (other_corners_shared mv.across mv.start.onFace
      (((mv.tips P r s).1.mpr rfl).2) bg gs)).trans dT
  have bMixed : ¬Strict d (!d r) b := by
    intro pure
    obtain ⟨g,_,_,bg,yg,_⟩ := edge_faces mv.across
    have gs : g ≠ s := fun e => (((mv.tips P r s).1.mpr rfl).2) (e ▸ yg)
    have bad := (bOther bg gs).symm.trans (pure g bg)
    cases co : d r <;> simp [co] at bad
  have qOut : white' ∉ q.val := by simpa [sameQ] using arr'.leftOld
  have wBand : level P r white' = k := (Branch411.arrival_levels P r fan' arr').2.1.trans
    ((Branch411.arrival_levels P r fan' arr').1.symm.trans (same ▸ band))
  have wDown : h white' = initial P r white' := rep.aLow _ (by omega)
  have wVal : p white' = k+1 := by
    have fUp := data white' wBand
    simp only [true_or, eq_self, or_true,if_true,Branch411.initial,wBand] at fUp
    have cv := cast white'
    rw [Branch222.combine,wDown,add_sub_cancel_right,fUp] at cv
    exact_mod_cast (show (p white' : ℚ) = ((k+1 : ℕ) : ℚ) by push_cast; linarith)
  have wRaised : R white' = true := by
    obtain ⟨g,_,_,vg,wg,_⟩ := edge_faces (same.symm ▸ arr'.across)
    have hi : k < p white' := by omega
    exact decide_eq_true ⟨hi,(vp g vg) ▸ strict_off_level bd hi.ne' wg⟩
  have vRaised : R v = true := by
    have cv := cast v
    have vf := rep.aLow v (by omega)
    rw [Branch222.combine,vf,add_sub_cancel_right,raised,Branch411.initial,band] at cv
    have vt : p v = k+1 := by
      exact_mod_cast (show (p v : ℚ) = ((k+1 : ℕ) : ℚ) by push_cast; linarith)
    exact decide_eq_true ⟨by omega,vp⟩
  obtain ⟨tip,wedge⟩ := saddle_has_wedge P r saddle
  obtain ⟨base,_,_,j',g,black',route,arrival,_⟩ := saddle_wedge_on_terminal_arm P r saddle wedge
  have j'k : j' = k := by
    have hh := arm_height P r route
    have up := arrival.unitRise
    omega
  subst j'
  have tipMixed : ¬Strict d (!d r) tip := by
    have touch := mixed_integer_terminal_touches_high P r sq saddle frac mv.start wedge
    obtain ⟨a,b,ab,ba,ta,bb,tb⟩ := edge_faces (touch_adj (List.mem_toFinset.mp s.property) touch)
    obtain ⟨g,gn,bg,tg⟩ : ∃ g : Face G, g ≠ s ∧ _ ∈ g.val ∧ tip ∈ g.val := by
      by_cases eq : a = s
      · exact ⟨b,fun h => ab (eq.trans h.symm),bb,tb⟩
      · exact ⟨a,eq,ba,ta⟩
    intro tp
    have clash := (bOther bg gn).symm.trans (tp g tg)
    cases co : d r <;> simp [co] at clash
  have wPure := (of_decide_eq_true wRaised).2
  have outerHigh {a x : Fin n} (aq : a ∈ q.val) (aw : P.part a = true) (ak : level P r a = k)
      (ap : Strict d (!d r) a) (adj : x ∈ G.neighbors a) (xq : x ∉ q.val) : R x = true := by
    have xb : P.part x = false := by simp [P.cross _ _ adj,aw]
    have ax := G.symmetric _ _ adj
    obtain ⟨g,l,gl,ag,xg,al,xl⟩ := edge_faces adj
    have xNotB : x ≠ b := by
      intro eq
      have bad (i : Face G) (xi : x ∈ i.val) (ai : a ∈ i.val) (is : i ≠ s) : False := by
        have clash := (bOther (eq ▸ xi) is).symm.trans (ap i ai)
        cases co : d r <;> simp [co] at clash
      by_cases gs : g = s
      · exact bad l xl al (fun ls => gl (gs.trans ls.symm))
      · exact bad g xg ag gs
    have xk : level P r x = k+1 := by
      rcases level_step r ax xb with eq|eq
      · have xk : level P r x = k := by omega
        exfalso
        obtain ⟨i,xi,ilo⟩ := black_has_low_corner P r xb
        have im := height_mod P r (corner i)
        simp [phase] at im
        have ih : height P r (corner i) = 6*k := by unfold level at xk; omega
        have ioff : i ≠ q := fun e => xq (e ▸ xi)
        have ai : a ∉ i.val := by
          intro mem
          have far := ap i mem
          have diff : d i ≠ d r := by rw [far]; cases c : d r <;> simp [c]
          exact ioff (unique i (by omega) diff)
        have xf : Fan P r i x := by
          refine ⟨xb,xi,?_⟩
          intro j xj ji
          have aj := other_corners_shared ax xi ai xj ji
          have jq : j ≠ q := fun eq => xq (eq ▸ xj)
          have large : 6*k < height P r (corner j) := by
            apply lt_of_not_ge
            intro h
            have far := ap j aj
            have diff : d j ≠ d r := by rw [far]; cases co : d r <;> simp [co]
            exact jq (unique j (by omega) diff)
          have rad := height_of_radius P r aj
          have hm := height_mod P r (corner j)
          simp [phase,aw] at rad hm
          unfold level at ak
          omega
        have aw' : a ≠ white' := fun eq => qOut (eq ▸ aq)
        have atip : a ≠ tip := fun eq => tipMixed (eq ▸ ap)
        have dif : white' ≠ tip := fun eq => tipMixed (eq ▸ wPure)
        exact three_fan_whites_impossible P r sq aw' atip dif (by
          intro w mem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl|rfl|rfl
          · exact ⟨i,x,xf,ih,ax,ai⟩
          · exact ⟨i',_,fan',by rw [sameQ,qh]; omega,arr'.across,arr'.leftOld⟩
          · exact ⟨_,_,route.fan P r,arm_height P r route,arrival.across,arrival.leftOld⟩)
      · omega
    have xNotY : x ≠ y := fun eq => by simp [eq,mv.white] at xb
    have fixed : h x = initial P r x := by simpa [xNotB,xNotY] using values x xk
    have px : k < p x := by
      have hc := cast x
      rw [Branch222.combine,fixed,add_sub_cancel_right] at hc
      rcases ray.range P r x with fx|fx <;>
        rw [fx,Branch411.initial,xk] at hc <;> push_cast at hc <;> exact_mod_cast
          (show (k : ℚ) < (p x : ℚ) by linarith)
    exact decide_eq_true ⟨px,(ap g ag) ▸ strict_off_level bd px.ne' xg⟩
  have nearA : Touch q.val v a ∧ Touch q.val v e := by
    obtain ⟨i,j,ij,vi,vj⟩ := two_neighbors (List.mem_toFinset.mp q.property) vq
    have ends {w : Fin n} (vi : Touch q.val v w) : w = a ∨ w = e := by
      have wq := (touch_ends vi).2
      have ww : P.part w = true := by
        simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) vi),vb]
      have wz : w ≠ z' := fun h => blackNotTouch vq vp (h ▸ vi.symm)
      apply Classical.byContradiction
      intro absent
      have nd : [w,a,e,z'].Nodup := by
        have hwa : w ≠ a := fun h => absent (.inl h)
        have hwe : w ≠ e := fun h => absent (.inr h)
        simp [hwa,hwe,wz,ae,zOff a ap,zOff e ep]
      have card := packing_length [w,a,e,z'] (q.val.filter P.part) nd (by
        simp [wq,ww,aq,aw,eq,ew,arr.wedge.1,arr.wedge.2.1])
      have count : Q.card = (q.val.filter P.part).length :=
        List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)
      simp only [List.length_cons,List.length_nil] at card
      omega
    rcases ends vi with rfl|rfl <;> rcases ends vj with rfl|rfl
    · exact (ij rfl).elim
    · exact ⟨vi,vj⟩
    · exact ⟨vj,vi⟩
    · exact (ij rfl).elim
  have degree {w : Fin n} (wq : w ∈ q.val) (ww : P.part w = true) (wk : level P r w = k)
      (wp : Strict d (!d r) w) (vw : Touch q.val v w) : Disk.inwardDegree G R w = 2 := by
    obtain ⟨i,j,ij,wi,wj⟩ := two_neighbors (List.mem_toFinset.mp q.property) wq
    obtain ⟨u,wu,uq,uv⟩ : ∃ u ∈ G.neighbors w, u ∈ q.val ∧ u ≠ v := by
      by_cases eq : i = v
      · exact ⟨j,touch_adj (List.mem_toFinset.mp q.property) wj,(touch_ends wj).2,
          fun e => ij (eq.trans e.symm)⟩
      · exact ⟨i,touch_adj (List.mem_toFinset.mp q.property) wi,(touch_ends wi).2,eq⟩
    have ub : P.part u = false := by simp [P.cross _ _ wu,ww]
    have uOff : R u = false := by
      cases hi : R u
      · rfl
      exfalso
      have up := (of_decide_eq_true hi).2
      have mem : u ∈ Branch411.doubleCut_removed P r d q false := by
        simp [Branch411.doubleCut_removed,uq,ub,up]
      rw [blacks,Finset.mem_singleton] at mem
      exact uv mem
    apply two_inward_degree wu uOff
    intro x wx xu
    by_cases xv : x = v
    · exact xv.symm ▸ vRaised
    have xq : x ∉ q.val := by
      intro mem
      have touch := Disk.facial_induced wx wq mem
      have wu' := Disk.facial_induced wu wq uq
      exact (Disk.two_rim_options vw.symm wu' (Ne.symm uv) touch).elim xv xu
    exact outerHigh wq ww wk wp wx xq
  let S := Disk.adjoin R a
  let T := Disk.adjoin S e
  have aOff : R a = false := by
    have atP := (Finset.mem_filter.mp (Finset.mem_erase.mp aE).2).2.2.1
    simp [R,highPart,atP]
  have eOff : R e = false := by
    have atP := (Finset.mem_filter.mp (Finset.mem_erase.mp eE).2).2.2.1
    simp [R,highPart,atP]
  have eS : S e = false := by simp [S,Disk.adjoin,eOff,ae.symm]
  have ea : a ∉ G.neighbors e := by
    intro adj
    have co := P.cross _ _ adj
    simp [aw,ew] at co
  have step1 := Disk.adjoin_perimeter (G := G) R a aOff
  have step2 := Disk.adjoin_perimeter (G := G) S e eS
  change boundaryLength (G := G) S + _ = _ at step1
  change boundaryLength (G := G) T + _ = _ at step2
  rw [six,degree aq aw ak ap nearA.1] at step1
  rw [Disk.adjoin_degree_same ea,degree eq ew ek ep nearA.2] at step2
  have four : boundaryLength (G := G) T = 4 := by omega
  have bEmpty : B.card = 0 := by rw [yErase] at size; omega
  have plateauPair {x : Fin n} (xp : p x = k) (pure : Strict d (!d r) x) :
      x = a ∨ x = e := by
    cases col : P.part x
    · have mem : x ∈ B := by simp [B,col,xp,pure]
      have one := Finset.card_pos.mpr ⟨x,mem⟩
      omega
    · have mem : x ∈ W := by simp [W,plateauWhites,col,xp,pure]
      have xe : x ∈ E := yErase.symm ▸ mem
      have sub : {a,e} ⊆ E := Finset.insert_subset aE (Finset.singleton_subset_iff.mpr eE)
      have eq : E = {a,e} := (Finset.eq_of_subset_of_card_le sub
        (by rw [Finset.card_pair ae]; exact size)).symm
      simpa [eq] using xe
  have all : T = Branch600.pureShore d (!d r) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [T,S,Disk.adjoin,Branch600.pureShore,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro ((mem|rfl)|rfl)
      · exact (of_decide_eq_true mem).2
      · exact ap
      · exact ep
    · intro pure
      rcases eq_or_lt_of_le (ge x pure) with eq|lt
      · rcases plateauPair eq.symm pure with rfl|rfl <;> simp
      · exact .inl (.inl (decide_eq_true ⟨lt,pure⟩))
  have out : 4 < (vertices (fun u => !T u)).card := by
    have br : b ∉ r.val := by
      intro mem
      have rad := height_of_radius P r mem
      simp [phase,mv.start.black,root_height] at rad
      unfold level at bk
      omega
    have sub : insert b r.val.toFinset ⊆ vertices (fun u => !T u) := by
      intro u um
      have off : ¬Strict d (!d r) u := by
        rcases Finset.mem_insert.mp um with rfl|um
        · exact bMixed
        · intro pure
          have clash := pure r (List.mem_toFinset.mp um)
          cases co : d r <;> simp [co] at clash
      simp [vertices,all,Branch600.pureShore,off]
    have sz := Finset.card_le_card sub
    rw [Finset.card_insert_of_not_mem (by simpa using br),
      List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp r.property)).1,sq] at sz
    omega
  have largeR : 3 ≤ (vertices R).card := by
    obtain ⟨x,adj,xq⟩ := neighbor_off_face aq
    have xR := outerHigh aq aw ak ap adj xq
    have xv : x ≠ v := fun e => xq (e.symm ▸ vq)
    have xb : P.part x = false := by simp [P.cross _ _ adj,aw]
    have xw : x ≠ white' := fun e => by simp [e,arr'.wedge.2.1] at xb
    have vw : v ≠ white' := fun e => qOut (e ▸ vq)
    have sub : {v,white',x} ⊆ vertices R := by
      intro u um
      simp only [Finset.mem_insert,Finset.mem_singleton] at um
      rcases um with rfl|rfl|rfl <;> simp [vertices,vRaised,wRaised,xR]
    have card := Finset.card_le_card sub
    have size : ({v,white',x} : Finset (Fin n)).card = 3 := by simp [vw,xv.symm,xw.symm]
    omega
  have cS : (vertices S).card = (vertices R).card+1 := Disk.adjoin_vertices aOff
  have cT : (vertices T).card = (vertices S).card+1 := Disk.adjoin_vertices eS
  obtain ⟨cap,len,eq|eq⟩ := Disk.square_cap_of_four_of_separation four (by omega) (by omega) separate noThree
  · rw [eq,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp cap.property)).1,len] at cT
    omega
  · rw [eq,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp cap.property)).1,len] at out
    omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_first_gate_perimeter
