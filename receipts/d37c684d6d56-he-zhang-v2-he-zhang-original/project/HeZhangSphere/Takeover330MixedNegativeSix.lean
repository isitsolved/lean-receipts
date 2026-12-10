import HeZhangSphere.Takeover330MixedNegativeGate

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch411 Seam

open private matched_pure_three_of_two_colors from HeZhangSphere.Takeover330MixedNegativeGate
open private pure_white_unchanged from HeZhangSphere.Branch222DownwardGates
open private opposite_unique from HeZhangSphere.Branch330Fraction
open private proper_color_eq_iff from HeZhangSphere.Branch330MixedRecorded

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Only the live source ray can supply an exposed old ear strictly
below its terminal and at or above the ended integer ray. -/
theorem mixed_ordinary_ear_raised_after_integer
    {s u : Face G} {f : Fin n → ℚ} {m k : ℕ} (ray : Repaired P r m u f)
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r s)
    (above : height P r (corner s)/6 ≤ k) (below : k < height P r (corner u)/6)
    {D : Face G → Bool} {v : Fin n} (ear : v ∈ ordinaryEars P r D k) :
    f v = Branch600.initial P r v+1 := by
  classical
  obtain ⟨p,q,b,z,fan,arr,ph,_,zUp⟩ := active_source_band P r ray below
  have zExposed (g : Face G) (zg : z ∈ g.val) : 6*k < height P r (corner g) := by
    by_cases gq : g = q
    · have rise := arr.unitRise
      rw [gq]
      omega
    have gp : g ≠ p := fun e => arr.leftOld (e ▸ zg)
    have bg := other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew zg gq
    rw [fan.2.2 g bg gp,ph]
    omega
  obtain ⟨u',c,fan',uh,cv,vu⟩ := ordinary_ear_fan P r ear
  obtain ⟨o,orr,ob,dead,last⟩ := integer_ended_ray P r saddle
  obtain ⟨i,j,first,hi⟩ := every_fan_on_arm P r fan
  obtain ⟨l,j',second,hl⟩ := every_fan_on_arm P r fan'
  have jk : j = k := by omega
  have j'k : j' = k := by omega
  subst j j' 
  have alive {base : Fin n} {a : Face G} {b w : Fin n} (route : Arm P r base k a b)
      (bw : w ∈ G.neighbors b) (wa : w ∉ a.val)
      (ex : ∀ g : Face G, w ∈ g.val → 6*k < height P r (corner g)) : base ≠ o := by
    rintro rfl
    rcases eq_or_lt_of_le above with same|after
    · obtain ⟨g,wg,gh⟩ := last a b (same.symm ▸ route) w bw wa
      exact (not_lt_of_ge (by omega : height P r (corner g) ≤ 6*k)) (ex g wg)
    · exact dead k after a b route
  have io := alive first arr.across arr.leftOld zExposed
  have lo := alive second cv vu (Finset.mem_filter.mp ear).2
  have il : i = l := by
    by_contra ne
    let roots := r.val.filter (fun w => !P.part w)
    have len : roots.length = 2 := by
      have total := (List.filter_append_perm P.part r.val).length_eq
      have h := face_whites P r
      simp only [List.length_append] at total
      unfold roots
      omega
    have fi := first.base_fan P r
    have fl := second.base_fan P r
    have count := packing_length [i,l,o] roots
      (by simp [ne,io,lo])
      (by simp [roots,fi.1,fi.2.1,fl.1,fl.2.1,orr,ob])
    simp [len] at count
  obtain ⟨rfl,rfl⟩ := first.deterministic P r (il.symm ▸ second)
  have same := next_white_unique fan.2.1 arr.across cv arr.leftOld vu
  exact same ▸ zUp

/-- A regular gate of the integer arm has the root color throughout
the actual repair. The first recorded integer move fixes that color. -/
theorem MixedRepairs.regular_gate_root_color
    {s u a t : Face G} {x b y : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z) (saddle : 2 ≤ arity P r s)
    (sq : r.val.length = 4) (uRegular : arity P r u ≤ 1) (ur : u ≠ r)
    (anchor : level P r x = height P r (corner u)/6)
    (order : height P r (corner s)/6 ≤ level P r x)
    (join : F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
      (Branch222.combine (Branch600.initial P r) h z)) x)
    (atS : occupancyQ P F s = 1) (atU : 1 ≤ occupancyQ P F u)
    (mv : Inward P r a t b y) (moved : h b ≠ Branch600.initial P r b)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) :
    c a = c r := by
  obtain ⟨p,b',w,first,bk,wk,vals,_⟩ :=
    rep.first_integer_rhombus P r c proper sq saddle uRegular ur (anchor ▸ order) anchor join atS atU
  obtain ⟨d,A,B,properD,_,used,_⟩ := rep.armColors
  have bw : b' ≠ w := unequal G (dartOf G first.across)
  have changed : h b' ≠ Branch600.initial P r b' := by rw [vals b' bk]; simp [bw]
  have colS : d s = A := Branch222.color_exclusive P r d properD
    ⟨s,p,b',w,first,rfl,.inl rfl⟩ (used b' changed)
  have colA : d a = A := Branch222.color_exclusive P r d properD
    ⟨a,t,b,y,mv,rfl,.inl rfl⟩ (used b moved)
  have same := (proper_color_eq_iff P c d proper properD (undirected (dartOf G mv.across)) a s).mpr
    (colA.trans colS.symm)
  exact same.trans (saddle_root_color P r c proper saddle)

/-- A negative six-edge source rollback with an exceptional low
face has only one strict vertex outside its repaired high region. -/
theorem negative_regular_exception_six_pure_bound
    {s u q : Face G} {w : Fin n} {f : Fin n → ℚ} {m j : ℕ}
    (ray : Repaired P r m u f) (sq : r.val.length = 4)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (above : height P r (corner s)/6 ≤ j+1)
    (below : j+1 < height P r (corner u)/6) (wAbove : j+1 < level P r w)
    {D : Face G → Bool} (cut : MissedLevel (G := G) f j D)
    (negative : charge P D (!D r) = -1)
    (faces : ∀ g : Face G, D g = !D r ↔ ∃ v ∈ g.val, repairedHigh r f D (j+1) v = true)
    (qLow : height P r (corner q) ≤ 6*(j+1)) (qFar : D q = !D r)
    (six : boundaryLength (G := G) (highShore P r D (j+1)) = 6)
    {b y : Fin n} (byNe : b ≠ y) (bHigh : highShore P r D (j+1) b = true)
    (yHigh : highShore P r D (j+1) y = true)
    (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)) :
    boundaryLength (G := G) (pureShore D (!D r)) ≤ 5 := by
  classical
  let S := restoreRoot r D q
  let R := repairedHigh r f D (j+1)
  obtain ⟨old,same⟩ := ray.rollback_exception P r cut qLow qFar
  obtain ⟨a,u',z,fan,arr,qh,changes,bRoot,zRoot⟩ := ray.exception_band P r cut qLow qFar
  have sr : S r = D r := by simp [S,restoreRoot]
  obtain ⟨v,vq,vHigh⟩ := (faces q).mp qFar
  have vFan := exceptional_high_is_outgoing_fan P r ray qh vq vHigh
  have vPure : Strict D (!D r) v := (of_decide_eq_true vHigh).2
  have vLevel : level P r v ≤ j+1 := by
    have rad := height_of_radius P r vq
    simp [phase,vFan.1] at rad
    unfold level
    omega
  have noTouch {p : Fin n} (pp : Strict D (!D r) p) : ¬Touch q.val z p := by
    intro touch
    obtain ⟨g,l,gl,zg,pg,zl,pl⟩ := edge_faces (touch_adj (List.mem_toFinset.mp q.property) touch)
    obtain ⟨g,gq,zg,pg⟩ : ∃ g : Face G, g ≠ q ∧ z ∈ g.val ∧ p ∈ g.val := by
      by_cases h : g = q
      · exact ⟨l,fun e => gl (h.trans e.symm),zl,pl⟩
      · exact ⟨g,h,zg,pg⟩
    have clash := (zRoot g zg gq).symm.trans (pp g pg)
    cases co : D r <;> simp [co] at clash
  have blacks : doubleCut_removed P r D q false = {v} := by
    ext x
    simp only [doubleCut_removed,Finset.mem_filter,List.mem_toFinset,Finset.mem_singleton]
    constructor
    · rintro ⟨xq,xb,xp⟩
      exact opposite_unique P arr.wedge.1 arr.wedge.2.1 xq vq xb vFan.1
        (noTouch xp) (noTouch vPure)
    · rintro rfl
      exact ⟨vq,vFan.1,vPure⟩
  let W := doubleCut_removed P r D q true
  have wSpecs {w : Fin n} (mem : w ∈ W) :
      w ∈ q.val ∧ P.part w = true ∧ Strict D (!D r) w := by
    simpa [W,doubleCut_removed] using mem
  have lowRoot {g : Face G} (gq : g ≠ q) (low : height P r (corner g) ≤ 6*(j+1)) :
      D g = D r := by
    have gr := low_corner_root P r old low
    change S g = S r at gr
    simpa [S,restoreRoot,gq] using gr
  have capE : (lowWhites P r S (j+1)).card ≤ 1 := by
    have budget := (integer_ended_ray P r saddle).ordinary_ear_count_at_or_above P r sq D above
    apply (Finset.card_le_card ?_).trans budget
    intro p mem
    obtain ⟨white,band,pure⟩ := (Finset.mem_filter.mp mem).2
    have off : p ∉ q.val := by
      intro pq
      have bad := pure q pq
      rw [sr,show S q = D r by simp [S,restoreRoot]] at bad
      cases co : D r <;> simp [co] at bad
    have pp : Strict D (!D r) p := by
      intro g pg
      have eq := pure g pg
      rw [sr,show S g = D g by simp [S,restoreRoot,show g ≠ q from fun e => off (e ▸ pg)]] at eq
      exact eq
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,pp,band.le,white⟩,?_⟩
    intro g pg
    apply lt_of_not_ge
    intro low
    have clash := (lowRoot (show g ≠ q from fun e => off (e ▸ pg)) low).symm.trans (pp g pg)
    cases co : D r <;> simp [co] at clash
  have posW : 0 < W.card := by
    have mass := doubleCut_restore_charge P r qFar
    have oldMass := doubleCut_old_charge P r old
    change (boundaryLength (G := G) (highShore P r S (j+1)) : ℤ) =
      -3*charge P S (!S r) + 3*(lowWhites P r S (j+1)).card at oldMass
    rw [same,six] at oldMass
    change charge P S (!S r) = charge P D (!D r) +
      ((doubleCut_removed P r D q false).card : ℤ) - W.card at mass
    rw [negative,blacks,Finset.card_singleton] at mass
    omega
  have inRepaired {p : Fin n} (high : highShore P r D (j+1) p = true) : R p = true := by
    obtain ⟨ph,pure⟩ := of_decide_eq_true high
    have hi : (j : ℚ)+1 < (level P r p : ℚ) := by exact_mod_cast ph
    have gt : ((j+1 : ℕ) : ℚ) < f p := by
      rcases ray.range P r p with eq|eq <;> unfold Branch411.initial at eq <;> push_cast <;> linarith
    exact decide_eq_true ⟨gt,pure⟩
  have wOff {w : Fin n} (mem : w ∈ W) : R w = false := by
    obtain ⟨wq,ww,wp⟩ := wSpecs mem
    cases eq : R w
    · rfl
    · have b := (exceptional_high_is_outgoing_fan P r ray qh wq eq).1
      simp [ww] at b
  have degree {w : Fin n} (mem : w ∈ W) : 2 ≤ Disk.inwardDegree G R w := by
    obtain ⟨wq,ww,wp⟩ := wSpecs mem
    have vw := Branch222.exceptional_white_touches_raised_black P r ray cut qh qFar wq ww wp vFan
    obtain ⟨e,ew,eq⟩ := Branch222.terminal_exterior_neighbor wq
    have wk := Branch222.exceptional_white_level P r ray cut qh qFar wq ww wp
    have ne : e ≠ v := fun same => eq (same.symm ▸ vq)
    rcases Branch222.exceptional_external_high_or_fractional P r old qh wq ww wk wp ew eq with hi|⟨a,stop⟩
    · exact Branch222.terminal_two_inward ew vw ne (inRepaired (same ▸ hi)) vHigh
    · have same := mixed_fractional_saddle_unique P r sq saddle frac w (.inr ⟨a,e,q,stop⟩)
      rw [same] at wk
      omega
  have sixR : boundaryLength (G := G) R = 6 :=
    (ray.perimeter P r D (j+1) (by simpa [MissedLevel,Nat.cast_add,Nat.cast_one] using cut)).1.trans six
  have smallW : W.card ≤ 1 := by
    apply le_of_not_gt
    intro large
    obtain ⟨i,im,l,lm,il⟩ := Finset.one_lt_card.mp large
    have give : ¬i ∈ G.neighbors l := by
      intro li
      have co := P.cross _ _ li
      simp [(wSpecs im).2.1,(wSpecs lm).2.1] at co
    have inside : 3 ≤ (vertices R).card := by
      have bv : v ≠ b := by have hi := (of_decide_eq_true bHigh).1; intro e; rw [e] at vLevel; omega
      have vy : v ≠ y := by have hi := (of_decide_eq_true yHigh).1; intro e; rw [e] at vLevel; omega
      have sub : {v,b,y} ⊆ vertices R := by
        intro p mem
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,vHigh⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,inRepaired bHigh⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,inRepaired yHigh⟩
      simpa [bv,vy,byNe] using Finset.card_le_card sub
    have whites := face_whites P r
    obtain ⟨p,pr⟩ := List.exists_mem_of_length_pos (show 0 < (r.val.filter P.part).length by omega)
    obtain ⟨pr,pw⟩ := List.mem_filter.mp pr
    have pLow : f p < (j : ℚ)+1 := by rw [repaired_root_white_zero P r ray pr pw]; positivity
    let T := vertices (fun v => !pureShore D (!D r) v)
    have room : 4 < T.card := root_anchor_outside P r sq pr pw (ray.low_shore P r j D cut p pLow)
    have iNot : i ∉ T := by simp [T,vertices,pureShore,(wSpecs im).2.2]
    have lNot : l ∉ T := by simp [T,vertices,pureShore,(wSpecs lm).2.2]
    have sub : insert i (insert l T) ⊆ vertices (fun v => !R v) := by
      intro v mem
      simp only [Finset.mem_insert] at mem
      rcases mem with rfl|rfl|mem
      · simp [vertices,wOff im]
      · simp [vertices,wOff lm]
      · have notPure : ¬Strict D (!D r) v := by simpa [T,vertices,pureShore] using mem
        have eq : R v = false := by
          cases hi : R v
          · rfl
          · exact (notPure (of_decide_eq_true hi).2).elim
        simp [vertices,eq]
    have out := Finset.card_le_card sub
    rw [Finset.card_insert_of_not_mem (by simp [il,iNot]),Finset.card_insert_of_not_mem lNot] at out
    exact Disk.no_six_with_two_outer_vertices sixR il give (wOff im) (wOff lm)
      (degree im) (degree lm) inside (by omega) separate noThree
  have wOne : W.card = 1 := by omega
  obtain ⟨p,pm⟩ := Finset.card_pos.mp posW
  have single : W = {p} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr pm)
    (by rw [Finset.card_singleton,wOne])).symm
  have pureEq : pureShore D (!D r) = Disk.adjoin R p := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [pureShore,decide_eq_true_eq,Disk.adjoin,Bool.or_eq_true]
    constructor
    · intro pure
      by_cases hi : ((j+1 : ℕ) : ℚ) < f w
      · exact .inl (decide_eq_true ⟨hi,pure⟩)
      have notLow : ¬f w < (j : ℚ)+1 := by
        intro lt
        obtain ⟨L⟩ := link_exists (G := G) w
        have clash := (ray.low_shore P r j D cut w lt _ (L.incident 0)).symm.trans (pure _ (L.incident 0))
        cases co : D r <;> simp [co] at clash
      have fAt : f w = (j : ℚ)+1 := by push_cast at hi; linarith
      have blackOff : P.part w ≠ false := by
        intro black
        obtain ⟨a,wa,lo⟩ := black_has_low_corner P r black
        have oldLe : (level P r w : ℚ) ≤ f w := by
          rcases ray.range P r w with eql|eql <;> unfold Branch411.initial at eql <;> linarith
        have lev : level P r w ≤ j+1 := by
          rw [fAt] at oldLe
          exact_mod_cast oldLe
        have mod := height_mod P r (center w)
        simp [phase,black] at mod
        have low : height P r (corner a) ≤ 6*(j+1) := by unfold level at lev; omega
        have aq : a = q := by
          apply Classical.byContradiction
          intro ne
          have clash := (lowRoot ne low).symm.trans (pure a wa)
          cases co : D r <;> simp [co] at clash
        have mem : w ∈ doubleCut_removed P r D q false := by
          simp [doubleCut_removed,aq ▸ wa,black,pure]
        rw [blacks,Finset.mem_singleton] at mem
        have contradiction := (of_decide_eq_true vHigh).1
        rw [←mem,fAt] at contradiction
        push_cast at contradiction
        linarith
      have white : P.part w = true := by cases col : P.part w <;> simp_all
      have wq : w ∈ q.val := by
        apply Classical.byContradiction
        intro off
        have wk := pure_white_unchanged P r ray cut white pure fAt
        have ordinary : w ∈ ordinaryEars P r D (j+1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,pure,wk.le,white⟩,?_⟩
          intro g wg
          apply lt_of_not_ge
          intro low
          have clash := (lowRoot (show g ≠ q from fun eq => off (eq ▸ wg)) low).symm.trans (pure g wg)
          cases co : D r <;> simp [co] at clash
        have raised := mixed_ordinary_ear_raised_after_integer P r ray sq saddle above below ordinary
        simp [Branch600.initial,wk,Nat.cast_add] at raised
        linarith
      have mem : w ∈ W := by simp [W,doubleCut_removed,wq,white,pure]
      rw [single,Finset.mem_singleton] at mem
      exact .inr mem
    · rintro (high|rfl)
      · exact (of_decide_eq_true high).2
      · exact (wSpecs pm).2.2
  have step := Disk.adjoin_perimeter (G := G) R p (wOff pm)
  rw [←pureEq,sixR] at step
  have low := degree pm
  omega

set_option maxHeartbeats 1000000 in
/-- In the strictly lower regular branch the negative source cut
must have an exceptional low face and a nine-edge high boundary. -/
theorem mixed_forcing_or_anchor_or_negative_nine
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s : Face G} {w : Fin n}
    (separate : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (x : Fin n) (c u : Face G) (f h z F : Fin n → ℚ)
        (M : Perfect G) (d : Face G → Bool) (k : ℕ),
      c.val ∈ C ∧ x ∈ c.val ∧ MixedRepairs P r s u f h z ∧
      EndedRay P r (level P r x) ∧ level P r x = height P r (corner u)/6 ∧
      level P r w = level P r x ∧ u ≠ r ∧ x ∈ u.val ∧
      ((P.part x = true ∧ WhiteAnchorLowPair P r x) ∨ ∃ z d, TwoThirds P r u x z d) ∧
      F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
        (Branch222.combine (Branch600.initial P r) h z)) x ∧
      Branch600.Binary P F ∧ (supp P F).card = 2*A.length+B.length ∧
      (∀ e, atVertex x e → load P F e = 1) ∧
      (∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0)) ∧
      (∃ a, d a = true) ∧ (∃ a, d a = false) ∧
      ConnectedSide (fun a => d a = true) ∧ ConnectedSide (fun a => d a = false) ∧
      MixedLevelCut F d k ∧ (∀ b, charge P d b = 0) ∧
      (∀ b v, Strict d b v → Strict d b (M.mate v)) ∧
      (∀ b, shoreCount d b A = shoreCount d b B ∧
        shoreCount d b A = shoreCount d b C + (if d c = b then 1 else 0)) ∧
      0 < k ∧
      ((k < level P r x ∧ height P r (corner s)/6 ≤ k ∧
        ∃ (a t : Face G) (b y : Fin n), Inward P r a t b y ∧ d a = d r ∧
          level P r b = k+1 ∧
          (∃ e : Edge G, atVertex b e ∧ atVertex (M.mate b) e ∧ selected P r e ∧ BondEdge d e) ∧
          let D : Face G → Bool := fun q => if q = a then !d r else d q
          MixedLevelCut f D (k : ℚ) ∧ Strict D (!D r) b ∧
          (∀ q : Face G, D q = !D r ↔ ∃ v ∈ q.val, Branch411.repairedHigh r f D k v = true) ∧
          charge P D (!D r) = -1 ∧
          boundaryLength (G := G) (highShore P r D k) = 9 ∧
          ¬Strict D (!D r) (M.mate b) ∧
          ∃ q : Face G, height P r (corner q) = 6*k ∧ D q = !D r) ∨
        (k = level P r x ∧ height P r (corner s)/6 ≤ level P r x+1)) := by
  classical
  rcases mixed_forcing_or_anchor_or_negative_regular P r part ac bc cc qa qb qc ra sq
    separate saddle frac with
    done|⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
      yes,no,ct,cf,cut,zero,internal,counts,pos,bands⟩
  · exact .inl done
  refine .inr ⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
    yes,no,ct,cf,cut,zero,internal,counts,pos,?_⟩
  rcases bands with ⟨below,above,a,t,b,y,mv,aRoot,bk,hit,rolled,bPure,faces,negative,width,exit⟩|anchor
  · left
    let D : Face G → Bool := fun q => if q = a then !d r else d q
    let R := pureShore d (!d r)
    have ar : a ≠ r := by
      intro eq
      have h := (mv.band P r).1
      rw [eq,root_height] at h
      omega
    have Dr : D r = d r := by simp [D,ar.symm]
    have haveGate : ∃ e : Edge G, atVertex b e ∧ BondEdge d e := by
      obtain ⟨e,be,_,_,cross⟩ := hit
      exact ⟨e,be,cross⟩
    have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
        largeShore R ∧ largeShore (fun v => !R v) := by
      rintro ⟨R,len,left,right⟩
      exact no_three_seam part ac bc cc qa qb qc R len ⟨left,right⟩
    have covered (g : Face G) : 0 < occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
    have far : ∃ g, d g = !d r := by
      cases co : d r
      · simpa [co] using yes
      · simpa [co] using no
    have aMany := fractional_matched_shore_many P part ac bc cc M internal cut covered c counts _ far
    have bMany : 2 ≤ shoreCount d (!d r) B := (counts (!d r)).1 ▸ aMany
    obtain ⟨growth,off,degree⟩ := negative_regular_gate_adjoins_tip P r rep saddle frac sq xl eq full
      covered pos above below cut (zero _) M (internal _) noThree mv bk haveGate aRoot negative
    obtain ⟨j,jk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    obtain ⟨m,ray⟩ := rep.source
    have jCut : MissedLevel (G := G) f j D := by
      simpa only [MixedLevelCut,MissedLevel,jk,Nat.cast_succ] using rolled
    have cut' : MixedLevelCut F d ((j+1 : ℕ) : ℚ) := by rw [←Nat.succ_eq_add_one,←jk]; exact cut
    obtain ⟨q,qLow,qFar⟩ : ∃ q : Face G, height P r (corner q) ≤ 6*k ∧ D q ≠ D r := by
      apply Classical.byContradiction
      intro absent
      have low (g : Face G) (hg : height P r (corner g) ≤ 6*(j+1)) : D g = d r := by
        rw [←Dr]
        exact Classical.byContradiction (fun bad => absent ⟨g,by omega,bad⟩)
      exact no_negative_regular_rollback_without_low_corner P r part ac bc cc ra sq separate noThree
        saddle ray (by omega) cut' covered M (internal _) aMany bMany ar jCut negative low
        mv.start.black growth off degree
    have qSide : D q = !D r := by cases hr : D r <;> cases hq : D q <;> simp [hr,hq] at qFar ⊢
    have qLow' : height P r (corner q) ≤ 6*(j+1) := by omega
    obtain ⟨_,_,_,_,_,qh,_,_,_⟩ := ray.exception_band P r jCut qLow' qSide
    have byNe : b ≠ y := unequal G (dartOf G mv.across)
    have yk := mv.flat.symm.trans bk
    have bHigh : highShore P r D (j+1) b = true := decide_eq_true ⟨by omega,bPure⟩
    have yHigh : highShore P r D (j+1) y = true := by
      let mask (v : Fin n) : ℕ := if f v = (k : ℚ) then 1 else 0
      have bd : BoundaryAt D mask 1 := fun e diff => by simp [mask,(rolled e diff).1,(rolled e diff).2]
      have maskY : mask y ≠ 1 := by
        have lo : (k : ℚ) < (level P r y : ℚ) := by exact_mod_cast (show k < level P r y by omega)
        have ne : f y ≠ (k : ℚ) := by
          rcases ray.range P r y with eq|eq <;> unfold Branch411.initial at eq <;> intro bad <;> linarith
        simp [mask,ne]
      obtain ⟨g,_,_,bg,yg,_⟩ := edge_faces mv.across
      exact decide_eq_true ⟨by omega,(bPure g bg) ▸ strict_off_level bd maskY yg⟩
    have nine : boundaryLength (G := G) (highShore P r D k) = 9 := by
      rcases Finset.mem_insert.mp width with six|nine
      · exfalso
        have bound := negative_regular_exception_six_pure_bound P r ray sq saddle frac
          (by omega) (by omega) (by omega) jCut negative
          (by rwa [←Nat.succ_eq_add_one,←jk]) qLow' qSide
          (by rwa [←Nat.succ_eq_add_one,←jk]) byNe bHigh yHigh separate noThree
        have per := Disk.adjoin_perimeter (G := G) R b off
        rw [←growth,degree] at per
        change boundaryLength (G := G) (pureShore D (!D r)) + 2*1 =
          boundaryLength (G := G) R + 3 at per
        have upper : boundaryLength (G := G) R ≤ 4 := by omega
        have inside : 3 ≤ (vertices R).card :=
          matched_pure_three_of_two_colors P part ac bc cc cut covered M (internal _) aMany bMany
        have whites := face_whites P r
        obtain ⟨p,pw⟩ := List.exists_mem_of_length_pos (show 0 < (r.val.filter P.part).length by omega)
        obtain ⟨pr,pw⟩ := List.mem_filter.mp pw
        have low : f p < (j : ℚ)+1 := by rw [repaired_root_white_zero P r ray pr pw]; positivity
        have pNear : Strict d (d r) p := by
          intro g pg
          have s := ray.low_shore P r j D jCut p low g pg
          rw [Dr] at s
          by_cases ga : g = a
          · have clash := (show D g = !d r by simp [D,ga]).symm.trans s
            cases co : d r <;> simp [co] at clash
          · simpa [D,ga] using s
        have outside : 4 < (vertices (fun v => !R v)).card := root_anchor_outside P r sq pr pw pNear
        have pairs {Q : Fin n → Bool} (bound : 2 ≤ (vertices Q).card) : largeShore Q := by
          obtain ⟨u,um,v,vm,uv⟩ := Finset.one_lt_card.mp (show 1 < (vertices Q).card by omega)
          exact ⟨u,v,(Finset.mem_filter.mp um).2,(Finset.mem_filter.mp vm).2,uv⟩
        have two := pairs (Q := R) (by omega)
        have twoOut := pairs (Q := fun v => !R v) (by omega)
        obtain ⟨i,_,inR,_,_⟩ := (show largeShore R from two)
        obtain ⟨o,_,outR,_,_⟩ := (show largeShore (fun v => !R v) from twoOut)
        have min := at_least_three_crossings (G := G) R ⟨i,inR⟩ ⟨o,by simpa using outR⟩
        have neThree : boundaryLength (G := G) R ≠ 3 := fun len => noThree ⟨R,len,two,twoOut⟩
        have four : boundaryLength (G := G) R = 4 := by omega
        obtain ⟨cap,len,capR|capOther⟩ :=
          Disk.square_cap_of_four_of_separation four (by omega) (by omega) separate noThree
        · have yIn : R y = true := by
            have yd : pureShore D (!D r) y = true := decide_eq_true (of_decide_eq_true yHigh).2
            have ne : y ≠ b := by intro e; exact byNe e.symm
            rw [growth] at yd
            simpa [Disk.adjoin,ne] using yd
          have yCap : y ∈ cap.val := by
            apply List.mem_toFinset.mp
            rw [←capR]
            simp [vertices,yIn]
          have bOff : b ∉ cap.val := by
            intro mem
            have test := List.mem_toFinset.mpr mem
            rw [←capR] at test
            have off' : R b = false := off
            simp [vertices,off'] at test
          let col := classColor (G := G) A B
          have proper := classColor_proper part ac bc cc
          have root := saddle_root_color P r col proper saddle
          have sA : s.val ∈ A := main_class_A_iff.mp (root.trans (main_class_A_iff.mpr ra))
          have sc : s ≠ c := by
            intro eq
            have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
            exact nd.2.2 _ (List.mem_append_left _ sA) _ cm (congrArg Subtype.val eq)
          have atS := occ s
          rw [if_neg sc,add_zero] at atS
          have atU : 1 ≤ occupancyQ P F u := by rw [occ]; split_ifs <;> norm_num
          have uReg : arity P r u ≤ 1 := by
            apply Nat.lt_succ_iff.mp
            apply lt_of_not_ge
            intro notReg
            have same := mixed_integer_saddle_unique P r sq saddle frac u notReg
            have uBand := xl
            rw [same] at uBand
            omega
          have moved : h b ≠ Branch600.initial P r b := by
            obtain ⟨e,be,cross⟩ := haveGate
            have proj := (rep.boundary_reductions (eq ▸ full) (eq ▸ cut)).1
              (show (k : ℚ) < (height P r (corner u)/6 : ℕ) by rw [←xl]; exact_mod_cast below)
            have atB : Branch222.combine (Branch600.initial P r) f h b = (k : ℚ) := by
              rcases be with eq|eq
              · exact eq ▸ (proj e cross).1
              · exact eq ▸ (proj e cross).2
            intro fixed
            rw [Branch222.combine,fixed,add_sub_cancel_right] at atB
            rcases ray.range P r b with eq|eq <;>
              unfold Branch411.initial at eq <;> rw [bk] at eq <;> push_cast at eq <;> linarith
          have aColor := rep.regular_gate_root_color P r saddle sq uReg ur xl
            (by omega) eq atS atU mv moved col proper
          have capA : cap.val ∈ A := main_class_A_iff.mp
            ((Disk.opposite_corner_color col proper mv.across mv.start.onFace
              (((mv.tips P r a).1.mpr rfl).2) yCap bOff).symm.trans
              (aColor.trans (main_class_A_iff.mpr ra)))
          have sub : Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ d g = !d r) ⊆ {cap} := by
            intro g mem
            obtain ⟨gA,side⟩ := (Finset.mem_filter.mp mem).2
            obtain ⟨v,vg,pure,_⟩ := occupied_strict P cut g (covered g)
            have got : v ∈ vertices R := by simp [R,vertices,pureShore,side ▸ pure]
            rw [capR] at got
            exact Finset.mem_singleton.mpr
              (Subtype.ext (common_vertex_unique (cover_separates ac) gA capA vg (List.mem_toFinset.mp got)))
          have bound := Finset.card_le_card sub
          change shoreCount d (!d r) A ≤ _ at bound
          rw [Finset.card_singleton] at bound
          omega
        · rw [capOther,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp cap.property)).1,len] at outside
          omega
      · exact Finset.mem_singleton.mp nine
    exact ⟨below,above,a,t,b,y,mv,aRoot,bk,hit,rolled,bPure,faces,negative,nine,exit,q,by omega,qSide⟩
  · exact .inr anchor

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_ordinary_ear_raised_after_integer
#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.regular_gate_root_color
#print axioms HeZhang.FacialMap.Sphere.Branch330.negative_regular_exception_six_pure_bound
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_forcing_or_anchor_or_negative_nine
