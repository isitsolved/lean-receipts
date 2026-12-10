import HeZhangSphere.Takeover330MixedUpperRim

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch411 Seam

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- With all low corners on the root shore and one ended ray,
a negative source cut has at most one exiting white edge. -/
theorem negative_repaired_white_gates {k t f} (rep : Repaired P r k t f) {s j}
    (sq : r.val.length = 4) (cut : MissedLevel (G := G) f j s)
    (low : ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r)
    (negative : charge P s (!s r) = -1)
    {j₀ : ℕ} (ended : EndedRay P r j₀) (above : j₀ ≤ j+1) :
    let S := pureShore s (!s r)
    let W := (crossings (G := G) S).filter (fun d => P.part d.val.1)
    W.card ≤ 1 ∧ boundaryLength (G := G) S = 3 + 2*W.card := by
  classical
  let S := pureShore s (!s r)
  let D := crossings (G := G) S
  let W := D.filter (fun d => P.part d.val.1)
  have arm (d : ↥W) : ∃ b q, Arm P r b (j+1) q d.val.val.2 ∧ d.val.val.1 ∉ q.val := by
    obtain ⟨m,white⟩ := Finset.mem_filter.mp d.property
    obtain ⟨i,o⟩ := mem_crossings.mp m
    exact Branch222.repaired_white_gate P r rep cut low (G.symmetric _ _ (adjacent G d.val)) white (of_decide_eq_true i)
      (fun z => by have yes : S d.val.val.2 = true := decide_eq_true z; simp [yes] at o)
  let base (d : ↥W) := (arm d).choose
  have root (d : ↥W) : base d ∈ r.val ∧ P.part (base d) = false := by
    obtain ⟨q,a,_⟩ := (arm d).choose_spec
    exact ⟨(a.base_fan P r).2.1,(a.base_fan P r).1⟩
  have inj : Function.Injective base := by
    intro i j eq
    obtain ⟨q,ai,ni⟩ := (arm i).choose_spec
    obtain ⟨t,aj,nj⟩ := (arm j).choose_spec
    change Arm P r (base i) _ _ _ at ai
    change Arm P r (base j) _ _ _ at aj
    obtain ⟨rfl,tips⟩ := ai.deterministic P r (eq.symm ▸ aj)
    have white := next_white_unique (ai.fan P r).2.1 (G.symmetric _ _ (adjacent G i.val))
      (tips.symm ▸ G.symmetric _ _ (adjacent G j.val)) ni nj
    exact Subtype.ext (Subtype.ext (Prod.ext white tips))
  obtain ⟨dead,deadRoot,deadBlack,noLater,noExit⟩ := ended
  let B := (r.val.filter (fun v => !P.part v)).toFinset
  have deadMem : dead ∈ B := by simp [B,deadRoot,deadBlack]
  have notDead (d : ↥W) : base d ≠ dead := by
    obtain ⟨q,a,off⟩ := (arm d).choose_spec
    change Arm P r (base d) (j+1) q _ at a
    intro same
    rw [same] at a
    rcases eq_or_lt_of_le above with eq|lt
    · have adj := G.symmetric _ _ (adjacent G d.val)
      obtain ⟨g,wg,lowG⟩ := noExit q _ (eq ▸ a) _ adj off
      have pure := (of_decide_eq_true (mem_crossings.mp (Finset.mem_filter.mp d.property).1).1)
      have clash := (low g (by omega)).symm.trans (pure g wg)
      cases co : s r <;> simp [co] at clash
    · exact noLater (j+1) lt q _ a
  have sub : Finset.univ.image base ⊆ B.erase dead := by
    intro b hb
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_erase.mpr ⟨notDead d,by simp [B,(root d).1,(root d).2]⟩
  have total := (List.filter_append_perm P.part r.val).length_eq
  have count := face_whites P r
  simp only [List.length_append] at total
  have sz : B.card = 2 := by
    rw [show B.card = (r.val.filter (fun v => !P.part v)).length from
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp r.property)).1.filter _)]
    omega
  have cap := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,
    Finset.card_erase_of_mem deadMem,sz] at cap
  have mass := three_times_mass P S
  have z : (∑ v : Fin n, if S v then spin P v else 0) = -charge P s (!s r) := by
    unfold charge
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases m : Strict s (!s r) v <;> cases b : P.part v <;> simp [S,pureShore,spin,m,b]
  rw [z,negative,←Finset.sum_filter] at mass
  change 3 = ∑ d ∈ D, spin P d.val.1 at mass
  have per (d : Dart G) : spin P d.val.1 = 1 - 2*(if P.part d.val.1 then 1 else 0) := by
    cases b : P.part d.val.1 <;> simp [spin,b]
  simp_rw [per] at mass
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole] at mass
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at mass
  change 3 = (D.card : ℤ) - 2*(W.card : ℤ) at mass
  change W.card ≤ 1 at cap
  change W.card ≤ 1 ∧ D.card = 3 + 2*W.card
  exact ⟨cap,by omega⟩


/-- For an actual negative regular rollback, the strict far set
gains exactly the black tip. Its diagonal is the only edge from the
tip into the old strict far set. -/
theorem negative_regular_gate_adjoins_tip
    {s u a t : Face G} {v x b y : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z) (saddle : 2 ≤ arity P r s)
    (fractional : Critical P r (center v)) (sq : r.val.length = 4)
    (anchor : level P r x = height P r (corner u)/6)
    (join : F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
      (Branch222.combine (Branch600.initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, 0 < occupancyQ P F q)
    {d : Face G → Bool} {k : ℕ} (pos : 0 < k)
    (above : height P r (corner s)/6 ≤ k) (below : k < level P r x)
    (cut : MixedLevelCut F d (k : ℚ)) (zero : charge P d (!d r) = 0)
    (M : Perfect G) (internal : ∀ y, Strict d (!d r) y → Strict d (!d r) (M.mate y))
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun u => !R u))
    (mv : Inward P r a t b y) (bk : level P r b = k+1)
    (hit : ∃ e : Edge G, atVertex b e ∧ BondEdge d e)
    (aRoot : d a = d r)
    (negative : charge P (fun q => if q = a then !d r else d q)
      (!(fun q => if q = a then !d r else d q) r) = -1) :
    let D : Face G → Bool := fun q => if q = a then !d r else d q
    let R := pureShore d (!d r)
    pureShore D (!D r) = Disk.adjoin R b ∧ R b = false ∧ Disk.inwardDegree G R b = 1 := by
  classical
  let H := Branch222.combine (Branch600.initial P r) f h
  let D : Face G → Bool := fun q => if q = a then !d r else d q
  let R := pureShore d (!d r)
  obtain ⟨j,ray⟩ := rep.source
  have proj : MixedLevelCut H d (k : ℚ) := (rep.boundary_reductions (join ▸ full) (join ▸ cut)).1
    (by rw [←anchor]; exact_mod_cast below)
  obtain ⟨e,be,cr⟩ := hit
  have bAt : H b = (k : ℚ) := by
    rcases be with eq|eq
    · exact eq ▸ (proj e cr).1
    · exact eq ▸ (proj e cr).2
  have moved : h b ≠ Branch600.initial P r b := by
    intro no
    rcases ray.range P r b with fixed|raised
    · simp [H,Branch222.combine,no,fixed,Branch411.initial,bk,Nat.cast_add] at bAt
    · simp [H,Branch222.combine,no,raised,Branch411.initial,bk,Nat.cast_add] at bAt
      linarith
  rcases rep.aBands (k+1) with fixed|⟨a',t',b',y',step,bb,bw,values⟩
  · exact (moved (fixed b bk)).elim
  have notWhite : b ≠ y' := fun eq => by
    have color := mv.start.black
    simp [eq,step.white] at color
  have bEq : b = b' := Classical.byContradiction (fun ne =>
    moved (by simpa [ne,notWhite] using values b bk))
  subst b'
  have yEq : y = y' := by
    apply Classical.byContradiction
    intro ne
    have leg := step.blackLegs y mv.across ne
    have yk := mv.flat.symm.trans bk
    omega
  subst y'
  obtain ⟨strict,q₀,q₁,neq,legs⟩ :=
    mixed_next_black_gate_has_two_lower_legs P r ray rep.aBands proj mv bk values ⟨e,be,cr⟩
  obtain ⟨p,q,w,step',pRoot,source,bPure,_,_,blackAdded,_,_,_,_⟩ :=
    mixed_next_black_gate_regular_remainder P r rep saddle fractional sq noThree anchor join full
      occ pos above below cut zero M internal mv.start.black bk moved ⟨e,be,cr⟩
  have wEq : w = y := by
    apply Classical.byContradiction
    intro ne
    have leg := mv.blackLegs w step'.across ne
    have wk := step'.flat.symm.trans bk
    omega
  subst w
  have pEq : p = a := by
    apply Classical.byContradiction
    intro ne
    exact (((step'.tips P r p).1.mpr rfl).2)
      (other_corners_shared mv.across mv.start.onFace (((mv.tips P r a).1.mpr rfl).2)
        step'.start.onFace ne)
  subst p
  have ar : a ≠ r := by
    intro eq
    have hh := (mv.band P r).1
    rw [eq,root_height] at hh
    omega
  have root : D r = d r := by simp [D,ar.symm]
  have whiteAdded : regularGateAdded P r d a true = ∅ := by
    have mass := mixed_regular_black_gate_charge P r (s := d) ar
    change charge P D (!D r) = _ at mass
    rw [negative,zero,blackAdded,Finset.card_singleton] at mass
    exact Finset.card_eq_zero.mp (by omega)
  have bOff : R b = false := by
    have bn : ¬Strict d (!d r) b := by
      intro pure
      have clash := aRoot.symm.trans (pure a mv.start.onFace)
      cases co : d r <;> simp [co] at clash
    simp [R,pureShore,bn]
  have pureEq : pureShore D (!D r) = Disk.adjoin R b := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [pureShore,Disk.adjoin,R,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · intro pure
      by_cases old : Strict d (!d r) w
      · exact .inl old
      have wa : w ∈ a.val := by
        apply Classical.byContradiction
        intro off
        exact old (fun q wq => by
          have qa : q ≠ a := fun eq => off (eq ▸ wq)
          simpa [D,root,qa] using pure q wq)
      have localPure : Strict D (!d r) w := by rwa [←root]
      cases col : P.part w
      · have mem : w ∈ regularGateAdded P r d a false := by
          simpa [regularGateAdded,wa,col,old,D] using localPure
        rw [blackAdded,Finset.mem_singleton] at mem
        exact .inr mem
      · have mem : w ∈ regularGateAdded P r d a true := by
          simpa [regularGateAdded,wa,col,old,D] using localPure
        simp [whiteAdded] at mem
    · rintro (old|rfl)
      · intro q wq
        by_cases eq : q = a <;> simp [D,eq,root,old q wq]
      · exact bPure
  have yIn : R y = true := by
    have yOff := ((mv.tips P r a).1.mpr rfl).2
    have yd := strict t mv.target
    obtain ⟨g,_,_,bg,yg,_⟩ := edge_faces mv.across
    have ga : g ≠ a := fun eq => yOff (eq ▸ yg)
    have far : d g = !d r := by simpa [D,root,ga] using bPure g bg
    exact decide_eq_true (fun q yq => (yd q yq).trans ((yd g yg).symm.trans far))
  have neighbors (w : Fin n) (adj : w ∈ G.neighbors b) (wy : w ≠ y) :
      w = q₀ ∨ w = q₁ := by
    apply Classical.byContradiction
    intro ne
    have y₀ := (legs q₀ (.inl rfl)).2.1
    have y₁ := (legs q₁ (.inr rfl)).2.1
    have cap := packing_length [w,y,q₀,q₁] (G.neighbors b)
      (by simp [wy,(not_or.mp ne).1,(not_or.mp ne).2,y₀.symm,y₁.symm,neq])
      (by simp [adj,mv.across,(legs q₀ (.inl rfl)).1,(legs q₁ (.inr rfl)).1])
    simp [G.cubic] at cap
  have only : ((G.neighbors b).toFinset.filter (fun w => R w)) = {y} := by
    ext w
    simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_singleton]
    constructor
    · rintro ⟨adj,yes⟩
      apply Classical.byContradiction
      intro ne
      obtain ⟨_,_,_,_,e,_,we,_,cross⟩ := legs w (neighbors w adj ne)
      have pure := of_decide_eq_true yes
      exact cross ((pure _ (Branch222.endpoints_on_face we (by simp [sides]))).trans
        (pure _ (Branch222.endpoints_on_face we (by simp [sides]))).symm)
    · rintro rfl
      exact ⟨mv.across,yIn⟩
  exact ⟨pureEq,bOff,by unfold Disk.inwardDegree; rw [only,Finset.card_singleton]⟩

private theorem matched_pure_three_of_two_colors
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {F : Fin n → ℚ} {d : Face G → Bool} {k : ℚ} (cut : MixedLevelCut F d k)
    (occ : ∀ g, 0 < occupancyQ P F g) (M : Perfect G) {side : Bool}
    (internal : ∀ v, Strict d side v → Strict d side (M.mate v))
    (aMany : 2 ≤ shoreCount d side A) (bMany : 2 ≤ shoreCount d side B) :
    3 ≤ (vertices (pureShore d side)).card := by
  classical
  let R := vertices (pureShore d side)
  have vA : ∃ g : Face G, g.val ∈ A ∧ d g = side := by
    have pos : 0 < shoreCount d side A := by omega
    obtain ⟨g,mem⟩ := Finset.card_pos.mp pos
    exact ⟨g,(Finset.mem_filter.mp mem).2⟩
  obtain ⟨g,gA,gs⟩ := vA
  obtain ⟨v,vg,pure,_⟩ := occupied_strict P cut g (occ g)
  have vp : Strict d side v := gs ▸ pure
  have mv := internal v vp
  have adj := M.adjacent v
  have ne : v ≠ M.mate v := unequal G (dartOf G adj)
  have pair : {v,M.mate v} ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · simp [R,vertices,pureShore,vp]
    · obtain rfl := Finset.mem_singleton.mp hx
      simp [R,vertices,pureShore,mv]
  by_contra! small
  change R.card < 3 at small
  have exactPair : R = {v,M.mate v} := (Finset.eq_of_subset_of_card_le pair (by
    rw [Finset.card_pair ne]; omega)).symm
  obtain ⟨g,t,gt,vg,mg,vt,mt⟩ := edge_faces adj
  have one (X : List (List (Fin n))) (xc : CoversOnce X) {q : Face G}
      (qx : q.val ∈ X) (vq : v ∈ q.val) (mq : M.mate v ∈ q.val) :
      shoreCount d side X ≤ 1 := by
    let faces := Finset.univ.filter (fun g : Face G => g.val ∈ X ∧ d g = side)
    have sub : faces ⊆ {q} := by
      intro a ha
      obtain ⟨ax,as⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨y,ya,yp,_⟩ := occupied_strict P cut a (occ a)
      have mem : y ∈ R := by simp [R,vertices,pureShore,as ▸ yp]
      rw [exactPair,Finset.mem_insert,Finset.mem_singleton] at mem
      have yq : y ∈ q.val := mem.elim (fun e => e.symm ▸ vq) (fun e => e.symm ▸ mq)
      exact Finset.mem_singleton.mpr
        (Subtype.ext (common_vertex_unique (cover_separates xc) ax qx ya yq))
    exact (Finset.card_le_card sub).trans_eq (Finset.card_singleton _)
  have choice : ∀ q : Face G, q.val ∈ A ∨ q.val ∈ B ∨ q.val ∈ C := by
    intro q
    simpa [List.mem_append,or_assoc] using part.mem_iff.mpr (List.mem_toFinset.mp q.property)
  rcases choice g with ga|gb|gc
  · have := one A ac ga vg mg; omega
  · have := one B bc gb vg mg; omega
  rcases choice t with ta|tb|tc
  · have := one A ac ta vt mt; omega
  · have := one B bc tb vt mt; omega
  exact gt (Subtype.ext (common_vertex_unique (cover_separates cc) gc tc vg vt))

/-- If the negative source rollback had every old low corner on the
root side, deleting its newly strict black tip would give a four-cut
of root color. The original omission already covers two far A faces. -/
theorem no_negative_regular_rollback_without_low_corner
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun u => !R u))
    {s u a : Face G} {b : Fin n} {f F : Fin n → ℚ}
    (saddle : 2 ≤ arity P r s)
    {m j : ℕ} (ray : Repaired P r m u f) (above : height P r (corner s)/6 ≤ j+1)
    {d : Face G → Bool} (cut : MixedLevelCut F d ((j+1 : ℕ) : ℚ))
    (occ : ∀ g, 0 < occupancyQ P F g) (M : Perfect G)
    (internal : ∀ v, Strict d (!d r) v → Strict d (!d r) (M.mate v))
    (aMany : 2 ≤ shoreCount d (!d r) A) (bMany : 2 ≤ shoreCount d (!d r) B)
    (ar : a ≠ r)
    (source : MissedLevel (G := G) f j (fun q => if q = a then !d r else d q))
    (negative : charge P (fun q => if q = a then !d r else d q)
      (!(fun q => if q = a then !d r else d q) r) = -1)
    (low : ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) →
      (if g = a then !d r else d g) = d r)
    (black : P.part b = false)
    (growth : pureShore (fun q => if q = a then !d r else d q) (!(fun q => if q = a then !d r else d q) r) =
      Disk.adjoin (pureShore d (!d r)) b)
    (off : pureShore d (!d r) b = false)
    (degree : Disk.inwardDegree G (pureShore d (!d r)) b = 1) : False := by
  classical
  let D : Face G → Bool := fun q => if q = a then !d r else d q
  let R := pureShore d (!d r)
  let S := pureShore D (!D r)
  have Dr : D r = d r := by simp [D,ar.symm]
  have SourceLow (g : Face G) (hg : height P r (corner g) ≤ 6*(j+1)) : D g = D r :=
    (low g hg).trans Dr.symm
  let W := (crossings (G := G) S).filter (fun d => P.part d.val.1)
  have profile := negative_repaired_white_gates P r ray sq source SourceLow negative
    (integer_ended_ray P r saddle) above
  change W.card ≤ 1 ∧ boundaryLength (G := G) S = 3+2*W.card at profile
  have grow := Disk.adjoin_perimeter (G := G) R b off
  change S = Disk.adjoin R b at growth
  rw [←growth,degree] at grow
  have inside : 3 ≤ (vertices R).card :=
    matched_pure_three_of_two_colors P part ac bc cc cut occ M internal aMany bMany
  have wh := face_whites P r
  obtain ⟨q,qw⟩ := List.exists_mem_of_length_pos (show 0 < (r.val.filter P.part).length by omega)
  obtain ⟨qr,white⟩ := List.mem_filter.mp qw
  have qLow : f q < (j : ℚ)+1 := by rw [repaired_root_white_zero P r ray qr white]; positivity
  have qRoot : Strict d (d r) q := by
    intro g qg
    have pure := ray.low_shore P r j D source q qLow g qg
    rw [Dr] at pure
    by_cases ga : g = a
    · have clash : (!d r) = d r := by
        change D g = d r at pure
        exact (show D g = !d r by simp [D,ga]).symm.trans pure
      cases co : d r <;> simp [co] at clash
    · simpa [D,ga] using pure
  have outside : 4 < (vertices (fun v => !R v)).card := root_anchor_outside P r sq qr white qRoot
  have existsPair {Q : Fin n → Bool} (size : 2 ≤ (vertices Q).card) : largeShore Q := by
    obtain ⟨v,vQ,u,uQ,vu⟩ := Finset.one_lt_card.mp (show 1 < (vertices Q).card by omega)
    exact ⟨v,u,(Finset.mem_filter.mp vQ).2,(Finset.mem_filter.mp uQ).2,vu⟩
  obtain ⟨l,v,lR,vR,lv⟩ := existsPair (Q := R) (by omega)
  obtain ⟨p,w,pR,wR,pw⟩ := existsPair (Q := fun v => !R v) (by omega)
  have min := at_least_three_crossings (G := G) R ⟨l,lR⟩ ⟨p,by simpa using pR⟩
  have neThree : boundaryLength (G := G) R ≠ 3 :=
    fun len => noThree ⟨R,len,⟨l,v,lR,vR,lv⟩,⟨p,w,pR,wR,pw⟩⟩
  have four : boundaryLength (G := G) R = 4 := by omega
  have wOne : W.card = 1 := by omega
  obtain ⟨gate,gateMem⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨cross,gateWhite⟩ := Finset.mem_filter.mp gateMem
  obtain ⟨start,exit⟩ := mem_crossings.mp cross
  let i := gate.val.1
  let o := gate.val.2
  have adj : i ∈ G.neighbors o := G.symmetric _ _ (adjacent G gate)
  have iD : Strict D (!D r) i := of_decide_eq_true start
  have oD : ¬Strict D (!D r) o := by
    intro pure
    have bad : S o = true := decide_eq_true pure
    simp [o,bad] at exit
  have iR : R i = true := by
    have ib : i ≠ b := fun eq => by simp [i,eq,black] at gateWhite
    have hi : S i = true := start
    rw [growth] at hi
    simpa [Disk.adjoin,ib] using hi
  have oR : R o = false := by
    have ho : S o = false := exit
    rw [growth] at ho
    cases r : R o
    · rfl
    · simp [Disk.adjoin,r] at ho
  obtain ⟨base,g,arm,iOff⟩ := Branch222.repaired_white_gate P r ray source SourceLow adj gateWhite iD oD
  obtain ⟨cap,len,capR|capOther⟩ := Disk.square_cap_of_four_of_separation four (by omega) (by omega)
    separate noThree
  · have iIn : i ∈ cap.val := by
      apply List.mem_toFinset.mp
      rw [←capR]
      simp [vertices,iR]
    have oOff : o ∉ cap.val := by
      intro mem
      have test := List.mem_toFinset.mpr mem
      rw [←capR] at test
      simp [vertices,oR] at test
    let col := classColor (G := G) A B
    have proper := classColor_proper part ac bc cc
    have cA : cap.val ∈ A := main_class_A_iff.mp
      ((Disk.opposite_corner_color col proper adj (arm.fan P r).2.1 iOff iIn oOff).symm.trans
        ((fan_root_color P r col proper (arm.fan P r)).trans (main_class_A_iff.mpr ra)))
    have sub : Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ d g = !d r) ⊆ {cap} := by
      intro g mem
      obtain ⟨gA,sg⟩ := (Finset.mem_filter.mp mem).2
      obtain ⟨v,vg,vp,_⟩ := occupied_strict P cut g (occ g)
      have got : v ∈ vertices R := by simp [R,vertices,pureShore,sg ▸ vp]
      rw [capR] at got
      exact Finset.mem_singleton.mpr
        (Subtype.ext (common_vertex_unique (cover_separates ac) gA cA vg (List.mem_toFinset.mp got)))
    have bound := Finset.card_le_card sub
    change shoreCount d (!d r) A ≤ _ at bound
    rw [Finset.card_singleton] at bound
    omega
  · rw [capOther,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp cap.property)).1,len] at outside
    omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.negative_repaired_white_gates
#print axioms HeZhang.FacialMap.Sphere.Branch330.negative_regular_gate_adjoins_tip
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_negative_regular_rollback_without_low_corner
