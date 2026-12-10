import HeZhangSphere.Split222RelayBelowInterior

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open Classical

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A lost white matched above the rollback has a unique higher neighbor
and a unique incident corner in the crossed ring. The ring corner is
opposite its matching edge in the link of the vertex. -/
theorem lower_relay_lost_gate_unique {k : ℕ} {y x : Fin n} {g : Face G}
    (adj : x ∈ G.neighbors y)
    (high : k < level P r x) (yg : y ∈ g.val)
    (gh : height P r (corner g) = 6*k) :
    (∀ z ∈ G.neighbors y, k < level P r z → z = x) ∧
    (∀ q : Face G, y ∈ q.val → height P r (corner q) = 6*k → q = g) ∧
    ¬ Touch g.val y x := by
  obtain ⟨L⟩ := link_exists (G := G) y
  obtain ⟨i,ig⟩ := L.corners g yg
  obtain ⟨j,jx⟩ := L.neighbors x adj
  have high_corner {z : Fin n} {q : Face G} (zh : k < level P r z) (zq : z ∈ q.val) :
      6*k < height P r (corner q) := by
    have rad := height_of_radius P r zq
    unfold level at zh
    cases col : P.part z <;> simp [phase,col] at rad <;> omega
  have same {a b : Fin 3} (h : k < level P r (L.nbr b))
      (ring : height P r (corner (L.face a)) = 6*k) : a = b := by
    by_contra ne
    have on := (touch_ends ((L.touches a b).mpr ne)).2
    have above := high_corner h on
    omega
  have ij : i = j := same (jx.symm ▸ high) (ig.symm ▸ gh)
  refine ⟨?_,?_,?_⟩
  · intro z zy zh
    obtain ⟨b,bz⟩ := L.neighbors z zy
    have ib : i = b := same (bz.symm ▸ zh) (ig.symm ▸ gh)
    exact bz.symm.trans ((congrArg L.nbr (ib.symm.trans ij)).trans jx)
  · intro q yq qh
    obtain ⟨a,aq⟩ := L.corners q yq
    have aj := same (jx.symm ▸ high) (aq.symm ▸ qh)
    exact aq.symm.trans ((congrArg L.face (aj.trans ij.symm)).trans ig)
  · intro touch
    have bad : i ≠ j := (L.touches i j).mp (ig.symm ▸ jx.symm ▸ touch)
    exact bad ij

/-- In the nine-edge rollback the excess one is attained exactly:
there is one more strict white that loses strictness than strict black
vertices in the crossed layer. This counts all lost white vertices,
including those matched within the layer. -/
theorem lower_relay_nine_exact_lost_whites {s : Face G → Bool} {k : ℕ}
    (above : ∀ g : Face G, 6*k < height P r (corner g) → s g = !s r)
    (pureLevel : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (M : Perfect G) (paired : ∀ x, Strict s (!s r) x → Strict s (!s r) (M.mate x))
    (width : boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) = 9)
    (ears : (fullEars P r (k+1)).card = 2) :
    let W := Finset.univ.filter (fun x : Fin n => P.part x = true ∧ level P r x = k ∧
      Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k)
    let B := Finset.univ.filter (fun x : Fin n => P.part x = false ∧ level P r x = k ∧
      Strict s (!s r) x)
    W.card = B.card+1 := by
  classical
  let W := Finset.univ.filter (fun x : Fin n => P.part x = true ∧ level P r x = k ∧
    Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k)
  let B := Finset.univ.filter (fun x : Fin n => P.part x = false ∧ level P r x = k ∧
    Strict s (!s r) x)
  let T := plateauWhites P (level P r) s (!s r) k
  let E := fullEars P r (k+1)
  have atWhite {x : Fin n} (white : P.part x = true) (lev : level P r x = k) :
      height P r (center x) = 6*k+4 := by
    have rem := height_mod P r (center x)
    simp [phase,white] at rem
    unfold level at lev
    omega
  have split : T = W ∪ E := by
    ext x
    simp only [T,plateauWhites,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,W]
    constructor
    · rintro ⟨white,lev,pure⟩
      by_cases ring : ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
      · exact .inl ⟨white,lev,pure,ring⟩
      · right
        have xh := atWhite white lev
        apply (mem_fullEars P r).mpr
        refine ⟨white,by omega,?_⟩
        intro g xg
        have gh := lower_relay_corner_height_ge_layer P r lev xg
        have rad := height_of_radius P r xg
        have neq : height P r (corner g) ≠ 6*k := fun eq => ring ⟨g,xg,eq⟩
        simp [phase,white,xh] at rad
        omega
    · rintro (⟨white,lev,pure,_⟩ | he)
      · exact ⟨white,lev,pure⟩
      · obtain ⟨white,ht,faces⟩ := (mem_fullEars P r).mp he
        refine ⟨white,?_,fun g xg => above g (by have := faces g xg; omega)⟩
        unfold level
        omega
  have disjoint : Disjoint W E := by
    refine Finset.disjoint_left.mpr ?_
    intro x hw he
    obtain ⟨g,xg,gh⟩ := (Finset.mem_filter.mp hw).2.2.2.2
    have gt := ((mem_fullEars P r).mp he).2.2 g xg
    omega
  have count := (lower_relay_exact_plateau_matching P r above pureLevel M paired).2
  change 3*T.card = 3*B.card + boundaryLength (G := G) (fun x => decide (k+1 ≤ level P r x)) at count
  change E.card = 2 at ears
  rw [width,split,Finset.card_union_of_disjoint disjoint,ears] at count
  change W.card = B.card+1
  omega

/-- At the lower threshold of a nine-edge rollback, exactly one port
has a black endpoint whose incident corners are not all in the ring. -/
theorem lower_relay_nine_lower_port_count {s : Face G → Bool} {k : ℕ}
    (pos : 0 < k)
    (above : ∀ g : Face G, 6*k < height P r (corner g) → s g = !s r)
    (pureLevel : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (noWhiteFlat : ∀ x, P.part x = true → level P r x = k →
      ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g))
    (M : Perfect G) (paired : ∀ b x, Strict s b x → Strict s b (M.mate x))
    (oldCharge : charge P (fun g : Face G => decide (6*(k+1) ≤ height P r (corner g))) true = -1)
    (blackRoot : ∀ x ∈ flatBlackTriangles P r k, Strict s (s r) x) :
    let R := highShore P r (fun g : Face G => decide (6*k ≤ height P r (corner g))) (k-1)
    ((matchingPorts R M).filter (fun x => x ∉ flatBlackTriangles P r k)).card = 1 := by
  classical
  let S (g : Face G) := decide (6*k ≤ height P r (corner g))
  let R := highShore P r S (k-1)
  let T := matchingPorts R M
  let B := flatBlackTriangles P r k
  have sr : S r = false := by simp [S,root_height,show ¬ 6*k ≤ 0 by omega]
  have mask : R = fun x => decide (k ≤ level P r x) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    change (decide (k-1 < level P r x ∧ Strict S (!S r) x) = true) ↔
      decide (k ≤ level P r x) = true
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have := h.1
      omega
    · intro h
      exact ⟨by omega,sr.symm ▸ (full_level_strict_iff P r k x).mpr (Or.inl h)⟩
  have flatPort : B ⊆ T := by
    intro x hx
    obtain ⟨black,flat⟩ := (mem_flatBlackTriangles P r).mp hx
    obtain ⟨g,xg,low⟩ := black_has_low_corner P r black
    rw [flat g xg] at low
    have lev : level P r x = k := by unfold level; omega
    let y := M.mate x
    have adj : y ∈ G.neighbors x := M.adjacent x
    have white : P.part y = true := by simp [P.cross _ _ adj,black]
    have step := level_step r adj black
    have yl : level P r y < k := by
      by_contra! ge
      have eq : level P r y = k := by omega
      obtain ⟨q,yq,qh⟩ := noWhiteFlat y white eq
      have clash := (paired (s r) x (blackRoot x hx) q yq).symm.trans (above q qh)
      cases hs : s r <;> simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false] at clash
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simp [mask,show k ≤ level P r x by omega,not_le.mpr yl,y]⟩
  have peakEmpty : whiteBandPeaks P r k = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro x hx
    obtain ⟨white,lev,peak⟩ := (mem_whiteBandPeaks P r).mp hx
    obtain ⟨g,xg,high⟩ := noWhiteFlat x white lev
    have mod := height_mod P r (corner g)
    have xm := height_mod P r (center x)
    simp [phase] at mod
    simp [phase,white] at xm
    have gt := peak.1 g xg
    unfold level at lev
    omega
  have step := full_level_mass_step_with_peaks P r k
  rw [oldCharge,peakEmpty,Finset.card_empty] at step
  have mass := full_level_mass P r k
  have ports := (lower_relay_matching_stays_out_of_strict P r pos above pureLevel M paired).1
  change 3 * T.card = boundaryLength (G := G) R at ports
  rw [mask] at ports
  change 3 * (-charge P S true + ((fullEars P r k).card : ℤ)) = _ at mass
  change -(-1 : ℤ) - (-charge P S true) =
    ((fullEars P r k).card : ℤ) - B.card + 0 at step
  have count : T.card = B.card+1 := by omega
  have partCount := Finset.filter_card_add_filter_neg_card_eq_card (s := T) (fun x => x ∈ B)
  have eq : T.filter (fun x => x ∈ B) = B := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hx => ⟨flatPort hx,hx⟩⟩
  rw [eq] at partCount
  change (T.filter (fun x => x ∉ B)).card = 1
  omega

/-- The actual matching of an interior lower relay bond has one
nonflat black port at the lower threshold and a lost white port with
unique upper neighbor and crossed-ring corner at the upper threshold. -/
theorem lower_relay_interior_two_threshold_ports
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬ Disk.AdjacentSquares G)
    (noThree : ¬ ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e +
      toggle P r bt e + toggle P r ca e)
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v)))
    (interior : bond.firstLayer+1 < min (level P r u) (level P r v))
    (unique : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) → selected P r e →
      oldEdgeLayer P r e < min (level P r u) (level P r v) → oldEdgeLayer P r e = bond.firstLayer)
    (above : ∀ g : Face G, 6*bond.firstLayer < height P r (corner g) → bond.shore g = !bond.shore r)
    (pureLevel : ∀ x, Strict bond.shore (!bond.shore r) x → bond.firstLayer ≤ level P r x) :
    let k := bond.firstLayer
    let M := bond.matching
    let R := highShore P r (fun g : Face G => decide (6*k ≤ height P r (corner g))) (k-1)
    ((matchingPorts R M).filter (fun x => x ∉ flatBlackTriangles P r k)).card = 1 ∧
    ∃ x : Fin n, ∃ g : Face G, k < level P r x ∧
      P.part (M.mate x) = true ∧ level P r (M.mate x) = k ∧
      Strict bond.shore (!bond.shore r) (M.mate x) ∧
      M.mate x ∈ g.val ∧ height P r (corner g) = 6*k ∧
      (∀ z ∈ G.neighbors (M.mate x), k < level P r z → z = x) ∧
      (∀ q : Face G, M.mate x ∈ q.val → height P r (corner q) = 6*k → q = g) := by
  classical
  dsimp only
  let k := bond.firstLayer
  obtain ⟨_,_,oldCharge,flatRoot,x,g,hi,white,lev,strict,inc,gh,_⟩ :=
    lower_relay_interior_nine_matching_residual P r part ac bc cc qa qb qc ra sq none
      sep noThree diff pb tc first second loads bond interior unique above pureLevel
  have pos : 0 < k := by
    obtain ⟨e,_,_,sel,layer,_⟩ := bond.firstCrossings true
    unfold selected at sel
    unfold oldEdgeLayer at layer
    omega
  have noWhiteFlat (y : Fin n) (yw : P.part y = true) (yl : level P r y = k) :
      ∃ q : Face G, y ∈ q.val ∧ 6*k < height P r (corner q) := by
    by_contra! flat
    have yh : height P r (center y) = 6*k+4 := by
      have mod := height_mod P r (center y)
      simp [phase,yw] at mod
      unfold level at yl
      omega
    have localHeight (q : Face G) (yq : y ∈ q.val) : height P r (corner q) = 6*k :=
      le_antisymm (flat q yq) (lower_relay_corner_height_ge_layer P r yl yq)
    have peak : CenterPeak P r y := by
      refine ⟨fun q yq => by rw [localHeight q yq,yh]; omega,?_⟩
      intro z adj
      obtain ⟨q,_,_,yq,zq,_,_⟩ := edge_faces adj
      have black : P.part z = false := by simp [P.cross _ _ adj,yw]
      have rad := height_of_radius P r zq
      simp [phase,black,localHeight q yq] at rad
      omega
    have cap := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.1
    have eq := Finset.card_le_one.mp cap y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,peak⟩)
      w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,first.fractional⟩)
    obtain ⟨_,_,_,_,path⟩ := first.arms
    have gt : height P r (center u) < height P r (center w) := (via_symm path).1
    rw [←eq,yh] at gt
    have bound : k+1 < level P r u := lt_of_lt_of_le interior (min_le_left _ _)
    unfold level at bound
    omega
  have lower := lower_relay_nine_lower_port_count P r pos above pureLevel noWhiteFlat
    bond.matching bond.paired oldCharge flatRoot
  have adj : x ∈ G.neighbors (bond.matching.mate x) := by
    simpa only [bond.matching.invol] using bond.matching.adjacent (bond.matching.mate x)
  obtain ⟨un,uf,_⟩ := lower_relay_lost_gate_unique P r adj hi inc gh
  exact ⟨lower,x,g,hi,white,lev,strict,inc,gh,un,uf⟩

/-- A nonflat lower port either uses a lower ear or its matching
edge crosses the relay bond. -/
theorem lower_relay_nonflat_port_ear_or_crossing {s : Face G → Bool} {k : ℕ}
    (pos : 0 < k)
    (below : ∀ g : Face G, height P r (corner g) < 6*k → s g = s r)
    (above : ∀ g : Face G, 6*k < height P r (corner g) → s g = !s r)
    (pureLevel : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (M : Perfect G) (paired : ∀ b x, Strict s b x → Strict s b (M.mate x))
    {x : Fin n}
    (port : x ∈ matchingPorts
      (highShore P r (fun g : Face G => decide (6*k ≤ height P r (corner g))) (k-1)) M)
    (nonflat : x ∉ flatBlackTriangles P r k) :
    M.mate x ∈ fullEars P r k ∨
      let e := undirected (dartOf G (M.adjacent x))
      s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k := by
  classical
  let y := M.mate x
  let e := undirected (dartOf G (M.adjacent x))
  obtain ⟨black,xl,white,yl,root,xr,rootH,rootS⟩ :=
    (lower_relay_matching_stays_out_of_strict P r pos above pureLevel M paired).2 x port
  change P.part y = true at white
  change level P r y = k-1 at yl
  have yHeight : height P r (center y) = 6*k-2 := by
    have mod := height_mod P r (center y)
    simp [phase,white] at mod
    unfold level at yl
    omega
  have yLimit {g : Face G} (yg : y ∈ g.val) : height P r (corner g) ≤ 6*k := by
    have rad := height_of_radius P r yg
    simp [phase,white,yHeight] at rad
    omega
  have xLimit {g : Face G} (xg : x ∈ g.val) : 6*k ≤ height P r (corner g) :=
    lower_relay_corner_height_ge_layer P r xl xg
  have ends : (src G e = x ∧ dst G e = y) ∨ (src G e = y ∧ dst G e = x) := by
    unfold src dst
    rw [show e.val.val = edge x y from edge_pair _]
    unfold edge
    split <;> simp
  have inFace {g : Face G} (on : g ∈ sides e) : x ∈ g.val ∧ y ∈ g.val := by
    obtain ⟨src',dst'⟩ := side_contains on
    rcases ends with ⟨l,h⟩|⟨l,h⟩
    · exact ⟨l ▸ src',h ▸ dst'⟩
    · exact ⟨h ▸ dst',l ▸ src'⟩
  let l := left G e
  let d := right G e
  obtain ⟨xl',yl'⟩ := inFace (g := l) (by simp [l,sides])
  obtain ⟨xd',yd'⟩ := inFace (g := d) (by simp [d,sides])
  have lh := le_antisymm (yLimit yl') (xLimit xl')
  have dh := le_antisymm (yLimit yd') (xLimit xd')
  by_cases cross : s l ≠ s d
  · right
    change s l ≠ s d ∧ selected P r e ∧ oldEdgeLayer P r e = k
    refine ⟨cross,?_,?_⟩
    · change level P r (src G e) ≠ level P r (dst G e)
      rcases ends with ⟨l',d'⟩|⟨l',d'⟩ <;> rw [l',d',xl,yl] <;> omega
    · change max (level P r (src G e)) (level P r (dst G e)) = k
      rcases ends with ⟨l',d'⟩|⟨l',d'⟩ <;> rw [l',d',xl,yl] <;> omega
  have same := not_not.mp cross
  obtain ⟨c,proper⟩ := face_three_color G
  have ld : l ≠ d := fun eq => proper e (congrArg c eq)
  obtain ⟨g,xg,gh⟩ : ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
    by_contra hn
    push_neg at hn
    exact nonflat ((mem_flatBlackTriangles P r).mpr
      ⟨black,fun q xq => le_antisymm (hn q xq) (xLimit xq)⟩)
  have gl : g ≠ l := fun eq => by rw [eq,lh] at gh; omega
  have gd : g ≠ d := fun eq => by rw [eq,dh] at gh; omega
  have ls : s l = s r := by
    rcases triangle_faces xl' xd' xg ld gl.symm gd.symm xr with eq|eq|eq
    · simpa only [eq] using rootS
    · exact same.trans (eq ▸ rootS)
    · rw [eq] at rootH
      omega
  left
  apply (mem_fullEars P r).mpr
  refine ⟨white,by change height P r (center y) + 2 = 6*k; omega,?_⟩
  intro q yq
  apply le_antisymm (yLimit yq)
  apply le_of_not_gt
  intro lo
  have ql : q ≠ l := fun eq => by rw [eq,lh] at lo; omega
  have qd : q ≠ d := fun eq => by rw [eq,dh] at lo; omega
  have yPure : Strict s (s r) y := by
    intro f yf
    rcases triangle_faces yl' yd' yq ld ql.symm qd.symm yf with eq|eq|eq
    · exact eq.symm ▸ ls
    · exact eq.symm ▸ (same.symm.trans ls)
    · exact eq.symm ▸ below q lo
  have xPure := paired (s r) y yPure
  change Strict s (s r) (M.mate (M.mate x)) at xPure
  rw [M.invol x] at xPure
  have contradiction' := (xPure g xg).symm.trans (above g gh)
  cases hs : s r <;> simp only [hs,Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false] at contradiction'

#print axioms lower_relay_lost_gate_unique
#print axioms lower_relay_nine_exact_lost_whites
#print axioms lower_relay_nine_lower_port_count
#print axioms lower_relay_interior_two_threshold_ports
#print axioms lower_relay_nonflat_port_ear_or_crossing
end HeZhang.FacialMap.Sphere.Branch222
