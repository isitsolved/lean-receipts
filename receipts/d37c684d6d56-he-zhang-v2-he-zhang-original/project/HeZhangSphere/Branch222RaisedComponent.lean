import HeZhangSphere.Branch222RaisedFar
import HeZhangSphere.Branch222UpperPartition
import HeZhangSphere.Branch222CommonHighTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (initial occupancyQ)
open scoped Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem raised_port_site {u : Face G} {b x : Fin n}
    (touch : Touch u.val b x) : ∃ q : Face G, q ≠ u ∧ b ∈ q.val ∧ x ∈ q.val := by
  obtain ⟨g,h,gh,bg,xg,bh,xh⟩ := edge_faces (touch_adj (List.mem_toFinset.mp u.property) touch)
  by_cases gu : g = u
  · exact ⟨h,fun eq => gh (gu.trans eq.symm),bh,xh⟩
  · exact ⟨g,gu,bg,xg⟩

private theorem raised_ports_disjoint {u g : Face G} {b x y : Fin n} (gu : g ≠ u)
    (bg : b ∈ g.val) (xg : x ∈ g.val) (yg : y ∈ g.val)
    (tx : Touch u.val b x) (ty : Touch u.val b y) : x = y := by
  by_contra ne
  obtain ⟨L⟩ := Branch600.link_exists (G := G) b
  obtain ⟨i,iu⟩ := L.corners u (touch_ends tx).1
  obtain ⟨j,jg⟩ := L.corners g bg
  obtain ⟨a,ax⟩ := L.neighbors x (touch_adj (List.mem_toFinset.mp u.property) tx)
  obtain ⟨d,dy⟩ := L.neighbors y (touch_adj (List.mem_toFinset.mp u.property) ty)
  have ad : a ≠ d := fun eq => ne (ax.symm.trans ((congrArg L.nbr eq).trans dy))
  have ij : i ≠ j := fun eq => gu (jg.symm.trans ((congrArg L.face eq.symm).trans iu))
  have ia : i ≠ a := (L.touches _ _).mp (by simpa [iu,ax] using tx)
  have id : i ≠ d := (L.touches _ _).mp (by simpa [iu,dy] using ty)
  have ja : j ≠ a := (L.touches _ _).mp (Disk.facial_induced (L.adjacent a) (L.incident j) (ax.symm ▸ jg.symm ▸ xg))
  have jd : j ≠ d := (L.touches _ _).mp (Disk.facial_induced (L.adjacent d) (L.incident j) (dy.symm ▸ jg.symm ▸ yg))
  omega

private theorem raised_port_reaches_high_corner {u o q t : Face G} {b w x : Fin n}
    (two : TwoThirds P r u b w o) (xu : x ∈ u.val) (white : P.part x = true)
    (xq : x ∈ q.val) (xt : x ∈ t.val)
    (hq : height P r (center w) < height P r (corner q))
    (ht : height P r (center w) < height P r (corner t))
    {D : Site G → Prop} (higher : ∀ z, height P r (center w) < height P r z → D z)
    (peers : ∀ v : Fin n, v ≠ w → height P r (center v) = height P r (center w) →
      Critical P r (center v) → D (center v)) : Via D (corner q) (corner t) := by
  by_cases same : q = t
  · subst t; exact ⟨higher _ hq,.refl⟩
  obtain ⟨j,tq,tt⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
    (List.mem_toFinset.mp t.property) xq xt
  have xj := touch_adj (List.mem_toFinset.mp q.property) tq
  have black : P.part j = false := by simp [P.cross _ _ xj,white]
  obtain ⟨_,k,_,_,wh⟩ := two_thirds_trace P r two
  rcases upper_white_bridge_or_two_thirds P r black (G.symmetric _ _ xj) same
    (touch_ends tq).2 (touch_ends tt).2 xq xt (wh ▸ hq) (wh ▸ ht) with path|⟨u',o',peer,xh⟩
  · exact ⟨higher _ hq,path.2.mono (fun _ _ z => ⟨z.1,higher _ (wh.symm ▸ z.2.1),higher _ (wh.symm ▸ z.2.2)⟩)⟩
  have xw : x ≠ w := fun eq => two.outside (eq ▸ xu)
  have dx := peers x xw (xh.trans wh.symm) (.inr ⟨u',j,o',peer⟩)
  exact ⟨higher _ hq,(Relation.ReflTransGen.single ⟨Spoke.out xq,higher _ hq,dx⟩).tail
    ⟨Spoke.back xt,dx,higher _ ht⟩⟩

private theorem charge_of_preserved_strict (M : Perfect G) {s : Face G → Bool} {a : Bool}
    (preserves : ∀ x, Strict s a x → Strict s a (M.mate x)) : charge P s a = 0 := by
  classical
  let v (x : Fin n) : ℤ := if Strict s a x then (if P.part x then 1 else -1) else 0
  let partner : Fin n ≃ Fin n := ⟨M.mate,M.mate,M.invol,M.invol⟩
  have perm := partner.sum_comp v
  have flip (x : Fin n) : v (partner x) = - v x := by
    have same : Strict s a (M.mate x) ↔ Strict s a x :=
      ⟨fun h => by simpa only [M.invol] using preserves (M.mate x) h,preserves x⟩
    change v (M.mate x) = -v x
    cases col : P.part x <;> by_cases pure : Strict s a x <;> simp [v,same,col,pure,P.cross _ _ (M.adjacent x)]
  simp_rw [flip] at perm
  rw [Finset.sum_neg_distrib] at perm
  change (∑ x, v x) = 0
  omega

/-- The upper component reached through the anchor's matching partner
is itself matched after the terminal face is returned to the root side.
Any other lost white is on the opposite side of the two-thirds gap. -/
theorem raised_mate_component_balanced {u o : Face G} {b w : Fin n} (two : TwoThirds P r u b w o)
    {s : Face G → Bool}
    (high : ∀ q : Face G, s q = !s r → q ≠ u → height P r (center w) < height P r (corner q))
    (low : ∀ x, level P r x < height P r (corner u)/6 → ¬Strict s (!s r) x)
    (M : Perfect G) (preserves : ∀ x, Strict s (!s r) x → Strict s (!s r) (M.mate x))
    (anchor : Strict s (!s r) b) (mateIn : M.mate b ∈ u.val)
    (uniqueBlack : ∀ x, x ∈ u.val → P.part x = false → Strict s (!s r) x → x = b)
    {D : Site G → Prop} (higher : ∀ z, height P r (center w) < height P r z → D z)
    (peers : ∀ v : Fin n, v ≠ w → height P r (center v) = height P r (center w) →
      Critical P r (center v) → D (center v))
    (split : let e := undirected (dartOf G two.across)
      ¬Via D (corner (left G e)) (corner (right G e))) :
    ∃ g : Face G, g ≠ u ∧ b ∈ g.val ∧ M.mate b ∈ g.val ∧
      let T (q : Face G) := if q ≠ u ∧ s q = !s r ∧ Via D (corner g) (corner q) then !s r else s r
      (∀ x, Strict T (!s r) x → Strict T (!s r) (M.mate x)) ∧ charge P T (!s r) = 0 := by
  classical
  let e := undirected (dartOf G two.across)
  have es : e.val.val = edge b w := edge_pair _
  have sidesInc {q : Face G} (hq : q ∈ sides e) : b ∈ q.val ∧ w ∈ q.val := by
    obtain ⟨xb,xw⟩ := side_contains hq
    unfold src at xb
    unfold dst at xw
    rw [es] at xb xw
    unfold edge at xb xw
    split at xb <;> simp_all
  have gLeft := sidesInc (show left G e ∈ sides e by simp [sides])
  have gRight := sidesInc (show right G e ∈ sides e by simp [sides])
  obtain ⟨col,proper⟩ := face_three_color G
  have sep : left G e ≠ right G e := fun eq => proper e (congrArg col eq)
  have lu : u ≠ left G e := fun eq => two.outside (eq.symm ▸ gLeft.2)
  have ru : u ≠ right G e := fun eq => two.outside (eq.symm ▸ gRight.2)
  have anchorPort {g : Face G} (gu : g ≠ u) (bg : b ∈ g.val) : g = left G e ∨ g = right G e :=
    (triangle_faces two.fan.2.1 gLeft.1 gRight.1 lu ru sep bg).resolve_left gu
  have distinctPorts {g h : Face G} (gu : g ≠ u) (hu : h ≠ u) (bg : b ∈ g.val) (bh : b ∈ h.val)
      (gh : g ≠ h) : ¬Via D (corner g) (corner h) := by
    rcases anchorPort gu bg with x|x <;> rcases anchorPort hu bh with y|y
    · exact False.elim (gh (x.trans y.symm))
    · exact fun p => split (x ▸ y ▸ p)
    · exact fun p => split (via_symm (x ▸ y ▸ p))
    · exact False.elim (gh (x.trans y.symm))
  have mateWhite : P.part (M.mate b) = true := by simp [P.cross _ _ (M.adjacent b),two.fan.1]
  have mTouch := raised_far_lost_whites_touch_anchor P r two low mateIn mateWhite (preserves b anchor)
  obtain ⟨g,gu,bg,mg⟩ := raised_port_site mTouch
  let T (q : Face G) := if q ≠ u ∧ s q = !s r ∧ Via D (corner g) (corner q) then !s r else s r
  have member {q : Face G} : T q = !s r ↔ q ≠ u ∧ s q = !s r ∧ Via D (corner g) (corner q) := by
    by_cases yes : q ≠ u ∧ s q = !s r ∧ Via D (corner g) (corner q)
    · simp [T,yes]
    · rw [show T q = s r by exact if_neg yes,iff_false_intro yes]
      cases root : s r <;> simp [root]
  have keep (x : Fin n) (xp : Strict T (!s r) x) : Strict T (!s r) (M.mate x) := by
    have pure : Strict s (!s r) x := fun q xq => (member.mp (xp _ xq)).2.1
    have notU : x ∉ u.val := fun xu => (member.mp (xp u xu)).1 rfl
    let y := M.mate x
    have yp : Strict s (!s r) y := preserves x pure
    obtain ⟨q,_,_,xq,yq,_,_⟩ := edge_faces (M.adjacent x)
    obtain ⟨qu,qs,qVia⟩ := member.mp (xp _ xq)
    by_cases yu : y ∈ u.val
    · exfalso
      have yw : P.part y = true := by
        cases co : P.part y
        · have same := congrArg M.mate (uniqueBlack y yu co yp)
          rw [show y = M.mate x from rfl,M.invol] at same
          have xu := same.symm ▸ mateIn
          exact False.elim (notU xu)
        · rfl
      have ne : y ≠ M.mate b := by
        intro eq
        have same := congrArg M.mate eq
        change M.mate (M.mate x) = M.mate (M.mate b) at same
        simp only [M.invol] at same
        exact notU (same.symm ▸ two.fan.2.1)
      have t := raised_far_lost_whites_touch_anchor P r two low yu yw yp
      obtain ⟨h,hu,bh,yh⟩ := raised_port_site t
      have gh : g ≠ h := fun eq => ne (raised_ports_disjoint hu bh yh (eq ▸ mg) t mTouch)
      have hq := raised_port_reaches_high_corner P r two yu yw yh yq (high h (yp h yh) hu) (high q qs qu) higher peers
      exact distinctPorts gu hu bg bh gh ⟨qVia.1,qVia.2.trans (via_symm hq).2⟩
    intro h yh
    have hu : h ≠ u := fun eq => yu (eq ▸ yh)
    have yVia : Via D (corner q) (corner h) := by
      obtain ⟨_,k,_,_,wh⟩ := two_thirds_trace P r two
      let S (z : Face G) := if z = u then s r else s z
      have sr : S r = s r := by simp [S,(two.corner_ne_root P r).symm]
      have highS (z : Face G) (mem : S z = !S r) : 6*k+4 < height P r (corner z) := by
        rw [sr] at mem
        by_cases zu : z = u
        · cases root : s r <;> simp [S,zu,root] at mem
        · exact wh ▸ high z (by simpa [S,zu] using mem) zu
      have ypS : Strict S (!S r) y := fun z zy => by
        rw [sr]
        simpa [S,show z ≠ u from fun eq => yu (eq ▸ zy)] using yp _ zy
      have step := strict_vertex_joins_upper_corners P r highS ypS yq yh
      exact ⟨higher _ (wh.symm ▸ step.1),step.2.mono (fun _ _ hz =>
        ⟨hz.1,higher _ (wh.symm ▸ hz.2.1),higher _ (wh.symm ▸ hz.2.2)⟩)⟩
    exact member.mpr ⟨hu,yp _ yh,⟨qVia.1,qVia.2.trans yVia.2⟩⟩
  exact ⟨g,gu,bg,mg,keep,charge_of_preserved_strict P M keep⟩

/-- The matched upper component at the partner of the removed black
anchor contains a strictly high vertex of the actual inward potential.
The partner's third corner has unit occupancy without the anchor. -/
theorem raised_mate_component_has_high_vertex {u o i j g : Face G} {b w x : Fin n}
    (two : TwoThirds P r u b w o) {s : Face G → Bool}
    (high : ∀ q : Face G, s q = !s r → q ≠ u → height P r (center w) < height P r (corner q))
    (low : ∀ y, level P r y < height P r (corner u)/6 → ¬Strict s (!s r) y)
    (xu : x ∈ u.val) (xw : P.part x = true) (xp : Strict s (!s r) x)
    (gu : g ≠ u) (bg : b ∈ g.val) (xg : x ∈ g.val)
    {D : Site G → Prop} (higher : ∀ z, height P r (center w) < height P r z → D z)
    (peers : ∀ v : Fin n, v ≠ w → height P r (center v) = height P r (center w) →
      Critical P r (center v) → D (center v))
    {F H : Fin n → ℚ} {c : Face G → ZMod 3} (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (ij : c i ≠ c j) (hist : PairBands P r i j H)
    (unit : ∀ q, occupancyQ P F q = 1)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = ((height P r (corner u)/6 : ℕ) : ℚ) ∧ F (dst G e) = ((height P r (corner u)/6 : ℕ) : ℚ))
    (fixed : ∀ y, level P r y = height P r (corner u)/6 →
      F y = initial P r y + if y = b then 1 else 0)
    (above : ∀ y, height P r (corner u)/6 < level P r y → F y = H y) :
    let T (q : Face G) := if q ≠ u ∧ s q = !s r ∧ Via D (corner g) (corner q) then !s r else s r
    ∃ y, Strict T (!s r) y ∧ ((height P r (corner u)/6 : ℕ) : ℚ) < H y := by
  classical
  let d := height P r (corner u)/6
  let T (q : Face G) := if q ≠ u ∧ s q = !s r ∧ Via D (corner g) (corner q) then !s r else s r
  obtain ⟨_,k,_,uh,wh⟩ := two_thirds_trace P r two
  have wh' : height P r (center w) = 6*d+4 := by dsimp [d]; omega
  have ht := raised_far_lost_whites_touch_anchor P r two low xu xw xp
  obtain ⟨L⟩ := Branch600.link_exists (G := G) x
  obtain ⟨a,au⟩ := L.corners u xu
  obtain ⟨e,eg⟩ := L.corners g xg
  obtain ⟨l,lb⟩ := L.neighbors b (touch_adj (List.mem_toFinset.mp u.property) ht.symm)
  have ae : a ≠ e := fun eq => gu (eg.symm.trans ((congrArg L.face eq.symm).trans au))
  have al : a ≠ l := (L.touches _ _).mp (by simpa [au,lb] using ht.symm)
  have el : e ≠ l := (L.touches _ _).mp (Disk.facial_induced (L.adjacent l) (L.incident e) (lb.symm ▸ eg.symm ▸ bg))
  let t := L.face l
  have xt : x ∈ t.val := L.incident l
  have tu : t ≠ u := fun eq => al (L.faces (au.trans eq.symm))
  have bt : b ∉ t.val := by
    intro on
    exact ((L.touches l l).mp (Disk.facial_induced (L.adjacent l) (L.incident l) (lb.symm ▸ on))) rfl
  have gs := xp g xg
  have ts := xp t xt
  have gt := raised_port_reaches_high_corner P r two xu xw xg xt (high g gs gu) (high t ts tu) higher peers
  obtain ⟨y,yt,pure,off⟩ := occupied_strict P cut t (by rw [unit]; norm_num)
  have yp : Strict s (!s r) y := ts ▸ pure
  have yb : y ≠ b := fun eq => bt (eq ▸ yt)
  have yl : d < level P r y := by
    apply lt_of_not_ge
    intro le
    have eq : level P r y = d := le_antisymm le (le_of_not_gt (fun small => low y small yp))
    exact off (by rw [fixed y eq,initial,eq,if_neg yb,add_zero])
  have yu : y ∉ u.val := by
    intro on
    have rad := height_of_radius P r on
    have um : height P r (corner u) = 6*d := by dsimp [d]; omega
    unfold level at yl
    cases co : P.part y <;> simp [phase,co,um] at rad <;> omega
  have sy : Strict (fun q => if q = u then s r else s q) (!(if r = u then s r else s r)) y := by
    intro q yq
    have qu : q ≠ u := fun eq => yu (eq ▸ yq)
    simpa [qu,(two.corner_ne_root P r).symm] using yp q yq
  have hight (q : Face G) (h : (if q = u then s r else s q) = !(if r = u then s r else s r)) :
      6*d+4 < height P r (corner q) := by
    by_cases qu : q = u
    · cases root : s r <;> simp [qu,root] at h
    · exact wh' ▸ high q (by simpa [qu] using h) qu
  have yT : Strict T (!s r) y := by
    intro q yq
    have qu : q ≠ u := fun eq => yu (eq ▸ yq)
    have path := strict_vertex_joins_upper_corners P r hight sy yt yq
    have lift : Via D (corner t) (corner q) :=
      ⟨higher _ (wh'.symm ▸ path.1),path.2.mono (fun _ _ hz =>
        ⟨hz.1,higher _ (wh'.symm ▸ hz.2.1),higher _ (wh'.symm ▸ hz.2.2)⟩)⟩
    have compose : Via D (corner g) (corner q) := ⟨gt.1,gt.2.trans lift.2⟩
    simp [T,qu,yp q yq,compose]
  have range := hist.range P r c proper ij y
  have bound : (d : ℚ)+1 ≤ level P r y := by exact_mod_cast Nat.succ_le_of_lt yl
  have hne : H y ≠ (d : ℚ) := fun eq => off ((above y yl).trans eq)
  have ge : (d : ℚ) ≤ H y := by rcases range with old|new <;> unfold initial at * <;> linarith
  exact ⟨y,yT,lt_of_le_of_ne ge hne.symm⟩

private theorem two_thirds_gap_with_peer {u o : Face G} {b w : Fin n}
    (sq : r.val.length = 4) (two : TwoThirds P r u b w o) :
    ∃ D : Site G → Prop,
      (∀ z, height P r (center w) < height P r z → D z) ∧
      (∀ v : Fin n, v ≠ w → height P r (center v) = height P r (center w) →
        Critical P r (center v) → D (center v)) ∧
      (∀ p t : Site G, ¬Via (fun z => height P r (center w) < height P r z) p t →
        (∀ v : Fin n, w ≠ v → height P r (center w) ≤ height P r (center v) →
          ¬Via (fun z => height P r (center w) < height P r z ∨ z = center v) p t) → ¬Via D p t) ∧
      ((¬∃ v : Fin n, w ≠ v ∧ Critical P r (center v) ∧ height P r (center v) = height P r (center w)) →
        ∀ z, D z → height P r (center w) < height P r z) ∧
      let e := undirected (dartOf G two.across)
      ¬Via D (corner (left G e)) (corner (right G e)) := by
  classical
  by_cases other : ∃ v : Fin n, w ≠ v ∧ Critical P r (center v) ∧ height P r (center v) = height P r (center w)
  · obtain ⟨v,wv,cv,eqv⟩ := other
    let D (z : Site G) := height P r (center w) < height P r z ∨ z = center v
    refine ⟨D,fun _ h => .inl h,?_,fun _ _ _ separate => separate v wv eqv.ge,
      fun no => False.elim (no ⟨v,wv,cv,eqv⟩),
      two_thirds_split_with_peer P r two wv eqv.ge⟩
    intro x xw _ cx
    by_cases same : x = v
    · exact .inr (congrArg center same)
    have size := joint_budget P r sq (S := {center w,center v,center x}) (by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact .inr ⟨u,b,o,two⟩
      · exact cv
      · exact cx)
    have a : center (G := G) w ≠ center v := fun eq => wv (Site.center.inj eq)
    have d : center (G := G) w ≠ center x := fun eq => xw (Site.center.inj eq).symm
    have f : center (G := G) v ≠ center x := fun eq => same (Site.center.inj eq).symm
    simp [a,d,f,Finset.card_insert_of_not_mem] at size
  · exact ⟨_,fun _ h => h,fun x ne height crit => False.elim (other ⟨x,ne.symm,crit,height⟩),
      fun _ _ h _ => h,fun _ _ h => h,two_thirds_split P r two⟩

/-- A far-side raised junction gives a matched, charge-zero upper
piece of the rolled-back inward potential, with at least one strictly
high vertex. The piece stays in one of the actual two-thirds regions. -/
theorem raised_far_has_balanced_upper_piece
    (sq : r.val.length = 4) {u i j o : Face G} {F : Fin n → ℚ}
    (data : TracedCommonBands P r u i j F) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (ij : c i ≠ c j)
    {b w : Fin n} (two : TwoThirds P r u b w o) (lb : level P r b = height P r (corner u)/6)
    (raised : ∀ v, level P r v = height P r (corner u)/6 →
      F v = initial P r v + if v = b then 1 else 0)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} (far : s u = !s r)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = ((height P r (corner u)/6 : ℕ) : ℚ) ∧
      F (dst G e) = ((height P r (corner u)/6 : ℕ) : ℚ))
    (zero : charge P s (!s r) = 0) (M : Perfect G)
    (preserves : ∀ a x, Strict s a x → Strict s a (M.mate x)) :
    let d := height P r (corner u)/6
    ∃ (H : Fin n → ℚ) (T : Face G → Bool) (g : Face G) (D : Site G → Prop),
      PairBands P r i j H ∧ Binary P H ∧
      (∀ x, level P r x ≤ d → H x = initial P r x) ∧
      (∀ x, d < level P r x → F x = H x) ∧
      (∀ e : Edge G, T (left G e) ≠ T (right G e) → H (src G e) = (d : ℚ) ∧ H (dst G e) = (d : ℚ)) ∧
      T r = s r ∧ T g = !s r ∧ g ≠ u ∧ b ∈ g.val ∧ M.mate b ∈ g.val ∧
      (∀ x, Strict T (!s r) x → Strict T (!s r) (M.mate x)) ∧ charge P T (!s r) = 0 ∧
      (∀ q : Face G, T q = !s r → Via D (corner g) (corner q)) ∧
      (∀ z, height P r (center w) < height P r z → D z) ∧
      (∀ p t : Site G, ¬Via (fun z => height P r (center w) < height P r z) p t →
        (∀ v : Fin n, w ≠ v → height P r (center w) ≤ height P r (center v) →
          ¬Via (fun z => height P r (center w) < height P r z ∨ z = center v) p t) → ¬Via D p t) ∧
      ((¬∃ v : Fin n, w ≠ v ∧ Critical P r (center v) ∧ height P r (center v) = height P r (center w)) →
        ∀ z, D z → height P r (center w) < height P r z) ∧
      (∃ y, Strict T (!s r) y ∧ (d : ℚ) < H y) := by
  classical
  let d := height P r (corner u)/6
  let S (q : Face G) := if q = u then s r else s q
  obtain ⟨H,hist,hBin,fixed,above,hcut,low⟩ := raised_far_rollback_cut P r data c proper ij two lb raised unit cut
  obtain ⟨mateIn,_,_,_,_,_,black⟩ := raised_far_rollback_charge P r data c proper ij two lb raised unit far cut zero M preserves
  obtain ⟨_,_,pureB,_,_,_⟩ := raised_junction_shore P r data (two.corner_ne_root P r) c proper ij
    two.fan.2.1 lb raised unit cut
  have anchor : Strict s (!s r) b := far ▸ pureB
  have sr : S r = s r := by simp [S,(two.corner_ne_root P r).symm]
  have sCut : ∀ e : Edge G, S (left G e) ≠ S (right G e) → H (src G e) = (d : ℚ) ∧ H (dst G e) = (d : ℚ) := hcut
  have one {q : Face G} (qs : s q = !s r) (qu : q ≠ u) : 6*(d+1) ≤ height P r (corner q) := by
    have same : S q = !S r := by simpa [S,qu,sr] using qs
    exact common_upper_nonroot_corner P r c proper ij hist sCut same
  obtain ⟨_,k,_,uh,wh⟩ := two_thirds_trace P r two
  have wh' : height P r (center w) = 6*d+4 := by dsimp [d]; omega
  have high (q : Face G) (qs : s q = !s r) (qu : q ≠ u) : height P r (center w) < height P r (corner q) := by
    have := one qs qu
    omega
  obtain ⟨D,higher,peers,gap,inside,split⟩ := two_thirds_gap_with_peer P r sq two
  obtain ⟨g,gu,bg,mg,matchT,zeroT⟩ := raised_mate_component_balanced P r two high low M
    (preserves _) anchor mateIn black higher peers split
  let T (q : Face G) := if q ≠ u ∧ s q = !s r ∧ Via D (corner g) (corner q) then !s r else s r
  have gs := anchor g bg
  have gg : Via D (corner g) (corner g) := ⟨higher _ (high g gs gu),.refl⟩
  have tr : T r = s r := by
    have aa : s r ≠ !s r := by cases root : s r <;> simp [root]
    simp [T,aa]
  have tg : T g = !s r := by simp [T,gu,gs,gg]
  have pHigh (q : Face G) (qs : S q = !S r) : 6*d+4 < height P r (corner q) := by
    by_cases qu : q = u
    · cases root : s r <;> simp [S,qu,root] at qs
    · exact wh' ▸ high q (by simpa [S,qu,sr] using qs) qu
  let label (q : Face G) := decide (Via D (corner g) (corner q))
  have constant {q t : Face G} (qt : Via D (corner q) (corner t)) : label q = label t := by
    by_cases qPath : Via D (corner g) (corner q)
    · have tPath : Via D (corner g) (corner t) := ⟨qPath.1,qPath.2.trans qt.2⟩
      simp [label,qPath,tPath]
    · have tPath : ¬Via D (corner g) (corner t) := fun h => qPath ⟨h.1,h.2.trans (via_symm qt).2⟩
      simp [label,qPath,tPath]
  obtain ⟨pCut,_⟩ := upper_shore_partition P r pHigh fixed sCut (fun z hz => higher z (by rwa [wh'])) label constant
  have eqT (q : Face G) : (if S q = !S r ∧ label q = true then !S r else S r) = T q := by
    rw [sr]
    by_cases qu : q = u
    · have opp : s r ≠ !s r := by cases root : s r <;> simp [root]
      simp [qu,S,T,opp]
    · simp [S,T,qu,label]
  have tCut (e : Edge G) (diff : T (left G e) ≠ T (right G e)) : H (src G e) = (d : ℚ) ∧ H (dst G e) = (d : ℚ) :=
    pCut true e (fun eq => diff ((eqT _).symm.trans (eq.trans (eqT _))))
  have white : P.part (M.mate b) = true := by simp [P.cross _ _ (M.adjacent b),two.fan.1]
  have hit := raised_mate_component_has_high_vertex P r two high low mateIn white (preserves _ b anchor)
    gu bg mg higher peers proper ij hist unit cut raised above
  have within (q : Face G) (qs : T q = !s r) : Via D (corner g) (corner q) := by
    by_contra! missing
    have bad : s r = !s r := by simpa [T,missing] using qs
    cases root : s r <;> simp [root] at bad
  exact ⟨H,T,g,D,hist,hBin,fixed,above,tCut,tr,tg,gu,bg,mg,matchT,zeroT,within,higher,gap,inside,hit⟩

#print axioms raised_mate_component_balanced
#print axioms raised_mate_component_has_high_vertex
#print axioms raised_far_has_balanced_upper_piece
end HeZhang.FacialMap.Sphere.Branch222
