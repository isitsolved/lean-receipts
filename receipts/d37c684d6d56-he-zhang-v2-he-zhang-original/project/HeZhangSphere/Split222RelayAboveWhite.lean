import HeZhangSphere.Split222RelayAboveTerminal

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330 Branch600

open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private mixed_above_peak_contacts from HeZhangSphere.Split222RelayAbove
open private source_selected_before_peak from HeZhangSphere.Split222RelayAboveTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- All neighbors of the white terminal lie in the terminal band. Each
of their other neighbors is in the immediately preceding band. -/
theorem mixed_relay_white_terminal_neighbor_levels
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    {k : ℕ} (above : max (level P r u) (level P r v) < k)
    (pastB : height P r (corner p) ≤ 6*k)
    (pastC : height P r (corner t) ≤ 6*k)
    (terminal : height P r (center w) = 6*k+4) :
    level P r w = k ∧ ∀ x ∈ G.neighbors w, P.part x = false ∧ level P r x = k ∧
      ∀ y ∈ G.neighbors x, y ≠ w → level P r y + 1 = k := by
  classical
  have hu : height P r (center u) ≤ 6*k+4 := by unfold level at above; omega
  have hv : height P r (center v) ≤ 6*k+4 := by unfold level at above; omega
  have ⟨cover,_,_,_⟩ :=
    mixed_above_peak_contacts P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have bound (z : Site G) : height P r z ≤ 6*k+4 := by
    apply le_of_not_gt
    intro high
    rcases cover z high with h|h|h
    · have := (via_symm h).1
      omega
    · have := (via_symm h).1
      omega
    · have := (via_symm h).1
      omega
  have maximum_white {y : Fin n} (yh : height P r (center y) = 6*k+4) : y = w := by
    have white : P.part y = true := by
      have mod := height_mod P r (center y)
      cases col : P.part y <;> simp [phase,col,yh] at mod ⊢
    have peak : CenterPeak P r y := by
      constructor
      · intro q yq
        exact lt_of_le_of_ne (by rw [yh]; exact bound _) (radial_ne P r yq).symm
      · intro x xy
        have mod := height_mod P r (center x)
        have black : P.part x = false := by simp [P.cross _ _ xy,white]
        simp [phase,black] at mod
        have := bound (center x)
        omega
    have cap := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.1
    exact Finset.card_le_one.mp cap _ (Finset.mem_filter.mpr ⟨by simp,peak⟩) _
      (Finset.mem_filter.mpr ⟨by simp,first.fractional⟩)
  have white : P.part w = true := by
    have mod := height_mod P r (center w)
    cases col : P.part w <;> simp [phase,col,terminal] at mod ⊢
  refine ⟨by unfold level; omega,?_⟩
  intro x xw
  have black : P.part x = false := by simp [P.cross _ _ xw,white]
  have gap := centroid_gap r (G.symmetric _ _ xw) black
  have xh := bound (center x)
  have h : height P r (center x) = 6*k+2 := by omega
  refine ⟨black,by unfold level; omega,?_⟩
  intro y xy yw
  have step := centroid_gap r xy black
  rcases step with rise|fall
  · exact (yw (maximum_white (by omega))).elim
  · unfold level
    omega

private theorem edge_label_iff {s : Face G → Bool} {e : Edge G} {a b : Face G}
    (ends : sides e = {a,b}) :
    s (left G e) ≠ s (right G e) ↔ s a ≠ s b := by
  obtain ⟨c,proper⟩ := face_three_color G
  have ne : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
  have hl : left G e ∈ sides e := by simp [sides]
  have hr : right G e ∈ sides e := by simp [sides]
  rw [ends] at hl hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl hr
  rcases hl with h|h <;> rcases hr with j|j
  · exact False.elim (ne (h.trans j.symm))
  · simp [h,j]
  · simp [h,j,ne_comm]
  · exact False.elim (ne (h.trans j.symm))

/-- At a neighbor of the shared peak, its incident faces consist of
two faces shared with the peak and one outside face. -/
private theorem white_terminal_outer_face {w : Fin n} (L : Link (G := G) w) (i : Fin 3) :
    ∃ o : Face G, L.nbr i ∈ o.val ∧ w ∉ o.val ∧
      ∀ g : Face G, L.nbr i ∈ g.val → w ∉ g.val → g = o := by
  obtain ⟨K⟩ := link_exists (G := G) (L.nbr i)
  obtain ⟨a,hw⟩ := K.neighbors w (G.symmetric _ _ (L.adjacent i))
  have out : w ∉ (K.face a).val := by
    intro h
    have mem : K.nbr a ∈ (K.face a).val := Eq.mp
      (congrArg (fun z : Fin n => z ∈ (K.face a).val) hw.symm) h
    exact (neighbor_on_corner K a a).mp mem rfl
  refine ⟨K.face a,K.incident a,out,?_⟩
  intro g gx off
  obtain ⟨j,rfl⟩ := K.corners g gx
  have eq : j = a := by
    apply Classical.byContradiction
    intro ne
    exact off (Eq.mp (congrArg (fun z : Fin n => z ∈ (K.face j).val) hw)
      ((neighbor_on_corner K j a).mpr ne))
  exact congrArg K.face eq

private theorem old_edge_at_terminal {w x : Fin n} (L : Link (G := G) w) {i : Fin 3}
    (xi : x = L.nbr i) {o : Face G} (xo : x ∈ o.val) (wo : w ∉ o.val)
    {k : ℕ} (lw : level P r w = k) (lx : level P r x = k)
    (prev : ∀ y ∈ G.neighbors x, y ≠ w → level P r y + 1 = k)
    {e : Edge G} (xe : atVertex x e) (old : selected P r e) :
    oldEdgeLayer P r e = k ∧ ∃ j, j ≠ i ∧ sides e = {o,L.face j} := by
  obtain ⟨y,xy,ye,test⟩ := edge_at P r xe
  have yw : y ≠ w := fun eq => (test.mp old) (by simp [eq,lw,lx])
  have yl := prev y xy yw
  have layer : oldEdgeLayer P r e = k := by
    unfold oldEdgeLayer
    rcases xe with a|a <;> rcases ye with b|b
    · exact (G.simple x).2 ((a.symm.trans b).symm ▸ xy) |>.elim
    · rw [a,b,lx]
      omega
    · rw [a,b,lx]
      omega
    · exact (G.simple x).2 ((a.symm.trans b).symm ▸ xy) |>.elim
  obtain ⟨K⟩ := link_exists (G := G) x
  obtain ⟨a,wa⟩ := K.neighbors w (xi.symm ▸ G.symmetric _ _ (L.adjacent i))
  obtain ⟨b,yb⟩ := K.neighbors y xy
  have ab : a ≠ b := fun eq => yw (yb.symm.trans ((congrArg K.nbr eq).symm.trans wa))
  have oa : o = K.face a := by
    obtain ⟨j,rfl⟩ := K.corners o xo
    have h : j = a := by
      by_contra ne
      exact wo (wa ▸ (neighbor_on_corner K j a).mpr ne)
    exact congrArg K.face h
  have sideO : o ∈ sides e := by
    have member (g : Face G) (on : g ∈ sides e) : ∃ j, j ≠ b ∧ g = K.face j := by
      obtain ⟨j,h⟩ := K.corners g (endpoints_on_face xe on)
      exact ⟨j,(neighbor_on_corner K j b).mp (h.symm ▸ yb.symm ▸ endpoints_on_face ye on),h.symm⟩
    obtain ⟨j,jb,sj⟩ := member _ (by simp [sides] : left G e ∈ sides e)
    obtain ⟨d,db,sd⟩ := member _ (by simp [sides] : right G e ∈ sides e)
    obtain ⟨c,proper⟩ := face_three_color G
    have jd : j ≠ d := fun h => proper e (congrArg c (sj.trans ((congrArg K.face h).trans sd.symm)))
    have ja : j = a ∨ d = a := by omega
    rcases ja with h|h
    · simp [sides,oa,sj,h]
    · simp [sides,oa,sd,h]
  obtain ⟨g,ge,go⟩ : ∃ g ∈ sides e, g ≠ o := by
    obtain ⟨c,proper⟩ := face_three_color G
    by_cases h : left G e = o
    · exact ⟨right G e,by simp [sides],fun eq => proper e (congrArg c (h.trans eq.symm))⟩
    · exact ⟨left G e,by simp [sides],h⟩
  obtain ⟨j,jg⟩ := K.corners g (endpoints_on_face xe ge)
  have ja : j ≠ a := fun eq => go (jg.symm.trans ((congrArg K.face eq).trans oa.symm))
  have wg : w ∈ g.val := jg ▸ wa ▸ (neighbor_on_corner K j a).mpr ja
  obtain ⟨l,lg⟩ := L.corners g wg
  have li : l ≠ i := (neighbor_on_corner L l i).mp (lg.symm ▸ xi ▸ endpoints_on_face xe ge)
  refine ⟨layer,l,li,?_⟩
  rw [lg]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl <;> assumption
  · exact (Finset.card_insert_le _ _).trans (by simp [Finset.card_pair go.symm])

/-- The retained old edges through the black neighbor opposite the
root-colored corner make that black vertex strict. An old BC crossing
forces the white peak itself off that strict shore. -/
private theorem white_terminal_strict_black
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {s : Face G → Bool} {w : Fin n} {k : ℕ} (lw : level P r w = k)
    (neighbors : ∀ x ∈ G.neighbors w, P.part x = false ∧ level P r x = k ∧
      ∀ y ∈ G.neighbors x, y ≠ w → level P r y + 1 = k)
    (retained : ∀ e, selected P r e → oldEdgeLayer P r e = k →
      (∃ g ∈ sides e, c g = 0) → s (left G e) = s (right G e))
    {e : Edge G} (old : selected P r e)
    (cross : s (left G e) ≠ s (right G e))
    (pair : (∃ g ∈ sides e, c g = 1) ∧ (∃ g ∈ sides e, c g = 2))
    {x : Fin n} (xe : atVertex x e) (xw : x ∈ G.neighbors w) :
    ∃ (L : Link (G := G) w) (a : Fin 3) (b : Bool), c (L.face a) = 0 ∧
      Strict s b (L.nbr a) ∧ ¬Strict s b w := by
  obtain ⟨L⟩ := link_exists (G := G) w
  obtain ⟨aFace,wa,a0⟩ := at_color c proper w 0
  obtain ⟨a,aa⟩ := L.corners aFace wa
  have colorA : c (L.face a) = 0 := aa.symm ▸ a0
  have stays {i j : Fin 3} (ji : j ≠ i) {o : Face G} (xo : L.nbr i ∈ o.val) (wo : w ∉ o.val)
      (color : c o = 0 ∨ c (L.face j) = 0) : s (L.face j) = s o := by
    have xj := (neighbor_on_corner L j i).mpr ji
    have diff : o ≠ L.face j := fun h => wo (h ▸ L.incident j)
    obtain ⟨d,xd,edges⟩ := incident_dual_edge xo xj diff
    obtain ⟨y,xy,yd,test⟩ := edge_at P r xd
    have yw : y ≠ w := fun eq => wo (endpoints_on_face (eq ▸ yd) (by simp [edges]))
    obtain ⟨_,lx,prev⟩ := neighbors _ (L.adjacent i)
    have yl := prev y xy yw
    have old' := test.mpr (by omega)
    have il : oldEdgeLayer P r d = k :=
      (old_edge_at_terminal P r L rfl xo wo lw lx prev xd old').1
    have use : ∃ g ∈ sides d, c g = 0 := by
      rcases color with h|h
      · exact ⟨o,by simp [edges],h⟩
      · exact ⟨L.face j,by simp [edges],h⟩
    by_contra different
    exact (edge_label_iff edges).mpr (fun eq => different eq.symm) (retained d old' il use)
  obtain ⟨oA,xAoA,woA,onlyA⟩ := white_terminal_outer_face L a
  have colA : c oA = 0 := (tip_color L c proper xAoA woA).trans colorA
  have strict : Strict s (s oA) (L.nbr a) := by
    intro f on
    by_cases wf : w ∈ f.val
    · obtain ⟨j,rfl⟩ := L.corners f wf
      exact stays ((neighbor_on_corner L j a).mp on) xAoA woA (.inl colA)
    · rw [onlyA f on wf]
  obtain ⟨i,rfl⟩ := L.neighbors x xw
  obtain ⟨o,xo,wo,_⟩ := white_terminal_outer_face L i
  obtain ⟨_,lx,prev⟩ := neighbors _ (L.adjacent i)
  obtain ⟨_,j,ji,edges⟩ := old_edge_at_terminal P r L rfl xo wo lw lx prev xe old
  have notzero {g : Face G} (on : g ∈ sides e) : c g ≠ 0 := by
    obtain ⟨⟨f,fe,f1⟩,⟨h,he,h2⟩⟩ := pair
    rw [edges] at fe he on
    simp only [Finset.mem_insert,Finset.mem_singleton] at fe he on
    rcases fe with rfl|rfl <;> rcases he with rfl|rfl
    · exact ((by decide : (1 : ZMod 3) ≠ 2) (f1.symm.trans h2)).elim
    · rcases on with rfl|rfl
      · rw [f1]; decide
      · rw [h2]; decide
    · rcases on with rfl|rfl
      · rw [h2]; decide
      · rw [f1]; decide
    · exact ((by decide : (1 : ZMod 3) ≠ 2) (f1.symm.trans h2)).elim
  have ja : j ≠ a := fun eq => notzero (by simp [edges] : L.face j ∈ sides e) (eq ▸ colorA)
  have ia : i ≠ a := fun eq => notzero (by simp [edges] : o ∈ sides e)
    ((tip_color L c proper xo wo).trans (eq ▸ colorA))
  have labelJ : s (L.face j) = s oA := strict _ ((neighbor_on_corner L j a).mpr ja)
  have labelA : s (L.face a) = s o := stays ia.symm xo wo (.inr colorA)
  refine ⟨L,a,s oA,colorA,strict,?_⟩
  intro hw
  exact (edge_label_iff edges).mp cross (labelA.symm.trans ((hw _ (L.incident a)).trans labelJ.symm))

private theorem relay_walk_shore_constant {c : Face G → ZMod 3} {i j : ZMod 3}
    {s : Face G → Bool} {p t : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c i j p t vs es)
    (kept : ∀ d ∈ es, s (left G d) = s (right G d)) : s p = s t := by
  induction walk with
  | nil => rfl
  | cons ends step rest ih =>
    have start := not_ne_iff.mp (fun h => (edge_label_iff ends).mpr h (kept _ (by simp)))
    exact start.trans (ih (fun d hd => kept d (List.mem_cons_of_mem _ hd)))

/-- At an edge out of a strict vertex, the far endpoint is strict on the
same shore exactly when its unique face outside the strict vertex agrees. -/
theorem strict_mate_iff_outer_face {s : Face G → Bool} {b : Bool}
    {x y : Fin n} (xy : y ∈ G.neighbors x) (strict : Strict s b x) :
    ∃ g : Face G, y ∈ g.val ∧ x ∉ g.val ∧ (Strict s b y ↔ s g = b) := by
  obtain ⟨L⟩ := link_exists (G := G) x
  obtain ⟨i,yi⟩ := L.neighbors y xy
  obtain ⟨g,yg,xg,only⟩ := white_terminal_outer_face L i
  rw [yi] at yg
  refine ⟨g,yg,xg,fun h => h g yg,?_⟩
  intro hg f yf
  by_cases xf : x ∈ f.val
  · exact strict f xf
  · have eq := only f (yi.symm ▸ yf) xf
    exact eq.symm ▸ hg

/-- The white terminal forces a strict black vertex opposite the
root-colored corner of the peak. Its matched white vertex must lie one
old band lower and on the same strict shore. -/
theorem mixed_relay_white_terminal_forced_lower_mate
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (cp : c p = 1) (ct : c t = 2)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    {va vb vc : List (Face G)}
    (walkA : RelayWalk P r c 0 1 r p va ab)
    (walkB : RelayWalk P r c 1 2 p t vb bt)
    (walkC : RelayWalk P r c 2 0 t r vc ca)
    (orderA : va.map (relayRank P r c 1) = List.range' 1 (ab.length+1))
    (orderC : vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1))
    (bond : RelayBond P r A B C F ab bt ca floor)
    (loads : ∀ e, load P F e = load P (initial P r) e +
      toggle P r ab e + toggle P r bt e + toggle P r ca e)
    (above : max (level P r u) (level P r v) < bond.firstLayer)
    (pastB : height P r (corner p) ≤ 6*bond.firstLayer)
    (pastC : height P r (corner t) ≤ 6*bond.firstLayer)
    (terminal : height P r (center w) = 6*bond.firstLayer+4) :
    bond.shore p = bond.shore r ∧ bond.shore t = bond.shore r ∧
    ∃ (L : Link (G := G) w) (a : Fin 3) (b : Bool), c (L.face a) = 0 ∧
      Strict bond.shore b (L.nbr a) ∧ ¬Strict bond.shore b w ∧
      Strict bond.shore b (bond.matching.mate (L.nbr a)) ∧
      level P r (bond.matching.mate (L.nbr a)) + 1 = bond.firstLayer ∧
      ∃ g : Face G, bond.matching.mate (L.nbr a) ∈ g.val ∧ L.nbr a ∉ g.val ∧
        bond.shore g = b ∧
        (height P r (corner g) = 6*(bond.firstLayer-1) ∨
          height P r (corner g) = 6*bond.firstLayer) := by
  have walkCr := walkC.reverse P r
  have orderCr : vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.reverse.length+1) := by
    simpa using orderC
  have noA {d : Edge G} (old : selected P r d) (layer : bond.firstLayer ≤ oldEdgeLayer P r d) :
      d ∉ ab := by
    intro hit
    have h := source_selected_before_peak P r (by decide) cp walkA orderA hit old
    omega
  have noC {d : Edge G} (old : selected P r d) (layer : bond.firstLayer ≤ oldEdgeLayer P r d) :
      d ∉ ca := by
    intro hit
    have h := source_selected_before_peak P r (by decide) ct walkCr orderCr (List.mem_reverse.mpr hit) old
    omega
  have stayA (d : Edge G) (on : d ∈ ab) : bond.shore (left G d) = bond.shore (right G d) := by
    by_contra cross
    have old := (relay_crossing P loads bond.flat d cross).mpr (.inl on)
    exact noA old (bond.first d cross old) on
  have stayC (d : Edge G) (on : d ∈ ca) : bond.shore (left G d) = bond.shore (right G d) := by
    by_contra cross
    have old := (relay_crossing P loads bond.flat d cross).mpr (.inr (.inr on))
    exact noC old (bond.first d cross old) on
  refine ⟨(relay_walk_shore_constant P r walkA stayA).symm,relay_walk_shore_constant P r walkC stayC,?_⟩
  have retained (d : Edge G) (old : selected P r d) (layer : oldEdgeLayer P r d = bond.firstLayer)
      (root : ∃ g ∈ sides d, c g = 0) : bond.shore (left G d) = bond.shore (right G d) := by
    by_contra cross
    have on := (relay_crossing P loads bond.flat d cross).mp old
    have h := (on.resolve_left (noA old layer.ge)).resolve_right (noC old layer.ge)
    obtain ⟨⟨a,ad,ac⟩,⟨b,bd,bc⟩⟩ := walkB.edge_colors P r h
    obtain ⟨q,qd,qc⟩ := root
    have neq : a ≠ b := fun eq => (by decide : (1 : ZMod 3) ≠ 2) (ac.symm.trans (eq ▸ bc))
    have sub : ({a,b} : Finset (Face G)) ⊆ sides d := by
      intro g on
      simp only [Finset.mem_insert,Finset.mem_singleton] at on
      rcases on with rfl|rfl <;> assumption
    have all := Finset.eq_of_subset_of_card_le sub ((Finset.card_insert_le _ _).trans (by
      simp [Finset.card_pair neq]))
    rw [←all] at qd
    simp only [Finset.mem_insert,Finset.mem_singleton] at qd
    rcases qd with rfl|rfl
    · exact (by decide : (1 : ZMod 3) ≠ 0) (ac.symm.trans qc)
    · exact (by decide : (2 : ZMod 3) ≠ 0) (bc.symm.trans qc)
  obtain ⟨e,et,eh,old,layer,on⟩ := bond.firstCrossings true
  have cross : bond.shore (left G e) ≠ bond.shore (right G e) := by
    have dir : bond.shore (tail P e) ≠ bond.shore (head P e) := by simp [et,eh]
    cases co : P.part (src G e) <;> simpa [tail,head,co,ne_comm] using dir
  have pair := walkB.edge_colors P r ((on.resolve_left (noA old layer.ge)).resolve_right (noC old layer.ge))
  obtain ⟨x,xe,_,xw⟩ := mixed_relay_white_terminal_old_edges P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv above pastB pastC terminal old layer
  obtain ⟨lw,neighbors⟩ := mixed_relay_white_terminal_neighbor_levels P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv above pastB pastC terminal
  obtain ⟨L,a,b,color,strict,notw⟩ := white_terminal_strict_black P r c proper lw neighbors retained old cross pair xe xw
  have mate := bond.paired b _ strict
  have ne : bond.matching.mate (L.nbr a) ≠ w := fun eq => notw (eq ▸ mate)
  let x := L.nbr a
  let y := bond.matching.mate x
  have adj : y ∈ G.neighbors x := bond.matching.adjacent x
  obtain ⟨black,_,prev⟩ := neighbors _ (L.adjacent a)
  have yl := prev _ adj ne
  have white : P.part y = true := by simpa [x,black] using P.cross _ _ adj
  obtain ⟨g,yg,xg,iffMate⟩ := strict_mate_iff_outer_face adj strict
  have rad := height_of_radius P r yg
  have mod := height_mod P r (center y)
  simp [phase,white] at rad mod
  have heights : height P r (corner g) = 6*(bond.firstLayer-1) ∨
      height P r (corner g) = 6*bond.firstLayer := by
    unfold level at yl
    omega
  exact ⟨L,a,b,color,strict,notw,mate,yl,g,yg,xg,iffMate.mp mate,heights⟩

/-- Even the last old corner layer below the first crossing belongs to
the root shore. Each of its nonroot corners has a strictly lower
centroid, which is reached from the root below all boundary endpoints. -/
theorem RelayBond.root_shore_below_first_layer
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    {q : Face G} (low : height P r (corner q) < 6*bond.firstLayer) :
    bond.shore q = bond.shore r := by
  by_cases qr : q = r
  · rw [qr]
  obtain ⟨x,xq,xlow⟩ := lower_incident_center P r qr
  have mod := height_mod P r (corner q)
  simp [phase] at mod
  let H := 6*(bond.firstLayer-1)
  have hx : height P r (center x) < H := by dsimp [H]; omega
  have hr : height P r (corner r) < H := by rw [root_height]; omega
  let mask (v : Fin n) : ℕ := if bond.firstLayer-1 ≤ level P r v then 0 else 1
  have boundary : BoundaryAt bond.shore mask 0 := by
    intro e cross
    obtain ⟨a,b⟩ := bond.old_boundary_lower_bound P r e cross
    exact ⟨if_pos a,if_pos b⟩
  have strict (v : Fin n) (hv : height P r (center v) < H) (f : Face G) (vf : v ∈ f.val) :
      Strict bond.shore (bond.shore f) v := by
    have lev : ¬bond.firstLayer-1 ≤ level P r v := by unfold level; dsimp [H] at hv; omega
    exact strict_off_level boundary (by change (if bond.firstLayer-1 ≤ level P r v then 0 else 1) ≠ 0; rw [if_neg lev]; decide) vf
  have walk := spoke_low_connected P r hr hx
  have propagate {z} (path : Relation.ReflTransGen
      (fun x y => Spoke x y ∧ height P r x < H ∧ height P r y < H) (corner r) z) :
      match z with
      | corner f => bond.shore f = bond.shore r
      | center v => Strict bond.shore (bond.shore r) v := by
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨edge,_,high⟩ := step
      cases edge with
      | out on => exact ih ▸ strict _ high _ on
      | back on => exact ih _ on
      | across adj =>
        obtain ⟨f,_,_,xf,yf,_,_⟩ := edge_faces adj
        exact (ih f xf) ▸ strict _ high f yf
  exact (propagate walk.2) q xq

/-- A missed ordered relay bond in the white terminal band cannot be
internally matched once both integer peaks have been reached. The
nonroot shore has at most one root-class face, since the two terminal
faces of that color are on opposite shores. -/
theorem no_mixed_relay_white_terminal_bond_of_ordered_sources
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (root_color : ∀ q : Face G, q.val ∈ A → c q = 0)
    (cp : c p = 1) (ct : c t = 2)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    {va vb vc : List (Face G)}
    (walkA : RelayWalk P r c 0 1 r p va ab)
    (walkB : RelayWalk P r c 1 2 p t vb bt)
    (walkC : RelayWalk P r c 2 0 t r vc ca)
    (orderA : va.map (relayRank P r c 1) = List.range' 1 (ab.length+1))
    (orderC : vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1))
    (bond : RelayBond P r A B C F ab bt ca floor)
    (loads : ∀ e, load P F e = load P (initial P r) e +
      toggle P r ab e + toggle P r bt e + toggle P r ca e)
    (above : max (level P r u) (level P r v) < bond.firstLayer)
    (pastB : height P r (corner p) ≤ 6*bond.firstLayer)
    (pastC : height P r (corner t) ≤ 6*bond.firstLayer)
    (terminal : height P r (center w) = 6*bond.firstLayer+4) : False := by
  classical
  let k := bond.firstLayer
  let s := bond.shore
  obtain ⟨sp,st,L,a,b,color,strict,notw,_⟩ :=
    mixed_relay_white_terminal_forced_lower_mate P r part ac bc cc qa qb qc ra sq none
      pb tc first second uv c proper cp ct walkA walkB walkC orderA orderC bond loads above pastB pastC terminal
  obtain ⟨outer,xo,wo,uniqueOuter⟩ := white_terminal_outer_face L a
  have outerLabel : s outer = b := strict _ xo
  have opposite : s (L.face a) ≠ b := by
    intro eq
    apply notw
    intro q wq
    obtain ⟨j,rfl⟩ := L.corners q wq
    by_cases h : j = a
    · simpa [h] using eq
    · exact strict _ ((neighbor_on_corner L j a).mpr h)
  have hu : height P r (center u) ≤ 6*k+4 := by dsimp [k]; unfold level at above; omega
  have hv : height P r (center v) ≤ 6*k+4 := by dsimp [k]; unfold level at above; omega
  have ⟨cover,_,_,_⟩ :=
    mixed_above_peak_contacts P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have bound (q : Face G) : height P r (corner q) ≤ 6*k := by
    have mod := height_mod P r (corner q)
    simp [phase] at mod
    by_contra! h
    have high : 6*k+4 < height P r (corner q) := by omega
    rcases cover _ high with path|path|path
    · have h := (via_symm path).1
      dsimp [k] at h
      omega
    · have h := (via_symm path).1
      dsimp [k] at h
      omega
    · have h := (via_symm path).1
      dsimp [k] at h
      omega
  obtain ⟨slots,_⟩ := mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second
  have noRoot : (!s r) ≠ s r := by cases s r <;> decide
  have locate (g : Face G) (gc : c g = 0) (side : s g = !s r) :
      g = L.face a ∨ g = outer := by
    have nr : g ≠ r := fun eq => noRoot (side.symm.trans (congrArg s eq))
    have np : g ≠ p := fun eq => noRoot (side.symm.trans ((congrArg s eq).trans sp))
    have nt : g ≠ t := fun eq => noRoot (side.symm.trans ((congrArg s eq).trans st))
    have hg : height P r (corner g) = 6*k := by
      apply le_antisymm (bound g)
      apply le_of_not_gt
      intro low
      exact noRoot (side.symm.trans (bond.root_shore_below_first_layer P r low))
    obtain ⟨e,⟨live,tailE⟩,_⟩ := (regular_layer_ports P r (slots g nr np nt) hg).1
    obtain ⟨old,layer⟩ := (old_layer_positive_iff P r k e).mp live
    have on : g ∈ sides e := by
      rw [←tailE]
      cases col : P.part (src G e) <;> simp [sides,tail,col]
    obtain ⟨x,xe,_,xw⟩ := mixed_relay_white_terminal_old_edges P r part ac bc cc qa qb qc ra sq none
      pb tc first second uv above pastB pastC terminal old layer
    have xg := endpoints_on_face xe on
    by_cases wg : w ∈ g.val
    · exact .inl (around_distinct G c proper wg (L.incident a) (gc.trans color.symm))
    · obtain ⟨i,rfl⟩ := L.neighbors x xw
      have ci := (tip_color L c proper xg wg).symm.trans gc
      have eq : i = a := L.faces (around_distinct G c proper (L.incident i) (L.incident a) (ci.trans color.symm))
      subst i
      exact .inr (uniqueOuter g xg wg)
  let target := if b = !s r then outer else L.face a
  have one (g : Face G) (mem : g.val ∈ A) (side : s g = !s r) : g = target := by
    rcases locate g (root_color g mem) side with eq|eq
    · have label : b ≠ !s r := fun hb => opposite ((congrArg s eq).symm.trans (side.trans hb.symm))
      simpa [target,label] using eq
    · have label : b = !s r := outerLabel.symm.trans ((congrArg s eq).symm.trans side)
      simpa [target,label] using eq
  have few : shoreCount s (!s r) A ≤ 1 := by
    unfold shoreCount
    have subset : (Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = !s r)) ⊆ {target} := by
      intro g hg
      obtain ⟨_,mem,side⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_singleton.mpr (one g mem side)
    exact (Finset.card_le_card subset).trans_eq (Finset.card_singleton _)
  have many := (bond.covered (!s r)).1
  change 2 ≤ shoreCount s (!s r) A at many
  omega

/-- For the actual class coloring and ordered relay walks, a missed
bond above both saddles must lie strictly below a surviving peak band.
At an integer peak the corner above the crossing must be strictly higher;
at the shared peak both terminal residues have been excluded. -/
theorem mixed_relay_above_only_before_peak_bands
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    {va vb vc : List (Face G)}
    (walkA : RelayWalk P r (classColor A B) 0 1 r p va ab)
    (walkB : RelayWalk P r (classColor A B) 1 2 p t vb bt)
    (walkC : RelayWalk P r (classColor A B) 2 0 t r vc ca)
    (orderA : va.map (relayRank P r (classColor A B) 1) = List.range' 1 (ab.length+1))
    (orderC : vc.reverse.map (relayRank P r (classColor A B) 2) = List.range' 1 (ca.length+1))
    (bond : RelayBond P r A B C F ab bt ca floor)
    (loads : ∀ e, load P F e = load P (initial P r) e +
      toggle P r ab e + toggle P r bt e + toggle P r ca e)
    (above : max (level P r u) (level P r v) < bond.firstLayer) :
    6*bond.firstLayer < height P r (corner p) ∨
      6*bond.firstLayer < height P r (corner t) ∨ bond.firstLayer < level P r w := by
  classical
  obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have pA : p.val ∉ A := fun ha => (List.pairwise_append.mp abnd).2.2 _ ha _ pb rfl
  have tA : t.val ∉ A := fun ha => sep _ (List.mem_append_left _ ha) _ tc rfl
  have tB : t.val ∉ B := fun hb => sep _ (List.mem_append_right _ hb) _ tc rfl
  have cp : classColor A B p = 1 := by simp [classColor,pA,pb]
  have ct : classColor A B t = 2 := by simp [classColor,tA,tB]
  have proper := classColor_proper part ac bc cc
  by_cases pHigh : 6*bond.firstLayer < height P r (corner p)
  · exact .inl pHigh
  by_cases tHigh : 6*bond.firstLayer < height P r (corner t)
  · exact .inr (.inl tHigh)
  rcases mixed_relay_above_remaining_bands_of_ordered_sources P r part ac bc cc qa qb qc
    ra sq none pb tc first second uv (classColor A B) proper cp ct
    walkA walkB walkC orderA orderC bond loads above with pHigh|tHigh|wHigh|⟨eq,white⟩
  · exact .inl pHigh
  · exact .inr (.inl tHigh)
  · exact .inr (.inr wHigh)
  · have mod := height_mod P r (center w)
    simp [phase,white] at mod
    have terminal : height P r (center w) = 6*bond.firstLayer+4 := by
      unfold level at eq
      omega
    exact (no_mixed_relay_white_terminal_bond_of_ordered_sources P r part ac bc cc qa qb qc
      ra sq none pb tc first second uv (classColor A B) proper (fun q h => by simp [classColor,h])
      cp ct walkA walkB walkC orderA orderC bond loads above
      (not_lt.mp pHigh) (not_lt.mp tHigh)
      terminal).elim

#print axioms strict_mate_iff_outer_face
#print axioms mixed_relay_white_terminal_neighbor_levels
#print axioms mixed_relay_white_terminal_forced_lower_mate
#print axioms RelayBond.root_shore_below_first_layer
#print axioms no_mixed_relay_white_terminal_bond_of_ordered_sources
#print axioms mixed_relay_above_only_before_peak_bands
end HeZhang.FacialMap.Sphere.Branch222
