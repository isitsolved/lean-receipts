import HeZhangSphere.Branch330IntegerCapped
import HeZhangSphere.Branch330IntegerFirstCharge
import HeZhangSphere.Branch600ShortCut

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open private face_at three_at root_cap_at_with_centroid from HeZhangSphere.Branch330MainPathCaps
open private first_black from HeZhangSphere.RootAnchor
variable {n : ℕ} {G : Map n} (P Q : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

private theorem exterior_neighbor {x : Fin n} (xr : x ∈ r.val) :
    ∃ y ∈ G.neighbors x, y ∉ r.val := by
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors (List.mem_toFinset.mp r.property) xr
  apply Classical.byContradiction
  intro blocked
  have sub : (G.neighbors x).toFinset ⊆ {i,j} := by
    intro y hy
    have adj := List.mem_toFinset.mp hy
    have yr : y ∈ r.val := Classical.byContradiction (fun no => blocked ⟨y,adj,no⟩)
    rcases Disk.two_rim_options ti tj ij (Disk.facial_induced adj xr yr) with rfl|rfl <;> simp
  have size := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (G.simple x).1,G.cubic] at size
  simp [ij] at size

private theorem exterior_white_unique_black (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {x x' y : Fin n} (xr : x ∈ r.val) (x'r : x' ∈ r.val) (yr : y ∉ r.val)
    (yx : x ∈ G.neighbors y) (yx' : x' ∈ G.neighbors y)
    (xb : P.part x = false) (x'b : P.part x' = false) : x = x' := by
  apply Classical.byContradiction
  intro apart
  obtain ⟨w,wr,wW⟩ : ∃ w ∈ r.val, P.part w = true := by
    have count := face_whites P r
    obtain ⟨w,wm⟩ := List.exists_mem_of_length_pos (l := r.val.filter P.part) (by omega)
    exact ⟨w,(List.mem_filter.mp wm).1,(List.mem_filter.mp wm).2⟩
  obtain ⟨a,b,ab,ta,tb⟩ := two_neighbors (List.mem_toFinset.mp r.property) wr
  have wa := touch_adj (List.mem_toFinset.mp r.property) ta
  have wb := touch_adj (List.mem_toFinset.mp r.property) tb
  have aB : P.part a = false := by simp [P.cross _ _ wa,wW]
  have bB : P.part b = false := by simp [P.cross _ _ wb,wW]
  have only {u : Fin n} (ur : u ∈ r.val) (ub : P.part u = false) : u = a ∨ u = b := by
    apply Classical.byContradiction
    intro ne
    have ap := (not_or.mp ne).1
    have bp := (not_or.mp ne).2
    have total := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_append] at total
    have num := face_whites P r
    have many := packing_length [u,a,b] (r.val.filter (fun z => !P.part z))
      (by simp [ap,bp,ab]) (by simp [ur,ub,aB,bB,(touch_ends ta).2,(touch_ends tb).2])
    simp at many
    omega
  have wx : x ∈ G.neighbors w := (only xr xb).elim (fun eq => eq.symm ▸ wa) (fun eq => eq.symm ▸ wb)
  have wx' : x' ∈ G.neighbors w := (only x'r x'b).elim (fun eq => eq.symm ▸ wa) (fun eq => eq.symm ▸ wb)
  have yw : y ≠ w := fun eq => yr (eq.symm ▸ wr)
  obtain ⟨g,g4,yg,wg,_,_⟩ := Disk.square_of_common_neighbors yw apart yx yx' wx wx'
  exact sep ⟨r,g,w,fun e => yr (e.symm ▸ yg),sq,g4,wr,wg⟩

/-- Each black source vertex has a white exterior neighbor in the
first band. Its B and C faces are also incident to the source vertex,
and its A-to-B rim arc is an actual selected arc of the first layer. -/
theorem black_root_external_port
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (step : ∀ e, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {x : Fin n} (xr : x ∈ r.val) (xb : P.part x = false) :
    ∃ (y : Fin n) (a b c : Face G) (e : Edge G),
      y ∈ G.neighbors x ∧ y ∉ r.val ∧ P.part y = true ∧
      a.val ∈ A ∧ b.val ∈ B ∧ c.val ∈ C ∧
      y ∈ a.val ∧ y ∈ b.val ∧ y ∈ c.val ∧ x ∈ b.val ∧ x ∈ c.val ∧
      tail Q e = a ∧ head Q e = b ∧ 0 < load P (layerPotential P r 1) e := by
  obtain ⟨y,xy,yr⟩ := exterior_neighbor r xr
  have yW : P.part y = true := by simp [P.cross _ _ xy,xb]
  have xh : height P r (center x) = 2 := by simpa [phase,xb] using (incident_height (P := P) xr)
  have yh : height P r (center y) = 4 := by rcases centroid_gap r xy xb with a|a <;> omega
  obtain ⟨a,aA,ya⟩ := face_at part (fun f h => by simp [h]) ac y
  obtain ⟨b,bB,xb'⟩ := face_at part (fun f h => by simp [h]) bc x
  obtain ⟨c,cC,xc⟩ := face_at part (fun f h => by simp [h]) cc x
  obtain ⟨g,h,gh,gx,gy,hx,hy⟩ := edge_faces xy
  have atY {g : Face G} (gx : x ∈ g.val) (gy : y ∈ g.val) : g = b ∨ g = c :=
    (three_at part ac bc cc ra bB cC xr xb' xc gx).resolve_left (fun gr => yr (gr ▸ gy))
  have yb : y ∈ b.val := by
    rcases atY gx gy with eq|eq
    · exact eq ▸ gy
    · have hb := (atY hx hy).resolve_right (fun same => gh (eq.trans same.symm))
      exact hb ▸ hy
  have yc : y ∈ c.val := by
    rcases atY gx gy with eq|eq
    · have hc := (atY hx hy).resolve_left (fun same => gh (eq.trans same.symm))
      exact hc ▸ hy
    · exact eq ▸ gy
  have ab : a ≠ b := fun eq => main_A_not_B part aA (eq.symm ▸ bB)
  obtain ⟨e,ye,es⟩ := incident_dual_edge ya yb ab
  have aNe : a ≠ r := fun eq => yr (eq ▸ ya)
  have xa : x ∉ a.val := fun xa =>
    aNe (Subtype.ext (common_vertex_unique (cover_separates ac) aA ra xa xr))
  have aHeight : height P r (corner a) = 6 := by
    have rad := height_of_radius P r ya
    have lower := lower_incident_center P r aNe
    simp [phase,yW,yh] at rad
    omega
  have yl : level P r y = 0 := by unfold level; omega
  obtain ⟨z,zy,yEnd,zEnd,ends⟩ : ∃ z, z ∈ G.neighbors y ∧
      atVertex y e ∧ atVertex z e ∧
      ((src G e = y ∧ dst G e = z) ∨ (src G e = z ∧ dst G e = y)) := by
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    rcases ye with src|dst
    · exact ⟨dst G e,src ▸ adj,.inl src,.inr rfl,.inl ⟨src,rfl⟩⟩
    · exact ⟨src G e,dst ▸ G.symmetric _ _ adj,.inr dst,.inl rfl,.inr ⟨rfl,dst⟩⟩
  have za : z ∈ a.val := by
    obtain ⟨as',ad'⟩ := side_contains (show a ∈ sides e by rw [es]; simp)
    exact zEnd.elim (fun eq => eq ▸ as') (fun eq => eq ▸ ad')
  have zx : z ≠ x := fun e => xa (e ▸ za)
  have zb : P.part z = false := by simp [P.cross _ _ zy,yW]
  have zr : z ∉ r.val := fun zr => zx (exterior_white_unique_black P r sq sep zr xr yr zy
    (G.symmetric _ _ xy) zb xb)
  have otherH := centroid_gap r (G.symmetric _ _ zy) zb
  have zl : level P r z = 1 := by
    have above : height P r (center z) ≠ 2 := fun eq => zr (first_black zb eq)
    unfold level
    omega
  have pos : 0 < load P (layerPotential P r 1) e := by
    rw [layer_load]
    rcases ends with ⟨es,ed⟩|⟨es,ed⟩ <;> simp [es,ed,yl,zl]
  obtain ⟨ta,hb⟩ := main_oriented_edge Q step es (main_class_A_iff.mpr aA)
    (by simpa using main_class_B part bB)
  exact ⟨y,a,b,c,e,xy,yr,yW,aA,bB,cC,ya,yb,yc,xb',xc,ta,hb,pos⟩

/-- At any other root white, its B-to-C base is also selected
and remains in the augmented support. -/
private theorem white_root_base
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (step : ∀ e, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {w : Fin n} (wr : w ∈ r.val) (white : P.part w = true)
    {b c : Face G} (bB : b.val ∈ B) (cC : c.val ∈ C) (wb : w ∈ b.val) (wc : w ∈ c.val) :
    ∃ e : Edge G, tail Q e = b ∧ head Q e = c ∧ 0 < load P (layerPotential P r 1) e := by
  obtain ⟨z,adj,zr⟩ := exterior_neighbor r wr
  let e := undirected (dartOf G adj)
  have wE := (dart_incident (dartOf G adj)).1
  have levels := anchor_base white wr adj zr
  have hit : selected P r e := by
    have ends : e.val.val = edge w z := edge_pair (dartOf G adj)
    unfold selected src dst
    change level P r e.val.val.1 ≠ level P r e.val.val.2
    rw [ends]
    unfold edge
    split <;> simp <;> omega
  obtain ⟨c',_,_,et,eh,pos,_,c'C,wc'⟩ := root_cap_at_with_centroid P Q r part ac bc cc step ra bB wr wb wE hit
  have eq : c' = c := Subtype.ext (common_vertex_unique (cover_separates cc) c'C cC wc' wc)
  exact ⟨e,et,eq ▸ eh,pos⟩

/-- If the entire original upper side lies beyond a first-layer cut,
the near shore has an extra white centroid. Each of its black
centroids can be paired injectively to an actual white, leaving the
white in the rooted cap unused. -/
theorem PureIntegerCapped.first_shore_charge_pos
    {t : Face G} {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ x, ¬Critical P r (center x))
    {s : Face G → Bool} (closed : p.path.Closed s) (root : s r = false)
    (higher : ∀ q, 6 < height P r (corner q) → s q = true) :
    0 < charge P s false := by
  classical
  let Q := d.orientation
  let zero : Fin (d.top+1) := ⟨0,p.path.positive⟩
  let B₀ := head Q (p.path.removed zero)
  let C₀ := p.startC
  have portA (i : Fin (d.top+1)) : (tail Q (p.path.removed i)).val ∈ A := by
    rw [p.sameRemoved]
    exact (d.route.port i).1
  have b₀B : B₀.val ∈ B := by
    dsimp [B₀]
    rw [p.sameRemoved]
    exact (d.route.port zero).2.1
  have c₀C : C₀.val ∈ C := by
    obtain ⟨e,_,et,eh⟩ := p.start_base
    have step := d.cyclic e
    change tail d.orientation e = B₀ at et
    change head d.orientation e = C₀ at eh
    rw [et,eh,main_class_B part b₀B] at step
    exact (main_class_C_iff part).mp (by simpa using step)
  obtain ⟨w₀,w₀r,w₀b,w₀c,w₀W⟩ := p.startWhite
  have tied := p.root_tied s closed
  have nearB : s B₀ = false := tied.1.symm.trans root
  have nearC : s C₀ = false := tied.2.symm.trans root
  have w₀Near : Strict s false w₀ := by
    intro g wg
    rcases three_at part ac bc cc ra b₀B c₀C w₀r w₀b w₀c wg with rfl|rfl|rfl
    · exact root
    · exact nearB
    · exact nearC
  have flatFalse := pure_integer_no_flat_black_first P r part ac bc cc qa qb qc ra sq sep saddle none
  have blackNearRoot {x : Fin n} (black : P.part x = false) (xs : Strict s false x) : x ∈ r.val := by
    apply Classical.byContradiction
    intro outside
    have flat (g : Face G) (xg : x ∈ g.val) : height P r (corner g) = 6*1 := by
      have gr : g ≠ r := fun e => outside (e ▸ xg)
      have mod := height_mod P r (corner g)
      simp [phase] at mod
      obtain ⟨_,_,low⟩ := lower_incident_center P r gr
      have high : ¬6 < height P r (corner g) := fun h =>
        Bool.false_ne_true ((xs g xg).symm.trans (higher g h))
      omega
    have mem := (mem_flatBlackTriangles P r).mpr ⟨black,flat⟩
    rw [flatFalse] at mem
    simp at mem
  have aboveFirst := pure_integer_saddle_after_first P r part ac bc cc qa qb qc ra sq sep none saddle
  have hm := height_mod P r (corner t)
  simp [phase] at hm
  have first_section {e : Edge G} (pos : 0 < load P (layerPotential P r 1) e) :
      0 < load P (integerSection d.f 1) e := by
    have side := main_tail_side Q e
    have gh := positive_arc_layer P r 1 pos _ side
    have fixed (z) (zg : z ∈ (tail Q e).val) : d.f z = initial P r z := d.fixed z
      (by have := integral_corner_rim_level_le P r gh zg; omega)
    rwa [integer_section_unchanged P r fixed side]
  have removed_first {e : Edge G} (pos : 0 < load P (integerSection d.f 1) e)
      {i : Fin (d.top+1)} (eq : e = p.path.removed i) : i = zero := by
    have hi : 0 < load P (integerSection d.f (i.val+1)) e := by
      rw [eq,p.sameRemoved]
      exact (d.route.port i).2.2
    have same := integer_section_levels P d.binary hi pos
    exact Fin.ext (by change i.val = 0; omega)
  have keepBase {e : Edge G} (pos : 0 < load P (layerPotential P r 1) e)
      (bB : (tail Q e).val ∈ B) : e ∈ p.path.edgeSet :=
    p.path.edgeSet_kept (integer_section_retains P d.binary (first_section pos))
      (fun j eq => main_A_not_B part (portA j) (eq ▸ bB))
  have nearOfBack {e : Edge G} (mem : e ∈ p.path.edgeSet)
      (h : s (head Q e) = false) : s (tail Q e) = false :=
    Bool.eq_false_iff.mpr (fun ht => Bool.false_ne_true (h.symm.trans (closed e mem ht)))
  let Black := (Finset.univ : Finset (Fin n)).filter (fun x => Strict s false x ∧ P.part x = false)
  let White := (Finset.univ : Finset (Fin n)).filter (fun x => Strict s false x ∧ P.part x = true)
  have assigned (x : ↥Black) : ∃ w, w ∈ White ∧ w ≠ w₀ ∧
      ((w ∉ r.val ∧ w ∈ G.neighbors x.val) ∨ (w ∈ r.val ∧ x.val ∈ B₀.val)) := by
    obtain ⟨_,xs,xb⟩ := Finset.mem_filter.mp x.property
    have xr := blackNearRoot xb xs
    obtain ⟨y,a,b,c,e,xy,yr,yW,aA,bB,cC,ya,yb,yc,xb',xc,te,he,pos⟩ :=
      black_root_external_port P Q r part ac bc cc ra sq sep d.cyclic xr xb
    by_cases drop : ∃ i, e = p.path.removed i
    · obtain ⟨i,ei⟩ := drop
      have iz := removed_first (first_section pos) ei
      have eqB : b = B₀ :=
        he.symm.trans (congrArg (head Q) (ei.trans (congrArg p.path.removed iz)))
      have xB₀ : x.val ∈ B₀.val := eqB ▸ xb'
      have cr : c ≠ r := fun eq => (main_C_not_AB part cC).1 (eq.symm ▸ ra)
      obtain ⟨w,tc,tr⟩ := common_edge_at_vertex (List.mem_toFinset.mp c.property)
        (List.mem_toFinset.mp r.property) xc xr
      have wc := (touch_ends tc).2
      have wr := (touch_ends tr).2
      have wW : P.part w = true := by
        simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp r.property) tr),xb]
      have different : w ≠ w₀ := by
        intro eq
        have sameC : c = C₀ := Subtype.ext (common_vertex_unique (cover_separates cc) cC c₀C wc (eq.symm ▸ w₀c))
        have sub : starFaces (G := G) x.val ⊆ starFaces w₀ := by
          intro g gx
          have xg := (Finset.mem_filter.mp gx).2
          have hit : w₀ ∈ g.val := by
            rcases three_at part ac bc cc ra b₀B cC xr xB₀ xc xg with rfl|rfl|rfl
            · exact w₀r
            · exact w₀b
            · exact sameC.symm ▸ w₀c
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
        have bad := starFaces_unique sub
        rw [bad,w₀W] at xb
        contradiction
      obtain ⟨b',b'B,wb'⟩ := face_at part (fun f h => by simp [h]) bc w
      obtain ⟨base,bt,bh,bpos⟩ := white_root_base P Q r part ac bc cc ra d.cyclic wr wW b'B cC wb' wc
      have baseKept := keepBase bpos (bt.symm ▸ b'B)
      have sc := xs c xc
      have sb' : s b' = false := bt ▸ nearOfBack baseKept (bh.symm ▸ sc)
      have pure : Strict s false w := by
        intro g wg
        rcases three_at part ac bc cc ra b'B cC wr wb' wc wg with rfl|rfl|rfl
        · exact root
        · exact sb'
        · exact sc
      exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pure,wW⟩,different,.inr ⟨wr,xB₀⟩⟩
    · have kept := p.path.edgeSet_kept (integer_section_retains P d.binary (first_section pos))
        (fun i e => drop ⟨i,e⟩)
      have sb := xs b xb'
      have sa : s a = false := te ▸ nearOfBack kept (he.symm ▸ sb)
      have pure : Strict s false y := by
        intro g yg
        rcases three_at part ac bc cc aA bB cC ya yb yc yg with rfl|rfl|rfl
        · exact sa
        · exact sb
        · exact xs _ xc
      exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pure,yW⟩,
        fun eq => yr (eq.symm ▸ w₀r),.inl ⟨yr,xy⟩⟩
  let f (x : ↥Black) := (assigned x).choose
  have inj : Function.Injective f := by
    intro x x' equal
    have data : (f x ∉ r.val ∧ f x ∈ G.neighbors x.val) ∨ (f x ∈ r.val ∧ x.val ∈ B₀.val) :=
      (assigned x).choose_spec.2.2
    have data' : (f x ∉ r.val ∧ f x ∈ G.neighbors x'.val) ∨ (f x ∈ r.val ∧ x'.val ∈ B₀.val) := by
      rw [equal]
      exact (assigned x').choose_spec.2.2
    obtain ⟨_,xs,xb⟩ := Finset.mem_filter.mp x.property
    obtain ⟨_,xs',xb'⟩ := Finset.mem_filter.mp x'.property
    have xr := blackNearRoot xb xs
    have xr' := blackNearRoot xb' xs'
    apply Subtype.ext
    rcases data with ⟨out,adj⟩|⟨in',xB⟩ <;>
      rcases data' with ⟨out',adj'⟩|⟨in'',x'B⟩
    · exact exterior_white_unique_black P r sq sep xr xr' out (G.symmetric _ _ adj) (G.symmetric _ _ adj') xb xb'
    · exact (out in'').elim
    · exact (out' in').elim
    · apply Classical.byContradiction
      intro apart
      have rb : r ≠ B₀ := fun eq => main_A_not_B part ra (eq.symm ▸ b₀B)
      have touch := (Disk.two_common_touch rb apart xr xB xr' x'B).1
      have colors := P.cross _ _ (touch_adj (List.mem_toFinset.mp r.property) touch)
      simp [xb,xb'] at colors
  have smaller : Black.card ≤ (White.erase w₀).card := by
    let w (x : ↥Black) : ↥(White.erase w₀) :=
      ⟨f x,Finset.mem_erase.mpr ⟨(assigned x).choose_spec.2.1,(assigned x).choose_spec.1⟩⟩
    have injective : Function.Injective w := fun x x' eq => inj (congrArg Subtype.val eq)
    have le := Fintype.card_le_of_injective w injective
    simpa only [Fintype.card_coe] using le
  have there : w₀ ∈ White := Finset.mem_filter.mpr ⟨Finset.mem_univ _,w₀Near,w₀W⟩
  have less : Black.card < White.card := smaller.trans_lt (Finset.card_erase_lt_of_mem there)
  have value : charge P s false = (White.card : ℤ) - Black.card := by
    unfold charge
    rw [Finset.card_filter,Finset.card_filter]
    push_cast
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases small : Strict s false x <;> cases col : P.part x <;> simp [small,col]
  rw [value]
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.black_root_external_port
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.first_shore_charge_pos
