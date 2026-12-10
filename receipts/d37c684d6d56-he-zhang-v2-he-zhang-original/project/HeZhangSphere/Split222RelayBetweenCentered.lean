import HeZhangSphere.Split222RelayBetween
import HeZhangSphere.Branch222WedgeCorners
import HeZhangSphere.ShortBoundary

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330 Branch600
open scoped Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem centered_first_third {u w : Fin n} {p : Face G}
    (port : MixedPort P r u p w) {e : Edge G} (eu : atVertex u e) (old : selected P r e) :
    ∃ q : Face G, Third P r q u ∧ height P r (corner q) = 6*oldEdgeLayer P r e := by
  cases port with
  | third L _ _ _ one _ _ _ _ =>
    have height' := selected_at_height P r old (g := left G e) (by simp [sides])
    have diff := one.flat (left G e) (endpoints_on_face eu (by simp [sides]))
    exact ⟨_,one,diff.symm.trans height'⟩
  | twoThirds two _ _ _ _ _ _ _ =>
    exact (two_thirds_center_unselected P r two eu old).elim

private theorem equal_third_corner_unique {q : Face G} {u v : Fin n}
    (hu : Third P r q u) (hv : Third P r q v) : u = v := by
  obtain ⟨_,z,_,_,low,_⟩ := third_terminal P r hu
  obtain ⟨a,b,ab,ta,tb⟩ := two_neighbors (List.mem_toFinset.mp q.property) low.1
  have black {x : Fin n} (tx : Touch q.val z x) : P.part x = false := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) tx),low.2.1]
  have farU : ¬Touch q.val z u := fun t => Nat.lt_asymm low.2.2.1 (hu.rise _ t.symm)
  have farV : ¬Touch q.val z v := fun t => Nat.lt_asymm low.2.2.1 (hv.rise _ t.symm)
  by_contra ne
  have nd : [a,b,u,v].Nodup := by
    simp [ab,ne,show a ≠ u from fun h => farU (h ▸ ta),show b ≠ u from fun h => farU (h ▸ tb),
      show a ≠ v from fun h => farV (h ▸ ta),show b ≠ v from fun h => farV (h ▸ tb)]
  have count := packing_length [a,b,u,v] (q.val.filter (fun x => !P.part x)) nd
    (by simp [(touch_ends ta).2,(touch_ends tb).2,black ta,black tb,hu.black,hv.black,hu.incident,hv.incident])
  have whites := face_whites P q
  have eq := (List.filter_append_perm P.part q.val).length_eq
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  simp only [List.length_cons,List.length_nil,List.length_append] at count eq
  omega

private theorem centered_cut_threshold {k : ℕ} :
    BoundaryAt (fun q : Face G => decide (6*k < height P r (corner q))) (level P r) k := by
  intro e cross
  have bounds {q : Face G} {x : Fin n} (xq : x ∈ q.val) :
      (6*k < height P r (corner q) → k ≤ level P r x) ∧
        (height P r (corner q) ≤ 6*k → level P r x ≤ k) := by
    have rad := height_of_radius P r xq
    have qm := height_mod P r (corner q)
    simp only [phase] at qm
    unfold level
    cases c : P.part x <;> simp [phase,c] at rad <;> constructor <;> omega
  obtain ⟨l₁,l₂⟩ := side_contains (show left G e ∈ sides e by simp [sides])
  obtain ⟨r₁,r₂⟩ := side_contains (show right G e ∈ sides e by simp [sides])
  by_cases l : 6*k < height P r (corner (left G e)) <;>
    by_cases d : 6*k < height P r (corner (right G e))
  · exact (cross (by simp [l,d])).elim
  · exact ⟨le_antisymm ((bounds r₁).2 (by omega)) ((bounds l₁).1 l),
      le_antisymm ((bounds r₂).2 (by omega)) ((bounds l₂).1 l)⟩
  · exact ⟨le_antisymm ((bounds l₁).2 (by omega)) ((bounds r₁).1 d),
      le_antisymm ((bounds l₂).2 (by omega)) ((bounds r₂).1 d)⟩
  · exact (cross (by simp [l,d])).elim

private theorem arm_corner_height {base j q b} (a : Arm P r base j q b) :
    height P r (corner q) = 6*j := by
  induction a with
  | start => exact root_height P r
  | step _ step _ ih => rw [step.unitRise,ih]; omega

/-- Two distinct third saddles on the same integer band exhaust both
black rays from the square. No original fan reaches that band. -/
theorem relay_pair_of_third_stops_no_fan
    {u v : Fin n} {q z : Face G} {k : ℕ} (uv : u ≠ v) (sq : r.val.length = 4)
    (one : Third P r q u) (two : Third P r z v)
    (qh : height P r (corner q) = 6*k) (zh : height P r (corner z) = 6*k)
    {g : Face G} {x : Fin n} (high : 6*k ≤ height P r (corner g)) : ¬Fan P r g x := by
  obtain ⟨a,_,ar,ab,_,j,p,b,arm,arr,_⟩ := third_terminal P r one
  obtain ⟨d,_,dr,db,_,l,t,y,ray,arr',_⟩ := third_terminal P r two
  let stop := Stop.third arr one
  let stop' := Stop.third arr' two
  have ad : a ≠ d := by
    intro eq
    have su : StopsAt P r a (center u) := ⟨j,p,b,arm,stop⟩
    have sv : StopsAt P r a (center v) := ⟨l,t,y,eq.symm ▸ ray,stop'⟩
    exact uv (Site.center.inj (single_stop P r su sv))
  have jlt : j < k := by linarith [arr.unitRise,arm_corner_height P r arm]
  have llt : l < k := by linarith [arr'.unitRise,arm_corner_height P r ray]
  intro fan
  have hmod := height_mod P r (corner g)
  simp only [phase] at hmod
  let i := height P r (corner g)/6
  have hg : height P r (corner g) = 6*i := by dsimp [i]; omega
  have ki : k ≤ i := by omega
  obtain ⟨base,m,other,hm⟩ := every_fan_on_arm P r fan
  have mi : m = i := by linarith [arm_corner_height P r other]
  subst m
  have membership : base = a ∨ base = d := by
    by_contra! distinct
    have root := other.base_fan P r
    have pack : [a,d,base].Nodup := by simp [ad,distinct.1.symm,distinct.2.symm]
    have count := packing_length [a,d,base] (r.val.filter (fun z => !P.part z)) pack
      (by simp [ar,ab,dr,db,root.1,root.2.1])
    have whites := face_whites P r
    have sum := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_cons,List.length_nil,List.length_append] at count sum
    omega
  rcases membership with eq|eq
  · have ar' : Arm P r a i g x := eq ▸ other
    have := stopped_arm_max_index P r arm stop ar'
    omega
  · have dr' : Arm P r d i g x := eq ▸ other
    have := stopped_arm_max_index P r ray stop' dr'
    omega

set_option maxHeartbeats 650000 in
/-- The only vertices below the first cut layer that can be strict on the
nonroot shore are the two terminal white wedges of the same-band saddles.
Both are actual old ears. Any surviving one has its actual mate exactly
in the first cut layer. -/
theorem relay_center_pair_low_ears
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (sq : r.val.length = 4)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v)))
    {e d : Edge G} (eu : atVertex u e) (dv : atVertex v d)
    (eo : selected P r e) (do' : selected P r d)
    (ek : oldEdgeLayer P r e = bond.firstLayer) (dk : oldEdgeLayer P r d = bond.firstLayer) :
    ∃ (q z : Face G) (a b : Fin n), Third P r q u ∧ Third P r z v ∧
      LowWedge P r q a ∧ LowWedge P r z b ∧ a ≠ b ∧
      height P r (corner q) = 6*bond.firstLayer ∧ height P r (corner z) = 6*bond.firstLayer ∧
      (∀ x, Strict bond.shore (!bond.shore r) x → level P r x < bond.firstLayer →
        (x = a ∨ x = b) ∧ level P r (bond.matching.mate x) = bond.firstLayer) := by
  classical
  obtain ⟨q,uq,qh⟩ := centered_first_third P r first.port eu eo
  obtain ⟨z,vz,zh⟩ := centered_first_third P r second.port dv do'
  rw [ek] at qh
  rw [dk] at zh
  obtain ⟨_,a,_,_,wa,_⟩ := third_terminal P r uq
  obtain ⟨_,b,_,_,wb,_⟩ := third_terminal P r vz
  obtain ⟨c,proper⟩ := face_three_color G
  have ne : a ≠ b := by
    intro eq
    have qz := around_distinct G c proper wa.1 (eq.symm ▸ wb.1)
      ((wedge_color P r c proper wa).trans (wedge_color P r c proper wb).symm)
    exact uv (equal_third_corner_unique P r uq (qz.symm ▸ vz))
  let k := bond.firstLayer-1
  let S (f : Face G) := decide (6*k < height P r (corner f))
  let W := lowWhites P r S k
  have sr : S r = false := by simp [S,root_height]
  have card : W.card ≤ 2 := lowWhites_card P r sq (centered_cut_threshold P r)
  have pos : 0 < bond.firstLayer := by
    unfold selected at eo
    unfold oldEdgeLayer at ek
    omega
  have mem {x : Fin n} (wh : P.part x = true) (lh : level P r x = k)
      (corners : ∀ f : Face G, x ∈ f.val → height P r (corner f) = 6*bond.firstLayer) :
      x ∈ W := by
    dsimp [W,lowWhites,plateauWhites]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,wh,lh,?_⟩
    intro f xf
    rw [sr]
    simp [S,corners f xf,show 6*k < 6*bond.firstLayer by dsimp [k]; omega]
  have wedge_mem {g : Face G} {x : Fin n} (wedge : LowWedge P r g x)
      (gh : height P r (corner g) = 6*bond.firstLayer) : x ∈ W := by
    have rad := height_of_radius P r wedge.1
    have low := wedge.2.2.1
    simp [phase,wedge.2.1,gh] at rad low
    apply mem wedge.2.1 (by unfold level; dsimp [k]; omega)
    exact fun f xf => (wedge_level_corners P r wedge xf).trans gh
  have all : W = {a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact wedge_mem wa qh
      · exact wedge_mem wb zh
    · rw [Finset.card_pair ne]
      exact card
  refine ⟨q,z,a,b,uq,vz,wa,wb,ne,qh,zh,?_⟩
  intro x pure below
  have le := (bond.first_layer_matched_root_side P r).2.1 x pure
  have lev : level P r x = k := by dsimp [k]; omega
  obtain ⟨white,mate,_,_,_,_,_,_,_⟩ := bond.first_layer_strict_vertex_fan P r lev pure
  have corners (f : Face G) (xf : x ∈ f.val) : height P r (corner f) = 6*bond.firstLayer := by
    have rad := height_of_radius P r xf
    have fm := height_mod P r (corner f)
    simp [phase,white] at rad fm
    have above : ¬height P r (corner f) ≤ 6*k := by
      intro lo
      have eq := ((bond.first_layer_matched_root_side P r).1 f lo).symm.trans (pure f xf)
      cases bond.shore r <;> simp at eq
    unfold level at lev
    dsimp [k] at lev above
    omega
  have xin := mem white lev corners
  rw [all] at xin
  simpa only [Finset.mem_insert,Finset.mem_singleton] using And.intro xin mate

/-- With both rays stopped, a white vertex on the first layer still
touches that layer. In particular a strict nonroot white match leaving
the old upper disk requires a nonroot face on the first layer itself. -/
theorem relay_center_pair_white_on_first_ring
    {u v : Fin n} {q z : Face G} {k : ℕ} (uv : u ≠ v) (sq : r.val.length = 4)
    (one : Third P r q u) (two : Third P r z v)
    (qh : height P r (corner q) = 6*k) (zh : height P r (corner z) = 6*k)
    {x : Fin n} (white : P.part x = true) (atK : level P r x = k) :
    ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k := by
  have xm := height_mod P r (center x)
  simp [phase,white] at xm
  have hx : height P r (center x) = 6*k+4 := by unfold level at atK; omega
  by_contra! no
  have high (g : Face G) (xg : x ∈ g.val) : height P r (corner g) = 6*k+6 := by
    have rad := height_of_radius P r xg
    have gm := height_mod P r (corner g)
    have ne := no g xg
    simp [phase,white,hx] at rad gm
    omega
  obtain ⟨g,b,fan,gh,_,_⟩ := fan_of_low_white P r white hx high
  exact relay_pair_of_third_stops_no_fan P r uv sq one two qh zh gh.ge fan

private theorem centered_cross_to_named_sides {s : Face G → Bool} {e : Edge G}
    {q z : Face G} (sides' : sides e = {q,z}) (neq : s q ≠ s z) :
    s (left G e) ≠ s (right G e) := by
  intro eq
  have qmem : q ∈ sides e := by simp [sides']
  have zmem : z ∈ sides e := by simp [sides']
  simp only [sides,Finset.mem_insert,Finset.mem_singleton] at qmem zmem
  rcases qmem with rfl|rfl <;> rcases zmem with rfl|rfl
  · exact neq rfl
  · exact neq eq
  · exact neq eq.symm
  · exact neq rfl

/-- A ranked outer relay prefix stays on the root shore through the first
ring if its first-ring old edges do not cross. This can be applied to the
terminal slots of the actual outer walks when those slots are recorded. -/
theorem relay_center_pair_source_prefix
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca ds : List (Edge G)}
    {floor : ℕ} (bond : RelayBond P r A B C F ab bt ca floor)
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e +
      toggle P r bt e + toggle P r ca e)
    {c : Face G → ZMod 3} {j : ZMod 3} (j0 : (0 : ZMod 3) ≠ j)
    {p : Face G} {vs : List (Face G)} (walk : RelayWalk P r c 0 j r p vs ds)
    (slots : vs.map (relayRank P r c j) = List.range' 1 (ds.length+1))
    (on : ∀ e ∈ ds, e ∈ ab ∨ e ∈ bt ∨ e ∈ ca)
    (firstNoCross : ∀ e ∈ ds, selected P r e → oldEdgeLayer P r e = bond.firstLayer →
      bond.shore (left G e) = bond.shore (right G e))
    {i : ℕ} (within : i ≤ 2*bond.firstLayer) {g : Face G} (atG : vs[i]? = some g) :
    bond.shore g = bond.shore r := by
  have len : vs.length = ds.length+1 := by simpa using congrArg List.length slots
  induction i generalizing g with
  | zero =>
    have head : vs[0]? = some r := by cases walk <;> rfl
    exact congrArg bond.shore (Option.some.inj (atG.symm.trans head))
  | succ i ih =>
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atG
    have il : i < ds.length := by omega
    let e := ds[i]
    have eslot : ds[i]? = some e := List.getElem?_eq_getElem il
    obtain ⟨a,b,ha,hb,endpoints,tag⟩ := source_edge_slot P r j0 walk slots eslot
    have eq : g = b := Option.some.inj (atG.symm.trans hb)
    have before := ih (by omega) ha
    have agree : bond.shore a = bond.shore b := by
      by_contra contra
      have cross := centered_cross_to_named_sides endpoints contra
      have mem : e ∈ ds := List.getElem_mem il
      rcases tag with ⟨new,_⟩|⟨old,_,band⟩
      · exact new ((relay_crossing P loads bond.flat e cross).mpr (on e mem))
      · have ge := bond.first e cross old
        change oldEdgeLayer P r e = (i+1)/2 at band
        exact cross (firstNoCross e mem old (by omega))
    exact (congrArg bond.shore eq).trans (agree.symm.trans before)

/-- In the two-centered alternative every outer-walk face through the
first ring has the root label, provided the outer walk carries its original
ranks. The first old crossings belong exclusively to the BC color pair. -/
theorem relay_center_pair_ranked_outer_shore
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca ds : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e +
      toggle P r bt e + toggle P r ca e)
    {c : Face G → ZMod 3} (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (r0 : c r = 0) {j : ZMod 3} (j0 : (0 : ZMod 3) ≠ j)
    {p t : Face G} {u v w : Fin n} (first : MixedPort P r u p w) (second : MixedPort P r v t w)
    {e d : Edge G} (eu : atVertex u e) (dv : atVertex v d)
    (pair : ∀ a : Edge G, bond.shore (left G a) ≠ bond.shore (right G a) →
      selected P r a → oldEdgeLayer P r a = bond.firstLayer → a = e ∨ a = d)
    {q : Face G} {vs : List (Face G)} (walk : RelayWalk P r c 0 j r q vs ds)
    (slots : vs.map (relayRank P r c j) = List.range' 1 (ds.length+1))
    (on : ∀ a ∈ ds, a ∈ ab ∨ a ∈ bt ∨ a ∈ ca)
    {i : ℕ} (within : i ≤ 2*bond.firstLayer) {g : Face G} (atG : vs[i]? = some g) :
    bond.shore g = bond.shore r := by
  apply relay_center_pair_source_prefix P r bond loads j0 walk slots on ?_ within atG
  intro a mem old band
  by_contra cross
  obtain ⟨f,hf,color⟩ := (walk.edge_colors P r mem).1
  have root : c f = c r := color.trans r0.symm
  rcases pair a cross old band with rfl|rfl
  · exact mixed_center_selected_nonroot P r first c proper eu old f hf root
  · exact mixed_center_selected_nonroot P r second c proper dv old f hf root

/-- Strict nonroot black vertices lying above the specified old ring. -/
noncomputable def relayCenteredUpperBlacks (s : Face G → Bool) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => P.part x = false ∧ k < level P r x ∧ Strict s (!s r) x)

/-- Strict white neighbors eligible to match those upper black vertices
once both source rays have stopped. -/
noncomputable def relayCenteredUpperWhiteNeighbors (s : Face G → Bool) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun y =>
    P.part y = true ∧ Strict s (!s r) y ∧
    (k < level P r y ∨ ∃ g : Face G, y ∈ g.val ∧ height P r (corner g) = 6*k ∧ s g = !s r) ∧
    ∃ x ∈ relayCenteredUpperBlacks P r s k, y ∈ G.neighbors x)

/-- The remaining matching obstruction can be stated as a finite
neighborhood inequality. Strict nonroot black vertices above the first
ring require distinct strict white mates either above the ring or incident
to a nonroot face of the ring. This bound uses the actual matching. -/
theorem relay_center_pair_upper_mate_bound
    {u v : Fin n} {q z : Face G} {k : ℕ} (uv : u ≠ v) (sq : r.val.length = 4)
    (one : Third P r q u) (two : Third P r z v)
    (qh : height P r (corner q) = 6*k) (zh : height P r (corner z) = 6*k)
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) :
    (relayCenteredUpperBlacks P r bond.shore k).card ≤
      (relayCenteredUpperWhiteNeighbors P r bond.shore k).card := by
  classical
  let s := bond.shore
  let X := relayCenteredUpperBlacks P r s k
  let Y := relayCenteredUpperWhiteNeighbors P r s k
  change X.card ≤ Y.card
  let M := bond.matching
  let E : Fin n ↪ Fin n := ⟨M.mate,fun x y h => by simpa only [M.invol] using congrArg M.mate h⟩
  have inc : X.map E ⊆ Y := by
    intro y hy
    obtain ⟨x,xin,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨_,black,levelX,pureX⟩ := Finset.mem_filter.mp xin
    have adj := M.adjacent x
    have white : P.part (M.mate x) = true := by simp [P.cross _ _ adj,black]
    have pure : Strict s (!s r) (M.mate x) := bond.paired _ _ pureX
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,white,pure,?_,x,xin,adj⟩
    change k < level P r (M.mate x) ∨ ∃ g : Face G,
      M.mate x ∈ g.val ∧ height P r (corner g) = 6*k ∧ s g = !s r
    by_cases hi : k < level P r (M.mate x)
    · exact .inl hi
    · have step := level_step r adj black
      have eq : level P r (M.mate x) = k := by omega
      obtain ⟨g,yg,gh⟩ := relay_center_pair_white_on_first_ring P r uv sq one two qh zh white eq
      exact .inr ⟨g,yg,gh,pure g yg⟩
  simpa only [Finset.card_map] using Finset.card_le_card inc

/-- A strict deficit in the available upper white neighbors excludes the
centered same-band branch. The missing geometric inequality is the strict
inequality used as `deficit`, evaluated on the actual first ring. -/
theorem relay_center_pair_false_of_upper_deficit
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (sq : r.val.length = 4)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v)))
    {e d : Edge G} (eu : atVertex u e) (dv : atVertex v d)
    (eo : selected P r e) (do' : selected P r d)
    (ek : oldEdgeLayer P r e = bond.firstLayer) (dk : oldEdgeLayer P r d = bond.firstLayer)
    (deficit : (relayCenteredUpperWhiteNeighbors P r bond.shore bond.firstLayer).card <
      (relayCenteredUpperBlacks P r bond.shore bond.firstLayer).card) : False := by
  obtain ⟨q,one,qh⟩ := centered_first_third P r first.port eu eo
  obtain ⟨z,two,zh⟩ := centered_first_third P r second.port dv do'
  rw [ek] at qh
  rw [dk] at zh
  exact (not_lt_of_ge (relay_center_pair_upper_mate_bound P r uv sq one two qh zh bond)) deficit

#print axioms relay_pair_of_third_stops_no_fan
#print axioms relay_center_pair_low_ears
#print axioms relay_center_pair_white_on_first_ring
#print axioms relay_center_pair_upper_mate_bound
#print axioms relay_center_pair_source_prefix
#print axioms relay_center_pair_ranked_outer_shore
#print axioms relay_center_pair_false_of_upper_deficit
end HeZhang.FacialMap.Sphere.Branch222
