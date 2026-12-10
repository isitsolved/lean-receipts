import HeZhangSphere.Branch222FractionalCutTipValue
import HeZhangSphere.Branch222FractionalCutRays
import HeZhangSphere.PatchContact
import HeZhangSphere.Branch222FractionalCutLowTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem at_edge_value {x : Fin n} {e : Edge G} (here : atVertex x e) :
    ∃ y ∈ G.neighbors x, atVertex y e ∧ ∀ f : Fin n → ℚ,
      load P f e = if P.part x then f y - f x else f x - f y := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  rcases here with h|h
  · rw [←h]
    exact ⟨_,adj,Or.inr rfl,fun _ => rfl⟩
  · rw [←h]
    refine ⟨_,G.symmetric _ _ adj,Or.inl rfl,fun f => ?_⟩
    have flip := P.cross _ _ adj
    change P.part (dst G e) = !P.part (src G e) at flip
    cases co : P.part (src G e) <;> simp [load,co,flip]

private theorem dart_rim_data {q : Face G} {x y : Fin n} (t : Touch q.val x y) :
    let e := undirected (dartOf G (touch_adj (List.mem_toFinset.mp q.property) t))
    q ∈ sides e ∧ ((src G e = x ∧ dst G e = y) ∨ (src G e = y ∧ dst G e = x)) := by
  let d := dartOf G (touch_adj (List.mem_toFinset.mp q.property) t)
  let e := undirected d
  have on : q ∈ sides e := by
    change q ∈ sides (undirected d)
    rw [dart_sides]
    rcases t with mid|mid
    · simp [(faceOf_eq G (d := d)).mpr mid]
    · simp [(faceOf_eq G (d := reverseDart G d)).mpr mid]
  refine ⟨on,?_⟩
  unfold src dst
  rw [show e.val.val = edge x y from edge_pair d]
  unfold edge
  split <;> simp

/-- On an actual continuing ray, a half repair changes the potential by
one across the two opposite tips once its two exact rim edges are isolated.
This applies before any global charge calculation. -/
theorem actual_fan_tip_value {f : Fin n → ℚ} (bin : Binary P f) {q : Face G} {b z : Fin n}
    (fan : Fan P r q b) (low : LowWedge P r q z) {old new : Edge G}
    (oldAt : atVertex z old) (newAt : atVertex b new) (newOn : q ∈ sides new)
    (newPos : load P f new = 1)
    (others : ∀ e : Edge G, q ∈ sides e → e ≠ old → e ≠ new → load P f e = load P (initial P r) e) :
    f b = f z+1 := by
  have qFace := List.mem_toFinset.mp q.property
  have wb : b ≠ z := fun e => by have h := fan.1; simp [e,low.2.1] at h
  have noZ (t : Touch q.val b z) : False :=
    Nat.lt_asymm low.2.2.1 (fan_neighbor_high P r fan low.1 (touch_adj qFace t))
  have flatOthers (e : Edge G) (on : q ∈ sides e) (xz : src G e ≠ z) (yz : dst G e ≠ z)
      (xb : src G e ≠ b) (yb : dst G e ≠ b) : load P f e = 0 := by
    obtain ⟨xq,yq⟩ := side_contains on
    have eqX := fan_rim_level P r fan low xq xz
    have eqY := fan_rim_level P r fan low yq yz
    have noOld : e ≠ old := by
      rintro rfl
      exact oldAt.elim xz yz
    have noNew : e ≠ new := by
      rintro rfl
      exact newAt.elim xb yb
    rw [others e on noOld noNew]
    unfold initial load
    simp [eqX,eqY]
  have flat (u v : Fin n) (t : Touch q.val u v) (ub : u ≠ b) (vb : v ≠ b) (uz : u ≠ z) (vz : v ≠ z) : f u = f v := by
    let d := undirected (dartOf G (touch_adj qFace t))
    obtain ⟨on,sides'⟩ := dart_rim_data t
    rcases sides' with ⟨l,h⟩|⟨l,h⟩
    · have zero := flatOthers d on (l.symm ▸ uz) (h.symm ▸ vz) (l.symm ▸ ub) (h.symm ▸ vb)
      unfold load at zero
      rw [l,h] at zero
      split at zero <;> linarith
    · have zero := flatOthers d on (l.symm ▸ vz) (h.symm ▸ uz) (l.symm ▸ vb) (h.symm ▸ ub)
      unfold load at zero
      rw [l,h] at zero
      split at zero <;> linarith
  obtain ⟨u,adj,uAt,step⟩ := at_edge_value P newAt
  have uq := endpoints_on_face uAt newOn
  have ut := Disk.facial_induced adj fan.2.1 uq
  have val : f b = f u+1 := by
    rw [step f,fan.1] at newPos
    simp at newPos
    linarith
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors qFace fan.2.1
  obtain ⟨v,tv,vu⟩ : ∃ v, Touch q.val b v ∧ v ≠ u := by
    by_cases e : x = u
    · exact ⟨y,ty,fun h => xy (e.trans h.symm)⟩
    · exact ⟨x,tx,e⟩
  let edgeV := undirected (dartOf G (touch_adj qFace tv))
  obtain ⟨vOn,ends⟩ := dart_rim_data tv
  have vz : v ≠ z := fun e => noZ (e ▸ tv)
  have away : edgeV ≠ old := by
    intro eq
    have hit : atVertex z edgeV := by rwa [eq]
    rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> rcases hit with a|a
    · exact wb (l.symm.trans a)
    · exact vz (r.symm.trans a)
    · exact vz (l.symm.trans a)
    · exact wb (r.symm.trans a)
  have apart : edgeV ≠ new := by
    intro eq
    have hit : atVertex u edgeV := by rwa [eq]
    have ub : u ≠ b := fun e => (G.simple b).2 (e ▸ adj)
    rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> rcases hit with a|a
    · exact ub (a.symm.trans l)
    · exact vu (r.symm.trans a)
    · exact vu (l.symm.trans a)
    · exact ub (a.symm.trans r)
  have zero := others edgeV vOn away apart
  have vq := (touch_ends tv).2
  have vLevel := fan_rim_level P r fan low vq vz
  have bLevel := fan_rim_level P r fan low fan.2.1 wb
  have same : f b = f v := by
    have vw : P.part v = true := by simp [P.cross _ _ (touch_adj qFace tv),fan.1]
    dsimp only [edgeV] at zero
    rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> simp [load,initial,l,r,fan.1,vw,vLevel,bLevel] at zero <;> linarith
  exact half_repair_tip_value P bin q low.1 fan.2.1 low.2.1 fan.1 flat ⟨u,ut,val⟩ ⟨v,tv,same⟩

private theorem old_new_load {f : Fin n → ℚ} (bin : Binary P f) {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {e : Edge G} (en : ¬selected P r e) (on : e ∈ ab) : load P f e = 1 := by
  classical
  have nn (es : List (Edge G)) : 0 ≤ toggle P r es e := by
    by_cases h : e ∈ es <;> simp [toggle,toggleWeight,en,h]
  have eq := loads e
  unfold initial at eq
  rw [height_load,if_neg en] at eq
  have abEq : toggle P r ab e = 1 := by simp [toggle,toggleWeight,en,on]
  rcases bin e with z|u
  · linarith [nn bc,nn ca]
  · exact u

private theorem color_on_walk_edge {c i j x y vs es} {e : Edge G} {q : Face G}
    (w : RelayWalk P r c i j x y vs es) (on : e ∈ es) (inc : q ∈ sides e) : c q = i ∨ c q = j := by
  obtain ⟨l,lt,eq⟩ := List.mem_iff_getElem.mp on
  have here : es[l]? = some e := (List.getElem?_eq_getElem lt).trans (congrArg some eq)
  obtain ⟨a,b,_,_,sides',tag⟩ := w.edge_slot P r here
  rw [sides'] at inc
  simp only [Finset.mem_insert,Finset.mem_singleton] at inc
  rcases inc with rfl|rfl <;> rcases tag with t|t
  · exact .inl t.1
  · exact .inr t.1
  · exact .inr t.2.1
  · exact .inl t.2.1

/-- Consecutive ordinary source withdrawals have values one apart.
The sole change is when the middle relay adds the edge crossing the
second source rhombus. In that event the values coincide. -/
theorem source_gate_step_across_middle {f : Fin n → ℚ} (bin : Binary P f) {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e)) (rootColor : c r = 0)
    {a b : ZMod 3} (ni : (0 : ZMod 3) ≠ a) (nj : (0 : ZMod 3) ≠ b)
    {p t : Face G} {va vb vc : List (Face G)}
    (walkA : RelayWalk P r c 0 a r p va ab) (nd : va.Nodup)
    (walkB : RelayWalk P r c a b p t vb bc) (walkC : RelayWalk P r c b 0 t r vc ca)
    (ord : va.map (relayRank P r c a) = List.range' 1 (ab.length+1))
    {j : ℕ}
    (lower : SourceRhombusOnWalk P r j va ab) (upper : SourceRhombusOnWalk P r (j+1) va ab)
    (separate : upper.start ∉ vc) :
    f upper.white = f lower.white+1 -
      (if undirected (dartOf G upper.arrival.across) ∈ bc then 1 else 0) := by
  classical

  have meet : lower.finish = upper.start := by
    have h := upper.startSlot
    rw [show 2*(j+1) = 2*j+2 by omega] at h
    exact Option.some.inj (lower.finishSlot.symm.trans h)
  have color : c upper.start = 0 := (fan_root_color P r c proper upper.fan).trans rootColor
  have newOn : upper.start ∈ sides upper.newEdge := by
    obtain ⟨a,b,atA,_,sides',_⟩ := walkA.edge_slot P r upper.newSlot
    have key : a = upper.start := Option.some.inj (atA.symm.trans upper.startSlot)
    simp [sides',key.symm]
  have newLoad : load P f upper.newEdge = 1 := by
    obtain ⟨_,_,_,_,_,s⟩ := source_edge_slot P r ni walkA ord upper.newSlot
    exact old_new_load P r bin loads (s.elim And.left (fun h => by omega)) (List.mem_iff_getElem?.mpr ⟨_,upper.newSlot⟩)
  have others (e : Edge G) (qOn : upper.start ∈ sides e) (eo : e ≠ lower.oldEdge) (en : e ≠ upper.newEdge) :
      load P f e = load P (initial P r) e := by
    have noA : e ∉ ab := by
      intro eOn
      rcases walkA.incident_indices P r nd upper.startSlot eOn qOn with atNext|⟨l,ls,atPrev⟩
      · exact en (Option.some.inj (atNext.symm.trans upper.newSlot))
      · obtain rfl : l = 2*j+1 := by omega
        exact eo (Option.some.inj (atPrev.symm.trans lower.oldSlot))
    have noB : e ∉ bc := by
      intro eOn
      rcases color_on_walk_edge P r walkB eOn qOn with h|h
      · exact ni (color.symm.trans h)
      · exact nj (color.symm.trans h)
    have noC : e ∉ ca := fun eOn => separate (walkC.edges_on P r c b 0 eOn qOn)
    simp [loads,toggle,noA,noB,noC]
  have wedge : LowWedge P r upper.start lower.white := meet ▸ lower.arrival.wedge
  have tip := actual_fan_tip_value P r bin upper.fan wedge lower.atOld upper.atNew newOn newLoad others
  let e := undirected (dartOf G upper.arrival.across)
  have pair : e.val.val = edge upper.black upper.white := edge_pair _
  have ends : (src G e = upper.black ∧ dst G e = upper.white) ∨
      (src G e = upper.white ∧ dst G e = upper.black) := by
    unfold src dst
    rw [pair]
    unfold edge
    split <;> simp
  have offA (q : Face G) (hq : q ∈ sides e) : c q ≠ 0 := by
    obtain ⟨u,v⟩ := side_contains hq
    have bq : upper.black ∈ q.val := ends.elim (fun h => h.1 ▸ u) (fun h => h.2 ▸ v)
    have wq : upper.white ∈ q.val := ends.elim (fun h => h.2 ▸ v) (fun h => h.1 ▸ u)
    intro tag
    have same := around_distinct G c proper bq upper.fan.2.1 (tag.trans color.symm)
    exact upper.arrival.leftOld (same ▸ wq)
  have noA : e ∉ ab := fun on => by
    obtain ⟨q,mem,col⟩ := (walkA.edge_colors P r on).1
    exact offA q mem col
  have noC : e ∉ ca := fun on => by
    obtain ⟨q,mem,col⟩ := (walkC.edge_colors P r on).2
    exact offA q mem col
  have oldZero : load P (initial P r) e = 0 := by
    obtain ⟨hb,hw,_,_⟩ := Branch411.arrival_levels P r upper.fan upper.arrival
    rcases ends with ⟨l,h⟩|⟨l,h⟩ <;> simp [load,initial,l,h,hb,hw]
  have changed : load P f e = if e ∈ bc then 1 else 0 := by
    have h := loads e
    have unused : ¬selected P r e := by
      intro sel
      have value := height_load P r e
      change load P (initial P r) e = _ at value
      rw [oldZero,if_pos sel] at value
      norm_num at value
    rw [oldZero] at h
    simpa [toggle,toggleWeight,noA,noC,unused] using h
  change f upper.white = f lower.white+1 - (if e ∈ bc then 1 else 0)
  rcases ends with ⟨l,h⟩|⟨l,h⟩ <;>
    simp [load,l,h,upper.fan.1,upper.arrival.wedge.2.1] at changed <;> linarith

/-- Each consecutive pair of ordinary source rhombi has gate values
separated by one. The BC walk lies wholly above them, and the other
source ray has a different fan corner in the layer. -/
theorem lower_source_gate_step {f : Fin n → ℚ} (bin : Binary P f) {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e)) (rootColor : c r = 0)
    {p t : Face G} {va vb vc : List (Face G)}
    (walkA : RelayWalk P r c 0 1 r p va ab) (nd : va.Nodup)
    (walkB : RelayWalk P r c 1 2 p t vb bc) (walkC : RelayWalk P r c 2 0 t r vc ca)
    (ord : va.map (relayRank P r c 1) = List.range' 1 (ab.length+1))
    {j floor : ℕ} (bcHigh : ∀ q ∈ vb, 6*floor ≤ height P r (corner q)) (early : j+2 < floor)
    (lower : SourceRhombusOnWalk P r j va ab) (upper : SourceRhombusOnWalk P r (j+1) va ab)
    (separate : upper.start ∉ vc) : f upper.white = f lower.white+1 := by
  have color : c upper.start = 0 := (fan_root_color P r c proper upper.fan).trans rootColor
  have qHeight : height P r (corner upper.start) = 6*(j+1) := by
    have eq := congrArg (fun xs : List ℕ => xs[2*(j+1)]?) ord
    obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp upper.newSlot
    simp only [List.getElem?_map,upper.startSlot,List.getElem?_range' (by omega : 2*(j+1) < ab.length+1),Nat.one_mul] at eq
    have rank : relayRank P r c 1 upper.start = 1+2*(j+1) := Option.some.inj eq
    have hm := height_mod P r (corner upper.start)
    simp [phase] at hm
    simp [relayRank,color] at rank
    omega
  let e := undirected (dartOf G upper.arrival.across)
  have pair : e.val.val = edge upper.black upper.white := edge_pair _
  have ends : (src G e = upper.black ∧ dst G e = upper.white) ∨
      (src G e = upper.white ∧ dst G e = upper.black) := by
    unfold src dst
    rw [pair]
    unfold edge
    split <;> simp
  have noB : e ∉ bc := by
    intro on
    have atL : left G e ∈ sides e := by simp [sides]
    obtain ⟨x,y⟩ := side_contains atL
    have bq : upper.black ∈ (left G e).val := ends.elim (fun h => h.1 ▸ x) (fun h => h.2 ▸ y)
    have wq : upper.white ∈ (left G e).val := ends.elim (fun h => h.2 ▸ y) (fun h => h.1 ▸ x)
    have neq : left G e ≠ upper.start := fun e => upper.arrival.leftOld (e ▸ wq)
    have height' := upper.fan.2.2 _ bq neq
    have upperBound := bcHigh _ (walkB.edges_on P r c 1 2 on atL)
    omega
  simpa only [e,if_neg noB,sub_zero] using
    source_gate_step_across_middle P r bin loads proper rootColor (by decide) (by decide)
      walkA nd walkB walkC ord lower upper separate

private theorem relay_rank_at_slot {c : Face G → ZMod 3} {j : ZMod 3} {vs : List (Face G)} {m k : ℕ}
    {q : Face G} (ord : vs.map (relayRank P r c j) = List.range' 1 m) (atQ : vs[k]? = some q) :
    relayRank P r c j q = 1+k := by
  have eq := congrArg List.length ord
  simp only [List.length_map,List.length_range'] at eq
  obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp atQ
  have nth := congrArg (fun xs : List ℕ => xs[k]?) ord
  simp only [List.getElem?_map,atQ,List.getElem?_range' (len.trans_eq eq),Nat.one_mul] at nth
  exact Option.some.inj nth

private theorem source_corner_absent_from_peer {c : Face G → ZMod 3} {va vc : List (Face G)}
    {i j : ZMod 3} (ni : (0 : ZMod 3) ≠ i) (nj : (0 : ZMod 3) ≠ j)
    {la lc : ℕ} (orderA : va.map (relayRank P r c i) = List.range' 1 la)
    (orderC : vc.reverse.map (relayRank P r c j) = List.range' 1 lc)
    {u v baseA baseC : Fin n} (diff : u ≠ v)
    (stopA : Branch330.StopsAt P r baseA (center u)) (stopC : Branch330.StopsAt P r baseC (center v))
    {j : ℕ} (pos : 0 < j) {q d : Face G} {b w : Fin n}
    (a : Arm P r baseA j q b) (d' : Arm P r baseC j d w)
    (markA : va[2*j]? = some q) (markC : vc.reverse[2*j]? = some d) (qCol : c q = 0) : q ∉ vc := by
  intro mem
  obtain ⟨k,lt,atK⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr mem)
  have slot : vc.reverse[k]? = some q := (List.getElem?_eq_getElem lt).trans (congrArg some atK)
  have left := relay_rank_at_slot P r orderA markA
  have right := relay_rank_at_slot P r orderC slot
  have eq : k = 2*j := by
    simp [relayRank,qCol,ni,nj] at left right
    omega
  have same : q = d := Option.some.inj ((eq ▸ slot).symm.trans markC)
  exact distinct_stopped_source_corners P r diff stopA stopC pos a d' same

/-- Crossing two successive withdrawals on a still live source ray
forces the middle relay to add the otherwise unused edge through the
second rhombus. Both of that edge's incident corners are at the second
withdrawal's old height. -/
theorem successive_source_crossings_require_middle_addition
    {f : Fin n → ℚ} (bin : Binary P f) {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e)) (rootColor : c r = 0)
    {a b : ZMod 3} (ni : (0 : ZMod 3) ≠ a) (nj : (0 : ZMod 3) ≠ b)
    {p t : Face G} {va vb vc : List (Face G)}
    (walkA : RelayWalk P r c 0 a r p va ab) (nd : va.Nodup)
    (walkB : RelayWalk P r c a b p t vb bc) (walkC : RelayWalk P r c b 0 t r vc ca)
    (orderA : va.map (relayRank P r c a) = List.range' 1 (ab.length+1))
    (orderC : vc.reverse.map (relayRank P r c b) = List.range' 1 (ca.length+1))
    {u v baseA baseC : Fin n} (diff : u ≠ v)
    (stopA : Branch330.StopsAt P r baseA (center u)) (stopC : Branch330.StopsAt P r baseC (center v))
    {k : ℕ} (pos : 0 < k) {q d : Face G} {x y : Fin n}
    (aTrace : Arm P r baseA k q x) (cTrace : Arm P r baseC k d y)
    (atA : va[2*k]? = some q) (atC : vc.reverse[2*k]? = some d)
    (lower : SourceRhombusOnWalk P r (k-1) va ab) (upper : SourceRhombusOnWalk P r k va ab)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    (crossLow : s (left G lower.oldEdge) ≠ s (right G lower.oldEdge))
    (crossHigh : s (left G upper.oldEdge) ≠ s (right G upper.oldEdge)) :
    ∃ e ∈ bc, ¬selected P r e ∧ ∀ g ∈ sides e, height P r (corner g) = 6*(k+1) := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have eq : upper.start = q := Option.some.inj (upper.startSlot.symm.trans atA)
  have col := (fan_root_color P r c proper upper.fan).trans rootColor
  have absent : upper.start ∉ vc := by
    rw [eq]
    exact source_corner_absent_from_peer P r ni nj orderA orderC diff stopA stopC
      pos aTrace cTrace atA atC (eq ▸ col)
  have value := source_gate_step_across_middle P r bin loads proper rootColor ni nj
    walkA nd walkB walkC orderA lower upper absent
  have hit {e : Edge G} {w : Fin n} (we : atVertex w e) (cross : s (left G e) ≠ s (right G e)) :
      f w = h := we.elim (fun eq => eq ▸ (flat e cross).1) (fun eq => eq ▸ (flat e cross).2)
  rw [hit lower.atOld crossLow,hit upper.atOld crossHigh] at value
  let e := undirected (dartOf G upper.arrival.across)
  have on : e ∈ bc := by
    by_contra none
    change h = h+1 - (if e ∈ bc then 1 else 0) at value
    simp [none] at value
  have pair : e.val.val = edge upper.black upper.white := edge_pair _
  have ends : (src G e = upper.black ∧ dst G e = upper.white) ∨
      (src G e = upper.white ∧ dst G e = upper.black) := by
    unfold src dst
    rw [pair]
    unfold edge
    split <;> simp
  obtain ⟨blackLevel,whiteLevel,_,_⟩ := Branch411.arrival_levels P r upper.fan upper.arrival
  have startH := (arm_height P r aTrace)
  rw [←eq] at startH
  refine ⟨e,on,?_,?_⟩
  · rcases ends with ⟨l,h⟩|⟨l,h⟩ <;> simp [selected,l,h,blackLevel,whiteLevel]
  · intro g ge
    obtain ⟨ge1,ge2⟩ := side_contains ge
    have bg : upper.black ∈ g.val := ends.elim (fun h => h.1 ▸ ge1) (fun h => h.2 ▸ ge2)
    have wg : upper.white ∈ g.val := ends.elim (fun h => h.2 ▸ ge2) (fun h => h.1 ▸ ge1)
    have different : g ≠ upper.start := fun same => upper.arrival.leftOld (same ▸ wg)
    have rise := upper.fan.2.2 g bg different
    omega

/-- A missed cut of the exact repaired support can touch at most one
complete original lower layer. Its source gates are strictly separated
in the new potential, both for equal and for unequal saddle floors. -/
theorem missed_regular_lower_layer_unique {f : Fin n → ℚ} (bin : Binary P f) {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e)) (rootColor : c r = 0)
    {p t : Face G} {va vb vc : List (Face G)}
    (walkA : RelayWalk P r c 0 1 r p va ab) (nd : va.Nodup)
    (walkB : RelayWalk P r c 1 2 p t vb bc) (walkC : RelayWalk P r c 2 0 t r vc ca)
    (orderA : va.map (relayRank P r c 1) = List.range' 1 (ab.length+1))
    (orderC : vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1))
    {u v baseA baseC : Fin n} (diff : u ≠ v)
    (stopA : Branch330.StopsAt P r baseA (center u)) (stopC : Branch330.StopsAt P r baseC (center v))
    (traceA : ∀ j < level P r u, ∃ q b, va[2*j]? = some q ∧ Arm P r baseA j q b)
    (traceC : ∀ j < level P r v, ∃ q b, vc.reverse[2*j]? = some q ∧ Arm P r baseC j q b)
    (movesA : ∀ j, j+1 < level P r u → Nonempty (SourceRhombusOnWalk P r j va ab))
    {floor : ℕ} (floorA : floor ≤ level P r u) (floorC : floor ≤ level P r v)
    (bcHigh : ∀ q ∈ vb, 6*floor ≤ height P r (corner q))
    (bcBand : ∀ e ∈ bc, selected P r e → floor ≤ max (level P r (src G e)) (level P r (dst G e)))
    (onceA : OneRemovalPerLayer P r ab) (onceC : OneRemovalPerLayer P r ca)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    {e d : Edge G} (eCross : s (left G e) ≠ s (right G e)) (dCross : s (left G d) ≠ s (right G d))
    (eOld : selected P r e) (dOld : selected P r d)
    (eLow : max (level P r (src G e)) (level P r (dst G e)) < floor)
    (dLow : max (level P r (src G d)) (level P r (dst G d)) < floor) :
    max (level P r (src G e)) (level P r (dst G e)) = max (level P r (src G d)) (level P r (dst G d)) := by
  classical
  let gate (e : Edge G) := max (level P r (src G e)) (level P r (dst G e))
  change gate e < floor at eLow
  change gate d < floor at dLow
  have nonzero (a : Edge G) (old : selected P r a) : gate a ≠ 0 := by
    unfold gate
    unfold selected at old
    omega
  obtain ⟨i,ei⟩ := Nat.exists_eq_succ_of_ne_zero (nonzero e eOld)
  obtain ⟨j,dj⟩ := Nat.exists_eq_succ_of_ne_zero (nonzero d dOld)
  have loI : i+1 < floor := by omega
  have loJ : j+1 < floor := by omega
  have floorPos : 1 < floor := by omega
  let tr (k : ℕ) (hk : k+1 < floor) : SourceRhombusOnWalk P r k va ab :=
    Classical.choice (movesA k (hk.trans_le floorA))
  have successive (k : ℕ) (hk : k+2 < floor) :
      f (tr (k+1) (by omega)).white = f (tr k (by omega)).white+1 := by
    let hi := tr (k+1) (by omega)
    have absent : hi.start ∉ vc := by
      obtain ⟨a,b,atA,armA⟩ := traceA (k+1) (by omega)
      obtain ⟨d,w,atC,armC⟩ := traceC (k+1) (by omega)
      have eq : a = hi.start := Option.some.inj (atA.symm.trans hi.startSlot)
      subst a
      have col := (fan_root_color P r c proper hi.fan).trans rootColor
      exact source_corner_absent_from_peer P r (by decide) (by decide) orderA orderC diff stopA stopC (by omega) armA armC atA atC col
    exact lower_source_gate_step P r bin loads proper rootColor walkA nd walkB walkC orderA bcHigh hk
      (tr k (by omega)) hi absent
  have linear (k : ℕ) (hk : k+1 < floor) : f (tr k hk).white = f (tr 0 floorPos).white+k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have rise := successive k (by omega)
      rw [rise,ih (by omega)]
      push_cast
      ring
  have crossed (a : Edge G) (cross : s (left G a) ≠ s (right G a)) (old : selected P r a)
      (k : ℕ) (kFloor : k+1 < floor) (which : gate a = k+1) : f (tr k kFloor).white = h := by
    obtain ⟨ea,ae,ec,ce,_,_,_,exactly⟩ :=
      relay_bond_low_layer_pair P r loads flat onceA onceC bcBand kFloor cross old which
    have hit := (exactly ea).mpr (Or.inl rfl)
    have data := source_edge_slot P r (by decide) walkA orderA (tr k kFloor).oldSlot
    obtain ⟨_,_,_,_,_,tag⟩ := data
    obtain ⟨sOld,_,band⟩ := tag.resolve_left (fun e => by omega)
    have band' : gate (tr k kFloor).oldEdge = k+1 := band.trans (by omega)
    have on : (tr k kFloor).oldEdge ∈ ab := List.mem_iff_getElem?.mpr ⟨_,(tr k kFloor).oldSlot⟩
    have eq := onceA _ on sOld ea ae hit.2.1 (band'.trans hit.2.2.symm)
    have vals := flat ea hit.1
    rcases (tr k kFloor).atOld with l|l
    · exact (congrArg f ((congrArg (src G) eq).symm.trans l)).symm.trans vals.1
    · exact (congrArg f ((congrArg (dst G) eq).symm.trans l)).symm.trans vals.2
  have x := (linear i loI).symm.trans (crossed e eCross eOld i loI ei)
  have y := (linear j loJ).symm.trans (crossed d dCross dOld j loJ dj)
  have eq : (i : ℚ) = j := by linarith
  have eq' : i = j := by exact_mod_cast eq
  exact ei.trans ((congrArg (·+1) eq').trans dj.symm)

#print axioms actual_fan_tip_value
#print axioms source_gate_step_across_middle
#print axioms lower_source_gate_step
#print axioms successive_source_crossings_require_middle_addition
#print axioms missed_regular_lower_layer_unique
end HeZhang.FacialMap.Sphere.Branch222
