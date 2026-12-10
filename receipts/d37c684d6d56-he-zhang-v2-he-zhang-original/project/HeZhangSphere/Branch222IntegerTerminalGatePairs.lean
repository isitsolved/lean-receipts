import HeZhangSphere.Branch222IntegerTerminalArc
import HeZhangSphere.Branch222IntegerTerminalPermutation
import HeZhangSphere.Branch411NineStartEar

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem dart_ear_directions (q : Dart G) :
    ((P.part q.val.1 = false) → tail P (undirected q) = faceOf G q) ∧
    ((P.part q.val.1 = true) → head P (undirected q) = faceOf G q) := by
  obtain ⟨e,rfl⟩ := (orientations G).surjective q
  cases e with
  | inl e =>
    have h : undirected e.val = e := by simp [undirected,e.property]
    constructor <;> intro co <;> change P.part (src G e) = _ at co
    · simp [h,tail,co,left,orientations]
    · simp [h,head,co,left,orientations]
  | inr e =>
    have eq : undirected (reverseDart G e.val) = e := by
      have ne : ¬ (reverseDart G e.val).val.1 < (reverseDart G e.val).val.2 := not_lt_of_gt e.property
      simp [undirected,ne]
    have cross := P.cross _ _ (adjacent G e.val)
    change P.part (dst G e) = !P.part (src G e) at cross
    constructor <;> intro co <;> change P.part (dst G e) = _ at co
    · have b : P.part (src G e) = true := by
        cases b : P.part (src G e) <;> simp_all
      simp [eq,tail,b,right,orientations]
    · have b : P.part (src G e) = false := by
        cases b : P.part (src G e) <;> simp_all
      simp [eq,head,b,right,orientations]

private theorem polygon_ear_darts {p : Face G} {w : Fin n} (wp : w ∈ p.val) :
    ∃ incoming outgoing : Dart G, incoming.val.2 = w ∧ outgoing.val.1 = w ∧
      faceOf G incoming = p ∧ faceOf G outgoing = p := by
  have aux (d : ℕ) [NeZero d] (len : p.val.length = d)
      (pred : ∀ i : Fin d, ∃ j, j+1 = i) :
      ∃ incoming outgoing : Dart G, incoming.val.2 = w ∧ outgoing.val.1 = w ∧
        faceOf G incoming = p ∧ faceOf G outgoing = p := by
    obtain ⟨L⟩ := polygon_exists p d len
    obtain ⟨i,wi⟩ := L.covers _ wp
    obtain ⟨j,ji⟩ := pred i
    let getD (k : Fin d) : Dart G := ⟨(L.v k,L.v (k+1)),List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨p.val,List.mem_toFinset.mp p.property,L.oriented k⟩)⟩
    exact ⟨getD j,getD i,(congrArg L.v ji).trans wi,wi,
      (faceOf_eq G (d := getD j)).mpr (L.oriented j),(faceOf_eq G (d := getD i)).mpr (L.oriented i)⟩
  rcases (G.facial _ (List.mem_toFinset.mp p.property)).2 with four|six
  · exact aux 4 four (by decide)
  · exact aux 6 six (by decide)

/-- One lower white ear determines an incoming and an outgoing
actual gate at its upper face, even when that face is the saddle. -/
theorem terminal_ear_gate_pair {s h} (cut : BoundaryAt s (level P r) h)
    {p q : Face G} {b w : Fin n} (fan : Fan P r p b) (arr : Arrival P r p b q w)
    (pHeight : height P r (corner p) = 6*h) (qs : s q = !s r) :
    let U := gateEdges G (highShore P r s h)
    ∃ i o : ↥U, head P i.val = q ∧ tail P o.val = q ∧ atVertex w i.val ∧ atVertex w o.val := by
  classical
  let U := gateEdges G (highShore P r s h)
  obtain ⟨x,y,xw,yw,xFace,yFace⟩ := polygon_ear_darts arr.wedge.1
  have ye : P.part y.val.1 = true := yw ▸ arr.wedge.2.1
  have xe : P.part x.val.1 = false := by
    have cross := P.cross _ _ (adjacent G x)
    rw [xw,arr.wedge.2.1] at cross
    cases col : P.part x.val.1 <;> simp [col] at cross ⊢
  have incoming : head P (undirected y) = q := ((dart_ear_directions P y).2 ye).trans yFace
  have outgoing : tail P (undirected x) = q := ((dart_ear_directions P x).1 xe).trans xFace
  have qHeight := arr.unitRise
  rw [pHeight] at qHeight
  have atBand {d : Dart G} (face : faceOf G d = q) (hw : d.val.1 = w ∨ d.val.2 = w) :
      undirected d ∈ U := by
    have qSide : q ∈ sides (undirected d) := by rw [dart_sides,face]; simp
    have ends := dart_ends ((faceOf_eq G (d := d)).mp face)
    have vals := arrival_levels P r fan arr
    have ne : level P r d.val.1 ≠ level P r d.val.2 := by
      rcases hw with e|e
      · have adj : d.val.2 ∈ G.neighbors w := e ▸ adjacent G d
        have bn : d.val.2 ≠ b := fun eq => arr.leftNew (eq ▸ ends.2)
        have hi := vals.2.2.2 d.val.2 adj bn
        rw [e]; omega
      · have adj : d.val.1 ∈ G.neighbors w := e ▸ G.symmetric _ _ (adjacent G d)
        have bn : d.val.1 ≠ b := fun eq => arr.leftNew (eq ▸ ends.1)
        have hi := vals.2.2.2 d.val.1 adj bn
        rw [e]; omega
    have sel : selected P r (undirected d) := by
      unfold selected src dst
      rw [edge_pair]; unfold edge
      split
      · exact ne
      · exact ne.symm
    exact terminal_selected_is_gate P r cut qSide (by omega) qs sel
  exact ⟨⟨undirected y,atBand yFace (.inl yw)⟩,⟨undirected x,atBand xFace (.inr xw)⟩,incoming,outgoing,
    yw ▸ (dart_incident y).1,xw ▸ (dart_incident x).2⟩

private theorem two_white_same_gate {w z : Fin n} {e : Edge G}
    (ww : P.part w = true) (zw : P.part z = true) (aw : atVertex w e) (az : atVertex z e) : w = z := by
  have cols := P.cross _ _ (adjacent G e.val)
  change P.part (dst G e) = !P.part (src G e) at cols
  rcases aw with eqW|eqW <;> rcases az with eqZ|eqZ
  · exact eqW.symm.trans eqZ
  · rw [eqW,eqZ,ww,zw] at cols
    contradiction
  · rw [eqW,eqZ,ww,zw] at cols
    contradiction
  · exact eqW.symm.trans eqZ

private theorem flat_ear_cannot_close_triangle {s h} (cut : BoundaryAt s (level P r) h)
    {p q : Face G} {b w : Fin n} (fan : Fan P r p b) (arr : Arrival P r p b q w)
    (pHeight : height P r (corner p) = 6*h)
    {i o m : Edge G} (ih : head P i = q) (ot : tail P o = q)
    (wi : atVertex w i) (wo : atVertex w o)
    (mt : tail P m = head P o) (mh : head P m = tail P i)
    (mU : m ∈ gateEdges G (highShore P r s h)) : False := by
  classical
  let a := head P o
  let d := tail P i
  obtain ⟨c,proper⟩ := face_three_color G
  have differ (e : Edge G) : tail P e ≠ head P e := by
    have raw : left G e ≠ right G e := fun z => proper e (congrArg c z)
    cases col : P.part (src G e)
    · simpa [tail,head,col] using raw
    · simpa [tail,head,col] using raw.symm
  have aq : a ≠ q := by simpa [a,ot] using (differ o).symm
  have dq : d ≠ q := by simpa [d,ih] using differ i
  have ad : a ≠ d := by simpa [mt,mh,a,d] using differ m
  have memW {e : Edge G} (we : atVertex w e) {g : Face G} (hg : g ∈ sides e) : w ∈ g.val := by
    obtain ⟨srcG,dstG⟩ := side_contains hg
    exact we.elim (· ▸ srcG) (· ▸ dstG)
  have wa : w ∈ a.val := memW wo (by simp [a,Branch330.main_sides P])
  have wd : w ∈ d.val := memW wi (by simp [d,Branch330.main_sides P])
  have ba : b ∈ a.val := other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew wa aq
  have bd : b ∈ d.val := other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew wd dq
  have mSides : sides m = {a,d} := by rw [Branch330.main_sides P,mt,mh]
  obtain ⟨e,ew,es⟩ := incident_dual_edge wa wd ad
  obtain ⟨f,fb,fs⟩ := incident_dual_edge ba bd ad
  have mendW : atVertex w m := (sides_injective (es.trans mSides.symm)) ▸ ew
  have mendB : atVertex b m := (sides_injective (fs.trans mSides.symm)) ▸ fb
  have loc := arrival_levels P r fan arr
  rw [pHeight] at loc
  have wb : level P r w = h := by omega
  have bb : level P r b = h := by omega
  have pos := (old_high_indicator P r cut).2.2 m ((old_high_indicator P r cut).2.1.symm ▸ mU)
  have ne : b ≠ w := unequal G (dartOf G arr.across)
  have sidesNat : level P r (src G m) = level P r (dst G m) := by
    rcases mendB with e|e <;> rcases mendW with d|d
    · exact False.elim (ne (e.symm.trans d))
    · rw [e,d,bb,wb]
    · rw [e,d,bb,wb]
    · exact False.elim (ne (e.symm.trans d))
  exact pos.1 sidesNat

theorem old_rim_degrees_equal {s h} (cut : BoundaryAt s (level P r) h) (g : Face G) :
    let U := gateEdges G (highShore P r s h)
    (U.filter (fun e => head P e = g)).card = (U.filter (fun e => tail P e = g)).card := by
  classical
  obtain ⟨bin,eq,_⟩ := old_high_indicator P r cut
  let U := gateEdges G (highShore P r s h)
  let R := highShore P r s h
  have card : supp P (indicator R) = U := eq
  obtain ⟨a,b⟩ := Branch330.degree_eq_occupancy P (indicator R) bin g
  have same (f : Edge G → Face G) :
      Finset.univ.filter (fun e => e ∈ U ∧ f e = g) = U.filter (fun e => f e = g) := by ext; simp
  rw [card,same] at a b
  exact Nat.cast_injective (R := ℚ) (b.trans a.symm)

theorem old_rim_regular_one {s h} (cut : BoundaryAt s (level P r) h) {g : Face G}
    (reg : arity P r g ≤ 1) :
    let U := gateEdges G (highShore P r s h)
    (U.filter (fun e => tail P e = g)).card = (U.filter (fun e => head P e = g)).card ∧
      (U.filter (fun e => tail P e = g)).card ≤ 1 := by
  classical
  let R := highShore P r s h
  let U := gateEdges G R
  obtain ⟨bin,eq,_⟩ := old_high_indicator P r cut
  have same : supp P (indicator R) = U := eq
  have a := (Branch330.degree_eq_occupancy P (indicator R) bin g).1
  have group : Finset.univ.filter (fun e => e ∈ U ∧ tail P e = g) =
      U.filter (fun e => tail P e = g) := by ext; simp
  rw [same,group,←mass_cast,old_high_rim_face_mass P r cut g] at a
  refine ⟨(old_rim_degrees_equal P r cut g).symm,?_⟩
  split at a
  · have cv : (U.filter (fun e => tail P e = g)).card = arity P r g := by exact_mod_cast a
    exact cv.trans_le reg
  · have cv : (U.filter (fun e => tail P e = g)).card = 0 := by exact_mod_cast a
    change (U.filter (fun e => tail P e = g)).card ≤ 1
    rw [cv]
    decide

/-- Two prescribed old low-ear passages can be used as the base
vertices of the nine-edge successor permutation, even when both
passages run through the same actual saddle face. -/
theorem terminal_nine_gate_short_arc {s h} (cut : BoundaryAt s (level P r) h)
    (nine : boundaryLength (G := G) (highShore P r s h) = 9)
    {p q l m : Face G} {u v w z : Fin n} (f₁ : Fan P r p u) (f₂ : Fan P r q v)
    (a₁ : Arrival P r p u l w) (a₂ : Arrival P r q v m z)
    (ph : height P r (corner p) = 6*h) (qh : height P r (corner q) = 6*h)
    (ls : s l = !s r) (ms : s m = !s r) (wz : w ≠ z)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) :
    let U := gateEdges G (highShore P r s h)
    ∃ a b : Face G, RimAdj P U l a ∧ RimAdj P U a b ∧ RimAdj P U b m ∧
      w ∈ a.val ∧ u ∈ a.val ∧ z ∈ b.val ∧ v ∈ b.val := by
  classical
  let U := gateEdges G (highShore P r s h)
  obtain ⟨i₁,o₁,i₁h,o₁t,wi,wo⟩ := terminal_ear_gate_pair P r cut f₁ a₁ ph ls
  obtain ⟨i₂,o₂,i₂h,o₂t,zi,zo⟩ := terminal_ear_gate_pair P r cut f₂ a₂ qh ms
  have iNe : i₁ ≠ i₂ := by
    rintro rfl
    exact wz (two_white_same_gate P a₁.wedge.2.1 a₂.wedge.2.1 wi zi)
  have oNe : o₁ ≠ o₂ := by
    rintro rfl
    exact wz (two_white_same_gate P a₁.wedge.2.1 a₂.wedge.2.1 wo zo)
  let ta (e : ↥U) := tail P e.val
  let hd (e : ↥U) := head P e.val
  have convert (f : Edge G → Face G) (g : Face G) :
      {e : ↥U // f e.val = g} ≃ ↥(U.filter (fun e => f e = g)) :=
    { toFun := fun e => ⟨e.val.val,Finset.mem_filter.mpr ⟨e.val.property,e.property⟩⟩
      invFun := fun e => ⟨⟨e.val,(Finset.mem_filter.mp e.property).1⟩,(Finset.mem_filter.mp e.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have balance (g : Face G) : Fintype.card {e : ↥U // hd e = g} = Fintype.card {e : ↥U // ta e = g} := by
    rw [Fintype.card_congr (convert (head P) g),Fintype.card_congr (convert (tail P) g),
      Fintype.card_coe,Fintype.card_coe,old_rim_degrees_equal P r cut g]
  obtain ⟨next,nextFace,pin₁,pin₂⟩ := successor_extension_two ta hd balance iNe oNe
    (i₁h.trans o₁t.symm) (i₂h.trans o₂t.symm)
  have count : Fintype.card ↥U = 9 := by
    rw [Fintype.card_coe,gateEdges_card_eq,nine]
  let C (e : ↥U) := c (ta e)
  obtain ⟨delta,dn,steps⟩ := cyclic_order P c proper
  have colStep (e : ↥U) : C (next e) = C e + -delta := by
    have df := steps e.val
    change c (ta (next e)) = c (ta e) + -delta
    rw [nextFace e]
    change c (head P e.val) = c (tail P e.val) + -delta
    linear_combination -df
  have same : C o₁ = C o₂ := by
    change c (tail P o₁.val) = c (tail P o₂.val)
    rw [o₁t,o₂t]
    exact (Branch411.arrival_color P r c proper f₁ a₁).trans
      (Branch411.arrival_color P r c proper f₂ a₂).symm
  have noClose {p q : Face G} {b w : Fin n} (fan : Fan P r p b) (arr : Arrival P r p b q w)
      (ph : height P r (corner p) = 6*h) {i o : ↥U}
      (it : head P i.val = q) (ot : tail P o.val = q) (wi : atVertex w i.val)
      (wo : atVertex w o.val) (pin : next i = o) :
      next (next (next o)) ≠ o := by
    intro cycle
    have eq : next (next o) = i := next.injective (cycle.trans pin.symm)
    have start : tail P (next o).val = head P o.val := nextFace o
    have finish : head P (next o).val = tail P i.val := by
      have h := nextFace (next o)
      rw [eq] at h
      exact h.symm
    exact flat_ear_cannot_close_triangle P r cut fan arr ph it ot wi wo start finish (next o).property
  have nc₁ := noClose f₁ a₁ ph i₁h o₁t wi wo pin₁
  have nc₂ := noClose f₂ a₂ qh i₂h o₂t zi zo pin₂
  have walk {p q l m : Face G} {u v w z : Fin n} (a₁ : Arrival P r p u l w)
      (a₂ : Arrival P r q v m z) {o i o' : ↥U} (out : tail P o.val = l) (pre : head P i.val = m)
      (ow : atVertex w o.val) (iz : atVertex z i.val) (pin : next i = o')
      (path : next (next (next o)) = o') :
      ∃ a b : Face G, RimAdj P U l a ∧ RimAdj P U a b ∧ RimAdj P U b m ∧
        w ∈ a.val ∧ u ∈ a.val ∧ z ∈ b.val ∧ v ∈ b.val := by
    let a := head P o.val
    let b := tail P i.val
    have eq := next.injective (path.trans pin.symm)
    have step : tail P (next o).val = a := nextFace o
    have step' : head P (next o).val = b := by
      have h := nextFace (next o)
      rw [eq] at h
      exact h.symm
    have differ (e : Edge G) : tail P e ≠ head P e := by
      have raw : left G e ≠ right G e := fun z => proper e (congrArg c z)
      cases col : P.part (src G e)
      · simpa [tail,head,col] using raw
      · simpa [tail,head,col] using raw.symm
    have al : a ≠ l := by simpa [a,out] using (differ o.val).symm
    have bm : b ≠ m := by simpa [b,pre] using differ i.val
    have memW {e : Edge G} {x : Fin n} (he : atVertex x e) {g : Face G} (hg : g ∈ sides e) : x ∈ g.val := by
      obtain ⟨srcG,dstG⟩ := side_contains hg
      exact he.elim (· ▸ srcG) (· ▸ dstG)
    have aw : w ∈ a.val := memW ow (by simp [a,Branch330.main_sides P])
    have bz : z ∈ b.val := memW iz (by simp [b,Branch330.main_sides P])
    have au := other_corners_shared (G.symmetric _ _ a₁.across) a₁.wedge.1 a₁.leftNew aw al
    have bv := other_corners_shared (G.symmetric _ _ a₂.across) a₂.wedge.1 a₂.leftNew bz bm
    exact ⟨a,b,⟨o.val,o.property,Or.inl ⟨out,rfl⟩⟩,
      ⟨(next o).val,(next o).property,Or.inl ⟨step,step'⟩⟩,
      ⟨i.val,i.property,Or.inl ⟨rfl,pre⟩⟩,aw,au,bz,bv⟩
  rcases Branch411.nine_three_edge_arc count next C (neg_ne_zero.mpr dn) colStep oNe same nc₁ nc₂ with f|b
  · exact walk a₁ a₂ o₁t i₂h wo zi pin₂ f
  · obtain ⟨a,b,ma,ab,bl,za,va,wb,ub⟩ := walk a₂ a₁ o₂t i₁h zo wi pin₁ b
    exact ⟨b,a,bl.symm,ab.symm,ma.symm,wb,ub,za,va⟩

#print axioms terminal_nine_gate_short_arc
#print axioms terminal_ear_gate_pair

end HeZhang.FacialMap.Sphere.Branch222
