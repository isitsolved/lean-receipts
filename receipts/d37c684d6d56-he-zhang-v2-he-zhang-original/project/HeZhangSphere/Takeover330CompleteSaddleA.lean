import HeZhangSphere.Takeover330CompleteSaddleSide

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators
open private height_level_high_iff stable_component_rim from HeZhangSphere.Branch330IntegerLowCharge
open private no_three_of_330 from HeZhangSphere.Branch330MainPathFullLevel

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

set_option maxHeartbeats 1600000 in
/-- When the first inward pair is kept, the flat A part of the saddle
bond forces the full original A component onto the peak shore. -/
theorem PureIntegerCapped.saddle_A_vertices_strict
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {g : Face G} {b w : Fin n} (mv : Inward P r t g b w)
    (first : ∀ v, level P r v = height P r (corner t)/6 →
      d.f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (bStrict : Strict s true b) (wStrict : Strict s true w) :
    ∀ v, Via (fun z => height P r (corner t) < height P r z)
      (center v) (corner d.peaks.aPeak) → Strict s true v := by
  classical
  let h := i.val+1
  let k : ℚ := i.val
  let H := height P r (corner t)
  let D (z : Site G) := H < height P r z
  have hH : 6*h = H := atSaddle
  have hr : height P r (corner r) < H := by rw [root_height,← hH]; unfold h; omega
  have below := (p.saddle_missed_shores part ac bc cc qa qb qc ra sq saddle none
    closed ct cf atSaddle outT outH).1
  have crossB := p.saddle_support_crossings_in_B part ac bc cc qa qb qc ra sq saddle none
    closed atSaddle tailSaddle outT outH
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have bLevel := (mv.band P r).1
  have wLevel := (mv.band P r).2.1
  have bAt : level P r b = h := by omega
  have wAt : level P r w = h := by omega
  have castH : (h : ℚ)-1 = k := by unfold h k; push_cast; ring
  have bF : d.f b = k := by rw [first b bLevel]; simpa [initial,bw,bAt] using castH
  have wF : d.f w = k := by rw [first w wLevel]; simpa [initial,Ne.symm bw,wAt] using castH
  have bMoved : d.f b ≠ initial P r b := by rw [bF,initial,bAt]; linarith
  have bA := d.changed_in_A_component part ac bc cc qa qb qc ra sq saddle none bMoved
  obtain ⟨x,y,bx,by',L,tx,ty,_,jump,safe,bLabels,bLabelsOther⟩ :=
    d.peaks.saddle_flank_labels mv.start bA
  let e := undirected (dartOf G bx)
  let f := undirected (dartOf G by')
  let S (q : Face G) := if L q = L t then false else s q
  have offS {q : Face G} (off : s q = false) : S q = false := by simp [S,off]
  have tOff : S t = false := by simp [S]
  have flankEnds {v : Fin n} (adj : v ∈ G.neighbors b) :
      (src G (undirected (dartOf G adj)) = b ∧ dst G (undirected (dartOf G adj)) = v) ∨
      (src G (undirected (dartOf G adj)) = v ∧ dst G (undirected (dartOf G adj)) = b) := by
    unfold src dst
    rw [edge_pair]
    unfold edge
    split <;> simp [dartOf]
  have oldLow {v : Fin n} {q : Face G} (vq : v ∈ q.val)
      (qh : H ≤ height P r (corner q)) (vh : height P r (center v) < H) :
      d.f v = k := by
    have rad := height_of_radius P r vq
    have ih : level P r v = i.val := by
      have mod := height_mod P r (center v)
      unfold level
      cases col : P.part v <;> simp [phase,col] at rad mod <;> unfold h at hH <;> omega
    rw [d.fixed v (by omega),initial,ih]
  have xF := oldLow (touch_ends tx).2 (le_refl H) (mv.start.low _ tx)
  have yF := oldLow (touch_ends ty).2 (le_refl H) (mv.start.low _ ty)
  have eF : d.f (src G e) = k ∧ d.f (dst G e) = k := by
    rcases flankEnds bx with ⟨l,u⟩|⟨l,u⟩ <;> simp [e,l,u,bF,xF]
  have fF : d.f (src G f) = k ∧ d.f (dst G f) = k := by
    rcases flankEnds by' with ⟨l,u⟩|⟨l,u⟩ <;> simp [f,l,u,bF,yF]
  have sFlat : ∀ a, BondEdge S a → d.f (src G a) = d.f (dst G a) := by
    intro a diff
    by_cases cross : BondEdge s a
    · have off : a ∉ supp P d.f := by
        intro hit
        have flip : P.part (dst G a) = !P.part (src G a) := P.cross _ _ (adjacent G a.val)
        have offSide {v : Fin n} (black : P.part v = false) (va : atVertex v a) :
            ∀ q ∈ sides a, S q = false := by
          intro q sq'
          have vq := va.elim (fun eq => eq ▸ (side_contains sq').1)
            (fun eq => eq ▸ (side_contains sq').2)
          simp [S,bLabelsOther v (crossB a cross hit v va black) q vq]
        have both : ∀ q ∈ sides a, S q = false := by
          cases co : P.part (src G a)
          · exact offSide co (.inl rfl)
          · exact offSide (by simp [flip,co]) (.inr rfl)
        exact diff ((both _ (by simp [sides])).trans (both _ (by simp [sides])).symm)
      have no : ¬0 < load P d.f a := fun pos => off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩)
      have load0 : load P d.f a = 0 := (d.binary a).resolve_right (fun eq => no (eq ▸ zero_lt_one))
      cases co : P.part (src G a) <;> simp [load,co] at load0 <;> linarith
    · by_cases ea : a = e
      · exact ea.symm ▸ eF.1.trans eF.2.symm
      by_cases fa : a = f
      · exact fa.symm ▸ fF.1.trans fF.2.symm
      have ltrue : s (left G a) = true := by
        cases eq : s (left G a)
        · have same : s (left G a) = s (right G a) := Classical.not_not.mp cross
          exact (diff ((offS eq).trans (offS (same.symm.trans eq)).symm)).elim
        · rfl
      have hh : H ≤ height P r (corner (left G a)) := le_of_not_gt (fun lo =>
        Bool.false_ne_true ((below _ lo).symm.trans ltrue))
      have noHi : ¬(H ≤ height P r (center (src G a)) ∨ H ≤ height P r (center (dst G a))) := by
        intro hi
        have lab := safe a ea fa hi
        have ss : s (left G a) = s (right G a) := Classical.not_not.mp cross
        exact diff (by simp [S,lab,ss])
      have lhs := oldLow (side_contains (show left G a ∈ sides a by simp [sides])).1
        hh (lt_of_not_ge (fun hi => noHi (.inl hi)))
      have rhs := oldLow (side_contains (show left G a ∈ sides a by simp [sides])).2
        hh (lt_of_not_ge (fun hi => noHi (.inr hi)))
      exact lhs.trans rhs.symm
  obtain ⟨u,uRoot,ucut⟩ := flat_boundary_level_shore S d.f k sFlat r
  have equalSide {a : Edge G} (agree : u (left G a) = u (right G a)) {q z : Face G}
      (qa' : q ∈ sides a) (za' : z ∈ sides a) : u q = u z := by
    simp only [sides,Finset.mem_insert,Finset.mem_singleton] at qa' za'
    rcases qa' with rfl|rfl <;> rcases za' with rfl|rfl <;> first | rfl | exact agree | exact agree.symm
  have uAgree {a : Edge G} {q z : Face G} (qa' : q ∈ sides a) (za' : z ∈ sides a)
      (ss : S q = S z) : u q = u z := by
    by_cases eq : q = z
    · exact congrArg u eq
    have full : S (left G a) = S (right G a) := by
      simp only [sides,Finset.mem_insert,Finset.mem_singleton] at qa' za'
      rcases qa' with rfl|rfl <;> rcases za' with rfl|rfl <;>
        first | contradiction | exact ss | exact ss.symm
    exact equalSide (Classical.not_not.mp (fun bad => ((ucut a).mp bad).1 full)) qa' za'
  have falseU (q : Face G) (qFalse : s q = false) : u q = false := by
    have walk := cf r (below r hr) q qFalse
    induction walk with
    | nil => exact uRoot
    | @snoc a z prev adj far ih =>
      obtain ⟨d',rfl,rfl⟩ := adj
      have sides' := dart_sides d'
      exact (uAgree (a := undirected d') (by rw [sides']; simp)
        (by rw [sides']; simp) ((offS prev.last).trans (offS far).symm)).symm.trans (ih prev.last)
  have tU : u t = false := by
    have te : t ∈ sides (p.path.removed i) := by
      exact (congrArg (fun q : Face G => q ∈ sides (p.path.removed i)) tailSaddle).mp
        (main_tail_side d.orientation (p.path.removed i))
    have he : head d.orientation (p.path.removed i) ∈ sides (p.path.removed i) := by
      rw [main_sides d.orientation]; simp
    exact (uAgree te he (tOff.trans (offS outH).symm)).trans (falseU _ outH)
  have bOther (q : Face G) (bq : b ∈ q.val) (qt : q ≠ t) : S q = true := by
    simp [S,bLabels q bq qt,bStrict q bq]
  have eT : t ∈ sides e := by
    change t ∈ sides (undirected (dartOf G bx))
    rw [dart_sides]
    rcases tx with m|m
    · simp [(faceOf_eq G (d := dartOf G bx)).mpr m]
    · simp [(faceOf_eq G (d := reverseDart G (dartOf G bx))).mpr m]
  have oneBU : ∃ q, b ∈ q.val ∧ q ≠ t ∧ u q = true := by
    have bEdge : atVertex b e := (dart_incident (dartOf G bx)).1
    have on (q : Face G) (qe : q ∈ sides e) : b ∈ q.val :=
      bEdge.elim (fun eq => eq ▸ (side_contains qe).1) (fun eq => eq ▸ (side_contains qe).2)
    rcases Finset.mem_insert.mp eT with et|et
    · have other : b ∈ (right G e).val := on _ (by simp [sides])
      have ne : right G e ≠ t := fun eq => jump (congrArg L (et.symm.trans eq.symm))
      have cut : BondEdge S e := by simp [BondEdge,←et,tOff,bOther _ other ne]
      have diff := (ucut e).mpr ⟨cut,eF.1⟩
      exact ⟨right G e,other,ne,by simpa [BondEdge,←et,tU] using diff⟩
    · have et' := Finset.mem_singleton.mp et
      have other : b ∈ (left G e).val := on _ (by simp [sides])
      have ne : left G e ≠ t := fun eq => jump (congrArg L (eq.trans et'))
      have cut : BondEdge S e := by simp [BondEdge,←et',tOff,bOther _ other ne]
      have diff := (ucut e).mpr ⟨cut,eF.1⟩
      exact ⟨left G e,other,ne,by simpa [BondEdge,←et',tU] using diff⟩
  have allBU (q : Face G) (bq : b ∈ q.val) (qt : q ≠ t) : u q = true := by
    obtain ⟨z,bz,zt,zu⟩ := oneBU
    by_cases eq : q = z
    · exact eq.symm ▸ zu
    obtain ⟨a,_,sideEq⟩ := incident_dual_edge bq bz eq
    exact (uAgree (a := a) (by rw [sideEq]; simp) (by rw [sideEq]; simp)
      ((bOther _ bq qt).trans (bOther _ bz zt).symm)).trans zu
  have wHigh : D (center w) := by
    unfold D
    rw [←hH]
    exact (height_level_high_iff P r h w).mpr wAt.ge
  have noWT : w ∉ t.val := ((mv.tips P r t).1.mpr rfl).2
  obtain ⟨z,_,_,bz,wz,_,_⟩ := edge_faces mv.across
  have zt : z ≠ t := fun eq => noWT (eq ▸ wz)
  have allWU (q : Face G) (wq : w ∈ q.val) : u q = true := by
    by_cases eq : q = z
    · exact eq.symm ▸ allBU z bz zt
    obtain ⟨a,wa,sideEq⟩ := incident_dual_edge wq wz eq
    have avoid {v : Fin n} (adj : v ∈ G.neighbors b) (vLow : height P r (center v) < H) :
        ¬atVertex w (undirected (dartOf G adj)) := by
      have wv : w ≠ v := fun eq => (not_lt_of_gt wHigh) (eq ▸ vLow)
      rcases flankEnds adj with ⟨a',c⟩|⟨a',c⟩ <;> simp [atVertex,a',c,bw,wv,Ne.symm wv]
    have lab := safe a (fun eq => avoid bx (mv.start.low _ tx)
      ((show a = undirected (dartOf G bx) from eq) ▸ wa))
      (fun eq => avoid by' (mv.start.low _ ty) ((show a = undirected (dartOf G by') from eq) ▸ wa))
      (wa.elim (fun eq => .inl (eq ▸ wHigh.le)) (fun eq => .inr (eq ▸ wHigh.le)))
    have seq : S (left G a) = S (right G a) := by
      have sl : s (left G a) = true := wStrict _ (wa.elim
        (fun eq => eq ▸ (side_contains (show left G a ∈ sides a by simp [sides])).1)
        (fun eq => eq ▸ (side_contains (show left G a ∈ sides a by simp [sides])).2))
      have sr : s (right G a) = true := wStrict _ (wa.elim
        (fun eq => eq ▸ (side_contains (show right G a ∈ sides a by simp [sides])).1)
        (fun eq => eq ▸ (side_contains (show right G a ∈ sides a by simp [sides])).2))
      simp [S,lab,sl,sr]
    exact (equalSide (Classical.not_not.mp (fun bad => ((ucut a).mp bad).1 seq))
      (by rw [sideEq]; simp) (by rw [sideEq]; simp)).trans (allBU z bz zt)
  have stable {v : Fin n} (high : D (center v)) (vb : v ≠ b) (vw : v ≠ w) :
      d.f v ≠ k := by
    have hi : h ≤ level P r v := (height_level_high_iff P r h v).mp (hH ▸ high)
    by_cases lev : level P r v = h
    · have atLev : level P r v = height P r (corner t)/6 := by omega
      have hNe : (h : ℚ) ≠ k := by linarith
      rw [first v atLev]
      simpa [initial,lev,vb,vw] using hNe
    have up : (h : ℚ)+1 ≤ (level P r v : ℚ) := by exact_mod_cast (show h+1 ≤ level P r v by omega)
    rcases d.bands.range P r v with val|val <;> unfold initial at val <;> linarith
  have use {v : Fin n} (high : D (center v)) {q z : Face G} (vq : v ∈ q.val) (vz : v ∈ z.val)
      (qt : q ≠ t) (zt : z ≠ t) (zu : u z = true) : u q = true := by
    by_cases vb : v = b
    · exact allBU q (vb ▸ vq) qt
    by_cases vw : v = w
    · exact allWU q (vw ▸ vq)
    by_cases eq : q = z
    · exact eq.symm ▸ zu
    obtain ⟨a,va,sideEq⟩ := incident_dual_edge vq vz eq
    have clear : ¬BondEdge u a := by
      intro cut
      obtain ⟨sc,srcK⟩ := (ucut a).mp cut
      exact stable high vb vw (va.elim (fun eq => eq ▸ srcK)
        (fun eq => eq ▸ (sFlat _ sc).symm.trans srcK))
    exact (equalSide (Classical.not_not.mp clear) (by rw [sideEq]; simp)
      (by rw [sideEq]; simp)).trans zu
  let label : Site G → Prop
    | center v => ∀ q, v ∈ q.val → q ≠ t → u q = true
    | corner q => u q = true
  have propagate {a : Site G} (walk : Relation.ReflTransGen
      (fun a z => Spoke a z ∧ D a ∧ D z) (center b) a) : label a := by
    induction walk with
    | refl => exact allBU
    | @tail a z _ step ih =>
      obtain ⟨arc,ah,zh⟩ := step
      cases arc with
      | out pin =>
        intro q vq qt
        exact use zh vq pin qt (fun eq => (Nat.lt_irrefl _) (eq ▸ ah)) ih
      | back pin => exact ih _ pin (fun eq => (Nat.lt_irrefl _) (eq ▸ zh))
      | across adj =>
        obtain ⟨g',q',gq,ag,zg,aq,zq⟩ := edge_faces adj
        intro q inc qt
        by_cases gt : g' = t
        · have qu : q' ≠ t := fun eq => gq (gt.trans eq.symm)
          exact use zh inc zq qt qu (ih _ aq qu)
        · exact use zh inc zg qt gt (ih _ ag gt)
  intro v vA q vq
  by_cases qt : q = t
  · exact qt.symm ▸ (bStrict t mv.start.onFace)
  have vU := propagate (bA.2.trans (via_symm vA).2) q vq qt
  cases on : s q
  · exact (Bool.false_ne_true ((falseU q on).symm.trans vU)).elim
  · rfl

/-- The A cap of a retained inward pair has positive original spin.
In a matched cut at the saddle its spin would have to be zero. -/
theorem PureIntegerCapped.no_matched_saddle_cut
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v))
    (zero : charge P s true = 0) : False := by
  classical
  let h := i.val+1
  let D (z : Site G) := height P r (corner t) < height P r z
  let R := saddleStrictComponent P r s h d.peaks.aPeak
  obtain ⟨g,b,w,mv,first⟩ := d.first
  obtain ⟨bs,ws,_⟩ := p.saddle_first_move_is_matched part ac bc cc qa qb qc ra sq saddle none
    closed ct cf atSaddle tailSaddle outT outH M paired mv first
  have allA := p.saddle_A_vertices_strict part ac bc cc qa qb qc ra sq saddle none
    closed ct cf atSaddle tailSaddle outT outH mv first bs ws
  have toA (v : Fin n) : R v = true ↔ Via D (center v) (corner d.peaks.aPeak) := by
    have eq : R v = true ↔ Strict s true v ∧ Via D (center v) (corner d.peaks.aPeak) := by
      simp [R,saddleStrictComponent,D,h,atSaddle]
    exact eq.trans ⟨And.right,fun a => ⟨allA _ a,a⟩⟩
  have high (v : Fin n) : D (center v) ↔ h ≤ level P r v := by
    unfold D
    rw [←atSaddle]
    exact height_level_high_iff P r h v
  have mass := component_mass P r h R (fun v vOn => (high v).mp ((toA v).mp vOn).1)
    (fun v u vOn adj uHi => by
      have vp := (toA v).mp vOn
      have up := (high u).mpr uHi
      exact (toA u).mpr
        ⟨up,(Relation.ReflTransGen.single ⟨Spoke.across (G.symmetric _ _ adj),up,vp.1⟩).trans vp.2⟩)
  obtain ⟨x,_,xA⟩ := d.peaks.aRim
  obtain ⟨y,_,yB⟩ := d.peaks.bRim
  have off : R y = false := Bool.eq_false_iff.mpr fun hit =>
    let ya := (toA y).mp hit
    d.peaks.separate ⟨(via_symm ya).1,(via_symm ya).2.trans yB.2⟩
  have positive := at_least_three_crossings (G := G) R ⟨x,(toA x).mpr xA⟩ ⟨y,off⟩
  obtain ⟨_,aMass,_,_⟩ := p.saddle_exact_matched_mass part ac bc cc qa qb qc ra sq saddle none
    closed ct cf atSaddle tailSaddle outT outH M paired zero
  change (∑ v : Fin n, if R v then spin P v else 0) = 0 at aMass
  rw [aMass] at mass
  omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_A_vertices_strict

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.no_matched_saddle_cut
