import HeZhangSphere.Takeover222CompleteOuterTerminal

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private strand_addition_destination from HeZhangSphere.Takeover222CompleteOuterRise
open private high_white_wedge_saddle from HeZhangSphere.Branch222FractionalCutTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem black_cap_wedge {w : Fin n} (peak : CenterPeak P r w) (black : P.part w = false)
    {k : ℕ} (lev : level P r w = k+1) (neighbors : ∀ x ∈ G.neighbors w, level P r x = k)
    {q : Face G} (wq : w ∈ q.val) :
    height P r (corner q) = 6*(k+1) ∧ HighWedge P r q w := by
  have rad := height_of_radius P r wq
  have hw := peak.1 _ wq
  have mod := height_mod P r (center w)
  simp [phase,black] at rad mod
  unfold level at lev
  refine ⟨by omega,⟨black,wq,hw,?_⟩⟩
  intro x touch
  have adj := touch_adj (List.mem_toFinset.mp q.property) touch
  have white := P.cross _ _ adj
  have hx := height_mod P r (center x)
  have xl := neighbors x adj
  simp [black,phase,white] at hx
  unfold level at xl
  omega

theorem regular_wedge_only_high {q : Face G} {w : Fin n}
    (wedge : HighWedge P r q w) (regular : arity P r q = 1) :
    ∀ x ∈ q.val, x ≠ w → height P r (center x) < height P r (corner q) := by
  have noWhite : highs P r q true = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨xq,col,high⟩ := (high_mem P r).mp hx
    have := high_white_wedge_saddle P r xq col high wedge
    omega
  intro x xq xw
  have rad := height_of_radius P r xq
  by_contra! notLow
  cases col : P.part x
  · have xm : x ∈ highs P r q false := (high_mem P r).mpr ⟨xq,col,by simp [phase,col] at rad; omega⟩
    have wm := (high_mem P r).mpr ⟨wedge.onFace,wedge.black,wedge.high⟩
    have count := packing_length [x,w] (highs P r q false) (by simp [xw]) (by simp [xm,wm])
    have cap := (caps P r q).1
    simp [noWhite] at cap
    simp at count
    unfold arity at regular
    omega
  · have xm : x ∈ highs P r q true := (high_mem P r).mpr ⟨xq,col,by simp [phase,col] at rad; omega⟩
    simp [noWhite] at xm

theorem black_cap_high_faces {w : Fin n} (black : P.part w = false)
    {k : ℕ}
    (neighbors : ∀ x ∈ G.neighbors w, level P r x = k)
    (low : ∀ q : Face G, w ∈ q.val → ∀ x ∈ q.val, x ≠ w → height P r (center x) ≤ 6*k+4)
    {g : Face G} (reach : Via (fun z => 6*k+4 < height P r z) (corner g) (center w)) :
    w ∈ g.val := by
  let IsStar (z : Site G) : Prop :=
    match z with
    | corner q => w ∈ q.val
    | center x => x = w
  have reflect {z} (path : Relation.ReflTransGen
      (fun a b => Spoke a b ∧ 6*k+4 < height P r a ∧ 6*k+4 < height P r b) (center w) z) : IsStar z := by
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨edge,_,hi⟩ := step
      cases edge with
      | out xg =>
        change _ = w
        by_contra different
        exact (not_lt_of_ge (low _ ih _ xg different)) hi
      | back xg =>
        change _ = w at ih
        change w ∈ _
        exact ih ▸ xg
      | @across x y adj =>
        change x = w at ih
        have a := neighbors y (ih ▸ adj)
        have color : P.part y = true := by simp [P.cross _ _ adj,ih,black]
        have mod := height_mod P r (center y)
        simp [phase,color] at mod
        unfold level at a
        change 6*k+4 < height P r (center _) at hi
        omega
  exact reflect (via_symm reach).2

theorem RelayWalk.inner_face_new_edge {c : Face G → ZMod 3} {i j : ZMod 3} (ne : i ≠ j)
    {p t g : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c i j p t vs es)
    (inside : g ∈ vs) (pne : g ≠ p) (tne : g ≠ t) :
    ∃ e ∈ es, g ∈ sides e ∧ ¬selected P r e := by
  have forward {a b : ZMod 3} (neq : a ≠ b)
      {p t g : Face G} {vs : List (Face G)} {es : List (Edge G)}
      (walk : RelayWalk P r c a b p t vs es)
      (inside : g ∈ vs) (endNe : g ≠ t) (col : c g = a) :
      ∃ e ∈ es, g ∈ sides e ∧ ¬selected P r e := by
    induction walk with
    | nil => simp at inside; exact (endNe inside).elim
    | @cons x y t vs es e side tag rest ih =>
      rcases List.mem_cons.mp inside with rfl|later
      · rcases tag with ⟨_,_,new⟩|⟨bad,_,_⟩
        · exact ⟨e,by simp,by simp [side],new⟩
        · exact (neq (col.symm.trans bad)).elim
      · obtain ⟨d,hd,ds,dn⟩ := ih later endNe
        exact ⟨d,List.mem_cons_of_mem _ hd,ds,dn⟩
  have colors {p t g : Face G} {vs : List (Face G)} {es : List (Edge G)}
      (walk : RelayWalk P r c i j p t vs es) (inside : g ∈ vs) (endNe : g ≠ t) :
      c g = i ∨ c g = j := by
    induction walk with
    | nil => simp at inside; exact (endNe inside).elim
    | cons _ tag _ ih =>
      rcases List.mem_cons.mp inside with rfl|later
      · exact tag.imp And.left And.left
      · exact ih later endNe
  rcases colors walk inside tne with row|col
  · exact forward ne walk inside tne row
  · obtain ⟨e,em,on,new⟩ := forward ne.symm (walk.reverse P r) (by simpa using inside) pne col
    exact ⟨e,List.mem_reverse.mp em,on,new⟩

theorem GuardedRelayResidual.added_edge_load_one
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {e : Edge G} (new : ¬selected P r e) (on : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) :
    load P cut.F e = 1 := by
  classical
  have formula := cut.loads e
  unfold initial at formula
  rw [height_load,if_neg new] at formula
  have test := cut.binary e
  by_cases a : e ∈ cut.ab <;> by_cases b : e ∈ cut.bt <;> by_cases d : e ∈ cut.ca <;>
    simp_all [toggle,toggleWeight] <;> linarith

theorem GuardedRelayResidual.positive_edge_used
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {e : Edge G} (new : ¬selected P r e) (positive : 0 < load P cut.F e) :
    e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca := by
  by_contra! misses
  have formula := cut.loads e
  unfold initial at formula
  rw [height_load,if_neg new] at formula
  simp [toggle,misses.1,misses.2.1,misses.2.2] at formula
  linarith

theorem added_strand_target_of_level {L : ℕ} {dest : Site G} {e : Edge G}
    (trace : StrandTraceEdge P r L dest e) (new : ¬selected P r e) :
    ∃ (a q : Face G) (b z : Fin n), Inward P r a q b z ∧ Strand P r q dest ∧ atVertex z e ∧
      q ∈ sides e ∧ height P r (corner q) = 6*(level P r (src G e)+1) := by
  obtain ⟨a,q,b,z,move,_,rest,on⟩ := trace
  obtain ⟨_,atZ,side⟩ := on.2.resolve_left (fun h => new h.1)
  have eq : level P r (src G e) = level P r (dst G e) := Classical.not_not.mp new
  have same : level P r z = level P r (src G e) := by
    rcases atZ with h|h
    · exact (congrArg (level P r) h).symm
    · exact (congrArg (level P r) h).symm.trans eq.symm
  have band := (move.band P r).2.1
  have mod := height_mod P r (corner a)
  simp [phase] at mod
  have rise := move.rise
  exact ⟨a,q,b,z,move,rest,atZ,side,by omega⟩

private theorem high_side_of_ordered_new {e : Edge G} (new : ¬selected P r e)
    (distinct : height P r (corner (left G e)) ≠ height P r (corner (right G e))) :
    ∃ g ∈ sides e, height P r (corner g) = 6*(level P r (src G e)+1) := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have eq : level P r (src G e) = level P r (dst G e) := Classical.not_not.mp new
  obtain ⟨x,white,same,atX⟩ : ∃ x, P.part x = true ∧ level P r x = level P r (src G e) ∧ atVertex x e := by
    cases color : P.part (src G e)
    · exact ⟨dst G e,by simp [P.cross _ _ adj,color],eq.symm,.inr rfl⟩
    · exact ⟨src G e,color,rfl,.inl rfl⟩
  have ml : left G e ∈ sides e := by simp [sides]
  have mr : right G e ∈ sides e := by simp [sides]
  have a := height_of_radius P r (endpoints_on_face atX ml)
  have b := height_of_radius P r (endpoints_on_face atX mr)
  have hx := height_mod P r (center x)
  simp [phase,white] at a b hx
  unfold level at same
  rcases a with a|a <;> rcases b with b|b
  · exact (distinct (by omega)).elim
  · exact ⟨_,mr,by unfold level; omega⟩
  · exact ⟨_,ml,by unfold level; omega⟩
  · exact (distinct (by omega)).elim

theorem GuardedRelayResidual.black_cap_new_route
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H < 6*cut.bond.firstLayer)
    (past : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner g) (center w))
    (black : P.part w = false)
    {e : Edge G} (new : ¬selected P r e)
    (nonroot : ∀ g ∈ sides e, cut.bond.shore g = !cut.bond.shore r)
    (above : cut.bond.firstLayer ≤ level P r (src G e))
    (on : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) :
    ∃ (a q : Face G) (b z : Fin n), Inward P r a q b z ∧ Strand P r q (center w) ∧ atVertex z e ∧
      q ∈ sides e ∧ height P r (corner q) = 6*(level P r (src G e)+1) ∧ e ∈ cut.bt := by
  let k := cut.bond.firstLayer
  let D (z : Site G) := H < height P r z
  obtain ⟨_,_,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have rejects {m g : Face G} (gSide : g ∈ sides e) (gh : height P r (corner g) = 6*(level P r (src G e)+1))
      (arm : StrandTraceEdge P r 0 (corner m) e) (sep : ¬Via D (corner m) (center w)) : False := by
    have toM := strand_addition_destination P r new arm gSide (by omega : 6*(k+1) ≤ height P r (corner g)) near
    exact sep (high_join (via_symm toM) (component g (nonroot g gSide)))
  rcases on with fromA|fromB|fromC
  · obtain ⟨g,gSide,gh⟩ := high_side_of_ordered_new P r new
      (cut.walkA.ordered_addition_has_distinct_heights P r (by decide) cut.orderA fromA new)
    rcases record.sourceP P r e fromA with low|arm
    · have h := low g gSide
      have le := le_max_left (level P r u) (level P r v)
      omega
    · exact (rejects gSide gh arm pw).elim
  · obtain ⟨_,_,_,_,caps⟩ := record.caps.sourced
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,edges⟩ := caps.traced
    rcases (edges e fromB).2 with saddle|pArm|tArm|wArm|bridge
    · rcases saddle with atU|atV
      · have same := (atU.same_level P r new).1
        have le := le_max_left (level P r u) (level P r v)
        omega
      · have same := (atV.same_level P r new).1
        have le := le_max_right (level P r u) (level P r v)
        omega
    · obtain ⟨_,g,_,_,_,_,_,gs,gh⟩ := added_strand_target_of_level P r pArm.1 new
      exact (rejects gs gh pArm.1 pw).elim
    · obtain ⟨_,g,_,_,_,_,_,gs,gh⟩ := added_strand_target_of_level P r tArm.1 new
      exact (rejects gs gh tArm.1 tw).elim
    · obtain ⟨a,g,b,z,mv,path,on,gs,gh⟩ := added_strand_target_of_level P r wArm new
      exact ⟨a,g,b,z,mv,path,on,gs,gh,fromB⟩
    · have color := bridge.2 new
      simp [black] at color
  · have ord : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
        List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
    obtain ⟨g,gSide,gh⟩ := high_side_of_ordered_new P r new
      ((cut.walkC.reverse P r).ordered_addition_has_distinct_heights P r (by decide) ord (List.mem_reverse.mpr fromC) new)
    rcases record.sourceT P r e fromC with low|arm
    · have h := low g gSide
      have le := le_max_right (level P r u) (level P r v)
      omega
    · exact (rejects gSide gh arm tw).elim

#print axioms GuardedRelayResidual.black_cap_new_route

end HeZhang.FacialMap.Sphere.Branch222
