import HeZhangSphere.Takeover222HalfRepairReduction
import HeZhangSphere.Branch222FractionalCutGate
import HeZhangSphere.Split222RelayBelow

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private adjacent_old_levels from HeZhangSphere.Sprint222CommonLowInterval
open private old_new_load relay_rank_at_slot from HeZhangSphere.Branch222FractionalCutGate
open private pair_on_path from HeZhangSphere.Branch222Toggle

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem peer_absent {c : Face G → ZMod 3} {i j : ZMod 3} (i0 : i ≠ 0) (j0 : j ≠ 0)
    {q t : Face G} (qt : q ≠ t) {k : ℕ}
    (a : IntegerHalfSource P r c i q k) (b : IntegerHalfSource P r c j t k)
    {l : ℕ} (pos : 0 < l) (le : l ≤ k) {p : Face G}
    (atP : a.vertices[2*l]? = some p) (p0 : c p = 0) : p ∉ b.vertices := by
  intro mem
  obtain ⟨slot,here⟩ := List.mem_iff_getElem?.mp mem
  have rankA := relay_rank_at_slot P r a.rank atP
  have rankB := relay_rank_at_slot P r b.rank here
  have idx : slot = 2*l := by
    simp [relayRank,p0,i0.symm,j0.symm] at rankA rankB
    omega
  obtain ⟨a',x,ha,armA⟩ := a.arm l le
  obtain ⟨b',y,hb,armB⟩ := b.arm l le
  have ea := Option.some.inj (ha.symm.trans atP)
  have eb := Option.some.inj (hb.symm.trans (idx ▸ here))
  subst a'
  subst b'
  have eq := source_rays_disjoint P r pos armA armB
  have endsB : ArmEnds P r a.base t b.white := by rw [eq]; exact b.ending
  exact qt (terminal_unique P r a.ending endsB).1

private theorem upper_zero_face {c : Face G → ZMod 3} {j : ZMod 3} (j0 : j ≠ 0)
    {g t : Face G} (g0 : c g = 0) (t0 : c t = 0) (up : IntegerHalfUpper P r c j g t)
    {e : Edge G} (mem : e ∈ up.edges) {p : Face G} (on : p ∈ sides e) (p0 : c p = 0) :
    p = g ∨ p = t := by
  obtain ⟨x,y,x0,yj,side⟩ := pair_on_path P r up.walk mem
  have atZero {v : Face G} (inc : v ∈ sides e) (v0 : c v = 0) : v = x := by
    rw [side] at inc
    rcases Finset.mem_insert.mp inc with eq|other
    · exact eq
    · obtain rfl := Finset.mem_singleton.mp other
      exact False.elim (j0 (yj.symm.trans v0))
  rcases up.ends e mem with hg|ht
  · exact .inl ((atZero on p0).trans (atZero hg g0).symm)
  · exact .inr ((atZero on p0).trans (atZero ht t0).symm)

/-- Along the indexed lower walk, consecutive withdrawn gates are at
different values of the actual repaired potential. -/
theorem RankedSquareHalfRepair.lower_gate_rise {A B C : List (List (Fin n))}
    {q t : Face G} {d : SameHeightHalfRepairCase P r q t} (rep : RankedSquareHalfRepair P r A B d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    {j : ℕ} (early : j+1 ≤ d.layer)
    (lower : SourceRhombusOnWalk P r j rep.downB.vertices rep.downB.edges)
    (upper : SourceRhombusOnWalk P r (j+1) rep.downB.vertices rep.downB.edges) :
    rep.potential upper.white = rep.potential lower.white+1 := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root0 : c r = 0 := by simp [c,classColor,ra]
  have q0 := (saddle_root_color P r c proper qs).trans root0
  have t0 := (saddle_root_color P r c proper ts).trans root0
  have peak0 := (d.moveQ.same_color P r c proper).symm.trans q0
  have color : c upper.start = 0 := (fan_root_color P r c proper upper.fan).trans root0
  have absent := peer_absent P r (by decide) (by decide) qt rep.downB rep.downC
    (Nat.succ_pos j) early upper.startSlot color
  obtain ⟨p,x,hp,arm⟩ := rep.downB.arm (j+1) early
  have eq := Option.some.inj (hp.symm.trans upper.startSlot)
  have hStart : height P r (corner upper.start) = 6*(j+1) := eq ▸ Branch600.arm_height P r arm
  have noQ : upper.start ≠ q := fun eq => by rw [eq,d.heightQ] at hStart; omega
  have noT : upper.start ≠ t := fun eq => by rw [eq,d.heightT] at hStart; omega
  have noPeak : upper.start ≠ d.peak := by
    intro eq
    rw [eq] at hStart
    have rise := d.moveQ.rise
    rw [d.heightQ,hStart] at rise
    omega
  have meet : lower.finish = upper.start := by
    have slot := upper.startSlot
    rw [show 2*(j+1) = 2*j+2 by omega] at slot
    exact Option.some.inj (lower.finishSlot.symm.trans slot)
  have newOn : upper.start ∈ sides upper.newEdge := by
    obtain ⟨x,y,atX,_,side,_⟩ := rep.downB.walk.edge_slot P r upper.newSlot
    have eq := Option.some.inj (atX.symm.trans upper.startSlot)
    simp [side,eq]
  have newLoad : load P rep.potential upper.newEdge = 1 := by
    obtain ⟨_,_,_,_,_,tag⟩ := source_edge_slot P r (by decide) rep.downB.walk rep.downB.rank upper.newSlot
    exact old_new_load P r rep.binary (rep.grouped_loads P r)
      (tag.elim And.left (fun h => by omega)) (List.mem_iff_getElem?.mpr ⟨_,upper.newSlot⟩)
  have others (e : Edge G) (on : upper.start ∈ sides e)
      (old : e ≠ lower.oldEdge) (new : e ≠ upper.newEdge) :
      load P rep.potential e = load P (initial P r) e := by
    have noA : e ∉ rep.downB.edges := by
      intro eOn
      rcases rep.downB.walk.incident_indices P r rep.downB.simple upper.startSlot eOn on with next|⟨l,ls,prev⟩
      · exact new (Option.some.inj (next.symm.trans upper.newSlot))
      · obtain rfl : l = 2*j+1 := by omega
        exact old (Option.some.inj (prev.symm.trans lower.oldSlot))
    have noB : e ∉ rep.upB.edges := fun mem =>
      (upper_zero_face P r (by decide) peak0 t0 rep.upB mem on color).elim noPeak noT
    have noC : e ∉ rep.downC.edges := fun mem => absent (rep.downC.walk.edges_on P r c 0 2 mem on)
    have noD : e ∉ rep.upC.edges := fun mem =>
      (upper_zero_face P r (by decide) peak0 q0 rep.upC mem on color).elim noPeak noQ
    simp [rep.loads,toggle,noA,noB,noC,noD]
  have wedge : LowWedge P r upper.start lower.white := meet ▸ lower.arrival.wedge
  have tip := actual_fan_tip_value P r rep.binary upper.fan wedge lower.atOld upper.atNew newOn newLoad others
  let e := undirected (dartOf G upper.arrival.across)
  have pair : e.val.val = edge upper.black upper.white := edge_pair _
  have ends : (src G e = upper.black ∧ dst G e = upper.white) ∨
      (src G e = upper.white ∧ dst G e = upper.black) := by
    unfold src dst
    rw [pair]
    unfold edge
    split <;> simp
  have offA (p : Face G) (on : p ∈ sides e) : c p ≠ 0 := by
    obtain ⟨u,v⟩ := side_contains on
    have bq : upper.black ∈ p.val := ends.elim (fun h => h.1 ▸ u) (fun h => h.2 ▸ v)
    have wq : upper.white ∈ p.val := ends.elim (fun h => h.2 ▸ v) (fun h => h.1 ▸ u)
    intro tag
    have same := around_distinct G c proper bq upper.fan.2.1 (tag.trans color.symm)
    exact upper.arrival.leftOld (same ▸ wq)
  have unused {i : ZMod 3} {x y : Face G} {vs es} (w : RelayWalk P r c 0 i x y vs es) :
      e ∉ es := by
    intro hit
    obtain ⟨p,mem,col⟩ := (w.edge_colors P r hit).1
    exact offA p mem col
  have changed := rep.loads e
  simp only [toggle,if_neg (unused rep.downB.walk),if_neg (unused rep.downC.walk),
    if_neg (unused rep.upB.walk),if_neg (unused rep.upC.walk),add_zero] at changed
  obtain ⟨hb,hw,_,_⟩ := Branch411.arrival_levels P r upper.fan upper.arrival
  rcases ends with ⟨l,h⟩|⟨l,h⟩ <;>
    simp [load,initial,l,h,hb,hw,upper.fan.1,upper.arrival.wedge.2.1] at changed <;> linarith

/-- Below the saddles a missed bond crosses withdrawn old support in
at most one original layer. -/
theorem RankedSquareHalfRepair.lower_crossed_layer_unique {A B C : List (List (Fin n))}
    {q t : Face G} {d : SameHeightHalfRepairCase P r q t} (rep : RankedSquareHalfRepair P r A B d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    {e a : Edge G} (eCross : BondEdge bond.shore e) (aCross : BondEdge bond.shore a)
    (eOld : selected P r e) (aOld : selected P r a)
    (eLow : oldEdgeLayer P r e < d.layer+1) (aLow : oldEdgeLayer P r a < d.layer+1) :
    oldEdgeLayer P r e = oldEdgeLayer P r a := by
  classical
  have nonzero {x : Edge G} (old : selected P r x) : oldEdgeLayer P r x ≠ 0 := by
    unfold oldEdgeLayer
    change level P r (src G x) ≠ level P r (dst G x) at old
    omega
  obtain ⟨i,ei⟩ := Nat.exists_eq_succ_of_ne_zero (nonzero eOld)
  obtain ⟨j,aj⟩ := Nat.exists_eq_succ_of_ne_zero (nonzero aOld)
  let rhombus (l : ℕ) (hl : l ≤ d.layer) :=
    Classical.choice (rep.downB.moves l hl)
  have rise (l : ℕ) (hl : l ≤ d.layer) :
      rep.potential (rhombus l hl).white =
        rep.potential (rhombus 0 (Nat.zero_le _)).white + l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [rep.lower_gate_rise P r part ac bc cc ra qt qs ts hl
        (rhombus l (by omega)) (rhombus (l+1) hl),ih (by omega)]
      push_cast
      ring
  have gate {x : Edge G} (cross : BondEdge bond.shore x) (old : selected P r x)
      {l : ℕ} (early : l+1 < d.layer+1) (layer : oldEdgeLayer P r x = l+1) :
      rep.potential (rhombus l (by omega)).white = bond.band := by
    obtain ⟨b,bOn,c,cOn,_,_,_,exactly⟩ := relay_bond_low_layer_pair P r
      (rep.grouped_loads P r) bond.flat rep.downB.once rep.downC.once
      (fun e mem sel => (rep.upper_removal_layer P r part ac bc cc ra qs e mem sel).ge)
      early cross old layer
    have hit := (exactly b).mpr (Or.inl rfl)
    let tr := rhombus l (by omega)
    obtain ⟨_,_,_,_,_,tag⟩ := source_edge_slot P r (by decide) rep.downB.walk rep.downB.rank tr.oldSlot
    obtain ⟨trOld,_,trLayer⟩ := tag.resolve_left (fun h => by omega)
    have trOn : tr.oldEdge ∈ rep.downB.edges := List.mem_iff_getElem?.mpr ⟨_,tr.oldSlot⟩
    have band : oldEdgeLayer P r tr.oldEdge = l+1 := trLayer.trans (by omega)
    have same := rep.downB.once _ trOn trOld b bOn hit.2.1 (band.trans hit.2.2.symm)
    have vals := bond.flat b hit.1
    rcases tr.atOld with h|h
    · exact (congrArg rep.potential ((congrArg (src G) same).symm.trans h)).symm.trans vals.1
    · exact (congrArg rep.potential ((congrArg (dst G) same).symm.trans h)).symm.trans vals.2
  have x := (rise i (by omega)).symm.trans (gate eCross eOld (by omega) ei)
  have y := (rise j (by omega)).symm.trans (gate aCross aOld (by omega) aj)
  have eq : (i : ℚ) = j := by linarith
  have same : i = j := by exact_mod_cast eq
  exact ei.trans ((congrArg (·+1) same).trans aj.symm)

/-- The first crossed layer is positive, and the bond has no
crossed old support above the common saddle layer. -/
theorem RankedSquareHalfRepair.first_layer_range {A B C : List (List (Fin n))}
    {q t : Face G} {d : SameHeightHalfRepairCase P r q t} (rep : RankedSquareHalfRepair P r A B d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (qs : 2 ≤ arity P r q)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1)) :
    0 < bond.firstLayer ∧ bond.firstLayer ≤ d.layer+1 := by
  obtain ⟨e,et,eh,old,layer,_⟩ := bond.firstCrossings true
  have diff : bond.shore (tail P e) ≠ bond.shore (head P e) := by simp [et,eh]
  have cross : BondEdge bond.shore e := by
    cases co : P.part (src G e) <;> simpa [BondEdge,tail,head,co,ne_comm] using diff
  have limit := rep.crossed_layer_le P r part ac bc cc ra qs bond cross old
  refine ⟨?_,layer ▸ limit⟩
  unfold oldEdgeLayer at layer
  change level P r (src G e) ≠ level P r (dst G e) at old
  omega

open Classical in
/-- Below the last layer, an actual matched omission either stays in
two consecutive old vertex levels and satisfies the matching rollback
bound, or reaches the saddle layer from the immediately preceding one. -/
theorem RankedSquareHalfRepair.lower_matching_residual {A B C : List (List (Fin n))}
    {q t : Face G} {d : SameHeightHalfRepairCase P r q t} (rep : RankedSquareHalfRepair P r A B d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    (below : bond.firstLayer < d.layer+1) :
    let s := bond.shore
    let k := bond.firstLayer
    let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
    let R := highShore P r S k
    let lost := (matchingPorts R bond.matching).filter (fun x => ¬ Strict S (!S r) (bond.matching.mate x))
    ((∀ e : Edge G, BondEdge s e →
        (k-1 ≤ level P r (src G e) ∧ level P r (src G e) ≤ k) ∧
        (k-1 ≤ level P r (dst G e) ∧ level P r (dst G e) ≤ k)) ∧
      BoundaryAt S (level P r) k ∧
      boundaryLength (G := G) R ≤ 3 * ((lowWhites P r S k).card + lost.card) ∧
      (∀ x ∈ lost, P.part (bond.matching.mate x) = true ∧ level P r (bond.matching.mate x) = k ∧
        Strict s (!s r) (bond.matching.mate x) ∧
        ∃ g : Face G, bond.matching.mate x ∈ g.val ∧ height P r (corner g) = 6*k ∧ s g = !s r) ∧
      (boundaryLength (G := G) R = 9 →
        lost.Nonempty ∧
          (∑ y : Fin n, if Strict s (!s r) y ∧ ¬ Strict S (!S r) y then
            (if P.part y then (1 : ℤ) else -1) else 0) = 3 - ((lowWhites P r S k).card : ℤ))) ∨
    (k = d.layer ∧ ∀ b : Bool, ∃ e : Edge G,
      s (tail P e) = b ∧ s (head P e) = !b ∧ selected P r e ∧
      oldEdgeLayer P r e = d.layer+1 ∧
      (e ∈ rep.downB.edges ∨ e ∈ rep.upB.edges ++ rep.upC.edges ∨ e ∈ rep.downC.edges)) := by
  classical
  obtain ⟨a,atA,ahA,old,layer,_⟩ := bond.firstCrossings true
  have diff : bond.shore (tail P a) ≠ bond.shore (head P a) := by simp [atA,ahA]
  have crossA : BondEdge bond.shore a := by
    cases co : P.part (src G a) <;> simpa [BondEdge,tail,head,co,ne_comm] using diff
  have unique (e : Edge G) (cross : BondEdge bond.shore e) (sel : selected P r e)
      (low : oldEdgeLayer P r e < d.layer+1) : oldEdgeLayer P r e = bond.firstLayer :=
    (rep.lower_crossed_layer_unique P r part ac bc cc ra qt qs ts bond
      cross crossA sel old low (layer ▸ below)).trans layer
  dsimp only
  rcases lower_relay_matching_residual P r sq (rep.grouped_loads P r) bond below unique with bounded|span
  · exact .inl bounded
  · exact .inr ⟨by omega,span.2⟩

/-- A bond whose first withdrawal is at the shared saddle layer stays
within the two old vertex levels incident to that layer. -/
theorem RankedSquareHalfRepair.terminal_boundary {A B C : List (List (Fin n))}
    {q t : Face G} {d : SameHeightHalfRepairCase P r q t} (rep : RankedSquareHalfRepair P r A B d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (qs : 2 ≤ arity P r q)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    (top : bond.firstLayer = d.layer+1) :
    ∀ e : Edge G, BondEdge bond.shore e →
      (d.layer ≤ level P r (src G e) ∧ level P r (src G e) ≤ d.layer+1) ∧
      (d.layer ≤ level P r (dst G e) ∧ level P r (dst G e) ≤ d.layer+1) := by
  obtain ⟨a,atA,ahA,aOld,aLayer,_⟩ := bond.firstCrossings true
  have diff : bond.shore (tail P a) ≠ bond.shore (head P a) := by simp [atA,ahA]
  have aCross : BondEdge bond.shore a := by
    cases co : P.part (src G a) <;> simpa [BondEdge,tail,head,co,ne_comm] using diff
  have aStep := adjacent_old_levels P r a
  change max (level P r (src G a)) (level P r (dst G a)) = bond.firstLayer at aLayer
  have aLo : d.layer ≤ level P r (src G a) := by omega
  have aHi : level P r (src G a) < d.layer+2 := by omega
  intro e cross
  have srcLo : d.layer ≤ level P r (src G e) := by
    apply le_of_not_gt
    intro lo
    obtain ⟨x,xc,xo,xk⟩ := bond_crosses_intermediate_old_layer P r bond.nonempty bond.proper
      bond.insideConnected bond.outsideConnected cross aCross lo aLo
    have first := bond.first x xc xo
    change oldEdgeLayer P r x = d.layer at xk
    omega
  have srcHi : level P r (src G e) ≤ d.layer+1 := by
    apply le_of_not_gt
    intro hi
    obtain ⟨x,xc,xo,xk⟩ := bond_crosses_intermediate_old_layer P r bond.nonempty bond.proper
      bond.insideConnected bond.outsideConnected aCross cross aHi hi
    have limit := rep.crossed_layer_le P r part ac bc cc ra qs bond xc xo
    change oldEdgeLayer P r x = d.layer+2 at xk
    omega
  refine ⟨⟨srcLo,srcHi⟩,?_,?_⟩
  · apply le_of_not_gt
    intro lo
    have old : selected P r e := by
      change level P r (src G e) ≠ level P r (dst G e)
      omega
    have lower := bond.first e cross old
    have delta := adjacent_old_levels P r e
    change bond.firstLayer ≤ max (level P r (src G e)) (level P r (dst G e)) at lower
    omega
  · apply le_of_not_gt
    intro hi
    have old : selected P r e := by
      change level P r (src G e) ≠ level P r (dst G e)
      omega
    exact (not_le_of_gt hi) ((le_max_right _ _).trans
      (rep.crossed_layer_le P r part ac bc cc ra qs bond cross old))

#print axioms RankedSquareHalfRepair.terminal_boundary
#print axioms RankedSquareHalfRepair.first_layer_range
#print axioms RankedSquareHalfRepair.lower_matching_residual
#print axioms RankedSquareHalfRepair.lower_gate_rise
#print axioms RankedSquareHalfRepair.lower_crossed_layer_unique

end HeZhang.FacialMap.Sphere.Branch222
