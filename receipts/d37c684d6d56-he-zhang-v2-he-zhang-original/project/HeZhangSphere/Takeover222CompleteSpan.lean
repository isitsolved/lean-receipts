import HeZhangSphere.Takeover222CompleteLowerMatching

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private old_new_load from HeZhangSphere.Branch222FractionalCutGate
open private peer_absent upper_zero_face from HeZhangSphere.Takeover222HalfRepairLower
open private old_source_rhombus from HeZhangSphere.Branch222RelayLowerEars
open private Branch222.RelayWalk.last_slot from HeZhangSphere.Branch222FractionalCutTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The second source ray has the same strictly increasing gate values. -/
theorem RankedSquareHalfRepair.lower_gate_rise_c {A B C : List (List (Fin n))}
    {q t : Face G} {d : SameHeightHalfRepairCase P r q t} (rep : RankedSquareHalfRepair P r A B d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    {j : ℕ} (early : j+1 ≤ d.layer)
    (lower : SourceRhombusOnWalk P r j rep.downC.vertices rep.downC.edges)
    (upper : SourceRhombusOnWalk P r (j+1) rep.downC.vertices rep.downC.edges) :
    rep.potential upper.white = rep.potential lower.white+1 := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root0 : c r = 0 := by simp [c,classColor,ra]
  have q0 := (saddle_root_color P r c proper qs).trans root0
  have t0 := (saddle_root_color P r c proper ts).trans root0
  have peak0 := (d.moveQ.same_color P r c proper).symm.trans q0
  have color : c upper.start = 0 := (fan_root_color P r c proper upper.fan).trans root0
  have absent := peer_absent P r (by decide) (by decide) qt.symm rep.downC rep.downB
    (Nat.succ_pos j) early upper.startSlot color
  obtain ⟨p,x,hp,arm⟩ := rep.downC.arm (j+1) early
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
    obtain ⟨x,y,atX,_,side,_⟩ := rep.downC.walk.edge_slot P r upper.newSlot
    have eq := Option.some.inj (atX.symm.trans upper.startSlot)
    simp [side,eq]
  have newLoad : load P rep.potential upper.newEdge = 1 := by
    obtain ⟨_,_,_,_,_,tag⟩ := source_edge_slot P r (by decide) rep.downC.walk rep.downC.rank upper.newSlot
    have loads (e : Edge G) : load P rep.potential e = load P (initial P r) e +
        toggle P r rep.downC.edges e + toggle P r (rep.upB.edges ++ rep.upC.edges) e +
        toggle P r rep.downB.edges e := by rw [rep.grouped_loads P r]; ring
    exact old_new_load P r rep.binary loads
      (tag.elim And.left (fun h => by omega)) (List.mem_iff_getElem?.mpr ⟨_,upper.newSlot⟩)
  have others (e : Edge G) (on : upper.start ∈ sides e)
      (old : e ≠ lower.oldEdge) (new : e ≠ upper.newEdge) :
      load P rep.potential e = load P (initial P r) e := by
    have noA : e ∉ rep.downC.edges := by
      intro eOn
      rcases rep.downC.walk.incident_indices P r rep.downC.simple upper.startSlot eOn on with next|⟨l,ls,prev⟩
      · exact new (Option.some.inj (next.symm.trans upper.newSlot))
      · obtain rfl : l = 2*j+1 := by omega
        exact old (Option.some.inj (prev.symm.trans lower.oldSlot))
    have noB : e ∉ rep.upB.edges := fun mem =>
      (upper_zero_face P r (by decide) peak0 t0 rep.upB mem on color).elim noPeak noT
    have noC : e ∉ rep.downB.edges := fun mem => absent (rep.downB.walk.edges_on P r c 0 1 mem on)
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
  simp only [toggle,if_neg (unused rep.downC.walk),if_neg (unused rep.downB.walk),
    if_neg (unused rep.upB.walk),if_neg (unused rep.upC.walk),add_zero] at changed
  obtain ⟨hb,hw,_,_⟩ := Branch411.arrival_levels P r upper.fan upper.arrival
  rcases ends with ⟨l,h⟩|⟨l,h⟩ <;>
    simp [load,initial,l,h,hb,hw,upper.fan.1,upper.arrival.wedge.2.1] at changed <;> linarith

private theorem black_endpoint_high {q : Face G} {e : Edge G}
    (old : selected P r e) (qOn : q ∈ sides e) :
    ∃ b ∈ highs P r q false, atVertex b e := by
  obtain ⟨srcOn,dstOn⟩ := side_contains qOn
  have hq := selected_at_height P r old qOn
  have adj := adjacent G e.val
  change dst G e ∈ G.neighbors (src G e) at adj
  change level P r (src G e) ≠ level P r (dst G e) at old
  have high {b : Fin n} (bq : b ∈ q.val) (black : P.part b = false)
      (lev : height P r (corner q) = 6*level P r b) : b ∈ highs P r q false := by
    have rad := height_of_radius P r bq
    simp [phase,black] at rad
    have congr := height_mod P r (center b)
    simp [phase,black] at congr
    unfold level at lev
    exact (high_mem P r).mpr ⟨bq,black,by omega⟩
  cases col : P.part (src G e)
  · have data := (level_step r adj col).resolve_left old
    exact ⟨src G e,high srcOn col (hq.trans (congrArg (6*·) (max_eq_left (by omega)))),Or.inl rfl⟩
  · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,col]
    have data := (level_step r (G.symmetric _ _ adj) black).resolve_left old.symm
    exact ⟨dst G e,high dstOn black (hq.trans (congrArg (6*·) (max_eq_right (by omega)))),Or.inr rfl⟩

private theorem black_ge_adjacent_white {f : Fin n → ℚ} (bin : Binary P f)
    {b w : Fin n} (black : P.part b = false) (white : P.part w = true)
    (bw : w ∈ G.neighbors b) : f w ≤ f b := by
  let e := undirected (dartOf G bw)
  have pair : e.val.val = edge b w := edge_pair _
  have ends : (src G e = b ∧ dst G e = w) ∨ (src G e = w ∧ dst G e = b) := by
    unfold src dst
    rw [pair]
    unfold edge
    split <;> simp
  have nonneg : 0 ≤ load P f e := by rcases bin e with h|h <;> simp [h]
  rcases ends with ⟨l,u⟩|⟨l,u⟩ <;> simpa [load,l,u,black,white,sub_nonneg] using nonneg

/-- At a saddle, the old selected edges all have repaired potential at
least that of the recorded low white. -/
theorem saddle_selected_ge_low_white (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) {w : Fin n}
    (wedge : LowWedge P r q w) {f : Fin n → ℚ} (bin : Binary P f)
    {e : Edge G} (old : selected P r e) (qOn : q ∈ sides e) :
    ∃ b, atVertex b e ∧ f w ≤ f b := by
  obtain ⟨b,high,atB⟩ := black_endpoint_high P r old qOn
  have touch := (simultaneous_low_wedge_ports P r sq qt qs ts wedge high high).1
  have black := ((high_mem P r).mp high).2.1
  exact ⟨b,atB,black_ge_adjacent_white P bin black wedge.2.1
    (G.symmetric _ _ (touch_adj (List.mem_toFinset.mp q.property) touch))⟩

private theorem source_terminal_old_incident {c : Face G → ZMod 3} {j : ZMod 3} (j0 : j ≠ 0)
    {q : Face G} {k : ℕ} (source : IntegerHalfSource P r c j q k)
    {e : Edge G} (mem : e ∈ source.edges) (old : selected P r e)
    (band : oldEdgeLayer P r e = k+1) : q ∈ sides e := by
  obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨a,b,_,atB,side,tag⟩ := source_edge_slot P r j0.symm source.walk source.rank here
  obtain ⟨_,odd,height⟩ := tag.resolve_left (fun h => h.1 old)
  change oldEdgeLayer P r e = (i+1)/2 at height
  have index : i+1 = source.edges.length := by rw [source.length]; omega
  have finish := Branch222.RelayWalk.last_slot P r source.walk
  rw [←index] at finish
  have same := Option.some.inj (atB.symm.trans finish)
  simp [side,same]

private theorem old_rhombus_white_value {c : Face G → ZMod 3} {j : ZMod 3} (j0 : j ≠ 0)
    {q : Face G} {l k : ℕ} (source : IntegerHalfSource P r c j q l)
    (mv : SourceRhombusOnWalk P r k source.vertices source.edges)
    {f : Fin n → ℚ} {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, BondEdge s e → f (src G e) = h ∧ f (dst G e) = h)
    {e : Edge G} (mem : e ∈ source.edges) (cross : BondEdge s e) (old : selected P r e)
    (band : oldEdgeLayer P r e = k+1) : f mv.white = h := by
  obtain ⟨mOn,mOld,mBand,_,_⟩ := old_source_rhombus P r j0.symm source.walk source.rank mv
  have same := source.once _ mOn mOld e mem old (mBand.trans band.symm)
  have hit : atVertex mv.white e := same ▸ mv.atOld
  exact hit.elim (fun h' => h' ▸ (flat e cross).1) (fun h' => h' ▸ (flat e cross).2)

private theorem rhombus_terminal_wedge {c : Face G → ZMod 3} {j : ZMod 3}
    {q : Face G} {k l : ℕ} (source : IntegerHalfSource P r c j q k)
    (mv : SourceRhombusOnWalk P r l source.vertices source.edges) (final : l = k) :
    LowWedge P r q mv.white := by
  have last := Branch222.RelayWalk.last_slot P r source.walk
  rw [source.length,show 2*(k+1) = 2*l+2 by omega] at last
  have eq := Option.some.inj (mv.finishSlot.symm.trans last)
  exact Eq.mp (congrArg (fun g => LowWedge P r g mv.white) eq) mv.arrival.wedge

/-- An actual matched cut cannot span from the immediately preceding
old layer into the shared saddle layer. Both saddle low whites lie
strictly above the value of such a cut. Every old withdrawal in the
saddle layer has a black endpoint no lower than one of those whites. -/
theorem square_core_no_spanning_bond {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) (rep : RankedSquareHalfRepair P r A B d)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    (preceding : bond.firstLayer = d.layer)
    {e : Edge G} (cross : BondEdge bond.shore e) (old : selected P r e)
    (band : oldEdgeLayer P r e = d.layer+1) : False := by
  classical
  have early : bond.firstLayer < d.layer+1 := by omega
  obtain ⟨a,aOn,b,bOn,_,_,_,pair⟩ := bond.lowPair early
  have aHit := (pair a).mpr (.inl rfl)
  have bHit := (pair b).mpr (.inr rfl)
  obtain ⟨j,jEq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt d.positive)
  obtain ⟨aLow⟩ := rep.downB.moves j (by omega)
  obtain ⟨bLow⟩ := rep.downC.moves j (by omega)
  obtain ⟨aHigh⟩ := rep.downB.moves (j+1) (by omega)
  obtain ⟨bHigh⟩ := rep.downC.moves (j+1) (by omega)
  have aVal := old_rhombus_white_value P r (by decide) rep.downB aLow bond.flat aOn aHit.1 aHit.2.1
    (aHit.2.2.trans (preceding.trans jEq))
  have bVal := old_rhombus_white_value P r (by decide) rep.downC bLow bond.flat bOn bHit.1 bHit.2.1
    (bHit.2.2.trans (preceding.trans jEq))
  have aRise := rep.lower_gate_rise P r part ac bc cc ra qt qs ts (by omega) aLow aHigh
  have bRise := rep.lower_gate_rise_c P r part ac bc cc ra qt qs ts (by omega) bLow bHigh
  have qaLow := rhombus_terminal_wedge P r rep.downB aHigh jEq.symm
  have tbLow := rhombus_terminal_wedge P r rep.downC bHigh jEq.symm
  have noQ (onQ : q ∈ sides e) : False := by
    obtain ⟨x,xe,value⟩ := saddle_selected_ge_low_white P r sq qt qs ts qaLow rep.binary old onQ
    have eq : rep.potential x = bond.band := xe.elim
      (fun h => h ▸ (bond.flat e cross).1) (fun h => h ▸ (bond.flat e cross).2)
    linarith
  have noT (onT : t ∈ sides e) : False := by
    obtain ⟨x,xe,value⟩ := saddle_selected_ge_low_white P r sq qt.symm ts qs tbLow rep.binary old onT
    have eq : rep.potential x = bond.band := xe.elim
      (fun h => h ▸ (bond.flat e cross).1) (fun h => h ▸ (bond.flat e cross).2)
    linarith
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root0 : c r = 0 := by simp [c,classColor,ra]
  have q0 := (saddle_root_color P r c proper qs).trans root0
  have peak0 := (d.moveQ.same_color P r c proper).symm.trans q0
  rcases (relay_crossing P (rep.grouped_loads P r) bond.flat e cross).mp old with ab|mid|ca
  · exact noQ (source_terminal_old_incident P r (by decide) rep.downB ab old band)
  · rcases List.mem_append.mp mid with onB|onC
    · exact noT (rep.upB.walk.selected_at_upper_half_terminal P r (by decide) peak0
        rep.upB.simple rep.upB.ends onB old)
    · exact noQ (rep.upC.walk.selected_at_upper_half_terminal P r (by decide) peak0
        rep.upC.simple rep.upC.ends onC old)
  · exact noT (source_terminal_old_incident P r (by decide) rep.downC ca old band)

#print axioms RankedSquareHalfRepair.lower_gate_rise_c
#print axioms saddle_selected_ge_low_white
#print axioms square_core_no_spanning_bond

end HeZhang.FacialMap.Sphere.Branch222
