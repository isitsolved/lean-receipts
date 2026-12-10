import HeZhangSphere.RelayNight222MiddleRim
import HeZhangSphere.Takeover222RelayBuildClosure

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330
open private arrival_eq from HeZhangSphere.Branch330Fraction
open private relay_rank_at_slot source_corner_absent_from_peer color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private low_of_fan fan_unique_of_low from HeZhangSphere.Branch222FractionalCutRays
open private equal_third_corner_unique from HeZhangSphere.Split222RelayBetweenCentered

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem third_stop_arrival {c : Face G → ZMod 3}
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {base u : Fin n} {q : Face G} {k : ℕ} (th : Third P r q u)
    (heightQ : height P r (corner q) = 6*(k+1))
    (stop : StopsAt P r base (center u))
    {d : Face G} {x : Fin n} (stem : Arm P r base k d x) :
    ∃ z, Arrival P r d x q z := by
  obtain ⟨j,p,b,arm,terminal⟩ := stop
  cases terminal with
  | @third t y _ arr other =>
    have same := around_distinct G c proper th.incident other.incident
      ((third_base_color P r th c proper).trans (third_base_color P r other c proper).symm)
    subst t
    have jEq : j = k := by have := arm_height P r arm; have := arr.unitRise; omega
    subst j
    obtain ⟨rfl,rfl⟩ := Arm.deterministic P r arm stem
    exact ⟨y,arr⟩
  | twoThirds two =>
    have w : P.part u = true := by simp [P.cross _ _ two.across,two.fan.1]
    simp [th.black] at w

private theorem relay_night_terminal_slot
    {c : Face G → ZMod 3} (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {base u : Fin n} {q d : Face G} {x : Fin n} {k : ℕ} (th : Third P r q u)
    (heightQ : height P r (corner q) = 6*(k+1)) (pos : 0 < k)
    (stop : StopsAt P r base (center u)) (stem : Arm P r base k d x)
    {vs es} (move : SourceRhombusOnWalk P r k vs es) (mark : vs[2*k]? = some d) :
    move.finish = q := by
  have sd : move.start = d := Option.some.inj (move.startSlot.symm.trans mark)
  have xb : move.black = x := by
    have high := stem.fan P r
    have h : Fan P r d move.black := sd ▸ move.fan
    by_contra ne
    have qr : d ≠ r := by
      intro eq
      have dh := arm_height P r stem
      rw [eq,root_height] at dh
      omega
    obtain ⟨z,zOn,w,lo⟩ := low_of_fan P r high qr
    exact ne (fan_unique_of_low P r h high zOn w lo)
  obtain ⟨z,arr⟩ := third_stop_arrival P r proper th heightQ stop stem
  have found : Arrival P r d x move.finish move.white := sd ▸ xb ▸ move.arrival
  exact (arrival_eq P r (stem.fan P r) found arr).1

private theorem terminal_white_at_source_finish
    {f : Fin n → ℚ} {ab bt ca : List (Edge G)} (bin : Binary P f)
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    {c : Face G → ZMod 3} {i j : ZMod 3}
    (ni : (0 : ZMod 3) ≠ i) (nj : (0 : ZMod 3) ≠ j)
    {p t : Face G} {va vb vc : List (Face G)}
    (wa : RelayWalk P r c 0 i r p va ab) (wb : RelayWalk P r c i j p t vb bt)
    (wc : RelayWalk P r c j 0 t r vc ca) (nd : va.Nodup)
    (ord : va.map (relayRank P r c i) = List.range' 1 (ab.length+1))
    {k : ℕ} (move : SourceRhombusOnWalk P r k va ab)
    (color : c move.finish = 0) (off : move.finish ∉ vc) (unit : occupancyQ P f move.finish = 1)
    {x : Fin n} (on : x ∈ move.finish.val) :
    f move.white ≤ f x := by
  apply relay_night_terminal_white_le P r bin unit move.arrival.wedge move.atOld ?_ on
  intro e on old different
  have noA : e ∉ ab := by
    intro mem
    rcases wa.incident_indices P r nd move.finishSlot mem on with next | ⟨j,jEq,previous⟩
    · obtain ⟨_,_,_,_,_,tag⟩ := source_edge_slot P r ni wa ord next
      exact tag.elim (fun h => h.1 old) (fun h => by omega)
    · obtain rfl : j = 2*k+1 := by omega
      exact different (Option.some.inj (previous.symm.trans move.oldSlot))
  have noB : e ∉ bt := by
    intro mem
    rcases color_on_walk_edge P r wb mem on with h | h
    · exact ni (color.symm.trans h)
    · exact nj (color.symm.trans h)
  have noC : e ∉ ca := fun mem => off (wc.edges_on P r c j 0 mem on)
  simp [loads,toggle,noA,noB,noC]

private theorem guarded_source_gate_rise
    {f : Fin n → ℚ} {ab bt ca : List (Edge G)} (bin : Binary P f)
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e)) (r0 : c r = 0)
    {i j : ZMod 3} (ni : (0 : ZMod 3) ≠ i) (nj : (0 : ZMod 3) ≠ j)
    {p t : Face G} {va vb vc : List (Face G)}
    (wa : RelayWalk P r c 0 i r p va ab) (wb : RelayWalk P r c i j p t vb bt)
    (wc : RelayWalk P r c j 0 t r vc ca) (nd : va.Nodup)
    (ord : va.map (relayRank P r c i) = List.range' 1 (ab.length+1))
    {k : ℕ} (pos : 0 < k) (lower : SourceRhombusOnWalk P r (k-1) va ab)
    (upper : SourceRhombusOnWalk P r k va ab)
    (start : height P r (corner upper.start) = 6*k) (off : upper.start ∉ vc)
    {allowed : Edge G → Prop} (guard : ∀ e ∈ bt, RelayGateAbove P r (k+1) allowed e)
    (oldOnly : ∀ e, allowed e → selected P r e) :
    f upper.white = f lower.white + 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change SourceRhombusOnWalk P r j va ab at lower
  let e := undirected (dartOf G upper.arrival.across)
  have ends : (src G e = upper.black ∧ dst G e = upper.white) ∨
      (src G e = upper.white ∧ dst G e = upper.black) := by
    have pair : e.val.val = edge upper.black upper.white := edge_pair _
    unfold src dst
    rw [pair]
    unfold edge
    split <;> simp
  obtain ⟨bLevel,wLevel,_,_⟩ := Branch411.arrival_levels P r upper.fan upper.arrival
  have notOld : ¬selected P r e := by
    rcases ends with ⟨l,h⟩ | ⟨l,h⟩ <;> simp [selected,l,h,bLevel,wLevel]
  have notOn : e ∉ bt := by
    intro mem
    rcases guard e mem with own | ⟨g,ge,high⟩
    · exact notOld (oldOnly e own)
    · obtain ⟨srcOn,dstOn⟩ := side_contains ge
      have bg : upper.black ∈ g.val := ends.elim (fun h => h.1 ▸ srcOn) (fun h => h.2 ▸ dstOn)
      have wg : upper.white ∈ g.val := ends.elim (fun h => h.2 ▸ dstOn) (fun h => h.1 ▸ srcOn)
      have rise := upper.fan.2.2 g bg (fun eq => upper.arrival.leftOld (eq ▸ wg))
      omega
  simpa only [e,if_neg notOn,sub_zero] using
    source_gate_step_across_middle P r bin loads proper r0 ni nj
      wa nd wb wc ord lower upper off

/-- A matched omission cannot span the last lower layer and the common
saddle floor. The first source gate has strictly smaller repaired
potential than the terminal low white. The actual BC withdrawal at its
saddle would force the saddle center to have the first gate's value. -/
theorem GuardedRelayResidual.no_spanning_cut_of_source_trace
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {u v w : Fin n} {p t : Face G} {baseA baseC : Fin n}
    (different : u ≠ v) (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (stopA : StopsAt P r baseA (center u)) (stopC : StopsAt P r baseC (center v))
    (traceA : ∀ j < level P r u, ∃ q b, cut.va[2*j]? = some q ∧ Arm P r baseA j q b)
    (traceC : ∀ j < level P r v, ∃ q b, cut.vc.reverse[2*j]? = some q ∧ Arm P r baseC j q b)
    (movesA : ∀ j, j+1 ≤ level P r u → Nonempty (SourceRhombusOnWalk P r j cut.va cut.ab))
    (movesC : ∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j cut.vc.reverse cut.ca.reverse))
    (onceA : OneRemovalPerLayer P r cut.ab)
    (next : cut.bond.firstLayer+1 = min (level P r u) (level P r v))
    (hit : ∃ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = min (level P r u) (level P r v)) : False := by
  classical
  let k := cut.bond.firstLayer
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have early : k < min (level P r u) (level P r v) := by omega
  obtain ⟨a,aOn,_,_,_,_,_,lowPair⟩ := cut.bond.lowPair early
  obtain ⟨aCross,aOld,aBand⟩ := (lowPair a).mpr (.inl rfl)
  change oldEdgeLayer P r a = k at aBand
  have pos : 0 < k := by
    unfold oldEdgeLayer at aBand
    unfold selected at aOld
    omega
  obtain ⟨same,d,_,e,_,du,ev,_,_,_,pair⟩ := cut.spanningPair next hit
  obtain ⟨dCross,dOld,dBand⟩ := (pair d).mpr (.inl rfl)
  obtain ⟨_,eOld,eBand⟩ := (pair e).mpr (.inr rfl)
  obtain ⟨q,qu,hq⟩ := mixed_centered_old_third P r first.port du dOld
  obtain ⟨z,zv,hz⟩ := mixed_centered_old_third P r second.port ev eOld
  rw [dBand,←next] at hq
  rw [eBand,←next] at hz
  have qz : q ≠ z := fun eq => different (equal_third_corner_unique P r qu (eq ▸ zv))
  obtain ⟨g,x,gSlot,stemA⟩ := traceA k (by omega)
  obtain ⟨m,y,mSlot,stemC⟩ := traceC k (by omega)
  obtain ⟨lower⟩ := movesA (k-1) (by omega)
  obtain ⟨upper⟩ := movesA k (by omega)
  obtain ⟨other⟩ := movesC k (by omega)
  have upperQ := relay_night_terminal_slot P r proper qu hq pos stopA stemA upper gSlot
  have otherZ := relay_night_terminal_slot P r proper zv hz pos stopC stemC other mSlot
  have gStart : upper.start = g := Option.some.inj (upper.startSlot.symm.trans gSlot)
  have g0 : c g = 0 := (fan_root_color P r c proper (stemA.fan P r)).trans r0
  have gOff : upper.start ∉ cut.vc := gStart ▸ source_corner_absent_from_peer P r
    (by decide) (by decide) cut.orderA cut.orderC different stopA stopC pos stemA stemC gSlot mSlot g0
  have q0 : c q = 0 := (third_base_color P r qu c proper).trans r0
  have qOff : q ∉ cut.vc := by
    intro on
    obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr on)
    have rank := relay_rank_at_slot P r cut.orderC here
    change relayRank P r c 2 q = 1+i at rank
    have index : i = 2*k+2 := by
      have ht := hq
      change height P r (corner q) = 6*(k+1) at ht
      simp only [relayRank,q0,ht,show (0 : ZMod 3) ≠ 2 by decide,if_false] at rank
      omega
    subst i
    have eq := Option.some.inj (here.symm.trans other.finishSlot)
    exact qz (eq.trans otherZ)
  obtain ⟨lowerOn,lowerOld,lowerBand⟩ := source_rhombus_old_layer P r (by decide)
    cut.walkA cut.orderA lower
  have lowerEq := onceA _ lowerOn lowerOld _ aOn aOld (by
    change oldEdgeLayer P r lower.oldEdge = oldEdgeLayer P r a
    omega)
  have lowAt := lowerEq ▸ lower.atOld
  have valueAt {b : Fin n} {h : Edge G} (on : atVertex b h)
      (cross : cut.bond.shore (left G h) ≠ cut.bond.shore (right G h)) :
      cut.F b = cut.bond.band :=
    on.elim (fun eq => eq ▸ (cut.bond.flat h cross).1) (fun eq => eq ▸ (cut.bond.flat h cross).2)
  have lowValue := valueAt lowAt aCross
  have centerValue := valueAt du dCross
  have rise := guarded_source_gate_rise P r cut.binary cut.loads proper r0 (by decide) (by decide)
    cut.walkA cut.walkB cut.walkC cut.simpleA cut.orderA pos lower upper
    (gStart ▸ arm_height P r stemA) gOff (next.symm ▸ cut.gate) (fun _ h => h.1)
  have minValue := terminal_white_at_source_finish P r cut.binary cut.loads (by decide) (by decide)
    cut.walkA cut.walkB cut.walkC cut.simpleA cut.orderA upper
    (upperQ ▸ q0) (upperQ ▸ qOff) (cut.unit _) (upperQ ▸ qu.incident)
  linarith

#print axioms GuardedRelayResidual.no_spanning_cut_of_source_trace

end HeZhang.FacialMap.Sphere.Branch222
