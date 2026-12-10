import HeZhangSphere.RelayNight222MiddleFloorWhiteDouble

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private white_opposite_wedge_unique third_neighbor_low_flanks
  from HeZhangSphere.RelayNight222MiddlePortRim
open private peak_black_incident_selected from HeZhangSphere.RelayNight222MiddleWaypoints
open private load_edge_at_black_white from HeZhangSphere.Takeover222CompleteBlackTerminal
open private strand_added_height_differs from HeZhangSphere.RelayNight222MiddleTrace
open private ordered_member_above from HeZhangSphere.RelayNight222MiddleBetween
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At a narrow successor rim, any incident local middle addition
meets the white opposite the high wedge. An exterior source can also
meet the rim if it belongs to its own original exterior component. -/
theorem GuardedRelayResidual.same_first_narrow_rise
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t g : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (gh : height P r (corner g) = 6*(k+1))
    {b x : Fin n} (wedge : HighWedge P r g b) (xg : x ∈ g.val) (white : P.part x = true)
    (flank : ∀ y, Touch g.val x y → height P r (center y) < height P r (corner g))
    (gateA : (¬Via (fun z => 6*k+4 < height P r z) (corner g) (corner p)) ∨
      ∃ q, Third P r q u)
    (gateC : (¬Via (fun z => 6*k+4 < height P r z) (corner g) (corner t)) ∨
      ∃ q, Third P r q v) :
    cut.F b = cut.F x+1 := by
  let c := classColor (G := G) A B
  let D (z : Site G) := 6*k+4 < height P r z
  have gD : D (corner g) := by dsimp [D]; omega
  have reg : arity P r g = 1 := by
    have gr : g ≠ r := by intro eq; rw [eq,root_height] at gh; omega
    have off {q : Face G} (zero : arity P r q = 0) (eq : g = q) : False :=
      Nat.lt_asymm wedge.high (zero_arity_centers P r gr (eq.symm ▸ zero) _ wedge.onFace)
    exact (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).1
      g gr (fun eq => off first.integer eq) (fun eq => off second.integer eq)
  have fromThird {v : Fin n} {q : Face G} (th : Third P r q v) (lev : level P r v = k)
      {e : Edge G} (on : g ∈ sides e) {y : Fin n} (atY : atVertex y e) (adj : y ∈ G.neighbors v) :
      atVertex x e := by
    have yh := endpoints_on_face atY on
    have yWhite : P.part y = true := by simp [P.cross _ _ adj,th.black]
    have qh : height P r (corner q) = 6*k :=
      (Third.corner_height_eq_layer P r th).trans (congrArg (fun j => 6*j) lev)
    have yLow := third_neighbor_low_flanks P r th qh gh adj
    exact (white_opposite_wedge_unique P r wedge xg yh white yWhite flank yLow).symm ▸ atY
  have fromWhite {v : Fin n} {p : Face G} (m : MixedPort P r v p w) (lev : level P r v = k)
      {e : Edge G} (on : g ∈ sides e) (atV : atVertex v e) (col : P.part v = true) :
      atVertex x e := by
    have vg := endpoints_on_face atV on
    have vLow := m.white_high_corner_low_flanks P r col vg lev gh
    exact (white_opposite_wedge_unique P r wedge xg vg white col flank vLow).symm ▸ atV
  have fromLocal {v : Fin n} {p : Face G} (m : MixedPort P r v p w) (lev : level P r v = k)
      {e : Edge G} (on : g ∈ sides e) (new : ¬selected P r e)
      (port : SaddleSidePort P r v w e) : atVertex x e := by
    cases port with
    | third _ _ atY adj _ col _ _ _ _ _ =>
      cases m with
      | third _ _ _ _ th _ _ _ _ => exact fromThird th lev on atY adj
      | twoThirds two _ _ _ _ _ _ =>
        have white := P.cross _ _ two.across
        simp [two.fan.1,col] at white
    | twoThirds _ _ atV _ _ _ col _ _ _ => exact fromWhite m lev on atV col
    | selectedAtBase _ _ old _ => exact (new old).elim
  have fromOuter {v : Fin n} {q : Face G} (lev : level P r v = k)
      {e : Edge G} (on : g ∈ sides e) (new : ¬selected P r e)
      (th : ∃ a, Third P r a v) (trace : RelayNight222SourceDetailed P r v q e) : atVertex x e := by
    obtain ⟨_,third⟩ := th
    rcases trace with low|⟨_,col|⟨y,adj,atY⟩,_⟩|strand
    · have := low g on
      omega
    · simp [third.black] at col
    · exact fromThird third lev on atY adj
    · obtain ⟨a,b,y,z,mv,_,path,hit⟩ := strand
      exact StrandTraceEdge.addition_at_narrow_wedge P r reg wedge xg white flank
        ⟨a,b,y,z,mv,Nat.zero_le _,path,hit⟩ new on
  have ordinary {L : ℕ} {dest : Site G} {e : Edge G} (trace : StrandTraceEdge P r L dest e)
      (new : ¬selected P r e) (on : g ∈ sides e) : atVertex x e := by
    obtain ⟨a,b,y,z,mv,_,rest,edge⟩ := trace
    exact StrandTraceEdge.addition_at_narrow_wedge P r reg wedge xg white flank
      ⟨a,b,y,z,mv,Nat.zero_le _,rest,edge⟩ new on
  obtain ⟨_,_,_,_,_,_,_,bands⟩ := source.ports
  have addedAt (e : Edge G) (new : ¬selected P r e) (on : g ∈ sides e)
      (mem : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) : atVertex x e := by
    rcases mem with ab|bc|ca
    · rcases gateA with absent|th
      · have gIn := cut.walkA.edges_on P r c 0 1 ab on
        exact (absent (ordered_member_above P r (by decide) cut.walkA cut.orderA
          (show 6*k+4 < 6*(k+1) by omega) gIn gh.ge)).elim
      · exact fromOuter uk on new th (source.outerA e ab)
    · rcases bands e bc with early|late|bridge
      · rcases early with port|outer|inner
        · exact fromLocal first.port uk on new port
        · exact ordinary outer new on
        · exact ordinary inner new on
      · rcases late with port|outer|inner
        · exact fromLocal second.port vk on new port
        · exact ordinary outer new on
        · exact ordinary inner new on
      · have atW := bridge.2 new
        have wg := endpoints_on_face atW on
        have up := first.fractional.1 g wg
        cases col : P.part w
        · exact (new (peak_black_incident_selected P r first.fractional col atW)).elim
        · have inHigh := (high_mem P r).mpr ⟨wg,col,up⟩
          rw [regular_high_wedge_no_high_white P r reg wedge] at inHigh
          exact (List.not_mem_nil inHigh).elim
    · rcases gateC with absent|th
      · have ord : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) :=
          by simpa using cut.orderC
        have gIn := cut.walkC.edges_on P r c 2 0 ca on
        exact (absent (ordered_member_above P r (by decide) (cut.walkC.reverse P r)
          ord (show 6*k+4 < 6*(k+1) by omega) (List.mem_reverse.mpr gIn) gh.ge)).elim
      · exact fromOuter vk on new th (source.outerC e ca)
  exact cut.first_narrow_port_rise P r gh reg wedge xg white addedAt

/-- The across edge of an inward move above the common saddle floor
remains flat in the actual repaired potential. -/
theorem GuardedRelayResidual.same_first_inward_center_flat
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t a g : Face G}
    (first : MixedExit P r u p w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    {b x : Fin n} (move : Inward P r a g b x) (higher : k < level P r b) :
    cut.F b = cut.F x := by
  let d := dartOf G move.across
  let e := undirected d
  have atB : atVertex b e := (dart_incident d).1
  have atX : atVertex x e := (dart_incident d).2
  have same {q : Face G} (on : q ∈ sides e) :
      height P r (corner q) = height P r (corner a) :=
    wedge_corners P r move.start (endpoints_on_face atB on)
  have equal : height P r (corner (left G e)) = height P r (corner (right G e)) :=
    (same (by simp [sides])).trans (same (by simp [sides])).symm
  have ends : (src G e = b ∧ dst G e = x) ∨ (src G e = x ∧ dst G e = b) := by
    unfold src dst e
    rw [edge_pair]
    unfold edge
    split <;> simp [d,dartOf]
  have new : ¬selected P r e := by
    unfold selected
    rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,move.flat]
  have noA : e ∉ cut.ab := fun mem => cut.walkA.ordered_addition_has_distinct_heights P r
    (by decide) cut.orderA mem new equal
  have ordC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  have noC : e ∉ cut.ca := fun mem =>
    (cut.walkC.reverse P r).ordered_addition_has_distinct_heights P r (by decide) ordC
      (List.mem_reverse.mpr mem) new equal
  obtain ⟨_,_,_,_,_,_,_,bands⟩ := source.ports
  have endpoints {y : Fin n} (on : atVertex y e) : y = b ∨ y = x := by
    rcases ends with ⟨l,r⟩|⟨l,r⟩
    · exact on.elim (fun eq => .inl (eq.symm.trans l)) (fun eq => .inr (eq.symm.trans r))
    · exact on.elim (fun eq => .inr (eq.symm.trans l)) (fun eq => .inl (eq.symm.trans r))
  have whiteEndpoint {y : Fin n} (on : atVertex y e) (white : P.part y = true) : y = x :=
    (endpoints on).resolve_left (fun eq => Bool.noConfusion (white.symm.trans (eq.symm ▸ move.start.black)))
  have noLocal {v : Fin n} (lev : level P r v = k) (port : SaddleSidePort P r v w e) : False := by
    cases port with
    | @third a b y side _ yOn _ _ _ yWhite yLevel base _ _ =>
      have yEq := whiteEndpoint yOn yWhite
      have layer := yLevel.trans lev
      have xk : level P r x = k := yEq ▸ layer
      exact (Nat.ne_of_gt higher) (move.flat.trans xk)
    | twoThirds _ _ atV _ _ _ white _ _ _ =>
      have eq := whiteEndpoint atV white
      have xk : level P r x = k := eq ▸ lev
      exact (Nat.ne_of_gt higher) (move.flat.trans xk)
    | selectedAtBase _ _ old _ => exact new old
  have noB : e ∉ cut.bt := by
    intro mem
    rcases bands e mem with early|late|bridge
    · rcases early with port|out|inner
      · exact noLocal uk port
      · exact strand_added_height_differs P r out new equal
      · exact strand_added_height_differs P r inner new equal
    · rcases late with port|out|inner
      · exact noLocal vk port
      · exact strand_added_height_differs P r out new equal
      · exact strand_added_height_differs P r inner new equal
    · rcases endpoints (bridge.2 new) with eq|eq
      · have peak : height P r (center x) < height P r (center b) := by
          have h := first.fractional.2 x (eq.symm ▸ move.across)
          exact h.trans_le (congrArg (fun y => height P r (center y)) eq).le
        have gap := centroid_gap r move.across move.start.black
        have f := move.flat
        have xb := height_mod P r (center b)
        have xx := height_mod P r (center x)
        simp [phase,move.start.black] at xb
        simp [phase,move.white] at xx
        unfold level at f
        omega
      · have peak := first.fractional.1 g (eq.symm ▸ move.target)
        exact Nat.lt_asymm peak (eq.symm ▸ move.whiteLow)
  have live := cut.loads e
  unfold initial at live
  rw [height_load,if_neg new] at live
  simp [toggle,noA,noB,noC] at live
  have diff := load_edge_at_black_white P (F := cut.F) atB atX move.start.black move.white
  linarith

/-- Above the successor corner, every ordinary inward move raises the
next high wedge by one from its own departing black. -/
theorem GuardedRelayResidual.same_first_ordinary_wedge_rises
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t a g : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    {b x z : Fin n} (move : Inward P r a g b x) (higher : k < level P r b)
    (wedge : HighWedge P r g z) : cut.F z = cut.F b+1 := by
  let j := level P r b
  have heightA : height P r (corner a) = 6*j := by
    have mod := height_mod P r (corner a)
    have rad := height_of_radius P r move.start.onFace
    have up := move.start.high
    simp [phase,move.start.black] at mod rad
    dsimp [j]
    unfold level
    omega
  have heightG : height P r (corner g) = 6*(j+1) := by have := move.rise; omega
  have reg : arity P r g = 1 := by
    have gr : g ≠ r := by intro eq; rw [eq,root_height] at heightG; omega
    have off {q : Face G} (zero : arity P r q = 0) (eq : g = q) : False :=
      Nat.lt_asymm wedge.high (zero_arity_centers P r gr (eq.symm ▸ zero) _ wedge.onFace)
    exact (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).1
      g gr (fun eq => off first.integer eq) (fun eq => off second.integer eq)
  have ordinary {L : ℕ} {dest : Site G} {e : Edge G} (trace : StrandTraceEdge P r L dest e)
      (new : ¬selected P r e) (on : g ∈ sides e) : atVertex x e := by
    obtain ⟨a,b,y,z,mv,_,rest,edge⟩ := trace
    exact StrandTraceEdge.addition_at_narrow_wedge P r reg wedge move.target move.white move.flankLow
      ⟨a,b,y,z,mv,Nat.zero_le _,rest,edge⟩ new on
  have outer {v : Fin n} {p : Face G} (lev : level P r v = k) {e : Edge G}
      (trace : RelayNight222SourceDetailed P r v p e) (new : ¬selected P r e) (on : g ∈ sides e) :
      atVertex x e := by
    rcases trace with low|port|strand
    · have := low g on
      omega
    · have := port.2.2 g on
      omega
    · exact ordinary strand new on
  obtain ⟨_,_,_,_,_,_,_,bands⟩ := source.ports
  have addedAt (e : Edge G) (new : ¬selected P r e) (on : g ∈ sides e)
      (mem : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) : atVertex x e := by
    rcases mem with ab|bc|ca
    · exact outer uk (source.outerA e ab) new on
    · rcases bands e bc with early|late|bridge
      · rcases early with port|out|inner
        · have bound := port.height_bound P r g on
          omega
        · exact ordinary out new on
        · exact ordinary inner new on
      · rcases late with port|out|inner
        · have bound := port.height_bound P r g on
          omega
        · exact ordinary out new on
        · exact ordinary inner new on
      · have atW := bridge.2 new
        have wg := endpoints_on_face atW on
        have up := first.fractional.1 g wg
        cases col : P.part w
        · exact (new (peak_black_incident_selected P r first.fractional col atW)).elim
        · have inHigh := (high_mem P r).mpr ⟨wg,col,up⟩
          rw [regular_high_wedge_no_high_white P r reg wedge] at inHigh
          exact (List.not_mem_nil inHigh).elim
    · exact outer vk (source.outerC e ca) new on
  have rise := cut.first_narrow_port_rise P r heightG reg wedge move.target move.white addedAt
  rw [rise,cut.same_first_inward_center_flat P r first source uk vk move higher]

#print axioms GuardedRelayResidual.same_first_narrow_rise
#print axioms GuardedRelayResidual.same_first_inward_center_flat
#print axioms GuardedRelayResidual.same_first_ordinary_wedge_rises

end HeZhang.FacialMap.Sphere.Branch222
