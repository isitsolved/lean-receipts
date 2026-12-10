import HeZhangSphere.Takeover222CompleteLateTwoThirds

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private ordered_member_above from HeZhangSphere.RelayNight222MiddleBetween
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem white_late_high_face_flanks
    {v b : Fin n} {q a g : Face G} (two : TwoThirds P r q b v a)
    {k : ℕ} (vk : level P r v = k)
    (vg : v ∈ g.val) (gHeight : height P r (corner g) = 6*(k+1)) :
    ∀ z, Touch g.val v z → height P r (center z) < height P r (corner g) := by
  obtain ⟨_,j,_,qHeight,vHeight⟩ := two_thirds_trace P r two
  have same : j = k := by unfold level at vk; omega
  rw [same] at qHeight vHeight
  have aHeight := two.low.trans qHeight
  have ga : g ≠ a := fun eq => by rw [eq,aHeight] at gHeight; omega
  obtain ⟨L⟩ := link_exists (G := G) v
  obtain ⟨i,ig⟩ := L.corners g vg
  obtain ⟨l,la⟩ := L.corners a two.opposite
  obtain ⟨m,mb⟩ := L.neighbors b (G.symmetric _ _ two.across)
  have lm : l = m := by
    by_contra ne
    exact two.notShared (la ▸ mb ▸ (neighbor_on_corner L l m).mpr ne)
  have im : i ≠ m := fun eq => ga (ig.symm.trans ((congrArg L.face (eq.trans lm.symm)).trans la))
  intro z touch
  obtain ⟨zj,jz⟩ := L.neighbors z (touch_adj (List.mem_toFinset.mp g.property) touch)
  by_cases eq : zj = m
  · have zEq := jz.symm.trans ((congrArg L.nbr eq).trans mb)
    have bg : b ∈ g.val := ig ▸ mb ▸ (neighbor_on_corner L i m).mpr im
    have bq := height_of_radius P r two.fan.2.1
    have bg' := height_of_radius P r bg
    simp [phase,two.fan.1,qHeight,gHeight] at bq bg'
    rw [zEq,gHeight]
    omega
  · have za : z ∈ a.val := la ▸ jz ▸ (neighbor_on_corner L l zj).mpr (by omega)
    have white : P.part v = true := by simp [P.cross _ _ two.across,two.fan.1]
    have blackZ : P.part z = false := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) touch),white]
    have rad := height_of_radius P r za
    simp [phase,blackZ,aHeight] at rad
    omega

private theorem wedge_is_regular (none : saddles P r = ∅)
    {g : Face G} {b : Fin n} (gr : g ≠ r) (wedge : HighWedge P r g b) :
    arity P r g = 1 := by
  have pos : 0 < arity P r g := by
    by_contra zero
    have eq : arity P r g = 0 := Nat.eq_zero_of_not_pos zero
    exact Nat.lt_asymm wedge.high (zero_arity_centers P r gr eq b wedge.onFace)
  have upper : arity P r g ≤ 1 := by
    by_contra tooMany
    have exceed : 2 ≤ arity P r g := Nat.succ_le_of_lt (Nat.lt_of_not_ge tooMany)
    have mem : g ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,exceed⟩
    rw [none] at mem
    simpa using mem
  omega


private theorem late_white_middle_seed_addition
    {u v w b x : Fin n} {p t q a g : Face G}
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (two : TwoThirds P r q b v a) (peak : CenterPeak P r w)
    (early : level P r u < level P r v) (gHeight : height P r (corner g) = 6*(level P r v+1))
    (regular : arity P r g = 1) (wedge : HighWedge P r g x) (vg : v ∈ g.val)
    {e : Edge G} (new : ¬selected P r e) (gs : g ∈ sides e)
    (record : RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e) :
    atVertex v e := by
  have white : P.part v = true := by simp [P.cross _ _ two.across,two.fan.1]
  have flank := white_late_high_face_flanks P r two rfl vg gHeight
  rcases record.2 with ⟨_,earlyPort|outer|inner⟩ | ⟨_,latePort|outer|inner⟩ | bridge
  · have le := earlyPort.height_bound P r g gs
    omega
  · exact outer.addition_at_narrow_wedge P r regular wedge vg white flank new gs
  · exact inner.addition_at_narrow_wedge P r regular wedge vg white flank new gs
  · cases latePort with
    | third _ _ _ _ _ black _ _ _ _ _ => simp [white] at black
    | twoThirds _ _ atV _ _ _ _ _ _ _ => exact atV
    | selectedAtBase _ _ old _ => exact (new old).elim
  · exact outer.addition_at_narrow_wedge P r regular wedge vg white flank new gs
  · exact inner.addition_at_narrow_wedge P r regular wedge vg white flank new gs
  · have wOn := bridge.2 new
    have wg := endpoints_on_face wOn gs
    have above := peak.1 g wg
    cases color : P.part w
    · obtain ⟨z,wz,_,sel⟩ := edge_at P r wOn
      have lower := peak.2 z wz
      have gap := centroid_gap r wz color
      have wm := height_mod P r (center w)
      have zm := height_mod P r (center z)
      have zw : P.part z = true := by simp [P.cross _ _ wz,color]
      simp [phase,color,zw] at wm zm
      exact (new (sel.mpr (by unfold level; omega))).elim
    · have high := (high_mem P r).mpr ⟨wg,color,above⟩
      rw [regular_high_wedge_no_high_white P r regular wedge] at high
      exact (List.not_mem_nil high).elim

/-- The first narrow face of the late white saddle's common arm
raises the repaired black potential by one above that saddle. -/
theorem GuardedRelayResidual.white_late_inner_rim_rise
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w b : Fin n} {p t q a g : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (two : TwoThirds P r q b v a)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < level P r v)
    (gHeight : height P r (corner g) = 6*(level P r v+1)) (vg : v ∈ g.val)
    (there : Strand P r g (center w)) {x : Fin n}
    (wedge : HighWedge P r g x) : cut.F x = cut.F v+1 := by
  let c := classColor (G := G) A B
  let k := level P r v
  let K := 6*k+4
  have proper := classColor_proper part ac bc cc
  have white : P.part v = true := by simp [P.cross _ _ two.across,two.fan.1]
  have uPast : height P r (center u) ≤ K := by dsimp [K,k]; unfold level at early ⊢; omega
  have vPast : height P r (center v) ≤ K := by
    have mod := height_mod P r (center v)
    simp [phase,white] at mod
    dsimp [K,k]
    unfold level
    omega
  obtain ⟨_,_,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv uPast vPast
  have hi : K < height P r (corner g) := by dsimp [K,k]; omega
  have gr : g ≠ r := by
    intro eq
    rw [eq,root_height] at gHeight
    omega
  have regular := wedge_is_regular P r none gr wedge
  have added (e : Edge G) (new : ¬selected P r e) (gs : g ∈ sides e)
      (on : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) : atVertex v e := by
    rcases on with inA|inB|inC
    · have mem := cut.walkA.edges_on P r c 0 1 inA gs
      have toP := ordered_member_above P r (by decide) cut.walkA cut.orderA
        (show K < 6*(k+1) by dsimp [K]; omega) mem (by omega : 6*(k+1) ≤ height P r (corner g))
      exact (pw (high_join (via_symm toP) (strand_above P r there hi))).elim
    · exact late_white_middle_seed_addition P r two second.fractional early gHeight regular wedge vg new gs
        (record e inB)
    · let back := cut.walkC.reverse P r
      have order : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1
          (cut.ca.reverse.length+1) := by simpa using cut.orderC
      have mem := back.edges_on P r c 0 2 (List.mem_reverse.mpr inC) gs
      have toT := ordered_member_above P r (by decide) back order
        (show K < 6*(k+1) by dsimp [K]; omega) mem (by omega : 6*(k+1) ≤ height P r (corner g))
      exact (tw (high_join (via_symm toT) (strand_above P r there hi))).elim
  exact cut.first_narrow_port_rise P r gHeight regular wedge vg white added

#print axioms GuardedRelayResidual.white_late_inner_rim_rise

end HeZhang.FacialMap.Sphere.Branch222
