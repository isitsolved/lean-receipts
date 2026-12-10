import HeZhangSphere.RelayNight222MiddleFloorBlack
import HeZhangSphere.Branch222WhiteBridge

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private high_join shared_bridge_reaches_peak from HeZhangSphere.Takeover222CompleteHighProvenance
open private bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween
open private third_known_low_face_of_port relay_walk_crosses_face_tag
  from HeZhangSphere.RelayNight222MiddleWaypoints
open private cross_iff_slots from HeZhangSphere.Branch222FractionalCutLowTrace
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem third_narrow_high_port_strand
    {v w x : Fin n} {m p seed : Face G} (link : Link (G := G) v) {a d i : Fin 3}
    (ia : i ≠ a) (id : i ≠ d) (ad : a ≠ d) (third : Third P r (link.face i) v)
    (outer : link.nbr a ∈ seed.val) (outerOff : v ∉ seed.val) (out : Strand P r seed (corner p))
    (shared : ThirdEndpoint P r v (link.nbr d) w)
    {k : ℕ} (vk : level P r v = k) (wHigh : k < level P r w)
    (xm : x ∈ m.val) (vm : v ∉ m.val) (adj : x ∈ G.neighbors v)
    (xk : level P r x = k) :
    (m = seed ∧ x = link.nbr a ∧ Strand P r m (corner p)) ∨
      (x = link.nbr d ∧ Strand P r m (center w)) := by
  obtain ⟨j,jx⟩ := link.neighbors x adj
  have ji : j ≠ i := by
    intro eq
    have low := (third_base_levels P r link i third).2
    rw [←jx,eq] at xk
    omega
  have split : j = a ∨ j = d := (by decide : ∀ i a d j : Fin 3,
    i ≠ a → i ≠ d → a ≠ d → j ≠ i → j = a ∨ j = d) _ _ _ _ ia id ad ji
  rcases split with rfl|rfl
  · have eq : m = seed := Classical.byContradiction (fun ne =>
      vm (other_corners_shared (G.symmetric _ _ (link.adjacent j)) outer outerOff (jx.symm ▸ xm) ne))
    exact .inl ⟨eq,jx.symm,eq.symm ▸ out⟩
  · right
    cases shared with
    | short eq =>
      rw [eq,jx] at wHigh
      omega
    | @long q xq vq path =>
      have eq : m = q := Classical.byContradiction (fun ne =>
        vm (other_corners_shared (G.symmetric _ _ (link.adjacent j)) xq vq (jx.symm ▸ xm) ne))
      exact ⟨jx.symm,eq.symm ▸ path⟩

private theorem StrandTraceEdge.first_band_sides_join
    {k : ℕ} {e : Edge G} {dest : Site G}
    (trace : StrandTraceEdge P r (6*(k+1)) dest e) {g : Face G} (gOn : g ∈ sides e) :
    Via (fun z => 6*k+4 < height P r z) (corner g) dest := by
  have atHeight := trace.height_bound P r gOn
  by_cases old : selected P r e
  · have eq := selected_at_height P r old gOn
    change height P r (corner g) = 6*oldEdgeLayer P r e at eq
    exact trace.selected_reaches_destination P r old (by omega) gOn
  · obtain ⟨a,b,j,x,move,floor,rest,edge⟩ := trace
    obtain ⟨_,atX,bOn⟩ := edge.2.resolve_left (fun z => old z.1)
    have xg := endpoints_on_face atX gOn
    have xb := endpoints_on_face atX bOn
    have grad := move.band P r
    have mod := height_mod P r (center x)
    simp [phase,move.white] at mod
    have xHigh : 6*k+4 < height P r (center x) := by unfold level at grad; omega
    have gh : 6*k+4 < height P r (corner g) := by omega
    have bh : 6*k+4 < height P r (corner b) := by have := move.rise; omega
    exact ⟨gh,(strand_above P r rest bh).2.head ⟨Spoke.back xb,xHigh,bh⟩
      |>.head ⟨Spoke.out xg,gh,xHigh⟩⟩

private theorem shared_bridge_first_band_sides_join
    {k : ℕ} {e : Edge G} {w : Fin n} (peak : CenterPeak P r w) (wHigh : k < level P r w)
    (trace : SharedBridgeAllTrace P r w e) {g : Face G} (gOn : g ∈ sides e) :
    Via (fun z => 6*k+4 < height P r z) (corner g) (center w) := by
  by_cases old : selected P r e
  · have layer := bridge_old_layer P r peak old trace.1
    exact shared_bridge_reaches_peak P r peak old trace.1 (by omega) gOn
  · have wg := endpoints_on_face (trace.2 old) gOn
    have rad := height_of_radius P r wg
    have rem := height_mod P r (center w)
    unfold level at wHigh
    have gh : 6*k+4 < height P r (corner g) := by
      cases color : P.part w <;> simp [phase,color] at rad rem <;> omega
    exact ⟨gh,Relation.ReflTransGen.single ⟨Spoke.out wg,gh,gh.trans (peak.1 g wg)⟩⟩

private theorem two_thirds_only_high_corners
    {q g a b : Face G} {x v : Fin n} (two : TwoThirds P r q x v g)
    (ab : a ≠ b) (xa : x ∈ a.val) (xb : x ∈ b.val)
    (va : v ∈ a.val) (vb : v ∈ b.val)
    {k : ℕ} (qH : height P r (corner q) = 6*k)
    {h : Face G} (vh : v ∈ h.val) (hHigh : 6*k < height P r (corner h)) :
    h = a ∨ h = b := by
  have gq := two.low.trans qH
  have ga : g ≠ a := fun eq => two.notShared (eq.symm ▸ xa)
  have gb : g ≠ b := fun eq => two.notShared (eq.symm ▸ xb)
  rcases triangle_faces two.opposite va vb ga gb ab vh with rfl|rfl|rfl
  · exact ((Nat.ne_of_gt hHigh) gq).elim
  · exact .inl rfl
  · exact .inr rfl

/-- The two high faces at the recorded white saddle port are the actual
outer seed and the actual start of its shared strand. -/
private theorem white_port_own_corners
    {v w : Fin n} {t seed : Face G} (m : MixedPortSeed P r v t w seed)
    (white : P.part v = true) {k : ℕ} (vk : level P r v = k)
    {a b : Face G} (ab : a ≠ b) (va : v ∈ a.val) (vb : v ∈ b.val)
    (ha : height P r (corner a) = 6*(k+1)) (hb : height P r (corner b) = 6*(k+1)) :
    ∃ g : Face G, Strand P r seed (corner t) ∧ Strand P r g (center w) ∧
      ((a = seed ∧ b = g) ∨ (b = seed ∧ a = g)) := by
  cases m with
  | third _ _ _ _ third _ _ _ _ => simp [third.black] at white
  | @twoThirds x v w q f seed g t two neq xSeed vSeed xG vG outer inner =>
    obtain ⟨_,j,_,qHeight,vHeight⟩ := two_thirds_trace P r two
    have jEq : j = k := by unfold level at vk; omega
    rw [jEq] at qHeight
    have aCase := two_thirds_only_high_corners P r two neq xSeed xG vSeed vG qHeight va (by omega)
    have bCase := two_thirds_only_high_corners P r two neq xSeed xG vSeed vG qHeight vb (by omega)
    refine ⟨g,outer,inner,?_⟩
    rcases aCase with h|h <;> rcases bCase with z|z
    · exact (ab (h.trans z.symm)).elim
    · exact .inl ⟨h,z⟩
    · exact .inr ⟨z,h⟩
    · exact (ab (h.trans z.symm)).elim

private theorem MixedPortSeed.local_high_corner_route
    {v w : Fin n} {p seed : Face G} (m : MixedPortSeed P r v p w seed)
    (unique : ∀ x, CenterPeak P r x → x = w) (none : saddles P r = ∅)
    {k : ℕ} (vk : level P r v = k) (wHigh : k < level P r w)
    {e : Edge G} (port : SaddleSidePort P r v w e) {g : Face G} (gOn : g ∈ sides e)
    (gHigh : 6*k < height P r (corner g)) :
    Via (fun z => 6*k+4 < height P r z) (corner g) (corner p) ∨
      Via (fun z => 6*k+4 < height P r z) (corner g) (center w) := by
  have aboveV : level P r v < level P r w := vk.trans_lt wHigh
  have twoSidesDistinct {a b : Face G} (side : sides e = {a,b}) : a ≠ b := by
    obtain ⟨c,proper⟩ := face_three_color G
    intro eq
    have ls : left G e ∈ sides e := by simp [sides]
    have rs : right G e ∈ sides e := by simp [sides]
    rw [side,eq] at ls rs
    simp at ls rs
    exact proper e (congrArg c (ls.trans rs.symm))
  cases port with
  | @third a b x side _ atX adj off black _ same base _ top =>
    have bLow := base.trans (congrArg (fun j => 6*j) vk)
    have aTop := (top ⟨none,unique,aboveV⟩).trans (congrArg (fun j => 6*(j+1)) vk)
    have gEq : g = a := (Finset.mem_insert.mp (side ▸ gOn)).resolve_right (fun h => by
      have eq := Finset.mem_singleton.mp h
      have hg := eq ▸ gHigh
      omega)
    subst g
    have xA := endpoints_on_face atX gOn
    cases m with
    | @third v w p seed L i j l ij il jl th xP vOff path arm =>
      rcases third_narrow_high_port_strand P r L ij il jl th xP vOff path arm vk wHigh xA off adj
        (same.trans vk) with ⟨_,_,outer⟩|⟨_,inner⟩
      · exact .inl (strand_above P r outer (by omega))
      · exact .inr (strand_above P r inner (by omega))
    | twoThirds two _ _ _ _ _ _ _ =>
      have white := P.cross _ _ two.across
      simp [two.fan.1,black] at white
  | @twoThirds a b x side _ atV _ _ _ white _ ah bh =>
    have aH := ah.trans (congrArg (fun j => 6*(j+1)) vk)
    have bH := bh.trans (congrArg (fun j => 6*(j+1)) vk)
    have va := endpoints_on_face atV (show a ∈ sides e by simp [side])
    have vb := endpoints_on_face atV (show b ∈ sides e by simp [side])
    obtain ⟨y,out,inner,corners⟩ := white_port_own_corners P r m white vk
      (twoSidesDistinct side) va vb aH bH
    have gEq := Finset.mem_insert.mp (side ▸ gOn)
    rcases gEq with rfl|inB
    · rcases corners with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl (strand_above P r out (by omega))
      · exact .inr (strand_above P r inner (by omega))
    · obtain rfl := Finset.mem_singleton.mp inB
      rcases corners with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inr (strand_above P r inner (by omega))
      · exact .inl (strand_above P r out (by omega))
  | selectedAtBase _ _ _ base =>
    have bound : height P r (corner g) = 6*k := (base _ gOn).trans (congrArg (fun j => 6*j) vk)
    exact ((Nat.ne_of_gt gHigh) bound).elim

/-- On a common first ring an actual white saddle links its outer
component to the shared component by a real added edge of the BC walk. -/
theorem RelayWalk.white_saddle_added_component_edge
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} {u v w : Fin n} {p t aSeed bSeed : Face G} {vs es}
    (walk : RelayWalk P r c i j p t vs es)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (aPort : MixedPortSeed P r u p w aSeed) (bPort : MixedPortSeed P r v t w bSeed)
    (bands : ∀ e ∈ es, RelayNight222MiddleBand P r u v w p t e)
    (none : saddles P r = ∅) (unique : ∀ x, CenterPeak P r x → x = w)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (wHigh : k < level P r w) (white : P.part v = true) :
    let D (x : Site G) := 6*k+4 < height P r x
    (¬Via D (corner p) (corner t)) → (¬Via D (corner t) (center w)) →
    ∃ e ∈ es, ∃ a b : Face G,
      sides e = {a,b} ∧ ¬selected P r e ∧ atVertex v e ∧
      Via D (corner a) (corner t) ∧ Via D (corner b) (center w) := by
  classical
  dsimp only
  let D (x : Site G) := 6*k+4 < height P r x
  intro noPT noTW
  let tagged (g : Face G) := Via D (corner g) (corner t)
  let tag (g : Face G) := decide (tagged g)
  have tHigh : D (corner t) := by
    obtain ⟨g,height',strand⟩ := second.integerArm
    have gh := height'.trans (congrArg (fun j => 6*(j+1)) vk)
    exact (via_symm (strand_above P r strand (show 6*k+4 < height P r (corner g) by omega))).1
  have mismatch : tag p ≠ tag t := by
    rw [show tag p = false from decide_eq_false noPT,show tag t = true from decide_eq_true ⟨tHigh,.refl⟩]
    decide
  obtain ⟨e,on,cross⟩ := relay_walk_crosses_face_tag P r walk mismatch
  have ls : left G e ∈ sides e := by simp [sides]
  have rs : right G e ∈ sides e := by simp [sides]
  have noSame {z : Site G} (routes : ∀ g ∈ sides e, Via D (corner g) z) : False := by
    have link := high_join (routes _ ls) (via_symm (routes _ rs))
    have same : tagged (left G e) ↔ tagged (right G e) :=
      ⟨fun p => high_join (via_symm link) p,fun p => high_join link p⟩
    have eq : tag (left G e) = tag (right G e) := by
      by_cases mark : tagged (left G e)
      · exact (decide_eq_true mark).trans (decide_eq_true (same.mp mark)).symm
      · have other : ¬tagged (right G e) := fun h => mark (same.mpr h)
        exact (decide_eq_false mark).trans (decide_eq_false other).symm
    exact cross eq
  have noAtP {g : Face G} (path : Via D (corner g) (corner p)) : ¬tagged g :=
    fun route => noPT (high_join (via_symm path) route)
  have noAtW {g : Face G} (path : Via D (corner g) (center w)) : ¬tagged g :=
    fun route => noTW (high_join (via_symm route) path)
  have noLower {g : Face G} (lo : height P r (corner g) ≤ 6*k) : ¬tagged g := fun path =>
    (Nat.not_lt_of_ge (by omega : height P r (corner g) ≤ 6*k+4)) path.1
  have raw {z : Site G} {v : Fin n} (vk : level P r v = k)
      (trace : StrandTraceEdge P r (6*(level P r v+1)) z e) :
      ∀ g ∈ sides e, Via D (corner g) z := by
    intro g on
    exact StrandTraceEdge.first_band_sides_join P r
      (show StrandTraceEdge P r (6*(k+1)) z e from (congrArg (fun j => 6*(j+1)) vk) ▸ trace) on
  rcases bands e on with early|late|bridge
  · rcases early with localPort|outer|inner
    · have out (g : Face G) (on : g ∈ sides e) : ¬tagged g := by
        by_cases high : 6*k < height P r (corner g)
        · exact (MixedPortSeed.local_high_corner_route P r aPort unique none uk wHigh localPort on high).elim noAtP noAtW
        · exact noLower (Nat.le_of_not_gt high)
      exact (cross ((decide_eq_false (out _ ls)).trans (decide_eq_false (out _ rs)).symm)).elim
    · exact (noSame (raw uk outer)).elim
    · exact (noSame (raw uk inner)).elim
  · rcases late with localPort|outer|inner
    · cases localPort with
      | third _ _ _ _ _ black _ _ _ _ _ => simp [black] at white
      | @twoThirds a b x edges new atV _ _ _ _ _ ah bh =>
        have va := endpoints_on_face atV (show a ∈ sides e by simp [edges])
        have vb := endpoints_on_face atV (show b ∈ sides e by simp [edges])
        have ab : a ≠ b := by
          intro eq
          rw [edges,eq] at ls rs
          simp at ls rs
          exact proper e (congrArg c (ls.trans rs.symm))
        have aH := ah.trans (congrArg (fun j => 6*(j+1)) vk)
        have bH := bh.trans (congrArg (fun j => 6*(j+1)) vk)
        obtain ⟨g,out,arm,ends⟩ := white_port_own_corners P r bPort white vk ab va vb aH bH
        rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨e,on,_,_,edges,new,atV,strand_above P r out (by omega),strand_above P r arm (by omega)⟩
        · exact ⟨e,on,_,_,by simpa [Finset.pair_comm] using edges,new,atV,
            strand_above P r out (by omega),strand_above P r arm (by omega)⟩
      | selectedAtBase _ black _ _ => simp [black] at white
    · exact (noSame (raw vk outer)).elim
    · exact (noSame (raw vk inner)).elim
  · exact (noSame (fun _ on => shared_bridge_first_band_sides_join P r first.fractional wHigh bridge on)).elim

/-- The white saddle is opposite the high wedge in either adjacent
integer corner. Its two rim neighbors are below the corner. -/
theorem MixedPort.white_high_corner_low_flanks
    {v w : Fin n} {p q : Face G} (m : MixedPort P r v p w)
    (white : P.part v = true) (vq : v ∈ q.val) {k : ℕ} (vk : level P r v = k)
    (qh : height P r (corner q) = 6*(k+1)) :
    ∀ x, Touch q.val v x → height P r (center x) < height P r (corner q) := by
  cases m with
  | third _ _ _ _ th _ _ _ _ => simp [th.black] at white
  | @twoThirds b v w f g a d p two neq ba va bd vd _ _ =>
    obtain ⟨_,j,_,fHeight,vHeight⟩ := two_thirds_trace P r two
    have lev : height P r (center v)/6 = k := vk
    have jEq : j = k := by omega
    have low : height P r (corner g) = 6*k := two.low.trans (fHeight.trans (congrArg (fun h => 6*h) jEq))
    have bHeight : height P r (center b) = 6*k+2 := by
      have rad := height_of_radius P r two.fan.2.1
      have high := fan_black_high P r two.fan b two.fan.2.1 two.fan.1
      simp [phase,two.fan.1] at rad
      omega
    intro x touch
    have adj := touch_adj (List.mem_toFinset.mp q.property) touch
    have black : P.part x = false := by simp [P.cross _ _ adj,white]
    by_contra! cut
    have xOut : x ∉ g.val := fun xg => by
      have rad := height_of_radius P r xg
      simp [phase,black] at rad
      omega
    obtain ⟨L⟩ := link_exists (G := G) v
    obtain ⟨i,ig⟩ := L.corners g two.opposite
    obtain ⟨j,jb⟩ := L.neighbors b (G.symmetric _ _ two.across)
    obtain ⟨l,lx⟩ := L.neighbors x adj
    have same (m : Fin 3) (away : L.nbr m ∉ g.val) : m = i := by
      apply Classical.byContradiction
      intro mi
      exact away (ig ▸ (neighbor_on_corner L i m).mpr (Ne.symm mi))
    have ji := same j (jb.symm ▸ two.notShared)
    have li := same l (lx.symm ▸ xOut)
    have eq : x = b := lx.symm.trans ((congrArg L.nbr (li.trans ji.symm)).trans jb)
    exact (Nat.not_lt_of_ge cut) (eq.symm ▸ (show height P r (center b) < height P r (corner q) by omega))

theorem MixedPort.white_first_not_adjacent_to_same_band_third
    {u v w : Fin n} {p q : Face G} (m : MixedPort P r v p w)
    (white : P.part v = true) (third : Third P r q u)
    (same : level P r u = level P r v) : v ∉ G.neighbors u := by
  intro adj
  cases m with
  | third _ _ _ _ th _ _ _ _ => simp [th.black] at white
  | @twoThirds b v w f g a d p two neq ba va bd vd _ _ =>
    have col : a ≠ f := fun eq => two.outside (eq ▸ va)
    have other : d ≠ f := fun eq => two.outside (eq ▸ vd)
    have aHigh := two.fan.2.2 a ba col
    have dHigh := two.fan.2.2 d bd other
    obtain ⟨_,j,_,fHeight,vHeight⟩ := two_thirds_trace P r two
    have lev : level P r v = j := by unfold level; omega
    have qh : height P r (corner q) = 6*j :=
      (Third.corner_height_eq_layer P r third).trans (congrArg (fun j => 6*j) (same.trans lev))
    have off : u ∉ a.val := by
      intro ua
      have h := (third.flat a ua).trans qh
      omega
    have ud := other_corners_shared (G.symmetric _ _ adj) va off vd neq.symm
    have h := (third.flat d ud).trans qh
    omega

#print axioms StrandTraceEdge.first_band_sides_join
#print axioms white_port_own_corners
#print axioms RelayWalk.white_saddle_added_component_edge
#print axioms MixedPort.white_high_corner_low_flanks
#print axioms MixedPort.white_first_not_adjacent_to_same_band_third

end HeZhang.FacialMap.Sphere.Branch222
