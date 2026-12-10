import HeZhangSphere.RelayNight222MiddleFloorWhiteRises
import HeZhangSphere.Branch330LayerDegree

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private along_rim_vertex_removed from HeZhangSphere.Branch222FractionalCutTipValue
open private dart_rim_data color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private first_saddle_root_black_origins from HeZhangSphere.RelayNight222MiddleFloor
open private two_thirds_only_high_corners from HeZhangSphere.RelayNight222MiddleFloorPorts

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem face_two_live_edges_exhaust
    {F : Fin n → ℚ} (bin : Binary P F) {q : Face G} (unit : occupancyQ P F q = 1)
    {e d : Edge G} (different : e ≠ d)
    (eOn : q ∈ sides e) (dOn : q ∈ sides d) (eLive : load P F e = 1) (dLive : load P F d = 1) :
    ∀ f : Edge G, q ∈ sides f → f ≠ e → f ≠ d → load P F f = 0 := by
  classical
  have ⟨out,in'⟩ := degree_eq_occupancy P F bin q
  rw [unit] at out in'
  let A := Finset.univ.filter (fun e : Edge G => e ∈ supp P F ∧ tail P e = q)
  let B := Finset.univ.filter (fun e : Edge G => e ∈ supp P F ∧ head P e = q)
  have out' : A.card ≤ 1 := by
    change (A.card : ℚ) = (1 : ℚ) at out
    exact_mod_cast out.le
  have in'' : B.card ≤ 1 := by
    change (B.card : ℚ) = (1 : ℚ) at in'
    exact_mod_cast in'.le
  have pos {e : Edge G} (on : q ∈ sides e) (live : load P F e = 1) : e ∈ A ∨ e ∈ B := by
    have supp : e ∈ supp P F := by simp [supp,live]
    have sides' : sides e = {tail P e,head P e} := by
      cases col : P.part (src G e) <;> simp [sides,tail,head,col,Finset.pair_comm]
    rw [sides',Finset.mem_insert,Finset.mem_singleton] at on
    exact on.elim (fun h => .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,supp,h.symm⟩))
      (fun h => .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,supp,h.symm⟩))
  have uniqueA := Finset.card_le_one.mp out'
  have uniqueB := Finset.card_le_one.mp in''
  intro f fOn fe fd
  rcases bin f with zero|live
  · exact zero
  · rcases pos eOn eLive with a|a <;> rcases pos dOn dLive with b|b
    · exact (different (uniqueA _ a _ b)).elim
    · exact (pos fOn live).elim (fun on => (fe (uniqueA _ on _ a)).elim)
        (fun on => (fd (uniqueB _ on _ b)).elim)
    · exact (pos fOn live).elim (fun on => (fd (uniqueA _ on _ b)).elim)
        (fun on => (fe (uniqueB _ on _ a)).elim)
    · exact (different (uniqueB _ a _ b)).elim

private theorem two_live_edges_same_black_rim_flat
    {F : Fin n → ℚ} (bin : Binary P F) {g : Face G} (unit : occupancyQ P F g = 1)
    {b : Fin n} {e d : Edge G} (different : e ≠ d)
    (eOn : g ∈ sides e) (dOn : g ∈ sides d) (eb : atVertex b e) (db : atVertex b d)
    (eLive : load P F e = 1) (dLive : load P F d = 1) :
    ∀ x ∈ g.val, x ≠ b → ∀ y ∈ g.val, y ≠ b → F x = F y := by
  intro x xg xb y yg yb
  let U (v : Fin n) := F v = F x
  have on := endpoints_on_face eb eOn
  refine ((along_rim_vertex_removed g on xg yg xb yb U ?_).mp rfl).symm
  intro u v touch ub vb
  let f := undirected (dartOf G (touch_adj (List.mem_toFinset.mp g.property) touch))
  obtain ⟨fg,ends⟩ := dart_rim_data touch
  change (src G f = u ∧ dst G f = v) ∨ (src G f = v ∧ dst G f = u) at ends
  have away : ¬atVertex b f := by
    rcases ends with ⟨left,right⟩|⟨left,right⟩ <;>
      simp [atVertex,left,right,ub,vb,Ne.symm ub,Ne.symm vb]
  have zero := face_two_live_edges_exhaust P bin unit different eOn dOn eLive dLive
    f fg (fun eq => away (eq.symm ▸ eb)) (fun eq => away (eq.symm ▸ db))
  have flat : F u = F v := by
    unfold load at zero
    rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at zero <;> split at zero <;> linarith
  simp [U,flat]

/-- The actual source and middle additions at a white outer port occupy
the two rim edges at the same fan vertex. Everywhere else the seed rim
has the potential of the white saddle itself. -/
theorem relayNight222_white_outer_seed_wedge_value
    {c : Face G → ZMod 3} {F : Fin n → ℚ}
    {u v w base base' : Fin n} {p seed : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (sq : r.val.length = 4) (different : u ≠ v)
    (binary : Binary P F) (unit : occupancyQ P F seed = 1)
    (stop : StopsAt P r base (center u)) (peerStop : StopsAt P r base' (center v))
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    (port : MixedPortSeed P r u p w seed)
    (entry : RelayNight222SourcePortOnWalk P r base u seed vs es)
    (white : P.part u = true)
    (sourceLive : ∀ e ∈ es, ¬selected P r e → load P F e = 1)
    {d : Edge G} (dNew : ¬selected P r d) (dLive : load P F d = 1) (atU : atVertex u d)
    (noRoot : ∀ q ∈ sides d, c q ≠ c r)
    (high : ∀ a ∈ sides d, 6*level P r u < height P r (corner a))
    {z : Fin n} (wedge : HighWedge P r seed z) : F z = F u := by
  classical
  obtain ⟨q,e,eOn,eSide,eNew,_,_,whiteData⟩ := entry
  obtain ⟨a,_,arm,_,ea⟩ := whiteData white
  cases port with
  | third _ _ _ _ th _ _ _ _ => simp [th.black] at white
  | @twoThirds b u w f h seed g p two differentSeeds bf us bg ug out inner =>
    obtain ⟨origin,j,fArm,fHeight,uHeight⟩ := two_thirds_trace P r two
    have actual : StopsAt P r origin (center u) := ⟨j,f,b,fArm,.twoThirds two⟩
    have rootFan := Arm.base_fan P r fArm
    have baseEq : origin = base :=
      (first_saddle_root_black_origins P r sq different stop peerStop origin rootFan.2.1 rootFan.1).resolve_right
        (fun eq => different (Site.center.inj (single_stop P r (eq ▸ actual) peerStop)))
    have jEq : j = level P r u := by unfold level; omega
    have fArm' : Arm P r base (level P r u) f b := baseEq ▸ jEq ▸ fArm
    obtain ⟨rfl,rfl⟩ := Arm.deterministic P r arm fArm'
    have fLow : height P r (corner q) = 6*level P r u := by simpa [jEq] using fHeight
    have f0 : c q = c r := fan_root_color P r c proper two.fan
    have oldSides (a : Face G) (aOn : a ∈ sides d) : a = seed ∨ a = g :=
      two_thirds_only_high_corners P r two differentSeeds bf bg us ug fLow
        (endpoints_on_face atU aOn) (high a aOn)
    have ls : left G d ∈ sides d := by simp [sides]
    have rs : right G d ∈ sides d := by simp [sides]
    have dSide : sides d = {seed,g} := by
      have ne : left G d ≠ right G d := fun eq => proper d (congrArg c eq)
      rcases oldSides _ ls with l|l <;> rcases oldSides _ rs with h|h
      · exact (ne (l.trans h.symm)).elim
      · simp [sides,l,h]
      · simp [sides,l,h,Finset.pair_comm]
      · exact (ne (l.trans h.symm)).elim
    obtain ⟨a,aAt,aSide⟩ := incident_dual_edge bf bg differentSeeds
    have aEq := sides_injective (aSide.trans dSide.symm)
    subst a
    have eNe : e ≠ d := by
      intro eq
      have fOn : q ∈ sides e := by simp [eSide]
      exact noRoot q (eq ▸ fOn) f0
    have bz : z ≠ a := by
      intro eq
      subst z
      have seedAbove := two.fan.2.2 seed bf (fun eq => two.outside (eq ▸ us))
      have rad := height_of_radius P r two.fan.2.1
      have high := fan_black_high P r two.fan a two.fan.2.1 two.fan.1
      have mod := height_mod P r (corner seed)
      have modQ := height_mod P r (corner q)
      have wedgeHigh := wedge.high
      simp [phase,two.fan.1] at rad
      simp [phase] at mod modQ
      omega
    have bu : u ≠ a := by
      intro eq
      simpa [eq,two.fan.1] using white
    exact two_live_edges_same_black_rim_flat P binary unit eNe
      (by simp [eSide]) (by simp [dSide]) ea aAt (sourceLive e eOn eNew) dLive z wedge.onFace bz u us bu

theorem GuardedRelayResidual.white_outer_seed_wedge_value
    {A B C : List (List (Fin n))} {u v w base base' : Fin n} {p t seed : Face G}
    (sq : r.val.length = 4) (different : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (stop : StopsAt P r base (center u)) (peerStop : StopsAt P r base' (center v))
    (proper : ∀ e, classColor (G := G) A B (left G e) ≠ classColor A B (right G e))
    (root : classColor (G := G) A B r = 0)
    (port : MixedPortSeed P r u p w seed)
    (entry : RelayNight222SourcePortOnWalk P r base u seed cut.va cut.ab)
    (white : P.part u = true)
    {d : Edge G} (middle : d ∈ cut.bt) (dNew : ¬selected P r d) (atU : atVertex u d)
    (high : ∀ a ∈ sides d, 6*level P r u < height P r (corner a))
    {z : Fin n} (wedge : HighWedge P r seed z) : cut.F z = cut.F u := by
  apply relayNight222_white_outer_seed_wedge_value P r sq different cut.binary (cut.unit seed)
    stop peerStop proper port entry white
    (fun _ mem new => cut.added_edge_load_one P r new (.inl mem))
    dNew (cut.added_edge_load_one P r dNew (.inr (.inl middle))) atU _ high wedge
  intro q on eq
  have tag := color_on_walk_edge P r cut.walkB middle on
  rw [eq,root] at tag
  exact tag.elim (by decide) (by decide)

theorem GuardedRelayResidual.white_other_outer_seed_wedge_value
    {A B C : List (List (Fin n))} {u v w base base' : Fin n} {p t seed : Face G}
    (sq : r.val.length = 4) (different : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (stop : StopsAt P r base (center v)) (peerStop : StopsAt P r base' (center u))
    (proper : ∀ e, classColor (G := G) A B (left G e) ≠ classColor A B (right G e))
    (root : classColor (G := G) A B r = 0)
    (port : MixedPortSeed P r v t w seed)
    (entry : RelayNight222SourcePortOnWalk P r base v seed cut.vc.reverse cut.ca.reverse)
    (white : P.part v = true)
    {d : Edge G} (middle : d ∈ cut.bt) (dNew : ¬selected P r d) (atV : atVertex v d)
    (high : ∀ a ∈ sides d, 6*level P r v < height P r (corner a))
    {z : Fin n} (wedge : HighWedge P r seed z) : cut.F z = cut.F v := by
  apply relayNight222_white_outer_seed_wedge_value P r sq different.symm cut.binary (cut.unit seed)
    stop peerStop proper port entry white
    (fun _ mem new => cut.added_edge_load_one P r new (.inr (.inr (List.mem_reverse.mp mem))))
    dNew (cut.added_edge_load_one P r dNew (.inr (.inl middle))) atV _ high wedge
  intro q on eq
  have tag := color_on_walk_edge P r cut.walkB middle on
  rw [eq,root] at tag
  exact tag.elim (by decide) (by decide)

#print axioms face_two_live_edges_exhaust
#print axioms two_live_edges_same_black_rim_flat
#print axioms GuardedRelayResidual.white_outer_seed_wedge_value

end HeZhang.FacialMap.Sphere.Branch222
