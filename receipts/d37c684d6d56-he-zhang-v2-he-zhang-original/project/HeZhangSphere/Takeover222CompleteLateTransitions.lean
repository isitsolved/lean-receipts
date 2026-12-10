import HeZhangSphere.Takeover222CompleteLateTwoThirds
import HeZhangSphere.RelayNight222MiddleBounded

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private only_two_mixed_centers from HeZhangSphere.Takeover222CompleteCloseUpper
open private strict_above_bounded from HeZhangSphere.Takeover222CompleteUpperBounded
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private regular_corner_with_two_high_whites_is_root_color from HeZhangSphere.RelayNight222MiddleBounded
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private same_black_endpoint from HeZhangSphere.Branch330MainPathSingleton
open private RelayBond.crossing_endpoint_value from HeZhangSphere.Takeover222CompleteSharedTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem two_thirds_unique_black_on_two_high
    {v b x : Fin n} {q t a d : Face G}
    (two : TwoThirds P r q b v t) (atA : v ∈ a.val) (atD : v ∈ d.val) (ad : a ≠ d)
    (aHigh : height P r (center v) < height P r (corner a))
    (dHigh : height P r (center v) < height P r (corner d))
    (xa : x ∈ a.val) (xd : x ∈ d.val) (black : P.part x = false) : x = b := by
  obtain ⟨_,k,_,qHeight,vHeight⟩ := two_thirds_trace P r two
  have tHeight := two.low.trans qHeight
  have ta : t ≠ a := fun eq => by rw [←eq,tHeight,vHeight] at aHigh; omega
  have td : t ≠ d := fun eq => by rw [←eq,tHeight,vHeight] at dHigh; omega
  obtain ⟨g,h,gh,bg,vg,bh,vh⟩ := edge_faces two.across
  have gt : g ≠ t := fun eq => two.notShared (eq ▸ bg)
  have ht : h ≠ t := fun eq => two.notShared (eq ▸ bh)
  have ba : b ∈ a.val := by
    rcases triangle_faces atA atD two.opposite ad ta.symm td.symm vg with ge|ge|ge
    · exact ge ▸ bg
    · rcases triangle_faces atA atD two.opposite ad ta.symm td.symm vh with he|he|he
      · exact he ▸ bh
      · exact (gh (ge.trans he.symm)).elim
      · exact (ht he).elim
    · exact (gt ge).elim
  have bd : b ∈ d.val := by
    rcases triangle_faces atD atA two.opposite ad.symm td.symm ta.symm vg with ge|ge|ge
    · exact ge ▸ bg
    · rcases triangle_faces atD atA two.opposite ad.symm td.symm ta.symm vh with he|he|he
      · exact he ▸ bh
      · exact (gh (ge.trans he.symm)).elim
      · exact (ht he).elim
    · exact (gt ge).elim
  obtain ⟨e,ex,es⟩ := incident_dual_edge xa xd ad
  obtain ⟨f,fb,fs⟩ := incident_dual_edge ba bd ad
  have eq := sides_injective (es.trans fs.symm)
  exact same_black_endpoint ex (eq.symm ▸ fb) black two.fan.1

/-- Once the late band is bounded, two high faces incident to a
common black vertex have the same shore. The only possible obstruction
is the late two-thirds bridge, whose black endpoint is above the bond. -/
theorem GuardedRelayResidual.late_bounded_high_faces_agree
    {A B C : List (List (Fin n))} (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer)
    (anchor : P.part v = true → ∃ q t : Face G, ∃ b : Fin n,
      TwoThirds P r q b v t ∧ cut.bond.band < cut.F b)
    {x : Fin n} (black : P.part x = false)
    {a d : Face G} (xa : x ∈ a.val) (xd : x ∈ d.val)
    (aHigh : 6*cut.bond.firstLayer < height P r (corner a))
    (dHigh : 6*cut.bond.firstLayer < height P r (corner d)) :
    cut.bond.shore a = cut.bond.shore d := by
  classical
  let k := cut.bond.firstLayer
  let K := 6*k+4
  let E (z : Site G) := K < height P r z
  let s := cut.bond.shore
  by_cases same : a = d
  · exact congrArg s same
  obtain ⟨y,ta,td⟩ := common_edge_at_vertex (List.mem_toFinset.mp a.property)
    (List.mem_toFinset.mp d.property) xa xd
  have ya := (touch_ends ta).2
  have yd := (touch_ends td).2
  have adj := touch_adj (List.mem_toFinset.mp a.property) ta
  have aMod := height_mod P r (corner a)
  have dMod := height_mod P r (corner d)
  simp [phase] at aMod dMod
  have aStrict : K < height P r (corner a) := by dsimp [K]; omega
  have dStrict : K < height P r (corner d) := by dsimp [K]; omega
  rcases upper_white_bridge_or_two_thirds P r black adj same xa xd ya yd aStrict dStrict with path|⟨q,opp,two,hy⟩
  · apply spoke_shore_constant (D := E) _ path
    intro b hb g bg
    apply strict_above_bounded P r bounded ?_ bg
    have mod := height_mod P r (center b)
    dsimp [E,K] at hb
    unfold level
    cases color : P.part b <;> simp [phase,color] at mod <;> omega
  · have yWhite : P.part y = true := by simp [P.cross _ _ adj,black]
    have yIs := only_two_mixed_centers P r sq uv first second (.inr ⟨_,_,_,two⟩)
    have yLevel : level P r y = k := by unfold level; omega
    have eq := yIs.resolve_left (fun eq => by rw [eq] at yLevel; omega)
    obtain ⟨q',t',b,two',value⟩ := anchor (eq ▸ yWhite)
    have sameB := two_thirds_unique_black_on_two_high P r two' (eq ▸ ya) (eq ▸ yd) same
      (eq ▸ hy ▸ aStrict) (eq ▸ hy ▸ dStrict) xa xd black
    by_contra cross
    obtain ⟨e,xe,es⟩ := incident_dual_edge xa xd same
    have edgeCross := (incident_pair_crossing es).mpr cross
    have xValue := RelayBond.crossing_endpoint_value P r cut.bond edgeCross xe
    change cut.F x = cut.bond.band at xValue
    linarith [congrArg cut.F sameB]

private theorem black_two_low_corners_selected
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {k : ℕ} (kPos : 0 < k)
    {x : Fin n} (black : P.part x = false) (lev : level P r x = k)
    {g h z : Face G} (xg : x ∈ g.val) (xh : x ∈ h.val) (xz : x ∈ z.val)
    (gz : g ≠ z) (gh : g ≠ h) (hz : h ≠ z)
    (gHeight : height P r (corner g) = 6*k) (hH : height P r (corner h) = 6*(k+1))
    (zH : height P r (corner z) = 6*k)
    {e : Edge G} (atX : atVertex x e) (side : sides e = {g,z}) : selected P r e := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  by_cases used : selected P r e
  · exact used
  exfalso
  have fresh := used
  obtain ⟨y,adj,atY,test⟩ := edge_at P r atX
  have yLevel : level P r y = k := by
    have eq : level P r x = level P r y := Classical.not_not.mp (fun diff => fresh (test.mpr diff))
    omega
  have yWhite : P.part y = true := by simp [P.cross _ _ adj,black]
  have yHeight : height P r (center y) = 6*k+4 := by
    have mod := height_mod P r (center y)
    simp [phase,yWhite] at mod
    unfold level at yLevel
    omega
  have yg := endpoints_on_face atY (show g ∈ sides e by simp [side])
  have yz := endpoints_on_face atY (show z ∈ sides e by simp [side])
  have offH : y ∉ h.val := by
    obtain ⟨L⟩ := link_exists (G := G) x
    obtain ⟨i,yi⟩ := L.neighbors y adj
    have off : y ∉ (L.face i).val := fun on =>
      ((neighbor_on_corner L i i).mp (yi.symm ▸ on)) rfl
    rcases triangle_faces xg xz xh gz gh hz.symm (L.incident i) with eq|eq|eq
    · exact (off (eq.symm ▸ yg)).elim
    · exact (off (eq.symm ▸ yz)).elim
    · exact eq ▸ off
  have rootColor (f : Face G) (xf : x ∈ f.val) (yf : y ∈ f.val)
      (fh : height P r (corner f) = 6*k) : c f = c r := by
    obtain ⟨n,touchF,touchH⟩ := common_edge_at_vertex (List.mem_toFinset.mp f.property)
      (List.mem_toFinset.mp h.property) xf xh
    have nH := (touch_ends touchH).2
    have nF := (touch_ends touchF).2
    have white : P.part n = true := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp h.property) touchH),black]
    have rad := height_of_radius P r nH
    simp [phase,white,hH] at rad
    have highN : n ∈ highs P r f true := (high_mem P r).mpr ⟨nF,white,by omega⟩
    have highY : y ∈ highs P r f true := (high_mem P r).mpr ⟨yf,yWhite,by omega⟩
    have ne : n ≠ y := fun eq => offH (eq ▸ nH)
    have nr : f ≠ r := by
      intro eq
      have h : height P r (corner f) = 0 := eq.symm ▸ root_height P r
      omega
    have np (m : Face G) (zero : arity P r m = 0) : f ≠ m := by
      intro eq
      exact Nat.lt_asymm (show height P r (corner f) < height P r (center y) by omega)
        (zero_arity_centers P r nr (eq.symm ▸ zero) y yf)
    have regular := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).1
      f nr (np p first.integer) (np t second.integer)
    exact regular_corner_with_two_high_whites_is_root_color P r proper regular ne highN highY
  exact gz (around_distinct G c proper xg xz ((rootColor g xg yg gHeight).trans (rootColor z xz yz zH).symm))

/-- A black transition from a nonroot low face to a nonroot high
face is either strict or incident to a crossed old edge of this ring. -/
theorem GuardedRelayResidual.late_bounded_black_transition
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer)
    (anchor : P.part v = true → ∃ q t : Face G, ∃ b : Fin n,
      TwoThirds P r q b v t ∧ cut.bond.band < cut.F b)
    {x : Fin n} (black : P.part x = false) (lev : level P r x = cut.bond.firstLayer)
    {g h : Face G} (xg : x ∈ g.val) (xh : x ∈ h.val)
    (gHeight : height P r (corner g) = 6*cut.bond.firstLayer)
    (hHeight : 6*cut.bond.firstLayer < height P r (corner h))
    (gSide : cut.bond.shore g = !cut.bond.shore r) (hSide : cut.bond.shore h = !cut.bond.shore r) :
    Strict cut.bond.shore (!cut.bond.shore r) x ∨
      ∃ e : Edge G, atVertex x e ∧ selected P r e ∧
        cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧ oldEdgeLayer P r e = cut.bond.firstLayer := by
  classical
  let c := classColor (G := G) A B
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  have proper := classColor_proper part ac bc cc
  have clash : s r ≠ !s r := by cases s r <;> decide
  by_cases pure : Strict s (!s r) x
  · exact .inl pure
  right
  obtain ⟨z,xz,zRoot⟩ : ∃ z, x ∈ z.val ∧ s z = s r := by
    by_contra! no
    exact pure (fun f xf => (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ (no f xf))
  have gz : g ≠ z := fun eq => clash (zRoot.symm.trans (eq ▸ gSide))
  have hz : h ≠ z := fun eq => clash (zRoot.symm.trans (eq ▸ hSide))
  have gh : g ≠ h := by intro e; rw [e] at gHeight; omega
  have range (f : Face G) (xf : x ∈ f.val) :
      height P r (corner f) = 6*k ∨ height P r (corner f) = 6*(k+1) := by
    have rad := height_of_radius P r xf
    have mf := height_mod P r (corner f)
    have mx := height_mod P r (center x)
    simp [phase,black] at rad mf mx
    unfold level at lev
    omega
  have hH : height P r (corner h) = 6*(k+1) := (range h xh).resolve_left (by omega)
  rcases range z xz with zH | zH
  · obtain ⟨e,atX,side⟩ := incident_dual_edge xg xz gz
    have cross : s (left G e) ≠ s (right G e) := (incident_pair_crossing side).mpr (by
      change s g ≠ s z
      have opp : s g = !s r := gSide
      rw [opp,zRoot]
      exact clash.symm)
    have old := black_two_low_corners_selected P r part ac bc cc qa qb qc ra sq none pb tc first second
      (by omega) black lev xg xh xz gz gh hz gHeight hH zH atX side
    exact ⟨e,atX,old,cross,(selected_layer_at_black P r old atX black).trans lev⟩
  · have agree := cut.late_bounded_high_faces_agree P r sq uv first second early late bounded anchor black xh xz
      hHeight (by omega)
    exact (clash (zRoot.symm.trans (agree.symm.trans hSide))).elim

#print axioms GuardedRelayResidual.late_bounded_high_faces_agree
#print axioms GuardedRelayResidual.late_bounded_black_transition

end HeZhang.FacialMap.Sphere.Branch222
