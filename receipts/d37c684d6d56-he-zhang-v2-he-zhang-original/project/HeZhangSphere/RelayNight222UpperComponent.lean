import HeZhangSphere.RelayNight222Remaining

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private white_terminal_outer_face from HeZhangSphere.Split222RelayAboveWhite
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private mixed_above_peak_contacts old_selected_high_centroid from HeZhangSphere.Split222RelayAbove

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem relay_night_reverse_spoke {a b : Site G} (step : Spoke a b) : Spoke b a := by
  cases step with
  | out inc => exact .back inc
  | back inc => exact .out inc
  | across adj => exact .across (G.symmetric _ _ adj)

private theorem relay_night_upper_join {H : ℕ} {a b c : Site G}
    (ab : Via (fun x => H < height P r x) a b) (bc : Via (fun x => H < height P r x) b c) :
    Via (fun x => H < height P r x) a c := ⟨ab.1,ab.2.trans bc.2⟩

/-- Every two nonroot corners of a missed bond are connected above
the height three units below its first old layer. The stronger root
shore bound puts every connecting white centroid above this threshold. -/
theorem RelayBond.nonroot_corners_joined_at_first_layer
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) {H : ℕ}
    (clearance : H+2 < 6*bond.firstLayer)
    {q t : Face G} (hq : bond.shore q = !bond.shore r) (ht : bond.shore t = !bond.shore r) :
    Via (fun z => H < height P r z) (corner q) (corner t) := by
  let s := bond.shore
  have highCorner {g : Face G} (hg : s g = !s r) : 6*bond.firstLayer ≤ height P r (corner g) := by
    by_contra! low
    have eq := bond.root_shore_below_first_layer P r low
    change s g = s r at eq
    rw [eq] at hg
    cases sr : s r <;> simp [sr] at hg
  have component : ConnectedSide (fun g => s g = !s r) := by
    cases sr : bond.shore r
    · simpa [s,sr] using bond.insideConnected
    · simpa [s,sr] using bond.outsideConnected
  have localJoin {g f : Face G} (adj : Adjacent g f)
      (hg : s g = !s r) (hf : s f = !s r) :
      Via (fun z => H < height P r z) (corner g) (corner f) := by
    obtain ⟨d,dg,df⟩ := adj
    have gEnds := dart_ends ((faceOf_eq G (d := d)).mp dg)
    have fEnds := dart_ends ((faceOf_eq G (d := reverseDart G d)).mp df)
    obtain ⟨x,xg,xf,white⟩ : ∃ x, x ∈ g.val ∧ x ∈ f.val ∧ P.part x = true := by
      cases col : P.part d.val.1
      · exact ⟨_,gEnds.2,fEnds.1,by simp [P.cross _ _ (adjacent G d),col]⟩
      · exact ⟨_,gEnds.1,fEnds.2,col⟩
    have rad := height_of_radius P r xg
    simp [phase,white] at rad
    have gh := highCorner hg
    have fh := highCorner hf
    have xh : H < height P r (center x) := by omega
    have outward : Relation.ReflTransGen
        (fun x y : Site G => Spoke x y ∧ H < height P r x ∧ H < height P r y)
        (corner g) (center x) :=
      .single ⟨Spoke.out xg,by omega,xh⟩
    exact ⟨by omega, outward.tail ⟨Spoke.back xf,xh,by omega⟩⟩
  have joins := component q hq t ht
  induction joins with
  | nil =>
    have qh := highCorner hq
    exact ⟨by omega,.refl⟩
  | snoc pre adj mem ih =>
    exact relay_night_upper_join P r (ih pre.last) (localJoin adj pre.last mem)

/-- Once the first old crossed ring is at least three height units above
both saddle centers, its entire nonroot shore lies in one of the three
actual peak components. The peak of that component is strictly above
the first ring itself. -/
theorem GuardedRelayResidual.nonroot_single_upper_peak_component
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3) :
    let D (x : Site G) := 6*cut.bond.firstLayer-3 < height P r x
    ∃ z, (z = corner p ∨ z = corner t ∨ z = center w) ∧
      6*cut.bond.firstLayer < height P r z ∧
      (∀ q, cut.bond.shore q = !cut.bond.shore r → Via D (corner q) z) ∧
      (z ≠ corner p → cut.bond.shore p = cut.bond.shore r) ∧
      (z ≠ corner t → cut.bond.shore t = cut.bond.shore r) := by
  let k := cut.bond.firstLayer
  let D (x : Site G) := 6*k-3 < height P r x
  let s := cut.bond.shore
  obtain ⟨e,et,eh,old,layer,_⟩ := cut.bond.firstCrossings (s r)
  let g := head P e
  have gs : s g = !s r := eh
  have pos : 0 < k := by
    change oldEdgeLayer P r e = k at layer
    unfold oldEdgeLayer at layer
    unfold selected at old
    omega
  obtain ⟨x,_,_,_,xg',xh⟩ := old_selected_high_centroid P r old
  have xg : x ∈ g.val := xg'
  rw [layer] at xh
  have xHigh : 6*k < height P r (center x) := by omega
  have gHeight : height P r (corner g) = 6*k := by
    have side : g ∈ sides e := by rw [main_sides P]; simp [g]
    have h := selected_at_height P r old side
    change height P r (corner g) = 6*oldEdgeLayer P r e at h
    rwa [layer] at h
  have strong := (mixed_above_peak_contacts P r part ac bc cc qa qb qc ra sq none pb tc first second diff
    (show height P r (center u) ≤ 6*k by omega) (show height P r (center v) ≤ 6*k by omega)).1 _ xHigh
  obtain ⟨_,pt,pw,tw⟩ := mixed_above_peak_contacts P r part ac bc cc qa qb qc ra sq none
    pb tc first second diff pastU pastV
  have start : Via D (corner g) (center x) := by
    exact ⟨by dsimp [D]; omega, .single ⟨Spoke.out xg,by dsimp [D]; omega,by dsimp [D]; omega⟩⟩
  have all {z : Site G} (route : Via (fun z => 6*k < height P r z) (center x) z) :
      6*k < height P r z ∧ ∀ q, s q = !s r → Via D (corner q) z := by
    refine ⟨(via_symm route).1,fun q hq => ?_⟩
    have toG : Via D (corner q) (corner g) :=
      cut.bond.nonroot_corners_joined_at_first_layer P r (H := 6*k-3) (by omega) hq gs
    have toZ : Via D (center x) z :=
      ⟨(Nat.sub_le _ _).trans_lt route.1,
        route.2.mono (fun _ _ step => ⟨step.1,(Nat.sub_le _ _).trans_lt step.2.1,
          (Nat.sub_le _ _).trans_lt step.2.2⟩)⟩
    exact relay_night_upper_join P r toG (relay_night_upper_join P r start toZ)
  have off {q : Face G} (excl : ¬s q = !s r) : s q = s r := by
    cases rt : s r <;> cases qSide : s q <;> simp_all
  rcases strong with atB|atC|atShared
  · obtain ⟨peak,inside⟩ := all atB
    refine ⟨corner p,.inl rfl,peak,inside,fun neq => (neq rfl).elim,fun _ => off ?_⟩
    exact fun h => pt (via_symm (inside t h))
  · obtain ⟨peak,inside⟩ := all atC
    refine ⟨corner t,.inr (.inl rfl),peak,inside,fun _ => off ?_,fun neq => (neq rfl).elim⟩
    exact fun h => pt (inside p h)
  · obtain ⟨peak,inside⟩ := all atShared
    exact ⟨center w,.inr (.inr rfl),peak,inside,fun _ => off (fun h => pw (inside p h)),
      fun _ => off (fun h => tw (inside t h))⟩

private theorem GuardedRelayResidual.shared_terminal_local_bounds
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3)
    (terminal : height P r (center w) ≤ 6*cut.bond.firstLayer+4)
    (component : ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => 6*cut.bond.firstLayer-3 < height P r x) (corner q) (center w)) :
    let k := cut.bond.firstLayer
    let D (x : Site G) := 6*k-3 < height P r x
    (∀ x, Via D x (center w) → height P r x ≤ height P r (center w)) ∧
    (∀ q, cut.bond.shore q = !cut.bond.shore r →
      ∃ x ∈ q.val, P.part x = false ∧ height P r (center x) = 6*k+2 ∧
        Via D (center x) (center w)) := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let H := 6*k-3
  let D (x : Site G) := H < height P r x
  obtain ⟨_,_,pw,tw⟩ := mixed_above_peak_contacts P r part ac bc cc qa qb qc ra sq none
    pb tc first second diff pastU pastV
  have wPastU : height P r (center u) ≤ height P r (center w) := by
    obtain ⟨_,_,_,_,path⟩ := first.arms
    exact (via_symm path).1.le
  have wPastV : height P r (center v) ≤ height P r (center w) := by
    obtain ⟨_,_,_,_,path⟩ := second.arms
    exact (via_symm path).1.le
  obtain ⟨cover,_,_,_⟩ := mixed_above_peak_contacts P r part ac bc cc qa qb qc ra sq none
    pb tc first second diff wPastU wPastV
  have bound {x : Site G} (route : Via D x (center w)) : height P r x ≤ height P r (center w) := by
    by_contra! high
    have lower : H ≤ height P r (center w) := (via_symm route).1.le
    have lift {y : Site G} (step : Via (fun x => height P r (center w) < height P r x) x y) :
        Via D x y :=
      ⟨lower.trans_lt step.1,
        step.2.mono (fun _ _ e => ⟨e.1,lower.trans_lt e.2.1,lower.trans_lt e.2.2⟩)⟩
    rcases cover x high with toB|toC|toW
    · exact pw (relay_night_upper_join P r (via_symm (lift toB)) route)
    · exact tw (relay_night_upper_join P r (via_symm (lift toC)) route)
    · exact (Nat.lt_irrefl _) (via_symm toW).1
  refine ⟨fun _ route => bound route,?_⟩
  obtain ⟨slots,_⟩ := mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second
  intro q opp
  have route : Via D (corner q) (center w) := component q opp
  have up := bound route
  have mod := height_mod P r (corner q)
  simp [phase] at mod
  have lowerQ : 6*k ≤ height P r (corner q) := by
    by_contra! low
    have side := cut.bond.root_shore_below_first_layer P r low
    rw [side] at opp
    cases sr : s r <;> simp [s,sr] at opp
  have gh : height P r (corner q) = 6*k := by omega
  have qr : q ≠ r := by
    intro eq
    rw [eq] at opp
    cases sr : s r <;> simp [s,sr] at opp
  have qp : q ≠ p := fun eq => pw (eq ▸ route)
  have qt : q ≠ t := fun eq => tw (eq ▸ route)
  obtain ⟨e,⟨live,tailE⟩,_⟩ := (regular_layer_ports P r (slots q qr qp qt) gh).1
  obtain ⟨old,layer⟩ := (old_layer_positive_iff P r k e).mp live
  obtain ⟨x,_,black,xOn,_,xh⟩ := old_selected_high_centroid P r old
  rw [tailE] at xOn
  change oldEdgeLayer P r e = k at layer
  rw [layer] at xh
  have xHigh : D (center x) := by dsimp [D,H]; omega
  exact ⟨x,xOn,black,xh,xHigh,route.2.head ⟨Spoke.back xOn,xHigh,route.1⟩⟩

/-- The component of a black shared peak cannot support a terminal
omission even if an outer integer peak is higher elsewhere. Every
nonroot face in that component would meet the same black centroid. -/
theorem GuardedRelayResidual.no_black_shared_terminal_component
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3)
    (terminal : height P r (center w) = 6*cut.bond.firstLayer+2)
    (component : ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => 6*cut.bond.firstLayer-3 < height P r x) (corner q) (center w)) : False := by
  classical
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (x : Site G) := 6*k-3 < height P r x
  obtain ⟨bound,localApex⟩ := cut.shared_terminal_local_bounds P r
    part ac bc cc qa qb qc ra sq none diff pb tc first second pastU pastV (by omega) component
  have peakUnique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have atW (q : Face G) (opp : s q = !s r) : w ∈ q.val := by
    obtain ⟨x,xOn,black,xh,xRoute⟩ := localApex q opp
    have xPeak : CenterPeak P r x := by
      have noHigher {y : Site G} (near : Spoke (center x) y) :
          height P r y ≤ height P r (center x) := by
        by_contra! up
        have yh : D y := xRoute.1.trans up
        have joined : Via D y (center w) :=
          ⟨yh,xRoute.2.head ⟨relay_night_reverse_spoke near,yh,xRoute.1⟩⟩
        have upper := bound y joined
        omega
      refine ⟨fun g xg => lt_of_le_of_ne (noHigher (.back xg)) (radial_ne P r xg).symm,?_⟩
      intro y adj
      have yw : P.part y = true := by simp [P.cross _ _ adj,black]
      have ym := height_mod P r (center y)
      simp [phase,yw] at ym
      have upper := noHigher (.across adj)
      omega
    exact peakUnique x xPeak ▸ xOn
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  let U := (Finset.univ : Finset (Face G)).filter (fun q => q.val ∈ A ∧ s q = !s r)
  have atMost : U.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
    obtain ⟨_,haA,haS⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,hbA,hbS⟩ := Finset.mem_filter.mp hb
    exact around_distinct G c proper (atW a haS) (atW b hbS) (by simp [c,classColor,haA,hbA]))
  have many : 2 ≤ U.card := (cut.bond.covered (!s r)).1
  omega

/-- In a component ending at a white shared peak, the terminal collar
has at most two faces per color. A matched omission would need all of
them on its nonroot side and could not cross an old edge there. -/
theorem GuardedRelayResidual.no_white_shared_terminal_component
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3)
    (terminal : height P r (center w) = 6*cut.bond.firstLayer+4)
    (component : ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => 6*cut.bond.firstLayer-3 < height P r x) (corner q) (center w)) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (x : Site G) := 6*k-3 < height P r x
  obtain ⟨bound,localApex⟩ := cut.shared_terminal_local_bounds P r
    part ac bc cc qa qb qc ra sq none diff pb tc first second pastU pastV terminal.le component
  have peakUnique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have whiteW : P.part w = true := by
    have mod := height_mod P r (center w)
    cases c : P.part w <;> simp [phase,c,terminal] at mod ⊢
  have stepRoute {x y : Site G} (fromX : Via D x (center w)) (step : Spoke x y)
      (hy : height P r x ≤ height P r y) : Via D y (center w) := by
    have on : D y := lt_of_lt_of_le fromX.1 hy
    exact ⟨on,fromX.2.head ⟨relay_night_reverse_spoke step,on,fromX.1⟩⟩
  have neighbor {x : Fin n} (black : P.part x = false) (xh : height P r (center x) = 6*k+2)
      (route : Via D (center x) (center w)) : x ∈ G.neighbors w := by
    have cornerLow (f : Face G) (xf : x ∈ f.val) : height P r (corner f) < height P r (center x) := by
      apply lt_of_not_ge
      intro ge
      have top := bound _ (stepRoute route (.back xf) ge)
      have mod := height_mod P r (corner f)
      simp [phase] at mod
      omega
    have higher : ∃ y ∈ G.neighbors x, height P r (center x) ≤ height P r (center y) := by
      apply Classical.byContradiction
      intro no
      push_neg at no
      have eq := peakUnique x ⟨cornerLow,no⟩
      rw [eq,whiteW] at black
      contradiction
    obtain ⟨y,xy,hy⟩ := higher
    have yw : P.part y = true := by simp [P.cross _ _ xy,black]
    have yRoute := stepRoute route (.across xy) hy
    have yUpper := bound _ yRoute
    have ym := height_mod P r (center y)
    simp [phase,yw] at ym
    have yHeight : height P r (center y) = 6*k+4 := by omega
    have cannotRise {a : Site G} (edge : Spoke (center y) a) :
        height P r a ≤ height P r (center y) := by
      apply le_of_not_gt
      intro gt
      have top := bound _ (stepRoute yRoute edge gt.le)
      omega
    have yPeak : CenterPeak P r y := by
      refine ⟨fun q yq => lt_of_le_of_ne (cannotRise (.back yq)) (radial_ne P r yq).symm,?_⟩
      intro z yz
      have zb : P.part z = false := by simp [P.cross _ _ yz,yw]
      have zm := height_mod P r (center z)
      simp [phase,zb] at zm
      have le := cannotRise (.across yz)
      omega
    exact peakUnique y yPeak ▸ G.symmetric _ _ xy
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨L⟩ := link_exists (G := G) w
  have collar {q : Face G} (opp : s q = !s r) : ∃ j, L.nbr j ∈ q.val := by
    obtain ⟨x,xq,xb,xh,route⟩ := localApex q opp
    obtain ⟨j,eq⟩ := L.neighbors x (neighbor xb xh route)
    exact ⟨j,eq.symm ▸ xq⟩
  have blackNeighborColor {q : Face G} {i : Fin 3} (hit : L.nbr i ∈ q.val) :
      ∃ j, c q = c (L.face j) ∧ (w ∈ q.val ∨ j = i) := by
    by_cases wq : w ∈ q.val
    · obtain ⟨j,rfl⟩ := L.corners q wq
      exact ⟨j,rfl,.inl wq⟩
    · exact ⟨i,tip_color L c proper hit wq,.inr rfl⟩
  have coverColor (X : List (List (Fin n))) (j : ZMod 3)
      (equiv : ∀ q : Face G, c q = j ↔ q.val ∈ X) (many : 2 ≤ shoreCount s (!s r) X)
      {q : Face G} {i : Fin 3} (hit : L.nbr i ∈ q.val) (col : c q = j) : s q = !s r := by
    obtain ⟨a,qaColor,_⟩ := blackNeighborColor hit
    obtain ⟨outer,outOn,wOut,uniqueOuter⟩ := white_terminal_outer_face L a
    have locate (f : Face G) (fColor : c f = j) (nbor : ∃ b, L.nbr b ∈ f.val) :
        f = L.face a ∨ f = outer := by
      obtain ⟨b,fb⟩ := nbor
      by_cases wf : w ∈ f.val
      · exact .inl (around_distinct G c proper wf (L.incident a) (fColor.trans (qaColor.symm.trans col).symm))
      · have sameColor := (tip_color L c proper fb wf).symm.trans
          (fColor.trans (qaColor.symm.trans col).symm)
        have ba := L.faces (around_distinct G c proper (L.incident b) (L.incident a) sameColor)
        exact .inr (uniqueOuter f (ba ▸ fb) wf)
    apply Classical.byContradiction
    intro off
    have count : shoreCount s (!s r) X ≤ 1 := by
      let other := if q = L.face a then outer else L.face a
      have subset : (Finset.univ.filter (fun f : Face G => f.val ∈ X ∧ s f = !s r)) ⊆ {other} := by
        intro f hf
        obtain ⟨_,mem,opp⟩ := Finset.mem_filter.mp hf
        have fq : f ≠ q := fun eq => off (eq ▸ opp)
        have form := locate f ((equiv f).mpr mem) (collar opp)
        have qForm := locate q col ⟨i,hit⟩
        apply Finset.mem_singleton.mpr
        rcases form with fe|fe <;> rcases qForm with qe|qe
        · exact (fq (fe.trans qe.symm)).elim
        · have qNotInner : q ≠ L.face a := fun eq => wOut (qe ▸ (eq.symm ▸ L.incident a))
          simpa [other,qNotInner] using fe
        · simpa [other,qe] using fe
        · exact (fq (fe.trans qe.symm)).elim
      exact (Finset.card_le_card subset).trans_eq (Finset.card_singleton _)
    omega
  have all (q : Face G) (j : Fin 3) (hit : L.nbr j ∈ q.val) : s q = !s r := by
    have range : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    obtain ⟨ma,ab,bc⟩ := cut.bond.covered (!s r)
    change 2 ≤ shoreCount s (!s r) A at ma
    rcases range (c q) with a|b|d
    · exact coverColor A 0 (fun _ => main_class_A_iff) ma hit a
    · exact coverColor B 1 (fun _ => main_class_B_iff part) (ab ▸ ma) hit b
    · exact coverColor C 2 (fun _ => main_class_C_iff part) (bc ▸ (ab ▸ ma)) hit d
  obtain ⟨e,headSide,tailSide,old,layer,_⟩ := cut.bond.firstCrossings (s r)
  obtain ⟨x,_,black,xa,xb,xh⟩ := old_selected_high_centroid P r old
  rw [layer] at xh
  have xHigh : D (center x) := by dsimp [D]; omega
  have route : Via D (corner (head P e)) (center w) := component _ tailSide
  have xRoute : Via D (center x) (center w) := ⟨xHigh,route.2.head ⟨Spoke.back xb,xHigh,route.1⟩⟩
  obtain ⟨j,eq⟩ := L.neighbors x (neighbor black xh xRoute)
  have opp := all (tail P e) j (eq.symm ▸ xa)
  have clash := headSide.symm.trans opp
  change s r = !s r at clash
  cases sr : s r <;> simp [sr] at clash

/-- Above both saddles and with three height units of clearance, a
missed bond reaches one original peak component and starts strictly
before that component's terminal band. -/
theorem GuardedRelayResidual.strictly_before_own_upper_peak
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3) :
    let k := cut.bond.firstLayer
    let D (x : Site G) := 6*k-3 < height P r x
    ∃ z, (∀ q, cut.bond.shore q = !cut.bond.shore r → Via D (corner q) z) ∧
      ((z = corner p ∧ 6*k < height P r (corner p)) ∨
        (z = corner t ∧ 6*k < height P r (corner t)) ∨
        (z = center w ∧ k < level P r w)) := by
  obtain ⟨z,kind,peakHeight,component,_,_⟩ := cut.nonroot_single_upper_peak_component P r part ac bc cc
    qa qb qc ra sq none diff pb tc first second pastU pastV
  refine ⟨z,component,?_⟩
  rcases kind with rfl|rfl|rfl
  · exact .inl ⟨rfl,peakHeight⟩
  · exact .inr (.inl ⟨rfl,peakHeight⟩)
  · refine .inr (.inr ⟨rfl,?_⟩)
    apply lt_of_not_ge
    intro notHigher
    have mod := height_mod P r (center w)
    have k_eq : level P r w = cut.bond.firstLayer := by unfold level at *; omega
    unfold level at k_eq
    cases white : P.part w
    · simp [phase,white] at mod
      have endAt : height P r (center w) = 6*cut.bond.firstLayer+2 := by omega
      exact cut.no_black_shared_terminal_component P r part ac bc cc qa qb qc ra sq none diff pb tc
        first second pastU pastV endAt component
    · simp [phase,white] at mod
      have endAt : height P r (center w) = 6*cut.bond.firstLayer+4 := by omega
      exact cut.no_white_shared_terminal_component P r part ac bc cc qa qb qc ra sq none diff pb tc
        first second pastU pastV endAt component

/-- Once an omission has cleared the earlier saddle, it cannot use
both that saddle's outer component and the component containing the
other two peaks. The statement joins the entire nonroot shore. -/
theorem GuardedRelayResidual.nonroot_component_after_early_saddle
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (ordered : height P r (center u) ≤ height P r (center v))
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3) :
    let k := cut.bond.firstLayer
    let s := cut.bond.shore
    let D (z : Site G) := 6*k-3 < height P r z
    (∀ q, s q = !s r → Via D (corner q) (corner p)) ∧ s t = s r ∨
    (s p = s r ∧ ∃ z, (z = corner t ∨ z = center w) ∧
      ∀ q, s q = !s r → Via D (corner q) z) := by
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (z : Site G) := 6*k-3 < height P r z
  change (∀ q, s q = !s r → Via D (corner q) (corner p)) ∧ s t = s r ∨ _
  obtain ⟨cover,pt,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second diff ordered pastU
  obtain ⟨e,_,eh,old,band,_⟩ := cut.bond.firstCrossings (s r)
  let q₀ := head P e
  have hq₀ : s q₀ = !s r := eh
  have positive : 0 < k := by
    change oldEdgeLayer P r e = k at band
    unfold oldEdgeLayer at band
    unfold selected at old
    omega
  have qHigh : D (corner q₀) := by
    have qAt : q₀ ∈ sides e := by rw [main_sides P]; simp [q₀]
    have qh := selected_at_height P r old qAt
    change height P r (corner q₀) = 6*oldEdgeLayer P r e at qh
    rw [band] at qh
    dsimp [D]
    omega
  have all {z : Site G} (dest : Via D (corner q₀) z) (q : Face G) (hq : s q = !s r) :
      Via D (corner q) z :=
    relay_night_upper_join P r (cut.bond.nonroot_corners_joined_at_first_layer P r (by omega) hq hq₀) dest
  have off {q : Face G} (bad : ¬s q = !s r) : s q = s r := by
    cases rt : s r <;> cases side : s q <;> simp_all
  rcases cover _ qHigh with atP|atT|atW
  · exact .inl ⟨all atP,off (fun h => pt (via_symm (all atP t h)))⟩
  · exact .inr ⟨off (fun h => pt (all atT p h)),corner t,.inl rfl,all atT⟩
  · exact .inr ⟨off (fun h => pw (all atW p h)),center w,.inr rfl,all atW⟩

#print axioms RelayBond.nonroot_corners_joined_at_first_layer
#print axioms GuardedRelayResidual.nonroot_single_upper_peak_component
#print axioms GuardedRelayResidual.no_black_shared_terminal_component
#print axioms GuardedRelayResidual.no_white_shared_terminal_component
#print axioms GuardedRelayResidual.strictly_before_own_upper_peak
#print axioms GuardedRelayResidual.nonroot_component_after_early_saddle

end HeZhang.FacialMap.Sphere.Branch222
