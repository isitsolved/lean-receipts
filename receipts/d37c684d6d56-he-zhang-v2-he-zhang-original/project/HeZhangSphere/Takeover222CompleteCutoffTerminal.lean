import HeZhangSphere.Takeover222CompleteCloseUpper

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private white_terminal_outer_face from HeZhangSphere.Split222RelayAboveWhite
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private old_selected_high_centroid from HeZhangSphere.Split222RelayAbove
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private relay_night_upper_join relay_night_reverse_spoke from HeZhangSphere.RelayNight222UpperComponent

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem GuardedRelayResidual.shared_terminal_local_bounds_at
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {H : ℕ} (pastU : height P r (center u) ≤ H) (pastV : height P r (center v) ≤ H)
    (near : H < 6*cut.bond.firstLayer)
    (terminal : height P r (center w) ≤ 6*cut.bond.firstLayer+4)
    (component : ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => H < height P r x) (corner q) (center w)) :
    let k := cut.bond.firstLayer
    let D (x : Site G) := H < height P r x
    (∀ x, Via D x (center w) → height P r x ≤ height P r (center w)) ∧
    (∀ q, cut.bond.shore q = !cut.bond.shore r →
      ∃ x ∈ q.val, P.part x = false ∧ height P r (center x) = 6*k+2 ∧
        Via D (center x) (center w)) := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (x : Site G) := H < height P r x
  obtain ⟨_,_,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none
    pb tc first second diff pastU pastV
  have wPastU : height P r (center u) ≤ height P r (center w) := by
    obtain ⟨_,_,_,_,path⟩ := first.arms
    exact (via_symm path).1.le
  have wPastV : height P r (center v) ≤ height P r (center w) := by
    obtain ⟨_,_,_,_,path⟩ := second.arms
    exact (via_symm path).1.le
  obtain ⟨cover,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none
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
  have xHigh : D (center x) := by dsimp [D]; omega
  exact ⟨x,xOn,black,xh,xHigh,route.2.head ⟨Spoke.back xOn,xHigh,route.1⟩⟩

/-- The component of a black shared peak cannot support a terminal
omission even if an outer integer peak is higher elsewhere. Every
nonroot face in that component would meet the same black centroid. -/
theorem GuardedRelayResidual.no_black_shared_terminal_component_at
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {H : ℕ} (pastU : height P r (center u) ≤ H) (pastV : height P r (center v) ≤ H)
    (near : H < 6*cut.bond.firstLayer)
    (terminal : height P r (center w) = 6*cut.bond.firstLayer+2)
    (component : ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => H < height P r x) (corner q) (center w)) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (x : Site G) := H < height P r x
  obtain ⟨bound,localApex⟩ := cut.shared_terminal_local_bounds_at P r
    part ac bc cc qa qb qc ra sq none diff pb tc first second pastU pastV near (by omega) component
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
theorem GuardedRelayResidual.no_white_shared_terminal_component_at
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {H : ℕ} (pastU : height P r (center u) ≤ H) (pastV : height P r (center v) ≤ H)
    (near : H < 6*cut.bond.firstLayer)
    (terminal : height P r (center w) = 6*cut.bond.firstLayer+4)
    (component : ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun x => H < height P r x) (corner q) (center w)) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (x : Site G) := H < height P r x
  obtain ⟨bound,localApex⟩ := cut.shared_terminal_local_bounds_at P r
    part ac bc cc qa qb qc ra sq none diff pb tc first second pastU pastV near terminal.le component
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

end HeZhang.FacialMap.Sphere.Branch222
