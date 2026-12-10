import HeZhangSphere.Takeover222CompleteCutoffTerminal

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join edge_has_nonroot_face from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private isolated_high_corner from HeZhangSphere.Takeover222CompleteOuterTerminal
open private RelayBond.bounded_or_crosses_next from HeZhangSphere.Takeover222CompleteUpperEntry
open private no_bounded_large_high no_deep_integer_bounded_bond strict_above_bounded
  from HeZhangSphere.Takeover222CompleteUpperBounded

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The stronger shore connection also excludes the band directly
above a white two-thirds saddle, using the same exact relay support. -/
theorem GuardedRelayResidual.no_upper_bond_above_saddle_layers
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    (entries : RelaySaddleEntries P r u v w p t cut.ab cut.ca)
    (above : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let H := 6*k-2
  let D (z : Site G) := H < height P r z
  let D' (z : Site G) := 6*k+4 < height P r z
  let whole (z : Site G) := ∀ g, s g = !s r → Via D (corner g) z
  have kPos : 0 < k := by omega
  have near : H < 6*k := by dsimp [H]; omega
  have pastU : height P r (center u) ≤ H := by
    have mod := height_mod P r (center u)
    dsimp [H]
    unfold level at above
    cases col : P.part u <;> simp [phase,col] at mod <;> omega
  have pastV : height P r (center v) ≤ H := by
    have mod := height_mod P r (center v)
    dsimp [H]
    unfold level at above
    cases col : P.part v <;> simp [phase,col] at mod <;> omega
  have joined (a b : Face G) (aShore : s a = !s r) (bShore : s b = !s r) : Via D (corner a) (corner b) :=
    cut.nonroot_joined_above_stop_bridge P r sq uv first second entries aShore bShore
  obtain ⟨cover,pt,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv pastU pastV
  have hu : height P r (center u) ≤ 6*k+4 := by dsimp [H] at pastU; omega
  have hv : height P r (center v) ≤ 6*k+4 := by dsimp [H] at pastV; omega
  obtain ⟨highCover,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have weaken {a b : Site G} (route : Via D' a b) : Via D a b := by
    have low (x : Site G) (hi : D' x) : D x := by dsimp [D,D',H] at *; omega
    exact ⟨low _ route.1,route.2.mono (fun _ _ step => ⟨step.1,low _ step.2.1,low _ step.2.2⟩)⟩
  obtain ⟨e,et,eh,old,layer,_⟩ := cut.bond.firstCrossings true
  have crossed : s (left G e) ≠ s (right G e) := by
    have diff : s (tail P e) ≠ s (head P e) := by simp [s,et,eh]
    cases col : P.part (src G e) <;> simpa [tail,head,col,ne_comm] using diff
  obtain ⟨g,gs,gn⟩ := edge_has_nonroot_face r crossed
  have gHeight := selected_at_height P r old gs
  change height P r (corner g) = 6*oldEdgeLayer P r e at gHeight
  rw [layer] at gHeight
  have gg : D (corner g) := by dsimp [D,H]; omega
  have loc : whole (corner p) ∨ whole (corner t) ∨ whole (center w) := by
    have push {z} (route : Via D (corner g) z) : whole z :=
      fun h hm => high_join (joined h g hm gn) route
    exact (cover _ gg).imp push (Or.imp push push)
  have outerHigh {p' : Face G} (nonroot : whole (corner p')) (zero : arity P r p' = 0) :
      6*k < height P r (corner p') := by
    have high := (via_symm (nonroot g gn)).1
    have mod := height_mod P r (corner p')
    simp [phase] at mod
    have qr : p' ≠ r := by
      intro eq
      change H < height P r (corner p') at high
      rw [eq,root_height] at high
      omega
    by_cases higher : 6*k < height P r (corner p')
    · exact higher
    exfalso
    have atK : height P r (corner p') = 6*k := by dsimp [D,H] at high; omega
    have low (x : Fin n) (xp : x ∈ p'.val) : height P r (center x) ≤ H := by
      have ll := zero_arity_centers P r qr zero x xp
      have rad := height_of_radius P r xp
      dsimp [H]
      cases col : P.part x <;> simp [phase,col] at rad <;> omega
    have eq := isolated_high_corner P r low (nonroot g gn)
    have a1 := endpoints_on_face (show atVertex (src G e) e from .inl rfl) gs
    have b1 := endpoints_on_face (show atVertex (dst G e) e from .inr rfl) gs
    have oldLevel (x : Fin n) (xg : x ∈ g.val) : level P r x = k-1 := by
      have h := low x (eq ▸ xg)
      have rad := height_of_radius P r xg
      dsimp [H] at h
      unfold level
      cases col : P.part x <;> simp [phase,col] at rad <;> omega
    exact old ((oldLevel _ a1).trans (oldLevel _ b1).symm)
  have pastPeak (place : whole (center w)) : k < level P r w := by
    have bound := (via_symm (place g gn)).1
    have wm := height_mod P r (center w)
    by_cases higher : k < level P r w
    · exact higher
    exfalso
    have le := Nat.le_of_not_gt higher
    have wAt : level P r w = k := by
      dsimp [D,H] at bound
      unfold level at le ⊢
      cases col : P.part w <;> simp [phase,col] at wm <;> omega
    unfold level at wAt
    cases col : P.part w
    · simp [phase,col] at wm
      have eq : height P r (center w) = 6*k+2 := by omega
      exact cut.no_black_shared_terminal_component_at P r part ac bc cc qa qb qc ra sq none uv pb tc
        first second pastU pastV near eq place
    · simp [phase,col] at wm
      have eq : height P r (center w) = 6*k+4 := by omega
      exact cut.no_white_shared_terminal_component_at P r part ac bc cc qa qb qc ra sq none uv pb tc
        first second pastU pastV near eq place
  have bounded := (RelayBond.bounded_or_crosses_next P r cut.bond).resolve_right (by
    rintro ⟨d,dc,do',band⟩
    have later : k < oldEdgeLayer P r d := by omega
    rcases loc with pPlace|tPlace|wPlace
    · exact cut.no_spanning_outer_band_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv record
        pastU pastV near joined above (.inl rfl) pPlace dc do' later
    · exact cut.no_spanning_outer_band_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv record
        pastU pastV near joined above (.inr rfl) tPlace dc do' later
    · have wPast := pastPeak wPlace
      by_cases top : level P r w = k+1
      · exact cut.no_spanning_shared_at_peak_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv
          record pastU pastV near above wPlace dc do' band top
      · exact cut.no_spanning_shared_below_peak_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv
          record pastU pastV near above wPlace dc do' later (by omega))
  obtain ⟨slotsP,slotsT,slotsU,slotsV,trace⟩ := record.withdrawals P r
  have count := cut.upper_at_most_two_crossings_at P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv trace pastU pastV near joined loc pastPeak
  have ears : fullEars P r k = ∅ := by
    have h := no_full_ear_after_both_mixed_saddles P r sq uv first second (k := k-1) (by omega)
    rwa [show k-1+1 = k by omega] at h
  have earsNext := no_full_ear_after_both_mixed_saddles P r sq uv first second above.le
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have highD' (g : Face G) (hg : 6*k < height P r (corner g)) : D' (corner g) := by
    have hm := height_mod P r (corner g)
    simp [phase] at hm
    dsimp [D']
    omega
  have outer {m : Face G} (position : m = p ∨ m = t) (place : whole (corner m)) : False := by
    have zero : arity P r m = 0 :=
      position.elim (fun h => h.symm ▸ first.integer) (fun h => h.symm ▸ second.integer)
    have high := outerHigh place zero
    have rem := height_mod P r (corner m)
    simp [phase] at rem
    by_cases just : height P r (corner m) = 6*(k+1)
    · exact cut.no_bounded_outer_terminal_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv
        record pastU pastV near joined above position just place bounded
    have apart : ¬Via D (corner m) (center w) :=
      position.elim (fun h => h.symm ▸ pw) (fun h => h.symm ▸ tw)
    have rises (g : Face G) (hg : 6*k < height P r (corner g)) (toM : Via D (corner g) (corner m)) :
        Via D' (corner g) (corner m) := by
      rcases highCover _ (highD' g hg) with toP|toT|toW
      · rcases position with rfl|rfl
        · exact toP
        · exact (pt (high_join (via_symm (weaken toP)) toM)).elim
      · rcases position with rfl|rfl
        · exact (pt (high_join (via_symm toM) (weaken toT))).elim
        · exact toT
      · exact (apart (high_join (via_symm toM) (weaken toW))).elim
    obtain ⟨anchor,whiteHigh⟩ := cut.bond.bounded_integer_peak_white_supply_at P r cut.unit ears near bounded
      place (fun path => apart (via_symm path)) unique (highD' m high) rises
    have width := upper_relay_bounded_width P r bounded
      (fun _ pure => cut.bond.nonroot_strict_level_of_no_ear P r ears pure)
      whiteHigh earsNext cut.bond.matching (cut.bond.paired _) count
    exact no_deep_integer_bounded_bond P r cut.bond bounded (by omega) anchor width noThree
  rcases loc with pPlace|tPlace|wPlace
  · exact outer (.inl rfl) pPlace
  · exact outer (.inr rfl) tPlace
  have late := pastPeak wPlace
  have rises (g : Face G) (hg : 6*k < height P r (corner g)) (toW : Via D (corner g) (center w)) :
      Via D' (corner g) (center w) := by
    rcases highCover _ (highD' g hg) with toP|toT|path
    · exact (pw (high_join (via_symm (weaken toP)) toW)).elim
    · exact (tw (high_join (via_symm (weaken toT)) toW)).elim
    · exact path
  obtain ⟨L⟩ := link_exists (G := G) w
  have aHigh : D' (corner (L.face 0)) := highD' _ (by
    have h := lower_relay_corner_height_ge_layer P r (rfl : level P r w = level P r w) (L.incident 0)
    omega)
  have wHigh : D' (center w) := aHigh.trans (first.fractional.1 _ (L.incident 0))
  have anchor : Via D' (corner (L.face 0)) (center w) :=
    ⟨aHigh,.single ⟨.out (L.incident 0),aHigh,wHigh⟩⟩
  obtain ⟨atA,whiteHigh⟩ := cut.bond.bounded_component_white_supply_at P r cut.unit ears near bounded wPlace
    (fun x _ lev peak _ => by rw [unique x peak] at lev; omega) anchor rises
  have wPure := atA ▸ strict_above_bounded P r bounded late (L.incident 0)
  by_cases larger : ∃ x ∈ G.neighbors w, k < level P r x
  · obtain ⟨x,adj,high⟩ := larger
    obtain ⟨q,_,_,wq,xq,_,_⟩ := edge_faces adj
    have px := wPure q wq ▸ strict_above_bounded P r bounded high xq
    have width := upper_relay_bounded_width P r bounded
      (fun _ pure => cut.bond.nonroot_strict_level_of_no_ear P r ears pure)
      whiteHigh earsNext cut.bond.matching (cut.bond.paired _) count
    exact no_bounded_large_high P r cut.bond
      ⟨w,x,decide_eq_true ⟨late,wPure⟩,decide_eq_true ⟨high,px⟩,
        fun eq => (G.simple w).2 (eq.symm ▸ adj)⟩ width noThree
  have black : P.part w = false := by
    cases col : P.part w
    · rfl
    · have nb : P.part (L.nbr 0) = false := by simp [P.cross _ _ (L.adjacent 0),col]
      have step := level_step r (G.symmetric _ _ (L.adjacent 0)) nb
      have low : level P r (L.nbr 0) ≤ k := Nat.le_of_not_gt (fun h => larger ⟨_,L.adjacent 0,h⟩)
      omega
  have neighbors (x : Fin n) (adj : x ∈ G.neighbors w) : level P r x = k := by
    have low : level P r x ≤ k := Nat.le_of_not_gt (fun h => larger ⟨x,adj,h⟩)
    have step := level_step r adj black
    omega
  have wLayer : level P r w = k+1 := by
    have eq := neighbors _ (L.adjacent 0)
    have step := level_step r (L.adjacent 0) black
    omega
  have top : height P r (center w) = 6*(k+1)+2 := by
    have mod := height_mod P r (center w)
    simp [phase,black] at mod
    unfold level at wLayer
    omega
  exact cut.no_bounded_black_terminal_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    record pastU pastV near above top neighbors wPlace bounded

#print axioms GuardedRelayResidual.no_upper_bond_above_saddle_layers

end HeZhang.FacialMap.Sphere.Branch222
