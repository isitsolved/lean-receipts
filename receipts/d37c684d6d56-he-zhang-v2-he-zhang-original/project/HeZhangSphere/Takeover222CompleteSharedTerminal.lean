import HeZhangSphere.Takeover222CompleteTerminalEntry

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private via_end from HeZhangSphere.Branch330FractionalBondsPeaks
open private local_color_pair_unique from HeZhangSphere.Split222RelayAboveTerminal
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join selected_layer_at_black edge_has_nonroot_face from HeZhangSphere.Takeover222CompleteHighProvenance
open private old_regular_wedge_edge from HeZhangSphere.Takeover222CompleteOuterRise
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private GuardedRelayResidual.shared_slots_below_peak from HeZhangSphere.Takeover222CompleteNoSharedSpan

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem shared_strand_old_below_peak {w : Fin n} {e : Edge G}
    (trace : StrandTraceEdge P r 0 (center w) e) (old : selected P r e) :
    oldEdgeLayer P r e < level P r w := by
  obtain ⟨q,t,b,z,mv,_,path,on⟩ := trace
  obtain ⟨_,_,qe⟩ := on.2.resolve_right (fun new => new.1 old)
  have h := selected_at_height P r old qe
  change height P r (corner q) = 6*oldEdgeLayer P r e at h
  have ht := mv.rise
  have toPeak := via_end (strand_above P r path (H := height P r (corner t)-1) (by omega))
  have mod := height_mod P r (center w)
  unfold level
  cases color : P.part w <;> simp [phase,color] at mod <;> omega

private theorem RelayBond.crossing_endpoint_value {A B C : List (List (Fin n))}
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) {e : Edge G} {x : Fin n}
    (cross : bond.shore (left G e) ≠ bond.shore (right G e)) (atX : atVertex x e) :
    F x = bond.band := by
  rcases atX with h|h
  · exact h ▸ (bond.flat e cross).1
  · exact h ▸ (bond.flat e cross).2

private theorem GuardedRelayResidual.shared_crossing_in_peak_bridge
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q s : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (trace : ∀ e ∈ cut.bt, MiddleWithdrawalTraceWith P r u v w p t outerP outerT innerU innerV
      (SharedBridgePorts P r q s w) e)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H < 6*cut.bond.firstLayer)
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner g) (center w))
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = level P r w) :
    e ∈ cut.bt ∧ SharedBridgePorts P r q s w e := by
  obtain ⟨_,_,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have least := cut.bond.first e cross old
  have he : H < 6*oldEdgeLayer P r e := by omega
  obtain ⟨g,on,opp⟩ := edge_has_nonroot_face r cross
  have toW := component g opp
  have order : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  rcases (relay_crossing P cut.loads cut.bond.flat e cross).mp old with aa|bb|cc'
  · have toP := cut.walkA.selected_in_endpoint_component P r (by decide) cut.orderA aa old he on
    exact (pw (high_join (via_symm toP) toW)).elim
  · rcases trace e bb old with a|d|shared|atU|atV|bridge
    · have toP := a.1.selected_reaches_destination P r old he on
      exact (pw (high_join (via_symm toP) toW)).elim
    · have toT := d.1.selected_reaches_destination P r old he on
      exact (tw (high_join (via_symm toT) toW)).elim
    · have below := shared_strand_old_below_peak P r shared.1 old
      omega
    · have eq := selected_layer_at_black P r old atU.1 atU.2
      unfold level at eq
      omega
    · have eq := selected_layer_at_black P r old atV.1 atV.2
      unfold level at eq
      omega
    · exact ⟨bb,bridge⟩
  · have toT := (cut.walkC.reverse P r).selected_in_endpoint_component P r (by decide)
      order (List.mem_reverse.mpr cc') old he on
    exact (tw (high_join (via_symm toT) toW)).elim

/-- A separated shared upper omission cannot cross the next selected
layer when that layer is the shared peak band. -/
theorem GuardedRelayResidual.no_spanning_shared_at_peak_at
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H < 6*cut.bond.firstLayer)
    (past : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner g) (center w))
    {d : Edge G} (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
    (old : selected P r d) (next : oldEdgeLayer P r d = cut.bond.firstLayer+1)
    (peak : level P r w = cut.bond.firstLayer+1) : False := by
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨slotP,slotT,slotU,slotV,_,_,_,_,q,t',armU,armV,edges⟩ := record.route.oriented
  have asDual {e : Edge G} (h : s (tail P e) ≠ s (head P e)) :
      s (left G e) ≠ s (right G e) := by
    cases bit : P.part (src G e) <;> simpa [tail,head,bit,ne_comm] using h
  have pair {e : Edge G} (crossE : s (left G e) ≠ s (right G e)) (oldE : selected P r e)
      {j : ℕ} (band : oldEdgeLayer P r e = j) :
      ∃ a b : Edge G, a ≠ b ∧ s (left G a) ≠ s (right G a) ∧ s (left G b) ≠ s (right G b) ∧
        selected P r a ∧ selected P r b ∧ oldEdgeLayer P r a = j ∧ oldEdgeLayer P r b = j := by
    obtain ⟨a,at',ah,ao,al,_⟩ := relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat j crossE oldE band true
    obtain ⟨b,bt,bh,bo,bl,_⟩ := relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat j crossE oldE band false
    have ne : a ≠ b := by rintro rfl; simp [at'] at bt
    exact ⟨a,b,ne,asDual (by simp [s,at',ah]),asDual (by simp [s,bt,bh]),ao,bo,al,bl⟩
  have bridge {e : Edge G} (crossE : s (left G e) ≠ s (right G e)) (oldE : selected P r e)
      (band : oldEdgeLayer P r e = level P r w) :=
    cut.shared_crossing_in_peak_bridge P r part ac bc cc qa qb qc ra sq none pb tc first second uv
      (fun e he => (edges e he).1) hu hv near component crossE oldE band
  cases color : P.part w
  · obtain ⟨a,b,ab,ac',bc',ao,bo,al,bl⟩ := pair cross old (next.trans peak.symm)
    obtain ⟨aMid,aPeak⟩ := bridge ac' ao al
    obtain ⟨bMid,bPeak⟩ := bridge bc' bo bl
    have contact {e : Edge G} (p : SharedBridgePorts P r q t' w e) (old : selected P r e) :
        atVertex w e := by
      rcases p.2.1 old with h|h
      · exact h.2
      · simp [color] at h
    exact ab (local_color_pair_unique P r c proper (contact aPeak ao) (contact bPeak bo)
      (cut.walkB.edge_colors P r aMid) (cut.walkB.edge_colors P r bMid))
  · have source {e : Edge G} (crossE : s (left G e) ≠ s (right G e)) (oldE : selected P r e)
        (band : oldEdgeLayer P r e = k) :
        e ∈ cut.bt ∧ (slotU k = some e ∨ slotV k = some e) := by
      have h := GuardedRelayResidual.shared_slots_below_peak P r part ac bc cc qa qb qc ra sq none pb tc first second uv
        cut (fun e he => (edges e he).1.mono P r (fun tag => tag.1.1)) hu hv near component crossE oldE
        (by rw [band,peak]; exact Nat.lt_succ_self _)
      exact ⟨h.1,h.2.imp (fun hu => band ▸ hu oldE) (fun hv => band ▸ hv oldE)⟩
    obtain ⟨e,et,eh,eo,el,_⟩ := cut.bond.firstCrossings true
    have eCross : s (left G e) ≠ s (right G e) := asDual (by
      change cut.bond.shore (tail P e) ≠ cut.bond.shore (head P e)
      simp [et,eh])
    obtain ⟨a,b,ab,ac',bc',ao,bo,al,bl⟩ := pair eCross eo el
    obtain ⟨aMid,aHit⟩ := source ac' ao al
    obtain ⟨bMid,bHit⟩ := source bc' bo bl
    have both : ∃ e f : Edge G, slotU k = some e ∧ slotV k = some f ∧
        e ∈ cut.bt ∧ f ∈ cut.bt ∧ s (left G e) ≠ s (right G e) ∧ s (left G f) ≠ s (right G f) := by
      rcases aHit with aU|aV <;> rcases bHit with bU|bV
      · exact (ab (Option.some.inj (aU.symm.trans bU))).elim
      · exact ⟨a,b,aU,bV,aMid,bMid,ac',bc'⟩
      · exact ⟨b,a,bU,aV,bMid,aMid,bc',ac'⟩
      · exact (ab (Option.some.inj (aV.symm.trans bV))).elim
    obtain ⟨e,f,eSlot,fSlot,eMid,fMid,eCross,fCross⟩ := both
    obtain ⟨_,dPeak⟩ := bridge cross old (next.trans peak.symm)
    have incoming {slot : ℕ → Option (Edge G)} {g : Face G} {a : Edge G}
        (arm : SharedArmTerminal P r slot g w) (hit : slot k = some a)
        (aMid : a ∈ cut.bt) (aCross : s (left G a) ≠ s (right G a)) (gd : g ∈ sides d) : False := by
      obtain ⟨b,wedge,_,hp⟩ := arm.wedge_of_nonempty ⟨k,a,hit⟩
      obtain ⟨adj,off⟩ := hp color
      have heightG := selected_at_height P r old gd
      change height P r (corner g) = 6*oldEdgeLayer P r d at heightG
      rw [next] at heightG
      have route : Strand P r g (center w) := .whiteEnd wedge adj first.fractional
      obtain ⟨g₀,x,z,mv,ax,_,ag⟩ := arm.approach k a (by omega) hit
      obtain ⟨⟨i,ia,i1⟩,⟨j,ja,j2⟩⟩ := cut.walkB.edge_colors P r aMid
      have ij : i ≠ j := fun eq => (by decide : (1 : ZMod 3) ≠ 2) (i1.symm.trans (eq ▸ j2))
      have sidesA : sides a = {i,j} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro l hl
          rw [Finset.mem_insert,Finset.mem_singleton] at hl
          exact hl.elim (fun eq => eq.symm ▸ ia) (fun eq => eq.symm ▸ ja)
        · have different : left G a ≠ right G a := fun eq => proper a (congrArg c eq)
          simp [sides,ij,different]
      have valid : c g₀ = 1 ∨ c g₀ = 2 := by
        rw [sidesA,Finset.mem_insert,Finset.mem_singleton] at ag
        exact ag.elim (fun eq => .inl (eq.symm ▸ i1)) (fun eq => .inr (eq.symm ▸ j2))
      have vx := cut.bond.crossing_endpoint_value P r aCross ax
      have vz := cut.shared_center_flat P r part ac bc cc mv valid
      obtain ⟨slots,_⟩ := mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second
      obtain ⟨_,_,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
      have toW := strand_above P r route (H := H) (by omega)
      have regular : arity P r g = 1 := by
        have ne : g ≠ r := by rintro rfl; rw [root_height] at heightG; omega
        exact slots g ne (fun eq => pw (eq ▸ toW)) (fun eq => tw (eq ▸ toW))
      have bd := old_regular_wedge_edge P r heightG regular wedge old gd
      have vb := cut.bond.crossing_endpoint_value P r cross bd
      have rise := cut.shared_inward_rim_rise P r part ac bc cc qa qb qc ra sq none pb tc first second uv
        record hu hv (by omega : H < 6*k) past (by omega : 6*(k+1) ≤ height P r (corner g)) off mv wedge route
      linarith
    rcases dPeak.2.1 old with black|⟨_,side|side⟩
    · simp [color] at black
    · exact incoming armU eSlot eMid eCross side
    · exact incoming armV fSlot fMid fCross side

theorem GuardedRelayResidual.no_spanning_shared_at_peak
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H+2 < 6*cut.bond.firstLayer)
    (past : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner g) (center w))
    {d : Edge G} (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
    (old : selected P r d) (next : oldEdgeLayer P r d = cut.bond.firstLayer+1)
    (peak : level P r w = cut.bond.firstLayer+1) : False := by
  exact cut.no_spanning_shared_at_peak_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    record hu hv (by omega) past component cross old next peak


#print axioms GuardedRelayResidual.no_spanning_shared_at_peak

end HeZhang.FacialMap.Sphere.Branch222
