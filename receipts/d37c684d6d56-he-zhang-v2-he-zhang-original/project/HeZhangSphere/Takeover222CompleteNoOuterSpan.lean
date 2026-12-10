import HeZhangSphere.Takeover222CompleteSlotRise

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join selected_layer_at_black edge_has_nonroot_face shared_bridge_reaches_peak
  from HeZhangSphere.Takeover222CompleteHighProvenance

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Central edges of both actual outer strands have zero load even
after the three paths are combined. -/
theorem GuardedRelayResidual.outer_center_flat
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {u v w : Fin n} {p t m a q : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (outer : m = p ∨ m = t)
    {b z : Fin n} (move : Inward P r a q b z) (there : Strand P r q (corner m)) :
    cut.F b = cut.F z := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have source := (move.same_color P r c proper).trans (there.endpoint P r c proper).1.symm
  rcases outer with em|em
  · subst m
    have cp : c p = 1 := main_class_B_iff part |>.mpr pb
    have rank : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
      simpa using cut.orderC
    have loads (e : Edge G) : load P cut.F e = load P (initial P r) e + toggle P r cut.ab.reverse e +
        toggle P r cut.bt e + toggle P r cut.ca.reverse e := by
      simpa [toggle] using cut.loads e
    exact inward_center_flat_of_ordered_peer P r proper (by decide) move (source.trans cp)
      (cut.walkA.reverse P r) cut.walkB (cut.walkC.reverse P r) rank loads
  · subst m
    have ct : c t = 2 := main_class_C_iff part |>.mpr tc
    have loads (e : Edge G) : load P cut.F e = load P (initial P r) e + toggle P r cut.ca e +
        toggle P r cut.bt.reverse e + toggle P r cut.ab e := by
      simpa [toggle,add_comm,add_assoc,add_left_comm] using cut.loads e
    exact inward_center_flat_of_ordered_peer P r proper (by decide) move (source.trans ct)
      cut.walkC (cut.walkB.reverse P r) cut.walkA cut.orderA loads

private theorem GuardedRelayResidual.outer_slot_or_source_at
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (peak : CenterPeak P r w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (trace : ∀ e ∈ cut.bt, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H < 6*cut.bond.firstLayer)
    (joined : ∀ a b, cut.bond.shore a = !cut.bond.shore r → cut.bond.shore b = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner a) (corner b))
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) :
    let D (g : Site G) := H < height P r g
    let whole (peak : Site G) := ∀ q, cut.bond.shore q = !cut.bond.shore r → Via D (corner q) peak
    (whole (corner p) ∧ (e ∈ cut.ab ∨ WithdrawalAtLayer P r outerP e)) ∨
    (whole (corner t) ∧ (e ∈ cut.ca ∨ WithdrawalAtLayer P r outerT e)) ∨ whole (center w) := by
  dsimp only
  let D (z : Site G) := H < height P r z
  have least := cut.bond.first e cross old
  have he : H < 6*oldEdgeLayer P r e := by omega
  obtain ⟨q,on,opp⟩ := edge_has_nonroot_face r cross
  have whole {dest : Site G} (route : Via D (corner q) dest) :
      ∀ g, cut.bond.shore g = !cut.bond.shore r → Via D (corner g) dest :=
    fun g h => high_join (joined _ _ h opp) route
  have order : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  rcases (relay_crossing P cut.loads cut.bond.flat e cross).mp old with aa|bb|cc'
  · exact .inl ⟨whole (cut.walkA.selected_in_endpoint_component P r (by decide) cut.orderA aa old he on),.inl aa⟩
  · rcases trace e bb old with a|d|shared|atU|atV|bridge
    · exact .inl ⟨whole (a.1.selected_reaches_destination P r old he on),.inr a.2⟩
    · exact .inr (.inl ⟨whole (d.1.selected_reaches_destination P r old he on),.inr d.2⟩)
    · exact .inr (.inr (whole (shared.1.selected_reaches_destination P r old he on)))
    · have eq := selected_layer_at_black P r old atU.1 atU.2
      unfold level at eq
      omega
    · have eq := selected_layer_at_black P r old atV.1 atV.2
      unfold level at eq
      omega
    · exact .inr (.inr (whole (shared_bridge_reaches_peak P r peak old bridge he on)))
  · exact .inr (.inl ⟨whole ((cut.walkC.reverse P r).selected_in_endpoint_component P r (by decide)
      order (List.mem_reverse.mpr cc') old he on),.inl cc'⟩)

private theorem GuardedRelayResidual.outer_slot_or_source
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (peak : CenterPeak P r w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (trace : ∀ e ∈ cut.bt, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H+2 < 6*cut.bond.firstLayer)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) :
    let D (g : Site G) := H < height P r g
    let whole (peak : Site G) := ∀ q, cut.bond.shore q = !cut.bond.shore r → Via D (corner q) peak
    (whole (corner p) ∧ (e ∈ cut.ab ∨ WithdrawalAtLayer P r outerP e)) ∨
    (whole (corner t) ∧ (e ∈ cut.ca ∨ WithdrawalAtLayer P r outerT e)) ∨ whole (center w) := by
  exact cut.outer_slot_or_source_at P r peak trace hu hv (by omega)
    (fun _ _ a b => cut.bond.nonroot_corners_joined_near_first P r near a b) cross old

private theorem GuardedRelayResidual.no_span_of_outer_slots
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t q m : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {slot : ℕ → Option (Edge G)} (plan : StrandSlots P r q (corner m) slot)
    {srcs : List (Edge G)} (once : OneRemovalPerLayer P r srcs)
    (cover : ∀ e, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) → selected P r e →
      e ∈ srcs ∨ WithdrawalAtLayer P r slot e)
    (flat : ∀ {a t : Face G} {b w : Fin n}, Inward P r a t b w →
      Strand P r t (corner m) → cut.F b = cut.F w)
    (rise : ∀ {a q t : Face G} {b w x z : Fin n}, Inward P r a q b w → Inward P r q t x z →
      Strand P r q (corner m) → 6*(cut.bond.firstLayer+1) ≤ height P r (corner q) →
      cut.F x = cut.F w+1)
    {d : Edge G} (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
    (old : selected P r d) (later : cut.bond.firstLayer < oldEdgeLayer P r d) : False := by
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  let l := oldEdgeLayer P r d
  have choose {e : Edge G} (cutE : s (left G e) ≠ s (right G e)) (oldE : selected P r e) {j : ℕ}
      (band : oldEdgeLayer P r e = j) : ∃ f : Edge G, slot j = some f ∧ blackEndpointValue P cut.F f = cut.bond.band := by
    have one (a : Bool) : ∃ f : Edge G, s (tail P f) = a ∧ s (head P f) = !a ∧
        selected P r f ∧ oldEdgeLayer P r f = j := by
      obtain ⟨f,b,c,old,lev,_⟩ := relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat j cutE oldE band a
      exact ⟨f,b,c,old,lev⟩
    obtain ⟨a,at',ah,ao,al⟩ := one true
    obtain ⟨b,bt,bh,bo,bl⟩ := one false
    have ab : a ≠ b := by rintro rfl; simp [at'] at bt
    have diff {f : Edge G} (h : s (tail P f) ≠ s (head P f)) :
        s (left G f) ≠ s (right G f) := by
      cases bit : P.part (src G f) <;> simpa [tail,head,bit,ne_comm] using h
    have ac := diff (f := a) (by simp [at',ah])
    have bc := diff (f := b) (by simp [bt,bh])
    have value {f : Edge G} (cross : s (left G f) ≠ s (right G f)) :
        blackEndpointValue P cut.F f = cut.bond.band := by
      have ends := cut.bond.flat f cross
      simp [blackEndpointValue,ends.1,ends.2]
    rcases cover a ac ao with aSrc|inA
    · rcases cover b bc bo with bSrc|inB
      · exact (ab (once a aSrc ao b bSrc bo (al.trans bl.symm))).elim
      · exact ⟨b,bl ▸ inB bo,value bc⟩
    · exact ⟨a,al ▸ inA ao,value ac⟩
  obtain ⟨e,et,eh,eo,ek,_⟩ := cut.bond.firstCrossings true
  have eCross : s (left G e) ≠ s (right G e) := by
    have h : s (tail P e) ≠ s (head P e) := by change cut.bond.shore _ ≠ cut.bond.shore _; simp [et,eh]
    cases color : P.part (src G e) <;> simpa [tail,head,color,ne_comm] using h
  obtain ⟨a,atK,va⟩ := choose eCross eo ek
  obtain ⟨b,atL,vb⟩ := choose cross old (rfl : oldEdgeLayer P r d = l)
  have gt := plan.strict_potential_rise P r flat rise (le_refl k) later atK atL
  linarith

/-- An actual missed bond confined to either separated outer integer
component cannot cross two different original layers. -/
theorem GuardedRelayResidual.no_spanning_outer_band_at
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t m : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H < 6*cut.bond.firstLayer)
    (joined : ∀ a b, cut.bond.shore a = !cut.bond.shore r → cut.bond.shore b = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner a) (corner b))
    (past : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (outer : m = p ∨ m = t)
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner g) (corner m))
    {d : Edge G} (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
    (old : selected P r d) (later : cut.bond.firstLayer < oldEdgeLayer P r d) : False := by
  let s := cut.bond.shore
  let D (z : Site G) := H < height P r z
  obtain ⟨_,pt,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have collide {a b : Site G}
      (aShore : ∀ g, s g = !s r → Via D (corner g) a)
      (bShore : ∀ g, s g = !s r → Via D (corner g) b) : Via D a b := by
    obtain ⟨g,gn⟩ := edge_has_nonroot_face r cross
    exact high_join (via_symm (aShore g gn.2)) (bShore g gn.2)
  obtain ⟨slotP,slotT,slotU,slotV,planP,planT,_,_,edges⟩ := record.middle P r
  have classify {e : Edge G} (crossE : s (left G e) ≠ s (right G e)) (oldE : selected P r e) :=
    cut.outer_slot_or_source_at P r first.fractional (fun e mem => (edges e mem).1) hu hv near joined crossE oldE
  have flat {a q b z} (move : Inward P r a q b z) (there : Strand P r q (corner m)) :
      cut.F b = cut.F z := cut.outer_center_flat P r part ac bc cc pb tc outer move there
  have rise {a q t b w x z} (move : Inward P r a q b w) (next : Inward P r q t x z)
      (there : Strand P r q (corner m)) (high : 6*(cut.bond.firstLayer+1) ≤ height P r (corner q)) :
      cut.F x = cut.F w+1 := cut.outer_inward_rim_rise P r part ac bc cc qa qb qc ra sq none pb tc
    first second uv record hu hv (by omega) past outer high move next.start there
  rcases outer with rfl|rfl
  · obtain ⟨q,plan⟩ := planP
    refine cut.no_span_of_outer_slots P r plan (cut.walkA.ordered_one_removal P r cut.orderA) ?_ flat rise cross old later
    intro e crossE oldE
    rcases classify crossE oldE with h|h|h
    · exact h.2
    · exact (pt (collide component h.1)).elim
    · exact (pw (collide component h)).elim
  · obtain ⟨q,plan⟩ := planT
    have order : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
        List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
    have once : OneRemovalPerLayer P r cut.ca := by
      simpa [OneRemovalPerLayer] using (cut.walkC.reverse P r).ordered_one_removal P r order
    refine cut.no_span_of_outer_slots P r plan once ?_ flat rise cross old later
    intro e crossE oldE
    rcases classify crossE oldE with h|h|h
    · exact (pt (collide h.1 component)).elim
    · exact h.2
    · exact (tw (collide component h)).elim

theorem GuardedRelayResidual.no_spanning_outer_band
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t m : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H+2 < 6*cut.bond.firstLayer)
    (past : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (outer : m = p ∨ m = t)
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner g) (corner m))
    {d : Edge G} (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
    (old : selected P r d) (later : cut.bond.firstLayer < oldEdgeLayer P r d) : False := by
  exact cut.no_spanning_outer_band_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    record hu hv (by omega) (fun _ _ a b => cut.bond.nonroot_corners_joined_near_first P r near a b)
    past outer component cross old later


#print axioms GuardedRelayResidual.no_spanning_outer_band

end HeZhang.FacialMap.Sphere.Branch222
