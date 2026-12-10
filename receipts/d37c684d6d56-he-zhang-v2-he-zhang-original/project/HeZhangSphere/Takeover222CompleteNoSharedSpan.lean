import HeZhangSphere.Takeover222CompleteSharedRise
import HeZhangSphere.Takeover222CompleteSlotRise

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join selected_layer_at_black edge_has_nonroot_face from HeZhangSphere.Takeover222CompleteHighProvenance
open private relay_edge_avoids_color from HeZhangSphere.Takeover222CompleteInwardFlat
open private dartVal dartVal_load from HeZhangSphere.Branch600Rim

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The center of a regular common inward rhombus remains flat. The
ranked source additions join different heights, and the middle walk
uses the color of the rhombus on every edge. -/
theorem GuardedRelayResidual.shared_center_flat
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {u v w : Fin n} {p t a q : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {b z : Fin n} (move : Inward P r a q b z)
    (color : classColor A B a = 1 ∨ classColor A B a = 2) :
    cut.F b = cut.F z := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  let d := dartOf G move.across
  let e := undirected d
  have ab := dart_incident d
  have new : ¬selected P r e := by
    intro never
    apply never
    unfold src dst e
    rw [edge_pair]
    unfold edge
    split <;> simp [d,dartOf,move.flat]
  have avoids (g : Face G) (on : g ∈ sides e) : c g ≠ c a := by
    intro same
    have eq := around_distinct G c proper (endpoints_on_face ab.1 on) move.start.onFace same
    exact ((move.tips P r a).1.mpr rfl).2 (eq ▸ endpoints_on_face ab.2 on)
  have equal : height P r (corner (left G e)) = height P r (corner (right G e)) :=
    (wedge_corners P r move.start (endpoints_on_face ab.1 (show left G e ∈ sides e by simp [sides]))).trans
      (wedge_corners P r move.start (endpoints_on_face ab.1 (show right G e ∈ sides e by simp [sides]))).symm
  have noA : e ∉ cut.ab := fun hit =>
    (cut.walkA.ordered_addition_has_distinct_heights P r (by decide) cut.orderA hit new) equal
  have order : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
    simpa using cut.orderC
  have noC : e ∉ cut.ca := fun hit =>
    ((cut.walkC.reverse P r).ordered_addition_has_distinct_heights P r (by decide) order
      (List.mem_reverse.mpr hit) new) equal
  have noB := relay_edge_avoids_color P r cut.walkB avoids (color.imp Eq.symm Eq.symm)
  have z' := cut.loads e
  unfold initial at z'
  rw [height_load] at z'
  simp [new,toggle,noA,noB,noC] at z'
  rw [←dartVal_load] at z'
  change (if P.part b then cut.F z - cut.F b else cut.F b - cut.F z) = 0 at z'
  simp [move.start.black] at z'
  linarith

private theorem GuardedRelayResidual.shared_slots_below_peak
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (trace : ∀ e ∈ cut.bt, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H < 6*cut.bond.firstLayer)
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner g) (center w))
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (before : oldEdgeLayer P r e < level P r w) :
    e ∈ cut.bt ∧ (WithdrawalAtLayer P r innerU e ∨ WithdrawalAtLayer P r innerV e) := by
  let D (z : Site G) := H < height P r z
  obtain ⟨_,_,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have least := cut.bond.first e cross old
  have he : H < 6*oldEdgeLayer P r e := by omega
  obtain ⟨q,on,opp⟩ := edge_has_nonroot_face r cross
  have toW := component q opp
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
    · exact ⟨bb,shared.2⟩
    · have eq := selected_layer_at_black P r old atU.1 atU.2
      unfold level at eq
      omega
    · have eq := selected_layer_at_black P r old atV.1 atV.2
      unfold level at eq
      omega
    · obtain ⟨g,ge,wg⟩ := bridge
      have h := selected_at_height P r old ge
      change height P r (corner g) = 6*oldEdgeLayer P r e at h
      have rad := height_of_radius P r wg
      have high := first.fractional.1 _ wg
      unfold level at before
      cases color : P.part w <;> simp [phase,color] at rad <;> omega
  · have toT := (cut.walkC.reverse P r).selected_in_endpoint_component P r (by decide)
      order (List.mem_reverse.mpr cc') old he on
    exact (tw (high_join (via_symm toT) toW)).elim

/-- In a separated shared component, the actual old crossings cannot
span two layers strictly below its peak band. -/
theorem GuardedRelayResidual.no_spanning_shared_below_peak_at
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
    (old : selected P r d) (later : cut.bond.firstLayer < oldEdgeLayer P r d)
    (before : oldEdgeLayer P r d < level P r w) : False := by
  let c := classColor (G := G) A B
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  let l := oldEdgeLayer P r d
  have proper := classColor_proper part ac bc cc
  obtain ⟨slotP,slotT,slotU,slotV,_,_,planU,_,edges⟩ := record.middle P r
  have classify {e : Edge G} (crossE : s (left G e) ≠ s (right G e)) (oldE : selected P r e)
      (pre : oldEdgeLayer P r e < level P r w) :=
    cut.shared_slots_below_peak P r part ac bc cc qa qb qc ra sq none pb tc first second uv
      (fun e mem => (edges e mem).1) hu hv near component crossE oldE pre
  have choose {e : Edge G} (cutE : s (left G e) ≠ s (right G e)) (oldE : selected P r e) {j : ℕ}
      (band : oldEdgeLayer P r e = j) (pre : j < level P r w) :
      ∃ f : Edge G, f ∈ cut.bt ∧ slotU j = some f ∧ blackEndpointValue P cut.F f = cut.bond.band := by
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
    obtain ⟨aMem,aIn⟩ := classify ac ao (al.symm ▸ pre)
    obtain ⟨bMem,bIn⟩ := classify bc bo (bl.symm ▸ pre)
    rcases aIn with aU|aV
    · exact ⟨a,aMem,al ▸ aU ao,value ac⟩
    · rcases bIn with bU|bV
      · exact ⟨b,bMem,bl ▸ bU bo,value bc⟩
      · have aPos : slotV j = some a := al ▸ aV ao
        have bPos : slotV j = some b := bl ▸ bV bo
        exact (ab (Option.some.inj (aPos.symm.trans bPos))).elim
  obtain ⟨e,et,eh,eo,ek,_⟩ := cut.bond.firstCrossings true
  have eCross : s (left G e) ≠ s (right G e) := by
    have h : s (tail P e) ≠ s (head P e) := by change cut.bond.shore _ ≠ cut.bond.shore _; simp [et,eh]
    cases color : P.part (src G e) <;> simpa [tail,head,color,ne_comm] using h
  obtain ⟨a,aMid,atK,va⟩ := choose eCross eo ek (later.trans before)
  obtain ⟨b,_,atL,vb⟩ := choose cross old (rfl : oldEdgeLayer P r d = l) before
  have existence : ∃ q, StrandSlots P r q (center w) slotU := by
    rcases planU with eq|planU
    · simp [eq] at atK
    · exact planU
  obtain ⟨q,plan⟩ := existence
  let good (x : Face G) := c x = 1 ∨ c x = 2
  have start : good q := by
    obtain ⟨g,ge,qCol⟩ := plan.slot_face_color P r proper atK
    obtain ⟨⟨x,xe,x1⟩,⟨y,ye,y2⟩⟩ := cut.walkB.edge_colors P r aMid
    have ne : x ≠ y := fun eq => (by decide : (1 : ZMod 3) ≠ 2) (x1.symm.trans (eq ▸ y2))
    have all : sides a = {x,y} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z h
        rw [Finset.mem_insert,Finset.mem_singleton] at h
        exact h.elim (fun e => e.symm ▸ xe) (fun e => e.symm ▸ ye)
      · obtain ⟨color,proper⟩ := face_three_color G
        have neAB : left G a ≠ right G a := fun eq => proper a (congrArg color eq)
        simp [sides,ne,neAB]
    rw [all,Finset.mem_insert,Finset.mem_singleton] at ge
    rcases ge with rfl|rfl
    · exact .inl (qCol.symm.trans x1)
    · exact .inr (qCol.symm.trans y2)
  have keep {a t b w} (move : Inward P r a t b w) (valid : good a) : good t := by
    have eq := move.same_color P r c proper
    simpa [good,eq] using valid
  have zero {a t b z} (move : Inward P r a t b z) (valid : good a)
      (_ : Strand P r t (center w)) : cut.F b = cut.F z :=
    cut.shared_center_flat P r part ac bc cc move valid
  have rising {a q t b v x z} (move : Inward P r a q b v) (next : Inward P r q t x z)
      (there : Strand P r q (center w)) (high : 6*(k+1) ≤ height P r (corner q))
      (notPeak : height P r (corner q)/6 ≤ l) : cut.F x = cut.F v+1 := by
    have off : w ∉ q.val := by
      intro wq
      have lo := lower_relay_corner_height_ge_layer P r (rfl : level P r w = level P r w) wq
      omega
    exact cut.shared_inward_rim_rise P r part ac bc cc qa qb qc ra sq none pb tc first second uv
      record hu hv (by omega) past high off move next.start there
  have gt := plan.strict_potential_rise_with_condition P r start keep zero rising (le_refl k) later (le_refl l) atK atL
  linarith

theorem GuardedRelayResidual.no_spanning_shared_below_peak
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
    (old : selected P r d) (later : cut.bond.firstLayer < oldEdgeLayer P r d)
    (before : oldEdgeLayer P r d < level P r w) : False := by
  exact cut.no_spanning_shared_below_peak_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    record hu hv (by omega) past component cross old later before


#print axioms GuardedRelayResidual.no_spanning_shared_below_peak

end HeZhang.FacialMap.Sphere.Branch222
