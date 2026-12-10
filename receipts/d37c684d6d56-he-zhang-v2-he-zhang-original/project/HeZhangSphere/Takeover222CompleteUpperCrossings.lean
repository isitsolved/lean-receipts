import HeZhangSphere.Takeover222CompleteRecordedEntry

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join selected_layer_at_black edge_has_nonroot_face shared_bridge_reaches_peak
  from HeZhangSphere.Takeover222CompleteHighProvenance

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem card_le_two_of_two_slots {α : Type*} (S : Finset α) {a b : α → Prop}
    (cover : ∀ e ∈ S, a e ∨ b e)
    (singleA : ∀ e ∈ S, a e → ∀ d ∈ S, a d → e = d)
    (singleB : ∀ e ∈ S, b e → ∀ d ∈ S, b d → e = d) : S.card ≤ 2 := by
  classical
  let A := S.filter a
  let B := S.filter b
  have hA : A.card ≤ 1 := Finset.card_le_one.mpr fun e he d hd =>
    singleA e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2 d
      (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
  have hB : B.card ≤ 1 := Finset.card_le_one.mpr fun e he d hd =>
    singleB e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2 d
      (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
  have sub : S ⊆ A ∪ B := by
    intro e he
    exact Finset.mem_union.mpr ((cover e he).imp (fun h => Finset.mem_filter.mpr ⟨he,h⟩)
      (fun h => Finset.mem_filter.mpr ⟨he,h⟩))
  have card := (Finset.card_le_card sub).trans (Finset.card_union_le A B)
  omega

open Classical in
/-- Before the terminal band of its own separated peak, the missed
bond has exactly the two required first-layer directions and at most
two withdrawn edges. -/
theorem GuardedRelayResidual.upper_at_most_two_crossings_at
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
    (joined : ∀ a b, cut.bond.shore a = !cut.bond.shore r → cut.bond.shore b = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner a) (corner b))
    (location :
      (∀ g, cut.bond.shore g = !cut.bond.shore r → Via (fun z => H < height P r z) (corner g) (corner p)) ∨
      (∀ g, cut.bond.shore g = !cut.bond.shore r → Via (fun z => H < height P r z) (corner g) (corner t)) ∨
      (∀ g, cut.bond.shore g = !cut.bond.shore r → Via (fun z => H < height P r z) (corner g) (center w)))
    (sharedNotLast :
      (∀ g, cut.bond.shore g = !cut.bond.shore r →
        Via (fun z => H < height P r z) (corner g) (center w)) → cut.bond.firstLayer < level P r w) :
    (Finset.univ.filter (fun e : Edge G =>
      cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = cut.bond.firstLayer)).card ≤ 2 := by
  classical
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  let D (z : Site G) := H < height P r z
  let whole (dest : Site G) := ∀ g, s g = !s r → Via D (corner g) dest
  let S := Finset.univ.filter (fun e : Edge G =>
    s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k)
  have live {e : Edge G} (mem : e ∈ S) :=
    (Finset.mem_filter.mp mem).2
  obtain ⟨_,pt,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv hu hv
  have back := cut.walkC.reverse P r
  have order : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  have onceA := cut.walkA.ordered_one_removal P r cut.orderA
  have onceC : OneRemovalPerLayer P r cut.ca := by
    simpa [OneRemovalPerLayer] using back.ordered_one_removal P r order
  have ring {e : Edge G} (mem : e ∈ S) : H < 6*oldEdgeLayer P r e := by rw [(live mem).2.2]; omega
  have hasBase {e : Edge G} (mem : e ∈ S) {dest : Site G}
      (ePath : ∀ g ∈ sides e, Via D (corner g) dest) : whole dest := by
    obtain ⟨g,ge,opp⟩ := edge_has_nonroot_face r (live mem).1
    exact fun a ao => high_join (joined _ _ ao opp) (ePath g ge)
  have pSource {e : Edge G} (mem : e ∈ S) (on : e ∈ cut.ab) : whole (corner p) :=
    hasBase mem (fun _ ge => cut.walkA.selected_in_endpoint_component P r (by decide) cut.orderA
      on (live mem).2.1 (ring mem) ge)
  have tSource {e : Edge G} (mem : e ∈ S) (on : e ∈ cut.ca) : whole (corner t) :=
    hasBase mem (fun _ ge => back.selected_in_endpoint_component P r (by decide) order
      (List.mem_reverse.mpr on) (live mem).2.1 (ring mem) ge)
  have traced {e : Edge G} (mem : e ∈ S) {z} (tag : StrandTraceEdge P r 0 z e) : whole z :=
    hasBase mem (fun _ ge => tag.selected_reaches_destination P r (live mem).2.1 (ring mem) ge)
  have bridge {e : Edge G} (mem : e ∈ S) (tag : SharedBridgeTrace w e) : whole (center w) :=
    hasBase mem (fun _ ge => shared_bridge_reaches_peak P r first.fractional (live mem).2.1 tag (ring mem) ge)
  have collide {a b : Site G} (aShore : whole a) (bShore : whole b) : Via D a b := by
    obtain ⟨g,gn⟩ : ∃ g, s g = !s r := by
      cases root : s r
      · simpa [root,s] using cut.bond.nonempty
      · simpa [root,s] using cut.bond.proper
    exact high_join (via_symm (aShore g gn)) (bShore g gn)
  have choose {e : Edge G} (mem : e ∈ S) :
      (e ∈ cut.ab ∨ outerP k = some e) ∧ whole (corner p) ∨
      (e ∈ cut.ca ∨ outerT k = some e) ∧ whole (corner t) ∨
      (innerU k = some e ∨ innerV k = some e) ∧ whole (center w) := by
    obtain ⟨cross,old,layer⟩ := live mem
    rcases (relay_crossing P cut.loads cut.bond.flat e cross).mp old with onA|onMid|onC
    · exact .inl ⟨.inl onA,pSource mem onA⟩
    · rcases trace e onMid old with atP|atT|atW|atU|atV|peakBridge
      · exact .inl ⟨.inr (layer ▸ atP.2 old),traced mem atP.1⟩
      · exact .inr (.inl ⟨.inr (layer ▸ atT.2 old),traced mem atT.1⟩)
      · have slot : innerU k = some e ∨ innerV k = some e :=
          atW.2.imp (fun h => layer ▸ h old) (fun h => layer ▸ h old)
        exact .inr (.inr ⟨slot,traced mem atW.1⟩)
      · have eq := selected_layer_at_black P r old atU.1 atU.2
        have hr := ring mem
        unfold level at eq
        omega
      · have eq := selected_layer_at_black P r old atV.1 atV.2
        have hr := ring mem
        unfold level at eq
        omega
      · obtain ⟨g,ge,wg⟩ := peakBridge
        have h := selected_at_height P r old ge
        change height P r (corner g) = 6*oldEdgeLayer P r e at h
        have rad := height_of_radius P r wg
        have high := first.fractional.1 _ wg
        have late := sharedNotLast (bridge mem ⟨g,ge,wg⟩)
        unfold level at late
        cases color : P.part w <;> simp [phase,color] at rad <;> omega
    · exact .inr (.inl ⟨.inl onC,tSource mem onC⟩)
  rcases location with pCase|tCase|wCase
  · apply card_le_two_of_two_slots S (a := fun e => e ∈ cut.ab) (b := fun e => outerP k = some e)
    · intro e mem
      rcases choose mem with h|h|h
      · exact h.1
      · exact (pt (collide pCase h.2)).elim
      · exact (pw (collide pCase h.2)).elim
    · intro e em ea d dm da
      exact onceA e ea (live em).2.1 d da (live dm).2.1 ((live em).2.2.trans (live dm).2.2.symm)
    · intro e _ eh d _ dh
      exact Option.some.inj (eh.symm.trans dh)
  · apply card_le_two_of_two_slots S (a := fun e => e ∈ cut.ca) (b := fun e => outerT k = some e)
    · intro e mem
      rcases choose mem with h|h|h
      · exact (pt (collide h.2 tCase)).elim
      · exact h.1
      · exact (tw (collide tCase h.2)).elim
    · intro e em ea d dm da
      exact onceC e ea (live em).2.1 d da (live dm).2.1 ((live em).2.2.trans (live dm).2.2.symm)
    · intro e _ eh d _ dh
      exact Option.some.inj (eh.symm.trans dh)
  · apply card_le_two_of_two_slots S (a := fun e => innerU k = some e) (b := fun e => innerV k = some e)
    · intro e mem
      rcases choose mem with h|h|h
      · exact (pw (collide h.2 wCase)).elim
      · exact (tw (collide h.2 wCase)).elim
      · exact h.1
    · intro e _ eh d _ dh
      exact Option.some.inj (eh.symm.trans dh)
    · intro e _ eh d _ dh
      exact Option.some.inj (eh.symm.trans dh)

theorem GuardedRelayResidual.upper_at_most_two_crossings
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
    (near : H + 2 < 6*cut.bond.firstLayer)
    (sharedNotLast :
      (∀ g, cut.bond.shore g = !cut.bond.shore r →
        Via (fun z => H < height P r z) (corner g) (center w)) → cut.bond.firstLayer < level P r w) :
    (Finset.univ.filter (fun e : Edge G =>
      cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = cut.bond.firstLayer)).card ≤ 2 := by
  obtain ⟨_,location⟩ := cut.high_shore_component P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv hu hv near
  exact cut.upper_at_most_two_crossings_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    trace hu hv (by omega) (fun _ _ a b => cut.bond.nonroot_corners_joined_near_first P r near a b)
    (location.imp And.left (Or.imp And.left And.left)) sharedNotLast

#print axioms GuardedRelayResidual.upper_at_most_two_crossings

end HeZhang.FacialMap.Sphere.Branch222
