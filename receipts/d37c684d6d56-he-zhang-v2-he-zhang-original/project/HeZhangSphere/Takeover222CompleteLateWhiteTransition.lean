import HeZhangSphere.Takeover222CompleteLateWhiteSourceDefect

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private only_two_mixed_centers from HeZhangSphere.Takeover222CompleteCloseUpper
open private strict_above_bounded from HeZhangSphere.Takeover222CompleteUpperBounded
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private two_thirds_unique_black_on_two_high black_two_low_corners_selected
  from HeZhangSphere.Takeover222CompleteLateTransitions
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private same_black_endpoint from HeZhangSphere.Branch330MainPathSingleton
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem high_faces_agree_except_late_white_fan
    (sq : r.val.length = 4)
    {u v w b : Fin n} {p t q a : Face G} (uv : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (two : TwoThirds P r q b v a)
    {s : Face G → Bool} {k : ℕ}
    (early : level P r u < k) (late : k = level P r v)
    (bounded : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k)
    {x : Fin n} (black : P.part x = false)
    {a d : Face G} (xa : x ∈ a.val) (xd : x ∈ d.val)
    (aHigh : 6*k < height P r (corner a)) (dHigh : 6*k < height P r (corner d)) :
    s a = s d ∨ x = b := by
  let K := 6*k+4
  let E (z : Site G) := K < height P r z
  by_cases same : a = d
  · exact .inl (congrArg s same)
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
  rcases upper_white_bridge_or_two_thirds P r black adj same xa xd ya yd aStrict dStrict with path|⟨q',opp,two',hy⟩
  · left
    apply spoke_shore_constant (D := E) _ path
    intro z hz f zf
    apply strict_above_bounded P r bounded ?_ zf
    have mod := height_mod P r (center z)
    dsimp [E,K] at hz
    unfold level
    cases color : P.part z <;> simp [phase,color] at mod <;> omega
  · right
    have yIs := only_two_mixed_centers P r sq uv first second (.inr ⟨_,_,_,two'⟩)
    have yLevel : level P r y = k := by unfold level; omega
    have eq := yIs.resolve_left (fun eq => by rw [eq] at yLevel; omega)
    exact two_thirds_unique_black_on_two_high P r two (eq ▸ ya) (eq ▸ yd) same
      (eq ▸ hy ▸ aStrict) (eq ▸ hy ▸ dStrict) xa xd black

/-- After clearing the actual successor face, the only possible
nonstrict black transition is the fan at the white saddle itself. -/
private theorem late_white_relabel_black_transition
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w b : Fin n} {p t q a g h : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part v = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    (two : TwoThirds P r q b v a) (vg : v ∈ g.val) (vh : v ∈ h.val) (bg : b ∈ g.val) (bh : b ∈ h.val)
    (gh : g ≠ h) (g1 : classColor A B g = 1)
    (gHeight : height P r (corner g) = 6*(level P r v+1))
    (hHeight : height P r (corner h) = 6*(level P r v+1))
    (entry : RelayNight222SourcePortOnWalk P r source.baseC v h cut.vc.reverse cut.ca.reverse)
    (hSide : cut.bond.shore h = !cut.bond.shore r) (reg : arity P r h = 1)
    {x : Fin n} (wedge : HighWedge P r h x)
    {d f : Edge G} (df : d ≠ f) (hd : h ∈ sides d) (hf : h ∈ sides f)
    (both : ∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = level P r v+1 ∧
      cut.bond.shore (left G z) ≠ cut.bond.shore (right G z)) :
    let k := cut.bond.firstLayer
    let S (q : Face G) := if q = h then cut.bond.shore r else cut.bond.shore q
    (∀ e : Edge G, S (left G e) ≠ S (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k) →
    ∀ z, P.part z = false → level P r z = k →
      (∃ g : Face G, z ∈ g.val ∧ height P r (corner g) = 6*k ∧ S g = !S r) →
      (∃ g : Face G, z ∈ g.val ∧ 6*k < height P r (corner g) ∧ S g = !S r) →
      Strict S (!S r) z ∨ z = b := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let S (q : Face G) := if q = h then s r else s q
  have sr : S r = s r := by simp [S]
  have clash : s r ≠ !s r := by cases s r <;> decide
  have hH : height P r (corner h) = 6*(k+1) := by simpa [k,late] using hHeight
  dsimp only
  intro bounded z black lev lo hi
  obtain ⟨l,zl,lH,lMark⟩ := lo
  obtain ⟨j,zj,jH,jMark⟩ := hi
  by_cases pure : Strict S (!S r) z
  · exact .inl pure
  obtain ⟨o,zo,oRoot⟩ : ∃ o : Face G, z ∈ o.val ∧ S o = S r := by
    by_contra! missing
    exact pure (fun g zg => (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ (missing g zg))
  have different : S r ≠ !S r := by rw [sr]; exact clash
  have lo : l ≠ o := fun eq => different (oRoot.symm.trans ((congrArg S eq).symm.trans lMark))
  have jo : j ≠ o := fun eq => different (oRoot.symm.trans ((congrArg S eq).symm.trans jMark))
  have lj : l ≠ j := fun eq => by rw [eq] at lH; omega
  have range (g : Face G) (zg : z ∈ g.val) :
      height P r (corner g) = 6*k ∨ height P r (corner g) = 6*(k+1) := by
    have rad := height_of_radius P r zg
    have mf := height_mod P r (corner g)
    have mx := height_mod P r (center z)
    simp [phase,black] at rad mf mx
    unfold level at lev
    omega
  have jHeight := (range j zj).resolve_left (by omega)
  rcases range o zo with oH|oH
  · obtain ⟨e,ze,es⟩ := incident_dual_edge zl zo lo
    have kPos := relay_first_layer_pos P r cut.bond
    have old := black_two_low_corners_selected P r part ac bc cc qa qb qc ra sq none pb tc first second
      kPos black lev zl zj zo lo lj jo lH jHeight oH ze es
    have layer := (selected_layer_at_black P r old ze black).trans lev
    have lh : l ≠ h := fun eq => by rw [eq,hH] at lH; omega
    have oh : o ≠ h := fun eq => by rw [eq,hH] at oH; omega
    have eCross : s (left G e) ≠ s (right G e) := (incident_pair_crossing es).mpr (by
      have lm : s l = !s r := by simpa [S,lh,sr] using lMark
      have om : s o = s r := by simpa [S,oh,sr] using oRoot
      exact fun eq => clash (om.symm.trans (eq.symm.trans lm)))
    rcases cut.long_late_floor_crossing_slot P r part ac bc cc qa qb qc ra sq none uv pb tc first second
        record early late long past near mother eCross old layer with center|fromSource|common
    · obtain ⟨_,third,_⟩ := mixed_centered_old_third P r second.port center old
      simp [third.black] at white
    · have agree := cut.late_white_source_high_corner_root_after_clear P r part ac bc cc qa qb qc ra sq none
        uv pb tc first second white source early late past near two vg vh bg bh gh g1 gHeight hHeight
        entry hSide reg wedge df hd hf both fromSource old layer eCross ze black zj jH
      have mark : S j = !s r := by simpa [sr] using jMark
      exact (clash (agree.symm.trans mark)).elim
    · obtain ⟨c,d,b,y,move,_,_,tag⟩ := common.2.2
      obtain ⟨_,atB,cOn⟩ := tag.2.resolve_right (fun bad => bad.1 old)
      have eq := same_black_endpoint ze atB black move.start.black
      have hC : height P r (corner c) = 6*oldEdgeLayer P r e := selected_at_height P r old cOn
      have bound := wedge_corners P r move.start (eq ▸ zj)
      omega
  · rcases high_faces_agree_except_late_white_fan P r sq uv first second
        two (s := S) early late bounded black zj zo jH (by omega) with same|eq
    · exact (different (oRoot.symm.trans (same.symm.trans jMark))).elim
    · exact .inr eq

end HeZhang.FacialMap.Sphere.Branch222
