import HeZhangSphere.Takeover222CompleteEarlyWhiteCompensation

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private only_two_mixed_centers from HeZhangSphere.Takeover222CompleteCloseUpper
open private strict_above_bounded from HeZhangSphere.Takeover222CompleteUpperBounded
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private two_thirds_unique_black_on_two_high black_two_low_corners_selected
  from HeZhangSphere.Takeover222CompleteLateTransitions
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween
open private late_white_exterior_rim_after_clear from HeZhangSphere.Takeover222CompleteLateWhiteDefectRim
open private black_endpoint_eq_bandBlack from HeZhangSphere.Takeover222CompleteLateWhiteComponent
open private bandBlack from HeZhangSphere.Sprint222CommonDifferent

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem high_faces_agree_except_early_white_fan
    (sq : r.val.length = 4)
    {u v w b : Fin n} {p t q a : Face G} (uv : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (two : TwoThirds P r q b u a)
    {s : Face G → Bool} {k : ℕ}
    (atFloor : k = level P r u) (early : level P r u < level P r v)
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
    have eq := yIs.resolve_right (fun eq => by rw [eq] at yLevel; omega)
    exact two_thirds_unique_black_on_two_high P r two (eq ▸ ya) (eq ▸ yd) same
      (eq ▸ hy ▸ aStrict) (eq ▸ hy ▸ dStrict) xa xd black

private theorem early_white_relabel_black_transition
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w b : Fin n} {p t q a g h : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part u = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (atFloor : cut.bond.firstLayer = level P r u) (early : level P r u < level P r v)
    (two : TwoThirds P r q b u a) (ug : u ∈ g.val) (uh : u ∈ h.val) (bg : b ∈ g.val) (bh : b ∈ h.val)
    (gh : g ≠ h) (g2 : classColor A B g = 2)
    (hHeight : height P r (corner h) = 6*(level P r u+1))
    (entry : RelayNight222SourcePortOnWalk P r source.baseA u h cut.va cut.ab)
    (hSide : cut.bond.shore h = !cut.bond.shore r) (reg : arity P r h = 1)
    {x : Fin n} (wedge : HighWedge P r h x)
    {d f : Edge G} (df : d ≠ f) (hd : h ∈ sides d) (hf : h ∈ sides f)
    (both : ∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = level P r u+1 ∧
      cut.bond.shore (left G z) ≠ cut.bond.shore (right G z))
    {eA eC : Edge G} (pair : ∀ e : Edge G, (cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
        selected P r e ∧ oldEdgeLayer P r e = cut.bond.firstLayer) ↔ e = eA ∨ e = eC)
    (fromA : eA ∈ cut.ab) :
    let k := cut.bond.firstLayer
    let S (q : Face G) := if q = h then cut.bond.shore r else cut.bond.shore q
    (∀ e : Edge G, S (left G e) ≠ S (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k) →
    ∀ z, P.part z = false → level P r z = k →
      (∃ g : Face G, z ∈ g.val ∧ height P r (corner g) = 6*k ∧ S g = !S r) →
      (∃ g : Face G, z ∈ g.val ∧ 6*k < height P r (corner g) ∧ S g = !S r) →
      Strict S (!S r) z ∨ z = b ∨ z = bandBlack P eC := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let S (q : Face G) := if q = h then s r else s q
  have sr : S r = s r := by simp [S]
  have clash : s r ≠ !s r := by cases s r <;> decide
  have hH : height P r (corner h) = 6*(k+1) := by simpa [k,atFloor] using hHeight
  dsimp only
  intro bounded z black lev lo hi
  obtain ⟨l,zl,lH,lMark⟩ := lo
  obtain ⟨j,zj,jH,jMark⟩ := hi
  by_cases pure : Strict S (!S r) z
  · exact .inl pure
  obtain ⟨o,zo,oRoot⟩ : ∃ o : Face G, z ∈ o.val ∧ S o = S r := by
    apply Classical.byContradiction
    intro missing
    exact pure (fun g zg => (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _
      (fun eq => missing ⟨g,zg,eq⟩))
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
    have old := black_two_low_corners_selected P r part ac bc cc qa qb qc ra sq none pb tc first second
      (relay_first_layer_pos P r cut.bond) black lev zl zj zo lo lj jo lH jHeight oH ze es
    have layer := (selected_layer_at_black P r old ze black).trans lev
    have lh : l ≠ h := fun eq => by rw [eq,hH] at lH; omega
    have oh : o ≠ h := fun eq => by rw [eq,hH] at oH; omega
    have eCross : s (left G e) ≠ s (right G e) := (incident_pair_crossing es).mpr (by
      have lm : s l = !s r := by simpa [S,lh,sr] using lMark
      have om : s o = s r := by simpa [S,oh,sr] using oRoot
      exact fun eq => clash (om.symm.trans (eq.symm.trans lm)))
    rcases (pair e).mp ⟨eCross,old,layer⟩ with eq|eq
    · obtain ⟨_,y,yq,yh,yj,yWhite⟩ := cut.early_white_source_high_face_exterior_white P r
        part ac bc cc ra sq uv second white source atFloor early two ug uh bg bh gh g2 entry
        (eq.symm ▸ fromA) old layer eCross ze black zj jH
      obtain ⟨_,i,_,qh,uh'⟩ := two_thirds_trace P r two
      have qH : height P r (corner q) = 6*level P r u := by unfold level; omega
      have jH' : 6*level P r u < height P r (corner j) := by simpa [k,atFloor] using jH
      have agree := late_white_exterior_rim_after_clear P r two qH hHeight reg wedge hSide uh yq yh yWhite
        df hd hf both yj jH'
      exact (different ((sr.trans agree.symm).trans jMark)).elim
    · exact .inr (.inr (eq ▸ black_endpoint_eq_bandBlack P ze black))
  · rcases high_faces_agree_except_early_white_fan P r sq uv first second two (s := S)
        atFloor early bounded black zj zo jH (by omega) with same|eq
    · exact (different (oRoot.symm.trans (same.symm.trans jMark))).elim
    · exact .inr (.inl eq)

end HeZhang.FacialMap.Sphere.Branch222
