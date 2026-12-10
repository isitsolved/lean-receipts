import HeZhangSphere.Branch222RelayLowerShore
import HeZhangSphere.Branch222FractionalCutObstruction
import HeZhangSphere.Sprint222CommonLowInterval

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (saddles CenterPeak radial_ne)

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Every vertex on the boundary of the bond is at or above the level
immediately below its first old selected crossing. -/
theorem RelayBond.old_boundary_lower_bound
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) :
    ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) →
      bond.firstLayer-1 ≤ level P r (src G e) ∧ bond.firstLayer-1 ≤ level P r (dst G e) := by
  obtain ⟨d,dt,dh,_,dl,_⟩ := bond.firstCrossings true
  have dc : bond.shore (left G d) ≠ bond.shore (right G d) := by
    have dir : bond.shore (tail P d) ≠ bond.shore (head P d) := by simp [dt,dh]
    cases co : P.part (src G d) <;> simpa [tail,head,co,ne_comm] using dir
  have adjacent_levels (e : Edge G) :
      level P r (src G e) ≤ level P r (dst G e)+1 ∧
      level P r (dst G e) ≤ level P r (src G e)+1 := by
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    cases co : P.part (src G e)
    · have := level_step r adj co
      omega
    · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,co]
      have := level_step r (G.symmetric _ _ adj) black
      omega
  have dLevel : bond.firstLayer-1 ≤ level P r (src G d) := by
    unfold oldEdgeLayer at dl
    have := adjacent_levels d
    omega
  intro e cross
  have srcLevel : bond.firstLayer-1 ≤ level P r (src G e) := by
    by_contra! low
    obtain ⟨a,ac,sel,layer⟩ := bond_crosses_intermediate_old_layer P r bond.nonempty bond.proper
      bond.insideConnected bond.outsideConnected cross dc low dLevel
    have first := bond.first a ac sel
    unfold oldEdgeLayer at first
    omega
  have dstLevel : bond.firstLayer-1 ≤ level P r (dst G e) := by
    by_contra! low
    have sel : selected P r e := by unfold selected; omega
    have first := bond.first e cross sel
    have step := adjacent_levels e
    unfold oldEdgeLayer at first
    omega
  exact ⟨srcLevel,dstLevel⟩

/-- Every corner on the nonroot shore is at or above the old level
immediately below the first crossed layer. -/
theorem RelayBond.nonroot_corner_lower_bound
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    {q : Face G} (opp : bond.shore q = !bond.shore r) :
    6*(bond.firstLayer-1) ≤ height P r (corner q) := by
  by_contra! low
  have eq := mixed_lower_root_shore_constant P r (bond.old_boundary_lower_bound P r) low
  cases h : bond.shore r <;> simp [h,eq] at opp

/-- Above the indicated threshold the entire nonroot shore lies in one
strict old component. Adjacent shore faces are joined through the white
endpoint of their common edge. -/
theorem RelayBond.nonroot_corners_joined_above
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor H : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (above : H+2 < 6*(bond.firstLayer-1))
    {q t : Face G} (hq : bond.shore q = !bond.shore r) (ht : bond.shore t = !bond.shore r) :
    Via (fun z => H < height P r z) (corner q) (corner t) := by
  let D (z : Site G) := H < height P r z
  have high {g : Face G} (hg : bond.shore g = !bond.shore r) : D (corner g) := by
    have := bond.nonroot_corner_lower_bound P r hg
    dsimp [D]
    omega
  have connected : ConnectedSide (fun g => bond.shore g = !bond.shore r) := by
    cases e : bond.shore r
    · simpa [e] using bond.insideConnected
    · simpa [e] using bond.outsideConnected
  have join {a b : Face G} (adj : Adjacent a b) (ha : bond.shore a = !bond.shore r)
      (hb : bond.shore b = !bond.shore r) : Via D (corner a) (corner b) := by
    obtain ⟨d,da,db⟩ := adj
    have endsA := dart_ends ((faceOf_eq G (d := d)).mp da)
    have endsB := dart_ends ((faceOf_eq G (d := reverseDart G d)).mp db)
    have white : ∃ w ∈ a.val, w ∈ b.val ∧ P.part w = true := by
      cases co : P.part d.val.1
      · exact ⟨d.val.2,endsA.2,endsB.1,by simp [P.cross _ _ (adjacent G d),co]⟩
      · exact ⟨d.val.1,endsA.1,endsB.2,co⟩
    obtain ⟨w,wa,wb,col⟩ := white
    have rad := height_of_radius P r wa
    simp [phase,col] at rad
    have low := bond.nonroot_corner_lower_bound P r ha
    have hw : D (center w) := by dsimp [D]; omega
    exact ⟨high ha,(Relation.ReflTransGen.single ⟨Spoke.out wa,high ha,hw⟩).tail
      ⟨Spoke.back wb,hw,high hb⟩⟩
  have walk := connected q hq t ht
  induction walk with
  | nil mem => exact ⟨high mem,.refl⟩
  | snoc pre edge mem ih =>
    have tail := join edge pre.last mem
    have head := ih pre.last
    exact ⟨head.1,head.2.trans tail.2⟩

private theorem append_via {D : Site G → Prop} {x y z}
    (a : Via D x y) (b : Via D y z) : Via D x z :=
  ⟨a.1,a.2.trans b.2⟩

private theorem old_selected_high_centroid {e : Edge G} (old : selected P r e) :
    ∃ x : Fin n, atVertex x e ∧ P.part x = false ∧ x ∈ (tail P e).val ∧ x ∈ (head P e).val ∧
      height P r (center x) = 6*oldEdgeLayer P r e+2 := by
  have am : tail P e ∈ sides e := by
    cases co : P.part (src G e) <;> simp [tail,sides,co]
  have bm : head P e ∈ sides e := by
    cases co : P.part (src G e) <;> simp [head,sides,co]
  obtain ⟨asrc,adst⟩ := side_contains am
  obtain ⟨bsrc,bdst⟩ := side_contains bm
  have apex {x : Fin n} (black : P.part x = false) (xl : level P r x = oldEdgeLayer P r e) :
      height P r (center x) = 6*oldEdgeLayer P r e+2 := by
    have residue := height_mod P r (center x)
    simp [phase,black] at residue
    unfold level at xl
    omega
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  cases co : P.part (src G e)
  · have step := (level_step r adj co).resolve_left old
    exact ⟨_,.inl rfl,co,asrc,bsrc,apex co (by unfold oldEdgeLayer; omega)⟩
  · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,co]
    have step := (level_step r (G.symmetric _ _ adj) black).resolve_left old.symm
    exact ⟨_,.inr rfl,black,adst,bdst,apex black (by unfold oldEdgeLayer; omega)⟩

private theorem old_selected_sides_joined {e : Edge G} (old : selected P r e)
    {H : ℕ} (high : H < 6*oldEdgeLayer P r e) :
    Via (fun z => H < height P r z) (corner (tail P e)) (corner (head P e)) := by
  obtain ⟨x,_,_,xa,xb,xh⟩ := old_selected_high_centroid P r old
  have am : tail P e ∈ sides e := by
    cases co : P.part (src G e) <;> simp [tail,sides,co]
  have bm : head P e ∈ sides e := by
    cases co : P.part (src G e) <;> simp [head,sides,co]
  have ah := selected_at_height P r old am
  have bh := selected_at_height P r old bm
  change height P r (corner (tail P e)) = 6*oldEdgeLayer P r e at ah
  change height P r (corner (head P e)) = 6*oldEdgeLayer P r e at bh
  have hx : H < height P r (center x) := by omega
  have ha : H < height P r (corner (tail P e)) := by omega
  have hb : H < height P r (corner (head P e)) := by omega
  exact ⟨ha,(Relation.ReflTransGen.single ⟨Spoke.out xa,ha,hx⟩).tail
    ⟨Spoke.back xb,hx,hb⟩⟩

/-- The opposite crossing in the first selected layer can be taken in
the same old strict high component as any given crossing of that layer. -/
theorem RelayBond.opposite_first_crossing_in_component
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor H : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (loads : ∀ e, load P F e = load P (Branch600.initial P r) e +
      toggle P r ab e + toggle P r bt e + toggle P r ca e)
    (high : H < 6*bond.firstLayer) {e : Edge G} (old : selected P r e)
    (layer : oldEdgeLayer P r e = bond.firstLayer)
    (cross : bond.shore (tail P e) ≠ bond.shore (head P e)) :
    ∃ d : Edge G, bond.shore (tail P d) = bond.shore (head P e) ∧
      bond.shore (head P d) = bond.shore (tail P e) ∧
      selected P r d ∧ oldEdgeLayer P r d = bond.firstLayer ∧
      (d ∈ ab ∨ d ∈ bt ∨ d ∈ ca) ∧
      Via (fun z => H < height P r z) (corner (tail P e)) (corner (tail P d)) := by
  classical
  let k := bond.firstLayer
  let s := bond.shore
  let D (z : Site G) := H < height P r z
  let U (q : Face G) := Via D (corner (tail P e)) (corner q)
  let q (g : Face G) := decide (U g ∧ s g = s (head P e))
  have nn (d : Edge G) : 0 ≤ load P (layerPotential P r k) d := by
    rw [layer_load]
    split <;> norm_num
  have endpoints := old_selected_sides_joined P r old (layer.symm ▸ high)
  by_contra! missing
  have closed (d : Edge G) (live : 0 < load P (layerPotential P r k) d)
      (start : q (tail P d) = true) : q (head P d) = true := by
    obtain ⟨ds,dk⟩ := (old_layer_positive_iff P r k d).mp live
    change oldEdgeLayer P r d = k at dk
    obtain ⟨ut,st⟩ := of_decide_eq_true start
    have dhigh : H < 6*oldEdgeLayer P r d := by rw [dk]; exact high
    have both := old_selected_sides_joined P r ds dhigh
    have uh : U (head P d) := append_via ut both
    apply decide_eq_true
    refine ⟨uh,?_⟩
    by_contra diff
    have dh : s (head P d) = s (tail P e) := by
      exact (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _ diff cross
    have dc : s (left G d) ≠ s (right G d) := by
      have dir : s (tail P d) ≠ s (head P d) := fun eq => cross (dh.symm.trans (eq.symm.trans st))
      cases co : P.part (src G d) <;> simpa [tail,head,co,ne_comm] using dir
    exact missing d st dh ds dk ((relay_crossing P loads bond.flat d dc).mp ds) ut
  have same := constant_on_support P (layerPotential P r k) nn q closed e
    ((old_layer_positive_iff P r k e).mpr ⟨old,layer⟩)
  have opposite : q (head P e) = true := decide_eq_true ⟨endpoints,rfl⟩
  have start := of_decide_eq_true (same.trans opposite)
  exact cross start.2

private theorem mixed_above_peak_contacts
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    {H : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H) :
    let D (z : Site G) := H < height P r z
    (∀ z, D z → Via D z (corner p) ∨ Via D z (corner t) ∨ Via D z (center w)) ∧
    ¬Via D (corner p) (corner t) ∧ ¬Via D (corner p) (center w) ∧
    ¬Via D (corner t) (center w) := by
  rcases le_total (height P r (center u)) (height P r (center v)) with order|order
  · obtain ⟨cover,pt,pw,tw⟩ :=
      mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc first second uv order hu
    exact ⟨cover,pt,pw,fun path => (not_lt_of_ge hv) (tw.mp path)⟩
  · have revPart : (A ++ C ++ B).Perm G.faces := by
      rw [List.append_assoc]
      exact ((List.perm_append_comm : (C ++ B).Perm (B ++ C)).append_left A).trans (by simpa [List.append_assoc] using part)
    obtain ⟨cover,tp,tw,pw⟩ :=
      mixed_high_regions_after P r revPart ac cc bc qa qc qb ra sq none tc pb second first uv.symm order hv
    exact ⟨fun z hz => by
        rcases cover z hz with h|h|h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h),
      fun path => tp (via_symm path),fun path => (not_lt_of_ge hu) (pw.mp path),tw⟩

/-- For a first old crossing strictly above both saddle floors, an
opposite crossing is available in the same one of the three original
peak components. The statement also covers the first band above the
late saddle and requires the actual edge toggles. -/
theorem mixed_relay_above_paired_crossings
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (loads : ∀ e, load P F e = load P (Branch600.initial P r) e +
      toggle P r ab e + toggle P r bt e + toggle P r ca e)
    (above : max (level P r u) (level P r v) < bond.firstLayer) :
    let H := 6*bond.firstLayer-1
    let D (z : Site G) := H < height P r z
    let hit (e : Edge G) (b : Bool) :=
      bond.shore (tail P e) = b ∧ bond.shore (head P e) = !b ∧
      selected P r e ∧ oldEdgeLayer P r e = bond.firstLayer ∧ (e ∈ ab ∨ e ∈ bt ∨ e ∈ ca)
    ∃ e d : Edge G, e ≠ d ∧ hit e true ∧ hit d false ∧
      ∃ z : Site G, (z = corner p ∨ z = corner t ∨ z = center w) ∧
        6*bond.firstLayer < height P r z ∧
        Via D (corner (tail P e)) z ∧ Via D (corner (tail P d)) z := by
  dsimp only
  let H := 6*bond.firstLayer-1
  let D (z : Site G) := H < height P r z
  have high : H < 6*bond.firstLayer := by dsimp [H]; omega
  have hu : height P r (center u) ≤ 6*bond.firstLayer := by unfold level at above; omega
  have hv : height P r (center v) ≤ 6*bond.firstLayer := by unfold level at above; omega
  obtain ⟨e,et,eh,old,layer,on⟩ := bond.firstCrossings true
  have cross : bond.shore (tail P e) ≠ bond.shore (head P e) := by simp [et,eh]
  obtain ⟨d,dt,dh,ds,dl,don,joined⟩ :=
    bond.opposite_first_crossing_in_component P r loads high old layer cross
  obtain ⟨x,_,_,xe,_,xh⟩ := old_selected_high_centroid P r old
  rw [layer] at xh
  have hx : 6*bond.firstLayer < height P r (center x) := by omega
  have ⟨cover,_,_,_⟩ :=
    mixed_above_peak_contacts P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have different : e ≠ d := by
    intro eq
    rw [←eq,et,eh] at dt
    contradiction
  refine ⟨e,d,different,⟨et,eh,old,layer,on⟩,⟨dt.trans eh,dh.trans et,ds,dl,don⟩,?_⟩
  have extend {z : Site G} (peak : Via (fun y => 6*bond.firstLayer < height P r y) (center x) z) :
      6*bond.firstLayer < height P r z ∧ Via D (corner (tail P e)) z ∧ Via D (corner (tail P d)) z := by
    have bridge : Via D (corner (tail P e)) (center x) :=
      ⟨joined.1,.single ⟨Spoke.out xe,joined.1,high.trans hx⟩⟩
    have lift : Via D (center x) z :=
      ⟨high.trans hx,peak.2.mono (fun _ _ step => ⟨step.1,high.trans step.2.1,high.trans step.2.2⟩)⟩
    have path := append_via bridge lift
    exact ⟨(via_symm peak).1,path,append_via (via_symm joined) path⟩
  rcases cover _ hx with peak|peak|peak
  · exact ⟨corner p,.inl rfl,extend peak⟩
  · exact ⟨corner t,.inr (.inl rfl),extend peak⟩
  · exact ⟨center w,.inr (.inr rfl),extend peak⟩

/-- A high missed bond is impossible if the crossing layer has already
reached both integer peaks and lies strictly above the shared fractional
peak's floor. The shared peak can still be a candidate in its own last
integer band. -/
theorem no_mixed_relay_bond_above_peaks
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (loads : ∀ e, load P F e = load P (Branch600.initial P r) e +
      toggle P r ab e + toggle P r bt e + toggle P r ca e)
    (above : max (level P r u) (level P r v) < bond.firstLayer)
    (pastB : height P r (corner p) ≤ 6*bond.firstLayer)
    (pastC : height P r (corner t) ≤ 6*bond.firstLayer)
    (pastShared : level P r w < bond.firstLayer) : False := by
  obtain ⟨_,_,_,_,_,z,terminal,high,_,_⟩ :=
    mixed_relay_above_paired_crossings P r part ac bc cc qa qb qc ra sq none
      pb tc first second uv bond loads above
  rcases terminal with rfl|rfl|rfl
  · exact (not_lt_of_ge pastB) high
  · exact (not_lt_of_ge pastC) high
  · unfold level at pastShared
    omega

/-- At the last integer band of a black shared peak, if both integer
peaks have been reached, every selected edge of that band meets the
same black vertex. -/
theorem mixed_relay_black_terminal_old_edges
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    {k : ℕ} (above : max (level P r u) (level P r v) < k)
    (pastB : height P r (corner p) ≤ 6*k)
    (pastC : height P r (corner t) ≤ 6*k)
    (terminal : height P r (center w) = 6*k+2)
    {e : Edge G} (old : selected P r e) (layer : oldEdgeLayer P r e = k) :
    atVertex w e := by
  classical
  have hu : height P r (center u) ≤ 6*k+2 := by unfold level at above; omega
  have hv : height P r (center v) ≤ 6*k+2 := by unfold level at above; omega
  have ⟨cover,_,_,_⟩ :=
    mixed_above_peak_contacts P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have bound (z : Site G) : height P r z ≤ 6*k+2 := by
    apply le_of_not_gt
    intro high
    rcases cover z high with h|h|h
    · have := (via_symm h).1
      omega
    · have := (via_symm h).1
      omega
    · have := (via_symm h).1
      omega
  obtain ⟨x,hit,black,_,_,alt⟩ := old_selected_high_centroid P r old
  rw [layer] at alt
  have top : CenterPeak P r x := by
    constructor
    · intro g xg
      exact lt_of_le_of_ne (by rw [alt]; exact bound _) (radial_ne P r xg).symm
    · intro y adj
      have color := P.cross _ _ adj
      have mod := height_mod P r (center y)
      simp [phase,black,color] at mod
      have hy := bound (center y)
      omega
  have cap := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.1
  have eq : x = w := Finset.card_le_one.mp cap _
    (Finset.mem_filter.mpr ⟨by simp,top⟩) _ (Finset.mem_filter.mpr ⟨by simp,first.fractional⟩)
  exact eq ▸ hit

/-- When the first crossed layer is the white shared peak's terminal
band and both integer peaks have been reached, every old selected edge
of that band has its black endpoint adjacent to the shared peak. -/
theorem mixed_relay_white_terminal_old_edges
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    {k : ℕ} (above : max (level P r u) (level P r v) < k)
    (pastB : height P r (corner p) ≤ 6*k)
    (pastC : height P r (corner t) ≤ 6*k)
    (terminal : height P r (center w) = 6*k+4)
    {e : Edge G} (old : selected P r e) (layer : oldEdgeLayer P r e = k) :
    ∃ x, atVertex x e ∧ P.part x = false ∧ x ∈ G.neighbors w := by
  classical
  have hu : height P r (center u) ≤ 6*k+4 := by unfold level at above; omega
  have hv : height P r (center v) ≤ 6*k+4 := by unfold level at above; omega
  have ⟨cover,_,_,_⟩ :=
    mixed_above_peak_contacts P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have bound (z : Site G) : height P r z ≤ 6*k+4 := by
    apply le_of_not_gt
    intro high
    rcases cover z high with h|h|h
    · have := (via_symm h).1
      omega
    · have := (via_symm h).1
      omega
    · have := (via_symm h).1
      omega
  have cornerBound (q : Face G) : height P r (corner q) ≤ 6*k := by
    have mod := height_mod P r (corner q)
    simp [phase] at mod
    have := bound (corner q)
    omega
  have cap := (no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none).2.2.2.1
  have eqPeak {x : Fin n} (peak : CenterPeak P r x) : x = w :=
    Finset.card_le_one.mp cap _ (Finset.mem_filter.mpr ⟨by simp,peak⟩) _
      (Finset.mem_filter.mpr ⟨by simp,first.fractional⟩)
  obtain ⟨x,hit,black,_,_,hx⟩ := old_selected_high_centroid P r old
  rw [layer] at hx
  have aboveCorner (q : Face G) : height P r (corner q) < height P r (center x) := by
    have := cornerBound q
    omega
  have existsHigh : ∃ y ∈ G.neighbors x, height P r (center x) ≤ height P r (center y) := by
    by_contra! noneHigh
    have eq := eqPeak ⟨fun q _ => aboveCorner q,noneHigh⟩
    rw [eq,terminal] at hx
    omega
  obtain ⟨y,xy,hxy⟩ := existsHigh
  have white : P.part y = true := by simp [P.cross _ _ xy,black]
  have hy : height P r (center y) = 6*k+4 := by
    have mod := height_mod P r (center y)
    simp [phase,white] at mod
    have := bound (center y)
    omega
  have yw : y = w := by
    apply eqPeak
    constructor
    · intro q _
      have := cornerBound q
      omega
    · intro z yz
      have blackZ : P.part z = false := by simp [P.cross _ _ yz,white]
      have mod := height_mod P r (center z)
      simp [phase,blackZ] at mod
      have := bound (center z)
      omega
  exact ⟨x,hit,black,yw ▸ G.symmetric _ _ xy⟩

#print axioms RelayBond.old_boundary_lower_bound
#print axioms RelayBond.nonroot_corner_lower_bound
#print axioms RelayBond.nonroot_corners_joined_above
#print axioms RelayBond.opposite_first_crossing_in_component
#print axioms mixed_relay_above_paired_crossings
#print axioms no_mixed_relay_bond_above_peaks
#print axioms mixed_relay_black_terminal_old_edges
#print axioms mixed_relay_white_terminal_old_edges
end HeZhang.FacialMap.Sphere.Branch222
