import HeZhangSphere.Branch222RelayReduced
import HeZhangSphere.Sprint222CommonSamePorts
import HeZhangSphere.Sprint222CommonDifferent
import HeZhangSphere.LowEars

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem relay_directed_cross {s : Face G → Bool} {e : Edge G}
    (cross : s (tail P e) ≠ s (head P e)) : s (left G e) ≠ s (right G e) := by
  cases c : P.part (src G e) <;> simpa [tail,head,c,ne_comm] using cross

private theorem relay_first_layer_pos
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) : 0 < bond.firstLayer := by
  obtain ⟨e,_,_,old,layer,_⟩ := bond.firstCrossings true
  unfold selected at old
  unfold oldEdgeLayer at layer
  omega

/-- Every crossed endpoint is at or above the white level of the first
withdrawn edge. This uses both connected shores of the actual bond. -/
theorem RelayBond.first_boundary_lower_bound
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) {e : Edge G}
    (cross : bond.shore (left G e) ≠ bond.shore (right G e)) :
    bond.firstLayer-1 ≤ level P r (src G e) ∧
    bond.firstLayer-1 ≤ level P r (dst G e) := by
  obtain ⟨d,dt,dh,dold,dlayer,_⟩ := bond.firstCrossings true
  have dc : bond.shore (left G d) ≠ bond.shore (right G d) :=
    relay_directed_cross P (by simp [dt,dh])
  have dhigh : bond.firstLayer-1 ≤ level P r (src G d) := by
    have adj : dst G d ∈ G.neighbors (src G d) := adjacent G d.val
    unfold oldEdgeLayer at dlayer
    cases c : P.part (src G d)
    · have step := level_step r adj c
      omega
    · have b : P.part (dst G d) = false := by simp [P.cross _ _ adj,c]
      have step := level_step r (G.symmetric _ _ adj) b
      omega
  have srcBound (a : Edge G) (across : bond.shore (left G a) ≠ bond.shore (right G a)) :
      bond.firstLayer-1 ≤ level P r (src G a) := by
    by_contra! low
    obtain ⟨b,bcross,bold,blayer⟩ := bond_crosses_intermediate_old_layer P r
      bond.nonempty bond.proper bond.insideConnected bond.outsideConnected across dc low dhigh
    have min := bond.first b bcross bold
    change oldEdgeLayer P r b = bond.firstLayer-1 at blayer
    omega
  refine ⟨srcBound e cross,?_⟩
  by_contra! low
  have source := srcBound e cross
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have step : level P r (src G e) ≤ level P r (dst G e)+1 := by
    cases c : P.part (src G e)
    · have h := level_step r adj c
      omega
    · have b : P.part (dst G e) = false := by simp [P.cross _ _ adj,c]
      have h := level_step r (G.symmetric _ _ adj) b
      omega
  have old : selected P r e := by unfold selected; omega
  have min := bond.first e cross old
  unfold oldEdgeLayer at min
  omega

/-- The lower closed disk belongs to the root shore. A strict white vertex
of the other shore at the first possible level is matched by an original
selected edge up to the first crossed layer. -/
theorem RelayBond.first_layer_matched_root_side
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) :
    (∀ q : Face G, height P r (corner q) ≤ 6*(bond.firstLayer-1) → bond.shore q = bond.shore r) ∧
    (∀ x : Fin n, Strict bond.shore (!bond.shore r) x → bond.firstLayer-1 ≤ level P r x) ∧
    (∀ x : Fin n, P.part x = true → level P r x = bond.firstLayer-1 →
      Strict bond.shore (!bond.shore r) x →
      level P r (bond.matching.mate x) = bond.firstLayer) := by
  classical
  let k := bond.firstLayer-1
  let mask (x : Fin n) : ℕ := if level P r x < k then 1 else 0
  have cut : BoundaryAt bond.shore mask 0 := by
    intro e cross
    obtain ⟨sx,dx⟩ := bond.first_boundary_lower_bound P r cross
    simp [mask,k,not_lt_of_ge sx,not_lt_of_ge dx]
  have low (x : Fin n) (hx : level P r x < k) : Strict bond.shore (bond.shore r) x := by
    apply short_path_root_side_of_low P r (k := k)
      (fun v hv _ inc => strict_off_level cut (by simp [mask,hv]) inc)
      (a := center x) (height_path P r (center x))
    unfold level at hx
    omega
  have root (q : Face G) (hq : height P r (corner q) ≤ 6*k) : bond.shore q = bond.shore r := by
    by_cases eq : q = r
    · rw [eq]
    obtain ⟨x,inc,lt⟩ := lower_incident_center P r eq
    exact low x (by unfold level; omega) q inc
  have incompatible {x : Fin n} (pure : Strict bond.shore (!bond.shore r) x)
      {q : Face G} (inc : x ∈ q.val) (qr : bond.shore q = bond.shore r) : False := by
    have flip := qr.symm.trans (pure q inc)
    cases bond.shore r <;> simp at flip
  refine ⟨root,?_,?_⟩
  · intro x pure
    by_contra! hx
    obtain ⟨q,_,_,inc,_,_⟩ := edge_faces (bond.matching.adjacent x)
    exact incompatible pure inc (low x hx q inc)
  · intro x white hx pure
    let b := bond.matching.mate x
    have adj : x ∈ G.neighbors b := G.symmetric _ _ (bond.matching.adjacent x)
    have black : P.part b = false := by
      have c := P.cross _ _ adj
      cases hb : P.part b <;> simp_all
    have bPure : Strict bond.shore (!bond.shore r) b := bond.paired _ _ pure
    have step := level_step r adj black
    obtain ⟨q,inc,qh⟩ := black_has_low_corner P r black
    have residue := height_mod P r (center b)
    simp [phase,black] at residue
    have higher : k < level P r b := by
      by_contra! le
      exact incompatible bPure inc (root q (by unfold level at le; omega))
    have pos := relay_first_layer_pos P r bond
    change level P r b = bond.firstLayer
    change level P r x = k at hx
    dsimp [k] at hx higher
    omega

/-- A strict vertex on the nonroot shore at the lowest possible old level
is white. Its lower fan is on the root shore, while its actual black mate
lies an original level higher. -/
theorem RelayBond.first_layer_strict_vertex_fan
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    {x : Fin n} (hx : level P r x = bond.firstLayer-1)
    (pure : Strict bond.shore (!bond.shore r) x) :
    P.part x = true ∧ level P r (bond.matching.mate x) = bond.firstLayer ∧
      ∃ (q : Face G) (b : Fin n), Fan P r q b ∧ height P r (corner q) = 6*(bond.firstLayer-1) ∧
        bond.shore q = bond.shore r ∧ x ∈ G.neighbors b ∧ b ≠ bond.matching.mate x := by
  let k := bond.firstLayer-1
  have root := (bond.first_layer_matched_root_side P r).1
  have high (q : Face G) (xq : x ∈ q.val) : ¬height P r (corner q) ≤ 6*k := by
    intro le
    have flip := (root q le).symm.trans (pure q xq)
    cases bond.shore r <;> simp at flip
  have residue := height_mod P r (center x)
  have white : P.part x = true := by
    cases color : P.part x
    · obtain ⟨q,xq,hr⟩ := black_has_low_corner P r color
      simp [phase,color] at residue
      exact (high q xq (by unfold level at hx; dsimp [k]; omega)).elim
    · rfl
  have hm := (bond.first_layer_matched_root_side P r).2.2 x white hx pure
  have xh : height P r (center x) = 6*k+4 := by
    simp [phase,white] at residue
    unfold level at hx
    dsimp [k]
    omega
  have allHigh (q : Face G) (inc : x ∈ q.val) : height P r (corner q) = 6*k+6 := by
    have rg := height_of_radius P r inc
    have qmod := height_mod P r (corner q)
    simp [phase,white] at rg qmod
    have gt := high q inc
    omega
  obtain ⟨q,b,fan,qh,adj,_⟩ := fan_of_low_white P r white xh allHigh
  have br := height_of_radius P r fan.2.1
  have bh := fan_black_high P r fan b fan.2.1 fan.1
  simp [phase,fan.1] at br
  have band : level P r b = k := by unfold level; omega
  have pos := relay_first_layer_pos P r bond
  refine ⟨white,hm,q,b,fan,qh,root _ qh.le,adj,?_⟩
  intro eq
  rw [eq,hm] at band
  dsimp [k] at band
  omega

/-- The earlier endpoint, also the only same-band case, lies on one
original directed cycle. The actual first removal opens that cycle. -/
theorem relay_bond_first_at_early_band
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v)))
    (atEarly : bond.firstLayer = min (level P r u) (level P r v)) :
    ∀ b : Bool, ∃ e : Edge G, bond.shore (tail P e) = b ∧ bond.shore (head P e) = !b ∧
      (e ∈ ab ∨ e ∈ bt ∨ e ∈ ca) ∧ Nonempty (OpenedLayer P r bond.firstLayer e) := by
  intro b
  obtain ⟨e,et,eh,old,layer,on⟩ := bond.firstCrossings b
  have pos := relay_first_layer_pos P r bond
  have leU := min_le_left (level P r u) (level P r v)
  have leV := min_le_right (level P r u) (level P r v)
  have high (x : Fin n) (le : bond.firstLayer ≤ level P r x) :
      6*bond.firstLayer < height P r (center x) := by
    have hm := height_mod P r (center x)
    unfold level at le
    cases c : P.part x <;> simp [phase,c] at hm <;> omega
  exact ⟨e,et,eh,on,mixed_open_layer_below P r part ac bc cc qa qb qc ra sq none pb tc first second
    pos (high u (atEarly.symm ▸ leU)) (high v (atEarly.symm ▸ leV))
    ((old_layer_positive_iff P r _ e).mpr ⟨old,layer⟩)⟩

private theorem centered_old_unique {x w : Fin n} {q : Face G}
    (port : MixedPort P r x q w) {e d : Edge G}
    (he : atVertex x e) (hd : atVertex x d) (eo : selected P r e) (do' : selected P r d) :
    e = d := by
  cases port with
  | third L _ _ _ one _ _ _ _ =>
    exact ((third_center_selected_spoke P r L one _ he).mp eo).trans
      ((third_center_selected_spoke P r L one _ hd).mp do').symm
  | twoThirds two _ _ _ _ _ _ _ =>
    exact (two_thirds_center_unselected P r two he eo).elim

/-- A centered old removal in the shared-peak relay belongs to the BC walk.
Both source walks always use the root color. -/
theorem relay_bond_centered_removal_on_middle_walk
    {c : Face G → ZMod 3} (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (rootColor : c r = 0) {u w : Fin n} {p q t : Face G}
    (port : MixedPort P r u q w) {va vc : List (Face G)} {ab bt ca : List (Edge G)}
    (walkA : RelayWalk P r c 0 1 r p va ab) (walkC : RelayWalk P r c 2 0 t r vc ca)
    {e : Edge G} (atU : atVertex u e) (old : selected P r e)
    (removed : e ∈ ab ∨ e ∈ bt ∨ e ∈ ca) : e ∈ bt := by
  have color := mixed_center_selected_nonroot P r port c proper atU old
  rcases removed with on|on|on
  · obtain ⟨g,hg,tag⟩ := (walkA.edge_colors P r on).1
    exact (color g hg (tag.trans rootColor.symm)).elim
  · exact on
  · obtain ⟨g,hg,tag⟩ := (walkC.edge_colors P r on).2
    exact (color g hg (tag.trans rootColor.symm)).elim

set_option maxHeartbeats 600000 in
/-- If all first-layer removals are centered in a same-band omission, there
is exactly one at each saddle. Both are on BC, they have disjoint endpoints,
and their crossings are opposite. The alternative exposes an actual
off-center removal. -/
theorem relay_bond_same_band_center_pair
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) {u v w : Fin n} {p t : Face G} (uv : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (same : level P r u = level P r v)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {va vc : List (Face G)}
    (walkA : RelayWalk P r (classColor A B) 0 1 r p va ab)
    (walkC : RelayWalk P r (classColor A B) 2 0 t r vc ca)
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v))) :
    let s := bond.shore
    let crossed (e : Edge G) := s (left G e) ≠ s (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = bond.firstLayer
    (∃ e, crossed e ∧ (e ∈ ab ∨ e ∈ bt ∨ e ∈ ca) ∧ ¬atVertex u e ∧ ¬atVertex v e) ∨
      ∃ e ∈ bt, ∃ d ∈ bt, atVertex u e ∧ atVertex v d ∧
        (∀ x, ¬(atVertex x e ∧ atVertex x d)) ∧
        s (tail P e) = s (head P d) ∧ s (head P e) = s (tail P d) ∧
        ∀ a, crossed a ↔ a = e ∨ a = d := by
  classical
  dsimp only
  let s := bond.shore
  let crossed (e : Edge G) := s (left G e) ≠ s (right G e) ∧
    selected P r e ∧ oldEdgeLayer P r e = bond.firstLayer
  change (∃ e, crossed e ∧ (e ∈ ab ∨ e ∈ bt ∨ e ∈ ca) ∧ ¬atVertex u e ∧ ¬atVertex v e) ∨ _
  by_cases off : ∃ e, crossed e ∧ (e ∈ ab ∨ e ∈ bt ∨ e ∈ ca) ∧ ¬atVertex u e ∧ ¬atVertex v e
  · exact .inl off
  have located (a : Edge G) (ha : crossed a) : atVertex u a ∨ atVertex v a := by
    by_contra! absent
    exact off ⟨a,ha,(relay_crossing P loads bond.flat a ha.1).mp ha.2.1,absent⟩
  obtain ⟨a,at',ah,ao,ak,_⟩ := bond.firstCrossings true
  obtain ⟨b,bt',bh,bo,bk,_⟩ := bond.firstCrossings false
  have ca' : crossed a := ⟨relay_directed_cross P (by simp [s,at',ah]),ao,ak⟩
  have cb' : crossed b := ⟨relay_directed_cross P (by simp [s,bt',bh]),bo,bk⟩
  have ne : a ≠ b := fun eq => by simp [eq,bt'] at at'
  have deliver (e d : Edge G) (he : crossed e) (hd : crossed d)
      (eu : atVertex u e) (dv : atVertex v d)
      (out : s (tail P e) = s (head P d)) (back : s (head P e) = s (tail P d)) :
      ∃ e ∈ bt, ∃ d ∈ bt, atVertex u e ∧ atVertex v d ∧
        (∀ x, ¬(atVertex x e ∧ atVertex x d)) ∧
        s (tail P e) = s (head P d) ∧ s (head P e) = s (tail P d) ∧
        ∀ a, crossed a ↔ a = e ∨ a = d := by
    have color := classColor_proper part ac bc cc
    have rootColor : classColor (G := G) A B r = 0 := by simp [classColor,ra]
    have middle (x : Fin n) (q : Face G) (port : MixedPort P r x q w)
        (z : Edge G) (hz : crossed z) (zx : atVertex x z) : z ∈ bt :=
      relay_bond_centered_removal_on_middle_walk P r color rootColor port walkA walkC zx hz.2.1
        ((relay_crossing P loads bond.flat z hz.1).mp hz.2.1)
    refine ⟨e,middle u p first.port e he eu,d,middle v t second.port d hd dv,eu,dv,?_,out,back,?_⟩
    · exact fun _ h => same_band_mixed_removed_spokes_disjoint P r first second uv same eu dv he.2.1 hd.2.1 h.1 h.2
    · intro z
      constructor
      · intro hz
        rcases located z hz with zu|zv
        · exact .inl (centered_old_unique P r first.port zu eu hz.2.1 he.2.1)
        · exact .inr (centered_old_unique P r second.port zv dv hz.2.1 hd.2.1)
      · rintro (rfl|rfl)
        · exact he
        · exact hd
  apply Or.inr
  rcases located a ca' with au|av <;> rcases located b cb' with bu|bv
  · exact (ne (centered_old_unique P r first.port au bu ao bo)).elim
  · exact deliver a b ca' cb' au bv (by simp [s,at',bh]) (by simp [s,ah,bt'])
  · exact deliver b a cb' ca' bu av (by simp [s,bt',ah]) (by simp [s,bh,at'])
  · exact (ne (centered_old_unique P r second.port av bv ao bo)).elim

/-- A same-band omission with a white saddle center must cross a first
removal away from both centers. In particular both-centered crossings
alone cannot realize this case. -/
theorem relay_bond_same_band_white_off_center
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) {u v w : Fin n} {p t : Face G} (uv : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (same : level P r u = level P r v) (white : P.part u = true ∨ P.part v = true)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {va vc : List (Face G)}
    (walkA : RelayWalk P r (classColor A B) 0 1 r p va ab)
    (walkC : RelayWalk P r (classColor A B) 2 0 t r vc ca)
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v))) :
    ∃ e : Edge G, (bond.shore (left G e) ≠ bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = bond.firstLayer) ∧
      (e ∈ ab ∨ e ∈ bt ∨ e ∈ ca) ∧ ¬atVertex u e ∧ ¬atVertex v e := by
  have impossible {x w' : Fin n} {q : Face G} (port : MixedPort P r x q w')
      (wh : P.part x = true) {e : Edge G} (ex : atVertex x e) (old : selected P r e) : False := by
    cases port with
    | third _ _ _ _ one _ _ _ _ =>
      simp [one.black] at wh
    | twoThirds two _ _ _ _ _ _ _ =>
      exact two_thirds_center_unselected P r two ex old
  rcases relay_bond_same_band_center_pair P r part ac bc cc ra uv first second same walkA walkC loads bond
    with off|⟨e,_,d,_,eu,dv,_,_,_,exactly⟩
  · exact off
  rcases white with wu|wv
  · exact (impossible first.port wu eu ((exactly e).mpr (.inl rfl)).2.1).elim
  · exact (impossible second.port wv dv ((exactly d).mpr (.inr rfl)).2.1).elim

/-- A strictly later band inside the closed saddle interval has a pair
of first removals in a single strict upper component. The statement
covers either ordering of the actual B and C saddles, including the
last intermediate layer at the later saddle's integer floor. -/
theorem relay_bond_first_after_early_band
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)}
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    (bond : RelayBond P r A B C F ab bt ca (min (level P r u) (level P r v)))
    (afterEarly : min (level P r u) (level P r v) < bond.firstLayer)
    (beforeLate : bond.firstLayer ≤ max (level P r u) (level P r v)) :
    let k := bond.firstLayer
    let s := bond.shore
    ∃ z : Site G,
      ((level P r u < level P r v ∧ z = corner p) ∨
        (level P r v < level P r u ∧ z = corner t) ∨ z = center w) ∧
      ∃ a d : Edge G, a ≠ d ∧
        (∀ x ∈ ({a,d} : Finset (Edge G)), 0 < load P (layerPotential P r k) x ∧
          EdgeInUpperComponent P r k z x ∧ (x ∈ ab ∨ x ∈ bt ∨ x ∈ ca)) ∧
        s (tail P a) = true ∧ s (head P a) = false ∧
        s (tail P d) = false ∧ s (head P d) = true := by
  obtain ⟨e,et,eh,eo,ek,_⟩ := bond.firstCrossings true
  have cross : bond.shore (left G e) ≠ bond.shore (right G e) :=
    relay_directed_cross P (by simp [et,eh])
  have pos := (old_layer_positive_iff P r _ e).mpr ⟨eo,ek⟩
  dsimp only
  by_cases uv : level P r u ≤ level P r v
  · have early : level P r u < bond.firstLayer := by omega
    have late : bond.firstLayer ≤ level P r v := by omega
    have uv' := early.trans_le late
    obtain ⟨z,zType,_,rest⟩ := common_different_middle_removals P r part ac bc cc qa qb qc
      ra sq none pb tc first second early late loads bond.flat pos cross
    exact ⟨z,zType.imp (fun h => ⟨uv',h⟩) Or.inr,rest⟩
  · have early : level P r v < bond.firstLayer := by omega
    have late : bond.firstLayer ≤ level P r u := by omega
    have vu' := early.trans_le late
    have swap : (A ++ C ++ B).Perm G.faces := by
      simpa only [List.append_assoc] using
        ((List.perm_append_comm (l₁ := C) (l₂ := B)).append_left A).trans
          (by simpa only [List.append_assoc] using part)
    obtain ⟨z,zType,_,rest⟩ := common_different_middle_removals P r swap ac cc bc qa qc qb
      ra sq none tc pb second first early late loads bond.flat pos cross
    exact ⟨z,.inr (zType.imp (fun h => ⟨vu',h⟩) id),rest⟩

/-- At the late saddle's floor, a first removal at a short saddle forces
an oppositely directed first removal away from both the saddle and the
common fractional peak. This uses the actual shore and relay loads. -/
theorem RelayBond.first_short_saddle_removal_partner
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    {v w : Fin n} {t : Face G} (late : MixedExit P r v t w) (short : ShortArm P r v w)
    (atLate : bond.firstLayer = level P r v) {e : Edge G} (ev : atVertex v e)
    (old : selected P r e) (band : oldEdgeLayer P r e = bond.firstLayer)
    (cross : bond.shore (left G e) ≠ bond.shore (right G e)) :
    ∃ d : Edge G, selected P r d ∧ oldEdgeLayer P r d = bond.firstLayer ∧
      EdgeInUpperComponent P r (level P r v) (center w) d ∧
      (d ∈ ab ∨ d ∈ bt ∨ d ∈ ca) ∧ ¬atVertex v d ∧ ¬atVertex w d ∧
      bond.shore (tail P d) = bond.shore (head P e) ∧ bond.shore (head P d) = bond.shore (tail P e) := by
  have ep := (old_layer_positive_iff P r (level P r v) e).mpr ⟨old,band.trans atLate⟩
  obtain ⟨d,dp,component,on,offV,offW,dTail,dHead⟩ :=
    common_different_short_late_off_junction P r late short loads bond.flat ev ep cross
  obtain ⟨dold,dk⟩ := (old_layer_positive_iff P r (level P r v) d).mp dp
  exact ⟨d,dold,dk.trans atLate.symm,component,on,offV,offW,dTail,dHead⟩

#print axioms RelayBond.first_boundary_lower_bound
#print axioms RelayBond.first_layer_matched_root_side
#print axioms RelayBond.first_layer_strict_vertex_fan
#print axioms relay_bond_first_at_early_band
#print axioms relay_bond_centered_removal_on_middle_walk
#print axioms relay_bond_same_band_center_pair
#print axioms relay_bond_same_band_white_off_center
#print axioms relay_bond_first_after_early_band
#print axioms RelayBond.first_short_saddle_removal_partner
end HeZhang.FacialMap.Sphere.Branch222
