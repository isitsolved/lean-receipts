import HeZhangSphere.Branch222IntegerSplit

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch222 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The two low flanks of the inward high wedge separate it from every
other high rim centroid. The path may pass through any corner except
the saddle, but its centroids must all remain strictly above the saddle. -/
theorem inward_wedge_separated_through_corners {q : Face G} {b t : Fin n}
    (a : HighWedge P r q b) (tq : t ∈ q.val)
    (tHigh : height P r (corner q) < height P r (center t)) (bt : b ≠ t) :
    ¬Via (fun z => match z with
      | center v => height P r (corner q) < height P r (center v)
      | corner g => g ≠ q) (center b) (center t) := by
  classical
  let H := height P r (corner q)
  let D := fun v : Fin n => height P r (center v) < H
  let U := fun v : Fin n => H < height P r (center v)
  have hm := height_mod P r (corner q)
  simp [phase] at hm
  have rim {g : Face G} {v} (vg : v ∈ g.val) :
      (height P r (corner g) < H → D v) ∧ (H < height P r (corner g) → U v) := by
    have gm := height_mod P r (corner g)
    have rad := height_of_radius P r vg
    simp [phase] at gm
    unfold D U H at *
    cases col : P.part v <;> simp [phase,col] at rad <;> constructor <;> omega
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) a.onFace
  have xb := touch_adj (List.mem_toFinset.mp q.property) tx
  have yb := touch_adj (List.mem_toFinset.mp q.property) ty
  have dx : D x := a.low x tx
  have dy : D y := a.low y ty
  have hu : U b := a.high
  have ht : U t := tHigh
  have off {z} (hi : U z) : ¬D z := Nat.lt_asymm hi
  have route := center_projection (spoke_low_connected P r dx dy) (fun _ hg _ vg => (rim vg).1 hg)
  let e := undirected (dartOf G xb)
  let f := undirected (dartOf G yb)
  obtain ⟨L,jump,safe⟩ := flank_potential xb yb xy (off hu) route
  change L (left G e) ≠ L (right G e) at jump
  change ∀ g : Edge G, g ≠ e → g ≠ f → (¬D (src G g) ∨ ¬D (dst G g)) → L (left G g) = L (right G g) at safe
  have side {v} (vb : v ∈ G.neighbors b) (h : Touch q.val b v) : q ∈ sides (undirected (dartOf G vb)) := by
    rw [dart_sides]
    rcases h with m|m
    · simp [(faceOf_eq G (d := dartOf G vb)).mpr m]
    · simp [(faceOf_eq G (d := reverseDart G (dartOf G vb))).mpr m]
  have qe : q ∈ sides e := side xb tx
  have qf : q ∈ sides f := side yb ty
  have equal_on {g : Edge G} (same : L (left G g) = L (right G g)) {u v : Face G}
      (uSide : u ∈ sides g) (vSide : v ∈ sides g) : L u = L v := by
    simp only [sides,Finset.mem_insert,Finset.mem_singleton] at uSide vSide
    rcases uSide with rfl|rfl <;> rcases vSide with rfl|rfl <;> first | rfl | exact same | exact same.symm
  have clearAt {z : Fin n} {g : Edge G} (zu : U z) (inc : atVertex z g) : ¬D (src G g) ∨ ¬D (dst G g) := by
    rcases inc with h|h
    · exact Or.inl (h.symm ▸ off zu)
    · exact Or.inr (h.symm ▸ off zu)
  have own {z g h} (zu : U z) (zg : z ∈ g.val) (zh : z ∈ h.val) (gq : g ≠ q) (hq : h ≠ q) :
      L g = L h := by
    by_cases eq : g = h
    · simp [eq]
    obtain ⟨k,inc,sides'⟩ := incident_dual_edge zg zh eq
    have nk : q ∉ sides k := by simp [sides',Ne.symm gq,Ne.symm hq]
    exact equal_on (safe k (fun p => nk (p ▸ qe)) (fun p => nk (p ▸ qf)) (clearAt zu inc))
      (by simp [sides']) (by simp [sides'])
  have notTouch {v} (vb : v ∈ G.neighbors b) (hv : D v) : ¬atVertex t (undirected (dartOf G vb)) := by
    have tv : t ≠ v := fun eq => off ht (eq ▸ hv)
    unfold atVertex src dst; rw [edge_pair]; unfold edge; split <;> simp [dartOf,bt,Ne.symm tv]
  have atT (g : Face G) (tg : t ∈ g.val) : L g = L q := by
    by_cases eq : g = q
    · rw [eq]
    obtain ⟨k,inc,sk⟩ := incident_dual_edge tg tq eq
    have ke : k ≠ e := fun p => notTouch xb dx (show atVertex t e from p ▸ inc)
    have kf : k ≠ f := fun p => notTouch yb dy (show atVertex t f from p ▸ inc)
    exact equal_on (safe k ke kf (clearAt ht inc))
      (by simp [sk]) (by simp [sk])
  intro path
  have walk := (via_symm path).2
  let allowed : Site G → Prop
    | center v => U v
    | corner g => g ≠ q
  let label : Site G → Prop
    | center v => ∀ g : Face G, v ∈ g.val → g ≠ q → L g = L q
    | corner g => L g = L q
  have step {z v} (adj : Spoke z v) (allowZ : allowed z) (allowV : allowed v)
      (lab : label z) : label v := by
    cases adj with
    | out inc => exact fun g pin gq => (own allowV pin inc gq allowZ).trans lab
    | back inc => exact lab _ inc allowV
    | across adj =>
      obtain ⟨g,h,gh,zg,vg,zh,vh⟩ := edge_faces adj
      intro i vi iq
      by_cases gq : g = q
      · have hq : h ≠ q := fun e => gh (gq.trans e.symm)
        exact (own allowV vi vh iq hq).trans (lab h zh hq)
      · exact (own allowV vi vg iq gq).trans (lab g zg gq)
  have propagate {z : Site G} (walk : Relation.ReflTransGen
      (fun v w => Spoke v w ∧ allowed v ∧ allowed w) (center t) z) : label z := by
    induction walk with
    | refl => exact fun g tg _ => atT g tg
    | tail _ h ih => exact step h.1 h.2.1 h.2.2 ih
  have both (g : Face G) (ge : g ∈ sides e) : L g = L q := by
    by_cases gq : g = q
    · rw [gq]
    have be : atVertex b e := (dart_incident (dartOf G xb)).1
    obtain ⟨l,v⟩ := side_contains ge
    apply propagate walk g _ gq
    rcases be with p|p
    · exact p ▸ l
    · exact p ▸ v
  exact jump ((both _ (by simp [sides])).trans (both _ (by simp [sides])).symm)

/-- The near and far high triangles on the saddle rim lie in distinct
strict upper components. -/
theorem inward_wedge_separated_from_high_rim {q : Face G} {b t : Fin n}
    (a : HighWedge P r q b) (tq : t ∈ q.val) (tHigh : height P r (corner q) < height P r (center t))
    (bt : b ≠ t) :
    ¬Via (fun z => height P r (corner q) < height P r z) (center b) (center t) := by
  intro path
  let D (z : Site G) := match z with
    | center v => height P r (corner q) < height P r (center v)
    | corner g => g ≠ q
  have weak (z : Site G) (hi : height P r (corner q) < height P r z) : D z := by
    cases z with
    | center v => exact hi
    | corner g => exact fun eq => (Nat.lt_irrefl _) (eq ▸ hi)
  exact inward_wedge_separated_through_corners P r a tq tHigh bt
    ⟨weak _ path.1,path.2.mono (fun _ _ e => ⟨e.1,weak _ e.2.1,weak _ e.2.2⟩)⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_wedge_separated_through_corners
#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_wedge_separated_from_high_rim
