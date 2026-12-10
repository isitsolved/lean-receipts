import HeZhangSphere.Branch411TriangleHigh

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- Paths below a positive band can be joined through the root triangle. -/
theorem face_spoke_low_connected {H : ℕ} (root : dist P o (center o) < H) {x y : Site G}
    (hx : dist P o x < H) (hy : dist P o y < H) : Via (fun z => dist P o z < H) x y := by
  have toRoot {x : Site G} (low : dist P o x < H) : Via (fun z => dist P o z < H) x (center o) := by
    obtain ⟨a,ao,eq⟩ := attains P o x
    have ha : height P a x < H := eq ▸ low
    have rootLow : height P a (corner a) < H := by rw [root_height]; omega
    have path := spoke_low_connected P a ha rootLow
    have reaching : Relation.ReflTransGen (fun u v => Spoke u v ∧ dist P o u < H ∧ dist P o v < H) x (corner a) :=
      path.2.mono (fun _ _ step => ⟨step.1,(dist_le P o _ ao).trans_lt step.2.1,(dist_le P o _ ao).trans_lt step.2.2⟩)
    exact ⟨low,reaching.tail ⟨.out ao,(dist_le P o _ ao).trans_lt rootLow,root⟩⟩
  exact ⟨hx,(toRoot hx).2.trans (via_symm (toRoot hy)).2⟩

/-- Two high wedges on one integer saddle cannot return to each other in
the strict upper region. The two low flanks close a parity circuit through
one wedge, and every other high rim vertex sees the same exterior label. -/
theorem triangle_integer_split {q : Face G} {b t : Fin n} (a : FaceHighWedge P o q b) (d : FaceHighWedge P o q t)
    (bt : b ≠ t) (highRoot : dist P o (center o) < dist P o (corner q)) :
    ¬Via (fun z => dist P o (corner q) < dist P o z) (center b) (center t) := by
  classical
  let H := dist P o (corner q)
  let D := fun v : Fin n => dist P o (center v) < H
  let U := fun v : Fin n => H < dist P o (center v)
  have hm := residue P o (corner q)
  simp [phase] at hm
  have rim {g : Face G} {v} (vg : v ∈ g.val) :
      (dist P o (corner g) < H → D v) ∧ (H < dist P o (corner g) → U v) := by
    have gm := residue P o (corner g)
    have rad := triangle_radius P o vg
    simp [phase] at gm
    unfold D U H at *
    cases col : P.part v <;> simp [phase,col] at rad <;> constructor <;> omega
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) a.onFace
  have xb := touch_adj (List.mem_toFinset.mp q.property) tx
  have yb := touch_adj (List.mem_toFinset.mp q.property) ty
  have dx : D x := a.low x tx
  have dy : D y := a.low y ty
  have hu : U b := a.high
  have ht : U t := d.high
  have off {z} (hi : U z) : ¬D z := Nat.lt_asymm hi
  have route := Branch222.center_projection (face_spoke_low_connected P o highRoot dx dy) (fun _ hg _ vg => (rim vg).1 hg)
  let e := undirected (dartOf G xb)
  let f := undirected (dartOf G yb)
  obtain ⟨L,jump,safe⟩ := Branch222.flank_potential xb yb xy (off hu) route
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
    obtain ⟨k,inc,sk⟩ := incident_dual_edge tg d.onFace eq
    have ke : k ≠ e := fun p => notTouch xb dx (show atVertex t e from p ▸ inc)
    have kf : k ≠ f := fun p => notTouch yb dy (show atVertex t f from p ▸ inc)
    exact equal_on (safe k ke kf (clearAt ht inc))
      (by simp [sk]) (by simp [sk])
  intro path
  have walk := Branch222.center_projection (via_symm path) (fun _ hg _ vg => (rim vg).2 hg)
  have invariant {z} (p : Branch222.PrimalPath (G := G) U t z) : ∀ g : Face G, z ∈ g.val → g ≠ q → L g = L q := by
    induction p with
    | refl => exact fun g tg _ => atT g tg
    | tail _ last ih =>
      obtain ⟨adj,_,zu⟩ := last
      obtain ⟨g,h,gh,vg,zg,vh,zh⟩ := Fold.edge_faces adj
      intro i zi iq
      by_cases gq : g = q
      · have hq : h ≠ q := fun e => gh (gq.trans e.symm)
        exact (own zu zi zh iq hq).trans (ih h vh hq)
      · exact (own zu zi zg iq gq).trans (ih g vg gq)
  have both (g : Face G) (ge : g ∈ sides e) : L g = L q := by
    by_cases gq : g = q
    · rw [gq]
    have be : atVertex b e := (dart_incident (dartOf G xb)).1
    obtain ⟨l,v⟩ := side_contains ge
    apply invariant walk g _ gq
    rcases be with p|p
    · exact p ▸ l
    · exact p ▸ v
  exact jump ((both _ (by simp [sides])).trans (both _ (by simp [sides])).symm)


/-- Distinct high arms of the unique face-root saddle reach different
integer holes. All paths lie strictly above the saddle. -/
theorem triangular_saddle_paths (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {q : Face G} (saddle : 2 < faceDegree P o q) (onlyRoot : ∀ v, FaceCenterPeak P o v → v = o) :
    ∃ (p t : Face G), p ≠ t ∧ FaceStrand P o q p ∧ FaceStrand P o q t := by
  have no : o ∉ q.val := fun oq => by rw [root_corner_degree P o white oq] at saddle; omega
  have pos : 0 < dist P o (corner q) := Nat.pos_of_ne_zero (fun z => no ((triangle_corner_zero P o q).mp z))
  have mod := residue P o (corner q)
  simp only [phase] at mod
  have oz : dist P o (center o) = 4 := by simp [at_incident_center P o oi oi,phase,white]
  obtain ⟨b,d,bd,wb,wd⟩ := face_saddle_high_pair P o white oi oj ij si sj saddle
  obtain ⟨p,fp,vp⟩ := face_wedge_strand P o wb white pos onlyRoot
  obtain ⟨t,ft,vt⟩ := face_wedge_strand P o wd white pos onlyRoot
  refine ⟨p,t,?_,fp,ft⟩
  intro eq
  subst t
  exact triangle_integer_split P o wb wd bd (by omega) ⟨vp.1,vp.2.trans (via_symm vt).2⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.triangular_saddle_paths
