import HeZhangSphere.Branch222RimPath
import HeZhangSphere.Branch600Tracks
import HeZhangSphere.Branch330Above

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Two high wedges on one integer saddle cannot return to each other in
the strict upper region. The two low flanks close a parity circuit through
one wedge, and every other high rim vertex sees the same exterior label. -/
theorem integer_split {q : Face G} {b t : Fin n} (a : HighWedge P r q b) (d : HighWedge P r q t)
    (bt : b ≠ t) :
    ¬Via (fun z => height P r (corner q) < height P r z) (center b) (center t) := by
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
  have ht : U t := d.high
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
    obtain ⟨k,inc,sk⟩ := incident_dual_edge tg d.onFace eq
    have ke : k ≠ e := fun p => notTouch xb dx (show atVertex t e from p ▸ inc)
    have kf : k ≠ f := fun p => notTouch yb dy (show atVertex t f from p ▸ inc)
    exact equal_on (safe k ke kf (clearAt ht inc))
      (by simp [sk]) (by simp [sk])
  intro path
  have walk := center_projection (via_symm path) (fun _ hg _ vg => (rim vg).2 hg)
  have invariant {z} (p : PrimalPath (G := G) U t z) : ∀ g : Face G, z ∈ g.val → g ≠ q → L g = L q := by
    induction p with
    | refl => exact fun g tg _ => atT g tg
    | tail _ last ih =>
      obtain ⟨adj,_,zu⟩ := last
      obtain ⟨g,h,gh,vg,zg,vh,zh⟩ := edge_faces adj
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

private theorem along {D : Site G → Prop} {u v z} (p : Via D u v) (e : Spoke v z) (hz : D z) : Via D u z :=
  ⟨p.1,p.2.tail ⟨e,by
    rcases p with ⟨a,h⟩
    induction h with
    | refl => exact a
    | tail _ step _ => exact step.2.2,hz⟩⟩

private theorem over_step {s q t : Face G} {u b w : Fin n}
    (d : Inward P r q t b w) (hq : height P r (corner s) ≤ height P r (corner q))
    (p : Via (fun z => height P r (corner s) < height P r z) (center u) (center b)) :
    Via (fun z => height P r (corner s) < height P r z) (center u) (corner t) := by
  have band := d.band P r
  have wmod := height_mod P r (center w)
  have qmod := height_mod P r (corner q)
  simp only [phase,d.white,if_true] at wmod qmod
  have hw : height P r (corner s) < height P r (center w) := by unfold level at band; omega
  exact along (along p (.across d.across) hw) (.back d.target) (hw.trans d.whiteLow)

private theorem track_above {s q : Face G} {u b : Fin n} (tr : Track P r s u q b) :
    height P r (corner s) ≤ height P r (corner q) ∧
      Via (fun z => height P r (corner s) < height P r z) (center u) (center b) := by
  induction tr with
  | start _ h => exact ⟨le_rfl,h.high,.refl⟩
  | step _ d w ih =>
    have up := d.rise
    refine ⟨by omega,along (over_step P r d ih.1 ih.2) (.out w.onFace) ?_⟩
    have := w.high; omega

/-- Integer terminal ports forget their white vertex when comparing high
components. Fractional terminal ports retain the vertex itself. -/
def peakSite : EndPort G → Site G
  | .integer q _ => corner q
  | .fractional w => center w

theorem landing_above {q u e} (land : Lands P r q u e) :
    Via (fun z => height P r (corner q) < height P r z) (center u) (peakSite e) := by
  cases land with
  | integer tr d _ => exact over_step P r d (track_above P r tr).1 (track_above P r tr).2
  | blackEnd tr _ => exact (track_above P r tr).2
  | whiteEnd tr adj peak =>
    have h := track_above P r tr
    exact along h.2 (.across adj) ((lt_of_le_of_lt h.1 (tr.wedge P r).high).trans (peak.2 _ (G.symmetric _ _ adj)))

theorem distinct_landings {q u v e f} (wu : HighWedge P r q u) (wv : HighWedge P r q v)
    (uv : u ≠ v) (a : Lands P r q u e) (b : Lands P r q v f) : peakSite e ≠ peakSite f := by
  intro eq
  have p := landing_above P r a
  rw [eq] at p
  have t := via_symm (landing_above P r b)
  exact integer_split P r wu wv uv ⟨p.1,p.2.trans t.2⟩

#print axioms integer_split
#print axioms distinct_landings
end HeZhang.FacialMap.Sphere.Branch222
