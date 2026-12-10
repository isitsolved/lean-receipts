import HeZhangSphere.Takeover330CompleteSaddleMass

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600 Branch222
open scoped Classical BigOperators Matrix

variable {n : ℕ} {G : Map n}

/-- Restrict a flat cut to one vertex value. Its mod-two boundary is
still a circulation, because all crossing edges at a vertex use the
same value of the potential there. -/
theorem flat_boundary_level_shore (s : Face G → Bool) (f : Fin n → ℚ) (k : ℚ)
    (flat : ∀ e, BondEdge s e → f (src G e) = f (dst G e)) (r : Face G) :
    ∃ u : Face G → Bool, u r = false ∧
      ∀ e, BondEdge u e ↔ BondEdge s e ∧ f (src G e) = k := by
  classical
  let A := incidence (K := ZMod 2) (src G) (dst G)
  let B := incidence (K := ZMod 2) (left G) (right G)
  let p (q : Face G) : ZMod 2 := if s q then 1 else 0
  let w (e : Edge G) := B.mulVecLin p e
  have edgeValue (e : Edge G) : w e = if BondEdge s e then 1 else 0 := by
    rw [show w e = p (left G e) - p (right G e) from incidence_apply _ _ _ _]
    cases l : s (left G e) <;> cases rr : s (right G e) <;> simp [BondEdge,p,l,rr]
  have closed : Aᵀ.mulVecLin w = 0 :=
    LinearMap.mem_ker.mp ((dual_exactness (K := ZMod 2) G).le (LinearMap.mem_range_self _ p))
  let z (e : Edge G) := if f (src G e) = k then w e else 0
  have flow : z ∈ LinearMap.ker Aᵀ.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext v
    have localValue (e : Edge G) : A e v * z e = if f v = k then A e v * w e else 0 := by
      by_cases cut : BondEdge s e
      · by_cases src : src G e = v
        · simp [z,src]
        by_cases dst : dst G e = v
        · simp [z,flat e cut,dst]
        · simp [A,incidence,src,dst]
      · have off : w e = 0 := by simp [edgeValue,cut]
        simp [z,off]
    have endValue := congrFun closed v
    change (∑ e : Edge G, A e v * w e) = 0 at endValue
    change (∑ e : Edge G, A e v * z e) = 0
    simp_rw [localValue]
    by_cases eq : f v = k <;> simp [eq,endValue]
  obtain ⟨L,hL⟩ := (dual_exactness (K := ZMod 2) G).ge flow
  let u (q : Face G) := decide (L q ≠ L r)
  refine ⟨u,by simp [u],?_⟩
  intro e
  have jump : L (left G e) - L (right G e) = z e := by
    simpa only [incidence_apply] using congrFun hL e
  have eqIff : u (left G e) = u (right G e) ↔ L (left G e) = L (right G e) := by
    exact (by decide : ∀ a b c : ZMod 2, decide (a ≠ c) = decide (b ≠ c) ↔ a = b) _ _ _
  refine (not_congr eqIff).trans ?_
  have nonzero : (¬ L (left G e) = L (right G e)) ↔ z e ≠ 0 :=
    ⟨fun h zero => h (sub_eq_zero.mp (jump.trans zero)),
      fun h eq => h (jump.symm.trans (sub_eq_zero.mpr eq))⟩
  rw [nonzero]
  by_cases eq : f (src G e) = k <;> simp [z,eq,edgeValue]

variable {P : Bipartition G} {r t : Face G} {A B : List (List (Fin n))}

/-- A parity cut isolates the narrow wedge. At every strict old B
centroid all incident corners have the saddle's parity. At the narrow
wedge black centroid only the saddle has that parity. -/
theorem IntegerPeakPair.saddle_flank_labels (peaks : IntegerPeakPair P r t A B)
    {b : Fin n} (wedge : HighWedge P r t b)
    (bA : Via (fun z => height P r (corner t) < height P r z) (center b) (corner peaks.aPeak)) :
    ∃ (x y : Fin n) (bx : x ∈ G.neighbors b) (by' : y ∈ G.neighbors b) (L : Face G → ZMod 2),
      Touch t.val b x ∧ Touch t.val b y ∧ x ≠ y ∧
      L (left G (undirected (dartOf G bx))) ≠ L (right G (undirected (dartOf G bx))) ∧
      (∀ e : Edge G, e ≠ undirected (dartOf G bx) → e ≠ undirected (dartOf G by') →
        (height P r (corner t) ≤ height P r (center (src G e)) ∨
          height P r (corner t) ≤ height P r (center (dst G e))) →
        L (left G e) = L (right G e)) ∧
      (∀ q, b ∈ q.val → q ≠ t → L q ≠ L t) ∧
      (∀ v, Via (fun z => height P r (corner t) < height P r z)
        (center v) (corner peaks.bPeak) → ∀ q, v ∈ q.val → L q = L t) := by
  classical
  let H := height P r (corner t)
  let Low (v : Fin n) := height P r (center v) < H
  let D (z : Site G) := H < height P r z
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp t.property) wedge.onFace
  have bx := touch_adj (List.mem_toFinset.mp t.property) tx
  have by' := touch_adj (List.mem_toFinset.mp t.property) ty
  let e := undirected (dartOf G bx)
  let f := undirected (dartOf G by')
  have lowFace {q : Face G} (hq : height P r (corner q) < H) {v : Fin n} (vq : v ∈ q.val) : Low v := by
    have modQ := height_mod P r (corner q)
    have modT := height_mod P r (corner t)
    have rad := height_of_radius P r vq
    simp [phase] at modQ modT
    cases col : P.part v <;> simp [phase,col] at rad <;> unfold Low H at * <;> omega
  have path := center_projection (spoke_low_connected P r (wedge.low _ tx) (wedge.low _ ty))
    (fun _ h _ inc => lowFace h inc)
  obtain ⟨L,jump,safe⟩ := flank_potential (D := Low) bx by' xy (not_lt_of_gt wedge.high) path
  change L (left G e) ≠ L (right G e) at jump
  change ∀ a : Edge G, a ≠ e → a ≠ f → (¬Low (src G a) ∨ ¬Low (dst G a)) →
    L (left G a) = L (right G a) at safe
  have flank {v} (bv : v ∈ G.neighbors b) (h : Touch t.val b v) :
      t ∈ sides (undirected (dartOf G bv)) := by
    rw [dart_sides]
    rcases h with m|m
    · simp [(faceOf_eq G (d := dartOf G bv)).mpr m]
    · simp [(faceOf_eq G (d := reverseDart G (dartOf G bv))).mpr m]
  have te : t ∈ sides e := flank bx tx
  have tf : t ∈ sides f := flank by' ty
  have equalSides {a : Edge G} (same : L (left G a) = L (right G a)) {u v : Face G}
      (hu : u ∈ sides a) (hv : v ∈ sides a) : L u = L v := by
    simp only [sides,Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | rfl | exact same | exact same.symm
  have highAt {v : Fin n} {a : Edge G} (high : D (center v)) (hit : atVertex v a) :
      ¬Low (src G a) ∨ ¬Low (dst G a) :=
    hit.elim (fun eq => .inl (eq ▸ not_lt_of_gt high)) (fun eq => .inr (eq ▸ not_lt_of_gt high))
  have near {v : Fin n} {q u : Face G} (high : D (center v)) (vq : v ∈ q.val) (vu : v ∈ u.val)
      (qt : q ≠ t) (ut : u ≠ t) : L q = L u := by
    by_cases eq : q = u
    · exact congrArg L eq
    obtain ⟨a,va,sideEq⟩ := incident_dual_edge vq vu eq
    have nt : t ∉ sides a := by simp [sideEq,Ne.symm qt,Ne.symm ut]
    exact equalSides (safe a (fun eq => nt (eq ▸ te)) (fun eq => nt (eq ▸ tf)) (highAt high va))
      (by simp [sideEq]) (by simp [sideEq])
  have other : ∃ a, a ∈ sides e ∧ a ≠ t ∧ b ∈ a.val ∧ L a ≠ L t := by
    have be : atVertex b e := (dart_incident (dartOf G bx)).1
    have on (q : Face G) (hq : q ∈ sides e) : b ∈ q.val :=
      be.elim (fun eq => eq ▸ (side_contains hq).1) (fun eq => eq ▸ (side_contains hq).2)
    rcases Finset.mem_insert.mp te with eq|eq
    · exact ⟨right G e,by simp [sides],fun same => jump (by rw [←eq,←same]),
        on _ (by simp [sides]),fun same => jump (eq ▸ same.symm)⟩
    · have eq' := Finset.mem_singleton.mp eq
      exact ⟨left G e,by simp [sides],fun same => jump (by rw [←eq',←same]),
        on _ (by simp [sides]),fun same => jump (eq' ▸ same)⟩
  refine ⟨x,y,bx,by',L,tx,ty,xy,jump,?_,?_,?_⟩
  · intro a ne nf high
    exact safe a ne nf (high.imp not_lt_of_ge not_lt_of_ge)
  · obtain ⟨q,_,qt,bq,diff⟩ := other
    exact fun u bu ut same => diff ((near wedge.high bu bq ut qt).symm.trans same)
  have clearRim {v : Fin n} (vt : v ∈ t.val) (hi : D (center v)) (vb : v ≠ b) :
      ∀ q, v ∈ q.val → L q = L t := by
    intro q vq
    by_cases qt : q = t
    · exact congrArg L qt
    obtain ⟨a,va,sideEq⟩ := incident_dual_edge vq vt qt
    have avoid {z} (bz : z ∈ G.neighbors b) (zLow : Low z) :
        ¬ atVertex v (undirected (dartOf G bz)) := by
      have vz : v ≠ z := fun eq => (not_lt_of_gt hi) (eq ▸ zLow)
      unfold atVertex src dst
      rw [edge_pair]
      unfold edge
      split <;> simp [dartOf,vb,vz,Ne.symm vb,Ne.symm vz]
    exact equalSides (safe a (fun eq => avoid bx (wedge.low _ tx) ((show a = undirected (dartOf G bx) from eq) ▸ va))
      (fun eq => avoid by' (wedge.low _ ty) ((show a = undirected (dartOf G by') from eq) ▸ va)) (highAt hi va))
      (by simp [sideEq]) (by simp [sideEq])
  obtain ⟨v,vt,vB⟩ := peaks.bRim
  have vb : v ≠ b := fun eq => peaks.separate ⟨(via_symm bA).1,(via_symm bA).2.trans (eq ▸ vB.2)⟩
  let label : Site G → Prop
    | center u => ∀ q : Face G, u ∈ q.val → L q = L t
    | corner q => L q = L t
  have belongs {z : Site G} (walk : Relation.ReflTransGen
      (fun u v => Spoke u v ∧ D u ∧ D v) (center v) z) : label z := by
    induction walk with
    | refl => exact clearRim vt vB.1 vb
    | @tail u z _ step ih =>
      obtain ⟨arc,uu,zz⟩ := step
      cases arc with
      | out pin =>
        intro q h
        by_cases eq : q = t
        · simp [eq]
        exact (near zz h pin eq (fun eq => (Nat.lt_irrefl _) (eq ▸ uu))).trans ih
      | back pin => exact ih _ pin
      | across adj =>
        obtain ⟨g,q,gq,ug,zg,uq,zq⟩ := edge_faces adj
        intro a za
        by_cases atT : a = t
        · simp [atT]
        by_cases gt : g = t
        · exact (near zz za zq atT (fun eq => gq (gt.trans eq.symm))).trans (ih q uq)
        · exact (near zz za zg atT gt).trans (ih g ug)
  exact fun z zB => belongs (vB.2.trans (via_symm zB).2)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.flat_boundary_level_shore
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.saddle_flank_labels
