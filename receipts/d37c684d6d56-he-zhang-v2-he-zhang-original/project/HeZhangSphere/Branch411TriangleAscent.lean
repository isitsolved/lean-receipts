import HeZhangSphere.Branch411TriangleExact

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

theorem triangle_radius {q : Face G} {v : Fin n} (vq : v ∈ q.val) :
    dist P o (center v) = dist P o (corner q) + phase P (center v) ∨
    dist P o (center v) + (6 - phase P (center v)) = dist P o (corner q) := by
  have lo := triangle_inequality P o (MeshStep.radius (P := P) vq)
  have hi := triangle_inequality P o (MeshStep.radiusRev (P := P) vq)
  have hc := residue P o (center v)
  have hf := residue P o (corner q)
  cases e : P.part v <;> simp [phase,e] at * <;> omega

theorem triangle_gap {x y} (adj : y ∈ G.neighbors x) (black : P.part x = false) :
    dist P o (center y) = dist P o (center x)+2 ∨
    dist P o (center x) = dist P o (center y)+4 := by
  have white := P.cross _ _ adj
  have h₁ := triangle_inequality P o (MeshStep.across (P := P) adj)
  have h₂ := triangle_inequality P o (MeshStep.across (P := P) (G.symmetric _ _ adj))
  have r₁ := residue P o (center x)
  have r₂ := residue P o (center y)
  simp [phase,white,black] at *
  omega

/-- Black high center between two low whites, the narrow rising sector. -/
structure FaceHighWedge (q : Face G) (b : Fin n) : Prop where
  black : P.part b = false
  onFace : b ∈ q.val
  high : dist P o (corner q) < dist P o (center b)
  low : ∀ w, Touch q.val b w → dist P o (center w) < dist P o (corner q)

def FaceCenterPeak (v : Fin n) : Prop :=
  (∀ q : Face G, v ∈ q.val → dist P o (corner q) < dist P o (center v)) ∧
  ∀ w ∈ G.neighbors v, dist P o (center w) < dist P o (center v)

structure FaceInward (q p : Face G) (b w : Fin n) : Prop where
  start : FaceHighWedge P o q b
  across : w ∈ G.neighbors b
  white : P.part w = true
  target : w ∈ p.val
  rise : dist P o (corner p) = dist P o (corner q) + 6
  blackLegs : ∀ x ∈ G.neighbors b, x ≠ w → band P o b = band P o x + 1
  whiteLegs : ∀ x ∈ G.neighbors w, x ≠ b → band P o x = band P o w
  flat : band P o b = band P o w
  whiteLow : dist P o (center w) < dist P o (corner p)
  flankLow : ∀ x, Touch p.val w x → dist P o (center x) < dist P o (corner p)

/-- All three corners at the first black center have the old corner height. -/
theorem face_wedge_corners {q b} (h : FaceHighWedge P o q b)
    {f : Face G} (bf : b ∈ f.val) : dist P o (corner f) = dist P o (corner q) := by
  obtain ⟨w,tw,tf⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
    (List.mem_toFinset.mp f.property) h.onFace bf
  have adj := touch_adj (List.mem_toFinset.mp q.property) tw
  have white : P.part w = true := by simp [P.cross _ _ adj,h.black]
  have r₁ := triangle_radius P o h.onFace
  have r₂ := triangle_radius P o bf
  have r₃ := triangle_radius P o (q := f) (Fold.touch_ends tf).2
  have r₄ := triangle_radius P o (q := q) (Fold.touch_ends tw).2
  have lo := h.low _ tw
  have hi := h.high
  simp [phase,h.black,white] at r₁ r₂ r₃ r₄
  omega

/-- From a narrow rising sector the real mesh either reaches a strict
fractional peak or supplies both pairs of legs for an inward rhombus. -/
theorem face_first_inward {q b} (h : FaceHighWedge P o q b) :
    FaceCenterPeak P o b ∨ ∃ w ∈ G.neighbors b, FaceCenterPeak P o w ∨
      ∃ p, FaceInward P o q p b w := by
  classical
  obtain ⟨S⟩ := link_exists (G := G) b
  obtain ⟨i,rfl⟩ := S.corners q h.onFace
  let q := S.face i
  let w := S.nbr i
  have white : P.part w = true := by simp [w,P.cross _ _ (S.adjacent i),h.black]
  have hi := h.high
  have bh : dist P o (center b) = dist P o (corner q)+2 := by
    have rad := triangle_radius P o h.onFace
    simp [phase,h.black] at rad
    change dist P o (corner q) < _ at hi
    change _ = dist P o (corner q) + 2 ∨ dist P o (center b)+4 = dist P o (corner q) at rad
    omega
  have lowOther {x} (adj : x ∈ G.neighbors b) (xw : x ≠ w) :
      dist P o (center x)+2 = dist P o (corner q) := by
    obtain ⟨j,rfl⟩ := S.neighbors _ adj
    have ne : i ≠ j := fun eq => xw (congrArg S.nbr eq.symm)
    have touch := (S.touches _ _).mpr ne
    have lo := h.low _ touch
    have rad := triangle_radius P o (q := q) (Fold.touch_ends touch).2
    have wx : P.part (S.nbr j) = true := by simp [P.cross _ _ adj,h.black]
    simp [phase,wx] at rad
    change _ < dist P o (corner q) at lo
    omega
  have gap := triangle_gap P o (S.adjacent i) h.black
  change dist P o (center w) = _ ∨ _ = dist P o (center w) + 4 at gap
  rcases gap with wh|down
  swap
  · refine Or.inl ⟨fun f bf => ?_,fun x adj => ?_⟩
    · rw [face_wedge_corners P o h bf]
      exact hi
    · by_cases eq : x = w
      · subst x; omega
      · have := lowOther adj eq; omega
  obtain ⟨T⟩ := link_exists (G := G) w
  have bw := G.symmetric _ _ (S.adjacent i)
  obtain ⟨k,bk⟩ := T.neighbors b bw
  let p := T.face k
  have outside : ¬Touch p.val w b := by rw [←bk]; exact fun t => ((T.touches k k).mp t) rfl
  have shared {j} (jk : j ≠ k) : dist P o (corner (T.face j)) = dist P o (corner q) :=
    face_wedge_corners P o h (bk ▸ (Fold.touch_ends ((T.touches j k).mpr jk)).2)
  have side {x} (adj : x ∈ G.neighbors w) : dist P o (center x) = dist P o (corner q) + 2 := by
    obtain ⟨j,rfl⟩ := T.neighbors _ adj
    obtain ⟨l,lk,lj⟩ := (by decide : ∀ j k : Fin 3, ∃ l : Fin 3, l ≠ k ∧ l ≠ j) j k
    have hx := triangle_radius P o (q := T.face l) (Fold.touch_ends ((T.touches l j).mpr lj)).2
    have black : P.part (T.nbr j) = false := by simp [P.cross _ _ adj,white]
    have g := triangle_gap P o (G.symmetric _ _ adj) black
    simp only [phase,black,Bool.false_eq_true,if_false,shared lk] at hx
    omega
  have pr := triangle_radius P o (T.incident k)
  simp [phase,white] at pr
  change dist P o (center w) = dist P o (corner p)+4 ∨ dist P o (center w)+2 = dist P o (corner p) at pr
  refine Or.inr ⟨w,S.adjacent i,?_⟩
  rcases pr with lp|hp
  · refine Or.inl ⟨fun f wf => ?_,fun x adj => by have := side adj; omega⟩
    obtain ⟨j,rfl⟩ := T.corners _ wf
    by_cases eq : j = k
    · subst j; change dist P o (corner p) < _; omega
    · rw [shared eq]; omega
  · have mod := residue P o (corner q)
    simp only [phase] at mod
    refine Or.inr ⟨p,h,S.adjacent i,white,T.incident k,by change _ = dist P o (corner q) + 6; omega,?_,?_,?_,by omega,?_⟩
    · intro x adj ne
      have lo := lowOther adj ne
      unfold band; omega
    · intro x adj _
      have eq := side adj
      unfold band; omega
    · unfold band; omega
    · intro x t
      have := side (touch_adj (List.mem_toFinset.mp p.property) t)
      omega

theorem FaceInward.same_color (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {q p b w} (a : FaceInward P o q p b w) :
    c q = c p := by
  obtain ⟨S⟩ := link_exists (G := G) b
  obtain ⟨i,qi⟩ := S.corners q a.start.onFace
  obtain ⟨j,wj⟩ := S.neighbors w a.across
  have wh := triangle_radius P o a.target
  have lo := a.whiteLow
  have rise := a.rise
  simp [phase,a.white] at wh
  have same : i = j := by
    by_contra ne
    have t := (S.touches i j).mpr ne
    rw [qi,wj] at t
    have := a.start.low _ t
    omega
  subst j
  obtain ⟨u,v,uv,ui,vi⟩ := (by decide : ∀ i : Fin 3, ∃ u v : Fin 3, u ≠ v ∧ u ≠ i ∧ v ≠ i) i
  have wp {t} (ti : t ≠ i) : w ∈ (S.face t).val := wj ▸ (Fold.touch_ends ((S.touches t i).mpr ti)).2
  have d {l k} (ne : l ≠ k) : c (S.face l) ≠ c (S.face k) :=
    fun e => ne (S.faces (around_distinct G c proper (S.incident l) (S.incident k) e))
  have pd {t} (ti : t ≠ i) : c p ≠ c (S.face t) := by
    intro eq
    have ep := around_distinct G c proper a.target (wp ti) eq
    have h := face_wedge_corners P o a.start (S.incident t)
    rw [←ep] at h
    omega
  rw [←qi]
  exact (by decide : ∀ a b u v : ZMod 3, a ≠ u → a ≠ v → b ≠ u → b ≠ v → u ≠ v → a = b)
    _ _ _ _ (d ui.symm) (d vi.symm) (pd ui) (pd vi) (d uv)


end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.face_first_inward
#print axioms HeZhang.FacialMap.Sphere.Branch411.FaceInward.same_color
