import HeZhangSphere.Branch600Morse
import HeZhangSphere.Rhombus

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Black high center between two low whites, the narrow rising sector. -/
structure HighWedge (q : Face G) (b : Fin n) : Prop where
  black : P.part b = false
  onFace : b ∈ q.val
  high : height P r (corner q) < height P r (center b)
  low : ∀ w, Touch q.val b w → height P r (center w) < height P r (corner q)

def CenterPeak (v : Fin n) : Prop :=
  (∀ q : Face G, v ∈ q.val → height P r (corner q) < height P r (center v)) ∧
  ∀ w ∈ G.neighbors v, height P r (center w) < height P r (center v)

structure Inward (q p : Face G) (b w : Fin n) : Prop where
  start : HighWedge P r q b
  across : w ∈ G.neighbors b
  white : P.part w = true
  target : w ∈ p.val
  rise : height P r (corner p) = height P r (corner q) + 6
  blackLegs : ∀ x ∈ G.neighbors b, x ≠ w → level P r b = level P r x + 1
  whiteLegs : ∀ x ∈ G.neighbors w, x ≠ b → level P r x = level P r w
  flat : level P r b = level P r w
  whiteLow : height P r (center w) < height P r (corner p)
  flankLow : ∀ x, Touch p.val w x → height P r (center x) < height P r (corner p)

/-- All three corners at the first black center have the old corner height. -/
theorem wedge_corners {q b} (h : HighWedge P r q b)
    {f : Face G} (bf : b ∈ f.val) : height P r (corner f) = height P r (corner q) := by
  obtain ⟨w,tw,tf⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
    (List.mem_toFinset.mp f.property) h.onFace bf
  have adj := touch_adj (List.mem_toFinset.mp q.property) tw
  have white : P.part w = true := by simp [P.cross _ _ adj,h.black]
  have r₁ := height_of_radius P r h.onFace
  have r₂ := height_of_radius P r bf
  have r₃ := height_of_radius P r (q := f) (touch_ends tf).2
  have r₄ := height_of_radius P r (q := q) (touch_ends tw).2
  have lo := h.low _ tw
  have hi := h.high
  simp [phase,h.black,white] at r₁ r₂ r₃ r₄
  omega

/-- From a narrow rising sector the real mesh either reaches a strict
fractional peak or supplies both pairs of legs for an inward rhombus. -/
theorem first_step {q b} (h : HighWedge P r q b) :
    CenterPeak P r b ∨ ∃ w ∈ G.neighbors b, CenterPeak P r w ∨
      ∃ p, Inward P r q p b w := by
  classical
  obtain ⟨S⟩ := link_exists (G := G) b
  obtain ⟨i,rfl⟩ := S.corners q h.onFace
  let q := S.face i
  let w := S.nbr i
  have white : P.part w = true := by simp [w,P.cross _ _ (S.adjacent i),h.black]
  have hi := h.high
  have bh : height P r (center b) = height P r (corner q)+2 := by
    have rad := height_of_radius P r h.onFace
    simp [phase,h.black] at rad
    change height P r (corner q) < _ at hi
    change _ = height P r (corner q) + 2 ∨ height P r (center b)+4 = height P r (corner q) at rad
    omega
  have lowOther {x} (adj : x ∈ G.neighbors b) (xw : x ≠ w) :
      height P r (center x)+2 = height P r (corner q) := by
    obtain ⟨j,rfl⟩ := S.neighbors _ adj
    have ne : i ≠ j := fun eq => xw (congrArg S.nbr eq.symm)
    have touch := (S.touches _ _).mpr ne
    have lo := h.low _ touch
    have rad := height_of_radius P r (q := q) (touch_ends touch).2
    have wx : P.part (S.nbr j) = true := by simp [P.cross _ _ adj,h.black]
    simp [phase,wx] at rad
    change _ < height P r (corner q) at lo
    omega
  have gap := centroid_gap r (S.adjacent i) h.black
  change height P r (center w) = _ ∨ _ = height P r (center w) + 4 at gap
  rcases gap with wh|down
  swap
  · refine Or.inl ⟨fun f bf => ?_,fun x adj => ?_⟩
    · rw [wedge_corners P r h bf]
      exact hi
    · by_cases eq : x = w
      · subst x; omega
      · have := lowOther adj eq; omega
  obtain ⟨T⟩ := link_exists (G := G) w
  have bw := G.symmetric _ _ (S.adjacent i)
  obtain ⟨k,bk⟩ := T.neighbors b bw
  let p := T.face k
  have outside : ¬Touch p.val w b := by rw [←bk]; exact fun t => ((T.touches k k).mp t) rfl
  have shared {j} (jk : j ≠ k) : height P r (corner (T.face j)) = height P r (corner q) :=
    wedge_corners P r h (bk ▸ (touch_ends ((T.touches j k).mpr jk)).2)
  have side {x} (adj : x ∈ G.neighbors w) : height P r (center x) = height P r (corner q) + 2 := by
    obtain ⟨j,rfl⟩ := T.neighbors _ adj
    obtain ⟨l,lk,lj⟩ := (by decide : ∀ j k : Fin 3, ∃ l : Fin 3, l ≠ k ∧ l ≠ j) j k
    have hx := height_of_radius P r (q := T.face l) (touch_ends ((T.touches l j).mpr lj)).2
    have black : P.part (T.nbr j) = false := by simp [P.cross _ _ adj,white]
    have g := centroid_gap r (G.symmetric _ _ adj) black
    simp only [phase,black,Bool.false_eq_true,if_false,shared lk] at hx
    omega
  have pr := height_of_radius P r (T.incident k)
  simp [phase,white] at pr
  change height P r (center w) = height P r (corner p)+4 ∨ height P r (center w)+2 = height P r (corner p) at pr
  refine Or.inr ⟨w,S.adjacent i,?_⟩
  rcases pr with lp|hp
  · refine Or.inl ⟨fun f wf => ?_,fun x adj => by have := side adj; omega⟩
    obtain ⟨j,rfl⟩ := T.corners _ wf
    by_cases eq : j = k
    · subst j; change height P r (corner p) < _; omega
    · rw [shared eq]; omega
  · have mod := height_mod P r (corner q)
    simp only [phase] at mod
    refine Or.inr ⟨p,h,S.adjacent i,white,T.incident k,by change _ = height P r (corner q) + 6; omega,?_,?_,?_,by omega,?_⟩
    · intro x adj ne
      have lo := lowOther adj ne
      unfold level; omega
    · intro x adj _
      have eq := side adj
      unfold level; omega
    · unfold level; omega
    · intro x t
      have := side (touch_adj (List.mem_toFinset.mp p.property) t)
      omega

noncomputable def highs (q : Face G) (w : Bool) : List (Fin n) :=
  q.val.filter (fun x => (P.part x == w) && decide (height P r (corner q) < height P r (center x)))

theorem high_mem {q : Face G} {w x} : x ∈ highs P r q w ↔
    x ∈ q.val ∧ P.part x = w ∧ height P r (corner q) < height P r (center x) := by
  simp [highs,and_assoc]

theorem radial_ne {q : Face G} {x} (xq : x ∈ q.val) :
    height P r (center x) ≠ height P r (corner q) := by
  have rad := height_of_radius P r xq
  cases h : P.part x <;> simp [phase,h] at rad <;> omega

private theorem high_low (q : Face G) (w : Bool) :
    (highs P r q w).length + (lows P r q w).length =
      (q.val.filter (fun x => P.part x == w)).length := by
  let color := fun x => P.part x == w
  let lo := fun x => below P r q x
  let xs := q.val.filter color
  have s := (List.filter_append_perm lo xs).length_eq
  simp only [List.length_append] at s
  have low : xs.filter lo = lows P r q w := by simp [xs,lo,color,lows,List.filter_filter,Bool.and_comm]
  have hi : xs.filter (fun x => !lo x) = highs P r q w := by
    simp only [xs,List.filter_filter,highs,color,lo,below]
    apply List.filter_congr
    intro x hx
    have h := radial_ne P r hx
    by_cases l : height P r (center x) < height P r (corner q)
    · have u := Nat.not_lt.mpr l.le
      simp [l,u]
    · have u : height P r (corner q) < height P r (center x) := by omega
      simp [l,u]
  rw [low,hi] at s
  exact (Nat.add_comm ..).trans s

theorem caps (q : Face G) :
    (highs P r q true).length + (lows P r q true).length =
    (highs P r q false).length + (lows P r q false).length ∧
    (highs P r q false).length + (lows P r q false).length ≤ 3 := by
  have a := high_low P r q true
  have b := high_low P r q false
  have c := face_whites P q
  have total := (List.filter_append_perm P.part q.val).length_eq
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  simp only [List.length_append] at total
  simp at a b
  change _ = (q.val.filter P.part).length at a
  omega

private theorem two_ports {q : Face G} {x} (xq : x ∈ q.val) :
    ∃ y z, ∀ w, Touch q.val x w → w = y ∨ w = z := by
  obtain ⟨S⟩ := link_exists (G := G) x
  obtain ⟨i,rfl⟩ := S.corners _ xq
  obtain ⟨j,k,rest⟩ := (by decide : ∀ i : Fin 3, ∃ j k : Fin 3, ∀ t, i ≠ t → t = j ∨ t = k) i
  refine ⟨S.nbr j,S.nbr k,?_⟩
  intro w t
  obtain ⟨l,rfl⟩ := S.neighbors _ (touch_adj (List.mem_toFinset.mp (S.face i).property) t)
  exact (rest _ ((S.touches _ _).mp t)).imp (congrArg _) (congrArg _)

theorem saddle_high_wedge {q : Face G} (s : 2 ≤ arity P r q) : ∃ b, HighWedge P r q b := by
  have cap := caps P r q
  unfold arity at s
  have few : (highs P r q true).length ≤ 1 := by omega
  have mk {b} (mem : b ∈ highs P r q false)
      (none : ∀ w ∈ highs P r q true, ¬Touch q.val b w) : HighWedge P r q b := by
    obtain ⟨bq,black,high⟩ := (high_mem P r).mp mem
    refine ⟨black,bq,high,?_⟩
    intro w t
    have wq := (touch_ends t).2
    have white : P.part w = true := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),black]
    have ne := radial_ne P r wq
    by_contra! up
    exact none w ((high_mem P r).mpr ⟨wq,white,by omega⟩) t
  by_cases emp : (highs P r q true).length = 0
  · obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos (show 0 < (highs P r q false).length by omega)
    exact ⟨b,mk hb (by simp [List.length_eq_zero_iff.mp emp])⟩
  obtain ⟨w,one⟩ := List.length_eq_one_iff.mp (show (highs P r q true).length = 1 by omega)
  have wm := (high_mem P r).mp (show w ∈ highs P r q true by simp [one])
  obtain ⟨i,j,ports⟩ := two_ports wm.1
  by_contra no
  have small := packing_length (highs P r q false) [i,j]
    ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _) (by
      intro b hb
      by_contra miss
      apply no
      refine ⟨b,mk hb ?_⟩
      intro z hz t
      have eq : z = w := by simpa [one] using hz
      subst z
      exact miss (by simpa using ports _ t.symm))
  simp at small
  omega

theorem Inward.continues {q p b w} (a : Inward P r q p b w) :
    arity P r p = 0 ∨ ∃ u, HighWedge P r p u := by
  have pm := List.mem_toFinset.mp p.property
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors pm a.target
  have bx : P.part x = false := by simp [P.cross _ _ (touch_adj pm tx),a.white]
  have by' : P.part y = false := by simp [P.cross _ _ (touch_adj pm ty),a.white]
  have lx := a.flankLow _ tx
  have ly := a.flankLow _ ty
  have xm : x ∈ lows P r p false := by simp [lows,below,(touch_ends tx).2,bx,lx]
  have ym : y ∈ lows P r p false := by simp [lows,below,(touch_ends ty).2,by',ly]
  have cap := caps P r p
  have two := packing_length [x,y] (lows P r p false) (by simp [xy]) (by simp [xm,ym])
  simp only [List.length_cons,List.length_nil] at two
  have atMost : (highs P r p false).length ≤ 1 := by omega
  by_cases zero : arity P r p = 0
  · exact Or.inl zero
  have pos : 0 < (highs P r p false).length := by unfold arity at zero; omega
  have empty : (highs P r p true).length = 0 := by unfold arity at zero; omega
  obtain ⟨u,hu⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨up,bu,high⟩ := (high_mem P r).mp hu
  refine Or.inr ⟨u,bu,up,high,?_⟩
  intro t ut
  have w' : P.part t = true := by simp [P.cross _ _ (touch_adj pm ut),bu]
  have tp := (touch_ends ut).2
  have ne := radial_ne P r tp
  by_contra! h
  have := (high_mem P r (q := p)).mpr ⟨tp,w',by omega⟩
  simp [List.length_eq_zero_iff.mp empty] at this

theorem Inward.same_color (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {q p b w} (a : Inward P r q p b w) :
    c q = c p := by
  obtain ⟨S⟩ := link_exists (G := G) b
  obtain ⟨i,qi⟩ := S.corners q a.start.onFace
  obtain ⟨j,wj⟩ := S.neighbors w a.across
  have wh := height_of_radius P r a.target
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
  have wp {t} (ti : t ≠ i) : w ∈ (S.face t).val := wj ▸ (touch_ends ((S.touches t i).mpr ti)).2
  have d {l k} (ne : l ≠ k) : c (S.face l) ≠ c (S.face k) :=
    fun e => ne (S.faces (around_distinct G c proper (S.incident l) (S.incident k) e))
  have pd {t} (ti : t ≠ i) : c p ≠ c (S.face t) := by
    intro eq
    have ep := around_distinct G c proper a.target (wp ti) eq
    have h := wedge_corners P r a.start (S.incident t)
    rw [←ep] at h
    omega
  rw [←qi]
  exact (by decide : ∀ a b u v : ZMod 3, a ≠ u → a ≠ v → b ≠ u → b ≠ v → u ≠ v → a = b)
    _ _ _ _ (d ui.symm) (d vi.symm) (pd ui) (pd vi) (d uv)

inductive Strand : Face G → Site G → Prop where
  | peak {q} : arity P r q = 0 → Strand q (corner q)
  | blackEnd {q b} : HighWedge P r q b → CenterPeak P r b → Strand q (center b)
  | whiteEnd {q b w} : HighWedge P r q b → w ∈ G.neighbors b → CenterPeak P r w → Strand q (center w)
  | extend {q p b w t} : Inward P r q p b w → Strand p t → Strand q t

theorem wedge_strand {q b} (wedge : HighWedge P r q b) : ∃ t, Strand P r q t := by
  classical
  let H := Finset.univ.sup (fun p : Face G => height P r (corner p))
  have bounded (p : Face G) : height P r (corner p) ≤ H := Finset.le_sup (f := fun p : Face G => height P r (corner p)) (Finset.mem_univ p)
  generalize eq : H - height P r (corner q) = k
  induction k using Nat.strong_induction_on generalizing q b with
  | h k ih =>
    rcases first_step P r wedge with stop | ⟨w,adj,stop | ⟨p,a⟩⟩
    · exact ⟨_,.blackEnd wedge stop⟩
    · exact ⟨_,.whiteEnd wedge adj stop⟩
    rcases a.continues P r with peak|⟨u,next⟩
    · exact ⟨_,.extend a (.peak peak)⟩
    have up := a.rise
    have bound := bounded p
    obtain ⟨t,path⟩ := ih _ (show H - height P r (corner p) < k by omega) next rfl
    exact ⟨t,.extend a path⟩

theorem saddle_strand {q} (s : 2 ≤ arity P r q) : ∃ t, Strand P r q t := by
  obtain ⟨u,w⟩ := saddle_high_wedge P r s
  exact wedge_strand P r w

theorem Strand.endpoint {q t} (path : Strand P r q t) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) :
    match t with
    | corner p => c p = c q ∧ arity P r p = 0
    | center w => CenterPeak P r w := by
  induction path with
  | peak h => exact ⟨rfl,h⟩
  | blackEnd _ h => exact h
  | whiteEnd _ _ h => exact h
  | @extend q p b w t a path ih =>
    cases t with
    | center => exact ih
    | corner => exact ⟨ih.1.trans (a.same_color P r c proper).symm,ih.2⟩

end HeZhang.FacialMap.Sphere.Branch600

#print axioms HeZhang.FacialMap.Sphere.Branch600.saddle_strand
#print axioms HeZhang.FacialMap.Sphere.Branch600.Strand.endpoint
