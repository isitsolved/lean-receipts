import HeZhangSphere.Branch600Peaks
import HeZhangSphere.Branch222Splice

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

def inwardPotential (f : Fin n → ℚ) (b w x : Fin n) :=
  f x - (if x = b then 1 else 0) - (if x = w then 1 else 0)

private theorem undo (f : Fin n → ℚ) (b w : Fin n) :
    rhombusPotential (inwardPotential f b w) b w = f := by
  funext x
  simp only [rhombusPotential,inwardPotential]
  ring

theorem inward_load (f : Fin n → ℚ) {b w} (black : P.part b = false)
    (white : P.part w = true) (e : Edge G) :
    load P (inwardPotential f b w) e =
      load P f e - (if atVertex b e then 1 else 0) + (if atVertex w e then 1 else 0) := by
  have h := rhombus_load P (inwardPotential f b w) black white e
  rw [undo] at h
  linarith

private theorem at_load {v : Fin n} {e : Edge G} (h : atVertex v e) :
    ∃ x ∈ G.neighbors v, atVertex x e ∧ ∀ f : Fin n → ℚ,
      load P f e = if P.part v then f x - f v else f v - f x := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  rcases h with h|h
  · exact h ▸ ⟨dst G e,adj,Or.inr rfl,fun _ => rfl⟩
  · subst v
    refine ⟨src G e,G.symmetric _ _ adj,Or.inl rfl,?_⟩
    intro f
    have cross := P.cross _ _ adj
    unfold load
    cases co : P.part (src G e) <;> simp [cross,co]

noncomputable def initial (x : Fin n) : ℚ := level P r x
noncomputable def supp (f : Fin n → ℚ) := Finset.univ.filter (fun e : Edge G => 0 < load P f e)
def Binary (f : Fin n → ℚ) := ∀ e : Edge G, load P f e = 0 ∨ load P f e = 1

/-- The unit rise locates both modified centroids in the same integer band. -/
theorem Inward.band {q p b w} (a : Inward P r q p b w) :
    level P r b = height P r (corner q)/6 ∧ level P r w = height P r (corner q)/6 ∧
    height P r (corner p)/6 = height P r (corner q)/6 + 1 := by
  have hm := height_mod P r (corner q)
  have hb := height_of_radius P r a.start.onFace
  have hh := a.start.high
  have white := a.flat
  have up := a.rise
  simp [phase,a.start.black] at hm hb
  unfold level at *
  omega

/-- A suffix already pushed in higher bands cannot change either pair
of spokes at this step. Each move removes two old edges and adds two. -/
theorem Inward.splice {q p b w} (a : Inward P r q p b w) (f : Fin n → ℚ) (bin : Binary P f)
    (below : ∀ x, level P r x < height P r (corner p)/6 → f x = initial P r x) :
    Binary P (inwardPotential f b w) ∧ (supp P (inwardPotential f b w)).card = (supp P f).card := by
  have band := a.band P r
  have fb := below b (by omega)
  have fw := below w (by omega)
  have oldB {e : Edge G} (be : atVertex b e) (we : ¬atVertex w e) : load P f e = 1 := by
    obtain ⟨x,bx,xe,val⟩ := at_load P be
    have xw : x ≠ w := fun h => we (h ▸ xe)
    have lx := a.blackLegs x bx xw
    rw [val,a.start.black,below x (by omega),fb]
    simp [initial,lx]
  have oldW {e : Edge G} (we : atVertex w e) (be : ¬atVertex b e) : load P f e = 0 := by
    obtain ⟨x,wx,xe,val⟩ := at_load P we
    have xb : x ≠ b := fun h => be (h ▸ xe)
    have lx := a.whiteLegs x wx xb
    rw [val,a.white,below x (by omega),fw]
    simp [initial,lx]
  have newB {e : Edge G} (be : atVertex b e) (we : ¬atVertex w e) :
      load P (inwardPotential f b w) e = 0 := by simp [inward_load P f a.start.black a.white,be,we,oldB be we]
  have newW {e : Edge G} (we : atVertex w e) (be : ¬atVertex b e) :
      load P (inwardPotential f b w) e = 1 := by simp [inward_load P f a.start.black a.white,be,we,oldW we be]
  constructor
  · intro e
    by_cases be : atVertex b e <;> by_cases we : atVertex w e
    · simpa [inward_load P f a.start.black a.white,be,we] using bin e
    · exact Or.inl (newB be we)
    · exact Or.inr (newW we be)
    · simpa [inward_load P f a.start.black a.white,be,we] using bin e
  · have h := rhombus_card P (inwardPotential f b w) a.across a.start.black a.white
      (fun _ => newB) (fun _ => newW)
    rw [undo] at h
    exact h.symm

noncomputable def signedValue (f : Fin n → ℚ) (x : Fin n) := if P.part x then -(f x) else f x
noncomputable def occupancyQ (f : Fin n → ℚ) (g : Face G) := (g.val.map (signedValue P f)).sum

theorem Inward.tips {q p b w} (a : Inward P r q p b w) (g : Face G) :
    (b ∈ g.val ∧ w ∉ g.val ↔ g = q) ∧ (w ∈ g.val ∧ b ∉ g.val ↔ g = p) := by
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
  obtain ⟨u,v,uv,ui,vi,exh⟩ := (by decide : ∀ i : Fin 3, ∃ u v : Fin 3,
    u ≠ v ∧ u ≠ i ∧ v ≠ i ∧ ∀ j, j = i ∨ j = u ∨ j = v) i
  have wp {t} (ti : t ≠ i) : w ∈ (S.face t).val := wj ▸ (touch_ends ((S.touches _ _).mpr ti)).2
  have bp : b ∉ p.val := fun h => by have := wedge_corners P r a.start h; omega
  have diff (u) : p ≠ S.face u := fun e => bp (e ▸ S.incident u)
  have around {t : Face G} (wt : w ∈ t.val) := triangle_faces a.target (wp ui) (wp vi)
    (diff u) (diff v) (fun h => uv (S.faces h)) wt
  have wq : w ∉ q.val := by
    intro mem
    rcases around mem with h|h|h
    · rw [h] at rise; omega
    · exact ui (S.faces (h.symm.trans qi.symm))
    · exact vi (S.faces (h.symm.trans qi.symm))
  constructor
  · constructor
    · rintro ⟨bg,wg⟩
      obtain ⟨j,rfl⟩ := S.corners _ bg
      rcases exh j with rfl|rfl|rfl
      · exact qi
      · exact False.elim (wg (wp ui))
      · exact False.elim (wg (wp vi))
    · rintro rfl; exact ⟨a.start.onFace,wq⟩
  · constructor
    · rintro ⟨wg,bg⟩
      rcases around wg with eq|eq|eq
      · exact eq
      · exact False.elim (bg (eq ▸ S.incident u))
      · exact False.elim (bg (eq ▸ S.incident v))
    · rintro rfl; exact ⟨a.target,bp⟩

theorem Inward.transfers {q p b w} (a : Inward P r q p b w) (f : Fin n → ℚ) (g : Face G) :
    occupancyQ P (inwardPotential f b w) g = occupancyQ P f g +
      (if g = p then 1 else 0) - (if g = q then 1 else 0) := by
  classical
  have per (x : Fin n) : signedValue P (inwardPotential f b w) x =
      signedValue P f x + (if x = w then 1 else 0) - (if x = b then 1 else 0) := by
    have ne : b ≠ w := unequal G (dartOf G a.across)
    by_cases xb : x = b <;> by_cases xw : x = w <;> cases co : P.part x <;>
      simp_all [signedValue,inwardPotential,a.start.black,a.white] <;> ring
  have sum (xs : List (Fin n)) (nd : xs.Nodup) :
      (xs.map (signedValue P (inwardPotential f b w))).sum =
      (xs.map (signedValue P f)).sum + (if w ∈ xs then 1 else 0) - (if b ∈ xs then 1 else 0) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons,List.sum_cons,per,ih nd,List.mem_cons]
      split_ifs <;> simp_all <;> ring
  unfold occupancyQ
  rw [sum _ (G.facial _ (List.mem_toFinset.mp g.property)).1]
  obtain ⟨B,W⟩ := a.tips P r g
  simp only [←B,←W]
  split_ifs <;> simp_all <;> ring

theorem initial_occ (g : Face G) : occupancyQ P (initial P r) g = (arity P r g : ℚ) := by
  have point (x : Fin n) : signedValue P (initial P r) x = (signedLevel P r x : ℚ) := by
    cases e : P.part x <;> simp [signedValue,initial,signedLevel,e]
  have sum (xs : List (Fin n)) :
      (xs.map (signedValue P (initial P r))).sum = ((xs.map (signedLevel P r)).sum : ℤ) := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,point,Int.cast_add,ih]
  rw [occupancyQ,sum,←facial_arity]
  simp

/-- Push every rhombus from the integer endpoint down to the start.
Loads stay binary, size is preserved, and the signed face occupancy
changes at exactly the endpoint and the starting corner. -/
theorem Strand.repair {t p} (path : Strand P r t (corner p)) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (supp P f).card = (supp P (initial P r)).card ∧
      (∀ x, level P r x < height P r (corner t)/6 → f x = initial P r x) ∧
      ∀ g, occupancyQ P f g = arity P r g + (if g = p then 1 else 0) - (if g = t then 1 else 0) := by
  generalize eq : corner p = dst at path
  induction path with
  | peak z =>
    cases eq
    refine ⟨initial P r,fun e => ?_,rfl,fun _ _ => rfl,?_⟩
    · unfold initial; rw [height_load]; split_ifs <;> simp
    · intro g
      rw [initial_occ]; ring
  | blackEnd | whiteEnd => cases eq
  | @extend q u b w s a path ih =>
    obtain ⟨f,bin,size,low,occ⟩ := ih eq
    obtain ⟨newBin,newSize⟩ := a.splice P r f bin low
    refine ⟨inwardPotential f b w,newBin,newSize.trans size,?_,?_⟩
    · intro x hx
      have band := a.band P r
      have xb : x ≠ b := by intro h; subst x; omega
      have xw : x ≠ w := by intro h; subst x; omega
      simp [inwardPotential,xb,xw,low x (by omega)]
    · intro g
      rw [a.transfers P r,occ]
      ring

end HeZhang.FacialMap.Sphere.Branch600

#print axioms HeZhang.FacialMap.Sphere.Branch600.Strand.repair
