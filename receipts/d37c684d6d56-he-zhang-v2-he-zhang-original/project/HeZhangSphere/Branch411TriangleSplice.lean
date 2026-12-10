import HeZhangSphere.Branch411TriangleHigh
import HeZhangSphere.Branch600Support

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

noncomputable def trianglePotential (v : Fin n) : ℚ := triangleLevel P o v

theorem FaceInward.band {q p b w} (a : FaceInward P o q p b w) :
    TriangleRoot.band P o b = dist P o (corner q)/6 ∧ TriangleRoot.band P o w = dist P o (corner q)/6 ∧
    dist P o (corner p)/6 = dist P o (corner q)/6+1 := by
  have mod := residue P o (corner q)
  have hb := triangle_radius P o a.start.onFace
  have hi := a.start.high
  have flat := a.flat
  have rise := a.rise
  simp [phase,a.start.black] at mod hb
  unfold TriangleRoot.band at *
  omega

private theorem undo (f : Fin n → ℚ) (b w : Fin n) :
    rhombusPotential (inwardPotential f b w) b w = f := by
  funext x
  simp only [rhombusPotential,inwardPotential]
  ring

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

theorem FaceInward.splice {q p b w} (a : FaceInward P o q p b w) (f : Fin n → ℚ) (bin : Binary P f)
    (white : P.part o = true) (positive : 0 < dist P o (corner q))
    (below : ∀ x, TriangleRoot.band P o x < dist P o (corner p)/6 → f x = trianglePotential P o x) :
    Binary P (inwardPotential f b w) ∧ (supp P (inwardPotential f b w)).card = (supp P f).card := by
  have band := a.band P o
  have mod := residue P o (corner q)
  simp only [phase] at mod
  have hb : 0 < TriangleRoot.band P o b := by
    have eq := band.1
    omega
  have bw : TriangleRoot.band P o b = TriangleRoot.band P o w := a.flat
  have oz : TriangleRoot.band P o o = 0 := by
    obtain ⟨g,og⟩ := incident (G := G) o
    simp [TriangleRoot.band,at_incident_center P o og og,phase,white]
  have b0 : b ≠ o := fun e => by subst b; omega
  have w0 : w ≠ o := fun e => by subst w; omega
  have fb := below b (by omega)
  have fw := below w (by omega)
  have oldB {e : Edge G} (be : atVertex b e) (we : ¬atVertex w e) : load P f e = 1 := by
    obtain ⟨x,bx,xe,val⟩ := at_load P be
    have xw : x ≠ w := fun h => we (h ▸ xe)
    have lx := a.blackLegs x bx xw
    rw [val,a.start.black,below x (by omega),fb]
    have x0 : x ≠ o := by
      intro e
      subst x
      have eq := root_neighbor P o (G.symmetric _ _ bx)
      simp [triangleLevel,b0] at eq
      unfold TriangleRoot.band at hb
      omega
    simp only [trianglePotential,triangleLevel,b0,x0,if_false,Nat.cast_add,Nat.cast_one]
    change ((TriangleRoot.band P o b : ℕ) : ℚ) + 1 - ((TriangleRoot.band P o x : ℕ) + (1 : ℚ)) = 1
    have eq : (TriangleRoot.band P o b : ℚ) = (TriangleRoot.band P o x : ℚ) + 1 := by exact_mod_cast lx
    linarith
  have oldW {e : Edge G} (we : atVertex w e) (be : ¬atVertex b e) : load P f e = 0 := by
    obtain ⟨x,wx,xe,val⟩ := at_load P we
    have xb : x ≠ b := fun h => be (h ▸ xe)
    have lx := a.whiteLegs x wx xb
    rw [val,a.white,below x (by omega),fw]
    have x0 : x ≠ o := fun eq => by
      subst x
      have clash := P.cross _ _ wx
      simp [white,a.white] at clash
    simp only [trianglePotential,triangleLevel,w0,x0,if_false,Nat.cast_add,Nat.cast_one]
    change ((TriangleRoot.band P o x : ℕ) : ℚ) + 1 - ((TriangleRoot.band P o w : ℕ) + (1 : ℚ)) = 0
    have eq : (TriangleRoot.band P o x : ℚ) = (TriangleRoot.band P o w : ℚ) := by exact_mod_cast lx
    linarith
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

theorem FaceInward.tips {q p b w} (a : FaceInward P o q p b w) (g : Face G) :
    (b ∈ g.val ∧ w ∉ g.val ↔ g = q) ∧ (w ∈ g.val ∧ b ∉ g.val ↔ g = p) := by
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
  obtain ⟨u,v,uv,ui,vi,exh⟩ := (by decide : ∀ i : Fin 3, ∃ u v : Fin 3,
    u ≠ v ∧ u ≠ i ∧ v ≠ i ∧ ∀ j, j = i ∨ j = u ∨ j = v) i
  have wp {t} (ti : t ≠ i) : w ∈ (S.face t).val := wj ▸ (Fold.touch_ends ((S.touches _ _).mpr ti)).2
  have bp : b ∉ p.val := fun h => by have := face_wedge_corners P o a.start h; omega
  have diff (u) : p ≠ S.face u := fun e => bp (e ▸ S.incident u)
  have around {t : Face G} (wt : w ∈ t.val) := Fold.triangle_faces a.target (wp ui) (wp vi)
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

theorem FaceInward.transfers {q p b w} (a : FaceInward P o q p b w) (f : Fin n → ℚ) (g : Face G) :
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
  obtain ⟨B,W⟩ := a.tips P o g
  simp only [←B,←W]
  split_ifs <;> simp_all <;> ring


private theorem external_side {q : Face G} {b w} (bq : b ∈ q.val) (bw : w ∈ G.neighbors b)
    (wq : w ∉ q.val) {e : Edge G} (be : atVertex b e) (we : ¬atVertex w e) : q ∈ sides e := by
  obtain ⟨S⟩ := link_exists (G := G) b
  obtain ⟨i,qi⟩ := S.corners _ bq
  obtain ⟨j,wj⟩ := S.neighbors _ bw
  have ij : i = j := by
    by_contra ne
    exact wq (qi ▸ wj ▸ (Fold.touch_ends ((S.touches i j).mpr ne)).2)
  subst j
  have touch {x} (adj : x ∈ G.neighbors b) (xw : x ≠ w) : Touch q.val b x := by
    obtain ⟨j,hj⟩ := S.neighbors _ adj
    exact qi ▸ hj ▸ (S.touches i j).mpr (fun e => xw ((hj.symm.trans (congrArg S.nbr e.symm)).trans wj))
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have h : Touch q.val (src G e) (dst G e) := by
    rcases be with be|be
    · exact be ▸ touch (be ▸ adj) (fun h => we (Or.inr h))
    · exact be ▸ (touch (be ▸ G.symmetric _ _ adj) (fun h => we (Or.inl h))).symm
  rcases h with d|d
  · exact Finset.mem_insert.mpr (Or.inl ((faceOf_eq G (d := e.val)).mpr d).symm)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((faceOf_eq G (d := reverseDart G e.val)).mpr d).symm))

theorem FaceInward.changed_side {q p b w} (a : FaceInward P o q p b w) (f : Fin n → ℚ) {e : Edge G}
    (change : load P (inwardPotential f b w) e ≠ load P f e) : q ∈ sides e ∨ p ∈ sides e := by
  have B := ((a.tips P o q).1.mpr rfl)
  have W := ((a.tips P o p).2.mpr rfl)
  by_cases be : atVertex b e <;> by_cases we : atVertex w e
  · simp [inward_load P f a.start.black a.white,be,we] at change
  · exact Or.inl (external_side B.1 a.across B.2 be we)
  · exact Or.inr (external_side W.1 (G.symmetric _ _ a.across) W.2 we be)
  · simp [inward_load P f a.start.black a.white,be,we] at change


end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.FaceInward.splice
#print axioms HeZhang.FacialMap.Sphere.Branch411.FaceInward.transfers
