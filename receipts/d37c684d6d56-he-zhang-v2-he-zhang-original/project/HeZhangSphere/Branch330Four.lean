import HeZhangSphere.Branch330PathEnds
import HeZhangSphere.Branch600Link

namespace HeZhang.FacialMap.Sphere.Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G)

/-- Exactly when a face triangle enlarged by one face has zero charge.
The potential compensating vertex is the neighbor across the edge between
the two colors other than that fourth face's color. -/
theorem four_face_charge (s : Face G → Bool) (side : Bool) (x : Fin n) (d : Face G)
    (newFace : x ∉ d.val) (shore : ∀ g : Face G, s g = side ↔ x ∈ g.val ∨ g = d) :
    ∃ y ∈ G.neighbors x, (∀ z, Strict s side z ↔ z = x ∨ z = y ∧ y ∈ d.val) ∧
      charge P s side = if y ∈ d.val then 0 else (if P.part x then 1 else -1) := by
  classical
  obtain ⟨c,proper⟩ := face_three_color G
  obtain ⟨L⟩ := Branch600.link_exists (G := G) x
  have colors : Function.Injective (fun i => c (L.face i)) := fun i j eq =>
    L.faces (around_distinct G c proper (L.incident i) (L.incident j) eq)
  have all : Finset.univ.image (fun i => c (L.face i)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _) _
    rw [Finset.card_image_of_injective _ colors]
  obtain ⟨a,_,ca⟩ := Finset.mem_image.mp (all.symm ▸ Finset.mem_univ (c d))
  obtain ⟨b,k,bk,ab,ak⟩ := (by decide : ∀ a : Fin 3, ∃ b k, b ≠ k ∧ a ≠ b ∧ a ≠ k) a
  let i := L.face b
  let j := L.face k
  have ij : i ≠ j := fun eq => bk (L.faces eq)
  have id : i ≠ d := fun eq => newFace (eq ▸ L.incident b)
  have jd : j ≠ d := fun eq => newFace (eq ▸ L.incident k)
  obtain ⟨e,xe,pair⟩ := incident_dual_edge (L.incident b) (L.incident k) ij
  have commonI := side_contains (e := e) (f := i) (by simp [pair,i,j])
  have commonJ := side_contains (e := e) (f := j) (by simp [pair,i,j])
  have opp : ∃ y, y ∈ G.neighbors x ∧ y ∈ i.val ∧ y ∈ j.val ∧ ∀ z, atVertex z e → z = x ∨ z = y := by
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    rcases xe with eq|eq
    · exact ⟨_,eq ▸ adj,commonI.2,commonJ.2,fun _ inc => inc.elim (fun h => Or.inl (h.symm.trans eq)) (fun h => Or.inr h.symm)⟩
    · exact ⟨_,eq ▸ G.symmetric _ _ adj,commonI.1,commonJ.1,fun _ inc => inc.elim (fun h => Or.inr h.symm) (fun h => Or.inl (h.symm.trans eq))⟩
  obtain ⟨y,xy,yi,yj,ends⟩ := opp
  have characterize (z : Fin n) : Strict s side z ↔ z = x ∨ z = y ∧ y ∈ d.val := by
    constructor
    · intro pure
      by_cases zd : z ∈ d.val
      · have za : z ∉ (L.face a).val := fun h => newFace ((around_distinct G c proper h zd ca) ▸ L.incident a)
        have sub : starFaces z ⊆ {i,j,d} := by
          intro f hf
          have zf := (Finset.mem_filter.mp hf).2
          rcases (shore f).mp (pure f zf) with xf|eq
          · obtain ⟨l,rfl⟩ := L.corners f xf
            have la : l ≠ a := fun eq => za (eq ▸ zf)
            have : l = b ∨ l = k := by omega
            rcases this with rfl|rfl <;> simp [i,j]
          · simp [eq]
        have eq := Finset.eq_of_subset_of_card_le sub (by rw [starFaces_card]; simp [ij,id,jd])
        have memStar {f : Face G} (hf : f ∈ starFaces z) : z ∈ f.val := (Finset.mem_filter.mp hf).2
        have zi : z ∈ i.val := memStar (eq.symm ▸ (show i ∈ ({i,j,d} : Finset _) by simp))
        have zj : z ∈ j.val := memStar (eq.symm ▸ (show j ∈ ({i,j,d} : Finset _) by simp))
        obtain ⟨f,zf,fp⟩ := incident_dual_edge zi zj ij
        have fe : f = e := sides_injective (fp.trans pair.symm)
        exact (ends z (fe ▸ zf)).imp_right (fun eq => ⟨eq,eq ▸ zd⟩)
      · left; apply starFaces_unique
        intro f hf
        have zf := (Finset.mem_filter.mp hf).2
        exact Finset.mem_filter.mpr ⟨by simp,((shore f).mp (pure f zf)).resolve_right (fun eq => zd (eq ▸ zf))⟩
    · rintro (rfl|⟨rfl,yd⟩) f vf
      · exact (shore f).mpr (Or.inl vf)
      · rcases Fold.triangle_faces yi yj yd ij id jd vf with fi|fj|fd
        · exact (shore f).mpr (Or.inl (fi.symm ▸ L.incident b))
        · exact (shore f).mpr (Or.inl (fj.symm ▸ L.incident k))
        · exact (shore f).mpr (Or.inr fd)
  refine ⟨y,xy,characterize,?_⟩
  have ne : x ≠ y := fun eq => (G.simple x).2 (eq.symm ▸ xy)
  by_cases yd : y ∈ d.val
  · have each (z : Fin n) :
        (if Strict s side z then (if P.part z then (1:ℤ) else -1) else 0) =
        (if z = x then (if P.part x then 1 else -1) else 0) + (if z = y then (if P.part y then 1 else -1) else 0) := by
      by_cases zx : z = x
      · subst z; simp [characterize,ne]
      by_cases zy : z = y <;> simp [characterize,zx,zy,yd,ne.symm]
    unfold charge; simp_rw [each]; simp [yd,Finset.sum_add_distrib,P.cross _ _ xy]
    cases P.part x <;> decide
  · simp [charge,characterize,yd]

/-- Exact obstruction at the first four and the last four ranks,
including the closest admissible failures after the two facial end caps. -/
theorem EndPath.four_thresholds {m : ℕ} (p : EndPath P m) {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qc : squares C = 0) :
    let low := p.rank.symm ⟨3,by have := p.long; omega⟩
    let high := p.rank.symm ⟨m-3,by omega⟩
    ∃ x a y b : Fin n, a ∈ G.neighbors x ∧ b ∈ G.neighbors y ∧
      (∀ g : Face G, (p.rank g).val < 3 ↔ x ∈ g.val) ∧
      (∀ g : Face G, m-2 ≤ (p.rank g).val ↔ y ∈ g.val) ∧
      (charge P (p.suffix 4) false = 0 ↔ a ∈ low.val) ∧
      (charge P (p.suffix (m-3)) true = 0 ↔ b ∈ high.val) := by
  classical
  dsimp only
  obtain ⟨x,y,first,last⟩ := p.ends_facial part ac bc cc qa qc
  have long := p.long
  let lo := p.rank.symm ⟨3,by omega⟩
  let hi := p.rank.symm ⟨m-3,by omega⟩
  have lr : (p.rank lo).val = 3 := by simp [lo]
  have hr : (p.rank hi).val = m-3 := by simp [hi]
  have ir (g q : Face G) : (p.rank g).val = (p.rank q).val ↔ g = q :=
    ⟨fun e => p.rank.injective (Fin.ext e),fun e => e ▸ rfl⟩
  have xl : x ∉ lo.val := by rw [←first,lr]; decide
  have yh : y ∉ hi.val := by rw [←last,hr]; omega
  have first4 (g) : p.suffix 4 g = false ↔ x ∈ g.val ∨ g = lo := by
    rw [←first,←ir,lr]; simp [EndPath.suffix]; omega
  have last4 (g) : p.suffix (m-3) g = true ↔ y ∈ g.val ∨ g = hi := by
    rw [←last,←ir,hr]; simp [EndPath.suffix]; omega
  obtain ⟨a,xa,_,za⟩ := four_face_charge P _ _ x lo xl first4
  obtain ⟨b,yb,_,zb⟩ := four_face_charge P _ _ y hi yh last4
  refine ⟨x,a,y,b,xa,yb,first,last,?_,?_⟩
  · change _ ↔ a ∈ lo.val
    rw [za]; by_cases i : a ∈ lo.val <;> cases j : P.part x <;> simp [i,j]
  · change _ ↔ b ∈ hi.val
    rw [zb]; by_cases i : b ∈ hi.val <;> cases j : P.part y <;> simp [i,j]

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.four_face_charge
#print axioms HeZhang.FacialMap.Sphere.Branch330.EndPath.four_thresholds
