import HeZhangSphere.DiskCount

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

theorem cubic_shore_count (R : Fin n → Bool) :
    3*(vertices R).card = 2*(innerEdges G R).card + boundaryLength (G := G) R := by
  classical
  let w (x : Fin n) : ℕ := if R x then 1 else 0
  have rep : ∑ d : Dart G, w d.val.1 = 3 * ∑ v, w v := by
    rw [Finset.sum_coe_sort (G.faces.flatMap darts).toFinset (fun d : Fin n × Fin n => w d.1),
      List.sum_toFinset _ (darts_nodup G),(G.embedding.map (fun d => w d.1)).sum_eq]
    have group (vs : List (Fin n)) :
        ((vs.flatMap (fun v => (G.neighbors v).map (v, ·))).map (fun d => w d.1)).sum =
          3 * (vs.map w).sum := by
      induction vs with
      | nil => simp
      | cons v vs ih =>
        simp [List.flatMap_cons,List.map_map,Function.comp_def,G.cubic,ih,mul_add]; omega
    rw [group]
    congr 1
  have count : ∑ v, w v = (vertices R).card := by simp [w,vertices]
  rw [←count,←rep,←(orientations G).sum_comp (fun d : Dart G => w d.val.1),
    Fintype.sum_sum_type,←Finset.sum_add_distrib]
  have each (e : Edge G) : w (src G e) + w (dst G e) =
      (if e ∈ innerEdges G R then 2 else 0) + (if e ∈ gateEdges G R then 1 else 0) := by
    cases a : R (src G e) <;> cases b : R (dst G e) <;> simp [innerEdges,gateEdges_iff,w,a,b]
  change (∑ e : Edge G, (w (src G e) + w (dst G e))) = _
  simp_rw [each]
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter]
  simp [gateEdges_card_eq,mul_comm]

def sectors (R : Fin n → Bool) (f : Face G) : ℕ := ((f.val.toFinset).filter (fun x => R x)).card

theorem sector_count (R : Fin n → Bool) : (∑ f : Face G, sectors R f) = 3*(vertices R).card := by
  classical
  have sec (f : Face G) : sectors R f = ∑ x : Fin n, if R x = true ∧ x ∈ f.val then 1 else 0 := by
    simp only [sectors,Finset.sum_boole]
    congr 1
    ext x; simp [and_comm]
  simp_rw [sec]
  rw [Finset.sum_comm]
  have star (x : Fin n) :
      (∑ f : Face G, if R x = true ∧ x ∈ f.val then 1 else 0) = if R x then 3 else 0 := by
    cases h : R x
    · simp [h]
    · simpa [h,starFaces] using starFaces_card (G := G) x
  simp_rw [star]
  rw [← Finset.sum_filter]
  simp [vertices,mul_comm]

def squaresInside (G : Map n) (R : Fin n → Bool) :=
  ((innerFaces G R).filter (fun f => f.val.length = 4)).card

theorem count_full_and_rim (R : Fin n → Bool) :
    3*(vertices R).card + 2*squaresInside G R =
      6*(innerFaces G R).card + ∑ f ∈ mixedFaces G R, sectors R f := by
  classical
  let inner := innerFaces G R
  let rim := mixedFaces G R
  have each (f : Face G) :
      sectors R f + (if f ∈ inner ∧ f.val.length = 4 then 2 else 0) =
      (if f ∈ inner then 6 else 0) + (if f ∈ rim then sectors R f else 0) := by
    by_cases hf : f ∈ inner
    · have inn := (Finset.mem_filter.mp hf).2
      have full : f.val.toFinset.filter (fun x => R x = true) = f.val.toFinset :=
        Finset.filter_eq_self.mpr (fun x h => inn x (List.mem_toFinset.mp h))
      have hsec : sectors R f = f.val.length :=
        (congrArg Finset.card full).trans (List.toFinset_card_of_nodup
          (G.facial _ (List.mem_toFinset.mp f.property)).1)
      have off : f ∉ rim := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hf)
      rcases (G.facial _ (List.mem_toFinset.mp f.property)).2 with sq|hex
      · simp [hf,off,hsec,sq]
      · simp [hf,off,hsec,hex]
    · by_cases rg : f ∈ rim
      · simp [hf,rg]
      · have h : f ∈ innerFaces G (fun v => !R v) := by
          apply Classical.byContradiction
          intro miss
          exact rg (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun mem => (Finset.mem_union.mp mem).elim hf miss⟩)
        have sec : sectors R f = 0 := by
          apply Finset.card_eq_zero.mpr
          apply Finset.filter_eq_empty_iff.mpr
          intro x hx
          have hh := (Finset.mem_filter.mp h).2 x (List.mem_toFinset.mp hx)
          simpa using hh
        simp [hf,rg,sec]
  have sum := Finset.sum_congr (rfl (a := (Finset.univ : Finset (Face G)))) (fun f _ => each f)
  simp only [Finset.sum_add_distrib,sector_count,←Finset.sum_filter] at sum
  have qeq : (Finset.univ.filter fun f : Face G => f ∈ inner ∧ f.val.length = 4) =
      inner.filter (fun f => f.val.length = 4) := by ext f; simp
  have fil (s : Finset (Face G)) : Finset.univ.filter (· ∈ s) = s := by ext; simp
  rw [qeq,fil inner,fil rim] at sum
  simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_comm,squaresInside,inner,rim] using sum

/-- Triangulated disk curvature in primal data. Each mixed dual vertex
contributes its actual number of inside sectors, and each strictly internal
square contributes two units of defect. -/
theorem rim_curvature (R : Fin n → Bool) (ins : ∃ u, R u = true) (out : ∃ u, R u = false)
    (conn : (shoreGraph G R).Preconnected) (op : (shoreGraph G (fun x => !R x)).Preconnected)
    (rim : (mixedFaces G R).card = boundaryLength (G := G) R) :
    (∑ f ∈ mixedFaces G R, sectors R f) + 6 =
      3*boundaryLength (G := G) R + 2*squaresInside G R := by
  have a := euler_of_rim R ins out conn op rim
  have b := cubic_shore_count (G := G) R
  have c := count_full_and_rim (G := G) R
  omega

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.rim_curvature
