import HeZhangSphere.DiskComponents
import HeZhangSphere.DualTriangles

namespace HeZhang.FacialMap.Sphere.Disk
open Matrix Seam
open scoped Matrix
variable {n : ℕ} {G : Map n}

def innerEdges (G : Map n) (R : Fin n → Bool) :=
  Finset.univ.filter (fun e : Edge G => R (src G e) = true ∧ R (dst G e) = true)

def innerFaces (G : Map n) (R : Fin n → Bool) :=
  Finset.univ.filter (fun f : Face G => ∀ v ∈ f.val, R v = true)

private abbrev VIn {n : ℕ} (R : Fin n → Bool) := {v // R v = true}

private def fromEnd (G : Map n) (R : Fin n → Bool) (e : ↥(innerEdges G R)) : VIn R :=
  ⟨src G e.val,(Finset.mem_filter.mp e.property).2.1⟩

private def toEnd (G : Map n) (R : Fin n → Bool) (e : ↥(innerEdges G R)) : VIn R :=
  ⟨dst G e.val,(Finset.mem_filter.mp e.property).2.2⟩

private theorem shore_constant {R} (conn : (shoreGraph G R).Preconnected)
    (p : VIn R → ℚ) (flat : ∀ d, p (fromEnd G R d) = p (toEnd G R d))
    (x y : VIn R) : p x = p y := by
  have same {a b : VIn R} (ab : (shoreGraph G R).Adj a b) : p a = p b := by
    let d := dartOf G (show b.val ∈ G.neighbors a.val from ab)
    by_cases lt : a.val < b.val
    · exact flat ⟨⟨d,lt⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property,b.property⟩⟩
    · have rev := lt_of_le_of_ne (le_of_not_gt lt) (unequal G d).symm
      exact (flat ⟨⟨reverseDart G d,rev⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,b.property,a.property⟩⟩).symm
  obtain ⟨w⟩ := conn x y
  induction w with
  | nil => rfl
  | cons h w ih => exact (same h).trans ih

private noncomputable def extend (G : Map n) (R : Fin n → Bool) :
    (↥(innerFaces G R) → ℚ) →ₗ[ℚ] (Face G → ℚ) where
  toFun p f := if h : f ∈ innerFaces G R then p ⟨f,h⟩ else 0
  map_add' p q := funext (fun f => by by_cases h : f ∈ innerFaces G R <;> simp [h])
  map_smul' c p := funext (fun f => by by_cases h : f ∈ innerFaces G R <;> simp [h])

private def restrictInner (G : Map n) (R : Fin n → Bool) :
    (Edge G → ℚ) →ₗ[ℚ] (↥(innerEdges G R) → ℚ) where
  toFun w e := w e.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem outside_zero {R : Fin n → Bool} (p : ↥(innerFaces G R) → ℚ) {e : Edge G}
    (he : e ∉ innerEdges G R) : (incidence (left G) (right G)).mulVecLin (extend G R p) e = 0 := by
  have off {f : Face G} (side : f ∈ sides e) : f ∉ innerFaces G R := by
    intro inside
    have live := (Finset.mem_filter.mp inside).2
    obtain ⟨src,dst⟩ := side_contains side
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,live _ src,live _ dst⟩)
  have l := off (Finset.mem_insert_self _ _ : left G e ∈ sides e)
  have r := off (show right G e ∈ sides e by simp [sides])
  simp [incidence_apply,extend,l,r]

/-- Euler characteristic is at most one on a connected proper shore. The
proof injects its internal face potentials into the cycle space of the
induced primal graph, by extending them by zero over the rest of the sphere. -/
theorem euler_le (R : Fin n → Bool) (inR : ∃ u, R u = true) (outR : ∃ u, R u = false)
    (conn : (shoreGraph G R).Preconnected) :
    (vertices R).card + (innerFaces G R).card ≤ (innerEdges G R).card + 1 := by
  classical
  let A := incidence (K := ℚ) (fromEnd G R) (toEnd G R)
  let D := (incidence (K := ℚ) (left G) (right G)).mulVecLin
  let B := (restrictInner G R).comp (D.comp (extend G R))
  have exactB (p : ↥(innerFaces G R) → ℚ) : B p ∈ LinearMap.ker Aᵀ.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext v
    let w := D (extend G R p)
    have z := LinearMap.mem_ker.mp ((dual_exactness (K := ℚ) G).le (LinearMap.mem_range_self _ (extend G R p)))
    let term (e : Edge G) := incidence (K := ℚ) (src G) (dst G) e v.val * w e
    change (∑ e : ↥(innerEdges G R), A e v * w e.val) = 0
    calc
      _ = ∑ e : ↥(innerEdges G R), term e.val := by
        apply Finset.sum_congr rfl
        intro e _
        simp [term,A,incidence,fromEnd,toEnd,Subtype.ext_iff]
      _ = ∑ e ∈ innerEdges G R, term e := Finset.sum_coe_sort _ _
      _ = ∑ e, term e := Finset.sum_subset (Finset.subset_univ _) (fun e _ he =>
        by change _ * D (extend G R p) e = 0; rw [show D (extend G R p) e = 0 from outside_zero p he,mul_zero])
      _ = 0 := congrFun z v.val
  have inj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    have grad (e : Edge G) : D (extend G R p) e = 0 := by
      by_cases he : e ∈ innerEdges G R
      · exact congrFun hp ⟨e,he⟩
      · exact outside_zero p he
    have flat (e) : extend G R p (left G e) = extend G R p (right G e) :=
      sub_eq_zero.mp ((incidence_apply (left G) (right G) _ e).symm.trans (grad e))
    obtain ⟨v,hv⟩ := outR
    obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (l := G.neighbors v) (by rw [G.cubic]; decide)
    obtain ⟨f,_,_,vf,_⟩ := Fold.edge_faces hz
    have exterior : f ∉ innerFaces G R := fun h => by
      have h' := (Finset.mem_filter.mp h).2 _ vf; simp [hv] at h'
    funext g
    simpa [extend,g.property,exterior] using dual_connected G _ flat g.val f
  let T := LinearMap.codRestrict (LinearMap.ker Aᵀ.mulVecLin) B exactB
  have it : Function.Injective T := fun _ _ h => inj (congrArg Subtype.val h)
  have bound := LinearMap.finrank_le_finrank_of_injective it
  have rank := A.mulVecLin.finrank_range_add_finrank_ker
  have trans := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
  have tr : Module.finrank ℚ (LinearMap.range Aᵀ.mulVecLin) =
      Module.finrank ℚ (LinearMap.range A.mulVecLin) := Matrix.rank_transpose A
  letI : Nonempty (VIn R) := ⟨⟨inR.choose,inR.choose_spec⟩⟩
  have ak := kernel_dimension (fromEnd G R) (toEnd G R) (shore_constant conn)
  change Module.finrank ℚ (LinearMap.ker A.mulVecLin) ≤ 1 at ak
  have cv : Fintype.card (VIn R) = (vertices R).card := by simp [vertices,Fintype.card_subtype]
  simp only [Module.finrank_pi,Fintype.card_coe,cv] at rank trans bound
  omega

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.euler_le
