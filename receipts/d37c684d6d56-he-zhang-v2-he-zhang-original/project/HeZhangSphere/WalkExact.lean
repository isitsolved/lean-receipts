import HeZhangSphere.WalkMap
import Mathlib.Algebra.Field.ZMod

namespace HeZhang.FacialMap.Sphere.WalkMap
open Matrix
open scoped Matrix
variable {n : ℕ} (W : WalkMap n) {K : Type} [Field K]

private theorem face_sum (f : W.Face) (p : Fin n → K) :
    ((incidence W.left W.right)ᵀ.mulVecLin (fun e : W.Edge => p (W.src e)-p (W.dst e))) f =
      ((darts f.val).map (fun d => p d.1-p d.2)).sum := by
  classical
  let term (d : W.Dart) := if W.faceOf d = f then p d.val.1-p d.val.2 else 0
  have through : ((incidence W.left W.right)ᵀ.mulVecLin
      (fun e : W.Edge => p (W.src e)-p (W.dst e))) f = ∑ d, term d := by
    rw [← W.orientations.sum_comp term,Fintype.sum_sum_type,←Finset.sum_add_distrib]
    simp only [mulVecLin_apply,mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro e _
    let a := p (W.src e)
    let b := p (W.dst e)
    change ((if W.left e = f then 1 else 0)-(if W.right e = f then 1 else 0))*(a-b) =
      (if W.left e = f then a-b else 0) + (if W.right e = f then b-a else 0)
    by_cases hl : W.left e = f <;> by_cases hr : W.right e = f <;> simp [hl,hr]
  rw [through]
  have termEq (d : W.Dart) : term d = if d.val ∈ darts f.val then p d.val.1-p d.val.2 else 0 := by
    simp only [term,W.faceOf_eq]
  simp_rw [termEq]
  rw [Finset.sum_coe_sort _ (fun d => if d ∈ darts f.val then p d.1-p d.2 else 0),←Finset.sum_filter]
  have filtered : (W.faces.flatMap darts).toFinset.filter (· ∈ darts f.val) = (darts f.val).toFinset := by
    ext d
    simp only [Finset.mem_filter,List.mem_toFinset,List.mem_flatMap,and_iff_right_iff_imp]
    exact fun h => ⟨f.val,List.mem_toFinset.mp f.property,h⟩
  rw [filtered,List.sum_toFinset _ (W.face_darts_nodup (List.mem_toFinset.mp f.property))]

/-- Spherical exactness is available while the face lists are still
only known to be closed walks. -/
theorem exactness :
    LinearMap.range (incidence (K := K) W.src W.dst).mulVecLin =
      LinearMap.ker (incidence (K := K) W.left W.right)ᵀ.mulVecLin := by
  letI : Nonempty (Fin n) := ⟨⟨0,by have := W.order; omega⟩⟩
  letI : Nonempty W.Face := by
    obtain ⟨f,hf⟩ := List.exists_mem_of_length_pos (l := W.faces) (by
      by_contra! zero
      have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zero)
      have h := W.sphere
      simp [empty] at h
      have o := W.order
      omega)
    exact ⟨⟨f,List.mem_toFinset.mpr hf⟩⟩
  apply exact_of_euler _ _ _ _ W.primal_connected W.dual_connected _ (by simpa using W.card_euler)
  rintro _ ⟨p,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext f
  have edgewise : (incidence W.src W.dst).mulVecLin p = fun e => p (W.src e)-p (W.dst e) :=
    funext (incidence_apply _ _ _)
  rw [edgewise,W.face_sum,face_telescope]
  rfl

private theorem const_off_edge {α : Type} {e : W.Edge} (p : Fin n → α)
    (off : ∀ d : W.Edge, d ≠ e → p (W.src d) = p (W.dst d)) :
    p (W.src e) = p (W.dst e) := by
  have xyn : W.src e ≠ W.dst e := e.property.ne
  have step {x y} (adj : y ∈ W.neighbors x)
      (ne : ¬ ((x = W.src e ∧ y = W.dst e) ∨ (x = W.dst e ∧ y = W.src e))) : p x = p y := by
    let d := W.dartOf adj
    have general (f : W.Dart)
        (avoid : ¬ ((f.val.1 = W.src e ∧ f.val.2 = W.dst e) ∨
          (f.val.1 = W.dst e ∧ f.val.2 = W.src e))) : p f.val.1 = p f.val.2 := by
      obtain ⟨g,rfl⟩ := W.orientations.surjective f
      cases g with
      | inl k => exact off k (by rintro rfl; exact avoid (Or.inl ⟨rfl,rfl⟩))
      | inr k => exact (off k (by rintro rfl; exact avoid (Or.inr ⟨rfl,rfl⟩))).symm
    exact general d ne
  obtain ⟨z,zx,zy⟩ : ∃ z ∈ W.neighbors (W.src e), z ≠ W.dst e := by
    by_contra! no
    have sub : W.neighbors (W.src e) ⊆ [W.dst e] := by
      intro v vmem; simp [no v vmem]
    have le := packing_length _ _ (W.simple (W.src e)).1 sub
    rw [W.cubic] at le
    simp at le
  have xz : W.src e ≠ z := fun h => (W.simple _).2 (h.symm ▸ zx)
  have first := step zx (by
    rintro (⟨_,h⟩|⟨h,_⟩)
    · exact zy h
    · exact xyn h)
  have path := W.connected [W.src e] (by simp) z (W.dst e) (by simpa using xz.symm) (by simpa using xyn.symm)
  have after {v} (t : Reach (fun x y => y ∈ W.neighbors x) [W.src e] z v) : v ≠ W.src e ∧ p z = p v := by
    induction t with
    | start live => exact ⟨by simpa using live,rfl⟩
    | @step u v path adj live ih =>
      have vx : v ≠ W.src e := by simpa using live
      exact ⟨vx,ih.2.trans (step adj (fun t => t.elim (fun h => ih.1 h.1) (fun h => vx h.2)))⟩
  exact first.trans (after path).2

/-- A primal edge cannot have the same facial walk on both sides.
Otherwise its singleton vector would be a coboundary and its potential
would separate the endpoints even after crossing a different path. -/
theorem sides_distinct (e : W.Edge) : W.left e ≠ W.right e := by
  classical
  intro eq
  let z (d : W.Edge) : ZMod 2 := if d = e then 1 else 0
  have closed : z ∈ LinearMap.ker (incidence (K := ZMod 2) W.left W.right)ᵀ.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext f
    change (∑ d : W.Edge, incidence W.left W.right d f * z d) = 0
    have term (d : W.Edge) : incidence W.left W.right d f * z d = (0 : ZMod 2) := by
      by_cases h : d = e
      · subst d; simp [incidence,eq]
      · simp [z,h]
    simp [term]
  obtain ⟨p,hp⟩ := (W.exactness (K := ZMod 2)).ge closed
  have each (d : W.Edge) : p (W.src d) - p (W.dst d) = z d :=
    (incidence_apply _ _ _ _).symm.trans (congrFun hp d)
  have off (d : W.Edge) (ne : d ≠ e) : p (W.src d) = p (W.dst d) :=
    sub_eq_zero.mp (by simpa [z,ne] using each d)
  have last := each e
  rw [W.const_off_edge p off,sub_self] at last
  simp [z] at last

end HeZhang.FacialMap.Sphere.WalkMap
#print axioms HeZhang.FacialMap.Sphere.WalkMap.exactness
#print axioms HeZhang.FacialMap.Sphere.WalkMap.sides_distinct
