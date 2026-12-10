import HeZhangSphere.Boundary
import Mathlib.Algebra.Field.ZMod

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped Matrix
variable {n : Nat} (G : Map n) {K : Type} [Field K]

def dartOf {x y} (h : y ∈ G.neighbors x) : Dart G :=
  ⟨(x,y),List.mem_toFinset.mpr (List.mem_flatMap.mpr (dart_iff.mp h))⟩

theorem respect_reverse {α : Type} (p : Dart G → α)
    (he : ∀ e : Edge G, p e.val = p (reverseDart G e.val)) (d : Dart G) :
    p d = p (reverseDart G d) := by
  obtain ⟨e,rfl⟩ := (orientations G).surjective d
  cases e with
  | inl e => exact he e
  | inr e => exact (he e).symm

theorem primal_connected {α : Type} (p : Fin n → α)
    (he : ∀ e, p (src G e) = p (dst G e)) (x y) : p x = p y := by
  have path := G.connected [] (by simp) x y (by simp) (by simp)
  induction path with
  | start => rfl
  | step _ h _ ih =>
    exact ih.trans (respect_reverse G (fun d => p d.val.1) he (dartOf G h))

theorem dual_connected {α : Type} (p : Face G → α)
    (he : ∀ e, p (left G e) = p (right G e)) (x y) : p x = p y := by
  let q (f : List (Fin n)) := if h : f ∈ G.faces then p ⟨f,List.mem_toFinset.mpr h⟩ else p x
  have restrict (f : Face G) : q f.val = p f := by simp [q,List.mem_toFinset.mp f.property]
  rw [← restrict x, ← restrict y]
  apply dual_kernel G _ _ (List.mem_toFinset.mp x.property) (List.mem_toFinset.mp y.property)
  intro u v h
  let d := dartOf G h
  change q (faceOf G d).val = q (faceOf G (reverseDart G d)).val
  rw [restrict,restrict]
  exact respect_reverse G (fun d => p (faceOf G d)) he d

private theorem hasVertex (G : Map n) : Nonempty (Fin n) := ⟨⟨0,by have := G.order; omega⟩⟩

private theorem hasFace : Nonempty (Face G) := by
  have h := six_squares G
  cases e : G.faces with
  | nil => simp [e,squares] at h
  | cons f fs => exact ⟨⟨f,List.mem_toFinset.mpr (by simp [e])⟩⟩

/-- Exactness of the spherical incidence sequence over any field. -/
theorem exactness :
    LinearMap.range (incidence (src G) (dst G) (K := K)).mulVecLin =
      LinearMap.ker (incidence (left G) (right G) (K := K))ᵀ.mulVecLin := by
  letI := hasVertex G
  letI := hasFace G
  exact exact_of_euler _ _ _ _ (primal_connected G) (dual_connected G) (chain_zero G)
    (by simpa using card_euler G)

private theorem constant_closed :
    (fun _ : Edge G => (1 : ZMod 2)) ∈
      LinearMap.ker (incidence (left G) (right G))ᵀ.mulVecLin := by
  apply LinearMap.mem_ker.mpr
  funext f
  have h := face_sum G f (fun _ => (1 : ZMod 2)) (fun _ => (by decide : (1 : ZMod 2) = -1))
  change _ = (0 : ZMod 2)
  rw [h]
  have len := (G.facial f.val (List.mem_toFinset.mp f.property)).2
  rcases len with len | len <;> simp [List.map_const',darts_length,len] <;> decide

/-- A bipartition obtained from the actual spherical embedding and even face
lengths, without a cycle-space or coloring field in the input. -/
theorem bipartition : Nonempty (Bipartition G) := by
  have h := constant_closed G
  rw [← exactness] at h
  obtain ⟨p,hp⟩ := h
  let col (v : Fin n) := decide (p v = 1)
  have diff (e : Edge G) : p (src G e) ≠ p (dst G e) := by
    have eq := congrFun hp e
    rw [incidence_apply] at eq
    intro same
    rw [same,sub_self] at eq
    exact zero_ne_one eq
  refine ⟨⟨col,?_⟩⟩
  intro x y adj
  let d := dartOf G adj
  have neq : p x ≠ p y := by
    by_cases lt : x < y
    · exact diff ⟨d,lt⟩
    · exact (diff ⟨reverseDart G d,lt_of_le_of_ne (le_of_not_gt lt) (unequal G d).symm⟩).symm
  have toggle : ∀ a b : ZMod 2, a ≠ b → decide (b = 1) = !decide (a = 1) := by decide
  exact toggle _ _ neq

theorem no_odd_closed_walk (root : Fin n) : ¬ WalkParity G root root true :=
  (bipartition_iff_no_odd_return root).mp (bipartition G)

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.exactness
#print axioms HeZhang.FacialMap.Sphere.bipartition
#print axioms HeZhang.FacialMap.Sphere.no_odd_closed_walk
