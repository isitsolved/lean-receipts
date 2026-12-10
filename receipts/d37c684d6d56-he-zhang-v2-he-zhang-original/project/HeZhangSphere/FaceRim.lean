import Mathlib.Data.List.Rotate
import HeZhangSphere.ThreeSeam

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

private theorem rotate_one {V : Type} (f : List V) : f.rotateLeft 1 = f.rotate 1 := by
  cases f with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [List.rotateLeft]
    | cons b l =>
      have h : ¬(a::b::l).length ≤ 1 := by simp
      simp only [List.rotateLeft,h,if_false,List.rotate_eq_drop_append_take_mod]

theorem rotate_darts {V : Type} (f : List V) (i : Nat) :
    darts (f.rotate i) = (darts f).rotate i := by
  simp only [darts,rotate_one,List.zip]
  rw [List.zipWith_rotate_distrib _ f _ i (by simp)]
  rw [List.rotate_rotate,List.rotate_rotate,Nat.add_comm i 1]

/-- Read an oriented face boundary starting with any of its darts. Both
the vertices and cyclic successor pairs are the original face incidences. -/
theorem start_at_dart {V : Type} {f : List V} {x y : V} (len : 2 ≤ f.length)
    (d : (x,y) ∈ darts f) : ∃ t : List V, (x::y::t).Perm f ∧ (darts (x::y::t)).Perm (darts f) := by
  obtain ⟨pre,post,split⟩ := List.mem_iff_append.mp d
  let ring := f.rotate pre.length
  have rd : darts ring = (x,y)::(post ++ pre) := by
    rw [rotate_darts,split,List.rotate_append_length_eq]
    rfl
  have size : 2 ≤ ring.length := by simpa [ring] using len
  cases hr : ring with
  | nil => simp [hr] at size
  | cons a t =>
    cases t with
    | nil => simp [hr] at size
    | cons b tail =>
      have hd : (a,b) = (x,y) := by
        rw [hr] at rd
        simp only [darts,rotate_one,List.rotate_cons_succ,List.rotate_zero,List.zip,List.zipWith_cons_cons] at rd
        exact (List.cons.inj rd).1
      cases hd
      exact ⟨tail,hr ▸ List.rotate_perm f pre.length,hr ▸
        (rotate_darts f pre.length).symm ▸ List.rotate_perm (darts f) pre.length⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.start_at_dart
