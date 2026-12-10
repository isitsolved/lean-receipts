import HeZhangSphere.Branch600Seam
import HeZhangSphere.ClassPatch

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold Disk
variable {n : Nat} {G : Map n}

/-- Actual cyclic rim of a face; its opposite dual neighbours are all distinct. -/
structure Polygon (q : Face G) (m : Nat) [NeZero m] where
  v : Fin m → Fin n
  side : Fin m → Face G
  verts : Function.Injective v
  distinct : Function.Injective side
  covers : ∀ u ∈ q.val, ∃ i, v i = u
  oriented : ∀ i, (v i,v (i+1)) ∈ darts q.val
  away : ∀ i, q ≠ side i
  common : ∀ i, v i ∈ (side i).val ∧ v (i+1) ∈ (side i).val

theorem polygon_exists (q : Face G) (m : Nat) [NeZero m] (eq : q.val.length = m) : Nonempty (Polygon q m) := by
  classical
  let v (i : Fin m) := q.val.get (i.cast eq.symm)
  have vi : Function.Injective v := fun i j e => Fin.ext (congrArg (Fin.val (n := q.val.length)) ((G.facial _ (List.mem_toFinset.mp q.property)).1.get_inj_iff.mp e))
  have mem (i : Fin m) : (v i,v (i+1)) ∈ darts q.val := by
    have rot {V : Type} (f : List V) : f.rotateLeft 1 = f.rotate 1 := by
      cases f with
      | nil => rfl
      | cons a t =>
        cases t with
        | nil => simp [List.rotateLeft]
        | cons b l =>
          have len : ¬ (a::b::l).length ≤ 1 := by simp
          simp only [List.rotateLeft,len,if_false,List.rotate_eq_drop_append_take_mod]
    rw [darts,rot]
    have le : i.val < (q.val.zip (q.val.rotate 1)).length := by simp [eq]
    have pt := List.getElem_mem (l := q.val.zip (q.val.rotate 1)) le
    rw [List.getElem_zip,List.getElem_rotate] at pt
    simpa [v,List.get_eq_getElem,Fin.val_add,eq,Nat.add_comm,Nat.add_mod] using pt
  let D (i : Fin m) : Dart G := ⟨(v i,v (i+1)),List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨q.val,List.mem_toFinset.mp q.property,mem i⟩)⟩
  let side (i : Fin m) := faceOf G (reverseDart G (D i))
  let E (i : Fin m) := undirected (D i)
  have sides' (i) : sides (E i) = {q,side i} := by rw [show E i = _ from rfl,dart_sides,(faceOf_eq G).mpr (mem i)]
  obtain ⟨col,proper⟩ := face_three_color G
  have ne (i : Fin m) : q ≠ side i := by
    intro e
    have z := sides' i
    rw [←e,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at z
    have l : left G (E i) ∈ sides (E i) := by simp [sides]
    have r : right G (E i) ∈ sides (E i) := by simp [sides]
    rw [z,Finset.mem_singleton] at l r
    exact proper _ (congrArg col (l.trans r.symm))
  have si : Function.Injective side := by
    intro i j e
    have same := sides_injective ((sides' i).trans ((e ▸ sides' j).symm))
    have ends := congrArg (fun d : Edge G => d.val.val) same
    change (undirected (D i)).val.val = (undirected (D j)).val.val at ends
    rw [edge_pair,edge_pair] at ends
    change edge (v i) (v (i+1)) = edge (v j) (v (j+1)) at ends
    rcases (by
      unfold edge at ends
      split at ends <;> split at ends <;> simp_all only [Prod.mk.injEq] <;> tauto :
      (v i = v j ∧ v (i+1) = v (j+1)) ∨ (v i = v (j+1) ∧ v (i+1) = v j)) with h|h
    · exact vi h.1
    · have a := vi h.1
      have b := vi h.2
      have l := (G.facial _ (List.mem_toFinset.mp q.property)).2
      have sz : 2 < m := by omega
      have hi := congrArg Fin.val a
      have hj := congrArg Fin.val b
      have one : ((1 : Fin m) : Nat) = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add_eq_ite,one] at hi hj
      split_ifs at hi hj <;> omega
  refine ⟨⟨v,side,vi,si,?_,mem,ne,?_⟩⟩
  · intro u um
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp um
    exact ⟨j.cast eq,hj⟩
  · intro i
    have ends := dart_ends ((faceOf_eq G (d := reverseDart G (D i))).mp (rfl : faceOf G _ = side i))
    exact ⟨ends.2,ends.1⟩

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.polygon_exists
