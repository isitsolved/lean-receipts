import HeZhangSphere.Branch600NineApplications
import HeZhangSphere.CircuitCut

namespace HeZhang.FacialMap.Sphere.Disk
open Matrix
open scoped Matrix
variable {n : Nat} {G : Map n}

def primalJoins (e : Edge G) (x y : Fin n) :=
  (src G e = x ∧ dst G e = y) ∨ (src G e = y ∧ dst G e = x)

theorem dart_joins {x y : Fin n} (a : y ∈ G.neighbors x) :
    primalJoins (undirected (dartOf G a)) x y := by
  unfold primalJoins src dst
  rw [edge_pair]
  change (edge x y).1 = x ∧ (edge x y).2 = y ∨ (edge x y).1 = y ∧ (edge x y).2 = x
  unfold edge
  split <;> simp

inductive PrimalWalk : Fin n → Fin n → List (Edge G) → Prop where
  | nil (u : Fin n) : PrimalWalk u u []
  | cons {u v w : Fin n} {e es} : primalJoins e u v → PrimalWalk v w es → PrimalWalk u w (e::es)

private noncomputable def parity : List (Edge G) → Edge G → ZMod 2
  | [] => 0
  | e::es => (fun d => if d = e then 1 else 0) + parity es

private theorem parity_mem {es : List (Edge G)} (nd : es.Nodup) (d : Edge G) :
    parity es d = if d ∈ es then 1 else 0 := by
  induction es with
  | nil => simp [parity]
  | cons e es ih =>
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp nd
    by_cases eq : d = e <;> by_cases mem : d ∈ es <;> simp_all [parity,ih rest]

private theorem boundary_walk {u v : Fin n} {es} (walk : PrimalWalk u v es) (x : Fin n) :
    (incidence (K := ZMod 2) (src G) (dst G))ᵀ.mulVecLin (parity es) x =
      (if u = x then 1 else 0) - (if v = x then 1 else 0) := by
  induction walk with
  | nil => simp [parity]
  | @cons u w v e es j _ ih =>
    have one : (incidence (K := ZMod 2) (src G) (dst G))ᵀ.mulVecLin
        (fun d => if d = e then 1 else 0) x = (if u = x then 1 else 0) - (if w = x then 1 else 0) := by
      simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,if_true]
      rcases j with ⟨h,k⟩|⟨h,k⟩ <;> by_cases ux : u = x <;> by_cases wx : w = x <;>
        simp [incidence,h,k,ux,wx] <;> decide
    rw [parity,map_add,Pi.add_apply,one,ih]
    ring

/-- An edge-simple primal circuit separates dual faces along exactly its
edges. This uses binary incidence exactness. -/
theorem face_partition_of_primal_circuit {u : Fin n} {es : List (Edge G)}
    (walk : PrimalWalk u u es) (nd : es.Nodup) :
    ∃ s : Face G → Bool, ∀ e, s (left G e) ≠ s (right G e) ↔ e ∈ es := by
  classical
  have cls : parity es ∈ LinearMap.ker (incidence (src G) (dst G))ᵀ.mulVecLin :=
    LinearMap.mem_ker.mpr (funext (fun f => (boundary_walk walk f).trans (sub_self _)))
  obtain ⟨p,hp⟩ := (dual_exactness (K := ZMod 2) G).ge cls
  let s (v : Face G) := decide (p v = 0)
  refine ⟨s,fun e => ?_⟩
  have jump := congrFun hp e
  rw [incidence_apply,parity_mem nd] at jump
  have toggle : ∀ a b : ZMod 2, decide (a = 0) ≠ decide (b = 0) ↔ a ≠ b := by decide
  rw [show (s (left G e) ≠ s (right G e)) ↔ _ from toggle _ _]
  by_cases h : e ∈ es
  · simp only [if_pos h] at jump
    exact ⟨fun _ => h,fun _ eq => by rw [eq,sub_self] at jump; exact zero_ne_one jump⟩
  · simp only [if_neg h] at jump
    simp [h,sub_eq_zero.mp jump]

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.face_partition_of_primal_circuit
