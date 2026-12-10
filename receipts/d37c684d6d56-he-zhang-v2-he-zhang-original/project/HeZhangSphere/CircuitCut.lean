import HeZhangSphere.DualTriangles

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped Matrix
variable {n : Nat} {G : Map n}

def joins (e : Edge G) (a b : Face G) :=
  (left G e = a ∧ right G e = b) ∨ (left G e = b ∧ right G e = a)

theorem join_of_adj {a b : Face G} (h : Adjacent a b) : ∃ e : Edge G, joins e a b := by
  obtain ⟨d,rfl,rfl⟩ := h
  refine ⟨undirected d,?_⟩
  unfold undirected
  split
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem joins_sides {e : Edge G} {a b : Face G} (h : joins e a b) : sides e = {a,b} := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact Finset.pair_comm ..

inductive DualWalk : Face G → Face G → List (Edge G) → Prop
  | nil (a : Face G) : DualWalk a a []
  | cons {a b c : Face G} {e es} : joins e a b → DualWalk b c es → DualWalk a c (e::es)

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

private theorem boundary_walk {a b : Face G} {es} (walk : DualWalk a b es) (f : Face G) :
    (incidence (K := ZMod 2) (left G) (right G))ᵀ.mulVecLin (parity es) f =
      (if a = f then 1 else 0) - (if b = f then 1 else 0) := by
  induction walk with
  | nil => simp [parity]
  | @cons a c b e es j _ ih =>
    have one : (incidence (K := ZMod 2) (left G) (right G))ᵀ.mulVecLin
        (fun d => if d = e then 1 else 0) f = (if a = f then 1 else 0) - (if c = f then 1 else 0) := by
      simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,if_true]
      rcases j with ⟨h,k⟩|⟨h,k⟩ <;> by_cases af : a = f <;> by_cases cf : c = f <;>
        simp [incidence,h,k,af,cf] <;> decide
    rw [parity,map_add,Pi.add_apply,one,ih]; ring

/-- Closed, edge-simple dual walks separate in the original map. The
resulting actual crossing edges coincide exactly with the given walk. -/
theorem cut_of_dual_circuit {a : Face G} {es : List (Edge G)}
    (walk : DualWalk a a es) (nd : es.Nodup) :
    ∃ R : Fin n → Bool, Seam.gateEdges G R = es.toFinset := by
  classical
  have cls : parity es ∈ LinearMap.ker (incidence (left G) (right G))ᵀ.mulVecLin :=
    LinearMap.mem_ker.mpr (funext (fun f => (boundary_walk walk f).trans (sub_self _)))
  obtain ⟨p,hp⟩ := (exactness (K := ZMod 2) G).ge cls
  let R (v : Fin n) := decide (p v = 0)
  refine ⟨R,?_⟩
  ext e
  have jump := congrFun hp e
  rw [incidence_apply,parity_mem nd] at jump
  rw [Seam.gateEdges_iff,List.mem_toFinset]
  have toggle : ∀ a b : ZMod 2, decide (a = 0) ≠ decide (b = 0) ↔ a ≠ b := by decide
  rw [show (R (src G e) ≠ R (dst G e)) ↔ _ from toggle _ _]
  by_cases h : e ∈ es
  · simp only [if_pos h] at jump
    exact ⟨fun _ => h,fun _ eq => by rw [eq,sub_self] at jump; exact zero_ne_one jump⟩
  · simp only [if_neg h] at jump
    simp [h,sub_eq_zero.mp jump]

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.cut_of_dual_circuit
