import HeZhangSphere.FourCircuit

namespace HeZhang.FacialMap.Sphere.Disk
open Seam Matrix
open scoped Matrix
variable {n : ℕ} {G : Map n}

/-- Dual adjacency along an actual edge of a specified primal cut. -/
def RimAdjacent (R : Fin n → Bool) (a b : Face G) :=
  ∃ e ∈ gateEdges G R, (left G e = a ∧ right G e = b) ∨
    (left G e = b ∧ right G e = a)

private theorem primal_shore_constant {R S : Fin n → Bool} (p : Fin n → ZMod 2)
    (same : ∀ e : Edge G, R (src G e) = R (dst G e) → p (src G e) = p (dst G e))
    {b : Bool} {x y : Fin n} (hx : S x = true) (hy : S y = true)
    (sign : ∀ u, S u = true → R u = b)
    (conn : (shoreGraph G S).Preconnected) : p x = p y := by
  have walkStep {u v} (adj : v ∈ G.neighbors u) (eq : R u = R v) : p u = p v := by
    let d := dartOf G adj
    have h (q : Dart G) : R q.val.1 = R q.val.2 → p q.val.1 = p q.val.2 := by
      obtain ⟨e,rfl⟩ := (orientations G).surjective q
      cases e with
      | inl e => exact same e
      | inr e => exact fun h => (same e h.symm).symm
    exact h d eq
  have along {u v} (w : (shoreGraph G S).Walk u v) : p u.val = p v.val := by
    induction w with
    | nil => rfl
    | @cons u v w e path ih =>
      exact (walkStep e ((sign _ u.property).trans (sign _ v.property).symm)).trans ih
  obtain ⟨w⟩ := conn ⟨x,hx⟩ ⟨y,hy⟩
  exact along w

/-- The dual edges crossing a primal bond form a connected subgraph.
This follows by restricting its binary incidence vector to a single dual
component and using spherical exactness on the restricted vector. -/
theorem dual_rim_connected (R : Fin n → Bool)
    (ct : (shoreGraph G R).Preconnected) (cf : (shoreGraph G (fun x => !R x)).Preconnected)
    {e : Edge G} (eg : e ∈ gateEdges G R) :
    ∀ d ∈ gateEdges G R,
      Reach (RimAdjacent (G := G) R) [] (left G e) (left G d) ∧
      Reach (RimAdjacent (G := G) R) [] (left G e) (right G d) := by
  classical
  let A := incidence (K := ZMod 2) (src G) (dst G)
  let B := incidence (K := ZMod 2) (left G) (right G)
  let T (f : Face G) := Reach (RimAdjacent (G := G) R) [] (left G e) f
  have base : T (left G e) := Reach.start (by simp)
  have together {d : Edge G} (dg : d ∈ gateEdges G R) : T (left G d) ↔ T (right G d) :=
    ⟨fun h => Reach.step h ⟨d,dg,Or.inl ⟨rfl,rfl⟩⟩ (by simp),
     fun h => Reach.step h ⟨d,dg,Or.inr ⟨rfl,rfl⟩⟩ (by simp)⟩
  let phi (v : Fin n) : ZMod 2 := if R v then 1 else 0
  let w := A.mulVecLin phi
  have body (d : Edge G) : w d = if d ∈ gateEdges G R then 1 else 0 := by
    rw [show w d = phi (src G d) - phi (dst G d) from incidence_apply _ _ _ _]
    cases l : R (src G d) <;> cases r : R (dst G d) <;> simp [gateEdges_iff,phi,l,r]
  have wc : Bᵀ.mulVecLin w = 0 :=
    LinearMap.mem_ker.mp ((exactness (K := ZMod 2) G).le (LinearMap.mem_range_self _ phi))
  let z (d : Edge G) := if T (left G d) then w d else 0
  have restricted : z ∈ LinearMap.ker Bᵀ.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext f
    have point (d : Edge G) : B d f * z d = if T f then B d f * w d else 0 := by
      by_cases dg : d ∈ gateEdges G R
      · by_cases l : left G d = f
        · rw [←l]; by_cases rr : T (left G d) <;> simp [z,rr]
        · by_cases r : right G d = f
          · rw [←r]; by_cases rr : T (left G d)
            · simp [z,rr,(together dg).1 rr]
            · have no : ¬ T (right G d) := fun h => rr ((together dg).2 h)
              simp [z,rr,no]
          · simp [B,incidence,l,r]
      · have zero : w d = 0 := by simp [body,dg]
        simp [z,zero]
    have wZero := congrFun wc f
    change (∑ d : Edge G, B d f * w d) = 0 at wZero
    change (∑ d : Edge G, B d f * z d) = 0
    simp_rw [point]
    by_cases h : T f <;> simp [h,wZero]
  obtain ⟨p,hp⟩ := (exactness (K := ZMod 2) G).ge restricted
  have jump (d : Edge G) : p (src G d) - p (dst G d) = z d := by
    simpa only [incidence_apply] using congrFun hp d
  have same (d : Edge G) (h : R (src G d) = R (dst G d)) : p (src G d) = p (dst G d) := by
    apply sub_eq_zero.mp
    rw [jump]
    simp [z,show w d = 0 by simp [body,gateEdges_iff,h]]
  have atE : z e = 1 := by simp [z,base,body,eg]
  have orient (d : Edge G) (h : d ∈ gateEdges G R) :
      ∃ u v : Fin n, R u = true ∧ R v = false ∧ z d = p u - p v := by
    have ne := (gateEdges_iff d).mp h
    cases l : R (src G d) <;> cases r : R (dst G d) <;> try exact False.elim (ne (l.trans r.symm))
    · refine ⟨dst G d,src G d,r,l,?_⟩
      rw [←jump]
      exact (by decide : ∀ a b : ZMod 2, a-b = b-a) _ _
    · exact ⟨src G d,dst G d,l,r,(jump d).symm⟩
  have neg (u : Fin n) : (!R u) = true ↔ R u = false := by simp
  obtain ⟨u,v,ut,vf,ep⟩ := orient e eg
  intro d dg
  obtain ⟨a,b,at',bt,dp⟩ := orient d dg
  have e' : z d = 1 := by
    rw [dp,primal_shore_constant p same at' ut (fun _ h => h) ct,
      primal_shore_constant p same ((neg b).mpr bt) ((neg v).mpr vf) (fun u => (neg u).mp) cf,←ep,atE]
  have reached : T (left G d) := by
    by_cases no : T (left G d)
    · exact no
    · simp [z,no] at e'
  exact ⟨reached,(together dg).1 reached⟩

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.dual_rim_connected
