import HeZhangSphere.CutLevel

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped Matrix
variable {n : ℕ} {G : Map n}

def BondEdge (s : Face G → Bool) (e : Edge G) := s (left G e) ≠ s (right G e)

def BoundaryAdjacent (s : Face G → Bool) (u v : Fin n) :=
  ∃ e : Edge G, BondEdge s e ∧
    ((src G e = u ∧ dst G e = v) ∨ (src G e = v ∧ dst G e = u))

private theorem dual_shore_constant {P : Type} {s : Face G → Bool} {b : Bool} (val : Face G → P)
    (conn : ConnectedSide (fun f => s f = b))
    (step : ∀ e : Edge G, s (left G e) = s (right G e) → val (left G e) = val (right G e))
    {x y : Face G} (sx : s x = b) (sy : s y = b) : val x = val y := by
  have calcSide {p q : Face G} (adj : Adjacent p q) (eq : s p = s q) : val p = val q := by
    obtain ⟨d,rfl,rfl⟩ := adj
    obtain ⟨e,rfl⟩ := (orientations G).surjective d
    cases e with
    | inl e => exact step e eq
    | inr e => exact (step e eq.symm).symm
  have w := conn x sx y sy
  induction w with
  | nil => rfl
  | snoc prev adj mem ih => exact (ih prev.last).trans (calcSide adj (prev.last.trans mem.symm))

/-- The actual primal edges crossing a connected dual bond are connected
through their endpoints. Restricting an F₂ circulation to one component
still gives a circulation, whose dual potential must be constant on
each of the two shores. -/
theorem bond_boundary_connected (s : Face G → Bool)
    (ct : ConnectedSide (fun f => s f = true)) (cf : ConnectedSide (fun f => s f = false))
    {e : Edge G} (cross : BondEdge s e) :
    ∀ (d : Edge G), BondEdge s d →
      Reach (BoundaryAdjacent s) [] (src G e) (src G d) ∧
      Reach (BoundaryAdjacent s) [] (src G e) (dst G d) := by
  classical
  let A := incidence (K := ZMod 2) (src G) (dst G)
  let B := incidence (K := ZMod 2) (left G) (right G)
  let R (v : Fin n) := Reach (BoundaryAdjacent s) [] (src G e) v
  have base : R (src G e) := Reach.start (by simp)
  have together {d : Edge G} (gate : BondEdge s d) : R (src G d) ↔ R (dst G d) :=
    ⟨fun h => Reach.step h ⟨d,gate,Or.inl ⟨rfl,rfl⟩⟩ (by simp),
     fun h => Reach.step h ⟨d,gate,Or.inr ⟨rfl,rfl⟩⟩ (by simp)⟩
  let phi (f : Face G) : ZMod 2 := if s f then 1 else 0
  let w (d : Edge G) := B.mulVecLin phi d
  have body (d : Edge G) : w d = if BondEdge s d then 1 else 0 := by
    rw [show w d = phi (left G d) - phi (right G d) from incidence_apply _ _ _ _]
    cases l : s (left G d) <;> cases r : s (right G d) <;> simp [BondEdge,phi,l,r]
  have wc : Aᵀ.mulVecLin w = 0 :=
    LinearMap.mem_ker.mp ((dual_exactness (K := ZMod 2) G).le (LinearMap.mem_range_self _ phi))
  let z (d : Edge G) := if R (src G d) then w d else 0
  have restricted : z ∈ LinearMap.ker Aᵀ.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext v
    have point (d : Edge G) : A d v * z d = if R v then A d v * w d else 0 := by
      by_cases gate : BondEdge s d
      · by_cases l : src G d = v
        · rw [←l]; by_cases rr : R (src G d) <;> simp [z,rr]
        · by_cases r : dst G d = v
          · rw [←r]; by_cases rr : R (src G d)
            · simp [z,rr,(together gate).1 rr]
            · have no : ¬ R (dst G d) := fun h => rr ((together gate).2 h)
              simp [z,rr,no]
          · simp [A,incidence,l,r]
      · have zero : w d = 0 := by simp [body,gate]
        simp [z,zero]
    have wZero := congrFun wc v
    change (∑ d : Edge G, A d v * w d) = 0 at wZero
    change (∑ d : Edge G, A d v * z d) = 0
    simp_rw [point]
    by_cases h : R v <;> simp [h,wZero]
  obtain ⟨p,hp⟩ := (dual_exactness (K := ZMod 2) G).ge restricted
  have jump (d : Edge G) : p (left G d) - p (right G d) = z d := by
    simpa only [incidence_apply] using congrFun hp d
  have same (d : Edge G) (h : s (left G d) = s (right G d)) : p (left G d) = p (right G d) := by
    apply sub_eq_zero.mp
    rw [jump]
    simp [z,show w d = 0 by simp [body,BondEdge,h]]
  have atE : z e = 1 := by simp [z,base,body,cross]
  have orient (d : Edge G) (h : BondEdge s d) :
      ∃ u v : Face G, s u = true ∧ s v = false ∧ z d = p u - p v := by
    unfold BondEdge at h
    cases l : s (left G d) <;> cases r : s (right G d) <;> try exact False.elim (h (l.trans r.symm))
    · refine ⟨right G d,left G d,r,l,?_⟩
      rw [←jump]
      exact (by decide : ∀ a b : ZMod 2, a-b = b-a) _ _
    · exact ⟨left G d,right G d,l,r,(jump d).symm⟩
  obtain ⟨u,v,ut,vf,ep⟩ := orient e cross
  intro d hd
  obtain ⟨a,b,at',bt,dp⟩ := orient d hd
  have e' : z d = 1 := by
    rw [dp,dual_shore_constant p ct same at' ut,dual_shore_constant p cf same bt vf,←ep,atE]
  have reached : R (src G d) := by
    by_cases no : R (src G d)
    · exact no
    · simp [z,no] at e'
  exact ⟨reached,(together hd).1 reached⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.bond_boundary_connected
