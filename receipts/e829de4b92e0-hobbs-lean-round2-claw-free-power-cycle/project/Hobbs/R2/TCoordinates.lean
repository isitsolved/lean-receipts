import Hobbs.R2.TTransfer
import Hobbs.R2.GCircuit

/-! Interpretation of the transition proof in actual segment weights. -/
namespace Hobbs.MiddleGraph
open Hobbs.Expressions

theorem follows_bounds {T : Table} {r : Nat} {I X : List Nat}
    (h : follows T r I X) : ∀ i ∈ I, i < T.length := by
  induction I generalizing X with
  | nil => simp
  | cons a L ih =>
    cases X with
    | nil => contradiction
    | cons b X =>
      rw [follows] at h
      intro i hi
      rcases List.mem_cons.mp hi with e|m
      · subst i; exact h.1.1
      · exact ih h.2 i m

theorem Cycle.bounds {T : Table} {I} (h : Cycle T I) : ∀ i ∈ I, i < T.length := by
  obtain ⟨_,p,_,_,_,_,f⟩ := h
  exact fun i hi => follows_bounds f i (p.mem_iff.mp hi)

def coords (T : Table) (i : Nat) : Int :=
  if i < T.length then weightAt T i
  else if i < 2*T.length then ((weightAt T (i-T.length) + 1)/2 : Nat) else 0

theorem coords_lo (T : Table) {i} (h : i < T.length) :
    coords T i = (weightAt T i : Int) := by simp [coords,h]

theorem coords_hi (T : Table) {i} (h : i < T.length) :
    coords T (T.length+i) = (((weightAt T i + 1)/2 : Nat) : Int) := by
  simp [coords,show ¬ T.length+i < T.length by omega, show T.length+i < 2*T.length by omega]

namespace Plan
variable {T : Table} {z : Plan} {c : Band}

theorem read_weight (h : ∀ i ∈ c, i < T.length) :
    (weight c).eval (coords T) = (massAt T c : Int) := by
  induction c with
  | nil => rfl
  | cons i I ih =>
    have hi := h i List.mem_cons_self
    have hI := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    change coords T i + (weight I).eval (coords T) = _
    rw [coords_lo T hi,hI]
    simp [massAt]

theorem read_total (h : ∀ i ∈ c, i < T.length) :
    (total T.length c).eval (coords T) = (massAt T c : Int) + lowerAt T c := by
  have aux : (Expr.sum (c.map (fun i => Expr.var (T.length+i)))).eval (coords T) =
      (lowerAt T c : Int) := by
    induction c with
    | nil => rfl
    | cons i I ih =>
      have hi := h i List.mem_cons_self
      have hI := ih (fun j m => h j (List.mem_cons_of_mem _ m))
      change coords T (T.length+i) +
        (Expr.sum (I.map (fun j => Expr.var (T.length+j)))).eval (coords T) = _
      rw [coords_hi T hi,hI]
      simp [lowerAt]
  change (weight c).eval (coords T) + _ = _
  rw [read_weight h,aux]

structure Instance (z : Plan) (T : Table) : Prop where
  len : z.n = T.length
  positive : ∀ i < T.length, 0 < weightAt T i
  valid : ValidCycles T
  inherited : ∀ c ∈ z.old, Cycle T c ∧ (c ∈ z.low ↔ massAt T c ≤ 20)
  added : ∀ c ∈ z.fresh, Cycle T c
  newShort : ∃ c ∈ z.fresh, massAt T c ≤ 20

theorem Instance.data (u : Instance z T) : Data z (coords T) := by
  constructor
  · rw [u.len]
    intro i h
    simp [coords,show ¬ i < T.length by omega,show ¬ i < 2*T.length by omega]
  · rw [u.len]
    intro i hi
    rw [coords_lo T hi,coords_hi T hi]
    have := u.positive i hi
    omega
  · intro c hc
    obtain ⟨cy,low⟩ := u.inherited c hc
    have ok := u.valid c cy
    unfold admissible at ok
    rw [read_weight cy.bounds,u.len,read_total cy.bounds]
    split
    · rename_i m
      have := low.mp m
      omega
    · rename_i m
      have := mt low.mpr m
      omega
  · intro c hc
    have cy := u.added c hc
    have ok := u.valid c cy
    unfold admissible at ok
    rw [read_weight cy.bounds,u.len,read_total cy.bounds]
    omega
  · obtain ⟨c,m,h⟩ := u.newShort
    exact ⟨c,m,by rw [read_weight (u.added c m).bounds]; omega⟩

theorem outcomes (ok : ¬ z.test.Feasible) (u : Instance z T) :
    ∃ r ∈ z.targets, ∀ c ∈ z.fresh, c ∈ r ↔ massAt T c ≤ 20 := by
  obtain ⟨r,m,h⟩ := transfer ok u.data
  refine ⟨r,m,fun c e => ?_⟩
  rw [h c e,read_weight (u.added c e).bounds]
  omega

#print axioms outcomes
end Plan
end Hobbs.MiddleGraph
