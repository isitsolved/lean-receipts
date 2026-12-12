import Hobbs.R2.TMap
import Hobbs.R2.TPatterns

namespace Hobbs.MiddleGraph
variable {k i j a b : Nat} {D : Pattern} {z : Plan}

def patterns : List Pattern :=
  [d00,d01,d02,d03,d04,d05,d06,d07,d08,d09,d10,d11]

def Recognized (k : Nat) (U : Table) : Prop :=
  ∃ D ∈ patterns, 2*D.rows.length = 3*k ∧ ∃ T, Fits D T ∧ Nonempty (Relabel T U k)

def Allowed (D : Pattern) (k i j : Nat) : Prop :=
  ∀ {T : Table} {l d e : Nat}, Fits D T → GoodExpand T k i j l d e →
    ValidCycles (expand T k i j l d e) → NewShort (expand T k i j l d e) →
    Recognized (k+2) (expand T k i j l d e)

def successors (D : Pattern) (k i j : Nat) (z : Plan) (s : List (Nat × Change)) : Bool :=
  z.targets.all fun F => s.any fun (u,f) => match patterns[u]? with
    | none => false
    | some W => 2*W.rows.length == 3*(k+2) && f.respects (k+2) W (daughter D k i j z F)

theorem step_ok (ok : Checks D k i j z) (solved : ¬ z.test.Feasible)
    (s : List (Nat × Change)) (h : successors D k i j z s = true) :
    Allowed D k i j := by
  intro T l d e shape g valid new
  obtain ⟨F,hF,fit⟩ := advance shape ok solved g valid new
  obtain ⟨⟨u,f⟩,_,r⟩ := List.any_eq_true.mp (List.all_eq_true.mp h F hF)
  dsimp only at r
  split at r
  · contradiction
  · rename_i W hw
    obtain ⟨n,q⟩ := Bool.and_eq_true_iff.mp r
    obtain ⟨U,b,p,_⟩ := f.preserving q fit
    exact ⟨W,List.mem_of_getElem? hw,eq_of_beq n,U,b,⟨p⟩⟩

abbrev Pairs := List (Nat × Nat)
def Ready (D : Pattern) (k : Nat) (p : Pairs) : Prop :=
  ∀ u ∈ p, Allowed D k u.1 u.2

theorem Ready.cons {p : Pairs} (a : Allowed D k i j) (h : Ready D k p) :
    Ready D k ((i,j)::p) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|m
  · exact a
  · exact h _ m
theorem Ready.nil : Ready D k [] := by simp [Ready]

abbrev Entry := Nat × Nat × Change

def selectEntry (xs : List Entry) (a b : Nat) (n : Nat) :=
  xs[a*n-(a*(a+1))/2+b]?.getD (0,0,⟨[],[]⟩)

def coversPairs (D : Pattern) (k : Nat) (p : Pairs) (xs : List Entry) : Bool :=
  let n := D.rows.length
  (List.range n).all fun a => (List.range n).all fun b =>
    if b < a then true else
    let (i,j,s) := selectEntry xs a b n
    p.contains (i,j) && i ≤ j && j < n &&
      ((s.de i == a && s.de j == b) || (s.de i == b && s.de j == a)) &&
      s.respects k D D

def Via (D : Pattern) (k a b : Nat) : Prop :=
  ∃ i j s, Allowed D k i j ∧ i ≤ j ∧ j < D.rows.length ∧
    ((Change.de s i = a ∧ s.de j = b) ∨ (s.de i = b ∧ s.de j = a)) ∧
    s.respects k D D = true

def Cover (D : Pattern) (k : Nat) : Prop :=
  ∀ a b, a < D.rows.length → b < D.rows.length → Via D k a b

theorem cover_ok {p : Pairs} (ok : Ready D k p) (xs : List Entry)
    (v : coversPairs D k p xs = true) : Cover D k := by
  have ordered (a b : Nat) (ha : a < D.rows.length) (hb : b < D.rows.length)
      (ab : a ≤ b) : Via D k a b := by
    have m := List.all_eq_true.mp (List.all_eq_true.mp v a (List.mem_range.mpr ha))
      b (List.mem_range.mpr hb)
    simp only [if_neg (show ¬ b < a by omega),Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,List.contains_iff_mem,beq_iff_eq] at m
    obtain ⟨⟨⟨⟨inP,le⟩,lt⟩,pair⟩,f⟩ := m
    exact ⟨_,_,_,ok _ inP,le,lt,pair,f⟩
  intro a b ha hb
  by_cases ab : a ≤ b
  · exact ordered a b ha hb ab
  · obtain ⟨i,j,s,g,h,l,t,r⟩ := ordered b a hb ha (by omega)
    exact ⟨i,j,s,g,h,l,t.symm,r⟩

end Hobbs.MiddleGraph
