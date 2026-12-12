import Hobbs.R2.GBase

/-! Compressed cycles, oriented by a list of initial vertices. Each step
uses the indicated row, preserving the distinction between parallel rows. -/
namespace Hobbs.MiddleGraph

def usable (T : Table) (i x y : Nat) : Prop :=
  i < T.length ∧
    let s := T[i]?.getD (0,0,0)
    (s.1 = x ∧ s.2.1 = y) ∨ (s.1 = y ∧ s.2.1 = x)

def follows (T : Table) (root : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | i::I, x::X => usable T i x (X.head?.getD root) ∧ follows T root I X
  | _, _ => False

def Circuit (T : Table) (I : List Nat) : Prop :=
  I.Nodup ∧ ∃ x X, (x::X).Nodup ∧ follows T x I (x::X)

def Cycle (T : Table) (I : List Nat) : Prop :=
  ∃ J, I.Perm J ∧ Circuit T J

def weightAt (T : Table) (i : Nat) : Nat := (T[i]?.getD (0,0,0)).2.2
def massAt (T : Table) (I : List Nat) : Nat := (I.map (weightAt T)).sum
def lowerAt (T : Table) (I : List Nat) : Nat :=
  (I.map fun i => (weightAt T i + 1)/2).sum

def ValidCycles (T : Table) : Prop :=
  ∀ I, Cycle T I → admissible (massAt T I) (lowerAt T I)

end Hobbs.MiddleGraph
