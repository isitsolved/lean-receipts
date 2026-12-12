import Hobbs.R2.GCircuit

/-! Invariants of an unoriented segment table. Branch numbers and row
indices range over initial intervals. The last position is not assumed to
be fixed by a general relabelling. -/
namespace Hobbs.MiddleGraph

def NewShort (T : Table) : Prop :=
  ∃ I, Circuit T I ∧ I.head? = some (T.length-1) ∧ massAt T I ≤ 20

def fromAt (T : Table) (i : Nat) := (T[i]?.getD (0,0,0)).1
def toAt (T : Table) (i : Nat) := (T[i]?.getD (0,0,0)).2.1

def Meets (T : Table) (i j : Nat) : Prop :=
  fromAt T i = fromAt T j ∨ fromAt T i = toAt T j ∨
  toAt T i = fromAt T j ∨ toAt T i = toAt T j

def Eligible (T : Table) (i : Nat) : Prop :=
  i < T.length ∧ weightAt T i ≤ 3 ∧
  ∀ I, Cycle T I → massAt T I ≤ 20 → (∃ j ∈ I, Meets T i j) → i ∈ I

def Numbered (T : Table) (n : Nat) : Prop :=
  ∀ i < T.length, fromAt T i < n ∧ toAt T i < n

structure Relabel (T U : Table) (n : Nat) where
  vert : Nat → Nat
  edge : Nat → Nat
  vperm : ((List.range n).map vert).Perm (List.range n)
  eperm : ((List.range T.length).map edge).Perm (List.range U.length)
  numbered : Numbered T n
  same : ∀ i < T.length, usable U (edge i) (vert (fromAt T i)) (vert (toAt T i)) ∧
    weightAt U (edge i) = weightAt T i

end Hobbs.MiddleGraph
