import Std

/-! Section G. A compressed segment table with multiplicities. Rows are
ordered triples (initial branch, terminal branch, total weight). The
first cut uses an index of the old table, the second an index of the
table already containing the first cut. -/
namespace Hobbs.MiddleGraph

abbrev Row := Nat × Nat × Nat
abbrev Table := List Row

def cutRow (k d : Nat) (s : Row) : Table :=
  [(s.1,k,d),(k,s.2.1,s.2.2-d)]

def cutAt (T : Table) (k i d : Nat) : Table :=
  T.take i ++ cutRow k d (T[i]?.getD (0,0,0)) ++ T.drop (i+1)

def LegalCut (T : Table) (i d : Nat) : Prop :=
  i < T.length ∧ 0 < d ∧ d < (T[i]?.getD (0,0,0)).2.2

def Cut (T U : Table) (k : Nat) : Prop :=
  ∃ i d, LegalCut T i d ∧ U = cutAt T k i d

def AddEar (T U : Table) (k : Nat) : Prop :=
  ∃ A B : Table, ∃ e : Nat, Cut T A k ∧ Cut A B (k+1) ∧ 1 ≤ e ∧ e ≤ 19 ∧
    U = B ++ [(k,k+1,e)]

def theta (a b c : Nat) : Table := [(0,1,a),(0,1,b),(0,1,c)]

def lowerEdges (T : Table) : Nat := (T.map fun s => (s.2.2+1)/2).sum

def admissible (m h : Nat) : Prop :=
  (17 ≤ m ∧ m ≤ 20 ∧ m+h ≤ 31) ∨ (33 ≤ m ∧ m ≤ 42)

end Hobbs.MiddleGraph
