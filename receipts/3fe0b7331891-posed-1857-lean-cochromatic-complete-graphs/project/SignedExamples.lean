import Mathlib.Tactic

/-! Two signings of the complete graph on eight vertices. The Boolean value
`true` denotes a negative edge. All other edges are positive. -/
namespace SignedExample

abbrev V := Fin 8
abbrev Signing := V → V → Bool

private def edgeList (edges : List (ℕ × ℕ)) (i j : V) : Bool :=
  edges.contains (min i.val j.val,max i.val j.val)

def first : Signing := edgeList [(1,5),(2,6),(3,6),(1,7),(2,7),(4,7),(5,7),(6,7)]
def second : Signing := edgeList [(1,5),(2,6),(3,6),(2,7),(3,7),(4,7)]

theorem first_symm (i j : V) : first i j = first j i := by simp [first,edgeList,min_comm,max_comm]
theorem second_symm (i j : V) : second i j = second j i := by simp [second,edgeList,min_comm,max_comm]

end SignedExample
