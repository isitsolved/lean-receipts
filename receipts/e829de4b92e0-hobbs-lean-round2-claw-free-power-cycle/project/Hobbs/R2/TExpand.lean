import Hobbs.R2.GRelabel

/-! Ordered subdivision for two cuts in a segment table. The second
coordinate is always measured from the initial endpoint of its old row. -/
namespace Hobbs.MiddleGraph

def expand (T : Table) (k i j l d e : Nat) : Table :=
  cutAt (cutAt T k i l) (k+1) (j+1) (if i = j then d-l else d) ++ [(k,k+1,e)]

def Sites (T : Table) (i j l d : Nat) : Prop :=
  i ≤ j ∧ j < T.length ∧ 0 < l ∧ l < weightAt T i ∧ 0 < d ∧ d < weightAt T j ∧
    (i = j → l < d)


def GoodExpand (T : Table) (_k i j l d e : Nat) : Prop :=
  Sites T i j l d ∧ 1 ≤ e ∧ e ≤ 19

theorem cut_exact (A B : Table) (P : Row) (k l : Nat) :
    cutAt (A ++ P::B) k A.length l = A ++ cutRow k l P ++ B := by
  simp [cutAt]

theorem expand_same (A B : Table) (P : Row) (k i j l d e : Nat)
    (hi : i = A.length) (hj : j = i) (h : l < d) :
    expand (A ++ P::B) k i j l d e =
      A ++ [(P.1,k,l),(k,k+1,d-l),(k+1,P.2.1,P.2.2-d)] ++ B ++ [(k,k+1,e)] := by
  subst j i
  rw [expand,cut_exact, if_pos rfl]
  have second : A.length+1 = (A ++ [(P.1,k,l)]).length := by simp
  rw [second]
  have eq : A ++ cutRow k l P ++ B = (A ++ [(P.1,k,l)]) ++ (k,P.2.1,P.2.2-l)::B := by
    simp [cutRow]
  rw [eq,cut_exact]
  simp [cutRow, show P.2.2 - l - (d-l) = P.2.2-d by omega]

theorem expand_diff (A B C : Table) (P Q : Row) (k i j l d e : Nat)
    (hi : i = A.length) (hj : j = i+1+B.length) :
    expand (A ++ P::(B ++ Q::C)) k i j l d e =
      A ++ cutRow k l P ++ B ++ cutRow (k+1) d Q ++ C ++ [(k,k+1,e)] := by
  subst j i
  rw [expand,cut_exact,if_neg (by omega)]
  have second : A.length+1+B.length+1 = (A ++ cutRow k l P ++ B).length := by
    simp [cutRow]
    omega
  rw [second,← List.append_assoc,cut_exact]

end Hobbs.MiddleGraph
