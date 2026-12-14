import Std
namespace CS
-- As plane trees, E is a single root, N u v prepends a child u to v's root.
-- As binary trees, E is empty, N u v has left u and right v.
inductive Tree where
  | E
  | N (u v : Tree)
  deriving DecidableEq, Repr
open Tree
def size : Tree → Nat
 | E => 0
 | N u v => size u + size v + 1
-- Has a leaf among its immediate children.
def red : Tree → Bool
 | E => false
 | N E _ => true
 | N (N _ _) v => red v
def mark : Tree → Nat
 | E => 0
 | N u v => (if red u then 1 else 0) + mark u + mark v
def link : Tree → Tree → Tree
 | E,r => N E r
 | N u v,r => N u (link v r)
def firstCut : Tree → Tree × Tree
 | E => (E,E)
 | N E v => (E,v)
 | N (N a b) v => let (l,r) := firstCut v; (N (N a b) l,r)
def lastCut : Tree → Tree × Tree
 | E => (E,E)
 | N u v => if red v then let (l,r) := lastCut v; (N u l,r) else (E,v)

variable {a b t : Tree}
@[simp] theorem size_link (a b : Tree) :
    size (link a b) = size a + size b + 1 := by
  induction a with
  | E => simp [link,size]
  | N u v _ ih => rw [link,size,size,ih]; omega
@[simp] theorem mark_link (a b : Tree) : mark (link a b) = mark a + mark b := by
  induction a with
  | E => simp [link,mark,red]
  | N u v _ ih => rw [link,mark,mark,ih]; omega
@[simp] theorem red_link (a b : Tree) : red (link a b) = true := by
  induction a with
  | E => rfl
  | N u v _ ih => cases u <;> simp [link,red,ih]

theorem cut_first (h : red t) :
    red (firstCut t).1 = false ∧ link (firstCut t).1 (firstCut t).2 = t := by
  induction t with
  | E => contradiction
  | N u v _ ih =>
    cases u with
    | E => exact ⟨rfl,rfl⟩
    | N a b => simp [firstCut,link,red,(ih h).1,(ih h).2]
theorem first_link (h : red a = false) (b : Tree) : firstCut (link a b) = (a,b) := by
  induction a with
  | E => rfl
  | N u v _ ih =>
    cases u with
    | E => contradiction
    | N a z => simp [link,firstCut,ih h]
theorem cut_last (h : red t) :
    red (lastCut t).2 = false ∧ link (lastCut t).1 (lastCut t).2 = t := by
  induction t with
  | E => contradiction
  | N u v _ ih =>
    cases hv : red v with
    | true => simp [lastCut,hv,link,(ih hv).1,(ih hv).2]
    | false =>
      cases u with
      | E => simp [lastCut,hv,link]
      | N a b => simp [red,hv] at h
theorem last_link (a : Tree) (h : red b = false) : lastCut (link a b) = (a,b) := by
  induction a with
  | E => simp [link,lastCut,h]
  | N u v _ ih => simp [link,lastCut,ih]

theorem red_ne (h : red t) : t ≠ E := by intro e; subst t; contradiction
theorem plain {u v : Tree} (h : red (N u v) = false) : u ≠ E ∧ red v = false := by
  cases u <;> simp_all [red]
theorem red_N (h : a ≠ E) (b : Tree) : red (N a b) = red b := by
  cases a <;> simp_all [red]
theorem last_lt (h : red t) : size (lastCut t).1 < size t := by
  have e := congrArg size (cut_last h).2
  rw [size_link] at e; omega
end CS
