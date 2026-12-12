import Hobbs.R2.TProof
import Hobbs.R2.Word

/-! A word-indexed system for the long rim. The variables are indexed
by geometric objects, independently of the generating program's column
numbers. An inadmissible query supplies no constraints. -/
namespace Hobbs.RimWord
open Hobbs.Expressions

namespace Model
open Expr
abbrev Pair := Nat × Nat
def p : Expr := var 0
def K : Expr := p + 2
def a (i : Nat) : Expr := var (1+i)
def u (z : Word) (i : Nat) : Expr := var (1+z.order.length+i)
def y (z : Word) (j : Nat) : Expr := var (1+2*z.order.length+j)
def e (z : Word) (i j : Nat) : Expr :=
  var (1+2*z.order.length+z.kinds.length+(max i j)*(max i j-1)/2+min i j)
def dim (z : Word) := 1+2*z.order.length+z.kinds.length+z.order.length*(z.order.length-1)/2
def idx (z : Word) (i : Nat) := name z.order i
def slots (z : Word) (g : Nat) :=
  (List.range z.order.length).filter (fun i => idx z i == g)
def all (z : Word) := List.range z.order.length
def span (z : Word) (i j : Nat) : List Nat :=
  if i < j then (List.range j).drop i else (all z).drop i ++ List.range j
def arc (z : Word) (i j : Nat) : Expr := Expr.sum ((span z i j).map a)
def twice (z : Word) (i j : Nat) : Expr := arc z i j + Expr.sum ((span z i j).map (u z))
def circ (z : Word) := Expr.sum ((all z).map a)
def units (z : Word) := Expr.sum ((all z).map (u z))
def linked (z : Word) (i j : Nat) : Bool :=
  i < z.order.length && j < z.order.length && i != j && idx z i == idx z j

def charge (z : Word) (g : Nat) : Expr :=
  let t := z.kind g
  let l := slots z g
  let r := e z (name l 0) (name l 1)
  if t = 1 then y z g - r else if t = 2 then K - .scale 2 r
  else .scale (t-1) K - y z g

def excess (z : Word) :=
  1 - (K - .scale 2 (circ z) - .scale 2 (units z) +
    Expr.sum ((List.range z.kinds.length).map (charge z)))

def perimeter (z : Word) (g : Nat) : Choices :=
  let l := slots z g
  let a := name l 0
  let b := name l 1
  let c := name l 2
  let d := name l 3
  let h := y z g
  if z.kind g = 3 then [[e z a b + e z b c + e z c a - h]]
  else [[e z a b + e z b c + e z c d + e z d a - h],
        [e z a b + e z b d + e z d c + e z c a - h],
        [e z a c + e z c b + e z b d + e z d a - h]]

def four (z : Word) (g : Nat) : Choices :=
  let l := slots z g
  let a := name l 0
  let b := name l 1
  let c := name l 2
  let d := name l 3
  let diagonals := e z a c + e z b d
  [[diagonals - arc z a b - arc z c d],[diagonals - arc z b c - arc z d a]]

def side (z : Word) (i j : Nat) :=
  let t := e z i j
  [Expr.scale 3 (t+arc z i j) - .scale 4 p+1, Expr.scale 2 p + 1 - (t+arc z j i),
    y z (idx z i) - twice z i j]

/-- For two or three bridges, connectedness of the alternating union
means that none of the selected arcs joins the two ports of one bridge. -/
def phaseOK (z : Word) (arcs : List Pair) : Bool :=
  let ends := arcs.flatMap (fun q => [q.1,q.2])
  let tags := ends.map (idx z)
  (arcs.length == 2 || arcs.length == 3) &&
    ends.all (· < z.order.length) && ends.Nodup &&
    tags.all (fun g => tags.count g == 2) &&
    arcs.all (fun q => idx z q.1 != idx z q.2 &&
      ends.all (fun t => !(span z q.1 q.2).contains t || t == q.1))

def phase (z : Word) (arcs : List Pair) : Expr :=
  let ends := arcs.flatMap (fun q => [q.1,q.2])
  let pairs := (ends.map (idx z)).eraseDups.map fun g =>
    let l := ends.filter (fun i => idx z i == g)
    e z (name l 0) (name l 1)
  Expr.sum pairs + Expr.sum (arcs.map (fun q => arc z q.1 q.2))

def inside (z : Word) (i j g : Nat) : Bool :=
  linked z i j && z.kind (idx z i) == 1 && g < z.kinds.length &&
    g != idx z i && z.kind g == 1 && (slots z g).all ((span z i j).contains ·)

inductive Ask where
  | rim
  | slot (i : Nat)
  | leg (i j : Nat)
  | alt (i j : Nat)
  | triangle (i j k : Nat)
  | tour (g : Nat)
  | tree (g : Nat)
  | outside (i j g : Nat)
  | joint (arcs : List Pair)
  | bill
deriving Repr

abbrev Group := Clause × Choices

def empty : Group := ([],[[]])

def allowed (z : Word) (v : Expr) : Group :=
  ([p+1-v,v-circ z],[[Expr.scale 3 v - .scale 4 p + 1],[Expr.scale 2 p + 1 - v]])

def system (z : Word) (flag : Bool) : Ask → Group
  | .rim => ([4-p,Expr.scale 2 p+1-circ z,Expr.scale 3 (circ z) - .scale 8 p + 1],[[]])
  | .slot i => if i < z.order.length then ([1-a i,-u z i,u z i-a i],[[]]) else empty
  | .leg i j =>
    if linked z i j then
      let l := e z i j
      let x := l+arc z i j
      let v := l+arc z j i
      let pre := [1-l,l-arc z i j,l-arc z j i]
      let two := pre ++ [Expr.scale 2 l-p,p+1-x,p+1-v]
      match z.kind (idx z i) with
      | 1 => (two,[side z i j,side z j i])
      | 2 => (two ++ [Expr.scale 3 x - .scale 4 p + 1,Expr.scale 3 v - .scale 4 p + 1],[[]])
      | _ => (pre,[[]])
    else empty
  | .alt i j => if linked z i j then allowed z (e z i j + arc z i j) else empty
  | .triangle i j k =>
    if linked z i j && linked z i k && j != k && 3 ≤ z.kind (idx z i) then
      ([e z i j - e z i k - e z k j],[[]]) else empty
  | .tour g =>
    if g < z.kinds.length && 3 ≤ z.kind g then
      ([y z g - Expr.scale (z.kind g-1) K + 1],perimeter z g) else empty
  | .tree g => if g < z.kinds.length && z.kind g == 4 then ([],four z g) else empty
  | .outside i j g => if inside z i j g then ([arc z j i - arc z i j + 1],[[]]) else empty
  | .joint arcs => if phaseOK z arcs then allowed z (phase z arcs) else empty
  | .bill => if flag then ([excess z],[[]]) else empty

def test (z : Word) (flag : Bool) (rows : List (Ask × Nat)) : Test Ask :=
  ⟨dim z,rows.map (fun (q,k) => (system z flag q).1[k]?.getD 0),
    fun q => (system z flag q).2⟩

def Accepts (z : Word) (flag : Bool) (x : Nat → Int) :=
  ∀ q, Satisfied x (system z flag q).1 ∧ Covers x (system z flag q).2

def Possible (z : Word) (flag : Bool) : Prop :=
  ∃ x, Bounded (dim z) x ∧ Accepts z flag x

theorem exclude (z : Word) (flag : Bool) (rs : List (Ask × Nat)) (t : Proof Ask)
    (ok : (test z flag rs).check t = true) : ¬ Possible z flag := by
  rintro ⟨x,bd,h⟩
  apply Test.impossible (test z flag rs) t ok
  refine ⟨x,bd,?_,fun q => (h q).2⟩
  intro a ha
  obtain ⟨⟨q,i⟩,_,rfl⟩ := List.mem_map.mp ha
  change Expr.eval x ((system z flag q).1[i]?.getD 0) ≤ 0
  cases hq : (system z flag q).1[i]? with
  | none => exact Int.le_refl _
  | some e => exact (h q).1 e (List.mem_of_getElem? hq)

def Refuted (ts : List (Word × Bool)) := ∀ t ∈ ts, ¬ Possible t.1 t.2

theorem cons {z : Word} {b : Bool} {ts : List (Word × Bool)}
    (h : ¬ Possible z b) (rest : Refuted ts) : Refuted ((z,b)::ts) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|m
  · exact h
  · exact rest _ m

#print axioms exclude
end Model
end Hobbs.RimWord
