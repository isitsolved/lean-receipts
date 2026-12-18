import Std
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace Marked15
abbrev P := List Nat
def g (i : Nat) := (i/3)*3 + (i+1)%3
def s : P := (List.range 15).map g
def mul (h q : P) := q.map fun i => h[i]!
def e := List.range 15
def h0 : P := [0,3,6,1,9,10,2,12,13,4,5,14,7,8,11]
def h1 : P := [0,3,6,1,9,12,2,11,14,4,13,7,5,10,8]
def p0 : P := [0,2,1,6,8,7,3,5,4,13,12,14,10,9,11]
def p1 : P := [0,2,1,6,8,7,3,5,4,14,13,12,11,10,9]
def checkReal (h p : P) :=
  mul p p == e && mul p h == mul h p && mul p s == mul (mul s s) p
theorem real : checkReal h0 p0 ∧ checkReal h1 p1 := by decide +kernel

/-- 15 is the unmatched sentinel, k is the first unintroduced letter. -/
def visit : Nat → Nat → P → List P
  | 0,k,h => if k==15 && !h.contains 15 then [h] else []
  | n+1,k,h =>
    let i := h.idxOf 15
    if i ≥ k then [] else
    let js := (List.range (min 15 (k+1))).filter fun j => i<j && h[j]! == 15
    js.flatMap fun j =>
      visit n (if j==k then k+3 else k) ((h.set i j).set j i)
def candidates := visit 7 3 (0 :: List.replicate 14 15)
def walk (u : P) : Nat → Nat → P
  | 0,_ => []
  | n+1,i => i :: walk u n u[i]!
def fits (h : P) : Bool :=
  let u := mul h s
  let a := walk u 6 0
  let d := if u[a[5]!]! == 0 then 6 else 9
  let b := walk u d 0
  let j := e.find? fun i => !b.contains i
  match j with
  | none => false
  | some i =>
    let c := walk u (15-d) i
    u[b.getLast!]! == 0 && u[c.getLast!]! == i && (b++c).eraseDups.length == 15
theorem census : candidates.length = 60 := by decide +kernel
theorem survivors : candidates.filter fits = [h0,h1] := by decide +kernel
#print axioms census
#print axioms survivors
#print axioms real
end Marked15
