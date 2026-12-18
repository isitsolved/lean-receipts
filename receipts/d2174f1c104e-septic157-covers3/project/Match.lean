import Std

namespace LocalMatch
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- Entries use the binary basis (1,u,u²) with u³=u+1.
def shift (a : Nat) : Nat := (a*2)%8 ^^^ (if a < 4 then 0 else 3)
def mul (a b : Nat) : Nat :=
  (if b%2==1 then a else 0) ^^^ (if b/2%2==1 then shift a else 0) ^^^
  (if b/4%2==1 then shift (shift a) else 0)
def sq (a : Nat) := mul a a
def pow (a : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => mul a (pow a n)
def units : List Nat := [1,2,3,4,5,6,7]
def orientations : List Nat := [1,2,4,6,5,3]

-- A quartic row is [a,e,c,d] with implicit leading coefficient one.
abbrev Row := List Nat
abbrev Table := List Row
def T3 : List (List Nat) := [[5,4,2,6],[2,3,6,5],[5,4,3,2],[3,2,4,1],[0,2,7,4],[7,6,4,4],[6,3,2,2],[3,2,6,6],[5,3,5,1],[6,7,7,5],[7,4,4,2],[3,5,0,7],[5,4,3,5],[1,4,3,7],[1,2,6,1],[6,3,1,7],[4,7,5,4],[4,6,1,1],[1,2,7,5],[7,5,7,1],[4,2,3,1],[6,2,1,1],[5,5,7,2],[5,4,2,2],[1,6,4,1],[4,5,2,7],[4,5,1,2],[7,6,5,4],[2,4,1,1]]
def T5 : List (List Nat) := [[0,7,0,6],[0,4,0,5],[4,4,5,2],[4,1,5,7],[6,3,2,5],[1,2,0,7],[0,0,0,4],[7,1,1,7],[1,3,6,4],[0,3,5,3],[4,3,5,2],[5,7,0,5],[0,6,0,5],[5,7,6,1],[2,5,2,5],[3,7,7,6],[5,5,3,2],[0,6,7,3],[4,1,4,2],[3,4,1,7],[5,6,5,1],[6,4,2,2],[0,0,0,3],[2,5,2,1],[7,7,0,4],[4,6,6,3],[2,1,2,6],[6,3,6,3],[6,3,6,1],[2,2,3,7],[6,7,6,3],[3,3,3,3],[4,2,7,7],[2,7,2,3],[5,3,5,6],[0,2,2,2],[4,4,1,4],[4,4,6,3],[2,3,4,6],[0,6,3,5],[4,6,7,2],[3,1,0,6],[1,6,7,2],[3,5,6,2],[0,4,5,7],[6,7,0,2],[4,5,4,3],[2,6,0,4],[4,7,3,3],[6,3,3,4],[5,2,5,4],[2,3,7,1],[7,5,0,3],[1,4,7,3],[0,3,0,4],[0,6,6,7],[6,2,0,1],[2,7,2,1],[7,4,7,6],[2,4,2,6],[1,6,3,1],[7,3,2,1],[3,6,4,1],[6,5,6,7],[2,2,4,7],[4,6,5,2],[2,6,5,1],[2,2,5,6],[5,4,5,6],[3,5,0,6],[0,7,0,1],[5,7,7,3],[4,6,3,1],[0,2,6,1],[2,4,6,4],[4,6,7,4],[6,3,6,5],[2,3,2,5],[3,2,0,3],[0,5,1,2],[3,5,5,7],[5,6,2,1],[4,2,0,6],[0,3,4,4],[6,3,5,5],[7,5,6,3],[0,3,3,7],[0,7,1,6],[4,7,4,3],[3,4,3,1],[4,4,3,6],[0,3,4,6],[4,6,4,2],[5,5,0,4],[2,2,7,4],[7,7,1,5],[1,3,2,5],[6,6,1,6],[4,2,0,6],[4,3,4,5],[0,7,5,5],[6,4,3,3],[1,5,5,1],[6,6,7,4],[2,2,6,2],[0,5,0,6],[3,3,7,6],[4,7,4,2],[1,1,1,4],[0,6,7,3],[5,3,7,7],[6,5,4,3],[6,3,3,6],[1,5,6,2],[0,7,2,4],[7,5,3,3],[3,2,5,6],[7,4,0,1],[6,5,6,1],[5,5,4,2],[7,6,6,3],[2,4,5,2],[4,4,1,6],[6,4,6,3],[1,7,0,4],[1,7,5,1],[3,3,1,7],[4,6,2,2],[4,2,4,7]]
def target3 : Row := [1,0,2,1]
def target5 : Row := [1,2,7,1]

-- Synthetic division by X + l in characteristic two.
structure Quotient where
  a : Nat
  b : Nat
  d : Nat
  rem : Nat

def divide (f : Row) (l : Nat) : Quotient :=
  let a := f[0]! ^^^ l
  let b := f[1]! ^^^ mul a l
  let d := f[2]! ^^^ mul b l
  ⟨a,b,d,f[3]! ^^^ mul d l⟩

def factors (t : Table) : List (Nat × Nat) :=
  (List.range t.length).flatMap fun i =>
    (units.filter fun l => (divide t[i]! l).rem == 0).map fun l => (i,l)

-- The scale s=d²=d^(-5) makes the cubic determinant one.
-- For k=-j mod 7 first dualize the normalized cubic, then apply j=1,2,4.
def oriented (q : Quotient) (k : Nat) : Row :=
  let s := sq q.d
  let a := mul q.a s
  let b := mul q.b (sq s)
  let d := mul q.d (mul (sq s) s)
  if k==1 || k==2 || k==4 then [1,pow a k,pow b k,pow d k]
  else [1,pow b (7-k),pow a (7-k),pow d (7-k)]

def scaled (q : Quotient) (l k : Nat) := pow (mul l (sq q.d)) k
abbrev Hit := Nat × Nat × Nat × Nat

-- Entries record (zero-based index, orientation, original root, normalized root).
def hits (t : Table) (target : Row) : List Hit :=
  (factors t).flatMap fun (i,l) =>
    let q := divide t[i]! l
    (orientations.filter fun k => oriented q k == target).map
      fun k => (i,k,l,scaled q l k)

def valid (t : Table) := t.all fun f =>
  f.length==4 && f.all (· < 8) && f[3]! != 0

def evalCubic (f : Row) (l : Nat) :=
  mul (mul (l ^^^ f[1]!) l ^^^ f[2]!) l ^^^ f[3]!

theorem normalization : units.all (fun d =>
    mul (sq d) (pow d 5)==1 && mul d (mul (sq (sq d)) (sq d))==1) := by
  decide +kernel

theorem data : T3.length=29 ∧ T5.length=129 ∧ valid T3 ∧ valid T5 ∧
    (List.range 8).all (fun l => evalCubic target3 l != 0 && evalCubic target5 l != 0) := by
  decide +kernel

theorem at3 : hits T3 target3 =
    [(5,6,1,3),(7,3,1,3),(12,4,5,3),(13,1,1,3),(18,2,1,3),(23,5,1,3)] := by
  decide +kernel

theorem at5 : hits T5 target5 =
    [(8,1,5,7),(32,6,2,7),(34,2,4,7),(46,5,7,7),(101,3,4,7),(104,4,5,7)] := by
  decide +kernel

theorem factorIff (t : Table) (i l : Nat) :
    (i,l) ∈ factors t ↔
      i<t.length ∧ l ∈ units ∧ (divide t[i]! l).rem=0 := by
  simp [factors]

theorem hitIff (t : Table) (target : Row) (i k l h : Nat) :
    (i,k,l,h) ∈ hits t target ↔
      i<t.length ∧ l ∈ units ∧ (divide t[i]! l).rem=0 ∧
      k ∈ orientations ∧ oriented (divide t[i]! l) k=target ∧
      scaled (divide t[i]! l) l k=h := by
  simp only [hits,List.mem_flatMap,List.mem_map,List.mem_filter,beq_iff_eq,
    Prod.exists,Prod.mk.injEq,factorIff]
  grind

def selectAt (v : List Hit) (k : Nat) :=
  (v.filter fun a => a.2.1==k).map fun a => (a.1,a.2.2.2)

theorem simultaneous : (orientations.map fun k =>
    (selectAt (hits T3 target3) k,selectAt (hits T5 target5) k)) =
    [([(13,3)],[(8,7)]), ([(18,3)],[(34,7)]), ([(12,3)],[(104,7)]),
     ([(5,3)],[(32,7)]), ([(23,3)],[(46,7)]), ([(7,3)],[(101,7)])] := by
  rw [at3,at5]
  decide +kernel

#print axioms hitIff
#print axioms simultaneous
#print axioms normalization
#print axioms data
#print axioms at3
#print axioms at5
#print axioms factorIff
end LocalMatch
