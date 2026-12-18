import Std
namespace BraidProof
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev M := List Nat
abbrev V := Nat × Nat
abbrev Family := List (M × V)
def ft (a : Nat) := (a*2)%8 ^^^ (if a < 4 then 0 else 3)
def mul (a b : Nat) : Nat :=
  (if b%2==1 then a else 0) ^^^ (if b/2%2==1 then ft a else 0) ^^^
    (if b/4%2==1 then ft (ft a) else 0)
infixl:70 " ⊗ " => mul
def plus (a b : V) : V := (a.1 ^^^ b.1,a.2 ^^^ b.2)
def sc (a : Nat) (v : V) : V := (a⊗v.1,a⊗v.2)
def I : M := [1,0,0,1]
def J : M := [1,1,0,1]
def mm (a b : M) : M :=
  [a[0]!⊗b[0]! ^^^ a[1]!⊗b[2]!,a[0]!⊗b[1]! ^^^ a[1]!⊗b[3]!,
   a[2]!⊗b[0]! ^^^ a[3]!⊗b[2]!,a[2]!⊗b[1]! ^^^ a[3]!⊗b[3]!]
def det (a : M) := a[0]!⊗a[3]! ^^^ a[1]!⊗a[2]!
def inv (a : M) :=
  let c := [0,1,5,6,7,2,3,4][det a]!
  [c⊗a[3]!,c⊗a[1]!,c⊗a[2]!,c⊗a[0]!]
def mv (a : M) (v : V) : V := plus (sc v.1 (a[0]!,a[2]!)) (sc v.2 (a[1]!,a[3]!))
def delta (a : M) : M := List.zipWith (· ^^^ ·) a I
def G : List M := [[5,1,1,6],[7,4,7,2],[4,7,4,3],[2,7,7,0],[6,4,3,0],[6,4,5,2],[1,7,0,1]]
def prod (g : List M) := g.foldl mm I
def word (l : List Nat) := prod (l.map (G[·]!))
theorem branch : prod G = I ∧ G.map det = [2,4,6,3,7,5,1] ∧
    G.all (fun g => delta g != [0,0,0,0] && det (delta g) == 0) := by decide +kernel
theorem generate : word [3,1,6,1] = J ∧ word [1,6,1,3] = [1,0,1,1] ∧
    word [3,2,6,1,4] = [2,0,0,5] := by decide +kernel
theorem reflection : mm J J = I ∧ G.map (fun x => mm (mm J x) J) =
    (((G.take 6).reverse ++ G.drop 6).map inv) := by decide +kernel
def A : List V := [(0,0),(1,2),(0,0),(7,1),(4,1),(4,3),(7,0)]
def B : List V := [(0,0),(0,0),(0,0),(1,4),(4,1),(4,3),(3,0)]
def C : List V := [(0,0),(0,0),(0,0),(0,0),(1,7),(2,4),(1,0)]
def act (F : Family) : V := F.foldr (fun p y => plus p.2 (mv p.1 y)) (0,0)
def valid (v : List V) : Bool :=
  let F := G.zip v
  act F == (0,0) && F.all (fun p =>
     let d := delta p.1
     p.2.1⊗d[2]! == p.2.2⊗d[0]! && p.2.1⊗d[3]! == p.2.2⊗d[1]!)
theorem reps : valid A ∧ valid B ∧ valid C := by decide +kernel
theorem relation : det [4,4,1,2] ≠ 0 ∧ mv (delta G[0]!) (1,0)=(4,1) ∧
    mv G[0]! (mv (delta G[1]!) (1,0))=(4,2) := by decide +kernel
def co (v : V) := G.map fun x => mv (delta x) v
def restrict (v : List V) := ([0,2,1,3,4] : List Nat).map (fun i => (v[i]!).1)
theorem indep : [co (1,0),co (0,1),A,B,C].map restrict =
    [[4,5,6,3,7],[1,7,4,7,4],[0,0,1,7,4],[0,0,0,1,4],[0,0,0,0,1]] ∧
    det [4,5,1,7] ≠ 0 := by decide +kernel

def cross (F : Family) (n : Int) : Family :=
  let j := n.natAbs - 1
  let (x,u) := F[j]!
  let (y,v) := F[j+1]!
  if n>0 then
    let q := mm (mm x y) (inv x)
    F.take j ++ [(q,plus u (plus (mv x v) (mv q u))),(x,u)] ++ F.drop (j+2)
  else
    F.take j ++ [(y,v),(mm (mm (inv y) x) y,mv (inv y) (plus u (plus v (mv x v))))] ++ F.drop (j+2)
def run (l : List Int) (v : List V) := l.foldl cross (G.zip v)
def comb (c : M) (d : V) :=
  (List.range 7).map fun i =>
    plus (co d)[i]! (plus (sc c[0]! A[i]!) (plus (sc c[1]! B[i]!) (sc c[2]! C[i]!)))
def slice (F : Family) (l h : Nat) := (F.take h).drop l
def info (w : List Int) (l h : Nat) (D N : M) :=
  let d := prod ((slice (run w A) l h).map Prod.fst)
  d == D && d != I && prod (List.replicate 7 D)==I &&
  ((List.range 7).map fun i => prod (List.replicate i D)).foldl
    (List.zipWith (· ^^^ ·)) [0,0,0,0] == N
def loop (w : List Int) (l h : Nat) (N : M) (v : List V) (c : M) (d : V) :=
  let f := run w v
  let z := mv N (act (slice f l h))
  let changed := f.take l ++ ((slice f l h).map fun p =>
     (p.1,plus p.2 (mv (delta p.1) z))) ++ f.drop h
  changed == run w (comb c d)
def w1 : List Int := [1,-3]
def w2 : List Int := [-5,-5,6]
def w3 : List Int := [-3,2,-3]
def n1 : M := [1,1,0,0]
def n2 : M := [1,0,6,0]
def n3 : M := [1,0,1,0]
theorem intervals : info w1 1 5 [1,4,0,5] n1 ∧ info w2 2 6 [1,0,2,7] n2 ∧
    info w3 2 5 [1,0,7,6] n3 := by decide +kernel
theorem first : loop w1 1 5 n1 A [7,4,3] (2,0) ∧ loop w1 1 5 n1 B [6,5,3] (2,0) ∧
    loop w1 1 5 n1 C [4,1,3] (5,0) := by decide +kernel
theorem second : loop w2 2 6 n2 A [1,5,1] (3,7) ∧ loop w2 2 6 n2 B [0,1,0] (0,0) ∧
    loop w2 2 6 n2 C [0,0,1] (0,0) := by decide +kernel
theorem third : loop w3 2 5 n3 A [3,2,1] (2,3) ∧ loop w3 2 5 n3 B [6,7,3] (6,5) ∧
    loop w3 2 5 n3 C [3,3,5] (3,7) := by decide +kernel

def id3 : M := [1,0,0,0,1,0,0,0,1]
def m3 (a b : M) : M :=
  (List.range 9).map fun i =>
    let r := i/3*3
    let j := i%3
    a[r]!⊗b[j]! ^^^ a[r+1]!⊗b[j+3]! ^^^ a[r+2]!⊗b[j+6]!
def X : M := [7,6,4,4,5,1,3,3,3]
def Y : M := [1,0,0,5,1,0,1,0,1]
def Z : M := [3,6,3,2,7,3,1,3,5]
def U : M := [6,7,7,4,7,0,3,7,1]
def wr (l : List M) := l.foldl m3 id3
def el (i a : Nat) := id3.set i a
theorem transvections :
    m3 X X=id3 ∧ m3 Y Y=id3 ∧ m3 Z Z=id3 ∧
    m3 [1,1,7,1,2,3,1,6,7] U=[0,3,0,0,0,4,1,0,0] ∧
    m3 X U=m3 U (el 1 3) ∧
    m3 (wr [Y,Z,X,Y,X,Z,Y]) U=m3 U (el 5 4) ∧
    m3 (wr [X,Y,X,Z,X,Y,X]) U=m3 U (el 6 1) ∧ 3⊗4=7 := by decide +kernel
theorem powers : ([1,2,3,4,5,6,7] : M).map (fun i => (List.replicate i 7).foldl mul 1)
    = [7,3,2,5,6,4,1] := by decide +kernel
theorem inverses : ∀ i ∈ ([1,2,3,4,5,6,7] : M), i⊗([0,1,5,6,7,2,3,4] : M)[i]! = 1 :=
  by decide +kernel
def cycles (a b c d e : Nat) := a+2*b+3*c+7*d+9*e
def idx (a b c d e : Nat) := cycles a b c d e - (a+b+c+d+e)
theorem genus :
    17415143424 = 504*34512896+10*9*7*8^5 ∧
    cycles 957952 3347968 1119744 1917440 1119744 = 34512896 ∧
    cycles 954880 1679360 1119744 2394624 1119744 = 34512896 ∧
    cycles 9 1918976 1279395 2188885 1279395 = 34512896 ∧
    3*idx 957952 3347968 1119744 1917440 1119744 +
    12*idx 954880 1679360 1119744 2394624 1119744 +
    6*idx 9 1918976 1279395 2188885 1279395 =
    2*251568149-2+2*34512896 := by decide +kernel
#print axioms genus
#print axioms branch
#print axioms generate
#print axioms reflection
#print axioms reps
#print axioms relation
#print axioms indep
#print axioms intervals
#print axioms first
#print axioms second
#print axioms third
#print axioms transvections
#print axioms powers
#print axioms inverses
end BraidProof
