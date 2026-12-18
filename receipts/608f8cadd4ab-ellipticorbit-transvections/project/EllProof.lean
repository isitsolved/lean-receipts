import Std
namespace EllProof
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev M := List Nat
abbrev V := Nat × Nat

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
def id3 : M := [1,0,0,0,1,0,0,0,1]
def m3 (a b : M) : M :=
  (List.range 9).map fun i =>
    let r := i/3*3
    let j := i%3
    a[r]!⊗b[j]! ^^^ a[r+1]!⊗b[j+3]! ^^^ a[r+2]!⊗b[j+6]!

def X : M := [3,2,7,4,3,7,0,7,5]
def Y : M := [0,2,3,1,4,0,4,5,2]
def Z : M := [1,4,3,0,7,7,0,3,7]
def U : M := [4,6,2,6,2,7,3,3,6]
def R : M := m3 X Y
def T : M := [5,3,6,3,3,6,6,5,0]
def wr (l : List M) := l.foldl m3 id3
def el (i a : Nat) := id3.set i a
theorem transvections : m3 R T = id3 ∧
    m3 [2,6,0,0,7,5,1,5,4] U=id3 ∧
    m3 Z U=m3 U (el 1 4) ∧
    m3 (wr [R,Z,T]) U=m3 U (el 5 4) ∧
    m3 (wr [T,Z,R]) U=m3 U (el 6 4) ∧ 4⊗4⊗4 = 5 := by decide +kernel
theorem powers : ([1,2,3,4,5,6,7] : M).map (fun i => (List.replicate i 5).foldl mul 1)
    = [5,7,6,3,4,2,1] := by decide +kernel

abbrev D := M × List V
abbrev W := List V
def ix : List V := [(0,1),(1,1),(2,1)]
def op (x y : D) : D :=
  (mm x.1 y.1, x.2.map fun a => let b := y.2[a.1]!; (b.1, a.2⊗b.2))
def invd (x : D) := op (op x x) (op (op x x) x)
def gs : List D :=
  [(J, [(1,1),(0,1),(2,1)]),([1,0,2,1],[(0,1),(2,1),(1,1)]),
   ([0,2,5,0],[(1,1),(0,1),(2,1)]),([4,6,5,5],[(2,1),(0,2),(1,5)]),
   (I,[(1,5),(0,2),(2,1)])]
def gword (l : List Nat) := (l.map (gs[·]!)).foldl op (I,ix)
def orderEq (g : D) (n : Nat) : Bool :=
  g ≠ (I,ix) && (List.replicate n g).foldl op (I,ix) == (I,ix)
theorem branch : gword [0,1,2,3,4] = (I,ix) ∧ gs.map (fun d => det d.1) = [1,1,1,1,1] ∧
  gs.zipWith orderEq [2,2,2,3,2] = [true,true,true,true,true] := by decide +kernel
theorem generate : (gword [3,1,3,1,2]).1 = [1,0,1,1] ∧
  (gword [3,3,1,3,2]).1 = [2,0,0,5] ∧
  (gword [0,4]).2 = [(0,2),(1,5),(2,1)] := by decide +kernel
theorem relation : gword [0,1,0,1,0,1] = ([6,5,1,7],ix) ∧
  det (delta [6,5,1,7]) ≠ 0 := by decide +kernel
def act (g : D) (v : W) : W := g.2.map fun a => sc a.2 (mv g.1 v[a.1]!)
def pl : W → W → W := List.zipWith plus
def diff (g : D) (v : W) := pl (act g v) v
def o : W := [(0,0),(0,0),(0,0)]
def make (l : List W) := gs.zipWith diff ([o,o] ++ l)
def A := make [[(0,0),(3,5),(0,5)],[(0,0),(3,4),(0,3)],[(0,0),(6,4),(0,0)]]
def B := make [[(0,0),(2,0),(0,5)],[(0,0),(6,7),(6,4)],[(0,0),(6,3),(0,0)]]
def C := make [[(0,0),(0,0),(0,5)],[(0,0),(5,4),(0,0)],[(0,0),(2,1),(0,0)]]
def rel (z : List W) := (gs.zip z).foldr (fun p y => pl p.2 (act p.1 y)) o
theorem reps : rel A=o ∧ rel B=o ∧ rel C=o ∧
  A[2]! = [(1,4),(3,5),(1,5)] ∧ B[2]! = [(0,1),(2,0),(1,5)] ∧
  C[2]! = [(0,0),(0,0),(1,5)] := by decide +kernel
abbrev Family := List (D × W)
def cross (F : Family) (n : Int) : Family :=
  let j := n.natAbs - 1
  let (x,u) := F[j]!
  let (y,v) := F[j+1]!
  if n>0 then
    let q := op (op x y) (invd x)
    F.take j ++ [(q,pl u (pl (act x v) (act q u))),(x,u)] ++ F.drop (j+2)
  else
    F.take j ++ [(y,v),(op (op (invd y) x) y,act (invd y) (pl u (pl v (act x v))))] ++ F.drop (j+2)
def run (l : List Int) (v : List W) := l.foldl cross (gs.zip v)
def comb (c : M) (d : W) :=
  (List.range 5).map fun i =>
   pl (diff gs[i]! d) (pl (A[i]!.map (sc c[0]!)) (pl (B[i]!.map (sc c[1]!)) (C[i]!.map (sc c[2]!))))
def check (w : List Int) (v : List W) (x : M) (j : Nat) (d : W) : Prop :=
  run w v = gs.zip (comb [x[j]!,x[j+3]!,x[j+6]!] d)
def w1 : List Int := [4,3,2,2,2,1,1,2,2,-1,-1,-2,-2,-1,-1,-2,-3,-4]
def w2 : List Int := [4,3,2,2,2,2,-3,4,4,3,-2,-2,-3,-4,-4,-4]
def w3 : List Int := [4,3,3,3,2,1,1,2,2,-1,-1,-2,-3,-3,-3,-4]
theorem xa : check w1 A X 0 [(2,0),(5,0),(4,1)] := by unfold check; decide +kernel
theorem xb : check w1 B X 1 [(6,3),(4,2),(5,1)] := by unfold check; decide +kernel
theorem xc : check w1 C X 2 [(2,1),(5,7),(3,6)] := by unfold check; decide +kernel
theorem ya : check w2 A Y 0 [(1,0),(1,0),(4,0)] := by unfold check; decide +kernel
theorem yb : check w2 B Y 1 [(3,5),(6,5),(2,0)] := by unfold check; decide +kernel
theorem yc : check w2 C Y 2 [(4,6),(2,6),(0,0)] := by unfold check; decide +kernel
theorem za : check w3 A Z 0 o := by unfold check; decide +kernel
theorem zb : check w3 B Z 1 [(0,3),(3,6),(3,5)] := by unfold check; decide +kernel
theorem zc : check w3 C Z 2 [(0,6),(6,7),(6,1)] := by unfold check; decide +kernel
#print axioms transvections
#print axioms powers
#print axioms branch
#print axioms generate
#print axioms relation
#print axioms reps
#print axioms xa
#print axioms xb
#print axioms xc
#print axioms ya
#print axioms yb
#print axioms yc
#print axioms za
#print axioms zb
#print axioms zc
end EllProof
