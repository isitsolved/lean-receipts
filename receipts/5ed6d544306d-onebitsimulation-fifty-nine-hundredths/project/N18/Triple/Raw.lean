/-!
# A natural-number checker for three products

The functions in this file are deliberately independent of the analysis.
All the large finite inequalities are proved by kernel reduction.
-/
namespace N18.Triple
noncomputable section

abbrev Point := Nat × Nat
abbrev Vec := Nat × Nat × Nat

def dim : Nat := 1000000000
def ordinates : Nat := 100000000000
def unit : Nat := 21000000000000000000000000000000000000
def weights : Vec := (80000000,160000000,760000000)

def cross (a b : Vec) : Nat :=
  Nat.add (Nat.mul a.1 b.1) (Nat.add (Nat.mul a.2.1 b.2.1) (Nat.mul a.2.2 b.2.2))

def gap (w v : Vec) : Vec := (w.1-v.1,w.2.1-v.2.1,w.2.2-v.2.2)

structure Node where
  z : Nat
  q : Vec
  north : Vec
  south : Vec

structure Law where
  first : Node
  rest : List Node

def amount (v b : Vec) (j : Node) : Point :=
  (Nat.add (cross v j.north) (cross b j.q), cross v j.south)

def blend (v b : Vec) (z : Nat) (x y : Node) : Point :=
  let k := Nat.div 210000000000000000 (Nat.sub y.z x.z)
  let u := Nat.mul k (Nat.sub y.z z)
  let w := Nat.mul k (Nat.sub z x.z)
  let l := amount v b x
  let r := amount v b y
  (Nat.add (Nat.mul u l.1) (Nat.mul w r.1), Nat.add (Nat.mul u l.2) (Nat.mul w r.2))

def sample (v b : Vec) (z : Nat) (x : Node) : List Node → Point
  | [] => (0,0)
  | y :: ys => bif Nat.ble z y.z then blend v b z x y else sample v b z y ys

inductive Tree
  | leaf (s k : Nat)
  | split (y : Nat) (before after : Tree)

def Tree.run (t : Tree) : Nat → Nat → Nat :=
  Tree.rec (motive := fun _ => Nat → Nat → Nat)
    (fun s k B V => Nat.sub (Nat.mul B s) (Nat.mul V k))
    (fun y _ _ f g B V => bif Nat.ble (Nat.mul B y) V then f B V else g B V) t

structure Rule where
  n : Nat
  tree : Tree
  width : Nat
  code : Nat

/-- The table consists of 88-bit words. A word either gives an affine
piece and one hinge or directs the query to the complete search tree. -/
def dispatch (k w : Nat) (f : Nat → Nat → Nat) (B V : Nat) : Nat :=
  bif Nat.ble (Nat.mul B 1000000000) V then 0 else
    let i := Nat.div V (Nat.mul w B)
    let data := Nat.shiftRight k (Nat.mul 88 i)
    let y := Nat.land data 1073741823
    bif Nat.ble y 1000000000 then
      let m := Nat.land (Nat.shiftRight data 30) 8191
      let s := Nat.land (Nat.shiftRight data 43) 35184372088831
      Nat.add (Nat.sub (Nat.mul B s) (Nat.mul V m)) (Nat.sub (Nat.mul B y) V)
    else f B V

def Rule.query (r : Rule) := dispatch r.code r.width r.tree.run

structure Cut where
  a : Nat
  b : Vec
  m : Nat
  c : Nat
  s : Nat
  v : Vec

/-- Values independent of the tilt vertex. The two thresholds are
the maxima of the signed thresholds and the bias times latitude. -/
structure Atom where
  z : Nat
  h : Nat
  base : Nat
  u : Nat
  v : Nat

def atom (j : Law) (n : Nat) (d : Cut) (p : Point) : Atom :=
  let z := Nat.mul p.1 21000000000000000000
  let h := Nat.mul z d.c
  let off := Nat.mul (Nat.mul d.a (Nat.sub d.c 180000000)) (Nat.mul p.1 21000000000)
  let raw := sample d.v d.b p.1 j.first j.rest
  let up := Nat.add raw.1 off
  let h2 := Nat.add h h
  let base := Nat.mul n (Nat.add (Nat.sub h2 up) (Nat.sub off raw.2))
  ⟨p.1, Nat.mul (Nat.mul p.2 d.s) 21, base, Nat.add h (Nat.sub up h2),
    Nat.add h (Nat.sub raw.2 off)⟩

def pay (f : Nat → Nat → Nat) (n x b t : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul n (Nat.sub x t)) (f b (Nat.add (Nat.sub x t) (Nat.sub t x))))
    (f b (Nat.add x t))

def fee (f : Nat → Nat → Nat) (n t h : Nat) (v : Atom) : Nat :=
  let x := Nat.mul t v.z
  let b := Nat.mul h v.h
  Nat.add (Nat.add v.base (pay f n x b v.u)) (pay f n x b v.v)

def scan (f : Atom → Nat) (p : Atom) : List Atom → Nat
  | [] => 0
  | q :: qs => Nat.add (Nat.mul (Nat.sub q.z p.z) (Nat.add (f p) (f q))) (scan f q qs)

structure Mesh where
  start : Point
  more : List Point

def check (j : Law) (r : Rule) (z : Mesh) (d : Cut) (t : Point) : Bool :=
  let n := Nat.mul 2 r.n
  let f := fee r.query n (Nat.mul t.1 21000000000000000000) t.2
  let g := atom j n d
  let sum := scan f (g z.start) (z.more.map g)
  let factor := (4*r.n)*21000000000000000000000000000
  Nat.ble (sum + factor * (cross (gap weights d.v) d.b + d.m*d.m)) (factor * (dim*(dim-d.a)))

theorem splitRows {f : Point → Bool} {xs : List Point} (n : Nat)
    (hx : (xs.take n).all f = true) (hy : (xs.drop n).all f = true) :
    xs.all f = true := by
  have h : (xs.take n ++ xs.drop n).all f = true := by
    simp only [List.all_append,hx,hy,Bool.and_true]
  rwa [List.take_append_drop] at h

structure Edge where
  c : Nat
  s : Nat

structure Frame where
  a : Nat
  left : Vec
  right : Vec
  m : Nat
  r : Rule
  z : Mesh
  axes : List Point

def corners (a : Nat) : List Vec :=
  let x := weights.1
  let y := weights.2.1
  let z := weights.2.2
  [(min x a, min y (a-x), a-(x+y)), (min x a, a-(x+z), min z (a-x)),
   (min x (a-y), min y a, a-(x+y)), (a-(y+z), min y a, min z (a-y)),
   (min x (a-z), a-(x+z), min z a), (a-(y+z), min y (a-z), min z a)]

def testAt (j : Law) (k : Frame) (e : Edge) (b v : Vec) : Bool :=
  k.axes.all (check j k.r k.z ⟨k.a,b,k.m,e.c,e.s,v⟩)

def Tested (j : Law) (k : Frame) (e : Edge) (b : Vec) : Prop :=
  ∀ v ∈ corners k.a, testAt j k e b v = true

theorem tested {j : Law} {k : Frame} {e : Edge} {b : Vec} (vs : List Vec)
    (hv : (corners k.a).all (fun v => vs.contains v) = true)
    (ht : vs.all (testAt j k e b) = true) : Tested j k e b := by
  intro v h
  exact List.all_eq_true.mp ht v (List.contains_iff_mem.mp (List.all_eq_true.mp hv v h))

end
end N18.Triple
