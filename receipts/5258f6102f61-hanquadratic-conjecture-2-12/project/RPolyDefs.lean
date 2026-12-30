import RBox

/-! Geometric domains and statements for the finite enclosure proof. -/
noncomputable section
namespace BinaryHan.Two
def unitR (k : ℤ) : ℝ := (k : ℝ) / 100000
structure Face where
  a : ℤ
  b : ℤ
  d : ℤ
  deriving DecidableEq
def Face.val (f : Face) (x y : ℝ) := (f.a : ℝ)*x+(f.b : ℝ)*y
def Inside (l : List Face) (x y : ℝ) : Prop :=
  ∀ f ∈ l, unitR f.d ≤ f.val x y
def Rim (l : List Face) (x y : ℝ) : Prop :=
  Inside l x y ∧ ∃ f ∈ l, unitR f.d = f.val x y

def faceA (i : Row) : List Face :=
  [⟨1,0,i.yl⟩, ⟨-1,0,-i.yh⟩, ⟨0,1,i.ul⟩, ⟨0,-1,-i.uh⟩, ⟨1,-3,i.al⟩, ⟨-1,3,-i.ah⟩]
def faceB (i : Row) : List Face :=
  [⟨1,0,i.zl⟩, ⟨-1,0,-i.zh⟩, ⟨0,1,i.tl⟩, ⟨0,-1,-i.th⟩,
    ⟨1,6,i.hl⟩, ⟨-1,-6,-i.hh⟩, ⟨1,-4,i.ll⟩, ⟨-1,4,-i.lh⟩]

def InA (i : Row) (u y : ℝ) : Prop :=
  Span i.ul i.uh u ∧ Span i.yl i.yh y ∧ Span i.al i.ah (y-3*u)
def InB (i : Row) (t z : ℝ) : Prop :=
  Span i.tl i.th t ∧ Span i.hl i.hh (z+6*t) ∧ Span i.zl i.zh z ∧ Span i.ll i.lh (z-4*t)
def GoodA (i e : Row) (y p : ℝ) : Prop :=
  3 < p ∧ 0 < y+p ∧ Span i.ml i.mh (B y p) ∧ InA e (U y) (-E (B y p) (-y))
def GoodZ (e o : Row) (z m : ℝ) : Prop :=
  0 < (3-m)*z+3*m+1 ∧ InB e (V z) (E m z) ∧ InA o (V z) (2+V z*(E m z+2))
def Zodd (x v : ℝ) : ℝ := -2+(5/2)*(4+(x-1)*(v-1))/(5+(x-2)*v)
def GoodB (o : Row) (x v : ℝ) : Prop :=
  0 < 5+(x-2)*v ∧ InB o (U x) (Zodd x v)
def EdgeA (i e : Row) : Prop :=
  ∀ y u, Rim (faceA i) y u → ∀ r : ℝ, r = unitR i.ql ∨ r = unitR i.qh →
    GoodA i e y (8+u*(8-r))
def EndZ (i e o : Row) : Prop :=
  ∀ z, Span i.zl i.zh z → ∀ m : ℝ, m = unitR i.ml ∨ m = unitR i.mh → GoodZ e o z m
def EdgeB (i o : Row) : Prop :=
  ∀ z t, Rim (faceB i) z t → ∀ m : ℝ, m = unitR i.ml ∨ m = unitR i.mh →
    GoodB o (2+t*(z+2)) ((8-B m z)/(z+2))

end BinaryHan.Two
