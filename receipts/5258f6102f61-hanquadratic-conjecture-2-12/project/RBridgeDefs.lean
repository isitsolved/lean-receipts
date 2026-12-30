import RCore

/-! A recursive table for the boundary case c = 2. -/
noncomputable section
namespace BinaryHan.Two

structure State where
  u : ℝ
  y : ℝ
  z : ℝ
  t : ℝ

def B (x y : ℝ) : ℝ := (x*y-1)/(x+y)
def P (s : State) (r : ℝ) : ℝ := 8 + s.u*(8-r)
def M (s : State) (r : ℝ) : ℝ := B s.y (P s r)
def Q (s : State) (r : ℝ) : ℝ := B (M s r) s.z
def X (s : State) : ℝ := 2 + s.t*(s.z+2)
def R (s : State) (r : ℝ) : ℝ := (8-Q s r)/(s.z+2)
def U (y : ℝ) : ℝ := 2*(2-y)/(1+y^2)
def V (z : ℝ) : ℝ := (1+z^2)/(2*(z+2))
def E (m z : ℝ) : ℝ := ((2*m-1)*z + 4*m - 7)/((3-m)*z + 3*m + 1)

def evenStep (s : State) (r : ℝ) : State :=
  ⟨U s.y, -E (M s r) (-s.y), E (M s r) s.z, V s.z⟩

def oddStep (s : State) (r : ℝ) : State :=
  ⟨V s.z, 2 + V s.z*(E (M s r) s.z + 2),
    -2 + (5/2)*(4+(X s-1)*(R s r-1))/(5+(X s-2)*R s r), U (X s)⟩

structure Regular (s : State) (r : ℝ) : Prop where
  hu : 0 < 1+s.u
  ht : 0 < 1+s.t
  hyz : 0 < s.y+s.z
  hz : 0 < s.z+2
  hp : 3 < P s r
  hyp : 0 < s.y+P s r
  hmz : 0 < M s r+s.z
  hq : Q s r < 3
  hr : 0 < 5+(X s-2)*R s r

end BinaryHan.Two
