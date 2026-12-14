import Join
set_option autoImplicit false
namespace Wave
/-- cat concatenates sibling lists. node closes such a list of at least two
    children and reverses the y axis to prepare it for the next join. -/
inductive Shape where
  | tip
  | cat (A B : Shape)
  | node (A B : Shape)
  deriving DecidableEq, Repr

namespace Shape
def size : Shape → Nat
  | tip => 1
  | cat a b | node a b => size a + size b

def wait : Shape → Nat
  | tip => 0
  | cat a b => max (wait a) (wait b)
  | node a b => max (wait a) (wait b) + (2*(a.size+b.size)-1)

def hi (s : Shape) (l : Int) := l + 2*(s.size : Int)-2
def next (s : Shape) (l : Int) := s.hi l + 2

def plot : Shape → Int → Cells
  | tip, l => dot l
  | cat a b, l => union (plot a l) (plot b (a.next l))
  | node a b, l => flipY (l + (node a b).hi l) (union (plot a l) (plot b (a.next l)))

theorem pos (s : Shape) : 0 < s.size := by
  induction s <;> simp only [size] <;> omega

theorem unit (s : Shape) : s.size = 1 ↔ s = tip := by
  cases s with
  | tip => simp [size]
  | cat a b | node a b =>
    have := a.pos; have := b.pos; simp [size]; omega

theorem row (s : Shape) (l : Int) : Row l (s.hi l) (s.plot l) s.wait := by
  induction s generalizing l with
  | tip =>
    rw [show tip.hi l = l by simp [hi,size]]
    exact one (point l)
  | cat a b i j =>
    have z := Wave.cat (i l) (j (a.next l)) rfl
    rwa [show b.hi (a.next l)=(cat a b).hi l by simp [hi,next,size]; omega] at z
  | node a b i j =>
    have := a.pos; have := b.pos
    have z := (clock (i l) (j (a.next l)) rfl (2*(a.size+b.size)-1)
      (by unfold next hi; omega)).1
    rw [show b.hi (a.next l)=(node a b).hi l by simp [hi,next,size]; omega] at z
    exact one z

def board (direct : Bool) (a b : Shape) (l : Int) :=
  if direct then (cat a b).plot l else (node a b).plot l

/-- Least synchronous filling time, in either root orientation. -/
theorem parallel (direct : Bool) (a b : Shape) (l : Int) :
    Exact l ((node a b).hi l) (board direct a b l) (node a b).wait := by
  have := a.pos; have := b.pos
  have z := clock (a.row l) (b.row (a.next l)) rfl (2*(a.size+b.size)-1)
    (by unfold next hi; omega)
  rw [show b.hi (a.next l)=(node a b).hi l by simp [hi,next,size]; omega] at z
  cases direct
  · exact z.1.exactTime
  · exact z.2

def flat : Shape → Prop
  | tip => True
  | cat a b => a.flat ∧ b.flat
  | node _ _ => False

def spine : Shape → Prop
  | tip => True
  | cat _ _ => False
  | node a b => (a = tip ∧ b.spine) ∨ (b = tip ∧ a.spine)

theorem noWait (s : Shape) : s.wait = 0 ↔ s.flat := by
  induction s with
  | tip => simp [wait,flat]
  | cat a b i j => simp only [wait,flat,← i,← j]; omega
  | node a b i j =>
    have := a.pos; have := b.pos; simp only [wait,flat]; exact iff_false_intro (by omega)

theorem fastest (a b : Shape) :
    2*(node a b).size-1 ≤ (node a b).wait ∧
    ((node a b).wait = 2*(node a b).size-1 ↔ a.flat ∧ b.flat) := by
  simp only [wait,size,← noWait]; omega

theorem smaller {x y : Nat} (h : x < y) : x*x < y*y :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_left h (by omega))

theorem squareStep (m : Nat) : (m+1)*(m+1) = m*m+2*(m+1)-1 := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega

theorem side (a b : Shape) (ha : a.wait+1 ≤ a.size*a.size)
    (ia : a.wait+1 = a.size*a.size ↔ a.spine) :
    a.wait+1 ≤ (a.size+b.size-1)*(a.size+b.size-1) ∧
    (a.wait+1 = (a.size+b.size-1)*(a.size+b.size-1) ↔ b=tip ∧ a.spine) := by
  have := a.pos; have := b.pos
  rw [← unit,← ia]
  by_cases e : b.size=1
  · rw [e]; simp [ha]
  · have := smaller (x:=a.size) (y:=a.size+b.size-1) (by omega)
    omega

theorem slowest (s : Shape) : s.wait+1 ≤ s.size*s.size ∧
    (s.wait+1 = s.size*s.size ↔ s.spine) := by
  induction s with
  | tip => simp [wait,size,spine]
  | cat a b i j =>
    have := a.pos; have := b.pos
    have h := smaller (x:=a.size) (y:=a.size+b.size) (by omega)
    have g := smaller (x:=b.size) (y:=a.size+b.size) (by omega)
    simp only [wait,size,spine]; exact ⟨by omega, iff_false_intro (by omega)⟩
  | node a b i j =>
    have p := a.pos; have q := b.pos
    have u := side a b i.1 i.2
    have v := side b a j.1 j.2
    rw [Nat.add_comm b.size a.size] at v
    have w := squareStep (a.size+b.size-1)
    rw [show a.size+b.size-1+1=a.size+b.size by omega] at w
    simp only [wait,size,spine]
    rw [← v.2,← u.2,w]
    omega

theorem extremes (direct : Bool) (a b : Shape) (l : Int) (k t : Nat)
    (h : (node a b).size = k+1)
    (e : Exact l ((node a b).hi l) (board direct a b l) t) :
    2*k+1 ≤ t ∧ t ≤ k*(k+2) ∧
    (t = 2*k+1 ↔ a.flat ∧ b.flat) ∧ (t = k*(k+2) ↔ (node a b).spine) := by
  have z := parallel direct a b l
  have u := e.2 _ z.1
  have v := z.2 _ e.1
  have g := fastest a b
  have d := slowest (node a b)
  rw [h] at g d
  rw [← g.2,← d.2]
  have w : (k+1)*(k+1)=k*(k+2)+1 := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_two]; omega
  omega

end Shape
end Wave

