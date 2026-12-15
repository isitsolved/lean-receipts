import Parts
namespace LF
def gate (c m : Nat) (t : Rat) : Rat := if c < m then t else 0
def weight (d m : Nat) (z : Rat) : Rat := if d < m then z else 1

structure Law where
  t : Rat
  z : Rat
  w : Rat
  zw : z * w = 1
  B : Nat → Nat → Nat → Ser
  nil : ∀ f g d, B f g d [] = 0
  stable : ∀ f g d m x, good x → small m x →
    B (max f m) (max g m) (max d m) x = B f g d x ∧
    B f (max g m) (max d m) x = B f g d x
  step : ∀ f g d m s, good s → small m s →
    B f g d (m::s) =
      part s (fun x y =>
        (B f (max g (hi y)) (max d (hi y)) x + gate f m t * unit x) *
        (B g g d y + weight d m z * unit y))

structure Cfg where
  c : Nat
  d : Nat
  dc : d ≤ c

def Cfg.extend (p : Cfg) (s : W) : Cfg :=
  ⟨max p.c (hi s),max p.d (hi s),by have := p.dc; omega⟩

variable (L : Law) (p : Cfg)
def A : Ser := L.B p.c p.c p.d

def ker (v : Bool) (x y : W) : Rat :=
  L.B (if v then (p.extend y).c else p.c) (p.extend y).c (p.extend y).d x

def op (v : Bool) (F : Ser) : Ser := fun s => part s (fun x y => ker L p v x y * F y)
abbrev T := op L p true
abbrev J := op L p false
def D (m : Nat) (F : Ser) : Ser := fun s => F (m::s)

variable {L p}
@[simp] theorem op_nil (L : Law) (p : Cfg) (v : Bool) (F : Ser) :
    op L p v F [] = 0 := by simp [op,part,ker,L.nil,Rat.zero_mul]

theorem op_eq (v : Bool) {s : W} {F G : Ser} (L : Law) (p : Cfg)
    (h : ∀ y, y.Sublist s → y.length < s.length → F y = G y) :
    op L p v F s = op L p v G s := by
  apply part_congr
  intro x y w
  cases x with
  | nil => simp [ker,L.nil,Rat.zero_mul]
  | cons a x =>
    have := w.lens
    rw [h y w.sub.2 (by simp at this; omega)]

theorem op_add (L : Law) (p : Cfg) (v : Bool) (F G : Ser) (s : W) :
    op L p v (fun x => F x + G x) s = op L p v F s + op L p v G s := by
  simp only [op,Rat.mul_add,part_add]
theorem op_scale (L : Law) (p : Cfg) (v : Bool) (a : Rat) (F : Ser) (s : W) :
    op L p v (fun x => a * F x) s = a * op L p v F s := by
  unfold op
  rw [← part_mul]
  apply part_congr
  intros; grind
theorem op_sub (L : Law) (p : Cfg) (v : Bool) (F G : Ser) (s : W) :
    op L p v (fun x => F x - G x) s = op L p v F s - op L p v G s := by
  have a : ∀ x, F x - G x = F x + (-1)*G x := by intro x; grind
  simp only [a,op_add,op_scale]; grind

theorem op_unit (L : Law) (p : Cfg) (v : Bool) (s : W) :
    op L p v unit s = A L p s := by
  unfold op
  simp only [Rat.mul_comm (ker L p v _ _),part_r]
  cases v <;> simp [ker,Cfg.extend,hi,A]

end LF
