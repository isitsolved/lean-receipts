import Std
set_option autoImplicit false
namespace Second

-- There are k slots charging an atom with k leaves, including its
-- incoming slot. A cherry removes one internal slot.
theorem substitute (Y z X v : Rat) (h : X = Y-z*Y^2) :
    (v=(Y-z*Y^2)*(1-v)+v^2+v^2) ↔ (v*(1-2*v)=X*(1-v)) := by
  rw [h]; constructor <;> intro k <;> grind

-- x is the effective atom argument, X its zero-loss counterpart.
-- (1-z)^2 X=(1-z)x-zx^2. The identity gives the linear correction
-- with an exact second-order remainder before taking logarithms.
theorem shift (x z X : Rat) (h : (1-z)^2*X=(1-z)*x-z*x^2) :
    x-X+z*X*(1-X)=z*((x-X)*(1+x+X)+z*X) := by grind

-- For the layer weight sum with y=v/(1-u), the equation
-- (1-y)^(-2)-1=1 clears to 1-4y+2y^2=0.
theorem normalize (y : Rat) :
    2*(1-y)^2-1=1-4*y+2*y^2 := by grind

-- Factor cancellation for the square-root correction integrand.
theorem integrand (v X : Rat) (h : (1-v)*X=v*(1-2*v)) :
    (1-X)*(1-v)=1-2*v+2*v^2 := by grind

-- Telescoping between the packet and layer descriptions.
def offset : List (Nat × Nat) → Int
 | [] => 0
 | (k,d)::l => (2*(k : Int)-d)+offset l

theorem charges (l : List (Nat × Nat)) :
    offset l + ((l.map Prod.snd).sum : Nat) =
      2 * ((l.map Prod.fst).sum : Nat) := by
  induction l with
  | nil => simp [offset]
  | cons p l ih =>
    cases p
    simp only [offset,List.map_cons,List.sum_cons]
    omega

-- Toggling a colour-usage budget after one exceptional slot.
-- Flags tell whether the last vertical gap on each side was short.
def flags (a b : Bool) : Nat := (if a then 1 else 0)+(if b then 1 else 0)
def debt (a b : Bool) : List (Bool × Bool) → Nat
 | [] => 0
 | (false,d)::l => (if a then 1 else 0)+debt d b l
 | (true,d)::l => (if b then 1 else 0)+debt a d l

theorem repayment (l : List (Bool × Bool)) (a b : Bool) :
    debt a b l ≤ flags a b + (l.filter (fun z => z.2)).length := by
  induction l generalizing a b with
  | nil => simp [debt]
  | cons p l ih =>
    obtain ⟨i,d⟩ := p
    cases i
    · have h := ih d b
      cases a <;> cases b <;> cases d <;> simp [debt,flags] at * <;> omega
    · have h := ih a d
      cases a <;> cases b <;> cases d <;> simp [debt,flags] at * <;> omega
end Second
