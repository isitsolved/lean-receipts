import Std
namespace Reduction
set_option autoImplicit false
set_option maxHeartbeats 5000000
def numerator (t w c : Nat) : Nat :=
  if t=43 then c else (c*(t+43-19)*(t+43-w)^2)%43
def denominator (t z : Nat) : Nat :=
  if t=43 then 1 else ((t+43-25)*(t+43-z)^2)%43
def counts (w z c : Nat) : List Nat :=
  (List.range 7).map fun j =>
    ((List.range 44).filter fun t =>
      let a := numerator t w c
      let b := denominator t z
      a != 0 && b != 0 && a^6%43 == (4^j*b^6)%43).length

theorem distribution : counts 15 38 27 = [6,9,3,5,5,3,9] ∧
    counts 38 15 22 = [6,6,3,8,8,3,6] := by decide +kernel

theorem roots : ∀ t : Fin 43,
    ((t.val^2+43-t.val+2)%43=0 ↔ t.val=19 ∨ t.val=25) ∧
    ((4*t.val^2+3*t.val+1)%43=0 ↔ t.val=15 ∨ t.val=38) := by decide +kernel

def tr (s : Bool) (x : Int) : Int :=
  if s then 2*x^2-4*x-5 else 5*x^2+2*x-8
theorem traces (x : Int) :
    -(6+9*x+3*(x^2-2)+5*(1-x-x^2))=tr true x ∧
    -(6+6*x+3*(x^2-2)+8*(1-x-x^2))=tr false x := by unfold tr; simp; grind

def roots13 : List Int := [7,8,10]
def roots43 : List Int := [8,15,19]
def cubic (x : Int) : Int := x^3+x^2-2*x-1
def disc (s : Bool) (x : Int) := (tr s x)^2-172
theorem residues :
    roots13.map (fun x => cubic x % 13) = [0,0,0] ∧
    roots13.map (fun x => (x^2-2)%13) = [8,10,7] ∧
    roots43.map (fun x => cubic x % 43) = [0,0,0] ∧
    roots43.map (fun x => tr true x % 43) = [5,41,39] ∧
    roots43.map (fun x => tr false x % 43) = [27,29,29] ∧
    roots13.map (fun x => disc true x % 13) = [10,10,11] ∧
    roots13.map (fun x => disc false x % 13) = [0,6,9] := by decide +kernel

theorem squareTests : ∀ s : Bool, ∀ h : Fin 3, h.val ≠ 0 →
    ∃ i : Fin 3,
      (disc s (roots13[i.val]!) * disc s (roots13[(i.val+h.val)%3]!))^6 % 13 = 12 := by
  decide +kernel
#print axioms distribution
#print axioms roots
#print axioms traces
#print axioms residues
#print axioms squareTests
end Reduction
