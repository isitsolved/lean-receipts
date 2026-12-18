import Std
namespace CubicDescent
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem genus (c x : Nat) (hc : 2*c=2+252*3) (hx : 2*x=2+84) :
    c=379 ∧ x=43 ∧ 3*x+3*x+2*2 < c := by omega

theorem intersection (s pa : Int) (hodge : 2*s ≤ 6*6)
    (adj : 2*pa = 2+s+2*3*84) : pa ≤ 262 := by omega

def N (a b : Int) := a^3-3*a^2*b-9*a*b^2+3*b^3
def H (a b : Int) := a^3+13*a^2*b-9*a*b^2-13*b^3
def F (x y : Int) := 2401*x^5-441*x^4*y-3366*x^3*y^2+2430*x^2*y^3-2187*x*y^4+2187*y^5
def R (x y : Int) := (49*x^2+6*x*y+9*y^2)*(x+3*y)
def top (a b : Int) := (F (N a b) (H a b))^3*R (N a b) (H a b)
def bot (a b : Int) := 2^30*3^9*(N a b)^9*(N a b-H a b)^2*(H a b)^7

theorem table : ∀ i j : Fin 5,
    let a : Int := i.val
    let b : Int := j.val
    (a ≠ 0 ∨ b ≠ 0) →
      top a b % 5 ≠ 0 ∧ (bot a b % 5 = 0 ∨ top a b % 5 = (4*bot a b)%5) := by
  decide +kernel

private def C (a b : Int) : Prop := a%5 = b%5
private theorem plus {a b c d : Int} (h : C a c) (k : C b d) : C (a+b) (c+d) := by
  unfold C at *
  rw [Int.add_emod a, Int.add_emod c,h,k]
private theorem minus {a b c d : Int} (h : C a c) (k : C b d) : C (a-b) (c-d) := by
  unfold C at *
  rw [Int.sub_emod a, Int.sub_emod c,h,k]
private theorem times {a b c d : Int} (h : C a c) (k : C b d) : C (a*b) (c*d) := by
  unfold C at *
  rw [Int.mul_emod a, Int.mul_emod c,h,k]
private theorem power {a b : Int} {n : Nat} (h : C a b) : C (a^n) (b^n) := by
  induction n with
  | zero => rw [Int.pow_zero, Int.pow_zero]; rfl
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ]
    exact times ih h

private theorem congruent {a b c d : Int} (h : C a c) (k : C b d) :
    C (top a b) (top c d) ∧ C (bot a b) (bot c d) := by
  have hn : C (N a b) (N c d) := by
    unfold N
    repeat' first | assumption | rfl | apply minus | apply plus | apply times | apply power
  have hh : C (H a b) (H c d) := by
    unfold H
    repeat' first | assumption | rfl | apply minus | apply plus | apply times | apply power
  unfold top bot F R
  constructor <;> repeat' first | assumption | rfl | apply minus | apply plus | apply times | apply power

theorem exclude (a b : Int) (prim : a%5 ≠ 0 ∨ b%5 ≠ 0) :
    top a b ≠ 0 ∧ top a b ≠ bot a b := by
  let i : Fin 5 := ⟨(a%5).toNat, by omega⟩
  let j : Fin 5 := ⟨(b%5).toNat, by omega⟩
  have hi : (i.val : Int) = a%5 := by dsimp [i]; omega
  have hj : (j.val : Int) = b%5 := by dsimp [j]; omega
  obtain ⟨p,q⟩ := table i j (by omega)
  have hc := congruent (a:=a) (b:=b) (c:=i.val) (d:=j.val)
    (by unfold C; rw [hi,Int.emod_emod]) (by unfold C; rw [hj,Int.emod_emod])
  unfold C at hc
  omega

#print axioms genus
#print axioms intersection
#print axioms table
#print axioms exclude
end CubicDescent
