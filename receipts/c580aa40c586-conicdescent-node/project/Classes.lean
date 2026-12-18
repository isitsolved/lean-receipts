import Std
namespace MatchClasses
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def extend (l r : List Nat) := l.flatMap fun i => r.map (i*·)
def inf (p : Nat) := [1,p,p*p]
def g (p : Nat) := [1,p*p]
def candidates (n : Nat) : List Nat :=
  match n with
  | 3 => extend (extend (g 953) (g 57527)) (inf 17)
  | 5 | 11 => inf 17
  | 8 => inf 19
  | 10 => extend (extend (g 1675801) (inf 19)) (inf 683)
  | 2 | 4 | 6 => [1,9]
  | _ => [1]
def permitted (n d : Nat) : Bool :=
  d != 1 && (n%6==1 || n%6==5 || d%7==1 || d%7==6)
def obstruction (n d : Nat) : Bool :=
  match n with
  | 3 | 11 => d^6%19==11 || d^10%31==25
  | 5 => d^6%19==11 || d==17
  | 10 => d^4%13==3 || d^10%31==5 || d^20%61==47
  | _ => false
theorem exclusions : ∀ i : Fin 11,
    let n := i.val+1
    ((candidates n).filter (permitted n)).all (obstruction n) = true := by
  decide +kernel

theorem cube31 :
    ∀ i : Fin 31, (i.val = 11 ∨ i.val = 20) →
      let s : Int := i.val
      let x := s^3-3*s^2-9*s+3
      let y := s^3+13*s^2-9*s-13
      (y*(x-y)^2)%31 ≠ 0 ∧
      (x+3*y)^10%31 = (5*(y*(x-y)^2)^10)%31 ∧
      ((-1 : Int)^10)%31 = 2^10%31 ∧ (2 : Int)^10%31 ≠ 0 := by decide +kernel

theorem edgeThree (e m : Int) (he : e=1 ∨ e≥4)
    (small : e=1 → m≤1) (large : e≥4 → m≤2)
    (order : e+3=3*m-2) : False := by omega

theorem edgeSeven (m e i p j : Int)
    (hm : m=1) (he : e≥2) (pos : 0<j) (mult : j%3=0)
    (formula : j=3*i-3*p-e)
    (low : 3*m<e → i=4*m ∧ p=3*m)
    (high : 3*m>e → i=m+e ∧ p=e)
    (ties : 3*m=e → i≥4*m ∧ p≥3*m) : e=3 ∧ i>4 := by omega

#print axioms exclusions
#print axioms cube31
#print axioms edgeThree
#print axioms edgeSeven
end MatchClasses
