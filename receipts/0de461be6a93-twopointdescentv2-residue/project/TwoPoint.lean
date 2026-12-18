import Std
namespace TwoPoint
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem signature (b c e d u v k : Nat) (odd : d=2*k+1)
    (hc : 0<c → d=7*v)
    (sem : (b=1 ∧ e=0 ∧ d%3≠0) ∨ (e=1 ∧ (d=9*u+3 ∨ d=9*u+6)))
    (hyp : 189 < 84*b+108*c+112*e)
    (bound : d*(84*b+108*c+112*e-189) ≤ 147) :
    (b=1 ∧ c=1 ∧ e=0) ∨ (b=1 ∧ c=0 ∧ e=1 ∧ (d=3 ∨ d=15 ∨ d=21)) := by
  let z := 84*b+108*c+112*e-189
  by_cases C : c=0
  · have hd : 3 ≤ d := by omega
    have low : 3*z ≤ 147 := Nat.le_trans (Nat.mul_le_mul_right z hd) bound
    have hz : z = 7 := by unfold z at *; omega
    change d*z ≤ 147 at bound
    rw [hz] at bound
    right
    unfold z at hz
    omega
  · have hd : 7 ≤ d := by omega
    have low : 7*z ≤ 147 := Nat.le_trans (Nat.mul_le_mul_right z hd) bound
    unfold z at low
    left
    omega

theorem profile (a b c : Nat) (ha : a≥7) (hb : b≥10) (hc : c≥13)
    (bound : a+b+c≤30) : a=7 ∧ b=10 ∧ c=13 := by omega

theorem small (m h y : Nat) (prod : m*h=3) (upper : y ≤ 1+28*m+m*m)
    (eq : h=1 → y=295) : m=1 := by
  have sm : m ≤ 3 := by
    have pos : 1 ≤ h := by
      by_cases z : h=0
      · simp [z] at prod
      · omega
    calc
      m = m*1 := by omega
      _ ≤ m*h := Nat.mul_le_mul_left m pos
      _ = 3 := prod
  have L : m=0 ∨ m=1 ∨ m=2 ∨ m=3 := by omega
  rcases L with rfl|rfl|rfl|rfl <;> omega

abbrev Pairing := List (Nat × Nat)
def next (h : Pairing) (n : Nat) : Nat :=
  match h with
  | [] => n
  | (a,b)::t => if n=a then b else if n=b then a else next t n

def gen : Nat → List Nat → Nat → List Pairing
  | 0, [], 15 => [[]]
  | 0, _, _ => []
  | _+1, [], _ => []
  | l+1, a::S, k =>
    (S.flatMap fun b => (gen l (S.erase b) k).map fun h => (a,b)::h) ++
      (if k<15 then (gen l (S++[k+1,k+2]) (k+3)).map fun h => (a,k)::h else [])

def allPairs := gen 7 [1,2] 3
def cycle (i : Nat) := if i%3=2 then i-2 else i+1
def power (h : Pairing) (i : Nat) : Nat → Nat
 | 0 => i
 | n+1 => next h (cycle (power h i n))
def first : Pairing := [(1,3),(2,6),(4,9),(5,10),(7,12),(8,13),(11,14)]
def second : Pairing := [(1,3),(2,6),(4,9),(5,12),(7,11),(8,14),(10,13)]

theorem count : allPairs.length=60 := by decide +kernel
def exact (h : Pairing) : Bool :=
  if power h 0 6 == 0 then power h 0 2 != 0 && power h 0 3 != 0
  else power h 0 9 == 0 && power h 0 3 != 0

def eligible (h : Pairing) : Bool :=
  if exact h then
    ((List.range 15).filter fun i => power h i 9 == i).length == 9 &&
    ((List.range 15).filter fun i => power h i 6 == i).length == 6
  else false

theorem filter : allPairs.filter eligible = [first,second] := by decide +kernel
#print axioms signature
#print axioms profile
#print axioms small
#print axioms count
#print axioms filter
end TwoPoint
