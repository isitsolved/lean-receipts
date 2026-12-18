import Std
namespace Packed
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
def Z : Nat := 2^2048
def m : Nat := Z^6+Z^5+Z^4+Z^3+Z^2+Z+1
def t : Nat := 2^272
def z (i : Nat) := Z^(i%7)
def sub (a b : Nat) := (a+m-b%m)%m
def lam (j : Nat) :=
  let v := j^5%7
  sub (z (5*v)) (z (3*v)) * sub t (z (5*v)+z (3*v)) % m
def J := [1,2,3,4,5,6]
def branch : Nat := 1+4*t+9*t^2+8*t^3+4*t^4+2*t^5+t^6
def aa (i : Nat) := sub
  (14*z i+6*z (2*i)+8*z (6*i)+2*z (12*i))
  (14*z (2*i)+6*z (4*i)+8*z (3*i)+2*z (6*i))
def g (i : Nat) : Nat :=
  if i=0 then (119*branch)%m else
  (sub (t*aa i) (aa (2*i)) *
    (J.map fun j => if i*j%7 < 3 then lam j else 1).prod)%m
def carry (i k : Nat) :=
  ((J.map fun j => if i*j%7+k*j%7 ≥ 7 then lam j else 1).prod)%m
def mult (b : List Nat) (k : Nat) :=
  (((List.range 7).map fun i =>
    let j := (k+7-i)%7
    g i * b[j]! * carry i j).sum)%m
def step (h : Nat) (b : List Nat) :=
  (List.range 7).map fun k =>
    if k=0 then sub 0 ((7-h)*mult b 0) else h*mult b k%m
def P : Nat := t^3 - 3*t - 1
def Q : Nat := t^2+t
def S : Nat := 33047168*Q^4+33261984*P*Q^3+14551628*P^2*Q^2+4160492*P^3*Q+529739*P^4
theorem size : 2^256 < t ∧ t^43 < m ∧ Z^7%m = 1 ∧
   13^6 * (2^17*2^16)^7 + 720*343*29^3*(2^28)^2 < 2^256 := by decide +kernel
#print axioms size
end Packed
