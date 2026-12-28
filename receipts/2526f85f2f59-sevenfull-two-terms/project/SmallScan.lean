import Std

/-!
Finite cut-table verifier. At degree d, m is the remaining vertex count,
t is the remaining volume, prev is the preceding cut, and budget is the
remaining integer allowance out of 1000 units. The two Boolean flags
track compatibility with the two standard degrees and the specified
exceptional profile respectively.
-/
namespace Prizmic.Small

structure Spec where
  R : Nat
  n : Nat
  m : Nat
  L : Nat
  M : Nat
  H : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def Spec.cap (s : Spec) : Nat := if s.M = 0 then 1000 else 960

def Spec.expected (s : Spec) (d : Nat) : Nat × Nat :=
  if d+1 = s.R then (s.L,s.a)
  else if d = s.R then (s.M,s.b)
  else if d = s.R+1 then (s.H,0)
  else (0,0)

def fee (R d k : Nat) : Nat :=
  (if k=0 then 2 else 1) * (2000 * R^2 / (16*d^2+16*d+5))

def allUp (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | i+1 => f (i+1) && allUp f i

def fits (s : Spec) (d k z : Nat) : Bool :=
  (s.expected d).1 == k && (s.expected d).2 == z

def regular (s : Spec) (d k : Nat) : Bool :=
  k == 0 || d+1 == s.R || d == s.R+1

def bound (n m t d k p : Nat) : Nat :=
  max (if m = 0 ∨ m = n then 0 else 1)
    (max (k*d-k*(k-1)-p) (t-m*(m-1)))

def scan (s : Spec) : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _, _, _, ok, alt => ok || alt
  | fuel+1, d, m, t, prev, budget, ok, alt =>
    allUp (fun k =>
      let m' := m-k
      let t' := t-d*k
      let c := fee s.R d k
      let z₀ := bound s.n m' t' d k prev
      if d*k ≤ t ∧ (d+1)*m' ≤ t' ∧ c*z₀ ≤ budget then
        let limit := if k=0 then prev else budget/c
        allUp (fun z =>
          if z₀ ≤ z ∧ (k ≠ 0 ∨ prev=z) ∧ z%2=t'%2 ∧ (m' ≠ 0 ∨ z=0) ∧ c*z ≤ budget then
            scan s fuel (d+1) m' t' z (budget-c*z) (ok && regular s d k) (alt && fits s d k z)
          else true) limit
      else true) m

def check (s : Spec) : Bool := scan s s.n 1 s.n (2*s.m) 0 s.cap true (s.M != 0)

def table : List Spec :=
  [⟨6,14,43,0,0,0,0,0⟩,
   ⟨6,18,55,0,0,0,0,0⟩,
   ⟨6,16,50,0,0,0,0,0⟩,
   ⟨6,20,62,5,6,9,5,1⟩,
   ⟨6,18,57,0,0,0,0,0⟩,
   ⟨6,22,69,5,6,11,5,1⟩,
   ⟨6,18,53,0,0,0,0,0⟩,
   ⟨6,22,65,9,6,7,1,7⟩,
   ⟨6,20,58,0,0,0,0,0⟩,
   ⟨6,24,70,11,6,7,1,7⟩,
   ⟨8,18,73,0,0,0,0,0⟩,
   ⟨8,22,89,0,0,0,0,0⟩,
   ⟨8,26,105,8,8,10,2,6⟩,
   ⟨8,20,82,0,0,0,0,0⟩,
   ⟨8,24,98,0,0,0,0,0⟩,
   ⟨8,28,114,8,8,12,2,6⟩,
   ⟨8,22,91,0,0,0,0,0⟩,
   ⟨8,26,107,0,0,0,0,0⟩,
   ⟨8,30,123,8,8,14,2,6⟩,
   ⟨8,24,100,0,0,0,0,0⟩,
   ⟨8,28,116,0,0,0,0,0⟩,
   ⟨8,32,132,8,8,16,2,6⟩,
   ⟨8,22,87,0,0,0,0,0⟩,
   ⟨8,26,103,0,0,0,0,0⟩,
   ⟨8,30,119,12,8,10,2,6⟩,
   ⟨8,24,94,0,0,0,0,0⟩,
   ⟨8,28,110,0,0,0,0,0⟩,
   ⟨8,32,126,14,8,10,2,6⟩,
   ⟨8,26,101,0,0,0,0,0⟩,
   ⟨8,30,117,0,0,0,0,0⟩,
   ⟨8,34,133,16,8,10,2,6⟩]

end Prizmic.Small

