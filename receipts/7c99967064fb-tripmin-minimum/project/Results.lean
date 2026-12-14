import Joint
set_option autoImplicit false
set_option maxHeartbeats 6000000
open GF
namespace Trip.Low
def excess (u : Mask) : Int := wt false u - wt true u
theorem loss (f : Rule) (u : Mask) :
    0 ≤ excess u ∧ excess (δ f false u) + excess (δ f true u) ≤ excess u := by
  have eq (p : Perm) (x y : Bool) : excess (perm p x y false) = excess (x,y,false) := by
    cases p <;> cases x <;> cases y <;> rfl
  change 0 ≤ excess u ∧ excess (perm f.1 u.2.1 u.2.2 false) +
      excess (perm f.2 u.1 u.2.1 false) ≤ excess u
  rw [eq,eq]
  rcases u with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> decide
theorem bound (f : Rule) (n : Nat) (u : Mask) :
    0 ≤ seq f false u n - seq f true u n ∧ seq f false u n - seq f true u n ≤ excess u := by
  induction n generalizing u with
  | zero => exact ⟨(loss f u).1,Int.le_refl _⟩
  | succ n ih =>
    have e (h : Bool) : seq f h u (n+1) =
        seq f h (δ f false u) n + seq f h (δ f true u) n := rfl
    have l := ih (δ f false u)
    have r := ih (δ f true u)
    have h := (loss f u).2
    rw [e,e]
    omega
theorem gap (t : Triple) (n : Nat) :
    count t true n ≤ count t false n ∧ count t false n ≤ count t true n + 2 := by
  rw [normalized,normalized]
  have h := bound (norm t) n start
  rw [show excess start = 2 from rfl] at h
  omega
def missing (f : Rule) := decide ((f.1 = .e ∨ f.1 = .p132) ∧ (f.2 = .p123 ∨ f.2 = .p132))
def dies (f : Rule) := !(alive (run (δ f) start [false,false,false])) &&
  !(alive (run (δ f) start [true,true,true]))
theorem question20 (f : Rule) :
    dies f = missing f ∧ (missing f = true →
    ((f = (.e,.p123) ∧ label f false = .C2 ∧ label f true = .H2) ∨
    ((f = (.e,.p132) ∨ f = (.p132,.p123)) ∧ label f false = .C5 ∧ label f true = .H5) ∨
    (f = (.p132,.p132) ∧ label f false = .C11 ∧ label f true = .H12))) := by
  rcases f with ⟨p,q⟩
  cases p <;> cases q <;> decide +kernel
theorem size24 : (triples.filter fun t => missing (norm t)).length = 24 := by decide +kernel
#print axioms gap
#print axioms question20
#print axioms size24
end Trip.Low

