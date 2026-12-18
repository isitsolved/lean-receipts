import Std
namespace Threshold
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem height (d : Nat → Int) (z : d 0 = 0) (o : d 1 = 6)
    (step : ∀ i, d (i+2) + d i = 2*d (i+1) + 12) (n : Nat) :
    d n = 6 * (n:Int)^2 := by
  suffices d n = 6 * (n:Int)^2 ∧ d (n+1) = 6 * ((n:Int)+1)^2 from this.1
  induction n with
  | zero => simp [z, o]
  | succ n ih =>
    have e := step n
    have a := ih.1
    have b := ih.2
    rw [a,b] at e
    simp only [Int.natCast_succ]
    exact ⟨b, by grind⟩

theorem pullback (n d : Int) (a : d = 6*n^2) :
    2*(30*d+24) = 360*n^2+48 := by omega

theorem joint (i : Fin 54) :
    let r := i.val
    (1 ≤ r → 53^2 + 53*r*(r-1) ≤ 2809*r) ∧
    (1 ≤ r → r ≤ 44 → 44^2 + 53*r*(r-1) ≤ 2323*r) ∧
    (1 ≤ r → 3*r ≤ 53 → 53^2 + 9*17*r*(r-1) ≤ 313*9*r) := by
  revert i
  decide +kernel

theorem terminal (i : Fin 54) :
    let e := i.val
    let m := (e+1)/2 - 1
    1 ≤ e → (e*(e-1)/2+1 ≤ e^2 ∧ 3*m*(m-1)+5*m ≤ e^2) := by
  revert i
  decide +kernel
#print axioms height
#print axioms pullback
#print axioms joint
#print axioms terminal
end Threshold
