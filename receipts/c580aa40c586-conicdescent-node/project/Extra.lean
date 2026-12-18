import Std
namespace NineEdge
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem classes : ∀ i j k : Fin 7,
    let a : Int := i.val
    let b : Int := j.val
    let c : Int := k.val
    let l := a^3+9*a^2*b-9*a*b^2-9*b^3
    (a≠0 ∨ b≠0) → (l%7=(17*c^3)%7 ∨ l%7=(9*17^2*c^3)%7) →
     b≠0 ∧ a=(2*b)%7 := by decide +kernel

theorem fifth {R : Type} [Lean.Grind.CommRing R] (u : R) (h : u^2-u+1=0) :
    u^3= -1 ∧ u^5=1-u ∧ u^6=1 ∧ 2*(u^5+u)+5=7 := by grind

theorem cancel : ∀ i : Fin 7,
    let z : Int := i.val
    (2229025112064+82556485632*z)%7=0 →
      z=1 ∧ (23887872-110592*z)%7 ≠ 0 ∧ (-16*27*108*z)%7=6 := by decide +kernel

theorem leading : ∀ i : Fin 7,
    let w : Int := i.val
    w ≠ 0 →
    let u := (-w^3)%7
    let v := (729*1728*64^2*6)%7
    u=v ∨ u=(-v)%7 := by decide +kernel

theorem target : ∀ i : Fin 7, i.val ≠ 0 →
    (2*i.val^3)%7≠1 ∧ (2*i.val^3)%7≠6 := by decide +kernel

#print axioms classes
#print axioms fifth
#print axioms cancel
#print axioms leading
#print axioms target
end NineEdge
