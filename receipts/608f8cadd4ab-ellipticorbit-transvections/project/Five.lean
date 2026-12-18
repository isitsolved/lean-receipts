import Elliptic
import Inner
namespace EllipticMatch
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
def countFive (a b : Int) : Nat :=
  ((List.range 25).filter (fun h => let r : Int := (h/5:Nat)
                                    let s : Int := (h%5:Nat)
                                    (F a b r-s^2)%5 == 0)).length

theorem fiveModels : ∀ i j : Fin 5, let a : Int := i.val
                                     let b : Int := j.val
                                     Delta a b % 5 ≠ 0 → countFive a b = 6 →
                                      a=2 ∧ (b=1 ∨ b=4) ∧ Delta a b % 5 = 1 ∧ (-64*a^3)%5=3 := by
  decide +kernel

theorem fiveResidues : ∀ i j : Fin 5, let b : Int := i.val
                                       let r : Int := j.val
                                       let f := F 2 b r
                                       let n := iStar 2 b r ^ 3
                                       let d := -729*1728*f^2*Delta 2 b*pStar 2 b r ^ 3
                                       (b=1 ∨ b=4) → f^2 % 5 = 1 →
                                       d%5≠0 ∧ (n-4*d)%5≠0 := by
  decide +kernel

theorem fiveInner : ∀ i : Fin 5,
    let z : Int := i.val
    H z % 5 ≠ 0 ∧ ((N z - H z)%5=0 ∨ (N z-4*H z)%5=0) := by
  decide +kernel

theorem fiveValue :
    (InnerHurwitz.F (1:Int)^3*InnerHurwitz.R 1)%5 ≠ 0 ∧
    (2^30*3^9*4^9*3^2:Int)%5≠0 ∧
    (InnerHurwitz.F (4:Int)^3*InnerHurwitz.R 4 - 4*2^30*3^9*4^9*3^2)%5 = 0 := by
  decide +kernel

#print axioms fiveModels
#print axioms fiveResidues
#print axioms fiveInner
#print axioms fiveValue
end EllipticMatch
