import Elliptic
namespace EllipticMatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def obstruction11 (i p f d : Int) : Prop :=
  (i^3+6*729*1728*f^2*d*p^3)%11 ≠ 0
instance (i p f d : Int) : Decidable (obstruction11 i p f d) := by
  unfold obstruction11
  infer_instance

theorem node11 : ∀ i : Fin 11,
    let z : Int := i.val
    obstruction11 (559872+8398080*z+35831808*z^2+47775744*z^3)
                                   (432+1728*z) (1+3*z) (-1728) := by
  decide +kernel

theorem edge11 : ∀ i : Fin 11,
    let z : Int := i.val
    obstruction11 (2229025112064+82556485632*z)
                                   (23887872-110592*z) 64 (-16*27*108*z) := by
  decide +kernel

def count11 (a b : Int) : Nat :=
  ((List.range 121).filter (fun h => let r : Int := (h/11:Nat)
                                     let s : Int := (h%11:Nat)
                                     (F a b r-s^2)%11 == 0)).length + 1

def models11 : List (Int × Int) :=
  ((List.range 121).map (fun h => (((h/11:Nat):Int), ((h%11:Nat):Int)))).filter
    (fun z => Delta z.1 z.2 % 11 != 0 && count11 z.1 z.2 % 7 == 0)
theorem good11 : models11.length = 15 ∧ (models11.all fun z =>
    let a := z.1
    let b := z.2
    let d := Delta a b
    ((64*a^3+6*d)%11 != 0) && ((List.range 11).all fun n =>
      let r : Int := n
      let f := F a b r
      f^5%11 == 10 || decide (obstruction11 (iStar a b r) (pStar a b r) f d))) = true := by
  decide +kernel

theorem fixed11 : (62748517:Int)%11 ≠ 0 ∧ (-699214519467-6*62748517:Int)%11 = 0 ∧
    ∀ i : Fin 11,
      let z : Int := i.val
      (z^3-8*z^2+5*z+1)%11 ≠ 0 ∧
      ((z=0 ∨ z=3 ∨ z=8) → (N z-4*H z)%11=0 ∧ H z%11 ≠ 0) := by
  decide +kernel
#print axioms node11
#print axioms edge11
#print axioms good11
#print axioms fixed11
end EllipticMatch
